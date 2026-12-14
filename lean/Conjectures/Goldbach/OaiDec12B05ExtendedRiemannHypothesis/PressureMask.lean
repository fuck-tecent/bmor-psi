import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PressureMeasure

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Products.lean -/
section

/- # Basic pressure laws and products

Here we derive the simpler Bose pressure laws from corresponding results
of the sector calculus. Also, just adding rows doesn't change pressure. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor Graded

variable {R K L L' X Y : Type} [CommRing R] [Field K]
  (P : Pricing R K) (t : ℝ)

section
variable [Graded.Law] [Finite L] [Finite L'] [Finite X]

lemma press_comap (T : Bose R L X) (e : L' ≃ L) (w : BoseWeight K L X) :
    (T.comap e).press P t (BoseWeight.comap e w) = T.press P t w := by
  rw [← table_pressure, ← table_pressure]
  refine (Graded.Law.press P.price).reindex _ _ e (.refl _) ?_
    (View.ext (fun _ _ _ => Iff.rfl)) ?_ (fun _ => rfl)
  · refine View.ext fun s l m => ?_
    simp only [View.rel_center, View.rel_comap, Equiv.apply_eq_iff_eq]
    rfl
  · intro l d
    simp only [table, entry, powers_comap]
    rfl

lemma press_empty [Nonempty L] (V : View Plane L) :
    (empty R V).press P t = ↑(P.price.center V) := by
  let a : Graded K L Empty Empty := (empty R V).table P t 1
  have h : (fun l => a.coeff l 0) = 1 := by
    funext l
    simp [a, table, entry]
  have hn : a.coeff ≠ 0 := by
    intro hzero
    rw [hzero] at h
    exact zero_ne_one (congrFun h (Classical.arbitrary L))
  rw [← table_pressure, (Graded.Law.press P.price).finite a hn, h]
  rfl

lemma wire {t : ℝ} (ht : 0 < t) (r a : Pair) (h : a.b < r.b) :
    (model (fun _ : Unit => r) (fun _ : Unit => a) (fun _ _ => 1)).press P t =
      (‖a.site - r.site‖ *
        Real.log (1 / (1 - Real.exp ((a.b - r.b) / t / ‖a.site - r.site‖))) : ℝ) := by
  let T : Bose R Unit Unit := model (fun _ => r) (fun _ : Unit => a) (fun _ _ => 1)
  rw [← table_pressure]
  refine (Graded.Law.press P.price).wire (I := Unit) (T.table P t 1) () () ?_
    (div_neg_of_neg_of_pos (sub_neg.mpr h) ht) ?_
  · intro l d
    have htap : T.tap () = Signal.var () := by simp [T, model, Signal.lin]
    simp only [table, entry, Pi.one_apply, one_mul]
    rw [Finsupp.unique_single d.2, powers_single, htap, map_pow, series_var,
      MvPowerSeries.coeff_X_pow]
    simp [Finsupp.ext_iff, Unique.forall_iff]
  · intro d hd
    simp [table, score, T, model, Finsupp.sum_fintype, hd]
    ring

end

/- ## Products -/

lemma series_comap (f : L' → L) (z : Signal R L X) (l : L') :
    series P l (Signal.comap f z) = series P (f l) z := rfl

section
variable (T : Bose R L X) (U : Bose R L' Y)

lemma powers_prod (i : T.I →₀ ℕ) (j : U.I →₀ ℕ) :
    (T.prod U).powers (i.sumElim j) =
      Signal.comap Prod.fst (Signal.rename Sum.inl (T.powers i)) *
      Signal.comap Prod.snd (Signal.rename Sum.inr (U.powers j)) := by
  simp only [powers, prod, Finsupp.prod_sumElim, map_finsuppProd, map_pow]
  rfl

private lemma score_prod (d : Deg X T.I) (e : Deg Y U.I) :
    (T.prod U).score t (Graded.split.symm (d, e)) = T.score t d + U.score t e := by
  have hd : Graded.split.symm (d, e) = (d.1.sumElim e.1, d.2.sumElim e.2) := rfl
  simp only [hd, score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, prod, Finsupp.sum_sumElim]
  rw [add_sub_add_comm, add_div]
  rfl

variable [Finite X] [Finite Y] (w : BoseWeight K L X) (v : BoseWeight K L' Y)

private lemma entry_prod (l : L × L') (d : Deg X T.I) (e : Deg Y U.I) :
    (T.prod U).entry P (BoseWeight.prod w v) l (Graded.split.symm (d, e)) =
      T.entry P w l.1 d * U.entry P v l.2 e := by
  have hd : Graded.split.symm (d, e) = (d.1.sumElim e.1, d.2.sumElim e.2) := rfl
  simp only [hd, entry, powers_prod, map_mul, series_comap, series_rename,
    BoseWeight.prod, Pi.mul_apply, BoseWeight.comap_apply, BoseWeight.rename_apply]
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul]
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.coeff_block_mul ..

lemma table_prod :
    (T.prod U).table P t (BoseWeight.prod w v) =
      (T.table P t w).prod (U.table P t v) := by
  refine Graded.ext rfl (funext ?_) (funext ?_) ?_ (funext fun l => funext fun d => ?_)
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · apply AddMonoidHom.ext
    intro d
    obtain ⟨⟨i, j⟩, rfl⟩ := Graded.split.symm.surjective d
    simp [Graded.prod, table]
    exact score_prod t T U i j
  · obtain ⟨⟨i, j⟩, rfl⟩ := Graded.split.symm.surjective d
    simp only [table, Graded.prod, entry_prod, AddEquiv.apply_symm_apply]

lemma press_prod [Graded.Law] [Finite L] [Finite L'] :
    (T.prod U).press P t (BoseWeight.prod w v) = T.press P t w + U.press P t v := by
  rw [← table_pressure, ← table_pressure, ← table_pressure, table_prod]
  exact (Graded.Law.press P.price).prod ..

end

/- ## Extra rows -/

section
variable [Finite X] [Finite Y] (T : Bose R L X) (r : Y → Pair)
  (w : BoseWeight K L X)

open scoped Classical in
private lemma entry_addRows (l : L) (d : Deg X T.I) (n : Y →₀ ℕ) :
    (T.addRows r).entry P (BoseWeight.rename Sum.inl w) l (splitRows.symm (d, n)) =
      T.entry P w l d * P.map (if n = 0 then 1 else 0) := by
  simp only [entry, splitRows_symm, powers_addRows, series_rename,
    BoseWeight.rename_apply, ← map_mul]
  simpa [MvPowerSeries.coeff_one] using!
    OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.coeff_block_mul d.1 n (w l * series P l (T.powers d.2)) 1

lemma press_addRows [Graded.Law] [Finite L] (ht : 0 < t) :
    (T.addRows r).press P t (BoseWeight.rename Sum.inl w) = T.press P t w := by
  classical
  refine le_antisymm ?_ (press_mono P ht (T.embeds_addRows r) w)
  -- Reverse: discard positive degrees in new rows.
  refine press_le_pull P t T (T.addRows r) w _
    (fun e => (splitRows e).1) (fun _ e => if (splitRows e).2 = 0 then 1 else 0)
    le_rfl ?_ ?_ ?_ ?_
  · intro s d e h
    exact ⟨fun x hx => h.1 (.inl x) hx, h.2⟩
  · let := Fintype.ofFinite Y
    refine (View.pure_prod (s := Finset.univ)
      (T := fun y z => if (splitRows z.2).2 y = 0 then 1 else 0) ?_).congr (fun z => ?_)
    · intro y _
      apply View.Has.pure (s := (r y).site)
      intro _ _ h
      exact congrArg (fun n : ℕ => if n = 0 then (1 : R) else 0) (h.2.1 (.inr y) rfl)
    · simp only [Finset.prod_boole, Finset.mem_univ, true_implies,
        Finsupp.ext_iff, Finsupp.zero_apply]
  · intro l e
    obtain ⟨⟨d, n⟩, rfl⟩ := splitRows.symm.surjective e
    rw [entry_addRows, AddEquiv.apply_symm_apply]
  · intro l e
    obtain ⟨⟨d, n⟩, rfl⟩ := splitRows.symm.surjective e
    rw [score_addRows, AddEquiv.apply_symm_apply]
    by_cases hn : n = 0 <;> simp [hn]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Face.lean -/
section

/- # The face principle on taps

Weight row variables and taps with arbitrary signed numbers.
A series lies above a plane if the row weight at each degree of its
support is at least the given charge. Its face series keeps only
the coefficients exactly at the charge.

We develop just enough elementary face algebra to use the following rule.
If each tap series lies above a plane (charge given by the tap weight),
we can replace it by its face series without increasing pressure, provided
the system weight series has weight zero on its support. See
`Bose.press_face` for a version that also works with a face of
the weight series. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

section Series

variable {B K : Type} [CommSemiring K]

/- A coefficient and its face value, at given height above the plane. -/
structure OnFace (h : ℝ) (x y : K) : Prop where
  nonneg : x ≠ 0 → 0 ≤ h
  eqn : y = if h = 0 then x else 0

namespace OnFace

variable {h k : ℝ} {x y u v : K}

lemma add (hx : OnFace h x y) (hu : OnFace h u v) : OnFace h (x + u) (y + v) := by
  constructor
  · intro hs
    by_cases hx' : x = 0
    · exact hu.nonneg (by simpa [hx'] using hs)
    · exact hx.nonneg hx'
  · rw [hx.eqn, hu.eqn]
    split <;> simp

lemma sum {ι : Type} {s : Finset ι} {x y : ι → K}
    (hx : ∀ i ∈ s, OnFace h (x i) (y i)) : OnFace h (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  constructor
  · intro hs
    obtain ⟨i, hi, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact (hx i hi).nonneg hx'
  · rw [Finset.sum_congr rfl (fun i hi => (hx i hi).eqn)]
    split <;> simp

lemma mul (hx : OnFace h x y) (hu : OnFace k u v) :
    OnFace (h + k) (x * u) (y * v) := by
  rw [hx.eqn, hu.eqn]
  by_cases hx' : x = 0
  · constructor <;> simp [hx']
  by_cases hu' : u = 0
  · constructor <;> simp [hu']
  constructor
  · exact fun _ => add_nonneg (hx.nonneg hx') (hu.nonneg hu')
  · simp only [add_eq_zero_iff_of_nonneg (hx.nonneg hx') (hu.nonneg hu')]
    by_cases hh : h = 0 <;> by_cases hk : k = 0 <;> simp [hh, hk]

lemma weight_zero (hx : OnFace h x y) (hy : y ≠ 0) : h = 0 := by
  by_contra h
  exact hy (hx.eqn.trans (ite_eq_right h))

end OnFace

open MvPowerSeries

/- All coefficients are at or above a plane, with a specified face series. -/
def IsFace (w : B → ℝ) (c : ℝ) (F G : MvPowerSeries B K) : Prop :=
  ∀ d, OnFace (Finsupp.weight w d - c) (coeff d F) (coeff d G)

namespace IsFace

variable {w : B → ℝ} {c r : ℝ} {F G H U : MvPowerSeries B K}

lemma homogeneous (h : ∀ d, coeff d F ≠ 0 → Finsupp.weight w d = c) :
    IsFace w c F F := by
  intro d
  by_cases hd : coeff d F = 0
  · constructor <;> simp [hd]
  · constructor <;> simp [h d hd]

lemma zero_lower (h : IsFace w c F G) (hr : r < c) : IsFace w r F 0 := by
  intro d
  by_cases hd : coeff d F = 0
  · constructor <;> simp [hd]
  · have hs : 0 < Finsupp.weight w d - r :=
      sub_pos.mpr (hr.trans_le (sub_nonneg.mp ((h d).nonneg hd)))
    exact ⟨fun _ => hs.le, by simp [hs.ne']⟩

lemma const (w : B → ℝ) (x : K) : IsFace w 0 (C x) (C x) := by
  classical
  apply homogeneous
  intro d hd
  rw [coeff_C] at hd
  split at hd
  · subst d
    rw [map_zero]
  · exact (hd rfl).elim

lemma one (w : B → ℝ) : IsFace (K := K) w 0 1 1 := by
  simpa using const w (1 : K)

lemma var (w : B → ℝ) (i : B) : IsFace (K := K) w (w i) (X i) (X i) := by
  classical
  apply homogeneous
  intro d hd
  rw [coeff_X] at hd
  split at hd
  · subst d
    rw [Finsupp.weight_single, one_smul]
  · exact (hd rfl).elim

lemma add (h : IsFace w c F G) (h' : IsFace w c H U) : IsFace w c (F + H) (G + U) := by
  intro d
  rw [map_add, map_add]
  exact (h d).add (h' d)

lemma sum {ι : Type} {s : Finset ι} {F G : ι → MvPowerSeries B K}
    (h : ∀ i ∈ s, IsFace w c (F i) (G i)) : IsFace w c (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  intro d
  rw [map_sum, map_sum]
  exact OnFace.sum fun i hi => h i hi d

lemma mul (h : IsFace w c F G) (h' : IsFace w r H U) : IsFace w (c + r) (F * H) (G * U) := by
  classical
  intro d
  rw [coeff_mul, coeff_mul]
  refine OnFace.sum fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, map_add, add_sub_add_comm]
  exact (h _).mul (h' _)

lemma pow (h : IsFace w c F G) (n : ℕ) : IsFace w (n • c) (F ^ n) (G ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero, pow_zero]; exact one _
  | succ _ ih => rw [succ_nsmul, pow_succ, pow_succ]; exact ih.mul h

lemma rename_zero {A : Type} [Finite A] {f : A → B} (hf : ∀ x, w (f x) = 0)
    (F : MvPowerSeries A K) : IsFace w 0 (rename f F) (rename f F) := by
  apply homogeneous
  intro d hd
  rw [coeff_rename] at hd
  obtain ⟨e, he, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Set.Finite.mem_toFinset] at he
  change e.mapDomain f = d at he
  rw [← he, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [hf]

end IsFace

end Series

/- ## Application to Bose systems -/

open Graded

variable {R K L X Y : Type} [CommRing R] [Field K]
  (P : Pricing R K) (t : ℝ)

/- A homogeneous linear signal. -/
lemma face_lin [Fintype Y] (l : L) (a : Y → R) {w : X → ℝ} {f : Y → X}
    {c : ℝ} (hf : ∀ y, w (f y) = c) :
    IsFace w c
      (series P l (Signal.lin a (fun y => Signal.var (f y))))
      (series P l (Signal.lin a (fun y => Signal.var (f y)))) := by
  rw [Signal.lin, map_sum]
  refine IsFace.sum fun y _ => ?_
  rw [Algebra.smul_def, map_mul, series_var]
  change IsFace w c (series P l (Signal.C (fun _ => a y)) * _) (series P l (Signal.C _) * _)
  rw [series_C, ← hf y, ← zero_add (w (f y))]
  exact (IsFace.const _ _).mul (IsFace.var _ _)

lemma face_rename [Finite Y] (l : L) {w : X → ℝ} {f : Y → X}
    (hf : ∀ y, w (f y) = 0) (z : Signal R L Y) :
    IsFace w 0 (series P l (Signal.rename f z)) (series P l (Signal.rename f z)) := by
  rw [series_rename]
  exact .rename_zero hf _

section
variable (T : Bose R L X) (w : X → ℝ) (c : T.I → ℝ)
  (z : T.I → Signal R L X) {u v : BoseWeight K L X}
  (hz : ∀ l i, IsFace w (c i) (series P l (T.tap i)) (series P l (z i)))
  (hu : ∀ l, IsFace w 0 (u l) (v l))

include hz hu

/- Tap faces are respected through to the entries of the graded array. -/
lemma entry_face (l : L) (d : Deg X T.I) :
    OnFace (Finsupp.weight w d.1 - Finsupp.weight c d.2)
      (T.entry P u l d) (({ T with tap := z } : Bose R L X).entry P v l d) := by
  let U := { T with tap := z }
  have hp (e : T.I →₀ ℕ) : IsFace w (Finsupp.weight c e)
      (series P l (T.powers e)) (series P l (U.powers e)) := by
    induction e using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, powers_zero, powers_zero, map_one]
      exact .one _
    | add _ _ ie ie' =>
      rw [map_add, powers_add, powers_add, map_mul, map_mul]
      exact ie.mul ie'
    | single i n =>
      rw [Finsupp.weight_single, powers_single, powers_single, map_pow, map_pow]
      exact (hz l i).pow n
  rw [← zero_add (Finsupp.weight c d.2)]
  exact (hu l).mul (hp _) _

/- Discard high-weight terms from taps and from the weight series. -/
lemma press_face [Graded.Law] [Finite L] [Finite X] :
    ({ T with tap := z } : Bose R L X).press P t v ≤ T.press P t u := by
  let h : Deg X T.I →+ ℝ := (Finsupp.weight w).coprod (-Finsupp.weight c)
  let a := T.table P t u
  let b := ({ T with tap := z } : Bose R L X).table P t v
  have hf l d : OnFace (h d) (a.coeff l d) (b.coeff l d) :=
    entry_face P T w c z hz hu l d
  have hb : b = { a with coeff := fun l d => if h d = 0 then a.coeff l d else 0 } :=
    Graded.ext rfl rfl rfl rfl (funext fun l => funext fun d => (hf l d).eqn)
  rw [← table_pressure, ← table_pressure]
  change b.pressure P.price ≤ _
  rw [hb]
  exact (Graded.Law.press P.price).face a h fun l d => (hf l d).nonneg

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Affine.lean -/
section

/- # Face applications to models

Adding taps affine in fresh rows costs at least the pressure of the model
of their linear parts: pass to the highest-degree face.

Model pressures are translation invariant. For spatial translations this
is part of the sector calculus; for intercepts it follows from homogeneity. -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R K L X Y I : Type} [CommRing R] [Field K] [Fintype Y] [Finite I]
  (P : Pricing R K) (t : ℝ)

/- ## Affine bound -/

section
variable [Graded.Law] [Finite L] [Finite X] (T : Bose R L X)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

lemma add_model_eq (w : BoseWeight K L X) :
    ((T.addRows r).addTaps a (fun i => Signal.lin (A i) (fun y => Signal.var (.inr y)))).press
        P t (BoseWeight.rename Sum.inl w) =
      T.press P t w + (model r a A).press P t := by
  rw [← prod_model, ← comap_weight_one, press_comap, press_prod]

lemma affine_lower (z : I → Signal R L X) (w : BoseWeight K L X) :
    T.press P t w + (model r a A).press P t ≤
      ((T.addRows r).addTaps a (fun i =>
        Signal.lin (A i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (z i))).press P t (BoseWeight.rename Sum.inl w) := by
  rw [← add_model_eq]
  let p (i : I) : Signal R L (X ⊕ Y) := Signal.lin (A i) (fun y => Signal.var (.inr y))
  let u : X ⊕ Y → ℝ := Sum.elim (fun _ => 0) (fun _ => -1)
  have h (x) : u (.inl x) = 0 := rfl
  refine press_face P t ((T.addRows r).addTaps a (fun i => p i + Signal.rename Sum.inl (z i)))
    u (Sum.elim (fun _ => 0) (fun _ => -1)) (((T.addRows r).addTaps a p).tap) ?_
    (fun l => IsFace.rename_zero h (w l))
  rintro l (j | i)
  · exact face_rename P l h (T.tap j)
  · change IsFace u (-1) (series P l (p i + Signal.rename Sum.inl (z i))) (series P l (p i))
    have hp : IsFace u (-1) (series P l (p i)) (series P l (p i)) :=
      face_lin P l (A i) (f := Sum.inr) (fun _ => rfl)
    rw [map_add]
    simpa using hp.add ((face_rename P l h (z i)).zero_lower (by norm_num))

end

/- ## Model translation -/

variable (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

/- The total row degree equals the total tap degree on support.
We allow an arbitrary unit of measurement. -/
private lemma model_support (l : Unit) (d : Deg Y I)
    (hd : (model r a A).entry P 1 l d ≠ 0) (b : ℝ) :
    Finsupp.weight (fun _ => b) d.1 = Finsupp.weight (fun _ => b) d.2 := by
  let T := model r a A
  apply sub_eq_zero.mp
  refine (entry_face P T (fun _ => b) (fun _ => b) T.tap (u := 1) (v := 1)
    ?_ (fun _ => .one _) l d).weight_zero hd
  exact fun _ i => face_lin P _ (A i) (f := id) (fun _ => rfl)

private lemma score_translation (s : Pair) (l : Unit) (d : Deg Y I)
    (hd : (model r a A).entry P 1 l d ≠ 0) :
    (model (fun y => r y + s) (fun i => a i + s) A).score t d =
      (model r a A).score t d := by
  have h := model_support P r a A l d hd s.b
  simp only [Finsupp.weight_apply, nsmul_eq_mul] at h
  simp only [score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, model, Pair.add_b, mul_add,
    Finsupp.sum_add]
  rw [h, add_sub_add_right_eq_sub]

lemma model_translate [Graded.Law] (s : Pair) :
    (model (fun y => r y + s) (fun i => a i + s) A).press P t =
      (model r a A).press P t := by
  -- First translate in space alone.
  let f (p : Pair) : Pair := ⟨p.site + s.site, p.b⟩
  let U := model (f ∘ r) (f ∘ a) A
  have hu : U.press P t = (model r a A).press P t := by
    rw [← table_pressure, ← table_pressure]
    exact (Graded.Law.press P.price).translate ((model r a A).table P t 1) s.site
  rw [← hu]
  -- Now translate intercepts; costs agree since scores agree on support.
  apply le_antisymm
  · refine press_le_copy P t _ _ 1 1 id le_rfl (fun _ _ _ => id) (fun _ _ => rfl) ?_
    exact fun l d hd => (score_translation P t r a A s l d hd).le
  · refine press_le_copy P t _ _ 1 1 id le_rfl (fun _ _ _ => id) (fun _ _ => rfl) ?_
    exact fun l d hd => (score_translation P t r a A s l d hd).ge

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/ShiftCost.lean -/
section

/- # Pressure bound under row shifts: the cost calculation

Given compatibility at the coefficient level (the `HasShift` hypothesis), the
shift does not increase pressure if each shift signal is available at the
corresponding row.

To produce the shifted coefficients, we branch (`press_le_branch`),
requesting extra `Y`-degrees and matching shift powers. This is score-neutral
and local. Multipliers are products of binomials (free). -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded Slices

variable {R K L X Y : Type} [CommRing R] [Field K]
  (P : Pricing R K)

lemma press_mono_same_rows [Graded.Law] [Finite L] [Finite X]
    {t : ℝ} (ht : 0 < t) {T U : Bose R L X} (h : T.Embeds U id) (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t w := by
  simpa only [BoseWeight.rename_id] using press_mono P ht h w

variable (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)

private lemma shift_powers (e : T.I →₀ ℕ) :
    (T.shift z).powers e = Signal.shift z (T.powers e) := by
  simp only [powers, map_finsuppProd, map_pow]

private lemma shift_score (t : ℝ) (j : Y →₀ ℕ) :
    T.score t (splitRows.symm (0, j)) =
      -(j.sum fun y k => (k : ℝ) * (T.row (.inr y)).b) / t := by
  simp only [score, splitRows_symm, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Prod.fst_zero, Prod.snd_zero, Finsupp.sum_sumElim, Finsupp.sum_zero_index, zero_add, zero_sub]
  rfl

/- Row translation bound given compatibility on series. -/
set_option maxHeartbeats 1600000 in
lemma shift_cost [Graded.Law] [Finite L] [Finite X] [Finite Y]
    [TopologicalSpace K] [DiscreteTopology K] {t : ℝ} (ht : 0 < t)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    {w v : BoseWeight K L (X ⊕ Y)}
    (hs : ∀ l p, HasShift (fun y => series P l (z y))
      (w l * series P l p) (v l * series P l (Signal.shift z p))) :
    (T.shift z).press P t v ≤ T.press P t w := by
  -- Freely add taps for the shifts.
  let U := T.addTaps (fun y => T.row (.inr y)) (fun y => Signal.rename Sum.inl (z y))
  have hu : U.Embeds T id :=
    (Embeds.refl T).addTaps fun y => by rw [Signal.rename_id]; exact htap y
  refine le_trans ?_ (press_mono_same_rows P ht hu w)
  let req (e : Deg (X ⊕ Y) T.I) (j : Y →₀ ℕ) :=
    splitTaps.symm (e + splitRows.symm (0, j), j)
  let m (e : Deg (X ⊕ Y) T.I) (j : Y →₀ ℕ) : R :=
    ((splitRows e).2 + j).choose (splitRows e).2
  let branch l e j := U.entry P w l (req e j) * P.map (m e j)
  -- Single-copy coefficient identity.
  have he (l : L) (e : Deg (X ⊕ Y) T.I) :
      HasSum (branch l e) ((T.shift z).entry P v l e) := by
    obtain ⟨⟨d, k⟩, rfl⟩ := splitRows.symm.surjective e
    unfold entry
    erw [shift_powers]
    refine ((hs l (T.powers d.2)).coeff_formula d.1 k).congr_fun fun j => ?_
    simp only [branch, entry, req, m, AddEquiv.apply_symm_apply, ← map_add, Prod.mk_add_mk, add_zero, splitTaps_symm]
    simp only [U, splitRows_symm, powers_addTaps, map_natCast, map_mul, map_finsuppProd,
      map_pow, series_rename, mul_assoc]
  have hf l e := (he l e).summable.hasFiniteSupport_of_discreteTopology _
  refine press_le_branch P t U (T.shift z) w v req (fun d => (splitTaps d).2) (fun _ => m)
    le_rfl (by simp [req]) ?_ ?_ hf
    (fun l e => (he l e).tsum_eq.symm.trans (tsum_eq_finsum (hf l e))) ?_
  · -- Locality of requests
    intro s p q h
    simp only [View.rel_comap, seat_rel, req, splitTaps_symm, splitRows_symm,
      Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add, add_zero]
    constructor
    · rintro (x | y) hx
      · exact h.2.1 (.inl x) hx
      · exact congrArg₂ Nat.add (h.2.1 (.inr y) hx) (h.1.2 (.inr y) hx)
    · rintro (i | y) hi
      · exact h.2.2 i hi
      · exact h.1.2 (.inr y) hi
  · -- Multiplier splits over Y rows
    let := Fintype.ofFinite Y
    simp only [m, Finsupp.choose_fintype, Nat.cast_prod]
    refine View.pure_prod fun y _ => View.Has.pure (s := (T.row (.inr y)).site) ?_
    intro p q h
    exact congrArg₂ (fun k j : ℕ => ((k + j).choose k : R))
      (h.2.2.1 (.inr y) rfl) (h.2.1.2 (.inr y) rfl)
  · -- Extra tap and row scores cancel
    intro l e j _
    apply le_of_eq
    symm
    refine (T.score_addTaps (fun y => T.row (.inr y))
      (fun y => Signal.rename Sum.inl (z y)) t (e + splitRows.symm (0, j)) j).trans ?_
    rw [map_add, shift_score T t j, neg_div, neg_add_cancel_right]
    rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/ShiftBasic.lean -/
section

/- # Algebra of row translations

Basic identities for shifting signals and weights. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

open MvPowerSeries

variable {σ τ ρ R : Type*} [CommRing R] [Finite σ]

lemma subst_rename (e : σ → τ) {a : τ → MvPowerSeries ρ R} (ha : HasSubst a)
    (f : MvPowerSeries σ R) : subst a (rename e f) = subst (a ∘ e) f := by
  rw [rename_eq_subst, subst_comp_subst_apply (.X_comp _) ha]
  congr 1
  funext i
  exact subst_X ha _

lemma subst_rename_of_eq (e : σ → τ) {a : τ → MvPowerSeries τ R} (ha : HasSubst a)
    (h : ∀ i, a (e i) = X (e i)) (f : MvPowerSeries σ R) :
    subst a (rename e f) = rename e f := by
  have he : a ∘ e = X ∘ e := funext h
  rw [subst_rename e ha, he, rename_eq_subst]

end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R S L X Y : Type} [CommRing R] [CommRing S] (z : Y → Signal R L X)

namespace Signal

lemma shift_apply (p : Signal R L (X ⊕ Y)) (l : L) :
    shift z p l = MvPolynomial.aeval (fun i => shiftVar z i l) (p l) := rfl

lemma shift_var (i : X ⊕ Y) : shift z (var i) = shiftVar z i := by
  funext l
  rw [shift_apply, var_apply, MvPolynomial.aeval_X]

lemma shift_rename (p : Signal R L X) :
    shift z (rename Sum.inl p) = rename Sum.inl p := by
  funext l
  rw [shift_apply, rename_apply, MvPolynomial.aeval_rename, MvPolynomial.rename_eq_aeval]
  rfl

lemma map_shiftVar (φ : R →+* S) (i : X ⊕ Y) :
    map φ (shiftVar z i) = shiftVar (fun y => map φ (z y)) i := by
  cases i <;> simp [shiftVar, map_rename]

lemma map_shift (φ : R →+* S) (p : Signal R L (X ⊕ Y)) :
    map φ (shift z p) = shift (fun y => map φ (z y)) (map φ p) := by
  funext l
  rw [map_apply, shift_apply, shift_apply, map_apply]
  simp_rw [← map_shiftVar, map_apply]
  exact MvPolynomial.map_eval₂ ..

open MvPowerSeries

lemma subst_shiftVar (l : L) (p : Signal R L (X ⊕ Y)) :
    subst (fun i => (↑(shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (p l : MvPowerSeries _ R) =
      (↑(shift z p l) : MvPowerSeries (X ⊕ Y) R) := by
  rw [subst_coe, shift_apply]
  simpa using (MvPolynomial.comp_aeval_apply (fun i => shiftVar z i l)
    (MvPolynomial.coeToMvPowerSeries.algHom R) (p l)).symm

lemma hasSubst_shiftVar [Finite X] [Finite Y] {z : Y → Signal R L X}
    (h : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0) (l : L) :
    HasSubst (fun i => (↑(shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) := by
  refine hasSubst_of_constantCoeff_zero (fun i => ?_)
  change MvPolynomial.constantCoeff (shiftVar z i l) = 0
  cases i <;> simp [shiftVar, var_apply, Signal.rename_apply, h]

end Signal

namespace BoseWeight

lemma shift_apply (w : BoseWeight R L (X ⊕ Y)) (l : L) :
    shift z w l = MvPowerSeries.subst
      (fun i => (↑(Signal.shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (w l) := rfl

variable {z} [Finite X] [Finite Y]
  (h : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)

include h

lemma shift_mul (w w' : BoseWeight R L (X ⊕ Y)) :
    shift z (w * w') = shift z w * shift z w' :=
  funext fun l => MvPowerSeries.subst_mul (Signal.hasSubst_shiftVar h l) _ _

lemma shift_rename (w : BoseWeight R L X) :
    shift z (rename Sum.inl w) = rename Sum.inl w := by
  funext l
  rw [shift_apply, rename_apply, SeriesBlocks.subst_rename_of_eq _
    (Signal.hasSubst_shiftVar h l)]
  exact fun i => MvPolynomial.coe_X _

lemma shift_neg_shift (w : BoseWeight R L (X ⊕ Y)) : shift (-z) (shift z w) = w := by
  have hn : ∀ y l, MvPolynomial.constantCoeff ((-z) y l) = 0 := by simpa
  have he (i) : Signal.shift (-z) (Signal.shiftVar z i) = Signal.var i := by
    cases i <;> simp [Signal.shiftVar, Signal.shift_var, Signal.shift_rename]
  funext l
  rw [shift_apply, shift_apply, MvPowerSeries.subst_comp_subst_apply
    (Signal.hasSubst_shiftVar h l) (Signal.hasSubst_shiftVar hn l)]
  simp only [Signal.subst_shiftVar, he, Signal.var_apply, MvPolynomial.coe_X,
    MvPowerSeries.subst_self, id_eq]

end BoseWeight

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Bose/Substitute.lean -/
section

/- # The two row-shift bounds

* A shift by arbitrary signals, when the original system has a weight
  depending only on the unshifted rows. We leave the weight unchanged.
* A shift by signals with zero constant term, with arbitrary weight.
  We shift the weight as well (formal-series substitution). -/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Slices

variable {R K L X Y : Type} [CommRing R] [Field K] [Finite X]
  (P : Pricing R K) {t : ℝ}

/- ## Shifts with independent weight -/

open MvPolynomial in
/- Write a polynomial as a `Y` polynomial with series coefficients.
Translating it implements the substitution on the original polynomial. -/
private lemma slice_polynomial (z : Y → Signal K L X) (l : L) (p : MvPolynomial (X ⊕ Y) K) :
    ∃ q, embed q = (p : MvPowerSeries (X ⊕ Y) K) ∧
      embed (translate (fun y => (z y l : MvPowerSeries X K)) q) =
        ↑(aeval (fun i => Signal.shiftVar z i l) p) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    refine ⟨C (MvPowerSeries.C x), ?_⟩
    rw [translate_C, embed_C, MvPowerSeries.rename_C, aeval_C]
    exact ⟨(coe_C _).symm, (coe_C _).symm⟩

  | add _ _ ih ih' =>
    obtain ⟨q, hq, ht⟩ := ih
    obtain ⟨q', hq', ht'⟩ := ih'
    exact ⟨q + q', by simp only [map_add, coe_add, hq, ht, hq', ht', and_self]⟩
  | mul_X _ i ih =>
    obtain ⟨q, hq, ht⟩ := ih
    rw [map_mul, aeval_X, coe_mul, coe_mul, coe_X]
    rcases i with x | y
    · exact ⟨q * C (MvPowerSeries.X x), by
        simp [hq, ht, embed_C, Signal.shiftVar, Signal.var_apply]⟩
    · refine ⟨q * MvPolynomial.X y, ?_⟩
      simp [hq, ht, embed_X, embed_C, Signal.shiftVar, Signal.var_apply,
        Signal.rename_apply, MvPowerSeries.rename_coe, add_comm]

variable [Graded.Law] [Finite L] [Finite Y]

lemma shift_le_independent (ht : 0 < t)
    (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    (w : BoseWeight K L X) :
    (T.shift z).press P t (BoseWeight.rename Sum.inl w) ≤
      T.press P t (BoseWeight.rename Sum.inl w) := by
  let : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  refine shift_cost P T z ht htap fun l p => ?_
  obtain ⟨q, hq, htr⟩ := slice_polynomial
    (fun y => Signal.map P.map (z y)) l (Signal.map P.map p l)
  simp only [series_def, Signal.map_shift, Signal.shift_apply, BoseWeight.rename_apply]
  have hh := HasShift.of_poly
    (fun y => (Signal.map P.map (z y) l : MvPowerSeries X K))
    (MvPolynomial.C (w l) * q)
  rw [map_mul, map_mul, map_mul, MvPolynomial.translate_C, embed_C, hq, htr] at hh
  exact hh

/- ## Positive-order shifts -/

open MvPowerSeries

open scoped MvPowerSeries.WithPiTopology in
lemma shift_le (ht : 0 < t)
    (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    (hzero : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)
    (w : BoseWeight K L (X ⊕ Y)) :
    (T.shift z).press P t (BoseWeight.shift (fun y => Signal.map P.map (z y)) w) ≤
      T.press P t w := by
  let : UniformSpace K := ⊥
  have : DiscreteUniformity K := ⟨rfl⟩
  refine shift_cost P T z ht htap fun l p => ?_
  have hzero' : ∀ y l, MvPolynomial.constantCoeff (Signal.map P.map (z y) l) = 0 := by
    simp [Signal.map_apply, hzero]
  have h := Signal.hasSubst_shiftVar hzero' l
  let f := (substAlgHom (R := K) h).toRingHom
  have hf : ⇑f = subst (fun i =>
      (↑(Signal.shiftVar (fun y => Signal.map P.map (z y)) i l) : MvPowerSeries (X ⊕ Y) K)) :=
    funext (substAlgHom_apply h)
  rw [BoseWeight.shift_apply, series_def P l (Signal.shift z p), Signal.map_shift,
    ← Signal.subst_shiftVar, ← hf, ← map_mul]
  refine HasShift.of_continuous f ?_ ?_ ?_ _
  · rw [hf]; exact continuous_subst h
  · intro q
    rw [hf]
    exact SeriesBlocks.subst_rename_of_eq Sum.inl h (fun x => MvPolynomial.coe_X _) _
  · intro y
    rw [hf, subst_X h]
    simp [Signal.shiftVar, Signal.var_apply, Signal.rename_apply, series_def, rename_coe]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Kernel.lean -/
section

/- # Specializing the comparison lemma

The same-label kernel comparison, and repetition
(the identity kernel has only one possible source total). -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

variable {K L X I Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v)

section
variable (a : Graded K L X I) (b : Graded K L Y J)
    {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
    (U : L → Deg X I → Deg Y J → R)
    (hl : b.label.center ≤ a.label.center)
    (hp : (a.label.center.prod (a.degreeView.prod b.degreeView)).Pure
      (fun z => U z.1 z.2.1 z.2.2))
    (hfin : ∀ l e, (Function.support (fun d => a.coeff l d * φ (U l d e))).Finite)
    (hcoeff : ∀ l e, b.coeff l e = ∑ᶠ d, a.coeff l d * φ (U l d e))
    {η : ℝ}
    (hscore : ∀ l d e, a.coeff l d * φ (U l d e) ≠ 0 → b.score e ≤ a.score d + η)

open scoped Classical in
private noncomputable def simple : Transform v a b η R Unit where
  φ := φ
  hv := hv
  f := id
  B := a.label.center
  hf := le_rfl
  s := 0
  g := fun _ => ()
  hl := hl.trans le_sup_left
  U := fun l d e _ => U l d e
  hp := by
    exact hp.pull (f := fun z : L × Deg X I × Deg Y J × Unit => (z.1, z.2.1, z.2.2.1))
      (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  hfin := fun l e _ => hfin l e
  hcoeff l e j := by
    rw [ite_eq_left (Subsingleton.elim ..), hcoeff, finsum_eq_single _ (⟨l, rfl⟩ : {l' // id l' = l})]
    exact fun x h => (h (Subtype.ext x.property)).elim
  hscore := fun l d e _ => hscore l d e

include hv hl hp hfin hcoeff hscore in
theorem pressure_kernel [Finite L] : b.pressure p ≤ a.pressure p + η :=
  (simple a b φ hv U hl hp hfin hcoeff hscore).pressure p

end

/- Passing to multiples of the sector length and total degree. -/
theorem repeat_rate [Finite L] (a : Graded K L X I)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {e} (h : a.sector n e ≠ 0) :
    a.sector (m * n) (m • e) ≠ 0 ∧ a.rate p n e ≤ a.rate p (m * n) (m • e) := by
  classical
  let φ := Nat.castRingHom K
  let U (_ : L) (d d' : Deg X I) : ℕ := if d = d' then 1 else 0
  have off (l d d') (hne : d ≠ d') : a.coeff l d * φ (U l d d') = 0 := by simp [U, hne]
  have supp (l d d') (h : a.coeff l d * φ (U l d d') ≠ 0) : d = d' :=
    by_contra fun hne => h (off _ _ _ hne)
  let T : Transform v a a 0 ℕ Unit :=
    simple a a φ (fun _ => p.ultra.apply_natCast_le_one (by simp) (by simp)) U le_rfl
      (View.pure_eq a.degreeView_separates (fun _ _ _ h => h.2.1) (fun _ _ _ h => h.2.2))
      (fun l d' => (Set.finite_singleton d').subset fun d h => supp _ _ _ h)
      (fun l d' => by rw [finsum_eq_single _ d' (fun d => off l d d')]; simp [U])
      (fun l d d' h => by rw [supp _ _ _ h, add_zero])
  have ht : ∀ d, T.Live m n e d → d ∈ ({m • e} : Finset (Deg X I)) := by
    rintro d ⟨z, x, h⟩
    exact Finset.mem_singleton.mpr (x.2.sum_eq.symm.trans <|
      (Finset.sum_congr rfl (fun i _ => supp _ _ _ (h i))).trans (T.sum_deg z))
  obtain ⟨_, hp⟩ := T.pick p
  simpa using hp hm hn h _ (Finset.singleton_nonempty _) ht

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Presentation.lean -/
section

/- # Reindexing, labels and faces

These comparisons can be made directly on sectors. We include the
degenerate case of finite arrays (no degree legs). -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

/- Equivalence on words induced by an additive equivalence. -/
def Word.congr {D D' : Type*} [AddCommMonoid D] [AddCommMonoid D']
    (g : D ≃+ D') (n : ℕ) (d : D) : Word n d ≃ Word n (g d) where
  toFun w := ⟨fun i => g (w i), by rw [← map_sum, w.sum_eq]⟩
  invFun w := ⟨fun i => g.symm (w i), by rw [← map_sum, w.sum_eq, g.symm_apply_apply]⟩
  left_inv _ := Word.ext fun _ => g.symm_apply_apply _
  right_inv _ := Word.ext fun _ => g.apply_symm_apply _

variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L] [Finite L'] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (b : Graded K L' Y J)

/- For comparing different presentations. -/
theorem pressure_eq_of_cost_eq
    (g : Deg X I ≃ Deg Y J)
    (hc : ∀ n d, a.cost p n d = b.cost p n (g d))
    (hs : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p := by
  simp only [pressure, ne_eq, ← a.cost_eq_bot p, ← b.cost_eq_bot p, rate, hc, hs]
  exact iSup_congr fun _ => iSup_congr fun _ => by rw [← g.iSup_comp]

theorem pressure_reindex
    (f : L ≃ L') (g : Deg X I ≃+ Deg Y J)
    (hl : a.label.center = b.label.center.comap f)
    (hg : a.degreeView = b.degreeView.comap g)
    (hcoeff : ∀ l d, a.coeff l d = b.coeff (f l) (g d))
    (hscore : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p := by
  refine pressure_eq_of_cost_eq p a b g.toEquiv (fun n d => ?_) hscore
  refine p.cost_equiv (.prodCongr (.piCongrRight fun _ => f) (Word.congr g n d)) ?_ ?_
  · rw [sectorView, sectorView, hl, hg]
    rfl
  · intro x
    simp only [sector, hcoeff]
    rfl

theorem pressure_label (B : View Plane L) (h : B.center ≤ a.label.center) :
    ({ a with label := B }).pressure p ≤ a.pressure p := by
  exact pressure_le_of_cost_le rfl fun n _ _ =>
    p.cost_mono (View.prod_mono (View.pow_mono h n) le_rfl) _

theorem pressure_face
    (w : Deg X I →+ ℝ) (hw : ∀ l d, a.coeff l d ≠ 0 → 0 ≤ w d) :
    ({ a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }).pressure p
      ≤ a.pressure p := by
  let b := { a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }
  refine pressure_le_of_cost_le (a := b) rfl (fun n _ d => ?_)
  have hs : b.sector n d = if w d = 0 then a.sector n d else 0 := by
    funext x
    simp only [sector, b, Finset.prod_ite_zero, ite_apply, Pi.zero_apply]
    by_cases h : ∏ i, a.coeff (x.1 i) (x.2 i) = 0
    · simp [h]
    have := Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
      hw _ _ (Finset.prod_ne_zero_iff.mp h i hi))
    rw [← map_sum, x.2.sum_eq] at this
    split
    · rename_i h
      rw [ite_eq_left (this.mpr h)]
    · rename_i h
      rw [ite_eq_right (mt this.mp h)]
  rw [cost, cost, hs]
  split
  · exact le_rfl
  · rw [p.cost_zero]
    exact bot_le

theorem cost_finite [Subsingleton (Deg X I)] (n : ℕ) (d : Deg X I) :
    a.cost p n d = n • p.cost a.label.center (fun l => a.coeff l 0) := by
  let : Unique (Word n d) :=
    ⟨⟨⟨fun _ => 0, Subsingleton.elim ..⟩⟩, fun _ => Word.ext fun _ => Subsingleton.elim ..⟩
  rw [← p.cost_tpow]
  refine p.cost_equiv (.prodUnique _ _) ?_ ?_
  · refine View.ext fun s x y => ?_
    exact ⟨fun h => ⟨h, fun i => by rw [Subsingleton.elim x.2 y.2]; exact a.degreeView.refl _ _⟩,
      fun h => h.1⟩
  · intro x
    exact Finset.prod_congr rfl fun i _ => congrArg _ (Subsingleton.elim ..)

theorem pressure_finite [Subsingleton (Deg X I)] (h : a.coeff ≠ 0) :
    a.pressure p = ((p.cost a.label.center (fun l => a.coeff l 0)).unbotD 0 : ℝ) := by
  cases hc : p.cost a.label.center (fun l => a.coeff l 0) with
  | bot =>
    have hz := (p.cost_eq_bot_of_separates (View.separates_center _)).mp hc
    exfalso
    apply h
    funext l d
    rw [Subsingleton.elim d 0]
    exact congrFun hz l
  | coe x =>
    rw [WithBot.unbotD_coe]
    apply le_antisymm
    · refine pressure_le _ fun n hn d _ => ?_
      rw [Subsingleton.elim d 0, rate, cost_finite, hc, ← WithBot.coe_nsmul,
        WithBot.unbotD_coe, nsmul_eq_mul, map_zero, add_zero, mul_div_cancel_left₀]
      exact_mod_cast hn.ne'
    · apply a.le_pressure p Nat.zero_lt_one (d := 0)
      simp [cost_finite, hc]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Product.lean -/
section

/- # Pressure adds under tensor products

For the lower bound each side can use powers of different lengths. To
synchronize them we use repetition from the kernel argument. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L] [Finite L'] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (b : Graded K L' Y J)

omit [Finite L] [Finite L'] in
private theorem split_view :
    (a.prod b).degreeView = (a.degreeView.prod b.degreeView).comap split := by
  refine View.ext fun s u v => ?_
  rw [degreeView_rel, Sum.forall, Sum.forall, and_and_and_comm]
  rfl

theorem cost_prod (n : ℕ) (d : Deg (X ⊕ Y) (I ⊕ J)) :
    (a.prod b).cost p n d = a.cost p n (split d).1 + b.cost p n (split d).2 := by
  unfold cost
  rw [← p.cost_tmul]
  refine p.cost_equiv ((Equiv.prodCongr (.arrowProdEquivProdArrow ..)
    ((Word.congr split n d).trans (Word.prodEquiv ..))).trans (.prodProdProdComm ..)) ?_ ?_
  · unfold sectorView
    rw [split_view, show (a.prod b).label = a.label.prod b.label from rfl, View.center_prod]
    refine View.ext fun s u v => ?_
    simp only [View.rel_comap, View.rel_pow, View.rel_prod, forall_and]
    rw [and_and_and_comm]
    rfl
  · intro x
    simp only [tmul, sector, ← Finset.prod_mul_distrib]
    rfl

/- Nonvanishing and rate of a product sector. -/
private theorem sector_prod (n : ℕ) (hn : 0 < n) (d : Deg (X ⊕ Y) (I ⊕ J)) :
    ((a.prod b).sector n d ≠ 0 ↔
     a.sector n (split d).1 ≠ 0 ∧ b.sector n (split d).2 ≠ 0) ∧
    ((a.prod b).sector n d ≠ 0 →
      (a.prod b).rate p n d = a.rate p n (split d).1 + b.rate p n (split d).2) := by
  have h := cost_prod p a b n d
  have iff : (a.prod b).sector n d ≠ 0 ↔
      a.sector n (split d).1 ≠ 0 ∧ b.sector n (split d).2 ≠ 0 := by
    simp only [ne_eq, ← cost_eq_bot _ p, h, WithBot.add_eq_bot, not_or]
  refine ⟨iff, fun hs => ?_⟩
  obtain ⟨ha, hb⟩ := iff.mp hs
  rw [cost_eq _ p hn hs, cost_eq _ p hn ha, cost_eq _ p hn hb,
    ← WithBot.coe_add, WithBot.coe_eq_coe, show (a.prod b).score d =
    a.score (split d).1 + b.score (split d).2 from rfl] at h
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
  linear_combination h

theorem pressure_prod : (a.prod b).pressure p = a.pressure p + b.pressure p := by
  apply le_antisymm
  · refine pressure_le _ (fun n hn d hs => ?_)
    have h := sector_prod p a b n hn d
    obtain ⟨ha, hb⟩ := h.1.mp hs
    rw [h.2 hs, EReal.coe_add]
    exact add_le_add (a.rate_le_pressure p hn ha) (b.rate_le_pressure p hn hb)
  · apply EReal.add_le_of_forall_lt
    intro x hx y hy
    obtain ⟨n, hn, d, ha, hax⟩ := a.lt_pressure_iff.mp hx
    obtain ⟨m, hm, e, hb, hby⟩ := b.lt_pressure_iff.mp hy
    obtain ⟨ha', hle⟩ := a.repeat_rate p hm hn ha
    have hrb := b.repeat_rate p hn hm hb
    rw [Nat.mul_comm] at hrb
    obtain ⟨f, hf⟩ := split.surjective (m • d, n • e)
    have h := sector_prod p a b _ (mul_pos hm hn) f
    rw [hf] at h
    have hs := h.1.mpr ⟨ha', hrb.1⟩
    refine le_trans ?_ ((a.prod b).rate_le_pressure p (mul_pos hm hn) hs)
    rw [h.2 hs, EReal.coe_add]
    exact add_le_add (hax.le.trans (EReal.coe_le_coe hle)) (hby.le.trans (EReal.coe_le_coe hrb.2))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Diagonal.lean -/
section

/- # Diagonal transformations

To pay for a diagonal transformation on the degree legs that needn't be
integral, we take a tensor product with a pure factor on a second set of
degree legs and select the diagonal. On those legs we have a layout at each
fixed total, so the pure factor can be priced by its most expensive entry. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)

/- Multiply by a second tensor, using local recovery of matching labels. -/
theorem cost_diag {X Y : Type} [Finite X] [Finite Y] {V : View Plane X} {W : View Plane Y}
    (f : X → Y) (hf : W.comap f ≤ V) (hW : W.Separates)
    (T : X → K) (U : Y → K) :
    p.cost V (fun x => T x * U (f x)) ≤ p.cost V T + p.cost W U := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let R := (⊥ : Subring K)
  let D (z : X × Y) : R := if f z.1 = z.2 then 1 else 0
  have hp : (V.prod W).Pure D :=
    View.pure_eq hW (fun _ _ _ h => hf h.1) le_sup_right
  have he : (fun x => T x * U (f x)) = View.push Prod.fst (fun z => tmul T U z * D z) := by
    funext x
    rw [View.push_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp [D, tmul, apply_ite (fun x : R => (x : K))]
  rw [← p.cost_tmul, he]
  exact le_trans (p.cost_push _ _ le_sup_left) (p.cost_mul p.toFlexPrice.integral_bot _ hp)

/- Upper bound on the cost of a pure tensor via entrywise bounds. -/
private theorem cost_pure {X : Type} [Finite X] {L : Layout Plane X} {T : X → K}
    (hp : L.view.Pure T)
    (r : ℝ) (hv : ∀ x, T x ≠ 0 → Real.log (v (T x)) ≤ r) :
    p.cost L.view T ≤ ↑r := by
  classical
  rcases isEmpty_or_nonempty X with h | h
  · rw [Subsingleton.elim T 0, p.cost_zero]
    exact bot_le
  let := Fintype.ofFinite X
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image _ (fun x => v (T x)) Finset.univ_nonempty
  rw [p.cost_view, p.val_pure hp x (fun y => hx y (Finset.mem_univ y)), logBot]
  split
  · exact bot_le
  · rename_i h
    exact WithBot.coe_le_coe.mpr (hv x (mt v.eq_zero.mpr h))

variable {L X I Y J : Type} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]

theorem pressure_diagonal
    (a : Graded K L X I) (b : Graded K L Y J)
    (r : Deg Y J ≃+ Deg X I)
    (u : Deg X I → K)
    (hu : a.degreeView.Pure u)
    (hr : b.degreeView = a.degreeView.comap r)
    (hl : b.label.center ≤ a.label.center)
    (hcoeff : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
    {η : ℝ}
    (hscore : ∀ e, u (r e) ≠ 0 →
      b.score e + Real.log (v (u (r e))) ≤ a.score (r e) + η) :
    b.pressure p ≤ a.pressure p + η := by
  refine pressure_le _ (fun n hn e hb => ?_)
  let E := Equiv.prodCongr (Equiv.refl (Fin n → L)) (Word.congr r n e)
  let T := a.sector n (r e) ∘ E
  let U (w : Word n e) := ∏ i, u (r (w i))
  have ht : p.cost (b.sectorView n e) T ≤ a.cost p n (r e) := by
    rw [cost, ← p.cost_comap_equiv _ E]
    refine p.cost_mono ?_ _
    unfold sectorView
    rw [hr]
    exact fun _ _ _ h => ⟨fun i => hl (h.1 i), h.2⟩
  have hu' : p.cost (b.wordLayout n e).view U ≤ ↑(a.score (r e) + n * η - b.score e) := by
    apply cost_pure
    · rw [b.view_wordLayout, hr]
      exact View.pure_prod (fun i _ =>
        hu.pull (f := fun w : Word n e => r (w i)) (fun _ _ _ h => h i))
    · intro w hw
      have hne := Finset.prod_ne_zero_iff.mp hw
      have hs := Finset.sum_le_sum (fun i hi => hscore (w i) (hne i hi))
      unfold U
      rw [le_sub_iff_add_le', map_prod,
        Real.log_prod (fun i hi => v.eq_zero.not.mpr (hne i hi))]
      simpa only [Finset.sum_add_distrib, ← map_sum, w.sum_eq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] using hs
  have hc : b.cost p n e ≤ a.cost p n (r e) + ↑(a.score (r e) + n * η - b.score e) := by
    have he : b.sector n e = fun x => T x * U x.2 := by
      funext x
      simp only [sector, hcoeff, Finset.prod_mul_distrib]
      rfl
    rw [cost, he]
    refine le_trans ?_ (add_le_add ht hu')
    exact cost_diag p Prod.snd (by rw [b.sectorView_eq]; exact le_sup_right)
      (Layout.separates_view _) T U
  rw [b.cost_eq p hn hb] at hc
  rw [← EReal.sub_le_iff_le_add (by simp) (by simp), ← EReal.coe_sub]
  apply a.le_pressure p hn (d := r e)
  refine (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (le_trans ?_ hc)
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_of_eq (by ring)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Placement.lean -/
section

/- # Placement of degree legs

Joint convexity and translation invariance follow sectorwise. Keep
placements of classical label information fixed. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K S L X I : Type} [Finite X] [Finite I]

/- As in `sectorView`, temporarily with abstract sites. -/
private def placed (V : View S L) (r : X → S) (t : I → S) (n : ℕ) (d : Deg X I) :
    View S ((Fin n → L) × Word n d) :=
  let loc (J : Type) [Finite J] (a : J → S) : View S (J →₀ ℕ) :=
    (View.pi (fun j => View.atom (a j) ℕ)).comap (fun f => f)
  (V.pow n).prod ((((loc X r).prod (loc I t)).pow n).comap Word.val)

private theorem placed_map (V : View S L) (r : X → S) (t : I → S) (n : ℕ) (d : Deg X I)
    (a : Graded K L X I) (f : S → Plane) (hV : V.map f = a.label.center)
    (hr : ∀ x, f (r x) = a.row x) (ht : ∀ i, f (t i) = a.tap i) :
    (placed V r t n d).map f = a.sectorView n d := by
  simp only [placed, sectorView, degreeView, View.map_prod, View.map_pow, ← View.comap_map,
    View.map_pi, View.map_atom, hr, ht, hV]

variable [Finite L] [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)

theorem pressure_translate [Subsingleton L] (a : Graded K L X I) (c : Plane) :
    ({ a with row := fun x => a.row x + c, tap := fun i => a.tap i + c }).pressure p =
      a.pressure p := by
  refine pressure_eq_of_cost_eq p _ _ (.refl _) (fun n d => ?_) (fun _ => rfl)
  rw [cost, ← placed_map a.label.center a.row a.tap _ _ _ (· + c), p.cost_translation]
  · rfl
  · refine View.ext fun s x y => ?_
    rw [Subsingleton.elim x y]
    exact iff_of_true (View.refl ..) (View.refl ..)
  · exact fun _ => rfl
  · exact fun _ => rfl

theorem pressure_convex (a b c : Graded K L X I)
    (hc₁ : c.coeff = a.coeff)
    (hc₂ : c.coeff = b.coeff)
    (hl₁ : c.label = a.label)
    (hl₂ : c.label = b.label)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (hr : ∀ x, c.row x = s • a.row x + t • b.row x)
    (ha : ∀ i, c.tap i = s • a.tap i + t • b.tap i)
    (hscore : ∀ d, c.score d ≤ s * a.score d + t * b.score d) :
    c.pressure p ≤ s * a.pressure p + t * b.pressure p := by
  refine pressure_le _ (fun n hn d h => ?_)
  have he₁ : c.sector n d = a.sector n d := by funext _; simp only [sector, hc₁]
  have he₂ : c.sector n d = b.sector n d := by funext _; simp only [sector, hc₂]
  let V := placed (c.label.center.map (fun z => (z, z))) (fun x => (a.row x, b.row x))
    (fun i => (a.tap i, b.tap i)) n d
  have hV₁ : V.map Prod.fst = a.sectorView n d :=
    placed_map _ _ _ _ _ _ _ (by rw [View.map_map, hl₁]; exact View.map_id _)
      (fun _ => rfl) (fun _ => rfl)
  have hV₂ : V.map Prod.snd = b.sectorView n d :=
    placed_map _ _ _ _ _ _ _ (by rw [View.map_map, hl₂]; exact View.map_id _)
      (fun _ => rfl) (fun _ => rfl)
  have hV : V.map (s • Prod.fst + t • Prod.snd) = c.sectorView n d := by
    refine placed_map _ _ _ _ _ _ _ ?_ (fun x => (hr x).symm) (fun i => (ha i).symm)
    rw [View.map_map]
    simp only [Function.comp_def, Pi.add_apply, Pi.smul_apply, ← add_smul, hst, one_smul]
    exact View.map_id _
  have hrate : c.rate p n d ≤ s * a.rate p n d + t * b.rate p n d := by
    rw [rate, rate, rate, cost, cost, cost, ← he₁, ← he₂, ← hV₁, ← hV₂, ← hV,
      ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_add, mul_add, add_add_add_comm (s * _)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add ((p.convexOn_cost V _).2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst)
      (hscore d)
  refine (EReal.coe_le_coe hrate).trans ?_
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (a.rate_le_pressure p hn (he₁ ▸ h)) (by exact_mod_cast hs))
    (mul_le_mul_of_nonneg_left (b.rate_le_pressure p hn (he₂ ▸ h)) (by exact_mod_cast ht))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Geometric.lean -/
section

/- # Word partition sums

Stars-and-bars, and the sharp growth exponent in copy length of the cardinalities
with geometric weights. This is for evaluating the single-wire pressure. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word

open Real Filter
open scoped Topology

variable {n : ℕ}

theorem card (n d : ℕ) :
    Nat.card (Word n d) = (n + d - 1).choose d := by
  let s := (Finset.univ : Finset (Fin n))
  let e : Word n d ≃ (s.finsuppAntidiag d) :=
    { toFun w := ⟨Finsupp.equivFunOnFinite.symm w.val, by
        simp [Finset.mem_finsuppAntidiag, s]⟩
      invFun f := ⟨f.val, (Finset.mem_finsuppAntidiag.mp f.property).1⟩
      left_inv _ := ext fun i => by simp
      right_inv _ := Subtype.ext (Finsupp.ext fun i => by simp) }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp [s]

theorem card_pos (hn : 0 < n) (d : ℕ) : 0 < Nat.card (Word n d) := by
  rw [card]
  exact Nat.choose_pos (by omega)

theorem hasSum_card (hn : 0 < n) {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) :
    HasSum (fun d : ℕ => Nat.card (Word n d) * q ^ d) ((1 / (1 - q)) ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp_rw [card, show ∀ d, m.succ + d - 1 = d + m from by omega, Nat.choose_symm_add]
  rw [div_pow, one_pow]
  exact hasSum_choose_mul_geometric_of_norm_lt_one m (by rwa [norm_of_nonneg hq₀])

theorem card_weight_le (hn : 0 < n) {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) (d : ℕ) :
    Nat.card (Word n d) * q ^ d ≤ (1 / (1 - q)) ^ n :=
  le_hasSum (hasSum_card hn hq₀ hq) d (fun _ _ => by positivity)

/- Any uniform exponential bound on sector weights bounds the partition function at
length 1. Instead of a concentration argument at `q`, sum at `x < q` (geometric damping),
then pass to the limit. -/
theorem sharp_card_weight {q B : ℝ} (hq₀ : 0 < q) (hq : q < 1) (hB : 0 < B)
    (h : ∀ n, 0 < n → ∀ d : ℕ, Nat.card (Word n d) * q ^ d ≤ B ^ n) :
    1 / (1 - q) ≤ B := by
  have hid : Tendsto (fun x => x) (𝓝[<] q) (𝓝 q) := tendsto_id'.mpr nhdsWithin_le_nhds
  apply le_of_tendsto (tendsto_const_nhds.div (tendsto_const_nhds.sub hid)
    (sub_ne_zero.mpr hq.ne'))
  filter_upwards [Ioo_mem_nhdsLT hq₀] with x ⟨hx₀, hx⟩
  by_contra! hlt
  obtain ⟨m, _, hm⟩ := exists_nat_pow_near (le_max_left 1 (1 - x / q)⁻¹)
    ((one_lt_div₀ hB).mpr hlt)
  rw [div_pow, lt_div_iff₀' (by positivity)] at hm
  refine hm.not_ge (le_trans (b := B ^ (m + 1) * (1 - x / q)⁻¹) ?_ ?_)
  · have hn : 0 < m + 1 := Nat.succ_pos m
    have hs := hasSum_geometric_of_lt_one (by positivity) ((div_lt_one hq₀).mpr hx)
    refine hasSum_le (fun d => ?_) (hasSum_card hn hx₀.le (hx.trans hq)) (hs.mul_left _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h _ hn d) (by positivity))
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hq₀.ne']
  · exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)

/- The least upper bound of word rates with dimension cost `r ≥ 0` and score per degree
`b < 0`. -/
theorem wire_le_iff {r b z : ℝ} (hr : 0 ≤ r) (hb : b < 0) :
    r * log (1 / (1 - exp (b / r))) ≤ z ↔
    ∀ n, 0 < n → ∀ d : ℕ, (r * log (Nat.card (Word n d)) + b * d) / n ≤ z := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [zero_mul, zero_add]
    constructor
    · exact fun h _ _ _ => le_trans (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hb.le (by positivity)) (by positivity)) h
    · intro h
      simpa using h 1 Nat.zero_lt_one 0
  have hq := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hb hr)
  have hpos : 0 < 1 / (1 - exp (b / r)) := one_div_pos.mpr (sub_pos.mpr hq)
  rw [← le_div_iff₀' hr, log_le_iff_le_exp hpos]
  have key (n) (hn : 0 < n) (d : ℕ) :
      (r * log (Nat.card (Word n d)) + b * d) / n ≤ z ↔
      Nat.card (Word n d) * exp (b / r) ^ d ≤ exp (z / r) ^ n := by
    have := card_pos hn d
    rw [← exp_nat_mul _ n, ← log_le_iff_le_exp (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_exp]
    field_simp
  constructor
  · exact fun h n hn d => (key n hn d).mpr <| le_trans
      (card_weight_le hn (exp_pos _).le hq d) (pow_le_pow_left₀ hpos.le h n)
  · exact fun h => sharp_card_weight (exp_pos _) hq (exp_pos _)
      (fun n hn d => (key n hn d).mp (h n hn d))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Sector/Wire.lean -/
section

/- # The one-row one-tap system

Evaluate via the geometric partition sum. Each contributing sector
is exactly a shared word-label between the two sites. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (x : X) (i : I)

private noncomputable def diag : ℕ →+ Deg X I :=
  (Finsupp.singleAddHom x).prod (Finsupp.singleAddHom i)

private theorem diag_fst (k : ℕ) : (diag x i k).1 x = k := Finsupp.single_eq_same
private theorem diag_snd (k : ℕ) : (diag x i k).2 i = k := Finsupp.single_eq_same

variable [Subsingleton X] [Subsingleton I] [Subsingleton L] [Nonempty L]
    (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)

include hcoeff

omit [Subsingleton L] [Nonempty L] in
private theorem on_diag {n : ℕ} {d : Deg X I} {z}
    (h : a.sector n d z ≠ 0) :
    (∀ j, diag x i ((z.2 j).1 x) = z.2 j) ∧
    diag x i (∑ j, (z.2 j).1 x) = d := by
  have hd (j) : diag x i ((z.2 j).1 x) = z.2 j := by
    have ne := Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ j)
    rw [hcoeff] at ne
    refine Prod.ext (Finsupp.ext (fun y => ?_)) (Finsupp.ext (fun l => ?_))
    · rw [Subsingleton.elim y x, diag_fst]
    · rw [Subsingleton.elim l i, diag_snd]
      exact by_contra fun h => ne (ite_eq_right h)
  exact ⟨hd, by simp [map_sum, hd]⟩

private theorem cost_wire {n : ℕ} (hn : 0 < n) (k : ℕ) :
    a.cost p n (diag x i k) = ↑(‖a.tap i - a.row x‖ * Real.log (Nat.card (Word n k))) := by
  classical
  let F (u : Word n k) : (Fin n → L) × Word n (diag x i k) :=
    (fun _ => Classical.ofNonempty, ⟨fun j => diag x i (u j), by rw [← map_sum, u.sum_eq]⟩)
  have fx (u) (j) : ((F u).2 j).1 x = u j := diag_fst x i _
  have fi (u) (j) : ((F u).2 j).2 i = u j := diag_snd x i _
  have inj : Function.Injective F :=
    fun u w h => Word.ext (fun j => by rw [← fx u, ← fx w, h])
  have he : a.sector n (diag x i k) = View.push F 1 := by
    funext z
    by_cases hr : z ∈ Set.range F
    · obtain ⟨u, rfl⟩ := hr
      rw [View.push_injective _ inj]
      simp [sector, hcoeff, fx, fi]
    · rw [View.push_of_notMem _ _ hr]
      by_contra hz
      obtain ⟨hd, ht⟩ := on_diag a x i hcoeff hz
      have hk : ∑ j, (z.2 j).1 x = k := by rw [← diag_fst x i (∑ j, (z.2 j).1 x), ht, diag_fst]
      exact hr ⟨⟨_, hk⟩, Prod.ext (Subsingleton.elim ..) (Word.ext hd)⟩
  have hv : (a.sectorView n (diag x i k)).comap F = View.copies {a.tap i, a.row x} id := by
    refine View.ext fun s u w => ?_
    rw [View.rel_copies, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h hmem
      apply Word.ext
      intro j
      rcases hmem with ht | hr
      · exact (fi _ _).symm.trans (((h.2 j).2 i ht).trans (fi _ _))
      · exact (fx _ _).symm.trans (((h.2 j).1 x hr).trans (fx _ _))
    · intro h
      change (_ → u = w) at h
      refine ⟨fun _ => View.refl .., fun _ => ⟨fun y he => ?_, fun l he => ?_⟩⟩
      · rw [Subsingleton.elim y x] at he
        rw [h (.inr he)]
      · rw [Subsingleton.elim l i] at he
        rw [h (.inl he)]
  have : Nonempty (Word n k) := (Nat.card_pos_iff.mp (Word.card_pos hn k)).1
  rw [cost, he, ← p.cost_comap, hv, p.cost_copies (by simp), Flat.Cap.width_pair, dist_eq_norm]

theorem pressure_wire {b : ℝ} (hb : b < 0)
    (hscore : ∀ d : Deg X I, d.1 x = d.2 i → a.score d = b * d.1 x) :
    a.pressure p =
      (‖a.tap i - a.row x‖ * Real.log (1 / (1 - Real.exp (b / ‖a.tap i - a.row x‖))) : ℝ) := by
  let r := ‖a.tap i - a.row x‖
  have hr : 0 ≤ r := norm_nonneg _
  have rate_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
      a.rate p n (diag x i k) = (r * Real.log (Nat.card (Word n k)) + b * k) / n := by
    rw [rate, cost_wire p a x i hcoeff hn, WithBot.unbotD_coe,
      hscore _ (by rw [diag_fst, diag_snd]), diag_fst]
  apply le_antisymm
  · refine pressure_le _ (fun n hn d hs => ?_)
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hs
    rw [← (on_diag a x i hcoeff hz).2, rate_eq hn]
    exact EReal.coe_le_coe ((Word.wire_le_iff hr hb).mp le_rfl n hn _)
  · by_contra! h
    obtain ⟨z, hz, hz'⟩ := EReal.exists_between_coe_real h
    refine hz'.not_ge (EReal.coe_le_coe ((Word.wire_le_iff hr hb).mpr (fun n hn k => ?_)))
    rw [← rate_eq hn, ← EReal.coe_le_coe_iff]
    refine (a.rate_le_pressure p hn ?_).trans hz.le
    rw [ne_eq, ← a.cost_eq_bot p, cost_wire p a x i hcoeff hn]
    exact WithBot.coe_ne_bot

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/ProofInsertion.lean -/
section

/- # Abstract insertion bound

We add a family of taps, all of one form, to a full regular
model, preserving regularity. After extrusion by a list of
shifts, we can instead add the family with all translates,
paying the same increment. By the scalar formula this increment
is bounded by the Bose integral of the excess over taps already
available for that form in the extruded model (under suitable
conditions on intercepts).

The intended application: we want excess only over some existing
read, which need not be by taps and need not be convex. We extrude
in order to convexify: the existing read plus the sum of hinges
will be majorized by a convex tap profile in the extruded model.
The excess over those taps is bounded by the one we wanted. -/

section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup

variable {R K L X Y I J D : Type} [CommRing R] [Field K]
  [Fintype Y] [Finite I] [Finite J] [Nonempty J] [Finite D] [Nonempty D]
  (S : Setup R K) {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
  (hreg : Regular r a A) (hf : Full r a A)
  (B : Y → R) {b : J → Pair} (hb : Regular r b (fun _ => B))
  {g : PL} (h0 : env b 0 < g 0)
  {l : List Pair} (hl : ∀ d ∈ l, d.b < 0)
  {v : D → Pair} {c : Pair} (hv : TopTap v c)
  (he : g + hinges l ≤ env v)
  (htap : ∀ i, (model r (boxed a l) (fun ix => A ix.1)).Taps
    (Signal.lin B Signal.var) (v i))

include hreg hf hb h0 hl hv he htap

lemma cost_insertion :
    S.cost r (Sum.elim a b) (Sum.elim A (fun _ => B)) ≤
      S.cost r a A + (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  -- Extrude both models. Both costs go up by the same amount.
  have hf' : Full r (Sum.elim a b) (Sum.elim A (fun _ => B)) := by
    intro y
    obtain ⟨i, hi, hi'⟩ := hf y
    exact ⟨.inl i, hi, hi'⟩
  rw [← (EReal.addLECancellable_coe
      (Fintype.card Y * ∫ p, hinges l p ∂bose S.t)).add_le_add_iff_right, add_right_comm (S.cost r a A),
    ← S.cost_boxed _ _ _ hreg hf hl, ← S.cost_boxed _ _ _ (hreg.join hb) hf' hl]
  -- In the extruded system apply the scalar increment bound.
  have hb' (i) : Below (boxed b l i) c := by
    have h : env (boxed b l) 0 < env v 0 := by
      rw [env_boxed]
      exact (add_lt_add_left h0 (hinges l 0)).trans_le (he 0)
    have hi := (le_env (boxed b l) i 0).trans_lt h
    have hc := hv.near.self_of_nhds
    simp only [PL.sub_apply, Pair.pl_apply, Pair.apply_zero, sub_eq_zero] at hi hc
    exact .inr (hi.trans_eq hc)
  have hs := S.le_add_excess _ _ 1 (boxed b l) hv hb' htap
  rw [model_addTaps _ _ _ _ (fun _ => B)] at hs
  refine le_trans ?_ (hs.trans ?_)
  · -- The family of extruded taps of the joint model
    -- is just the union after extruding separately.
    apply S.cost_mono_reindex
    rintro ⟨(i | j), x⟩
    · exact ⟨.inl (i, x), rfl, rfl⟩
    · exact ⟨.inr (j, x), rfl, rfl⟩
  · -- Compare the excesses, using domination of the
    -- would-be read (plus hinges) by the tap envelope.
    refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
    refine integral_mono_of_nonneg (.of_forall (fun _ => posPart_nonneg _))
      (PL.integrable_excess h0 S.t) (.of_forall fun p => ?_)
    simp only [env_boxed, PL.add_apply]
    refine max_le_max ?_ le_rfl
    exact (sub_le_sub_left (he p) _).trans_eq (add_sub_add_right_eq_sub _ _ _)

/- Transfer to actual systems: if all taps and rows of the model
are available on substitution, bound the actual increment. -/
lemma insertion [Finite L] [Finite X] (T : Bose R L X)
    (z : Y → Signal R L X) (w : BoseWeight K L X)
    (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    (T.addTaps b (fun _ => Signal.lin B z)).press S.P S.t w ≤
      T.press S.P S.t w + (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  have hc : AddLECancellable (S.cost r a A) := by
    obtain ⟨_, h⟩ := S.exists_cost hreg
    rw [h]
    exact EReal.addLECancellable_coe _
  rw [← hc.add_le_add_iff_right, add_right_comm (T.press S.P S.t w), add_assoc]
  exact (S.increment r a A b (fun _ => B) T z w hr ha).trans
    (add_le_add_right (S.cost_insertion hreg hf B hb h0 hl hv he htap) _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Mask/ProofPath.lean -/
section

/- # Modeling a read

Suppose each of finitely many paths reads the same signal as a sum
of tapped summands; the summands are taken from a single finite
pool. We turn this data into a regular linear model. Each path is
assigned a pivot, namely the summand with lowest intercept, and
the model taps at this pivot placement the relation comparing
the path with a common reference path. For regularity we choose
the path with best pivot intercept as reference.

After extruding by all differences of summand placements with
negative intercept, each path gives a genuine tap read on
a convexified profile, as needed to apply the abstract insertion
bound. This part uses a direct toggle trick in place of geometric
reasoning on slope jumps. -/

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]

/- ## Geometry of a common tap -/

private lemma differences [Finite Y] (r : Y → Pair) :
    ∃ l : List Pair, (∀ d ∈ l, d.b < 0) ∧
      ∀ y z, (r y).b < (r z).b → r y - r z ∈ l := by
  classical
  let := Fintype.ofFinite Y
  let f (i : Y × Y) := r i.1 - r i.2
  refine ⟨((Finset.univ.image f).filter (·.b < 0)).toList, ?_, ?_⟩
  · simp only [Finset.mem_toList, Finset.mem_filter]
    exact fun _ h => h.2
  · intro y z h
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_image, Pair.sub_b]
    exact ⟨⟨(y, z), Finset.mem_univ _, rfl⟩, sub_neg.mpr h⟩

private lemma mem_box {d : Pair} {l : List Pair} (h : d ∈ l) : d ∈ box l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with e | h
    · simpa [e] using box_cons_right (zero_box l) a
    · exact box_cons_left (ih h) _

private lemma below_of_le (r : Y → Pair) (hinj : Function.Injective (fun y => (r y).b))
    {x y} (h : (r x).b ≤ (r y).b) : Below (r x) (r y) :=
  h.eq_or_lt.imp (fun e => congrArg r (hinj e)) id

-- At any given momentum, apply the greedy shift to the summand
-- minimizing placement value (breaking ties by lowest intercept).
-- This placement is also available for every other summand in the
-- path: toggle just one shift.
private lemma common_at (r : Y → Pair) (hinj : Function.Injective (fun y => (r y).b))
    {l : List Pair} (hd : ∀ y z, (r y).b < (r z).b → r y - r z ∈ l)
    {s : Finset Y} (hs : s.Nonempty) (p : Plane) :
    ∃ y ∈ s, ∃ x ∈ box l, x p = hinges l p ∧
      ∀ z ∈ s, r y + x - r z ∈ box l := by
  obtain ⟨y, hy, hmin⟩ := s.exists_min_image (fun y => toLex (r y p, (r y).b)) hs
  obtain ⟨x, hx, he, ht⟩ := box_greedy l p
  refine ⟨y, hy, x, hx, he, fun z hz => ?_⟩
  obtain ⟨hv, htie⟩ := Prod.Lex.toLex_le_toLex'.mp (hmin z hz)
  rw [add_comm, add_sub_assoc]
  rcases lt_trichotomy (r y).b (r z).b with h | h | h
  · have h' := ht _ (hd y z h)
    rw [Pair.sub_apply, ite_eq_left (sub_nonpos.mpr hv)] at h'
    exact h'
  · obtain rfl := hinj h
    simpa
  · have h' := ht _ (hd z y h)
    have hpos : 0 < r z p - r y p :=
      sub_pos.mpr (hv.lt_of_ne (fun e => h.not_ge (htie e)))
    rw [Pair.sub_apply, ite_eq_right hpos.not_ge, neg_sub] at h'
    exact h'

-- Collect all common placements for all paths into a finite
-- envelope. Here d is the pivot map, i₀ the reference path.
private lemma common_taps [Finite Y] (r : Y → Pair)
    (hinj : Function.Injective (fun y => (r y).b))
    {s : I → Finset Y} {g : PL}
    (hg : ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p)
    (d : I → Y) (hmem : ∀ i, d i ∈ s i)
    (hmin : ∀ i, ∀ y ∈ s i, (r (d i)).b ≤ (r y).b)
    (i₀ : I) (hmax : ∀ i, (r (d i)).b ≤ (r (d i₀)).b) :
    ∃ (l : List Pair) (_ : ∀ a ∈ l, a.b < 0)
      (D : Type) (_ : Finite D) (_ : Nonempty D) (v : D → Pair),
      TopTap v (r (d i₀)) ∧ g + hinges l ≤ env v ∧
      ∀ k, ∃ i, ∀ y ∈ s i, v k - r y ∈ box l := by
  obtain ⟨l, hl, hd⟩ := differences r
  let D := {yx : Y × box l // ∃ i, ∀ y ∈ s i, r yx.1 + yx.2 - r y ∈ box l}
  let v (k : D) := r k.val.1 + k.val.2
  have hv (k) : ∃ i, ∀ y ∈ s i, v k - r y ∈ box l := k.prop
  have hc (y) (hy : y ∈ s i₀) : r (d i₀) + 0 - r y ∈ box l := by
    rw [add_zero]
    rcases below_of_le r hinj (hmin i₀ y hy) with e | h
    · rw [e, sub_self]
      exact zero_box l
    · exact mem_box (hd _ _ h)
  let k₀ : D := ⟨(d i₀, ⟨0, zero_box l⟩), i₀, hc⟩
  have : Nonempty D := ⟨k₀⟩
  refine ⟨l, hl, D, inferInstance, inferInstance, v, ⟨⟨k₀, add_zero _⟩, ?_⟩, ?_, hv⟩
  · intro k
    obtain ⟨i, hi⟩ := hv k
    simpa using (box_below hl (hi _ (hmem i))).add (below_of_le r hinj (hmax i))
  · intro p
    obtain ⟨i, hi⟩ := hg p
    obtain ⟨y, hy, x, hx, he, hall⟩ := common_at r hinj hd ⟨_, hmem i⟩ p
    apply le_trans _ (le_env v ⟨(y, ⟨x, hx⟩), i, hall⟩ p)
    change _ ≤ (r y + x) p
    rw [Pair.add_apply, he]
    exact add_le_add_left (hi y hy) _

/- ## Modeling by path relations -/

private noncomputable def coeff (s : Finset Y) : Y → R := by
  classical
  exact fun y => if y ∈ s then 1 else 0

private lemma coeff_out {s : Finset Y} {y : Y} (hy : y ∉ s) : coeff (R := R) s y = 0 :=
  ite_eq_right hy

section

variable [Fintype Y]

private lemma lin_coeff (s : Finset Y) (x : Y → Signal R L X) :
    Signal.lin (coeff s) x = ∑ y ∈ s, x y := by
  classical
  simp [Signal.lin, coeff, ite_smul]

private lemma lin_sub (A B : Y → R) (x : Y → Signal R L X) :
    Signal.lin (A - B) x = Signal.lin A x - Signal.lin B x := by
  simp [Signal.lin, sub_smul, Finset.sum_sub_distrib]

end

/- Tap insertion bound given a finite pool of summands reading
`z` on `g`, with distinct summand-placement intercepts. -/
lemma Setup.path_bound [Finite L] [Finite X] [Finite Y] [Finite I] [Finite J] [Nonempty J]
    (S : Setup R K) (T : Bose R L X)
    (w : BoseWeight K L X) (b : J → Pair) {z : Signal R L X} {g : PL}
    (h0 : env b 0 < g 0)
    (x : Y → Signal R L X) (r : Y → Pair)
    (hinj : Function.Injective (fun y => (r y).b))
    (hx : ∀ y, T.Taps (x y) (r y))
    (s : I → Finset Y) (hs : ∀ i, (s i).Nonempty)
    (hz : ∀ i, ∑ y ∈ s i, x y = z)
    (hg : ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p) :
    (T.addTaps b (fun _ => z)).press S.P S.t w ≤ T.press S.P S.t w +
      (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  let := Fintype.ofFinite Y
  -- Choose pivots d i and a best reference path i₀.
  obtain ⟨ig, hig⟩ := hg 0
  have : Nonempty I := ⟨ig⟩
  choose d hmem hmin using fun i =>
    (s i).exists_min_image (fun y => (r y).b) (hs i)
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (fun i => (r (d i)).b)
  -- Model taps the relation (reference path minus given path)
  -- at each pivot, and includes all coordinate taps.
  let B := coeff (R := R) (s i₀)
  let A := Sum.elim coord (fun i => B - coeff (s i))
  let a := Sum.elim r (fun i => r (d i))
  have hf : Full r a A := fun y => ⟨.inl y, rfl, rfl⟩
  have hreg : Regular r a A := by
    rintro (y | i) u hu
    · obtain rfl : u = y := of_not_not fun h => hu (coord_ne h)
      exact .refl _
    · apply below_of_le r hinj
      by_cases h : u ∈ s i
      · exact hmin i u h
      · have hm : u ∈ s i₀ := by
          by_contra hn
          exact hu (show coeff (s i₀) u - coeff (s i) u = (0 : R) by
            rw [coeff_out hn, coeff_out h, sub_zero])
        exact (hmax i).trans (hmin i₀ u hm)
  have hb : Regular r b (fun _ => B) := by
    intro j y hy
    have hm : y ∈ s i₀ := of_not_not fun h => hy (coeff_out h)
    have hj : (b j).b ≤ env b 0 := by simpa using le_env b j 0
    have hc : g 0 ≤ (r (d ig)).b := by simpa using hig _ (hmem ig)
    exact .inr ((hj.trans_lt h0).trans_le ((hc.trans (hmax ig)).trans (hmin i₀ y hm)))
  -- Actual system meets all model requests. The relations
  -- evaluate to zero.
  have hB : Signal.lin B x = z := (lin_coeff _ _).trans (hz _)
  have ha : ∀ j, T.Taps (Signal.lin (A j) x) (a j) := by
    rintro (y | i)
    · simpa [a, A] using hx y
    · simp only [A, Sum.elim_inr, lin_sub, hB, lin_coeff, hz, sub_self]
      exact .zero _
  -- After extrusion the model has the required taps.
  obtain ⟨l, hl, D, _, _, v, hv, he, hall⟩ :=
    common_taps r hinj hg d hmem hmin i₀ hmax
  rw [← hB]
  refine S.insertion hreg hf B hb h0 hl hv he ?_ T x w hx ha
  let M := model r (boxed a l) (fun ix => A ix.1)
  intro k
  obtain ⟨i, hi⟩ := hall k
  -- Recover the path sum from coordinate taps, and add
  -- the relation, all at the common placement.
  have hp : M.Taps (Signal.lin (coeff (s i)) Signal.var) (v k) := by
    rw [lin_coeff]
    refine Taps.sum fun y hy => ?_
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨(.inl y, ⟨_, hi y hy⟩), add_sub_cancel _ _, rfl⟩
  have hr : M.Taps (Signal.lin (B - coeff (s i)) Signal.var) (v k) :=
    model_taps_of_mem ⟨(.inr i, ⟨_, hi _ (hmem i)⟩), add_sub_cancel _ _, rfl⟩
  simpa only [lin_sub, sub_add_cancel, M] using hr.add hp

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/PL/Perturb.lean -/
section

/- # Tiny downward perturbations

One can make intercepts pairwise distinct by arbitrarily small strictly
downward changes. -/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Pair

open Filter Topology Function

variable {ι : Type*} [Finite ι]

/- Strict downward perturbation smaller than `ε`, with all intercepts distinct. -/
lemma exists_b_injective_approx (f : ι → Pair) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ι → Pair, Injective (fun i => (g i).b) ∧
      ∀ i P, f i P - ε < g i P ∧ g i P < f i P := by
  classical
  let := Fintype.ofFinite ι
  let k (i : ι) : ℝ := (Fintype.equivFin ι i).val + 1
  have hk (i) : 0 < k i := by unfold k; positivity
  have hinj : Injective k := fun i j e =>
    (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective (add_right_cancel e)))
  let b (t : ℝ) (i : ι) := (f i).b - t * k i
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t * k i < ε := by
    rw [eventually_all]
    intro i
    exact (continuousWithinAt_id.mul continuousWithinAt_const).eventually
      (gt_mem_nhds (by simpa using hε))

  have hsep : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, b t i = b t j → i = j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases e : (f i).b = (f j).b
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h
      simp only [b, e] at h
      exact hinj (mul_left_cancel₀ ht.ne' (sub_right_inj.mp h))
    · have hc : Continuous (fun t => b t i - b t j) := by unfold b; fun_prop
      have h0 : b 0 i - b 0 j ≠ 0 := by simpa [b, sub_eq_zero]
      filter_upwards [hc.continuousWithinAt.eventually (eventually_ne_nhds h0)] with t h h'
      exact (h (sub_eq_zero.mpr h')).elim
  obtain ⟨t, ⟨hsmall, hsep⟩, ht⟩ :=
    ((hsmall.and hsep).and (eventually_mem_nhdsWithin)).exists
  refine ⟨fun i => ⟨(f i).site, b t i⟩, fun _ _ => hsep _ _, fun i P => ?_⟩
  have := mul_pos (show 0 < t from ht) (hk i)
  specialize hsmall i
  simp only [apply_def, b]
  constructor <;> linarith

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Law.lean -/
section

/- # Principle of phase reduction along a certificate

This file gives the interface. We use `Good` to express resilience of
the hot ≤ cold pressure bound, so that we can do the reductions for
one factor at a time. Intuitively a good weight is one constructed from
factors which can be reduced to integral factors at negligible cost. We
capture this semantically, not by keeping track of a derivation tree,
and universally — to allow adjoining masks and paired rows. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

section
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}

/- A weight integral at all hot prices under consideration. -/
def Integral (D : LocalData R K p) (w : BoseWeight K L X) : Prop :=
  ∀ ⦃t P H⦄, D.Admissible t P H → ∀ l, IntegralSeries P.v (w l)

/- A weight for which the desired pressure bound holds, even in larger
systems and after insertion of arbitrary integral factors.

See `Good.one`, `Good.rename` and `Good.balanced` in `Tag.Good`. -/
def Good [Finite X] [Finite L] (D : LocalData R K p)
    (T : Bose R L X) (w : BoseWeight K L X) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] ⦃U : Bose R L Y⦄ ⦃e : X → Y⦄, T.Embeds U e →
    ∀ ⦃v : BoseWeight K L Y⦄, D.Integral v →
      D.Balanced U (BoseWeight.rename e w * v)

end

/- Phase reduction: can multiply a good weight by a phase from a tag
certificate with a matching test signal. The margin must be uniform in
momentum. A zero constant term in the test ensures that no formal marker
is needed. -/
class PhaseLaw : Prop where
  phase {R K L X : Type} [CommRing R] [Field K] [CharZero K] [Finite L] [Finite X]
    {p : ℕ} [Fact p.Prime] {D : LocalData R K p} {T : Bose R L X}
    {w : BoseWeight K L X} (hw : D.Good T w)
    {n : ℕ} {x y : Signal R L X} {f g : PL} (hx : T.Tag p n x f) (hn : n ≤ p)
    (hy : T.Tapped y g) (hy0 : ∀ l, MvPolynomial.constantCoeff (y l) = 0)
    (gap : ∃ δ : ℝ, 0 < δ ∧ ∀ P, n * D.beta + δ ≤ f P + g (-P)) :
    D.Good T (w * D.phase n (x * y))

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/Transpose.lean -/
section

/- # Transposing blocks of degree legs

We permute freshly appended row legs with freshly appended tap legs. This
file is concerned with degree reindexing, independent of coefficients. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange

open Graded

variable {X I Y J : Type}

/- Swap the freshly added rows and taps. -/
def swap : Deg (X ⊕ Y) (I ⊕ J) ≃+ Deg (X ⊕ J) (I ⊕ Y) :=
  split.trans ((AddEquiv.prodCongr (.refl _) (.prodComm ..)).trans split.symm)

@[simp] lemma swap_block (d : Deg X I) (r : Y →₀ ℕ) (s : J →₀ ℕ) :
    swap (split.symm (d, r, s)) = split.symm (d, s, r) := by
  simp only [swap, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rfl

@[simp] lemma swap_x (e : Deg (X ⊕ Y) (I ⊕ J)) (x : X) :
    (swap e).1 (.inl x) = e.1 (.inl x) := rfl

@[simp] lemma swap_i (e : Deg (X ⊕ Y) (I ⊕ J)) (i : I) :
    (swap e).2 (.inl i) = e.2 (.inl i) := rfl

@[simp] lemma swap_y (e : Deg (X ⊕ Y) (I ⊕ J)) (y : Y) :
    (swap e).2 (.inr y) = e.1 (.inr y) := rfl

@[simp] lemma swap_j (e : Deg (X ⊕ Y) (I ⊕ J)) (j : J) :
    (swap e).1 (.inr j) = e.2 (.inr j) := rfl

lemma degreeView_swap [Finite X] [Finite I] [Finite Y] [Finite J] {K L : Type}
    {a : Graded K L (X ⊕ Y) (I ⊕ J)} {b : Graded K L (X ⊕ J) (I ⊕ Y)}
    (hx : ∀ x, a.row (.inl x) = b.row (.inl x))
    (hi : ∀ i, a.tap (.inl i) = b.tap (.inl i))
    (hy : ∀ y, a.row (.inr y) = b.tap (.inr y))
    (hj : ∀ j, a.tap (.inr j) = b.row (.inr j)) :
    a.degreeView = b.degreeView.comap swap := by
  refine View.ext fun p d e => ?_
  simp only [View.rel_comap, degreeView_rel, Sum.forall, hx, hi, hy, hj,
    swap_x, swap_i, swap_y, swap_j]
  tauto

/- To show something for every degree on the mask side,
split off fresh degrees `j` (rows) and `k` (single tap). -/
lemma forall_maskDegree {p : Deg (X ⊕ Y) (I ⊕ Unit) → Prop}
    (h : ∀ d j k, p (split.symm (d, j, Finsupp.single () k))) : ∀ e, p e := by
  intro e
  obtain ⟨⟨d, j, k⟩, rfl⟩ := split.symm.surjective e
  obtain ⟨k, rfl⟩ := (Finsupp.uniqueAddEquiv ()).symm.surjective k
  exact h d j k

end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/Coeff.lean -/
section

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange

open MvPowerSeries
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

variable {I σ K : Type*}

section
variable [CommRing K] [Fintype I]

private lemma coeff_sum_X_pow (r : I →₀ ℕ) (n : ℕ) :
    coeff r ((∑ i : I, X i : MvPowerSeries I K) ^ n) =
      if r.degree = n then (r.multinomial : K) else 0 := by
  have h := MvPolynomial.coeff_sum_X_pow_of_fintype (R := K) r n
  rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_pow,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum] at h
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
    apply_ite Nat.cast, Nat.cast_zero] at h
  exact h

private lemma coeff_share_pow (r : I →₀ ℕ) (d : ℕ) (z : K) :
    coeff r ((C z - ∑ i : I, X i) ^ d) =
      if r.degree ≤ d then
        (-1) ^ r.degree * r.multinomial * z ^ (d - r.degree) * d.choose r.degree
      else 0 := by
  rw [sub_eq_neg_add, add_pow, map_sum]
  have h (i : ℕ) :
      coeff r ((-(∑ i : I, (X i : MvPowerSeries I K))) ^ i *
        C z ^ (d - i) * (d.choose i : MvPowerSeries I K)) =
      if i = r.degree then
        (-1) ^ i * r.multinomial * z ^ (d - i) * d.choose i else 0 := by
    rw [neg_pow, show (-1 : MvPowerSeries I K) = C (-1) by simp, ← map_pow C, ← map_pow C,
      ← map_natCast C,
      coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_sum_X_pow]
    by_cases hi : i = r.degree <;> simp [hi, Eq.comm]
  simp_rw [h]
  simp

end

section
variable [Finite σ] [CommRing K]

/- Substituting `x·U` and extracting in the extra variable `U`. -/
lemma coeff_subst_mul_fresh (f : PowerSeries K) (x : MvPowerSeries σ K) (n : ℕ) :
    coeff (Finsupp.single () n) (sumEquivRight
      (PowerSeries.subst (rename Sum.inl x * X (Sum.inr ())) f)) =
      C ((PowerSeries.coeff n) f) * x ^ n := by
  classical
  have ha : PowerSeries.HasSubst (rename Sum.inl x * X (Sum.inr ())) := by
    simp [PowerSeries.HasSubst]
  ext s
  rw [coeff_sumEquivRight, PowerSeries.coeff_subst ha, finsum_eq_single _ n]
  · rw [← coeff_sumEquivRight, map_pow, map_mul, sumEquivRight_X_inr, sumEquivRight_rename_inl,
      mul_pow, ← map_pow C, coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one, coeff_C_mul,
      smul_eq_mul]
  · intro j hj
    rw [← coeff_sumEquivRight, map_pow, map_mul, sumEquivRight_X_inr, sumEquivRight_rename_inl,
      mul_pow, ← map_pow C, coeff_C_mul, coeff_X_pow]
    simp [hj.symm]

private lemma coeff_mul_fresh_pow (f : MvPowerSeries Unit K) (m n : ℕ) :
    coeff (Finsupp.single () n) (f * X () ^ m) =
      if m ≤ n then coeff (Finsupp.single () (n - m)) f else 0 := by
  rw [X_pow_eq, coeff_mul_monomial]
  simp

end

variable [Fintype I] [Field K] [CharZero K]

private lemma exchange_scalar (q : K) (r : I →₀ ℕ) (d : ℕ) (hr : r.degree ≤ d) :
    q ^ d / d.factorial * ((-1) ^ r.degree * r.multinomial * d.choose r.degree) =
      (∏ i, (-q) ^ r i / (r i).factorial) *
        (q ^ (d - r.degree) / (d - r.degree).factorial) := by
  have hrfl : (d.choose r.degree : K) * (r.degree.factorial : K) *
      ((d - r.degree).factorial : K) = (d.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
  have ht : (∏ i, ((r i).factorial : K)) * (r.multinomial : K) =
      (r.degree.factorial : K) := by
    rw [Finsupp.degree_eq_sum, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    exact_mod_cast Nat.multinomial_spec Finset.univ (⇑r)
  have hq : q ^ d = q ^ r.degree * q ^ (d - r.degree) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have h (n : ℕ) : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hg : (∏ i, ((r i).factorial : K)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => h _
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, neg_pow, hq]
  field_simp [h]
  rw [← hrfl, ← ht]
  ring

/- Single-copy coefficient identity behind the exchange. On the left,
`I` row variables and a power-`d` tap of the remaining share. On the right,
a fresh single row variable, an exponential phase, and powers of the row.
`g` stands for any surrounding weight/tap monomial independent of the
fresh variables. Note each outside multiplier uses just one leg (on
the right, a product over individual legs), and neither uses `s`,
the pre-existing row degrees. -/
theorem exchange_coeff [Finite σ]
    (x g : MvPowerSeries σ K) (q : K) (r : I →₀ ℕ) (d : ℕ) (s : σ →₀ ℕ) :
    (q ^ d / d.factorial) *
      coeff (sumIndex (s, r))
        (rename Sum.inl g * (rename Sum.inl x - ∑ i, X (Sum.inr i)) ^ d) =
    (∏ i, (-q) ^ r i / (r i).factorial) *
      coeff (sumIndex (s, Finsupp.single () d))
        (rename Sum.inl g *
          (PowerSeries.subst (rename Sum.inl x * X (Sum.inr ()))
            (PowerSeries.rescale q (PowerSeries.exp K)) *
          ∏ i, X (Sum.inr ()) ^ r i)) := by
  rw [← coeff_sumEquivRight, ← coeff_sumEquivRight]
  simp only [map_mul, map_sub, map_sum, map_prod, map_pow, sumEquivRight_rename_inl,
    sumEquivRight_X_inr]
  rw [coeff_C_mul, coeff_share_pow, coeff_C_mul, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_eq_sum, coeff_mul_fresh_pow, coeff_subst_mul_fresh,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  split
  · next hr =>
      rw [map_div₀, map_one, map_natCast, ← mul_div_assoc, mul_one]
      rw [← coeff_C_mul, ← coeff_C_mul]
      congr 1
      rw [mul_left_comm _ g, mul_left_comm (C (∏ _i, _)) g]
      congr 1
      rw [← mul_assoc (C (∏ _i, _)), ← map_mul, ← exchange_scalar _ _ _ hr]
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one]
      ring
  · simp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Phase.lean -/
section

/- # Algebra of phases

Lemmas here are purely formal power series identities. We never need
analytic convergence of weights. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X Y : Type} [CommRing R] {x y : Signal R L X}

namespace Signal

/- A signal vanishes at rows = 0 (for every label). -/
def Vanishes (x : Signal R L X) : Prop :=
  ∀ l, MvPolynomial.constantCoeff (x l) = 0

namespace Vanishes

lemma zero : Vanishes (0 : Signal R L X) := fun _ => map_zero _

lemma var (i : X) : Vanishes (var i : Signal R L X) := fun _ => MvPolynomial.constantCoeff_X _ _

lemma rename (hx : x.Vanishes) (e : X → Y) : (rename e x).Vanishes :=
  fun _ => by simp [rename_apply, hx _]

lemma add (hx : x.Vanishes) (hy : y.Vanishes) : (x + y).Vanishes :=
  fun _ => by simp [hx _, hy _]

lemma sub (hx : x.Vanishes) (hy : y.Vanishes) : (x - y).Vanishes :=
  fun _ => by simp [hx _, hy _]

lemma neg (hx : x.Vanishes) : (-x).Vanishes :=
  fun _ => by simp [hx _]

lemma mul_left (hy : y.Vanishes) (x : Signal R L X) : (x * y).Vanishes :=
  fun _ => by simp [hy _]

lemma mul_right (hx : x.Vanishes) (y : Signal R L X) : (x * y).Vanishes :=
  fun _ => by simp [hx _]

lemma smul (hx : x.Vanishes) (r : R) : (r • x).Vanishes := by
  rw [Algebra.smul_def]
  exact hx.mul_left _

lemma pow (hx : x.Vanishes) {n : ℕ} (hn : n ≠ 0) : (x ^ n).Vanishes :=
  fun _ => by simp [hx _, hn]

lemma sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, (z i).Vanishes) : (∑ i ∈ s, z i).Vanishes :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Vanishes

end Signal

namespace LocalData

open PowerSeries

variable {K : Type} [Field K] {p : ℕ} (D : LocalData R K p)

/- Evaluate a signal at a label, as a series over K. -/
def image (l : L) : Signal R L X →+* MvPowerSeries X K :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp ((Pi.evalRingHom _ l).comp (Signal.map D.φ))

lemma image_apply (l : L) (x : Signal R L X) :
    D.image l x = ↑(Signal.map D.φ x l) := rfl

lemma image_rename [Finite X] (l : L) (e : X → Y) (x : Signal R L X) :
    D.image l (Signal.rename e x) = MvPowerSeries.rename e (D.image l x) := by
  rw [image_apply, image_apply, MvPowerSeries.rename_coe, Signal.map_rename, Signal.rename_apply]

lemma image_var (l : L) (i : X) : D.image l (Signal.var i) = MvPowerSeries.X i := by
  rw [image_apply, Signal.map_var, Signal.var_apply, MvPolynomial.coe_X]

lemma hasSubst_image (hx : x.Vanishes) (l : L) : HasSubst (D.image l x) := by
  apply HasSubst.of_constantCoeff_zero
  rw [image_apply]
  change MvPolynomial.constantCoeff (Signal.map D.φ x l) = 0
  simp [Signal.map_apply, hx l]

variable [CharZero K] (n : ℕ)

lemma phase_apply (x : Signal R L X) (l : L) :
    D.phase n x l = subst (D.image l x) (D.exp n) := rfl

lemma phase_eq_exp (hx : x.Vanishes) (l : L) :
    D.phase n x l =
      subst ((D.pi * D.s ^ n) • D.image l x) (PowerSeries.exp K) :=
  subst_rescale _ (D.hasSubst_image hx l) _

lemma phase_add (hx : x.Vanishes) (hy : y.Vanishes) :
    D.phase n (x + y) = D.phase n x * D.phase n y := by
  funext l
  rw [Pi.mul_apply, D.phase_eq_exp n (hx.add hy), D.phase_eq_exp n hx, D.phase_eq_exp n hy,
    map_add, smul_add]
  exact subst_exp_add ((D.hasSubst_image hx _).smul' _) ((D.hasSubst_image hy _).smul' _)

@[simp]
lemma phase_zero : D.phase n (0 : Signal R L X) = 1 := by
  funext l
  rw [Pi.one_apply, D.phase_eq_exp n .zero, map_zero, smul_zero,
    subst_zero_eq_C_constantCoeff, constantCoeff_exp, map_one, map_one]

lemma phase_mul_neg (hx : x.Vanishes) : D.phase n x * D.phase n (-x) = 1 := by
  rw [← D.phase_add n hx hx.neg, add_neg_cancel, phase_zero]

lemma phase_sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, (z i).Vanishes) :
    D.phase n (∑ i ∈ s, z i) = ∏ i ∈ s, D.phase n (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    rw [D.phase_add n h.1 (.sum h.2), ih h.2]

lemma subst_phase (hx : x.Vanishes) (l : L) {z : X → MvPowerSeries Y K}
    (hz : MvPowerSeries.HasSubst z) :
    MvPowerSeries.subst z (D.phase n x l) =
      subst (MvPowerSeries.subst z (D.image l x)) (D.exp n) :=
  MvPowerSeries.subst_comp_subst_apply (D.hasSubst_image hx l).const hz _

lemma rename_phase [Finite X] (hx : x.Vanishes) (e : X → Y) :
    BoseWeight.rename e (D.phase n x) = D.phase n (Signal.rename e x) := by
  funext l
  rw [BoseWeight.rename_apply, MvPowerSeries.rename_eq_subst,
    D.subst_phase n hx _ (.X_comp _), ← MvPowerSeries.rename_eq_subst,
    ← image_rename, phase_apply]

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Exchange/Diagonal.lean -/
section

/- # Lossless diagonal maps -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

variable {L K X I Y J : Type} [Field K] [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
    {v : AbsoluteValue K ℝ} {p : PlanePrice v}

/- If the factors in a diagonal map are invertible and the scores
exact, we have equality of pressures. -/
lemma Laws.diagonal_eq (h : Laws p)
    (a : Graded K L X I) (b : Graded K L Y J)
    (r : Deg Y J ≃+ Deg X I)
    (u : Deg X I → K)
    (hn : ∀ d, u d ≠ 0)
    (hu : a.degreeView.Pure u)
    (hr : b.degreeView = a.degreeView.comap r)
    (hl : b.label.center = a.label.center)
    (hc : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
    (hs : ∀ e, b.score e + Real.log (v (u (r e))) = a.score (r e)) :
    b.pressure p = a.pressure p := by
  apply le_antisymm
  · simpa using h.diagonal a b r u hu hr hl.le hc (η := 0) (by simp [hs])
  rw [← add_zero (b.pressure p), ← EReal.coe_zero]
  refine h.diagonal b a r.symm (fun e => (u (r e))⁻¹) ?_ ?_ hl.ge ?_ ?_
  · rw [hr]; exact (hu.comap r).hom invMonoidHom
  · refine View.ext fun _ _ _ => ?_; simp only [hr, View.rel_comap, AddEquiv.apply_symm_apply]
  · intro l d; simp [hc, hn]
  · intro d _; simpa using (hs (r.symm d)).ge

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Measure/Radial.lean -/
section

/- # Sharp radial majorant

The inequality `ν_t ≤ Λ` from the manuscript's lemma `r:rescale`. -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Real Set Filter MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure

private theorem vertical {r : ℝ} (hr : 0 < r) :
    ∫⁻ x : ℝ, ENNReal.ofReal (1 / (π * (r ^ 2 + x ^ 2) ^ 2)) =
      ENNReal.ofReal (1 / (2 * r ^ 3)) := by
  have hd x := ((hasDerivAt_id' x).div_const r).arctan
  have hm := monotone_of_hasDerivAt_nonneg hd (fun x => by dsimp; positivity)
  have hs : Function.Surjective (fun x => x/r) := fun y => ⟨y*r, mul_div_cancel_right₀ _ hr.ne'⟩
  calc
    _ = ∫⁻ θ in (fun x => arctan (x/r)) '' univ, ENNReal.ofReal (cos θ ^ 2 / (π * r ^ 3)) := by
      rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
        (fun x _ => (hd x).hasDerivWithinAt) (hm.monotoneOn _), Measure.restrict_univ]
      refine lintegral_congr (fun x => ?_)
      rw [cos_sq_arctan, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ = _ := by
      rw [image_univ, show range (fun x => arctan (x/r)) = _ from hs.range_comp arctan, range_arctan,
        restrict_Ioo_eq_restrict_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal ((show Continuous _ from ?_).integrableOn_Ioc)
          (Eventually.of_forall fun _ => by dsimp; positivity), integral_div,
        ← intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_cos_sq]
      · congr 1
        rw [cos_neg, cos_pi_div_two]
        field_simp
        ring
      · fun_prop

/- The Bose measure at each scale is dominated by the sharp radial majorant. -/
theorem bose_le_radial (t : ℝ) : bose t ≤ radial := by
  rcases le_or_gt t 0 with ht | ht
  · rw [bose_of_nonpos ht]
    exact bot_le
  rw [bose_def ht, radial_eq_density]
  apply withDensity_mono
  have : ∀ᵐ p : Plane ∂volume, p ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with p hp
  rw [← one_div, ← vertical (norm_pos_iff.mpr hp)]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ((kernel_le ht (by positivity)).trans ?_)
  rw [show 4 = 2*2 from rfl, pow_mul, sq_sqrt (by positivity)]

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Charge.lean -/
section

/- # Local pricing charges -/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [hp : Fact p.Prime]

namespace Admissible

variable {D : LocalData R K p} {P H : Pricing R K} {t : ℝ}

omit [Fact p.Prime] in
lemma integral (h : D.Admissible t P H) (r : R) : P.v (D.φ r) ≤ 1 := by
  rw [← h.hot_map]
  exact P.integral r

lemma hot_s (h : D.Admissible t P H) : Real.log (P.v D.s) = D.beta / t := by
  rw [D.log_s, h.hot, beta]
  ring

lemma lt_one (h : D.Admissible t P H) : P.v p < 1 := by
  by_contra! he
  refine not_lt.mpr (Real.log_nonneg he) ?_
  rw [h.hot]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos D.pos (Real.log_pos (by exact_mod_cast hp.out.one_lt)))) h.pos

lemma coeff_le_one [CharZero K] (h : D.Admissible t P H) (j : ℕ) : P.v (D.coeff j) ≤ 1 :=
  D.av_coeff P.price.ultra h.lt_one j

omit [Fact p.Prime] in
lemma cold (h : D.Admissible t P H) (x : K) : Real.log (H.v x) = 0 := by
  classical
  rw [h.trivial]
  change Real.log (if x = 0 then 0 else 1) = 0
  split <;> simp

end Admissible

/- Sub-linear cost of inverse diagonal leg factor. -/
theorem log_coeff_bound [CharZero K] (D : LocalData R K p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ} {P H}, D.Admissible t P H → ∀ j,
      -Real.log (P.v (D.coeff j)) ≤ (ε * j + C) / t := by
  have hpos : 0 < D.c * Real.log p :=
    mul_pos D.pos (Real.log_pos (by exact_mod_cast hp.out.one_lt))
  let ε' := ε / (D.c * Real.log p)
  have hε' : 0 < ε' := div_pos hε hpos
  refine ⟨(2 / ε') * (D.c * Real.log p), mul_pos (by positivity) hpos, ?_⟩
  intro t P H h j
  rw [D.log_coeff P.price.ultra h.lt_one, h.hot, ← mul_div_assoc, mul_neg, neg_div, neg_neg]
  refine div_le_div_of_nonneg_right ?_ h.pos.le
  refine (mul_le_mul_of_nonneg_right (defect_le ε' hε' _) hpos.le).trans_eq ?_
  rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hpos.ne']

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Dwork.lean -/
section

/- # The Dwork slope

The Dwork splitting function is integral after scaling at the precise slope
`(p - 1)/p²`. Here we prove this as integrality of
`exp(π(S X - S^p X^p))` for local comparison data. -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open PowerSeries

variable {R K : Type} [CommRing R] [Field K] [CharZero K] {p : ℕ} [hp : Fact p.Prime]
  (D : LocalData R K p) {v : AbsoluteValue K ℝ}

lemma integral_exp_zero (hv : IsNonarchimedean v) (hv' : v p < 1) :
    IntegralSeries v (D.exp 0) := by
  refine IntegralSeries.univariate.mpr fun j => ?_
  rw [D.coeff_exp, pow_zero, one_pow, mul_one]
  exact D.av_coeff hv hv' j

lemma av_p_mul_s_pow (hv' : v p < 1) {n : ℕ} (hn : n ≤ p) : v (p * D.s ^ n) ≤ 1 := by
  rw [← Real.log_nonpos_iff (v.nonneg _), map_mul,
    Real.log_mul (v.pos (Nat.cast_ne_zero.mpr hp.out.ne_zero)).ne'
      (v.pos (pow_ne_zero _ D.s_ne_zero)).ne',
    map_pow, Real.log_pow, D.log_s, neg_mul, mul_neg, ← sub_eq_add_neg,
    mul_left_comm (n : ℝ), ← mul_one_sub]
  refine mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (v.nonneg _) hv'.le) ?_
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [sub_nonneg, ← mul_div_assoc, div_le_one (sq_pos_of_pos hp0), sq]
  exact mul_le_mul (by exact_mod_cast hn) (by linarith)
    (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le)) hp0.le

/- ## Coefficient bound for the log-tail -/

private lemma slope (w : AbsoluteValue K ℝ) :
    (p : ℝ) ^ 2 * Real.log (w (D.pi * D.s)) =
      Real.log (w D.pi) + 2 * Real.log (w p) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [map_mul, Real.log_mul (w.pos D.pi_ne_zero).ne' (w.pos D.s_ne_zero).ne',
    D.log_pi, D.log_s]
  have hp0 := lt_trans zero_lt_one hp1
  field_simp [(sub_pos.mpr hp1).ne']
  ring

omit [CharZero K] in
private lemma log_pi_nonpos (hv' : v p < 1) : Real.log (v D.pi) ≤ 0 := by
  rw [D.log_pi]
  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (v.nonneg _) hv'.le)
    (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le))

private lemma av_alpha (hv' : v p < 1) : v (D.pi * D.s) ≤ 1 := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [← Real.log_nonpos_iff (v.nonneg _),
    ← mul_le_mul_iff_right₀ (sq_pos_of_pos hp0), slope]
  linarith only [log_pi_nonpos D hv', Real.log_nonpos (v.nonneg _) hv'.le]

private lemma slope_large (hv' : v p < 1) (j : ℕ) (hj : 2 ≤ j) :
    (p : ℝ) ^ j * Real.log (v (D.pi * D.s)) ≤
      Real.log (v D.pi) + j * Real.log (v p) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  induction j, hj using Nat.le_induction with
  | base => rw [slope, Nat.cast_ofNat]
  | succ j hj ih =>
    rw [pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)).trans ?_
    rw [mul_add, ← mul_assoc (p : ℝ) j]
    refine add_le_add ?_ (mul_le_mul_of_nonpos_right ?_ (Real.log_nonpos (v.nonneg _) hv'.le))
    · exact (mul_le_mul_of_nonpos_right (by linarith : 1 ≤ (p : ℝ))
        (log_pi_nonpos D hv')).trans_eq (one_mul _)
    · have hj' : 2 ≤ (j : ℝ) := by exact_mod_cast hj
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg j)]

private lemma av_term (hv' : v p < 1) (j : ℕ) (hj : 2 ≤ j) :
    v (D.pi⁻¹ * ((D.pi * D.s) ^ (p ^ j) * ((p : K) ^ j)⁻¹)) ≤ 1 := by
  have h1 := pow_ne_zero j (Nat.cast_ne_zero (R := K) |>.mpr hp.out.ne_zero)
  have h2 := pow_ne_zero (p ^ j) (mul_ne_zero D.pi_ne_zero D.s_ne_zero)
  rw [← Real.log_nonpos_iff (v.nonneg _), map_mul,
    Real.log_mul (v.pos (inv_ne_zero D.pi_ne_zero)).ne'
      (v.pos (mul_ne_zero h2 (inv_ne_zero h1))).ne',
    map_mul, Real.log_mul (v.pos h2).ne' (v.pos (inv_ne_zero h1)).ne',
    map_inv₀, map_inv₀, map_pow, map_pow, Real.log_inv, Real.log_inv,
    Real.log_pow, Real.log_pow, Nat.cast_pow]
  linarith only [slope_large D hv' j hj]

/- ## Splitting function -/

private def principal : PowerSeries K :=
  (D.pi * D.s) • X - (D.pi * D.s ^ p) • X ^ p

/- Negative tail, divided by π. -/
private def tail : PowerSeries K :=
  D.pi⁻¹ • (principal D - rescale (D.pi * D.s) (ArtinHasse.logSeries K p))

private lemma coeff_p :
    (D.pi * D.s) ^ p * (p : K)⁻¹ = -(D.pi * D.s ^ p) := by
  have h : D.pi ^ p = -p * D.pi := by
    rw [← D.pi_spec, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  rw [mul_pow, h, ← div_eq_mul_inv, div_eq_iff (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
  ring

private lemma tail_integral (hv' : v p < 1) : IntegralSeries v (tail D) := by
  refine IntegralSeries.univariate.mpr fun n => ?_
  simp only [tail, principal, map_smul, map_sub, coeff_X, coeff_X_pow, smul_eq_mul,
    coeff_rescale, ArtinHasse.coeff_logSeries]
  by_cases hn : n = 1
  · subst n
    rw [ite_eq_left rfl, ite_eq_right hp.out.one_lt.ne, ite_eq_left ⟨0, (pow_zero _).symm⟩]
    simp
  by_cases hp' : n = p
  · rw [ite_eq_right hn, ite_eq_left hp', ite_eq_left ⟨1, hp'.trans (pow_one _).symm⟩,
      hp', coeff_p]
    simp
  rw [ite_eq_right hn, ite_eq_right hp', mul_zero, mul_zero, sub_zero, zero_sub, mul_neg, v.map_neg]
  split
  · next h =>
      obtain ⟨j, rfl⟩ := h
      rw [Nat.cast_pow]
      apply av_term D hv'
      match j with
      | 0 => exact (hn (pow_zero _)).elim
      | 1 => exact (hp' (pow_one _)).elim
      | _+2 => omega
  · simp

omit [CharZero K] [Fact p.Prime] in
private lemma coeff_zero_log :
    constantCoeff (rescale (D.pi * D.s) (ArtinHasse.logSeries K p)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
    ArtinHasse.constantCoeff_logSeries, mul_zero]

omit [CharZero K] in
private lemma hasSubst_tail : HasSubst (tail D) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [tail, principal, PowerSeries.smul_eq_C_mul, coeff_zero_log, hp.out.ne_zero]

/- Splitting function at the chosen slope. -/
lemma dwork_integral (hv : IsNonarchimedean v) (hv' : v p < 1) :
    IntegralSeries v (subst ((D.pi * D.s) • (X : PowerSeries K)
      - (D.pi * D.s ^ p) • X ^ p) (PowerSeries.exp K)) := by
  have h : principal D = rescale (D.pi * D.s) (ArtinHasse.logSeries K p) + D.pi • tail D := by
    rw [tail, smul_smul, mul_inv_cancel₀ D.pi_ne_zero, one_smul, add_sub_cancel]
  change IntegralSeries v (subst (principal D) _)
  rw [h, subst_exp_add (.of_constantCoeff_zero' (coeff_zero_log D))
    ((hasSubst_tail D).smul' D.pi)]
  apply IntegralSeries.mul hv
  · have he : subst (rescale (D.pi * D.s) (ArtinHasse.logSeries K p)) (PowerSeries.exp K) =
        rescale (D.pi * D.s) (ArtinHasse.series K p) := by
      rw [rescale_eq_subst, rescale_eq_subst, ArtinHasse.series,
        subst_comp_subst_apply (ArtinHasse.hasSubst_logSeries _) (.smul_X' _)]
    rw [he]
    refine IntegralSeries.univariate.mpr fun n => ?_
    rw [coeff_rescale, map_mul, map_pow]
    exact (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) (av_alpha D hv'))).trans
      (ArtinHasse.integral hv hv' _)
  · rw [← subst_rescale _ (hasSubst_tail D)]
    have e := D.integral_exp_zero hv hv'
    rw [exp, pow_zero, mul_one] at e
    exact (tail_integral D hv').subst hv (hasSubst_tail D) e

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Pressure/Tag/Basic.lean -/
section

/- # Basic properties of tag certificates

Lowering, functoriality, linear operations. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R S L L' X Y : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y} {V : Bose S L' Y}
  {x y : Signal R L X} {p n : ℕ} {f g : PL}

/- Decrease tag. -/
lemma Tag.lower (hx : T.Tag p n x f) {m : ℕ} (h : m ≤ n) : T.Tag p m x f := by
  induction hx generalizing m with
  | bottom => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h; exact .bottom
  | read hx => exact .read hx
  | dvd hx => exact .dvd hx
  | frob hz he hfg =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact .bottom
    · obtain rfl : m = 1 := le_antisymm h hm
      exact .frob hz he hfg
  | add _ _ ix iy => exact .add (ix h) (iy h)
  | sup _ _ ix iy => exact .sup (ix h) (iy h)
  | mono _ he ix => exact .mono (ix h) he
  | smul _ _ ix => exact .smul (ix h) _
  | mul _ hy ix => exact .mul (ix h) hy
  | @mul_add a b _ _ _ _ _ _ xt yt hc hx0 hu huc ix iy =>
    rw [← Nat.add_sub_of_le (min_le_left m a)]
    exact .mul_add (ix (min_le_right _ _)) (iy (by omega)) xt yt hc hx0 hu huc

/- Transport a certificate. -/
lemma Tag.transport (hx : T.Tag p n x f) (F : Signal R L X →+* Signal S L' Y) (φ : R → S)
    (ht : ∀ {x a}, T.Taps x a → V.Taps (F x) a)
    (hs : ∀ r x, F (r • x) = φ r • F x)
    (hc : ∀ {x}, (∀ l, MvPolynomial.constantCoeff (x l) = 0) →
      ∀ l, MvPolynomial.constantCoeff (F x l) = 0) :
    V.Tag p n (F x) f := by
  induction hx with
  | bottom => exact .bottom
  | read hx => exact .read (hx.transport F.toAddMonoidHom ht)
  | dvd hx => exact .dvd (by simpa using map_dvd F hx)
  | frob hz he hfg =>
    exact .frob (hz.transport F.toAddMonoidHom ht) (by simpa using map_dvd F he) hfg
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | sup _ _ ix iy => exact .sup ix iy
  | mono _ he ix => exact .mono ix he
  | smul _ _ ix => rw [hs]; exact .smul ix _
  | mul _ hy ix => rw [map_mul]; exact .mul ix (ht hy)
  | mul_add _ _ xt yt hpos hx0 hu huc ix iy =>
    rw [map_mul]
    exact .mul_add ix iy (ht xt) (ht yt) hpos (hc hx0) (ht hu) huc

lemma Embeds.tag {e : X → Y} (h : T.Embeds U e) (hx : T.Tag p n x f) :
    U.Tag p n (Signal.rename e x) f := by
  refine hx.transport (Signal.rename e).toRingHom id h.taps (map_smul (Signal.rename e)) ?_
  intro x h l
  simp [Signal.rename_apply, h]

lemma Tag.map (hx : T.Tag p n x f) (φ : R →+* S) :
    (T.map φ).Tag p n (Signal.map φ x) f := by
  refine hx.transport (Signal.map φ) φ (fun h => h.map φ) (fun r x => ?_) (fun h l => ?_)
  · funext l
    simp [Signal.map_apply, Algebra.smul_def]
  · simp [Signal.map_apply, h]

lemma Tag.comap (hx : T.Tag p n x f) (c : L' → L) :
    (T.comap c).Tag p n (Signal.comap c x) f :=
  hx.transport (Signal.comap c).toRingHom id (fun h => h.comap c)
    (fun _ _ => rfl) (fun h l => h (c l))

lemma Tag.zero : T.Tag p n 0 f := .dvd (dvd_zero _)

lemma Tag.add_same (hx : T.Tag p n x f) (hy : T.Tag p n y f) : T.Tag p n (x + y) f :=
  (hx.add hy).mono (le_inf le_rfl le_rfl)

lemma Tag.neg (hx : T.Tag p n x f) : T.Tag p n (-x) f := by
  simpa using hx.smul (-1 : R)

lemma Tag.sub (hx : T.Tag p n x f) (hy : T.Tag p n y g) : T.Tag p n (x - y) (f ⊓ g) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Tag.sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Tag p n (z i) f) :
    T.Tag p n (∑ i ∈ s, z i) f :=
  Finset.sum_induction _ (fun x => T.Tag p n x f) (fun _ _ => Tag.add_same) .zero h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end

end
