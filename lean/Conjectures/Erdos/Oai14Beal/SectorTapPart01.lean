import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.JetBoundsPart01
import Conjectures.Erdos.Oai14Beal.OtherPart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart07
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/SectorTap/Box.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Real NumberField

variable {K J S : Type}

private def interval (r : ℝ) : Set ℤ := Set.Icc (-⌊exp r⌋) ⌊exp r⌋

def Box (S : Type) (r : J → ℝ) :=
  ∀ k : J × S, interval (r k.1)

instance (r : J → ℝ) : Nonempty (Box S r) :=
  ⟨fun _ => ⟨0, by constructor <;> simpa using Int.floor_nonneg.mpr (exp_pos _).le⟩⟩

instance [Finite J] [Finite S] (r : J → ℝ) : Finite (Box S r) := by
  unfold Box interval
  infer_instance

variable [Field K] [Finite S] {r : J → ℝ}

def Box.val (b : Module.Basis S ℤ (𝓞 K)) (x : Box S r) (j : J) : 𝓞 K :=
  b.equivFun.symm fun i => x (j, i)

theorem Box.val_injective (b : Module.Basis S ℤ (𝓞 K)) :
    Function.Injective (Box.val (r := r) b) := by
  intro x y h
  funext ⟨j, i⟩
  exact Subtype.ext (congrFun (b.equivFun.symm.injective (congrFun h j)) i)

theorem Box.val_bound (b : Module.Basis S ℤ (𝓞 K)) (x : Box S r) (j : J) (i : S) :
    |(b.equivFun (x.val b j) i : ℝ)| ≤ exp (r j) := by
  rw [val, b.equivFun.apply_symm_apply, ← Int.cast_abs]
  exact Int.le_floor.mp (abs_le.mpr (x (j,i)).property)

theorem Box.exists_flip (b : Module.Basis S ℤ (𝓞 K)) (j : J) :
    ∃ f : Box S r ≃ Box S r, (∀ x, (f x).val b j = -x.val b j)
      ∧ (∀ x k, k ≠ j → (f x).val b k = x.val b k) := by
  classical
  let g (x : Box S r) : Box S r := fun k =>
    if k.1 = j then ⟨-(x k : ℤ), neg_le_neg (x k).property.2,
      neg_le.mp (x k).property.1⟩ else x k
  have hg : Function.Involutive g := by
    intro x
    funext k
    apply Subtype.ext
    by_cases h : k.1 = j <;> simp [g, h]
  refine ⟨⟨g,g,hg,hg⟩, fun x => ?_, fun x k h => ?_⟩
  · change (g x).val b j = _
    simp [val, g, ← map_neg]
    rfl
  · change (g x).val b k = _
    simp [val, g, h]

private theorem card_Icc {a b : ℤ} (h : a ≤ b) :
    (Nat.card (Set.Icc a b) : ℝ) = b - (a : ℝ) + 1 := by
  rw [← Finset.coe_Icc, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    show (b : ℝ) - a + 1 = b + 1 - (a : ℝ) by ring]
  exact_mod_cast Int.card_Icc_of_le a b (by omega)

private theorem card_interval (r : ℝ) :
    (Nat.card (interval r) : ℝ) = 2 * ⌊exp r⌋ + 1 := by
  have h := Int.floor_nonneg.mpr (exp_pos r).le
  rw [interval, card_Icc (by omega), Int.cast_neg]
  ring

omit [Finite S] in
private theorem log_card_Box [Fintype J] [Fintype S] (r : J → ℝ) :
    log (Nat.card (Box S r)) = ∑ k : J × S, log (2 * ⌊exp (r k.1)⌋ + 1 : ℝ) := by
  rw [Box, Nat.card_pi, Nat.cast_prod]
  simp_rw [card_interval]
  rw [Real.log_prod]
  intro k _
  have h := Int.floor_nonneg.mpr (exp_pos (r k.1)).le
  positivity

theorem log_card_Box_le [Finite J] {R : ℝ} (hR : 0 ≤ R) (hr : ∀ j, r j ≤ R) :
    log (Nat.card (Box S r)) ≤ Nat.card (J × S) * (R + 2) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite S
  rw [log_card_Box, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := Int.floor_nonneg.mpr (exp_pos (r k.1)).le
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have h' := (Int.floor_le (exp (r k.1))).trans (exp_le_exp.mpr (hr k.1))
  nlinarith [one_le_exp_iff.mpr hR, Real.add_one_le_exp (2:ℝ)]

variable {X : Type} [Finite X] [Nonempty X]

theorem log_range_le {Y : Type} [Fintype J] (f : X → Y)
    (c : Y → J → ℤ) (hc : Function.Injective c)
    (lo hi : J → ℝ) (h : ∀ x j, (c (f x) j : ℝ) ∈ Set.Icc (lo j) (hi j)) :
    log (Set.range f).ncard ≤ ∑ j, log (hi j - lo j + 1) := by
  let s (j : J) := Set.Icc ⌈lo j⌉ ⌊hi j⌋
  have hm (x : X) (j) : c (f x) j ∈ s j :=
    ⟨Int.ceil_le.mpr (h x j).1, Int.le_floor.mpr (h x j).2⟩
  let g (y : Set.range f) (j) : s j := ⟨c y j, by obtain ⟨_, x, rfl⟩ := y; exact hm x j⟩
  have hg : Function.Injective g := fun _ _ he =>
    Subtype.ext (hc (funext fun j => congrArg Subtype.val (congrFun he j)))
  rw [← Nat.card_coe_set_eq]
  refine (Real.log_le_log (by exact_mod_cast Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective g hg))).trans ?_
  have hn (j) : (s j).Nonempty := ⟨_, hm (Classical.arbitrary X) j⟩
  have hp (j) : 0 < (Nat.card (s j) : ℝ) := by
    have : Nonempty (s j) := (hn j).to_subtype
    exact_mod_cast Nat.card_pos
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod (fun j _ => (hp j).ne')]
  refine Finset.sum_le_sum fun j _ => Real.log_le_log (hp j) ?_
  rw [card_Icc (Set.nonempty_Icc.mp (hn j))]
  linarith [Int.le_ceil (lo j), Int.floor_le (hi j)]

theorem log_le_log_add {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y + y * δ) :
    log x ≤ log y + δ := by
  rw [← sub_le_iff_le_add', ← Real.log_div hx.ne' hy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  linarith

private theorem log_widen {r ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ) :
    log (2 * (exp r + exp (r+ℓ)) + 1) ≤
      log (2 * ⌊exp (r+ℓ)⌋ + 1 : ℝ) + 4 * exp (-ℓ) := by
  have h₁ := one_le_exp_iff.mpr hr
  have h₂ := one_le_exp_iff.mpr (add_nonneg hr hℓ)
  have hf := Int.lt_floor_add_one (exp (r+ℓ))
  have hy : exp (r+ℓ) ≤ 2 * ⌊exp (r+ℓ)⌋ + 1 := by linarith
  refine log_le_log_add (by positivity) (lt_of_lt_of_le (exp_pos _) hy) ?_
  have h₃ := mul_le_mul_of_nonneg_right hy (exp_pos (-ℓ)).le
  rw [← exp_add, add_neg_cancel_right] at h₃
  linarith

theorem log_range_sub [Finite J] (b : Module.Basis S ℤ (𝓞 K)) (f : X → J → 𝓞 K)
    (hr : ∀ j, 0 ≤ r j)
    (h : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j))
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    log (Set.range (fun z : X × Box S (fun j => r j + ℓ) =>
      f z.1 - z.2.val b)).ncard ≤
      log (Nat.card (Box S (fun j => r j + ℓ))) + Nat.card (J × S) * (4 * exp (-ℓ)) := by
  let := Fintype.ofFinite J
  let := Fintype.ofFinite S
  let c (y : J → 𝓞 K) (k : J × S) := b.equivFun (y k.1) k.2
  have hc : Function.Injective c := fun _ _ he => funext fun j =>
    b.equivFun.injective (funext fun i => congrFun he (j,i))
  let hi (k : J × S) := exp (r k.1) + exp (r k.1 + ℓ)
  refine (log_range_le _ c hc (fun k => -hi k) hi ?_).trans ?_
  · rintro ⟨x,y⟩ ⟨j,i⟩
    simp only [hi, c, Pi.sub_apply, map_sub, Int.cast_sub]
    exact abs_le.mp ((abs_sub _ _).trans (add_le_add (h x j i) (y.val_bound b j i)))
  · rw [log_card_Box, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sub_neg_eq_add, ← two_mul]
    exact log_widen (hr _) hℓ

open Filter

theorem eventually_injOn_modO [NumberField K] {s : Set (𝓞 K)} (hs : s.Finite) :
    ∀ᶠ m : ℕ in atTop, Set.InjOn (modO m) s := by
  let b := NumberField.RingOfIntegers.basis K
  refine hs.eventually_all.mpr fun x _ => hs.eventually_all.mpr fun y _ => ?_
  have hh : ∀ᶠ m : ℕ in atTop, ∀ i, (b.equivFun (x-y) i).natAbs < m :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  filter_upwards [hh] with m hm hxy
  have hz : modO m (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [← sub_eq_zero]
  refine b.equivFun.injective ?_
  rw [map_zero]
  funext i
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (m : ℤ)) _ (by simpa using hm i)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ModO.equiv_modO, hz]
  simp

omit [Nonempty X] in
theorem exists_bound (b : Module.Basis S ℤ (𝓞 K)) (f : X → 𝓞 K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x i, |(b.equivFun (f x) i : ℝ)| ≤ exp R := by
  obtain ⟨R, hR⟩ := Finite.exists_le
    (fun p : X × S => |(b.equivFun (f p.1) p.2 : ℝ)|)
  refine ⟨max R 0, le_max_right _ _, fun x i => (hR (x,i)).trans ?_⟩
  linarith [le_max_left R 0, Real.add_one_le_exp (max R 0)]

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

end
end
end

/- OAI/NumberTheory/Beal/SectorTap/Site.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone MeasureTheory

variable {I J : Sector} {H s D : ℝ}

private theorem width_le_add
    {p : Plane} (hH : 0 ≤ H) (Q : Sector)
    (h : ∀ r ∈ I, r ∉ J → 0 < temp r p → r ∈ Q ∧ temp r p ≤ H) :
    I.width (fun r => max (temp r p) 0)
      ≤ J.width (fun r => max (temp r p) 0) + Q.mass * H := by
  let f (r : ℝ) := max (temp r p) 0
  have hf (r) : 0 ≤ f r := le_max_right ..
  have hi : Integrable f slopeVol := (integrable_temp p).sup (integrable_const _)
  change I.width f ≤ J.width f + _
  rw [← Q.width_const]
  unfold Sector.width
  rw [← integral_indicator I.measurableSet, ← integral_indicator J.measurableSet,
    ← integral_indicator Q.measurableSet]
  rw [← integral_add (hi.indicator J.measurableSet)
    ((integrable_const _).indicator Q.measurableSet)]
  refine integral_mono (hi.indicator I.measurableSet)
    ((hi.indicator J.measurableSet).add ((integrable_const _).indicator Q.measurableSet)) ?_
  intro r
  have hj : 0 ≤ (J : Set ℝ).indicator f r := Set.indicator_nonneg (fun _ _ => hf _) _
  have hq : 0 ≤ (Q : Set ℝ).indicator (fun _ => H) r := Set.indicator_nonneg (fun _ _ => hH) _
  dsimp only
  by_cases hr : r ∈ (I : Set ℝ)
  · rw [Set.indicator_of_mem hr]
    by_cases hrj : r ∈ (J : Set ℝ)
    · rw [Set.indicator_of_mem hrj]
      exact le_add_of_nonneg_right hq
    · rcases le_or_gt (temp r p) 0 with hn | hp
      · exact (max_le hn le_rfl).trans (add_nonneg hj hq)
      · obtain ⟨hrq, ht⟩ := h r hr hrj hp
        rw [Set.indicator_of_mem (SetLike.mem_coe.mpr hrq)]
        exact (max_le ht hH).trans (le_add_of_nonneg_left hj)
  · rw [Set.indicator_of_notMem hr]
    exact add_nonneg hj hq

private theorem base_line (hle : J ≤ I) (hside : J.lo = I.lo ∨ J.hi = I.hi)
    (hD : I.hi - I.lo ≤ D) {w : ℝ} (hw : 0 < w) :
    ∃ (a : Plane) (Q : Sector), Q.hi - Q.lo = w ∧
      (∀ r ∈ J, 0 ≤ temp r a) ∧ (∀ r ∈ I, temp r a ≤ D) ∧
      (∀ r ∈ I, r ∉ J → -w < temp r a → r ∈ Q ∧ temp r a ≤ 0) := by
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp hle
  rcases hside with h | h
  · refine ⟨!₂[-1, J.hi], ⟨J.hi, J.hi + w, by linarith⟩, by dsimp; ring, ?_, ?_, ?_⟩
    all_goals simp [Sector.mem_iff, temp]
    all_goals grind
  · refine ⟨!₂[1, -J.lo], ⟨J.lo - w, J.lo, by linarith⟩, by dsimp; ring, ?_, ?_, ?_⟩
    all_goals simp [Sector.mem_iff, temp]
    all_goals grind

theorem exists_site (hle : J ≤ I) (hside : J.lo = I.lo ∨ J.hi = I.hi)
    (hD : I.hi - I.lo ≤ D) (hH : 0 ≤ H) (hs : 0 < s) :
    ∃ p : Plane, (∀ r ∈ J, H ≤ temp r p) ∧
      I.width (fun r => max (temp r p) 0) ≤ H * (1 + s*D) ∧
      I.width (fun r => max (temp r p) 0) ≤
        J.width (fun r => max (temp r p) 0) + H * s⁻¹ := by
  obtain ⟨a, Q, hw, hj, hi, hq⟩ := base_line hle hside hD (inv_pos.mpr hs)
  have : 0 < D := lt_of_lt_of_le (sub_pos.mpr I.lt) hD
  let p := H • (up 1 + s • a)
  have hp (r) : temp r p = H * (1 + s * temp r a) := by simp only [p, temp_smul, temp_add, temp_up]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro r hr
    rw [hp]
    exact le_mul_of_one_le_right hH
      (le_add_of_nonneg_right (mul_nonneg hs.le (hj r hr)))
  · calc
      _ ≤ I.width (fun _ => H * (1 + s*D)) := by
        refine I.width_mono (fun r hr => max_le ?_ (by positivity))
        rw [hp]
        gcongr
        exact hi r hr
      _ ≤ _ := by
        rw [I.width_const]
        exact mul_le_of_le_one_left (by positivity) I.mass_le_one
  · refine (width_le_add hH Q ?_).trans (add_le_add le_rfl ?_)
    · intro r hr hn
      rw [hp]
      intro h
      have ht := pos_of_mul_pos_right h hH
      have : -s⁻¹ < temp r a := by
        apply lt_of_mul_lt_mul_left _ hs.le
        rw [mul_neg, mul_inv_cancel₀ hs.ne']
        linarith
      obtain ⟨hrq, hre⟩ := hq r hr hn this
      exact ⟨hrq, mul_le_of_le_one_right hH (by simpa using
        (mul_nonpos_of_nonneg_of_nonpos hs.le hre))⟩
    · rw [mul_comm Q.mass]
      exact mul_le_mul_of_nonneg_left (Q.mass_le_sub.trans hw.le) hH

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

end
end
end

/- OAI/NumberTheory/Beal/SectorTap/SweepBasis.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open NumberField Module Real Filter

variable (K : Type) [Field K] [NumberField K]

theorem sweep_basis : ∀ᶠ d in atTop, ∃ b : Basis (K →+* ℂ) ℤ (𝓞 K),
    (∀ (x : 𝓞 K) r, (∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp r) →
      ∀ i, |(b.equivFun x i : ℝ)| ≤ exp (r + d)) ∧
    ∀ (x : 𝓞 K) r, (∀ i, |(b.equivFun x i : ℝ)| ≤ exp r) →
      ∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp (r + d) := by
  classical
  let b := (RingOfIntegers.basis K).reindex (equivReindex K).symm
  obtain ⟨c,hc⟩ : ∃ c, ∀ (x : 𝓞 K) i, |(b.equivFun x i : ℝ)| ≤ c * house (x : K) := by

    have h := house.basis_repr_norm_le_const_mul_house K
    simp only [Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm, integralBasis_repr_apply,
      eq_intCast, Rat.cast_intCast, Complex.norm_intCast] at h
    simp only [b, Basis.equivFun_apply, Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    exact ⟨_,h⟩
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop c),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (ModO.repConstant b))] with d hd hd'
  refine ⟨b,fun x r h i => ?_, fun x r h σ => ?_⟩
  · have hx : house (x : K) ≤ exp r := (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr h
    rw [add_comm, exp_add]
    exact (hc x i).trans (mul_le_mul hd hx (house_nonneg _) (exp_pos _).le)
  · rw [add_comm, exp_add]
    exact (ModO.norm_le b x σ (exp_pos _).le h).trans
      (mul_le_mul_of_nonneg_right hd' (exp_pos _).le)

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

end
end
end

/- OAI/NumberTheory/Beal/SectorTap/Definitions.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Cone Filter NumberField
open OAI.SetTheory (not_countableInterFilter_iff_exists_tendsto_atTop)

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {K : Type} [Field K]

structure World.HasTapMod (W : World L) (c : Cut) (d : ℝ) (m : ℕ)
    (x : W.Val (fun _ => 𝓞 K)) : Prop where
  typed : W.Typed c.I x
  floor : W.At 0 x
  send {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, 𝓞 K →+ G i) (h : ∀ i z, φ i (m • z) = 0) :
    W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (x i w))

namespace SectorTap

def seq (u : Ultrafilter ι) (i : ι) : ℕ := by
  classical
  exact if h : ¬ CountableInterFilter u.toFilter then
    ((not_countableInterFilter_iff_exists_tendsto_atTop u).mp h).choose i + 1
  else 1

instance (i : ι) : NeZero (seq u i) := by
  constructor
  unfold seq
  split <;> simp

theorem seq_tendsto [Fact (¬ CountableInterFilter u.toFilter)] : Tendsto (seq u) u atTop := by
  have h : ¬ CountableInterFilter u.toFilter := Fact.out
  have hf := (not_countableInterFilter_iff_exists_tendsto_atTop u).mp h
  refine tendsto_atTop_mono ?_ hf.choose_spec
  intro i
  simp [seq, h]

end SectorTap

namespace Read

variable [NumberField K]
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

def tapMod (c : Cut) (d : ℝ) (m : ℕ) (x : X → 𝓞 K) : Read L (fun _ => A) :=
  if h : m = 0 then
    (Probe.mask (I := c.I) c.J 0 (up d)).read (fun i y => modO (SectorTap.seq u i) (x y))
  else
    letI : NeZero m := ⟨h⟩
    (Probe.mask (I := c.I) c.J 0 (up d)).read (fun _ y => modO m (x y))

theorem tapMod_ne_zero (c : Cut) (d : ℝ) (m : ℕ) [NeZero m] (x : X → 𝓞 K) :
    (tapMod c d m x : Read L (fun _ => A)) =
      (Probe.mask (I := c.I) c.J 0 (up d)).read (fun _ y => modO m (x y)) := by
  rw [tapMod, dite_eq_right (NeZero.ne m)]

theorem tapMod_exact (c : Cut) (d : ℝ) (x : X → 𝓞 K) :
    (tapMod c d 0 x : Read L (fun _ => A)) =
      (Probe.mask (I := c.I) c.J 0 (up d)).read (fun i y => modO (SectorTap.seq u i) (x y)) := by
  rw [tapMod, dite_eq_left rfl]

end Read
end OAI.NumberTheory.Beal.ProbeCalculus

end
end
end

/- OAI/NumberTheory/Beal/SectorTap/Extension.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y}

structure Extension (A : Env X) (f : Y → X)
    (e : Read L (fun _ => B)) (δ : ℝ) : Prop where
  loc : B.Local A f
  ub {r s : Read L (fun _ => A)} {d : Asymptotic u} :
    (r.comap (fun _ => f)).UB (s.comap (fun _ => f) ⊔ e) d →
    r.UB s (d + Asymptotic.const u δ)
  bound {r s : Read L (fun _ => A)} {d : Asymptotic u} :
    (r.comap (fun _ => f)).Bound (s.comap (fun _ => f) ⊔ e) d →
    r.Bound s (d + Asymptotic.const u δ)

namespace Extension

variable {f : Y → X} {e : Read L (fun _ => B)} {δ : ℝ}
variable {W : World L} {y : W.Val (fun _ => Y)}

theorem loc_ev (h : Extension A f e δ) : ∀ᶠ _ in (u : Filter ι), B.Local A f :=
  .of_forall fun _ => h.loc

theorem sees (h : Extension A f e δ)
    {r : Read L (fun _ => A)} :
    W.Sees (r.comap (B := fun _ => B) (fun _ => f)) y ↔
      W.Assigns (fun _ => B) y ∧ W.Sees r (fun i w => f (y i w)) :=
  World.sees_comap (.of_forall fun _ => h.loc)

theorem sees_sup (h : Extension A f e δ)
    {r : Read L (fun _ => A)} :
    W.Sees (r.comap (fun _ => f) ⊔ e) y ↔
      W.Sees r (fun i w => f (y i w)) ∧ W.Sees e y := by
  rw [World.sees_sup, h.sees]
  exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨a,b⟩, fun ⟨a,b⟩ => ⟨⟨b.assigns,a⟩,b⟩⟩

theorem ub_of_le (h : Extension A f e δ)
    {r s : Read L (fun _ => A)}
    (hle : ∀ (W : World L) (y : W.Val (fun _ => Y)), W.Sees e y →
      W.Sees s (fun i w => f (y i w)) → W.Sees r (fun i w => f (y i w))) :
    r.UB s (Asymptotic.const u δ) := by
  rw [← zero_add (Asymptotic.const _ _)]
  refine h.ub <| Read.ub_zero <| Read.le_iff.mpr fun W y => ?_
  rw [h.sees_sup, h.sees]
  exact fun ⟨hs,he⟩ => ⟨he.assigns, hle W y he hs⟩

theorem comp [Finite Z] [Nonempty Z] {C : Env Z} {g : Z → Y}
    {e' : Read L (fun _ => C)} {δ' : ℝ}
    (h : Extension A f e δ) (k : Extension B g e' δ') :
    Extension A (fun z => f (g z)) (e.comap (fun _ => g) ⊔ e') (δ' + δ) where
  loc := h.loc.comp k.loc
  ub {r s d} hyp := by
    rw [map_add, ← add_assoc]
    refine h.ub <| k.ub ?_
    rwa [Read.comap_sup k.loc_ev, Read.comap_comap h.loc_ev k.loc_ev,
      Read.comap_comap h.loc_ev k.loc_ev, sup_assoc]
  bound {r s d} hyp := by
    rw [map_add, ← add_assoc]
    refine h.bound <| k.bound ?_
    rwa [Read.comap_sup k.loc_ev, Read.comap_comap h.loc_ev k.loc_ev,
      Read.comap_comap h.loc_ev k.loc_ev, sup_assoc]

theorem fresh_tap (L : Series u) (J : Sector) (p : Plane) {I : Sector}
    (g : X × Y → Z) (hg : (A.prod (Env.atom J Y)).Typed I g)
    (hr : ∀ x, Function.Injective (fun y => g (x,y)))
    (hδ : I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard
          - J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y) ≤ δ) :
    Extension A Prod.fst (Read.tap p (fun _ => g) :
      Read L (fun _ => A.prod (Env.atom J Y))) δ := by
  let E := Read.tap p (fun _ => g) (L := L) (A := fun _ => A.prod (Env.atom J Y))
  let D := Read.tap p (fun _ => id) (L := L) (A := fun _ => A)
  let T := Read.tap p (fun _ => id) (L := L) (A := fun _ => Env.atom J Y)
  let price := I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard
  have he : E.UB ⊥ (Asymptotic.const u price) := by
    simpa [Asymptotic.mk_const] using Read.tap_ub (L := L) p 0 (.of_forall fun _ => hg)
  have hc : Asymptotic.const u price - T.cost ≤ Asymptotic.const u δ := by
    unfold T
    rw [Read.cost_tap_atom, Asymptotic.mk_const, ← map_sub]
    exact Asymptotic.const_le.mpr hδ
  have ht : T.right (fun _ => A) ≤ E ⊔ D.left _ := by
    unfold Read.right Read.left T D
    unfold E
    rw [Read.comap_tap (.of_forall fun _ => Env.local_snd),
      Read.comap_tap (.of_forall fun _ => Env.local_fst)]
    refine Read.le_iff.mpr fun W z => ?_
    simp only [World.sees_sup, World.sees_tap, id_eq]
    rintro ⟨⟨ha, he⟩, -, hd⟩
    refine ⟨ha, (he.pair hd).of_factors <| .of_forall fun i w v h => hr (z i w).1 ?_⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact h₁.trans (by rw [h₂])
  exact ⟨Env.local_fst,
    fun h => (Read.ub_fresh he ht h).weaken (add_le_add le_rfl hc),
    fun h => (Read.bound_fresh he.bound ht h).weaken (add_le_add le_rfl hc)⟩

end Extension
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

end
end
end

/- OAI/NumberTheory/Beal/SectorTap/SweepPrice.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone Real
open scoped BigOperators

open Equiv

private theorem zig_bound (n : ℤ) : (intEquivNat n : ℝ) ≤ 2 * |(n : ℝ)| := by
  have h : (intEquivNat n : ℤ) ≤ 2 * |n| := by
    cases n with
    | ofNat k =>
      change ((2 * k : ℕ) : ℤ) ≤ _
      simp
    | negSucc k =>
      change ((2 * k + 1 : ℕ) : ℤ) ≤ _
      rw [abs_of_neg (Int.negSucc_lt_zero k)]
      omega
  exact_mod_cast h

private def charge (s : ℝ) (n : ℤ) : ℝ :=
  s + (intEquivNat n + 1) * exp (-s)

private theorem charge_kraft (s : ℝ) (t : Finset ℤ) :
    ∑ n ∈ t, exp (-charge s n) ≤ 1 := by
  let E := exp (-s)
  let q := exp (-E)
  have hq : 0 ≤ q := (exp_pos _).le
  have hq' : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (exp_pos _))
  have h1q := sub_pos.mpr hq'
  have hs := intEquivNat.hasSum_iff.mpr
    ((hasSum_geometric_of_lt_one hq hq').mul_right (1-q))
  rw [inv_mul_cancel₀ h1q.ne'] at hs
  simp only [Function.comp_def] at hs
  refine le_trans ?_ (sum_le_hasSum t (by intros; positivity) hs)
  have h : q * E ≤ 1-q := by
    rw [le_sub_iff_add_le, ← mul_add_one]
    exact (mul_le_mul_of_nonneg_left (add_one_le_exp E) hq).trans
      (le_of_eq (by simp [q, ← exp_add]))
  refine Finset.sum_le_sum fun n _ => le_trans ?_ (mul_le_mul_of_nonneg_left h (pow_nonneg hq _))
  unfold q
  rw [show -charge s n = intEquivNat n * -E + (-E + -s) by unfold charge E; ring,
    exp_add, exp_nat_mul, exp_add]

private theorem charge_le {s : ℝ} (hs : 0 ≤ s) (z : ℂ) :
    charge s ⌊z.re + z.im⌋ ≤ (s + 5) + ‖z‖^2 * (2 * exp (-s)^2) := by
  have hf : |(⌊z.re + z.im⌋ : ℝ)| ≤ 2 * ‖z‖ + 1 := by
    have hr := abs_le.mp (Complex.abs_re_le_norm z)
    have hi := abs_le.mp (Complex.abs_im_le_norm z)
    rw [abs_le]
    constructor
    · linarith [Int.lt_floor_add_one (z.re + z.im)]
    · linarith [Int.floor_le (z.re + z.im)]
  unfold charge
  calc
    _ ≤ s + (2 * (2 * ‖z‖ + 1) + 1) * exp (-s) := by
      grw [zig_bound, hf]
    _ ≤ _ := by
      have he : exp (-s) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
      linear_combination 3 * he + 2 * (sq_nonneg (‖z‖ * exp (-s) - 1))

theorem tap_floor_bound {ι : Type} {u : Ultrafilter ι} (L : Series u)
    {X : Type} [Fintype X] [Nonempty X] {E : Env X} {J : Sector}
    {a b s : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) (z : X → ℂ)
    (ht : E.Typed J z) (hm : (𝔼 x, ‖z x‖^2) ≤ exp s ^ 2) :
    let f : ι → X → ℤ := fun _ x => ⌊(z x).re + (z x).im⌋
    (Read.tap (up b) f : Read L (fun _ => E)).Bound (Read.tap (up a) f)
      (Asymptotic.const u (J.mass * (b - a) * (s + 7))) := by
  refine (Read.tap_bound _ _ (.of_forall fun _ => ht.post (fun v => ⌊v.re + v.im⌋))
    (fun _ => charge s) (.of_forall fun _ t _ => charge_kraft s t)).weaken ?_
  simp only [temp_up, max_eq_left (sub_nonneg.mpr hab), Sector.width_const, tsum_fintype,
    Nat.card_eq_fintype_card, Asymptotic.mk_const, Asymptotic.const_le]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg J.mass_pos.le (sub_nonneg.mpr hab))
  rw [← Finset.card_univ, ← Finset.expect_eq_sum_div_card]
  refine (Finset.expect_le_expect fun x _ => charge_le hs (z x)).trans ?_
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.expect_mul]
  grw [hm]
  rw [mul_left_comm, ← mul_pow, ← exp_add, add_neg_cancel, exp_zero]
  linarith

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

end
end
end

/- OAI/NumberTheory/Beal/SectorTap/Basic.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.World

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K]
variable {c : Cut} {d e : ℝ} {m n : ℕ}
variable {x y : W.Val (fun _ => 𝓞 K)}

theorem hasTapMod_const (W : World L) (c : Cut) (d : ℝ) (m : ℕ) (x : ι → 𝓞 K) :
    W.HasTapMod c d m (fun i _ => x i) where
  typed := typed_const ..
  floor := at_const ..
  send _ _ := has_const ..

@[simp] theorem hasTapMod_zero : W.HasTapMod c d m (0 : W.Val (fun _ => 𝓞 K)) :=
  hasTapMod_const _ _ _ _ 0

theorem HasTapMod.congr (hx : W.HasTapMod c d m x) (h : ∀ᶠ i in u, x i = y i) :
    W.HasTapMod c d m y where
  typed := hx.typed.congr h
  floor := hx.floor.congr h
  send φ hφ := (hx.send φ hφ).congr <| h.mono fun _ hi => by simp [hi]

theorem HasTapMod.mono (hx : W.HasTapMod c d m x) (h : e ≤ d) :
    W.HasTapMod c e m x where
  typed := hx.typed
  floor := hx.floor
  send φ hφ := (hx.send φ hφ).mono <| Probe.mask_mono c.le (by simp [h])

theorem HasTapMod.dvd (hx : W.HasTapMod c d m x) (h : n ∣ m) :
    W.HasTapMod c d n x where
  typed := hx.typed
  floor := hx.floor
  send φ hφ := hx.send φ <| by
    obtain ⟨k, rfl⟩ := h
    intro i z
    rw [mul_smul, hφ]

theorem HasTapMod.send_exact {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (hx : W.HasTapMod c d 0 x) (φ : ∀ i, 𝓞 K →+ G i) :
    W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (x i w)) :=
  hx.send φ (by simp)

theorem HasTapMod.add (hx : W.HasTapMod c d m x) (hy : W.HasTapMod c d m y) :
    W.HasTapMod c d m (x + y) where
  typed := hx.typed.add hy.typed
  floor := hx.floor.add hy.floor
  send φ hφ := by
    simp only [Pi.add_apply, map_add]
    exact (hx.send φ hφ).add (hy.send φ hφ)

theorem HasTapMod.map {K' : Type} [Field K']
    (hx : W.HasTapMod c d m x) (f : ι → (𝓞 K →+ 𝓞 K')) :
    W.HasTapMod c d m (fun i w => f i (x i w)) where
  typed := hx.typed.map _
  floor := hx.floor.map _
  send φ hφ := hx.send (fun i => (φ i).comp (f i)) (by
    intro i z
    rw [AddMonoidHom.comp_apply, map_nsmul, hφ])

theorem HasTapMod.neg (hx : W.HasTapMod c d m x) :
    W.HasTapMod c d m (-x) :=
  hx.map fun _ => -AddMonoidHom.id _

theorem HasTapMod.sub (hx : W.HasTapMod c d m x) (hy : W.HasTapMod c d m y) :
    W.HasTapMod c d m (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem HasTapMod.mul_left (hx : W.HasTapMod c d m x) (a : 𝓞 K) :
    W.HasTapMod c d m (fun i w => a * x i w) :=
  hx.map fun _ => AddMonoidHom.mulLeft a

theorem HasTapMod.mul_right (hx : W.HasTapMod c d m x) (a : 𝓞 K) :
    W.HasTapMod c d m (fun i w => x i w * a) :=
  hx.map fun _ => AddMonoidHom.mulRight a

theorem hasTapMod_sum {κ : Type*} {x : κ → W.Val (fun _ => 𝓞 K)} {s : Finset κ}
    (h : ∀ j ∈ s, W.HasTapMod c d m (x j)) :
    W.HasTapMod c d m (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj hs =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add <| hs (fun k hk => h k (by simp [hk]))

theorem hasTapMod_pointwise_sum {κ : Type*} {x : κ → W.Val (fun _ => 𝓞 K)} {s : Finset κ}
    (h : ∀ j ∈ s, W.HasTapMod c d m (x j)) :
    W.HasTapMod c d m (fun i w => ∑ j ∈ s, x j i w) := by
  simpa only [← Finset.sum_apply] using hasTapMod_sum h

theorem has_mask_of_ker_le
    {X G H : ι → Type} [∀ i, AddGroup (X i)]
    [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
    {I J : Sector} (hle : J ≤ I) {a b : Plane} {x : W.Val X}
    (p : ∀ i, X i →+ G i) (q : ∀ i, X i →+ H i)
    (h : ∀ i z, p i z = 0 → q i z = 0)
    (hp : W.Has (Probe.mask (I := I) J a b) (fun i w => p i (x i w))) :
    W.Has (Probe.mask (I := I) J a b) (fun i w => q i (x i w)) := by
  have hr : W.Has (Probe.mask (I := I) J a b) (fun i w => (p i).rangeRestrict (x i w)) :=
    has_mask_of_injective hle (fun i => (p i).range.subtype)
      (.of_forall fun _ => Subtype.val_injective) hp
  let f (i : ι) : (p i).range →+ H i :=
    (p i).rangeRestrict.liftOfSurjective (p i).rangeRestrict_surjective
      ⟨q i, fun z hz => h i z <| congrArg Subtype.val hz⟩
  refine (hr.mask_map hle f).congr <| .of_forall fun i => funext fun _ => ?_
  exact AddMonoidHom.liftOfRightInverse_comp_apply ..

theorem HasTapMod.of_mul [NumberField K] {a : 𝓞 K}
    (hx : W.HasTapMod c d 0 (fun i w => a * x i w)) (ha : a ≠ 0) :
    W.HasTapMod c d 0 x where
  typed := hx.typed.of_factors <| .of_forall fun _ _ _ => mul_left_cancel₀ ha
  floor := hx.floor.of_factors <| .of_forall fun _ _ _ => mul_left_cancel₀ ha
  send {G} _ _ φ _ := by
    let p (i : ι) := Ideal.span {a * Nat.card (G i)}
    have (i : ι) : Finite (𝓞 K ⧸ p i) :=
      Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [p, ha, Nat.card_pos.ne'])
    let q (i : ι) := (Ideal.Quotient.mk (p i)).toAddMonoidHom
    refine has_mask_of_ker_le c.le
      (fun i => (q i).comp (AddMonoidHom.mulLeft a)) φ ?_ (hx.send_exact q)
    intro i z hz
    have : a * Nat.card (G i) ∣ a * z :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    obtain ⟨t, rfl⟩ := (mul_dvd_mul_iff_left ha).mp this
    rw [← nsmul_eq_mul, map_nsmul, card_nsmul_eq_zero']

section

variable [NumberField K] [NeZero m]

theorem HasTapMod.send_mod (hx : W.HasTapMod c d m x) :
    W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => modO m (x i w)) :=
  hx.send (fun _ => (modO m).toAddMonoidHom) (by simp)

theorem hasTapMod_iff_mod (ht : W.Typed c.I x) (hf : W.At 0 x) :
    W.HasTapMod c d m x ↔
      W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => modO m (x i w)) := by
  refine ⟨HasTapMod.send_mod, fun h => ⟨ht, hf, fun φ hφ =>
    has_mask_of_ker_le c.le (fun _ => (modO m).toAddMonoidHom) φ ?_ h⟩⟩
  intro i z hz
  obtain ⟨t, rfl⟩ := modO_eq_zero.mp hz
  rw [← nsmul_eq_mul, hφ]

end

theorem hasTapMod_of_at (ht : W.Typed c.I x) (hf : W.At 0 x)
    {a : Plane} (ha : W.At a x) (hd : ∀ r ∈ c.J, d ≤ temp r a) :
    W.HasTapMod c d m x where
  typed := ht
  floor := hf
  send φ _ := by
    have htx := ht.map fun i => φ i
    refine (has_sup.mpr ⟨has_tap.mpr ⟨htx, hf.map _⟩,
      has_tap.mpr ⟨htx, ha.map _⟩⟩).mono ?_
    rw [Probe.mask, Probe.focus_le_iff c.le le_sup_left, Probe.res_sup _ _ c.le,
      Probe.res_tap a c.le]
    exact le_sup_of_le_right (Probe.tap_mono (by simpa))

theorem hasTapMod_of_nonpos (ht : W.Typed c.I x) (hf : W.At 0 x) (hd : d ≤ 0) :
    W.HasTapMod c d m x :=
  hasTapMod_of_at ht hf hf (by simp [hd])

theorem at_of_mask
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x : W.Val G} {I J : Sector} {a b : Plane}
    (h : J ≤ I) (ht : W.Typed J x)
    (hx : W.Has (Probe.mask (I := I) J a b) x) :
    W.At b x := by
  have hr := (has_res h).mpr ⟨ht, hx⟩
  rw [Probe.res_mask _ _ h] at hr
  exact (has_tap.mp hr).2

theorem HasTapMod.at_mod [NumberField K] [NeZero m]
    (hx : W.HasTapMod c d m x) (ht : W.Typed c.J x) :
    W.At (up d) (fun i w => modO m (x i w)) :=
  at_of_mask c.le (ht.map _) hx.send_mod

theorem Has.change_focus
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x : W.Val G} {I J : Sector} {a b : Plane} {P : Probe L J G}
    (hx : W.Has (P.focus I a) x) (h : J ≤ I) (hb : W.At b x) :
    W.Has (P.focus I b) x := by
  refine (has_sup.mpr ⟨hx, has_tap.mpr ⟨hx.typed, hb⟩⟩).mono ?_
  rw [Probe.focus_le_iff h le_sup_right, Probe.res_sup _ _ h, Probe.res_focus _ _ h]
  exact le_sup_left

theorem HasTapMod.shift {t : ℝ}
    (hx : W.HasTapMod c d m x) (hf : W.At (-up t) x) :
    (W.shift (up t)).HasTapMod c (d+t) m x where
  typed := shift_typed.mpr hx.typed
  floor := shift_at.mpr (by simpa)
  send φ hφ := by
    have h := (has_shift (a := up t)).mpr (hx.send φ hφ)
    rw [Probe.shift_mask _ _ _ c.le] at h
    rw [up_add]
    exact h.change_focus c.le (shift_at.mpr (by simpa using hf.map fun i => φ i))

theorem shift_hasTapMod {t : ℝ} (ht : 0 ≤ t) :
    (W.shift (-up t)).HasTapMod c d m x ↔
      W.At (up t) x ∧ W.HasTapMod c (d+t) m x := by
  constructor
  · intro h
    refine ⟨by simpa [shift_at] using h.floor, ?_⟩
    have h2 := h.shift (t := t) (h.floor.cool (by simp [ht]))
    rwa [shift_shift, neg_add_cancel, shift_zero] at h2
  · rintro ⟨hf, h⟩
    have h2 := h.shift (t := -t) (by simpa [up_neg])
    rwa [up_neg, add_neg_cancel_right] at h2

theorem HasTapMod.subtest (hx : W.HasTapMod c d m x) {J : Sector} (hJ : J ≤ c.J) :
    W.HasTapMod ⟨c.I, J, hJ.trans c.le⟩ d m x where
  typed := hx.typed
  floor := hx.floor
  send φ hφ := by
    change W.Has (Probe.mask (I := c.I) J 0 (up d)) _
    have h := hx.send φ hφ
    refine (has_sup.mpr ⟨h, has_tap.mpr ⟨h.typed, hx.floor.map _⟩⟩).mono ?_
    rw [Probe.mask, Probe.focus_le_iff (hJ.trans c.le) le_sup_right,
      Probe.res_sup _ _ (hJ.trans c.le)]
    refine le_sup_of_le_left ?_
    rw [← Probe.res_res _ c.le hJ, Probe.res_mask _ _ c.le, Probe.res_tap _ hJ]

private theorem hasTapMod_widen_iff {I : Sector}
    (h : c.I ≤ I) (ht : W.Typed c.I x) :
    W.HasTapMod ⟨I, c.J, c.le.trans h⟩ d m x ↔ W.HasTapMod c d m x := by
  constructor
  · intro hx
    refine ⟨ht, hx.floor, fun φ hφ => ?_⟩
    rw [Probe.mask, ← Probe.res_focus_mid _ _ h c.le, has_res h]
    exact ⟨ht.map _, hx.send φ hφ⟩
  · intro hx
    refine ⟨ht.mono h, hx.floor, fun φ hφ => ?_⟩
    refine ((has_res h).mp ?_).2
    change W.Has ((Probe.mask (I := I) c.J 0 (up d)).res c.I) _
    rw [Probe.mask, Probe.res_focus_mid _ _ h c.le]
    exact hx.send φ hφ

theorem HasTapMod.change (hx : W.HasTapMod c d m x)
    {c' : Cut} (ht : W.Typed c'.I x) (hJ : c'.J ≤ c.J) :
    W.HasTapMod c' d m x := by
  rw [← hasTapMod_widen_iff (I := c.I ⊔ c'.I) le_sup_right ht]
  exact (hasTapMod_widen_iff le_sup_left (hx.subtest hJ).typed).mpr (hx.subtest hJ)

section

variable [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {z : W.Val (fun _ => X)} {f : X → 𝓞 K}

theorem sees_tapMod_ne_zero [NeZero m] (hf : A.Typed c.I f) :
    W.Sees (Read.tapMod (A := A) c d m f) z ↔
      W.Assigns (fun _ => A) z ∧ W.HasTapMod c d m (fun i w => f (z i w)) := by
  rw [Read.tapMod_ne_zero, sees_read (by exact .of_forall fun _ => hf.post _)]
  refine and_congr_right fun hz => ?_
  rw [hasTapMod_iff_mod (hz.typed (.of_forall fun _ => hf)) (hz.zero.map _)]

theorem sees_tapMod_of (hf : A.Typed c.I f)
    (hz : W.Assigns (fun _ => A) z) (h : W.HasTapMod c d m (fun i w => f (z i w))) :
    W.Sees (Read.tapMod (A := A) c d m f) z := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Read.tapMod_exact, sees_read (by exact .of_forall fun _ => hf.post _)]
    exact ⟨hz, h.send_exact fun i => (modO (SectorTap.seq u i)).toAddMonoidHom⟩
  · have : NeZero m := ⟨hm⟩
    exact (sees_tapMod_ne_zero hf).mpr ⟨hz, h⟩

end

end OAI.NumberTheory.Beal.ProbeCalculus.World

end
end
end

/- OAI/NumberTheory/Beal/SectorTap/Casting.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone Filter NumberField Real

def fee (n H D R ℓ : ℝ) : ℝ :=
  H * n * (R + 14 + 4*D) * exp (-ℓ/4)

theorem fee_tendsto (n H D R : ℝ) :
    Tendsto (fee n H D R) atTop (nhds 0) := by
  have ht : Tendsto (fun ℓ : ℝ => -ℓ/4) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_div_const (by norm_num)
  unfold fee
  simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (H*n*(R+14+4*D))

private theorem absorb {D R ℓ : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) :
    (4 * (1+D) + (R+2*ℓ+2)) * (exp (ℓ/2))⁻¹ ≤
      (R + 14 + 4*D) * exp (-ℓ/4) := by
  rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_assoc, ← exp_add,
    show -ℓ/4 + ℓ/2 = ℓ/4 by ring]
  have hv := Real.add_one_le_exp (ℓ/4)
  have hw : 1 ≤ exp (ℓ/4) := one_le_exp_iff.mpr (by positivity)
  nlinarith

private theorem fee_bound {n H D R ℓ w v x y : ℝ}
    (hn : 0 ≤ n) (hH : 0 ≤ H) (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hw : 0 ≤ w) (hy : 0 ≤ y)
    (hu : w ≤ H * (1 + exp (ℓ/2) * D))
    (hv : w ≤ v + H * (exp (ℓ/2))⁻¹)
    (hb : y ≤ n * (R+2*ℓ+2))
    (hx : x ≤ y + n * (4 * exp (-ℓ))) :
    w*x - v*y ≤ fee n H D R ℓ := by
  have hs : 1 ≤ exp (ℓ/2) := one_le_exp_iff.mpr (by positivity)
  have hu' : w ≤ H * (exp (ℓ/2) * (1+D)) :=
    hu.trans (mul_le_mul_of_nonneg_left (by linarith) hH)
  calc
    _ = w * (x-y) + (w-v)*y := by ring
    _ ≤ (H * (exp (ℓ/2) * (1+D))) * (n * (4 * exp (-ℓ)))
        + (H * (exp (ℓ/2))⁻¹) * (n * (R+2*ℓ+2)) := by
      refine add_le_add ?_ (mul_le_mul ((sub_le_iff_le_add').mpr hv) hb hy (by positivity))
      rw [mul_comm w, mul_comm (H * _)]
      exact mul_le_mul ((sub_le_iff_le_add').mpr hx) hu' hw (by positivity)
    _ = H*n * ((4 * (1+D) + (R+2*ℓ+2)) * (exp (ℓ/2))⁻¹) := by
      have he : exp (ℓ/2) * exp (-ℓ) = (exp (ℓ/2))⁻¹ := by
        rw [← exp_add, ← exp_neg]
        congr 1
        ring
      rw [← he]
      ring
    _ ≤ H*n * ((R + 14 + 4*D) * exp (-ℓ/4)) :=
      mul_le_mul_of_nonneg_left (absorb hD hR hℓ) (by positivity)
    _ = _ := by rw [fee, mul_assoc (H*n)]

variable {ι : Type} {u : Ultrafilter ι}
variable {K X J S : Type} [Field K] [Finite X] [Nonempty X] [Finite J] [Finite S]
variable {A : Env X} {c : Cut} {H D R ℓ : ℝ} {r : J → ℝ}
variable {f : X → J → 𝓞 K}

private theorem exists_one (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    {I T : Sector} (houter : I ≤ c.I) (hle : T ≤ I) (hinner : c.J ≤ T)
    (hside : T.lo = I.lo ∨ T.hi = I.hi) (hD : I.hi - I.lo ≤ D)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j + ℓ ≤ R + 2*ℓ)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    ∃ e : Read L (fun _ => A.prod (Env.atom T (Box S (fun j => r j + ℓ)))),
      Extension A Prod.fst e (fee (Nat.card (J × S)) H D R ℓ) ∧
      ∀ (W : World L) z, W.Sees e z → ∀ j, W.HasTapMod c H 0
        (fun i w => f (z i w).1 j - (z i w).2.val b j) := by
  obtain ⟨p, hp, hu, hv⟩ := exists_site hle hside hD hH (exp_pos (ℓ/2))
  let g (z : X × Box S (fun j => r j + ℓ)) := f z.1 - z.2.val b
  have hg : (A.prod (Env.atom T _)).Typed I g := by
    intro z z' h
    unfold g
    rw [hf h.1, h.2 hle]
  have hD0 := (sub_nonneg.mpr I.lt.le).trans hD
  refine ⟨Read.tap p (fun _ => g), Extension.fresh_tap L T p g hg ?_ ?_, ?_⟩
  · intro x y y' h
    exact Box.val_injective b (sub_right_injective h)
  · exact fee_bound (by positivity) hH hD0 hR hℓ
      (I.width_nonneg (fun _ _ => le_max_right ..))
      (Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr Nat.card_pos))
      hu hv (log_card_Box_le (by positivity) hub) (log_range_sub b f hr hx hℓ)
  · intro W z hz j
    obtain ⟨ha, hat⟩ := World.sees_tap.mp hz
    have ht := ha.typed (.of_forall fun _ => hg.mono houter)
    exact World.hasTapMod_of_at (ht.map (fun _ y => y j))
      (ha.zero.map (fun _ z => g z j)) (hat.map fun _ y => y j)
      (fun r hr => hp r (hinner hr))

theorem exists_cast (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    (hD : c.I.hi - c.I.lo ≤ D)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (B : Env Y)
      (e : Read L (fun _ => B.prod (Env.atom c.J (Box S (fun j => r j + ℓ + ℓ)))))
      (proj : Y × Box S (fun j => r j + ℓ + ℓ) → X),
      Extension A proj e (2 * fee (Nat.card (J × S)) H D R ℓ) ∧
      ∀ (W : World L) z, W.Sees e z → ∀ j, W.HasTapMod c H 0
        (fun i w => f (proj (z i w)) j - (z i w).2.val b j) := by
  obtain ⟨hl, hh⟩ := Sector.le_iff.mp c.le
  let T : Sector := ⟨c.J.lo, c.I.hi, c.J.lt.trans_le hh⟩
  have ho : T ≤ c.I := Sector.le_iff.mpr ⟨hl, le_rfl⟩
  have hi : c.J ≤ T := Sector.le_iff.mpr ⟨le_rfl, hh⟩
  obtain ⟨e₁, k₁, s₁⟩ := exists_one (c := c) L b le_rfl ho hi (.inr rfl)
    hD hH hR hℓ hf hr (fun j => by linarith [hub j]) hx
  let g (z : X × Box S (fun j => r j + ℓ)) := z.2.val b
  have hg : (A.prod (Env.atom T _)).Typed T g := by
    intro z z' h
    unfold g
    rw [h.2 le_rfl]
  have hD' : T.hi - T.lo ≤ D := (sub_le_sub_left hl _).trans hD
  obtain ⟨e₂, k₂, s₂⟩ := exists_one (r := fun j => r j + ℓ)
    L b ho hi le_rfl (.inl rfl) hD' hH hR hℓ hg
    (fun j => add_nonneg (hr j) hℓ) (fun j => by linarith [hub j])
    (fun z j i => z.2.val_bound b j i)
  rw [two_mul]
  refine ⟨_, inferInstance, inferInstance, _, _, _, k₁.comp k₂, fun W z hz j => ?_⟩
  obtain ⟨hz₁,hz₂⟩ := k₂.sees_sup.mp hz
  refine ((s₁ W _ hz₁ j).add (s₂ W z hz₂ j)).congr <| .of_forall fun _ => funext fun _ => ?_
  exact sub_add_sub_cancel _ _ _

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

end
end
end

/- OAI/NumberTheory/Beal/SectorTap/Interpolation.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Read

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {t : ℝ}

section

variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {I J : Sector} {f : ∀ i, X i → Y i}
variable (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (hle : J ≤ I)
include hf hle

theorem read_shift_focus (P : Probe L J Y) (a b : Plane)
    (h : ∀ r ∈ I, temp r (b+a) ≤ 0) :
    (((P.focus I b).shift a).read f : Read L A) = ((P.shift a).focus I 0).read f := by
  rw [Probe.shift_focus _ _ _ hle]
  refine Read.ext fun W x hx => ?_
  rw [World.sees_read hf, World.sees_read hf]
  have h0 := hx.zero.map f
  have h1 := h0.cool_on (hx.typed hf) (b := b+a) (by simpa using h)
  exact ⟨fun ⟨_,h⟩ => ⟨hx,h.change_focus hle h0⟩,
    fun ⟨_,h⟩ => ⟨hx,h.change_focus hle h1⟩⟩

theorem interp_read_focus_shift (P : Probe L J Y) {a b c : Plane}
    (h : c = (1 - t) • a + t • b) :
    Interp t (((P.shift a).focus I 0).read f : Read L A)
      (((P.shift b).focus I 0).read f) (((P.shift c).focus I 0).read f) := by
  let g (r : ℝ) := max (temp r a) (max (temp r b) (temp r c))
  have hg : Continuous g := by unfold g temp; fun_prop
  obtain ⟨M,hM⟩ := ((show IsCompact (I : Set ℝ) from isCompact_Icc).image hg).bddAbove
  have hm (r) (hr : r ∈ I) : temp r a ≤ M ∧ temp r b ≤ M ∧ temp r c ≤ M := by
    simpa [g] using hM (Set.mem_image_of_mem g hr)
  have k := interp_read_shift hf (P.focus I (up (-M))) h
  rw [read_shift_focus hf hle, read_shift_focus hf hle, read_shift_focus hf hle] at k
  · exact k
  all_goals
    intro r hr
    obtain ⟨ha,hb,hc⟩ := hm r hr
    rw [temp_add, temp_up]
    linarith

theorem interp_read_mask {a b c : Plane}
    (h : c = (1 - t) • a + t • b) :
    Interp t ((Probe.mask (I := I) J 0 a).read f : Read L A)
      ((Probe.mask (I := I) J 0 b).read f) ((Probe.mask (I := I) J 0 c).read f) := by
  simpa [Probe.mask, Probe.shift_tap] using
    interp_read_focus_shift (L := L) hf hle (Probe.tap 0) h

end

variable {K X : Type} [Field K] [NumberField K]
variable [Finite X] [Nonempty X] {A : Env X} {c : Cut} {f : X → 𝓞 K}

theorem interp_tapMod (hf : A.Typed c.I f) {d₀ d₁ d : ℝ} {m : ℕ}
    (h : d = (1-t) * d₀ + t * d₁) :
    Interp t (tapMod c d₀ m f : Read L (fun _ => A)) (tapMod c d₁ m f) (tapMod c d m f) := by
  have hd : up d = (1-t) • up d₀ + t • up d₁ := by rw [h, up_add, up_mul, up_mul]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [tapMod_exact, tapMod_exact, tapMod_exact]
    exact interp_read_mask (by exact .of_forall fun _ => hf.post _) c.le hd
  · have : NeZero m := ⟨hm⟩
    rw [tapMod_ne_zero, tapMod_ne_zero, tapMod_ne_zero]
    exact interp_read_mask (by exact .of_forall fun _ => hf.post _) c.le hd

end OAI.NumberTheory.Beal.ProbeCalculus.Read

end
end
end

/- OAI/NumberTheory/Beal/SectorTap/Exact.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K]
variable {c : Cut} {d : ℝ}

namespace World

private theorem decode
    {x y : W.Val (fun _ => 𝓞 K)}
    (hdiff : W.HasTapMod c d 0 (x - y))
    (ht : W.Typed c.J y) (hf : W.At 0 y)
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, 𝓞 K →+ G i) (hi : ∀ᶠ i in u, Set.InjOn (φ i) (Set.range (y i)))
    (hx : W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (x i w))) :
    W.HasTapMod c d 0 x := by
  have h : W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (y i w)) :=
    (hx.sub (hdiff.send_exact φ)).congr (.of_forall fun _ => by ext; simp)
  have ha : W.At (up d) y :=
    (at_of_mask c.le (ht.map _) h).of_factors (hi.mono fun _ hi w v =>
      hi (Set.mem_range_self w) (Set.mem_range_self v))
  simpa using hdiff.add (hasTapMod_of_at (ht.mono c.le) hf ha (by simp))

end World

variable [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}

namespace Read

open SectorTap

private theorem mask_ub_any (hf : A.Typed c.I f) (d ε : ℝ) (hε : 0 < ε) :
    ∃ s : Set (𝓞 K), s.Finite ∧
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u}
        {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
        (φ : ∀ i, 𝓞 K →+ G i), (∀ᶠ i in u, Set.InjOn (φ i) s) →
        ∀ {H : ι → Type} [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
          (ψ : ∀ i, 𝓞 K →+ H i),
          ((Probe.mask (I := c.I) c.J 0 (up d)).read (fun i x => ψ i (f x)) :
            Read L (fun _ => A)).UB
            ((Probe.mask (I := c.I) c.J 0 (up d)).read (fun i x => φ i (f x)))
            (Asymptotic.const u ε) := by
  let b := RingOfIntegers.basis K
  let S := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  obtain ⟨R,hR,hx⟩ := exists_bound b f
  obtain ⟨ℓ,hℓ,hsmall⟩ := ((eventually_ge_atTop 0).and
    ((fee_tendsto (Nat.card (Unit × S)) (max d 0) (c.I.hi - c.I.lo) R).eventually
      (ge_mem_nhds (half_pos hε)))).exists
  let g (y : Box S (fun _ : Unit => R+ℓ+ℓ)) := y.val b ()
  refine ⟨Set.range g, Set.finite_range _, ?_⟩
  intro ι u L G _ _ φ hi H _ _ ψ
  obtain ⟨Y,_,_,B,e,p,k,hs⟩ := exists_cast (c := c) (r := fun _ : Unit => R)
    L b le_rfl (le_max_right d 0) hR hℓ
    (hf.post (fun x (_ : Unit) => x)) (fun _ => hR) (fun _ => le_rfl) (fun x _ => hx x)
  refine (k.ub_of_le fun W z hz => ?_).weaken (Asymptotic.const_le.mpr
    (by rw [mul_comm]; exact (le_div_iff₀ (by norm_num)).mp hsmall))
  rw [World.sees_read (by exact .of_forall fun _ => hf.post _),
    World.sees_read (by exact .of_forall fun _ => hf.post _)]
  rintro ⟨ha, hm⟩
  have htd := (hs W z hz ()).mono (le_max_left ..)
  obtain ⟨ht,hf⟩ := World.assigns_atom.mp (World.assigns_prod.mp hz.assigns).2
  refine ⟨ha, (World.decode htd (ht.map fun _ => g)
    (hf.map fun _ => g) φ ?_ hm).send_exact ψ⟩
  refine hi.mono fun _ hi => hi.mono ?_
  rintro _ ⟨w,rfl⟩
  exact Set.mem_range_self _

theorem tapMod_ub (hf : A.Typed c.I f) (d ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u),
      (tapMod c d 0 f : Read L (fun _ => A)).UB (tapMod c d m f) (Asymptotic.const u ε) := by
  obtain ⟨s, hs, h⟩ := mask_ub_any hf d ε hε
  filter_upwards [eventually_gt_atTop 0, eventually_injOn_modO hs] with m hm hi
  intro ι u L
  have : NeZero m := ⟨hm.ne'⟩
  rw [tapMod_exact, tapMod_ne_zero]
  exact h (fun _ => (modO m).toAddMonoidHom) (.of_forall fun _ => hi)
    (fun i => (modO (SectorTap.seq u i)).toAddMonoidHom)

theorem mask_le_tapMod_exact [Fact (¬ CountableInterFilter u.toFilter)] (hf : A.Typed c.I f)
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (φ : ∀ i, 𝓞 K →+ G i) :
    ((Probe.mask (I := c.I) c.J 0 (up d)).read (fun i x => φ i (f x)) :
      Read L (fun _ => A)) ≤ tapMod c d 0 f := by
  rw [tapMod_exact, le_iff_ub_zero]
  refine ub_of_approx fun ε hε => ?_
  obtain ⟨s, hs, h⟩ := mask_ub_any hf d ε hε
  rw [zero_add]
  exact h (fun i => (modO (SectorTap.seq u i)).toAddMonoidHom)
    (seq_tendsto.eventually (eventually_injOn_modO hs)) φ

end Read

variable [Fact (¬ CountableInterFilter u.toFilter)] {m : ℕ}

namespace World

theorem sees_tapMod (hf : A.Typed c.I f) {x : W.Val (fun _ => X)} :
    W.Sees (Read.tapMod (A := A) c d m f) x ↔
      W.Assigns (fun _ => A) x ∧ W.HasTapMod c d m (fun i w => f (x i w)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨fun hx => ⟨hx.assigns, hx.assigns.typed (.of_forall fun _ => hf),
      hx.assigns.zero.map _, fun φ _ => ?_⟩, fun ⟨ha,h⟩ => sees_tapMod_of hf ha h⟩
    exact ((sees_read (by exact .of_forall fun _ => hf.post _)).mp
      (hx.mono (Read.mask_le_tapMod_exact hf φ))).2
  · have : NeZero m := ⟨hm⟩
    exact sees_tapMod_ne_zero hf

end World

namespace Read

theorem tapMod_mono (hf : A.Typed c.I f) {d' : ℝ} (hd : d ≤ d') :
    (tapMod c d m f : Read L (fun _ => A)) ≤ tapMod c d' m f := by
  refine le_iff.mpr fun W x => ?_
  rw [World.sees_tapMod hf, World.sees_tapMod hf]
  exact fun ⟨ha,h⟩ => ⟨ha,h.mono hd⟩

theorem tapMod_dvd (hf : A.Typed c.I f) {m' : ℕ} (hm : m ∣ m') :
    (tapMod c d m f : Read L (fun _ => A)) ≤ tapMod c d m' f := by
  refine le_iff.mpr fun W x => ?_
  rw [World.sees_tapMod hf, World.sees_tapMod hf]
  exact fun ⟨ha,h⟩ => ⟨ha,h.dvd hm⟩

omit [Fact (¬ CountableInterFilter u.toFilter)] in
theorem tapMod_le_tap (hf : A.Typed c.I f) :
    (tapMod c d m f : Read L (fun _ => A)) ≤ tap (up d) (fun _ => f) := by
  refine le_iff.mpr fun W x hx => ?_
  obtain ⟨ha,h⟩ := World.sees_tap.mp hx
  exact World.sees_tapMod_of hf ha (World.hasTapMod_of_at
    (ha.typed (.of_forall fun _ => hf)) (ha.zero.map _) h (by simp))

omit [Fact (¬ CountableInterFilter u.toFilter)] in
theorem tapMod_nonpos (hf : A.Typed c.I f) (hd : d ≤ 0) :
    (tapMod c d m f : Read L (fun _ => A)) = ⊥ := by
  refine le_bot_iff.mp <| le_iff.mpr fun W x hx => ?_
  exact World.sees_tapMod_of hf hx.assigns (World.hasTapMod_of_nonpos
    (hx.assigns.typed (.of_forall fun _ => hf)) (hx.assigns.zero.map _) hd)

theorem comap_tapMod {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
    {g : Y → X} (hg : B.Local A g) (hf : A.Typed c.I f) :
    ((tapMod (A := A) c d m f).comap (fun _ => g) : Read L (fun _ => B)) =
      tapMod c d m (fun y => f (g y)) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_comap (.of_forall fun _ => hg), World.sees_tapMod hf,
    World.sees_tapMod (by exact hf.comp hg)]
  exact ⟨fun ⟨_,_,h⟩ => ⟨hx,h⟩, fun ⟨_,h⟩ =>
    ⟨hx,hx.map (.of_forall fun _ => hg),h⟩⟩

theorem raise_tapMod (hf : A.Typed c.I f) {t : ℝ} (ht : 0 ≤ t) :
    ((tapMod c d m f : Read L (fun _ => A)).raise t) =
      raise ⊥ t ⊔ tapMod c (d+t) m f := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_raise ht, World.sees_tapMod hf, World.sees_sup, World.sees_raise ht,
    World.sees_bot, World.sees_tapMod hf, World.shift_hasTapMod ht]
  refine ⟨fun ⟨ha, _, h⟩ => ⟨ha,hx,h⟩, fun ⟨ha,_,h⟩ => ⟨ha, ?_, h⟩⟩
  exact (show W.At (up t) x from by simpa [World.shift_at] using ha.zero).map _

end Read
end OAI.NumberTheory.Beal.ProbeCalculus

end
end
end

/- OAI/NumberTheory/Beal/SectorTap/Tile.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Read

open Cone SectorTap NumberField Filter Real

variable {ι : Type} {u : Ultrafilter ι}
variable {K S : Type} [Field K] [NumberField K] [Finite S]
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {c : Cut} {d R ℓ : ℝ} {f : X → 𝓞 K}

private theorem tile_bound (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    (hd : 0 ≤ d) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f)
    (hb : ∀ x i, |(b.equivFun (f x) i : ℝ)| ≤ exp R)
    (p : ℕ) [NeZero p] {g : X → ModO K p}
    (hg : A.Typed c.J g) :
    (tapMod c d 0 (fun x => f x + ModO.rep b (g x)) :
      Read L (fun _ => A)).UB ⊥ (Asymptotic.const u
        (c.J.mass * d * (Nat.card S * log (p + 2 * exp (R+ℓ+ℓ))) +
          2 * fee (Nat.card (Unit × S)) d (c.I.hi - c.I.lo) R ℓ)) := by
  obtain ⟨Y,_,_,B,e,proj,k,hs⟩ := exists_cast (c := c) (r := fun _ : Unit => R)
    L b le_rfl hd hR hℓ (hf.post (fun x (_ : Unit) => x)) (fun _ => hR)
    (fun _ => le_rfl) (fun x _ => hb x)
  let z (x : X) := ModO.rep b (g x)
  let v (t : Y × Box S (fun _ : Unit => R+ℓ+ℓ)) := t.2.val b () + z (proj t)
  have hz : A.Typed c.J z := hg.post (ModO.rep b)
  have hv : (B.prod (Env.atom c.J _)).Typed c.J v := by
    intro t t' h
    unfold v
    rw [hz (k.loc h), h.2 le_rfl]
  have hcard : log (Set.range v).ncard ≤ Nat.card S * log (p + 2 * exp (R+ℓ+ℓ)) := by
    let := Fintype.ofFinite S
    refine (log_range_le v b.equivFun b.equivFun.injective
      (fun _ => -exp (R+ℓ+ℓ)) (fun _ => exp (R+ℓ+ℓ) + p - 1) ?_).trans ?_
    · intro t i
      obtain ⟨hz1,hz2⟩ := ModO.rep_bound b (g (proj t)) i
      have hzlo : 0 ≤ (b.equivFun (z (proj t)) i : ℝ) := by exact_mod_cast hz1
      have hzhi : (b.equivFun (z (proj t)) i : ℝ) + 1 ≤ p := by
        exact_mod_cast Int.add_one_le_iff.mpr hz2
      obtain ⟨hl,hh⟩ := abs_le.mp (t.2.val_bound b () i)
      simp only [v, map_add, Pi.add_apply, Int.cast_add]
      exact ⟨by linarith, by linarith⟩
    · simp [Nat.card_eq_fintype_card]
      ring_nf
      exact le_rfl
  rw [map_add]
  refine k.ub ?_
  have hu := tap_ub (L := L) (up d) 0 (.of_forall fun _ => hv)
  simp only [tap_zero, temp_up, temp_zero, sub_zero, max_eq_left hd, Sector.width_const,
    Asymptotic.mk_const] at hu
  refine ((hu.sup_right e).mono ?_ (sup_le_sup_right bot_le _)).weaken
    (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left hcard (mul_nonneg c.J.mass_pos.le hd)))
  refine le_iff.mpr fun W t ht => ?_
  obtain ⟨ht,he⟩ := World.sees_sup.mp ht
  obtain ⟨ha,hat⟩ := World.sees_tap.mp ht
  have htv : W.HasTapMod c d 0 (fun i w => v (t i w)) :=
    World.hasTapMod_of_at (ha.typed (.of_forall fun _ => hv.mono c.le)) (ha.zero.map _)
      hat (by simp)
  have hfz : A.Typed c.I (fun x => f x + z x) := fun _ _ h => by
    simp only [hf h, hz.mono c.le h]
  refine k.sees.mpr ⟨ha, World.sees_tapMod_of hfz (ha.map k.loc_ev) ?_⟩
  refine ((hs W t he ()).add htv).congr (.of_forall fun _ => funext fun _ => ?_)
  simp [v, z, ← add_assoc]

private theorem tile_small (a n d D R : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      a * (n * log (p + 2 * exp (R+ℓ+ℓ))) + 2 * fee n d D R ℓ
        ≤ a * n * log p + ε / log p := by
  let C := a*n*(2*exp R) + 2*(d*n*(R+14+4*D))
  have ht : Tendsto (fun p : ℕ => log p / 9) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have he : Tendsto (fun t : ℝ => (9*C) * (t * exp (-t))) atTop (nhds 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (9*C)
  filter_upwards [eventually_gt_atTop 1, (he.comp ht).eventually (ge_mem_nhds hε)] with p hp he
  let t := log p / 9
  change (9*C) * (t * exp (-t)) ≤ ε at he
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := hp1.trans' one_pos
  have hl := log_pos hp1
  have ht : 0 < t := by unfold t; positivity
  refine ⟨4*t, by positivity, ?_⟩
  have hx : log (p + 2 * exp (R+4*t+4*t)) ≤ log p + 2*exp R * exp (-t) := by
    refine log_le_log_add (by positivity) hp0 (le_of_eq ?_)
    rw [show R+4*t+4*t = R + -t + log p by unfold t; ring,
      exp_add, exp_add, exp_log hp0]
    ring
  calc
    _ ≤ a * (n * (log p + 2*exp R * exp (-t))) + 2 * fee n d D R (4*t) := by gcongr
    _ = a*n*log p + C*exp (-t) := by
      unfold C fee
      rw [show -(4*t)/4 = -t by ring]
      ring
    _ ≤ _ := by
      refine add_le_add le_rfl ((le_div_iff₀ hl).mpr ?_)
      rw [show log p = 9*t by unfold t; ring]
      linarith

theorem tile_ub (b : Module.Basis S ℤ (𝓞 K))
    (hd : 0 ≤ d) (hf : A.Typed c.I f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ [NeZero p] {ι : Type} {u : Ultrafilter ι} (L : Series u),
      (tapMod c d 0 (fun x => f x.1 + ModO.rep b x.2) :
        Read L (fun _ => A.prod (Env.atom c.J (ModO K p)))).UB ⊥
        (Asymptotic.const u (c.J.mass * d * Module.finrank ℚ K * log p + ε / log p)) := by
  obtain ⟨R,hR,hb⟩ := exists_bound b f
  let := Fintype.ofFinite S
  have hcard : Module.finrank ℚ K = Nat.card S := by
    rw [← RingOfIntegers.rank, Module.finrank_eq_card_basis b, Nat.card_eq_fintype_card]
  have ha := mul_nonneg c.J.mass_pos.le hd
  filter_upwards [tile_small _ (Nat.card S) d (c.I.hi - c.I.lo) R ha
    (by positivity) ε hε] with p hp
  obtain ⟨ℓ,hℓ,h⟩ := hp
  intro _ ι u L
  refine (tile_bound L b hd hR hℓ (hf.comp Env.local_fst) (fun x => hb x.1) p
    (Env.local_atom.mp Env.local_snd)).weaken (Asymptotic.const_le.mpr ?_)
  simpa [Nat.card_prod, hcard] using h

end OAI.NumberTheory.Beal.ProbeCalculus.Read

end
end
end

/- OAI/NumberTheory/Beal/SectorTap.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {K : Type} [Field K] [NumberField K] {c : Cut} {d : ℝ}

namespace World

variable {W : World L} {x : W.Val (fun _ => 𝓞 K)}

theorem HasTapMod.at_exact (hx : W.HasTapMod c d 0 x) (ht : W.Typed c.J x) :
    W.At (up d) x := by
  have hex (i : ι) : ∃ m : ℕ, 0 < m ∧
      ((Set.range (x i)).Finite → Set.InjOn (modO m) (Set.range (x i))) := by
    by_cases h : (Set.range (x i)).Finite
    · obtain ⟨m,hm,hi⟩ := ((eventually_gt_atTop 0).and
        (SectorTap.eventually_injOn_modO h)).exists
      exact ⟨m,hm,fun _ => hi⟩
    · exact ⟨1,one_pos,fun h' => (h h').elim⟩
  choose m hm hi using hex
  have (i : ι) : NeZero (m i) := ⟨(hm i).ne'⟩
  have h := hx.send_exact (fun i => (modO (m i)).toAddMonoidHom)
  refine (at_of_mask c.le (ht.map _) h).of_factors (ht.finite.mono fun i hf w v =>
    hi i hf (Set.mem_range_self w) (Set.mem_range_self v))

theorem hasTapMod_iff_at (ht : W.Typed c.J x) (hf : W.At 0 x) :
    W.HasTapMod c d 0 x ↔ W.At (up d) x :=
  ⟨fun hx => hx.at_exact ht,
   fun ha => hasTapMod_of_at (ht.mono c.le) hf ha (by simp)⟩

end World

theorem Read.tapMod_eq_tap [Fact (¬ CountableInterFilter u.toFilter)] {X : Type} [Finite X] [Nonempty X]
    {A : Env X} {f : X → 𝓞 K} (hf : A.Typed c.J f) :
    (Read.tapMod c d 0 f : Read L (fun _ => A)) = Read.tap (up d) (fun _ => f) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_tapMod (hf.mono c.le), World.sees_tap,
    World.hasTapMod_iff_at (hx.typed (.of_forall fun _ => hf)) (hx.zero.map _)]

end OAI.NumberTheory.Beal.ProbeCalculus

end
end
end

/- OAI/NumberTheory/Beal/SectorTap/SweepDefinitions.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone NumberField Real

structure Residual {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
    (B : Matrix A A (𝓞 K)) (h w : A → ℝ) (len : (K →+* ℂ) → A → ℝ) where

  rank : A → ℕ

  lo : (K →+* ℂ) → Matrix A A ℂ
  diag : ∀ σ a, lo σ a a = 1
  tri : ∀ σ a b, lo σ a b ≠ 0 → a = b ∨ rank b < rank a ∧ h a ≤ h b
  nonneg : ∀ σ a, 0 ≤ len σ a
  norm_sq : ∀ σ a,
    ∑ b, ‖(lo σ * B.map (fun x => σ x)) a b‖ ^ 2 * exp (2 * w b) ≤ exp (2 * len σ a)

def SweepEntropy (K : Type) [Field K] [NumberField K] (d : ℝ) : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)] (L : Series u)
    {A : Type} [Fintype A] {B : Matrix A A (𝓞 K)} {h w : A → ℝ} {len : (K →+* ℂ) → A → ℝ},
    Residual B h w len →
    ∀ {c : Cut} {t H R : ℝ}, c.I.hi - c.I.lo ≤ 2 → 0 ≤ t → t ≤ H →
    (∀ a, h a ∈ Set.Icc t H) → d ≤ R → (∀ a, w a ∈ Set.Icc 0 R) →
    ∀ {X : Type} [Finite X] [Nonempty X] {E : Env X} (f : A → X → 𝓞 K),
    (∀ a, E.Typed c.I (f a)) →
    (∀ (σ : K →+* ℂ) a x, ‖σ (f a x)‖ ≤ exp (w a + d)) →
    (Finset.univ.sup (fun a => Read.tapMod c (h a) 0 (fun x => ∑ b, B a b * f b x)) :
      Read L (fun _ => E)).Bound (Finset.univ.sup fun a => Read.tapMod c t 0 (f a))
      (Asymptotic.const u (c.J.mass * (∑ a, (h a - t) * ((∑ σ, len σ a) + d^2))
        + Fintype.card A * (d * H * R * exp (-d/4))))

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

end
end
end

/- OAI/NumberTheory/Beal/SectorTap/SweepRecover.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap.Residual

open Cone NumberField
open scoped Matrix

variable {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
variable {B : Matrix A A (𝓞 K)} {h w : A → ℝ} {len : (K →+* ℂ) → A → ℝ}
variable (r : Residual B h w len)

def value (a : A) (σ : K →+* ℂ) (y : A → 𝓞 K) : ℂ :=
  ∑ b, r.lo σ a b * σ ((B *ᵥ y) b)

theorem value_eq_sum (a : A) (σ : K →+* ℂ) (y : A → 𝓞 K) :
    r.value a σ y = ∑ b, (r.lo σ * B.map (fun x => σ x)) a b * σ (y b) := by
  simp [value, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

def code (a : A) (σ : K →+* ℂ) (y : A → 𝓞 K) : ℤ :=
  ⌊(r.value a σ y).re + (r.value a σ y).im⌋

private theorem lattice {x : 𝓞 K} (hx : ∀ σ : K →+* ℂ, |(σ x).re + (σ x).im| < 1) :
    x = 0 := by
  by_contra hn
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm hn
  have hp := abs_lt.mp (hx σ)
  have hn := abs_lt.mp (hx ((starRingEnd ℂ).comp σ))
  simp only [RingHom.comp_apply, Complex.conj_re, Complex.conj_im] at hn
  refine (hσ.trans (Complex.norm_le_abs_re_add_abs_im _)).not_gt ?_
  rw [abs_eq_max_neg, abs_eq_max_neg, max_add, add_max, add_max, max_lt_iff, max_lt_iff,
    max_lt_iff]
  exact ⟨⟨hp.2,hn.2⟩,⟨by linarith, by linarith⟩⟩

private theorem inject {y z : A → 𝓞 K} {d : ℝ}
    (hc : ∀ a, d ≤ h a → ∀ σ, r.code a σ y = r.code a σ z)
    (a : A) (ha : d ≤ h a) :
    (B *ᵥ y) a = (B *ᵥ z) a := by
  induction a using (measure r.rank).wf.induction with
  | h a ih =>
    refine sub_eq_zero.mp (lattice fun σ => ?_)
    have he : r.value a σ y - r.value a σ z = σ ((B *ᵥ y) a - (B *ᵥ z) a : 𝓞 K) := by
      rw [value, value, ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
      · simp [r.diag]
      · intro b _ hba
        by_cases hn : r.lo σ a b = 0
        · simp [hn]
        obtain ⟨hlt,hle⟩ := (r.tri σ a b hn).resolve_left (Ne.symm hba)
        rw [ih b hlt (ha.trans hle), sub_self]
      · simp
    rw [← he, Complex.sub_re, Complex.sub_im, sub_add_sub_comm]
    exact Int.abs_sub_lt_one_of_floor_eq_floor (hc a ha σ)

theorem recover {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {W : World L} {y : W.Val (fun _ => A → 𝓞 K)}
    (hc : ∀ a σ, W.At (up (h a)) (fun i v => r.code a σ (y i v))) (a : A) :
    W.At (up (h a)) (fun i v => (B *ᵥ y i v) a) := by
  have hat : W.At (up (h a))
      (fun i v (b : {b // h a ≤ h b}) σ => r.code b.val σ (y i v)) :=
    World.at_pi.mpr fun b => World.at_pi.mpr fun σ =>
      (hc b.val σ).cool (fun _ => by simpa using b.property)
  exact hat.of_factors (.of_forall fun _ _ _ he =>
    r.inject (fun b hb σ => congrFun (congrFun he ⟨b,hb⟩) σ) a le_rfl)

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap.Residual

end
end
end

/- OAI/NumberTheory/Beal/SectorTap/SweepRaise.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap.Residual

open Cone Real NumberField
open scoped BigOperators Matrix

variable {X A : Type}

section Moment
variable [Fintype X]

private theorem flip_pair (f g : X → ℂ) (e : X ≃ X)
    (hf : ∀ x, f (e x) = f x) (hg : ∀ x, g (e x) = -g x) :
    (𝔼 x, ‖g x + f x‖^2) = (𝔼 x, ‖g x‖^2) + 𝔼 x, ‖f x‖^2 := by
  simp_rw [add_comm (g _) (f _)]
  rw [add_comm]
  have h : (𝔼 x, ‖f x - g x‖^2) = (𝔼 x, ‖f x + g x‖^2) :=
    Fintype.expect_equiv e _ _ fun x => by rw [hf, hg, sub_eq_add_neg]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  nth_rw 2 [← h]
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib, Finset.mul_expect]
  exact Finset.expect_congr rfl fun x _ => parallelogram_law_with_norm ℝ (f x) (g x)

private theorem flip_sum (f : X → A → ℂ)
    (hf : ∀ a, ∃ e : X ≃ X, (∀ x, f (e x) a = -f x a) ∧
      (∀ x b, b ≠ a → f (e x) b = f x b)) (s : Finset A) :
    (𝔼 x, ‖∑ a ∈ s, f x a‖^2) = ∑ a ∈ s, 𝔼 x, ‖f x a‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨e,he,h⟩ := hf a
    simp only [Finset.sum_insert ha]
    rw [← ih]
    exact flip_pair _ _ e (fun x => Finset.sum_congr rfl fun b hb =>
      h x b (ne_of_mem_of_not_mem hb ha)) he

end Moment

variable {K : Type} [Field K] [NumberField K] [Fintype A] [Nonempty X]
variable {B : Matrix A A (𝓞 K)} {h w : A → ℝ} {len : (K →+* ℂ) → A → ℝ}
variable (r : Residual B h w len)

private theorem moment [Fintype X] (y : X → A → 𝓞 K) (q : ℝ)
    (hy : ∀ a, ∃ e : X ≃ X, (∀ x, y (e x) a = -y x a) ∧
      (∀ x b, b ≠ a → y (e x) b = y x b))
    (hn : ∀ x (σ : K →+* ℂ) a, ‖σ (y x a)‖ ≤ exp (w a + q))
    (a : A) (σ : K →+* ℂ) :
    (𝔼 x, ‖r.value a σ (y x)‖^2) ≤ exp (len σ a + q)^2 := by
  simp_rw [value_eq_sum]
  rw [flip_sum]
  · rw [← exp_nat_mul, Nat.cast_ofNat, mul_add, exp_add]
    grw [← r.norm_sq σ a]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_assoc, ← exp_add, ← mul_add, two_mul, exp_add, ← pow_two]
    exact Finset.expect_le Finset.univ_nonempty (fun x _ => by
      rw [norm_mul, mul_pow]
      gcongr
      exact hn x σ b)
  · intro b
    obtain ⟨e,h₁,h₂⟩ := hy b
    exact ⟨e,fun x => by simp [h₁], fun x c h => by rw [h₂ x c h]⟩

variable {ι : Type} {u : Ultrafilter ι} [Finite X]
include r

theorem literal_bound (L : Series u) {E : Env X} {J : Sector}
    {t q : ℝ} (ht : ∀ a, t ≤ h a) (hq : 0 ≤ q) {y : X → A → 𝓞 K}
    (hy : E.Typed J y)
    (hflip : ∀ a, ∃ e : X ≃ X, (∀ x, y (e x) a = -y x a) ∧
      (∀ x b, b ≠ a → y (e x) b = y x b))
    (hn : ∀ x (σ : K →+* ℂ) a, ‖σ (y x a)‖ ≤ exp (w a + q)) :
    (Finset.univ.sup (fun a => Read.tap (up (h a)) (fun _ x => (B *ᵥ y x) a)) :
      Read L (fun _ => E)).Bound (Read.tap (up t) (fun _ => y))
      (Asymptotic.const u (J.mass * ∑ a, (h a - t) *
        ((∑ σ, len σ a) + Module.finrank ℚ K * (q + 7)))) := by
  let := Fintype.ofFinite X
  let p (a : A) (σ : K →+* ℂ) := J.mass * (h a - t) * (len σ a + q + 7)
  let R (d : ℝ) (a : A) (σ : K →+* ℂ) : Read L (fun _ => E) :=
    Read.tap (up d) fun _ x => r.code a σ (y x)
  have hb :
      (Finset.univ.sup fun a => Finset.univ.sup (R (h a) a)).Bound
        (Finset.univ.sup fun a => Finset.univ.sup (R t a))
        (∑ a, ∑ σ, Asymptotic.const u (p a σ)) :=
    Read.bound_finset_sup fun a _ => Read.bound_finset_sup fun σ _ =>
      tap_floor_bound L (ht a) (add_nonneg (r.nonneg σ a) hq) _
        (hy.post (r.value a σ)) (r.moment y q hflip hn a σ)
  have hp : (∑ a, ∑ σ, p a σ) =
      J.mass * ∑ a, (h a - t) * ((∑ σ, len σ a) + Module.finrank ℚ K * (q + 7)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold p
    rw [← Finset.mul_sum, mul_assoc]
    simp_rw [add_assoc (len _ _)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Embeddings.card]
  rw [← hp]
  simp only [← map_sum] at hb
  refine hb.mono (Read.le_iff.mpr fun W x => ?_) ?_
  · simp only [R, World.sees_finset_sup, Finset.mem_univ, forall_true_left, World.sees_tap]
    rintro ⟨hx,hc⟩
    exact ⟨hx,fun a => ⟨hx, r.recover (fun b σ => ((hc b).2 σ).2) a⟩⟩
  · refine Finset.sup_le fun a _ => Finset.sup_le fun σ _ =>
      Read.le_iff.mpr fun W x => ?_
    simp only [R, World.sees_tap]
    exact fun ⟨hx,hy⟩ => ⟨hx, hy.map _⟩

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap.Residual

end
end
end

/- OAI/NumberTheory/Beal/SectorTap/Sweep.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone Filter NumberField Real
open scoped Matrix

section
variable {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
variable {B : Matrix A A (𝓞 K)} {h : A → ℝ}
variable {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)] {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {c : Cut} {t H δ : ℝ} {E : Env X} {F : Env Y}

private theorem transfer {f : A → X → 𝓞 K} {proj : Y → X} {y : Y → A → 𝓞 K}
    {e : Read L (fun _ => F)} {p : ℝ}
    (ht : t ≤ H) (hh : ∀ a, h a ≤ H)
    (hf : ∀ a, E.Typed c.I (f a)) (hy : F.Typed c.J y)
    (k : Extension E proj e δ)
    (hs : ∀ (W : World L) z, W.Sees e z → ∀ a, W.HasTapMod c H 0
      (fun i v => f a (proj (z i v)) - y (z i v) a))
    (hb : (Finset.univ.sup (fun a => Read.tap (up (h a)) (fun _ x => (B *ᵥ y x) a)) :
      Read L (fun _ => F)).Bound (Read.tap (up t) (fun _ => y)) (Asymptotic.const u p)) :
    (Finset.univ.sup (fun a => Read.tapMod c (h a) 0 (fun x => ∑ b, B a b * f b x)) :
      Read L (fun _ => E)).Bound (Finset.univ.sup fun a => Read.tapMod c t 0 (f a))
      (Asymptotic.const u (p + δ)) := by
  rw [map_add]
  refine k.bound ((hb.sup_right e).mono (Read.le_iff.mpr fun W z => ?_)
    (Read.le_iff.mpr fun W z => ?_))
  · rw [World.sees_sup, k.sees, World.sees_finset_sup, World.sees_finset_sup]
    rintro ⟨⟨hz,hr⟩,he⟩
    have hp := hz.map k.loc_ev
    refine ⟨hz,hp,fun a ha => ?_⟩
    have ht' : E.Typed c.I (fun x => ∑ b, B a b * f b x) := fun _ _ hx =>
      Finset.sum_congr rfl fun b _ => by rw [hf b hx]
    refine World.sees_tapMod_of ht' hp ?_
    have h1 : W.HasTapMod c (h a) 0 (fun i v => (B *ᵥ y (z i v)) a) :=
      (World.hasTapMod_iff_at
        (hz.typed (.of_forall fun _ => hy.post (fun v => (B *ᵥ v) a)))
        (hz.zero.map _)).mpr (World.sees_tap.mp (hr a ha)).2
    have h2 := World.hasTapMod_pointwise_sum (s := Finset.univ) (fun b _ =>
      ((hs W z he b).mono (hh a)).mul_left (B a b))
    refine (h2.add h1).congr (.of_forall fun _ => funext fun _ => ?_)
    simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  · rw [k.sees_sup, World.sees_sup, World.sees_tap, World.sees_finset_sup]
    rintro ⟨⟨-,hr⟩,he⟩
    refine ⟨⟨he.assigns, World.at_pi.mpr fun a => ?_⟩, he⟩
    have h1 := ((World.sees_tapMod (hf a)).mp (hr a (Finset.mem_univ a))).2
    have h2 : W.HasTapMod c t 0 (fun i v => y (z i v) a) :=
      (h1.sub ((hs W z he a).mono ht)).congr (.of_forall fun _ => funext fun _ => by simp)
    exact h2.at_exact (he.assigns.typed (.of_forall fun _ => hy.post (fun v => v a)))

end

private theorem fee_small {d R H n m : ℝ}
    (hd : 50 ≤ d) (hm : 8 * m ≤ d) (hR : d ≤ R) (hH : 0 ≤ H)
    (hn : 0 ≤ n) (hm0 : 0 ≤ m) :
    2 * fee (n * m) H 2 (3 * R) d ≤ n * (d * H * R * exp (-d/4)) := by
  have hR0 : 0 ≤ R := by linarith
  calc
    _ ≤ 2 * (H * (n*m) * (4*R) * exp (-d/4)) := by
      unfold fee
      gcongr
      linarith
    _ = n * ((8*m) * H * R * exp (-d/4)) := by ring
    _ ≤ _ := by gcongr

private theorem overhead {d m : ℝ} (hd : 50 ≤ d) (hm : 8 * m ≤ d) (hm0 : 0 ≤ m) :
    m * (5 * d + 7) ≤ d ^ 2 := by
  have hd0 : 0 ≤ d := by linarith
  calc
    _ ≤ m * (8 * d) := by gcongr; linarith
    _ = (8*m) * d := by ring
    _ ≤ d * d := by gcongr
    _ = _ := by ring

theorem sweep_entropy (K : Type) [Field K] [NumberField K] :
    ∀ᶠ d in atTop, SweepEntropy K d := by
  filter_upwards [sweep_basis K, eventually_ge_atTop 50,
    eventually_ge_atTop (8 * (Module.finrank ℚ K : ℝ))] with d hb hd hm
  obtain ⟨b,hbin,hbout⟩ := hb
  have hd0 : 0 ≤ d := le_trans (by norm_num) hd
  intro ι u _ L A _ B h w len r c t H R hc ht htH hh hR hw X _ _ E f hf hn
  have hH := ht.trans htH
  have hR0 := hd0.trans hR

  let rad (a : A) := w a + d + d
  have hr (a) : 0 ≤ rad a := add_nonneg (add_nonneg (hw a).1 hd0) hd0
  have hr' (a) : rad a ≤ 3 * R := by
    unfold rad
    linarith only [(hw a).2, hR]
  have hfv : E.Typed c.I (fun x a => f a x) := fun _ _ hx => funext fun a => hf a hx
  obtain ⟨Y,_,_,G,e,proj,k,hs⟩ := exists_cast L b hc hH (by positivity) hd0 hfv hr hr'
    (fun x a => hbin _ _ (fun σ => hn σ a x))
  let Z := Box (K →+* ℂ) (fun a => rad a + d + d)
  let y (x : Y × Z) := Box.val b x.2
  have hy : (G.prod (Env.atom c.J Z)).Typed c.J y :=
    (Env.local_atom.mp Env.local_snd).post (Box.val b)

  have hflip (a) : ∃ g : Y × Z ≃ Y × Z, (∀ x, y (g x) a = -y x a) ∧
      (∀ x b, b ≠ a → y (g x) b = y x b) := by
    obtain ⟨g,hg,hg'⟩ := Box.exists_flip (r := fun a => rad a + d + d) b a
    exact ⟨(Equiv.refl Y).prodCongr g, fun x => hg x.2, fun x => hg' x.2⟩
  have hyn (x) (σ : K →+* ℂ) (a) : ‖σ (y x a)‖ ≤ exp (w a + 5*d) := by
    rw [show w a + 5*d = rad a + d + d + d by unfold rad; ring]
    exact hbout _ _ (Box.val_bound b x.2 a) σ

  have hlit := r.literal_bound L (fun a => (hh a).1) (by positivity) hy hflip hyn
  refine (transfer htH (fun a => (hh a).2) hf hy k hs hlit).weaken
    (Asymptotic.const_le.mpr (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (overhead hd hm (by positivity)))
        (sub_nonneg.mpr (hh a).1)) c.J.mass_pos.le
  · rw [Nat.card_eq_fintype_card, Fintype.card_prod, Embeddings.card, Nat.cast_mul]
    exact fee_small hd hm hR hH (by positivity) (by positivity)

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

end
end
end
