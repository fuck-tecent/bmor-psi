import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ReflectionProbes
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ResonanceSecant
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ResonanceSeedExtract
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ResonanceSeedLocalize

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Digits.lean -/
section

/- # Completing the digits

Combine the pulse price estimates with low propagation or extraction
of seed geometry. We get the low and high halves, the latter before
further splitting. -/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes

variable {K : Type} [Field K] [NumberField K]

/- ## Low signals and low digits

In a low digit circuit, before or after extensions, we take one low
signal per lane: the full input value. Its residue is exactly `A`.
We check the size conditions and that the total charge is the toll
for copying the label vector `A`. With the low propagation theorem
and the required price estimates, we get a full circuit. -/

section

variable (Q : DigitPrime K) (p : Params Q.q)
variable {sa : ScaleParams} (s : Scale Q.q sa) {n : ℕ}

namespace Initial

/- One low signal per lane. -/
def lows (l : Fin n) : Low Q (Labels Q.q n) where
  x := full (input Q) l
  h := height Q
  cell := p.Kin
  S := s.L.div (by exact_mod_cast p.k_pos : (0 : ℝ) < p.k)
  s := 1 / s.b / p.k
  v := 10 * p.k
  h_nonneg := (height_pos Q).le
  width := width_snd Q l
  fundamental := s.regL.fundamental.div _
  s_pos := by have := s.b_pos; have := p.k_pos; positivity
  s_le := by
    intro f hf
    rw [Band.mem_carrier_div] at hf
    exact (div_le_iff₀' (by exact_mod_cast p.k_pos)).mpr (s.regL.subset hf).1
  v_pos := by have := p.k_pos; positivity

lemma lows_res (l : Fin n) (e : Labels Q.q n) :
    (lows Q p s l).res e = e.2 l :=
  res_snd Q l e

/- Destination of copies in the low case. -/
def destinations {q : ℕ} (p : Params q) : Finset Plane :=
  {(10 * p.k : ℝ) • axis}

lemma lows_view {E : Type} (V : View Plane E) (f : E → Labels Q.q n) :
    V.withLows (fun l ↦ (lows Q p s l).comap f) = V ⊔ (extra (destinations p)).comap f := by
  refine View.ext fun r e e' => ?_
  simp only [View.rel_withLows, Low.dest_comap, Low.res_comap, Function.comp_apply, lows_res,
    View.rel_sup, View.rel_comap, extra, destinations, View.rel_copies, Finset.mem_singleton]
  exact and_congr_right fun _ ↦
    ⟨fun h hr ↦ funext fun l ↦ h l hr, fun h l hr ↦ congrFun (h hr) l⟩

variable {Q p s} {d : Digit s}

/- Budget term after bounding the angular integral over the whole circle. -/
private lemma budget_bound (h : Tuned Q p d) (hl : d.low) (l : Fin n) :
    (lows Q p s l).budget ≤ s.m * (s.b : ℝ) ^ 10 := by
  have hb : (2 : ℝ) ≤ s.b := by exact_mod_cast s.b_ge
  have h₁ : 1 + height Q ≤ (s.b : ℝ) ^ 2 := by nlinarith [h.input_le]
  refine (lows Q p s l).budget_le.trans ?_
  change (1 + height Q) / (1 / s.b / p.k) * 2 ≤ _
  rw [h.k_low hl, div_div_eq_mul_div, div_div_eq_mul_div, div_one]
  calc
    _ ≤ (s.b : ℝ) ^ 2 * s.m * s.b * s.b := by gcongr
    _ = s.m * (s.b : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr <;> linarith

variable (n)

lemma lowsOK (h : Tuned Q p d) (hl : d.low) :
    LowOK (start p n).view n (lows Q p s)
      (s.m * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ exponent) := by
  have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have bound (i : ℕ) (hi : i ≤ exponent) : (s.m : ℝ) ^ i ≤ (s.m : ℝ) ^ exponent :=
    pow_le_pow_right₀ (by linarith) hi
  constructor
  · exact fun l ↦ (held_input n Q p l).map Prod.snd
  · simpa [nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ budget_bound h hl l
  · rw [Fintype.card_fin]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))
  · intro _
    change 10 * (p.k : ℝ) ≤ _
    rw [h.k_low hl]
    refine le_trans ?_ (bound 5 (by decide))
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact (by norm_num : (10 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hm _)
  · intro _
    change (1 / s.b / (p.k : ℝ))⁻¹ ≤ _
    rw [h.k_low hl, div_div, one_div, inv_inv]
    refine le_trans ?_ (bound 2 (by decide))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.b_le_m) (Nat.cast_nonneg _)
  · intro l
    refine le_trans ?_ (bound 100 (by decide))
    simp only [lows, Band.card_div]
    exact_mod_cast s.regL.card_le

end Initial

namespace Realization

open NumberField

variable {Q p} (r : Realization Q p n)

/- Low signals in the extended state. -/
def lows (l : Fin n) : Low Q r.T.E :=
  (Initial.lows Q p s l).comap r.f

lemma lows_view :
    r.T.view.withLows (r.lows s) = r.star (Initial.destinations p) :=
  Initial.lows_view Q p s r.T.view r.f

lemma lows_charge :
    charge (r.lows s) = n * Initial.toll p (Initial.destinations p) := by
  have per (l : Fin n) : (r.lows s l).charge = Initial.toll p (Initial.destinations p) :=
    (r.lows s l).charge_eq
  simp only [charge, per, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma lows_copy (l : Fin n) :
    (r.lows s l).x = full r.setup.Y l := by
  rw [r.input]
  rfl

lemma lows_residual (l : Fin n) (e : r.T.E) :
    Q.repOne ((r.lows s l).res e) = full r.setup.Y l e - Q.α * lead r.setup.Y l e := by
  rw [r.input]
  exact (Initial.residual Q l _).symm

variable {s}

/- Low activation output signal built from full values. -/
def z (d : Digit s) : Sig n r.T.E (𝓞 K) :=
  fun l e ↦ Q.quotPow d.j 1 p.k * full r.out l e

variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {d : Digit s} {F : Profile}

/- A successful realization gives a full circuit at a low digit. -/
theorem fullDigit (lowProp : LowPropagation) (h : Tuned Q p d)
    (hl : d.low) (hf : ApertureProfile F) (hp : r.Priced H J d) :
    FullDigit Q H J exponent d F r.T.view (r.lows s) r.o (r.z d) where
  low := by
    refine (Initial.lowsOK n h hl).pull (f := r.f) ?_
    exact fun _ _ _ hx ↦ (r.f.map hx).1
  height l e := by
    rw [ite_eq_left hl]
    exact h.low_width hl (r.narrow l e).2
  tag t ht l P _ hs := by
    refine lowProp.tag r.pulse (h.k_low hl) (h.B_low hl).ge (r.lows_copy s)
      (fun _ ↦ rfl) ?_ t ht _ l (Momentum.of P) ?_
    · intro _ f hf'
      exact (Band.mem_carrier_div _ (by exact_mod_cast p.k_pos)).mpr (by rw [mul_comm]; exact hf')
    · simp [hs, EuclideanSpace.inner_single_left]
  birth := by rw [r.lows_charge, r.lows_view]; exact hp.birth _
  peel l := by
    have hq : Q.quotPow d.j 1 p.k * Q.α ^ p.k = Q.β d.j :=
      Q.quotPow_mul (by rw [one_mul, h.k_low hl]; exact d.ge)
    exact (lowProp.peel r.pulse (lows := r.lows s)
      (fun _ ↦ rfl) (fun i ↦ ⟨_, r.lows_residual s i⟩) hq s.N l).weaken hf.le
  standalone := by rw [r.lows_view]; exact hp.saturation _ hf

end Realization

end

/- ## High seeds -/

namespace Realization

variable {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

/- A successful realization gives a raw seed at a high digit. -/
theorem rawSeed (r : Realization Q p n) (h : Tuned Q p d)
    (hl : ¬ d.low) (hf : ApertureProfile F) (hp : r.Priced H J d) :
    IsRawSeed Q H J exponent d F r.T.view r.o where
  birth := by
    simpa only [star_empty, Initial.toll_empty, mul_zero, add_zero] using hp.birth ∅
  standalone := by simpa only [star_empty] using hp.saturation ∅ hf
  height l e := (r.narrow l e).1.mono (h.raw_width hl)
  bank :=
    r.final.seed r.narrow_fst r.narrow_snd (h.raw_bank_width hl) (h.k_high hl) h.raw_size

end Realization

/- ## Result -/

open Reflection.Mirror

/- Both halves (high seeds before further splitting). -/
theorem digits (hm : MirrorBound) (hc : Construction)
    (lowProp : LowPropagation) (hs : PulseSaturation)
    (Q : DigitPrime K) (hq : 10 ^ 6 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    CanLowDigit Q sa H J ∧ CanRawSeed Q sa H J := by
  constructor
  · refine ⟨exponent, ?_⟩
    filter_upwards [realize Q hc hq sa] with s h₀ d F hl hf
    obtain ⟨p, h, hp⟩ := h₀ d
    filter_upwards [Realization.priced H J hm hs h] with n hn
    obtain ⟨r⟩ := hp n
    exact ⟨r.T.E, inferInstance, inferInstance, Fin n, inferInstance, _, _, _, _,
      r.fullDigit lowProp h hl hf (hn r)⟩
  · refine ⟨exponent, ?_⟩
    filter_upwards [realize Q hc hq sa] with s h₀ d hl F hf
    obtain ⟨p, h, hp⟩ := h₀ d
    filter_upwards [Realization.priced H J hm hs h] with n hn
    obtain ⟨r⟩ := hp n
    exact ⟨r.T.E, inferInstance, inferInstance, _, _, r.rawSeed h hl hf (hn r)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Low.lean -/
section

/- # Low digit propagation

We instantiate the propagation induction twice, verifying

* tag propagation for full signals;
* knowledge propagation for residuals modulo a fixed precision.

At product gates, the complementary walls interplay with momentum
decomposition in the two variants much as for probe depth.
Here decomposition comes from

* the virtual spectral algebra product rule (in particular
  both factors must be in the last spectrum at their momenta);
* infimal convolution for knowledge.

See `Tagged` for how we can use finite geometry also on
the compactification. -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor NumberField Propagate Set Filter

variable {K : Type} [Field K] [NumberField K] {E : Type} {V : View Plane E}
  {q : ℕ} {p : Params q}

private lemma threshold (p : Params q) : 1 ≤ p.B ^ 4 :=
  one_le_pow₀ ((show (1 : ℝ) ≤ 10 ^ 4 by norm_num).trans p.B_ge)

section Tag

private lemma band_ne (w : Window p) {i h : ℕ} (hi : 0 < i) :
    (0 : Plane) ∉ w.band i h :=
  fun hb => p.eta_pos.not_ge (w.eta_le hi hb)

private lemma tracks_thin (p : Params q) (U : Cell) :
    Tracks (thin p U) (fun P => ∀ u ∈ U.vertices, P.coord u ≤ ((p.B ^ 4 : ℝ) : EReal)) := by
  apply Tracks.of_stable
  · exact .ball _ (fun _ _ => (Momentum.stableObs_coord _).le _)
  · intro z
    change U.support z ≤ p.B ^ 4 ↔ _
    simp only [U.support_eq, Finset.sup'_le_iff, Momentum.of_coord, EReal.coe_le_coe_iff]

variable {k : Type} [Field k] {m : ℕ} {A : SpectralAlgebra k m} {t : CoreTest K A E}

/- Tag test on full signals. -/
private def test (t : CoreTest K A E) : (E → 𝓞 K × 𝓞 K) →+* A :=
  t.eval.comp ((RingHom.snd _ _).compLeft E)

private lemma tagged_wall (p : Params q) (hav : t.Available V) {U : Cell} {x} {i : ℕ}
    (hx : V.center.HoldsOn U x) :
    Tagged A i (test t x) (thin p U)ᶜ := by
  intro P
  by_cases hp : P ∈ A.spec i (test t x)
  · filter_upwards [hav.eventually_support_le (hx.map Prod.snd) hp] with _ h hz
    exact (hz (h.trans (le_trans (by norm_num) (threshold p)))).elim
  · exact .of_forall (fun _ _ => hp)

/- On the band, pass the tag given by the degree. -/
private def tagging (w : Window p) (hav : t.Available V) :
    Propagator w V (𝓞 K × 𝓞 K) where
  Good i x := Tagged A i (test t x)
  subset := Tagged.subset
  union := Tagged.union
  zero := by
    rw [map_zero]
    exact fun _ => .of_forall fun _ _ => A.pass_zero _ _
  sub hx hy := by
    rw [map_sub]
    intro P
    filter_upwards [hx P, hy P] with _ hp hq h using (hp h).sub (hq h)
  wall hx _ := (tagged_wall p hav hx).subset inter_subset_right
  mul {_ _ U _ _ i _} ha hb hx hy _ _ hgeom := by
    rw [map_mul]
    simpa only [Nat.add_comm 1 i] using
      hx.mul hy (tagged_wall p hav ha) (tagged_wall p hav hb)
        ((w.tracks_band (Nat.succ_pos i) _).inter (tracks_thin p U))
        (fun hz => band_ne w (Nat.succ_pos _) hz.1) hgeom
  bit {_ z _ i h} hz hw _ hx hi _ := by
    rw [map_mul]
    have hbot : Tagged A 0 (test t z) univ := fun _ => .of_forall fun _ _ => A.pass_bot _ _
    simpa only [Nat.zero_add] using
      hbot.mul (Y := univ) hx (tagged_wall p hav hz)
        (fun _ => .of_forall fun _ hh => (hh trivial).elim)
        (w.tracks_band hi (h + 1)) (band_ne w hi)
        (fun _ _ hp hpz _ => ⟨trivial, hw.step hi hp hpz⟩)

end Tag

section Peel

/- If one factor is known at depth one on the needed band, then so is
the product (using walls where necessary). -/
private lemma knows_product (p : Params q) [NeZero q] {N : ℕ}
    {A B : Cell} {U S : Set Plane} {x y : E → ZMod (q ^ N)}
    (ha : V.Knows q x A.support)
    (hb : V.Knows q y B.support) (hy : V.Knows q y (S.indicator 1))
    (hgeom : ∀ X Y, X + Y ∈ U → X ∈ thin p A → Y ∈ thin p B → Y ∈ S) :
    V.Knows q (x * y) (U.indicator 1) := by
  refine ha.mul (hy.sup hb) fun X Y => ?_
  refine via_small p (fun _ => threshold p) (A.support_nonneg X)
    (le_max_of_le_right (B.support_nonneg Y)) ?_
  intro hp hX hY
  refine le_add_of_nonneg_of_le (A.support_nonneg X) (le_max_of_le_left ?_)
  rw [indicator_of_mem (hgeom X Y hp hX (max_le_iff.mp hY).2)]
  exact le_rfl

variable (Q : DigitPrime K) (N : ℕ)

/- Residual at degree `i`, reduced modulo `α^N`. -/
private def resid (i : ℕ) (x : 𝓞 K × 𝓞 K) : ZMod (Q.q ^ N) :=
  Q.red N (x.2 - Q.α ^ i * x.1)

/- On the band, attain residual knowledge depth one. We allow knowledge in
a larger view `W`, since we want to take advantage of low residue copies. -/
private def peeling {p : Params Q.q} (w : Window p) {W : View Plane E} (hw : V ≤ W) :
    Propagator w V (𝓞 K × 𝓞 K) where
  Good i x U := W.Knows Q.q (fun e => resid Q N i (x e)) (U.indicator 1)
  subset hx hsub := hx.weaken (indicator_le_indicator_of_subset hsub (fun _ => zero_le_one))
  union hx hy := (hx.sup hy).weaken indicator_union_le
  zero := View.Knows.zero.congr (fun _ => by simp [resid])
  sub hx hy := (hx.sub hy).congr fun e => by simp [resid]; ring
  wall {_ _ i _} hx _ :=
    ((hx.map (resid Q N i)).knows.mono hw).weaken (indicator_wall (fun _ _ => threshold p))
  mul {_ _ _ x y i _} ha hb hx hy _ _ hgeom := by
    -- full(x) * residual(y) + (α^i * lead(y)) * residual(x)
    refine (View.Knows.add
      (knows_product p ((ha.map (fun z => Q.red N z.2)).knows.mono hw)
        ((hb.map (resid Q N i)).knows.mono hw) hy
        (fun X Y hp hX hY => (hgeom X Y hp hX hY).2))
      (knows_product p ((hb.map (fun z => Q.red N (Q.α ^ i * z.1))).knows.mono hw)
        ((ha.map (resid Q N 1)).knows.mono hw) hx
        (fun Y X hp hY hX => (hgeom X Y (add_comm Y X ▸ hp) hX hY).1))).congr ?_
    intro e
    simp [resid, pow_succ]
    ring
  bit hz hwide hbit hx hi _ := by
    refine (knows_product p ((hz.map (fun z => Q.red N z.2)).knows.mono hw)
      (B := 0) ?_ hx (fun _ _ hp hX _ => hwide.step hi hp hX)).congr ?_
    · rw [Cell.support_zero]
      exact .at_zero
    · intro e
      rcases hbit e with h | h <;> simp [resid, h]

end Peel

private lemma coord_axis (P : Momentum) : P.coord axis = P.s := by
  have : axis = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp
  exact congrArg P.coord this

/- Both low-digit propagation conclusions. -/
theorem lowPropagation : LowPropagation where
  tag {K _ _ Q _ s p E V n setup o} ho hk hB lows hx hv hS k _ A t ht γ i P hP := by
    let T := tagging (lowWindow p) ht.available
    have hY (l : Fin n) : T.Good 1 (setup.Y l) ((lowWindow p).band 1 0) := by
      change Tagged A 1 (t.eval (full setup.Y l)) _
      rw [← hx, ((lowWindow p).tracks_band Nat.zero_lt_one 0).tagged_iff]
      rintro P' ⟨f, hs, hf⟩
      rw [Nat.cast_one, div_one] at hf
      apply ht.low l hs
      · exact hS l _ (lowWindow_low p s hB t.mem hf)
      · rw [Low.dest, P'.coord_smul, coord_axis, hs, hv, ← EReal.coe_mul]
        exact EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (by norm_num) (lowWindow_dest p hf))
    -- Propagate to output.
    have h := T.propagate ho.derived le_rfl hY i
    change Tagged A p.k (t.eval (full o i)) _ at h
    rw [((lowWindow p).tracks_band p.k_pos _).tagged_iff] at h
    -- Scale the output.
    change A.Pass _ (t.eval (γ • full o i)) P
    rw [t.eval_smul]
    have hp := h P ⟨1, by simpa, lowWindow_out p (by omega)⟩
    rw [hk] at hp
    exact hp.smul _

  peel {K _ _ Q p E V n setup o} ho lows hv hf γ j hγ N i := by
    let T := peeling Q N (lowWindow p) (V.le_withLows lows)
    have hY (l : Fin n) : T.Good 1 (setup.Y l) ((lowWindow p).band 1 0) := by
      -- Input residual is recoverable at the low-copy destination.
      obtain ⟨f, hf⟩ := hf l
      have hd : (V.withLows lows).center.Holds (lows l).dest
          (fun e => resid Q N 1 (setup.Y l e)) := by
        refine (((V.has_withLows lows l).holds.map (Q.red N ∘ f)).mono le_sup_left).congr ?_
        intro e
        rw [Function.comp_apply, hf, resid, pow_one]
        rfl
      refine (View.Knows.of_holds_single hd).weaken fun P =>
        indicator_apply_le' (fun hb => le_max_of_le_left ?_) (fun _ => le_max_right ..)
      rw [Low.dest, real_inner_smul_left, axis_inner, hv]
      exact lowWindow_dest p (by simpa [Window.band] using hb)
    -- Propagate to output.
    have h := T.propagate ho.derived le_rfl hY i
    change (V.withLows lows).Knows Q.q _ _ at h
    -- Homogeneity turns depth one at horizontal one into depth
    -- at least the positive part of the horizontal momentum.
    refine ((h.const_mul (Q.red N γ)).congr ?_).weaken_homogeneous ?_
    · intro e
      rw [← hγ, resid, ← map_mul, mul_sub, ← mul_assoc]
      rfl
    · intro P
      rcases le_or_gt (P 0) 0 with hp | hp
      · exact .inl (max_le hp le_rfl)
      refine .inr ⟨(P 0)⁻¹, inv_pos.mpr hp, ?_⟩
      have hb : (P 0)⁻¹ • P ∈ (lowWindow p).band p.k (3 * p.k) := by
        change (P 0)⁻¹ * P 0 / p.k ∈ (lowWindow p).trims _
        rw [inv_mul_cancel₀ hp.ne']
        exact lowWindow_out p (by omega)
      rw [indicator_of_mem hb, max_eq_left hp.le, inv_mul_cancel₀ hp.ne']
      exact le_rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Potential.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Convex potential and probe windows

`potential i` is the target of probe-depth propagation at degree `i`,
as in (t:depth). The target is only on the band (the band of a window
chosen for depth propagation here) where the normalized horizontal
momentum is in a trimmed subinterval of [1,q].

This file sets up the target and proves the numerical properties used
to propagate depth through multiplication, permutations, etc. -/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} (p : Params q)

/- Use this window for depth propagation. -/
def depthWindow : Window p where
  left := 1 + p.eta / 4
  right := q - p.eta / 4
  left_bound := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := 1 + (p.B ^ 2)⁻¹ / 4;
                       let aux1_1 : ℝ := @Rules.L true aux1_0;
                       let aux1_2 : ℝ := @Rules.L true ((p.B ^ 2)⁻¹);
                       let aux1_3 : ℝ := @Rules.L true (p.B ^ 2);
                       let aux1_4 : ℝ := @Rules.L true (10 ^ 4);
                       let aux1_5 : ℝ := @Rules.Scale.K true 10000 1;
                       let aux1_6 : ℝ := @Rules.Scale.K true 2 1;
                       let aux1_7 : ℝ := @Rules.Scale.K true 625 1;
                       let aux1_8 : ℝ := @Rules.Scale.K true 5 1;
                       let aux1_9 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                       let aux1_10 := @Rules.inv_rules true (p.B ^ 2);
                       let aux1_11 := @Asym.realNLe ((p.B ^ 2)⁻¹) aux1_0 premise1;
                       let aux1_12 := @Rules.Scale.linear ((p.B ^ 2)⁻¹ * 4⁻¹) ((p.B ^ 2)⁻¹) false 1 3
                           (@Rules.Scale.right ((p.B ^ 2)⁻¹) 4⁻¹ false 1 4 (@Rules.Scale.inv 4 false 4 1 (@Rules.Scale.nat 4)));
                       let aux1_13 := show (((0 : ℝ)) : ℝ) ≤ ((p.B ^ 2)⁻¹ * 4⁻¹) from by linarith only [
                           (show (((0 : ℝ)) : ℝ) ≤ ((p.B ^ 2)⁻¹) from aux1_10.2.2.2.1 ((@Rules.powEvenRules p.B 2
                           (@Rules.powEven 1)).1)), (show ((4 * ((p.B ^ 2)⁻¹ * 4⁻¹)) : ℝ) = ((p.B ^ 2)⁻¹) from aux1_12)];
                       let aux1_14 := @Rules.add_rule 1 ((p.B ^ 2)⁻¹ / 4);
                       show False from by linarith only [(show ((16 * aux1_1) : ℝ) < (-(425 * 1)) from by linarith only [
                           (show ((16 * aux1_2) : ℝ) ≤ (-(425 * 1)) from by linarith only [
                           (show ((425 * 1) : ℝ) ≤ (16 * aux1_3) from by linarith only [
                           (show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from by linarith only [
                           (show ((425 * 1) : ℝ) ≤ (32 * aux1_4) from by linarith only [
                           (show ((425 * 1) : ℝ) ≤ (32 * aux1_5) from by linarith only [
                           (show (1 : ℝ) ≤ aux1_6 from @chainWW 1 (@Rules.L true 2) aux1_6 (@RealTerm.eqGe (@Rules.L true 2) 1
                           (@Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo)) (@RealTerm.eqGe aux1_6
                           (@Rules.L true 2) (@Rules.Scale.K2 true))), (show ((297 * 1) : ℝ) ≤ (32 * aux1_7) from by linarith only [
                           (show ((297 * 1) : ℝ) ≤ (128 * aux1_8) from by linarith only [
                           (show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 (@Rules.Scale.linear
                           (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo)),
                           (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_8) from
                           (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1)]),
                           (show (aux1_7 : ℝ) = (4 * aux1_8) from @Rules.Scale.Kpower true 625 4 5 rfl)]),
                           (show (aux1_5 : ℝ) = ((4 * aux1_6) + aux1_7) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl)]),
                           (show (aux1_4 : ℝ) = aux1_5 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_9)]),
                           (show (aux1_4 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge
                           (show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                           (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                           (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_9)]))]),
                           (show (aux1_3 : ℝ) = (2 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 2 rfl).2).2).1)]),
                           (show (aux1_2 : ℝ) = (-aux1_3) from aux1_10.1)]),
                           (show (aux1_1 : ℝ) < aux1_2 from @liftLt true aux1_0 ((p.B ^ 2)⁻¹) aux1_11
                           (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                           (show (((0 : ℝ)) : ℝ) ≤ ((p.B ^ 2)⁻¹ * 4⁻¹) from aux1_13),
                           (show (aux1_0 : ℝ) = (1 + ((p.B ^ 2)⁻¹ * 4⁻¹)) from aux1_14)]))]),
                           (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe (@Rules.L true 1) ((0 : ℝ))
                           (@Rules.log_one_rule true)), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                           (show ((@Rules.L true 1) : ℝ) < aux1_1 from @Rules.compareLt true false false 0 0 1 aux1_0
                           @Rules.one_rule (show (1 : ℝ) < aux1_0 from by linarith only [
                           (show ((85 * 1) : ℝ) < (64 * aux1_0) from by linarith only [
                           (show ((21 * 1) : ℝ) < (64 * ((p.B ^ 2)⁻¹ * 4⁻¹)) from by linarith only [
                           (show ((21 * 1) : ℝ) < (16 * ((p.B ^ 2)⁻¹)) from by linarith only [
                           (show ((21 * 1) : ℝ) < (16 * aux1_0) from by linarith only [
                           (show ((5 * 1) : ℝ) < (16 * ((p.B ^ 2)⁻¹ * 4⁻¹)) from by linarith only [
                           (show ((5 * 1) : ℝ) < (4 * ((p.B ^ 2)⁻¹)) from by linarith only [
                           (show ((5 * 1) : ℝ) < (4 * aux1_0) from by linarith only [
                           (show (1 : ℝ) < (4 * ((p.B ^ 2)⁻¹ * 4⁻¹)) from @chainSW 1 ((p.B ^ 2)⁻¹) (4 * ((p.B ^ 2)⁻¹ * 4⁻¹))
                           (@chainWS 1 aux1_0 ((p.B ^ 2)⁻¹) (show (1 : ℝ) ≤ aux1_0 from by linarith only [
                           (show (((0 : ℝ)) : ℝ) ≤ ((p.B ^ 2)⁻¹ * 4⁻¹) from aux1_13),
                           (show (aux1_0 : ℝ) = (1 + ((p.B ^ 2)⁻¹ * 4⁻¹)) from aux1_14)]) aux1_11)
                           (@RealTerm.eqGe (4 * ((p.B ^ 2)⁻¹ * 4⁻¹)) ((p.B ^ 2)⁻¹) aux1_12)),
                           (show (aux1_0 : ℝ) = (1 + ((p.B ^ 2)⁻¹ * 4⁻¹)) from aux1_14)]),
                           (show (aux1_0 : ℝ) < ((p.B ^ 2)⁻¹) from aux1_11)]),
                           (show ((4 * ((p.B ^ 2)⁻¹ * 4⁻¹)) : ℝ) = ((p.B ^ 2)⁻¹) from aux1_12)]),
                           (show (aux1_0 : ℝ) = (1 + ((p.B ^ 2)⁻¹ * 4⁻¹)) from aux1_14)]),
                           (show (aux1_0 : ℝ) < ((p.B ^ 2)⁻¹) from aux1_11)]),
                           (show ((4 * ((p.B ^ 2)⁻¹ * 4⁻¹)) : ℝ) = ((p.B ^ 2)⁻¹) from aux1_12)]),
                           (show (aux1_0 : ℝ) = (1 + ((p.B ^ 2)⁻¹ * 4⁻¹)) from aux1_14)]),
                           (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))]))
  right_bound := sub_le_self _ (by have := p.eta_pos; positivity)

/- Band after trimming contains [1+η/2, q-η/2] at the heights reached. -/
lemma depthWindow_trims {h : ℕ} (hh : h ≤ 4 * p.k) :
    Set.Icc (1 + p.eta / 2) (q - p.eta / 2) ⊆ (depthWindow p).trims h := by
  have hloss : h * (p.B ^ 8)⁻¹ ≤ p.eta / 4 := by exact (Classical.byContradiction
      (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
                              let aux1_1 := @chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ))
                                  (show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))])
                                  (@Asym.natLe 2 p.k p.k_ge);
                              let aux1_2 : ℝ := ((↑(4 * p.k) : ℝ) : ℝ);
                              let aux1_3 : ℝ := @Rules.L true aux1_2;
                              let aux1_4 : ℝ := ((↑4 : ℝ) * (↑p.k : ℝ) : ℝ);
                              let aux1_5 : ℝ := @Rules.L true aux1_4;
                              let aux1_6 : ℝ := @Rules.L true (p.B ^ 2);
                              let aux1_7 : ℝ := @Rules.L true ((p.B ^ 2)⁻¹);
                              let aux1_8 := @Rules.inv_rules true (p.B ^ 2);
                              let aux1_9 : ℝ := @Rules.L true ((p.B ^ 8)⁻¹);
                              let aux1_10 : ℝ := @Rules.L true (p.B ^ 8);
                              let aux1_11 := @Rules.inv_rules true (p.B ^ 8);
                              let aux1_12 := (@Rules.npowLit true p.B 2 rfl).2;
                              let aux1_13 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_14 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_15 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_16 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_17 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_18 : ℝ := @Rules.Scale.K true 4 1;
                              let aux1_19 : ℝ := @Rules.Scale.K true 1 4;
                              let aux1_20 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_21 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_15)];
                              let aux1_22 : ℝ := @Rules.L true ((p.B ^ 2)⁻¹ * 4⁻¹);
                              let aux1_23 := @Rules.Scale.right ((p.B ^ 2)⁻¹) 4⁻¹ false 1 4 (@Rules.Scale.inv 4 false 4 1
                                  (@Rules.Scale.nat 4));
                              let aux1_24 := aux1_8.2.1 (aux1_12.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_21 p.B_ge));
                              let aux1_25 : ℝ := ((↑h : ℝ) * (p.B ^ 8)⁻¹ : ℝ);
                              let aux1_26 : ℝ := @Rules.L true aux1_25;
                              let aux1_27 : ℝ := @Rules.L true (((↑h : ℝ) : ℝ));
                              let aux1_28 := ((((((@Rules.mul_rules true (((↑h : ℝ) : ℝ)) ((p.B ^ 8)⁻¹)).2).2).2).2).2).2;
                              let aux1_29 := @Rules.Scale.linear ((p.B ^ 2)⁻¹ * 4⁻¹) ((p.B ^ 2)⁻¹) false 1 3 aux1_23;
                              let aux1_30 := @Asym.realNLe aux1_25 ((p.B ^ 2)⁻¹ / 4) premise1;
                              let aux1_31 := @chainWS ((0 : ℝ)) ((p.B ^ 2)⁻¹ * 4⁻¹) aux1_25
                                  (show (((0 : ℝ)) : ℝ) ≤ ((p.B ^ 2)⁻¹ * 4⁻¹) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) ≤ ((p.B ^ 2)⁻¹) from aux1_8.2.2.2.1 ((@Rules.powEvenRules p.B 2
                                  (@Rules.powEven 1)).1)), (show ((4 * ((p.B ^ 2)⁻¹ * 4⁻¹)) : ℝ) = ((p.B ^ 2)⁻¹)
                                  from aux1_29)]) aux1_30;
                              show False from by linarith only [(show (aux1_0 : ℝ) ≤
                                  (@Rules.L true p.B) from @liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le aux1_1),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_3 : ℝ) = aux1_5 from @Rules.compareEq true aux1_2 aux1_4 (@Rules.nat_mul 4 p.k)),
                                  (show (aux1_7 : ℝ) = (-aux1_6) from aux1_8.1), (show (aux1_9 : ℝ) = (-aux1_10) from aux1_11.1),
                                  (show (aux1_6 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_12.2.1),
                                  (show (aux1_10 : ℝ) = (8 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 8 rfl).2).2).1),
                                  (show (aux1_14 : ℝ) = aux1_13 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_15),
                                  (show (aux1_13 : ℝ) = ((4 * aux1_16) + aux1_17)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_19 : ℝ) = (-aux1_18) from @Rules.Scale.Kinv true 4),
                                  (show (aux1_18 : ℝ) = (2 * aux1_16) from @Rules.Scale.Kpower true 4 2 2 rfl),
                                  (show (aux1_16 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_17 : ℝ) = (4 * aux1_20) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_20) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_14 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_21),
                                  (show (aux1_5 : ℝ) = (aux1_0 + aux1_18) from
                                  (@Rules.Scale.lift true aux1_4 (((↑p.k : ℝ) : ℝ)) false 4 1
                                  (@Rules.Scale.left (((↑4 : ℝ) : ℝ)) (((↑p.k : ℝ) : ℝ)) false 4 1
                                  (@Rules.Scale.nat 4)) rfl).1 aux1_1), (show (aux1_22 : ℝ) = (aux1_7 + aux1_19) from
                                  (@Rules.Scale.lift true ((p.B ^ 2)⁻¹ * 4⁻¹) ((p.B ^ 2)⁻¹) false 1 4 aux1_23 rfl).1 aux1_24),
                                  (show (aux1_26 : ℝ) = (aux1_27 + aux1_9) from aux1_28.2.2.2.2.1 aux1_31),
                                  (show (aux1_27 : ℝ) ≤ aux1_3 from @liftLe true (((↑h : ℝ) : ℝ)) aux1_2
                                  (@Asym.natLe h (4 * p.k) hh) (@RealTerm.notLe (((↑h : ℝ) : ℝ)) ((0 : ℝ)) (@revLe
                                  (@RealTerm.le (((↑h : ℝ) : ℝ)) ((0 : ℝ))) aux1_25 ((0 : ℝ)) (@skipGuard
                                  (@RealTerm.le (((↑h : ℝ) : ℝ)) ((0 : ℝ))) (@RealTerm.le ((0 : ℝ)) ((p.B ^ 8)⁻¹))
                                  (@RealTerm.le aux1_25 ((0 : ℝ))) aux1_28.1 (aux1_11.2.2.2.1 ((@Rules.powEvenRules p.B 8
                                  (@Rules.powEven 4)).1))) aux1_31))), (show (aux1_22 : ℝ) < aux1_26
                                  from @liftLt true ((p.B ^ 2)⁻¹ * 4⁻¹) aux1_25 aux1_30
                                  (show (((0 : ℝ)) : ℝ) < ((p.B ^ 2)⁻¹ * 4⁻¹) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < ((p.B ^ 2)⁻¹) from aux1_24),
                                  (show ((4 * ((p.B ^ 2)⁻¹ * 4⁻¹)) : ℝ) = ((p.B ^ 2)⁻¹) from aux1_29)]))]))
  simp only [Window.trims, depthWindow]
  apply Set.Icc_subset_Icc <;> linarith

/- Target before restricting to a band. -/
def potential (i : ℕ) (P : Plane) : ℝ :=
  p.c * i * p.psi (P 0 / i)

set_option maxRecDepth 10000 in
lemma potential_le {i h : ℕ} (hi : i ≤ p.k)
    {P : Plane} (hP : P ∈ (depthWindow p).band i h) :
    potential p i P ≤ p.B ^ 4 := by
  have hc := p.c_pos
  calc
    _ ≤ p.c * i * q := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (p.psi_upper ?_).trans ((depthWindow p).div_le hP)
      apply le_trans _ ((depthWindow p).band_bounds hP).1
      exact p.eta_pos.le.trans (depthWindow p).left_bound
    _ ≤ _ := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (10 ^ 4);
                    let aux1_1 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                    let aux1_2 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                        (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((10 ^ 4) : ℝ) = (10000 * 1)
                        from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_1)];
                    let aux1_3 : ℝ := @Rules.L true (p.B ^ 4);
                    let aux1_4 := (@Rules.npowLit true p.B 4 rfl).2;
                    let aux1_5 : ℝ := @Rules.L true ((p.B ^ 60)⁻¹);
                    let aux1_6 : ℝ := @Rules.L true (p.B ^ 60);
                    let aux1_7 := @Rules.inv_rules true (p.B ^ 60);
                    let aux1_8 : ℝ := @Rules.Scale.K true 10000 1;
                    let aux1_9 : ℝ := @Rules.Scale.K true 2 1;
                    let aux1_10 : ℝ := @Rules.Scale.K true 625 1;
                    let aux1_11 : ℝ := @Rules.Scale.K true 25 1;
                    let aux1_12 : ℝ := @Rules.Scale.K true 100 1;
                    let aux1_13 : ℝ := @Rules.Scale.K true 5 1;
                    let aux1_14 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
                    let aux1_15 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                        (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show (2 : ℝ) = (2 * 1)
                        from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                    let aux1_16 : ℝ := (100 * (↑q : ℝ) : ℝ);
                    let aux1_17 : ℝ := @Rules.L true aux1_16;
                    let aux1_18 := @chainSW ((0 : ℝ)) 2 (((↑q : ℝ) : ℝ)) aux1_15 (@Asym.natLe 2 q p.q_ge);
                    let aux1_19 := @Rules.Scale.left 100 (((↑q : ℝ) : ℝ)) false 100 1 (@Rules.Scale.nat 100);
                    let aux1_20 : ℝ := ((p.B ^ 60)⁻¹ * (↑i : ℝ) * (↑q : ℝ) : ℝ);
                    let aux1_21 : ℝ := @Rules.L true aux1_20;
                    let aux1_22 : ℝ := ((p.B ^ 60)⁻¹ * (↑i : ℝ) : ℝ);
                    let aux1_23 : ℝ := @Rules.L true aux1_22;
                    let aux1_24 : ℝ := @Rules.L true (((↑q : ℝ) : ℝ));
                    let aux1_25 := ((((((@Rules.mul_rules true aux1_22 (((↑q : ℝ) : ℝ))).2).2).2).2).2).2;
                    let aux1_26 := @Asym.realNLe aux1_20 (p.B ^ 4) premise1;
                    let aux1_27 := @chainWS ((0 : ℝ)) (p.B ^ 4) aux1_20 ((@Rules.powEvenRules p.B 4 (@Rules.powEven 2)).1) aux1_26;
                    let aux1_28 : ℝ := @Rules.L true (((↑i : ℝ) : ℝ));
                    let aux1_29 := (((((@Rules.mul_rules true ((p.B ^ 60)⁻¹) (((↑i : ℝ) : ℝ))).2).2).2).2).2;
                    show False from by linarith only [(show (aux1_0 : ℝ) ≤ (@Rules.L true p.B)
                        from @liftLe true (10 ^ 4) p.B p.B_ge aux1_2), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                        (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                        (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                        (show (aux1_3 : ℝ) = (4 * (@Rules.L true p.B)) from aux1_4.2.1),
                        (show (aux1_5 : ℝ) = (-aux1_6) from aux1_7.1), (show (aux1_6 : ℝ) = (60 *
                        (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 60 rfl).2).2).1),
                        (show (aux1_0 : ℝ) = aux1_8 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_1),
                        (show (aux1_8 : ℝ) = ((4 * aux1_9) + aux1_10) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                        (show (aux1_12 : ℝ) = ((2 * aux1_9) + aux1_11) from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl),
                        (show (aux1_9 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                        (show (aux1_10 : ℝ) = (4 * aux1_13) from @Rules.Scale.Kpower true 625 4 5 rfl),
                        (show (aux1_11 : ℝ) = (2 * aux1_13) from @Rules.Scale.Kpower true 25 2 5 rfl),
                        (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_13) from
                        (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                        (show (aux1_14 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le
                        (@chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ)) aux1_15 (@Asym.natLe 2 p.k p.k_ge))),
                        (show (aux1_17 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true aux1_16 p.B p.q_bound
                        (show (((0 : ℝ)) : ℝ) < aux1_16 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) : ℝ))
                        from aux1_18), (show (aux1_16 : ℝ) = (100 * (((↑q : ℝ) : ℝ)))
                        from @Rules.Scale.linear aux1_16 (((↑q : ℝ) : ℝ)) false 100 0 aux1_19)])),
                        (show (aux1_21 : ℝ) = (aux1_23 + aux1_24) from aux1_25.2.2.2.2.1 aux1_27),
                        (show (aux1_17 : ℝ) = (aux1_24 + aux1_12) from (@Rules.Scale.lift true aux1_16
                        (((↑q : ℝ) : ℝ)) false 100 1 aux1_19 rfl).1 aux1_18),
                        (show (aux1_28 : ℝ) ≤ aux1_14 from @liftLe true (((↑i : ℝ) : ℝ)) (((↑p.k : ℝ) : ℝ))
                        (@Asym.natLe i p.k hi) (@RealTerm.notLe (((↑i : ℝ) : ℝ)) ((0 : ℝ)) (@revLe
                        (@RealTerm.le (((↑i : ℝ) : ℝ)) ((0 : ℝ))) aux1_22 ((0 : ℝ)) (aux1_29.1 (aux1_7.2.2.2.1
                        ((@Rules.powEvenRules p.B 60 (@Rules.powEven 30)).1))) (@RealTerm.notLe aux1_22 ((0 : ℝ)) (@revLe
                        (@RealTerm.le aux1_22 ((0 : ℝ))) aux1_20 ((0 : ℝ)) (@skipGuard (@RealTerm.le aux1_22 ((0 : ℝ)))
                        (@RealTerm.le ((0 : ℝ)) (((↑q : ℝ) : ℝ))) (@RealTerm.le aux1_20 ((0 : ℝ))) aux1_25.1
                        ((@Rules.nat_rules q).1)) aux1_27))))), (show (aux1_3 : ℝ) < aux1_21
                        from @liftLt true (p.B ^ 4) aux1_20 aux1_26 (aux1_4.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_2 p.B_ge))),
                        (show (aux1_23 : ℝ) = (aux1_5 + aux1_28) from aux1_29.2.2.2.2.2.1 (@RealTerm.notLe aux1_22 ((0 : ℝ))
                        (@revLe (@RealTerm.le aux1_22 ((0 : ℝ))) aux1_20 ((0 : ℝ)) (@skipGuard (@RealTerm.le aux1_22 ((0 : ℝ)))
                        (@RealTerm.le ((0 : ℝ)) (((↑q : ℝ) : ℝ))) (@RealTerm.le aux1_20 ((0 : ℝ))) aux1_25.1
                        ((@Rules.nat_rules q).1)) aux1_27)))]))

/- Jensen with degree weights `1,i`. -/
set_option maxRecDepth 10000 in
lemma potential_succ (X Y : Plane) {i : ℕ} (hi : 0 < i) :
    potential p (i + 1) (X + Y) ≤ potential p 1 X + potential p i Y := by
  have hi' : 0 < (i : ℝ) := by positivity
  have h := p.psi_convex.2 (Set.mem_univ (X 0)) (Set.mem_univ (Y 0 / i))
    (show 0 ≤ 1 / ((i : ℝ) + 1) by positivity)
    (show 0 ≤ i / ((i : ℝ) + 1) by positivity) (by field_simp; ring)
  simp only [smul_eq_mul] at h
  rw [show 1 / (i + 1) * X 0 + i / (i + 1) * (Y 0 / i) = (X 0 + Y 0) / (i + 1) by
    field_simp] at h
  simp only [potential, Nat.cast_add, Nat.cast_one, mul_one, div_one]
  refine (mul_le_mul_of_nonneg_left h
    (show 0 ≤ p.c * (i + 1) from mul_nonneg p.c_pos.le (by positivity))).trans ?_
  exact le_of_eq (by field_simp)

/- The support of the controller can pay for the change of a
Lipschitz target in a momentum decomposition. -/
set_option maxRecDepth 80000 in
lemma lipschitz_shift {g : ℝ → ℝ} (hg : ∀ t u, g t - g u ≤ p.B ^ 4 * |t - u|)
    {K : Cell} (hw : Wide p K) (X Y : Plane) {d : ℝ} (hd : 0 < d) :
    p.c * d * g ((X + Y) 0 / d) ≤ K.support X + p.c * d * g (Y 0 / d) := by
  rw [← sub_le_iff_le_add, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left (hg _ _) (mul_nonneg p.c_pos.le hd.le)).trans ?_
  rw [← sub_div, show (X + Y) 0 - Y 0 = X 0 from add_sub_cancel_right _ _,
    abs_div, abs_of_pos hd]
  calc
    _ = p.c * p.B ^ 4 * |X 0| := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (by exact (Classical.byContradiction
        (fun premise1 => let aux1_0 : ℝ := @Rules.L true (p.B ^ 6000);
                              let aux1_1 : ℝ := (p.B ^ 60)⁻¹ * p.B ^ 4;
                              let aux1_2 : ℝ := @Rules.L true aux1_1;
                              let aux1_3 := @Asym.realNLe aux1_1 (p.B ^ 6000) premise1;
                              let aux1_4 := (@Rules.npowLit true p.B 6000 rfl).2;
                              let aux1_5 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_6 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_5)];
                              let aux1_7 : ℝ := @Rules.L true ((p.B ^ 60)⁻¹);
                              let aux1_8 : ℝ := @Rules.L true (p.B ^ 60);
                              let aux1_9 : ℝ := @Rules.L true (p.B ^ 4);
                              let aux1_10 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_11 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_12 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_13 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_14 : ℝ := @Rules.Scale.K true 5 1;
                              show False from by linarith only [(show (aux1_0 : ℝ) < aux1_2
                                  from @liftLt true (p.B ^ 6000) aux1_1 aux1_3 (aux1_4.1
                                  (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_6 p.B_ge))),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_0 : ℝ) = (6000 * (@Rules.L true p.B)) from aux1_4.2.1),
                                  (show (aux1_7 : ℝ) = (-aux1_8) from (@Rules.inv_rules true (p.B ^ 60)).1),
                                  (show (aux1_9 : ℝ) = (4 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1),
                                  (show (aux1_8 : ℝ) = (60 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 60 rfl).2).2).1),
                                  (show (aux1_11 : ℝ) = aux1_10 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_5),
                                  (show (aux1_10 : ℝ) = ((4 * aux1_12) + aux1_13)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_12 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_13 : ℝ) = (4 * aux1_14) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_14) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_11 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_6),
                                  (show (aux1_2 : ℝ) = (aux1_7 + aux1_9) from (((((((((((@Rules.mul_rules true ((p.B ^ 60)⁻¹)
                                  (p.B ^ 4)).2).2).2).2).2).2).2).2).2).2).1
                                  (@chainWS ((0 : ℝ)) (p.B ^ 6000) aux1_1 ((@Rules.powEvenRules p.B 6000
                                  (@Rules.powEven 3000)).1) aux1_3))]))) (abs_nonneg _)).trans (hw X)

lemma potential_shift {K : Cell} (hw : Wide p K) (X Y : Plane) {i : ℕ} (hi : 0 < i) :
    potential p i (X + Y) ≤ K.support X + potential p i Y := by
  refine lipschitz_shift p ?_ hw X Y (by positivity)
  intro t u
  have h := p.psi_lipschitz.dist_le_mul t u
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one] at h
  exact ((le_abs_self _).trans h).trans
    (mul_le_mul_of_nonneg_right (by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑q : ℝ) : ℝ));
                              let aux1_1 := @Asym.natLe 2 q p.q_ge;
                              let aux1_2 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                              let aux1_3 : ℝ := @Rules.Scale.K true 100 1;
                              let aux1_4 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_5 : ℝ := @Rules.Scale.K true 25 1;
                              let aux1_6 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_7 : ℝ := (100 * (↑q : ℝ) : ℝ);
                              let aux1_8 : ℝ := @Rules.L true aux1_7;
                              let aux1_9 : ℝ := @Rules.L true (p.B ^ 4);
                              let aux1_10 := @chainSW ((0 : ℝ)) 2 (((↑q : ℝ) : ℝ)) aux1_2 aux1_1;
                              let aux1_11 := @Rules.Scale.left 100 (((↑q : ℝ) : ℝ)) false 100 1 (@Rules.Scale.nat 100);
                              show False from by linarith only [(show (1 : ℝ) ≤ aux1_0 from @chainWW 1 (@Rules.L true 2) aux1_0
                                  (@RealTerm.eqGe (@Rules.L true 2) 1 (@Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo))
                                  (@liftLe true 2 (((↑q : ℝ) : ℝ)) aux1_1 aux1_2)),
                                  (show ((425 * 1) : ℝ) ≤ (64 * aux1_3) from by linarith only [
                                  (show (1 : ℝ) ≤ aux1_4 from @chainWW 1 (@Rules.L true 2) aux1_4 (@RealTerm.eqGe
                                  (@Rules.L true 2) 1 (@Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo))
                                  (@RealTerm.eqGe aux1_4 (@Rules.L true 2) (@Rules.Scale.K2 true))),
                                  (show ((297 * 1) : ℝ) ≤ (64 * aux1_5) from by linarith only [
                                  (show ((297 * 1) : ℝ) ≤ (128 * aux1_6) from by linarith only [
                                  (show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 (@Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo)),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_6) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1)]),
                                  (show (aux1_5 : ℝ) = (2 * aux1_6) from @Rules.Scale.Kpower true 25 2 5 rfl)]),
                                  (show (aux1_3 : ℝ) = ((2 * aux1_4) + aux1_5)
                                  from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl)]),
                                  (show ((262144 * aux1_8) : ℝ) < (1048577 * 1) from by linarith only [
                                  (show ((262144 * (@Rules.L true p.B)) : ℝ) < (1048577 * 1) from by linarith only [
                                  (show ((65536 * aux1_9) : ℝ) < (1048577 * 1) from by linarith only [
                                  (show ((p.B ^ 4) : ℝ) < 1 from @Asym.realNLe 1 (p.B ^ 4) premise1),
                                  (show ((65536 * aux1_9) : ℝ) < ((p.B ^ 4) + (1048576 * 1))
                                  from ((@Rules.log_rules true (p.B ^ 4)).2).1 ((@Rules.powEvenRules p.B 4
                                  (@Rules.powEven 2)).1))]), (show (aux1_9 : ℝ) = (4 *
                                  (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1)]),
                                  (show (aux1_8 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true aux1_7 p.B p.q_bound
                                  (show (((0 : ℝ)) : ℝ) < aux1_7 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) : ℝ)) from aux1_10),
                                  (show (aux1_7 : ℝ) = (100 * (((↑q : ℝ) : ℝ)))
                                  from @Rules.Scale.linear aux1_7 (((↑q : ℝ) : ℝ)) false 100 0 aux1_11)]))]),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_8 : ℝ) = (aux1_0 + aux1_3) from
                                  (@Rules.Scale.lift true aux1_7 (((↑q : ℝ) : ℝ)) false 100 1 aux1_11 rfl).1 aux1_10)])))
                                  (abs_nonneg _))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Probe.lean -/
section

/- # Propagation of probe depth

We instantiate the propagation induction with the target depth given
by `potential`: this propagates by infimal convolution because of

* the Jensen inequality, in a multiplication at a retained packet,
* a Lipschitz estimate, in an application of the controller.

For the scrambled input we additionally use the power rule at
the prime-power exponent `k`, separately from the induction. -/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor Probes Set Propagate

variable {q : ℕ} (p : Params q) {E : Type} {V : View Plane E} {d : Depth q E}

/- Attain the convex potential on the region. -/
private def probing (hs : d.Supports V) : Propagator (depthWindow p) V (ZMod q) where
  Good i x U := d.Has (d.ι x) (U.indicator (potential p i))
  subset hx hsub := by
    refine hx.nonneg.mono fun P => indicator_apply_le' (fun hp => ?_)
      (fun _ => le_max_right ..)
    rw [indicator_of_mem (hsub hp)]
    exact le_max_left ..
  union hx hy := (hx.sup hy).mono indicator_union_le
  zero := by rw [map_zero]; exact d.zero _
  sub hx hy := by rw [map_sub]; exact hx.sub_same hy
  wall hx hi := (hs hx).mono (indicator_wall (fun _ => potential_le p hi))
  mul {A B _ _ _ _ _} ha hb hx hy hi hik hgeom := by
    rw [map_mul]
    -- Use the better of support and propagated depth on each side.
    refine (hx.sup (hs ha)).mul (hy.sup (hs hb)) fun X Y => ?_
    refine via_small p (fun hp => potential_le p hik hp.1)
      (le_max_of_le_right (A.support_nonneg X))
      (le_max_of_le_right (B.support_nonneg Y)) ?_
    intro hp hX hY
    obtain ⟨hXb, hYb⟩ := hgeom X Y hp (max_le_iff.mp hX).2 (max_le_iff.mp hY).2
    rw [indicator_of_mem hXb, indicator_of_mem hYb]
    exact (potential_succ p X Y hi).trans (add_le_add (le_max_left ..) (le_max_left ..))
  bit {K _ _ _ _} hz hw _ hx hi hik := by
    rw [map_mul]
    refine (hs hz).mul hx.nonneg fun X Y => ?_
    refine via_small p (potential_le p hik) (K.support_nonneg X) (le_max_right ..) ?_
    intro hp hX _
    rw [indicator_of_mem (hw.step hi hp hX)]
    exact (potential_shift p hw X Y hi).trans (add_le_add le_rfl (le_max_left ..))

private theorem seedBase_eq :
    p.seedBase = ((depthWindow p).band 1 0).indicator (potential p 1) := by
  funext P
  simp [Params.seedBase, indicator, Window.band, potential, depthWindow]

/- Both probe-depth estimates: convex propagation, and
the base estimate for scrambled input. -/
theorem probePropagation : ProbePropagation where
  seed {q p E V n} s {d} hs hY := by
    rw [seedBase_eq] at hY
    intro i h x dx hi hh j
    have hx := (probing p hs).propagate dx hi hY j
    change d.Has _ _ at hx
    refine hx.nonneg.mono fun P => ?_
    unfold Params.seedDep
    split
    · rename_i hgood
      have hb : P ∈ (depthWindow p).band i h := depthWindow_trims p hh hgood
      rw [indicator_of_mem hb]
      exact le_max_left ..
    · exact le_max_right ..

  base {q _ p E V n} s {d} hs X hX hY j := by
    -- Scramble with no loss on a Lipschitz target.
    have hb : d.Has (d.ι (s.b j)) (fun P => p.c * X (P 0)) := by
      rw [Setup.b, scramble_apply_eq_sum, map_sum]
      refine Depth.sum fun l _ => ?_
      have hp : V.center.HoldsOn p.S (permEntry (ZMod q) s.ctrl j l) :=
        s.hctrl.map (fun π => if l = π.symm j then 1 else 0)
      rw [map_mul]
      refine (hs hp).mul (hY l) fun U W => ?_
      simpa only [mul_one, div_one] using lipschitz_shift p hX p.S_horizontal U W zero_lt_one
    -- Power rule; the signal itself is fixed by the power.
    obtain ⟨a, hk⟩ := p.k_pow
    have hpow : (s.b j) ^ (q ^ a) = s.b j := by
      funext e
      exact ZMod.pow_card_pow _
    have hb' := hb.pow a
    rw [← map_pow, hpow] at hb'
    refine hb'.mono fun P => ?_
    rw [hk, Nat.cast_pow]
    change _ ≤ _ * (_ * X (((q : ℝ) ^ a)⁻¹ * P 0))
    rw [div_eq_inv_mul]
    exact le_of_eq (by ring)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Secant/Accounting.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Integration for the two-cost comparison

We change variables (vertical reflection and scaling) so that the
conditioning cost cancels against part of the saving on the
completion side, and integrate a homogeneous majorant for their
sum plus the gain. This implements the crucial D₀ cancellation in
the manuscript without needing a symbol for D₀.

Use the two-cost comparison to get a lower bound for E(c(1+σ)). An affine
line which goes through this bound and the upper bound for E(c) also gives
a lower bound further right, by convexity. -/

noncomputable section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

/- ## Majorant estimate

The majorant only needs two errors relative to mirror data, near the
vertical and the diagonal. The latter costs O(c²): this precision is
possible because the excess here is itself O(c). -/

private lemma continuous_major : Continuous (major p) := by
  unfold major wall
  fun_prop

private lemma major_smul (r : ℝ) (hr : 0 < r) (P : Plane) :
    major p (r • P) = r * major p P := by
  simp only [major, wall, PiLp.smul_apply, smul_eq_mul,
    mul_max_of_nonneg _ _ hr.le, mul_sub, mul_zero]
  rw [mul_left_comm (-p.W), mul_left_comm (2 * p.c)]

private def cone : Set Plane := {P | 0 < P 0} ∩ {P | P 0 < P 1}
private def mirrorTerm := cone.indicator (fun P => P 1 - P 0)
private def vert : Set Plane := {P | |P 0| ≤ 2 / p.W}
private def diag : Set Plane := {P | |P 0 - P 1| ≤ 2 * p.c}

set_option maxRecDepth 80000 in
private lemma strip_est {P : Plane} (hP : ‖P‖ = 1) :
    major p P ≤ mirrorTerm P + ((vert p).indicator (fun _ => 2) P +
      (diag p).indicator (fun _ => 2 * p.c) P) := by
  have hs := abs_le.mp ((P.norm_apply_le 0).trans_eq hP)
  have hr := abs_le.mp ((P.norm_apply_le 1).trans_eq hP)
  have hm : 0 ≤ mirrorTerm P :=
    Set.indicator_nonneg (s := cone) (fun _ h => sub_nonneg.mpr h.2.le) _
  have hm' (h : 0 < P 0) : P 1 - P 0 ≤ mirrorTerm P := by
    rcases le_or_gt (P 1) (P 0) with e | e
    · exact le_trans (sub_nonpos.mpr e) hm
    · rw [mirrorTerm, Set.indicator_of_mem (show P ∈ cone from ⟨h, e⟩)]
  have hc : 0 ≤ 2 * p.c := by have := p.c_pos; positivity
  have hv : 0 ≤ (vert p).indicator (fun _ => (2 : ℝ)) P :=
    Set.indicator_nonneg (fun _ _ => by norm_num) _
  have hd : 0 ≤ (diag p).indicator (fun _ => 2 * p.c) P :=
    Set.indicator_nonneg (fun _ _ => hc) _
  refine max_le ?_ (max_le ?_ (add_nonneg hm (add_nonneg hv hd)))
  · -- Exceeding mirror with the first term forces the vertical strip.
    rcases le_or_gt (P 1 - P 0 - wall p P) (mirrorTerm P) with h | h
    · exact h.trans (le_add_of_nonneg_right (add_nonneg hv hd))
    have hw := wall_nonneg p (P := P)
    have hx : P ∈ vert p := by
      have hn : P 0 ≤ 0 := le_of_not_gt fun he =>
        h.not_ge ((sub_le_self _ hw).trans (hm' he))
      rw [vert, Set.mem_ofPred, abs_of_nonpos hn, le_div_iff₀ p.W_pos]
      have : -p.W * P 0 ≤ wall p P := le_max_left _ _
      linarith only [this, h, hm, hr.2, hs.1]
    rw [Set.indicator_of_mem hx]
    linarith only [hm, hr.2, hs.1, hw, hd]
  · -- Likewise for the diagonal.
    rcases le_or_gt (2 * p.c * P 0 - max (P 0 - P 1) 0) (mirrorTerm P) with h | h
    · exact h.trans (le_add_of_nonneg_right (add_nonneg hv hd))
    have hn := le_max_right (P 0 - P 1) 0
    have hb := mul_le_of_le_one_right hc hs.2
    have hx : P ∈ diag p := by
      have hs0 : 0 < P 0 := pos_of_mul_pos_right (by linarith only [h, hm, hn]) hc
      rw [diag, Set.mem_ofPred]
      exact abs_le.mpr ⟨by linarith only [h, hb, hn, hm' hs0],
        by linarith only [h, hb, hm, le_max_left (P 0 - P 1) 0]⟩
    rw [Set.indicator_of_mem hx]
    linarith only [hm, hb, hn, hv]

set_option maxRecDepth 80000 in
private lemma major_est :
    (∫ P, major p P ∂angular) ≤ coneIntegral + (16 / p.W + 16 * p.c ^ 2) := by
  have mv : MeasurableSet (vert p) := measurableSet_le (by fun_prop) measurable_const
  have md : MeasurableSet (diag p) := measurableSet_le (by fun_prop) measurable_const
  have mc : MeasurableSet cone := (measurableSet_lt measurable_const (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))
  have im : Integrable mirrorTerm angular :=
    (Continuous.integrable_angular (by fun_prop)).indicator mc
  have iv := (integrable_const (μ := angular) (2 : ℝ)).indicator mv
  have idg := (integrable_const (μ := angular) (2 * p.c)).indicator md
  refine (integral_mono_ae (Continuous.integrable_angular (continuous_major p))
    (im.add (iv.add idg)) (ae_norm_angular.mono fun _ h => strip_est p h)).trans ?_
  rw [integral_add' im (iv.add idg), integral_add' iv idg, mirrorTerm,
    integral_indicator mc, integral_indicator mv, integral_indicator md,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · have hw := p.W_pos
    have : angular.real (vert p) ≤ 4 * (2 / p.W) := by
      simpa [vert] using angular_real_strip_le (v := axis) (by simp)
        (a := 2 / p.W) (by positivity)
    rw [div_eq_mul_inv] at this ⊢
    linarith only [this]
  · have hc : 0 ≤ 2 * p.c := by have := p.c_pos; positivity
    have : angular.real (diag p) ≤ 4 * (2 * p.c) := by
      let v : Plane := !₂[1, -1]
      have hv : 1 ≤ ‖v‖ := by simpa [v] using v.norm_apply_le 0
      simpa [diag, plane_inner, v, sub_eq_add_neg] using angular_real_strip_le hv hc
    linarith only [mul_le_mul_of_nonneg_right this hc]

/- ## Cancellation and gain -/

lemma measurable_yWall : Measurable (yWall p) := by
  unfold yWall
  fun_prop

set_option maxRecDepth 10000 in
private lemma measurable_reclaim : Measurable (reclaim p) := by
  apply Continuous.measurable
  have hc : Continuous (baseline p) :=
    continuous_const.mul ((continuous_taper p 0).comp
      (by fun_prop : Continuous fun P : Plane => P 0 / (p.k : ℝ)))
  unfold reclaim
  exact (hc.sub (by fun_prop)).max continuous_const

private lemma continuous_rho : Continuous (rho p) := by
  unfold rho
  fun_prop

private lemma measurable_target : MeasurableSet (target p) :=
  ((continuous_rho p).measurable measurableSet_Icc).inter measurableSet_aperture

set_option maxRecDepth 80000 in
lemma measurable_depth : Measurable (depth p) := by
  have hw : Measurable (wall p) := by unfold wall; fun_prop
  have hg : Measurable (gain p) := by
    unfold gain
    exact Measurable.indicator (by fun_prop) (measurable_target p)
  exact (hw.add (measurable_reclaim p)).add hg

open Reflection.Mirror in
private lemma cancellation :
    (∫ P in shell p, reclaim p P ∂radial) = ∫ P, bill p P ∂radial := by
  have h := kpos p
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun P hn =>
    by_contradiction fun ne => hn (reclaim_support p ne)),
    ← integral_rescale_radial (bill p) h, ← integral_comp_radial
      (fun x => p.k * bill p ((p.k : ℝ)⁻¹ • x)) reflY]
  refine integral_congr_ae (.of_forall fun P => ?_)
  simp only [bill, seed, yWall, PiLp.smul_apply, reflY_zero, reflY_one, smul_eq_mul,
    mul_max_of_nonneg _ _ h.le, mul_sub, mul_add, mul_zero, mul_inv_cancel_left₀ h.ne']
  rw [mul_left_comm (p.k : ℝ) (-p.T), mul_inv_cancel_left₀ h.ne',
    reclaim, baseline, div_eq_inv_mul, mul_comm p.c (p.k : ℝ), mul_assoc,
    neg_mul, sub_neg_eq_add, add_comm (-(p.T * _))]
  simp only [sub_eq_add_neg]

private def slope : ℝ :=
  beta p * (Real.log (q - 2 * p.eta) - Real.log (1 + 2 * p.eta))

set_option maxRecDepth 10000 in
private lemma rho_zero {P : Plane} (h : rho p P ≤ 0) : P = 0 :=
  by_contradiction fun ne => (rho_pos p ne).not_ge h

private lemma gain_integral :
    IntegrableOn (gain p) (shell p) radial ∧
    (∫ P in shell p, gain p P ∂radial) = p.c * p.sigma * (apertureMass * slope p) := by
  have ma := measurableSet_aperture
  let f := aperture.indicator (fun P => p.c * p.sigma * beta p * P 0)
  have gain_eq : gain p = (rho p ⁻¹' band p).indicator f :=
    (Set.indicator_indicator ..).symm
  have mf : Measurable f := .indicator (by fun_prop) ma
  have ii : Integrable f angular :=
    (Continuous.integrable_angular (by fun_prop)).indicator ma
  have hh (r : ℝ) (hr : 0 < r) (P : Plane) : f (r • P) = r * f P := by
    classical
    have hap : r • P ∈ aperture ↔ P ∈ aperture := by
      simp only [aperture, Set.mem_ofPred, PiLp.smul_apply, smul_eq_mul]
      rw [mul_pos_iff_of_pos_left hr, mul_left_comm 2, mul_left_comm 3,
        mul_le_mul_iff_right₀ hr, mul_le_mul_iff_right₀ hr]
    simp [f, Set.indicator_apply, hap, mul_ite, mul_left_comm r]
  have hz (P : Plane) (h : rho p P ≤ 0) : f P = 0 := by
    rw [rho_zero p h]
    exact Set.indicator_of_notMem (show (0 : Plane) ∉ aperture from fun h => (lt_irrefl 0) h.1) _
  have ms : MeasurableSet (rho p ⁻¹' band p) := (continuous_rho p).measurable measurableSet_Icc
  obtain ⟨hi, he⟩ := shell_integral_of_integrable (by linarith [p.eta_pos]) (endpoints p)
    (continuous_rho p).measurable mf ii (fun r hr => rho_smul p r hr.le) hh hz
  rw [gain_eq]
  constructor
  · exact ((integrable_indicator_iff ms).mpr hi).integrableOn
  · rw [setIntegral_indicator ms, shell, Set.inter_eq_right.mpr
      (Set.preimage_mono (band_subset p)), band, he]
    unfold f slope apertureMass
    rw [integral_indicator ma, integral_const_mul]
    ring

/- ## Combining -/

/- Bound for conditioning cost increment, per lane. -/
def charge : ℝ := ∫ P, bill p P ∂radial

def finish : ℝ := ∫ P in shell p, deficit p P ∂radial

private lemma account :
    finish p ≤ Real.log q * (coneIntegral + (16 / p.W + 16 * p.c ^ 2)) -
      (charge p + p.c * p.sigma * (apertureMass * slope p)) := by
  have hz (P : Plane) (h : rho p P ≤ 0) : major p P = 0 := by
    rw [rho_zero p h]
    simp [major, wall]
  obtain ⟨im, hm⟩ := shell_integral zero_lt_one (qone p)
    (continuous_rho p) (continuous_major p) (fun r hr => rho_smul p r hr.le) (major_smul p) hz
  change Integrable (major p) (radial.restrict (shell p)) at im
  obtain ⟨ig, hg⟩ := gain_integral p
  have ir : Integrable (reclaim p) (radial.restrict (shell p)) :=
    im.mono_nonneg (measurable_reclaim p).aestronglyMeasurable
      (.of_forall fun _ => reclaim_nonneg p)
      (.of_forall fun _ => (le_add_of_nonneg_right (gain_nonneg p)).trans (reclaim_gain_le p))
  refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    (im.sub (ir.add ig)) (.of_forall (deficit_le p))).trans ?_
  rw [integral_sub' im (ir.add ig), integral_add' ir ig, cancellation p, hg, shell, hm,
    Real.log_one, sub_zero]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (major_est p) (Real.log_nonneg (qone p))) le_rfl

/- ## Price secant -/

private lemma slope_est (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B) :
    Real.log q - slope p ≤ p.B⁻¹ / 4 := by
  -- Trimming losses for the log integral.
  have e := endpoints p
  have he := p.eta_pos
  have hp : 0 < (q : ℝ) - 2 * p.eta := by linarith
  have h₁ : Real.log q - Real.log (q - 2 * p.eta) ≤ 2 * p.eta := by
    have hq : 0 < (q : ℝ) := by linarith
    rw [← Real.log_div hq.ne' hp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith
  have h₂ : Real.log (1 + 2 * p.eta) ≤ 2 * p.eta := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * p.eta by positivity)
  calc
    _ = 3 * q * p.eta * Real.log q + beta p *
        (Real.log q - Real.log (q - 2 * p.eta) + Real.log (1 + 2 * p.eta)) := by
      unfold slope beta; ring
    _ ≤ 3 * q * p.eta * Real.log q + 1 * (4 * p.eta) := add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (by linarith) (beta_nonneg p)).trans
        (mul_le_mul_of_nonneg_right (beta_le p) (by positivity)))
    _ ≤ _ := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (1000 * (↑q : ℝ) ^ 2 : ℝ);
                    let aux1_1 : ℝ := @Rules.L false aux1_0;
                    let aux1_2 := (@Rules.npowLit false (((↑q : ℝ) : ℝ)) 2 rfl).2;
                    let aux1_3 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                        (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                    let aux1_4 := @Asym.natLe 2 q p.q_ge;
                    let aux1_5 := @chainSW ((0 : ℝ)) 2 (((↑q : ℝ) : ℝ)) aux1_3 aux1_4;
                    let aux1_6 := @Rules.Scale.left 1000 (((↑q : ℝ) ^ 2 : ℝ)) false 1000 1 (@Rules.Scale.nat 1000);
                    let aux1_7 := @Rules.log_two_false.1;
                    let aux1_8 : ℝ := @Rules.L false (((↑q : ℝ) : ℝ));
                    let aux1_9 : ℝ := @Rules.L false (((↑q : ℝ) ^ 2 : ℝ));
                    let aux1_10 : ℝ := @Rules.L false p.B⁻¹;
                    let aux1_11 := @Rules.inv_rules false p.B;
                    let aux1_12 : ℝ := @Rules.L false ((p.B ^ 2)⁻¹);
                    let aux1_13 : ℝ := @Rules.L false (p.B ^ 2);
                    let aux1_14 := @Rules.inv_rules false (p.B ^ 2);
                    let aux1_15 := (@Rules.npowLit false p.B 2 rfl).2;
                    let aux1_16 : ℝ := @Rules.Scale.K false 10000 1;
                    let aux1_17 : ℝ := @Rules.L false (10 ^ 4);
                    let aux1_18 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                    let aux1_19 := @Rules.Scale.liftUnit false (10 ^ 4) false 10000 1 aux1_18;
                    let aux1_20 : ℝ := @Rules.Scale.K false 2 1;
                    let aux1_21 : ℝ := @Rules.Scale.K false 625 1;
                    let aux1_22 := @Rules.Scale.Kproduct false 10000 4 2 625 rfl rfl;
                    let aux1_23 : ℝ := @Rules.Scale.K false 125 1;
                    let aux1_24 : ℝ := @Rules.Scale.K false 1000 1;
                    let aux1_25 : ℝ := @Rules.Scale.K false 4 1;
                    let aux1_26 : ℝ := @Rules.Scale.K false 1 4;
                    let aux1_27 := @Rules.Scale.K2 false;
                    let aux1_28 : ℝ := @Rules.Scale.K false 5 1;
                    let aux1_29 := @Rules.Scale.Kpower false 625 4 5 rfl;
                    let aux1_30 := (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1;
                    let aux1_31 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                        (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((10 ^ 4) : ℝ) = (10000 * 1)
                        from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_18)];
                    let aux1_32 := @liftLe false (10 ^ 4) p.B p.B_ge aux1_31;
                    let aux1_33 : ℝ := (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (p.B ^ 2)⁻¹ : ℝ);
                    let aux1_34 : ℝ := @Rules.L false aux1_33;
                    let aux1_35 : ℝ := @Rules.L false aux1_8;
                    let aux1_36 := @Rules.mul_rules false aux1_8 ((p.B ^ 2)⁻¹);
                    let aux1_37 := @chainSW ((0 : ℝ)) (@Rules.L false 2) aux1_8
                        (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [
                        (show (((0 : ℝ)) : ℝ) ≤ 1 from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule),
                        (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_7)])
                        (@liftLe false 2 (((↑q : ℝ) : ℝ)) aux1_4 aux1_3);
                    let aux1_38 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_31 p.B_ge;
                    let aux1_39 := aux1_14.2.1 (aux1_15.1 aux1_38);
                    let aux1_40 := aux1_36.1 aux1_37 aux1_39;
                    let aux1_41 : ℝ := @Rules.L false (p.B⁻¹ * 4⁻¹);
                    let aux1_42 := @Rules.Scale.right p.B⁻¹ 4⁻¹ false 1 4 (@Rules.Scale.inv 4 false 4 1 (@Rules.Scale.nat 4));
                    let aux1_43 := aux1_11.2.1 aux1_38;
                    let aux1_44 : ℝ := (3 * (↑q : ℝ) * (p.B ^ 2)⁻¹ * Real.log (↑q : ℝ) + 1 * (4 * (p.B ^ 2)⁻¹) : ℝ);
                    let aux1_45 : ℝ := @Rules.L false aux1_44;
                    let aux1_46 := @Asym.realNLe aux1_44 (p.B⁻¹ / 4) premise1;
                    let aux1_47 := @Rules.Scale.linear (p.B⁻¹ * 4⁻¹) p.B⁻¹ false 1 3 aux1_42;
                    let aux1_48 := show (((0 : ℝ)) : ℝ) < (p.B⁻¹ * 4⁻¹) from by linarith only [
                        (show (((0 : ℝ)) : ℝ) < p.B⁻¹ from aux1_43), (show ((4 * (p.B⁻¹ * 4⁻¹)) : ℝ) = p.B⁻¹ from aux1_47)];
                    let aux1_49 : ℝ := (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (p.B ^ 2)⁻¹ * (↑q : ℝ) : ℝ);
                    let aux1_50 : ℝ := @Rules.L false aux1_49;
                    let aux1_51 := @Rules.mul_rules false aux1_33 (((↑q : ℝ) : ℝ));
                    let aux1_52 : ℝ := (3 * (↑q : ℝ) * (p.B ^ 2)⁻¹ * Real.log (↑q : ℝ) : ℝ);
                    let aux1_53 : ℝ := 1 * (4 * (p.B ^ 2)⁻¹);
                    let aux1_54 : ℝ := (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * (3 * (↑q : ℝ) * ((p.B ^ 2)⁻¹ * 1)) : ℝ);
                    let aux1_55 : ℝ := (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * ((p.B ^ 2)⁻¹ * 1) : ℝ);
                    let aux1_56 : ℝ := (3 * (↑q : ℝ) * 1 : ℝ);
                    let aux1_57 : ℝ := (Transcendence.Arith.Scl.Rules.L false (↑q : ℝ) * 1 : ℝ);
                    let aux1_58 := @Monomial.Proof.single aux1_8;
                    let aux1_59 := @Monomial.Proof.single ((p.B ^ 2)⁻¹);
                    let aux1_60 := @Monomial.Proof.left ((p.B ^ 2)⁻¹ * 1);
                    let aux1_61 := @Monomial.Proof.single ((3 * (↑q : ℝ) : ℝ));
                    let aux1_62 : ℝ := (3 * (↑q : ℝ) * ((p.B ^ 2)⁻¹ * 1) : ℝ);
                    show False from by linarith only [(show (aux1_1 : ℝ) ≤ (@Rules.L false p.B)
                        from @liftLe false aux1_0 p.B hB (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [
                        (show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) ^ 2 : ℝ)) from aux1_2.1 aux1_5),
                        (show (aux1_0 : ℝ) = (1000 * (((↑q : ℝ) ^ 2 : ℝ))) from @Rules.Scale.linear aux1_0
                        (((↑q : ℝ) ^ 2 : ℝ)) false 1000 0 aux1_6)])), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                        (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_7),
                        (show (aux1_9 : ℝ) = (2 * aux1_8) from aux1_2.2.1),
                        (show (aux1_10 : ℝ) = (-(@Rules.L false p.B)) from aux1_11.1),
                        (show (aux1_12 : ℝ) = (-aux1_13) from aux1_14.1), (show (aux1_13 : ℝ) = (2 *
                        (@Rules.L false p.B)) from aux1_15.2.1), (show (aux1_17 : ℝ) = aux1_16 from aux1_19),
                        (show (aux1_16 : ℝ) = ((4 * aux1_20) + aux1_21) from aux1_22),
                        (show (aux1_24 : ℝ) = ((3 * aux1_20) + aux1_23) from @Rules.Scale.Kproduct false 1000 3 2 125 rfl rfl),
                        (show (aux1_26 : ℝ) = (-aux1_25) from @Rules.Scale.Kinv false 4),
                        (show (aux1_25 : ℝ) = (2 * aux1_20) from @Rules.Scale.Kpower false 4 2 2 rfl),
                        (show (aux1_20 : ℝ) = (@Rules.L false 2) from aux1_27), (show (aux1_21 : ℝ) = (4 * aux1_28) from aux1_29),
                        (show (aux1_23 : ℝ) = (3 * aux1_28) from @Rules.Scale.Kpower false 125 3 5 rfl),
                        (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_28) from aux1_30),
                        (show (aux1_17 : ℝ) ≤ (@Rules.L false p.B) from aux1_32),
                        (show (aux1_34 : ℝ) = (aux1_35 + aux1_12) from aux1_36.2.2.2.2.2.2.2.2.2.2.1 aux1_40),
                        (show (aux1_1 : ℝ) = (aux1_9 + aux1_24) from (@Rules.Scale.lift false aux1_0
                        (((↑q : ℝ) ^ 2 : ℝ)) false 1000 1 aux1_6 rfl).1 (aux1_2.1 aux1_5)),
                        (show (aux1_41 : ℝ) = (aux1_10 + aux1_26) from (@Rules.Scale.lift false
                        (p.B⁻¹ * 4⁻¹) p.B⁻¹ false 1 4 aux1_42 rfl).1 aux1_43),
                        (show (aux1_41 : ℝ) < aux1_45 from @liftLt false (p.B⁻¹ * 4⁻¹) aux1_44 aux1_46 aux1_48),
                        (show (aux1_50 : ℝ) = (aux1_34 + aux1_8) from aux1_51.2.2.2.2.2.2.2.2.2.2.1 (aux1_51.1 aux1_40 aux1_5)),
                        (show (aux1_45 : ℝ) ≤ (aux1_50 + (2 * (@Rules.L false 2)))
                        from @Rules.compareLe false false false 0 2 aux1_44 aux1_49 (@chainWS ((0 : ℝ)) (p.B⁻¹ * 4⁻¹) aux1_44
                        (@RealTerm.weaken ((0 : ℝ)) (p.B⁻¹ * 4⁻¹) aux1_48) aux1_46)
                        (show (aux1_44 : ℝ) ≤ (4 * aux1_49) from by linarith only [
                        (show ((p.B⁻¹ * 4⁻¹) : ℝ) < aux1_44 from aux1_46), (show ((4 * (p.B⁻¹ * 4⁻¹)) : ℝ) = p.B⁻¹ from aux1_47),
                        (show (aux1_44 : ℝ) = (aux1_52 + aux1_53) from @Rules.add_rule aux1_52 aux1_53),
                        (show (aux1_53 : ℝ) = (4 * (p.B ^ 2)⁻¹) from @Rules.Scale.linear aux1_53 (4 * (p.B ^ 2)⁻¹) false 1 0
                        (@Rules.Scale.left 1 (4 * (p.B ^ 2)⁻¹) false 1 1 @Rules.Scale.one)),
                        (show ((4 * (p.B ^ 2)⁻¹) : ℝ) = (4 * ((p.B ^ 2)⁻¹))
                        from @Rules.Scale.linear (4 * (p.B ^ 2)⁻¹) ((p.B ^ 2)⁻¹) false 4 0
                        (@Rules.Scale.left 4 ((p.B ^ 2)⁻¹) false 4 1 (@Rules.Scale.nat 4))),
                        (show (aux1_52 : ℝ) = (3 * aux1_49) from @Monomial.Proof.dist aux1_33 ((3 * (↑q : ℝ) : ℝ)) (3 *
                        (((↑q : ℝ) : ℝ))) aux1_52 (3 * aux1_49) (@Monomial.Proof.join ((Transcendence.Arith.Scl.Rules.L false
                        (↑q : ℝ) * (p.B ^ 2)⁻¹ * (3 * (↑q : ℝ)) : ℝ)) aux1_52 aux1_54
                        (@Monomial.Proof.merge aux1_33 ((3 * (↑q : ℝ) : ℝ)) aux1_55 aux1_56 aux1_54
                        (@Monomial.Proof.merge aux1_8 ((p.B ^ 2)⁻¹) aux1_57 ((p.B ^ 2)⁻¹ * 1) aux1_55 aux1_58 aux1_59
                        (@Monomial.Proof.takeL aux1_8 1 ((p.B ^ 2)⁻¹ * 1) ((p.B ^ 2)⁻¹ * 1) aux1_60)) aux1_61
                        (@Monomial.Proof.takeL aux1_8 ((p.B ^ 2)⁻¹ * 1) aux1_56 aux1_62
                        (@Monomial.Proof.takeR ((3 * (↑q : ℝ) : ℝ)) ((p.B ^ 2)⁻¹ * 1) 1 ((p.B ^ 2)⁻¹ * 1)
                        (@Monomial.Proof.right ((p.B ^ 2)⁻¹ * 1))))) (@Monomial.Proof.merge ((3 * (↑q : ℝ) *
                        (p.B ^ 2)⁻¹ : ℝ)) aux1_8 aux1_62 aux1_57 aux1_54 (@Monomial.Proof.merge ((3 * (↑q : ℝ) : ℝ))
                        ((p.B ^ 2)⁻¹) aux1_56 ((p.B ^ 2)⁻¹ * 1) aux1_62 aux1_61 aux1_59
                        (@Monomial.Proof.takeL ((3 * (↑q : ℝ) : ℝ)) 1 ((p.B ^ 2)⁻¹ * 1) ((p.B ^ 2)⁻¹ * 1) aux1_60)) aux1_58
                        (@Monomial.Proof.takeR aux1_8 aux1_62 1 aux1_62 (@Monomial.Proof.right aux1_62))))
                        (@Monomial.Proof.scale aux1_33 3 (((↑q : ℝ) : ℝ)) aux1_49 (@Monomial.Proof.rfl' aux1_49))
                        (@Rules.Scale.linear ((3 * (↑q : ℝ) : ℝ)) (((↑q : ℝ) : ℝ)) false 3 0
                        (@Rules.Scale.left 3 (((↑q : ℝ) : ℝ)) false 3 1 (@Rules.Scale.nat 3)))),
                        (show (((0 : ℝ)) : ℝ) < ((p.B ^ 2)⁻¹) from aux1_39),
                        (show ((128 * ((p.B ^ 2)⁻¹)) : ℝ) < p.B⁻¹ from @RealTerm.notLe p.B⁻¹ (128 * ((p.B ^ 2)⁻¹)) (@revLe
                        (@RealTerm.le p.B⁻¹ (128 * ((p.B ^ 2)⁻¹))) aux1_10 (aux1_12 + (7 * (@Rules.L false 2)))
                        (@Rules.compareLe false false false 0 7 p.B⁻¹ ((p.B ^ 2)⁻¹) aux1_43)
                        (show ((aux1_12 + (7 * (@Rules.L false 2))) : ℝ) < aux1_10 from by linarith only [
                        (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_28) from aux1_30),
                        (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 *
                        (@Rules.L false 2)) from aux1_7), (show (aux1_10 : ℝ) = (-(@Rules.L false p.B)) from aux1_11.1),
                        (show (aux1_12 : ℝ) = (-aux1_13) from aux1_14.1), (show (aux1_13 : ℝ) = (2 *
                        (@Rules.L false p.B)) from aux1_15.2.1), (show (aux1_17 : ℝ) = aux1_16 from aux1_19),
                        (show (aux1_16 : ℝ) = ((4 * aux1_20) + aux1_21) from aux1_22),
                        (show (aux1_20 : ℝ) = (@Rules.L false 2) from aux1_27), (show (aux1_21 : ℝ) = (4 * aux1_28) from aux1_29),
                        (show (aux1_17 : ℝ) ≤ (@Rules.L false p.B) from aux1_32)])))])),
                        (show ((4 * aux1_35) : ℝ) < (aux1_8 + (8 * 1)) from (@Rules.weak_growth false aux1_8).1
                        (@RealTerm.weaken ((0 : ℝ)) aux1_8 aux1_37))]))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private lemma strip_cost :
    Real.log q * (16 / p.W + 16 * p.c ^ 2) + (p.B ^ 110)⁻¹ ≤
      p.c * p.sigma * (p.B⁻¹ / 4) := by
  have hB : 132 ≤ p.B := le_trans (by norm_num) p.B_ge
  have hb : 1 ≤ p.B := (by norm_num : (1 : ℝ) ≤ 132).trans hB
  have hq : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from lt_of_lt_of_le (by decide) p.q_ge)
  have hl : Real.log q ≤ p.B := (Real.log_le_self hq.le).trans p.q_le
  have hdec (i j : ℕ) (h : i ≤ j) : (p.B ^ j)⁻¹ ≤ (p.B ^ i)⁻¹ :=
    (inv_le_inv₀ (pow_pos p.B_pos j) (pow_pos p.B_pos i)).mpr (pow_le_pow_right₀ hb h)
  have hc : p.c ^ 2 = (p.B ^ 120)⁻¹ := by
    rw [Params.c, inv_pow, ← pow_mul]
  have hinner : 16 / p.W + 16 * p.c ^ 2 ≤ 32 * (p.B ^ 120)⁻¹ := by
    rw [div_eq_mul_inv, hc]
    have hw : p.W⁻¹ ≤ (p.B ^ 120)⁻¹ := hdec 120 5000 (by decide)
    linarith only [hw]
  have hpos : 0 ≤ 16 / p.W + 16 * p.c ^ 2 := by
    exact add_nonneg (div_nonneg (by norm_num) p.W_pos.le) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hprod : p.B * (32 * (p.B ^ 120)⁻¹) = 32 * (p.B ^ 119)⁻¹ := by
    rw [pow_succ p.B 119, mul_inv, mul_left_comm, mul_left_comm p.B, mul_inv_cancel₀ p.B_pos.ne', mul_one]
  have hrhs : p.c * p.sigma * (p.B⁻¹ / 4) = (p.B ^ 106)⁻¹ / 4 := by
    rw [Params.c, Params.sigma, ← mul_div_assoc, ← mul_inv, ← mul_inv, ← pow_add, ← pow_succ]
  rw [hrhs]
  have ha := mul_le_mul hl hinner hpos p.B_pos.le
  rw [hprod] at ha
  have h4 : 132 ≤ p.B ^ 4 :=
    hB.trans (by simpa using pow_le_pow_right₀ hb (show 1 ≤ 4 by decide))
  have hs : 132 * (p.B ^ 110)⁻¹ ≤ (p.B ^ 106)⁻¹ := by
    apply (mul_le_mul_of_nonneg_right h4 (inv_nonneg.mpr (pow_nonneg p.B_pos.le 110))).trans
    rw [show 110 = 106 + 4 by decide, pow_add, mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ p.B_pos.ne'), mul_one]
  linarith only [ha, hs, hdec 110 119 (by decide)]

private def linearGain := apertureMass * Real.log q - p.B⁻¹ / 2

private lemma offset (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B) :
    charge p + (p.c * (1 + p.sigma) - p.c) * linearGain p + finish p ≤
      Real.log q * coneIntegral - (p.B ^ 110)⁻¹ := by
  have h : apertureMass * (Real.log q - slope p) ≤ p.B⁻¹ / 4 :=
    (mul_le_mul_of_nonneg_left (slope_est p hB) apertureMass_pos.le).trans
      (mul_le_of_le_one_left (by have := p.B_pos; positivity) apertureMass_le_one)
  unfold linearGain
  linear_combination account p + strip_cost p +
    mul_le_mul_of_nonneg_left h (mul_pos p.c_pos p.sigma_pos).le

set_option maxRecDepth 10000 in
private lemma output {τ : ℝ} (ht : τ ≤ 1) :
    τ * apertureMass * Real.log q - p.B⁻¹ ≤ (τ - p.c) * linearGain p := by
  have h : p.c * apertureMass * Real.log q ≤ p.B⁻¹ / 2 := by
    exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (100 * (↑q : ℝ) : ℝ);
        let aux1_1 : ℝ := @Rules.L false aux1_0;
        let aux1_2 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
        let aux1_3 := @Asym.natLe 2 q p.q_ge;
        let aux1_4 := @chainSW ((0 : ℝ)) 2 (((↑q : ℝ) : ℝ)) aux1_2 aux1_3;
        let aux1_5 := @Rules.Scale.left 100 (((↑q : ℝ) : ℝ)) false 100 1 (@Rules.Scale.nat 100);
        let aux1_6 := @Rules.log_two_false.1;
        let aux1_7 : ℝ := @Rules.L false p.B⁻¹;
        let aux1_8 := @Rules.inv_rules false p.B;
        let aux1_9 : ℝ := @Rules.L false ((p.B ^ 60)⁻¹);
        let aux1_10 : ℝ := @Rules.L false (p.B ^ 60);
        let aux1_11 := @Rules.inv_rules false (p.B ^ 60);
        let aux1_12 := (@Rules.npowLit false p.B 60 rfl).2;
        let aux1_13 : ℝ := @Rules.Scale.K false 10000 1;
        let aux1_14 : ℝ := @Rules.L false (10 ^ 4);
        let aux1_15 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
        let aux1_16 : ℝ := @Rules.Scale.K false 2 1;
        let aux1_17 : ℝ := @Rules.Scale.K false 625 1;
        let aux1_18 : ℝ := @Rules.Scale.K false 25 1;
        let aux1_19 : ℝ := @Rules.Scale.K false 100 1;
        let aux1_20 : ℝ := @Rules.Scale.K false 1 2;
        let aux1_21 : ℝ := @Rules.Scale.K false 5 1;
        let aux1_22 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_15)];
        let aux1_23 : ℝ := @Rules.L false apertureMass;
        let aux1_24 : ℝ := @Rules.L false (((↑q : ℝ) : ℝ));
        let aux1_25 : ℝ := @Rules.L false aux1_24;
        let aux1_26 : ℝ := @Rules.L false (p.B⁻¹ * 2⁻¹);
        let aux1_27 := @Rules.Scale.right p.B⁻¹ 2⁻¹ false 1 2 (@Rules.Scale.inv 2 false 2 1 (@Rules.Scale.nat 2));
        let aux1_28 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_22 p.B_ge;
        let aux1_29 : ℝ := ((p.B ^ 60)⁻¹ * apertureMass * Real.log (↑q : ℝ) : ℝ);
        let aux1_30 : ℝ := @Rules.L false aux1_29;
        let aux1_31 := @Asym.realNLe aux1_29 (p.B⁻¹ / 2) premise1;
        let aux1_32 := show (((0 : ℝ)) : ℝ) < (p.B⁻¹ * 2⁻¹) from by linarith only [
            (show (((0 : ℝ)) : ℝ) < p.B⁻¹ from aux1_8.2.1 aux1_28), (show ((2 * (p.B⁻¹ * 2⁻¹)) : ℝ) = p.B⁻¹
            from @Rules.Scale.linear (p.B⁻¹ * 2⁻¹) p.B⁻¹ false 1 1 aux1_27)];
        let aux1_33 : ℝ := (p.B ^ 60)⁻¹ * apertureMass;
        let aux1_34 : ℝ := @Rules.L false aux1_33;
        let aux1_35 := @Rules.mul_rules false ((p.B ^ 60)⁻¹) apertureMass;
        show False from by linarith only [(show (aux1_1 : ℝ) ≤ (@Rules.L false p.B) from @liftLe false aux1_0 p.B p.q_bound
            (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) : ℝ)) from aux1_4),
            (show (aux1_0 : ℝ) = (100 * (((↑q : ℝ) : ℝ))) from @Rules.Scale.linear aux1_0 (((↑q : ℝ) : ℝ)) false 100 0 aux1_5)])),
            (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L false 1) : ℝ) = ((0 : ℝ))
            from @Rules.log_one_rule false), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_6),
            (show (aux1_7 : ℝ) = (-(@Rules.L false p.B)) from aux1_8.1), (show (aux1_9 : ℝ) = (-aux1_10) from aux1_11.1),
            (show (aux1_10 : ℝ) = (60 * (@Rules.L false p.B)) from aux1_12.2.1),
            (show (aux1_14 : ℝ) = aux1_13 from @Rules.Scale.liftUnit false (10 ^ 4) false 10000 1 aux1_15),
            (show (aux1_13 : ℝ) = ((4 * aux1_16) + aux1_17) from @Rules.Scale.Kproduct false 10000 4 2 625 rfl rfl),
            (show (aux1_19 : ℝ) = ((2 * aux1_16) + aux1_18) from @Rules.Scale.Kproduct false 100 2 2 25 rfl rfl),
            (show (aux1_20 : ℝ) = (-aux1_16) from @Rules.Scale.Kinv false 2),
            (show (aux1_16 : ℝ) = (@Rules.L false 2) from @Rules.Scale.K2 false),
            (show (aux1_17 : ℝ) = (4 * aux1_21) from @Rules.Scale.Kpower false 625 4 5 rfl),
            (show (aux1_18 : ℝ) = (2 * aux1_21) from @Rules.Scale.Kpower false 25 2 5 rfl),
            (show ((594 * (@Rules.L false 2)) : ℝ) ≤ (256 * aux1_21) from (@Rules.Scale.enclose false 5 256 594 595 rfl rfl).1),
            (show (aux1_14 : ℝ) ≤ (@Rules.L false p.B) from @liftLe false (10 ^ 4) p.B p.B_ge aux1_22),
            (show (aux1_23 : ℝ) ≤ (@Rules.L false 1) from @liftLe false apertureMass 1 apertureMass_le_one apertureMass_pos),
            (show ((65536 * aux1_25) : ℝ) < (aux1_24 + (1048576 * 1)) from ((@Rules.log_rules false aux1_24).2).1
            (@RealTerm.weaken ((0 : ℝ)) aux1_24 (@chainSW ((0 : ℝ)) (@Rules.L false 2) aux1_24
            (show (((0 : ℝ)) : ℝ) < (@Rules.L false 2) from by linarith only [(show (((0 : ℝ)) : ℝ) ≤ 1
            from @RealTerm.weaken ((0 : ℝ)) 1 @Rules.one_rule), (show ((69 * 1) : ℝ) < (100 * (@Rules.L false 2)) from aux1_6)])
            (@liftLe false 2 (((↑q : ℝ) : ℝ)) aux1_3 aux1_2)))), (show (aux1_1 : ℝ) = (aux1_24 + aux1_19) from
            (@Rules.Scale.lift false aux1_0 (((↑q : ℝ) : ℝ)) false 100 1 aux1_5 rfl).1 aux1_4),
            (show (aux1_26 : ℝ) = (aux1_7 + aux1_20) from (@Rules.Scale.lift false (p.B⁻¹ * 2⁻¹) p.B⁻¹ false 1 2 aux1_27 rfl).1
            (aux1_8.2.1 aux1_28)), (show (aux1_26 : ℝ) < aux1_30 from @liftLt false (p.B⁻¹ * 2⁻¹) aux1_29 aux1_31 aux1_32),
            (show (aux1_30 : ℝ) = (aux1_34 + aux1_25) from (((((((((((@Rules.mul_rules false aux1_33 ((Real.log
            (↑q : ℝ) : ℝ))).2).2).2).2).2).2).2).2).2).2).1 (@chainWS ((0 : ℝ)) (p.B⁻¹ * 2⁻¹) aux1_29
            (@RealTerm.weaken ((0 : ℝ)) (p.B⁻¹ * 2⁻¹) aux1_32) aux1_31)), (show (aux1_34 : ℝ) = (aux1_9 + aux1_23)
            from aux1_35.2.2.2.2.2.2.2.2.2.2.1 (aux1_35.1 (aux1_11.2.1 (aux1_12.1 aux1_28)) apertureMass_pos))]))
  unfold linearGain
  have := p.B_pos
  linear_combination h +
    mul_le_mul_of_nonneg_right (le_trans (sub_le_self τ p.c_pos.le) ht)
      (show 0 ≤ p.B⁻¹ / 2 by positivity)

private lemma extrapolate {E : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Ioi 0) E)
    {a b t k m : ℝ} (ha : 0 < a) (hab : a < b) (hbt : b < t)
    (hu : E a ≤ k) (hl : k + (b - a) * m ≤ E b) :
    k + (t - a) * m ≤ E t := by
  have h : m ≤ (E b - E a) / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  have h' := (le_div_iff₀ (sub_pos.mpr hbt)).mp (h.trans
    (hc.slope_mono_adjacent ha ((ha.trans hab).trans hbt) hab hbt))
  linarith

set_option maxRecDepth 10000 in
lemma price_secant (hB : 1000 * (q : ℝ) ^ 2 ≤ p.B)
    {τ : ℝ} (ht : p.B⁻¹ ≤ τ) (ht' : τ ≤ 1)
    {E : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Ioi 0) E)
    {n : ℕ} {read : ℝ}
    (hu : E p.c ≤ n * charge p)
    (hl : n * (Real.log q * coneIntegral - (p.B ^ 110)⁻¹) ≤
      E (p.c * (1 + p.sigma)) + n * finish p)
    (he : E τ ≤ read + n * charge p) :
    n * (τ * apertureMass * Real.log q - p.B⁻¹) ≤ read := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hb : p.c < p.c * (1 + p.sigma) := lt_mul_of_one_lt_right p.c_pos
    (lt_add_of_pos_right _ p.sigma_pos)
  have hbt : p.c * (1 + p.sigma) < τ := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_1 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
                              let aux1_2 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
                              let aux1_3 : ℝ := @Rules.L true p.B⁻¹;
                              let aux1_4 := @Rules.inv_rules true p.B;
                              let aux1_5 : ℝ := @Rules.L true ((p.B ^ 60)⁻¹);
                              let aux1_6 : ℝ := @Rules.L true (p.B ^ 60);
                              let aux1_7 := @Rules.add_rule 1 ((p.B ^ 45)⁻¹);
                              let aux1_8 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_9 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_10 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_11 := @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_10;
                              let aux1_12 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_13 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_14 := @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl;
                              let aux1_15 := @Rules.Scale.K2 true;
                              let aux1_16 := @Rules.Scale.Kpower true 625 4 5 rfl;
                              let aux1_17 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_10)];
                              let aux1_18 := @liftLe true (10 ^ 4) p.B p.B_ge aux1_17;
                              let aux1_19 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_17 p.B_ge;
                              let aux1_20 : ℝ := (p.B ^ 60)⁻¹ * (1 + (p.B ^ 45)⁻¹);
                              let aux1_21 : ℝ := @Rules.L true aux1_20;
                              let aux1_22 := @Asym.realNLt aux1_20 τ premise1;
                              let aux1_23 := @chainSW ((0 : ℝ)) p.B⁻¹ τ (aux1_4.2.1 aux1_19) ht;
                              let aux1_24 : ℝ := @Rules.L true (1 + (p.B ^ 45)⁻¹);
                              let aux1_25 := @Rules.inv_rules true (p.B ^ 45);
                              let aux1_26 := (@Rules.npowLit true p.B 45 rfl).2;
                              let aux1_27 : ℝ := @Rules.L true ((p.B ^ 45)⁻¹);
                              let aux1_28 : ℝ := @Rules.L true (p.B ^ 45);
                              show False from by linarith only [(show ((594 *
                                  (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_2),
                                  (show (aux1_3 : ℝ) = (-(@Rules.L true p.B)) from aux1_4.1),
                                  (show (aux1_5 : ℝ) = (-aux1_6) from (@Rules.inv_rules true (p.B ^ 60)).1),
                                  (show ((1 + (p.B ^ 45)⁻¹) : ℝ) = (1 + ((p.B ^ 45)⁻¹)) from aux1_7),
                                  (show (aux1_6 : ℝ) = (60 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 60 rfl).2).2).1), (show (aux1_9 : ℝ) = aux1_8 from aux1_11),
                                  (show (aux1_8 : ℝ) = ((4 * aux1_12) + aux1_13) from aux1_14),
                                  (show (aux1_12 : ℝ) = (@Rules.L true 2) from aux1_15),
                                  (show (aux1_13 : ℝ) = (4 * aux1_0) from aux1_16),
                                  (show (aux1_9 : ℝ) ≤ (@Rules.L true p.B) from aux1_18),
                                  (show (aux1_3 : ℝ) ≤ (@Rules.L true τ) from @liftLe true p.B⁻¹ τ ht (aux1_4.2.1 aux1_19)),
                                  (show ((@Rules.L true τ) : ℝ) ≤ aux1_21 from @liftLe true τ aux1_20 aux1_22 aux1_23),
                                  (show (aux1_21 : ℝ) = (aux1_5 + aux1_24) from (((((((((((@Rules.mul_rules true ((p.B ^ 60)⁻¹)
                                  (1 + (p.B ^ 45)⁻¹)).2).2).2).2).2).2).2).2).2).2).1
                                  (@chainSW ((0 : ℝ)) τ aux1_20 aux1_23 aux1_22)),
                                  (show ((65536 * aux1_24) : ℝ) < ((1 + (p.B ^ 45)⁻¹) + (1048576 * 1))
                                  from ((@Rules.log_rules true (1 + (p.B ^ 45)⁻¹)).2).1
                                  (@RealTerm.weaken ((0 : ℝ)) (1 + (p.B ^ 45)⁻¹)
                                  (show (((0 : ℝ)) : ℝ) < (1 + (p.B ^ 45)⁻¹) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (((0 : ℝ)) : ℝ) ≤ ((p.B ^ 45)⁻¹) from @RealTerm.weaken ((0 : ℝ)) ((p.B ^ 45)⁻¹)
                                  (aux1_25.2.1 (aux1_26.1 aux1_19))), (show ((1 + (p.B ^ 45)⁻¹) : ℝ) = (1 + ((p.B ^ 45)⁻¹))
                                  from aux1_7)]))), (show ((18446744073709551616 * ((p.B ^ 45)⁻¹)) : ℝ) < 1
                                  from @RealTerm.notLe 1 (18446744073709551616 * ((p.B ^ 45)⁻¹)) (@revLe
                                  (@RealTerm.le 1 (18446744073709551616 * ((p.B ^ 45)⁻¹))) (@Rules.L true 1) (aux1_27 + (64 *
                                  (@Rules.L true 2))) (@Rules.compareLe true false false 0 64 1 ((p.B ^ 45)⁻¹) @Rules.one_rule)
                                  (show ((aux1_27 + (64 * (@Rules.L true 2))) : ℝ) < (@Rules.L true 1) from by linarith only [
                                  (show ((32 * aux1_27) : ℝ) ≤ (-(19125 * 1)) from by linarith only [
                                  (show ((19125 * 1) : ℝ) ≤ (32 * aux1_28) from by linarith only [
                                  (show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from by linarith only [
                                  (show ((425 * 1) : ℝ) ≤ (32 * aux1_9) from by linarith only [
                                  (show ((425 * 1) : ℝ) ≤ (32 * aux1_8) from by linarith only [
                                  (show (1 : ℝ) ≤ aux1_12 from @chainWW 1 (@Rules.L true 2) aux1_12 (@RealTerm.eqGe
                                  (@Rules.L true 2) 1 aux1_2) (@RealTerm.eqGe aux1_12 (@Rules.L true 2) aux1_15)),
                                  (show ((297 * 1) : ℝ) ≤ (32 * aux1_13) from by linarith only [
                                  (show ((297 * 1) : ℝ) ≤ (128 * aux1_0) from by linarith only [
                                  (show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 aux1_2),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1)]),
                                  (show (aux1_13 : ℝ) = (4 * aux1_0) from aux1_16)]),
                                  (show (aux1_8 : ℝ) = ((4 * aux1_12) + aux1_13) from aux1_14)]),
                                  (show (aux1_9 : ℝ) = aux1_8 from aux1_11)]),
                                  (show (aux1_9 : ℝ) ≤ (@Rules.L true p.B) from aux1_18)]),
                                  (show (aux1_28 : ℝ) = (45 * (@Rules.L true p.B)) from aux1_26.2.1)]),
                                  (show (aux1_27 : ℝ) = (-aux1_28) from aux1_25.1)]),
                                  (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux1_2),
                                  (show (((0 : ℝ)) : ℝ) ≤ (@Rules.L true 1) from @RealTerm.eqGe (@Rules.L true 1) ((0 : ℝ))
                                  (@Rules.log_one_rule true)), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])))]))
  have hex : n * charge p + (τ - p.c) * (n * linearGain p) ≤ E τ := by
    apply extrapolate hc p.c_pos hb hbt hu
    linear_combination hl + mul_le_mul_of_nonneg_left (offset p hB) hn
  linear_combination hex + he + mul_le_mul_of_nonneg_left (output p ht') hn

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Secant/Proof.lean -/
section

/- # Price secant for pulse saturation

A two-cost argument. Use a conditioning probe on Y to enable
propagation and depth transfer. We probe o at a varying scale t
and use two nearby points:

* At c this is free over the conditioning probe.
* At c(1+σ) we can transmit a boosted depth to b on the target region.

The mirror budget constrains how cheaply this latter depth can be
available. By extrapolation we will get a lower bound at the
desired scale τ, hence also on the finite read cost.

See `Accounting` for controlling the two costs (of conditioning
and completion) and this extrapolation itself. Here we implement
the argument with the probe rules. -/

open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
open Probes

namespace Secant

variable {q : ℕ} (p : Params q)

/- ## Probes -/

private def coord (i : Fin 2) : PL := ⟨fun P => P i, by
  convert IsPL.pair ⟨PiLp.single 2 i (1 : ℝ), 0⟩ using 1
  ext; simp [EuclideanSpace.inner_single_left]⟩

private def divPL (f : PL) (r : ℝ) : PL := ⟨fun P => f P / r, by
  simp only [div_eq_inv_mul]
  exact f.isPL.smul r⁻¹⟩

private def taperPL (a : ℝ) (f : PL) : PL :=
  p.psiPL f ⊓ (p.B ^ 4 • ((f - PL.const (1 + a)) ⊓ (PL.const (q - a) - f))) ⊔ 0

private lemma probe_taper {a : ℝ} (ha : 0 ≤ a) {f : PL} (hf : f 0 = 0) :
    IsProbe (taperPL p a f) where
  nonneg _ := taper_nonneg p
  bounded := ⟨q, fun _ => taper_bdd p ha⟩
  vanishes := by
    change ∀ᶠ P in 𝓝 0, taper p a (f P) = 0
    filter_upwards [f.continuous.continuousAt (x := 0) |>.eventually
      (gt_mem_nhds (show f 0 < 1 + a by rw [hf]; positivity))] with P h
    exact le_antisymm (le_of_not_gt fun e => h.not_ge (taper_pos p e).1.le) (taper_nonneg p)

/- The conditioning probe `seed`, used on Y. -/
private def xProfile : PL := p.c • taperPL p 0 (coord 0)

private lemma probe_x : IsProbe (xProfile p) :=
  (probe_taper p le_rfl rfl).smul p.c_pos.le

/- Wave profile Φ used to probe the output (at varying scales).
Cut with the aperture profile F directly since we don't need
a saturation statement throughout the upper cone. -/
private def wave (F : Profile) : PL :=
  F.toPL ⊓ ((p.k : ℝ) • taperPL p p.eta (divPL (coord 0) p.k))

private lemma wave_apply (F : Profile) (P : Plane) :
    wave p F P = min (F P) (p.k * taper p p.eta (P 0 / p.k)) := rfl

private lemma probe_wave (F : Profile) : IsProbe (wave p F) := by
  have h : divPL (coord 0) p.k 0 = 0 := zero_div _
  have ht := (probe_taper p p.eta_pos.le h).smul (kpos p).le
  refine ⟨fun P => le_min (F.nonneg P) (ht.nonneg P), ?_, ?_⟩
  · obtain ⟨b, hb⟩ := ht.bounded
    exact ⟨b, fun P => min_le_of_right_le (hb P)⟩
  · filter_upwards [ht.vanishes] with P hP
    rw [wave, PL.inf_apply, hP]
    exact min_eq_right (F.nonneg P)

private def rhoPL : PL :=
  divPL (|coord 0| ⊔ divPL |coord 1| (p.T + 1)) p.k

/- ## Comparing profiles to depths -/

private lemma x_ge_base (P : Plane) : p.seedBase P ≤ xProfile p P := by
  rw [Params.seedBase]
  split
  · rename_i h
    change _ ≤ p.c * taper p 0 (P 0)
    rw [taper_eq p le_rfl (by simpa using h.1) (by simpa using h.2)]
  · exact (probe_x p).nonneg P

private lemma wave_le_seed (F : Profile) (P : Plane) :
    (p.c • wave p F) P ≤ max (p.seedDep p.k P) 0 := by
  rw [PL.smul_apply, wave_apply]
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) p.c_pos.le).trans
  obtain h | h := le_or_gt (taper p p.eta (P 0 / p.k)) 0
  · rw [le_antisymm h (taper_nonneg p), mul_zero, mul_zero]
    exact le_max_right _ _
  obtain ⟨h₁, h₂, h₃⟩ := taper_pos p h
  have := p.eta_pos
  apply le_max_of_le_left
  rw [Params.seedDep, ite_eq_left ⟨by linarith, by linarith⟩, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (mul_nonneg p.c_pos.le (kpos p).le)

private def plus := p.c * (1 + p.sigma)

private lemma plus_nonneg : 0 ≤ plus p :=
  mul_nonneg p.c_pos.le (add_nonneg zero_le_one p.sigma_pos.le)

private lemma target_le {F : Profile} (hap : ApertureProfile F) {P : Plane}
    (ht : P ∈ target p) :
    depth p P ≤ min ((plus p • wave p F) P) (p.boostDep P) := by
  have hb : P ∈ p.boostRegion := by
    obtain ⟨hs, h₁, h₂⟩ := ht.2
    exact ⟨target_band p ht, (le_div_iff₀ hs).mpr (by linarith),
      le_trans ((div_le_iff₀ hs).mpr h₂) (T_ge p)⟩
  have hw : (p.k : ℝ) * p.psi (P 0 / p.k) ≤ P 0 :=
    (mul_comm _ _).le.trans ((le_div_iff₀ (kpos p)).mp
      (p.psi_upper (div_nonneg ht.2.1.le (kpos p).le)))
  rw [PL.smul_apply, wave_apply, taper_band p ht p.eta_pos.le le_rfl,
    hap.eqOn ht.2, min_eq_right hw, Params.boostDep, Set.indicator_of_mem hb,
    plus, ← mul_assoc, min_self]
  exact depth_boosted p ht

set_option maxRecDepth 80000 in
private lemma yWall_le (P : Plane) : yWall p P ≤ p.Kin.support P := by
  suffices p.W * yWall p P ≤ p.Kin.support P from
    (le_mul_of_one_le_left (le_max_right _ _) (W_ge p)).trans this
  simp only [yWall, mul_max_of_nonneg _ _ p.W_pos.le, mul_zero]
  exact max_le (max_le (p.Kin_diagonal P) ((p.Kcom_lower P).trans
    (Cell.support_mono p.Kcom_le_Kin P))) (p.Kin.support_nonneg P)

/- ## Conditioned depths -/

variable {p} {n : ℕ} {E : Type} {V : View Plane E}
  {s : Setup p V n (ZMod q)} {o : Sig n E (ZMod q)}

section
variable (prop : ProbePropagation)
variable {D : Depth q E} (hs : D.Supports V)
variable (hx : ∀ j, D.Has (D.ι (s.Y j)) (xProfile p))
include prop hs hx

private lemma seeded : s.Seeded D :=
  prop.seed s hs (fun j => (hx j).mono (x_ge_base p))

/- Output is already available at scale c. -/
private lemma output_depth (ho : Pulse s o) (F : Profile) (j) :
    D.Has (D.ι (o j)) (p.c • wave p F : PL) :=
  (seeded prop hs hx ho.derived le_rfl (by omega) j).nonneg.mono (wave_le_seed p F)

/- Depth transmitted to b, given output at the boosted scale. -/
private lemma transmitted [Fact q.Prime] (transfer : DepthTransfer) (ho : Pulse s o)
    {F : Profile} (hap : ApertureProfile F) (j)
    (hw : D.Has (D.ι (o j)) (plus p • wave p F : PL)) :
    D.Has (D.ι (s.b j)) (depth p) := by
  -- The three sources of depth are the common wall, baseline, and o − (o − b).
  have dw : D.Has (D.ι (s.b j)) (wall p) :=
    (hs (s.held_b j)).mono (fun P => max_le (p.Kcom_horizontal P) (p.Kcom.support_nonneg P))
  have db : D.Has (D.ι (s.b j)) (baseline p) :=
    prop.base s hs (fun t u => (le_abs_self _).trans
      ((taper_lipschitz p 0).dist_le_mul t u)) hx j
  have dt := hw.sub (transfer ho hs (seeded prop hs hx) j)
  rw [Pi.sub_apply, ← map_sub, sub_sub_cancel] at dt
  refine ((dw.sup db).sup dt).mono fun P => ?_
  by_cases ht : P ∈ target p
  · exact le_max_of_le_right (target_le p hap ht)
  apply le_max_of_le_left
  rcases le_total (P 0) 0 with h | h
  · exact le_max_of_le_left (depth_wall p h).le
  · exact le_max_of_le_right (depth_baseline p h ht)

end

end Secant

/- ## Prices -/

open Secant
open Function (swap)

/- The price secant for pulse saturation. -/
set_option maxRecDepth 10000 in
theorem pulseSaturation (prop : ProbePropagation) (transfer : DepthTransfer)
    (rules : Rulebook) : PulseSaturation := by
  intro q _ p hB τ ht ht' n E _ _ V s o ho J mirror F hap
  obtain ⟨R⟩ := rules q J E V
  let X := singleBand (swap s.Y) (xProfile p)
  let O (t : ℝ) := singleBand (swap o) (t • wave p F)
  have hX : Good X := .singleBand _ (probe_x p)
  have hw := probe_wave p F
  have hO {t : ℝ} (h : 0 ≤ t) : Good (O t) := .singleBand _ (hw.smul h)
  -- Conditioning costs at most 'charge' per lane.
  have addX {B} (h : Good B) : R.cost (X ∪ B) ≤ R.cost B + n * Secant.charge p := by
    have hinc := R.inc_band h (probe_x p) (swap s.Y) (measurable_yWall p)
      (fun _ => le_max_right _ _) (fun j => (R.supports B (s.hY j)).mono (yWall_le p))
    rwa [Nat.card_fin, Set.union_comm] at hinc
  refine price_secant p hB ht ht' (E := fun t => R.cost (X ∪ O t))
    (R.convex hX hw (swap o)) ?_ ?_ ?_
  · -- Free conditioned extension at the base scale.
    have hu : R.cost X ≤ n * Secant.charge p := by
      simpa only [Set.union_empty, R.empty, zero_add] using addX Good.empty
    have hf := hw.smul p.c_pos.le
    have hinc := R.inc_band hX hf (swap o) (PL.continuous _).measurable hf.nonneg
      (output_depth prop (R.supports X) (R.request_band _ (Set.Subset.refl X)) ho F)
    apply le_trans _ hu
    simpa using hinc
  · -- Use transmission to save on completion at the boosted scale.
    have hb := hX.union (hO (plus_nonneg p))
    have hc := R.complete hb (swap s.b) (measurable_depth p) (depth_nonneg p)
      (fun j => transmitted prop (R.supports _) (R.request_band _ Set.subset_union_left)
        transfer ho hap j (R.request_band _ Set.subset_union_right j))
      !₂[-1, 1] (rhoPL p) (rho_smul p) (fun _ => rho_pos p)
    have hi (P : Plane) : inner ℝ !₂[-1, 1] P = P 1 - P 0 := by
      simp [plane_inner, sub_eq_add_neg, add_comm]
    apply le_trans mirror
    simpa only [hi, Nat.card_fin] using! hc
  · -- The finite read pays for the unconditioned output probes.
    have ht0 : 0 ≤ τ := (inv_nonneg.mpr p.B_pos.le).trans ht
    refine (addX (hO ht0)).trans (add_le_add (R.compare _ (hw.smul ht0) _ ?_) le_rfl)
    intro P
    rw [F.scale_apply ht0]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) ht0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Pulse.lean -/
section

/- # Pulse theorem

Put the ingredients together. The integer circuit construction, the
propagation/tangent/secant price lower bound, and their integration
give low digits and high seeds. We include one more geometric split
on the seeds to facilitate upgrading them to full digits downstream. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Reflection.Mirror

/- Pulse theorem (low digits and high seeds). -/
theorem pulse : PulseTheorem := by
  intro K _ _ Q hq sa H J
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Construction := construct Fan.splitting
  have hs : PulseSaturation :=
    pulseSaturation probePropagation depthTransfer Probes.rulebook
  obtain ⟨low, high⟩ := digits mirrorBound hc lowPropagation hs Q hq sa H J
  exact ⟨low, high.toCanSeed Fan.splitting⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end
