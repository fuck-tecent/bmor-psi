import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ResonanceTangentLocate
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ComparisonFrameExistence

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Bank.lean -/
section

/- # High seed: geometric payload

An interface for items 1–4 of Definition a:seed. See also the high digit circuit
(a:clock). The eventual upgrade uses the following variant.

* No signs: absorb negatives into anchor `y` and product `w`. Scramble acts before
  summing packets.
* Open sectors and endpoints. Instead of a holding cell for `w` with support bounds,
  we request virtual localization to endpoints (`localize`) and the projected product
  rule there (`agree`). This is convenient when re-splitting `x`.
* Record sector *overlap* in the right half-plane, not an integral bound.
* Sizes/counts are polynomial (in `m`, width polylog) where needed. No size restrictions
  on holding cells; no `w` width bounds.
* Two stages, via the parameter `Z` for wall height: the bank from the last multiplication
  and the bank after re-splitting the shared factors `x` with larger `Z`. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

/- Auxiliary data of a seed. -/
structure SeedBank (K : Type) [Field K] [NumberField K] (n : ℕ) (E : Type) where
  /- Scale for slope intervals. -/
  M : ℝ
  /- List indices for shared first factors. -/
  X : Type
  /- Term indices (one per output packet). -/
  W : Type
  [fintypeX : Fintype X]
  [fintypeW : Fintype W]
  /- Which shared first factor is used in each output packet. -/
  key : W → X
  Ix : X → ClockSector
  Iy : W → ClockSector
  Iw : W → ClockSector
  /- Holding cells. -/
  Ux : X → Cell
  Uy : W → Cell
  /- Shared first factors. -/
  x : X → Sig n E (𝓞 K)
  /- Anchor packets. -/
  y : W → Sig n E (𝓞 K)
  /- Output packets. -/
  w : W → Sig n E (𝓞 K)
  /- Permutations acting on packets. -/
  perm : W → E → Equiv.Perm (Fin n)

namespace SeedBank

instance instFintypeX :
    {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {n : ℕ} → {E : Type} → (self : SeedBank K n E) → Fintype self.X :=
  @fintypeX

instance instFintypeW :
    {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {n : ℕ} → {E : Type} → (self : SeedBank K n E) → Fintype self.W :=
  @fintypeW

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} (S : SeedBank K n E)

/- The bank's guarantee for `o`. `Z` controls how far a shared factor is localized. -/
structure ValidAt (q m C : ℕ) (Z : ℝ) (V : View Plane E) (o : Sig n E (𝓞 K)) :
    Prop where
  M_lower : 1000 * (q : ℝ) ≤ S.M
  M_upper : S.M ≤ (m : ℝ) ^ C
  card_X : Fintype.card S.X ≤ m ^ C
  card_W : Fintype.card S.W ≤ m ^ C
  sectors (i : S.W) : ClockTriple q S.M (S.Ix (S.key i)) (S.Iy i) (S.Iw i)
  ix_bound (i : S.X) : (S.Ix i).MBound S.M
  overlap (P : Plane) : Nat.card {i : S.X // (S.Ix i).interior P} ≤ 2
  width_x (i : S.X) (j : Fin n) (e : E) : WidthLE (S.x i j e) (Real.log m ^ C)
  width_y (i : S.W) (j : Fin n) (e : E) : WidthLE (S.y i j e) (Real.log m ^ C)
  holds_x (i : S.X) (j : Fin n) : V.center.HoldsOn (S.Ux i) (S.x i j)
  holds_y (i : S.W) (j : Fin n) : V.center.HoldsOn (S.Uy i) (S.y i j)
  x_wall (i : S.X) (P : Plane) :
    ¬ (S.Ix i).interior P → Z * ‖P‖ ≤ (S.Ux i).support P
  y_wall (i : S.W) (P : Plane) :
    ¬ (S.Iy i).interior P → S.M ^ 10 * ‖P‖ ≤ (S.Uy i).support P
  perm_pos (i : S.W) : V.center.Holds ((1000 : ℝ) • axis) (S.perm i)
  perm_neg (i : S.W) : V.center.Holds ((-1000 : ℝ) • axis) (S.perm i)
  eq : o = ∑ i, scramble (S.perm i) (S.w i)
  agree {k : Type} [Field k] {A : SpectralAlgebra k m} (t : CoreTest K A E) (ht : t.Available V)
      (i : S.W) (j : Fin n) (P : Momentum) (hp : (S.Iw i).Endpoint P) :
    A.Pass m (t.eval (S.w i j - S.x (S.key i) j * S.y i j)) P
  localize {k : Type} [Field k] {A : SpectralAlgebra k m} (t : CoreTest K A E) (ht : t.Available V)
      (i : S.W) (j : Fin n) (P : Momentum) (hh : P.ClockHoriz)
      (hp : ¬ (S.Iw i).Endpoint P) :
    A.Pass m (t.eval (S.w i j)) P

/- Wall height just after the filtered pulse. -/
abbrev rawZ (_m : ℕ) (M : ℝ) := M ^ 10

/- Wall height after re-splitting. -/
abbrev splitZ (m : ℕ) (M : ℝ) := ((m : ℝ) * M) ^ 60

/- Bank directly after the filtered pulse. -/
abbrev Raw (q m C : ℕ) :=
  S.ValidAt q m C (rawZ m S.M)

/- Bank to use in the upgrade. -/
abbrev Valid (q m C : ℕ) :=
  S.ValidAt q m C (splitZ m S.M)

/- Pull signals to different labels. -/
def pull {E' : Type} (f : E' → E) : SeedBank K n E' :=
  { S with
    x i j := S.x i j ∘ f
    y i j := S.y i j ∘ f
    w i j := S.w i j ∘ f
    perm i := S.perm i ∘ f }

end SeedBank

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Defs.lean -/
section

/- # High seed

Common interface for both stages of producing a high seed.
See also the variant in `Resonance.Seed.Bank`. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor Primes

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/- Seed predicate on a view and observable, at specified wall height. -/
structure IsSeedAt (Z : ℕ → ℝ → ℝ)
    (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (F : Profile)
    {E : Type} [Finite E] (V : View Plane E)
    {n : ℕ} (o : Sig n E (𝓞 K)) : Prop where
  birth : H.center V ≤ J.center V + n * (C / d.R)
  standalone : Saturation Q J C d F V o
  height (i : Fin n) (e : E) : WidthLE (o i e) (Real.log d.R ^ C)
  bank : ∃ S : SeedBank K n E, S.ValidAt Q.q s.m C (Z s.m S.M) V o

/- Raw seed after the filtered pulse. -/
abbrev IsRawSeed (Q : DigitPrime K) :=
  IsSeedAt (sa := sa) SeedBank.rawZ Q

/- Seed for upgrading. -/
abbrev IsSeed (Q : DigitPrime K) :=
  IsSeedAt (sa := sa) SeedBank.splitZ Q

/- Ability to produce seeds (either stage). Precision constants and label counts
quantified as at `HasDigitCircuits`, here asking only for high positions. -/
def CanSeedAt (Z : ℕ → ℝ → ℝ) (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ d : Digit s, ¬ d.low →
      ∀ F : Profile, ApertureProfile F →
        ∀ᶠ n in Filter.atTop,
          ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
            (V : View Plane E) (o : Sig n E (𝓞 K)),
            IsSeedAt Z Q H J C d F V o

/- Production of raw seeds after the filtered pulse. -/
abbrev CanRawSeed (Q : DigitPrime K) :=
  CanSeedAt SeedBank.rawZ Q

/- Production of seeds for upgrading. -/
abbrev CanSeed (Q : DigitPrime K) :=
  CanSeedAt SeedBank.splitZ Q

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Saturation.lean -/
section

/- # Saturation through births

Preservation of standalone saturation along extensions; used for
seed localization and further upgrades. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Saturation

open Birth NumberField Primes

variable [FiniteRead] {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {J : ColdPrice (ZMod Q.q)} {C C' n : ℕ}
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}

/- Standalone saturation pays at most the birth error along an extension. -/
theorem pull {S T : State} {f : Hom S T} {ε : ℝ} {o : Fin n → S.E → 𝓞 K}
    (hf : Born f ε) (h : Saturation Q J C d F S.view o)
    (he : ε + n * (C / d.R) ≤ n * (C' / d.R)) :
    Saturation Q J C' d F T.view (fun i ↦ o i ∘ f) := by
  let x (e : S.E) (i : Fin n) := Q.res (o i e)
  change _ ≤ J.readCost S.view x _ at h
  change _ ≤ J.readCost T.view (x ∘ f) _
  linarith only [h, he, (abs_le.mp (hf.read J x (F.scale d.τ))).1]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Saturation

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Basic.lean -/
section

/- # Seed payload basics -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {Z : ℝ}
variable {E : Type} {V : View Plane E} {o : Sig n E (𝓞 K)} {S : SeedBank K n E}

/- Pass to larger uniform constant. -/
theorem ValidAt.mono (h : S.ValidAt q m C Z V o) {C' : ℕ}
    (hm : 1 ≤ m) (hl : 1 ≤ Real.log m) (hc : C ≤ C') :
    S.ValidAt q m C' Z V o :=
  { h with
    M_upper := h.M_upper.trans (pow_le_pow_right₀ (by exact_mod_cast hm) hc)
    card_X := h.card_X.trans (pow_le_pow_right₀ hm hc)
    card_W := h.card_W.trans (pow_le_pow_right₀ hm hc)
    width_x i j e := (h.width_x i j e).mono (pow_le_pow_right₀ hl hc)
    width_y i j e := (h.width_y i j e).mono (pow_le_pow_right₀ hl hc) }

/- Pull the payload along a projection respecting centered views. -/
theorem ValidAt.pull (h : S.ValidAt q m C Z V o)
    {E' : Type} {V' : View Plane E'} {f : E' → E} (hf : V.center.comap f ≤ V'.center) :
    (S.pull f).ValidAt q m C Z V' (fun i ↦ o i ∘ f) :=
  let hf' : V.comap f ≤ V'.center := fun _ _ _ h ↦ (hf h).1
  { h with
    width_x i j e := h.width_x i j _
    width_y i j e := h.width_y i j _
    holds_x i j := (h.holds_x i j).pull hf
    holds_y i j := (h.holds_y i j).pull hf
    perm_pos i := (h.perm_pos i).pull hf
    perm_neg i := (h.perm_neg i).pull hf
    eq := by
      rw [h.eq]
      funext j e
      simp only [Function.comp_apply, Finset.sum_apply]
      rfl
    agree t ht i j P hp := h.agree _ (ht.project hf') i j P hp
    localize t ht i j P hh hp := h.localize _ (ht.project hf') i j P hh hp }

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/EndpointStable.lean -/
section

/- # Rigidity of endpoint tests -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Momentum

theorem Momentum.stable_clockHoriz : Stable ClockHoriz :=
  (stableObs_s.ge _).and (stableObs_s.le _)

theorem ClockSector.stable_core (I : ClockSector) : Stable I.core :=
  ((stableObs_coord _).gt _).and ((stableObs_coord _).lt _)

theorem ClockSector.stable_endpoint (I : ClockSector) : Stable I.Endpoint :=
  stable_clockHoriz.and I.stable_core

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/RigidSupport.lean -/
section

/- # Small support on rigid realizations

To use planar support and sector bounds for a core test. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.CoreTest

open Filter NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K k : Type} [Field K] [NumberField K] [Field k] {m : ℕ} {A : SpectralAlgebra k m}
variable {E : Type} {V : View Plane E} {t : CoreTest K A E}

/- If the interpretation has spectrum at `P`, the holding cell has small support on
rigid approximants of `P`. -/
theorem Available.eventually_support_le (ht : t.Available V)
    {U : Cell} {x : E → 𝓞 K} (hx : V.center.HoldsOn U x)
    {i : ℕ} {P : Momentum} (hp : P ∈ A.spec i (t.eval x)) :
    ∀ᶠ p in P.rigid, U.support p ≤ 3 / 4 := by
  have small (u : ↥U.vertices) : P.coord u ≤ ((3 / 4 : ℝ) : EReal) :=
    le_of_not_gt fun h ↦
      ht.pass (hx u (U.vertices_subset u.prop)) h (A.spec_subset_last i hp)
  filter_upwards [eventually_all.mpr fun u : ↥U.vertices ↦
    ((Momentum.stableObs_coord u).le _).eventually (small u)] with p h
  rw [Cell.support_eq, Finset.sup'_le_iff]
  intro u hu
  exact EReal.coe_le_coe_iff.mp (h ⟨u, hu⟩)

end OAI.NumberTheory.ExtendedRiemannHypothesis.CoreTest

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/CircuitMap.lean -/
section

/- # Changing signal ring

A ring homomorphism can be applied pointwise to a pulse certificate.
Simultaneously we allow passing to a more informative view. This is
used when passing from an integer pulse to the leading signals in a
residue field after low residue copies. -/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q n : ℕ} {p : Params q} {E : Type} {V : View Plane E} {R : Type}
variable [CommRing R] {S : Type} [CommRing S] {V' : View Plane E}
variable (φ : R →+* S) (hv : V.center ≤ V'.center)

/- Setup after applying a ring map in a more informative view. -/
def Setup.map (s : Setup p V n R) : Setup p V' n S where
  walls := s.walls
  ctrl := s.ctrl
  Y := sigMap φ s.Y
  hctrl := s.hctrl.mono hv
  hY := (s.hY.sigMap φ).mono_view hv

/- Pointwise image of a branch. -/
def Branch.map (g : Branch p n E R) : Branch p n E S where
  x i := sigMap φ (g.x i)
  y j := sigMap φ (g.y j)
  w i j l := sigMap φ (g.w i j l)

/- Pointwise image of a fork. -/
def Fork.map (f : Fork p n E R) : Fork p n E S where
  fst := f.fst.map φ
  snd := f.snd.map φ

theorem Branch.map_out (g : Branch p n E R) (d : ℕ) :
    (g.map φ).out d = sigMap φ (g.out d) := by
  simp [out, map]

theorem Fork.map_raw (f : Fork p n E R) (ctrl) (d : ℕ) :
    (f.map φ).raw ctrl d = sigMap φ (f.raw ctrl d) := by
  simp [raw, map, Branch.map_out, sigMap_scramble]

include hv

theorem Branch.Valid.map {g : Branch p n E R} {W U X Y} (hg : g.Valid V W U X Y) :
    (g.map φ).Valid V' W U (sigMap φ X) (sigMap φ Y) where
  sum_x := by rw [← hg.sum_x, map_sum]; rfl
  sum_y := by rw [← hg.sum_y, map_sum]; rfl
  sum_w i j := by
    change (∑ l, sigMap φ (g.w i j l)) = sigMap φ (g.x i) * sigMap φ (g.y j)
    rw [← map_sum, hg.sum_w, map_mul]
  held_x i := ((hg.held_x i).sigMap φ).mono_view hv
  held_y j := ((hg.held_y j).sigMap φ).mono_view hv
  held_w i j l := ((hg.held_w i j l).sigMap φ).mono_view hv

variable {s : Setup p V n R} {f : Fork p n E R} {x u a v : Sig n E R}

theorem Fork.Valid.map (hf : f.Valid s a v) :
    (f.map φ).Valid (s.map φ hv) (sigMap φ a) (sigMap φ v) :=
  ⟨hf.fst.map φ hv, hf.snd.map φ hv⟩

theorem Gap.map (sp : Gap p V x u a) :
    Gap p V' (sigMap φ x) (sigMap φ u) (sigMap φ a) where
  sum_eq_signal := by rw [← sp.sum_eq_signal, map_add]
  held_up := (sp.held_up.sigMap φ).mono_view hv
  held_down := (sp.held_down.sigMap φ).mono_view hv

theorem Run.map {d : ℕ} (hr : Run s u a d v) :
    Run (s.map φ hv) (sigMap φ u) (sigMap φ a) d (sigMap φ v) := by
  induction hr with
  | start sp => exact .start (sp.map φ hv)
  | @step d v v' a' f _ hf sp ih =>
    refine .step (a' := sigMap φ a') ih (hf.map φ hv) ?_
    rw [Fork.map_raw]
    exact sp.map φ hv

theorem Fork.Final.map (hf : f.Final s) : (f.map φ).Final (s.map φ hv) := by
  obtain ⟨_, _, _, hr, hf⟩ := hf
  exact ⟨_, _, _, hr.map φ hv, hf.map φ hv⟩

/- Applying a ring map to a pulse. -/
theorem Pulse.map {o : Sig n E R} (ho : Pulse s o) :
    Pulse (s.map φ hv) (sigMap φ o) := by
  obtain ⟨f, hf, rfl⟩ := ho
  exact ⟨_, hf.map φ hv, f.map_raw φ _ _⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Construct/Spec.lean -/
section

/- # Pulse construction, statement

For any initial labels and view with the specified access to
controller and inputs, we can realize the abstract pulse circuit
on an extension with bounded birth error. The **final fork** is
particularly important: we bound the sizes of the packets being
multiplied there, as well as of the output.

Here lead and full values are run together, in the product ring. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Birth NumberField

/- A vector of paired signals has both components within log width `h`. -/
def Narrow {n : ℕ} {E R : Type} [Semiring R] (x : Sig n E (R × R)) (h : ℝ) : Prop :=
  ∀ i e, WidthLE (x i e).1 h ∧ WidthLE (x i e).2 h

/- Width control on all pairs of factors in a branch. -/
def BranchNarrow {q n : ℕ} {p : Params q} {E R : Type} [Semiring R]
    (b : Branch p n E (R × R)) (h : ℝ) : Prop :=
  (∀ i, Narrow (b.x i) h) ∧ (∀ j, Narrow (b.y j) h)

/- Pulse circuit construction with last-fork width bounds. -/
abbrev Construction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ, ∀ {q} (p : Params q), C ≤ p.B →
    ∀ {n} (S : State) (ctrl : S.E → Equiv.Perm (Fin n)) (Y : Sig n S.E (𝓞 K × 𝓞 K)),
      S.center.HoldsOn p.S ctrl → Held S.view p.Kin Y → Narrow Y (Real.log p.B) →
      ∃ (T : State) (f : Hom S T), Born f (n / p.B ^ 120 : ℝ) ∧
        ∃ s : Setup p T.view n (𝓞 K × 𝓞 K),
          s.ctrl = ctrl ∘ f ∧ s.Y = (fun i => Y i ∘ f) ∧
          ∃ g : Fork p n T.E (𝓞 K × 𝓞 K), g.Final s ∧
            Narrow (g.raw s.ctrl p.k) (p.k * Real.log p.B ^ 4) ∧
            BranchNarrow g.fst (p.k * Real.log p.B ^ 4) ∧
            BranchNarrow g.snd (p.k * Real.log p.B ^ 4)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Grades.lean -/
section

/- # Graded congruence

`Deep p x f` says all lanes of the formal vector `x` have depth `f` (units c).

Two useful families of such predicates:
* `High p x S`: depth at least B⁴ on S.
* `l.Tight i x S`: depth at least the affine function for tangent `l`
  in degree `i`, plus precision ζ off S. In particular `S = Set.univ`
  gives the graded component and `S = ∅` its negligible subspace.

We never form quotient rings or actual spectra. Instead use congruence
`l.Cong i x y` in the graded component modulo negligible vectors. Track
possible shallowness via `S`: multiplication adds these sets; `High` allows
cutting them down, sometimes to `∅`, by the maximum rule. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/- A formal vector of `n` lanes in the depth model. -/
abbrev Vec (D : Depth q E) (n : ℕ) := Fin n → D.A

/- Depth in units of `c` on every lane. -/
def Deep (p : Params q) (x : Vec D n) (f : Plane → ℝ) : Prop :=
  ∀ a, D.Has (x a) (fun P => p.c * f P)

variable {x y z : Vec D n} {f g : Plane → ℝ}

namespace Deep

theorem zero : Deep p (0 : Vec D n) f :=
  fun _ => D.zero _

theorem bot : Deep p x 0 := by
  simpa only [Deep, Pi.zero_apply, mul_zero] using! fun a => D.bottom (x a)

theorem mono (hx : Deep p x f) (h : ∀ P, g P ≤ f P) : Deep p x g :=
  fun a => (hx a).mono fun P => mul_le_mul_of_nonneg_left (h P) p.c_pos.le

theorem sup (hx : Deep p x f) (hx' : Deep p x g) :
    Deep p x (fun P => max (f P) (g P)) :=
  fun a => ((hx a).sup (hx' a)).mono fun _ =>
    (mul_max_of_nonneg _ _ p.c_pos.le).le

theorem neg (hx : Deep p x f) : Deep p (-x) f :=
  fun a => (hx a).neg

theorem add (hx : Deep p x f) (hy : Deep p y f) : Deep p (x + y) f :=
  fun a => (hx a).add_same (hy a)

theorem sub (hx : Deep p x f) (hy : Deep p y f) : Deep p (x - y) f :=
  fun a => (hx a).sub_same (hy a)

theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ i ∈ s, Deep p (x i) f) : Deep p (∑ i ∈ s, x i) f := by
  intro a
  rw [Finset.sum_apply]
  exact Depth.sum fun i hi => h i hi a

theorem conv {e : Plane → ℝ} (hx : Deep p x f) (hy : Deep p y g)
    (h : ∀ P Q, e (P + Q) ≤ f P + g Q) : Deep p (x * y) e := by
  intro a
  refine (hx a).mul (hy a) fun P Q => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h P Q) p.c_pos.le

end Deep

/- Depth threshold for `High`. -/
def cap (p : Params q) (S : Set Plane) : Plane → ℝ :=
  S.indicator fun _ => p.B ^ 4

/- High depth on `S`. -/
abbrev High (p : Params q) (x : Vec D n) (S : Set Plane) : Prop :=
  Deep p x (cap p S)

variable {S T U : Set Plane} {P : Plane}

theorem cap_on (h : P ∈ S) : cap p S P = p.B ^ 4 :=
  Set.indicator_of_mem h _

theorem cap_off (h : P ∉ S) : cap p S P = 0 :=
  Set.indicator_of_notMem h _

theorem cap_nonneg : 0 ≤ cap p S P := by
  by_cases h : P ∈ S
  · rw [cap_on h]; positivity
  · exact (cap_off h).ge

theorem Deep.high (hx : Deep p x f) (h : ∀ P ∈ S, p.B ^ 4 ≤ f P) : High p x S := by
  refine (hx.sup bot).mono fun P => ?_
  by_cases hs : P ∈ S
  · rw [cap_on hs]
    exact le_max_of_le_left (h P hs)
  · rw [cap_off hs]
    exact le_max_right _ _

namespace High

theorem restrict (hx : High p x S) (h : T ⊆ S) : High p x T :=
  hx.high fun _ ht => (cap_on (h ht)).ge

theorem union (hx : High p x S) (hx' : High p x T) : High p x (S ∪ T) :=
  (hx.sup hx').high fun _ h =>
    h.elim (fun hs => le_max_of_le_left (cap_on hs).ge)
      (fun ht => le_max_of_le_right (cap_on ht).ge)

theorem mul (hx : High p x S) (hy : High p y T)
    (h : ∀ P Q, P + Q ∈ U → P ∈ S ∨ Q ∈ T) : High p (x * y) U := by
  refine hx.conv hy fun P Q => ?_
  by_cases hu : P + Q ∈ U
  · rw [cap_on hu]
    rcases h P Q hu with hs | ht
    · rw [cap_on hs]
      exact le_add_of_nonneg_right cap_nonneg
    · rw [cap_on ht]
      exact le_add_of_nonneg_left cap_nonneg
  · rw [cap_off hu]
    exact add_nonneg cap_nonneg cap_nonneg

end High

open scoped Classical in
/- Depth threshold for `Tight`. -/
def ask (l : Tangent p p.psi) (i : ℕ) (S : Set Plane) (P : Plane) : ℝ :=
  if P ∈ S then l.aff i P else l.aff i P + p.zeta

/- Meets the affine bound everywhere, with an extra precision margin off `S`. -/
abbrev Tight (l : Tangent p p.psi) (i : ℕ) (x : Vec D n) (S : Set Plane) : Prop :=
  Deep p x (l.ask i S)

variable {i j : ℕ}

theorem ask_on (h : P ∈ S) : l.ask i S P = l.aff i P := ite_eq_left h

theorem ask_off (h : P ∉ S) : l.ask i S P = l.aff i P + p.zeta := ite_eq_right h

theorem aff_le_ask : l.aff i P ≤ l.ask i S P := by
  unfold ask
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right p.zeta_pos.le

theorem ask_le : l.ask i S P ≤ l.aff i P + p.zeta := by
  unfold ask
  split
  · exact le_add_of_nonneg_right p.zeta_pos.le
  · exact le_rfl

namespace Tight

theorem enlarge (hx : l.Tight i x S) (h : S ⊆ T) : l.Tight i x T := by
  refine hx.mono fun P => ?_
  by_cases ht : P ∈ T
  · rw [ask_on ht]
    exact aff_le_ask
  · rw [ask_off (mt (@h P) ht)]
    exact ask_le

theorem univ (hx : l.Tight i x S) : l.Tight i x Set.univ :=
  hx.enlarge (Set.subset_univ _)

theorem inter (hx : l.Tight i x S) (hx' : l.Tight i x T) : l.Tight i x (S ∩ T) := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · apply le_max_of_le_right
    by_cases ht : P ∈ T
    · rw [ask_on (Set.mem_inter hs ht)]
      exact aff_le_ask
    · rw [ask_off ht]
      exact ask_le
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le

theorem add (hx : l.Tight i x S) (hy : l.Tight i y S) : l.Tight i (x + y) S :=
  Deep.add hx hy

theorem sub (hx : l.Tight i x S) (hy : l.Tight i y S) : l.Tight i (x - y) S :=
  Deep.sub hx hy

theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ a ∈ s, l.Tight i (x a) S) : l.Tight i (∑ a ∈ s, x a) S :=
  Deep.sum h

theorem mul (hx : l.Tight i x S) (hy : l.Tight j y T)
    (h : ∀ P ∈ S, ∀ Q ∈ T, P + Q ∈ U) : l.Tight (i + j) (x * y) U := by
  refine hx.conv hy fun P Q => ?_
  by_cases hs : P ∈ S
  · by_cases ht : Q ∈ T
    · rw [ask_on (h _ hs _ ht), aff_add]
      exact add_le_add aff_le_ask aff_le_ask
    · refine ask_le.trans ?_
      rw [ask_off ht, aff_add, add_assoc]
      exact add_le_add aff_le_ask le_rfl
  · refine ask_le.trans ?_
    rw [ask_off hs, aff_add, add_right_comm]
    exact add_le_add le_rfl aff_le_ask

theorem cut (hx : l.Tight i x S) (hx' : High p x T)
    (h : ∀ P ∈ S, P ∉ U → P ∈ T ∧ l.aff i P + p.zeta ≤ p.B ^ 4) :
    l.Tight i x U := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · by_cases hu : P ∈ U
    · rw [ask_on hu]
      exact le_max_of_le_left aff_le_ask
    obtain ⟨ht, hle⟩ := h P hs hu
    rw [cap_on ht]
    exact le_max_of_le_right (ask_le.trans hle)
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le

end Tight

/- Both in the graded component and equal there modulo negligible vectors. -/
structure Cong (l : Tangent p p.psi) (i : ℕ) (x y : Vec D n) : Prop where
  grade : l.Tight i x Set.univ
  err : l.Tight i (x - y) ∅

theorem Tight.reflCong (hx : l.Tight i x S) : l.Cong i x x :=
  ⟨hx.univ, by rw [sub_self]; exact Deep.zero⟩

/- Patch two localized expressions when they agree to high depth on the
entire region of possible shallowness. -/
theorem Tight.patch (hx : l.Tight i x S) (hy : l.Tight i y S)
    (h : ∀ P ∈ S, l.aff i P + p.zeta ≤ p.B ^ 4) (hdiff : High p (x - y) S) :
    l.Cong i x y :=
  ⟨hx.univ, (hx.sub hy).cut hdiff fun P hs _ => ⟨hs, h P hs⟩⟩

namespace Cong

theorem tight (h : l.Cong i x y) (hx : l.Tight i x S) : l.Tight i y S := by
  simpa only [sub_sub_cancel] using hx.sub (h.err.enlarge (Set.empty_subset S))

theorem symm (h : l.Cong i x y) : l.Cong i y x :=
  ⟨h.tight h.grade, by simpa only [neg_sub] using h.err.neg⟩

theorem trans (h : l.Cong i x y) (h' : l.Cong i y z) : l.Cong i x z :=
  ⟨h.grade, by simpa only [sub_add_sub_cancel] using h.err.add h'.err⟩

variable {x' y' : Vec D n}

theorem sub (h : l.Cong i x x') (h' : l.Cong i y y') : l.Cong i (x - y) (x' - y') :=
  ⟨h.grade.sub h'.grade, by rw [sub_sub_sub_comm]; exact h.err.sub h'.err⟩

theorem mul (h : l.Cong i x x') (h' : l.Cong j y y') :
    l.Cong (i + j) (x * y) (x' * y') := by
  refine ⟨h.grade.mul h'.grade (by simp), ?_⟩
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  exact Tight.add (h.err.mul h'.grade (by simp)) (h.symm.grade.mul h'.err (by simp))

theorem sum {ι : Type*} {s : Finset ι} {x y : ι → Vec D n}
    (h : ∀ a ∈ s, l.Cong i (x a) (y a)) :
    l.Cong i (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  refine ⟨Tight.sum fun a ha => (h a ha).grade, ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Tight.sum fun a ha => (h a ha).err

end Cong

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Split.lean -/
section

/- # Local representatives

We use a fixed symbolic split per genuine vector and degree. The local part
`l.rep` obeys the graded bound when the vector is ready (has depth both
at the common wall and at the curved profile on the band). More precisely
it is tight on the zone, by `locate`. The `l.rem` remainder has high depth
on the wider strip.

Additionally, we arrange that both pieces preserve any bin wall bound
(of a particular form; there are only finitely many bins). This is used
in the multiplication argument. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/- Interpret genuine vectors. -/
def lift (D : Depth q E) : Sig n E (ZMod q) →+* Vec D n :=
  D.ι.toRingHom.compLeft (Fin n)

/- Degree in range, with wall and band bounds as needed for localization. -/
structure Ready (p : Params q) (D : Depth q E) (i : ℕ) (x : Sig n E (ZMod q)) : Prop where
  pos : 1 ≤ i
  le : i ≤ p.k
  profile : ∃ f, Deep p (lift D x) f ∧
    (∀ P : Plane, p.W * max 0 (-p.T * P 0 - P 1) ≤ f P) ∧
    ∀ P : Plane, P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) →
      i * p.psi (P 0 / i) ≤ f P

/- Off sector and sufficiently far from zero, the bin wall gives high depth. -/
def off (b : p.Bin) : Set Plane :=
  {P | P ∉ b.sector ∧ p.B ^ 4 ≤ p.W * ‖P‖}

variable (l) {i : ℕ} {x : Sig n E (ZMod q)}

theorem penalty_isPL (i : ℕ) : IsPL (l.penalty i) := by
  have hx : IsPL (fun P => P 0) := by
    convert IsPL.pair ⟨PiLp.single 2 0 1, 0⟩ using 1
    ext
    simp [EuclideanSpace.inner_single_left]
  let t := (i : ℝ)⁻¹ • PL.mk _ hx - PL.const l.t0
  let f := (p.B ^ 20) • ((t ⊔ -t) - PL.const ((p.B ^ 3)⁻¹))
  convert f.isPL using 1
  ext
  simp [f, t, penalty, dev, div_eq_inv_mul, abs_eq_max_neg]

private theorem split {f : Plane → ℝ} (hx : Deep p (lift D x) f) (i : ℕ) :
    ∃ y, Deep p y (fun P => f P + max 0 (l.penalty i P)) ∧
         Deep p (lift D x - y) (fun P => f P + max 0 (-l.penalty i P)) := by
  let g := PL.mk _ (l.penalty_isPL i)
  let L := p.c • (0 ⊔ g)
  let R := p.c • (0 ⊔ -g)
  have h : ∀ P : Plane, min (L P) (R P) ≤ 0 := by
    intro P
    rcases le_total (g P) 0 with h | h
    · exact min_le_of_left_le (by simp [L, h])
    · exact min_le_of_right_le (by simp [R, h])
  choose y hy hy' using fun a => D.split (x := x a) (hx a) L R h
  exact ⟨y, fun a => (hy a).mono fun _ => (mul_add ..).le,
    fun a => (hy' a).mono fun _ => (mul_add ..).le⟩

private theorem combine (p : Params q) (x : Vec D n) :
    ∃ S, High p x S ∧ ∀ b : p.Bin, High p x (off b) → off b ⊆ S := by
  classical
  suffices ∀ s : Finset p.Bin, ∃ S, High p x S ∧ ∀ b ∈ s, High p x (off b) → off b ⊆ S from
    by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Deep.bot.high (by simp), by simp⟩
  | @insert b s _ ih =>
    obtain ⟨S, hS, hb⟩ := ih
    by_cases h : High p x (off b)
    · refine ⟨_, h.union hS, fun b' hb' h' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact Set.subset_union_left
      · exact (hb b' hb' h').trans Set.subset_union_right
    · refine ⟨S, hS, fun b' hb' h' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact (h h').elim
      · exact hb b' hb' h'

set_option maxRecDepth 10000 in
private theorem exists_rep (D : Depth q E) (i : ℕ) (x : Sig n E (ZMod q)) :
    ∃ y, Ready p D i x →
      l.Tight i y (l.zone i) ∧
      High p (lift D x - y) (l.strip i) ∧
      ∀ b : p.Bin, High p (lift D x) (off b) → High p y (off b) := by
  by_cases hx : Ready p D i x
  swap
  · exact ⟨0, fun h => (hx h).elim⟩
  obtain ⟨f, hf, hwall, hband⟩ := hx.profile
  obtain ⟨S, hS, hall⟩ := combine p (lift D x)
  obtain ⟨y, hy, hy'⟩ := split l (hf.sup hS) i
  refine ⟨y, fun _ => ⟨hy.mono fun P => ?_, hy'.high fun P hP => ?_, fun b hb => ?_⟩⟩
  · refine le_trans ?_ (add_le_add (le_max_left ..) le_rfl)
    rcases lt_or_ge (f P + max 0 (l.penalty i P)) (l.aff i P + p.zeta) with h | h
    · obtain ⟨ha, hP⟩ := locate hx.pos hx.le (hwall P) (hband P) h
      exact (ask_on hP).le.trans ha
    · exact ask_le.trans h
  · apply (le_max_of_le_right (strip_penalty hP)).trans
    exact le_add_of_nonneg_left (le_max_of_le_right cap_nonneg)
  · exact hy.high fun P hP =>
      (le_max_of_le_right (cap_on (hall b hb hP)).ge).trans
        (le_add_of_nonneg_right (le_max_left ..))

variable (D)

/- Local representative (term with a star in Lemma t:loc). -/
def rep (i : ℕ) (x : Sig n E (ZMod q)) : Vec D n :=
  (exists_rep l D i x).choose

/- Remainder of a signal at this degree. -/
def rem (i : ℕ) (x : Sig n E (ZMod q)) : Vec D n :=
  lift D x - l.rep D i x

variable {D}

namespace Ready

theorem tight (hx : Ready p D i x) : l.Tight i (l.rep D i x) (l.zone i) :=
  ((exists_rep l D i x).choose_spec hx).1

theorem rem_high (hx : Ready p D i x) : High p (l.rem D i x) (l.strip i) :=
  ((exists_rep l D i x).choose_spec hx).2.1

theorem high_off (hx : Ready p D i x) {b : p.Bin} (hoff : High p (lift D x) (off b)) :
    High p (l.rep D i x) (off b) :=
  ((exists_rep l D i x).choose_spec hx).2.2 b hoff

theorem rem_off (hx : Ready p D i x) {b : p.Bin} (hoff : High p (lift D x) (off b)) :
    High p (l.rem D i x) (off b) :=
  hoff.sub (hx.high_off l hoff)

/- Tighten possible shallowness using the genuine vector's high depth on
an exceptional set. Only high depth within the zone matters. -/
theorem tighten (hx : Ready p D i x) {S : Set Plane}
    (h : High p (lift D x) (l.zone i \ S)) : l.Tight i (l.rep D i x) (l.zone i ∩ S) := by
  have hr := (hx.rem_high l).restrict (show l.zone i \ S ⊆ l.strip i from
    Set.sdiff_subset.trans zone_strip)
  have hs : High p (l.rep D i x) (l.zone i \ S) := by
    simpa only [rem, sub_sub_cancel] using h.sub hr
  exact (hx.tight l).cut hs fun P hP hne =>
    ⟨⟨hP, fun hm => hne ⟨hP, hm⟩⟩, zone_paid hx.pos hx.le hP⟩

/- ## Linear relations -/

end Ready

structure Models (i : ℕ) (x : Sig n E (ZMod q)) (y : Vec D n) : Prop where
  tight : l.Tight i y (l.zone i)
  high : High p (lift D x - y) (l.zone i)

theorem Ready.models (hx : Ready p D i x) : l.Models i x (l.rep D i x) :=
  ⟨hx.tight l, (hx.rem_high l).restrict zone_strip⟩

variable {l} {y : Vec D n}

theorem Models.sub {x' : Sig n E (ZMod q)} {y' : Vec D n}
    (h : l.Models i x y) (h' : l.Models i x' y') : l.Models i (x - x') (y - y') := by
  refine ⟨h.tight.sub h'.tight, ?_⟩
  rw [map_sub, sub_sub_sub_comm]
  exact h.high.sub h'.high

theorem Models.sum {ι : Type*} {s : Finset ι} {x : ι → Sig n E (ZMod q)}
    {y : ι → Vec D n} (h : ∀ a ∈ s, l.Models i (x a) (y a)) :
    l.Models i (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  refine ⟨Tight.sum fun a ha => (h a ha).tight, ?_⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  exact Deep.sum fun a ha => (h a ha).high

/- In particular, linear relations transfer to congruences on representatives. -/
theorem Ready.cong (hx : Ready p D i x) (h : l.Models i x y) :
    l.Cong i (l.rep D i x) y := by
  refine (hx.tight l).patch h.tight (fun _ => zone_paid hx.pos hx.le) ?_
  simpa only [sub_sub_sub_cancel_left] using h.high.sub (hx.models l).high

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Zones.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

theorem zone_pos (hi : 1 ≤ i) (h : P ∈ l.zone i) : 0 < P 0 :=
  lt_of_lt_of_le zero_lt_one (zone_one hi h)

theorem zone_upper (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) : P 0 ≤ p.B ^ 2 := by
  have := (div_le_iff₀ (by positivity : 0 < (i : ℝ))).mp (zone_band h).2
  exact this.trans (by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
                           let aux1_1 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                               (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                               (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                           let aux1_2 : ℝ := @Rules.L true (p.B ^ 2);
                           let aux1_3 := (@Rules.npowLit true p.B 2 rfl).2;
                           let aux1_4 : ℝ := @Rules.Scale.K true 2 1;
                           let aux1_5 : ℝ := @Rules.Scale.K true 25 1;
                           let aux1_6 : ℝ := @Rules.Scale.K true 100 1;
                           let aux1_7 : ℝ := @Rules.Scale.K true 5 1;
                           let aux1_8 : ℝ := (100 * (↑q : ℝ) : ℝ);
                           let aux1_9 : ℝ := @Rules.L true aux1_8;
                           let aux1_10 := @chainSW ((0 : ℝ)) 2 (((↑q : ℝ) : ℝ)) aux1_1 (@Asym.natLe 2 q p.q_ge);
                           let aux1_11 := @Rules.Scale.left 100 (((↑q : ℝ) : ℝ)) false 100 1 (@Rules.Scale.nat 100);
                           let aux1_12 : ℝ := ((↑q : ℝ) * (↑i : ℝ) : ℝ);
                           let aux1_13 : ℝ := @Rules.L true aux1_12;
                           let aux1_14 : ℝ := @Rules.L true (((↑q : ℝ) : ℝ));
                           let aux1_15 : ℝ := @Rules.L true (((↑i : ℝ) : ℝ));
                           let aux1_16 := (((((@Rules.mul_rules true (((↑q : ℝ) : ℝ)) (((↑i : ℝ) : ℝ))).2).2).2).2).2;
                           let aux1_17 := @Asym.realNLe aux1_12 (p.B ^ 2) premise1;
                           let aux1_18 := @chainWS ((0 : ℝ)) (p.B ^ 2) aux1_12 ((@Rules.powEvenRules p.B 2
                               (@Rules.powEven 1)).1) aux1_17;
                           show False from by linarith only [(show (aux1_0 : ℝ) ≤
                               (@Rules.L true p.B) from @liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le
                               (@chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ)) aux1_1 (@Asym.natLe 2 p.k p.k_ge))),
                               (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                               (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                               (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                               (show (aux1_2 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_3.2.1),
                               (show (aux1_6 : ℝ) = ((2 * aux1_4) + aux1_5) from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl),
                               (show (aux1_4 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                               (show (aux1_5 : ℝ) = (2 * aux1_7) from @Rules.Scale.Kpower true 25 2 5 rfl),
                               (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_7) from
                               (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                               (show (aux1_9 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true aux1_8 p.B p.q_bound
                               (show (((0 : ℝ)) : ℝ) < aux1_8 from by linarith only [
                               (show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) : ℝ)) from aux1_10),
                               (show (aux1_8 : ℝ) = (100 * (((↑q : ℝ) : ℝ)))
                               from @Rules.Scale.linear aux1_8 (((↑q : ℝ) : ℝ)) false 100 0 aux1_11)])),
                               (show (aux1_13 : ℝ) = (aux1_14 + aux1_15) from aux1_16.2.2.2.2.2.1 aux1_18),
                               (show (aux1_9 : ℝ) = (aux1_14 + aux1_6) from
                               (@Rules.Scale.lift true aux1_8 (((↑q : ℝ) : ℝ)) false 100 1 aux1_11 rfl).1 aux1_10),
                               (show (aux1_15 : ℝ) ≤ aux1_0 from @liftLe true (((↑i : ℝ) : ℝ)) (((↑p.k : ℝ) : ℝ))
                               (@Asym.natLe i p.k hik) (@RealTerm.notLe (((↑i : ℝ) : ℝ)) ((0 : ℝ)) (@revLe
                               (@RealTerm.le (((↑i : ℝ) : ℝ)) ((0 : ℝ))) aux1_12 ((0 : ℝ)) (aux1_16.1
                               ((@Rules.nat_rules q).1)) aux1_18))), (show (aux1_2 : ℝ) < aux1_13
                               from @liftLt true (p.B ^ 2) aux1_12 aux1_17 (aux1_3.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B
                               (show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                               (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                               (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0
                               (@Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10)))]) p.B_ge)))])))

set_option maxRecDepth 10000 in
theorem zone_slope (hi : 1 ≤ i) (h : P ∈ l.zone i) : |slope P| < p.U := by
  have hp := zone_pos hi h
  rw [abs_lt, slope, lt_div_iff₀ hp, div_lt_iff₀ hp]
  exact ⟨lt_of_lt_of_le
    (mul_lt_mul_of_pos_right (neg_lt_neg (by exact (Classical.byContradiction
        (fun premise1 => let aux1_0 : ℝ := @Rules.L true (2 * p.B ^ 120);
                              let aux1_1 : ℝ := @Rules.L true (p.B ^ 120);
                              let aux1_2 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_3 := (@Rules.npowLit true p.B 120 rfl).2;
                              let aux1_4 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_5 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_4)];
                              let aux1_6 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_5 p.B_ge;
                              let aux1_7 : ℝ := @Rules.L true (p.B ^ 130);
                              let aux1_8 := (@Rules.npowLit true p.B 130 rfl).2;
                              let aux1_9 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_10 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_11 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_12 : ℝ := @Rules.Scale.K true 5 1;
                              show False from by linarith only [(show (aux1_0 : ℝ) = (aux1_1 + aux1_2) from
                                  (@Rules.Scale.lift true (2 * p.B ^ 120) (p.B ^ 120) false 2 1
                                  (@Rules.Scale.left 2 (p.B ^ 120) false 2 1 (@Rules.Scale.nat 2)) rfl).1 (aux1_3.1 aux1_6)),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_7 : ℝ) = (130 * (@Rules.L true p.B)) from aux1_8.2.1),
                                  (show (aux1_1 : ℝ) = (120 * (@Rules.L true p.B)) from aux1_3.2.1),
                                  (show (aux1_10 : ℝ) = aux1_9 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_4),
                                  (show (aux1_9 : ℝ) = ((4 * aux1_2) + aux1_11)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_2 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_11 : ℝ) = (4 * aux1_12) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_12) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_10 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_5),
                                  (show (aux1_7 : ℝ) ≤ aux1_0 from @liftLe true (p.B ^ 130) (2 * p.B ^ 120)
                                  (@Asym.realNLt (2 * p.B ^ 120) (p.B ^ 130) premise1) (aux1_8.1 aux1_6))])))) hp)
    h.2.1, h.2.2⟩

/- The horizontal fraction test. -/
theorem zone_ratio (hi : 1 ≤ i) (hP : P ∈ l.zone i) (hQ : Q ∈ l.zone 1) :
    |Q 0 / P 0 - 1 / i| ≤ p.chi := by
  have hp := zone_pos hi hP
  have hp' := zone_one hi hP
  have ht : |Q 0 - P 0 / i| ≤ 2 * p.w0 := by
    have hq : |Q 0 - l.t0| ≤ p.w0 := by simpa [dev] using hQ.1.le
    have hpp : |l.t0 - P 0 / i| ≤ p.w0 := by rw [abs_sub_comm]; exact hP.1.le
    rw [two_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add hq hpp)
  calc
    _ = |(Q 0 - P 0 / i) / P 0| := by congr 1; field_simp
    _ ≤ 2 * p.w0 := by
      rw [abs_div, abs_of_pos hp]
      exact (div_le_self (abs_nonneg _) hp').trans ht
    _ ≤ _ := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true ((p.B ^ 12)⁻¹);
                    let aux1_1 : ℝ := @Rules.L true (2 * (p.B ^ 15)⁻¹);
                    let aux1_2 := @Rules.inv_rules true (p.B ^ 12);
                    let aux1_3 := (@Rules.npowLit true p.B 12 rfl).2;
                    let aux1_4 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                    let aux1_5 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                        (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((10 ^ 4) : ℝ) = (10000 * 1)
                        from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_4)];
                    let aux1_6 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_5 p.B_ge;
                    let aux1_7 : ℝ := @Rules.L true (p.B ^ 12);
                    let aux1_8 : ℝ := @Rules.L true ((p.B ^ 15)⁻¹);
                    let aux1_9 : ℝ := @Rules.L true (p.B ^ 15);
                    let aux1_10 := @Rules.inv_rules true (p.B ^ 15);
                    let aux1_11 := (@Rules.npowLit true p.B 15 rfl).2;
                    let aux1_12 : ℝ := @Rules.Scale.K true 10000 1;
                    let aux1_13 : ℝ := @Rules.L true (10 ^ 4);
                    let aux1_14 : ℝ := @Rules.Scale.K true 2 1;
                    let aux1_15 : ℝ := @Rules.Scale.K true 625 1;
                    let aux1_16 : ℝ := @Rules.Scale.K true 5 1;
                    show False from by linarith only [(show (aux1_0 : ℝ) < aux1_1
                        from @liftLt true ((p.B ^ 12)⁻¹) (2 * (p.B ^ 15)⁻¹)
                        (@Asym.realNLe (2 * (p.B ^ 15)⁻¹) ((p.B ^ 12)⁻¹) premise1) (aux1_2.2.1 (aux1_3.1 aux1_6))),
                        (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1
                        from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                        (show (aux1_0 : ℝ) = (-aux1_7) from aux1_2.1), (show (aux1_7 : ℝ) = (12 *
                        (@Rules.L true p.B)) from aux1_3.2.1), (show (aux1_8 : ℝ) = (-aux1_9) from aux1_10.1),
                        (show (aux1_9 : ℝ) = (15 * (@Rules.L true p.B)) from aux1_11.2.1),
                        (show (aux1_13 : ℝ) = aux1_12 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_4),
                        (show (aux1_12 : ℝ) = ((4 * aux1_14) + aux1_15) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                        (show (aux1_14 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                        (show (aux1_15 : ℝ) = (4 * aux1_16) from @Rules.Scale.Kpower true 625 4 5 rfl),
                        (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_16) from
                        (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                        (show (aux1_13 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_5),
                        (show (aux1_1 : ℝ) = (aux1_8 + aux1_14) from (@Rules.Scale.lift true (2 * (p.B ^ 15)⁻¹)
                        ((p.B ^ 15)⁻¹) false 2 1 (@Rules.Scale.left 2 ((p.B ^ 15)⁻¹) false 2 1
                        (@Rules.Scale.nat 2)) rfl).1 (aux1_10.2.1 (aux1_11.1 aux1_6)))]))

theorem strip_of_pin (hP : P ∈ l.zone i)
    (h : |Q 0 / j - P 0 / i| ≤ (p.B ^ 8)⁻¹) : Q ∈ l.strip j := by
  apply le_trans (abs_sub_le _ (P 0 / i) _)
  exact le_trans (add_le_add h hP.1.le) (by exact (Classical.byContradiction
      (fun premise1 => let aux1_0 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_1 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
                              let aux1_2 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
                              let aux1_3 : ℝ := @Rules.L true (p.B ^ 3);
                              let aux1_4 : ℝ := @Rules.L true ((p.B ^ 3)⁻¹);
                              let aux1_5 := @Rules.inv_rules true (p.B ^ 3);
                              let aux1_6 : ℝ := @Rules.L true ((p.B ^ 8)⁻¹);
                              let aux1_7 : ℝ := @Rules.L true (p.B ^ 8);
                              let aux1_8 := (@Rules.npowLit true p.B 3 rfl).2;
                              let aux1_9 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_10 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_11 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_12 := @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_11;
                              let aux1_13 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_14 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_15 := @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl;
                              let aux1_16 := @Rules.Scale.K2 true;
                              let aux1_17 := @Rules.Scale.Kpower true 625 4 5 rfl;
                              let aux1_18 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_11)];
                              let aux1_19 := @liftLe true (10 ^ 4) p.B p.B_ge aux1_18;
                              let aux1_20 := aux1_5.2.1 (aux1_8.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_18 p.B_ge));
                              let aux1_21 : ℝ := (p.B ^ 8)⁻¹ + (p.B ^ 15)⁻¹;
                              let aux1_22 : ℝ := @Rules.L true ((p.B ^ 15)⁻¹);
                              let aux1_23 : ℝ := @Rules.L true (p.B ^ 15);
                              show False from by linarith only [(show ((594 *
                                  (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_2),
                                  (show (aux1_4 : ℝ) = (-aux1_3) from aux1_5.1),
                                  (show (aux1_6 : ℝ) = (-aux1_7) from (@Rules.inv_rules true (p.B ^ 8)).1),
                                  (show (aux1_3 : ℝ) = (3 * (@Rules.L true p.B)) from aux1_8.2.1),
                                  (show (aux1_7 : ℝ) = (8 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 8 rfl).2).2).1),
                                  (show (aux1_10 : ℝ) = aux1_9 from aux1_12),
                                  (show (aux1_9 : ℝ) = ((4 * aux1_13) + aux1_14) from aux1_15),
                                  (show (aux1_13 : ℝ) = (@Rules.L true 2) from aux1_16),
                                  (show (aux1_14 : ℝ) = (4 * aux1_0) from aux1_17),
                                  (show (aux1_10 : ℝ) ≤ (@Rules.L true p.B) from aux1_19),
                                  (show (aux1_4 : ℝ) ≤ (aux1_6 + (2 * (@Rules.L true 2)))
                                  from @Rules.compareLe true false false 0 2 ((p.B ^ 3)⁻¹) ((p.B ^ 8)⁻¹) aux1_20
                                  (show (((p.B ^ 3)⁻¹) : ℝ) ≤ (4 * ((p.B ^ 8)⁻¹)) from by linarith only [
                                  (show (((p.B ^ 3)⁻¹ * 2⁻¹) : ℝ) < aux1_21
                                  from @Asym.realNLe aux1_21 ((p.B ^ 3)⁻¹ / 2) premise1),
                                  (show ((2 * ((p.B ^ 3)⁻¹ * 2⁻¹)) : ℝ) = ((p.B ^ 3)⁻¹)
                                  from @Rules.Scale.linear ((p.B ^ 3)⁻¹ * 2⁻¹) ((p.B ^ 3)⁻¹) false 1 1
                                  (@Rules.Scale.right ((p.B ^ 3)⁻¹) 2⁻¹ false 1 2 (@Rules.Scale.inv 2 false 2 1
                                  (@Rules.Scale.nat 2)))), (show (aux1_21 : ℝ) = (((p.B ^ 8)⁻¹) + ((p.B ^ 15)⁻¹))
                                  from @Rules.add_rule ((p.B ^ 8)⁻¹) ((p.B ^ 15)⁻¹)),
                                  (show ((4 * ((p.B ^ 15)⁻¹)) : ℝ) < ((p.B ^ 3)⁻¹)
                                  from @RealTerm.notLe ((p.B ^ 3)⁻¹) (4 * ((p.B ^ 15)⁻¹)) (@revLe
                                  (@RealTerm.le ((p.B ^ 3)⁻¹) (4 * ((p.B ^ 15)⁻¹))) aux1_4 (aux1_22 + (2 * (@Rules.L true 2)))
                                  (@Rules.compareLe true false false 0 2 ((p.B ^ 3)⁻¹) ((p.B ^ 15)⁻¹) aux1_20)
                                  (show ((aux1_22 + (2 * (@Rules.L true 2))) : ℝ) < aux1_4 from by linarith only [
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_0) from aux1_1),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux1_2),
                                  (show (aux1_4 : ℝ) = (-aux1_3) from aux1_5.1),
                                  (show (aux1_22 : ℝ) = (-aux1_23) from (@Rules.inv_rules true (p.B ^ 15)).1),
                                  (show (aux1_3 : ℝ) = (3 * (@Rules.L true p.B)) from aux1_8.2.1),
                                  (show (aux1_23 : ℝ) = (15 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 15 rfl).2).2).1), (show (aux1_10 : ℝ) = aux1_9 from aux1_12),
                                  (show (aux1_9 : ℝ) = ((4 * aux1_13) + aux1_14) from aux1_15),
                                  (show (aux1_13 : ℝ) = (@Rules.L true 2) from aux1_16),
                                  (show (aux1_14 : ℝ) = (4 * aux1_0) from aux1_17),
                                  (show (aux1_10 : ℝ) ≤ (@Rules.L true p.B) from aux1_19)])))]))])))

/- Part of the target region where this particular tangent makes contact. -/
def contact (l : Tangent p p.psi) : Set Plane :=
  {P ∈ p.boostRegion | l.A * (P 0 / p.k) + l.C = p.psi (P 0 / p.k)}

theorem cover (p : Params q) :
    ∃ S : Finset (Tangent p p.psi), ∀ P ∈ p.boostRegion, ∃ l ∈ S, P ∈ l.contact := by
  obtain ⟨S, hS⟩ := p.psi_cover.2
  refine ⟨S, fun P hP => ?_⟩
  obtain ⟨l, hl, h⟩ := hS _ hP.1
  exact ⟨l, hl, hP, h⟩

set_option maxRecDepth 10000 in
theorem contact_zone : l.contact ⊆ l.zone p.k := by
  rintro P ⟨⟨⟨hl, hu⟩, hs⟩, he⟩
  have hin : P 0 / p.k ∈ Set.Icc 1 (q : ℝ) :=
    ⟨by linarith [p.eta_pos], by linarith [p.eta_pos]⟩
  have hp : 0 < P 0 := lt_of_lt_of_le zero_lt_one (hz_one p.k_pos hin.1)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    linarith [l.gap _ hin h, p.zeta_pos]
  · rw [← le_div_iff₀ hp]
    exact le_trans (by linarith [p.T_pos]) hs.1
  · rw [← div_lt_iff₀ hp]
    exact hs.2.trans_lt (by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (p.B ^ 130);
                              let aux1_1 : ℝ := @Rules.L true (p.B ^ 120);
                              let aux1_2 := (@Rules.npowLit true p.B 130 rfl).2;
                              let aux1_3 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_4 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_3)];
                              let aux1_5 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_6 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_7 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_8 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_9 : ℝ := @Rules.Scale.K true 5 1;
                              show False from by linarith only [(show (aux1_0 : ℝ) ≤ aux1_1
                                  from @liftLe true (p.B ^ 130) (p.B ^ 120)
                                  (@Asym.realNLt (p.B ^ 120) (p.B ^ 130) premise1) (aux1_2.1
                                  (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_4 p.B_ge))),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_0 : ℝ) = (130 * (@Rules.L true p.B)) from aux1_2.2.1),
                                  (show (aux1_1 : ℝ) = (120 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 120 rfl).2).2).1),
                                  (show (aux1_6 : ℝ) = aux1_5 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_3),
                                  (show (aux1_5 : ℝ) = ((4 * aux1_7) + aux1_8)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_7 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_8 : ℝ) = (4 * aux1_9) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_9) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_6 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_4)])))

theorem contact_strip_unit (h : P ∈ l.contact) : (p.k : ℝ)⁻¹ • P ∈ l.strip 1 := by
  have hs := zone_strip (contact_zone h)
  change |P 0 / p.k - l.t0| ≤ _ at hs
  simpa [strip, dev, div_eq_inv_mul] using hs

/- Unscaled aspiration on the target. -/
def goal (p : Params q) (P : Plane) : ℝ := (1 + p.sigma) * p.k * p.psi (P 0 / p.k)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 10000 in
theorem goal_bound (h : P ∈ l.contact) : goal p P ≤ l.aff p.k P + p.zeta := by
  rw [slope_decomp p.k_pos, h.2]
  have hZ := contact_zone h
  have hx := zone_upper p.k_pos le_rfl hZ
  have hy : P 1 ≤ p.T * P 0 :=
    (div_le_iff₀ (zone_pos p.k_pos hZ)).mp h.1.2.2
  have hz : p.psi (P 0 / p.k) ≤ q := p.psi_cover.1 _ (zone_band hZ)
  have hsum :
      p.sigma * p.k * p.psi (P 0 / p.k) +
        p.kappa * (2 * p.T * P 0 + P 1) ≤ p.zeta := by
    exact (Classical.byContradiction (fun premise1 => @splitGuard (((p.B ^ 45)⁻¹ * (↑p.k : ℝ) * p.psi (P.ofLp 0 /
        (↑p.k : ℝ)) : ℝ)) ((0 : ℝ)) (fun premise2 => let aux2_0 : ℝ := @Rules.L true (P.ofLp 0);
        let aux2_1 : ℝ := @Rules.L true (p.B ^ 2);
        let aux2_2 : ℝ := p.B ^ 120 * P.ofLp 0;
        let aux2_3 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
        let aux2_4 : ℝ := @Rules.L true (p.B ^ 40);
        let aux2_5 : ℝ := @Rules.L true ((p.B ^ 40)⁻¹);
        let aux2_6 := @Rules.inv_rules true (p.B ^ 40);
        let aux2_7 : ℝ := @Rules.L true (p.B ^ 120);
        let aux2_8 := (@Rules.npowLit true p.B 120 rfl).2;
        let aux2_9 := (@Rules.npowLit true p.B 40 rfl).2;
        let aux2_10 : ℝ := 2 * p.B ^ 120 * P.ofLp 0 + P.ofLp 1;
        let aux2_11 : ℝ := 2 * p.B ^ 120 * P.ofLp 0;
        let aux2_12 := @Rules.add_rule aux2_11 (P.ofLp 1);
        let aux2_13 : ℝ := @Rules.L true ((p.B ^ 45)⁻¹);
        let aux2_14 : ℝ := @Rules.L true (p.B ^ 45);
        let aux2_15 := @Rules.inv_rules true (p.B ^ 45);
        let aux2_16 : ℝ := @Rules.L true ((p.B ^ 120)⁻¹);
        let aux2_17 := @Rules.inv_rules true (p.B ^ 120);
        let aux2_18 := (@Rules.npowLit true p.B 45 rfl).2;
        let aux2_19 : ℝ := @Rules.Scale.K true 2 1;
        let aux2_20 := @Rules.Scale.K2 true;
        let aux2_21 : ℝ := P.ofLp 0 * (2 * p.B ^ 120 * 1);
        let aux2_22 := @Monomial.Proof.single (P.ofLp 0);
        let aux2_23 := @Monomial.Proof.single (2 * p.B ^ 120);
        let aux2_24 : ℝ := P.ofLp 0 * (p.B ^ 120 * 1);
        let aux2_25 := @Monomial.Proof.single (p.B ^ 120);
        let aux2_26 := @Rules.Scale.left 2 (p.B ^ 120) false 2 1 (@Rules.Scale.nat 2);
        let aux2_27 := @Rules.Scale.linear (2 * p.B ^ 120) (p.B ^ 120) false 2 0 aux2_26;
        let aux2_28 := @Monomial.Proof.dist (P.ofLp 0) (2 * p.B ^ 120) (2 * (p.B ^ 120)) aux2_11 (2 * aux2_2)
            (@Monomial.Proof.join (P.ofLp 0 * (2 * p.B ^ 120)) aux2_11 aux2_21
            (@Monomial.Proof.merge (P.ofLp 0) (2 * p.B ^ 120) (P.ofLp 0 * 1) (2 * p.B ^ 120 * 1) aux2_21 aux2_22 aux2_23
            (@Monomial.Proof.takeL (P.ofLp 0) 1 (2 * p.B ^ 120 * 1) (2 * p.B ^ 120 * 1)
            (@Monomial.Proof.left (2 * p.B ^ 120 * 1)))) (@Monomial.Proof.merge (2 * p.B ^ 120) (P.ofLp 0) (2 * p.B ^ 120 * 1)
            (P.ofLp 0 * 1) aux2_21 aux2_23 aux2_22 (@Monomial.Proof.takeR (P.ofLp 0) (2 * p.B ^ 120 * 1) 1 (2 * p.B ^ 120 * 1)
            (@Monomial.Proof.right (2 * p.B ^ 120 * 1))))) (@Monomial.Proof.scale (P.ofLp 0) 2 (p.B ^ 120) aux2_2
            (@Monomial.Proof.join (P.ofLp 0 * p.B ^ 120) aux2_2 aux2_24 (@Monomial.Proof.merge (P.ofLp 0) (p.B ^ 120)
            (P.ofLp 0 * 1) (p.B ^ 120 * 1) aux2_24 aux2_22 aux2_25 (@Monomial.Proof.takeL (P.ofLp 0) 1 (p.B ^ 120 * 1)
            (p.B ^ 120 * 1) (@Monomial.Proof.left (p.B ^ 120 * 1)))) (@Monomial.Proof.merge (p.B ^ 120) (P.ofLp 0) (p.B ^ 120 * 1)
            (P.ofLp 0 * 1) aux2_24 aux2_25 aux2_22 (@Monomial.Proof.takeR (P.ofLp 0) (p.B ^ 120 * 1) 1 (p.B ^ 120 * 1)
            (@Monomial.Proof.right (p.B ^ 120 * 1)))))) aux2_27;
        let aux2_29 : ℝ := @Rules.Scale.K true 10000 1;
        let aux2_30 : ℝ := @Rules.L true (10 ^ 4);
        let aux2_31 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
        let aux2_32 := @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux2_31;
        let aux2_33 : ℝ := @Rules.Scale.K true 625 1;
        let aux2_34 := @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl;
        let aux2_35 : ℝ := @Rules.Scale.K true 5 1;
        let aux2_36 := @Rules.Scale.Kpower true 625 4 5 rfl;
        let aux2_37 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
        let aux2_38 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux2_31)];
        let aux2_39 := @liftLe true (10 ^ 4) p.B p.B_ge aux2_38;
        let aux2_40 : ℝ := ((p.B ^ 45)⁻¹ * (↑p.k : ℝ) * p.psi (P.ofLp 0 / (↑p.k : ℝ)) + (p.B ^ 45)⁻¹ / p.B ^ 120 *
            (2 * p.B ^ 120 * P.ofLp 0 + P.ofLp 1) : ℝ);
        let aux2_41 : ℝ := @Rules.L true aux2_40;
        let aux2_42 := @Asym.realNLe aux2_40 ((p.B ^ 40)⁻¹) premise1;
        let aux2_43 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux2_38 p.B_ge;
        let aux2_44 := @liftLt true ((p.B ^ 40)⁻¹) aux2_40 aux2_42 (aux2_6.2.1 (aux2_9.1 aux2_43));
        let aux2_45 : ℝ := (p.B ^ 45)⁻¹ * (p.B ^ 120)⁻¹;
        let aux2_46 : ℝ := @Rules.L true aux2_45;
        let aux2_47 := @Rules.mul_rules true ((p.B ^ 45)⁻¹) ((p.B ^ 120)⁻¹);
        let aux2_48 := aux2_47.1 (aux2_15.2.1 (aux2_18.1 aux2_43)) (aux2_17.2.1 (aux2_8.1 aux2_43));
        let aux2_49 := aux2_47.2.2.2.2.2.2.2.2.2.2.1 aux2_48;
        let aux2_50 : ℝ := (p.B ^ 45)⁻¹ / p.B ^ 120 * (2 * p.B ^ 120 * P.ofLp 0 + P.ofLp 1);
        let aux2_51 : ℝ := @Rules.L true aux2_50;
        let aux2_52 : ℝ := @Rules.L true aux2_10;
        let aux2_53 := (@Rules.mul_rules true ((p.B ^ 45)⁻¹ / p.B ^ 120) aux2_10).2;
        let aux2_54 : ℝ := ((p.B ^ 45)⁻¹ * (↑p.k : ℝ) * p.psi (P.ofLp 0 / (↑p.k : ℝ)) : ℝ);
        let aux2_55 := @chainWS ((0 : ℝ)) ((p.B ^ 40)⁻¹) aux2_40 (aux2_6.2.2.2.1 ((@Rules.powEvenRules p.B 40
            (@Rules.powEven 20)).1)) aux2_42;
        let aux2_56 := @Rules.add_rule aux2_54 aux2_50;
        let aux2_57 := show (((0 : ℝ)) : ℝ) < aux2_50 from by linarith only [(show (aux2_54 : ℝ) ≤ ((0 : ℝ)) from premise2),
            (show (((0 : ℝ)) : ℝ) < aux2_40 from aux2_55), (show (aux2_40 : ℝ) = (aux2_54 + aux2_50) from aux2_56)];
        let aux2_58 := aux2_53.2.2.2.2.2.2.2.2.2.1 aux2_57;
        let aux2_59 := ((@Rules.log_rules true aux2_10).2).1 (@RealTerm.notLt aux2_10 ((0 : ℝ)) (@revLt
            (@RealTerm.lt aux2_10 ((0 : ℝ))) aux2_50 ((0 : ℝ)) (aux2_53.1 aux2_48) (@RealTerm.weaken ((0 : ℝ)) aux2_50 aux2_57)));
        let aux2_60 := @Rules.compareLe true false false 0 0 aux2_40 aux2_50 aux2_55
            (show (aux2_40 : ℝ) ≤ aux2_50 from by linarith only [(show (aux2_40 : ℝ) = (aux2_54 + aux2_50) from aux2_56),
            (show (aux2_54 : ℝ) ≤ ((0 : ℝ)) from premise2)]);
        let aux2_61 : ℝ := @Rules.L true (2 * p.B ^ 120);
        let aux2_62 := (@Rules.Scale.lift true (2 * p.B ^ 120) (p.B ^ 120) false 2 1 aux2_26 rfl).1 (aux2_8.1 aux2_43);
        let aux2_63 : ℝ := @Rules.L true aux2_11;
        let aux2_64 := @chainWW 1 (@Rules.L true 2) aux2_19 (@RealTerm.eqGe (@Rules.L true 2) 1 aux2_3) (@RealTerm.eqGe aux2_19
            (@Rules.L true 2) aux2_20);
        show False from by
            have normalize0 := (show (aux2_52 : ℝ) ≤ (aux2_63 + ((↑(1 : ℕ) : ℝ) *
                (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 aux2_10 aux2_11 (@RealTerm.notLe aux2_10 ((0 : ℝ))
                (@revLe (@RealTerm.le aux2_10 ((0 : ℝ))) aux2_50 ((0 : ℝ)) (aux2_53.2.2.2.2.1
                (@RealTerm.weaken ((0 : ℝ)) aux2_45 aux2_48)) aux2_57)) (show (aux2_10 : ℝ) ≤ (2 * aux2_11) from by linarith only [
                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((P.ofLp 1) : ℝ) ≤ aux2_2 from hy),
                (show ((@Rules.L true 2) : ℝ) = 1 from aux2_3), (show (aux2_5 : ℝ) = (-aux2_4) from aux2_6.1),
                (show (aux2_7 : ℝ) = (120 * (@Rules.L true p.B)) from aux2_8.2.1),
                (show (aux2_4 : ℝ) = (40 * (@Rules.L true p.B)) from aux2_9.2.1),
                (show (aux2_10 : ℝ) = (aux2_11 + (P.ofLp 1)) from aux2_12), (show (aux2_13 : ℝ) = (-aux2_14) from aux2_15.1),
                (show (aux2_16 : ℝ) = (-aux2_7) from aux2_17.1), (show (aux2_14 : ℝ) = (45 *
                (@Rules.L true p.B)) from aux2_18.2.1), (show (aux2_19 : ℝ) = (@Rules.L true 2) from aux2_20),
                (show (aux2_11 : ℝ) = (2 * aux2_2) from aux2_28), (show (aux2_30 : ℝ) = aux2_29 from aux2_32),
                (show (aux2_29 : ℝ) = ((4 * aux2_19) + aux2_33) from aux2_34), (show (aux2_33 : ℝ) = (4 * aux2_35) from aux2_36),
                (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_35) from aux2_37),
                (show (aux2_30 : ℝ) ≤ (@Rules.L true p.B) from aux2_39), (show (aux2_5 : ℝ) < aux2_41 from aux2_44),
                (show (aux2_46 : ℝ) = (aux2_13 + aux2_16) from aux2_49), (show (aux2_51 : ℝ) = (aux2_46 + aux2_52) from aux2_58),
                (show ((65536 * aux2_52) : ℝ) < (aux2_10 + (1048576 * 1)) from aux2_59),
                (show (aux2_41 : ℝ) ≤ aux2_51 from aux2_60)]))
            simp only [Nat.cast_zero, Nat.cast_one] at normalize0
            linarith only [(show (aux2_0 : ℝ) ≤ aux2_1 from @liftLe true (P.ofLp 0) (p.B ^ 2) hx
                (@RealTerm.notLe (P.ofLp 0) ((0 : ℝ)) (@revLe (@RealTerm.le (P.ofLp 0) ((0 : ℝ))) aux2_2 ((0 : ℝ))
                (((((((@Rules.mul_rules true (p.B ^ 120) (P.ofLp 0)).2).2).2).2).2).1 ((@Rules.powEvenRules p.B 120
                (@Rules.powEven 60)).1)) (show (((0 : ℝ)) : ℝ) < aux2_2 from by linarith only [
                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((P.ofLp 1) : ℝ) ≤ aux2_2 from hy),
                (show ((@Rules.L true 2) : ℝ) = 1 from aux2_3), (show (aux2_5 : ℝ) = (-aux2_4) from aux2_6.1),
                (show (aux2_7 : ℝ) = (120 * (@Rules.L true p.B)) from aux2_8.2.1),
                (show (aux2_4 : ℝ) = (40 * (@Rules.L true p.B)) from aux2_9.2.1),
                (show (aux2_10 : ℝ) = (aux2_11 + (P.ofLp 1)) from aux2_12), (show (aux2_13 : ℝ) = (-aux2_14) from aux2_15.1),
                (show (aux2_16 : ℝ) = (-aux2_7) from aux2_17.1), (show (aux2_14 : ℝ) = (45 *
                (@Rules.L true p.B)) from aux2_18.2.1), (show (aux2_19 : ℝ) = (@Rules.L true 2) from aux2_20),
                (show (aux2_11 : ℝ) = (2 * aux2_2) from aux2_28), (show (aux2_30 : ℝ) = aux2_29 from aux2_32),
                (show (aux2_29 : ℝ) = ((4 * aux2_19) + aux2_33) from aux2_34), (show (aux2_33 : ℝ) = (4 * aux2_35) from aux2_36),
                (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_35) from aux2_37),
                (show (aux2_30 : ℝ) ≤ (@Rules.L true p.B) from aux2_39), (show (aux2_5 : ℝ) < aux2_41 from aux2_44),
                (show (aux2_46 : ℝ) = (aux2_13 + aux2_16) from aux2_49), (show (aux2_51 : ℝ) = (aux2_46 + aux2_52) from aux2_58),
                (show ((65536 * aux2_52) : ℝ) < (aux2_10 + (1048576 * 1)) from aux2_59),
                (show (aux2_41 : ℝ) ≤ aux2_51 from aux2_60)])))), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                (show ((@Rules.L true 2) : ℝ) = 1 from aux2_3), (show (aux2_1 : ℝ) = (2 *
                (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 2 rfl).2).2).1),
                (show (aux2_5 : ℝ) = (-aux2_4) from aux2_6.1), (show (aux2_4 : ℝ) = (40 * (@Rules.L true p.B)) from aux2_9.2.1),
                (show (aux2_13 : ℝ) = (-aux2_14) from aux2_15.1), (show (aux2_16 : ℝ) = (-aux2_7) from aux2_17.1),
                (show (aux2_14 : ℝ) = (45 * (@Rules.L true p.B)) from aux2_18.2.1),
                (show (aux2_19 : ℝ) = (@Rules.L true 2) from aux2_20), (show (aux2_30 : ℝ) = aux2_29 from aux2_32),
                (show (aux2_29 : ℝ) = ((4 * aux2_19) + aux2_33) from aux2_34), (show (aux2_33 : ℝ) = (4 * aux2_35) from aux2_36),
                (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_35) from aux2_37),
                (show (aux2_30 : ℝ) ≤ (@Rules.L true p.B) from aux2_39), (show (aux2_61 : ℝ) = (aux2_7 + aux2_19) from aux2_62),
                (show (aux2_5 : ℝ) < aux2_41 from aux2_44), (show (aux2_46 : ℝ) = (aux2_13 + aux2_16) from aux2_49),
                (show (aux2_63 : ℝ) ≤ (aux2_61 + aux2_0) from (@Rules.weak_mul_rules true (2 * p.B ^ 120) (P.ofLp 0)).2
                (show (1 : ℝ) ≤ (2 * p.B ^ 120) from by linarith only [(show ((18446744073709551616 * 1) : ℝ) <
                (2 * p.B ^ 120) from @RealTerm.notLe (2 * p.B ^ 120) (18446744073709551616 * 1) (@revLe
                (@RealTerm.le (2 * p.B ^ 120) (18446744073709551616 * 1)) aux2_61 ((@Rules.L true 1) + (64 * (@Rules.L true 2)))
                (@Rules.compareLe true false false 0 64 (2 * p.B ^ 120) 1 (show (((0 : ℝ)) : ℝ) < (2 * p.B ^ 120)
                from by linarith only [(show (((0 : ℝ)) : ℝ) < (p.B ^ 120) from aux2_8.1 aux2_43),
                (show ((2 * p.B ^ 120) : ℝ) = (2 * (p.B ^ 120)) from aux2_27)]))
                (show (((@Rules.L true 1) + (64 * (@Rules.L true 2))) : ℝ) < aux2_61 from by linarith only [
                (show ((@Rules.L true 1) : ℝ) ≤ ((0 : ℝ)) from @RealTerm.eqLe (@Rules.L true 1) ((0 : ℝ))
                (@Rules.log_one_rule true)), (show ((@Rules.L true 2) : ℝ) ≤ 1 from @RealTerm.eqLe (@Rules.L true 2) 1 aux2_3),
                (show ((6379 * 1) : ℝ) ≤ (4 * aux2_61) from by linarith only [(show ((6375 * 1) : ℝ) ≤ (4 * aux2_7)
                from by linarith only [(show ((425 * 1) : ℝ) ≤ (32 * (@Rules.L true p.B)) from by linarith only [
                (show ((425 * 1) : ℝ) ≤ (32 * aux2_30) from by linarith only [(show ((425 * 1) : ℝ) ≤ (32 * aux2_29)
                from by linarith only [(show (1 : ℝ) ≤ aux2_19 from aux2_64),
                (show ((297 * 1) : ℝ) ≤ (32 * aux2_33) from by linarith only [(show ((297 * 1) : ℝ) ≤ (128 * aux2_35)
                from by linarith only [(show (1 : ℝ) ≤ (@Rules.L true 2) from @RealTerm.eqGe (@Rules.L true 2) 1 aux2_3),
                (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_35) from aux2_37)]),
                (show (aux2_33 : ℝ) = (4 * aux2_35) from aux2_36)]), (show (aux2_29 : ℝ) = ((4 * aux2_19) + aux2_33)
                from aux2_34)]), (show (aux2_30 : ℝ) = aux2_29 from aux2_32)]),
                (show (aux2_30 : ℝ) ≤ (@Rules.L true p.B) from aux2_39)]), (show (aux2_7 : ℝ) = (120 *
                (@Rules.L true p.B)) from aux2_8.2.1)]), (show (1 : ℝ) ≤ aux2_19 from aux2_64),
                (show (aux2_61 : ℝ) = (aux2_7 + aux2_19) from aux2_62)]), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)]))),
                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule)])), (show (aux2_51 : ℝ) = (aux2_46 + aux2_52) from aux2_58),
                (show (aux2_41 : ℝ) ≤ aux2_51 from aux2_60), normalize0]) (fun premise2
                => let aux2_0 : ℝ := @Rules.L true (P.ofLp 0);
        let aux2_1 : ℝ := @Rules.L true (p.B ^ 2);
        let aux2_2 : ℝ := p.B ^ 120 * P.ofLp 0;
        let aux2_3 := @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo;
        let aux2_4 : ℝ := @Rules.L true (p.B ^ 40);
        let aux2_5 : ℝ := @Rules.L true ((p.B ^ 40)⁻¹);
        let aux2_6 := @Rules.inv_rules true (p.B ^ 40);
        let aux2_7 : ℝ := @Rules.L true (p.B ^ 120);
        let aux2_8 := (@Rules.npowLit true p.B 120 rfl).2;
        let aux2_9 := (@Rules.npowLit true p.B 40 rfl).2;
        let aux2_10 : ℝ := 2 * p.B ^ 120 * P.ofLp 0 + P.ofLp 1;
        let aux2_11 : ℝ := 2 * p.B ^ 120 * P.ofLp 0;
        let aux2_12 := @Rules.add_rule aux2_11 (P.ofLp 1);
        let aux2_13 : ℝ := @Rules.L true ((p.B ^ 45)⁻¹);
        let aux2_14 : ℝ := @Rules.L true (p.B ^ 45);
        let aux2_15 := @Rules.inv_rules true (p.B ^ 45);
        let aux2_16 : ℝ := @Rules.L true ((p.B ^ 120)⁻¹);
        let aux2_17 := @Rules.inv_rules true (p.B ^ 120);
        let aux2_18 := (@Rules.npowLit true p.B 45 rfl).2;
        let aux2_19 : ℝ := @Rules.Scale.K true 2 1;
        let aux2_20 := @Rules.Scale.K2 true;
        let aux2_21 : ℝ := P.ofLp 0 * (2 * p.B ^ 120 * 1);
        let aux2_22 := @Monomial.Proof.single (P.ofLp 0);
        let aux2_23 := @Monomial.Proof.single (2 * p.B ^ 120);
        let aux2_24 : ℝ := P.ofLp 0 * (p.B ^ 120 * 1);
        let aux2_25 := @Monomial.Proof.single (p.B ^ 120);
        let aux2_26 := @Rules.Scale.left 2 (p.B ^ 120) false 2 1 (@Rules.Scale.nat 2);
        let aux2_27 := @Monomial.Proof.dist (P.ofLp 0) (2 * p.B ^ 120) (2 * (p.B ^ 120)) aux2_11 (2 * aux2_2)
            (@Monomial.Proof.join (P.ofLp 0 * (2 * p.B ^ 120)) aux2_11 aux2_21
            (@Monomial.Proof.merge (P.ofLp 0) (2 * p.B ^ 120) (P.ofLp 0 * 1) (2 * p.B ^ 120 * 1) aux2_21 aux2_22 aux2_23
            (@Monomial.Proof.takeL (P.ofLp 0) 1 (2 * p.B ^ 120 * 1) (2 * p.B ^ 120 * 1)
            (@Monomial.Proof.left (2 * p.B ^ 120 * 1)))) (@Monomial.Proof.merge (2 * p.B ^ 120) (P.ofLp 0) (2 * p.B ^ 120 * 1)
            (P.ofLp 0 * 1) aux2_21 aux2_23 aux2_22 (@Monomial.Proof.takeR (P.ofLp 0) (2 * p.B ^ 120 * 1) 1 (2 * p.B ^ 120 * 1)
            (@Monomial.Proof.right (2 * p.B ^ 120 * 1))))) (@Monomial.Proof.scale (P.ofLp 0) 2 (p.B ^ 120) aux2_2
            (@Monomial.Proof.join (P.ofLp 0 * p.B ^ 120) aux2_2 aux2_24 (@Monomial.Proof.merge (P.ofLp 0) (p.B ^ 120)
            (P.ofLp 0 * 1) (p.B ^ 120 * 1) aux2_24 aux2_22 aux2_25 (@Monomial.Proof.takeL (P.ofLp 0) 1 (p.B ^ 120 * 1)
            (p.B ^ 120 * 1) (@Monomial.Proof.left (p.B ^ 120 * 1)))) (@Monomial.Proof.merge (p.B ^ 120) (P.ofLp 0) (p.B ^ 120 * 1)
            (P.ofLp 0 * 1) aux2_24 aux2_25 aux2_22 (@Monomial.Proof.takeR (P.ofLp 0) (p.B ^ 120 * 1) 1 (p.B ^ 120 * 1)
            (@Monomial.Proof.right (p.B ^ 120 * 1)))))) (@Rules.Scale.linear (2 * p.B ^ 120) (p.B ^ 120) false 2 0 aux2_26);
        let aux2_28 : ℝ := @Rules.Scale.K true 10000 1;
        let aux2_29 : ℝ := @Rules.L true (10 ^ 4);
        let aux2_30 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
        let aux2_31 := @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux2_30;
        let aux2_32 : ℝ := @Rules.Scale.K true 625 1;
        let aux2_33 := @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl;
        let aux2_34 : ℝ := @Rules.Scale.K true 5 1;
        let aux2_35 := @Rules.Scale.Kpower true 625 4 5 rfl;
        let aux2_36 := (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1;
        let aux2_37 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux2_30)];
        let aux2_38 := @liftLe true (10 ^ 4) p.B p.B_ge aux2_37;
        let aux2_39 : ℝ := ((p.B ^ 45)⁻¹ * (↑p.k : ℝ) * p.psi (P.ofLp 0 / (↑p.k : ℝ)) + (p.B ^ 45)⁻¹ / p.B ^ 120 *
            (2 * p.B ^ 120 * P.ofLp 0 + P.ofLp 1) : ℝ);
        let aux2_40 : ℝ := @Rules.L true aux2_39;
        let aux2_41 := @Asym.realNLe aux2_39 ((p.B ^ 40)⁻¹) premise1;
        let aux2_42 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux2_37 p.B_ge;
        let aux2_43 := aux2_6.2.1 (aux2_9.1 aux2_42);
        let aux2_44 := @liftLt true ((p.B ^ 40)⁻¹) aux2_39 aux2_41 aux2_43;
        let aux2_45 : ℝ := (p.B ^ 45)⁻¹ * (p.B ^ 120)⁻¹;
        let aux2_46 : ℝ := @Rules.L true aux2_45;
        let aux2_47 := @Rules.mul_rules true ((p.B ^ 45)⁻¹) ((p.B ^ 120)⁻¹);
        let aux2_48 := aux2_15.2.1 (aux2_18.1 aux2_42);
        let aux2_49 := aux2_47.1 aux2_48 (aux2_17.2.1 (aux2_8.1 aux2_42));
        let aux2_50 := aux2_47.2.2.2.2.2.2.2.2.2.2.1 aux2_49;
        let aux2_51 : ℝ := (p.B ^ 45)⁻¹ / p.B ^ 120 * (2 * p.B ^ 120 * P.ofLp 0 + P.ofLp 1);
        let aux2_52 : ℝ := @Rules.L true aux2_51;
        let aux2_53 : ℝ := @Rules.L true aux2_10;
        let aux2_54 := (((((@Rules.mul_rules true ((p.B ^ 45)⁻¹ / p.B ^ 120) aux2_10).2).2).2).2).2;
        let aux2_55 : ℝ := ((p.B ^ 45)⁻¹ * (↑p.k : ℝ) * p.psi (P.ofLp 0 / (↑p.k : ℝ)) : ℝ);
        let aux2_56 := @Rules.add_rule aux2_55 aux2_51;
        let aux2_57 : ℝ := @Rules.L true aux2_55;
        let aux2_58 : ℝ := @Rules.Scale.K true 25 1;
        let aux2_59 : ℝ := @Rules.Scale.K true 100 1;
        let aux2_60 : ℝ := @Rules.L true (((↑p.k : ℝ) : ℝ));
        let aux2_61 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
            (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
        let aux2_62 := @chainSW ((0 : ℝ)) 2 (((↑p.k : ℝ) : ℝ)) aux2_61 (@Asym.natLe 2 p.k p.k_ge);
        let aux2_63 : ℝ := (100 * (↑q : ℝ) : ℝ);
        let aux2_64 : ℝ := @Rules.L true aux2_63;
        let aux2_65 := @chainSW ((0 : ℝ)) 2 (((↑q : ℝ) : ℝ)) aux2_61 (@Asym.natLe 2 q p.q_ge);
        let aux2_66 := @Rules.Scale.left 100 (((↑q : ℝ) : ℝ)) false 100 1 (@Rules.Scale.nat 100);
        let aux2_67 : ℝ := @Rules.L true (((↑q : ℝ) : ℝ));
        let aux2_68 : ℝ := ((p.B ^ 45)⁻¹ * (↑p.k : ℝ) : ℝ);
        let aux2_69 : ℝ := @Rules.L true aux2_68;
        let aux2_70 := @Rules.mul_rules true ((p.B ^ 45)⁻¹) (((↑p.k : ℝ) : ℝ));
        let aux2_71 := aux2_70.1 aux2_48 aux2_62;
        let aux2_72 : ℝ := (p.psi (P.ofLp 0 / (↑p.k : ℝ)) : ℝ);
        let aux2_73 : ℝ := @Rules.L true aux2_72;
        let aux2_74 := (((((@Rules.mul_rules true aux2_68 aux2_72).2).2).2).2).2;
        let aux2_75 := show (((0 : ℝ)) : ℝ) < aux2_51 from by linarith only [(show (((p.B ^ 40)⁻¹) : ℝ) < aux2_39 from aux2_41),
            (show (aux2_39 : ℝ) = (aux2_55 + aux2_51) from aux2_56), (show (((0 : ℝ)) : ℝ) < aux2_55 from premise2),
            (show ((2 * aux2_55) : ℝ) < ((p.B ^ 40)⁻¹) from @RealTerm.notLe ((p.B ^ 40)⁻¹) (2 * aux2_55) (@revLe
            (@RealTerm.le ((p.B ^ 40)⁻¹) (2 * aux2_55)) aux2_5 (aux2_57 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2)))
            (@Rules.compareLe true false false 0 1 ((p.B ^ 40)⁻¹) aux2_55 aux2_43)
            (show ((aux2_57 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) : ℝ) < aux2_5 from by
            simp only [Nat.cast_zero, Nat.cast_one]
            linarith only [(show (aux2_29 : ℝ) ≤ (@Rules.L true p.B) from aux2_38),
                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux2_3),
                (show (aux2_5 : ℝ) = (-aux2_4) from aux2_6.1), (show (aux2_4 : ℝ) = (40 * (@Rules.L true p.B)) from aux2_9.2.1),
                (show (aux2_13 : ℝ) = (-aux2_14) from aux2_15.1), (show (aux2_14 : ℝ) = (45 *
                (@Rules.L true p.B)) from aux2_18.2.1), (show (aux2_19 : ℝ) = (@Rules.L true 2) from aux2_20),
                (show (aux2_29 : ℝ) = aux2_28 from aux2_31), (show (aux2_28 : ℝ) = ((4 * aux2_19) + aux2_32) from aux2_33),
                (show (aux2_59 : ℝ) = ((2 * aux2_19) + aux2_58) from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl),
                (show (aux2_32 : ℝ) = (4 * aux2_34) from aux2_35), (show (aux2_58 : ℝ) = (2 * aux2_34)
                from @Rules.Scale.Kpower true 25 2 5 rfl), (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_34) from aux2_36),
                (show (aux2_60 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le aux2_62),
                (show (aux2_64 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true aux2_63 p.B p.q_bound
                (show (((0 : ℝ)) : ℝ) < aux2_63 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) : ℝ)) from aux2_65),
                (show (aux2_63 : ℝ) = (100 * (((↑q : ℝ) : ℝ))) from @Rules.Scale.linear aux2_63
                (((↑q : ℝ) : ℝ)) false 100 0 aux2_66)])), (show (aux2_64 : ℝ) = (aux2_67 + aux2_59) from
                (@Rules.Scale.lift true aux2_63 (((↑q : ℝ) : ℝ)) false 100 1 aux2_66 rfl).1 aux2_65),
                (show (aux2_69 : ℝ) = (aux2_13 + aux2_60) from aux2_70.2.2.2.2.2.2.2.2.2.2.1 aux2_71),
                (show (aux2_57 : ℝ) = (aux2_69 + aux2_73) from aux2_74.2.2.2.2.2.1 premise2),
                (show (aux2_73 : ℝ) ≤ aux2_67 from @liftLe true aux2_72 (((↑q : ℝ) : ℝ)) hz (@RealTerm.notLe aux2_72 ((0 : ℝ))
                (@revLe (@RealTerm.le aux2_72 ((0 : ℝ))) aux2_55 ((0 : ℝ)) (aux2_74.1
                (@RealTerm.weaken ((0 : ℝ)) aux2_68 aux2_71)) premise2)))])))];
        let aux2_76 := aux2_54.2.2.2.2.2.1 aux2_75;
        let aux2_77 := ((@Rules.log_rules true aux2_10).2).1 (@RealTerm.weaken ((0 : ℝ)) aux2_10
            (@RealTerm.notLe aux2_10 ((0 : ℝ)) (@revLe (@RealTerm.le aux2_10 ((0 : ℝ))) aux2_51 ((0 : ℝ)) (aux2_54.1
            (@RealTerm.weaken ((0 : ℝ)) aux2_45 aux2_49)) aux2_75)));
        let aux2_78 := @Rules.compareLe true false false 0 1 aux2_39 aux2_51
            (@chainWS ((0 : ℝ)) ((p.B ^ 40)⁻¹) aux2_39 (aux2_6.2.2.2.1 ((@Rules.powEvenRules p.B 40
            (@Rules.powEven 20)).1)) aux2_41) (show (aux2_39 : ℝ) ≤ (2 * aux2_51) from by linarith only [
            (show (((p.B ^ 40)⁻¹) : ℝ) < aux2_39 from aux2_41), (show (aux2_39 : ℝ) = (aux2_55 + aux2_51) from aux2_56),
            (show ((2 * aux2_55) : ℝ) < ((p.B ^ 40)⁻¹) from @RealTerm.notLe ((p.B ^ 40)⁻¹) (2 * aux2_55) (@revLe
            (@RealTerm.le ((p.B ^ 40)⁻¹) (2 * aux2_55)) aux2_5 (aux2_57 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2)))
            (@Rules.compareLe true false false 0 1 ((p.B ^ 40)⁻¹) aux2_55 aux2_43)
            (show ((aux2_57 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) : ℝ) < aux2_5 from by
            simp only [Nat.cast_zero, Nat.cast_one]
            linarith only [(show (aux2_29 : ℝ) ≤ (@Rules.L true p.B) from aux2_38),
                (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux2_3),
                (show (aux2_5 : ℝ) = (-aux2_4) from aux2_6.1), (show (aux2_4 : ℝ) = (40 * (@Rules.L true p.B)) from aux2_9.2.1),
                (show (aux2_13 : ℝ) = (-aux2_14) from aux2_15.1), (show (aux2_14 : ℝ) = (45 *
                (@Rules.L true p.B)) from aux2_18.2.1), (show (aux2_19 : ℝ) = (@Rules.L true 2) from aux2_20),
                (show (aux2_29 : ℝ) = aux2_28 from aux2_31), (show (aux2_28 : ℝ) = ((4 * aux2_19) + aux2_32) from aux2_33),
                (show (aux2_59 : ℝ) = ((2 * aux2_19) + aux2_58) from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl),
                (show (aux2_32 : ℝ) = (4 * aux2_34) from aux2_35), (show (aux2_58 : ℝ) = (2 * aux2_34)
                from @Rules.Scale.Kpower true 25 2 5 rfl), (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_34) from aux2_36),
                (show (aux2_60 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (((↑p.k : ℝ) : ℝ)) p.B p.k_le aux2_62),
                (show (aux2_64 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true aux2_63 p.B p.q_bound
                (show (((0 : ℝ)) : ℝ) < aux2_63 from by linarith only [(show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) : ℝ)) from aux2_65),
                (show (aux2_63 : ℝ) = (100 * (((↑q : ℝ) : ℝ))) from @Rules.Scale.linear aux2_63
                (((↑q : ℝ) : ℝ)) false 100 0 aux2_66)])), (show (aux2_64 : ℝ) = (aux2_67 + aux2_59) from
                (@Rules.Scale.lift true aux2_63 (((↑q : ℝ) : ℝ)) false 100 1 aux2_66 rfl).1 aux2_65),
                (show (aux2_69 : ℝ) = (aux2_13 + aux2_60) from aux2_70.2.2.2.2.2.2.2.2.2.2.1 aux2_71),
                (show (aux2_57 : ℝ) = (aux2_69 + aux2_73) from aux2_74.2.2.2.2.2.1 premise2),
                (show (aux2_73 : ℝ) ≤ aux2_67 from @liftLe true aux2_72 (((↑q : ℝ) : ℝ)) hz (@RealTerm.notLe aux2_72 ((0 : ℝ))
                (@revLe (@RealTerm.le aux2_72 ((0 : ℝ))) aux2_55 ((0 : ℝ)) (aux2_74.1
                (@RealTerm.weaken ((0 : ℝ)) aux2_68 aux2_71)) premise2)))])))]);
        let aux2_79 : ℝ := @Rules.L true (2 * p.B ^ 120);
        let aux2_80 : ℝ := @Rules.L true aux2_11;
        show False from by
            have normalize0 := (show (aux2_40 : ℝ) ≤ (aux2_52 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) from aux2_78)
            simp only [Nat.cast_zero, Nat.cast_one] at normalize0
            have normalize1 := (show (aux2_53 : ℝ) ≤ (aux2_80 + ((↑(1 : ℕ) : ℝ) *
                (@Rules.L true 2))) from @Rules.compareLe true false false 0 1 aux2_10 aux2_11 (@RealTerm.notLe aux2_10 ((0 : ℝ))
                (@revLe (@RealTerm.le aux2_10 ((0 : ℝ))) aux2_51 ((0 : ℝ)) (aux2_54.1
                (@RealTerm.weaken ((0 : ℝ)) aux2_45 aux2_49)) aux2_75)) (show (aux2_10 : ℝ) ≤ (2 * aux2_11) from by
                have normalize0 := (show (aux2_40 : ℝ) ≤ (aux2_52 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) from aux2_78)
                simp only [Nat.cast_zero, Nat.cast_one] at normalize0
                linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((P.ofLp 1) : ℝ) ≤ aux2_2 from hy),
                    (show ((@Rules.L true 2) : ℝ) = 1 from aux2_3), (show (aux2_5 : ℝ) = (-aux2_4) from aux2_6.1),
                    (show (aux2_7 : ℝ) = (120 * (@Rules.L true p.B)) from aux2_8.2.1),
                    (show (aux2_4 : ℝ) = (40 * (@Rules.L true p.B)) from aux2_9.2.1),
                    (show (aux2_10 : ℝ) = (aux2_11 + (P.ofLp 1)) from aux2_12), (show (aux2_13 : ℝ) = (-aux2_14) from aux2_15.1),
                    (show (aux2_16 : ℝ) = (-aux2_7) from aux2_17.1), (show (aux2_14 : ℝ) = (45 *
                    (@Rules.L true p.B)) from aux2_18.2.1), (show (aux2_19 : ℝ) = (@Rules.L true 2) from aux2_20),
                    (show (aux2_11 : ℝ) = (2 * aux2_2) from aux2_27), (show (aux2_29 : ℝ) = aux2_28 from aux2_31),
                    (show (aux2_28 : ℝ) = ((4 * aux2_19) + aux2_32) from aux2_33),
                    (show (aux2_32 : ℝ) = (4 * aux2_34) from aux2_35), (show ((594 *
                    (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_34) from aux2_36),
                    (show (aux2_29 : ℝ) ≤ (@Rules.L true p.B) from aux2_38), (show (aux2_5 : ℝ) < aux2_40 from aux2_44),
                    (show (aux2_46 : ℝ) = (aux2_13 + aux2_16) from aux2_50),
                    (show (aux2_52 : ℝ) = (aux2_46 + aux2_53) from aux2_76),
                    (show ((65536 * aux2_53) : ℝ) < (aux2_10 + (1048576 * 1)) from aux2_77), normalize0]))
            simp only [Nat.cast_zero, Nat.cast_one] at normalize1
            linarith only [(show (aux2_0 : ℝ) ≤ aux2_1 from @liftLe true (P.ofLp 0) (p.B ^ 2) hx
                (@RealTerm.notLe (P.ofLp 0) ((0 : ℝ)) (@revLe (@RealTerm.le (P.ofLp 0) ((0 : ℝ))) aux2_2 ((0 : ℝ))
                (((((((@Rules.mul_rules true (p.B ^ 120) (P.ofLp 0)).2).2).2).2).2).1 ((@Rules.powEvenRules p.B 120
                (@Rules.powEven 60)).1)) (show (((0 : ℝ)) : ℝ) < aux2_2 from by
                have normalize0 := (show (aux2_40 : ℝ) ≤ (aux2_52 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) from aux2_78)
                simp only [Nat.cast_zero, Nat.cast_one] at normalize0
                linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((P.ofLp 1) : ℝ) ≤ aux2_2 from hy),
                    (show ((@Rules.L true 2) : ℝ) = 1 from aux2_3), (show (aux2_5 : ℝ) = (-aux2_4) from aux2_6.1),
                    (show (aux2_7 : ℝ) = (120 * (@Rules.L true p.B)) from aux2_8.2.1),
                    (show (aux2_4 : ℝ) = (40 * (@Rules.L true p.B)) from aux2_9.2.1),
                    (show (aux2_10 : ℝ) = (aux2_11 + (P.ofLp 1)) from aux2_12), (show (aux2_13 : ℝ) = (-aux2_14) from aux2_15.1),
                    (show (aux2_16 : ℝ) = (-aux2_7) from aux2_17.1), (show (aux2_14 : ℝ) = (45 *
                    (@Rules.L true p.B)) from aux2_18.2.1), (show (aux2_19 : ℝ) = (@Rules.L true 2) from aux2_20),
                    (show (aux2_11 : ℝ) = (2 * aux2_2) from aux2_27), (show (aux2_29 : ℝ) = aux2_28 from aux2_31),
                    (show (aux2_28 : ℝ) = ((4 * aux2_19) + aux2_32) from aux2_33),
                    (show (aux2_32 : ℝ) = (4 * aux2_34) from aux2_35), (show ((594 *
                    (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_34) from aux2_36),
                    (show (aux2_29 : ℝ) ≤ (@Rules.L true p.B) from aux2_38), (show (aux2_5 : ℝ) < aux2_40 from aux2_44),
                    (show (aux2_46 : ℝ) = (aux2_13 + aux2_16) from aux2_50),
                    (show (aux2_52 : ℝ) = (aux2_46 + aux2_53) from aux2_76),
                    (show ((65536 * aux2_53) : ℝ) < (aux2_10 + (1048576 * 1)) from aux2_77), normalize0])))),
                    (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 2) : ℝ) = 1 from aux2_3),
                    (show (aux2_1 : ℝ) = (2 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 2 rfl).2).2).1),
                    (show (aux2_5 : ℝ) = (-aux2_4) from aux2_6.1), (show (aux2_4 : ℝ) = (40 *
                    (@Rules.L true p.B)) from aux2_9.2.1), (show (aux2_13 : ℝ) = (-aux2_14) from aux2_15.1),
                    (show (aux2_16 : ℝ) = (-aux2_7) from aux2_17.1), (show (aux2_14 : ℝ) = (45 *
                    (@Rules.L true p.B)) from aux2_18.2.1), (show (aux2_19 : ℝ) = (@Rules.L true 2) from aux2_20),
                    (show (aux2_29 : ℝ) = aux2_28 from aux2_31), (show (aux2_28 : ℝ) = ((4 * aux2_19) + aux2_32) from aux2_33),
                    (show (aux2_32 : ℝ) = (4 * aux2_34) from aux2_35), (show ((594 *
                    (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_34) from aux2_36),
                    (show (aux2_29 : ℝ) ≤ (@Rules.L true p.B) from aux2_38),
                    (show (aux2_79 : ℝ) = (aux2_7 + aux2_19) from (@Rules.Scale.lift true (2 * p.B ^ 120)
                    (p.B ^ 120) false 2 1 aux2_26 rfl).1 (aux2_8.1 aux2_42)), (show (aux2_5 : ℝ) < aux2_40 from aux2_44),
                    (show (aux2_46 : ℝ) = (aux2_13 + aux2_16) from aux2_50),
                    (show (aux2_52 : ℝ) = (aux2_46 + aux2_53) from aux2_76), normalize0,
                    (show (aux2_80 : ℝ) = (aux2_79 + aux2_0) from (((((((((((@Rules.mul_rules true (2 * p.B ^ 120)
                    (P.ofLp 0)).2).2).2).2).2).2).2).2).2).2).1 (show (((0 : ℝ)) : ℝ) < aux2_11 from by
                have normalize0 := (show (aux2_40 : ℝ) ≤ (aux2_52 + ((↑(1 : ℕ) : ℝ) * (@Rules.L true 2))) from aux2_78)
                simp only [Nat.cast_zero, Nat.cast_one] at normalize0
                linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((P.ofLp 1) : ℝ) ≤ aux2_2 from hy),
                    (show ((@Rules.L true 2) : ℝ) = 1 from aux2_3), (show (aux2_5 : ℝ) = (-aux2_4) from aux2_6.1),
                    (show (aux2_7 : ℝ) = (120 * (@Rules.L true p.B)) from aux2_8.2.1),
                    (show (aux2_4 : ℝ) = (40 * (@Rules.L true p.B)) from aux2_9.2.1),
                    (show (aux2_10 : ℝ) = (aux2_11 + (P.ofLp 1)) from aux2_12), (show (aux2_13 : ℝ) = (-aux2_14) from aux2_15.1),
                    (show (aux2_16 : ℝ) = (-aux2_7) from aux2_17.1), (show (aux2_14 : ℝ) = (45 *
                    (@Rules.L true p.B)) from aux2_18.2.1), (show (aux2_19 : ℝ) = (@Rules.L true 2) from aux2_20),
                    (show (aux2_11 : ℝ) = (2 * aux2_2) from aux2_27), (show (aux2_29 : ℝ) = aux2_28 from aux2_31),
                    (show (aux2_28 : ℝ) = ((4 * aux2_19) + aux2_32) from aux2_33),
                    (show (aux2_32 : ℝ) = (4 * aux2_34) from aux2_35), (show ((594 *
                    (@Rules.L true 2)) : ℝ) ≤ (256 * aux2_34) from aux2_36),
                    (show (aux2_29 : ℝ) ≤ (@Rules.L true p.B) from aux2_38), (show (aux2_5 : ℝ) < aux2_40 from aux2_44),
                    (show (aux2_46 : ℝ) = (aux2_13 + aux2_16) from aux2_50),
                    (show (aux2_52 : ℝ) = (aux2_46 + aux2_53) from aux2_76),
                    (show ((65536 * aux2_53) : ℝ) < (aux2_10 + (1048576 * 1)) from aux2_77), normalize0])), normalize1])))
  unfold goal
  linear_combination hsum

theorem goal_small (h : P ∈ l.contact) : goal p P ≤ p.B ^ 4 :=
  (goal_bound h).trans (zone_paid p.k_pos le_rfl (contact_zone h))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Multiply.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # The filtered multiplication identity

For a fixed pair of input bins the product of the representatives is
congruent to the sum of representatives over retained packets (the heart
of Lemma t:transfer).

We include even the pairs with an unaccepted input bin. The localization
argument handles all pairs uniformly; a pair of possible shallow points
automatically qualifies for acceptance, and moreover retention of an
output bin at their sum, by the zone fraction geometry.

This gives localization to a region where we can patch in an argument
using the exact genuine-vector identity. There we reason by high depth
rather than just affine depth plus precision. In particular we take
advantage of the wider strips for remainders. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/- Downward slope set for possible shallowness in the first factor. -/
def down (p : Params q) : Set Plane := {P | slope P ≤ -(2 * p.g)}

/- Upward slope set for possible shallowness in the second factor. -/
def up (p : Params q) : Set Plane := {P | 2 * p.g ≤ slope P}

/- Region for patching: in the degree i+1 zone, with slope in at least
one retained closed bin. -/
def routed (l : Tangent p p.psi) (i : ℕ) (b c : p.Bin) : Set Plane :=
  {P ∈ l.zone (i + 1) | ∃ w, b.Retain c w (i + 1) ∧ slope P ∈ w.I}

open Params (Bin)

variable {i : ℕ} {b c w : p.Bin} {P Q : Plane}

set_option maxRecDepth 80000 in
theorem off_zone (hi : 1 ≤ i) (hz : P ∈ l.zone i) (h : P ∉ b.sector) : P ∈ off b := by
  have : 1 ≤ ‖P‖ :=
    (zone_one hi hz).trans ((le_abs_self _).trans (PiLp.norm_apply_le P 0))
  exact ⟨h, by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (p.B ^ 5000 * ‖P‖);
                   let aux1_1 : ℝ := @Rules.L true (p.B ^ 4);
                   let aux1_2 := @Rules.mul_rules true (p.B ^ 5000) ‖P‖;
                   let aux1_3 := (@Rules.npowLit true p.B 5000 rfl).2;
                   let aux1_4 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                   let aux1_5 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                       (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((10 ^ 4) : ℝ) = (10000 * 1)
                       from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_4)];
                   let aux1_6 := aux1_2.1 (aux1_3.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_5 p.B_ge))
                       (@chainSW ((0 : ℝ)) 1 ‖P‖ @Rules.one_rule this);
                   let aux1_7 : ℝ := @Rules.L true (p.B ^ 5000);
                   let aux1_8 : ℝ := @Rules.Scale.K true 10000 1;
                   let aux1_9 : ℝ := @Rules.L true (10 ^ 4);
                   let aux1_10 : ℝ := @Rules.Scale.K true 2 1;
                   let aux1_11 : ℝ := @Rules.Scale.K true 625 1;
                   let aux1_12 : ℝ := @Rules.Scale.K true 5 1;
                   show False from by linarith only [(show (aux1_0 : ℝ) < aux1_1 from @liftLt true (p.B ^ 5000 * ‖P‖) (p.B ^ 4)
                       (@Asym.realNLe (p.B ^ 4) (p.B ^ 5000 * ‖P‖) premise1) aux1_6),
                       (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule), (show ((@Rules.L true 1) : ℝ) = ((0 : ℝ))
                       from @Rules.log_one_rule true), (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                       (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo), (show (aux1_1 : ℝ) = (4 *
                       (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1),
                       (show (aux1_7 : ℝ) = (5000 * (@Rules.L true p.B)) from aux1_3.2.1),
                       (show (aux1_9 : ℝ) = aux1_8 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_4),
                       (show (aux1_8 : ℝ) = ((4 * aux1_10) + aux1_11) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                       (show (aux1_10 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                       (show (aux1_11 : ℝ) = (4 * aux1_12) from @Rules.Scale.Kpower true 625 4 5 rfl),
                       (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_12) from
                       (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                       (show (aux1_9 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_5),
                       (show ((@Rules.L true 1) : ℝ) ≤ (@Rules.L true ‖P‖) from @liftLe true 1 ‖P‖ this @Rules.one_rule),
                       (show (aux1_0 : ℝ) = (aux1_7 + (@Rules.L true ‖P‖)) from aux1_2.2.2.2.2.2.2.2.2.2.2.1 aux1_6)]))⟩

theorem Ready.sector (l : Tangent p p.psi) {x : Sig n E (ZMod q)}
    (hx : Ready p D i x) (ho : High p (lift D x) (off b)) :
    l.Tight i (l.rep D i x) (l.zone i ∩ b.sector) :=
  hx.tighten l (ho.restrict fun _ h => off_zone hx.pos h.1 h.2)

set_option maxRecDepth 10000 in
private theorem add_routed (hi : 1 ≤ i)
    (hP : P ∈ (l.zone 1 ∩ b.sector) ∩ down p)
    (hQ : Q ∈ (l.zone i ∩ c.sector) ∩ up p) : P + Q ∈ l.routed i b c := by
  rcases hP with ⟨⟨hzP, hsP⟩, hd⟩
  rcases hQ with ⟨⟨hzQ, hsQ⟩, hu⟩
  have hz : P + Q ∈ l.zone (i + 1) := add_comm 1 i ▸ add_mem_zone le_rfl hi hzP hzQ
  have hp := zone_pos le_rfl hzP
  have hq := zone_pos hi hzQ
  have rb := Bin.reg_of_mem hsP hp (zone_slope le_rfl hzP).le
  have rc := Bin.reg_of_mem hsQ hq (zone_slope hi hzQ).le
  have hb := (rb.sector hsP).2
  have hc := (rc.sector hsQ).2
  exact ⟨hz, Bin.exists_retain (Bin.acceptX rb hb hd) (Bin.acceptY rc hc hu)
    hp hq rfl hb hc (zone_ratio (Nat.succ_pos _) hz hzP)⟩

private theorem sector_routed (h : b.Retain c w (i + 1)) :
    l.zone (i + 1) ∩ w.sector ⊆ l.routed i b c :=
  fun _ hp => ⟨hp.1, w, h, (h.regW.sector hp.2).2⟩

private theorem off_routed (h : ¬b.Retain c w (i + 1)) :
    l.routed i b c ⊆ off w := by
  rintro P ⟨hz, w', h', hs⟩
  have hi := Nat.succ_pos i
  refine off_zone hi hz fun hw => ?_
  have e : w = w' := p.fan.unique hw (h'.regW.cover (zone_pos hi hz) hs)
  exact h (e.symm ▸ h')

private theorem pin (hi : 1 ≤ i) (hik : i + 1 ≤ p.k)
    (h : P + Q ∈ l.routed i b c) (hp : P ∉ off b) (hq : Q ∉ off c) :
    P ∈ l.strip 1 ∧ Q ∈ l.strip i := by
  have near {u : p.Bin} {X : Plane} (hx : X ∉ off u) :
      X ∈ u.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4 :=
    or_iff_not_imp_left.mpr fun hn => le_of_not_ge fun h' => hx ⟨hn, h'⟩
  rcases h with ⟨hz, w, hr, hs⟩
  have hi' := Nat.succ_pos i
  obtain ⟨hP, hQ⟩ := hr.pin_of_near hi (near hp) (near hq) rfl
    (zone_pos hi' hz) (zone_upper hi' hik hz) hs
  exact ⟨strip_of_pin hz (by simpa using hP), strip_of_pin hz hQ⟩

variable {x y : Sig n E (ZMod q)} {z : p.Bin → Sig n E (ZMod q)} {s : Finset p.Bin}

/- On the routed region, the product of representatives agrees to high
depth with the genuine product. Here the split pieces need off-sector
depth globally (not just within the zone), so we can apply the pin. -/
private theorem product_high
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c)) :
    High p (lift D (x * y) - l.rep D 1 x * l.rep D i y) (l.routed i b c) := by
  rw [map_mul, show lift D x * lift D y - l.rep D 1 x * l.rep D i y =
    l.rem D 1 x * lift D y + l.rep D 1 x * l.rem D i y by
      unfold rem; rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  refine Deep.add
    (((hx.rem_off l hb).union (hx.rem_high l)).mul hc fun P Q h => ?_)
    ((hx.high_off l hb).mul ((hy.rem_off l hc).union (hy.rem_high l)) fun P Q h => ?_)
  · by_cases hp : P ∈ off b
    · exact Or.inl (Or.inl hp)
    by_cases hq : Q ∈ off c
    · exact Or.inr hq
    exact Or.inl (Or.inr (pin hy.pos hik h hp hq).1)
  · by_cases hp : P ∈ off b
    · exact Or.inl hp
    by_cases hq : Q ∈ off c
    · exact Or.inr (Or.inl hq)
    exact Or.inr (Or.inr (pin hy.pos hik h hp hq).2)

/- Also on the routed region, retained representatives agree with the
full genuine sum. Discarded packets need no localization, only the
genuine wall and exclusion even at a common boundary. -/
private theorem sum_high
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) :
    High p (lift D (∑ w, z w) - ∑ w ∈ s, l.rep D (i + 1) (z w)) (l.routed i b c) := by
  classical
  rw [map_sum, ← Finset.sum_sdiff (Finset.subset_univ s), add_sub_assoc,
    ← Finset.sum_sub_distrib]
  exact Deep.add
    (Deep.sum fun w h => (hw w).restrict (off_routed fun hr =>
      (Finset.mem_sdiff.mp h).2 ((hs w).mpr hr)))
    (Deep.sum fun w h => ((hz w h).rem_high l).restrict fun _ hp => zone_strip hp.1)

/- **Filtered multiplication** (t:multiplication). -/
theorem multiply
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c))
    (hd : l.Tight 1 (l.rep D 1 x) (down p)) (hu : l.Tight i (l.rep D i y) (up p))
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) (he : ∑ w, z w = x * y) :
    l.Cong (i + 1) (∑ w ∈ s, l.rep D (i + 1) (z w)) (l.rep D 1 x * l.rep D i y) := by
  refine Tight.patch (S := l.routed i b c) ?_ ?_
    (fun _ hp => zone_paid (Nat.succ_pos _) hik hp.1) ?_
  · exact Tight.sum fun w h =>
      ((hz w h).sector l (hw w)).enlarge (sector_routed ((hs w).mp h))
  · rw [add_comm i 1]
    exact ((hx.sector l hb).inter hd).mul ((hy.sector l hc).inter hu) fun _ hp _ => add_routed hy.pos hp
  · simpa only [he, sub_sub_sub_cancel_left] using
      (product_high (l := l) hik hx hy hb hc).sub (sum_high hs hz hw)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Action.lean -/
section

/- # Controller operations

The permutation action respects congruences. Modulo the graded ideal,
it also commutes with taking representatives: here we match near the
tangent using a buffer to absorb the controller's small horizontal
perturbation. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/- Action of the genuine controller permutation on formal vectors. -/
def act (D : Depth q E) (π : E → Equiv.Perm (Fin n)) : Vec D n ≃+* Vec D n :=
  scrambleOver D.ι.toRingHom π

theorem act_inv (D : Depth q E) (π : E → Equiv.Perm (Fin n)) :
    act D π⁻¹ = (act D π).symm := scrambleOver_inv ..

theorem act_lift (π : E → Equiv.Perm (Fin n)) (x : Sig n E (ZMod q)) :
    act D π (lift D x) = lift D (scramble π x) :=
  (map_scramble ..).symm

/- One column of the permuting matrix. -/
def col (D : Depth q E) (π : E → Equiv.Perm (Fin n)) (j : Fin n) : Vec D n :=
  fun a => D.ι (permEntry (ZMod q) π a j)

/- Depth bound on controller entries. -/
def PermWall (p : Params q) (D : Depth q E) (π : E → Equiv.Perm (Fin n)) : Prop :=
  ∀ j, Deep p (col D π j) (ctrl p)

variable {π : E → Equiv.Perm (Fin n)} {i : ℕ} {x y : Vec D n}

namespace PermWall

theorem inv (h : PermWall p D π) : PermWall p D π⁻¹ := by
  intro j a
  unfold col
  rw [permEntry_inv]
  exact h a j

set_option maxRecDepth 80000 in
theorem tight (h : PermWall p D π) (j : Fin n) :
    l.Tight 0 (col D π j) (ctrlZone p) := by
  refine (h j).mono fun P => ?_
  by_cases hc : P ∈ ctrlZone p
  · rw [ask_on hc]
    exact ctrl_dominates
  · rw [ask_off hc]
    exact ctrl_dominates' hc

set_option maxRecDepth 80000 in
theorem high (h : PermWall p D π) (j : Fin n) : High p (col D π j) (ctrlZone p)ᶜ :=
  (h j).high fun _ hP => le_of_not_gt hP

end PermWall

private theorem act_eq :
    act D π x = ∑ j, col D π j * (fun _ => x j) := by
  funext a
  rw [Finset.sum_apply]
  exact scrambleOver_apply ..

theorem Tight.action {S T : Set Plane} (hx : l.Tight i x S)
    (h : PermWall p D π) (hadd : ∀ P ∈ ctrlZone p, ∀ Q ∈ S, P + Q ∈ T) :
    l.Tight i (act D π x) T := by
  rw [act_eq, ← zero_add i]
  exact Tight.sum fun j _ => (h.tight j).mul (fun _ => hx j) hadd

theorem Cong.action (hxy : l.Cong i x y) (h : PermWall p D π) :
    l.Cong i (act D π x) (act D π y) := by
  refine ⟨hxy.grade.action h (by simp), ?_⟩
  rw [← map_sub]
  exact hxy.err.action h (by simp)

set_option maxRecDepth 80000 in
private theorem high_buffer (hi : 1 ≤ i) (hx : High p x (l.strip i))
    (h : PermWall p D π) : High p (act D π x) (l.buffer i) := by
  rw [act_eq]
  refine Deep.sum fun j _ =>
    (h.high j).mul (T := l.strip i) (fun _ => hx j) fun P Q hm => ?_
  by_cases hc : P ∈ ctrlZone p
  · exact Or.inr (buffer_shift hi hc hm)
  · exact Or.inl hc

set_option maxRecDepth 80000 in
theorem Ready.action (l : Tangent p p.psi) {x : Sig n E (ZMod q)}
    (hx : Ready p D i x) (hy : Ready p D i (scramble π x)) (h : PermWall p D π) :
    l.Cong i (l.rep D i (scramble π x)) (act D π (l.rep D i x)) := by
  refine ((hy.tight l).enlarge (zone_buffer hx.pos hx.le)).patch
    ((hx.tight l).action h fun _ hc _ => ctrl_add_buffer hx.pos hx.le hc)
    (fun _ => buffer_paid) ?_
  simpa only [rem, map_sub, act_lift, sub_sub_sub_cancel_left] using
    (high_buffer hx.pos (hx.rem_high l) h).sub ((hy.rem_high l).restrict buffer_strip)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

end
end

end
