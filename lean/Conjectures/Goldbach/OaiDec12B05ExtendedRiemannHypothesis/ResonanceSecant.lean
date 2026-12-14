import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ReflectionMirror2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ResonanceTangent2

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Contract.lean -/
section

/- # Statement of the pulse theorem

Variant of Theorem t:pulse. See `FullDigit` and `IsSeed` (also
`SeedBank`) for conventions. The low and high uniformities are
stated separately; this makes no important difference.

Notes on the interface:

* Uses the regular scales (`Primes.Scale`) of this development,
  e.g. `m = b ^ J` and the frequency buffer fixed at `1 / m ^ 100`.
* Lane count: we produce the circuits at **all** sufficiently large
  `n` (after fixing the scale, digit and profile). This facilitates
  taking a common (positive) lane count for finitely many circuits.
* Low-digit result targets exactly `FullDigit`; in particular
  uses availability in the convex-deterministic closure,
  a weighted angular budget, and closed bands.
* The high seeds incorporate a preliminary splitting of first factors,
  to make the downstream interface simpler. They also dispense with
  some auxiliary size requirements and use virtual packet localization.
  But the crucial height bound on `o` is still polylog in `R`. -/

section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes

/- Low half of `HasDigitCircuits`. -/
def CanLowDigit {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ (d : Digit s) (F : Profile), d.low → ApertureProfile F →
      ∀ᶠ n in Filter.atTop,
        ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
          (ι : Type) (_ : Fintype ι)
          (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
          FullDigit Q H J C d F V lows o z

/- Supply low full digits and high seeds. -/
def PulseTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (Q : DigitPrime K), 10^6 ≤ Q.q →
    ∀ (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
      CanLowDigit Q sa H J ∧ CanSeed Q sa H J

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Foundation.lean -/
section

/- # Initial labels and scales of a pulse

Encoding of the labels as algebraic integers, initial view with variants
for pricing, and choice of scales satisfying numerical bounds. -/

section
noncomputable section

open Filter NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/- Initial label set (`Y`, permutation, `A`). -/
abbrev Labels (q n : ℕ) :=
  ((Fin n → ZMod q) × Equiv.Perm (Fin n)) × (Fin n → ZMod q)

namespace Initial

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {q n : ℕ}

/- The controller label. -/
def ctrl (e : Labels q n) : Equiv.Perm (Fin n) :=
  e.1.2

/- Paired input (lead, full), encoding `Y` and `A`. -/
def input : Sig n (Labels Q.q n) (𝓞 K × 𝓞 K) :=
  fun l e ↦ (Q.repOne (e.1.1 l), Q.repOne (e.2 l) + Q.α * Q.repOne (e.1.1 l))

/- Log-width bound for the input, constant in asymptotics. -/
def height : ℝ :=
  2 * (Q.c + Q.C) + Real.log 2

lemma height_ge : Q.c + Q.C ≤ height Q := by
  unfold height
  linarith [Q.c_pos, Q.C_pos, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

lemma height_pos : 0 < height Q :=
  (add_pos Q.c_pos Q.C_pos).trans_le (height_ge Q)

variable (l : Fin n) (e : Labels Q.q n)

lemma width_fst : WidthLE (input Q l e).1 (height Q) :=
  (Q.width_repOne _).mono (height_ge Q)

lemma width_snd : WidthLE (input Q l e).2 (height Q) := by
  rw [height, two_mul]
  refine .add_same ((Q.width_repOne _).mono ?_) (Q.width_α.mul (Q.width_repOne _))
  exact le_add_of_nonneg_right (add_pos Q.c_pos Q.C_pos).le

lemma res_fst : Q.res (input Q l e).1 = e.1.1 l :=
  Q.res_repOne _

lemma res_snd : Q.res (input Q l e).2 = e.2 l := by
  simp [input]

lemma residual :
    (input Q l e).2 - Q.α * (input Q l e).1 = Q.repOne (Q.res (input Q l e).2) := by
  rw [res_snd]
  exact add_sub_cancel_right _ _

end Initial

namespace Initial

/- ## The initial tensor before constructing a pulse

Independent labels as in the mirror bound, times one more independent
vector. When applying the birth cost estimates we'll keep track of the
price in three variants:

* the tensor itself;
* with copies of the added vector (`extra`);
* with the reveal from the mirror bound as well.

We also define the toll for such extra copies, a difference of widths. -/

open Reflection.Mirror

variable {q : ℕ} (p : Params q) (n : ℕ)

/- Initial state before extensions. -/
abbrev start [Fact q.Prime] : Birth.State where
  E := Labels q n
  view := (baseView q n p.Ssites p.Kinsites).prod (View.copies p.Kinsites id)

variable {n}

/- Variant with extra copies of `A`. -/
def extra (D : Finset Plane) : View Plane (Labels q n) :=
  View.copies D Prod.snd

/- Toll per lane for extra copies of `A`. -/
def toll (D : Finset Plane) : ℝ :=
  Real.log q * ((p.Kin ⊔ Cell.hull D).width - p.Kin.width)

/- Revealing the mirror vector at (-1,1). -/
def reveal : View Plane (Labels q n) :=
  View.copy !₂[-1, 1] (permuted ∘ Prod.fst)

lemma extra_empty : extra (q := q) (n := n) ∅ = ⊥ := by
  refine View.ext fun _ _ _ => ?_
  simp [extra]

lemma toll_empty : toll p ∅ = 0 := by
  rw [toll, Cell.hull_empty, show (0 : Cell) = ⊥ from rfl, sup_bot_eq, sub_self, mul_zero]

variable (n)

lemma holds_ctrl [Fact q.Prime] : (start p n).center.HoldsOn p.S ctrl := by
  rw [Params.S, Cell.coe_hull]
  exact .convexHull (.insert_zero fun _ hx ↦ .actual fun _ _ h ↦ h.1.1.2 hx)

lemma held_input {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
    (p : Params Q.q) : Held (start p n).view p.Kin (input Q) := by
  intro i
  rw [Params.Kin, Cell.coe_hull]
  refine .convexHull (.insert_zero fun _ hx ↦ .actual ?_)
  intro e e' h
  have hy : e.1.1 = e'.1.1 := h.1.1.1 hx
  have ha : e.2 = e'.2 := h.1.2 hx
  simp only [input, hy, ha]

variable [Fact q.Prime]
open scoped Classical

lemma start_extra (D : Finset Plane) :
    ((start p n).view ⊔ extra D : View Plane (Labels q n)) =
      (baseView q n p.Ssites p.Kinsites).prod (View.copies (p.Kinsites ∪ D) id) := by
  refine View.ext fun _ _ _ => ?_
  simp only [extra, View.rel_sup, View.rel_prod, View.rel_copies, Finset.mem_union,
    or_imp, and_assoc, id_eq]

lemma start_extra_reveal (D : Finset Plane) :
    ((start p n).view ⊔ extra D ⊔ reveal : View Plane (Labels q n)) =
      (baseView q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted).prod
        (View.copies (p.Kinsites ∪ D) id) := by
  rw [start_extra]
  refine View.ext fun _ _ _ => ?_
  simp only [reveal, View.rel_sup, View.rel_prod, View.rel_copy, Function.comp_apply]
  exact and_right_comm

end Initial

/- ## Choosing parameters of pulses

We take the parameter `B` in `Params` equal to the promised precision `R`
for each digit. We give the choice `Tuned` and discharge needed numerical
conditions. In fact a fixed exponent/cost bound (independent even of
the field/prime) will suffice in the low-digit and raw high seed conclusions. -/

open Primes

/- Bound constant in low digits and raw seeds. -/
def exponent : ℕ := 200000

lemma exponent_pos : 0 < exponent := by decide

variable {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
variable {sa : ScaleParams} {s : Scale Q.q sa}

/- Parameters tuned to a digit. -/
structure Tuned (p : Params Q.q) (d : Digit s) : Prop where
  prime_large : 10 ^ 6 ≤ Q.q
  B : p.B = d.R
  k : p.k = if d.low then s.m else Q.q
  input : Initial.height Q ≤ Real.log p.B
  input_le : Initial.height Q ≤ s.b
  prime_le : (Q.q : ℝ) ≤ Real.log p.B
  secant : 1000 * (Q.q : ℝ) ^ 2 ≤ p.B

/- Eventually every digit admits tuned parameters with `B` arbitrarily large. -/
lemma exists_tuned (sa : ScaleParams) (hq : 10 ^ 6 ≤ Q.q) (x : ℝ) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ d : Digit s, ∃ p : Params Q.q, Tuned Q p d ∧ x ≤ p.B := by
  filter_upwards [Digit.eventually_R_ge (1000 * (Q.q : ℝ) ^ 2),
    Digit.eventually_R_ge (Real.exp Q.q),
    Digit.eventually_R_ge (Real.exp (Initial.height Q)), Digit.eventually_R_ge x,
    Scale.tendsto_b_real.eventually (eventually_ge_atTop (Initial.height Q))]
    with s h₁ h₂ h₃ h₄ h₅ d
  have hq' : (10 : ℝ) ^ 6 ≤ Q.q := by exact_mod_cast hq
  have hR : 100 * (Q.q : ℝ) ≤ d.R := by nlinarith [h₁ d]
  let p : Params Q.q :=
    { k := if d.low then s.m else Q.q
      B := d.R
      q_ge := Q.q_one_lt
      k_ge := by split; exact s.m_ge; exact Q.q_one_lt
      k_pow := by
        split
        · exact ⟨_, s.m_pow⟩
        · exact ⟨1, (pow_one _).symm⟩
      k_le := by
        split
        · next h =>
            rw [d.R_low h]
            exact le_self_pow₀ (by exact_mod_cast s.m_pos) (by decide)
        · linarith
      q_bound := hR
      B_ge := by linarith }
  exact ⟨p,
    { prime_large := hq
      B := rfl
      k := rfl
      input := (Real.le_log_iff_exp_le p.B_pos).mpr (h₃ d)
      input_le := h₅
      prime_le := (Real.le_log_iff_exp_le p.B_pos).mpr (h₂ d)
      secant := h₁ d },
    h₄ d⟩

variable {Q} {p : Params Q.q} {d : Digit s}

namespace Tuned

lemma k_low (h : Tuned Q p d) (hl : d.low) : p.k = s.m :=
  h.k.trans (ite_eq_left hl)

lemma k_high (h : Tuned Q p d) (hl : ¬ d.low) : p.k = Q.q :=
  h.k.trans (ite_eq_right hl)

lemma B_low (h : Tuned Q p d) (hl : d.low) : p.B = (s.m : ℝ) ^ 100 :=
  h.B.trans (d.R_low hl)

lemma τ (h : Tuned Q p d) : p.B⁻¹ ≤ d.τ := by
  rw [h.B, ← d.τ_sq]
  exact pow_le_of_le_one d.τ_pos.le d.τ_le_one (by decide)

lemma accuracy (h : Tuned Q p d) : p.B⁻¹ ≤ exponent / d.R := by
  rw [h.B, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast exponent_pos) d.R_pos.le

lemma raw_size (h : Tuned Q p d) :
    p.B ^ 2000 ≤ (s.m : ℝ) ^ exponent := by
  rw [h.B, show exponent = 100 * 2000 from rfl, pow_mul]
  exact pow_le_pow_left₀ d.R_pos.le d.R_upper _

private lemma raw_width_aux (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log d.R ^ 5 := by
  rw [h.k_high hl]
  calc
    _ ≤ Real.log p.B * Real.log p.B ^ 4 :=
      mul_le_mul_of_nonneg_right h.prime_le (by positivity)
    _ = _ := by rw [← pow_succ', h.B]

lemma raw_width (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log d.R ^ exponent :=
  (h.raw_width_aux hl).trans (pow_le_pow_right₀ d.one_le_log_R (by decide))

lemma raw_bank_width (h : Tuned Q p d) (hl : ¬ d.low) :
    p.k * Real.log p.B ^ 4 ≤ Real.log s.m ^ exponent := by
  have hlower : 10 ^ 6 ≤ Real.log d.R :=
    le_trans (by exact_mod_cast h.prime_large) (h.B ▸ h.prime_le)
  have hupper : Real.log d.R ≤ 100 * Real.log s.m := by
    convert Real.log_le_log d.R_pos d.R_upper using 1
    rw [Real.log_pow]
    norm_num
  have hm : 100 ≤ Real.log s.m := by linarith
  calc
    _ ≤ Real.log d.R ^ 5 := h.raw_width_aux hl
    _ ≤ (Real.log s.m ^ 2) ^ 5 := by
      refine pow_le_pow_left₀ (by linarith) (hupper.trans ?_) _
      rw [sq]
      exact mul_le_mul_of_nonneg_right hm (by linarith)
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by decide)

/- Clearing the leading multiplier by dividing `β` by `k` copies of `α`:
the excess width linear in `k` fits the low-digit allowance. -/
lemma low_width (h : Tuned Q p d) (hl : d.low) {x : 𝓞 K}
    (hx : WidthLE x (p.k * Real.log p.B ^ 4)) :
    WidthLE (Q.quotPow d.j 1 p.k * x)
      (d.j * Q.c + s.m * Real.log d.R ^ exponent) := by
  refine ((Q.width_quotPow _ _ _).mul hx).mono ?_
  rw [← h.k_low hl, Nat.cast_one, one_mul]
  rw [add_assoc]
  refine add_le_add (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le)) ?_
  -- (k+1)C + k ℓ⁴ ≤ k ℓ^exponent
  have hC := (Initial.height_ge Q).trans h.input
  have hC' : Q.C ≤ Real.log p.B := by linarith [Q.c_pos]
  have hl3 : 3 ≤ Real.log p.B :=
    le_trans (by exact_mod_cast (show 3 ≤ Q.q from le_trans (by decide) h.prime_large)) h.prime_le
  have hl1 : 1 ≤ Real.log p.B := by linarith
  have hk : (1 : ℝ) ≤ p.k := by exact_mod_cast p.k_pos
  calc
    _ ≤ (2 * p.k) * Real.log p.B ^ 4 + p.k * Real.log p.B ^ 4 := by
      have := Q.C_pos
      gcongr
      · linarith
      · exact hC'.trans (le_self_pow₀ hl1 (by decide))
    _ = p.k * (Real.log p.B ^ 4 * 3) := by ring
    _ ≤ p.k * (Real.log p.B ^ 4 * Real.log p.B) := by gcongr
    _ ≤ _ := by
      rw [← pow_succ, ← h.B]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 (by decide)) (Nat.cast_nonneg _)

end Tuned

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Secant/Spec.lean -/
section

/- # Pulse saturation interface

At the completed pulse, suppose copying b to (-1,1) is still expensive in
the sense of `MirrorBudget` (cf. t:mirrorbudget). Then the joint finite-read
cost of the pulse output has the saturation lower bound needed for the digit
theorem, under explicit scale hypotheses.

This is the consequence of the manuscript saturation chapter needed here,
not the whole upper-cone saturation statement. -/

section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/- Lower bound on the price of copying b. -/
def Setup.MirrorBudget {q n : ℕ} [Fact q.Prime] {p : Params q} {E : Type} [Finite E]
    {V : View Plane E} (s : Setup p V n (ZMod q)) (J : ColdPrice (ZMod q)) : Prop :=
  n * (Real.log q * coneIntegral - (p.B ^ 110)⁻¹) ≤
    J.center (V ⊔ View.copy !₂[-1, 1] (Function.swap s.b)) - J.center V

def PulseSaturation : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] {p : Params q}, 1000 * (q : ℝ) ^ 2 ≤ p.B →
  ∀ {τ : ℝ}, p.B⁻¹ ≤ τ → τ ≤ 1 →
  ∀ {n : ℕ} {E : Type} [Finite E] [Nonempty E] {V : View Plane E}
    {s : Setup p V n (ZMod q)} {o}, Pulse s o →
  ∀ {J}, s.MirrorBudget J →
  ∀ {F : Profile}, ApertureProfile F →
    n * (τ * apertureMass * Real.log q - p.B⁻¹) ≤
      J.readCost V (Function.swap o) (F.scale τ)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Geometry/Mirror.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Mirror sites in the pulse -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open scoped Classical
open Reflection.Mirror

/- Pulse input and controller sites are admissible for the mirror estimate. -/
set_option maxRecDepth 80000 in
theorem mirrorData {q : ℕ} (p : Params q) :
    MirrorData p.T p.K0sites p.Kinsites p.Ssites where
  one_le := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (p.B ^ 120);
                   let aux1_1 : ℝ := @Rules.L true ((↑p.k : ℝ));
                   let aux1_2 := @Asym.natLe 2 p.k p.k_ge;
                   let aux1_3 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                       (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                   show False from by linarith only [(show ((7864320 * (@Rules.L true p.B)) : ℝ) < (1048577 * 1)
                       from by linarith only [(show ((65536 * aux1_0) : ℝ) < (1048577 * 1) from by linarith only [
                       (show ((p.B ^ 120) : ℝ) < 1 from @Asym.realNLe 1 (p.B ^ 120) premise1),
                       (show ((65536 * aux1_0) : ℝ) < ((p.B ^ 120) + (1048576 * 1))
                       from ((@Rules.log_rules true (p.B ^ 120)).2).1 ((@Rules.powEvenRules p.B 120 (@Rules.powEven 60)).1))]),
                       (show (aux1_0 : ℝ) = (120 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 120 rfl).2).2).1)]),
                       (show (1 : ℝ) ≤ aux1_1 from @chainWW 1 (@Rules.L true 2) aux1_1 (@RealTerm.eqGe (@Rules.L true 2) 1
                       (@Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo))
                       (@liftLe true 2 ((↑p.k : ℝ)) aux1_2 aux1_3)), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                       (show (aux1_1 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true ((↑p.k : ℝ)) p.B p.k_le
                       (@chainSW ((0 : ℝ)) 2 ((↑p.k : ℝ)) aux1_3 aux1_2))]))
  origin := by simp [K0sites]
  subset := Finset.subset_insert _ _
  upper := by simp [K0sites, p.W_pos.le]
  zero_cone P hP hcone := by
    intro x hx
    simp only [K0sites, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp
    · simpa [plane_inner] using (mul_nonneg hP.le p.W_pos.le)
    · simpa [plane_inner, ← add_mul] using
        mul_nonpos_of_nonpos_of_nonneg (show P 0 + P 1 ≤ 0 by linarith) p.W_pos.le
  same_support P _ hcone x hx := by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · refine ⟨0, by simp [K0sites], ?_⟩
      simp [plane_inner, lowerSite]
      linarith only [mul_le_mul_of_nonneg_left hcone p.W_pos.le]
    · exact ⟨x, hx', le_rfl⟩
  shared := p.zero_mem_Ssites
  lower := by
    have he : 0 ≤ p.extent := pow_nonneg p.B_pos.le _
    intro x hx
    simp only [Ssites, common, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals simp [upTip, lowerSite, p.W_pos.le, pow_nonneg p.B_pos.le, he]
  axis := by
    have ht : p.T ≤ p.extent := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (p.B ^ 6000);
                              let aux1_1 : ℝ := @Rules.L true (p.B ^ 120);
                              let aux1_2 := (@Rules.npowLit true p.B 6000 rfl).2;
                              let aux1_3 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_4 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_3)];
                              let aux1_5 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_6 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_7 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_8 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_9 : ℝ := @Rules.Scale.K true 5 1;
                              show False from by linarith only [(show (aux1_0 : ℝ) < aux1_1
                                  from @liftLt true (p.B ^ 6000) (p.B ^ 120)
                                  (@Asym.realNLe (p.B ^ 120) (p.B ^ 6000) premise1) (aux1_2.1
                                  (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_4 p.B_ge))),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_0 : ℝ) = (6000 * (@Rules.L true p.B)) from aux1_2.2.1),
                                  (show (aux1_1 : ℝ) = (120 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 120 rfl).2).2).1),
                                  (show (aux1_6 : ℝ) = aux1_5 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_3),
                                  (show (aux1_5 : ℝ) = ((4 * aux1_7) + aux1_8)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_7 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_8 : ℝ) = (4 * aux1_9) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_9) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_6 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_4)]))
    refine ⟨-p.extent, p.extent, neg_le_neg ht, ht, by simp [Ssites], by simp [Ssites], ?_⟩
    have hw : p.W ≤ p.extent := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true (p.B ^ 6000);
                              let aux1_1 : ℝ := @Rules.L true (p.B ^ 5000);
                              let aux1_2 := (@Rules.npowLit true p.B 6000 rfl).2;
                              let aux1_3 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_4 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_3)];
                              let aux1_5 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_6 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_7 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_8 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_9 : ℝ := @Rules.Scale.K true 5 1;
                              show False from by linarith only [(show (aux1_0 : ℝ) < aux1_1
                                  from @liftLt true (p.B ^ 6000) (p.B ^ 5000)
                                  (@Asym.realNLe (p.B ^ 5000) (p.B ^ 6000) premise1) (aux1_2.1
                                  (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_4 p.B_ge))),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_0 : ℝ) = (6000 * (@Rules.L true p.B)) from aux1_2.2.1),
                                  (show (aux1_1 : ℝ) = (5000 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 5000 rfl).2).2).1),
                                  (show (aux1_6 : ℝ) = aux1_5 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_3),
                                  (show (aux1_5 : ℝ) = ((4 * aux1_7) + aux1_8)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_7 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_8 : ℝ) = (4 * aux1_9) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_9) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_6 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_4)]))
    have he : 0 ≤ p.extent := p.W_pos.le.trans hw
    simp [K0sites, he, hw, (neg_nonpos.mpr he).trans p.W_pos.le,
      (neg_nonpos.mpr p.W_pos.le).trans he]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Integration/Realization.lean -/
section

/- # Realizing a pulse on the initial tensor

Bundle exactly the result of applying the integer pulse construction.
For pricing, pass to the pulse on the leading residues. We'll always
treat prices allowing copies of the second vector label `A` at an
arbitrary finite set `D`. High digits will take `D` empty; low digits
will take a singleton on the positive horizontal axis.

Verify that, with the mirror bound and the pulse saturation theorem,
we obtain both the birth (including the toll for those copies) and the
saturation estimates, for all sufficiently large lane counts. -/

section
noncomputable section

open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes Birth Filter

variable {K : Type} [Field K]

/- ## Realization -/

section

variable [NumberField K] (Q : DigitPrime K)

/- A realization of the paired pulse extending the initial tensor. -/
structure RealizationData (start : State) (cost : ℝ) (S F : State → Type)
    (hasCtrl hasInput : ∀ T, S T → Hom start T → Prop)
    (isFinal isNarrow : ∀ T, F T → S T → Prop)
    (leftNarrow rightNarrow : ∀ T, F T → Prop) where
  T : State
  f : Hom start T
  born : Born f cost
  setup : S T
  ctrl : hasCtrl T setup f
  input : hasInput T setup f
  fork : F T
  final : isFinal T fork setup
  narrow : isNarrow T fork setup
  narrow_fst : leftNarrow T fork
  narrow_snd : rightNarrow T fork

abbrev Realization (p : Params Q.q) (n : ℕ) :=
  RealizationData (Initial.start p n) (n / p.B ^ 120)
    (fun T => Setup p T.view n (𝓞 K × 𝓞 K))
    (fun T => Fork p n T.E (𝓞 K × 𝓞 K))
    (fun _ s f => s.ctrl = Initial.ctrl ∘ f)
    (fun _ s f => s.Y = fun l ↦ Initial.input Q l ∘ f)
    (fun _ b s => b.Final s)
    (fun _ b s => Narrow (b.raw s.ctrl p.k) (p.k * Real.log p.B ^ 4))
    (fun _ b => BranchNarrow b.fst (p.k * Real.log p.B ^ 4))
    (fun _ b => BranchNarrow b.snd (p.k * Real.log p.B ^ 4))

namespace Realization

variable {Q} {n : ℕ} {p : Params Q.q} (r : Realization Q p n)

/- Paired integer output. -/
def out : Sig n r.T.E (𝓞 K × 𝓞 K) :=
  r.fork.raw r.setup.ctrl p.k

lemma pulse : Pulse r.setup r.out :=
  ⟨_, r.final, rfl⟩

/- Leading integer output, our digit observable. -/
def o : Sig n r.T.E (𝓞 K) :=
  lead r.out

/- View with copies of the second vector label. -/
def star (D : Finset Plane) : View Plane r.T.E :=
  r.T.view ⊔ (Initial.extra D).comap r.f

lemma star_empty : r.star ∅ = r.T.view := by
  rw [star, Initial.extra_empty]
  change r.T.view ⊔ ⊥ = _
  rw [sup_bot_eq]

variable (D : Finset Plane)

lemma le_star : r.T.center ≤ (r.star D).center :=
  sup_le_sup le_sup_left le_rfl

/- Setup in the residue field, leading component. -/
def reduced : Setup p (r.star D) n (ZMod Q.q) :=
  r.setup.map (Q.res.comp (RingHom.fst _ _)) (r.le_star D)

lemma reduced_pulse : Pulse (r.reduced D) (sigMap Q.res r.o) := by
  have hp := Pulse.map (V' := r.star D)
    (Q.res.comp (RingHom.fst (𝓞 K) (𝓞 K))) (r.le_star D) r.pulse
  exact hp

/- The mirror reveal of this reduced pulse is already defined over the
initial labels; consequently its price increment can be bounded from
below using the birth comparison. -/
lemma copy_b :
    View.copy !₂[-1, 1] (Function.swap (r.reduced D).b) = Initial.reveal.comap r.f := by
  have hb : Function.swap (r.reduced D).b =
      (Reflection.Mirror.permuted ∘ Prod.fst) ∘ r.f := by
    funext e l
    change Q.res (r.setup.Y ((r.setup.ctrl e).symm l) e).1 = _
    rw [r.ctrl, r.input]
    exact Initial.res_fst _ _ _
  rw [hb]
  rfl

variable {sa : ScaleParams} {s : Scale Q.q sa}

/- The two price estimates needed: birth charge and standalone
saturation, the latter for every profile. -/
structure Priced (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) (d : Digit s) : Prop where
  birth (D : Finset Plane) :
    H.center r.T.view + n * Initial.toll p D ≤
      J.center (r.star D) + n * (exponent / d.R)
  saturation (D : Finset Plane) {F : Profile} :
    ApertureProfile F → Saturation Q J exponent d F (r.star D) r.o

end Realization

/- Eventually every digit admits a pulse realization for tuned
parameters, even for every lane count (price estimates not yet requested). -/
theorem realize (hc : Construction) (hq : 10 ^ 6 ≤ Q.q) (sa : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q sa, ∀ d : Digit s,
      ∃ p : Params Q.q, Tuned Q p d ∧ ∀ n, Nonempty (Realization Q p n) := by
  obtain ⟨b, hb⟩ := hc K
  filter_upwards [exists_tuned Q sa hq b] with s hs d
  obtain ⟨p, hp, hpb⟩ := hs d
  refine ⟨p, hp, fun n ↦ ?_⟩
  have hn : Narrow (Initial.input (n := n) Q) (Real.log p.B) :=
    fun l e ↦ ⟨(Initial.width_fst Q l e).mono hp.input, (Initial.width_snd Q l e).mono hp.input⟩
  obtain ⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩ :=
    hb p hpb (Initial.start p n) Initial.ctrl (Initial.input Q)
      (Initial.holds_ctrl p n) (Initial.held_input n Q p) hn
  exact ⟨⟨T, f, born, setup, ctrl, input, fork, final, narrow, h₁, h₂⟩⟩

end

open Reflection.Mirror

namespace Initial

/- ### Before extensions, the prices are simple -/

variable {q : ℕ} [Fact q.Prime] (p : Params q) (n : ℕ)
variable (J : ColdPrice (ZMod q))

open scoped Classical

private lemma copies {F : Type} [Field F] (P : ColdPrice F)
    {X : Type} [Finite X] (s : Finset Plane) :
    P.center (View.copies s (id : X → X)) = (Cell.hull s).width * Real.log (Nat.card X) := by
  rw [Price.center_copies, Cell.width_hull]

private lemma base_eq (H : ColdPrice K) :
    H.center (baseView q n p.Ssites p.Kinsites) = J.center (baseView q n p.Ssites p.Kinsites) := by
  change H.center ((View.copies _ id).prod (View.copies _ id)) =
    J.center ((View.copies _ id).prod (View.copies _ id))
  rw [Price.center_prod, Price.center_prod, copies, copies, copies, copies]

/- Changing price and copying `A` on an extra set `D` increases
the price by exactly the corresponding toll. -/
private lemma cost_extra (H : ColdPrice K) (D : Finset Plane) :
    J.center ((start p n).view ⊔ extra D) = H.center (start p n).view + n * toll p D := by
  have hx : Cell.hull (p.Kinsites ∪ D) = p.Kin ⊔ Cell.hull D := by
    simp [Params.Kin, Cell.hull_eq_sup, Finset.sup_union]
  have hn : Real.log (Nat.card (Fin n → ZMod q)) = n * Real.log q := by
    simp [Nat.card_eq_fintype_card, ZMod.card, Real.log_pow]
  rw [start_extra]
  unfold start
  rw [Price.center_prod, Price.center_prod, copies, copies, hn, hx, base_eq p n J H]
  unfold toll Params.Kin
  ring

/- Increment for revealing the permuted vector in the initial
tensor with extra copies. -/
private lemma cost_reveal (D : Finset Plane) :
    J.center ((start p n).view ⊔ extra D ⊔ reveal) - J.center ((start p n).view ⊔ extra D) =
    J.center (baseView q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted) -
      J.center (baseView q n p.Ssites p.Kinsites) := by
  rw [start_extra_reveal, start_extra, Price.center_prod, Price.center_prod, add_sub_add_right_eq_sub]

end Initial

namespace Realization

open Initial

variable [NumberField K] {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable (r : Realization Q p n)
variable (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
variable (D : Finset Plane)

/- ### Transfer through all extensions -/

private lemma birth :
    H.center r.T.view + n * Initial.toll p D ≤ J.center (r.star D) + n / p.B ^ 120 := by
  obtain ⟨_, hb⟩ := r.born.nominal
  have h := (hb.interval_more (extra D) J).1
  rw [cost_extra p n J H] at h
  unfold star
  linarith only [h, (hb.interval H).2]

private lemma reveal_lb :
    J.center (baseView Q.q n p.Ssites p.Kinsites ⊔ View.copy !₂[-1, 1] permuted) -
      J.center (baseView Q.q n p.Ssites p.Kinsites) - n / p.B ^ 120 ≤
    J.center (r.star D ⊔ View.copy !₂[-1, 1] (Function.swap (r.reduced D).b)) -
      J.center (r.star D) := by
  rw [← cost_reveal p n J D, r.copy_b]
  obtain ⟨b, hb⟩ := r.born.nominal
  have h₁ : b ≤ J.center (r.star D ⊔ reveal.comap r.f) -
      J.center ((start p n).view ⊔ extra D ⊔ reveal) := by
    rw [star, sup_assoc, sup_assoc]
    exact (hb.interval_more (extra D ⊔ reveal) J).1
  have h₂ : J.center (r.star D) - J.center ((start p n).view ⊔ extra D) ≤ b + n / p.B ^ 120 :=
    (hb.interval_more (extra D) J).2
  linarith only [h₁, h₂]

set_option maxRecDepth 10000 in
private lemma mirror_error (p : Params Q.q) (n : ℕ) (I : ℝ) :
    n * (Real.log Q.q * I - (p.B ^ 110)⁻¹) ≤
      n * (Real.log Q.q * (I - 5 / p.T)) - n / p.B ^ 120 := by
  have hb : 1 ≤ p.B := by linarith [p.B_ge]
  have hq := Real.log_le_sub_one_of_pos (by exact_mod_cast Q.q_pos : (0 : ℝ) < Q.q)
  have h : (Real.log Q.q * 5 + 1) / p.T ≤ (p.B ^ 110)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ p.T_pos (pow_pos p.B_pos _), one_mul,
      Params.T, show 120 = 10 + 110 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by linarith [p.q_bound]) (le_self_pow₀ hb (by decide)))
      (pow_nonneg p.B_pos.le _)
  calc
    _ ≤ n * (Real.log Q.q * I - (Real.log Q.q * 5 + 1) / p.T) := by gcongr
    _ = _ := by unfold Params.T; ring

variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s}

/- Every realization succeeds in the price estimates, on sufficiently
many lanes. -/
set_option maxRecDepth 10000 in
theorem priced (hm : MirrorBound) (hs : PulseSaturation)
    (h : Tuned Q p d) :
    ∀ᶠ n in atTop, ∀ r : Realization Q p n, r.Priced H J d := by
  filter_upwards [hm J.toPrice p.mirrorData] with n hn r
  constructor
  · intro D
    apply (r.birth H J D).trans
    apply add_le_add le_rfl
    rw [div_eq_mul_inv]
    have h₁ : 1 ≤ p.B := by linarith [p.B_ge]
    have h₂ : (p.B ^ 120)⁻¹ ≤ p.B⁻¹ :=
      inv_anti₀ p.B_pos (le_self_pow₀ h₁ (by decide))
    gcongr
    exact h₂.trans h.accuracy
  · intro D F hf
    have hb : (r.reduced D).MirrorBudget J :=
      (mirror_error p n _).trans ((sub_le_sub hn le_rfl).trans (r.reveal_lb J D))
    have hsat := hs h.secant h.τ d.τ_le_one (r.reduced_pulse D) hb hf
    unfold Saturation
    exact le_trans (by gcongr; exact h.accuracy) hsat

end Realization
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/LowSpec.lean -/
section

/- # Propagation: low digit interface

For a pulse computing pairs (leading, full) of algebraic integers,
we propose

* `lead o` as digit output;
* `γ * full o` as activation signal.

Here `o` is the paired output as in `Pulse`, and `γ = β_j / α^k`.
We use the full input as low signals; their residues give the initial
residual 'full minus leading term'. -/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor Primes NumberField

/- Tag and Peel for low digits, from appropriate low signals.
See the section after (t:prop). -/
structure LowPropagation : Prop where
  /- Tag: at horizontal momentum one we pass the final tag. -/
  tag {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
      {sa : ScaleParams} {s : Scale Q.q sa} {p : Params Q.q}
      {E : Type} {V : View Plane E} {n : ℕ}
      {setup : Setup p V n (𝓞 K × 𝓞 K)} {o} :
    Pulse setup o → p.k = s.m → (s.m : ℝ) ^ 100 ≤ p.B →
    ∀ {lows : Fin n → Low Q E},
      (∀ i, (lows i).x = full setup.Y i) →
      (∀ i, (lows i).v = 10 * p.k) →
      (∀ i (r : ℝ), r * p.k ∈ s.L.carrier → r ∈ (lows i).S.carrier) →
      ∀ {k : Type} [Field k] {A : SpectralAlgebra k s.m} (t : TagTest Q s A E), t.Good V lows →
        ∀ (γ : 𝓞 K) i (P : Momentum), P.s = 1 →
          A.Pass s.m (t.eval (fun e => γ * full o i e)) P
  /- Peel: modulo any digit precision the discrepancy
  `activation − β_j * output` is freely readable. -/
  peel {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {p : Params Q.q}
      {E : Type} {V : View Plane E} {n : ℕ}
      {setup : Setup p V n (𝓞 K × 𝓞 K)} {o} :
    Pulse setup o →
    ∀ {lows : Fin n → Low Q E},
      (∀ i, (lows i).v = 10 * p.k) →
      (∀ i, ∃ f : ZMod Q.q → 𝓞 K, ∀ e,
        f ((lows i).res e) = full setup.Y i e - Q.α * lead setup.Y i e) →
      ∀ {γ : 𝓞 K} {j}, γ * Q.α ^ p.k = Q.β j →
        ∀ N i, (V.withLows lows).Knows Q.q
          (fun e => Q.red N (γ * full o i e - Q.β j * lead o i e))
          (fun P => max (P 0) 0)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Engine.lean -/
section

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ}

/- The region of small support for a packet held on `K`. -/
def thin (p : Params q) (K : Cell) : Set Plane :=
  {P | K.support P ≤ p.B ^ 4}

/- Large horizontal extent (of the controller's holding cell). -/
def Wide (p : Params q) (K : Cell) : Prop :=
  ∀ P : Plane, p.B ^ 6000 * |P 0| ≤ K.support P

variable {p : Params q}

lemma Wide.step {K : Cell} (hK : Wide p K) {w : Window p}
    {i h : ℕ} (hi : 0 < i)
    {X Y : Plane} (hP : X + Y ∈ w.band i (h + 1))
    (hX : X ∈ thin p K) : Y ∈ w.band i h :=
  w.step_controller hi hP ((hK X).trans hX)

variable {E : Type}

/- The propagation invariant and the needed operations. -/
structure Propagator (w : Window p) (V : View Plane E) (R : Type) [CommRing R] where
  Good : ℕ → (E → R) → Set Plane → Prop
  subset {i x U W} : Good i x U → W ⊆ U → Good i x W
  union {i x U W} : Good i x U → Good i x W → Good i x (U ∪ W)
  zero {i U} : Good i 0 U
  sub {i x y U} : Good i x U → Good i y U → Good i (x - y) U
  /- Outside `thin` we attain the target by support alone. -/
  wall {K : Cell} {x : E → R} {i h : ℕ} :
    V.center.HoldsOn K x → i ≤ p.k →
    Good i x (w.band i h ∩ (thin p K)ᶜ)

  /- The heart of propagation. To attain the target for a product on some
  region, use the operands' estimates at their own bands. Require that,
  for decompositions of momentum where *both* operands have small support,
  each gets its momentum in its own band.

  Note we are restricting here to regions of form band ∩ thin;
  we needn't assume that the product is held on the corresponding cell `K`.
  We will actually apply this rule when a *packet* resulting from the product
  has `K` as its holding cell, helping us attain the target for that packet. -/
  mul {A B K : Cell} {x y : E → R} {i h : ℕ} :
    V.center.HoldsOn A x → V.center.HoldsOn B y →
    Good 1 x (w.band 1 h) → Good i y (w.band i h) →
    0 < i → i + 1 ≤ p.k →
    (∀ X Y : Plane, X + Y ∈ w.band (i + 1) (h + 1) ∩ thin p K →
      X ∈ thin p A → Y ∈ thin p B → X ∈ w.band 1 h ∧ Y ∈ w.band i h) →
    Good (i + 1) (x * y) (w.band (i + 1) (h + 1) ∩ thin p K)
  /- Multiplication by a coefficient (0/1) held on the wide cell of
  the controller. -/
  bit {K : Cell} {z x : E → R} {i h : ℕ} :
    V.center.HoldsOn K z → Wide p K → (∀ e, z e = 0 ∨ z e = 1) →
    Good i x (w.band i h) → 0 < i → i ≤ p.k →
    Good i (z * x) (w.band i (h + 1))

namespace Propagator

variable {w : Window p} {V : View Plane E} {R : Type} [CommRing R]
  (T : Propagator w V R)
variable {i h : ℕ} {U : Set Plane}

lemma add {x y : E → R} (hx : T.Good i x U) (hy : T.Good i y U) :
    T.Good i (x + y) U := by
  simpa only [zero_sub, sub_neg_eq_add] using T.sub hx (T.sub T.zero hy)

lemma sum {ι : Type} (s : Finset ι) (x : ι → E → R)
    (h : ∀ a ∈ s, T.Good i (x a) U) : T.Good i (∑ a ∈ s, x a) U :=
  Finset.sum_induction x (fun y => T.Good i y U) (fun _ _ => T.add) T.zero h

/- Propagate to a packet in a split if

* on the band, its thin region is disjoint from each other packet's thin region,
* on the intersection of the band with its thin region we have attained
  the target for the whole (the sum).

The packet recovers the target on the part where it didn't have enough
support, by subtracting all the *other* packets (which there have
plenty of support) from the sum. -/
lemma split {ι : Type} [Fintype ι] {x : ι → E → R}
    (K : ι → Cell) (hc : ∀ a, V.center.HoldsOn (K a) (x a))
    (hik : i ≤ p.k)
    (hd : ∀ P ∈ w.band i h, ∀ a b, P ∈ thin p (K a) → P ∈ thin p (K b) → a = b)
    (a : ι)
    (hx : T.Good i (∑ b, x b) (w.band i h ∩ thin p (K a))) :
    T.Good i (x a) (w.band i h) := by
  classical
  suffices hh : T.Good i (x a) (w.band i h ∩ thin p (K a)) by
    simpa only [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
      using T.union hh (T.wall (h := h) (hc a) hik)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hx
  rw [← add_sub_cancel_right (x a) (∑ b ∈ Finset.univ.erase a, x b)]
  refine T.sub hx (T.sum _ _ fun b hb => ?_)
  exact T.subset (T.wall (h := h) (hc b) hik) fun P hP =>
    ⟨hP.1, fun hbad => (Finset.mem_erase.mp hb).1 (hd P hP.1 b a hbad hP.2)⟩

/- Permutation step by sum of products with controller entries. -/
lemma perm {n : ℕ} {x : Sig n E R} {π : E → Equiv.Perm (Fin n)} {K : Cell}
    (hc : V.center.HoldsOn K π) (hw : Wide p K)
    (hi : 0 < i) (hik : i ≤ p.k)
    (hx : ∀ j, T.Good i (x j) (w.band i h)) :
    ∀ j, T.Good i (scramble π x j) (w.band i (h + 1)) := by
  intro j
  rw [scramble_apply_eq_sum]
  refine T.sum _ _ fun l _ => T.bit ?_ hw ?_ (hx l) hi hik
  · exact hc.map (fun π' => if l = π'.symm j then 1 else 0)
  · intro e
    simp only [permEntry]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

end Propagator
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

/- ## Shared propagation induction

The pulse geometry ensures that the operations supplied by a
`Propagator` suffice to attain the targets at the bands of
*all* derived nodes of degree up to `k`, assuming attainment
at the input.

Proved once here for the three variants of (t:prop). -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} {p : Params q} {E : Type} {V : View Plane E}
  {R : Type} [CommRing R] {w : Window p}

/- For a product split, the operand bands suffice at the retained packet.
The small wall bounds force both factors to receive the correct
horizontal fractions. -/
private lemma retained_step (W : Walls p)
    {i j l : p.Bin} {d h : ℕ}
    (hr : i.Retain j l (d + 1)) (hd : 0 < d) (hdk : d + 1 ≤ p.k)
    (X Y : Plane) (hp : X + Y ∈ w.band (d + 1) (h + 1) ∩ thin p (W.poly l))
    (hX : X ∈ thin p (W.poly i)) (hY : Y ∈ thin p (W.poly j)) :
    X ∈ w.band 1 h ∧ Y ∈ w.band d h := by
  -- Output momentum is in the open sector for l, a regular bin.
  obtain ⟨hpos, hs⟩ := hr.regW.sector
    ((W.wall l).sector (w.eta_le (Nat.succ_pos _) hp.1) hp.2)
  have hB : (X + Y) 0 ≤ p.B ^ 2 := by
    rw [sq]
    exact ((div_le_iff₀ (by positivity)).mp (w.div_le hp.1)).trans
      (mul_le_mul p.q_le ((Nat.cast_le.mpr hdk).trans p.k_le) (by positivity) p.B_pos.le)
  obtain ⟨hx, hy⟩ := hr.pin hd (W.wall i) (W.wall j) hX hY rfl hpos hB hs
  exact ⟨w.backstep hp.1 (by simpa using hx), w.backstep hp.1 hy⟩

namespace Propagator

variable (T : Propagator w V R) {n : ℕ} {s : Setup p V n R}
  {d h : ℕ}

private lemma gap {x u a : Sig n E R}
    (sp : Gap p V x u a) (hd : 0 < d) (hdk : d ≤ p.k) (r : Fin n)
    (hx : T.Good d (x r) (w.band d h)) :
    T.Good d (u r) (w.band d h) := by
  refine T.split (x := fun b => cond b (u r) (a r))
    (fun b => cond b p.Kup p.Kdown) ?_ hdk ?_ true ?_
  · rintro (_|_)
    · exact sp.held_down r
    · exact sp.held_up r
  · intro P hp
    have hne (hu : P ∈ thin p p.Kup) (hdn : P ∈ thin p p.Kdown) : False :=
      (p.gap_unique (w.eta_le hd hp)).elim (fun h => h.not_ge hu) (fun h => h.not_ge hdn)
    rintro (_|_) (_|_) hi hj
    exacts [rfl, (hne hj hi).elim, (hne hi hj).elim, rfl]
  · rw [Fintype.sum_bool]
    rw [← sp.sum_eq_signal] at hx
    exact T.subset hx Set.inter_subset_left

private lemma fan {z : p.Bin → Sig n E R} (W : Walls p)
    (held : ∀ i, Held V (p.Kcom ⊔ W.poly i) (z i))
    (hd : 0 < d) (hdk : d ≤ p.k) (i : p.Bin) (r : Fin n)
    (hx : T.Good d ((∑ j, z j) r) (w.band d h ∩ thin p (W.poly i))) :
    T.Good d (z i r) (w.band d h) := by
  rw [Finset.sum_apply] at hx
  exact T.split W.poly (fun j => (held j).mono le_sup_right r) hdk
    (fun _ hp i j => (W.wall i).unique (W.wall j) (w.eta_le hd hp)) i hx

/- If we meet the target for the input, we meet it at all derived signals,
on their respective bands, up to degree `k`. -/
theorem propagate {x : Sig n E R} (hx : Derived s d h x) (hdk : d ≤ p.k)
    (hY : ∀ r, T.Good 1 (s.Y r) (w.band 1 0)) :
    ∀ r, T.Good d (x r) (w.band d h) := by
  induction hx with
  | input => exact hY
  | mono _ le ih => exact fun r => T.subset (ih hdk r) (w.band_antitone le)
  | zero => exact fun _ => T.zero
  | sub _ _ ix iy => exact fun r => T.sub (ix hdk r) (iy hdk r)
  | perm dx hπ ih => exact T.perm hπ p.S_horizontal dx.pos hdk (ih hdk)
  | gap dx sp ih => exact fun r => T.gap sp dx.pos hdk r (ih hdk r)
  | fan dz held i ih =>
    intro r
    apply T.fan s.walls held dz.pos hdk
    exact T.subset (ih hdk r) Set.inter_subset_left
  | filtered _ dy hx hy sum held retain ix iy =>
    intro r
    -- Needn't attain the unsplit product on the whole band;
    -- only inside the thin region of this retained packet.
    apply T.fan s.walls held (Nat.succ_pos _) hdk
    rw [sum, Pi.mul_apply]
    exact T.mul (hx.mono le_sup_right r) (hy.mono le_sup_right r)
      (ix p.k_pos r) (iy (Nat.le_of_succ_le hdk) r) dy.pos hdk
      (retained_step s.walls retain dy.pos hdk)

end Propagator
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

/- ## Target-depth indicators

A convenient way to request a depth bound `f` on `U` is by the target
`U.indicator f`: outside `U` this only asks for depth zero.

Both Peel and Probe use depth rules formulated to allow targets of
such crude form. We collect a few estimates used for both. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open Set OAI.NumberTheory.Transcendence.Tensor
variable {U W : Set Plane} {f : Plane → ℝ} {P : Plane}

lemma indicator_union_le (P : Plane) :
    (U ∪ W).indicator f P ≤ max (U.indicator f P) (W.indicator f P) := by
  by_cases hp : P ∈ U ∪ W
  · rw [indicator_of_mem hp]
    rcases hp with hp | hp
    · rw [indicator_of_mem hp]
      exact le_max_left ..
    · rw [indicator_of_mem hp]
      exact le_max_right ..
  · rw [indicator_of_notMem hp,
      indicator_of_notMem (show P ∉ U from fun h => hp (.inl h))]
    exact le_max_left ..

variable {q : ℕ} {p : Params q}

lemma indicator_wall {K : Cell} (hf : ∀ P ∈ U, f P ≤ p.B ^ 4) (P : Plane) :
    (U ∩ (thin p K)ᶜ).indicator f P ≤ K.support P :=
  indicator_apply_le' (fun hp => (hf _ hp.1).trans (le_of_not_ge hp.2))
    (fun _ => K.support_nonneg_apply _)

/- Reaching a target by a sum of depths need only be checked
where both depths are small. -/
lemma via_small (p : Params q) {x y : ℝ}
    (hf : P ∈ U → f P ≤ p.B ^ 4) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : P ∈ U → x ≤ p.B ^ 4 → y ≤ p.B ^ 4 → f P ≤ x + y) :
    U.indicator f P ≤ x + y := by
  refine indicator_apply_le' (fun hp => ?_) (fun _ => add_nonneg hx hy)
  rcases le_total (p.B ^ 4) x with h1 | h1
  · exact (hf hp).trans (h1.trans (le_add_of_nonneg_right hy))
  rcases le_total (p.B ^ 4) y with h2 | h2
  · exact (hf hp).trans (h2.trans (le_add_of_nonneg_left hx))
  exact h hp h1 h2

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Tagged.lean -/
section

/- # Tags on regions in the plane

To propagate tags in the pulse circuit we want to reuse *the same*
induction and geometry as in probe-depth and knowledge propagation.
This means we want a calculus for regions of the **plane**, even
though tags are needed for momenta in the compactification.

We define `Tagged A i x U` for an arbitrary region `U` in the plane.
For regions described by linear constraints we can recover statements
in terms of the compactification; `Tracks U u` relates membership
in `U` to a test `u` on a (compactified) momentum `P`, via eventual
agreement along the rigid approximation filter converging to `P`.

* `Tracks.tagged_iff`: `Tagged A i x U` then means precisely passing the tag
  on all (compactified) momenta satisfying `u`.
* `Tagged.mul`: a product rule to show `Tagged A ...` on such a region.
  All the required geometric checks are in the plane. This works
  because rigid approximation respects *simultaneous* realizability
  in the plane of a momentum-addition triple.
* `Window.tracks_band`: a band has a test `u` as above, given by
  the same inequalities on the now extended horizontal coordinate.

For background on rigid approximation, see `Clock.Geometry.Rigid`. -/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open Filter Set
open OAI.NumberTheory.Transcendence.Tensor

variable {k : Type} [Field k] {m : ℕ}

/- Pass tag `i` at every momentum where `U` occurs frequently
along rigid approximation. -/
def Tagged (A : SpectralAlgebra k m) (i : ℕ) (x : A) (U : Set Plane) : Prop :=
  ∀ P : Momentum, ∀ᶠ p in P.rigid, p ∈ U → A.Pass i x P

/- Rigid-approximation compatibility of a region and a test. -/
def Tracks (U : Set Plane) (u : Momentum → Prop) : Prop :=
  ∀ P : Momentum, ∀ᶠ p in P.rigid, p ∈ U ↔ u P

variable {A : SpectralAlgebra k m} {i j : ℕ} {x y : A} {U V W : Set Plane} {u v : Momentum → Prop}

lemma Tracks.of_stable (hu : Momentum.Stable u)
    (h : ∀ p, p ∈ U ↔ u (Momentum.of p)) : Tracks U u :=
  fun P => (hu P).mono fun p hp => (h p).trans hp

lemma Tracks.inter (hu : Tracks U u) (hv : Tracks V v) :
    Tracks (U ∩ V) (fun P => u P ∧ v P) :=
  fun P => ((hu P).and (hv P)).mono fun _ hp => and_congr hp.1 hp.2

lemma Tracks.tagged_iff (h : Tracks U u) :
    Tagged A i x U ↔ ∀ P, u P → A.Pass i x P := by
  constructor
  · intro ht P hu
    obtain ⟨_, hp, hp'⟩ := ((h P).and (ht P)).exists
    exact hp' (hp.mpr hu)
  · intro ht P
    exact (h P).mono fun _ hp hmem => ht P (hp.mp hmem)

lemma Tagged.subset (h : Tagged A i x U) (hv : V ⊆ U) :
    Tagged A i x V :=
  fun P => (h P).mono fun _ hp hmem => hp (hv hmem)

lemma Tagged.union (h : Tagged A i x U) (h' : Tagged A i x V) :
    Tagged A i x (U ∪ V) :=
  fun P => ((h P).and (h' P)).mono fun _ hp hmem => Or.elim hmem hp.1 hp.2

/- A recipe to reach the joint tag of a product on a target `W` away from the origin:
use a tag of each operand, known respectively on `U` and `V`. If the operand tags
are at the cutoff outside `X` and `Y` respectively, only decompositions with momenta
in `X` and `Y` need to be treated. -/
lemma Tagged.mul {X Y : Set Plane} {w : Momentum → Prop}
    (hx : Tagged A i x U) (hy : Tagged A j y V)
    (hx' : Tagged A m x Xᶜ) (hy' : Tagged A m y Yᶜ)
    (hw : Tracks W w) (hne : (0 : Plane) ∉ W)
    (hgeom : ∀ p q : Plane, p + q ∈ W → p ∈ X → q ∈ Y → p ∈ U ∧ q ∈ V) :
    Tagged A (i + j) (x * y) W := by
  rw [hw.tagged_iff]
  intro P hp hfail
  obtain ⟨Px, Py, a, b, hadd, ha, hb, _, _, hab⟩ := A.product hfail
  have hwP := (hw P).mono fun _ h => h.mpr hp
  have hn : Px ≠ 0 ∨ Py ≠ 0 := by
    by_contra! h
    rw [h.1, h.2, Momentum.sumsTo_zero_right] at hadd
    rw [hadd, ← Momentum.of_zero, Momentum.rigid_of, eventually_pure] at hwP
    exact hne hwP
  -- Realize with simultaneous implications giving cutoff tags
  -- outside X,Y and target tags on U,V.
  obtain ⟨p, q, ⟨hX, hU⟩, ⟨hY, hV⟩, hW⟩ :=
    hadd.realize ((hx' Px).and (hx Px)) ((hy' Py).and (hy Py)) hwP
  obtain ⟨hp', hq'⟩ := hgeom p q hW
    (of_not_not fun h => hX h (A.spec_subset_last _ ha))
    (of_not_not fun h => hY h (A.spec_subset_last _ hb))
  -- The factor tags have to fit in budgets a,b.
  have hi : i ≤ a := le_of_not_gt fun h => hU hp' (A.spec_mono h ha)
  have hj : j ≤ b := le_of_not_gt fun h => hV hq' (A.spec_mono h hb)
  exact (add_le_add hi hj).not_gt (hab hn)

lemma Window.tracks_band {q : ℕ} {p : Params q} (w : Window p)
    {i : ℕ} (hi : 0 < i) (h : ℕ) :
    Tracks (w.band i h) (fun P => ∃ s : ℝ, P.s = s ∧ s / i ∈ w.trims h) := by
  let L := (w.left + h * (p.B ^ 8)⁻¹) * i
  let R := (w.right - h * (p.B ^ 8)⁻¹) * i
  have hreal (s : ℝ) :
      s / i ∈ w.trims h ↔ ((L : EReal) ≤ s ∧ (s : EReal) ≤ R) := by
    simp only [EReal.coe_le_coe_iff]
    exact and_congr (le_div_iff₀ (by positivity)) (div_le_iff₀ (by positivity))
  intro P
  filter_upwards [Momentum.stableObs_s.ge L P, Momentum.stableObs_s.le R P] with z hl hr
  change ((L : EReal) ≤ (Momentum.of z).s ↔ _) at hl
  change ((Momentum.of z).s ≤ (R : EReal) ↔ _) at hr
  change z 0 / i ∈ w.trims h ↔ _
  rw [hreal, ← Momentum.of_s, hl, hr]
  constructor
  · rintro ⟨hl, hr⟩
    have e : (P.s.toReal : EReal) = P.s :=
      EReal.coe_toReal
        (lt_of_le_of_lt hr (EReal.coe_lt_top _)).ne
        (lt_of_lt_of_le (EReal.bot_lt_coe _) hl).ne'
    exact ⟨_, e.symm, (hreal _).mpr (e.symm ▸ ⟨hl, hr⟩)⟩
  · rintro ⟨s, hs, hb⟩
    rw [hs]
    exact (hreal s).mp hb

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/ProbeSpec.lean -/
section

/- # Propagation: probe interface -/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor Probes

/- All main nodes (up to target degree and within height budget)
reach the seed depth. -/
def Setup.Seeded {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
    (s : Setup p V n (ZMod q)) (d : Depth q E) : Prop :=
  ∀ {i h x}, Derived s i h x → i ≤ p.k → h ≤ 4 * p.k →
    ∀ j, d.Has (d.ι (x j)) (p.seedDep i)

/- Outputs of probe propagation used in secant saturation. -/
structure ProbePropagation : Prop where
  /- Full precision for the scrambled input, horizontally dilated.
  Corresponds to (t:bbase). -/
  base {q : ℕ} [Fact q.Prime] {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
      (s : Setup p V n (ZMod q)) {d : Depth q E} :
    d.Supports V → ∀ {X : ℝ → ℝ}, (∀ t u, X t - X u ≤ p.B ^ 4 * |t - u|) →
    (∀ j, d.Has (d.ι (s.Y j)) (fun P => p.c * X (P 0))) →
    ∀ j, d.Has (d.ι (s.b j)) (fun P => p.c * p.k * X (P 0 / p.k))
  /- Propagate convex depth to all main nodes.
  Corresponds to the probe part of (t:prop), applied as in (t:good). -/
  seed {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
      (s : Setup p V n (ZMod q)) {d : Depth q E} :
    d.Supports V → (∀ j, d.Has (d.ι (s.Y j)) p.seedBase) → s.Seeded d

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/API.lean -/
section

/- # Depth transfer (statement)

The depth model abstracts the radial-probe calculus, `Supports` the
availability of depth from cell holdings. `Seeded` is the output of
probe propagation (t:good). See `boostDep` for the explicit region
and profile, as in (t:boost). -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)

/- Whenever all main nodes have the seed depth as provided by
propagation, the difference between a pulse output and the scrambled
input reaches the boosted depth. -/
def DepthTransfer : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
    {s : Setup p V n (ZMod q)} {D : Depth q E} {o : Sig n E (ZMod q)},
    Pulse s o → D.Supports V → s.Seeded D →
      ∀ j, D.Has (D.ι ((o - s.b) j)) p.boostDep

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Power.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Recovering the power

We apply filtered multiplication to each pair of bins, linearity across
the fans, and controller compatibility across the two branches. Then
cancel the lower packet in the graded quotient: we can even do this
locally, at each stage independently, because the product we compare
to is already made of two upward factors.

Thus in the quotient the pulse computes an ordinary power: the power
of a single representative. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}

/- Held vectors get their cell support; derived vectors at the relevant
degrees and heights are ready. -/
structure Context (s : Setup p V n (ZMod q)) (D : Depth q E) : Prop where
  cell : ∀ {U : Cell} {x : Sig n E (ZMod q)}, Held V U x → Deep p (lift D x) U.support
  ready : ∀ {i h : ℕ} {x}, Derived s i h x → i ≤ p.k → h ≤ 4 * p.k → Ready p D i x

variable {i h : ℕ} {x y : Sig n E (ZMod q)} {U : Cell}

namespace Context

variable (t : Context s D)

include t

theorem permWall : PermWall p D s.ctrl := by
  intro j
  let z := fun a => permEntry (ZMod q) s.ctrl a j
  have hz : Held V p.S z := fun a =>
    s.hctrl.map fun π => if j = π.symm a then 1 else 0
  exact (t.cell hz).mono p.S_lower

theorem wall_off {b : p.Bin} (hx : Held V (U ⊔ s.walls.poly b) x) :
    High p (lift D x) (off b) :=
  (t.cell (hx.mono le_sup_right)).high fun P h => h.2.trans (s.walls.wall b P h.1)

private theorem slope_tight (l : Tangent p p.psi) (hx : Ready p D i x)
    (hw : Held V U x) {S : Set Plane}
    (h : ∀ {P : Plane}, p.eta ≤ P 0 → U.support P ≤ p.B ^ 4 → P ∈ S) :
    l.Tight i (l.rep D i x) S := by
  refine (hx.tighten l ?_).enlarge Set.inter_subset_right
  refine (t.cell hw).high fun P hp => le_of_not_ge fun hs => hp.2 (h ?_ hs)
  exact le_trans (by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := @Rules.L true ((↑p.k : ℝ));
                         let aux1_1 := @Asym.natLe 2 p.k p.k_ge;
                         let aux1_2 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                             (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                             (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                         let aux1_3 : ℝ := @Rules.L true (p.B ^ 2);
                         let aux1_4 : ℝ := @Rules.L true ((p.B ^ 2)⁻¹);
                         show False from by linarith only [(show (1 : ℝ) ≤ (@Rules.L true p.B) from @chainWW 1 aux1_0
                             (@Rules.L true p.B) (@chainWW 1 (@Rules.L true 2) aux1_0 (@RealTerm.eqGe (@Rules.L true 2) 1
                             (@Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo))
                             (@liftLe true 2 ((↑p.k : ℝ)) aux1_1 aux1_2)) (@liftLe true ((↑p.k : ℝ)) p.B p.k_le
                             (@chainSW ((0 : ℝ)) 2 ((↑p.k : ℝ)) aux1_2 aux1_1))),
                             (show (aux1_3 : ℝ) < ((0 : ℝ)) from by linarith only [
                             (show (((0 : ℝ)) : ℝ) < aux1_4 from @chainWS ((0 : ℝ)) (@Rules.L true 1) aux1_4 (@RealTerm.eqGe
                             (@Rules.L true 1) ((0 : ℝ)) (@Rules.log_one_rule true)) (@liftLt true 1 ((p.B ^ 2)⁻¹)
                             (@Asym.realNLe ((p.B ^ 2)⁻¹) 1 premise1) @Rules.one_rule)),
                             (show (aux1_4 : ℝ) = -aux1_3 from (@Rules.inv_rules true (p.B ^ 2)).1)]),
                             (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                             (show (aux1_3 : ℝ) = (2 * (@Rules.L true p.B))
                             from (((@Rules.npowLit true p.B 2 rfl).2).2).1)]))) (zone_one hx.pos hp.1)

set_option maxRecDepth 10000 in
theorem slope_up (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kup x) :
    l.Tight i (l.rep D i x) (up p) :=
  t.slope_tight l hx hw fun h hs => (p.Kup_slope h hs).le

set_option maxRecDepth 10000 in
theorem slope_down (l : Tangent p p.psi) (hx : Ready p D i x) (hU : U = p.Kin ∨ U = p.Kdown)
    (hw : Held V U x) : l.Tight i (l.rep D i x) (down p) := by
  refine t.slope_tight l hx hw ?_
  rcases hU with rfl | rfl
  · exact fun h hs => (p.Kin_slope h hs).le
  · exact fun h hs => (p.Kdown_slope h hs).le

set_option maxRecDepth 10000 in
theorem upper (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kup x) :
    l.Tight i (l.rep D i x) {P | 0 ≤ P 1} := by
  refine ((hx.tight l).inter (t.slope_up l hx hw)).enlarge ?_
  rintro P ⟨hz, hs⟩
  have := (le_div_iff₀ (zone_pos hx.pos hz)).mp
    (show 0 ≤ slope P from le_trans (by linarith [p.g_pos]) hs)
  rwa [zero_mul] at this

set_option maxRecDepth 10000 in
theorem lower (l : Tangent p p.psi) (hx : Ready p D i x) (hw : Held V p.Kdown x) :
    l.Tight i (l.rep D i x) {P | P 1 < 0} := by
  refine ((hx.tight l).inter (t.slope_down l hx (.inr rfl) hw)).enlarge ?_
  rintro P ⟨hz, hs⟩
  have hn : slope P < 0 := lt_of_le_of_lt hs (by linarith [p.g_pos])
  have := (div_lt_iff₀ (zone_pos hx.pos hz)).mp hn
  rwa [zero_mul] at this

/- Branch output represents the product. -/
theorem branch (l : Tangent p p.psi) (hik : i + 1 ≤ p.k) (hh : h + 1 ≤ 4 * p.k)
    (hU : U = p.Kin ∨ U = p.Kdown) {g : Branch p n E (ZMod q)}
    (hg : g.Valid V s.walls U x y) (dx : Derived s 1 h x) (dy : Derived s i h y) :
    l.Cong (i + 1) (l.rep D (i + 1) (g.out (i + 1))) (l.rep D 1 x * l.rep D i y) := by
  have hcom : p.Kcom ≤ U := by
    rcases hU with rfl | rfl
    · exact p.Kcom_le_Kin
    · exact p.Kcom_le_Kdown
  have rx := t.ready dx (by omega) (by omega)
  have ry := t.ready dy (by omega) (by omega)
  have rout := t.ready (hg.derived_out hcom dx dy) hik hh
  have rb b := t.ready (hg.derived_x hcom dx b) rx.le (by omega)
  have rc c := t.ready (hg.derived_y dy c) ry.le (by omega)
  have rw' b c w (hw : w ∈ retained (i + 1) b c) :=
    t.ready (hg.derived_w hcom dx dy (mem_retained.mp hw)) hik hh
  -- Expand both factors into packet representatives.
  have mx : l.Cong 1 (l.rep D 1 x) (∑ b, l.rep D 1 (g.x b)) := by
    apply rx.cong
    rw [← hg.sum_x]
    exact Models.sum fun b _ => (rb b).models l
  have my : l.Cong i (l.rep D i y) (∑ c, l.rep D i (g.y c)) := by
    apply ry.cong
    rw [← hg.sum_y]
    exact Models.sum fun c _ => (rc c).models l
  -- Expand the output similarly, and compare at each pair of bins.
  refine (rout.cong (Models.sum fun b _ =>
    Models.sum fun c _ => Models.sum fun w hw => (rw' b c w hw).models l)).trans ?_
  have hm := mx.mul my
  rw [add_comm 1 i] at hm
  simp_rw [Finset.sum_mul, Finset.mul_sum] at hm
  refine (Cong.sum fun b _ => Cong.sum fun c _ => ?_).trans hm.symm
  exact multiply hik (rb b) (rc c)
    (t.wall_off (hg.held_x b)) (t.wall_off (hg.held_y c))
    (t.slope_down l (rb b) hU ((hg.held_x b).mono le_sup_left))
    (t.slope_up l (rc c) ((hg.held_y c).mono le_sup_left))
    (fun _ => mem_retained) (rw' b c)
    (fun w => t.wall_off (hg.held_w b c w)) (hg.sum_w b c)

variable {u a v : Sig n E (ZMod q)} {f : Fork p n E (ZMod q)}

theorem ready_u (hr : Run s u a i v) : Ready p D 1 u :=
  t.ready hr.derived_u p.k_pos (by have := p.k_pos; omega)

theorem ready_v (hr : Run s u a i v) (hik : i ≤ p.k) : Ready p D i v :=
  t.ready hr.derived hik (by omega)

/- The two branches combine to one multiplication. -/
theorem fork (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k) :
    l.Cong (i + 1) (l.rep D (i + 1) (f.raw s.ctrl (i + 1))) (l.rep D 1 u * l.rep D i v) := by
  -- Branch inputs, at height 3i+1.
  have dY : Derived s 1 (3 * i + 1) s.Y := Derived.input.mono (by omega)
  have dinv := hr.derived.perm s.hctrl_inv
  have da := hr.derived_a.mono (show 1 ≤ 3 * i + 1 by omega)
  have dv := hr.derived.mono (Nat.le_succ _)
  have rY := t.ready dY p.k_pos (by omega)
  have rb := t.ready s.derived_b p.k_pos (by omega)
  have ra := t.ready da p.k_pos (by omega)
  have rv := t.ready_v hr (by omega)
  have rinv := t.ready dinv rv.le (by omega)
  -- First branch, after permutation, represents b times v.
  have df := hf.fst.derived_out p.Kcom_le_Kin dY dinv
  have rf := t.ready df hik (by omega)
  have rp := t.ready (df.perm s.hctrl) hik (by omega)
  have first : l.Cong (i + 1) (l.rep D (i + 1) (scramble s.ctrl (f.fst.out (i + 1))))
      (l.rep D 1 s.b * l.rep D i v) := by
    refine (rf.action l rp t.permWall).trans ?_
    have br := t.branch l hik (by omega) (.inl rfl) hf.fst dY dinv
    refine (br.action t.permWall).trans ?_
    rw [map_mul, add_comm i 1]
    refine (rY.action l rb t.permWall).symm.mul ?_
    simpa only [act_inv, RingEquiv.apply_symm_apply] using
      (rv.action l rinv t.permWall.inv).action t.permWall
  -- Second branch represents a times v. Combine.
  have rs := t.ready (hf.snd.derived_out p.Kcom_le_Kdown da dv) hik (by omega)
  have second := t.branch l hik (by omega) (.inr rfl) hf.snd da dv
  have rr := t.ready (hr.derived_raw hf) hik (by omega)
  refine (rr.cong ((rp.models l).sub (rs.models l))).trans ((first.sub second).trans ?_)
  rw [← sub_mul, add_comm i 1]
  refine Cong.mul ?_ (rv.tight l).reflCong
  apply Cong.symm
  apply (t.ready_u hr).cong
  rw [← show s.b - a = u by rw [← hr.initial.sum_eq_signal, add_sub_cancel_right]]
  exact (rb.models l).sub (ra.models l)

/- The gap split of an already upper-localized result preserves it
modulo the ideal: possible shallowness of the difference would have to
be simultaneously upstairs and downstairs. -/
theorem gap {z : Sig n E (ZMod q)}
    (hz : Ready p D i z) (hx : Ready p D i x) (hy : Ready p D i y)
    (sp : Gap p V z x y) (h : l.Tight i (l.rep D i z) {P | 0 ≤ P 1}) :
    l.Cong i (l.rep D i x) (l.rep D i z) := by
  have hc : l.Cong i (l.rep D i y) (l.rep D i z - l.rep D i x) := by
    apply hy.cong
    rw [← show z - x = y by rw [← sp.sum_eq_signal, add_sub_cancel_left]]
    exact (hz.models l).sub (hx.models l)
  apply Cong.symm
  refine ⟨h.univ, ?_⟩
  exact ((hc.tight (t.lower l hy sp.held_down)).inter (h.sub (t.upper l hx sp.held_up))).enlarge
    (fun P hp => not_lt_of_ge (show 0 ≤ P 1 from hp.2) hp.1)

theorem step (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k)
    (sp : Gap p V (f.raw s.ctrl (i + 1)) x y) :
    l.Cong (i + 1) (l.rep D (i + 1) x) (l.rep D 1 u * l.rep D i v) := by
  have dz := hr.derived_raw hf
  have rz := t.ready dz hik (by omega)
  have rx := t.ready (dz.gap sp) hik (by omega)
  have ry := t.ready (dz.gap_down sp) hik (by omega)
  have hf' := t.fork l hr hf hik
  refine (t.gap rz rx ry sp (hf'.symm.tight ?_)).trans hf'
  rw [add_comm i 1]
  exact (t.upper l (t.ready_u hr) hr.initial.held_up).mul
    (t.upper l (t.ready_v hr (by omega)) hr.held) fun P hp Q hq =>
      show 0 ≤ P 1 + Q 1 from add_nonneg hp hq

theorem run (l : Tangent p p.psi) (hr : Run s u a i v) (hik : i ≤ p.k) :
    l.Cong i (l.rep D i v) ((l.rep D 1 u) ^ i) := by
  induction hr with
  | start sp =>
    rw [pow_one]
    exact ((t.ready_u (.start sp)).tight l).reflCong
  | step prev hf sp ih =>
    refine (t.step l prev hf hik sp).trans ?_
    rw [pow_succ', Nat.add_comm _ 1]
    exact ((t.ready_u prev).tight l).reflCong.mul (ih (by omega))

theorem raw (l : Tangent p p.psi) (hr : Run s u a i v)
    (hf : f.Valid s a v) (hik : i + 1 ≤ p.k) :
    l.Cong (i + 1) (l.rep D (i + 1) (f.raw s.ctrl (i + 1))) ((l.rep D 1 u) ^ (i + 1)) := by
  refine (t.fork l hr hf hik).trans ?_
  rw [pow_succ', Nat.add_comm i 1]
  exact ((t.ready_u hr).tight l).reflCong.mul (t.run l hr (by omega))

/- **Power in the graded quotient** (t:power, final degree). -/
theorem power (l : Tangent p p.psi) {o : Sig n E (ZMod q)} (ho : Pulse s o) :
    Ready p D p.k o ∧ ∃ u a, Gap p V s.b u a ∧ Ready p D 1 u ∧
      l.Cong p.k (l.rep D p.k o) ((l.rep D 1 u) ^ p.k) := by
  refine ⟨t.ready ho.derived le_rfl (by omega), ?_⟩
  rcases ho with ⟨_, ⟨u, a, _, hr, hf⟩, rfl⟩
  refine ⟨u, a, hr.initial, t.ready_u hr, ?_⟩
  have e := Nat.sub_add_cancel p.k_pos
  simpa only [e] using t.raw l hr hf e.le

end Context

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Boost.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Frobenius and the boost

The exponent in the power computation is a power of q, so *before*
passing to the quotient we have an exact identity: the power of a
representative plus that of the remainder recovers the genuine
signal. (No Frobenius fixed-point property on general
formal vectors is needed.) We check depth after this rewrite on the
contact set of the tangent, then take the finite maximum. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}

variable {o u a : Sig n E (ZMod q)}

theorem Deep.pow_k {x : Vec D n} {f : Plane → ℝ} (hx : Deep p x f) :
    Deep p (x ^ p.k) (fun P => p.k * f ((p.k : ℝ)⁻¹ • P)) := by
  obtain ⟨j, hj⟩ := p.k_pow
  intro a
  simp only [hj, Pi.pow_apply, Nat.cast_pow]
  exact ((hx a).pow j).mono fun _ => (mul_left_comm ..).le

private theorem high_unit (l : Tangent p p.psi) (hu : Ready p D 1 u) :
    High p ((l.rem D 1 u) ^ p.k) l.contact := by
  refine (hu.rem_high l).pow_k.high fun _ hp => ?_
  rw [cap_on (contact_strip_unit hp)]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.k_pos)

set_option maxRecDepth 10000 in
private theorem high_lower (l : Tangent p p.psi) (t : Context s D)
    (ha : Held V p.Kdown a) : High p (lift D a) l.contact := by
  refine (t.cell ha).high fun P hp => ?_
  have hz := contact_zone hp
  have h1 := zone_one p.k_pos hz
  refine le_trans ?_ (p.Kdown_lower (zone_pos p.k_pos hz)
    (le_trans (by linarith [p.g_pos]) hp.1.2.1))
  exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := p.B ^ 10 * P.ofLp 0;
      let aux1_1 : ℝ := @Rules.L true aux1_0;
      let aux1_2 : ℝ := @Rules.L true (p.B ^ 4);
      let aux1_3 := @Rules.mul_rules true (p.B ^ 10) (P.ofLp 0);
      let aux1_4 := (@Rules.npowLit true p.B 10 rfl).2;
      let aux1_5 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
      let aux1_6 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [(show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_5)];
      let aux1_7 := aux1_3.1 (aux1_4.1 (@chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_6 p.B_ge))
          (@chainSW ((0 : ℝ)) 1 (P.ofLp 0) @Rules.one_rule h1);
      let aux1_8 : ℝ := @Rules.L true (p.B ^ 10);
      let aux1_9 : ℝ := @Rules.Scale.K true 10000 1;
      let aux1_10 : ℝ := @Rules.L true (10 ^ 4);
      let aux1_11 : ℝ := @Rules.Scale.K true 2 1;
      let aux1_12 : ℝ := @Rules.Scale.K true 625 1;
      let aux1_13 : ℝ := @Rules.Scale.K true 5 1;
      let aux1_14 : ℝ := @Rules.L true (P.ofLp 0);
      show False from by linarith only [(show (aux1_1 : ℝ) < aux1_2 from @liftLt true aux1_0 (p.B ^ 4)
          (@Asym.realNLe (p.B ^ 4) aux1_0 premise1) aux1_7), (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
          (show ((@Rules.L true 1) : ℝ) = ((0 : ℝ)) from @Rules.log_one_rule true),
          (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
          (show (aux1_2 : ℝ) = (4 * (@Rules.L true p.B)) from (((@Rules.npowLit true p.B 4 rfl).2).2).1),
          (show (aux1_8 : ℝ) = (10 * (@Rules.L true p.B)) from aux1_4.2.1),
          (show (aux1_10 : ℝ) = aux1_9 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_5),
          (show (aux1_9 : ℝ) = ((4 * aux1_11) + aux1_12) from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
          (show (aux1_11 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
          (show (aux1_12 : ℝ) = (4 * aux1_13) from @Rules.Scale.Kpower true 625 4 5 rfl),
          (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_13) from (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
          (show (aux1_10 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_6),
          (show ((@Rules.L true 1) : ℝ) ≤ aux1_14 from @liftLe true 1 (P.ofLp 0) h1 @Rules.one_rule),
          (show (aux1_1 : ℝ) = (aux1_8 + aux1_14) from aux1_3.2.2.2.2.2.2.2.2.2.2.1 aux1_7)]))

variable [Fact q.Prime]

/- Frobenius fixes genuine vectors. -/
theorem pow_fix (p : Params q) (D : Depth q E) (u : Sig n E (ZMod q)) :
    (lift D u) ^ p.k = lift D u := by
  obtain ⟨j, hj⟩ := p.k_pow
  rw [← map_pow, hj]
  congr 1
  funext i e
  exact ZMod.pow_card_pow _

private theorem rem_pow :
    (l.rem D 1 u) ^ p.k = lift D u - (l.rep D 1 u) ^ p.k := by
  have hh (x y : Vec D n) : (x - y) ^ p.k = x ^ p.k - y ^ p.k := by
    obtain ⟨j, hj⟩ := p.k_pow
    rw [hj]
    funext i
    simp only [Pi.pow_apply, Pi.sub_apply]
    exact sub_pow_char_pow ..
  rw [rem, hh, pow_fix]

/- Boost for one tangent, on its contact set. -/
theorem Context.local_boost (t : Context s D) (l : Tangent p p.psi) (ho : Pulse s o) :
    Deep p (lift D (o - s.b)) (l.contact.indicator (goal p)) := by
  obtain ⟨ro, u, a, sp, ru, hc⟩ := t.power l ho
  have h :
      lift D (o - s.b) = (l.rep D p.k o - (l.rep D 1 u) ^ p.k) +
        (l.rem D p.k o - (l.rem D 1 u) ^ p.k - lift D a) := by
    rw [rem_pow, rem, ← sp.sum_eq_signal, map_sub, map_add]
    abel
  rw [h]
  apply Deep.add
  · refine (hc.err.sup Deep.bot).mono fun P => ?_
    by_cases hp : P ∈ l.contact
    · rw [Set.indicator_of_mem hp, ask_off (Set.notMem_empty _)]
      exact le_max_of_le_left (goal_bound hp)
    · rw [Set.indicator_of_notMem hp]
      exact le_max_right _ _
  · have hout : High p (l.rem D p.k o) l.contact :=
      (ro.rem_high l).restrict (contact_zone.trans zone_strip)
    refine ((hout.sub (high_unit l ru)).sub (high_lower l t sp.held_down)).mono fun P => ?_
    by_cases hp : P ∈ l.contact
    · rw [Set.indicator_of_mem hp, cap_on hp]
      exact goal_small hp
    · rw [Set.indicator_of_notMem hp]
      exact cap_nonneg

theorem Context.boost (t : Context s D) (ho : Pulse s o) (j : Fin n) :
    D.Has (D.ι ((o - s.b) j)) p.boostDep := by
  obtain ⟨S, hS⟩ := cover p
  refine Depth.cover_finset (fun l (_ : l ∈ S) => t.local_boost l ho j) fun P h => ?_
  have hp : P ∈ p.boostRegion := by
    by_contra hn
    rw [Params.boostDep, Set.indicator_of_notMem hn] at h
    exact lt_irrefl _ h
  obtain ⟨l, hl, hm⟩ := hS P hp
  refine ⟨l, hl, ?_⟩
  rw [Params.boostDep, Set.indicator_of_mem hp, Set.indicator_of_mem hm]
  simp only [goal, mul_assoc, le_refl]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Transfer.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # Depth transfer (t:transfer)

We conclude by unpacking the input bounds in units of c and applying
the localization result. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)

namespace Tangent

variable {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {D : Depth q E}
  {n : ℕ} {s : Setup p V n (ZMod q)}

set_option maxRecDepth 10000 in
private theorem cell_depth (hsup : D.Supports V) {U : Cell} {x : Sig n E (ZMod q)}
    (hx : Held V U x) : Deep p (lift D x) U.support :=
  fun j => (hsup (hx j)).mono fun P =>
    mul_le_of_le_one_left (U.support_nonneg P) (by exact (Classical.byContradiction
        (fun premise1 => let aux1_0 : ℝ := @Rules.L true ((↑p.k : ℝ));
                              let aux1_1 := @Asym.natLe 2 p.k p.k_ge;
                              let aux1_2 := show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))];
                              let aux1_3 : ℝ := @Rules.L true (p.B ^ 60);
                              let aux1_4 : ℝ := @Rules.L true ((p.B ^ 60)⁻¹);
                              show False from by linarith only [(show (1 : ℝ) ≤ (@Rules.L true p.B) from @chainWW 1 aux1_0
                                  (@Rules.L true p.B) (@chainWW 1 (@Rules.L true 2) aux1_0 (@RealTerm.eqGe (@Rules.L true 2) 1
                                  (@Rules.Scale.linear (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo))
                                  (@liftLe true 2 ((↑p.k : ℝ)) aux1_1 aux1_2)) (@liftLe true ((↑p.k : ℝ)) p.B p.k_le
                                  (@chainSW ((0 : ℝ)) 2 ((↑p.k : ℝ)) aux1_2 aux1_1))),
                                  (show (aux1_3 : ℝ) < ((0 : ℝ)) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < aux1_4 from @chainWS ((0 : ℝ)) (@Rules.L true 1) aux1_4 (@RealTerm.eqGe
                                  (@Rules.L true 1) ((0 : ℝ)) (@Rules.log_one_rule true)) (@liftLt true 1 ((p.B ^ 60)⁻¹)
                                  (@Asym.realNLe ((p.B ^ 60)⁻¹) 1 premise1) @Rules.one_rule)),
                                  (show (aux1_4 : ℝ) = -aux1_3 from (@Rules.inv_rules true (p.B ^ 60)).1)]),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (aux1_3 : ℝ) = (60 * (@Rules.L true p.B))
                                  from (((@Rules.npowLit true p.B 60 rfl).2).2).1)])))

set_option maxRecDepth 80000 in
private theorem context (hsup : D.Supports V) (hseed : s.Seeded D) : Context s D := by
  refine ⟨fun hx => cell_depth hsup hx, ?_⟩
  intro i h x hx hi hh
  have hband : Deep p (lift D x) (fun P => p.seedDep i P / p.c) :=
    fun j => (hseed hx hi hh j).mono fun _ => (mul_div_cancel₀ _ p.c_pos.ne').le
  refine ⟨hx.pos, hi, _, (cell_depth hsup hx.held).sup hband, ?_, ?_⟩
  · intro P
    apply le_max_of_le_left
    rw [mul_max_of_nonneg _ _ p.W_pos.le, mul_zero]
    exact max_le (p.Kcom.support_nonneg P) (p.Kcom_lower P)
  · intro P hp
    apply le_max_of_le_right
    rw [Params.seedDep, ite_eq_left ⟨hp.1, hp.2⟩, mul_assoc, mul_div_cancel_left₀ _ p.c_pos.ne']

end Tangent

/- **Depth transfer** for the filtered pulse in a depth model. -/
theorem depthTransfer : DepthTransfer := by
  intro q hq p E V n s D o ho hsup hseed
  exact (Tangent.context hsup hseed).boost ho

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Secant/Budget.lean -/
section

open OAI.NumberTheory.Transcendence.Arith.Scl OAI.NumberTheory.Transcendence.Shared.GenericPoint

/- # The two costs: integrands and pointwise comparison

This follows t:sat, with the extra input wall W(−T,−1) used to simplify
accounting. Our taper lies inside the band. The conditioning probe bill,
reflected and scaled, thus lies inside the q-adic shell. The available
`depth` on b should cover both this bill and a secant `gain` on the aperture.
We put the gain in only on the inner band. There the output probe, when
scaled to c(1+σ), can get its full depth transmitted to b by transferred
depth for o−b. Later we will compare costs in order to charge for this
transmission.

Pointwise on the shell:

```
  completion deficit + reflected bill + gain ≤ major
```

where `major` is homogeneous, with angular integral close to that of
the mirror integrand (r−s on 0 < s < r). Thus, combined with a mirror
lower bound on the copy cost, this should require payment for (almost)
the integral of the gain. -/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

/- ## The horizontal probing profile

We taper ψ to zero *inside* the trim budget, both on the conditioning probe
and on the output probe. In particular the conditioning probe is supported
on the exact horizontal band [1,q]. -/

section

lemma kpos : (0 : ℝ) < p.k := Nat.cast_pos.mpr p.k_pos

include p in
lemma qtwo : (2 : ℝ) ≤ q := by exact_mod_cast p.q_ge

include p in
lemma qone : (1 : ℝ) ≤ q := le_trans (by norm_num) (qtwo p)

/- ψ with a cutoff at distance `a` from each endpoint. -/
def taper (a s : ℝ) : ℝ :=
  max (min (p.psi s) (p.B ^ 4 * min (s - (1 + a)) (q - a - s))) 0

variable {a s : ℝ}

lemma taper_nonneg : 0 ≤ taper p a s := le_max_right _ _

lemma taper_pos (h : 0 < taper p a s) :
    1 + a < s ∧ s < q - a ∧ taper p a s ≤ p.psi s := by
  have ht := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  have hm := pos_of_mul_pos_right (lt_min_iff.mp ht).2 (pow_nonneg p.B_pos.le _)
  exact ⟨sub_pos.mp (lt_min_iff.mp hm).1, sub_pos.mp (lt_min_iff.mp hm).2,
    (max_eq_left ht.le).le.trans (min_le_left _ _)⟩

lemma taper_eq (ha : 0 ≤ a) (hs : 1 + a + p.eta / 4 ≤ s)
    (hs' : s ≤ q - a - p.eta / 4) :
    taper p a s = p.psi s := by
  have heta := p.eta_pos
  have hs₁ : 1 ≤ s := by linarith
  have hs₂ : s ≤ q := by linarith
  have hm : p.psi s ≤ p.B ^ 4 * min (s - (1 + a)) (q - a - s) := by
    calc
      _ ≤ (q : ℝ) := (p.psi_upper (by positivity)).trans hs₂
      _ ≤ p.B ^ 4 * (p.eta / 4) := by exact (Classical.byContradiction (fun premise1 => let aux1_0 : ℝ := (100 * (↑q : ℝ) : ℝ);
                              let aux1_1 : ℝ := @Rules.L true aux1_0;
                              let aux1_2 := @chainSW ((0 : ℝ)) 2 (((↑q : ℝ) : ℝ)) (show (((0 : ℝ)) : ℝ) < 2 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show (2 : ℝ) = (2 * 1) from @Rules.Scale.linear 2 1 false 2 0 (@Rules.Scale.nat 2))])
                                  (@Asym.natLe 2 q p.q_ge);
                              let aux1_3 := @Rules.Scale.left 100 (((↑q : ℝ) : ℝ)) false 100 1 (@Rules.Scale.nat 100);
                              let aux1_4 : ℝ := @Rules.L true (p.B ^ 4);
                              let aux1_5 := (@Rules.npowLit true p.B 4 rfl).2;
                              let aux1_6 : ℝ := @Rules.L true (p.B ^ 2);
                              let aux1_7 : ℝ := @Rules.L true ((p.B ^ 2)⁻¹);
                              let aux1_8 := @Rules.inv_rules true (p.B ^ 2);
                              let aux1_9 : ℝ := @Rules.Scale.K true 4 1;
                              let aux1_10 : ℝ := @Rules.Scale.K true 1 4;
                              let aux1_11 := (@Rules.npowLit true p.B 2 rfl).2;
                              let aux1_12 : ℝ := @Rules.Scale.K true 2 1;
                              let aux1_13 : ℝ := @Rules.Scale.K true 10000 1;
                              let aux1_14 : ℝ := @Rules.L true (10 ^ 4);
                              let aux1_15 := @Rules.Scale.pow 10 4 10 1 (@Rules.Scale.nat 10);
                              let aux1_16 : ℝ := @Rules.Scale.K true 625 1;
                              let aux1_17 : ℝ := @Rules.Scale.K true 25 1;
                              let aux1_18 : ℝ := @Rules.Scale.K true 100 1;
                              let aux1_19 : ℝ := @Rules.Scale.K true 5 1;
                              let aux1_20 := show (((0 : ℝ)) : ℝ) < (10 ^ 4) from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((10 ^ 4) : ℝ) = (10000 * 1) from @Rules.Scale.linear (10 ^ 4) 1 false 10000 0 aux1_15)];
                              let aux1_21 : ℝ := @Rules.L true (((↑q : ℝ) : ℝ));
                              let aux1_22 : ℝ := @Rules.L true ((p.B ^ 2)⁻¹ * 4⁻¹);
                              let aux1_23 := @Rules.Scale.right ((p.B ^ 2)⁻¹) 4⁻¹ false 1 4 (@Rules.Scale.inv 4 false 4 1
                                  (@Rules.Scale.nat 4));
                              let aux1_24 := @chainSW ((0 : ℝ)) (10 ^ 4) p.B aux1_20 p.B_ge;
                              let aux1_25 := aux1_8.2.1 (aux1_11.1 aux1_24);
                              let aux1_26 : ℝ := p.B ^ 4 * ((p.B ^ 2)⁻¹ / 4);
                              let aux1_27 : ℝ := @Rules.L true aux1_26;
                              let aux1_28 : ℝ := p.B ^ 4 * (p.B ^ 2)⁻¹;
                              let aux1_29 : ℝ := p.B ^ 4 * ((p.B ^ 2)⁻¹ * 4⁻¹ * 1);
                              let aux1_30 : ℝ := (p.B ^ 2)⁻¹ * 4⁻¹ * 1;
                              let aux1_31 := @Monomial.Proof.merge (p.B ^ 4) ((p.B ^ 2)⁻¹ * 4⁻¹) (p.B ^ 4 * 1) aux1_30 aux1_29
                                  (@Monomial.Proof.single (p.B ^ 4)) (@Monomial.Proof.single ((p.B ^ 2)⁻¹ * 4⁻¹))
                                  (@Monomial.Proof.takeL (p.B ^ 4) 1 aux1_30 aux1_30 (@Monomial.Proof.left aux1_30));
                              let aux1_32 := show (((0 : ℝ)) : ℝ) < aux1_26 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < aux1_28 from (@Rules.mul_rules true (p.B ^ 4) ((p.B ^ 2)⁻¹)).1
                                  (aux1_5.1 aux1_24) aux1_25), (show ((4 * aux1_26) : ℝ) = aux1_28
                                  from @Monomial.Proof.dist (p.B ^ 4) (4 * ((p.B ^ 2)⁻¹ * 4⁻¹)) ((p.B ^ 2)⁻¹)
                                  (4 * aux1_26) aux1_28 (@Monomial.Proof.scale (p.B ^ 4) 4 ((p.B ^ 2)⁻¹ * 4⁻¹) aux1_26
                                  (@Monomial.Proof.join (p.B ^ 4 * ((p.B ^ 2)⁻¹ * 4⁻¹)) aux1_26 aux1_29 aux1_31 aux1_31))
                                  (@Monomial.Proof.rfl' aux1_28) (@Rules.Scale.linear ((p.B ^ 2)⁻¹ * 4⁻¹)
                                  ((p.B ^ 2)⁻¹) false 1 3 aux1_23))];
                              show False from by linarith only [(show (aux1_1 : ℝ) ≤
                                  (@Rules.L true p.B) from @liftLe true aux1_0 p.B p.q_bound
                                  (show (((0 : ℝ)) : ℝ) < aux1_0 from by linarith only [
                                  (show (((0 : ℝ)) : ℝ) < (((↑q : ℝ) : ℝ)) from aux1_2),
                                  (show (aux1_0 : ℝ) = (100 * (((↑q : ℝ) : ℝ)))
                                  from @Rules.Scale.linear aux1_0 (((↑q : ℝ) : ℝ)) false 100 0 aux1_3)])),
                                  (show (((0 : ℝ)) : ℝ) < 1 from @Rules.one_rule),
                                  (show ((@Rules.L true 2) : ℝ) = 1 from @Rules.Scale.linear
                                  (@Rules.L true 2) 1 false 1 0 @Rules.Scale.logTwo),
                                  (show (aux1_4 : ℝ) = (4 * (@Rules.L true p.B)) from aux1_5.2.1),
                                  (show (aux1_7 : ℝ) = (-aux1_6) from aux1_8.1),
                                  (show (aux1_10 : ℝ) = (-aux1_9) from @Rules.Scale.Kinv true 4),
                                  (show (aux1_6 : ℝ) = (2 * (@Rules.L true p.B)) from aux1_11.2.1),
                                  (show (aux1_9 : ℝ) = (2 * aux1_12) from @Rules.Scale.Kpower true 4 2 2 rfl),
                                  (show (aux1_12 : ℝ) = (@Rules.L true 2) from @Rules.Scale.K2 true),
                                  (show (aux1_14 : ℝ) = aux1_13 from @Rules.Scale.liftUnit true (10 ^ 4) false 10000 1 aux1_15),
                                  (show (aux1_13 : ℝ) = ((4 * aux1_12) + aux1_16)
                                  from @Rules.Scale.Kproduct true 10000 4 2 625 rfl rfl),
                                  (show (aux1_18 : ℝ) = ((2 * aux1_12) + aux1_17)
                                  from @Rules.Scale.Kproduct true 100 2 2 25 rfl rfl),
                                  (show (aux1_16 : ℝ) = (4 * aux1_19) from @Rules.Scale.Kpower true 625 4 5 rfl),
                                  (show (aux1_17 : ℝ) = (2 * aux1_19) from @Rules.Scale.Kpower true 25 2 5 rfl),
                                  (show ((594 * (@Rules.L true 2)) : ℝ) ≤ (256 * aux1_19) from
                                  (@Rules.Scale.enclose true 5 256 594 595 rfl rfl).1),
                                  (show (aux1_14 : ℝ) ≤ (@Rules.L true p.B) from @liftLe true (10 ^ 4) p.B p.B_ge aux1_20),
                                  (show (aux1_1 : ℝ) = (aux1_21 + aux1_18) from
                                  (@Rules.Scale.lift true aux1_0 (((↑q : ℝ) : ℝ)) false 100 1 aux1_3 rfl).1 aux1_2),
                                  (show (aux1_22 : ℝ) = (aux1_7 + aux1_10) from
                                  (@Rules.Scale.lift true ((p.B ^ 2)⁻¹ * 4⁻¹) ((p.B ^ 2)⁻¹) false 1 4 aux1_23 rfl).1 aux1_25),
                                  (show (aux1_27 : ℝ) < aux1_21 from @liftLt true aux1_26 (((↑q : ℝ) : ℝ))
                                  (@Asym.realNLe (((↑q : ℝ) : ℝ)) aux1_26 premise1) aux1_32),
                                  (show (aux1_27 : ℝ) = (aux1_4 + aux1_22) from (((((((((((@Rules.mul_rules true (p.B ^ 4)
                                  ((p.B ^ 2)⁻¹ / 4)).2).2).2).2).2).2).2).2).2).2).1 aux1_32)]))
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_min (by linarith) (by linarith))
        (pow_nonneg p.B_pos.le _)
  rw [taper, min_eq_left hm, max_eq_left (p.psi_nonneg hs₁ hs₂)]

lemma taper_bdd (ha : 0 ≤ a) : taper p a s ≤ q := by
  rcases le_or_gt (taper p a s) 0 with h | h
  · exact h.trans (by positivity)
  obtain ⟨hs₁, hs₂, hle⟩ := taper_pos p h
  exact hle.trans ((p.psi_upper (by linarith)).trans (by linarith))

lemma taper_lipschitz (a : ℝ) :
    LipschitzWith ⟨p.B ^ 4, pow_nonneg p.B_pos.le _⟩ (taper p a) := by
  have left := LipschitzWith.id.sub (.const (1 + a))
  have right := (LipschitzWith.const (q - a)).sub .id
  have edge := (lipschitzWith_smul (p.B ^ 4)).comp (left.min right)
  refine ((p.psi_lipschitz.min edge).max (.const 0)).weaken ?_
  rw [add_zero, zero_add, max_self, mul_one]
  refine max_le (max_le ?_ ?_) bot_le
  · change (1 : ℝ) ≤ p.B ^ 4
    exact one_le_pow₀ (le_trans (by norm_num) p.B_ge)
  · change ‖p.B ^ 4‖ ≤ p.B ^ 4
    rw [Real.norm_of_nonneg (pow_nonneg p.B_pos.le _)]

lemma continuous_taper (a : ℝ) : Continuous (taper p a) :=
  (taper_lipschitz p a).continuous

end

/- ## The conditioning bill -/

/- Conditioning probe on Y. -/
def seed (P : Plane) := p.c * taper p 0 (P 0)

/- Available via the input walls (after weakening). -/
def yWall (P : Plane) := max (max (P 0 + P 1) (-p.T * P 0 - P 1)) 0

def bill (P : Plane) := max (seed p P - yWall p P) 0

/- ## The shell, available depth and completion deficit -/

def rho (P : Plane) :=
  max |P 0| (|P 1| / (p.T + 1)) / p.k

def shell : Set Plane := rho p ⁻¹' Set.Icc 1 q

/- Baseline depth of b available by conditioning and powering. -/
def baseline (P : Plane) := p.c * p.k * taper p 0 (P 0 / p.k)

/- Reflected, rescaled bill. -/
def reclaim (P : Plane) :=
  max (baseline p P - max (max (P 0 - P 1) (P 1 - p.T * P 0)) 0) 0

def beta := 1 - 3 * q * p.eta

def band : Set ℝ := Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta)

/- Region of the targeted gain. -/
def target : Set Plane := (rho p ⁻¹' band p) ∩ aperture

def gain : Plane → ℝ :=
  (target p).indicator (fun P => p.c * p.sigma * beta p * P 0)

/- Available via the common wall W(−1,0). -/
def wall (P : Plane) := max (-p.W * P 0) 0

def depth (P : Plane) := wall p P + reclaim p P + gain p P

def deficit (P : Plane) := max (P 1 - P 0 - depth p P) 0

/- Homogeneous majorant; close to mirror integrand. -/
def major (P : Plane) :=
  max (P 1 - P 0 - wall p P)
    (max (2 * p.c * P 0 - max (P 0 - P 1) 0) 0)

/- ## Elementary facts -/

private lemma B_ge : 1 ≤ p.B := le_trans (by norm_num) p.B_ge

lemma T_ge : 3 ≤ p.T :=
  (le_trans (by norm_num) p.B_ge).trans (le_self_pow₀ (B_ge p) (by decide))

lemma W_ge : 1 ≤ p.W := one_le_pow₀ (B_ge p)

lemma sigma_le : p.sigma ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (B_ge p))

lemma c_le : p.c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (B_ge p))

lemma beta_nonneg : 0 ≤ beta p := by
  rw [beta, Params.eta, sub_nonneg, ← div_eq_mul_inv, div_le_one (pow_pos p.B_pos _)]
  exact le_trans (by linarith [p.q_bound, qtwo p]) (le_self_pow₀ (B_ge p) (by decide))

lemma beta_le : beta p ≤ 1 :=
  sub_le_self _ (mul_nonneg (by positivity) p.eta_pos.le)

lemma endpoints : 1 + 2 * p.eta ≤ q - 2 * p.eta := by
  have : p.eta ≤ 4⁻¹ := inv_anti₀ (by norm_num)
    (le_trans (le_trans (by norm_num) p.B_ge) (le_self_pow₀ (B_ge p) (by decide)))
  linarith [qtwo p]

variable {P : Plane}

lemma band_subset : band p ⊆ Set.Icc 1 q :=
  Set.Icc_subset_Icc (by linarith [p.eta_pos]) (by linarith [p.eta_pos])

set_option maxRecDepth 10000 in
lemma rho_pos (h : P ≠ 0) : 0 < rho p P := by
  suffices 0 < max |P 0| (|P 1| / (p.T + 1)) from div_pos this (kpos p)
  rw [lt_max_iff, abs_pos, div_pos_iff_of_pos_right (by linarith [T_ge p]), abs_pos]
  contrapose! h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

set_option maxRecDepth 10000 in
private lemma rho_eq (hs : 0 ≤ P 0) (hr : 0 ≤ P 1)
    (h : P 1 ≤ P 0 * (p.T + 1)) :
    rho p P = P 0 / p.k := by
  rw [rho, abs_of_nonneg hs, abs_of_nonneg hr,
    max_eq_left ((div_le_iff₀ (by linarith [T_ge p])).mpr h)]

lemma rho_smul (a : ℝ) (ha : 0 ≤ a) (P : Plane) : rho p (a • P) = a * rho p P := by
  simp only [rho, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
    mul_div_assoc, ← mul_max_of_nonneg _ _ ha]

lemma target_band (h : P ∈ target p) : P 0 / p.k ∈ band p := by
  obtain ⟨hs, hr, hle⟩ := h.2
  rw [← rho_eq p hs.le (by linarith) (hle.trans (by
    rw [mul_comm (P 0)]
    exact mul_le_mul_of_nonneg_right (by linarith [T_ge p]) hs.le))]
  exact h.1

lemma gain_nonneg : 0 ≤ gain p P :=
  Set.indicator_nonneg (s := target p) (fun _ h =>
    mul_nonneg (mul_nonneg (mul_nonneg p.c_pos.le p.sigma_pos.le) (beta_nonneg p))
      h.2.1.le) _

lemma wall_nonneg : 0 ≤ wall p P := le_max_right _ _

lemma reclaim_nonneg : 0 ≤ reclaim p P := le_max_right _ _

lemma depth_nonneg (P : Plane) : 0 ≤ depth p P := add_nonneg (add_nonneg (wall_nonneg p) (reclaim_nonneg p)) (gain_nonneg p)

lemma reclaim_le : reclaim p P ≤ baseline p P :=
  max_le (sub_le_self _ (le_max_right _ _))
    (mul_nonneg (mul_nonneg p.c_pos.le (kpos p).le) (taper_nonneg p))

set_option maxRecDepth 10000 in
private lemma reclaim_pos (h : 0 < reclaim p P) :
    0 < P 0 ∧ P ∈ shell p ∧ reclaim p P ≤ p.c * P 0 - max (P 0 - P 1) 0 := by
  -- Where reclamation is positive, the horizontal coordinate lies in the band.
  have ht := pos_of_mul_pos_right (h.trans_le (reclaim_le p))
    (mul_nonneg p.c_pos.le (kpos p).le)
  obtain ⟨hs₁, hs₂, hle⟩ := taper_pos p ht
  rw [add_zero] at hs₁
  rw [sub_zero] at hs₂
  have ht₀ : 0 < P 0 / p.k := by positivity
  have hs := (div_pos_iff_of_pos_right (kpos p)).mp ht₀
  have hbase : baseline p P ≤ p.c * P 0 := by
    rw [baseline, mul_assoc, mul_comm (p.k : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (kpos p)).mp (hle.trans (p.psi_upper ht₀.le))) p.c_pos.le
  -- Also both reflected walls are small, controlling the vertical coordinate.
  have hx := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  refine ⟨hs, ?_, ?_⟩
  · have hb := hbase.trans (mul_le_of_le_one_left hs.le (c_le p))
    obtain ⟨hlo, hhi⟩ := max_lt_iff.mp (max_lt_iff.mp ((sub_pos.mp hx).trans_le hb)).1
    change rho p P ∈ Set.Icc 1 (q : ℝ)
    rw [rho_eq p hs.le (by linarith only [hlo]) (by linarith only [hhi])]
    exact ⟨hs₁.le, hs₂.le⟩
  · rw [reclaim, max_eq_left hx.le]
    exact sub_le_sub hbase (max_le_max (le_max_left _ _) le_rfl)

set_option maxRecDepth 10000 in
lemma reclaim_support : Function.support (reclaim p) ⊆ shell p :=
  fun _ h => (reclaim_pos p (lt_of_le_of_ne (reclaim_nonneg p) (Ne.symm h))).2.1

set_option maxRecDepth 10000 in
lemma reclaim_zero (hs : P 0 ≤ 0) : reclaim p P = 0 :=
  le_antisymm (le_of_not_gt fun h => (reclaim_pos p h).1.not_ge hs) (reclaim_nonneg p)

/- ## Pointwise comparison -/

set_option maxRecDepth 10000 in
lemma reclaim_gain_le : reclaim p P + gain p P ≤ major p P := by
  -- Drop the mirror term of the majorant.
  apply le_max_of_le_right
  by_cases ht : P ∈ target p
  · obtain ⟨hs, hr, -⟩ := ht.2
    have hc := mul_nonneg p.c_pos.le hs.le
    have d : max (P 0 - P 1) 0 = 0 := max_eq_right (by linarith)
    have hgain : gain p P ≤ p.c * P 0 := by
      rw [gain, Set.indicator_of_mem ht, mul_assoc p.c]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.c_pos.le
        ((mul_le_of_le_one_left (beta_nonneg p) (sigma_le p)).trans (beta_le p))) hs.le
    apply le_max_of_le_left
    rcases le_or_gt (reclaim p P) 0 with h | h
    · linarith
    · linarith [(reclaim_pos p h).2.2]
  · rw [gain, Set.indicator_of_notMem ht, add_zero]
    rcases le_or_gt (reclaim p P) 0 with h | h
    · exact le_max_of_le_right h
    obtain ⟨hs, -, hb⟩ := reclaim_pos p h
    apply le_max_of_le_left
    linarith [mul_nonneg p.c_pos.le hs.le]

lemma deficit_le (P : Plane) : deficit p P ≤ major p P - (reclaim p P + gain p P) := by
  refine max_le ?_ (sub_nonneg.mpr (reclaim_gain_le p))
  rw [depth, add_assoc, ← sub_sub]
  exact sub_le_sub (le_max_left _ _) le_rfl

/- ## Pieces for certifying the depth -/

lemma depth_wall (hs : P 0 ≤ 0) : depth p P = wall p P := by
  have ht : P ∉ target p := fun h => h.2.1.not_ge hs
  rw [depth, gain, Set.indicator_of_notMem ht, reclaim_zero p hs, add_zero, add_zero]

set_option maxRecDepth 80000 in
private lemma wall_zero (hs : 0 ≤ P 0) : wall p P = 0 :=
  max_eq_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.W_pos.le) hs)

lemma depth_baseline (hs : 0 ≤ P 0) (ht : P ∉ target p) : depth p P ≤ baseline p P := by
  rw [depth, gain, Set.indicator_of_notMem ht, wall_zero p hs, add_zero, zero_add]
  exact reclaim_le p

lemma taper_band (hs : P ∈ target p) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ p.eta) :
    taper p a (P 0 / p.k) = p.psi (P 0 / p.k) := by
  obtain ⟨hs₁, hs₂⟩ := target_band p hs
  exact taper_eq p ha (by linarith) (by linarith)

set_option maxRecDepth 10000 in
lemma depth_boosted (ht : P ∈ target p) :
    depth p P ≤ p.c * (1 + p.sigma) * p.k * p.psi (P 0 / p.k) := by
  rw [depth, wall_zero p ht.2.1.le, zero_add]
  calc
    _ ≤ baseline p P + p.c * p.sigma * (p.psi (P 0 / p.k) * p.k) := by
      refine add_le_add (reclaim_le p) ?_
      rw [gain, Set.indicator_of_mem ht, mul_assoc (p.c * _)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.c_pos.le p.sigma_pos.le)
      obtain ⟨hl, hu⟩ := band_subset p (target_band p ht)
      rw [← div_le_iff₀ (kpos p), mul_div_assoc]
      exact p.psi_lower hl hu
    _ = _ := by rw [baseline, taper_band p ht le_rfl p.eta_pos.le]; ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Supports.lean -/
section

/- # Depth support from holdings -/

section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
variable {q : ℕ} {E : Type} {V : View Plane E}

/- Holdings over a cell supply depth given by its support function,
after any probe stack. -/
theorem Tariff.supports (D : Tariff q V) (X : Batch q E) :
    (D.depth X).Supports V := by
  intro K x hx
  refine Depth.cover_finset (s := K.vertices) (g := fun a P ↦ ⟪a, P⟫)
    (fun _ ha ↦ D.holds X (hx _ (K.vertices_subset ha))) ?_
  intro P _
  rw [K.support_eq]
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' K.vertices_nonempty (fun z ↦ ⟪z, P⟫)
  exact ⟨a, ha, he.le⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

end
