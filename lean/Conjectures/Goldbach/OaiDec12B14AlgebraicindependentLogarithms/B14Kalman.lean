import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Galois
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Defs
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Levels
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.
-- Adapted for the Goldbach module layout and strict checks.

-- MixedTate.Kalman
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman
open Arith Matrix

variable (s : ℕ) (p : Nat.Primes) (K : IntermediateField ℚ ℂ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Win (gal : GK K →* GL ι (ZMod (level s p))) (e : ι → ℤ) :
    ℕ → Set (ι → ZMod (level s p)) → Prop
  | 0, W => W.ncard ≤ lastWidth s
  | d+1, W =>
      Often (Real.exp (-((s:ℝ)^2))) fun g =>
        ∃ hg : g ∈ GK K, ∃ W', Win gal e d W' ∧
          ∀ x ∈ W, ∃ c : ℕ, c ≤ primary s p ∧
            (gal ⟨g, hg⟩).val *ᵥ x + (fun i => c * (e i : ZMod (level s p))) ∈ W'

structure Test (P : GL ι ℂ) (B : ℝ) (f : ι → qbar) (e v : ι → ℤ) : Prop where
  dim_le : Fintype.card ι ^ 2 ≤ s
  prime_le : p.val ≤ s
  field_le : Module.finrank ℚ K ≤ 2 ^ s
  height_ge : 1 ≤ B
  defined_over (i : ι) : (f i : ℂ) ∈ K
  height_le : affineHeight f ≤ B
  impulse_le (i : ι) : ‖e i‖ ≤ 2 ^ s
  tiny : ‖(fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ)))‖ ≤
    Real.exp (-(precision s * B))
  lift_le (i : ι) : ‖v i‖ * (alphabet s : ℝ) ^ 100 ≤ level s p
  separation : Real.exp (-B) ≤
    ‖(fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (v i : ℂ)))‖

def Obstacle (P : GL ι ℂ) (gal : GK K →* GL ι (ZMod (level s p))) (B : ℝ) : Prop :=
  ∀ f e v, Test s p K P B f e v →
  ∀ d : ℕ, (d:ℝ) ≤ Real.exp ((s:ℝ)^2) →
  ∀ W, (∀ t : ℕ, (fun i => t * (v i : ZMod (level s p))) ∈ W) →
  ¬ Win s p K gal e d W

def project (s : ℕ) (p : Nat.Primes) : ZMod (level s p) →+* ZMod (primary s p) :=
  ZMod.castHom (primary_dvd_level s p) _

def reachable (gal : GK K →* GL ι (ZMod (level s p))) (e : ι → ℤ) :
    Submodule (ZMod (primary s p)) (ι → ZMod (primary s p)) :=
  Submodule.span _ (Set.range fun g =>
    ((gal g).val.map (project s p)) *ᵥ (fun i => (e i : ZMod (primary s p))))

def Rigid (P : GL ι ℂ) (gal : GK K →* GL ι (ZMod (level s p))) (B : ℝ) : Prop :=
  ∀ f e v, Test s p K P B f e v →
  (fun i => (v i : ZMod (primary s p))) ∉ reachable s p K gal e

def ControlLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes) (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (P : GL ι ℂ) (gal : GK K →* GL ι (ZMod (level s p))) (_ : Continuous gal)
    (B : ℝ), Obstacle s p K P gal B → Rigid s p K P gal B

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end
end

-- MixedTate.Kalman.Reach
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman
open Arith Matrix

def ReachLaw : Prop :=
  ∀ᶠ s in Filter.atTop,
  ∀ (p : Nat.Primes), p.val ≤ s →
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K], Module.finrank ℚ K ≤ 2 ^ s →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ^ 2 ≤ s →
  ∀ (gal : GK K →* GL ι (ZMod (level s p))), Continuous gal →
  ∀ e, ∃ d : ℕ, (d:ℝ) ≤ Real.exp ((s:ℝ)^2) ∧
    Win s p K gal e d {x | (fun i => project s p (x i)) ∈ reachable s p K gal e}

variable {s : ℕ} {p : Nat.Primes} {K : IntermediateField ℚ ℂ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {gal : GK K →* GL ι (ZMod (level s p))} {e : ι → ℤ}

lemma self_mem_reachable :
    (fun i => (e i : ZMod (primary s p))) ∈ reachable s p K gal e := by
  apply Submodule.subset_span
  refine ⟨1, ?_⟩
  simp

lemma project_mul_mem {v : ι → ℤ}
    (h : (fun i => (v i : ZMod (primary s p))) ∈ reachable s p K gal e) (t : ℕ) :
    (fun i => project s p (t * (v i : ZMod (level s p)))) ∈ reachable s p K gal e := by
  simp only [map_mul, map_natCast, map_intCast]
  exact Submodule.smul_mem _ (t : ZMod (primary s p)) h

theorem ControlLaw.assemblyStep (h : ReachLaw) : ControlLaw := by
  filter_upwards [h] with s h
  intro p K hK ι _ _ P gal continuous B obs f e v test reaches
  obtain ⟨d, hd, win⟩ := h p test.prime_le K test.field_le ι test.dim_le gal continuous e
  exact obs f e v test d hd _ (fun t => project_mul_mem reaches t) win

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end
end

-- MixedTate.LoopD.Lower
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LoopD

open Arith MixedTate.Kalman Matrix
open Real (exp)

variable {b : Type} [Fintype b]

structure Admissible (s : ℕ) (K : IntermediateField ℚ ℂ)
    (B : ℝ) (f : b → qbar) (e : b → ℤ) : Prop where
  dim_le : Fintype.card b ^ 2 ≤ s
  field_le : Module.finrank ℚ K ≤ 2 ^ s
  height_ge : 1 ≤ B
  defined_over (i : b) : (f i : ℂ) ∈ K
  height_le : affineHeight f ≤ B
  impulse_le (i : b) : ‖e i‖ ≤ 2 ^ s

variable [DecidableEq b]

def reading (P : GL b ℂ) (f : b → qbar) (e : b → ℤ) : ℂ :=
  (fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ)))

def Lower (s : ℕ) (K : IntermediateField ℚ ℂ) (P : GL b ℂ) (B : ℝ) : Prop :=
  ∀ f e, Admissible s K B f e → reading P f e ≠ 0 →
    exp (-(precision s * B)) < ‖reading P f e‖

variable {s : ℕ} {K : IntermediateField ℚ ℂ}
variable {P : GL b ℂ} {B : ℝ} {f : b → qbar} {e : b → ℤ}

theorem admissible_of_test {p : Nat.Primes} {v : b → ℤ}
    (t : Test s p K P B f e v) : Admissible s K B f e :=
  { t with }

omit [DecidableEq b] in
theorem Admissible.mono (a : Admissible s K B f e)
    {B' : ℝ} (h : B ≤ B') : Admissible s K B' f e :=
  { a with
    height_ge := a.height_ge.trans h
    height_le := a.height_le.trans h }

theorem lower_of_ne
    (ne : ∀ B' ≥ B, ∀ f e, Admissible s K B' f e →
      ‖reading P f e‖ ≠ exp (-(precision s * B'))) :
    Lower s K P B := by
  intro f e a h
  by_contra! hle
  have hx : 0 < ‖reading P f e‖ := norm_pos_iff.mpr h
  have hp : 0 < precision s := by rw [precision_def]; positivity
  let B' := -Real.log ‖reading P f e‖ / precision s
  have hb : B ≤ B' := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    simpa only [neg_neg] using neg_le_neg ((Real.log_le_iff_le_exp hx).mpr hle)
  apply ne B' hb f e (a.mono hb)
  rw [mul_comm]
  unfold B'
  rw [div_mul_cancel₀ _ hp.ne', neg_neg, Real.exp_log hx]

end OAI.NumberTheory.Transcendence.LoopD
end
end
end
