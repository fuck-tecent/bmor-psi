import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Int.GCD
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkSymmetrization
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/RationalPhaseSeparation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem exists_reduced_phase_approximation (θ : ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ (a : ℤ) (r : ℕ), 0 < r ∧ r ≤ Q ∧ a.natAbs.Coprime r ∧
      |θ - (a : ℝ) / r| ≤ 1 / (((Q : ℝ) + 1) * r) ∧
      |θ - (a : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2 := by
  obtain ⟨q, hq, hqQ⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hQ
  have hr : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hQ' : (q.den : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hcast : (q : ℝ) = (q.num : ℝ) / q.den := by exact Rat.cast_def q
  refine ⟨q.num, q.den, q.pos, hqQ, q.reduced, ?_, ?_⟩
  · simpa only [hcast] using hq
  · apply (show |θ - (q.num : ℝ) / q.den| ≤ 1 / (((Q : ℝ) + 1) * q.den) by
      simpa only [hcast] using hq).trans
    apply one_div_le_one_div_of_le (by positivity : 0 < (q.den : ℝ) ^ 2)
    nlinarith


theorem rational_phase_shift_separation (θ : ℝ) (a δ k : ℤ) (r : ℕ)
    (hr : 0 < r) (hcop : a.natAbs.Coprime r) (hδ : δ ≠ 0)
    (hshort : 2 * |(δ : ℝ)| ≤ r)
    (happrox : |θ - (a : ℝ) / r| ≤ 1 / (r : ℝ) ^ 2) :
    1 / (2 * (r : ℝ)) ≤ |(δ : ℝ) * θ - k| := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hn : δ * a - (r : ℤ) * k ≠ 0 := by
    intro heq
    have heq' : δ * a = (r : ℤ) * k := sub_eq_zero.mp heq
    have hd : r ∣ δ.natAbs * a.natAbs := by
      refine ⟨k.natAbs, ?_⟩
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs heq'
    have hdδ : r ∣ δ.natAbs := hcop.symm.dvd_of_dvd_mul_right hd
    have hle : r ≤ δ.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hδ) hdδ
    have hleR : (r : ℝ) ≤ |(δ : ℝ)| := by
      have hh : (r : ℝ) ≤ δ.natAbs := by exact_mod_cast hle
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hh
    linarith
  have hnon : (1 : ℝ) ≤ |((δ * a - (r : ℤ) * k : ℤ) : ℝ)| := by
    have hh : (1 : ℝ) ≤ (δ * a - (r : ℤ) * k).natAbs := by
      exact_mod_cast Int.natAbs_pos.mpr hn
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hh
  have heq : ((δ * a - (r : ℤ) * k : ℤ) : ℝ) =
      (r : ℝ) * ((δ : ℝ) * θ - k) - (r : ℝ) * δ * (θ - (a : ℝ) / r) := by
    push_cast
    field_simp
    ring
  have habs : |(r : ℝ) * ((δ : ℝ) * θ - k) -
      (r : ℝ) * δ * (θ - (a : ℝ) / r)| ≤
      |(r : ℝ) * ((δ : ℝ) * θ - k)| +
        |(r : ℝ) * δ * (θ - (a : ℝ) / r)| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le ((r : ℝ) * ((δ : ℝ) * θ - k))
        (-((r : ℝ) * δ * (θ - (a : ℝ) / r)))
  rw [← heq] at habs
  simp only [abs_mul, abs_of_pos hrR] at habs
  have herr := mul_le_mul_of_nonneg_left happrox
    (show 0 ≤ (r : ℝ) * |(δ : ℝ)| by positivity)
  have hratio : (r : ℝ) * |(δ : ℝ)| * (1 / (r : ℝ) ^ 2) = |(δ : ℝ)| / r := by
    field_simp
  rw [hratio] at herr
  have hhalf : |(δ : ℝ)| / r ≤ 1 / 2 := (div_le_iff₀ hrR).mpr (by linarith)
  apply (div_le_iff₀ (show 0 < 2 * (r : ℝ) by positivity)).mpr
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/SmallKernelQuadraticSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem small_kernel_quadratic_sum_bound (q W : ℕ) [NeZero q]
    (g : ZMod q → ℂ) (hg : ∀ x, ¬IsUnit x → g x = 0)
    (henergy : (∑ x : ZMod q, ‖g x‖ ^ 2) ≤ q)
    (a : ZMod q) (weight : ℕ → ℂ) (B C N : ℝ)
    (hB : 0 ≤ B) (hN : 0 < N)
    (hq : (q : ℝ) ≤ N) (hW : (W : ℝ) ≤ C * N)
    (hw : ∀ w ∈ Finset.Ioc 0 W, ‖weight w‖ ≤ B) :
    ‖(N : ℂ)⁻¹ * ∑ w ∈ Finset.Ioc 0 W, g (a * (w : ZMod q) ^ 2) * weight w‖ ≤
      B * (C + 1) * Real.sqrt ((2 : ℝ) ^ (q.primeFactors.card + 1)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let D := Real.sqrt ((2 : ℝ) ^ (q.primeFactors.card + 1))
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hperiod := periodic_residue_sum_le q W (fun x => ‖g (a * x ^ 2)‖)
    (fun x => norm_nonneg _)
  have hnorm := square_pullback_norm_le q g hg henergy a
  have hsum : ‖∑ w ∈ Finset.Ioc 0 W, g (a * (w : ZMod q) ^ 2) * weight w‖ ≤
      B * (((W : ℝ) / q + 1) * (D * q)) := by
    calc
      _ ≤ ∑ w ∈ Finset.Ioc 0 W, ‖g (a * (w : ZMod q) ^ 2) * weight w‖ := norm_sum_le _ _
      _ ≤ ∑ w ∈ Finset.Ioc 0 W, B * ‖g (a * (w : ZMod q) ^ 2)‖ := by
        apply Finset.sum_le_sum
        intro w hw'
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hw w hw') (norm_nonneg _)
      _ = B * (∑ w ∈ Finset.Ioc 0 W, ‖g (a * (w : ZMod q) ^ 2)‖) := (Finset.mul_sum _ _ _).symm
      _ ≤ B * (((W : ℝ) / q + 1) * (D * q)) :=
        mul_le_mul_of_nonneg_left (hperiod.trans
          (mul_le_mul_of_nonneg_left hnorm (by positivity))) hB
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  apply (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)).trans
  have heq : N⁻¹ * (B * (((W : ℝ) / q + 1) * (D * q))) = B * D * (((W : ℝ) + q) / N) := by
    field_simp [hN.ne', hq0.ne']
  rw [heq]
  have hratio : ((W : ℝ) + q) / N ≤ C + 1 := by
    apply (div_le_iff₀ hN).mpr
    nlinarith
  exact (mul_le_mul_of_nonneg_left hratio (mul_nonneg hB hD)).trans_eq (by ring)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/RootCollisions.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem sum_uniform_mass (s : Finset ℕ) (hs : s.Nonempty) :
    (∑ _a ∈ s, (1 / (s.card : ℝ))) = 1 := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel hc

noncomputable def uniformResidueCollision (s : Finset ℕ) (p : ℕ) : ℝ :=
  ∑ r ∈ Finset.range p, (residueMass s (fun _ => 1 / (s.card : ℝ)) p r) ^ 2

theorem uniformResidueCollision_lower (s : Finset ℕ) (hs : s.Nonempty)
    {p : ℕ} (hp : 0 < p) : 1 / (p : ℝ) ≤ uniformResidueCollision s p := by
  have hmass := residueMass_total s (fun _ => 1 / (s.card : ℝ)) hp
  rw [sum_uniform_mass s hs] at hmass
  have hrange : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
  simpa only [Finset.card_range, uniformResidueCollision] using
    inverse_card_le_collision (Finset.range p)
      (residueMass s (fun _ => 1 / (s.card : ℝ)) p) hrange hmass

theorem uniformResidueCollision_upper (P s : Finset ℕ) (hs : s.Nonempty)
    (D : ℕ) (hD : 1 ≤ D) (hP : ∀ p ∈ P, p.Prime)
    (hdiam : ∀ a ∈ s, ∀ b ∈ s, Nat.dist a b ≤ D) :
    (∑ p ∈ P, Real.log (p : ℝ) * uniformResidueCollision s p) ≤
      Real.log (D : ℝ) + (1 / (s.card : ℝ)) * ∑ p ∈ P, Real.log (p : ℝ) := by
  exact residue_collision_bound_of_diameter P s (fun _ => 1 / (s.card : ℝ)) D
    (1 / (s.card : ℝ)) hD hP hdiam (fun _ _ => by positivity)
    (sum_uniform_mass s hs) (fun _ _ => le_rfl)


theorem uniformResidueCollision_lower_of_disjoint_images (s t : Finset ℕ)
    (hs : s.Nonempty) (ht : t.Nonempty) {p : ℕ} (hp : 0 < p)
    (f g : ℕ → ℕ)
    (hf : ∀ a ∈ s, f a < p) (hg : ∀ b ∈ t, g b < p)
    (hfc : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ a ≡ b [MOD p])
    (hgc : ∀ a ∈ t, ∀ b ∈ t, g a = g b ↔ a ≡ b [MOD p])
    (hdisjoint : Disjoint (s.image f) (t.image g)) :
    4 / (p : ℝ) ≤ uniformResidueCollision s p + uniformResidueCollision t p := by
  classical
  let S := s.image f
  let T := t.image g
  have hS : S.Nonempty := hs.image f
  have hT : T.Nonempty := ht.image g
  have hmaps : ∀ a ∈ s, f a ∈ S := fun a ha => Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hmapt : ∀ a ∈ t, g a ∈ T := fun a ha => Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hcard : S.card + T.card ≤ p := by
    rw [← Finset.card_union_of_disjoint hdisjoint, ← Finset.card_range p]
    apply Finset.card_le_card
    intro r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (hf a ha)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (hg a ha)
  have hmasss : (∑ r ∈ S, fiberMass s (fun _ => 1 / (s.card : ℝ)) f r) = 1 := by
    rw [sum_fiberMass s S _ f hmaps]
    exact sum_uniform_mass s hs
  have hmasst : (∑ r ∈ T, fiberMass t (fun _ => 1 / (t.card : ℝ)) g r) = 1 := by
    rw [sum_fiberMass t T _ g hmapt]
    exact sum_uniform_mass t ht
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hcard' : (S.card : ℝ) + T.card ≤ p := by exact_mod_cast hcard
  calc
    _ ≤ 1 / (S.card : ℝ) + 1 / (T.card : ℝ) :=
      four_div_le_inverse_add_inverse hSpos hTpos hcard'
    _ ≤ (∑ r ∈ S, (fiberMass s (fun _ => 1 / (s.card : ℝ)) f r) ^ 2) +
        (∑ r ∈ T, (fiberMass t (fun _ => 1 / (t.card : ℝ)) g r) ^ 2) :=
      (add_le_add) (inverse_card_le_collision S _ hS hmasss)
        (inverse_card_le_collision T _ hT hmasst)
    _ = _ := by
      rw [fiberMass_sq_eq_residueMass_sq s S _ f hp hmaps hfc,
        fiberMass_sq_eq_residueMass_sq t T _ g hp hmapt hgc]
      rfl


theorem uniformResidueCollision_lower_of_scaled_disjoint {p : ℕ} [Fact p.Prime]
    (s t : Finset ℕ) (hs : s.Nonempty) (ht : t.Nonempty) (c : ZMod p) (hc : c ≠ 0)
    (hdisjoint : Disjoint (s.image (fun a : ℕ => (a : ZMod p)))
      (t.image (fun b : ℕ => c * (b : ZMod p)))) :
    4 / (p : ℝ) ≤ uniformResidueCollision s p + uniformResidueCollision t p := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let f : ℕ → ℕ := fun a => (a : ZMod p).val
  let g : ℕ → ℕ := fun b => (c * (b : ZMod p)).val
  apply uniformResidueCollision_lower_of_disjoint_images s t hs ht hp f g
  · intro a _
    exact ZMod.val_lt _
  · intro b _
    exact ZMod.val_lt _
  · intro a _ b _
    exact (ZMod.val_injective p).eq_iff.trans (ZMod.natCast_eq_natCast_iff a b p)
  · intro a _ b _
    constructor
    · intro hab
      exact (ZMod.natCast_eq_natCast_iff a b p).mp
        (mul_left_cancel₀ hc (ZMod.val_injective p hab))
    · intro hab
      apply congrArg ZMod.val
      rw [(ZMod.natCast_eq_natCast_iff a b p).mpr hab]
  · apply Finset.disjoint_left.mpr
    intro r hr hs'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hs'
    apply Finset.disjoint_left.mp hdisjoint
      (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    exact Finset.mem_image.mpr ⟨b, hb, ZMod.val_injective p heq⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/SplitCollision.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem split_collision_lower_bound (P R : Finset ℕ) (β₁ β₂ : ℕ → ℝ)
    (hRP : R ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (hbase : ∀ p ∈ P, 2 / (p : ℝ) ≤ β₁ p + β₂ p)
    (hsplit : ∀ p ∈ R, 4 / (p : ℝ) ≤ β₁ p + β₂ p) :
    2 * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) +
      2 * (∑ p ∈ R, Real.log (p : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ P, Real.log (p : ℝ) * (β₁ p + β₂ p) := by
  classical
  have hindicator :
      (∑ p ∈ P, if p ∈ R then Real.log (p : ℝ) / (p : ℝ) else 0) =
      ∑ p ∈ R, Real.log (p : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_filter]
    congr 1
    exact Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hRP)
  calc
    _ = ∑ p ∈ P, Real.log (p : ℝ) *
        (2 / (p : ℝ) + if p ∈ R then 2 / (p : ℝ) else 0) := by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
      have hfirst : (∑ p ∈ P, Real.log (p : ℝ) * (2 / (p : ℝ))) =
          2 * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      have hsecond : (∑ p ∈ P,
          if p ∈ R then Real.log (p : ℝ) * (2 / (p : ℝ)) else 0) =
          2 * ∑ p ∈ R, Real.log (p : ℝ) / (p : ℝ) := by
        rw [← hindicator, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs <;> ring
      rw [hfirst, hsecond]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_left _
        (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le))
      by_cases hpr : p ∈ R
      · simp only [hpr, ite_true]
        calc
          2 / (p : ℝ) + 2 / (p : ℝ) = 4 / (p : ℝ) := by ring
          _ ≤ β₁ p + β₂ p := hsplit p hpr
      · simp only [hpr, ite_false, add_zero]
        exact hbase p hp


theorem split_collision_scale_bound (P R : Finset ℕ) (β₁ β₂ : ℕ → ℝ)
    (L η C : ℝ) (hRP : R ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (hbase : ∀ p ∈ P, 2 / (p : ℝ) ≤ β₁ p + β₂ p)
    (hsplit : ∀ p ∈ R, 4 / (p : ℝ) ≤ β₁ p + β₂ p)
    (hL : 0 ≤ L) (hη : η ≤ 1 / 1000)
    (hmertens : (1 / 2 - 5 * η) * L - C ≤
      ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ))
    (hsplitmass : (3 / 100) * L ≤ ∑ p ∈ R, Real.log (p : ℝ) / (p : ℝ))
    (hupper : (∑ p ∈ P, Real.log (p : ℝ) * (β₁ p + β₂ p)) ≤ (101 / 100) * L) :
    L ≤ 50 * C := by
  have hlower := split_collision_lower_bound P R β₁ β₂ hRP hP hbase hsplit
  have hηL := mul_le_mul_of_nonneg_right hη hL
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/RootContradiction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem root_population_scale_bound (P R s t : Finset ℕ)
    (hs : s.Nonempty) (ht : t.Nonempty) (Ds Dt : ℕ)
    (hDs : 1 ≤ Ds) (hDt : 1 ≤ Dt)
    (hdiamS : ∀ a ∈ s, ∀ b ∈ s, Nat.dist a b ≤ Ds)
    (hdiamT : ∀ a ∈ t, ∀ b ∈ t, Nat.dist a b ≤ Dt)
    (L η C : ℝ) (hRP : R ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (c : (p : ℕ) → ZMod p) (hc : ∀ p ∈ R, c p ≠ 0)
    (hdisjoint : ∀ p ∈ R,
      Disjoint (s.image (fun a : ℕ => (a : ZMod p)))
        (t.image (fun b : ℕ => c p * (b : ZMod p))))
    (hL : 0 ≤ L) (hη : η ≤ 1 / 1000)
    (hmertens : (1 / 2 - 5 * η) * L - C ≤
      ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ))
    (hsplitmass : (3 / 100) * L ≤ ∑ p ∈ R, Real.log (p : ℝ) / (p : ℝ))
    (hbudget : Real.log (Ds : ℝ) + Real.log (Dt : ℝ) +
      (1 / (s.card : ℝ) + 1 / (t.card : ℝ)) * ∑ p ∈ P, Real.log (p : ℝ) ≤
        (101 / 100) * L) :
    L ≤ 50 * C := by
  apply split_collision_scale_bound P R (uniformResidueCollision s)
    (uniformResidueCollision t) L η C hRP hP
  · intro p hp
    have hp' := (hP p hp).pos
    calc
      2 / (p : ℝ) = 1 / (p : ℝ) + 1 / (p : ℝ) := by ring
      _ ≤ uniformResidueCollision s p + uniformResidueCollision t p :=
        (add_le_add) (uniformResidueCollision_lower s hs hp')
          (uniformResidueCollision_lower t ht hp')
  · intro p hp
    let : Fact p.Prime := ⟨hP p (hRP hp)⟩
    exact uniformResidueCollision_lower_of_scaled_disjoint s t hs ht (c p)
      (hc p hp) (hdisjoint p hp)
  · exact hL
  · exact hη
  · exact hmertens
  · exact hsplitmass
  · have hS := uniformResidueCollision_upper P s hs Ds hDs hP hdiamS
    have hT := uniformResidueCollision_upper P t ht Dt hDt hP hdiamT
    calc
      _ = (∑ p ∈ P, Real.log (p : ℝ) * uniformResidueCollision s p) +
          (∑ p ∈ P, Real.log (p : ℝ) * uniformResidueCollision t p) := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ ≤ (Real.log (Ds : ℝ) + (1 / (s.card : ℝ)) * ∑ p ∈ P, Real.log (p : ℝ)) +
          (Real.log (Dt : ℝ) + (1 / (t.card : ℝ)) * ∑ p ∈ P, Real.log (p : ℝ)) :=
        (add_le_add) hS hT
      _ ≤ (101 / 100) * L := by linarith

end Ostmann

end OAI

end
