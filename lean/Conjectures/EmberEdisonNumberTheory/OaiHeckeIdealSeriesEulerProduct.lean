import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace

/- Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original modules DirichletL/IdealEuler and Transcendence/Arith/Artin/AnalyticDedekind.
SPDX-License-Identifier: Apache-2.0. -/

noncomputable section

namespace OAI.SevenEighths.PortedIdealEuler

open Filter NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Artin
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K]
variable (a : Ideal (𝓞 K) →*₀ ℂ) {s : ℂ}

def weight (s : ℂ) (I : Ideal (𝓞 K)) : ℂ := a I * Dedekind.weight K s I

private theorem weight_mul (I J : Ideal (𝓞 K)) :
    weight a s (I * J) = weight a s I * weight a s J := by
  simp only [weight, Dedekind.weight, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  ring

def restrictedWeight (S : Finset (FinPlace K)) (I : Ideal (𝓞 K)) : ℂ :=
  if ∀ v ∈ S, ¬ v.asIdeal ∣ I then weight a s I else 0

private theorem norm_omit_le (ha : ∀ I, ‖a I‖ ≤ 1) (S : Finset (FinPlace K)) (I : Ideal (𝓞 K)) :
    ‖restrictedWeight a (s := s) S I‖ ≤ ‖Dedekind.weight K s I‖ := by
  unfold restrictedWeight
  split
  · rw [weight, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha I)
  · simp

private theorem weight_omit_mul (S : Finset (FinPlace K)) {v : FinPlace K}
    (hv : v ∉ S) (I : Ideal (𝓞 K)) :
    restrictedWeight a (s := s) S (v.asIdeal * I) = weight a s v.asIdeal * restrictedWeight a (s := s) S I := by
  have he : (∀ w ∈ S, ¬ w.asIdeal ∣ v.asIdeal * I) ↔ (∀ w ∈ S, ¬ w.asIdeal ∣ I) := by
    refine forall_congr' fun w => forall_congr' fun hw => ?_
    have h : ¬ w.asIdeal ∣ v.asIdeal := fun hd =>
      hv ((HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le (w.isPrime.ne_top) (Ideal.dvd_iff_le.mp hd))).symm ▸ hw)
    simp only [w.prime.dvd_mul, h, false_or]
  simp only [restrictedWeight, he]
  split
  · exact weight_mul a _ _
  · rw [mul_zero]

theorem excise (ha : ∀ I, ‖a I‖ ≤ 1) (S : Finset (FinPlace K)) (hs : 1 < s.re) :
    (∑' I, restrictedWeight a (s := s) S I) =
      (∏ v ∈ S, (1 - weight a s v.asIdeal)) * ∑' I, weight a s I := by
  have hw (T : Finset (FinPlace K)) : Summable (restrictedWeight a (s := s) T) :=
    (Dedekind.weight_sum K hs).summable.norm.of_norm_bounded (norm_omit_le a ha T)
  induction S using Finset.induction_on with
  | empty => simp [restrictedWeight]
  | @insert v S hv ih =>
    rw [Finset.prod_insert hv, mul_assoc, ← ih, sub_mul, one_mul]
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← (hw S).tsum_sub (hw _)]
    have hI := mul_right_injective₀ v.prime.ne_zero
    rw [← hI.tsum_eq (f := fun I => restrictedWeight a (s := s) S I - restrictedWeight a (s := s) (insert v S) I)]
    · rw [← tsum_mul_left]
      refine tsum_congr fun I => ?_
      rw [weight_omit_mul a S hv, show restrictedWeight a (s := s) (insert v S) (v.asIdeal * I) = 0 from
        ite_eq_right (fun h => h v (by simp) (dvd_mul_right ..)), sub_zero]
    · intro I hI
      by_cases hd : v.asIdeal ∣ I
      · obtain ⟨J, rfl⟩ := hd
        exact ⟨J, rfl⟩
      · simp [restrictedWeight, hd] at hI

private theorem excise_tendsto (ha : ∀ I, ‖a I‖ ≤ 1) (hs : 1 < s.re) :
    Tendsto (fun S : Finset (FinPlace K) =>
      (∏ v ∈ S, (1 - weight a s v.asIdeal)) * ∑' I, weight a s I) atTop (𝓝 1) := by
  simp_rw [← fun S => excise a ha S hs]
  rw [show (1 : ℂ) = ∑' I : Ideal (𝓞 K), if I = 1 then (1 : ℂ) else 0 from by simp]
  refine tendsto_tsum_of_dominated_convergence (Dedekind.weight_sum K hs).summable.norm
    (fun I => ?_) (Eventually.of_forall (norm_omit_le a ha))
  refine tendsto_nhds_of_eventually_eq ?_
  split
  · next h =>
    subst I
    exact Eventually.of_forall fun S => by
      rw [restrictedWeight, ite_eq_left (fun v _ => v.prime.not_dvd_one)]
      have htop : a ⊤ = 1 := by rw [← Ideal.one_eq_top, map_one]
      simp [weight, Dedekind.weight, htop]
  · next hI =>
    by_cases hz : I = 0
    · subst I
      have hbot : a ⊥ = 0 := show a 0 = 0 from map_zero a
      exact Eventually.of_forall fun S => by simp [restrictedWeight, weight, hbot]
    obtain ⟨M, hM, hm⟩ := Ideal.exists_le_maximal I (by simpa using hI)
    let v : FinPlace K := ⟨M, hM.isPrime, ne_bot_of_le_ne_bot hz hm⟩
    filter_upwards [eventually_ge_atTop ({v} : Finset (FinPlace K))] with S hS
    exact ite_eq_right (fun h => h v (hS (by simp)) (Ideal.dvd_iff_le.mpr hm))

theorem euler_result (K : Type) [Field K] [NumberField K] (a : Ideal (𝓞 K) →*₀ ℂ)
    (ha : ∀ I, ‖a I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    let L := ∑' I, weight a s I
    L ≠ 0 ∧ HasProd (fun v : FinPlace K => (1 - weight a s v.asIdeal)⁻¹) L ∧
      ∀ S : Finset (FinPlace K), (∑' I, restrictedWeight a (s := s) S I) =
        (∏ v ∈ S, (1 - weight a s v.asIdeal)) * L := by
  intro L
  have h := excise_tendsto a ha hs
  change Tendsto (fun S : Finset (FinPlace K) =>
    (∏ v ∈ S, (1 - weight a s v.asIdeal)) * L) atTop (𝓝 1) at h
  refine ⟨?_, ?_, fun S => excise a ha S hs⟩
  · intro hz
    have hzero : Tendsto (fun _ : Finset (FinPlace K) => (0 : ℂ)) atTop (𝓝 1) := by
      simpa only [hz, mul_zero] using h
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hzero)
  · rw [← div_one L]
    refine Tendsto.congr' ?_ (tendsto_const_nhds.div h one_ne_zero)
    filter_upwards [h.eventually_ne one_ne_zero] with S hS
    dsimp
    rw [Finset.prod_inv_distrib, mul_comm _ L, ← div_div,
      div_self (right_ne_zero_of_mul hS), one_div]

end OAI.SevenEighths.PortedIdealEuler

theorem Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealSeriesEulerProduct :
    (by
      classical
      exact ∀ (K : Type) [Field K] [NumberField K],
        let O := NumberField.RingOfIntegers K
        ∀ a : Ideal O →*₀ ℂ, (∀ I, ‖a I‖ ≤ 1) →
          ∀ s : ℂ, 1 < s.re →
          let w := fun I : Ideal O => a I * (I.absNorm : ℂ) ^ (-s)
          let L := ∑' I : Ideal O, w I
          L ≠ 0 ∧
          HasProd (fun v : IsDedekindDomain.HeightOneSpectrum O => (1 - w v.asIdeal)⁻¹) L ∧
          ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum O),
            (∑' I : Ideal O, if ∀ v ∈ S, ¬ v.asIdeal ∣ I then w I else 0) =
              (∏ v ∈ S, (1 - w v.asIdeal)) * L) := by
  classical
  intro K _ _ O a ha s hs w L
  exact OAI.SevenEighths.PortedIdealEuler.euler_result K a ha hs
