import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Units
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Geometry

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Generators (Apache-2.0). -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

section PID

variable [IsPrincipalIdealRing (𝓞 K)]

theorem gen_ht_le (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ I : Ideal (𝓞 K),
      ht (gen I) ≤ C * (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := gen_emb_bounds K
  refine ⟨geoConst K * C, one_le_mul_of_one_le_of_one_le (one_le_geoConst K) hC, fun I => ?_⟩
  rw [mul_assoc]
  refine (ht_le_norm_emb _).trans (mul_le_mul_of_nonneg_left ?_ (geoConst_pos K).le)
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun v => (hb I v).2)

/-- Division by the chosen generator at its natural scale. -/
theorem gen_div_bound (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Ideal (𝓞 K)) (y : 𝓞 K),
      (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) * ht y ≤ C * ht (gen I * y) := by
  obtain ⟨C, hC, hb⟩ := gen_emb_bounds K
  refine ⟨C * (geoConst K) ^ 2, one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (one_le_geoConst K)), fun I y => ?_⟩
  have hp := zero_lt_one.trans_le hC
  have h := ht_mul_inverse (y := y) (by positivity) (fun v => (hb I v).1)
  rw [div_mul_eq_mul_div] at h
  rw [mul_assoc, mul_comm C]
  exact (div_le_iff₀ hp).mp h

theorem exists_small_generator (K : Type) [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ I : Ideal (𝓞 K), I ≠ 0 → ∃ x : 𝓞 K,
      spanI x = I ∧ ht x ≤ C * (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := gen_ht_le K
  exact ⟨C, hC, fun I _ => ⟨gen I, spanI_gen I, hb I⟩⟩

/-- Inject the ideals into an integral coordinate cube of the right radius. -/
theorem card_idealBall_le (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, ((idealBall K X).card : ℝ) ≤ C * X := by
  obtain ⟨C, hC, hb⟩ := gen_ht_le K
  refine ⟨(2 * C + 3) ^ deg K, one_le_pow₀ (by linarith), fun X => ?_⟩
  by_cases hX : X = 0
  · have he : idealBall K X = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr (fun I hI => ?_)
      obtain ⟨h0, hn⟩ := mem_idealBall.mp hI
      exact h0 (Ideal.absNorm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hn.trans_eq hX)))
    simp [hX, show idealBall K 0 = ∅ by rwa [hX] at he]
  let t := (X : ℝ) ^ (1 / (deg K : ℝ))
  have ht : 1 ≤ t :=
    Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX) (by positivity)
  have ht' : t ^ deg K = (X : ℝ) := by
    unfold t
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (deg_pos K).ne']
  have hcard : (idealBall K X).card ≤ (cube K ⌈C * t⌉₊).card := by
    refine Finset.card_le_card_of_injOn gen ?_ gen_injective.injOn
    intro I hI
    apply mem_cube.mpr
    refine (hb I).trans (le_trans ?_ (Nat.le_ceil _))
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (mem_idealBall.mp hI).2) (by positivity)) (zero_le_one.trans hC)
  rw [card_cube] at hcard
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ C * t by positivity)
  calc
    _ ≤ (((2 * ⌈C * t⌉₊ + 1) ^ deg K : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = (2 * (⌈C * t⌉₊ : ℝ) + 1) ^ deg K := by push_cast; rfl
    _ ≤ ((2 * C + 3) * t) ^ deg K := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    _ = _ := by rw [mul_pow, ht']

end PID

/-- In a balanced family, the ideal determines the element up to a
uniformly bounded number of units. -/
theorem gen_fiber_bound (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    {H : ℝ} (hH : 1 ≤ H) :
    ∃ C : ℕ, ∀ (R : ℝ), 1 ≤ R → ∀ (I : Ideal (𝓞 K)) (s : Finset (𝓞 K)),
      (∀ y ∈ s, spanI y = I ∧ ht y ≤ H * R ∧ R ^ deg K ≤ H * nrm y) → s.card ≤ C := by
  obtain ⟨D, hD, hdiv⟩ := gen_div_bound K
  let T := cube K ⌈H * (D * H)⌉₊
  refine ⟨T.card, fun R hR I s hs => ?_⟩
  refine Finset.card_le_card_of_surjOn (fun u => gen I * u) ?_
  intro y hy
  obtain ⟨hI, hh, hn⟩ := hs y hy
  obtain ⟨u, hu⟩ := spanI_eq_iff_exists_unit.mp hI
  refine ⟨(u : 𝓞 K), ?_, hu.symm⟩
  have hHp := zero_le_one.trans hH
  have hDp := zero_le_one.trans hD
  let t := (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ))
  have hroot : R ≤ H * t := by
    apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (by unfold t; positivity)
    rw [mul_pow, show t ^ deg K = (Ideal.absNorm I : ℝ) by
      unfold t
      rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (deg_pos K).ne']]
    rw [← hI, absNorm_spanI]
    have hpow : H ≤ H ^ deg K := by
      simpa only [pow_one] using pow_le_pow_right₀ hH (show 1 ≤ deg K from deg_pos K)
    exact hn.trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
  have hq := hdiv I u
  rw [← hu] at hq
  apply mem_cube.mpr
  refine le_trans ?_ (Nat.le_ceil _)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hR)
  calc
    _ ≤ (H * t) * ht (u : 𝓞 K) := mul_le_mul_of_nonneg_right hroot (ht_nonneg _)
    _ = H * (t * ht (u : 𝓞 K)) := mul_assoc _ _ _
    _ ≤ H * (D * (H * R)) :=
      mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left hh hDp)) hHp
    _ = _ := by ring

/-- This version counts all associates in an archimedean annulus,
without any assumption on the ideal class group. -/
theorem card_spanI_fiber_le (K : Type) [Field K] [NumberField K] {A B : ℝ}
    (hA : 0 < A) :
    ∃ C : ℕ, ∀ (X : ℝ), 0 < X → ∀ (I : Ideal (𝓞 K)) (s : Finset (𝓞 K)),
      (∀ x ∈ s, spanI x = I ∧ ∀ v, A * X ≤ ‖emb x v‖ ∧ ‖emb x v‖ ≤ B * X) →
        s.card ≤ C := by
  let T := (finite_bounded_units K (B / A)).toFinset
  refine ⟨T.card, fun X hX I s hs => ?_⟩
  obtain h0 | ⟨y, hy⟩ := s.eq_empty_or_nonempty
  · simp [h0]
  refine Finset.card_le_card_of_surjOn (fun u : (𝓞 K)ˣ => y * (u : 𝓞 K)) ?_
  intro x hx
  have hspan : spanI y = spanI x := (hs y hy).1.trans (hs x hx).1.symm
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  refine ⟨u, ?_, hu⟩
  apply ((finite_bounded_units K (B / A)).mem_toFinset).mpr
  intro v
  have hb := ((hs x hx).2 v).2
  rw [← hu, emb_mul, Pi.mul_apply, norm_mul] at hb
  apply (le_div_iff₀ hA).mpr
  apply le_of_mul_le_mul_right _ hX
  rw [mul_assoc, mul_comm ‖emb _ v‖]
  exact (mul_le_mul_of_nonneg_right ((hs y hy).2 v).1 (norm_nonneg _)).trans hb

theorem card_box_fiber_le (K : Type) [Field K] [NumberField K] {c : ℤ}
    (hc : geoConst K < |(c : ℝ)|) :
    ∃ C : ℕ, ∀ X : ℕ, 0 < X → ∀ I : Ideal (𝓞 K),
      ((box K c X).filter (fun x => spanI x = I)).card ≤ C := by
  obtain ⟨C, hC⟩ := card_spanI_fiber_le K (B := |(c : ℝ)| + geoConst K) (sub_pos.mpr hc)
  refine ⟨C, fun X hX I => hC X (by positivity) I _ ?_⟩
  intro x hx
  obtain ⟨hx', he⟩ := Finset.mem_filter.mp hx
  exact ⟨he, norm_emb_box_bounds hx'⟩

end CMGold
end
