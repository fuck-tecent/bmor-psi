import Conjectures.Goldbach.Anon13Positive.Power
import Conjectures.Goldbach.Anon13Eventual.ApBase

namespace APos
open AP Filter Finset Height NumberField
open scoped Topology

-- The field construction is adapted from Anon13Eventual.ApSchmidt.
-- Apply the effective estimate here too, to keep both sign tests in one field theory.
set_option maxHeartbeats 1500000 in
theorem decay (hp : PowerEstimate) {m : ℕ} (hm : 0 < m) (a z : Fin m → ℂ)
    (hs : Sep z) (ha : ∀ i, a i ≠ 0) (haa : ∀ i, IsAlgebraic ℚ (a i))
    (hz : ∀ i, IsAlgebraic ℚ (z i)) (hu : ∀ i, ‖z i‖ = 1)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ n : ℕ in atTop, r ^ n ≤ ‖powerSum a z n‖ := by
  classical
  let S := Set.range a ∪ Set.range z
  let K := IntermediateField.adjoin ℚ S
  have hS : S.Finite := (Set.finite_range a).union (Set.finite_range z)
  let : Finite S := hS
  have hi : ∀ x ∈ S, IsIntegral ℚ x := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (haa i).isIntegral
    · exact (hz i).isIntegral
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hi
  let : NumberField K := NumberField.mk
  let σ : K →ₐ[ℚ] ℂ := K.val
  let A : Fin m → K := fun i => ⟨a i, IntermediateField.subset_adjoin ℚ S
    (Or.inl (Set.mem_range_self i))⟩
  let Z : Fin m → K := fun i => ⟨z i, IntermediateField.subset_adjoin ℚ S
    (Or.inr (Set.mem_range_self i))⟩
  have hA (i) : A i ≠ 0 := (map_ne_zero σ).mp (ha i)
  have hZ (i) : Z i ≠ 0 := (map_ne_zero σ).mp (hs.1 i)
  have hsep (i j) (hij : i ≠ j) (q : ℕ) (hq : 1 ≤ q) : Z i ^ q ≠ Z j ^ q := by
    intro he
    have h := congrArg σ he
    rw [map_pow,map_pow] at h
    exact hs.2 i j hij q hq h
  have hb : ∀ᶠ D : ℕ in atTop,
      ∀ i, logHeight₁ (A i) ≤ D ∧ logHeight₁ (Z i) ≤ D := by
    refine eventually_all.mpr fun i => ?_
    exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _))
  have hlog := Real.log_neg hr hr1
  obtain ⟨D,hD,hdeg,hdisc,hd,hbound⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((eventually_ge_atTop (Module.finrank ℚ K)).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.log |(discr K : ℝ)|))).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 / -Real.log r))).and hb)))).exists
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hD
  let t := Real.exp (-1 / (D : ℝ))
  have ht : 0 < t := Real.exp_pos _
  have hrt : r / t < 1 := by
    rw [div_lt_one ht]
    apply (Real.log_lt_iff_lt_exp hr).mp
    rw [lt_div_iff₀ hd']
    rw [div_lt_iff₀ (neg_pos.mpr hlog)] at hd
    linarith
  let j : Fin m := ⟨0,hm⟩
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hr ht).le hrt
  obtain ⟨bound,_,h⟩ := hp
  filter_upwards [eventually_gt_atTop (bound (m,D)),
    hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr (ha j)))] with n hn hn'
  have hl := h m D hm hD K σ hdeg hdisc A Z
    (fun i => ⟨hA i,hZ i,hbound i⟩) hsep n hn
  change ‖a j * z j ^ n‖ * Real.exp (-(n : ℝ) / D) < ‖powerSum a z n‖ at hl
  rw [norm_mul,norm_pow,hu,one_pow,mul_one] at hl
  change (r / t)^n < ‖a j‖ at hn'
  rw [div_pow, div_lt_iff₀ (pow_pos ht n)] at hn'
  have he : t^n = Real.exp (-(n : ℝ) / D) := by
    unfold t
    rw [← Real.exp_nat_mul,← mul_div_assoc,mul_neg_one]
  rw [he] at hn'
  exact (hn'.trans hl).le
end APos
