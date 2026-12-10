import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.SwitchMertens
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.NarrowStripReduction

/-! Control the sums over the exact prime switching bands, with totient weights. -/

open scoped BigOperators
open Filter MeasureTheory

namespace Dyadic2k.RI

open Dyadic2k.P3star (primeInterval)

noncomputable def switchPrimeBand (H a b : ℝ) : Finset ℕ :=
  (Finset.Ico ⌈H ^ a⌉₊ ⌈H ^ b⌉₊).filter Nat.Prime

open Classical in
theorem switchPrimeBand_eq_filtered_oddModuli {H a b : ℝ} {D : ℕ}
    (ha : 3 ≤ ⌈H ^ a⌉₊) (hb : ⌈H ^ b⌉₊ ≤ D + 1) :
    switchPrimeBand H a b = (oddModuli D).filter (inBand ⌈H ^ a⌉₊ ⌈H ^ b⌉₊) := by
  ext p
  simp only [switchPrimeBand, oddModuli, inBand, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hp₀, hp₁⟩, hp⟩
    have h3 := ha.trans hp₀
    exact ⟨⟨⟨by omega, by omega⟩, hp.odd_of_ne_two (by omega)⟩, hp, hp₀, hp₁⟩
  · rintro ⟨_, hp, hp₀, hp₁⟩
    exact ⟨⟨hp₀, hp₁⟩, hp⟩

private theorem exponent_mem_Icc {H a b : ℝ} {p : ℕ} (hH : 1 < H) (hp : p.Prime)
    (hpa : H ^ a ≤ (p : ℝ)) (hpb : (p : ℝ) ≤ H ^ b) :
    Real.log p / Real.log H ∈ Set.Icc a b := by
  have hH₀ : 0 < H := by linarith
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hH₀ _) hpa
  have hhi := Real.log_le_log hp₀ hpb
  rw [Real.log_rpow hH₀] at hlo hhi
  exact ⟨(le_div_iff₀ (Real.log_pos hH)).mpr hlo, (div_le_iff₀ (Real.log_pos hH)).mpr hhi⟩

theorem switchPrimeBand_exponent_mem {H a b : ℝ} {p : ℕ} (hH : 1 < H)
    (hp : p ∈ switchPrimeBand H a b) : Real.log p / Real.log H ∈ Set.Icc a b := by
  obtain ⟨hp', hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpa, hpb⟩ := Finset.mem_Ico.mp hp'
  exact exponent_mem_Icc hH hprime (Nat.le_of_ceil_le hpa) (Nat.lt_ceil.mp hpb).le

private theorem idealBand_exponent_mem {H a b : ℝ} {p : ℕ} (hH : 1 < H)
    (hp : p ∈ primeInterval ⌊H ^ a⌋₊ ⌊H ^ b⌋₊) :
    Real.log p / Real.log H ∈ Set.Icc a b := by
  obtain ⟨hp', hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpa, hpb⟩ := Finset.mem_Ioc.mp hp'
  exact exponent_mem_Icc hH hprime ((Nat.floor_lt' hprime.ne_zero).mp hpa).le
    ((Nat.le_floor_iff' hprime.ne_zero).mp hpb)

private theorem switchBand_sdiff_subset_singleton (H a b : ℝ) :
    switchPrimeBand H a b \ primeInterval ⌊H ^ a⌋₊ ⌊H ^ b⌋₊ ⊆ {⌊H ^ a⌋₊} := by
  intro p hp
  obtain ⟨hpS, hpQ⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hp', hprime⟩ := Finset.mem_filter.mp hpS
  obtain ⟨hpa, hpb⟩ := Finset.mem_Ico.mp hp'
  have hfloor₀ : ⌊H ^ a⌋₊ ≤ ⌈H ^ a⌉₊ := by
    simpa using Nat.floor_mono (Nat.le_ceil (H ^ a))
  have hfloor : ⌊H ^ a⌋₊ ≤ p := hfloor₀.trans hpa
  have hfloor' : p ≤ ⌊H ^ b⌋₊ := (Nat.le_floor_iff' hprime.ne_zero).mpr (Nat.lt_ceil.mp hpb).le
  apply Finset.mem_singleton.mpr
  by_contra! hne
  exact hpQ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne hfloor (Ne.symm hne), hfloor'⟩, hprime⟩)

/-- The exact ceiling band can add at most its left endpoint to the prime interval.
The factor (1+delta) accounts for replacing `p` by `φ(p)`. -/
theorem switchTotient_le_bandEstimate {H a b δ K : ℝ} (hH : 1 < H) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hY : 1 + δ⁻¹ ≤ H ^ a) {g : ℝ → ℝ} {w : ℕ → ℝ}
    (hg : ∀ t ∈ Set.Icc a b, 0 ≤ g t ∧ g t ≤ K)
    (hw : ∀ p ∈ switchPrimeBand H a b, w p ≤ g (Real.log p / Real.log H) + δ) :
    (∑ p ∈ switchPrimeBand H a b, w p / (p.totient : ℝ)) ≤
      (1 + δ) * (exponentPrimeWeight H a b g + δ * exponentPrimeMass H a b + (K + δ) / H ^ a) := by
  classical
  let S := switchPrimeBand H a b
  let Q := primeInterval ⌊H ^ a⌋₊ ⌊H ^ b⌋₊
  let f (p : ℕ) := (g (Real.log p / Real.log H) + δ) / p
  have hpY {p : ℕ} (hp : p ∈ S) : H ^ a ≤ (p : ℝ) :=
    Nat.le_of_ceil_le ((Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
  have hHpow : 0 < H ^ a := Real.rpow_pos_of_pos (by linarith) _
  have hΦ (p : ℕ) (hp : p ∈ S) : ((p.totient : ℝ)⁻¹) ≤ (1 + δ) / p := by
    have hprime := (Finset.mem_filter.mp hp).2
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hp₁ : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
    have hδp : 1 ≤ δ * ((p : ℝ) - 1) := by
      have hh : δ⁻¹ ≤ (p : ℝ) - 1 := by linarith [hY.trans (hpY hp)]
      rwa [inv_eq_one_div, div_le_iff₀ hδ, mul_comm] at hh
    rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_lt.le, Nat.cast_one, inv_eq_one_div]
    exact (div_le_div_iff₀ (sub_pos.mpr hp₁) hp₀).mpr (by nlinarith only [hδp])
  have hle (p : ℕ) (hp : p ∈ S) : w p / (p.totient : ℝ) ≤ (1 + δ) * f p := by
    have hf₀ := (hg _ (switchPrimeBand_exponent_mem hH hp)).1
    calc
      _ ≤ (g (Real.log p / Real.log H) + δ) / (p.totient : ℝ) :=
        div_le_div_of_nonneg_right (hw p hp) (Nat.cast_nonneg _)
      _ = (g (Real.log p / Real.log H) + δ) * ((p.totient : ℝ)⁻¹) := div_eq_mul_inv _ _
      _ ≤ (g (Real.log p / Real.log H) + δ) * ((1 + δ) / p) :=
        mul_le_mul_of_nonneg_left (hΦ p hp) (by linarith)
      _ = _ := by dsimp [f]; ring
  have hQ₀ {p : ℕ} (hp : p ∈ Q) : 0 ≤ f p :=
    div_nonneg (add_nonneg (hg _ (idealBand_exponent_mem hH hp)).1 hδ.le) (Nat.cast_nonneg _)
  have hcap (p : ℕ) (hp : p ∈ S \ Q) : f p ≤ (K + δ) / H ^ a := by
    have hpS := (Finset.mem_sdiff.mp hp).1
    calc
      _ ≤ (K + δ) / (p : ℝ) := div_le_div_of_nonneg_right
        (add_le_add (hg _ (switchPrimeBand_exponent_mem hH hpS)).2 le_rfl) (Nat.cast_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) hHpow (hpY hpS)
  have htail : (∑ p ∈ S \ Q, f p) ≤ (K + δ) / H ^ a := by
    have htailcard : (S \ Q).card ≤ 1 := by
      simpa using Finset.card_le_card (switchBand_sdiff_subset_singleton H a b)
    calc
      _ ≤ ∑ _p ∈ S \ Q, (K + δ) / H ^ a := Finset.sum_le_sum hcap
      _ = (((S \ Q).card : ℕ) : ℝ) * ((K + δ) / H ^ a) := by simp
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (by exact_mod_cast htailcard :
          ((S \ Q).card : ℝ) ≤ 1) (div_nonneg (by linarith) hHpow.le)
  have hinter : (∑ p ∈ S ∩ Q, f p) ≤ ∑ p ∈ Q, f p :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ hp _ => hQ₀ hp
  have hpartition : (∑ p ∈ S \ Q, f p) + ∑ p ∈ S ∩ Q, f p = ∑ p ∈ S, f p := by
    have hdisj : Disjoint (S \ Q) (S ∩ Q) := Finset.disjoint_left.mpr fun _ hp hq =>
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hq).2
    have heq : (S \ Q) ∪ (S ∩ Q) = S := by
      ext p
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← Finset.sum_union hdisj, heq]
  have hqmass : (∑ p ∈ Q, f p) = exponentPrimeWeight H a b g + δ * exponentPrimeMass H a b := by
    rw [exponentPrimeWeight, exponentPrimeMass, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    dsimp [f]
    ring
  calc
    _ ≤ ∑ p ∈ S, (1 + δ) * f p := Finset.sum_le_sum hle
    _ = (1 + δ) * (∑ p ∈ S \ Q, f p) + (1 + δ) * ∑ p ∈ S ∩ Q, f p := by
      rw [← Finset.mul_sum, ← hpartition, mul_add]
    _ ≤ (1 + δ) * ((∑ p ∈ Q, f p) + (K + δ) / H ^ a) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left htail (by linarith))
        (mul_le_mul_of_nonneg_left hinter (by linarith)) |>.trans_eq (add_comm _ _)
    _ = _ := by rw [hqmass]

private theorem exponentPrimeMass_tendsto {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun H : ℝ => exponentPrimeMass H a b) atTop (nhds (Real.log b - Real.log a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [exponentPrimeMass_uniform (b := b) ha (ε / 2) (by linarith)] with H hH
  rw [Real.dist_eq]
  exact (hH b ⟨hab, le_rfl⟩).trans_lt (by linarith)

/-- Uniform upper approximation of the weights suffices to control the actual
switching sum, including the totients and the original ceiling cutoffs. -/
theorem switchTotient_eventually_le {ι : Type*} {l : Filter ι} {H : ι → ℝ}
    (hH : Tendsto H l atTop) {a b K : ℝ} (ha : 0 < a) (hab : a ≤ b) (hK : 0 ≤ K)
    {g D : ℝ → ℝ} (hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt g (D t) t)
    (hD : ContinuousOn D (Set.Icc a b)) (hg : ∀ t ∈ Set.Icc a b, 0 ≤ g t ∧ g t ≤ K)
    (w : ι → ℕ → ℝ) (hw : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l,
      ∀ p ∈ switchPrimeBand (H i) a b, w i p ≤ g (Real.log p / Real.log (H i)) + δ)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l,
      (∑ p ∈ switchPrimeBand (H i) a b, w i p / (p.totient : ℝ)) ≤
        (∫ t in a..b, g t / t) + ε := by
  let I := ∫ t in a..b, g t / t
  let M := Real.log b - Real.log a
  let ψ (δ : ℝ) := (1 + δ) * (I + δ * M)
  have hψ : Continuous ψ := by unfold ψ; fun_prop
  have hψ₀ : ψ 0 = I := by simp [ψ]
  have hEvt := hψ.continuousAt (x := 0) |>.tendsto.eventually
    (eventually_lt_nhds (show ψ 0 < I + ε by rw [hψ₀]; linarith))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp hEvt
  let δ := r / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδI : ψ δ < I + ε := hr' (show dist δ 0 < r by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; dsimp [δ]; linarith)
  have hY := (tendsto_rpow_atTop ha).comp hH
  have hU := (exponentPrimeWeight_tendsto ha hab hderiv hD).comp hH
  have hM := (exponentPrimeMass_tendsto ha hab).comp hH
  have htail : Tendsto (fun i => (K + δ) / (H i ^ a)) l (nhds 0) :=
    tendsto_const_nhds.div_atTop hY
  have hsum : Tendsto (fun i => (1 + δ) * (exponentPrimeWeight (H i) a b g +
      δ * exponentPrimeMass (H i) a b + (K + δ) / H i ^ a)) l (nhds (ψ δ)) := by
    simpa only [add_zero, ψ, I, M, Function.comp_apply] using
      (((hU.add (hM.const_mul δ)).add htail).const_mul (1 + δ))
  filter_upwards [hH.eventually_gt_atTop 1, hY.eventually_ge_atTop (1 + δ⁻¹), hw δ hδ,
    hsum.eventually (eventually_lt_nhds hδI)] with i hi hiY hiw hil
  exact (switchTotient_le_bandEstimate hi hδ hK hiY hg hiw).trans hil.le

end Dyadic2k.RI
