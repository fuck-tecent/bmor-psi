import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoRosserWeight
import Conjectures.Goldbach.ReflectedLowerTailDensity

/- TwoRosserProd -/
section

/-! Uniform comparison of the RI density with the Mertens product.
The limiting argument uses the all-prime equivalent of GoldbachReflectedMertens
in ReflectedLowerTailDensity, before omission of the prime two. -/

open Finset Filter Asymptotics Dyadic2k.RI GoldbachReflectedMertens
open scoped Topology

namespace Lin2.Rosser

private theorem compare_prod {B : ℕ} (hB : 0 < B) (z : ℕ) :
    rosserDensityProduct (allowed B z) * ((B.totient : ℝ) / B) ≤
      ∏ p ∈ (Ioc 0 z).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  have htot : (B.totient : ℝ) / B =
      ∏ p ∈ B.primeFactors, (1 - 1 / (p : ℝ)) := by
    have h := congrArg (fun v : ℚ => (v : ℝ)) (Nat.totient_eq_mul_prod_factors B)
    simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] at h
    rw [div_eq_iff (by positivity : (B : ℝ) ≠ 0), mul_comm _ (B : ℝ)]
    simpa only [one_div] using h
  have hd : Disjoint (allowed B z) B.primeFactors := by
    exact disjoint_left.mpr fun _ hp hq =>
      (mem_filter.mp hp).2.2 (Nat.mem_primeFactors.mp hq).2.1
  have hs : (Ioc 0 z).filter Nat.Prime ⊆ allowed B z ∪ B.primeFactors := by
    intro p hp
    obtain ⟨h, hp⟩ := mem_filter.mp hp
    by_cases hb : p ∣ B
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hb, hB.ne'⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr (mem_Ioc.mp h), hp, hb⟩)
  calc
    _ ≤ (∏ p ∈ allowed B z, (1 - 1 / (p : ℝ))) * ((B.totient : ℝ) / B) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold rosserDensityProduct
      apply prod_le_prod₀
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1.two_le
        exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith))
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1.two_le
        exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) _
    _ = ∏ p ∈ allowed B z ∪ B.primeFactors, (1 - 1 / (p : ℝ)) := by
      rw [prod_union hd, htot]
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_le_one₀ hs
      · intro p hp
        have hp' : p.Prime := (mem_union.mp hp).elim (fun h => (mem_filter.mp h).2.1)
          (fun h => (Nat.mem_primeFactors.mp h).1)
        have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
        exact sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℝ) < p)).mpr hp1.le)
      · intro p _ _
        exact sub_le_self _ (by positivity)

private theorem mertens {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun N : ℕ => Real.log N *
      ∏ p ∈ (Ioc 0 ⌊(N : ℝ) ^ θ⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant) / θ)) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, heq⟩ := (show _ ~[atTop] _ from all_prime_mertens).exists_eq_mul
  have h := (hφ.comp hpow).mul_const (Real.exp (-Real.eulerMascheroniConstant) / θ)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hpow.eventually heq, eventually_ge_atTop (2 : ℕ)] with N he hN
  change (∏ p ∈ (Ioc 0 ⌊(N : ℝ) ^ θ⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) =
    φ ((N : ℝ) ^ θ) * (Real.exp (-Real.eulerMascheroniConstant) / Real.log ((N : ℝ) ^ θ)) at he
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  rw [he, Real.log_rpow (by positivity), Function.comp_apply]
  field_simp

theorem prod_upper {θ : ℝ} (hθ : 0 < θ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ B : ℕ, 0 < B → 2 ∣ B →
      Real.log N * rosserDensityProduct (allowed B ⌊(N : ℝ) ^ θ⌋₊) ≤
        (Real.exp (-Real.eulerMascheroniConstant) / θ + ε) * ((B : ℝ) / B.totient) := by
  filter_upwards [(mertens hθ).eventually_le_const (lt_add_of_pos_right _ he),
    eventually_ge_atTop (1 : ℕ)] with N hn hN
  intro B hB _
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have ht : (0 : ℝ) < B.totient := by exact_mod_cast Nat.totient_pos.mpr hB
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h := (mul_le_mul_of_nonneg_left (compare_prod hB ⌊(N : ℝ) ^ θ⌋₊) hl).trans hn
  rw [← mul_assoc, ← mul_div_assoc, div_le_iff₀ hb] at h
  rw [← mul_div_assoc, le_div_iff₀ ht]
  exact h

end Lin2.Rosser

end

/- TwoRosserMass -/
section

/-! Uniform upper bound for a single Rosser sieve.
The parameters are chosen before the integer N, independently of the even
integer B whose prime divisors are omitted. -/

open Finset Filter Dyadic2k.RI
open scoped Topology

namespace Lin2.Rosser
noncomputable section

private def cutoff (α s δ : ℝ) : ℝ :=
  min α ((1 / 2 - δ) / s) - δ

private def coeff (α s δ : ℝ) : ℝ :=
  (Real.exp (-Real.eulerMascheroniConstant) / cutoff α s δ + δ) *
    (2 * Real.exp Real.eulerMascheroniConstant / s * price s + δ)

private theorem coeff_zero {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    coeff α s 0 = cost α s := by
  have hγ := Real.exp_pos Real.eulerMascheroniConstant
  unfold coeff cutoff cost
  rw [sub_zero, sub_zero, add_zero, add_zero, Real.exp_neg]
  rcases le_total α (1 / 2 / s) with h | h
  · have h' : 4 ≤ 2 / (α * s) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [(le_div_iff₀ hs).mp h]
    rw [min_eq_left h, max_eq_right h']
    field_simp
  · have h' : 2 / (α * s) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [(div_le_iff₀ hs).mp h]
    rw [min_eq_right h, max_eq_left h']
    field_simp
    ring

private theorem choose_delta {α s ε : ℝ} (hα : 0 < α) (hs : 0 < s) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 8 ∧ 0 < cutoff α s δ ∧ coeff α s δ ≤ cost α s + ε := by
  have hθ : 0 < cutoff α s 0 := by
    unfold cutoff
    rw [sub_zero, sub_zero]
    positivity
  have ht : ContinuousAt (cutoff α s) 0 := by
    unfold cutoff
    fun_prop
  have hc : ContinuousAt (coeff α s) 0 := by
    unfold coeff
    fun_prop (disch := exact hθ.ne')
  have hv : coeff α s 0 < cost α s + ε := by
    rw [coeff_zero hα hs]
    exact lt_add_of_pos_right _ he
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < 1 / 8 ∧
      0 < cutoff α s δ ∧ coeff α s δ ≤ cost α s + ε := by
    filter_upwards [eventually_mem_nhdsWithin,
      (gt_mem_nhds (show (0:ℝ) < 1 / 8 by norm_num) : Set.Iio (1 / 8 : ℝ) ∈ 𝓝 0)
        |> mem_nhdsWithin_of_mem_nhds,
      (ht.tendsto.eventually_const_lt hθ).filter_mono nhdsWithin_le_nhds,
      (hc.tendsto.eventually_lt_const hv).filter_mono nhdsWithin_le_nhds] with δ h₀ h₁ h₂ h₃
    exact ⟨h₀, h₁, h₂, h₃.le⟩
  exact hδ.exists

private theorem eventually_cutoff {s A θ α : ℝ} (hs : 3 ≤ s)
    (hθ : 0 < θ) (hA : θ * s < A) (hα : θ < α) :
    ∀ᶠ N : ℕ in atTop,
      let D := ⌊(N : ℝ) ^ A⌋₊
      let z := ⌊(N : ℝ) ^ θ⌋₊
      1 < D ∧ z < D ∧ (z : ℝ) < (N : ℝ) ^ α ∧ (z : ℝ) < (D : ℝ) ^ (1 / s) := by
  have hsp : 0 < s := by linarith
  have hinc : Tendsto (fun N : ℕ => (N : ℝ) ^ (A - θ * s)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hA)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hinc.eventually_ge_atTop 2, eventually_gt_atTop (1 : ℕ)] with N hN hN₁
  let D := ⌊(N : ℝ) ^ A⌋₊
  let z := ⌊(N : ℝ) ^ θ⌋₊
  have hN' : 1 < (N : ℝ) := by exact_mod_cast hN₁
  have hNp : 0 < (N : ℝ) := by linarith
  have hf : 1 ≤ (N : ℝ) ^ (θ * s) := Real.one_le_rpow hN'.le (by positivity)
  have hd : (N : ℝ) ^ (θ * s) < (D : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hN (show 0 ≤ (N : ℝ) ^ (θ * s) by positivity)
    rw [← Real.rpow_add hNp, add_sub_cancel] at hm
    have hl : (N : ℝ) ^ A < (D : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hf, hm, hl]
  have hD := hf.trans_lt hd
  have hz : (z : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hh : (z : ℝ) < (D : ℝ) ^ (1 / s) := by
    have hv := Real.rpow_lt_rpow (by positivity) hd (show 0 < 1 / s by positivity)
    rw [← Real.rpow_mul hNp.le, show θ * s * (1 / s) = θ by field_simp] at hv
    exact hz.trans_lt hv
  have hd' : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hD.le
      (show 1 / s ≤ 1 by rw [div_le_iff₀ hsp]; linarith)
  exact ⟨by exact_mod_cast hD, by exact_mod_cast hh.trans_le hd',
    hz.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hN' hα), hh⟩

theorem mass_bound {α s ε : ℝ} (hα : 0 < α) (hl : 3 ≤ s) (hu : s ≤ 4) (he : 0 < ε) :
    ∃ δ θ : ℝ, 0 < δ ∧ δ < 1 / 8 ∧
      θ = min α ((1 / 2 - δ) / s) - δ ∧ 0 < θ ∧
      ∀ᶠ N : ℕ in atTop,
        let D := ⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊
        let z := ⌊(N : ℝ) ^ θ⌋₊
        1 < D ∧ z < D ∧ (z : ℝ) < (N : ℝ) ^ α ∧
        ∀ B : ℕ, 0 < B → 2 ∣ B →
          Real.log N / 2 * oddTotientMass D (weight B z D) ≤
            (cost α s + ε) * ((B : ℝ) / B.totient) / 2 := by
  have hs : 0 < s := by linarith
  obtain ⟨δ, hδ, hδ', hθ, hc⟩ := choose_delta hα hs he
  let θ := cutoff α s δ
  let A := 1 / 2 - δ
  have ht : θ < min α (A / s) := sub_lt_self _ hδ
  have hA : θ * s < A := (lt_div_iff₀ hs).mp (ht.trans_le (min_le_right _ _))
  have hα' : θ < α := ht.trans_le (min_le_left _ _)
  have hA' : 0 < A := by unfold A; linarith only [hδ']
  have hD : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ A⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hA').comp tendsto_natCast_atTop_atTop)
  refine ⟨δ, θ, hδ, hδ', rfl, hθ, ?_⟩
  filter_upwards [eventually_cutoff hl hθ hA hα',
    hD.eventually (rosser_upper_density (s := s) (by linarith) hu hδ),
    prod_upper hθ δ hδ, eventually_ge_atTop (1 : ℕ)] with N hcut hros hprod hN
  let D := ⌊(N : ℝ) ^ A⌋₊
  let z := ⌊(N : ℝ) ^ θ⌋₊
  refine ⟨hcut.1, hcut.2.1, hcut.2.2.1, ?_⟩
  intro B hB hb
  have hp := allowed_gt_two (z := z) hb
  have hv : 0 ≤ rosserDensityProduct (allowed B z) := by
    unfold rosserDensityProduct
    apply Finset.prod_nonneg
    intro p h
    have hl' : (2 : ℝ) < p := by exact_mod_cast (hp p h).2
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith))
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hw : oddTotientMass D (weight B z D) ≤ rosserDensityProduct (allowed B z) *
      (2 * Real.exp Real.eulerMascheroniConstant / s * price s + δ) := by
    refine (hros _ hp ?_).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (upper hl hu) _) hv)
    intro p h
    have hz : (p : ℝ) ≤ z := by exact_mod_cast (mem_Icc.mp (mem_filter.mp h).1).2
    exact Nat.lt_ceil.mpr (hz.trans_lt hcut.2.2.2)
  have hprice := price_pos hl
  calc
    Real.log N / 2 * oddTotientMass D (weight B z D)
      ≤ Real.log N / 2 * (rosserDensityProduct (allowed B z) *
          (2 * Real.exp Real.eulerMascheroniConstant / s * price s + δ)) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = Real.log N * rosserDensityProduct (allowed B z) *
          (2 * Real.exp Real.eulerMascheroniConstant / s * price s + δ) / 2 := by ring
    _ ≤ (Real.exp (-Real.eulerMascheroniConstant) / θ + δ) *
          ((B : ℝ) / B.totient) *
          (2 * Real.exp Real.eulerMascheroniConstant / s * price s + δ) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hprod B hB hb)
          (by positivity)) (by positivity)
    _ = coeff α s δ * ((B : ℝ) / B.totient) / 2 := by unfold coeff θ; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)

end
end Lin2.Rosser

end
