import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.TrimEnergy
import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.CommunityBSG

open Finset
open scoped Pointwise BigOperators
namespace ShortIntervalExceptions.TrimEnergy

private theorem energy_le_cube (U : Finset ℤ) : (U.addEnergy U:ℝ) ≤ (U.card:ℝ)^3 := by
  let one := fun _ : ℤ => (1:ℝ)
  have he (s : ℤ) : pairs U one one s = reps U s := by
    rw [pairs_as_fiber]; simp [one,reps]
  have hcap s : (reps U s : ℝ) ≤ U.card := by
    have hh := pairs_one_le U one (fun _ _ => zero_le_one) s
    rw [he] at hh
    simpa [one] using hh
  rw [← reps_energy U U (fun _ h => h)]
  calc
    _ ≤ ∑ s ∈ U+U, (U.card:ℝ)*reps U s := by
      apply sum_le_sum
      intro s _
      rw [pow_two]
      gcongr
      exact_mod_cast hcap s
    _ = _ := by
      simp_rw [← he]
      rw [← mul_sum,pairs_total]
      simp [one,pow_succ,mul_assoc]

private lemma layer_size {n e π K : ℝ} (hn : 0 ≤ n) (hp : 0 < π) (hk : 0 < K)
    (he : e ≤ n^3) (hcard : n*(π/(64*K)) ≤ 1)
    (hret : (7/8:ℝ)*(π/K) ≤ (64*K*π)^4*e) :
    1 ≤ 2^37*K^7*(π*n) := by
  have hcap : π*n ≤ 64*K := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at hcard
    linarith
  have hl := hret.trans (mul_le_mul_of_nonneg_left he (show 0 ≤ (64*K*π)^4 by positivity))
  field_simp at hl
  have hs := pow_le_pow_left₀ (mul_nonneg hp.le hn) hcap 2
  have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ 8*64^4*K^5*(π*n) by positivity)
  nlinarith only [hl,hh]

/-- A middle layer satisfying the collision estimates contains a heavy set
with polynomial sum doubling. All cardinality and probability bounds refer to
the same subset. -/
theorem heavy_subset (F : Finset ℤ) (f : ℤ → ℝ) {π K : ℝ} (hp : 0 < π) (hK : 1 ≤ K)
    (hmid :
      let U := F.filter (fun a => π/(64*K) ≤ f a ∧ f a ≤ 64*K*π)
      U.Nonempty ∧ U.card*(π/(64*K)) ≤ 1 ∧
      (7/8:ℝ)*(π/K) ≤ (64*K*π)^4*(U.addEnergy U : ℝ) ∧
      (U.card:ℝ)^3 ≤ 2^43*K^8*(U.addEnergy U : ℝ)) :
    ∃ S ⊆ F, S.Nonempty ∧ (∀ a ∈ S, π/(64*K) ≤ f a) ∧
      1 ≤ (2:ℝ)^120*K^15*(π*S.card) ∧ π*S.card ≤ 64*K ∧
      1 ≤ (2:ℝ)^126*K^16*(∑ a ∈ S, f a) ∧
      ((S+S).card:ℝ) ≤ (2:ℝ)^1030*K^160*S.card := by
  classical
  let U := F.filter (fun a => π/(64*K) ≤ f a ∧ f a ≤ 64*K*π)
  obtain ⟨hU,hcard,hret,henergy⟩ := hmid
  change U.Nonempty at hU
  change (U.card:ℝ)^3 ≤ _*(U.addEnergy U:ℝ) at henergy
  let Δ := (2:ℝ)^43*K^8
  have hk := zero_lt_one.trans_le hK
  have hD : 1 ≤ Δ := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK)
  have hDp := zero_lt_one.trans_le hD
  have he : (U.card:ℝ)^3/Δ ≤ U.addEnergy U := (div_le_iff₀ hDp).mpr (by linarith)
  obtain ⟨S,hSU,hsize,hsub⟩ := CommunityBSG.balog_szemeredi_gowers U hU hD he
  have hsp : 0 < (S.card:ℝ) := (div_pos (by exact_mod_cast hU.card_pos) (by positivity)).trans_le hsize
  have hS := card_pos.mp (show 0 < S.card by exact_mod_cast hsp)
  have ha (a) (ha : a ∈ S) := (mem_filter.mp (hSU ha)).2.1
  have hupper : π*S.card ≤ 64*K := by
    change (U.card:ℝ)*(π/(64*K)) ≤ 1 at hcard
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at hcard
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hSU) hp.le).trans hcard
  have hlow := layer_size (Nat.cast_nonneg U.card) hp hk (energy_le_cube U) hcard hret
  have hUS := (div_le_iff₀ (by positivity)).mp hsize
  have hregular : 1 ≤ (2:ℝ)^120*K^15*(π*S.card) := by
    refine hlow.trans ?_
    calc
      _ ≤ 2^37*K^7*(π*((S.card:ℝ)*(80000000000*Δ))) := by gcongr
      _ = (2^37*80000000000*2^43)*(K^15*(π*S.card)) := by dsimp [Δ]; ring
      _ ≤ _ := by rw [mul_assoc ((2:ℝ)^120)]; gcongr; norm_num
  have hmass : (S.card:ℝ)*(π/(64*K)) ≤ ∑ a ∈ S, f a := by
    simpa using sum_le_sum (fun a ha' => ha a ha')
  have hweight : 1 ≤ (2:ℝ)^126*K^16*(∑ a ∈ S, f a) := by
    refine hregular.trans ?_
    calc
      _ = 2^126*K^16*((S.card:ℝ)*(π/(64*K))) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub hS S 2
  rw [two_nsmul] at hpr
  have hpr' := (NNRat.cast_le (K := ℝ)).mpr hpr
  push_cast at hpr'
  have hratio := (div_le_iff₀ hsp).mpr hsub
  refine ⟨S,hSU.trans (filter_subset ..),hS,ha,hregular,hupper,hweight,hpr'.trans ?_⟩
  calc
    _ ≤ ((10:ℝ)^25*Δ^10)^2*S.card := by gcongr
    _ = (10^50*2^860)*(K^160*(S.card:ℝ)) := by
      have eq (u : ℝ) : (10^25*(u^43*K^8)^10)^2*(S.card:ℝ) =
          (10^50*u^860)*(K^160*(S.card:ℝ)) := by ring
      exact eq 2
    _ ≤ _ := by
      rw [mul_assoc ((2:ℝ)^1030)]
      gcongr
      calc
        (10:ℝ)^50*2^860 = (10^5)^10*2^860 := by rw [← pow_mul]
        _ ≤ (2^17)^10*2^860 := by gcongr <;> norm_num
        _ = _ := by rw [← pow_mul,← pow_add]

end ShortIntervalExceptions.TrimEnergy
