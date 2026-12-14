import Conjectures.Goldbach.Ogp12SieveShift.SsBasis
import Conjectures.Goldbach.Ogp12SieveEven.SeSLocal

/-!
The comparison of the local factors follows Ogp12SieveShift.SsSeries.
For a moving shift the large prime divisors have to be bounded separately.
-/
namespace Conjectures.Goldbach.Ogp12SieveEven_aux
open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
noncomputable section

namespace Series

def ratio (X p : ℕ) := (1 - ssG X p) / (1 - 1 / (p : ℝ))

lemma ratio_pos (X : ℕ) {p : ℕ} (hp : p.Prime) : 0 < ratio X p := by
  simpa only [ssRatio, ite_eq_left hp, ratio] using ssRatio_pos X p

def major (p : ℕ) := 32 * (1 / (p : ℝ)^2)

lemma ratio_log {X p : ℕ} (hz : 11 ≤ ssZ X) (hp : p.Prime) (hl : ssZ X ≤ p) :
    Real.log (ratio X p) ≤ major p + if p ∣ X then 2 / ssZ X else 0 := by
  have h11 : 11 ≤ (p:ℝ) := hz.trans hl
  have h0 : 0 < (p:ℝ) := by linarith
  have hd : 1/2 ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1/2 := by gcongr; linarith
    linarith
  have hd0 : 0 < 1 - 1 / (p : ℝ) := by linarith
  apply (Real.log_le_sub_one_of_pos (ratio_pos X hp)).trans
  unfold ratio
  rw [div_sub_one hd0.ne', div_le_iff₀ hd0]
  have hn : 0 ≤ major p := by unfold major; positivity
  split_ifs with hdv
  · have hz0 : 0 < ssZ X := by linarith
    have hle : 1/(p:ℝ) ≤ 1/ssZ X := by gcongr
    have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ major p + 2 / ssZ X by positivity)
    apply le_trans _ hm
    rw [show 2 / ssZ X = 2 * (1 / ssZ X) by ring]
    linarith only [hle,hn,(ssG_mem X hp).1]
  · have hc : (ssRes X p).Coprime p := (ssRes_coprime hp _).mpr
      (by exact_mod_cast hdv)
    have he := (abs_le.mp (seG_est hp (by exact_mod_cast h11) hc)).1
    have hm := mul_le_mul_of_nonneg_left hd hn
    rw [add_zero]
    apply le_trans _ hm
    unfold major
    rw [show 16 / (p:ℝ)^2 = 16 * (1 / (p:ℝ)^2) by ring] at he
    linarith only [he]

lemma exceptional_count {X : ℕ} (hx : 1 < X) {I : Finset ℕ}
    (hi : ∀ p ∈ I, p.Prime ∧ ssZ X ≤ (p:ℝ)) :
    ((I.filter (fun p => p ∣ X)).card : ℝ) ≤ 56 := by
  let D := I.filter (fun p => p ∣ X)
  have hD : D ⊆ X.primeFactors := by
    intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hi p hm).1,hd,by omega⟩
  have hX : (0:ℝ) < X := by positivity
  have hL : 0 < Real.log X := Real.log_pos (Nat.one_lt_cast.mpr hx)
  have hz : 0 < ssZ X := Real.rpow_pos_of_pos hX _
  have hs : (D.card:ℝ) * Real.log (ssZ X) ≤ Real.log X := by
    calc
      _ = ∑ _ ∈ D, Real.log (ssZ X) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ D, Real.log p := sum_le_sum fun p hp =>
        Real.log_le_log hz (hi p (mem_filter.mp hp).1).2
      _ ≤ ∑ p ∈ X.primeFactors, Real.log p :=
        sum_le_sum_of_subset_of_nonneg hD fun _ hp _ =>
          Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_le)
      _ ≤ Real.log X := by
        rw [← Real.log_prod (s := X.primeFactors) (f := fun p => (p:ℝ))
          (fun _ hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
        apply Real.log_le_log (prod_pos fun _ hp =>
          Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos)
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd X))
  rw [ssZ, Real.log_rpow hX] at hs
  change (D.card:ℝ) ≤ 56
  exact le_of_mul_le_mul_right (by linarith only [hs]) hL

lemma major_tail (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ I : Finset ℕ, (∀ p ∈ I, ssZ X ≤ (p:ℝ)) →
      (∑ p ∈ I, major p) ≤ ε := by
  have hs : Summable major :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left 32
  have hl := hs.tendsto_sum_tsum_nat.comp ((tendsto_nat_ceil_atTop (α:=ℝ)).comp ssZ_top)
  filter_upwards [(tendsto_order.mp hl).1 ((∑' p, major p) - ε) (by linarith)] with X hX
  intro I hi
  have hu : Disjoint (range ⌈ssZ X⌉₊) I := by
    refine Finset.disjoint_left.mpr fun p hr hp => ?_
    exact (mem_range.mp hr).not_ge (Nat.ceil_le.mpr (hi p hp))
  have h := hs.sum_le_tsum (range ⌈ssZ X⌉₊ ∪ I) (fun p _ => by unfold major; positivity)
  rw [sum_union hu] at h
  simp only [Function.comp_apply] at hX
  linarith only [h,hX]

end Series
end
end Conjectures.Goldbach.Ogp12SieveEven_aux
