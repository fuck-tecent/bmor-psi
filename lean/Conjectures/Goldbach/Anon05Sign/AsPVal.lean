import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Disk

open GaussianChen GaussDisk Finset Real Filter Topology
open scoped Classical
noncomputable section
namespace As05

def H (F : Fn) (T : ℝ) : ℂ := ∑ z ∈ (disk T).erase 0, F z / (N z : ℂ)

def fac (F : Fn) (S : Finset G) (z : G) := ∏ p ∈ S, F p ^ gVal z p

theorem fac_all (F : Fn) (hm : ∀ z w, F (z*w) = F z * F w)
    (hu : ∀ u, IsUnit u → F u = 1) {X T : ℝ} (ht : T ≤ X) :
    H (fac F (gPrimaryPrimes ⌊X⌋₊)) T = H F T := by
  let f : G →* ℂ := ⟨⟨F,hu 1 isUnit_one⟩, hm⟩
  apply sum_congr rfl
  intro z hz
  obtain ⟨hz0,hzt⟩ := mem_erase.mp hz
  have hzx := (mem_disk.mp hzt).trans ht
  rw [N_nat] at hzx
  have hs : gPrimeFactors z ⊆ gPrimaryPrimes ⌊X⌋₊ := by
    intro p hp
    obtain ⟨_,hp,hdiv⟩ := mem_gPrimeFactors.mp hp
    exact mem_gPrimaryPrimes.mpr ⟨hp,(gnorm_le_of_dvd hz0 hdiv).trans (Nat.le_floor hzx)⟩
  obtain ⟨u,hu'⟩ := associated_prod_gPrimeFactors z hz0
  have hprod := congrArg f hu'
  rw [map_prod,map_mul] at hprod
  simp only [map_pow] at hprod
  change F z * F u = ∏ p ∈ gPrimeFactors z, F p ^ gVal z p at hprod
  rw [hu u u.isUnit,mul_one] at hprod
  rw [fac,← prod_subset hs (f:=fun p => F p ^ gVal z p) (by
    intro p hp hnot
    rw [gVal_eq_zero_of_not_mem hz0 (mem_gPrimaryPrimes.mp hp).1 hnot,pow_zero]),← hprod]

theorem fac_shift {p : G} (hp : IsPrimaryPrime p) (F : Fn)
    {S : Finset G} (hs : ∀ q ∈ S, IsPrimaryPrime q) (hn : p ∉ S)
    {z : G} (hz : z ≠ 0) :
    fac F S (p*z) = fac F S z ∧
    fac F (insert p S) (p*z) = F p * fac F (insert p S) z := by
  have he : fac F S (p*z) = fac F S z := by
    refine prod_congr rfl fun q hq => ?_
    have hv := gVal_eq_zero_of_not_mem hp.2.ne_zero (hs q hq) (by
      rw [gPrimeFactors_prime hp,mem_singleton]
      rintro rfl
      contradiction)
    rw [gVal_mul hp.2.ne_zero hz (hs q hq).2,hv,zero_add]
  refine ⟨he,?_⟩
  unfold fac at *
  rw [prod_insert hn,prod_insert hn,he,gVal_mul hp.2.ne_zero hz hp.2,
    gVal_self_of_prime hp.2,pow_add,pow_one,mul_assoc]

theorem H_change {p : G} (hp : IsPrimaryPrime p) (F : Fn)
    {S : Finset G} (hs : ∀ q ∈ S, IsPrimaryPrime q) (hn : p ∉ S) (T : ℝ) :
    H (fac F S) T - H (fac F (insert p S)) T =
      (H (fac F S) (T / N p) - F p * H (fac F (insert p S)) (T / N p)) / (N p:ℂ) := by
  have hp0 := hp.2.ne_zero
  have hp' := N_pos hp0
  let A := (disk T).erase 0
  let B := (disk (T / N p)).erase 0
  let L (z : G) := fac F S z / (N z:ℂ) - fac F (insert p S) z / (N z:ℂ)
  rw [H,H,← sum_sub_distrib]
  have hdiv : (∑ z ∈ A, L z) = ∑ z ∈ A.filter (fun z => p ∣ z), L z := by
    symm
    apply sum_subset (filter_subset ..)
    intro z hz hnz
    have hnd : ¬p ∣ z := fun h => hnz (mem_filter.mpr ⟨hz,h⟩)
    have hv := gVal_eq_zero_of_not_mem (mem_erase.mp hz).1 hp
      (fun h => hnd (mem_gPrimeFactors.mp h).2.2)
    simp only [L,fac,prod_insert hn,hv,pow_zero,one_mul,sub_self]
  have hbij : (∑ z ∈ B, L (p*z)) = ∑ z ∈ A.filter (fun z => p ∣ z), L z := by
    refine sum_bij (fun z _ => p*z) ?_ ?_ ?_ (by intros; rfl)
    · intro z hz
      obtain ⟨hz0,hzt⟩ := mem_erase.mp hz
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨mul_ne_zero hp0 hz0,mem_disk.mpr ?_⟩,dvd_mul_right p z⟩
      rw [N_mul,mul_comm]
      exact (le_div_iff₀ hp').mp (mem_disk.mp hzt)
    · exact fun _ _ _ _ h => mul_left_cancel₀ hp0 h
    · intro y hy
      obtain ⟨hy,z,rfl⟩ := mem_filter.mp hy
      obtain ⟨h0,ht⟩ := mem_erase.mp hy
      refine ⟨z,mem_erase.mpr ⟨right_ne_zero_of_mul h0,mem_disk.mpr ?_⟩,rfl⟩
      rw [le_div_iff₀ hp',mul_comm,← N_mul]
      exact mem_disk.mp ht
  change (∑ z ∈ A, L z) = _
  rw [hdiv,← hbij,H,H,mul_sum,← sum_sub_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro z hz
  obtain ⟨h₁,h₂⟩ := fac_shift hp F hs hn (mem_erase.mp hz).1
  dsimp only [L]
  rw [h₁,h₂,N_mul,Complex.ofReal_mul,sub_div,← mul_div_assoc,div_div,div_div,mul_comm (N z:ℂ)]

end As05
