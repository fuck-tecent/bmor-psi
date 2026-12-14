import Conjectures.Goldbach.Ogp12SieveShift.SsBasis
import Conjectures.Goldbach.Ogp12SieveQuarter.SqSequence

namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open Ogp12FiPrimes_aux (primeErr primeMain primeMass primeIntegral)
open scoped Classical
noncomputable section

/- For odd d, the congruences p ≡ 5 (mod 8) and p ≡ 1 (mod d)
   are represented by 4d+1 modulo 8d. -/
lemma sq_bv_residue {p d : ℕ} (ho : ¬ 2 ∣ d) :
    p % 8 = 5 ∧ d ∣ sqN p ↔ p % (8*d) = (4*d+1) % (8*d) := by
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr ho
  have h4 : d.Coprime 4 := h2.symm.pow_right 2
  have h8 : Nat.Coprime 8 d := h2.pow_left 3
  have ha : (4*d+1) % d = 1 % d := by simp [Nat.add_mod]
  change _ ↔ p ≡ 4*d+1 [MOD 8*d]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul h8]
  change _ ↔ p % 8 = (4*d+1) % 8 ∧ p % d = (4*d+1) % d
  rw [ha, show (4*d+1) % 8 = 5 by omega]
  refine and_congr_right fun hp => ?_
  have he : p - 1 = 4 * sqN p := by unfold sqN; omega
  rw [eq_comm (a:=p % d)]
  change _ ↔ 1 ≡ p [MOD d]
  rw [Nat.modEq_iff_dvd' (by omega : 1 ≤ p), he]
  exact ⟨fun h => dvd_mul_of_dvd_right h _,h4.dvd_of_dvd_mul_left⟩

lemma sq_bv_count (X : ℕ) {d : ℕ} (ho : ¬ 2 ∣ d) :
    ((sqA X).filter fun p => d ∣ sqN p) = ssRaw X (8*d) (4*d+1) := by
  ext p
  simp only [mem_filter, sqA_mem, ssRaw_mem, ← sq_bv_residue ho, and_assoc]

set_option maxHeartbeats 600000 in
lemma sq_bv_eight : law 5 8 = 1/2 := by
  have hdel : deleted 8 = 1 := by
    rw [deleted,show (8:ℕ).primeFactors = {2} by
      rw [show (8:ℕ) = 2^3 by decide, Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors], prod_singleton, factor_eq Nat.prime_two]
    norm_num [ZMod.χ₄_nat_eq_if_mod_four]
  rw [law, density, ite_eq_left (show Nat.Coprime 5 8 by decide),
    (psi_formula (by decide : 1 ≤ 8)).1, hdel,
    show Nat.totient 8 = 4 by decide, show conic 8 5 = 8 by decide]
  have h := psi_one.1
  push_cast
  field_simp
  ring

lemma sq_bv_law {d : ℕ} (hd : Squarefree d) (ho : ¬ 2 ∣ d) :
    law (4*d+1) (8*d) = 1/2 * ∏ p ∈ d.primeFactors, ssG 1 p := by
  have h8 : Nat.Coprime 8 d := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left 3
  have h5 : law (4*d+1) 8 = law 5 8 := by
    rw [← ssLaw_mod (4*d+1) 8, show (4*d+1) % 8 = 5 by omega]
  have h1 : law (4*d+1) d = law 1 d := by
    rw [← ssLaw_mod (4*d+1) d, show (4*d+1) % d = 1 % d by simp [Nat.add_mod], ssLaw_mod]
  rw [law_mul (by decide : 0 < 8) (Nat.pos_of_ne_zero hd.ne_zero) h8, h5,h1,sq_bv_eight]
  congr 1
  calc
    law 1 d = ∏ p ∈ d.primeFactors, law 1 p := by
      rw [← law_prod (fun p h => Nat.prime_of_mem_primeFactors h), Nat.prod_primeFactors_of_squarefree hd]
    _ = _ := by
      refine prod_congr rfl fun p hp => ?_
      have h2 : p ≠ 2 := fun h => ho (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have h3 : (1:ℤ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      rw [ssG,ite_eq_right h2,ssRes,Int.emod_eq_of_lt (by decide) h3]
      rfl

lemma sq_bv_even (X : ℕ) {d : ℕ} (hd : 0 < d) (he : 2 ∣ d) : sqE X d = 0 := by
  have hh : ((sqA X).filter fun p => d ∣ sqN p) = ∅ := by
    ext p
    simp only [mem_filter, notMem_empty, iff_false]
    exact fun h => sqN_odd h.1 (he.trans h.2)
  have hg : (∏ p ∈ d.primeFactors, ssG 1 p) = 0 :=
    prod_eq_zero (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,hd.ne'⟩) (by simp [ssG])
  simp [sqE,hh,hg]

lemma sq_bv_err (X : ℕ) {d : ℕ} (hd : Squarefree d) :
    sqE X d ≤ primeErr X (8*d) (4*d+1) := by
  by_cases he : 2 ∣ d
  · rw [sq_bv_even X (Nat.pos_of_ne_zero hd.ne_zero) he]
    exact abs_nonneg _
  have hm : ssBase X * law (4*d+1) (8*d) = primeMain X (8*d) (4*d+1) := by
    change psi 1 * primeIntegral X * (density (8*d) (4*d+1) / psi 1) =
      density (8*d) (4*d+1) * primeIntegral X
    have h := psi_one.1
    field_simp
  rw [sqE, sq_bv_count X he, primeErr, ← hm, sq_bv_law hd he,
    ← mul_assoc, show ssBase X * (1/2) = ssBase X / 2 by ring]
  exact le_rfl

lemma sq_bv_tau {d : ℕ} (hd : 0 < d) : tau d ≤ tau (8*d) := by
  unfold tau
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro i hi
  exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors hi) _, by positivity⟩

lemma sq_bv_sum (X : ℕ) {D B : ℝ} (h : 8 * D ≤ B) :
    sqTail X D ≤ ∑ m ∈ Icc 1 ⌊B⌋₊, tau m * primeErr X m (4*(m/8)+1) := by
  let S := (Icc 1 ⌊D⌋₊).filter Squarefree
  let f := fun m : ℕ => tau m * primeErr X m (4*(m/8)+1)
  have hs : S.image (fun d => 8*d) ⊆ Icc 1 ⌊B⌋₊ := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have hdD : (d:ℝ) ≤ D := (Nat.le_floor_iff' (by omega : d ≠ 0)).mp h2
    exact mem_Icc.mpr ⟨by omega, Nat.le_floor (by push_cast; linarith only [h,hdD])⟩
  calc
    sqTail X D ≤ ∑ d ∈ S, f (8*d) := by
      refine sum_le_sum fun d hd => ?_
      have hsq := (mem_filter.mp hd).2
      have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      simp only [f, Nat.mul_div_cancel_left d (by decide : 0 < 8)]
      exact mul_le_mul (sq_bv_tau hd0) (sq_bv_err X hsq) (abs_nonneg _) (ssTau_nn _)
    _ = ∑ m ∈ S.image (fun d => 8*d), f m := by
      rw [sum_image (by intro a _ b _ he; dsimp at he; omega)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => mul_nonneg (ssTau_nn _) (abs_nonneg _))

theorem sqTail_small (h : SsVolume) (hb : SsBV) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ' : θ < 1/8) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, sqTail X ((X:ℝ)^θ) ≤ ε * (ssScale 1 X / 2) := by
  obtain ⟨σ, hσ,hσ'⟩ := exists_between hθ'
  obtain ⟨K,_,hv⟩ := hb σ (hθ.trans hσ.le) hσ'
  filter_upwards [hv,ssBudget_le h (by decide : (1:ℤ) ≠ 0) K (half_pos he),
    (ssPower (sub_pos.mpr hσ)).eventually (eventually_ge_atTop 8),eventually_ge_atTop 1]
      with X hv' hu hh hx
  have hX : 0 < (X:ℝ) := by positivity
  have hσX : 8 * (X:ℝ)^θ ≤ (X:ℝ)^σ := by
    have hh' := mul_le_mul_of_nonneg_right hh (Real.rpow_pos_of_pos hX θ).le
    rw [← Real.rpow_add hX,sub_add_cancel] at hh'
    exact hh'
  refine (sq_bv_sum X hσX).trans ((hv' (fun m => 4*(m/8)+1)).trans ?_)
  rw [show ε * (ssScale 1 X / 2) = ε/2 * ssScale 1 X by ring]
  simpa only [ssBudget, mul_div_assoc] using hu

end
end Conjectures.Goldbach.Ogp12SieveQuarter_aux
