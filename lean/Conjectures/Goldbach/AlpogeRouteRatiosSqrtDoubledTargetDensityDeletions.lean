import Mathlib
section
namespace TargetDeletion
open ArithmeticFunction Finset Real
def bad (N : ℕ) : Finset ℕ := (N.primeFactors ×ˢ Icc 1 (Nat.log 2 N)).image (fun z => z.1^z.2)
lemma bad_mem (N n : ℕ) (hN : N ≠ 0) (hn : n ≤ N) (hc : ¬ N.Coprime n)
    (h : vonMangoldt n ≠ 0) : n ∈ bad N := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp h)
  obtain ⟨t,ht,htN,htp⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  obtain rfl := (Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow htp)
  exact mem_image.mpr ⟨(t,k),mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨ht,htN,hN⟩,
    mem_Icc.mpr ⟨hk,Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le k).trans hn)⟩⟩,rfl⟩

lemma bad_count (N : ℕ) (hN : 0<N) : ((bad N).card:ℝ) ≤ 4*(Real.log N)^2 := by
  have hp : (2:ℕ)^N.primeFactors.card ≤ N := calc
    _ = ∏ _ ∈ N.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ N.primeFactors, p := prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have hlog {k : ℕ} (h : 2^k ≤ N) : (k:ℝ) ≤ 2*Real.log N := by
    have hh := Real.log_le_log (by positivity : (0:ℝ)<2^k) (show (2:ℝ)^k ≤ N by exact_mod_cast h)
    rw [Real.log_pow] at hh
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤_) (sub_nonneg.mpr (show (1/2:ℝ)≤Real.log 2 by linarith [log_two_gt_d9]))]
  have hc : (bad N).card ≤ N.primeFactors.card*Nat.log 2 N := by
    exact card_image_le.trans (by simp)
  have hL : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc
    _ ≤ (N.primeFactors.card:ℝ)*(Nat.log 2 N:ℝ) := by exact_mod_cast hc
    _ ≤ (2*Real.log N)*(2*Real.log N) := mul_le_mul (hlog hp) (hlog (Nat.pow_log_le_self 2 hN.ne')) (by positivity) (by positivity)
    _ = _ := by ring
end TargetDeletion
end
section
open Filter Real
namespace TargetDeletion
theorem small_bound :
    Tendsto (fun N : ℕ => 4*(Real.log N)^4/(N:ℝ) + 4*(Real.log N)^2/Real.sqrt N) atTop (nhds 0) := by
  have h₁ := (isLittleO_log_rpow_rpow_atTop (4:ℕ) (show 0 < (1:ℝ) by norm_num)).tendsto_div_nhds_zero
  have h₂ := (isLittleO_log_rpow_rpow_atTop (2:ℕ) (show 0 < (1/2:ℝ) by norm_num)).tendsto_div_nhds_zero
  simp only [Real.rpow_natCast,Real.rpow_one,←Real.sqrt_eq_rpow] at h₁ h₂
  have h := ((h₁.comp tendsto_natCast_atTop_atTop).const_mul 4).add ((h₂.comp tendsto_natCast_atTop_atTop).const_mul 4)
  simpa only [Function.comp_apply,Pi.add_apply,mul_zero,add_zero,mul_div_assoc] using h
end TargetDeletion
end
section
open ArithmeticFunction Real
namespace TargetDeletion
noncomputable def anc (n : ℕ) : ℝ := if n = 0 then 0 else 1-(n:ℝ)^((1:ℝ)/32-5/2)
lemma anc_bounds (n : ℕ) : 0 ≤ anc n ∧ anc n ≤ 1 ∧ sqrt n*(1-anc n) ≤ 1 := by
  by_cases hn : n=0
  · simp [anc,hn]
  have hn' : (1:ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have he : (n:ℝ)^((1:ℝ)/32-5/2) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)
  simp only [anc,ite_eq_right hn,sub_sub_cancel]
  refine ⟨by linarith,by linarith [rpow_nonneg (by positivity : (0:ℝ)≤n) ((1:ℝ)/32-5/2)],?_⟩
  rw [sqrt_eq_rpow,← rpow_add (by linarith : (0:ℝ)<n)]
  exact rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)

noncomputable def base (N n m : ℕ) := sqrt n * sqrt m * (vonMangoldt n * vonMangoldt m)/(N:ℝ)^2
lemma base_nonneg (N n m : ℕ) : 0 ≤ base N n m := by unfold base; positivity
lemma log_bound {N n : ℕ} (hN : 0<N) (hn : n≤N) : vonMangoldt n ≤ Real.log N := by
  by_cases hz : n=0
  · simpa [hz] using Real.log_nonneg (show (1:ℝ)≤N by exact_mod_cast hN)
  exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz : (0:ℝ)<n) (by exact_mod_cast hn))
lemma mass_bounds (N n m : ℕ) (hN : 0<N) (hn : n≤N) (hm : m≤N) :
    base N n m ≤ (Real.log N)^2/(N:ℝ) ∧
    base N n m - base N n m * anc n * anc m ≤ 2*sqrt N*(Real.log N)^2/(N:ℝ)^2 := by
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hL : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hΛ : vonMangoldt n * vonMangoldt m ≤ (Real.log N)^2 := by
    rw [sq]; exact mul_le_mul (log_bound hN hn) (log_bound hN hm) vonMangoldt_nonneg hL
  have sn : sqrt n ≤ sqrt N := sqrt_le_sqrt (by exact_mod_cast hn)
  have sm : sqrt m ≤ sqrt N := sqrt_le_sqrt (by exact_mod_cast hm)
  have hr : sqrt n * sqrt m ≤ (N:ℝ) := (mul_le_mul sn sm (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt hNr.le)
  have an := anc_bounds n
  have am := anc_bounds m
  constructor
  · unfold base
    calc
      _ ≤ (N:ℝ)*(Real.log N)^2/(N:ℝ)^2 := div_le_div_of_nonneg_right
        (mul_le_mul hr hΛ (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) hNr.le) (sq_nonneg _)
      _ = _ := by field_simp
  · have h1 := mul_le_mul an.2.2 sm (sqrt_nonneg _) (by norm_num : (0:ℝ)≤1)
    have h2 := mul_le_mul ((mul_le_mul_of_nonneg_left an.2.1 (sqrt_nonneg (n:ℝ))).trans_eq (mul_one _))
      am.2.2 (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr am.2.1)) (sqrt_nonneg _)
    have hd : sqrt n * sqrt m - sqrt n * sqrt m * anc n * anc m ≤ 2*sqrt N := by
      nlinarith only [h1,h2,sn]
    calc
      _ = (sqrt n * sqrt m - sqrt n * sqrt m * anc n * anc m)*
        (vonMangoldt n*vonMangoldt m)/(N:ℝ)^2 := by unfold base; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul hd hΛ (by positivity) (by positivity)) (sq_nonneg _)
end TargetDeletion
end
section
open Finset ArithmeticFunction
namespace TargetDeletion
noncomputable def delta (N n : ℕ) :=
  base N n (N-n) - if N.Coprime n then base N n (N-n)*anc n*anc (N-n) else 0

lemma sum_bounds (N : ℕ) (hN : 0<N) :
    0 ≤ ∑ n ∈ range (N+1), delta N n ∧
    ∑ n ∈ range (N+1), delta N n ≤ 4*(Real.log N)^4/N + 4*(Real.log N)^2/Real.sqrt N := by
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  let L := Real.log (N:ℝ)
  let s := Real.sqrt (N:ℝ)
  have hs : 0<s := Real.sqrt_pos.mpr hNr
  have hss : s^2=(N:ℝ) := Real.sq_sqrt hNr.le
  let A := L^2/(N:ℝ)
  let E := 2*s*L^2/(N:ℝ)^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  constructor
  · apply sum_nonneg; intro n _
    dsimp only [delta]; split_ifs
    · have b := base_nonneg N n (N-n)
      exact sub_nonneg.mpr (calc
        _ ≤ base N n (N-n)*anc n * 1 := mul_le_mul_of_nonneg_left (anc_bounds _).2.1 (mul_nonneg b (anc_bounds _).1)
        _ ≤ base N n (N-n)*1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (anc_bounds _).2.1 b
        _ = _ := mul_one _)
    · simpa using base_nonneg N n (N-n)
  have point (n : ℕ) (hn : n ∈ range (N+1)) :
      delta N n ≤ (if n ∈ bad N then A else 0) + E := by
    have hle : n≤N := by simpa using hn
    have h := mass_bounds N n (N-n) hN hle (Nat.sub_le ..)
    have hterm : 0 ≤ (if n ∈ bad N then A else 0) := by split_ifs <;> first | exact hA | rfl
    dsimp only [delta]
    by_cases hc : N.Coprime n
    · rw [ite_eq_left hc]
      exact h.2.trans (le_add_of_nonneg_left hterm)
    · rw [ite_eq_right hc]
      by_cases hz : vonMangoldt n = 0
      · simpa [base,hz] using add_nonneg hterm hE
      · rw [ite_eq_left (bad_mem N n hN.ne' hle hc hz),sub_zero]
        exact h.1.trans (le_add_of_nonneg_right hE)
  have hcount : ((range (N+1)).filter (fun n => n ∈ bad N)).card ≤ (bad N).card :=
    card_le_card (fun n hn => (mem_filter.mp hn).2)
  have hsize : ((N+1:ℕ):ℝ) ≤ 2*(N:ℝ) := by push_cast; linarith [show (1:ℝ)≤N by exact_mod_cast hN]
  calc
    _ ≤ ∑ n ∈ range (N+1), ((if n ∈ bad N then A else 0) + E) := sum_le_sum point
    _ = (((range (N+1)).filter (fun n => n ∈ bad N)).card:ℝ)*A+((N+1:ℕ):ℝ)*E := by
      rw [sum_add_distrib,← sum_filter]; simp
    _ ≤ (4*L^2)*A+(2*(N:ℝ))*E := add_le_add
      (mul_le_mul_of_nonneg_right ((show (((range (N+1)).filter (fun n => n ∈ bad N)).card:ℝ) ≤ (bad N).card by exact_mod_cast hcount).trans (bad_count N hN)) hA)
      (mul_le_mul_of_nonneg_right hsize hE)
    _ = _ := by
      change 4*L^2*(L^2/N)+2*(N:ℝ)*(2*s*L^2/(N:ℝ)^2) = 4*L^4/N+4*L^2/s
      rw [← hss]
      field_simp; ring
end TargetDeletion
end
open TargetDeletion


theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledTargetDensityDeletions : (by
  classical
  exact
    let Λ := ArithmeticFunction.vonMangoldt
    let anchor := fun (η : ℝ) (n : ℕ) => if n = 0 then (0 : ℝ) else 1-(n : ℝ)^(η-5/2)
    let mass := fun (N : ℕ) (η : ℝ) =>
      ∑ n ∈ Finset.range (N+1),
        if N.Coprime n then
          Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2*
            Λ n*Λ (N-n)*anchor η n*anchor η (N-n)
        else 0
    let U := fun N : ℕ =>
      ∑ n ∈ Finset.range (N+1),
        Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2 *
          ArithmeticFunction.vonMangoldt n*ArithmeticFunction.vonMangoldt (N-n)
    Filter.Tendsto (fun N : ℕ => U N-mass N (1/32)) Filter.atTop (nhds 0)) := by
  intro Λ anchor mass U
  have eqN (N : ℕ) : U N - mass N (1/32) = ∑ n ∈ Finset.range (N+1), delta N n := by
    dsimp only [U,mass]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n _
    have eq : Real.sqrt ((n:ℝ)*(N-n:ℕ))/(N:ℝ)^2*Λ n*Λ (N-n) = base N n (N-n) := by
      rw [Real.sqrt_mul (by positivity : (0:ℝ)≤n)]
      dsimp only [base,Λ]; ring
    dsimp only [Λ] at eq ⊢
    simp only [eq,delta,anc,anchor]
  apply squeeze_zero' (g:=fun N : ℕ => 4*(Real.log N)^4/(N:ℝ) + 4*(Real.log N)^2/Real.sqrt N) _ _ small_bound
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [eqN]; exact (sum_bounds N hN).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [eqN]; exact (sum_bounds N hN).2
