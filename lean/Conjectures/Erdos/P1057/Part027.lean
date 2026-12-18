import Conjectures.Erdos.P1057.Part026

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_constant_restriction_error {S : Type*} [Fintype S]
    (μ : S → ℝ) (hμ0 : ∀ s, 0 ≤ μ s) (hμ : ∑ s, μ s = 1)
    (good : S → Prop) [DecidablePred good] (c : ℂ) :
    ‖(∑ s, if good s then (μ s : ℂ) * c else 0) - c‖ =
      (∑ s, μ s * (if ¬good s then 1 else 0)) * ‖c‖ := by
  let a : ℝ := ∑ s, μ s * (if good s then 1 else 0)
  let b : ℝ := ∑ s, μ s * (if ¬good s then 1 else 0)
  have hab : a + b = 1 := by
    rw [← hμ]
    dsimp only [a, b]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    by_cases hs : good s <;> simp [hs]
  have hb : 0 ≤ b := sum_nonneg (fun s _ => mul_nonneg (hμ0 s) (by split_ifs <;> norm_num))
  have he : (∑ s, if good s then (μ s : ℂ) * c else 0) = (a : ℂ) * c := by
    dsimp only [a]
    rw [Complex.ofReal_sum, sum_mul]
    apply sum_congr rfl
    intro s _
    by_cases hs : good s <;> simp [hs]
  have hd : (a : ℂ) * c - c = ((a : ℂ) - 1) * c := by ring
  rw [he, hd]
  have hh : (a : ℂ) - 1 = -(b : ℂ) := by
    exact_mod_cast (show a - 1 = -b by linarith)
  rw [hh, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sqrt_scaled_rpow {N c : ℝ} (hN : 0 < N) (hc : 0 ≤ c) (p : ℝ) :
    Real.sqrt (c*N^p) = Real.sqrt c*N^(p/2) := by
  rw [Real.sqrt_mul hc,Real.sqrt_eq_rpow (N^p),← Real.rpow_mul hN.le]
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curvature_sqrt_power_bounds {N eps c C lam : ℝ}
    (hN : 1 ≤ N) (heps : 0 ≤ eps) (hc : 0 < c) (hC : 0 ≤ C)
    (hlo : c*N^(-2+eps) ≤ lam) (hhi : lam ≤ C*N^(-eps/2)) :
    Real.sqrt lam ≤ Real.sqrt C*N^(-eps/4) ∧
      1/Real.sqrt lam ≤ (N/Real.sqrt c)*N^(-eps/4) := by
  have hN0 : 0 < N := by linarith
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hp : 0 < N^(-1+eps/2) := Real.rpow_pos_of_pos hN0 _
  have hlo' := Real.sqrt_le_sqrt hlo
  have hhi' := Real.sqrt_le_sqrt hhi
  rw [sqrt_scaled_rpow hN0 hc.le] at hlo'
  rw [sqrt_scaled_rpow hN0 hC] at hhi'
  have he1 : (-2+eps)/2 = -1+eps/2 := by ring
  have he2 : (-eps/2)/2 = -eps/4 := by ring
  rw [he1] at hlo'
  rw [he2] at hhi'
  refine ⟨hhi',?_⟩
  have hinv := one_div_le_one_div_of_le (mul_pos hsc hp) hlo'
  have hpow : N^(-1+eps/2)*N*N^(-eps/2) = 1 := by
    calc
      _ = N^((-1+eps/2)+1+(-eps/2)) := by
        rw [Real.rpow_add hN0 ((-1+eps/2)+1) (-eps/2),
          Real.rpow_add hN0 (-1+eps/2) 1,Real.rpow_one]
      _ = 1 := by
        have he : (-1+eps/2)+1+(-eps/2) = 0 := by ring
        rw [he,Real.rpow_zero]
  have hid : 1/(Real.sqrt c*N^(-1+eps/2)) = (N/Real.sqrt c)*N^(-eps/2) := by
    apply (div_eq_iff (ne_of_gt (mul_pos hsc hp))).mpr
    calc
      1 = (Real.sqrt c/Real.sqrt c)*(N^(-1+eps/2)*N*N^(-eps/2)) := by
        rw [div_self hsc.ne',hpow,one_mul]
      _ = _ := by ring
  rw [hid] at hinv
  exact hinv.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (by linarith : -eps/2 ≤ -eps/4)) (by positivity))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem curvature_test_power_saving {N eps c C lam A D M : ℝ}
    (hN : 1 ≤ N) (heps : 0 ≤ eps) (hc : 0 < c) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hM : 0 ≤ M) (hlen : M ≤ D*N)
    (hlo : c*N^(-2+eps) ≤ lam) (hhi : lam ≤ C*N^(-eps/2)) :
    6*(A*M*Real.sqrt lam+2/Real.sqrt lam) ≤
      (6*(A*D*Real.sqrt C+2/Real.sqrt c))*N*N^(-eps/4) := by
  obtain ⟨hroot,hinv⟩ := curvature_sqrt_power_bounds hN heps hc hC hlo hhi
  have ht1 : A*M*Real.sqrt lam ≤ A*(D*N)*(Real.sqrt C*N^(-eps/4)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hlen hA) hroot
      (Real.sqrt_nonneg _) (by positivity)
  have ht2 : 2/Real.sqrt lam ≤ 2*((N/Real.sqrt c)*N^(-eps/4)) := by
    have h := mul_le_mul_of_nonneg_left hinv (show (0 : ℝ) ≤ 2 by norm_num)
    simpa only [mul_one_div] using h
  calc
    _ ≤ 6*(A*(D*N)*(Real.sqrt C*N^(-eps/4))+2*((N/Real.sqrt c)*N^(-eps/4))) := by linarith
    _ = _ := by ring
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def logarithmicAmbientLeft (N c : ℝ) : ℤ := Int.ceil (N-c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def logarithmicAmbientRight (N C c : ℝ) : ℤ :=
  logarithmicAmbientLeft N c + (Nat.ceil (C*N):ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_ambient_interval_contains
    (N C c : ℝ) (a b : ℤ) (hN : 1 ≤ N) (hC : 1 ≤ C)
    (ha : N ≤ (a:ℝ)+c) (hb : (b:ℝ)+1+c ≤ C*N) :
    logarithmicAmbientLeft N c ≤ a ∧ b ≤ logarithmicAmbientRight N C c := by
  constructor
  · apply Int.ceil_le.mpr
    linarith
  · have hleft := Int.le_ceil (N-c)
    have hright := Nat.le_ceil (C*N)
    have hh : (b:ℝ) ≤ (logarithmicAmbientRight N C c : ℝ) := by
      simp only [logarithmicAmbientRight, logarithmicAmbientLeft, Int.cast_add, Int.cast_natCast]
      linarith
    exact_mod_cast hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_ambient_length_bounds (N C c : ℝ) (hN : 1 ≤ N) (hC : 1 ≤ C) :
    N ≤ ((logarithmicAmbientRight N C c-logarithmicAmbientLeft N c+1:ℤ):ℝ) ∧
    ((logarithmicAmbientRight N C c-logarithmicAmbientLeft N c+1:ℤ):ℝ) ≤ (C+2)*N := by
  have hCN : 0 ≤ C*N := by positivity
  have hlo := Nat.le_ceil (C*N)
  have hhi := Nat.ceil_lt_add_one hCN
  simp only [logarithmicAmbientRight, add_sub_cancel_left, Int.cast_add,
    Int.cast_natCast, Int.cast_one]
  constructor <;> nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_ambient_order (N C c : ℝ) :
    logarithmicAmbientLeft N c ≤ logarithmicAmbientRight N C c := by
  dsimp only [logarithmicAmbientRight]
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_ambient_box
    (N C c s x : ℝ) (hN : 1 ≤ N) (hC : 1 ≤ C) (hs : s ≤ N)
    (hx : x ∈ Set.Icc (logarithmicAmbientLeft N c:ℝ)
      ((logarithmicAmbientRight N C c:ℝ)+1)) :
    N ≤ x+c ∧ x+c+s ≤ (C+5)*N := by
  have hl := Int.le_ceil (N-c)
  have hu := Int.ceil_lt_add_one (N-c)
  have hv := Nat.ceil_lt_add_one (show 0 ≤ C*N by positivity)
  simp only [logarithmicAmbientRight, logarithmicAmbientLeft,
    Int.cast_add, Int.cast_natCast] at hx
  constructor <;> nlinarith [hx.1,hx.2]
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_shift_power_le_sqrt (N ε : ℝ) (k : ℕ)
    (hN : 1 ≤ N) (hε : ε ≤ 1) (hk : 2 ≤ k) :
    N^(ε/(2*(k:ℝ))) ≤ Real.sqrt N := by
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  rw [Real.sqrt_eq_rpow]
  apply Real.rpow_le_rpow_of_exponent_le hN
  apply (div_le_iff₀ (show 0 < 2*(k:ℝ) by positivity)).mpr
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_shift_sum_le_scale (N ε : ℝ) (k : ℕ) (hs : List ℤ)
    (hN : 1 ≤ N) (hε : ε ≤ 1) (hk : 2 ≤ k) (hkN : (k:ℝ)^2 ≤ N)
    (hlen : hs.length = k-2)
    (hshifts : ∀ h ∈ hs, h ≤ (Nat.floor (N^(ε/(2*(k:ℝ)))):ℤ)) :
    (hs.map (fun h : ℤ => (h:ℝ))).sum ≤ N := by
  have hN0 : 0 ≤ N := by linarith
  have hpow := logarithmic_shift_power_le_sqrt N ε k hN hε hk
  have hfloor := Nat.floor_le (Real.rpow_nonneg hN0 (ε/(2*(k:ℝ))))
  have hpoint : ∀ h ∈ hs.map (fun h : ℤ => (h:ℝ)), h ≤ Real.sqrt N := by
    intro h hh
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hh
    have hz' : (z:ℝ) ≤ (Nat.floor (N^(ε/(2*(k:ℝ)))):ℝ) := by
      exact_mod_cast hshifts z hz
    exact hz'.trans (hfloor.trans hpow)
  have hsum := List.sum_le_card_nsmul (hs.map (fun h : ℤ => (h:ℝ))) (Real.sqrt N) hpoint
  have hlenR : (hs.length:ℝ) ≤ k := by exact_mod_cast (show hs.length ≤ k by omega)
  calc
    _ ≤ (hs.length:ℝ)*Real.sqrt N := by simpa only [List.length_map, nsmul_eq_mul] using hsum
    _ ≤ (k:ℝ)*Real.sqrt N := mul_le_mul_of_nonneg_right hlenR (Real.sqrt_nonneg _)
    _ ≤ N := by
      have hsqr := Real.sq_sqrt hN0
      have hkR : (0:ℝ) ≤ k := Nat.cast_nonneg _
      have hkle : (k:ℝ) ≤ Real.sqrt N := by nlinarith [Real.sqrt_nonneg N]
      nlinarith [Real.sqrt_nonneg N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_floor_shift_bounds (N ε : ℝ) (k : ℕ)
    (hN : 1 ≤ N) (hε : ε ≤ 1) (hk : 2 ≤ k)
    (hpow2 : 2 ≤ N^(ε/(2*(k:ℝ)))) :
    1 ≤ (Nat.floor (N^(ε/(2*(k:ℝ)))):ℤ) ∧
    (Nat.floor (N^(ε/(2*(k:ℝ)))):ℝ) ≤ N := by
  have hN0 : 0 ≤ N := by linarith
  have hf := Nat.lt_floor_add_one (N^(ε/(2*(k:ℝ))))
  have hfloor := Nat.floor_le (Real.rpow_nonneg hN0 (ε/(2*(k:ℝ))))
  constructor
  · have hpos : (0:ℝ) < (Nat.floor (N^(ε/(2*(k:ℝ)))):ℝ) := by linarith
    exact_mod_cast (show 1 ≤ Nat.floor (N^(ε/(2*(k:ℝ)))) by exact_mod_cast hpos)
  · have hp := logarithmic_shift_power_le_sqrt N ε k hN hε hk
    have hsqrtN : Real.sqrt N ≤ N := by nlinarith [Real.sq_sqrt hN0, Real.sqrt_nonneg N]
    exact hfloor.trans (hp.trans hsqrtN)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_divisor_sum_rearrange (a b : ℕ) (lam : ℕ → ℂ) (F : ℕ → ℂ) :
    (∑ n ∈ Ioc a b, (∑ d ∈ n.divisors, lam d)*F n) =
      ∑ d ∈ Icc 1 b, lam d*(∑ n ∈ (Ioc a b).filter (fun n => d ∣ n), F n) := by
  classical
  have hdiv (n : ℕ) (hn : n ∈ Ioc a b) :
      n.divisors = (Icc 1 b).filter (fun d => d ∣ n) := by
    have hn' := mem_Ioc.mp hn
    have hnp : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn'.1
    ext d
    simp only [Nat.mem_divisors,mem_filter,mem_Icc]
    constructor
    · rintro ⟨hd,hn0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hnp,(Nat.le_of_dvd hnp hd).trans hn'.2⟩,hd⟩
    · rintro ⟨hd,hdn⟩
      exact ⟨hdn,hnp.ne'⟩
  calc
    _ = ∑ n ∈ Ioc a b, ∑ d ∈ Icc 1 b, if d ∣ n then lam d*F n else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [hdiv n hn,sum_mul,sum_filter]
    _ = ∑ d ∈ Icc 1 b, ∑ n ∈ Ioc a b, if d ∣ n then lam d*F n else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [mul_sum,sum_filter]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_divisor_sum_norm_bound (a b : ℕ) (lam : ℕ → ℂ) (F : ℕ → ℂ)
    (R : ℕ → ℝ)
    (hR : ∀ d ∈ Icc 1 b, lam d ≠ 0 →
      ‖∑ n ∈ (Ioc a b).filter (fun n => d ∣ n), F n‖ ≤ R d) :
    ‖∑ n ∈ Ioc a b, (∑ d ∈ n.divisors, lam d)*F n‖ ≤
      ∑ d ∈ Icc 1 b, ‖lam d‖*R d := by
  rw [interval_divisor_sum_rearrange]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d hd
  by_cases hz : lam d = 0
  · simp [hz]
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hR d hd hz) (norm_nonneg _)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_interval_multiples (a b d : ℕ) (hd : 0 < d) (F : ℕ → ℂ) :
    ∑ n ∈ (Ioc a b).filter (fun n => d ∣ n), F n =
      ∑ m ∈ Ioc (a/d) (b/d), F (m*d) := by
  classical
  symm
  apply sum_bij (fun (m : ℕ) _ => m*d)
  · intro m hm
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hl,
      (Nat.le_div_iff_mul_le hd).mp hr⟩,dvd_mul_left d m⟩
  · intro m hm n hn he
    exact Nat.eq_of_mul_eq_mul_right hd he
  · intro n hn
    obtain ⟨hn,hdn⟩ := mem_filter.mp hn
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    have he : n/d*d=n := Nat.div_mul_cancel hdn
    refine ⟨n/d, mem_Ioc.mpr ⟨?_, ?_⟩, he⟩
    · apply (Nat.div_lt_iff_lt_mul hd).mpr
      rwa [he]
    · exact Nat.div_le_div_right hr
  · intro m hm
    rfl
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_sum_le_residue_phase_bounds {q : ℕ} [NeZero q]
    (S : Finset ℕ) (χ : DirichletCharacter ℂ q) (F : ℕ → ℂ) {E : ℝ}
    (hE : 0 ≤ E)
    (hclass : ∀ a : ZMod q, IsUnit a →
      ‖∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = a), F n‖ ≤ E) :
    ‖∑ n ∈ S, χ (n : ZMod q)*F n‖ ≤ (q : ℝ)*E := by
  classical
  rw [← sum_fiberwise S (fun n : ℕ => (n : ZMod q)) (fun n => χ (n : ZMod q)*F n)]
  have he (a : ZMod q) :
      (∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = a), χ (n : ZMod q)*F n) =
      χ a*(∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = a), F n) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [(mem_filter.mp hn).2]
  simp_rw [he]
  calc
    _ ≤ ∑ a : ZMod q, ‖χ a*(∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = a), F n)‖ := norm_sum_le _ _
    _ ≤ ∑ _a : ZMod q, E := by
      apply sum_le_sum
      intro a ha
      by_cases hau : IsUnit a
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (χ.norm_le_one a) (norm_nonneg _)).trans
          (by simpa only [one_mul] using hclass a hau)
      · rw [MulChar.map_nonunit χ hau,zero_mul,norm_zero]
        exact hE
    _ = (q : ℝ)*E := by simp [ZMod.card]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolFreePart_mul (P : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primePoolFreePart P (a * b) = primePoolFreePart P a * primePoolFreePart P b := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos
    (Nat.pos_of_ne_zero (primePoolPart_ne_zero P a))
    (Nat.pos_of_ne_zero (primePoolPart_ne_zero P b)))
  calc
    (primePoolPart P a * primePoolPart P b) * primePoolFreePart P (a * b) =
        primePoolPart P (a * b) * primePoolFreePart P (a * b) := by
      rw [primePoolPart_mul P ha hb]
    _ = a * b := primePoolPart_mul_primePoolFreePart P (a * b)
    _ = (primePoolPart P a * primePoolFreePart P a) *
        (primePoolPart P b * primePoolFreePart P b) := by
      rw [primePoolPart_mul_primePoolFreePart, primePoolPart_mul_primePoolFreePart]
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolFreePart_eq_self_of_disjoint (P : Finset ℕ) {n : ℕ}
    (hn : n ≠ 0) (hfree : Disjoint n.primeFactors P) : primePoolFreePart P n = n := by
  have hp := primePoolPart_eq_one_of_disjoint hfree.symm
    (Nat.mem_factoredNumbers_of_primeFactors_subset hn (fun _ h => h))
  rw [primePoolFreePart, hp, Nat.div_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dvd_primePoolFreePart_iff (P : Finset ℕ) {d n : ℕ} (hn : n ≠ 0) :
    d ∣ primePoolFreePart P n ↔ d ∣ n ∧ Disjoint d.primeFactors P := by
  constructor
  · intro hd
    refine ⟨dvd_trans hd (Nat.div_dvd_of_dvd (primePoolPart_dvd P n)), ?_⟩
    exact (primePoolFreePart_primeFactors_disjoint P n).mono_left
      (Nat.primeFactors_mono hd (primePoolFreePart_ne_zero P hn))
  · rintro ⟨hd, hfree⟩
    obtain ⟨k, rfl⟩ := hd
    have hd0 : d ≠ 0 := by intro h; apply hn; simp [h]
    have hk0 : k ≠ 0 := by intro h; apply hn; simp [h]
    rw [primePoolFreePart_mul P hd0 hk0, primePoolFreePart_eq_self_of_disjoint P hd0 hfree]
    exact dvd_mul_right d _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisors_primePoolFreePart (P : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    (primePoolFreePart P n).divisors = n.divisors.filter (fun d => Disjoint d.primeFactors P) := by
  classical
  ext d
  constructor
  · intro hd
    have h := (dvd_primePoolFreePart_iff P hn).mp (Nat.mem_divisors.mp hd).1
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h.1, hn⟩, h.2⟩
  · intro hd
    obtain ⟨hd, hfree⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨(dvd_primePoolFreePart_iff P hn).mpr
      ⟨(Nat.mem_divisors.mp hd).1, hfree⟩, primePoolFreePart_ne_zero P hn⟩
end Bounty
end
section
open MeasureTheory Set
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_regime_integral_le (R l A B C : ℝ) (f g h : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hl : 0 ≤ l) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (E : Set ℝ) (hE : MeasurableSet E) (hED : E ⊆ Icc (-R) R)
    (hg0 : ∀ t ∈ Icc (-R) R, 0 ≤ g t)
    (hh0 : ∀ t ∈ Icc (-R) R, 0 ≤ h t)
    (hsmall : ∀ t ∈ Icc (-R) R, t ∉ E → f t ≤ A * g t)
    (hhigh : ∀ t ∈ E, l < |t| → f t ≤ B * h t)
    (hlow : ∀ t ∈ E, |t| ≤ l → f t ≤ C) :
    (∫ t in Icc (-R) R, f t) ≤
      A * (∫ t in Icc (-R) R, g t) + B * (∫ t in E, h t) + 2 * l * C := by
  classical
  let D := Icc (-R) R
  let L := Icc (-l) l
  have hfD : IntegrableOn f D := hf.continuousOn.integrableOn_Icc
  have hgD : IntegrableOn g D := hg.continuousOn.integrableOn_Icc
  have hhD : IntegrableOn h D := hh.continuousOn.integrableOn_Icc
  have hcD : IntegrableOn (fun _ : ℝ => C) D :=
    continuous_const.continuousOn.integrableOn_Icc
  have hcL : IntegrableOn (fun _ : ℝ => C) L :=
    continuous_const.continuousOn.integrableOn_Icc
  have hLi : MeasurableSet L := measurableSet_Icc
  have hEi := hhD.indicator hE
  have hCi := hcD.indicator hLi
  have hpoint : ∀ t ∈ D,
      f t ≤ A * g t + B * E.indicator h t + L.indicator (fun _ => C) t := by
    intro t ht
    have hag : 0 ≤ A * g t := mul_nonneg hA (hg0 t ht)
    have hbh : 0 ≤ B * h t := mul_nonneg hB (hh0 t ht)
    by_cases he : t ∈ E
    · by_cases htl : |t| ≤ l
      · have htL : t ∈ L := abs_le.mp htl
        simpa only [indicator_of_mem he, indicator_of_mem htL] using
          (hlow t he htl).trans (by linarith : C ≤ A * g t + B * h t + C)
      · have htL : t ∉ L := fun hmem => htl (abs_le.mpr hmem)
        simpa only [indicator_of_mem he, indicator_of_notMem htL, add_zero] using
          (hhigh t he (lt_of_not_ge htl)).trans (by linarith : B * h t ≤ A * g t + B * h t)
    · by_cases htL : t ∈ L
      · simpa only [indicator_of_notMem he, indicator_of_mem htL, mul_zero, add_zero] using
          (hsmall t ht he).trans (by linarith : A * g t ≤ A * g t + C)
      · simpa only [indicator_of_notMem he, indicator_of_notMem htL, mul_zero, add_zero] using
          hsmall t ht he
  have hmajor := setIntegral_mono_on hfD
    (((hgD.const_mul A).add (hEi.const_mul B)).add hCi) measurableSet_Icc hpoint
  have hlowIntegral : (∫ t in D, L.indicator (fun _ => C) t) ≤ 2 * l * C := by
    rw [setIntegral_indicator hLi]
    calc
      (∫ t in D ∩ L, C) ≤ ∫ t in L, C :=
        setIntegral_mono_set hcL (Filter.Eventually.of_forall fun _ => hC)
          (Filter.Eventually.of_forall fun _ ht => ht.2)
      _ = 2 * l * C := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : -l ≤ l)]
        simp only [smul_eq_mul]
        ring
  have hDE : D ∩ E = E := inter_eq_right.mpr hED
  simp only [Pi.add_apply] at hmajor
  have hsplit₁ := integral_add ((hgD.const_mul A).add (hEi.const_mul B)) hCi
  have hsplit₂ := integral_add (hgD.const_mul A) (hEi.const_mul B)
  simp only [Pi.add_apply] at hsplit₁ hsplit₂
  rw [hsplit₁, hsplit₂, integral_const_mul,
    integral_const_mul, setIntegral_indicator hE, hDE] at hmajor
  exact hmajor.trans (by linarith [hlowIntegral])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_regime_integral_bound (R l η Bs Bq Hq Lm Bt : ℝ)
    (S Q M T : ℝ → ℂ) (hS : Continuous S) (hQ : Continuous Q)
    (hM : Continuous M) (hT : Continuous T)
    (hl : 0 ≤ l) (hη : 0 ≤ η) (hBs : 0 ≤ Bs) (_hBq : 0 ≤ Bq)
    (hHq : 0 ≤ Hq) (_hLm : 0 ≤ Lm) (_hBt : 0 ≤ Bt)
    (hSbound : ∀ t ∈ Icc (-R) R, ‖S t‖ ≤ Bs)
    (hQbound : ∀ t ∈ Icc (-R) R, ‖Q t‖ ≤ Bq)
    (hTbound : ∀ t ∈ Icc (-R) R, ‖T t‖ ≤ Bt)
    (hhigh : ∀ t ∈ Icc (-R) R, η < ‖S t‖ → l < |t| → ‖Q t‖ ≤ Hq)
    (hlow : ∀ t ∈ Icc (-R) R, |t| ≤ l → ‖M t‖ ≤ Lm) :
    (∫ t in Icc (-R) R, ‖S t * Q t * M t * T t‖ ^ 2) ≤
      η ^ 2 * (∫ t in Icc (-R) R, ‖Q t * M t * T t‖ ^ 2) +
      Bs ^ 2 * Hq ^ 2 *
        (∫ t in {t ∈ Icc (-R) R | η < ‖S t‖}, ‖M t * T t‖ ^ 2) +
      2 * l * Bs ^ 2 * Bq ^ 2 * Lm ^ 2 * Bt ^ 2 := by
  have hsquare : ∀ t ∈ Icc (-R) R, ‖S t‖ ^ 2 ≤ Bs ^ 2 := fun t ht =>
    (sq_le_sq₀ (norm_nonneg _) hBs).mpr (hSbound t ht)
  have h := three_regime_integral_le R l (η ^ 2) (Bs ^ 2 * Hq ^ 2)
    (Bs ^ 2 * Bq ^ 2 * Lm ^ 2 * Bt ^ 2)
    (fun t => ‖S t * Q t * M t * T t‖ ^ 2)
    (fun t => ‖Q t * M t * T t‖ ^ 2) (fun t => ‖M t * T t‖ ^ 2)
    (by fun_prop) (by fun_prop) (by fun_prop) hl (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
    {t ∈ Icc (-R) R | η < ‖S t‖}
    (measurableSet_Icc.inter (isOpen_lt continuous_const hS.norm).measurableSet)
    (fun _ ht => ht.1) (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (by
      intro t ht he
      have hs : ‖S t‖ ≤ η := le_of_not_gt (fun hh => he ⟨ht, hh⟩)
      have hs2 := (sq_le_sq₀ (norm_nonneg _) hη).mpr hs
      simpa only [norm_mul, mul_pow, mul_assoc] using
        mul_le_mul_of_nonneg_right hs2 (sq_nonneg ‖Q t * M t * T t‖))
    (by
      intro t ht htl
      have hq2 := (sq_le_sq₀ (norm_nonneg _) hHq).mpr (hhigh t ht.1 ht.2 htl)
      have hsq := mul_le_mul (hsquare t ht.1) hq2 (sq_nonneg _) (sq_nonneg _)
      simpa only [norm_mul, mul_pow, mul_assoc] using
        mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖M t * T t‖))
    (by
      intro t ht htl
      simp only [norm_mul, mul_pow]
      gcongr
      · exact hSbound t ht.1
      · exact hQbound t ht.1
      · exact hlow t ht.1 htl
      · exact hTbound t ht.1)
  convert h using 1
  ring
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_regime_rpow_sq {L : ℝ} (hL : 0 < L) (a : ℝ) :
    (L ^ a) ^ (2 : ℕ) = L ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem three_regime_power_budget {L A Cmean Csparse s q t As H B B0 : ℝ}
    (hL : 4 ≤ L)
    (hAs : A + Cmean + 1 ≤ 2 * As)
    (hH : A + 2 * s + Csparse + 1 ≤ 2 * H)
    (hB : A + B0 + 2 * s + 2 * q + 2 * t + 1 ≤ 2 * B) :
    (L ^ (-As)) ^ (2 : ℕ) * L ^ Cmean +
        (L ^ s) ^ (2 : ℕ) * (L ^ (-H)) ^ (2 : ℕ) * L ^ Csparse +
        2 * L ^ B0 * (L ^ s) ^ (2 : ℕ) * (L ^ q) ^ (2 : ℕ) *
          (L ^ (-B)) ^ (2 : ℕ) * (L ^ t) ^ (2 : ℕ) ≤ L ^ (-A) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hout : (L ^ (-As)) ^ (2 : ℕ) * L ^ Cmean ≤ L ^ (-A - 1) := by
    rw [three_regime_rpow_sq hL0, ← Real.rpow_add hL0]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    linarith
  have hhigh : (L ^ s) ^ (2 : ℕ) * (L ^ (-H)) ^ (2 : ℕ) * L ^ Csparse ≤
      L ^ (-A - 1) := by
    rw [three_regime_rpow_sq hL0, three_regime_rpow_sq hL0,
      ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    linarith
  have hlow : 2 * L ^ B0 * (L ^ s) ^ (2 : ℕ) * (L ^ q) ^ (2 : ℕ) *
      (L ^ (-B)) ^ (2 : ℕ) * (L ^ t) ^ (2 : ℕ) ≤ 2 * L ^ (-A - 1) := by
    calc
      _ = 2 * (L ^ B0 * (L ^ s) ^ (2 : ℕ) * (L ^ q) ^ (2 : ℕ) *
          (L ^ (-B)) ^ (2 : ℕ) * (L ^ t) ^ (2 : ℕ)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
        rw [three_regime_rpow_sq hL0, three_regime_rpow_sq hL0,
          three_regime_rpow_sq hL0, three_regime_rpow_sq hL0,
          ← Real.rpow_add hL0, ← Real.rpow_add hL0,
          ← Real.rpow_add hL0, ← Real.rpow_add hL0]
        apply Real.rpow_le_rpow_of_exponent_le hL1
        linarith
  have hfinal : 4 * L ^ (-A - 1) ≤ L ^ (-A) := by
    rw [Real.rpow_sub hL0, Real.rpow_one, ← mul_div_assoc]
    apply (div_le_iff₀ hL0).mpr
    nlinarith [Real.rpow_nonneg hL0.le (-A)]
  linarith
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sparse_logarithmic_prefactor_le_square {c L Y : ℝ} {N : ℕ}
    (_hc : 0 ≤ c) (hL : 1 ≤ L)
    (hlarge : 72 * Real.pi * (3 + 2 * Real.log 4 + 2 * c) + 1 ≤ L)
    (hY : 0 < Y) (hN : 1 ≤ N) (hNY : (N : ℝ) ≤ 4 * Y)
    (hlog : Real.log Y ≤ c * L) :
    72 * Real.pi * (1 + 2 * (1 + Real.log N)) + 1 ≤ L ^ (2 : ℕ) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hlogN : Real.log N ≤ Real.log 4 + c * L := by
    calc
      _ ≤ Real.log (4 * Y) := Real.log_le_log hN0 hNY
      _ = Real.log 4 + Real.log Y := Real.log_mul (by norm_num) hY.ne'
      _ ≤ Real.log 4 + c * L := by linarith
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpi := Real.pi_pos
  have hbase : 3 + 2 * Real.log 4 + 2 * c * L ≤
      (3 + 2 * Real.log 4 + 2 * c) * L := by nlinarith
  have hinner : 1 + 2 * (1 + Real.log N) ≤
      (3 + 2 * Real.log 4 + 2 * c) * L := by linarith
  have hm := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 72 * Real.pi)
  have hlast := mul_le_mul_of_nonneg_right hlarge (by linarith : 0 ≤ L)
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_sparse_logarithmic_prefactor_le_square {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ (Y : ℝ) (N : ℕ), 0 < Y → 1 ≤ N →
      (N : ℝ) ≤ 4 * Y → Real.log Y ≤ c * L →
      72 * Real.pi * (1 + 2 * (1 + Real.log N)) + 1 ≤ L ^ (2 : ℕ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (72 * Real.pi * (3 + 2 * Real.log 4 + 2 * c) + 1)]
    with L hL hlarge
  intro Y N hY hN hNY hlog
  exact sparse_logarithmic_prefactor_le_square hc hL hlarge hY hN hNY hlog
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_residue_interval_sum (A B : ℤ) {q : ℕ} [NeZero q]
    (r : ZMod q) (F : ℤ → ℂ) :
    ∑ n ∈ (Ioc A B).filter (fun n : ℤ => (n : ZMod q) = r), F n =
      ∑ y ∈ Icc ((A-(r.val : ℤ))/(q : ℤ)+1) ((B-(r.val : ℤ))/(q : ℤ)),
        F (y*(q : ℤ)+r.val) := by
  classical
  have hq : 0 < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  symm
  apply sum_bij (fun (y : ℤ) _ => y*(q : ℤ)+r.val)
  · intro y hy
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hy
    have hl := (Int.ediv_lt_iff_lt_mul hq).mp (show (A-(r.val : ℤ))/(q : ℤ) < y by omega)
    have hr := (Int.le_ediv_iff_mul_le hq).mp hhi
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by linarith,by linarith⟩,?_⟩
    apply (ZMod.intCast_eq_iff q _ r).mpr
    exact ⟨y,by ring⟩
  · intro y hy z hz he
    exact mul_right_cancel₀ hq.ne' (by linarith)
  · intro n hn
    obtain ⟨hn,hr⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    obtain ⟨y,hy⟩ := (ZMod.intCast_eq_iff q n r).mp hr
    refine ⟨y,mem_Icc.mpr ⟨?_,?_⟩,by linarith [hy]⟩
    · have hh : (A-(r.val : ℤ))/(q : ℤ) < y :=
        (Int.ediv_lt_iff_lt_mul hq).mpr (by nlinarith [hy])
      omega
    · exact (Int.le_ediv_iff_mul_le hq).mpr (by nlinarith [hy])
  · intro y hy
    rfl
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem progression_multiple_endpoints (a b d q r : ℤ) (hd : 0 < d) (hq : 0 < q) :
    a < (((a/d-r)/q+1)*q+r)*d ∧
      (((b/d-r)/q+1)*q+r)*d ≤ b+d*q := by
  constructor
  · apply (Int.ediv_lt_iff_lt_mul hd).mp
    have h := (Int.ediv_lt_iff_lt_mul hq).mp
      (show (a/d-r)/q < (a/d-r)/q+1 by omega)
    linarith
  · have hq0 := (Int.le_ediv_iff_mul_le hq).mp (show (b/d-r)/q ≤ (b/d-r)/q by rfl)
    have hd0 := (Int.le_ediv_iff_mul_le hd).mp (show b/d ≤ b/d by rfl)
    have hm := mul_le_mul_of_nonneg_right hq0 hd.le
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem progression_real_scale (a b d q r : ℤ) {Y : ℝ} (hd : 0 < d) (hq : 0 < q)
    (hYa : Y ≤ (a : ℝ)+1) (hbY : (b : ℝ) ≤ 2*Y) (hdq : (d : ℝ)*(q : ℝ) ≤ Y) :
    Y/((d : ℝ)*(q : ℝ)) ≤ (((a/d-r)/q+1 : ℤ) : ℝ)+(r : ℝ)/(q : ℝ) ∧
      (((b/d-r)/q : ℤ) : ℝ)+1+(r : ℝ)/(q : ℝ) ≤ 3*(Y/((d : ℝ)*(q : ℝ))) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hprod : 0 < (d : ℝ)*(q : ℝ) := mul_pos hdR hqR
  obtain ⟨hlo,hhi⟩ := progression_multiple_endpoints a b d q r hd hq
  have hloR : (a : ℝ)+1 ≤ ((((a/d-r)/q+1)*q+r)*d : ℤ) := by
    exact_mod_cast (show a+1 ≤ (((a/d-r)/q+1)*q+r)*d by omega)
  have hhiR : (((((b/d-r)/q+1)*q+r)*d : ℤ) : ℝ) ≤ (b : ℝ)+(d : ℝ)*(q : ℝ) := by
    exact_mod_cast hhi
  have he (x : ℤ) : ((x : ℝ)+(r : ℝ)/(q : ℝ))*((d : ℝ)*(q : ℝ)) = ((x*q+r)*d : ℤ) := by
    push_cast
    field_simp
  constructor
  · apply (div_le_iff₀ hprod).mpr
    rw [he]
    exact hYa.trans hloR
  · have hx : (((b/d-r)/q : ℤ) : ℝ)+1+(r : ℝ)/(q : ℝ) =
        (((b/d-r)/q+1 : ℤ) : ℝ)+(r : ℝ)/(q : ℝ) := by push_cast; ring
    have hh : ((((b/d-r)/q : ℤ) : ℝ)+1+(r : ℝ)/(q : ℝ))*((d : ℝ)*(q : ℝ)) ≤ 3*Y := by
      rw [hx,he]
      linarith
    have hh' := (le_div_iff₀ hprod).mpr hh
    calc
      _ ≤ (3*Y)/((d : ℝ)*(q : ℝ)) := hh'
      _ = 3*(Y/((d : ℝ)*(q : ℝ))) := by ring
end Bounty
end
section
open scoped BigOperators Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_four_factor_unit_expansion {r Q : ℕ} (hr : 0 < r) (hrQ : r ≤ Q)
    (u : ℤ) :
    ∃ c : AddChar (Additive (ZMod r)ˣ) ℂ → ℂ,
      (∑ ψ, ‖c ψ‖) ≤ Real.sqrt (Q : ℝ) ∧
      ∀ m a p v : ℕ, m.Coprime r → a.Coprime r → p.Coprime r → v.Coprime r →
        (∑ ψ, c ψ * unitAddCharDirichlet ψ (m : ZMod r) *
          unitAddCharDirichlet ψ (a : ZMod r) * unitAddCharDirichlet ψ (p : ZMod r) *
          unitAddCharDirichlet ψ (v : ZMod r)) =
          Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / r * (m * a * p * v)) : ℝ)) := by
  obtain ⟨c, hc, he⟩ := rational_unit_character_expansion hr hrQ u
  refine ⟨c, hc, ?_⟩
  intro m a p v hm ha hp hv
  simpa only [Nat.cast_mul, map_mul, mul_assoc] using
    he (m * a * p * v) (((hm.mul_left ha).mul_left hp).mul_left hv)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_four_factor_phase_cancel {d q r v n : ℕ}
    (hd : 0 < d) (hq : 0 < q) (hr : d * q = r) (hn : d * v = n)
    (u : ℤ) (m a p : ℕ) :
    Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / r * (m * a * p * n)) : ℝ)) =
      Complex.exp (Complex.I * (2 * Real.pi * ((u : ℝ) / q * (m * a * p * v)) : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hrd : (d : ℝ) * q = r := by exact_mod_cast hr
  have hnd : (d : ℝ) * v = n := by exact_mod_cast hn
  have he : (u : ℝ) / r * (m * a * p * n) = (u : ℝ) / q * (m * a * p * v) := by
    rw [← hrd, ← hnd]
    field_simp
  rw [he]
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_convolution_log_budget {c L U : ℝ} (_hc : 0 ≤ c) (hL : 1 ≤ L)
    (hlarge : 3 * (1 + Real.log 3 + c) ^ (15 : ℕ) ≤ L)
    (hU : 1 ≤ U) (hlog : Real.log U ≤ c * L) :
    3 * (1 + Real.log ⌈2 * U⌉₊) ^ (15 : ℕ) ≤ L ^ (16 : ℕ) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hN0 : 0 < (⌈2 * U⌉₊ : ℝ) :=
    lt_of_lt_of_le (by linarith) (Nat.le_ceil (2 * U))
  have hN : (⌈2 * U⌉₊ : ℝ) ≤ 3 * U := by
    have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * U)
    linarith
  have hlogN : Real.log ⌈2 * U⌉₊ ≤ Real.log 3 + c * L := by
    calc
      _ ≤ Real.log (3 * U) := Real.log_le_log hN0 hN
      _ = Real.log 3 + Real.log U := Real.log_mul (by norm_num) hU0.ne'
      _ ≤ Real.log 3 + c * L := by linarith
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlinear : 1 + Real.log ⌈2 * U⌉₊ ≤ (1 + Real.log 3 + c) * L := by nlinarith
  have hbase : 0 ≤ 1 + Real.log ⌈2 * U⌉₊ := by
    linarith [Real.log_natCast_nonneg ⌈2 * U⌉₊]
  calc
    _ ≤ 3 * ((1 + Real.log 3 + c) * L) ^ (15 : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hlinear 15) (by norm_num)
    _ = (3 * (1 + Real.log 3 + c) ^ (15 : ℕ)) * L ^ (15 : ℕ) := by ring
    _ ≤ L * L ^ (15 : ℕ) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = L ^ (16 : ℕ) := by ring
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_four_factor_residual_scale {beta d eta C : ℝ}
    (hbeta : beta < 1) (_hd : 0 < d) (heta : eta < (2 / 5 : ℝ) * d) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ Y P P' U : ℝ,
      0 < Y → 0 < P → 0 < P' → d * L ≤ Real.log Y →
      P ≤ Real.exp (L ^ beta) → P' ≤ Real.exp (eta * L) →
      Y / (C * P * P') ≤ U → Y ^ (3 / 5 : ℝ) ≤ U := by
  have hgap : 0 < (2 / 5 : ℝ) * d - eta := by linarith
  filter_upwards [eventually_mul_rpow_log_add_le_rpow zero_lt_one hbeta hgap 1 (Real.log C),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)]
    with L hbudget hlogL hL
  intro Y P P' U hY hP hP' hlogY hsmall hlarge hU
  simp only [one_mul, Real.rpow_one] at hbudget
  have hpow : L ^ beta ≤ L ^ beta * Real.log L :=
    le_mul_of_one_le_right (Real.rpow_nonneg hL.le beta) hlogL
  have hden : C * P * P' ≤ Y ^ (2 / 5 : ℝ) := by
    calc
      _ ≤ C * Real.exp (L ^ beta) * Real.exp (eta * L) := by gcongr
      _ = Real.exp (Real.log C + L ^ beta + eta * L) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hC]
      _ ≤ Real.exp ((2 / 5 : ℝ) * (d * L)) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ Real.exp ((2 / 5 : ℝ) * Real.log Y) := Real.exp_le_exp.mpr (by linarith)
      _ = Y ^ (2 / 5 : ℝ) := by rw [Real.rpow_def_of_pos hY]; congr 1; ring
  calc
    Y ^ (3 / 5 : ℝ) = Y / Y ^ (2 / 5 : ℝ) := by
      rw [show (3 / 5 : ℝ) = 1 - 2 / 5 by norm_num, Real.rpow_sub hY, Real.rpow_one]
    _ ≤ Y / (C * P * P') := div_le_div_of_nonneg_left hY.le (by positivity) hden
    _ ≤ U := hU
end Bounty
end
section
open Finset
namespace Bounty
section
variable
  (A B : Finset ℕ)
  (α β : ℕ → ℂ)
  (hA : ∀ a ∈ A, 0 < a)
  (hB : ∀ b ∈ B, 0 < b)
  (hα : ∀ a, a ∉ A → α a = 0)
  (hβ : ∀ b, b ∉ B → β b = 0)
  (n : ℕ)
include A B α β hA hB hα hβ n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_divisor_convolution_box  :
    (∑ d ∈ n.divisors, α d*β (n/d)) =
      ∑ a ∈ A, ∑ b ∈ B, if a*b = n then α a*β b else 0 := by
  classical
  rw [← Nat.sum_divisorsAntidiagonal (fun a b => α a*β b)]
  rw [← sum_product A B (fun ab : ℕ × ℕ => if ab.1*ab.2 = n then α ab.1*β ab.2 else 0)]
  apply sum_bij_ne_zero (fun ab _ _ => ab)
  · intro ab hab hne
    apply mem_product.mpr
    constructor
    · by_contra hn
      exact hne (by rw [hα _ hn,zero_mul])
    · by_contra hn
      exact hne (by rw [hβ _ hn,mul_zero])
  · intro ab hab hne cd hcd hne' he
    exact he
  · intro ab hab hne
    have he : ab.1*ab.2 = n := by
      by_contra hh
      exact hne (if_neg hh)
    have hn : n ≠ 0 := by
      rw [← he]
      exact Nat.ne_of_gt (Nat.mul_pos (hA _ (mem_product.mp hab).1) (hB _ (mem_product.mp hab).2))
    exact ⟨ab,Nat.mem_divisorsAntidiagonal.mpr ⟨he,hn⟩,
      (by simpa only [if_pos he] using hne),rfl⟩
  · intro ab hab hne
    exact (if_pos (Nat.mem_divisorsAntidiagonal.mp hab).1).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_divisor_convolution_support  (hn : n ∉ (A ×ˢ B).image (fun ab => ab.1*ab.2)) :
    (∑ d ∈ n.divisors, α d*β (n/d)) = 0 := by
  classical
  rw [finite_divisor_convolution_box A B α β hA hB hα hβ n]
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  apply if_neg
  intro he
  exact hn (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he⟩)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_divisor_convolution_transform (S A B : Finset ℕ) (α β F : ℕ → ℂ)
    (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b)
    (hα : ∀ a, a ∉ A → α a = 0) (hβ : ∀ b, b ∉ B → β b = 0)
    (hS : ∀ a ∈ A, ∀ b ∈ B, a*b ∈ S) :
    (∑ n ∈ S, (∑ d ∈ n.divisors, α d*β (n/d))*F n) =
      ∑ a ∈ A, ∑ b ∈ B, α a*β b*F (a*b) := by
  classical
  simp_rw [finite_divisor_convolution_box A B α β hA hB hα hβ]
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [sum_eq_single (a*b)]
  · simp only [ite_true]
  · intro n hn hne
    exact if_neg (Ne.symm hne)
  · intro hn
    exact (hn (hS a ha b hb)).elim
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_finite_dyadic_intervals (U : ℝ) (hU : 0 ≤ U) (K : ℕ) (F : ℕ → ℂ) :
    (∑ j ∈ range K, ∑ n ∈ Ioc ⌊(2 : ℝ)^j*U⌋₊ ⌊(2 : ℝ)^(j+1)*U⌋₊, F n) =
      ∑ n ∈ Ioc ⌊U⌋₊ ⌊(2 : ℝ)^K*U⌋₊, F n := by
  induction K with
  | zero => simp only [range_zero,sum_empty,pow_zero,one_mul,Ioc_self]
  | succ K ih =>
    rw [sum_range_succ,ih]
    apply sum_Ioc_consecutive F
    · apply Nat.floor_le_floor
      exact le_mul_of_one_le_left hU (one_le_pow₀ (by norm_num))
    · apply Nat.floor_le_floor
      rw [pow_succ]
      nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K) hU]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_finite_dyadic_closed_intervals (U : ℝ) (hU : 0 ≤ U) (K : ℕ) (F : ℕ → ℂ) :
    (∑ j : Fin K, ∑ n ∈ Icc (⌊(2 : ℝ)^j.val*U⌋₊+1) ⌊(2 : ℝ)^(j.val+1)*U⌋₊, F n) =
      ∑ n ∈ Ioc ⌊U⌋₊ ⌊(2 : ℝ)^K*U⌋₊, F n := by
  simp_rw [Icc_add_one_left_eq_Ioc]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ∑ n ∈ Ioc ⌊(2 : ℝ)^j*U⌋₊ ⌊(2 : ℝ)^(j+1)*U⌋₊, F n) K]
  exact sum_finite_dyadic_intervals U hU K F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_interval_geometry {U : ℝ} (hU : 0 ≤ U) (j : ℕ) :
    (2 : ℝ)^j*U ≤ (⌊(2 : ℝ)^j*U⌋₊+1 : ℕ) ∧
      (⌊(2 : ℝ)^(j+1)*U⌋₊ : ℝ) ≤ 2*((2 : ℝ)^j*U) := by
  constructor
  · simpa only [Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one ((2 : ℝ)^j*U)).le
  · calc
      _ ≤ (2 : ℝ)^(j+1)*U := Nat.floor_le (by positivity)
      _ = _ := by rw [pow_succ]; ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_roughBand_real_iff {A B W : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℕ) :
    n ∈ roughBand A B W ↔ A < (n : ℝ) ∧ (n : ℝ) ≤ B ∧
      ∀ p ∈ n.primeFactors, W < (p : ℝ) := by
  classical
  simp only [roughBand,mem_filter,mem_Ioc,Nat.floor_lt hA,Nat.le_floor_iff hB]
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem roughBand_filter_real_interval {A B U V W : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hU : 0 ≤ U) (hV : 0 ≤ V) :
    (roughBand A B W).filter (fun n : ℕ => U < (n : ℝ) ∧ (n : ℝ) ≤ V) =
      roughBand (max A U) (min B V) W := by
  classical
  ext n
  simp only [mem_filter,mem_roughBand_real_iff hA hB,
    mem_roughBand_real_iff (le_max_of_le_left hA) (le_min hB hV),max_lt_iff,le_min_iff]
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_rough_dyadic_scales {c aLong eta : ℝ}
    (hc : 0 < c) (Jlo Jhi : ℕ)
    (hLong : aLong < c/2^Jhi) (hShort : (6/5 : ℝ)*(c/2^Jlo) ≤ eta) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℕ, Jlo ≤ j → j ≤ Jhi → ∀ U : ℝ, 0 < U →
      ((candidateRoughBand c L j).filter (fun n : ℕ => U < (n : ℝ) ∧ (n : ℝ) ≤ 2*U)).Nonempty →
      Real.exp (aLong*L) ≤ U ∧ U ≤ Real.exp (eta*L) ∧
      U ≤ max (Real.exp (c*L/2^j)) U ∧
      max (Real.exp (c*L/2^j)) U ≤ min (Real.exp ((6/5 : ℝ)*c*L/2^j)) (2*U) ∧
      min (Real.exp ((6/5 : ℝ)*c*L/2^j)) (2*U) ≤ 2*U ∧
      (candidateRoughBand c L j).filter (fun n : ℕ => U < (n : ℝ) ∧ (n : ℝ) ≤ 2*U) =
        roughBand (max (Real.exp (c*L/2^j)) U)
          (min (Real.exp ((6/5 : ℝ)*c*L/2^j)) (2*U)) (Real.exp (Real.sqrt L)) := by
  classical
  have hgap : 0 < c/2^Jhi-aLong := sub_pos.mpr hLong
  filter_upwards [eventually_ge_atTop (Real.log 2/(c/2^Jhi-aLong)),
    eventually_ge_atTop (0 : ℝ)] with L hLgap hL
  intro j hjlo hjhi U hU hne
  obtain ⟨n,hn⟩ := hne
  obtain ⟨hnrough,hnlo,hnhi⟩ := mem_filter.mp hn
  have hnrange := roughBand_value_bounds (Real.exp_pos _).le (Real.exp_pos _).le hnrough
  have hjlower : c/2^Jhi ≤ c/2^j := by
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) hjhi
  have hjupper : c/2^j ≤ c/2^Jlo := by
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) hjlo
  have hlower : (c/2^Jhi)*L ≤ c*L/2^j := by
    calc
      _ ≤ (c/2^j)*L := mul_le_mul_of_nonneg_right hjlower hL
      _ = _ := by ring
  have hupper : (6/5 : ℝ)*c*L/2^j ≤ eta*L := by
    have hh : (6/5 : ℝ)*(c/2^j) ≤ eta :=
      (mul_le_mul_of_nonneg_left hjupper (by norm_num)).trans hShort
    calc
      _ = ((6/5 : ℝ)*(c/2^j))*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh hL
  have hgapL : Real.log 2 ≤ (c/2^Jhi-aLong)*L := by
    have hh := (div_le_iff₀ hgap).mp hLgap
    nlinarith only [hh]
  have hexp : 2*Real.exp (aLong*L) ≤ Real.exp ((c/2^Jhi)*L) := by
    calc
      _ = Real.exp (Real.log 2+aLong*L) := by
        rw [Real.exp_add,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hgapL])
  have hnlarge : 2*Real.exp (aLong*L) < (n : ℝ) :=
    (hexp.trans (Real.exp_le_exp.mpr hlower)).trans_lt hnrange.1
  refine ⟨by linarith,hnlo.le.trans (hnrange.2.trans (Real.exp_le_exp.mpr hupper)),
    le_max_right _ _,?_,min_le_right _ _,?_⟩
  · exact (max_lt hnrange.1 hnlo).le.trans (le_min hnrange.2 hnhi)
  · exact roughBand_filter_real_interval (Real.exp_pos _).le (Real.exp_pos _).le hU.le (by positivity)
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_error_mass_exponent {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ)*(r : ℝ)*c = 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ J : ℕ, ∀ jStar : ℕ, J < jStar →
      ∀ᶠ L : ℝ in atTop, ∀ e : ℝ,
        |e| ≤ Real.exp L * L^(-D) →
        |e| ≤ candidateCoefficientWindowMass c L q r jStar * L^(-2 : ℝ) := by
  obtain ⟨C, hC, J, hmass⟩ := exists_candidate_coefficient_mass_polynomial_lower hc hr hq0 hq1 hcenter
  refine ⟨C+2, by linarith, J, ?_⟩
  intro jStar hj
  filter_upwards [hmass jStar hj,eventually_gt_atTop (0 : ℝ)] with L hmass hL
  intro e he
  apply he.trans
  calc
    _ = (Real.exp L * L^(-C))*L^(-2 : ℝ) := by
      rw [mul_assoc,← Real.rpow_add hL]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (by positivity)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_pair_error {I : Type*} (s : Finset I)
    (μ W0 W1 : I → ℝ) (f g e : I → ℂ) {ε : ℝ}
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hε : 0 ≤ ε)
    (he : ∀ i ∈ s, ‖e i‖ ≤ W0 i * W1 i * ε) :
    ‖∑ i ∈ s, (μ i : ℂ) * (starRingEnd ℂ) (f i) * g i * e i‖ ≤
      ε * Real.sqrt (∑ i ∈ s, μ i * (W0 i * ‖f i‖)^2) *
        Real.sqrt (∑ i ∈ s, μ i * (W1 i * ‖g i‖)^2) := by
  have hc := Real.sum_mul_le_sqrt_mul_sqrt s
    (fun i => Real.sqrt (μ i) * (W0 i * ‖f i‖))
    (fun i => Real.sqrt (μ i) * (W1 i * ‖g i‖))
  have hs0 : (∑ i ∈ s, (Real.sqrt (μ i) * (W0 i * ‖f i‖))^2) =
      ∑ i ∈ s, μ i * (W0 i * ‖f i‖)^2 := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hμ i hi)]
  have hs1 : (∑ i ∈ s, (Real.sqrt (μ i) * (W1 i * ‖g i‖))^2) =
      ∑ i ∈ s, μ i * (W1 i * ‖g i‖)^2 := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hμ i hi)]
  rw [hs0, hs1] at hc
  calc
    _ ≤ ∑ i ∈ s, ‖(μ i : ℂ) * (starRingEnd ℂ) (f i) * g i * e i‖ := norm_sum_le _ _
    _ ≤ ε * ∑ i ∈ s, (Real.sqrt (μ i) * (W0 i * ‖f i‖)) *
        (Real.sqrt (μ i) * (W1 i * ‖g i‖)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hμ i hi), Complex.norm_conj]
      calc
        _ ≤ μ i * ‖f i‖ * ‖g i‖ * (W0 i * W1 i * ε) :=
          mul_le_mul_of_nonneg_left (he i hi)
            (mul_nonneg (mul_nonneg (hμ i hi) (norm_nonneg _)) (norm_nonneg _))
        _ = (Real.sqrt (μ i))^2 * ‖f i‖ * ‖g i‖ * (W0 i * W1 i * ε) := by
          rw [Real.sq_sqrt (hμ i hi)]
        _ = _ := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hc hε
end Bounty
end
section
namespace Bounty
section Phase
variable {K L X : Type*} (E : K → X → Type*)
  (target : ∀ k x, E k x → X) (update : ∀ k, L → (x : X) → E k x → L)
  (phase : ∀ k, L → (x : X) → E k x → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def deterministicLedgerPhase : ∀ ks, L → (x : X) → FiniteEventPath E target ks x → ℂ
  | [], _, _, _ => 1
  | k :: ks, l, x, ⟨e, p⟩ =>
      phase k l x e * deterministicLedgerPhase ks (update k l x e) (target k x e) p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_ledger_phase_eq_lifted (ks : List K) (l : L) (x : X)
    (p : FiniteEventPath E target ks x) :
    deterministicLedgerPhase E target update phase ks l x p =
      finiteEventLocalPhase (fun k (s : L × X) => E k s.2)
        (finiteLedgerEventTarget E target update) (fun k s => phase k s.1 s.2)
        ks (l, x) ((finiteLedgerEventPathEquiv E target update ks l x).symm p) := by
  induction ks generalizing l x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨e, p⟩
    exact congrArg (phase k l x e * ·) (ih (update k l x e) (target k x e) p)
end Phase
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_memory_labeled_scalar_instances
    {G I : Type*} (f₁ f₂ : Fintype G) (d₁ d₂ : DecidableEq G)
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (ζ : I → ℝ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (L R : PhysicalMarkLists P J ell) :
    @physicalMemoryLabeledScalar G I f₁ d₁ P J ell V patterns C ζ K a L R =
    @physicalMemoryLabeledScalar G I f₂ d₂ P J ell V patterns C ζ K a L R := by
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim d₁ d₂
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_mass_instances {G : Type*} (f₁ f₂ : Fintype G)
    {P : G → Finset ℕ} {J : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (a : PhysicalAuxLabels P C) :
    @physicalAuxMass G f₁ P J V C a = @physicalAuxMass G f₂ P J V C a := by
  cases Subsingleton.elim f₁ f₂
  rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_kernel_expansion {X D I : Type*} [Fintype X] [Fintype I]
    [DecidableEq D] (μ : X → ℝ) (cell : X → D) (kept : Finset D)
    (ψ : I → X → ℂ) (x y : X) :
    finiteCellFrameKernel μ cell kept ψ x y =
      ∑ d ∈ kept, ∑ i, ((1 / finiteCellMass μ cell d : ℝ) : ℂ) *
        (if cell x = d then ψ i x else 0) *
        (if cell y = d then (starRingEnd ℂ) (ψ i y) else 0) := by
  by_cases hxy : cell x = cell y
  · by_cases hx : cell x ∈ kept
    · rw [finiteCellFrameKernel, if_pos ⟨hxy, hx⟩,
        sum_eq_single (cell x)]
      · simp only [← hxy, ite_true, finiteMeasureFrameKernel, mul_sum, mul_assoc]
      · intro d _ hd
        simp only [if_neg (Ne.symm hd), mul_zero, zero_mul, sum_const_zero]
      · exact fun h => (h hx).elim
    · rw [finiteCellFrameKernel, if_neg (by simp only [hx, and_false, not_false_eq_true])]
      symm
      apply sum_eq_zero
      intro d hd
      have hxd : cell x ≠ d := by intro he; exact hx (he.symm ▸ hd)
      simp only [if_neg hxd, mul_zero, zero_mul, sum_const_zero]
  · rw [finiteCellFrameKernel, if_neg (by simp only [hxy, false_and, not_false_eq_true])]
    symm
    apply sum_eq_zero
    intro d _
    by_cases hx : cell x = d
    · have hy : cell y ≠ d := by intro he; exact hxy (hx.trans he.symm)
      simp only [if_neg hy, mul_zero, sum_const_zero]
    · simp only [if_neg hx, mul_zero, zero_mul, sum_const_zero]
end Bounty
end
section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_shifted_fourier_cross (m n δ : ℤ) :
    (∫ x in (0 : ℝ)..1, conj (fourier m (x : AddCircle (1 : ℝ))) *
      fourier n (x : AddCircle (1 : ℝ)) * fourier (-δ) (x : AddCircle (1 : ℝ))) =
      if n = m+δ then 1 else 0 := by
  simp_rw [mul_assoc, ← fourier_add]
  rw [integral_fourier_cross]
  simp only [show (m = n + -δ) ↔ n = m+δ by omega]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_fourier_shift_correlation (S T : Finset ℤ) (f g : ℤ → ℂ) (δ : ℤ) :
    (∫ x in (0 : ℝ)..1, conj (finiteFourierSum S f x) * finiteFourierSum T g x *
      fourier (-δ) (x : AddCircle (1 : ℝ))) =
      ∑ n ∈ S, if n+δ ∈ T then conj (f n) * g (n+δ) else 0 := by
  have hcont (m n : ℤ) : Continuous (fun x : ℝ =>
      (conj (f m)*g n) * (conj (fourier m (x : AddCircle (1 : ℝ))) *
        fourier n (x : AddCircle (1 : ℝ)) * fourier (-δ) (x : AddCircle (1 : ℝ)))) :=
    continuous_const.mul (((continuous_fourier_real m).star.mul
      (continuous_fourier_real n)).mul (continuous_fourier_real (-δ)))
  have hpoint (x : ℝ) :
      conj (finiteFourierSum S f x) * finiteFourierSum T g x *
          fourier (-δ) (x : AddCircle (1 : ℝ)) =
        ∑ m ∈ S, ∑ n ∈ T, (conj (f m)*g n) *
          (conj (fourier m (x : AddCircle (1 : ℝ))) *
            fourier n (x : AddCircle (1 : ℝ)) * fourier (-δ) (x : AddCircle (1 : ℝ))) := by
    simp only [finiteFourierSum, map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum
    (fun m _ => (continuous_finsetSum T (fun n _ => hcont m n)).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro m _
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hcont m n).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, integral_shifted_fourier_cross]
  simp
end Bounty
end
section
open MeasureTheory
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_pairing_energy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, conj (f x)*g x ∂μ‖ ≤
      Real.sqrt (∫ x, ‖f x‖^2 ∂μ)*Real.sqrt (∫ x, ‖g x‖^2 ∂μ) := by
  calc
    _ ≤ ∫ x, ‖conj (f x)*g x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖*‖g x‖ ∂μ := by simp only [norm_mul, RCLike.norm_conj]
    _ ≤ _ := by
      have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa using hf) (by simpa using hg)
      simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_window_ceiling_bounds {Y : ℝ} (hY : 1 ≤ Y) :
    (⌈4 * Real.exp 2 * Y⌉₊ : ℝ) ≤ 5 * Real.exp 2 * Y ∧
    (⌈4 * Real.exp 2 * Y⌉₊ : ℝ) / (Y / 8) ≤ 40 * Real.exp 2 ∧
    Real.log (⌈4 * Real.exp 2 * Y⌉₊ : ℝ) ≤ Real.log 5 + 2 + Real.log Y := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hE : 1 ≤ Real.exp (2 : ℝ) := Real.one_le_exp (by norm_num)
  have hEY : 1 ≤ Real.exp 2 * Y := by
    simpa only [one_mul] using mul_le_mul hE hY (by norm_num : (0 : ℝ) ≤ 1) (Real.exp_pos _).le
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * Real.exp 2 * Y)
  have hbound : (⌈4 * Real.exp 2 * Y⌉₊ : ℝ) ≤ 5 * Real.exp 2 * Y := by nlinarith
  have hN : 0 < (⌈4 * Real.exp 2 * Y⌉₊ : ℝ) :=
    lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  refine ⟨hbound, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < Y / 8)).mpr
    nlinarith
  · calc
      Real.log (⌈4 * Real.exp 2 * Y⌉₊ : ℝ) ≤ Real.log (5 * Real.exp 2 * Y) :=
        Real.log_le_log hN hbound
      _ = Real.log 5 + 2 + Real.log Y := by
        rw [Real.log_mul (by positivity) hY0.ne',
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cover_integral_le {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset I) (B : Set X) (C : I → Set X) (f : X → ℝ)
    (hB : MeasurableSet B) (hC : ∀ i ∈ s, MeasurableSet (C i))
    (hf : ∀ x, 0 ≤ f x) (hIB : IntegrableOn f B μ)
    (hIC : ∀ i ∈ s, IntegrableOn f (C i) μ)
    (hcover : ∀ x ∈ B, ∃ i ∈ s, x ∈ C i) :
    (∫ x in B, f x ∂μ) ≤ ∑ i ∈ s, ∫ x in C i, f x ∂μ := by
  classical
  have hint (i : I) (hi : i ∈ s) : Integrable ((C i).indicator f) μ :=
    (hIC i hi).integrable_indicator (hC i hi)
  have hpos (i : I) (x : X) : 0 ≤ (C i).indicator f x := by
    by_cases hx : x ∈ C i
    · simpa only [Set.indicator_of_mem hx] using hf x
    · simp only [Set.indicator_of_notMem hx, le_refl]
  calc
    _ = ∫ x, B.indicator f x ∂μ := (integral_indicator hB).symm
    _ ≤ ∫ x, ∑ i ∈ s, (C i).indicator f x ∂μ := by
      apply integral_mono (hIB.integrable_indicator hB) (integrable_finsetSum s hint)
      intro x
      dsimp only
      by_cases hx : x ∈ B
      · obtain ⟨i, hi, hxi⟩ := hcover x hx
        rw [Set.indicator_of_mem hx]
        have h := single_le_sum (fun j _ => hpos j x) hi
        simpa only [Set.indicator_of_mem hxi] using h
      · rw [Set.indicator_of_notMem hx]
        exact sum_nonneg (fun i _ => hpos i x)
    _ = _ := by
      rw [integral_finsetSum s hint]
      apply sum_congr rfl
      intro i hi
      exact integral_indicator (hC i hi)
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def dyadicAbsShell (R : ℝ) (n : ℕ) : Set ℝ :=
  {t | (2:ℝ)^n*R ≤ |t| ∧ |t| < (2:ℝ)^(n+1)*R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_abs_shell_measurable (R : ℝ) (n : ℕ) :
    MeasurableSet (dyadicAbsShell R n) := by
  unfold dyadicAbsShell
  exact (isClosed_le continuous_const continuous_abs).measurableSet.inter
    (isOpen_lt continuous_abs continuous_const).measurableSet
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_abs_shell_disjoint {R : ℝ} (hR : 0 < R) :
    Pairwise (fun i j => Disjoint (dyadicAbsShell R i) (dyadicAbsShell R j)) := by
  intro i j hij
  apply Set.disjoint_left.2
  intro t hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hp : (2:ℝ)^(i+1) ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hp hR.le |>.trans hj.1)) hi.2
  · have hp : (2:ℝ)^(j+1) ≤ (2:ℝ)^i := pow_le_pow_right₀ (by norm_num) h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hp hR.le |>.trans hi.1)) hj.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_abs_shell_union {R : ℝ} (hR : 0 < R) :
    (⋃ n : ℕ, dyadicAbsShell R n) = {t : ℝ | R ≤ |t|} := by
  ext t
  constructor
  · intro ht
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ht
    exact (le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))).trans hn.1
  · intro ht
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((le_div_iff₀ hR).2 (by simpa using ht)) (show (1:ℝ)<2 by norm_num)
    exact Set.mem_iUnion.2 ⟨n, (le_div_iff₀ hR).1 hn, (div_lt_iff₀ hR).1 hn'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_dyadic_abs_shells {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf : Integrable f) :
    (∫ t in {t : ℝ | R ≤ |t|}, f t) =
      ∑' n : ℕ, ∫ t in dyadicAbsShell R n, f t := by
  rw [← dyadic_abs_shell_union hR]
  exact integral_iUnion (dyadic_abs_shell_measurable R)
    (dyadic_abs_shell_disjoint hR) hf.integrableOn
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_scale_exp_ratio {b L Y H : ℝ}
    (hY : Real.exp (b*L) ≤ Y) (hH : H ≤ Real.exp ((b/2)*L)) :
    H/Y ≤ Real.exp (-(b/2)*L) := by
  have hYp : 0 < Y := (Real.exp_pos _).trans_le hY
  calc
    H/Y ≤ Real.exp ((b/2)*L)/Y := div_le_div_of_nonneg_right hH hYp.le
    _ ≤ Real.exp ((b/2)*L)/Real.exp (b*L) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hY
    _ = _ := by rw [← Real.exp_sub]; congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_local_scale_error {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (A B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ Y H E : ℝ,
      Real.exp (b*L) ≤ Y → 1 ≤ H → H ≤ Real.exp ((b/2)*L) → E ≤ Y*L^B →
      H ≤ Y/64 ∧ C*(H/Y)^2*E ≤ Y*L^(-A)/2 := by
  have hs : Tendsto (fun L : ℝ => Real.exp (-(b/2)*L)) atTop (nhds 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (b/2) (by positivity)
  have he : Tendsto (fun L : ℝ => C*(L^(A+B)*Real.exp (-b*L))) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A+B) b hb).const_mul C
  filter_upwards [hs.eventually_le_const (by norm_num : (0:ℝ)<1/64),
    he.eventually_le_const (by norm_num : (0:ℝ)<1/2), eventually_gt_atTop (0:ℝ)] with L hs he hL
  intro Y H E hY hH hHu hE
  have hYp : 0 < Y := (Real.exp_pos _).trans_le hY
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hr := local_scale_exp_ratio hY hHu
  have hsmall : H ≤ Y/64 := by
    have hh := (div_le_iff₀ hYp).1 (hr.trans hs)
    linarith
  refine ⟨hsmall, ?_⟩
  have hr2 : (H/Y)^2 ≤ Real.exp (-b*L) := by
    calc
      (H/Y)^2 ≤ (Real.exp (-(b/2)*L))^2 := pow_le_pow_left₀ (by positivity) hr 2
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  have hbound : C*Real.exp (-b*L)*L^B ≤ L^(-A)/2 := by
    have he' := mul_le_mul_of_nonneg_right he (Real.rpow_pos_of_pos hL (-A)).le
    have hpow : L^(A+B)*L^(-A) = L^B := by
      rw [← Real.rpow_add hL]
      congr 1
      ring
    calc
      _ = (C*(L^(A+B)*Real.exp (-b*L)))*L^(-A) := by rw [← hpow]; ring
      _ ≤ (1/2)*L^(-A) := he'
      _ = _ := by ring
  calc
    C*(H/Y)^2*E ≤ C*(H/Y)^2*(Y*L^B) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ C*Real.exp (-b*L)*(Y*L^B) := by gcongr
    _ = Y*(C*Real.exp (-b*L)*L^B) := by ring
    _ ≤ Y*(L^(-A)/2) := mul_le_mul_of_nonneg_left hbound hYp.le
    _ = _ := by ring
end Bounty
end
section
namespace Bounty
section Schedule
variable {K X : Type*} (E : K → X → Type*) (target : ∀ k x, E k x → X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_phase_schedule_cast (phase : ∀ k x, E k x → ℂ)
    {ks ks' : List K} (h : ks = ks') (x : X) (p : FiniteEventPath E target ks x) :
    finiteEventLocalPhase E target phase ks' x
        (cast (congrArg (fun steps => FiniteEventPath E target steps x) h) p) =
      finiteEventLocalPhase E target phase ks x p := by
  cases h
  rfl
end Schedule
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_weighted_integral_square {μ : Measure ℝ} {κ F : ℝ → ℂ} {M : ℝ}
    (hκ : Integrable κ μ) (hF : AEStronglyMeasurable F μ)
    (hM : 0 ≤ M) (hFM : ∀ u, ‖F u‖ ≤ M) :
    Integrable (fun u => κ u * F u) μ ∧
    ‖∫ u, κ u * F u ∂μ‖^2 ≤
      (∫ u, ‖κ u‖ ∂μ) * ∫ u, ‖κ u‖ * ‖F u‖^2 ∂μ := by
  have hnorm : Integrable (fun u => ‖κ u‖ * ‖F u‖) μ := by
    apply (hκ.norm.mul_const M).mono' (hκ.aestronglyMeasurable.norm.mul hF.norm)
    filter_upwards [] with u
    change ‖‖κ u‖ * ‖F u‖‖ ≤ ‖κ u‖ * M
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hFM u) (norm_nonneg _)
  have hsq : Integrable (fun u => ‖κ u‖ * ‖F u‖^2) μ := by
    apply (hκ.norm.mul_const (M^2)).mono' (hκ.aestronglyMeasurable.norm.mul (hF.norm.pow 2))
    filter_upwards [] with u
    change ‖‖κ u‖ * ‖F u‖^2‖ ≤ ‖κ u‖ * M^2
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [pow_two] using mul_le_mul (hFM u) (hFM u) (norm_nonneg _) hM
  have hint : Integrable (fun u => κ u * F u) μ := by
    apply hnorm.mono' (hκ.aestronglyMeasurable.mul hF)
    filter_upwards [] with u
    change ‖κ u * F u‖ ≤ ‖κ u‖ * ‖F u‖
    exact (norm_mul _ _).le
  refine ⟨hint, ?_⟩
  let A := ∫ u, ‖κ u‖ ∂μ
  let B := ∫ u, ‖κ u‖ * ‖F u‖ ∂μ
  let C := ∫ u, ‖κ u‖ * ‖F u‖^2 ∂μ
  have hA : 0 ≤ A := integral_nonneg (fun u => norm_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (fun u => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hbound : ‖∫ u, κ u * F u ∂μ‖ ≤ B := by
    simpa only [B, norm_mul] using norm_integral_le_integral_norm (fun u => κ u * F u)
  have hquad (x : ℝ) : 0 ≤ C - 2*x*B + x^2*A := by
    have hq : 0 ≤ ∫ u, ‖κ u‖ * (‖F u‖ - x)^2 ∂μ :=
      integral_nonneg (fun u => mul_nonneg (norm_nonneg (κ u)) (sq_nonneg (‖F u‖ - x)))
    have heq : (fun u => ‖κ u‖ * (‖F u‖ - x)^2) =
        (fun u => (‖κ u‖*‖F u‖^2 - (2*x)*(‖κ u‖*‖F u‖)) + x^2*‖κ u‖) := by
      funext u
      ring
    have hlin : Integrable (fun u => (2*x)*(‖κ u‖*‖F u‖)) μ := hnorm.const_mul _
    have hcon : Integrable (fun u => x^2*‖κ u‖) μ := hκ.norm.const_mul _
    have hsub : Integrable (fun u => ‖κ u‖*‖F u‖^2 - (2*x)*(‖κ u‖*‖F u‖)) μ :=
      hsq.sub hlin
    rw [heq, integral_add hsub hcon, integral_sub hsq hlin,
      integral_const_mul, integral_const_mul] at hq
    exact hq
  have hBC : B^2 ≤ A*C := by
    by_cases hAz : A = 0
    · have hBM : B ≤ M*A := by
        calc
          B ≤ ∫ u, ‖κ u‖*M ∂μ := integral_mono hnorm (hκ.norm.mul_const M)
            (fun u => mul_le_mul_of_nonneg_left (hFM u) (norm_nonneg _))
          _ = M*A := by rw [integral_mul_const]; ring
      have hBz : B = 0 := by rw [hAz, mul_zero] at hBM; exact le_antisymm hBM hB
      rw [hBz,hAz]
      simp
    · have hq := mul_nonneg hA (hquad (B/A))
      have heq : A * (C - 2*(B/A)*B + (B/A)^2*A) = A*C - B^2 := by
        field_simp
        ring
      rw [heq] at hq
      nlinarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans hBC
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_major_arc_polynomial_count {L q K : ℝ} {k : ℤ}
    (hL : 5 ≤ L) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hk : (k.natAbs : ℝ) ≤ L^K) :
    (⌊L^q⌋₊ : ℝ)*(2*((⌊L^q⌋₊*(k.natAbs+1) : ℕ) : ℝ)+1) ≤
      L^(2*q+K+1) := by
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hq1 : 1 ≤ L^q := Real.one_le_rpow hL1 hq
  have hK1 : 1 ≤ L^K := Real.one_le_rpow hL1 hK
  have hf : (⌊L^q⌋₊ : ℝ) ≤ L^q := Nat.floor_le (by positivity)
  have hh : 1 ≤ L^q*L^K := by
    simpa using mul_le_mul hq1 hK1 zero_le_one (by positivity : 0 ≤ L^q)
  push_cast
  calc
    (⌊L^q⌋₊ : ℝ)*(2*((⌊L^q⌋₊ : ℝ)*((k.natAbs : ℝ)+1))+1) ≤
        L^q*(2*(L^q*(2*L^K))+1) := by gcongr; linarith
    _ ≤ 5*(L^q*L^q*L^K) := by nlinarith [Real.rpow_pos_of_pos hLp q]
    _ ≤ L*(L^q*L^q*L^K) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = L^(2*q+K+1) := by
      calc
        _ = L*L^(q+q+K) := by
          rw [Real.rpow_add hLp (q+q) K, Real.rpow_add hLp q q]
        _ = L^(1+(q+q+K)) := by
          rw [Real.rpow_add hLp 1 (q+q+K), Real.rpow_one]
        _ = _ := by congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_major_arc_denominator {L q K : ℝ} {k : ℤ}
    (hL : 0 < L) (hk : k ≠ 0) (hkB : (k.natAbs : ℝ) ≤ L^K)
    {r : ℕ} (hr : r ∈ Icc 1 ⌊L^q⌋₊) :
    0 < k.natAbs*r ∧ ((k.natAbs*r : ℕ) : ℝ) ≤ L^(K+q) := by
  have hrp : 0 < r := (mem_Icc.mp hr).1
  have hkp : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  refine ⟨Nat.mul_pos hkp hrp, ?_⟩
  have hrf : (r : ℝ) ≤ (⌊L^q⌋₊ : ℝ) := by exact_mod_cast (mem_Icc.mp hr).2
  have hrB : (r : ℝ) ≤ L^q := hrf.trans (Nat.floor_le (by positivity))
  push_cast
  rw [Real.rpow_add hL]
  exact mul_le_mul hkB hrB (by positivity) (by positivity)
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_square_le_twice_error_add_approximation
    (μ : Measure ℝ) (f g : ℝ → ℂ)
    (hf : Integrable (fun t => ‖f t‖^2) μ)
    (he : Integrable (fun t => ‖f t - g t‖^2) μ)
    (hg : Integrable (fun t => ‖g t‖^2) μ) :
    (∫ t, ‖f t‖^2 ∂μ) ≤
      2*(∫ t, ‖f t - g t‖^2 ∂μ) + 2*(∫ t, ‖g t‖^2 ∂μ) := by
  calc
    _ ≤ ∫ t, 2*‖f t - g t‖^2 + 2*‖g t‖^2 ∂μ := by
      apply integral_mono hf ((he.const_mul 2).add (hg.const_mul 2))
      intro t
      change ‖f t‖^2 ≤ 2*‖f t - g t‖^2 + 2*‖g t‖^2
      have ht : ‖f t‖ ≤ ‖f t - g t‖ + ‖g t‖ := by
        simpa only [sub_add_cancel] using norm_add_le (f t - g t) (g t)
      have hs := pow_le_pow_left₀ (norm_nonneg (f t)) ht 2
      nlinarith only [hs, sq_nonneg (‖f t - g t‖ - ‖g t‖)]
    _ = _ := by
      rw [integral_add (he.const_mul 2) (hg.const_mul 2), integral_const_mul,
        integral_const_mul]
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_family_energy_integrable {ι : Type*}
    (S : Finset ι) (c : ι → ℂ) (P : ι → ℝ → ℂ) (a b : ℝ)
    (hP : ∀ i ∈ S, ContinuousOn (P i) (Set.Icc a b)) :
    IntegrableOn (fun t => ‖∑ i ∈ S, c i * P i t‖^2) (Set.Icc a b) := by
  have hc : ContinuousOn (fun t => ∑ i ∈ S, c i * P i t) (Set.Icc a b) := by
    apply continuousOn_finsetSum
    intro i hi
    exact continuousOn_const.mul (hP i hi)
  exact (hc.norm.pow 2).integrableOn_Icc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_family_energy_le {ι : Type*}
    (S : Finset ι) (c : ι → ℂ) (P : ι → ℝ → ℂ) (a b B : ℝ)
    (hP : ∀ i ∈ S, ContinuousOn (P i) (Set.Icc a b))
    (henergy : ∀ i ∈ S, (∫ t in Set.Icc a b, ‖P i t‖^2) ≤ B) :
    (∫ t in Set.Icc a b, ‖∑ i ∈ S, c i * P i t‖^2) ≤
      (∑ i ∈ S, ‖c i‖)^2 * B := by
  have hi : ∀ i ∈ S, IntegrableOn (fun t => ‖c i‖ * ‖P i t‖^2) (Set.Icc a b) := by
    intro i hi
    exact ((hP i hi).norm.pow 2).integrableOn_Icc.const_mul _
  have hsum : IntegrableOn (fun t => ∑ i ∈ S, ‖c i‖ * ‖P i t‖^2) (Set.Icc a b) :=
    integrable_finsetSum S hi
  have hpoint (t : ℝ) : ‖∑ i ∈ S, c i * P i t‖^2 ≤
      (∑ i ∈ S, ‖c i‖) * ∑ i ∈ S, ‖c i‖ * ‖P i t‖^2 := by
    simpa only [mul_one, div_one] using
      complex_row_weighted_cauchy S c (fun i => P i t) (fun _ => 1) (by intros; norm_num)
  calc
    _ ≤ ∫ t in Set.Icc a b,
        (∑ i ∈ S, ‖c i‖) * ∑ i ∈ S, ‖c i‖ * ‖P i t‖^2 :=
      integral_mono (finite_weighted_family_energy_integrable S c P a b hP)
        (hsum.const_mul _) hpoint
    _ = (∑ i ∈ S, ‖c i‖) *
        ∑ i ∈ S, ‖c i‖ * ∫ t in Set.Icc a b, ‖P i t‖^2 := by
      rw [integral_const_mul, integral_finsetSum S hi]
      simp only [integral_const_mul]
    _ ≤ (∑ i ∈ S, ‖c i‖) * ∑ i ∈ S, ‖c i‖ * B := by
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg (by intros; positivity))
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (henergy i hi) (norm_nonneg _))
    _ = _ := by rw [← sum_mul]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dependent_weighted_family_energy_le {ι : Type*} {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (S : Finset ι)
    (c : (i : ι) → κ i → ℂ) (P : (i : ι) → κ i → ℝ → ℂ) (a b B : ℝ)
    (hP : ∀ i ∈ S, ∀ j, ContinuousOn (P i j) (Set.Icc a b))
    (henergy : ∀ i ∈ S, ∀ j, (∫ t in Set.Icc a b, ‖P i j t‖^2) ≤ B) :
    (∫ t in Set.Icc a b, ‖∑ i ∈ S, ∑ j, c i j * P i j t‖^2) ≤
      (∑ i ∈ S, ∑ j, ‖c i j‖)^2 * B := by
  classical
  have h := finite_weighted_family_energy_le (S.sigma fun _ => univ)
    (fun q => c q.1 q.2) (fun q => P q.1 q.2) a b B
    (fun q hq => hP q.1 (mem_sigma.mp hq).1 q.2)
    (fun q hq => henergy q.1 (mem_sigma.mp hq).1 q.2)
  simpa only [sum_sigma] using h
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_small_prime_scale_le_big (q : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      4096 * Real.exp (L^(1/5 : ℝ)) * L^q ≤ Real.exp (L^(3/10 : ℝ)-1) := by
  filter_upwards [eventually_mul_rpow_le_exp_rpow q (4096*Real.exp 1)
      (c := (1/5 : ℝ)) (by norm_num),
    eventually_mul_rpow_log_add_le_rpow
      (a := (1/5 : ℝ)) (b := (3/10 : ℝ)) (c := 1)
      (by norm_num) (by norm_num) (by norm_num) 2 0,
    eventually_ge_atTop (Real.exp 1)] with L hpoly hscale hL
  have hL0 : 0 < L := (Real.exp_pos 1).trans_le hL
  have hlog : 1 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL
  have hpower : 2*L^(1/5 : ℝ) ≤ L^(3/10 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 2*L^(1/5 : ℝ) by positivity)
    simp only [mul_one, add_zero, one_mul] at hh hscale
    exact hh.trans hscale
  apply le_of_mul_le_mul_left (a := Real.exp 1)
  · calc
      Real.exp 1 * (4096*Real.exp (L^(1/5 : ℝ))*L^q) =
          (4096*Real.exp 1*L^q)*Real.exp (L^(1/5 : ℝ)) := by ring
      _ ≤ Real.exp (L^(1/5 : ℝ))*Real.exp (L^(1/5 : ℝ)) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = Real.exp (2*L^(1/5 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (L^(3/10 : ℝ)) := Real.exp_le_exp.mpr hpower
      _ = Real.exp 1 * Real.exp (L^(3/10 : ℝ)-1) := by
        rw [← Real.exp_add]
        congr 1
        ring
  · exact Real.exp_pos 1
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_two_cell_expansion_norm {X Y : Type*} [Fintype X] [Fintype Y]
    (S T : Finset ℤ) (a b : ℤ → ℂ) (F : ℤ → X → ℤ → Y → ℂ)
    {A B E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E)
    (ha : (∑ d ∈ S, ∑ _x : X, ‖a d‖) ≤ A)
    (hb : (∑ e ∈ T, ∑ _y : Y, ‖b e‖) ≤ B)
    (hF : ∀ d ∈ S, ∀ x, ∀ e ∈ T, ∀ y, ‖F d x e y‖ ≤ E) :
    ‖∑ d ∈ S, ∑ x : X, ∑ e ∈ T, ∑ y : Y, a d * b e * F d x e y‖ ≤ A*B*E := by
  calc
    _ ≤ ∑ d ∈ S, ∑ x : X, ∑ e ∈ T, ∑ y : Y,
        ‖a d‖ * ‖b e‖ * E := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro d hd
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro x _
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro e he
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro y _
      simpa only [norm_mul] using
        mul_le_mul_of_nonneg_left (hF d hd x e he y)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ d ∈ S, ∑ _x : X, ‖a d‖) * (∑ e ∈ T, ∑ _y : Y, ‖b e‖) * E := by
      simp only [sum_mul]
      simp_rw [mul_sum, sum_mul]
    _ ≤ A*B*E := mul_le_mul_of_nonneg_right
      (mul_le_mul ha hb (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => norm_nonneg _))) hA) hE
end Bounty
end
section
open scoped BigOperators
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem multiplicative_large_sieve (Q : Finset ℕ) {R N : ℝ} (hR : 1 ≤ R)
    (hQ0 : ∀ q ∈ Q, 0 < q) (hQR : ∀ q ∈ Q, (q : ℝ) ≤ R)
    (freq : Finset ℤ) (a : ℤ → ℂ) (hN : 0 ≤ N)
    (hfreq : ∀ n ∈ freq, |(n : ℝ)| ≤ N) :
    (∑ q ∈ Q, (q : ℝ) / q.totient *
      ∑ χ ∈ primitiveCharacters q, ‖∑ n ∈ freq, a n * χ (n : ZMod q)‖ ^ 2) ≤
      (6 + 8 * Real.pi) * (N + R ^ 2) * ∑ n ∈ freq, ‖a n‖ ^ 2 := by
  calc
    _ ≤ ∑ q ∈ Q, ∑ k ∈ reducedResidues q,
        ‖finiteFourierSum freq a ((k : ℝ) / q)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      have h := @primitive_character_sum_sq_le_additive q ⟨(hQ0 q hq).ne'⟩
        ℤ freq a (fun n => (n : ZMod q))
      exact h.trans_eq (@sum_unit_stdAddChar_energy_eq_reducedResidues q
        ⟨(hQ0 q hq).ne'⟩ freq a)
    _ ≤ _ := additive_large_sieve_moduli Q hR hQ0 hQR freq a hN hfreq
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_conductor_mass_le_complementary (N R : ℕ) (F : ℕ → ℕ → ℝ)
    (hF : ∀ f h, 0 ≤ F f h) :
    (∑ d ∈ (Icc 1 N).filter Squarefree,
      ∑ f ∈ d.divisors.filter (fun f => 1 < f ∧ R < f),
        F f (d / f) / (d.totient : ℝ)) ≤
      ∑ h ∈ (Icc 1 N).filter Squarefree, (1 / (h.totient : ℝ)) *
        ∑ f ∈ Icc (max 2 (R + 1)) (N / h), F f h / (f.totient : ℝ) := by
  classical
  let A := ((Icc 1 N).filter Squarefree).sigma
    (fun d => d.divisors.filter (fun f => 1 < f ∧ R < f))
  let B := ((Icc 1 N).filter Squarefree).sigma
    (fun h => Icc (max 2 (R + 1)) (N / h))
  let τ : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun v => ⟨v.1 / v.2, v.2⟩
  let G : (Σ _ : ℕ, ℕ) → ℝ := fun v =>
    (1 / (v.1.totient : ℝ)) * (F v.2 v.1 / (v.2.totient : ℝ))
  have hmem (v : Σ _ : ℕ, ℕ) (hv : v ∈ A) :
      1 ≤ v.1 ∧ v.1 ≤ N ∧ Squarefree v.1 ∧ v.2 ∣ v.1 ∧ 1 < v.2 ∧ R < v.2 := by
    obtain ⟨hd, hf⟩ := mem_sigma.mp hv
    obtain ⟨hdrange, hdsq⟩ := mem_filter.mp hd
    obtain ⟨hdiv, hf1, hfR⟩ := mem_filter.mp hf
    exact ⟨(mem_Icc.mp hdrange).1, (mem_Icc.mp hdrange).2, hdsq,
      (Nat.mem_divisors.mp hdiv).1, hf1, hfR⟩
  have hinj : Set.InjOn τ A := by
    intro v hv w hw heq
    have hquot : v.1 / v.2 = w.1 / w.2 := congrArg Sigma.fst heq
    have hf : v.2 = w.2 := by
      simpa only [τ] using congrArg (fun z : Σ _ : ℕ, ℕ => z.2) heq
    have hd : v.1 = w.1 := by
      calc
        v.1 = v.2 * (v.1 / v.2) := (Nat.mul_div_cancel' (hmem v hv).2.2.2.1).symm
        _ = w.2 * (w.1 / w.2) := by rw [hquot, hf]
        _ = w.1 := Nat.mul_div_cancel' (hmem w hw).2.2.2.1
    rcases v with ⟨d, f⟩
    rcases w with ⟨e, g⟩
    dsimp at hd hf
    subst e
    subst g
    rfl
  have hsub : A.image τ ⊆ B := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    obtain ⟨hd0, hdN, hdsq, hfd, hf1, hfR⟩ := hmem v hv
    have hf0 : 0 < v.2 := by omega
    have hh0 : 0 < v.1 / v.2 := Nat.div_pos (Nat.le_of_dvd hd0 hfd) hf0
    apply mem_sigma.mpr
    constructor
    · apply mem_filter.mpr
      exact ⟨mem_Icc.mpr ⟨hh0, (Nat.div_le_self _ _).trans hdN⟩,
        hdsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hfd)⟩
    · apply mem_Icc.mpr
      constructor
      · change max 2 (R + 1) ≤ v.2
        omega
      · change v.2 ≤ N / (v.1 / v.2)
        apply (Nat.le_div_iff_mul_le hh0).mpr
        rwa [Nat.mul_div_cancel' hfd]
  calc
    _ = ∑ v ∈ A, F v.2 (v.1 / v.2) / (v.1.totient : ℝ) := by
      simp only [A, sum_sigma]
    _ = ∑ v ∈ A, G (τ v) := by
      apply sum_congr rfl
      intro v hv
      obtain ⟨_, _, hdsq, hfd, _, _⟩ := hmem v hv
      dsimp [G, τ]
      rw [squarefree_conductor_quotient_totient _ _ hdsq hfd, Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    _ = ∑ v ∈ A.image τ, G v := (sum_image hinj).symm
    _ ≤ ∑ v ∈ B, G v := sum_le_sum_of_subset_of_nonneg hsub
      (fun v _ _ => mul_nonneg (by positivity) (div_nonneg (hF _ _) (by positivity)))
    _ = _ := by
      simp only [B, sum_sigma]
      apply sum_congr rfl
      intro h _
      dsimp only [G]
      rw [mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def complementaryConductorNormTerm {Ω : Type*} (f h : ℕ)
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) : ℝ := by
  classical
  exact ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
    (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
    ‖∑ t ∈ T.filter (fun t => (value t).Coprime h),
      μ t * ψ (value t : ZMod f)‖
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complementary_conductor_norm_nonneg {Ω : Type*} (f h : ℕ)
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) :
    0 ≤ complementaryConductorNormTerm f h T μ value := by
  unfold complementaryConductorNormTerm
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_conductor_norm_eq_complementary {Ω : Type*} (d f : ℕ)
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) :
    primitiveConductorNormTerm d f T μ value =
      complementaryConductorNormTerm f (d / f) T μ value := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_primitive_conductor_mass_le_complementary {Ω : Type*} (N R : ℕ)
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) :
    (∑ d ∈ (Icc 1 N).filter Squarefree,
      largePrimitiveConductorNormSum d R T μ value / (d.totient : ℝ)) ≤
      ∑ h ∈ (Icc 1 N).filter Squarefree, (1 / (h.totient : ℝ)) *
        ∑ f ∈ Icc (max 2 (R + 1)) (N / h),
          complementaryConductorNormTerm f h T μ value / (f.totient : ℝ) := by
  have h := large_conductor_mass_le_complementary N R
    (fun f h => complementaryConductorNormTerm f h T μ value)
    (fun f h => complementary_conductor_norm_nonneg f h T μ value)
  simpa only [largePrimitiveConductorNormSum, sum_div,
    primitive_conductor_norm_eq_complementary] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_large_primitive_mass_le_complementary (c L q : ℝ)
    (r jStar N R : ℕ) :
    candidateLargePrimitiveTypeIMass c L q r jStar N R ≤
      ∑ h ∈ (Icc 1 N).filter Squarefree, (1 / (h.totient : ℝ)) *
        ∑ f ∈ Icc (max 2 (R + 1)) (N / h),
          complementaryConductorNormTerm f h (arithmeticProductWindow 1 (Real.exp L))
            (fun u => (candidateCoefficient c L q r jStar u : ℂ)) (fun u => u) /
              (f.totient : ℝ) := by
  apply le_trans _ (large_primitive_conductor_mass_le_complementary N R
    (arithmeticProductWindow 1 (Real.exp L))
    (fun u => (candidateCoefficient c L q r jStar u : ℂ)) (fun u => u))
  unfold candidateLargePrimitiveTypeIMass
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩
  · intro d _ _
    exact div_nonneg (large_primitive_conductor_norm_nonneg d R _ _ _) (Nat.cast_nonneg _)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem disjoint_list_mass_le {α : Type*} (L : List (Finset α))
    (M : Finset α) (w : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hpair : L.Pairwise Disjoint) (hsub : ∀ A ∈ L, A ⊆ M) :
    (L.map (fun A => ∑ x ∈ A, w x)).sum ≤ ∑ x ∈ M, w x := by
  classical
  induction L generalizing M with
  | nil => simpa using sum_nonneg (fun x _ => hw x)
  | cons A L ih =>
    obtain ⟨hAL, hLL⟩ := List.pairwise_cons.mp hpair
    have hAM : A ⊆ M := hsub A List.mem_cons_self
    have hLM : ∀ B ∈ L, B ⊆ M \ A := by
      intro B hB x hx
      apply mem_sdiff.mpr
      refine ⟨hsub B (List.mem_cons_of_mem A hB) hx, ?_⟩
      intro hxA
      exact disjoint_left.mp (hAL B hB) hxA hx
    calc
      (List.map (fun A => ∑ x ∈ A, w x) (A :: L)).sum =
          (∑ x ∈ A, w x) + (L.map (fun B => ∑ x ∈ B, w x)).sum := rfl
      _ ≤ (∑ x ∈ A, w x) + ∑ x ∈ M \ A, w x := add_le_add le_rfl (ih _ hLL hLM)
      _ = ∑ x ∈ M, w x := by rw [add_comm, sum_sdiff hAM]
section
variable
  {α β : Type*}
  (L : List (Finset α × Finset β))
  (M : Finset α)
  (N : Finset β)
  (a : α → ℝ)
  (b : β → ℝ)
  (ha : ∀ m, 0 ≤ a m)
  (hb : ∀ n, 0 ≤ b n)
  (hpair : L.Pairwise (fun r s => Disjoint r.1 s.1 ∧ Disjoint r.2 s.2))
  (hsub : ∀ r ∈ L, r.1 ⊆ M ∧ r.2 ⊆ N)
include α β L M N a b ha hb hpair hsub
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem disjoint_rectangle_layer_sqrt_le  :
    (L.map (fun r => Real.sqrt ((∑ m ∈ r.1, a m) * ∑ n ∈ r.2, b n))).sum ≤
      Real.sqrt ((∑ m ∈ M, a m) * ∑ n ∈ N, b n) := by
  classical
  have hrow : (L.map (fun r => ∑ m ∈ r.1, a m)).sum ≤ ∑ m ∈ M, a m := by
    simpa only [List.map_map, Function.comp_def] using
      disjoint_list_mass_le (L.map Prod.fst) M a ha
        (List.pairwise_map.mpr (hpair.imp (fun h => h.1)))
        (by intro A hA; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hA; exact (hsub r hr).1)
  have hcol : (L.map (fun r => ∑ n ∈ r.2, b n)).sum ≤ ∑ n ∈ N, b n := by
    simpa only [List.map_map, Function.comp_def] using
      disjoint_list_mass_le (L.map Prod.snd) N b hb
        (List.pairwise_map.mpr (hpair.imp (fun h => h.2)))
        (by intro A hA; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hA; exact (hsub r hr).2)
  have hcs := Real.sum_sqrt_mul_sqrt_le (univ : Finset (Fin L.length))
    (f := fun i => ∑ m ∈ L[i.val].1, a m)
    (g := fun i => ∑ n ∈ L[i.val].2, b n)
    (fun _ => sum_nonneg (fun m _ => ha m))
    (fun _ => sum_nonneg (fun n _ => hb n))
  have hcs' :
      (L.map (fun r => Real.sqrt (∑ m ∈ r.1, a m) *
        Real.sqrt (∑ n ∈ r.2, b n))).sum ≤
      Real.sqrt ((L.map (fun r => ∑ m ∈ r.1, a m)).sum) *
        Real.sqrt ((L.map (fun r => ∑ n ∈ r.2, b n)).sum) := by
    have hconv (f : Finset α × Finset β → ℝ) :
        (∑ i : Fin L.length, f L[i.val]) = (L.map f).sum := by
      rw [← List.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map L f)
    rw [← hconv, ← hconv, ← hconv]
    exact hcs
  calc
    _ = (L.map (fun r => Real.sqrt (∑ m ∈ r.1, a m) *
        Real.sqrt (∑ n ∈ r.2, b n))).sum := by
      congr 1
      apply List.map_congr_left
      intro r hr
      exact Real.sqrt_mul (sum_nonneg (fun m _ => ha m)) _
    _ ≤ Real.sqrt ((L.map (fun r => ∑ m ∈ r.1, a m)).sum) *
        Real.sqrt ((L.map (fun r => ∑ n ∈ r.2, b n)).sum) := hcs'
    _ ≤ Real.sqrt (∑ m ∈ M, a m) * Real.sqrt (∑ n ∈ N, b n) :=
      mul_le_mul (Real.sqrt_le_sqrt hrow) (Real.sqrt_le_sqrt hcol)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := (Real.sqrt_mul (sum_nonneg (fun m _ => ha m)) _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem disjoint_rectangle_layer_bound
    (f : Finset α × Finset β → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ r ∈ L, f r ≤ C * Real.sqrt ((∑ m ∈ r.1, a m) * ∑ n ∈ r.2, b n)) :
    (L.map f).sum ≤ C * Real.sqrt ((∑ m ∈ M, a m) * ∑ n ∈ N, b n) := by
  calc
    _ ≤ (L.map (fun r => C * Real.sqrt ((∑ m ∈ r.1, a m) * ∑ n ∈ r.2, b n))).sum :=
      List.sum_le_sum hf
    _ = C * (L.map (fun r => Real.sqrt ((∑ m ∈ r.1, a m) * ∑ n ∈ r.2, b n))).sum :=
      List.sum_map_mul_left _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (disjoint_rectangle_layer_sqrt_le L M N a b ha hb hpair hsub) hC
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subadditive_list_sum_le {E : Type*} [AddCommMonoid E]
    (p : E → ℝ) (hp0 : p 0 = 0) (hpadd : ∀ x y, p (x + y) ≤ p x + p y)
    (L : List E) : p L.sum ≤ (L.map p).sum := by
  induction L with
  | nil => simp [hp0]
  | cons x L ih =>
    simpa only [List.sum_cons, List.map_cons] using
      (hpadd x L.sum).trans (add_le_add le_rfl ih)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subadditive_finset_sum_le {α E : Type*} [AddCommMonoid E]
    (p : E → ℝ) (hp0 : p 0 = 0) (hpadd : ∀ x y, p (x + y) ≤ p x + p y)
    (S : Finset α) (f : α → E) : p (∑ x ∈ S, f x) ≤ ∑ x ∈ S, p (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp0]
  | @insert x S hx ih =>
    simp only [sum_insert hx]
    exact (hpadd _ _).trans (add_le_add le_rfl ih)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_prefix_subadditive_bound {α E : Type*} [AddCommMonoid E]
    (K : ℕ) (M : Finset α) (κ : α → ℕ) (hκ : ∀ m ∈ M, κ m ≤ 2 ^ K)
    (a : α → ℝ) (b : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m) (hb : ∀ n, 0 ≤ b n)
    (F : α → ℕ → E) (p : E → ℝ) (hp0 : p 0 = 0)
    (hpadd : ∀ x y, p (x + y) ≤ p x + p y)
    {C : ℝ} (hC : 0 ≤ C)
    (hrect : ∀ A ⊆ M, ∀ B ⊆ range (2 ^ K),
      p (∑ m ∈ A, ∑ n ∈ B, F m n) ≤
        C * Real.sqrt ((∑ m ∈ A, a m) * ∑ n ∈ B, b n)) :
    p (∑ m ∈ M, ∑ n ∈ range (κ m), F m n) ≤
      (K + 1 : ℝ) * C * Real.sqrt ((∑ m ∈ M, a m) * ∑ n ∈ range (2 ^ K), b n) := by
  classical
  rw [dyadicPrefixLayer_weighted_sum K M κ hκ F]
  calc
    _ ≤ ∑ d ∈ range (K + 1), p (prefixLayerSum F (dyadicPrefixLayer K d M κ)) :=
      subadditive_finset_sum_le p hp0 hpadd _ _
    _ ≤ ∑ d ∈ range (K + 1),
        C * Real.sqrt ((∑ m ∈ M, a m) * ∑ n ∈ range (2 ^ K), b n) := by
      apply sum_le_sum
      intro d hd
      have htri := subadditive_list_sum_le p hp0 hpadd
        ((dyadicPrefixLayer K d M κ).map (prefixRectangleSum F))
      simp only [List.map_map, Function.comp_def] at htri
      apply htri.trans
      apply disjoint_rectangle_layer_bound _ M (range (2 ^ K)) a b ha hb
        (dyadicPrefixLayer_pairwise K d M κ) (dyadicPrefixLayer_bounds K d M κ) _ hC
      intro r hr
      obtain ⟨hrM, hrN⟩ := dyadicPrefixLayer_bounds K d M κ r hr
      exact hrect r.1 hrM r.2 hrN
    _ = _ := by simp [sum_const, nsmul_eq_mul]; ring
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_coefficient_complex_test_of_free (c L q : ℝ) (r jStar : ℕ) (F : ℕ → ℂ)
    (hfree : ∀ n, candidateQWeight c L r jStar n ≠ 0 →
      n ≠ 0 ∧ Disjoint n.primeFactors
        ((candidatePIndices c L).biUnion (candidatePBand (c * L)))) :
    (∑ u ∈ arithmeticProductWindow 1 (Real.exp L),
        (candidateCoefficient c L q r jStar u : ℂ) * F u) =
      ∑ p ∈ candidateSmallPSet c L (16 * Real.exp L + 1),
        (candidatePWeight c L q p : ℂ) *
          ∑ n ∈ arithmeticProductWindow p (Real.exp L), (candidateQWeight c L r jStar n : ℂ) * F (p*n) := by
  symm
  apply supported_free_window_complex_test_eq
    ((candidatePIndices c L).biUnion (candidatePBand (c * L)))
    (candidateSmallPSet c L (16 * Real.exp L + 1))
    (candidatePWeight c L q) (candidateQWeight c L r jStar)
    (candidateCoefficient c L q r jStar) F (Real.exp L)
  · intro p hp
    exact ((mem_candidateSmallPSet_iff c L _ p).mp hp).2
  · exact hfree
  · intro p hp n hn
    exact candidate_coefficient_mul_of_free c L q r jStar
      ((mem_candidateSmallPSet_iff c L _ p).mp hp).2 (hfree n hn).1 (hfree n hn).2
  · intro u hu hWu
    let P := (candidatePIndices c L).biUnion (candidatePBand (c * L))
    let p := primePoolPart P u
    let n := primePoolFreePart P u
    have hurange : Real.exp L < (u : ℝ) ∧ (u : ℝ) ≤ 16 * Real.exp L := by
      simpa only [one_mul] using
        (mem_arithmeticProductWindow_iff one_ne_zero (Real.exp L)).mp hu
    have hu0 : u ≠ 0 := by
      have hpos : (0 : ℝ) < u := (Real.exp_pos L).trans hurange.1
      exact_mod_cast ne_of_gt hpos
    have hpu : p ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) (primePoolPart_dvd P u)
    have hpSupport : p ∈ Nat.factoredNumbers P := primePoolPart_mem_factoredNumbers P u
    have hpn : p * n = u := primePoolPart_mul_primePoolFreePart P u
    have hp : p ∈ candidateSmallPSet c L (16 * Real.exp L + 1) := by
      apply (mem_candidateSmallPSet_iff c L _ p).mpr
      refine ⟨?_, hpSupport⟩
      have hpuR : (p : ℝ) ≤ u := Nat.cast_le.mpr hpu
      linarith [hurange.2]
    have hn : n ∈ arithmeticProductWindow p (Real.exp L) := by
      apply (mem_arithmeticProductWindow_iff (primePoolPart_ne_zero P u) (Real.exp L)).mpr
      change Real.exp L < (p * n : ℕ) ∧ (p * n : ℕ) ≤ 16 * Real.exp L
      simpa only [hpn] using hurange
    exact ⟨p, hp, n, hn, left_ne_zero_of_mul hWu, hpn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_coefficient_complex_test {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ) (F : ℕ → ℂ),
      (∑ u ∈ arithmeticProductWindow 1 (Real.exp L),
        (candidateCoefficient c L q r jStar u : ℂ) * F u) =
        ∑ p ∈ candidateSmallPSet c L (16 * Real.exp L + 1),
          (candidatePWeight c L q p : ℂ) *
            ∑ n ∈ arithmeticProductWindow p (Real.exp L),
              (candidateQWeight c L r jStar n : ℂ) * F (p*n) := by
  filter_upwards [eventually_candidate_P_pool_below_rough_cutoff hc,
    eventually_ge_atTop (0 : ℝ)] with L hpool hL
  intro q r jStar F
  apply candidate_coefficient_complex_test_of_free
  intro n hn
  obtain ⟨x, hx⟩ := ordered_slot_weight_ne_zero_support _ _ hn
  refine ⟨?_, ?_⟩
  · rw [← hx]
    exact prod_ne_zero_iff.mpr
      (fun slot _ => candidate_Q_slot_nonzero c L r jStar slot (x slot).property)
  · rw [← hx]
    exact candidate_Q_tuple_primeFactors_disjoint (mul_nonneg hc.le hL) hpool x
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_complex_window_split_finset {I : Type*} [Fintype I] [DecidableEq I]
    (choices : I → Finset ℕ) (i : I) (normalization : ℝ) (S : Finset ℕ) (F : ℕ → ℂ) :
    (∑ n ∈ S, (orderedSlotWeight choices normalization n : ℂ) * F n) =
      ∑ p ∈ choices i, ∑ y : ∀ j : {j : I // j ≠ i}, choices j.val,
        if p * orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) y ∈ S then
          (1 / (normalization : ℂ)) *
            F (p * orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) y) else 0 := by
  rw [ordered_slot_complex_window_split choices i normalization S F]
  exact Finset.sum_coe_sort (choices i) (fun p =>
    ∑ y : ∀ j : {j : I // j ≠ i}, choices j.val,
      if p * orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) y ∈ S then
        (1 / (normalization : ℂ)) *
          F (p * orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) y) else 0)
end Bounty
end
section
namespace Bounty
open Finset
open scoped Classical
section
variable
  {I : Type*}
  [sharedInstance1 : DecidableEq I]
  {X : I → Type*}
  (μ : ∀ i, X i → ℝ)
include I sharedInstance1 X μ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_shared_density_update_left  (s : Finset I) (i : I) (hi : i ∉ s)
    (x y : ∀ i, X i) (v : X i) :
    finiteSharedDensity μ s (Function.update x i v) y = finiteSharedDensity μ s x y := by
  unfold finiteSharedDensity
  apply prod_congr rfl
  intro j hj
  have hji : j ≠ i := fun he => hi (he ▸ hj)
  rw [Function.update_of_ne hji]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_shared_density_update_right  (s : Finset I) (i : I) (hi : i ∉ s)
    (x y : ∀ i, X i) (v : X i) :
    finiteSharedDensity μ s x (Function.update y i v) = finiteSharedDensity μ s x y := by
  unfold finiteSharedDensity
  apply prod_congr rfl
  intro j hj
  have hji : j ≠ i := fun he => hi (he ▸ hj)
  rw [Function.update_of_ne hji]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_asymmetric_density_update_left  (shared A B : Finset I)
    (F : (∀ i : shared, X i.val) → (∀ i : A, X i.val) → (∀ i : B, X i.val) → ℂ)
    (i : I) (his : i ∉ shared) (hiB : i ∉ B) (x y : ∀ i, X i) (v : X i) :
    finiteAsymmetricDensity μ shared A B F (Function.update x i v) y =
      finiteAsymmetricDensity μ shared A B F x y := by
  simp only [finiteAsymmetricDensity, finite_shared_density_update_left μ shared i his,
    finite_coordinate_restrict_update shared i his, finite_coordinate_restrict_update B i hiB]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_asymmetric_density_update_right  (shared A B : Finset I)
    (F : (∀ i : shared, X i.val) → (∀ i : A, X i.val) → (∀ i : B, X i.val) → ℂ)
    (i : I) (his : i ∉ shared) (hiA : i ∉ A) (x y : ∀ i, X i) (v : X i) :
    finiteAsymmetricDensity μ shared A B F x (Function.update y i v) =
      finiteAsymmetricDensity μ shared A B F x y := by
  simp only [finiteAsymmetricDensity, finite_shared_density_update_right μ shared i his,
    finite_coordinate_restrict_update A i hiA]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_asymmetric_components_zero {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, X i → ℝ) (hmass : ∀ i, ∑ v, μ i v = 1)
    (shared U V S T A B : Finset I) (hS : S ⊆ U) (hT : T ⊆ V)
    (hA : A ⊆ U) (hB : B ⊆ V) (hAB : Disjoint A B)
    (hsA : Disjoint shared A) (hsB : Disjoint shared B)
    (hμ : ∀ i ∈ shared, ∀ v, μ i v ≠ 0)
    (F : (∀ i : shared, X i.val) → (∀ i : A, X i.val) → (∀ i : B, X i.val) → ℂ)
    (f g : (∀ i, X i) → ℂ) (hnot : ¬(A ⊆ U \ S ∧ B ⊆ V \ T)) :
    cleanKernelPairing (finiteProductWeight μ) (finiteAsymmetricKernel μ shared A B F)
      (finiteCoordinateComponent μ S U.toList f)
      (finiteCoordinateComponent μ T V.toList g) = 0 := by
  have heq : finiteAsymmetricKernel μ shared A B F =
      fun x y => (finiteProductWeight μ y : ℂ) * finiteAsymmetricDensity μ shared A B F x y := by
    funext x y
    exact finite_asymmetric_kernel_eq_density μ shared A B hμ F x y
  rw [heq]
  apply clean_kernel_components_zero_of_not_admissible μ hmass U V S T A B hS hT hA hB
    (finiteAsymmetricDensity μ shared A B F) f g
  · intro i hi x y v
    exact finite_asymmetric_density_update_left μ shared A B F i
      (fun hs => disjoint_left.mp hsA hs hi) (fun hb => disjoint_left.mp hAB hi hb) x y v
  · intro i hi x y v
    exact finite_asymmetric_density_update_right μ shared A B F i
      (fun hs => disjoint_left.mp hsB hs hi) (fun ha => disjoint_left.mp hAB ha hi) x y v
  · exact hnot
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteAsymmetricComparisonKernel {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (μ : ∀ i, X i → ℝ) (active : Finset I)
    (F : ∀ A B : Finset I, (∀ i : ↥(active \ (A ∪ B)), X i.val) →
      (∀ i : A, X i.val) → (∀ i : B, X i.val) → ℂ) (A B : Finset I) :
    (∀ i, X i) → (∀ i, X i) → ℂ :=
  finiteAsymmetricKernel μ (active \ (A ∪ B)) A B (F A B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_asymmetric_comparison_components_zero {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, X i → ℝ) (hmass : ∀ i, ∑ v, μ i v = 1) (hμ : ∀ i v, μ i v ≠ 0)
    (active U V S T A B : Finset I) (hUV : Disjoint U V)
    (hS : S ⊆ U) (hT : T ⊆ V) (hA : A ⊆ U) (hB : B ⊆ V)
    (F : ∀ A B : Finset I, (∀ i : ↥(active \ (A ∪ B)), X i.val) →
      (∀ i : A, X i.val) → (∀ i : B, X i.val) → ℂ)
    (f g : (∀ i, X i) → ℂ) (hnot : ¬(A ⊆ U \ S ∧ B ⊆ V \ T)) :
    cleanKernelPairing (finiteProductWeight μ) (finiteAsymmetricComparisonKernel μ active F A B)
      (finiteCoordinateComponent μ S U.toList f)
      (finiteCoordinateComponent μ T V.toList g) = 0 := by
  apply finite_asymmetric_components_zero μ hmass (active \ (A ∪ B)) U V S T A B hS hT hA hB
  · exact hUV.mono hA hB
  · apply disjoint_left.mpr
    intro i hs hi
    exact (mem_sdiff.mp hs).2 (mem_union_left B hi)
  · apply disjoint_left.mpr
    intro i hs hi
    exact (mem_sdiff.mp hs).2 (mem_union_right A hi)
  · intro i _ v
    exact hμ i v
  · exact hnot
end Bounty
end
section
open scoped Classical
namespace Bounty
section Physical
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (R : PhysicalMarkLists P J ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullContinuation
    (F : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ) :=
  fixedActiveRawExtension (fun g (p : ↥(P g)) => p.val) B
    (fun g i => R g (physicalFullSlotIndex (C g) i)) F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_continuation_decode
    (F : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ)
    (H : (g : Fin N) → Finset ↥(P g)) (x : PhysicalFullBoundedState P J ell B) :
    physicalFullContinuation C R F
      (fullMixedLedgerDecode (fun g (p : ↥(P g)) => p.val) B (H, x)) =
      F (H, physicalFullMemoryState C R (fun g => (x g).2)) :=
  fixed_active_raw_extension_decode _ _ _ F (H, x)
end Physical
section Edge
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ) (L R : PhysicalMarkLists P J ell)
  (H : (g : Fin N) → Finset ↥(P g))
  (q : (g : Fin N) → BoundedOrderedTuple
    (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
  (ω : ∀ _c : SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C g)), PhysicalAuxLabels P C → ℝ)
  (μ : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (e : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_continuation_of_nonzero
    (hw : fullActiveEdgeEventWeight (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V
      (physicalFullMemoryState C L q) e ≠ 0)
    (hp : physicalFullEdgePhase C k L R H q e ≠ 0)
    (F : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ) :
    let n := fun g (p : ↥(P g)) => p.val
    let S := fun g => physicalFullSharedIndices (ell := ell) (C g)
    let A := fun _ : SharedActiveLabels (fun g => ↥(P g)) S => PhysicalAuxLabels P C
    let x := physicalFullMemoryState C L q
    physicalFullContinuation C R F
      (fullEdgeLedgerRawTarget n S B A (physicalFullEdgeDelta C k) (physicalFullEdgeD C) H x e) =
      F (fullEdgeLedgerUpdate n S B A (physicalFullEdgeDelta C k) (physicalFullEdgeD C) H x e,
        fullActiveEdgeEventTarget n S B A (physicalFullEdgeDelta C k) (physicalFullEdgeD C) x e) := by
  dsimp only
  rw [show fullEdgeLedgerRawTarget (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) H (physicalFullMemoryState C L q) e =
      fullMixedLedgerDecode (fun g (p : ↥(P g)) => p.val) B
        (fullEdgeLedgerUpdate (fun g (p : ↥(P g)) => p.val)
          (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
          (physicalFullEdgeDelta C k) (physicalFullEdgeD C) H (physicalFullMemoryState C L q) e,
        fullActiveEdgeEventTarget (fun g (p : ↥(P g)) => p.val)
          (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
          (physicalFullEdgeDelta C k) (physicalFullEdgeD C) (physicalFullMemoryState C L q) e) from rfl]
  rw [physical_full_continuation_decode]
  rw [← physical_full_edge_target_of_nonzero C k L R H q ω μ ρ V e hw hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_edge_continuation_weighted
    (F : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ) :
    let n := fun g (p : ↥(P g)) => p.val
    let S := fun g => physicalFullSharedIndices (ell := ell) (C g)
    let A := fun _ : SharedActiveLabels (fun g => ↥(P g)) S => PhysicalAuxLabels P C
    let x := physicalFullMemoryState C L q
    let w := fullActiveEdgeEventWeight n S B A (physicalFullEdgeDelta C k)
      (physicalFullEdgeD C) ω μ ρ V x e
    (w : ℂ) * physicalFullEdgePhase C k L R H q e * physicalFullContinuation C R F
      (fullEdgeLedgerRawTarget n S B A (physicalFullEdgeDelta C k) (physicalFullEdgeD C) H x e) =
    (w : ℂ) * physicalFullEdgePhase C k L R H q e *
      F (fullEdgeLedgerUpdate n S B A (physicalFullEdgeDelta C k) (physicalFullEdgeD C) H x e,
        fullActiveEdgeEventTarget n S B A (physicalFullEdgeDelta C k) (physicalFullEdgeD C) x e) := by
  dsimp only
  by_cases hw : fullActiveEdgeEventWeight (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (C g)) B (fun _ => PhysicalAuxLabels P C)
      (physicalFullEdgeDelta C k) (physicalFullEdgeD C) ω μ ρ V
      (physicalFullMemoryState C L q) e = 0
  · simp only [hw, Complex.ofReal_zero, zero_mul]
  · by_cases hp : physicalFullEdgePhase C k L R H q e = 0
    · simp only [hp, mul_zero, zero_mul]
    · rw [physical_full_edge_continuation_of_nonzero C k L R H q ω μ ρ V e hw hp F]
end Edge
end Bounty
end
section
open Finset
namespace Bounty
section Full
variable {I K : Type*} {N : ℕ} {P : Fin N → Type*}
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) (Δ D : ∀ k c, A k c → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_continuation_target (j : I)
    (F : FullMixedLedgerState n (M := M) B → ℂ)
    (s : FullMixedLedgerState n (M := M) B)
    (e : FullPermutationMixedEvent n S B A Δ D (some (.inl j)) s.2) :
    fixedActiveRawExtension n B (fun g => (s.2 g).1) F
      (fullMixedLedgerDecode n B (fullMixedLedgerTarget n S B A Δ D (some (.inl j)) s e)) =
      F (fullMixedLedgerTarget n S B A Δ D (some (.inl j)) s e) := by
  apply fixed_active_raw_extension_self
  intro g
  exact fullPermutationMixedEventTarget_ghost_active n S B A Δ D j s.2 e g
variable [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k c, Fintype (A k c)]
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (ω : ∀ k c, A k c → ℝ) (β : (g : Fin N) → P g → ℝ)
  (q : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_raw_ghost_continuation (a : (g : Fin N) → P g → Bool)
    (hV : ∀ g, V g ≠ 0) (j : I) (F : FullMixedLedgerState n (M := M) B → ℂ)
    (s : FullMixedLedgerState n (M := M) B) :
    globalBirthJointCutRawRow
      (fun g => GlobalBirthRawStep.visit (a := a g) (fun _ => 0) (β g)
        (1 - q j) (V g) ρ (hV g) B) B B
      (fixedActiveRawExtension n B (fun g => (s.2 g).1) F) (fullMixedLedgerDecode n B s) =
    fullMixedLedgerRow n S B A Δ D edgePhase ω (fun g p => β g p / V g) q ρ V
      (some (.inl j)) F s := by
  refine (full_mixed_ledger_raw_visit_row n S B A Δ D edgePhase ω q ρ V β a hV j
    (fixedActiveRawExtension n B (fun g => (s.2 g).1) F) s).trans ?_
  unfold fullMixedLedgerRow finiteLocalPhasedRow
  apply sum_congr rfl
  intro e _
  dsimp only [Function.comp_apply]
  rw [full_mixed_ghost_continuation_target]
end Full
end Bounty
end
section
open scoped BigOperators Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_all_frequency_dyadic_pairing (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ CM CE : ℝ, 0 < CM ∧ 0 < CE ∧
    ∀ L q κ t n x w z d B : ℝ,
    512 ≤ L → 0 ≤ q → 0 ≤ t → 0 ≤ d →
    2 * κ + t + 2 * B + 3 ≤ q →
    n + 2 * B + 2 ≤ x → 4 * q + max z q + B + 2 ≤ w → q + B + 2 ≤ d →
    ∀ Q : ℕ, Q = ⌊L ^ q⌋₊ → 0 < Q →
    ∀ {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J],
    ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I)
      (R : J → Finset ℕ) (W : J → ℝ) (j : J),
    (∀ k, 0 < V k) → (∀ k, 0 < W k) →
    (∀ k p, p ∈ P k → p.Prime ∧ Q < p) →
    (∀ k p, p ∈ R k → p.Prime ∧ Q < p) →
    (∀ k, ∑ p ∈ P k, 1 / (p : ℝ) = V k) →
    (∀ k, ∑ p ∈ R k, 1 / (p : ℝ) = W k) →
    ∀ a b a' b' : ℝ, P i = primeBand a b → R j = primeBand a' b' →
    2 ≤ a → 0 ≤ b → 2 ≤ a' → 0 ≤ b' →
    ∀ h ξ : ℝ, 0 < h → h ≤ Real.log 2 → 0 < ξ → h ≤ L ^ (-w) → ξ ≤ L ^ (-x) →
    (Q * Q - 1 : ℕ) * (((CE / V i) * a ^ (-(1 : ℝ) / 32) *
      (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ 1 →
    (Q * Q - 1 : ℕ) * (((CE / W j) * a' ^ (-(1 : ℝ) / 32) *
      (1 + Real.log (Q * Q : ℕ) / Real.log a')) / ξ) ≤ 1 →
    primeKernelError CM Q (V i) a ξ ≤ L ^ (-d) →
    primeKernelError CM Q (W j) a' ξ ≤ L ^ (-d) →
    (((finiteOccupiedCells (fun v : (∀ k, P k) =>
        upperLogCell h (Real.log (∏ k, (v k).val : ℕ)))).card +
      (finiteOccupiedCells (fun v : (∀ k, R k) =>
        upperLogCell h (Real.log (∏ k, (v k).val : ℕ)))).card : ℕ) : ℝ) ≤ L ^ n →
    ∀ U T : ℕ, L ^ q ≤ (U : ℝ) → L ^ q ≤ (T : ℝ) →
    Real.log ((U : ℝ) * T) ≤ L ^ t →
    ∀ (f : (∀ k, P k) → ℂ) (g : (∀ k, R k) → ℂ),
    (∀ v, f v ≠ 0 → U ≤ (∏ k, (v k).val : ℕ) ∧ (∏ k, (v k).val : ℕ) < 2 * U) →
    (∀ v, g v ≠ 0 → T ≤ (∏ k, (v k).val : ℕ) ∧ (∏ k, (v k).val : ℕ) < 2 * T) →
    ∀ C D : ℝ, 0 ≤ C → 0 ≤ D → C ≤ L ^ κ → D ≤ L ^ κ →
    (∀ m : ℕ, (∑ v ∈ Finset.univ.filter (fun v : (∀ k, P k) => (∏ k, (v k).val : ℕ) = m),
      finiteProductWeight (physicalLabelLaw V) v) ≤ C / (m : ℝ)) →
    (∀ m : ℕ, (∑ v ∈ Finset.univ.filter (fun v : (∀ k, R k) => (∏ k, (v k).val : ℕ) = m),
      finiteProductWeight (physicalLabelLaw W) v) ≤ D / (m : ℝ)) →
    ∀ α ζ : ℝ, |ζ| ≤ L ^ z →
    let μ := finiteProductWeight (physicalLabelLaw (P := P) V)
    let ν := finiteProductWeight (physicalLabelLaw (P := R) W)
    let KA := primeProductIdealKernel P V Q h (primeProductRetainedCells P V h ξ)
    let KB := primeProductIdealKernel R W Q h (primeProductRetainedCells R W h ξ)
    let phase := fun (v : ∀ k, P k) (s : ∀ k, R k) => Complex.exp (Complex.I *
      (ζ * Real.log (((∏ k, (v k).val : ℕ) : ℝ) * (∏ k, (s k).val : ℕ)) +
        2 * Real.pi * (α * (((∏ k, (v k).val : ℕ) : ℝ) * (∏ k, (s k).val : ℕ))) : ℝ))
    ‖∑ v, ∑ s, ((μ v * ν s : ℝ) : ℂ) *
      ((phase v s - finiteTwoKernelAverage μ ν KA KB v s phase) * f v * g s)‖ ≤
      L ^ (-B) * Real.sqrt ((∑ v, μ v * ‖f v‖ ^ 2) * ∑ s, ν s * ‖g s‖ ^ 2) := by
  obtain ⟨CM, hCM, hmajor⟩ := prime_major_arc_dyadic_pairing.{u} hZ
  obtain ⟨CE, hCE, hminor⟩ := prime_minor_arc_dyadic_pairing.{u} hZ
  refine ⟨CM, CE, hCM, hCE, ?_⟩
  intro L q κ t n x w z d B hL hq ht hd hparam hxp hwp hdp Q hQfloor hQ
    I J _ _ _ _ P V i R W j hV hW hP hR hVP hWR a b a' b' hPi hRj ha hb ha' hb'
    h ξ hh hh2 hξ hhb hξb hsmallP hsmallR hεP hεR hcells U T hUb hTb hlog
    f g hf hg C D hC hD hCb hDb hμatom hνatom α ζ hζ
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hU0 : (0 : ℝ) < U := (Real.rpow_pos_of_pos hL0 q).trans_le hUb
  have hT0 : (0 : ℝ) < T := (Real.rpow_pos_of_pos hL0 q).trans_le hTb
  have hU : 0 < U := by exact_mod_cast hU0
  have hT : 0 < T := by exact_mod_cast hT0
  obtain ⟨u, r, β, hr, hcop, hα, hβ, hscale, hratio, hcase⟩ :=
    polynomial_dirichlet_dichotomy α L q U T hL1 hq hUb hTb
  rw [hα]
  rcases hcase with hmajorr | hminorr
  · have hrQ : r ≤ Q := by simpa only [hQfloor] using hmajorr
    have hpair := hmajor Q hQ P V i R W j hV hW hP hR hVP hWR
      a b a' b' hPi hRj ha hb ha' hb' h ξ hh hh2 hξ U T hU0.le hT0.le f g
      (fun v hv => ⟨by exact_mod_cast (hf v hv).1, by exact_mod_cast (hf v hv).2.le⟩)
      (fun v hv => ⟨by exact_mod_cast (hg v hv).1, by exact_mod_cast (hg v hv).2.le⟩)
      r hr hrQ u ζ β
    apply hpair.trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hQb : (Q : ℝ) ≤ L ^ q := by
      rw [hQfloor]
      exact Nat.floor_le (Real.rpow_pos_of_pos hL0 q).le
    have hnum := major_arc_coefficient_small hL (Nat.cast_nonneg Q) (by positivity)
      hξ.le hh.le (abs_nonneg ζ) (mul_nonneg (abs_nonneg β) (mul_pos hU0 hT0).le)
      (prime_kernel_error_nonneg hCM.le (hV i).le ha hξ.le hQ)
      (prime_kernel_error_nonneg hCM.le (hW j).le ha' hξ.le hQ) hq hd
      hQb hcells hξb hhb hζ hscale hεP hεR hxp hwp hdp
    convert hnum using 1 <;> first | rfl | (push_cast; ring)
  · have hpair := hminor Q hQ P V i R W j hV hW hP hR hVP hWR
      a b a' b' hPi hRj ha hb ha' hb' h ξ hh hh2 hξ hsmallP hsmallR
      U T hU hT f g hf hg C D hC hD hμatom hνatom r hr u hcop β hβ ζ
    apply hpair.trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact minor_arc_uniform_factor_le hL hC hD ht hq hparam hCb hDb
      hUb hTb hminorr.le hratio hlog
end Bounty
end
section
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {P Z : Type*} {t b B : ℕ} (h : b ≤ B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def boundedGhostEventCapEmbed (s : BoundedOrderedState P Z t b)
    (e : BoundedGhostEvent t b s) :
    BoundedGhostEvent t B (boundedStateCapEmbed h s) :=
  ⟨⟨e.1.val, lt_of_lt_of_le e.1.isLt (Nat.add_le_add_right h 1)⟩, e.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedGhostEventCapEmbed_injective (s : BoundedOrderedState P Z t b) :
    Function.Injective (boundedGhostEventCapEmbed h s) := by
  intro e f hef
  rcases e with ⟨⟨k, hk⟩, e⟩
  rcases f with ⟨⟨l, hl⟩, f⟩
  have hkl : k = l := congrArg (fun x => x.1.val) hef
  subst l
  have hef' : e = f := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp hef).2
  subst f
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedGhostEventCapEmbed_target (s : BoundedOrderedState P Z t b)
    (e : BoundedGhostEvent t b s) (he : e.2.1.card + e.1.val ≤ b) :
    boundedGhostEventTarget t B (boundedStateCapEmbed h s) (boundedGhostEventCapEmbed h s e) =
      boundedStateCapEmbed h (boundedGhostEventTarget t b s e) := by
  have heB := he.trans h
  unfold boundedGhostEventTarget
  rw [dif_pos (show (retainedBirthTuple (boundedStateCapEmbed h s).2.2
      (boundedGhostEventCapEmbed h s e).2.1 (boundedGhostEventCapEmbed h s e).2.2).1 ≤ B from heB)]
  rw [dif_pos (show (retainedBirthTuple s.2.2 e.2.1 e.2.2).1 ≤ b from he)]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedGhostEventWeight_valid (A D C ν : Z → ℝ)
    (s : BoundedOrderedState P Z t b) (e : BoundedGhostEvent t b s)
    (he : boundedGhostEventWeight A D C ν t b s e ≠ 0) :
    e.2.1.card + e.1.val ≤ b := by
  by_contra hbad
  exact he (by simp [boundedGhostEventWeight, hbad])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedGhostEventCapEmbed_target_of_ne_zero (A D C ν : Z → ℝ)
    (s : BoundedOrderedState P Z t b) (e : BoundedGhostEvent t b s)
    (he : boundedGhostEventWeight A D C ν t b s e ≠ 0) :
    boundedGhostEventTarget t B (boundedStateCapEmbed h s) (boundedGhostEventCapEmbed h s e) =
      boundedStateCapEmbed h (boundedGhostEventTarget t b s e) := by
  exact boundedGhostEventCapEmbed_target h s e (boundedGhostEventWeight_valid A D C ν s e he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedGhostEventCapEmbed_weight (A D C ν : Z → ℝ)
    (s : BoundedOrderedState P Z t b) (e : BoundedGhostEvent t b s) :
    boundedGhostEventWeight A D C ν t b s e =
      if (boundedGhostEventTarget t B (boundedStateCapEmbed h s)
          (boundedGhostEventCapEmbed h s e)).2.1.val ≤ b then
        boundedGhostEventWeight A D C ν t B (boundedStateCapEmbed h s)
          (boundedGhostEventCapEmbed h s e)
      else 0 := by
  by_cases he : e.2.1.card + e.1.val ≤ b
  · have heB := he.trans h
    simp [boundedGhostEventWeight, boundedGhostEventTarget, retainedBirthTuple,
      boundedGhostEventCapEmbed, boundedStateCapEmbed, boundedMemoryCapEmbed, he, heB]
    rfl
  · by_cases heB : e.2.1.card + e.1.val ≤ B
    · simp [boundedGhostEventWeight, boundedGhostEventTarget, retainedBirthTuple,
        boundedGhostEventCapEmbed, boundedStateCapEmbed, boundedMemoryCapEmbed, he, heB]
    · simp only [boundedGhostEventWeight, boundedGhostEventCapEmbed,
        boundedStateCapEmbed, boundedMemoryCapEmbed, he, heB, ite_false, ite_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedGhostEventCapEmbed_surjective_of_ne_zero (A D C ν : Z → ℝ)
    (s : BoundedOrderedState P Z t b)
    (e : BoundedGhostEvent t B (boundedStateCapEmbed h s))
    (hw : boundedGhostEventWeight A D C ν t B (boundedStateCapEmbed h s) e ≠ 0)
    (ht : (boundedGhostEventTarget t B (boundedStateCapEmbed h s) e).2.1.val ≤ b) :
    ∃ d : BoundedGhostEvent t b s, boundedGhostEventCapEmbed h s d = e := by
  have hv := boundedGhostEventWeight_valid A D C ν (boundedStateCapEmbed h s) e hw
  have ht' : e.2.1.card + e.1.val ≤ b := by
    unfold boundedGhostEventTarget at ht
    rw [dif_pos (show (retainedBirthTuple (boundedStateCapEmbed h s).2.2 e.2.1 e.2.2).1 ≤ B from hv)] at ht
    exact ht
  have hb : e.1.val < b + 1 := by omega
  exact ⟨⟨⟨e.1.val, hb⟩, e.2⟩, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedGhostEventCapEmbed_support (A D C ν : Z → ℝ)
    (s : BoundedOrderedState P Z t b) (e : BoundedGhostEvent t b s) :
    boundedGhostEventWeight A D C ν t b s e ≠ 0 ↔
      boundedGhostEventWeight A D C ν t B (boundedStateCapEmbed h s)
        (boundedGhostEventCapEmbed h s e) ≠ 0 ∧
      (boundedGhostEventTarget t B (boundedStateCapEmbed h s)
        (boundedGhostEventCapEmbed h s e)).2.1.val ≤ b := by
  rw [boundedGhostEventCapEmbed_weight h A D C ν s e]
  split_ifs <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedGhostEventCapEmbed_weight_of_ne_zero (A D C ν : Z → ℝ)
    (s : BoundedOrderedState P Z t b) (e : BoundedGhostEvent t b s)
    (he : boundedGhostEventWeight A D C ν t b s e ≠ 0) :
    boundedGhostEventWeight A D C ν t B (boundedStateCapEmbed h s)
      (boundedGhostEventCapEmbed h s e) = boundedGhostEventWeight A D C ν t b s e := by
  have ht := ((boundedGhostEventCapEmbed_support h A D C ν s e).mp he).2
  exact ((boundedGhostEventCapEmbed_weight h A D C ν s e).trans (if_pos ht)).symm
end
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unrestrictedBoundedEventCapEquiv {P : Type*} (n : P → ℕ) (Δ D : ℤ) (t : ℕ)
    {b B : ℕ} (h : b ≤ B) (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t b) :
    UnrestrictedBoundedEvent n Δ D t b s ≃
      UnrestrictedBoundedEvent n Δ D t B (boundedStateCapEmbed h s) := Equiv.refl _
section
variable
  {P : Type*}
  (n : P → ℕ)
  (Δ D : ℤ)
  (t : ℕ)
  {b B : ℕ}
  (h : b ≤ B)
  (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t b)
  (e : UnrestrictedBoundedEvent n Δ D t b s)
include P n Δ D t b B h s e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedBoundedEventCapEquiv_apply  :
    unrestrictedBoundedEventCapEquiv n Δ D t h s e = e := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedBoundedEventTarget_cap_of_output_le
    (hout : (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
      (unrestrictedResidueTransport n Δ) e.1 e.2.1 e.2.2.1).1 ≤ b) :
    boundedStateCapEmbed h (unrestrictedBoundedEventTarget n Δ D t b s e) =
      unrestrictedBoundedEventTarget n Δ D t B (boundedStateCapEmbed h s)
        (unrestrictedBoundedEventCapEquiv n Δ D t h s e) := by
  rw [unrestrictedBoundedEventCapEquiv_apply]
  dsimp only [unrestrictedBoundedEventTarget, boundedStateCapEmbed, boundedMemoryCapEmbed]
  rw [dif_pos hout, dif_pos (hout.trans h)]
end
section
variable
  {P : Type*}
  (n : P → ℕ)
  (Δ D : ℤ)
  (μ : P → ℝ)
  (ρ V : ℝ)
  (t : ℕ)
  {b B : ℕ}
  (h : b ≤ B)
  (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t b)
  (e : UnrestrictedBoundedEvent n Δ D t b s)
include P n Δ D μ ρ V t b B h s e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedBoundedEventTarget_cap_of_weight_ne_zero
    (hw : unrestrictedBoundedEventWeight n Δ D μ ρ V t b s e ≠ 0) :
    boundedStateCapEmbed h (unrestrictedBoundedEventTarget n Δ D t b s e) =
      unrestrictedBoundedEventTarget n Δ D t B (boundedStateCapEmbed h s)
        (unrestrictedBoundedEventCapEquiv n Δ D t h s e) := by
  apply unrestrictedBoundedEventTarget_cap_of_output_le n Δ D t h s e
  by_contra hout
  exact hw (by simp only [unrestrictedBoundedEventWeight, hout, and_false, if_false])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedBoundedEventWeight_cap  :
    unrestrictedBoundedEventWeight n Δ D μ ρ V t b s e =
      if (unrestrictedBoundedEventTarget n Δ D t B (boundedStateCapEmbed h s)
          (unrestrictedBoundedEventCapEquiv n Δ D t h s e)).2.1.val ≤ b
      then unrestrictedBoundedEventWeight n Δ D μ ρ V t B (boundedStateCapEmbed h s)
        (unrestrictedBoundedEventCapEquiv n Δ D t h s e)
      else 0 := by
  simp only [unrestrictedBoundedEventCapEquiv_apply]
  dsimp only [unrestrictedBoundedEventWeight, unrestrictedBoundedEventTarget,
    boundedStateCapEmbed, boundedMemoryCapEmbed]
  by_cases hb : (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
      (unrestrictedResidueTransport n Δ) e.1 e.2.1 e.2.2.1).1 ≤ b
  · have hB := hb.trans h
    simp only [hb, hB, and_true, dif_pos, if_pos]
  · by_cases hB : (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
        (unrestrictedResidueTransport n Δ) e.1 e.2.1 e.2.2.1).1 ≤ B
    · simp only [hb, hB, and_false, and_true, dif_pos, if_false]
    · simp only [hb, hB, and_false, if_false, ite_self]
end
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FiniteNonzeroEvent {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (w : ∀ k x, E k x → ℝ) (k : K) (x : X) :=
  {a : E k x // w k x a ≠ 0}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteNonzeroTarget {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (t : ∀ k x, E k x → X)
    (w : ∀ k x, E k x → ℝ) (k : K) (x : X) (a : FiniteNonzeroEvent E w k x) : X :=
  t k x a.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteNonzeroPathForget {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (t : ∀ k x, E k x → X) (w : ∀ k x, E k x → ℝ) :
    ∀ ks x, FiniteEventPath (FiniteNonzeroEvent E w) (finiteNonzeroTarget E t w) ks x →
      FiniteEventPath E t ks x
  | [], _, _ => PUnit.unit
  | _ :: ks, _, ⟨a, p⟩ => ⟨a.val, finiteNonzeroPathForget E t w ks _ p⟩
end Bounty
end
end
