import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionAnalytic
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionBox
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.TypeITypeIIVaughan

/-!
# Sieve and Vaughan Splitting Lemmas for the One-Step Reduction

Pure Mathlib module proving `sum_F_ap_eq`, `sieveTypeI_sum_eq_F_ap`, `double_dyadic_Ioc_bound`,
and `vaughan_typeII_trunc_tail_le`.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

private lemma card_Icc_log_le_core {a b N : ℕ} (hN : 16 ≤ N) (hb : b ≤ Nat.log 2 N) :
    ((Icc a b).card : ℝ) ≤ 3 * Real.log (N : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
    have h := Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans h4); rwa [Real.log_exp] at h
  have hpow : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlog_nat : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ Nat.log 2 N : ℕ) : ℝ)) hpow
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    have h2 : (Nat.log 2 N : ℝ) * (1 / 2 : ℝ) ≤ (Nat.log 2 N : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    linarith only [h, h2]
  have hc : ((Icc a b).card : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : b + 1 - a ≤ Nat.log 2 N + 1)
  linarith

theorem sum_F_ap_eq {W b H N P : ℕ} [NeZero P] (hW : 1 ≤ W) (hb1 : 1 ≤ b) (hb : b < W)
    (hN : N = W * H + b) (ψ : ZMod P → ℂ) (φ : ZMod P → ℝ) (t : ZMod P) (g : ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, g n * F_ap W b H P ψ φ t n =
      ∑ h ∈ Icc 1 H, g (W * h + b) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)) := by
  have hfilt : ∑ n ∈ Icc 1 N, g n * F_ap W b H P ψ φ t n =
      ∑ n ∈ (Icc 1 N).filter (fun n => n % W = b ∧ 1 ≤ n / W ∧ n / W ≤ H),
        g n * (ψ ((n / W : ℕ) : ZMod P) * eR (φ (((n / W : ℕ) : ZMod P) - t))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => by unfold F_ap; split_ifs <;> simp
  rw [hfilt]
  refine Finset.sum_nbij (fun n => n / W)
    (fun n hn => mem_Icc.mpr ⟨(mem_filter.mp hn).2.2.1, (mem_filter.mp hn).2.2.2⟩)
    (fun n₁ hn₁ n₂ hn₂ hEq => by
      dsimp only at hEq
      have e1 := Nat.div_add_mod n₁ W; have e2 := Nat.div_add_mod n₂ W
      rw [(mem_filter.mp hn₁).2.1] at e1; rw [(mem_filter.mp hn₂).2.1] at e2; rw [hEq] at e1
      exact e1.symm.trans e2)
    (fun h hh => by
      have hhI := mem_Icc.mp hh
      have hmod : (W * h + b) % W = b := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      have hdiv : (W * h + b) / W = h := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]
      exact ⟨W * h + b, mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, by rw [hN]; nlinarith⟩, hmod,
        by rw [hdiv]; exact hhI.1, by rw [hdiv]; exact hhI.2⟩, hdiv⟩)
    (fun n hn => by
      have hdm := Nat.div_add_mod n W; rw [(mem_filter.mp hn).2.1] at hdm
      rw [hdm]; ring)

theorem sieveTypeI_sum_eq_F_ap {W b H N P D : ℕ} [NeZero P] (hW : 1 ≤ W) (hb1 : 1 ≤ b)
    (hb : b < W) (hN : N = W * H + b) (S_p : Finset ℕ) (hSp : ∀ p ∈ S_p, p.Prime)
    (wt : ℕ → ℝ) (hwt_supp : ∀ d, wt d ≠ 0 → d ∣ (∏ p ∈ S_p, p) ∧ d ≤ D)
    (ψ : ZMod P → ℂ) (φ : ZMod P → ℝ) (t : ZMod P) :
    let P_I := ∏ p ∈ S_p, p
    let M_Sp : ℝ := (P_I : ℝ) / (Nat.totient P_I : ℝ)
    ∑ h ∈ Icc 1 H, (sieveTypeI S_p wt (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)) =
      (M_Sp : ℂ) * ∑ d ∈ Icc 1 D, (if d ∣ P_I then (wt d : ℂ) else 0) *
        ∑ k ∈ Icc 1 (N / d), F_ap W b H P ψ φ t (d * k) := by
  intro P_I M_Sp
  rw [← sum_F_ap_eq hW hb1 hb hN ψ φ t (fun n => (sieveTypeI S_p wt n : ℂ))]
  have hexp : ∀ n ∈ Icc 1 N, (sieveTypeI S_p wt n : ℂ) * F_ap W b H P ψ φ t n =
      (M_Sp : ℂ) * ∑ d ∈ Icc 1 D, if d ∣ n then (if d ∣ P_I then (wt d : ℂ) else 0) * F_ap W b H P ψ φ t n else 0 := by
    intro n _
    unfold sieveTypeI
    rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc, Finset.sum_mul]
    refine congrArg ((M_Sp : ℂ) * ·) ?_
    rw [← Finset.sum_filter]
    have hPpos : 0 < P_I := prod_primes_pos hSp
    have hsub1 : P_I.divisors.filter (fun d => d ∣ n ∧ wt d ≠ 0) =
        (Icc 1 D).filter (fun d => d ∣ n ∧ d ∣ P_I ∧ wt d ≠ 0) := by
      ext d; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
      constructor
      · rintro ⟨⟨hdP, _⟩, hdn, hne⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdP hPpos, (hwt_supp d hne).2⟩, hdn, hdP, hne⟩
      · rintro ⟨_, hdn, hdP, hne⟩
        exact ⟨⟨hdP, hPpos.ne'⟩, hdn, hne⟩
    have hL : ∑ d ∈ P_I.divisors.filter (fun d => d ∣ n), (wt d : ℂ) * F_ap W b H P ψ φ t n =
        ∑ d ∈ P_I.divisors.filter (fun d => d ∣ n ∧ wt d ≠ 0), (wt d : ℂ) * F_ap W b H P ψ φ t n := by
      symm; refine Finset.sum_subset (fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩)
        fun d hd hnot => ?_
      have h0 : wt d = 0 := by
        by_contra hne; exact hnot (mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2, hne⟩)
      simp [h0]
    rw [hL, hsub1]
    symm
    calc ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ n), (if d ∣ P_I then (wt d : ℂ) else 0) * F_ap W b H P ψ φ t n
        = ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ n ∧ d ∣ P_I ∧ wt d ≠ 0),
            (if d ∣ P_I then (wt d : ℂ) else 0) * F_ap W b H P ψ φ t n := by
          symm; refine Finset.sum_subset (fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩)
            fun d hd hnot => ?_
          by_cases hdP : d ∣ P_I
          · have h0 : wt d = 0 := by
              by_contra hne; exact hnot (mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2, hdP, hne⟩)
            simp [hdP, h0]
          · simp [hdP]
      _ = ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ n ∧ d ∣ P_I ∧ wt d ≠ 0), (wt d : ℂ) * F_ap W b H P ψ φ t n :=
          Finset.sum_congr rfl fun d hd => by rw [ite_eq_left (mem_filter.mp hd).2.2.1]
  rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum, Finset.sum_comm]
  refine congrArg ((M_Sp : ℂ) * ·) (Finset.sum_congr rfl fun d hd => ?_)
  have hd1 := (mem_Icc.mp hd).1
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  refine congrArg ((if d ∣ P_I then (wt d : ℂ) else 0) * ·) ?_
  refine Finset.sum_nbij (fun n => n / d)
    (fun n hn => by
      rcases mem_filter.mp hn with ⟨hnI, hdn⟩
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hnI).1 hdn) hd1, Nat.div_le_div_right (mem_Icc.mp hnI).2⟩)
    (fun n₁ hn₁ n₂ hn₂ hEq => by
      dsimp only at hEq
      rw [← Nat.mul_div_cancel' (mem_filter.mp hn₁).2, ← Nat.mul_div_cancel' (mem_filter.mp hn₂).2, hEq])
    (fun k hk => ⟨d * k, mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).1; nlinarith,
      by have := (Nat.le_div_iff_mul_le hd1).mp (mem_Icc.mp hk).2; linarith [mul_comm d k]⟩,
      dvd_mul_right d k⟩, Nat.mul_div_cancel_left k hd1⟩)
    (fun n hn => by rw [Nat.mul_div_cancel' (mem_filter.mp hn).2])

theorem double_dyadic_Ioc_bound {A B N : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) (hAN : A * A ≤ N)
    (α : ℕ → ℂ) (F : ℕ → ℂ) :
    ‖∑ d ∈ Ioc A B, α d * ∑ k ∈ Ioc A (N / d), F (d * k)‖ ≤
      ∑ j ∈ Icc (Nat.log 2 A) (Nat.log 2 B), ∑ ℓ ∈ Icc (Nat.log 2 A) (Nat.log 2 (N / A)),
        ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
          (if u ∈ dyadicSlice A B j then α u else 0) *
          (if v ∈ dyadicSlice A (N / A) ℓ then (1 : ℂ) else 0) * F (u * v)‖ := by
  have hA_le_NA : A ≤ N / A := (Nat.le_div_iff_mul_le (by omega)).mpr hAN
  have heq : ∑ d ∈ Ioc A B, α d * ∑ k ∈ Ioc A (N / d), F (d * k) =
      ∑ j ∈ Icc (Nat.log 2 A) (Nat.log 2 B), ∑ ℓ ∈ Icc (Nat.log 2 A) (Nat.log 2 (N / A)),
        ∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
          (if u ∈ dyadicSlice A B j then α u else 0) *
          (if v ∈ dyadicSlice A (N / A) ℓ then (1 : ℂ) else 0) * F (u * v) := by
    rw [dyadic_split_Ioc hA hAB]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : ∀ u ∈ dyadicSlice A B j,
        α u * ∑ k ∈ Ioc A (N / u), F (u * k) =
        ∑ ℓ ∈ Icc (Nat.log 2 A) (Nat.log 2 (N / A)),
          ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
            α u * (if v ∈ dyadicSlice A (N / A) ℓ then (1 : ℂ) else 0) * F (u * v) := by
      intro u hu
      have huA : A < u := (mem_filter.mp hu).2.1
      have hfilt : ∑ k ∈ Ioc A (N / u), F (u * k) =
          ∑ k ∈ Ioc A (N / A), if u * k ≤ N then F (u * k) else 0 := by
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [mem_Ioc, mem_filter]
        constructor
        · rintro ⟨hkA, hku⟩
          have h1 : u * k ≤ N := by have := (Nat.le_div_iff_mul_le (by omega : 0 < u)).mp hku; linarith [mul_comm u k]
          exact ⟨⟨hkA, (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)⟩, h1⟩
        · rintro ⟨⟨hkA, _⟩, huk⟩
          exact ⟨hkA, (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr (by rwa [mul_comm])⟩
      rw [hfilt, dyadic_split_Ioc hA hA_le_NA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_subset (dyadicSlice_subset_Icc A (N / A) ℓ)]
      · refine Finset.sum_congr rfl fun v hv => by simp only [hv, ↓reduceIte]; split_ifs <;> ring
      · intro v _ hnot; simp only [hnot, ↓reduceIte, mul_zero, zero_mul, ite_self]
    calc _ = ∑ u ∈ dyadicSlice A B j, ∑ ℓ ∈ Icc (Nat.log 2 A) (Nat.log 2 (N / A)),
              ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                α u * (if v ∈ dyadicSlice A (N / A) ℓ then (1 : ℂ) else 0) * F (u * v) :=
            Finset.sum_congr rfl hinner
      _ = ∑ ℓ ∈ Icc (Nat.log 2 A) (Nat.log 2 (N / A)), ∑ u ∈ dyadicSlice A B j,
              ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
                α u * (if v ∈ dyadicSlice A (N / A) ℓ then (1 : ℂ) else 0) * F (u * v) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun ℓ _ => by
            rw [← Finset.sum_subset (dyadicSlice_subset_Icc A B j)]
            · exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun _ _ => by simp only [hu, ↓reduceIte]
            · intro u _ hnot; exact Finset.sum_eq_zero fun _ _ => by simp [hnot]
  rw [heq]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)

set_option maxHeartbeats 600000 in
theorem vaughan_typeII_trunc_tail_le {U V N : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hN : 16 ≤ N)
    (F : ℕ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    let α_u : ℕ → ℕ → ℂ := fun j u =>
      if u ∈ dyadicSlice U (N / V) j then (ArithmeticFunction.vonMangoldt u : ℂ) else 0
    let β_v : ℕ → ℕ → ℂ := fun ℓ v =>
      if v ∈ dyadicSlice V (N / U) ℓ then (vaughanTypeIICoeff V v : ℂ) else 0
    let β_tr : ℕ → ℕ → ℂ := fun ℓ v =>
      if (v.divisors.card : ℝ) ≤ T then β_v ℓ v else 0
    (∑ j ∈ Icc (Nat.log 2 U) (Nat.log 2 (N / V)), ∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)),
      ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
        α_u j u * β_v ℓ v * F (u * v)‖) -
    (∑ j ∈ Icc (Nat.log 2 U) (Nat.log 2 (N / V)), ∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)),
      ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
        α_u j u * β_tr ℓ v * F (u * v)‖) ≤
      (9 * (Real.log (N : ℝ)) ^ 2) * (32 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 / T) := by
  intro α_u β_v β_tr
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
    have h := Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans h4); rwa [Real.log_exp] at h
  rw [← Finset.sum_sub_distrib]
  have hbox : ∀ j ∈ Icc (Nat.log 2 U) (Nat.log 2 (N / V)), ∀ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)),
      ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
          α_u j u * β_v ℓ v * F (u * v)‖ -
      ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
          α_u j u * β_tr ℓ v * F (u * v)‖ ≤
        32 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 / T := by
    intro j _ ℓ _
    set M_j := 2 ^ j; set K_ℓ := 2 ^ ℓ
    have hMpos : 1 ≤ M_j := Nat.one_le_pow j 2 (by norm_num)
    have hKpos : 1 ≤ K_ℓ := Nat.one_le_pow ℓ 2 (by norm_num)
    have hdiff := norm_sub_norm_le
      (∑ u ∈ Icc M_j (2 * M_j), ∑ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N), α_u j u * β_v ℓ v * F (u * v))
      (∑ u ∈ Icc M_j (2 * M_j), ∑ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N), α_u j u * β_tr ℓ v * F (u * v))
    refine hdiff.trans ?_
    by_cases hMK : M_j * K_ℓ ≤ N
    · have hsub_eq :
          (∑ u ∈ Icc M_j (2 * M_j), ∑ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N), α_u j u * β_v ℓ v * F (u * v)) -
          (∑ u ∈ Icc M_j (2 * M_j), ∑ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N), α_u j u * β_tr ℓ v * F (u * v)) =
          ∑ u ∈ Icc M_j (2 * M_j), ∑ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N),
            α_u j u * (if T < (v.divisors.card : ℝ) then β_v ℓ v else 0) * F (u * v) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
        dsimp [β_tr]; by_cases hle : (v.divisors.card : ℝ) ≤ T
        · rw [ite_eq_left hle, ite_eq_right (not_lt.mpr hle)]; ring
        · rw [ite_eq_right hle, ite_eq_left (lt_of_not_ge hle)]; ring
      rw [hsub_eq]
      have hterm : ∀ u ∈ Icc M_j (2 * M_j), ∀ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N),
          ‖α_u j u * (if T < (v.divisors.card : ℝ) then β_v ℓ v else 0) * F (u * v)‖ ≤
            Real.log (N : ℝ) * ((v.divisors.card : ℝ) ^ 2 / T) := by
        intro u hu v hv
        have huvN := (mem_filter.mp hv).2
        have hu1 : 1 ≤ u := le_trans hMpos (mem_Icc.mp hu).1
        have hv1 : 1 ≤ v := le_trans hKpos (mem_Icc.mp (mem_filter.mp hv).1).1
        have huN : u ≤ N := (Nat.le_mul_of_pos_right u hv1).trans huvN
        have hα_b : ‖α_u j u‖ ≤ Real.log (N : ℝ) := by
          dsimp [α_u]; split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr hu1) (by exact_mod_cast huN))
          · rw [norm_zero]; linarith
        have hβ_b : ‖if T < (v.divisors.card : ℝ) then β_v ℓ v else 0‖ ≤ (v.divisors.card : ℝ) ^ 2 / T := by
          split_ifs with hgt
          · have h1 : ‖β_v ℓ v‖ ≤ (v.divisors.card : ℝ) := by
              dsimp [β_v]; split_ifs
              · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_vaughanTypeIICoeff_le_card_divisors V v
              · rw [norm_zero]; positivity
            have h2 : (v.divisors.card : ℝ) ≤ (v.divisors.card : ℝ) ^ 2 / T := by
              rw [le_div_iff₀ hT, sq]; exact mul_le_mul_of_nonneg_left hgt.le (Nat.cast_nonneg _)
            exact h1.trans h2
          · rw [norm_zero]; positivity
        rw [norm_mul, norm_mul]
        calc ‖α_u j u‖ * ‖if T < (v.divisors.card : ℝ) then β_v ℓ v else 0‖ * ‖F (u * v)‖
            ≤ (Real.log (N : ℝ) * ((v.divisors.card : ℝ) ^ 2 / T)) * 1 :=
              mul_le_mul (mul_le_mul hα_b hβ_b (norm_nonneg _) (by linarith)) (hF _) (norm_nonneg _) (by positivity)
          _ = Real.log (N : ℝ) * ((v.divisors.card : ℝ) ^ 2 / T) := mul_one _
      have h2K_le : 2 * K_ℓ ≤ 2 * N := by have : K_ℓ ≤ N := (Nat.le_mul_of_pos_left K_ℓ hMpos).trans hMK; omega
      have hlog2K : Real.log ((2 * K_ℓ : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
        have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * K_ℓ))
          (by exact_mod_cast h2K_le : ((2 * K_ℓ : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ))
        have h2 : Real.log ((2 * N : ℕ) : ℝ) = Real.log 2 + Real.log (N : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by exact_mod_cast (by omega : N ≠ 0))]
        have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        linarith
      have hlog2K_nn : 0 ≤ Real.log ((2 * K_ℓ : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * K_ℓ))
      have hsum_v : ∑ v ∈ Icc 1 (2 * K_ℓ), (v.divisors.card : ℝ) ^ 2 ≤
          2 * (K_ℓ : ℝ) * (2 * (1 + Real.log (N : ℝ))) ^ 3 := by
        have h2Kcast : ((2 * K_ℓ : ℕ) : ℝ) = 2 * (K_ℓ : ℝ) := by push_cast; ring
        calc _ ≤ ((2 * K_ℓ : ℕ) : ℝ) * (1 + Real.log ((2 * K_ℓ : ℕ) : ℝ)) ^ 3 := sum_card_divisors_sq_le (by omega)
          _ = (2 * (K_ℓ : ℝ)) * (1 + Real.log ((2 * K_ℓ : ℕ) : ℝ)) ^ 3 := by rw [h2Kcast]
          _ ≤ (2 * (K_ℓ : ℝ)) * (2 * (1 + Real.log (N : ℝ))) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity)
      have hcardM : ((Icc M_j (2 * M_j)).card : ℝ) ≤ 2 * (M_j : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * M_j + 1 - M_j ≤ 2 * M_j)
      have hMK_R : (M_j : ℝ) * (K_ℓ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMK
      calc ‖∑ u ∈ Icc M_j (2 * M_j), ∑ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N), _‖
          ≤ ∑ u ∈ Icc M_j (2 * M_j), ∑ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N),
              Real.log (N : ℝ) * ((v.divisors.card : ℝ) ^ 2 / T) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun v hv => hterm u hu v hv))
        _ ≤ ∑ _u ∈ Icc M_j (2 * M_j), (Real.log (N : ℝ) / T * ∑ v ∈ Icc 1 (2 * K_ℓ), (v.divisors.card : ℝ) ^ 2) :=
            Finset.sum_le_sum fun u _ => by
              have hsub : (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N) ⊆ Icc 1 (2 * K_ℓ) := fun v hv =>
                mem_Icc.mpr ⟨le_trans hKpos (mem_Icc.mp (mem_filter.mp hv).1).1, (mem_Icc.mp (mem_filter.mp hv).1).2⟩
              calc _ = Real.log (N : ℝ) / T * ∑ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N), (v.divisors.card : ℝ) ^ 2 := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) (by positivity)
        _ = ((Icc M_j (2 * M_j)).card : ℝ) * (Real.log (N : ℝ) / T * ∑ v ∈ Icc 1 (2 * K_ℓ), (v.divisors.card : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (M_j : ℝ)) * ((1 + Real.log (N : ℝ)) / T * (2 * (K_ℓ : ℝ) * (2 * (1 + Real.log (N : ℝ))) ^ 3)) := by
            have hsum_nn : 0 ≤ ∑ v ∈ Icc 1 (2 * K_ℓ), (v.divisors.card : ℝ) ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            have h1 : Real.log (N : ℝ) / T * ∑ v ∈ Icc 1 (2 * K_ℓ), (v.divisors.card : ℝ) ^ 2 ≤
                (1 + Real.log (N : ℝ)) / T * (2 * (K_ℓ : ℝ) * (2 * (1 + Real.log (N : ℝ))) ^ 3) :=
              mul_le_mul (div_le_div_of_nonneg_right (by linarith only [hlogN1]) hT.le) hsum_v hsum_nn
                (div_nonneg (by linarith only [hlogN1]) hT.le)
            exact mul_le_mul hcardM h1 (mul_nonneg (div_nonneg (by linarith only [hlogN1]) hT.le) hsum_nn)
              (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        _ = 32 * ((M_j : ℝ) * (K_ℓ : ℝ)) * (1 + Real.log (N : ℝ)) ^ 4 / T := by ring
        _ ≤ 32 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 / T :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMK_R (by norm_num)) (pow_nonneg (by linarith only [hlogN1]) 4)) hT.le
    · have hz1 : ∑ u ∈ Icc M_j (2 * M_j), ∑ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N),
          α_u j u * β_v ℓ v * F (u * v) = 0 :=
        Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
          exfalso; have := Nat.mul_le_mul (mem_Icc.mp hu).1 (mem_Icc.mp (mem_filter.mp hv).1).1
          have := (mem_filter.mp hv).2; omega
      have hz2 : ∑ u ∈ Icc M_j (2 * M_j), ∑ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N),
          α_u j u * β_tr ℓ v * F (u * v) = 0 :=
        Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
          exfalso; have := Nat.mul_le_mul (mem_Icc.mp hu).1 (mem_Icc.mp (mem_filter.mp hv).1).1
          have := (mem_filter.mp hv).2; omega
      rw [hz1, hz2, sub_self, norm_zero]; positivity
  have hc1 := card_Icc_log_le_core (a := Nat.log 2 U) hN (Nat.log_mono_right (Nat.div_le_self N V))
  have hc2 := card_Icc_log_le_core (a := Nat.log 2 V) hN (Nat.log_mono_right (Nat.div_le_self N U))
  calc ∑ j ∈ Icc (Nat.log 2 U) (Nat.log 2 (N / V)),
        ((∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)),
          ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
            α_u j u * β_v ℓ v * F (u * v)‖) -
         (∑ ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)),
          ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
            α_u j u * β_tr ℓ v * F (u * v)‖))
      ≤ ∑ j ∈ Icc (Nat.log 2 U) (Nat.log 2 (N / V)),
          ∑ _ℓ ∈ Icc (Nat.log 2 V) (Nat.log 2 (N / U)),
            (32 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 / T) :=
        Finset.sum_le_sum fun j hj => by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun ℓ hℓ => hbox j hj ℓ hℓ
    _ = ((Icc (Nat.log 2 U) (Nat.log 2 (N / V))).card : ℝ) *
          ((Icc (Nat.log 2 V) (Nat.log 2 (N / U))).card : ℝ) *
          (32 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 / T) := by simp [mul_assoc]
    _ ≤ (3 * Real.log (N : ℝ)) * (3 * Real.log (N : ℝ)) *
          (32 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 / T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = (9 * (Real.log (N : ℝ)) ^ 2) * (32 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 / T) := by ring

end

end MrtTt2018
