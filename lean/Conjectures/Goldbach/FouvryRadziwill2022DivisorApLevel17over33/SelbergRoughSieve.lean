import Mathlib
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.LandreauShiu
import Conjectures.Goldbach.FouvryRadziwill2022DivisorApLevel17over33.Defs
import Conjectures.Goldbach.FouvryRadziwill2022DivisorApLevel17over33.SelbergRoughSieveHelpers
import Conjectures.Goldbach.FouvryRadziwill2022DivisorApLevel17over33.SelbergRoughSieveSmooth

open Finset BigOperators

namespace FouvryRadziwillDiv

/-! ### Part D: Bad Cases 1A, 1B, 2 and Main Theorem `trivialS_tauK_bound` -/

private lemma sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, ∀ x ∈ t i, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
      Finset.sum_nonneg fun x hx =>
        hf a (Finset.mem_insert_self a s) x (Finset.mem_inter.mp hx).1
    have hih := ih (fun i hi x hx => hf i (Finset.mem_insert_of_mem hi) x hx)
    linarith

private lemma sum_union_le_nonneg {α : Type*} [DecidableEq α]
    (s₁ s₂ : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s₁, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have hun := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_inter.mp hx).1
  linarith

private lemma mem_Ioc_div_of_mul_mem_Ioc {x : ℝ} {c m : ℕ} (hx : 0 ≤ x) (hc : 1 ≤ c)
    (hmem : c * m ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊) :
    m ∈ Finset.Ioc ⌊x / (c : ℝ)⌋₊ ⌊2 * (x / (c : ℝ))⌋₊ := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hmem
  have hgt : x < (c : ℝ) * (m : ℝ) := by
    have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ ((c * m : ℕ) : ℝ) := by exact_mod_cast hlo
    push_cast at h1
    linarith [Nat.lt_floor_add_one x]
  have hle : (c : ℝ) * (m : ℝ) ≤ 2 * x := by
    have h1 : ((c * m : ℕ) : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast hhi
    push_cast at h1
    exact h1.trans (Nat.floor_le (by linarith))
  refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
  · have hdiv_lt : x / (c : ℝ) < (m : ℝ) := (div_lt_iff₀ hc_pos).mpr (by linarith)
    have hfl_lt : (⌊x / (c : ℝ)⌋₊ : ℝ) < (m : ℝ) :=
      lt_of_le_of_lt (Nat.floor_le (by positivity)) hdiv_lt
    exact_mod_cast hfl_lt
  · have hdiv_le : (m : ℝ) ≤ 2 * (x / (c : ℝ)) := by
      rw [show 2 * (x / (c : ℝ)) = (2 * x) / (c : ℝ) by ring]
      exact (le_div_iff₀ hc_pos).mpr (by linarith)
    exact (Nat.le_floor_iff (by positivity)).mpr hdiv_le

open Classical in
private lemma badCase1A_single_q (k : ℕ) (δ : ℝ)
    (hk : 1 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ < 1 / (20 * (k : ℝ))) :
    ∃ (C_1A X_1A : ℝ), 0 < C_1A ∧ 4200000 ≤ X_1A ∧
    ∀ (x : ℝ) (q : ℕ) (a : ℤ),
      X_1A ≤ x → 1 ≤ q → (q : ℝ) ≤ 2 * x ^ ((17 : ℝ) / 33) →
      Nat.Coprime q a.natAbs →
      ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
            (smoothPart ⌊jLo δ x⌋₊ n : ℝ) ≤ x ^ ((1 : ℝ) / 5)),
        tauK k n ≤
        C_1A * (x / (Nat.totient q : ℝ)) * (Real.log x) ^ (-(1 : ℝ) + δ * (k : ℝ)) := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδ20 : δ < 1 / 20 := by
    have h1 : 1 / (20 * (k : ℝ)) ≤ 1 / 20 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  obtain ⟨C_sel, hC_sel_pos, hsel⟩ := selberg_rough_ap_upper
  obtain ⟨_, C_m3, N₀, _, hCm3_pos, hN₀3, _, hmert3⟩ := mertens_bounds
  let T_lo : ℝ := max 4 (max (Real.log 2 / δ) ((max 4 (Real.log (N₀ + 1))) ^ (1 / δ)))
  let X_1A : ℝ := max 4200000 (Real.exp T_lo)
  let C_rough : ℝ := (k : ℝ) ^ ⌊2 / δ⌋₊
  have hC_rough_pos : 0 < C_rough := by positivity
  let C_1A : ℝ := C_rough * (C_sel / δ) * C_m3 ^ k
  refine ⟨C_1A, X_1A, by positivity, le_max_left _ _, ?_⟩
  intro x q a hx hq1 hq_le hcop_qa
  have hx_big : 4200000 ≤ x := (le_max_left _ _).trans hx
  have hx_exp : Real.exp T_lo ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hT_le : T_lo ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos T_lo) hx_exp
    rwa [Real.log_exp] at h
  have hlog4 : 4 ≤ Real.log x := (le_max_left _ _).trans hT_le
  have hlog_pos : 0 < Real.log x := by linarith
  have hz_ge2 : 2 ≤ jHi δ x := by
    unfold jHi
    rw [Real.rpow_def_of_pos hx_pos]
    have h1 : Real.log 2 / δ ≤ Real.log x :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hT_le
    have h2 : Real.log 2 ≤ Real.log x * δ := by
      have := (div_le_iff₀ hδ0).mp h1
      linarith
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log x * δ) := Real.exp_le_exp.mpr h2
  have hjLo_ge_N₀1 : N₀ + 1 ≤ jLo δ x := by
    have h1 : (max 4 (Real.log (N₀ + 1))) ^ (1 / δ) ≤ Real.log x :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hT_le
    have h2 := Real.rpow_le_rpow (by positivity) h1 hδ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ0.ne', Real.rpow_one] at h2
    have h3 : Real.log (N₀ + 1) ≤ (Real.log x) ^ δ := (le_max_right _ _).trans h2
    unfold jLo
    calc
      N₀ + 1 = Real.exp (Real.log (N₀ + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp ((Real.log x) ^ δ) := Real.exp_le_exp.mpr h3
  let B : ℕ := ⌊jLo δ x⌋₊
  have hB_ge_N₀ : N₀ ≤ (B : ℝ) := by
    have h1 : jLo δ x - 1 < (B : ℝ) := by linarith [Nat.lt_floor_add_one (jLo δ x)]
    linarith
  have hjLo_pos : 0 < jLo δ x := Real.exp_pos _
  let P_lo : Finset ℕ := (Finset.Icc 2 B).filter Nat.Prime
  let U : ℕ := ⌊x ^ ((1 : ℝ) / 5)⌋₊
  let Sm : Finset ℕ := (Finset.Icc 1 U).filter (fun m => m.primeFactors ⊆ P_lo)
  let F : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
    (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
      (smoothPart B n : ℝ) ≤ x ^ ((1 : ℝ) / 5))
  have hmaps : ∀ n ∈ F, smoothPart B n ∈ Sm := by
    intro n hn
    have hsm_le : (smoothPart B n : ℝ) ≤ x ^ ((1 : ℝ) / 5) := (Finset.mem_filter.mp hn).2.2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨smoothPart_pos B n, ?_⟩,
      smoothPart_primeFactors_subset B n⟩
    exact (Nat.le_floor_iff (by positivity)).mpr hsm_le
  have hfiber : ∀ n₁ ∈ Sm,
      ∑ n ∈ F.filter (fun n => smoothPart B n = n₁), tauK k n ≤
        C_rough * (C_sel / δ) * (x / ((Nat.totient q : ℝ) * Real.log x)) * (tauK k n₁ / (n₁ : ℝ)) := by
    intro n₁ hn₁
    have hn₁I := Finset.mem_Icc.mp (Finset.mem_filter.mp hn₁).1
    have hn₁_pos : 1 ≤ n₁ := hn₁I.1
    have hn₁_posR : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁_pos
    have hn₁_le : (n₁ : ℝ) ≤ x ^ ((1 : ℝ) / 5) :=
      (Nat.le_floor_iff (by positivity)).mp hn₁I.2
    let Y : ℝ := x / (n₁ : ℝ)
    let z : ℝ := jHi δ x
    let R_n₁ : Finset ℕ := (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
      (fun n₂ : ℕ => ((q : ℤ) ∣ (((n₁ * n₂ : ℕ) : ℤ) - a)) ∧
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ (p ∣ n₂))
    have hterm : ∀ n ∈ F.filter (fun n => smoothPart B n = n₁),
        tauK k n ≤ tauK k n₁ * C_rough := by
      intro n hn
      have hnF := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
      have hsm_eq : smoothPart B n = n₁ := (Finset.mem_filter.mp hn).2
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ioc.mp hnF.1).1
        omega
      have hn_le : (n : ℝ) ≤ 2 * x :=
        (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hnF.1).2
      have hmul : n₁ * roughPart B n = n := by
        rw [← hsm_eq]
        exact smoothPart_mul_roughPart B n hn1
      have hcop : Nat.Coprime n₁ (roughPart B n) := by
        rw [← hsm_eq]
        exact coprime_smoothPart_roughPart B n
      have hrg1 : 1 ≤ roughPart B n := roughPart_pos B n
      have hrg_le : (roughPart B n : ℝ) ≤ 2 * x := by
        have h1 : roughPart B n ≤ n := Nat.le_of_dvd hn1 ⟨n₁, by rw [mul_comm]; exact hmul.symm⟩
        have h2 : (roughPart B n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      have hrg_rough : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x ^ δ → ¬ (p ∣ roughPart B n) :=
        roughPart_no_prime_le_of_not_hasPrimeInRange hn1 hjLo_pos.le hnF.2.2.1
      have htau_rg : tauK k (roughPart B n) ≤ C_rough :=
        tauK_rough_le k hk hδ0 (by linarith) hrg1 hrg_le hrg_rough
      calc
        tauK k n = tauK k (n₁ * roughPart B n) := by rw [hmul]
        _ = tauK k n₁ * tauK k (roughPart B n) := tauK_mul_of_coprime k n₁ _ hn₁_pos hrg1 hcop
        _ ≤ tauK k n₁ * C_rough := mul_le_mul_of_nonneg_left htau_rg (tauK_nonneg k n₁)
    have hcard_map : (F.filter (fun n => smoothPart B n = n₁)).card ≤ R_n₁.card := by
      have himg : (F.filter (fun n => smoothPart B n = n₁)).image (roughPart B) ⊆ R_n₁ := by
        intro n₂ hn₂
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hn₂
        have hnF := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
        have hsm_eq : smoothPart B n = n₁ := (Finset.mem_filter.mp hn).2
        have hn1 : 1 ≤ n := by
          have := (Finset.mem_Ioc.mp hnF.1).1
          omega
        have hmul : n₁ * roughPart B n = n := by
          rw [← hsm_eq]
          exact smoothPart_mul_roughPart B n hn1
        refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
        · exact mem_Ioc_div_of_mul_mem_Ioc hx_pos.le hn₁_pos (hmul.symm ▸ hnF.1)
        · rw [hmul]; exact hnF.2.1
        · exact roughPart_no_prime_le_of_not_hasPrimeInRange hn1 hjLo_pos.le hnF.2.2.1
      have hinj : Set.InjOn (roughPart B)
          ((F.filter (fun n => smoothPart B n = n₁) : Finset ℕ) : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        have hm₁' := Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)
        have hm₂' := Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)
        have h1_pos : 1 ≤ m₁ := by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₁'.1).1).1; omega
        have h2_pos : 1 ≤ m₂ := by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₂'.1).1).1; omega
        have hmul1 := smoothPart_mul_roughPart B m₁ h1_pos
        have hmul2 := smoothPart_mul_roughPart B m₂ h2_pos
        rw [hm₁'.2] at hmul1
        rw [hm₂'.2] at hmul2
        rw [← hmul1, ← hmul2, heq]
      calc
        (F.filter (fun n => smoothPart B n = n₁)).card
          = ((F.filter (fun n => smoothPart B n = n₁)).image (roughPart B)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ R_n₁.card := Finset.card_le_card himg
    have hR_bound : (R_n₁.card : ℝ) ≤
        (C_sel / δ) * (x / ((Nat.totient q : ℝ) * Real.log x)) * (1 / (n₁ : ℝ)) := by
      by_cases hne : R_n₁.Nonempty
      · obtain ⟨r₀, hr₀⟩ := hne
        have hr₀_dvd : (q : ℤ) ∣ (((n₁ * r₀ : ℕ) : ℤ) - a) := (Finset.mem_filter.mp hr₀).2.1
        have hcop_r₀q : Nat.Coprime r₀ q :=
          (coprime_and_mod_eq_of_dvd_sub hcop_qa hr₀_dvd hr₀_dvd).2.1
        have hR_sub : R_n₁ ⊆ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
            (fun n₂ : ℕ => n₂ % q = r₀ % q ∧ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ (p ∣ n₂)) := by
          intro n₂ hn₂
          obtain ⟨hn₂I, hn₂_dvd, hn₂_rough⟩ := Finset.mem_filter.mp hn₂
          have hmod := (coprime_and_mod_eq_of_dvd_sub hcop_qa hn₂_dvd hr₀_dvd).2.2
          exact Finset.mem_filter.mpr ⟨hn₂I, hmod, hn₂_rough⟩
        have hY_ge : x ^ ((4 : ℝ) / 5) ≤ Y := by
          dsimp [Y]
          rw [le_div_iff₀ hn₁_posR]
          calc
            x ^ ((4 : ℝ) / 5) * (n₁ : ℝ) ≤ x ^ ((4 : ℝ) / 5) * x ^ ((1 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_left hn₁_le (by positivity)
            _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
        have hY2 : 2 ≤ Y := by
          have h1 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
            rw [← Real.sqrt_eq_rpow]
            exact (Real.le_sqrt (by norm_num) hx_pos.le).mpr (by linarith)
          have h2 : x ^ ((1 : ℝ) / 2) ≤ x ^ ((4 : ℝ) / 5) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          linarith
        have hz4_le : z ^ (4 : ℕ) ≤ Y / (q : ℝ) := by
          have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
          have hz4_eq : z ^ (4 : ℕ) = x ^ (4 * δ) := by
            dsimp [z]; unfold jHi
            rw [← Real.rpow_natCast (x ^ δ) 4, ← Real.rpow_mul hx_pos.le]
            congr 1; push_cast; ring
          have hz4_rpow : z ^ (4 : ℕ) ≤ x ^ ((1 : ℝ) / 5) := by
            rw [hz4_eq]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          have hYq_lo : (1 / 2) * x ^ ((47 : ℝ) / 165) ≤ Y / (q : ℝ) := by
            rw [le_div_iff₀ hq_pos]
            calc
              (1 / 2) * x ^ ((47 : ℝ) / 165) * (q : ℝ)
                ≤ (1 / 2) * x ^ ((47 : ℝ) / 165) * (2 * x ^ ((17 : ℝ) / 33)) :=
                  mul_le_mul_of_nonneg_left hq_le (by positivity)
              _ = x ^ ((47 : ℝ) / 165) * x ^ ((17 : ℝ) / 33) := by ring
              _ = x ^ ((4 : ℝ) / 5) := by rw [← Real.rpow_add hx_pos]; norm_num
              _ ≤ Y := hY_ge
          have h2_le_x : (2 : ℝ) ≤ x ^ ((14 : ℝ) / 165) := by
            have h2pow : (2 : ℝ) ^ (20 : ℝ) ≤ x := by
              have hval : (2 : ℝ) ^ (20 : ℕ) = 1048576 := by norm_num
              have hcast : (2 : ℝ) ^ (20 : ℝ) = (2 : ℝ) ^ (20 : ℕ) := by
                rw [← Real.rpow_natCast]; norm_num
              linarith
            calc
              (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
              _ ≤ (2 : ℝ) ^ ((20 : ℝ) * ((14 : ℝ) / 165)) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = ((2 : ℝ) ^ (20 : ℝ)) ^ ((14 : ℝ) / 165) := Real.rpow_mul (by norm_num) _ _
              _ ≤ x ^ ((14 : ℝ) / 165) := Real.rpow_le_rpow (by positivity) h2pow (by norm_num)
          have hgap : x ^ ((1 : ℝ) / 5) ≤ (1 / 2) * x ^ ((47 : ℝ) / 165) := by
            have h1 : 2 * x ^ ((1 : ℝ) / 5) ≤ x ^ ((14 : ℝ) / 165) * x ^ ((1 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_right h2_le_x (by positivity)
            have h2 : x ^ ((14 : ℝ) / 165) * x ^ ((1 : ℝ) / 5) = x ^ ((47 : ℝ) / 165) := by
              rw [← Real.rpow_add hx_pos]; norm_num
            linarith
          linarith
        have hsel_ap := hsel Y z q r₀ hY2 hz_ge2 hq1 hcop_r₀q hz4_le
        have hcard_le : (R_n₁.card : ℝ) ≤ C_sel * (Y / ((Nat.totient q : ℝ) * Real.log z)) :=
          (Nat.cast_le.mpr (Finset.card_le_card hR_sub)).trans hsel_ap
        have hlogz : Real.log z = δ * Real.log x := by
          dsimp [z]; unfold jHi
          rw [Real.log_rpow hx_pos]
        have hrhs_eq : C_sel * (Y / ((Nat.totient q : ℝ) * Real.log z)) =
            (C_sel / δ) * (x / ((Nat.totient q : ℝ) * Real.log x)) * (1 / (n₁ : ℝ)) := by
          dsimp [Y]
          rw [hlogz]
          have htot_ne : (Nat.totient q : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.totient_pos.mpr hq1).ne'
          field_simp [hδ0.ne', htot_ne, hlog_pos.ne', hn₁_posR.ne']
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        positivity
    calc
      ∑ n ∈ F.filter (fun n => smoothPart B n = n₁), tauK k n
        ≤ ∑ _n ∈ F.filter (fun n => smoothPart B n = n₁), (tauK k n₁ * C_rough) :=
          Finset.sum_le_sum hterm
      _ = ((F.filter (fun n => smoothPart B n = n₁)).card : ℝ) * (tauK k n₁ * C_rough) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R_n₁.card : ℝ) * (tauK k n₁ * C_rough) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_map)
            (mul_nonneg (tauK_nonneg k n₁) hC_rough_pos.le)
      _ ≤ ((C_sel / δ) * (x / ((Nat.totient q : ℝ) * Real.log x)) * (1 / (n₁ : ℝ))) *
            (tauK k n₁ * C_rough) :=
          mul_le_mul_of_nonneg_right hR_bound (mul_nonneg (tauK_nonneg k n₁) hC_rough_pos.le)
      _ = C_rough * (C_sel / δ) * (x / ((Nat.totient q : ℝ) * Real.log x)) *
            (tauK k n₁ / (n₁ : ℝ)) := by ring
  have hsmooth_sum : ∑ n₁ ∈ Sm, tauK k n₁ / (n₁ : ℝ) ≤
      C_m3 ^ k * (Real.log x) ^ (δ * (k : ℝ)) := by
    have h1 := sum_tauK_div_smooth_le k P_lo U
    have h2 := sum_inv_smooth_primeSet_le P_lo
      (fun p hp => (Finset.mem_filter.mp hp).2) U
    have h3 := hmert3 B hB_ge_N₀
    have hlogB_le : Real.log (B : ℝ) ≤ (Real.log x) ^ δ := by
      have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
      have hB_le : (B : ℝ) ≤ jLo δ x := Nat.floor_le hjLo_pos.le
      have h := Real.log_le_log hB_pos hB_le
      unfold jLo at h
      rwa [Real.log_exp] at h
    have hbase : ∑ m ∈ Sm, (1 / (m : ℝ)) ≤ C_m3 * (Real.log x) ^ δ := by
      calc
        ∑ m ∈ Sm, (1 / (m : ℝ)) ≤ (∏ p ∈ P_lo, ((1 : ℝ) - 1 / (p : ℝ)))⁻¹ := h2
        _ ≤ C_m3 * Real.log (B : ℝ) := h3
        _ ≤ C_m3 * (Real.log x) ^ δ := mul_le_mul_of_nonneg_left hlogB_le hCm3_pos.le
    have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hbase k
    rw [mul_pow, ← Real.rpow_natCast ((Real.log x) ^ δ) k, ← Real.rpow_mul hlog_pos.le] at hpow
    exact h1.trans hpow
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  have hrpow_comb : (Real.log x)⁻¹ * (Real.log x) ^ (δ * (k : ℝ)) =
      (Real.log x) ^ (-(1 : ℝ) + δ * (k : ℝ)) := by
    rw [Real.rpow_add hlog_pos, Real.rpow_neg_one]
  calc
    ∑ n ∈ F, tauK k n
      = ∑ n₁ ∈ Sm, ∑ n ∈ F.filter (fun n => smoothPart B n = n₁), tauK k n :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ n₁ ∈ Sm, C_rough * (C_sel / δ) * (x / ((Nat.totient q : ℝ) * Real.log x)) *
          (tauK k n₁ / (n₁ : ℝ)) := Finset.sum_le_sum hfiber
    _ = C_rough * (C_sel / δ) * (x / ((Nat.totient q : ℝ) * Real.log x)) *
          ∑ n₁ ∈ Sm, tauK k n₁ / (n₁ : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ C_rough * (C_sel / δ) * (x / ((Nat.totient q : ℝ) * Real.log x)) *
          (C_m3 ^ k * (Real.log x) ^ (δ * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hsmooth_sum (by positivity)
    _ = C_1A * (x / (Nat.totient q : ℝ)) *
          ((Real.log x)⁻¹ * (Real.log x) ^ (δ * (k : ℝ))) := by
        dsimp [C_1A]; field_simp [htot_pos.ne', hlog_pos.ne']
    _ = C_1A * (x / (Nat.totient q : ℝ)) * (Real.log x) ^ (-(1 : ℝ) + δ * (k : ℝ)) := by
        rw [hrpow_comb]

open Classical in
private lemma badCase1B_sq_sum (k : ℕ) (δ : ℝ)
    (hk : 1 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ < 1 / (20 * (k : ℝ))) :
    ∃ (C_1B X_1B : ℝ), 0 < C_1B ∧ 4200000 ≤ X_1B ∧
    ∀ x : ℝ, X_1B ≤ x →
      ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n : ℕ => ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
            x ^ ((1 : ℝ) / 5) < (smoothPart ⌊jLo δ x⌋₊ n : ℝ)),
        (tauK k n) ^ 2 ≤ C_1B * x * (Real.log x) ^ (-(10 : ℝ)) := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδ20 : δ < 1 / 20 := by
    have h1 : 1 / (20 * (k : ℝ)) ≤ 1 / 20 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  obtain ⟨C_r, hCr_pos, hsmooth_r⟩ := sum_tau_pow_div_rpow_smooth_le (2 * k)
  obtain ⟨C_m2, _, _, hCm2_pos, _, _, hmert2, _⟩ := mertens_bounds
  have h1mδ : 0 < 1 - δ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C_dec, hC_dec_pos, hC_dec⟩ :=
    FouvryRadziwill.log_pow_le_const_mul_exp_log_rpow h1mδ
      (by positivity : 0 < Real.log 2 / 10) (by positivity : 0 ≤ δ * C_r + 10)
  let T_lo : ℝ := max 4 ((4 : ℝ) ^ (1 / δ))
  let X_1B : ℝ := max 4200000 (Real.exp T_lo)
  let C_rough : ℝ := (k : ℝ) ^ ⌊2 / δ⌋₊
  have hC_rough_pos : 0 < C_rough := by positivity
  let C_1B : ℝ := 2 * C_rough ^ 2 * Real.exp (C_r * C_m2) * C_dec
  refine ⟨C_1B, X_1B, by positivity, le_max_left _ _, ?_⟩
  intro x hx
  have hx_big : 4200000 ≤ x := (le_max_left _ _).trans hx
  have hx_exp : Real.exp T_lo ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hT_le : T_lo ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos T_lo) hx_exp
    rwa [Real.log_exp] at h
  have hlog4 : 4 ≤ Real.log x := (le_max_left _ _).trans hT_le
  have hlog_pos : 0 < Real.log x := by linarith
  have hlogδ4 : (4 : ℝ) ≤ (Real.log x) ^ δ := by
    have h1 : (4 : ℝ) ^ (1 / δ) ≤ Real.log x := (le_max_right _ _).trans hT_le
    have h2 := Real.rpow_le_rpow (by positivity) h1 hδ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ0.ne', Real.rpow_one] at h2
    exact h2
  have hjLo_ge4 : (4 : ℝ) ≤ jLo δ x := by
    unfold jLo
    have h1 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact h1.trans (Real.exp_le_exp.mpr hlogδ4)
  let B : ℕ := ⌊jLo δ x⌋₊
  have hB3 : 3 ≤ B := Nat.le_floor (by norm_cast; linarith)
  have hjLo_pos : 0 < jLo δ x := Real.exp_pos _
  let P_lo : Finset ℕ := (Finset.Icc 2 B).filter Nat.Prime
  let Sm_hi : Finset ℕ := (Finset.Icc 1 ⌊2 * x⌋₊).filter
    (fun m => m.primeFactors ⊆ P_lo ∧ x ^ ((1 : ℝ) / 5) < (m : ℝ))
  let F : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
    (fun n : ℕ => ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧ x ^ ((1 : ℝ) / 5) < (smoothPart B n : ℝ))
  have hmaps : ∀ n ∈ F, smoothPart B n ∈ Sm_hi := by
    intro n hn
    have hnF := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hnF.1).1; omega
    have hn_le : n ≤ ⌊2 * x⌋₊ := (Finset.mem_Ioc.mp hnF.1).2
    have hsm_le_n : smoothPart B n ≤ n :=
      Nat.le_of_dvd hn1 ⟨roughPart B n, (smoothPart_mul_roughPart B n hn1).symm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨smoothPart_pos B n, hsm_le_n.trans hn_le⟩,
      smoothPart_primeFactors_subset B n, hnF.2.2⟩
  let α : ℝ := (Real.log 2 / 2) / (Real.log x) ^ δ
  have hα0 : 0 ≤ α := by positivity
  have hα4 : α ≤ 1 / 4 := by
    dsimp [α]
    have hlog2_lt1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hpα : ∀ p ∈ P_lo, (p : ℝ) ^ α ≤ 2 := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hp_le_B : p ≤ B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hp_le_jLo : (p : ℝ) ≤ jLo δ x :=
      (by exact_mod_cast hp_le_B : (p : ℝ) ≤ (B : ℝ)).trans (Nat.floor_le hjLo_pos.le)
    have hlogp_le : Real.log (p : ℝ) ≤ (Real.log x) ^ δ := by
      have h := Real.log_le_log hp_pos hp_le_jLo
      unfold jLo at h
      rwa [Real.log_exp] at h
    rw [Real.rpow_def_of_pos hp_pos]
    have hexp_le : Real.log (p : ℝ) * α ≤ Real.log 2 := by
      dsimp [α]
      have h1 : Real.log (p : ℝ) * ((Real.log 2 / 2) / (Real.log x) ^ δ) ≤
          (Real.log x) ^ δ * ((Real.log 2 / 2) / (Real.log x) ^ δ) :=
        mul_le_mul_of_nonneg_right hlogp_le (by positivity)
      have h2 : (Real.log x) ^ δ * ((Real.log 2 / 2) / (Real.log x) ^ δ) = Real.log 2 / 2 := by
        field_simp [(Real.rpow_pos_of_pos hlog_pos δ).ne']
      linarith
    calc
      Real.exp (Real.log (p : ℝ) * α) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hexp_le
      _ = 2 := Real.exp_log (by norm_num)
  have hfiber : ∀ n₁ ∈ Sm_hi,
      ∑ n ∈ F.filter (fun n => smoothPart B n = n₁), (tauK k n) ^ 2 ≤
        2 * x * C_rough ^ 2 * Real.exp (-((Real.log 2 / 10) * (Real.log x) ^ (1 - δ))) *
          (((n₁.divisors.card : ℝ) ^ (2 * k)) / (n₁ : ℝ) ^ (1 - α)) := by
    intro n₁ hn₁
    have hn₁F := Finset.mem_filter.mp hn₁
    have hn₁1 : 1 ≤ n₁ := (Finset.mem_Icc.mp hn₁F.1).1
    have hn₁_posR : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁1
    have hn₁_gt : x ^ ((1 : ℝ) / 5) < (n₁ : ℝ) := hn₁F.2.2
    have hterm : ∀ n ∈ F.filter (fun n => smoothPart B n = n₁),
        (tauK k n) ^ 2 ≤ ((n₁.divisors.card : ℝ) ^ (2 * k)) * C_rough ^ 2 := by
      intro n hn
      have hnF' := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
      have hsm_eq : smoothPart B n = n₁ := (Finset.mem_filter.mp hn).2
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hnF'.1).1; omega
      have hn_le : (n : ℝ) ≤ 2 * x :=
        (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hnF'.1).2
      have hmul : n₁ * roughPart B n = n := hsm_eq ▸ smoothPart_mul_roughPart B n hn1
      have hcop : Nat.Coprime n₁ (roughPart B n) := hsm_eq ▸ coprime_smoothPart_roughPart B n
      have hrg1 : 1 ≤ roughPart B n := roughPart_pos B n
      have hrg_le : (roughPart B n : ℝ) ≤ 2 * x := by
        have h1 : roughPart B n ≤ n := Nat.le_of_dvd hn1 ⟨n₁, by rw [mul_comm]; exact hmul.symm⟩
        exact (by exact_mod_cast h1 : (roughPart B n : ℝ) ≤ (n : ℝ)).trans hn_le
      have htau_rg : tauK k (roughPart B n) ≤ C_rough :=
        tauK_rough_le k hk hδ0 (by linarith) hrg1 hrg_le
          (roughPart_no_prime_le_of_not_hasPrimeInRange hn1 hjLo_pos.le hnF'.2.1)
      have htau_n₁ : tauK k n₁ ≤ (n₁.divisors.card : ℝ) ^ k := tauK_le_tau_pow k n₁ hn₁1
      have htau_n : tauK k n ≤ (n₁.divisors.card : ℝ) ^ k * C_rough := by
        rw [← hmul, tauK_mul_of_coprime k n₁ _ hn₁1 hrg1 hcop]
        exact mul_le_mul htau_n₁ htau_rg (tauK_nonneg _ _) (by positivity)
      have hsq := pow_le_pow_left₀ (tauK_nonneg k n) htau_n 2
      rw [mul_pow, ← pow_mul, mul_comm k 2] at hsq
      exact hsq
    have hcard : ((F.filter (fun n => smoothPart B n = n₁)).card : ℝ) ≤ 2 * x / (n₁ : ℝ) := by
      have himg : (F.filter (fun n => smoothPart B n = n₁)).image (roughPart B) ⊆
          Finset.Icc 1 (⌊2 * x⌋₊ / n₁) := by
        intro n₂ hn₂
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hn₂
        have hnF' := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
        have hsm_eq : smoothPart B n = n₁ := (Finset.mem_filter.mp hn).2
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hnF'.1).1; omega
        have hn_le : n ≤ ⌊2 * x⌋₊ := (Finset.mem_Ioc.mp hnF'.1).2
        have hmul : n₁ * roughPart B n = n := hsm_eq ▸ smoothPart_mul_roughPart B n hn1
        refine Finset.mem_Icc.mpr ⟨roughPart_pos B n, (Nat.le_div_iff_mul_le hn₁1).mpr ?_⟩
        rw [mul_comm, hmul]
        exact hn_le
      have hinj : Set.InjOn (roughPart B)
          ((F.filter (fun n => smoothPart B n = n₁) : Finset ℕ) : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        have hm₁' := Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)
        have hm₂' := Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)
        have h1_pos : 1 ≤ m₁ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₁'.1).1).1; omega
        have h2_pos : 1 ≤ m₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm₂'.1).1).1; omega
        have hmul1 := hm₁'.2 ▸ smoothPart_mul_roughPart B m₁ h1_pos
        have hmul2 := hm₂'.2 ▸ smoothPart_mul_roughPart B m₂ h2_pos
        rw [← hmul1, ← hmul2, heq]
      have hcnat : (F.filter (fun n => smoothPart B n = n₁)).card ≤ ⌊2 * x⌋₊ / n₁ := by
        calc
          (F.filter (fun n => smoothPart B n = n₁)).card
            = ((F.filter (fun n => smoothPart B n = n₁)).image (roughPart B)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Icc 1 (⌊2 * x⌋₊ / n₁)).card := Finset.card_le_card himg
          _ = ⌊2 * x⌋₊ / n₁ := by simp
      have hcR : ((F.filter (fun n => smoothPart B n = n₁)).card : ℝ) ≤
          ((⌊2 * x⌋₊ / n₁ : ℕ) : ℝ) := by exact_mod_cast hcnat
      have hdivR : ((⌊2 * x⌋₊ / n₁ : ℕ) : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) / (n₁ : ℝ) := by
        rw [le_div_iff₀ hn₁_posR]
        exact_mod_cast Nat.div_mul_le_self ⌊2 * x⌋₊ n₁
      exact hcR.trans (hdivR.trans (div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) hn₁_posR.le))
    have hrankin : 1 / (n₁ : ℝ) ≤
        Real.exp (-((Real.log 2 / 10) * (Real.log x) ^ (1 - δ))) / (n₁ : ℝ) ^ (1 - α) := by
      have hinv_eq : 1 / (n₁ : ℝ) = (n₁ : ℝ) ^ (-α) / (n₁ : ℝ) ^ (1 - α) := by
        rw [Real.rpow_sub hn₁_posR, Real.rpow_one, Real.rpow_neg hn₁_posR.le]
        field_simp [hn₁_posR.ne', (Real.rpow_pos_of_pos hn₁_posR α).ne']
      have hpow_le : (n₁ : ℝ) ^ (-α) ≤ (x ^ ((1 : ℝ) / 5)) ^ (-α) := by
        rw [Real.rpow_neg hn₁_posR.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hn₁_gt.le hα0)
      have hexp_eq : (x ^ ((1 : ℝ) / 5)) ^ (-α) =
          Real.exp (-((Real.log 2 / 10) * (Real.log x) ^ (1 - δ))) := by
        rw [← Real.rpow_mul hx_pos.le, Real.rpow_def_of_pos hx_pos]
        congr 1
        dsimp [α]
        rw [Real.rpow_sub hlog_pos, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hlog_pos δ).ne']
        ring
      rw [hinv_eq]
      exact div_le_div_of_nonneg_right (hpow_le.trans_eq hexp_eq) (by positivity)
    calc
      ∑ n ∈ F.filter (fun n => smoothPart B n = n₁), (tauK k n) ^ 2
        ≤ ∑ _n ∈ F.filter (fun n => smoothPart B n = n₁),
            (((n₁.divisors.card : ℝ) ^ (2 * k)) * C_rough ^ 2) := Finset.sum_le_sum hterm
      _ = ((F.filter (fun n => smoothPart B n = n₁)).card : ℝ) *
            (((n₁.divisors.card : ℝ) ^ (2 * k)) * C_rough ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * x / (n₁ : ℝ)) * (((n₁.divisors.card : ℝ) ^ (2 * k)) * C_rough ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * x * C_rough ^ 2 * ((n₁.divisors.card : ℝ) ^ (2 * k)) * (1 / (n₁ : ℝ)) := by ring
      _ ≤ 2 * x * C_rough ^ 2 * ((n₁.divisors.card : ℝ) ^ (2 * k)) *
            (Real.exp (-((Real.log 2 / 10) * (Real.log x) ^ (1 - δ))) / (n₁ : ℝ) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left hrankin (by positivity)
      _ = 2 * x * C_rough ^ 2 * Real.exp (-((Real.log 2 / 10) * (Real.log x) ^ (1 - δ))) *
            (((n₁.divisors.card : ℝ) ^ (2 * k)) / (n₁ : ℝ) ^ (1 - α)) := by ring
  have hsub_Sm : Sm_hi ⊆ (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun m => m.primeFactors ⊆ P_lo) := by
    intro m hm
    obtain ⟨hmI, hpf, _⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hmI, hpf⟩
  have hsmooth_bound : ∑ n₁ ∈ Sm_hi, ((n₁.divisors.card : ℝ) ^ (2 * k)) / (n₁ : ℝ) ^ (1 - α) ≤
      Real.exp (C_r * C_m2) * (Real.log x) ^ (δ * C_r) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_Sm
      (f := fun m : ℕ => ((m.divisors.card : ℝ) ^ (2 * k)) / (m : ℝ) ^ (1 - α))
      (fun _ _ _ => by positivity)
    have h2 := hsmooth_r P_lo ⌊2 * x⌋₊ α (fun p hp => (Finset.mem_filter.mp hp).2) hα0 hα4 hpα
    have h3 := hmert2 B hB3
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
    have hlogB_le : Real.log (B : ℝ) ≤ (Real.log x) ^ δ := by
      have h := Real.log_le_log hB_pos (Nat.floor_le hjLo_pos.le)
      unfold jLo at h
      rwa [Real.log_exp] at h
    have hloglog_le : Real.log (Real.log (B : ℝ)) ≤ Real.log ((Real.log x) ^ δ) :=
      Real.log_le_log hlogB_pos hlogB_le
    have hexp_le : Real.exp (C_r * ∑ p ∈ P_lo, (1 / (p : ℝ))) ≤
        Real.exp (C_r * C_m2) * (Real.log x) ^ (δ * C_r) := by
      have hsum_le : C_r * ∑ p ∈ P_lo, (1 / (p : ℝ)) ≤
          C_r * C_m2 + C_r * Real.log ((Real.log x) ^ δ) := by
        nlinarith
      calc
        Real.exp (C_r * ∑ p ∈ P_lo, (1 / (p : ℝ)))
          ≤ Real.exp (C_r * C_m2 + C_r * Real.log ((Real.log x) ^ δ)) :=
            Real.exp_le_exp.mpr hsum_le
        _ = Real.exp (C_r * C_m2) * Real.exp (C_r * Real.log ((Real.log x) ^ δ)) := Real.exp_add _ _
        _ = Real.exp (C_r * C_m2) * (Real.log x) ^ (δ * C_r) := by
            congr 1
            rw [Real.log_rpow hlog_pos, Real.rpow_def_of_pos hlog_pos]
            congr 1; ring
    exact h1.trans (h2.trans hexp_le)
  have hdecay : Real.exp (-((Real.log 2 / 10) * (Real.log x) ^ (1 - δ))) *
      (Real.log x) ^ (δ * C_r) ≤ C_dec * (Real.log x) ^ (-(10 : ℝ)) := by
    have hd := hC_dec x (by linarith)
    have hrpow_split : (Real.log x) ^ (δ * C_r + 10) =
        (Real.log x) ^ (δ * C_r) * (Real.log x) ^ (10 : ℝ) := Real.rpow_add hlog_pos _ _
    rw [hrpow_split] at hd
    have hexp_pos : 0 < Real.exp ((Real.log 2 / 10) * (Real.log x) ^ (1 - δ)) := Real.exp_pos _
    have hlog10_pos : 0 < (Real.log x) ^ (10 : ℝ) := Real.rpow_pos_of_pos hlog_pos 10
    have h1 : (Real.log x) ^ (δ * C_r) ≤
        C_dec * Real.exp ((Real.log 2 / 10) * (Real.log x) ^ (1 - δ)) *
          (Real.log x) ^ (-(10 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hlog_pos.le (-(10 : ℝ)))
      have hlhs : (Real.log x) ^ (δ * C_r) * (Real.log x) ^ (10 : ℝ) *
          (Real.log x) ^ (-(10 : ℝ)) = (Real.log x) ^ (δ * C_r) := by
        rw [mul_assoc, ← Real.rpow_add hlog_pos]
        norm_num
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1
      (Real.exp_pos (-((Real.log 2 / 10) * (Real.log x) ^ (1 - δ)))).le
    have hrhs : Real.exp (-((Real.log 2 / 10) * (Real.log x) ^ (1 - δ))) *
        (C_dec * Real.exp ((Real.log 2 / 10) * (Real.log x) ^ (1 - δ)) *
          (Real.log x) ^ (-(10 : ℝ))) = C_dec * (Real.log x) ^ (-(10 : ℝ)) := by
      calc
        Real.exp (-((Real.log 2 / 10) * (Real.log x) ^ (1 - δ))) *
            (C_dec * Real.exp ((Real.log 2 / 10) * (Real.log x) ^ (1 - δ)) *
              (Real.log x) ^ (-(10 : ℝ)))
          = C_dec * (Real.exp (-((Real.log 2 / 10) * (Real.log x) ^ (1 - δ))) *
              Real.exp ((Real.log 2 / 10) * (Real.log x) ^ (1 - δ))) *
              (Real.log x) ^ (-(10 : ℝ)) := by ring
        _ = C_dec * (Real.log x) ^ (-(10 : ℝ)) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  calc
    ∑ n ∈ F, (tauK k n) ^ 2
      = ∑ n₁ ∈ Sm_hi, ∑ n ∈ F.filter (fun n => smoothPart B n = n₁), (tauK k n) ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ n₁ ∈ Sm_hi, 2 * x * C_rough ^ 2 *
          Real.exp (-((Real.log 2 / 10) * (Real.log x) ^ (1 - δ))) *
          (((n₁.divisors.card : ℝ) ^ (2 * k)) / (n₁ : ℝ) ^ (1 - α)) := Finset.sum_le_sum hfiber
    _ = 2 * x * C_rough ^ 2 * Real.exp (-((Real.log 2 / 10) * (Real.log x) ^ (1 - δ))) *
          ∑ n₁ ∈ Sm_hi, ((n₁.divisors.card : ℝ) ^ (2 * k)) / (n₁ : ℝ) ^ (1 - α) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * x * C_rough ^ 2 * Real.exp (-((Real.log 2 / 10) * (Real.log x) ^ (1 - δ))) *
          (Real.exp (C_r * C_m2) * (Real.log x) ^ (δ * C_r)) :=
        mul_le_mul_of_nonneg_left hsmooth_bound (by positivity)
    _ = 2 * C_rough ^ 2 * Real.exp (C_r * C_m2) * x *
          (Real.exp (-((Real.log 2 / 10) * (Real.log x) ^ (1 - δ))) *
            (Real.log x) ^ (δ * C_r)) := by ring
    _ ≤ 2 * C_rough ^ 2 * Real.exp (C_r * C_m2) * x * (C_dec * (Real.log x) ^ (-(10 : ℝ))) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = C_1B * x * (Real.log x) ^ (-(10 : ℝ)) := by dsimp [C_1B]; ring

open Classical in
private lemma badCase1B_ap_sum (k : ℕ) (δ : ℝ)
    (hk : 1 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ < 1 / (20 * (k : ℝ))) :
    ∃ (C_1B_ap X_1B : ℝ), 0 < C_1B_ap ∧ 4200000 ≤ X_1B ∧
    ∀ (x Q : ℝ) (a : ℤ),
      X_1B ≤ x → 1 ≤ Q → 1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      ∑ q ∈ compSet Q a,
        ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
              x ^ ((1 : ℝ) / 5) < (smoothPart ⌊jLo δ x⌋₊ n : ℝ)),
          tauK k n ≤ C_1B_ap * x * (Real.log x) ^ (-(3 : ℝ)) := by
  obtain ⟨C_1B, X_1B, hC_1B_pos, hX_1B_ge, hsq_bound⟩ := badCase1B_sq_sum k δ hk hδ0 hδ1
  obtain ⟨C_tau2, hC_tau2_pos, htau2⟩ := FouvryRadziwill.sum_tau_pow_le 2
  let C_1B_ap : ℝ := Real.sqrt (C_1B * (48 * C_tau2))
  refine ⟨C_1B_ap, X_1B, Real.sqrt_pos.mpr (by positivity), hX_1B_ge, ?_⟩
  intro x Q a hx _ _ ha_le
  have hx_big : 4200000 ≤ x := hX_1B_ge.trans hx
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let B : ℕ := ⌊jLo δ x⌋₊
  let F : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
    (fun n : ℕ => ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧ x ^ ((1 : ℝ) / 5) < (smoothPart B n : ℝ))
  have hswap : ∑ q ∈ compSet Q a,
      ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
            x ^ ((1 : ℝ) / 5) < (smoothPart B n : ℝ)),
        tauK k n ≤
      ∑ n ∈ F, tauK k n * ((((n : ℤ) - a).natAbs.divisors.card : ℝ)) := by
    have hrew : ∀ q ∈ compSet Q a,
        ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
              x ^ ((1 : ℝ) / 5) < (smoothPart B n : ℝ)),
          tauK k n =
        ∑ n ∈ F, if (q : ℤ) ∣ ((n : ℤ) - a) then tauK k n else 0 := by
      intro q _
      rw [← Finset.sum_filter]
      congr 1
      ext n
      simp only [Finset.mem_filter, F]
      tauto
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (tauK_nonneg k n)
    have hnI : n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ := (Finset.mem_filter.mp hn).1
    have hn_gt_x : x < (n : ℝ) := by
      have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hnI).1
      linarith [Nat.lt_floor_add_one x]
    have hna_pos : (0 : ℤ) < (n : ℤ) - a := by
      have haR : (a : ℝ) ≤ (a.natAbs : ℝ) := by
        have h : a ≤ (a.natAbs : ℤ) := Int.le_natAbs
        have h' : (a : ℝ) ≤ ((a.natAbs : ℤ) : ℝ) := Int.cast_le.mpr h
        simpa using h'
      have hdiffR : (0 : ℝ) < (n : ℝ) - (a : ℝ) := by linarith
      have hcast : (((n : ℤ) - a : ℤ) : ℝ) = (n : ℝ) - (a : ℝ) := by push_cast; ring
      exact_mod_cast (hcast ▸ hdiffR)
    have hsub : (compSet Q a).filter (fun q : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)) ⊆
        ((n : ℤ) - a).natAbs.divisors := by
      intro q hq
      have hqdvd : (q : ℤ) ∣ ((n : ℤ) - a) := (Finset.mem_filter.mp hq).2
      exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hqdvd,
        Int.natAbs_ne_zero.mpr (ne_of_gt hna_pos)⟩
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hcs : (∑ n ∈ F, tauK k n * ((((n : ℤ) - a).natAbs.divisors.card : ℝ))) ^ 2 ≤
      (∑ n ∈ F, (tauK k n) ^ 2) *
        (∑ n ∈ F, ((((n : ℤ) - a).natAbs.divisors.card : ℝ)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq F (fun n => tauK k n)
      (fun n => (((n : ℤ) - a).natAbs.divisors.card : ℝ))
  have hsec : ∑ n ∈ F, ((((n : ℤ) - a).natAbs.divisors.card : ℝ)) ^ 2 ≤
      48 * C_tau2 * x * (Real.log x) ^ (4 : ℝ) := by
    let g : ℕ → ℕ := fun n => ((n : ℤ) - a).natAbs
    have hg_pos : ∀ n ∈ F, (0 : ℤ) < (n : ℤ) - a := by
      intro n hn
      have hnI : n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ := (Finset.mem_filter.mp hn).1
      have hn_gt_x : x < (n : ℝ) := by
        have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hnI).1
        linarith [Nat.lt_floor_add_one x]
      have haR : (a : ℝ) ≤ (a.natAbs : ℝ) := by
        have h : a ≤ (a.natAbs : ℤ) := Int.le_natAbs
        have h' : (a : ℝ) ≤ ((a.natAbs : ℤ) : ℝ) := Int.cast_le.mpr h
        simpa using h'
      have hdiffR : (0 : ℝ) < (n : ℝ) - (a : ℝ) := by linarith
      have hcast : (((n : ℤ) - a : ℤ) : ℝ) = (n : ℝ) - (a : ℝ) := by push_cast; ring
      exact_mod_cast (hcast ▸ hdiffR)
    have hinj : Set.InjOn g (F : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 : (g n₁ : ℤ) = (n₁ : ℤ) - a := Int.natAbs_of_nonneg (hg_pos n₁ hn₁).le
      have h2 : (g n₂ : ℤ) = (n₂ : ℤ) - a := Int.natAbs_of_nonneg (hg_pos n₂ hn₂).le
      have h3 : (n₁ : ℤ) - a = (n₂ : ℤ) - a := by rw [← h1, ← h2, heq]
      omega
    have himg_sub : F.image g ⊆ Finset.Icc 1 ⌊3 * x⌋₊ := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      have hp := hg_pos n hn
      have hn_le : (n : ℝ) ≤ 2 * x :=
        (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
      have hgn_le : g n ≤ n + a.natAbs := by
        have h := Int.natAbs_sub_le (n : ℤ) a
        rwa [Int.natAbs_natCast] at h
      have hgnR : (g n : ℝ) ≤ 3 * x := by
        have h1 : (g n : ℝ) ≤ (n : ℝ) + (a.natAbs : ℝ) := by exact_mod_cast hgn_le
        linarith
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (ne_of_gt hp)),
        (Nat.le_floor_iff (by linarith)).mpr hgnR⟩
    have hlog6 : Real.log (2 * (3 * x)) ≤ 2 * Real.log x := by
      have h1 : 2 * (3 * x) ≤ x ^ (2 : ℕ) := by nlinarith
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2
      simpa using h2
    calc
      ∑ n ∈ F, ((g n).divisors.card : ℝ) ^ 2
        = ∑ m ∈ F.image g, (m.divisors.card : ℝ) ^ 2 :=
          (Finset.sum_image (f := fun m : ℕ => (m.divisors.card : ℝ) ^ 2) hinj).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊3 * x⌋₊, FouvryRadziwill.tau m ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => sq_nonneg _
      _ ≤ C_tau2 * (3 * x) * (Real.log (2 * (3 * x))) ^ (2 ^ 2) := htau2 (3 * x) (by linarith)
      _ ≤ C_tau2 * (3 * x) * (2 * Real.log x) ^ (4 : ℕ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog6 4
      _ = 48 * C_tau2 * x * (Real.log x) ^ (4 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (Real.log x) 4]
          norm_num
          ring
  have hsq_le : (∑ n ∈ F, tauK k n * ((((n : ℤ) - a).natAbs.divisors.card : ℝ))) ^ 2 ≤
      (C_1B_ap * x * (Real.log x) ^ (-(3 : ℝ))) ^ 2 := by
    have hprod := mul_le_mul (hsq_bound x hx) hsec
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hrhs_eq : C_1B * x * (Real.log x) ^ (-(10 : ℝ)) *
        (48 * C_tau2 * x * (Real.log x) ^ (4 : ℝ)) =
        (C_1B_ap * x * (Real.log x) ^ (-(3 : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast ((Real.log x) ^ (-(3 : ℝ))) 2, ← Real.rpow_mul hlog_pos.le]
      have hcomb : (Real.log x) ^ (-(10 : ℝ)) * (Real.log x) ^ (4 : ℝ) =
          (Real.log x) ^ (-(3 : ℝ) * (2 : ℕ)) := by
        rw [← Real.rpow_add hlog_pos]
        congr 1; norm_num
      calc
        C_1B * x * (Real.log x) ^ (-(10 : ℝ)) * (48 * C_tau2 * x * (Real.log x) ^ (4 : ℝ))
          = C_1B * (48 * C_tau2) * x ^ 2 *
              ((Real.log x) ^ (-(10 : ℝ)) * (Real.log x) ^ (4 : ℝ)) := by ring
        _ = C_1B * (48 * C_tau2) * x ^ 2 * (Real.log x) ^ (-(3 : ℝ) * (2 : ℕ)) := by rw [hcomb]
    exact hcs.trans (hprod.trans_eq hrhs_eq)
  have hfin : ∑ n ∈ F, tauK k n * ((((n : ℤ) - a).natAbs.divisors.card : ℝ)) ≤
      C_1B_ap * x * (Real.log x) ^ (-(3 : ℝ)) := by
    have hrhs_nn : 0 ≤ C_1B_ap * x * (Real.log x) ^ (-(3 : ℝ)) := by positivity
    nlinarith [sq_nonneg (C_1B_ap * x * (Real.log x) ^ (-(3 : ℝ)) -
      ∑ n ∈ F, tauK k n * ((((n : ℤ) - a).natAbs.divisors.card : ℝ)))]
  exact hswap.trans hfin

open Classical in
private lemma badCase2_single_q (k : ℕ) (δ A_good : ℝ) (C_ap : ℝ) (κ_ap B_ap : ℕ)
    (hk : 1 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ < 1 / (20 * (k : ℝ))) (hA : 2 ≤ A_good)
    (hC_ap : 0 < C_ap)
    (hap : ∀ (N : ℝ) (d r₀ : ℕ),
      2 ≤ N → 1 ≤ d → (2 * N) ^ ((1 : ℝ) / 4) ≤ N / (d : ℝ) →
      ∑ m ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun m : ℕ => m % d = r₀ % d),
        ((m.divisors.card : ℝ) ^ k) ≤
        C_ap * (N / (d : ℝ)) * ((d.divisors.card : ℝ) ^ B_ap) * (Real.log (2 * N)) ^ κ_ap) :
    ∃ (C_2 X_2 : ℝ), 0 < C_2 ∧ 4200000 ≤ X_2 ∧
    ∀ (x : ℝ) (q : ℕ) (a : ℤ),
      X_2 ≤ x → 1 ≤ q → (q : ℝ) ≤ 2 * x ^ ((17 : ℝ) / 33) →
      Nat.Coprime q a.natAbs →
      ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧
            ∃ ℓ ∈ Finset.range (numIntervals δ A_good x),
              hasTwoPrimesInStep (endpt δ A_good x ℓ) (endpt δ A_good x (ℓ + 1)) n),
        tauK k n ≤
        C_2 * x * (((q.divisors.card : ℝ) ^ B_ap) / (q : ℝ)) *
          (Real.log x) ^ ((κ_ap : ℝ) + 1 - A_good) := by
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδ20 : δ < 1 / 20 := by
    have h1 : 1 / (20 * (k : ℝ)) ≤ 1 / 20 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  obtain ⟨X_2, hX_2_ge, hend⟩ := endpt_bounds hδ0 hδ20 hA
  let C_2 : ℝ := 12 * (k : ℝ) ^ 2 * C_ap * (2 : ℝ) ^ κ_ap
  refine ⟨C_2, X_2, by positivity, hX_2_ge, ?_⟩
  intro x q a hx hq1 hq_le hcop_qa
  have hx_big : 4200000 ≤ x := hX_2_ge.trans hx
  have hx_pos : 0 < x := by linarith
  obtain ⟨hlog4, _, _, _, hΔ_pos, _, hinv_jLo, _, hend_hi, hL_hi⟩ := hend x hx
  have hlog_pos : 0 < Real.log x := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  let L₀ : ℕ := numIntervals δ A_good x
  let P : ℕ → Finset ℕ := fun ℓ =>
    (Finset.Ioc ⌊endpt δ A_good x ℓ⌋₊ ⌊endpt δ A_good x (ℓ + 1)⌋₊).filter Nat.Prime
  let F : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
    (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧
      ∃ ℓ ∈ Finset.range L₀, hasTwoPrimesInStep (endpt δ A_good x ℓ) (endpt δ A_good x (ℓ + 1)) n)
  let G_pair : ℕ × ℕ → Finset ℕ := fun pp =>
    (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ (pp.1 * pp.2) ∣ n)
  have hcov : F ⊆ (Finset.range L₀).biUnion (fun ℓ => (P ℓ ×ˢ P ℓ).biUnion G_pair) := by
    intro n hn
    obtain ⟨hnI, hnq, ℓ, hℓ, p₁, p₂, hp₁, hp₂, hlo1, hhi1, hlo2, hhi2, hdvd⟩ :=
      Finset.mem_filter.mp hn
    have hEℓ_nn : 0 ≤ endpt δ A_good x ℓ := by
      unfold endpt jLo; positivity
    have hEℓ1_nn : 0 ≤ endpt δ A_good x (ℓ + 1) := by
      unfold endpt jLo; positivity
    have hp₁P : p₁ ∈ P ℓ := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨by exact_mod_cast lt_of_le_of_lt (Nat.floor_le hEℓ_nn) hlo1,
       (Nat.le_floor_iff hEℓ1_nn).mpr hhi1⟩, hp₁⟩
    have hp₂P : p₂ ∈ P ℓ := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨by exact_mod_cast lt_of_le_of_lt (Nat.floor_le hEℓ_nn) hlo2,
       (Nat.le_floor_iff hEℓ1_nn).mpr hhi2⟩, hp₂⟩
    exact Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_biUnion.mpr
      ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁P, hp₂P⟩, Finset.mem_filter.mpr ⟨hnI, hnq, hdvd⟩⟩⟩
  have hpair_bound : ∀ ℓ ∈ Finset.range L₀, ∀ p₁ ∈ P ℓ, ∀ p₂ ∈ P ℓ,
      ∑ n ∈ G_pair (p₁, p₂), tauK k n ≤
        (k : ℝ) ^ 2 * C_ap * (2 : ℝ) ^ κ_ap * x * (((q.divisors.card : ℝ) ^ B_ap) / (q : ℝ)) *
          (Real.log x) ^ κ_ap * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) := by
    intro ℓ hℓ p₁ hp₁ p₂ hp₂
    have hℓ_succ : ℓ + 1 ≤ L₀ := Finset.mem_range.mp hℓ
    have hp₁_prime : p₁.Prime := (Finset.mem_filter.mp hp₁).2
    have hp₂_prime : p₂.Prime := (Finset.mem_filter.mp hp₂).2
    have hp₁p₂_pos : 1 ≤ p₁ * p₂ := Nat.mul_pos hp₁_prime.pos hp₂_prime.pos
    have hp₁p₂_posR : (0 : ℝ) < ((p₁ * p₂ : ℕ) : ℝ) := by exact_mod_cast hp₁p₂_pos
    have hE_le : endpt δ A_good x (ℓ + 1) ≤ 2 * x ^ δ := by
      have hmono : endpt δ A_good x (ℓ + 1) ≤ endpt δ A_good x L₀ := by
        unfold endpt
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact pow_le_pow_right₀ (by linarith) hℓ_succ
      exact hmono.trans hend_hi
    have hp₁_le : (p₁ : ℝ) ≤ 2 * x ^ δ :=
      ((Nat.le_floor_iff (by unfold endpt jLo; positivity)).mp
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).2).trans hE_le
    have hp₂_le : (p₂ : ℝ) ≤ 2 * x ^ δ :=
      ((Nat.le_floor_iff (by unfold endpt jLo; positivity)).mp
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1).2).trans hE_le
    let N : ℝ := x / ((p₁ * p₂ : ℕ) : ℝ)
    have hp12_le : ((p₁ * p₂ : ℕ) : ℝ) ≤ 4 * x ^ ((1 : ℝ) / 10) := by
      rw [Nat.cast_mul]
      calc
        (p₁ : ℝ) * (p₂ : ℝ) ≤ (2 * x ^ δ) * (2 * x ^ δ) :=
          mul_le_mul hp₁_le hp₂_le (Nat.cast_nonneg _) (by positivity)
        _ = 4 * (x ^ δ * x ^ δ) := by ring
        _ = 4 * x ^ (δ + δ) := by rw [← Real.rpow_add hx_pos]
        _ ≤ 4 * x ^ ((1 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
              (by norm_num)
    have hN_lo : (1 / 4) * x ^ ((9 : ℝ) / 10) ≤ N := by
      dsimp [N]
      rw [le_div_iff₀ hp₁p₂_posR]
      calc
        (1 / 4) * x ^ ((9 : ℝ) / 10) * ((p₁ * p₂ : ℕ) : ℝ)
          ≤ (1 / 4) * x ^ ((9 : ℝ) / 10) * (4 * x ^ ((1 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_left hp12_le (by positivity)
        _ = x ^ ((9 : ℝ) / 10) * x ^ ((1 : ℝ) / 10) := by ring
        _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
    have hx_sqrt : (2048 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) hx_pos.le).mpr (by linarith)
    have hN2 : 2 ≤ N := by
      have h1 : x ^ ((1 : ℝ) / 2) ≤ x ^ ((9 : ℝ) / 10) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have hN_cond : (2 * N) ^ ((1 : ℝ) / 4) ≤ N / (q : ℝ) := by
      have hN3_lo : (1 / 64) * x ^ ((27 : ℝ) / 10) ≤ N ^ 3 := by
        have h1 := pow_le_pow_left₀ (by positivity) hN_lo 3
        rw [mul_pow, ← Real.rpow_natCast (x ^ ((9 : ℝ) / 10)) 3, ← Real.rpow_mul hx_pos.le] at h1
        have h2 : (1 / 4 : ℝ) ^ 3 = 1 / 64 := by norm_num
        have h3 : ((9 : ℝ) / 10) * (3 : ℕ) = (27 : ℝ) / 10 := by norm_num
        rwa [h2, h3] at h1
      have hq4_hi : 2 * (q : ℝ) ^ 4 ≤ 32 * x ^ ((68 : ℝ) / 33) := by
        have h1 := pow_le_pow_left₀ hq_pos.le hq_le 4
        rw [mul_pow, ← Real.rpow_natCast (x ^ ((17 : ℝ) / 33)) 4, ← Real.rpow_mul hx_pos.le] at h1
        have h2 : (2 : ℝ) ^ 4 = 16 := by norm_num
        have h3 : ((17 : ℝ) / 33) * (4 : ℕ) = (68 : ℝ) / 33 := by norm_num
        rw [h2, h3] at h1
        linarith
      have hgap : 32 * x ^ ((68 : ℝ) / 33) ≤ (1 / 64) * x ^ ((27 : ℝ) / 10) := by
        have h1 : x ^ ((1 : ℝ) / 2) ≤ x ^ ((211 : ℝ) / 330) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h2 : 2048 * x ^ ((68 : ℝ) / 33) ≤ x ^ ((211 : ℝ) / 330) * x ^ ((68 : ℝ) / 33) :=
          mul_le_mul_of_nonneg_right (hx_sqrt.trans h1) (by positivity)
        have h3 : x ^ ((211 : ℝ) / 330) * x ^ ((68 : ℝ) / 33) = x ^ ((27 : ℝ) / 10) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        linarith
      have h2Nq4 : 2 * N ≤ (N / (q : ℝ)) ^ 4 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        have h1 : 2 * (q : ℝ) ^ 4 ≤ N ^ 3 := by linarith
        have h2 : 2 * N * (q : ℝ) ^ 4 ≤ N ^ 3 * N := by nlinarith
        have h3 : N ^ 3 * N = N ^ 4 := by ring
        linarith
      have hr := Real.rpow_le_rpow (by positivity) h2Nq4 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
      rw [← Real.rpow_natCast (N / (q : ℝ)) 4, ← Real.rpow_mul (by positivity)] at hr
      norm_num at hr
      exact hr
    let M_set : Finset ℕ := (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter
      (fun m : ℕ => (q : ℤ) ∣ ((((p₁ * p₂) * m : ℕ) : ℤ) - a))
    have hmap_sum : ∑ n ∈ G_pair (p₁, p₂), tauK k n ≤
        (k : ℝ) ^ 2 * ∑ m ∈ M_set, ((m.divisors.card : ℝ) ^ k) := by
      have himg : (G_pair (p₁, p₂)).image (fun n => n / (p₁ * p₂)) ⊆ M_set := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hnI, hnq, hdvd⟩ := Finset.mem_filter.mp hn
        have hmul : (p₁ * p₂) * (n / (p₁ * p₂)) = n := Nat.mul_div_cancel' hdvd
        exact Finset.mem_filter.mpr
          ⟨mem_Ioc_div_of_mul_mem_Ioc hx_pos.le hp₁p₂_pos (hmul.symm ▸ hnI), hmul.symm ▸ hnq⟩
      have hinj : Set.InjOn (fun n => n / (p₁ * p₂)) ((G_pair (p₁, p₂) : Finset ℕ) : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq
        have hd1 : p₁ * p₂ ∣ n₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2.2
        have hd2 : p₁ * p₂ ∣ n₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2.2
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
      have hterm : ∀ n ∈ G_pair (p₁, p₂),
          tauK k n ≤ (k : ℝ) ^ 2 * (((n / (p₁ * p₂)).divisors.card : ℝ) ^ k) := by
        intro n hn
        obtain ⟨hnI, _, hdvd⟩ := Finset.mem_filter.mp hn
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hnI).1; omega
        have hm1 : 1 ≤ n / (p₁ * p₂) := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hp₁p₂_pos
        have hmul : (p₁ * p₂) * (n / (p₁ * p₂)) = n := Nat.mul_div_cancel' hdvd
        calc
          tauK k n = tauK k ((p₁ * p₂) * (n / (p₁ * p₂))) := by rw [hmul]
          _ ≤ tauK k (p₁ * p₂) * tauK k (n / (p₁ * p₂)) :=
              tauK_mul_le k (p₁ * p₂) (n / (p₁ * p₂)) hp₁p₂_pos hm1
          _ ≤ (tauK k p₁ * tauK k p₂) * (((n / (p₁ * p₂)).divisors.card : ℝ) ^ k) :=
              mul_le_mul (tauK_mul_le k p₁ p₂ hp₁_prime.pos hp₂_prime.pos)
                (tauK_le_tau_pow k _ hm1) (tauK_nonneg _ _)
                (mul_nonneg (tauK_nonneg _ _) (tauK_nonneg _ _))
          _ = (k : ℝ) ^ 2 * (((n / (p₁ * p₂)).divisors.card : ℝ) ^ k) := by
              rw [tauK_prime k p₁ hp₁_prime, tauK_prime k p₂ hp₂_prime]; ring
      calc
        ∑ n ∈ G_pair (p₁, p₂), tauK k n
          ≤ ∑ n ∈ G_pair (p₁, p₂), (k : ℝ) ^ 2 * (((n / (p₁ * p₂)).divisors.card : ℝ) ^ k) :=
            Finset.sum_le_sum hterm
        _ = (k : ℝ) ^ 2 * ∑ n ∈ G_pair (p₁, p₂), (((n / (p₁ * p₂)).divisors.card : ℝ) ^ k) := by
            rw [← Finset.mul_sum]
        _ = (k : ℝ) ^ 2 * ∑ m ∈ (G_pair (p₁, p₂)).image (fun n => n / (p₁ * p₂)),
              ((m.divisors.card : ℝ) ^ k) := by
            congr 1
            exact (Finset.sum_image (f := fun m : ℕ => ((m.divisors.card : ℝ) ^ k)) hinj).symm
        _ ≤ (k : ℝ) ^ 2 * ∑ m ∈ M_set, ((m.divisors.card : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity) (by positivity)
    have hM_bound : ∑ m ∈ M_set, ((m.divisors.card : ℝ) ^ k) ≤
        C_ap * (N / (q : ℝ)) * ((q.divisors.card : ℝ) ^ B_ap) * (Real.log (2 * N)) ^ κ_ap := by
      by_cases hne : M_set.Nonempty
      · obtain ⟨m₀, hm₀⟩ := hne
        have hm₀_dvd : (q : ℤ) ∣ ((((p₁ * p₂) * m₀ : ℕ) : ℤ) - a) := (Finset.mem_filter.mp hm₀).2
        have hM_sub : M_set ⊆ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun m : ℕ => m % q = m₀ % q) := by
          intro m hm
          obtain ⟨hmI, hm_dvd⟩ := Finset.mem_filter.mp hm
          exact Finset.mem_filter.mpr
            ⟨hmI, (coprime_and_mod_eq_of_dvd_sub hcop_qa hm_dvd hm₀_dvd).2.2⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hM_sub fun _ _ _ => by positivity).trans
          (hap N q m₀ hN2 hq1 hN_cond)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        have hlog2N : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
        positivity
    have hlog2N_le : Real.log (2 * N) ≤ 2 * Real.log x := by
      have hN_le_x : N ≤ x := div_le_self hx_pos.le (by exact_mod_cast hp₁p₂_pos)
      have h1 : 2 * N ≤ x ^ (2 : ℕ) := by nlinarith
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2
      simpa using h2
    have hlog2N_pow : (Real.log (2 * N)) ^ κ_ap ≤ (2 : ℝ) ^ κ_ap * (Real.log x) ^ κ_ap := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2N_le κ_ap
    calc
      ∑ n ∈ G_pair (p₁, p₂), tauK k n
        ≤ (k : ℝ) ^ 2 * (C_ap * (N / (q : ℝ)) * ((q.divisors.card : ℝ) ^ B_ap) *
            (Real.log (2 * N)) ^ κ_ap) :=
          hmap_sum.trans (mul_le_mul_of_nonneg_left hM_bound (by positivity))
      _ ≤ (k : ℝ) ^ 2 * (C_ap * (N / (q : ℝ)) * ((q.divisors.card : ℝ) ^ B_ap) *
            ((2 : ℝ) ^ κ_ap * (Real.log x) ^ κ_ap)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2N_pow (by positivity))
            (by positivity)
      _ = (k : ℝ) ^ 2 * C_ap * (2 : ℝ) ^ κ_ap * x * (((q.divisors.card : ℝ) ^ B_ap) / (q : ℝ)) *
            (Real.log x) ^ κ_ap * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) := by
          dsimp [N]; rw [Nat.cast_mul]; ring
  let W : ℝ := (k : ℝ) ^ 2 * C_ap * (2 : ℝ) ^ κ_ap * x *
    (((q.divisors.card : ℝ) ^ B_ap) / (q : ℝ)) * (Real.log x) ^ κ_ap
  have hW_nn : 0 ≤ W := by positivity
  have hstep_sum : ∀ ℓ ∈ Finset.range L₀,
      ∑ pp ∈ P ℓ ×ˢ P ℓ, ∑ n ∈ G_pair pp, tauK k n ≤ W * (4 * (stepDelta A_good x) ^ 2) := by
    intro ℓ hℓ
    calc
      ∑ pp ∈ P ℓ ×ˢ P ℓ, ∑ n ∈ G_pair pp, tauK k n
        = ∑ p₁ ∈ P ℓ, ∑ p₂ ∈ P ℓ, ∑ n ∈ G_pair (p₁, p₂), tauK k n := Finset.sum_product ..
      _ ≤ ∑ p₁ ∈ P ℓ, ∑ p₂ ∈ P ℓ, W * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) :=
          Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ =>
            hpair_bound ℓ hℓ p₁ hp₁ p₂ hp₂
      _ = W * (∑ p ∈ P ℓ, (1 / (p : ℝ))) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₂ _ => by ring
      _ ≤ W * (2 * stepDelta A_good x) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hW_nn
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
            (sum_inv_primes_in_step_le hΔ_pos (Real.exp_pos _) hinv_jLo ℓ) 2
      _ = W * (4 * (stepDelta A_good x) ^ 2) := by ring
  have hcomb_rpow : (Real.log x) ^ κ_ap * Real.log x * stepDelta A_good x =
      (Real.log x) ^ ((κ_ap : ℝ) + 1 - A_good) := by
    unfold stepDelta
    calc
      (Real.log x) ^ κ_ap * Real.log x * (Real.log x) ^ (-A_good)
        = (Real.log x) ^ (κ_ap : ℝ) * (Real.log x) ^ (1 : ℝ) * (Real.log x) ^ (-A_good) := by
          rw [Real.rpow_natCast, Real.rpow_one]
      _ = (Real.log x) ^ ((κ_ap : ℝ) + 1) * (Real.log x) ^ (-A_good) := by
          rw [← Real.rpow_add hlog_pos]
      _ = (Real.log x) ^ ((κ_ap : ℝ) + 1 - A_good) := by
          rw [← Real.rpow_add hlog_pos, sub_eq_add_neg]
  calc
    ∑ n ∈ F, tauK k n
      ≤ ∑ n ∈ (Finset.range L₀).biUnion (fun ℓ => (P ℓ ×ˢ P ℓ).biUnion G_pair), tauK k n :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => tauK_nonneg _ _
    _ ≤ ∑ ℓ ∈ Finset.range L₀, ∑ n ∈ (P ℓ ×ˢ P ℓ).biUnion G_pair, tauK k n :=
        sum_biUnion_le_nonneg _ _ _ fun _ _ _ _ => tauK_nonneg _ _
    _ ≤ ∑ ℓ ∈ Finset.range L₀, ∑ pp ∈ P ℓ ×ˢ P ℓ, ∑ n ∈ G_pair pp, tauK k n :=
        Finset.sum_le_sum fun _ _ => sum_biUnion_le_nonneg _ _ _ fun _ _ _ _ => tauK_nonneg _ _
    _ ≤ ∑ _ℓ ∈ Finset.range L₀, (W * (4 * (stepDelta A_good x) ^ 2)) :=
        Finset.sum_le_sum hstep_sum
    _ = ((L₀ : ℕ) : ℝ) * (W * (4 * (stepDelta A_good x) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (3 * Real.log x / stepDelta A_good x) * (W * (4 * (stepDelta A_good x) ^ 2)) :=
        mul_le_mul_of_nonneg_right hL_hi (by positivity)
    _ = C_2 * x * (((q.divisors.card : ℝ) ^ B_ap) / (q : ℝ)) *
          ((Real.log x) ^ κ_ap * Real.log x * stepDelta A_good x) := by
        dsimp [C_2, W]; field_simp [hΔ_pos.ne']; ring
    _ = C_2 * x * (((q.divisors.card : ℝ) ^ B_ap) / (q : ℝ)) *
          (Real.log x) ^ ((κ_ap : ℝ) + 1 - A_good) := by rw [hcomb_rpow]

theorem trivialS_tauK_bound (k : ℕ) (δ : ℝ)
    (hk : 1 ≤ k) (hδ0 : 0 < δ) (hδ1 : δ < 1 / (20 * (k : ℝ))) :
    ∃ (A_good : ℝ) (C X₀ : ℝ), 2 ≤ A_good ∧ 0 < C ∧ 12 ≤ X₀ ∧
    ∀ (x Q : ℝ) (a : ℤ),
      X₀ ≤ x → 1 ≤ Q → Q ≤ x ^ ((17 : ℝ) / 33) →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      ∑ q ∈ compSet Q a,
        ((∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ n ∉ goodSet δ A_good x), tauK k n) +
         (1 / (Nat.totient q : ℝ)) *
          (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n : ℕ => Nat.Coprime n q ∧ n ∉ goodSet δ A_good x), tauK k n)) ≤
        C * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by
  classical
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδ20 : δ < 1 / 20 := by
    have h1 : 1 / (20 * (k : ℝ)) ≤ 1 / 20 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  obtain ⟨C_ap, κ_ap, B_ap, hC_ap, hap⟩ := FouvryRadziwillComp.sum_tau_pow_ap_simple k hk
  obtain ⟨C_q, κ_q, hC_q, hsum_q⟩ := FouvryRadziwillComp.sum_tau_pow_div_self_Icc_le B_ap
  obtain ⟨C_φ, hC_φ, hsum_φ⟩ := FouvryRadziwillComp.sum_inv_totient_Icc_le
  let A_good : ℝ := (κ_ap + κ_q : ℝ) + 4
  have hA_good : 2 ≤ A_good := by
    have hnn : (0 : ℝ) ≤ (κ_ap + κ_q : ℝ) := by positivity
    dsimp [A_good]; linarith only [hnn]
  obtain ⟨X_end, hX_end_ge, hend⟩ := endpt_bounds hδ0 hδ20 hA_good
  obtain ⟨C_1A, X_1A, hC_1A, hX_1A, h1A⟩ := badCase1A_single_q k δ hk hδ0 hδ1
  obtain ⟨C_1B, X_1B, hC_1B, hX_1B, h1B_sq⟩ := badCase1B_sq_sum k δ hk hδ0 hδ1
  obtain ⟨C_1B_ap, X_1B_ap, hC_1B_ap, hX_1B_ap, h1B_ap⟩ := badCase1B_ap_sum k δ hk hδ0 hδ1
  obtain ⟨C_2, X_2, hC_2, hX_2, h2⟩ :=
    badCase2_single_q k δ A_good C_ap κ_ap B_ap hk hδ0 hδ1 hA_good hC_ap hap
  let X₀ : ℝ := max X_end (max X_1A (max X_1B (max X_1B_ap X_2)))
  let C : ℝ := C_1A * C_φ + C_1B_ap + C_2 * C_q * (2 : ℝ) ^ κ_q +
    C_φ * (C_1A + C_1B + C_2)
  have hX₀_12 : 12 ≤ X₀ := by
    have h1 : X_end ≤ X₀ := le_max_left _ _
    linarith only [hX_end_ge, h1]
  refine ⟨A_good, C, X₀, hA_good, by positivity, hX₀_12, ?_⟩
  intro x Q a hx hQ1 hQ_le ha1 ha_le
  have hx_end : X_end ≤ x := (le_max_left _ _).trans hx
  have hx_1A : X_1A ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_1B : X_1B ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx_1B_ap : X_1B_ap ≤ x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hx
  have hx_2 : X_2 ≤ x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hx
  have hx_big : 4200000 ≤ x := hX_end_ge.trans hx_end
  have hx_pos : 0 < x := by linarith only [hx_big]
  obtain ⟨hlog4, _, _, _, _, _, _, hend_lo, _, _⟩ := hend x hx_end
  have hlog_ge1 : 1 ≤ Real.log x := by linarith only [hlog4]
  have hlog_pos : 0 < Real.log x := by linarith only [hlog4]
  have hcomp_sub : compSet Q a ⊆ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q) := by
    intro q hq
    unfold compSet at hq
    obtain ⟨hqI, hq1, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqI, hq1⟩
  have hsum_φ_comp : ∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ)) ≤ C_φ :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcomp_sub fun _ _ _ => by positivity).trans (hsum_φ Q hQ1)
  have hsum_q_comp : ∑ q ∈ compSet Q a, ((q.divisors.card : ℝ) ^ B_ap / (q : ℝ)) ≤
      C_q * (2 : ℝ) ^ κ_q * (Real.log x) ^ (κ_q : ℝ) := by
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hcomp_sub
      (f := fun q : ℕ => (q.divisors.card : ℝ) ^ B_ap / (q : ℝ))
      (fun _ _ _ => by positivity)).trans (hsum_q Q hQ1)
    have h4Q_le : 4 * Q ≤ x ^ (2 : ℕ) := by
      have hQ_le_x : Q ≤ x := hQ_le.trans (by
        calc
          x ^ ((17 : ℝ) / 33) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_big]) (by norm_num)
          _ = x := Real.rpow_one x)
      nlinarith only [hx_big, hQ_le_x]
    have hlog4Q : Real.log (4 * Q) ≤ 2 * Real.log x := by
      have h := Real.log_le_log (by linarith only [hQ1]) h4Q_le
      rw [Real.log_pow] at h
      simpa using h
    have hpow := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hQ1])) hlog4Q κ_q
    rw [mul_pow, ← Real.rpow_natCast (Real.log x) κ_q] at hpow
    calc
      ∑ q ∈ compSet Q a, ((q.divisors.card : ℝ) ^ B_ap / (q : ℝ))
        ≤ C_q * (Real.log (4 * Q)) ^ κ_q := h1
      _ ≤ C_q * ((2 : ℝ) ^ κ_q * (Real.log x) ^ (κ_q : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow hC_q.le
      _ = C_q * (2 : ℝ) ^ κ_q * (Real.log x) ^ (κ_q : ℝ) := by ring
  have hnot_good_cases : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, n ∉ goodSet δ A_good x →
      (¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
        (smoothPart ⌊jLo δ x⌋₊ n : ℝ) ≤ x ^ ((1 : ℝ) / 5)) ∨
      (¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
        x ^ ((1 : ℝ) / 5) < (smoothPart ⌊jLo δ x⌋₊ n : ℝ)) ∨
      (∃ ℓ ∈ Finset.range (numIntervals δ A_good x),
        hasTwoPrimesInStep (endpt δ A_good x ℓ) (endpt δ A_good x (ℓ + 1)) n) := by
    intro n hnI hng
    unfold goodSet at hng
    simp only [Finset.mem_filter, hnI, true_and, not_and_or, not_forall, not_not] at hng
    rcases hng with hno_p | ⟨ℓ, hℓ, htwo⟩
    · have hno_hi : ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n := by
        rintro ⟨p, hp, hpn, hlo, hhi⟩
        exact hno_p ⟨p, hp, hpn, hlo, hhi.trans hend_lo⟩
      rcases le_or_gt (smoothPart ⌊jLo δ x⌋₊ n : ℝ) (x ^ ((1 : ℝ) / 5)) with hle | hgt
      · exact Or.inl ⟨hno_hi, hle⟩
      · exact Or.inr (Or.inl ⟨hno_hi, hgt⟩)
    · exact Or.inr (Or.inr ⟨ℓ, hℓ, htwo⟩)
  have hexp_1A : (Real.log x) ^ (-(1 : ℝ) + δ * (k : ℝ)) ≤
      (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by nlinarith only [hδ0, hk1R])
  have hexp_m3 : (Real.log x) ^ (-(3 : ℝ)) ≤ (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by nlinarith only [hδ0, hk1R])
  have hexp_m10 : (Real.log x) ^ (-(10 : ℝ)) ≤ (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by nlinarith only [hδ0, hk1R])
  have hq_props : ∀ q ∈ compSet Q a,
      1 ≤ q ∧ (q : ℝ) ≤ 2 * x ^ ((17 : ℝ) / 33) ∧ Nat.Coprime q a.natAbs := by
    intro q hq
    unfold compSet at hq
    obtain ⟨hqI, hq1, hqcop⟩ := Finset.mem_filter.mp hq
    have hq_le_2Q : (q : ℝ) ≤ 2 * Q :=
      (Nat.le_floor_iff (by linarith only [hQ1])).mp (Finset.mem_Icc.mp hqI).2
    exact ⟨hq1, hq_le_2Q.trans (by linarith only [hQ_le]), hqcop⟩
  have hAP_total : ∑ q ∈ compSet Q a,
      ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ n ∉ goodSet δ A_good x), tauK k n ≤
      (C_1A * C_φ + C_1B_ap + C_2 * C_q * (2 : ℝ) ^ κ_q) * x *
        (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by
    have hsplit_q : ∀ q ∈ compSet Q a,
        ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ n ∉ goodSet δ A_good x), tauK k n ≤
          (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
              (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
                (smoothPart ⌊jLo δ x⌋₊ n : ℝ) ≤ x ^ ((1 : ℝ) / 5)), tauK k n) +
          (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
              (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
                x ^ ((1 : ℝ) / 5) < (smoothPart ⌊jLo δ x⌋₊ n : ℝ)), tauK k n) +
          (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
              (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧
                ∃ ℓ ∈ Finset.range (numIntervals δ A_good x),
                  hasTwoPrimesInStep (endpt δ A_good x ℓ) (endpt δ A_good x (ℓ + 1)) n),
            tauK k n) := by
      intro q _
      let S1 := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
        (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
          (smoothPart ⌊jLo δ x⌋₊ n : ℝ) ≤ x ^ ((1 : ℝ) / 5))
      let S2 := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
        (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
          x ^ ((1 : ℝ) / 5) < (smoothPart ⌊jLo δ x⌋₊ n : ℝ))
      let S3 := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
        (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧
          ∃ ℓ ∈ Finset.range (numIntervals δ A_good x),
            hasTwoPrimesInStep (endpt δ A_good x ℓ) (endpt δ A_good x (ℓ + 1)) n)
      have hsub : (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ n ∉ goodSet δ A_good x) ⊆ (S1 ∪ S2) ∪ S3 := by
        intro n hn
        obtain ⟨hnI, hnq, hng⟩ := Finset.mem_filter.mp hn
        rcases hnot_good_cases n hnI hng with h1 | h2 | h3
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hnI, hnq, h1.1, h1.2⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hnI, hnq, h2.1, h2.2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, hnq, h3⟩)
      have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun n => tauK k n) (fun _ _ _ => tauK_nonneg _ _)
      have hle2 := sum_union_le_nonneg (S1 ∪ S2) S3 (fun n => tauK k n) (fun _ _ => tauK_nonneg _ _)
      have hle3 := sum_union_le_nonneg S1 S2 (fun n => tauK k n) (fun _ _ => tauK_nonneg _ _)
      linarith only [hle1, hle2, hle3]
    have hAP_1A : ∑ q ∈ compSet Q a,
        ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
              (smoothPart ⌊jLo δ x⌋₊ n : ℝ) ≤ x ^ ((1 : ℝ) / 5)), tauK k n ≤
        C_1A * C_φ * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by
      calc
        ∑ q ∈ compSet Q a,
            ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧
                  ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
                  (smoothPart ⌊jLo δ x⌋₊ n : ℝ) ≤ x ^ ((1 : ℝ) / 5)), tauK k n
          ≤ ∑ q ∈ compSet Q a,
              C_1A * (x / (Nat.totient q : ℝ)) * (Real.log x) ^ (-(1 : ℝ) + δ * (k : ℝ)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            obtain ⟨hq1, hq_le, hqcop⟩ := hq_props q hq
            exact h1A x q a hx_1A hq1 hq_le hqcop
        _ = C_1A * x * (Real.log x) ^ (-(1 : ℝ) + δ * (k : ℝ)) *
              ∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
        _ ≤ C_1A * x * (Real.log x) ^ (-(1 : ℝ) + δ * (k : ℝ)) * C_φ :=
            mul_le_mul_of_nonneg_left hsum_φ_comp (by positivity)
        _ ≤ C_1A * C_φ * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hexp_1A (by positivity : 0 ≤ C_1A * C_φ * x)
            have h2 : C_1A * x * (Real.log x) ^ (-(1 : ℝ) + δ * (k : ℝ)) * C_φ =
                C_1A * C_φ * x * (Real.log x) ^ (-(1 : ℝ) + δ * (k : ℝ)) := by ring
            linarith only [h1, h2]
    have hAP_1B : ∑ q ∈ compSet Q a,
        ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
              x ^ ((1 : ℝ) / 5) < (smoothPart ⌊jLo δ x⌋₊ n : ℝ)), tauK k n ≤
        C_1B_ap * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) :=
      (h1B_ap x Q a hx_1B_ap hQ1 ha1 ha_le).trans
        (mul_le_mul_of_nonneg_left hexp_m3 (by positivity))
    have hAP_2 : ∑ q ∈ compSet Q a,
        ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧
              ∃ ℓ ∈ Finset.range (numIntervals δ A_good x),
                hasTwoPrimesInStep (endpt δ A_good x ℓ) (endpt δ A_good x (ℓ + 1)) n),
          tauK k n ≤
        C_2 * C_q * (2 : ℝ) ^ κ_q * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by
      have hexp_2 : (Real.log x) ^ ((κ_ap : ℝ) + 1 - A_good) * (Real.log x) ^ (κ_q : ℝ) =
          (Real.log x) ^ (-(3 : ℝ)) := by
        rw [← Real.rpow_add hlog_pos]
        congr 1; dsimp [A_good]; ring
      calc
        ∑ q ∈ compSet Q a,
            ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧
                  ∃ ℓ ∈ Finset.range (numIntervals δ A_good x),
                    hasTwoPrimesInStep (endpt δ A_good x ℓ) (endpt δ A_good x (ℓ + 1)) n),
              tauK k n
          ≤ ∑ q ∈ compSet Q a,
              C_2 * x * (((q.divisors.card : ℝ) ^ B_ap) / (q : ℝ)) *
                (Real.log x) ^ ((κ_ap : ℝ) + 1 - A_good) := by
            refine Finset.sum_le_sum fun q hq => ?_
            obtain ⟨hq1, hq_le, hqcop⟩ := hq_props q hq
            exact h2 x q a hx_2 hq1 hq_le hqcop
        _ = C_2 * x * (Real.log x) ^ ((κ_ap : ℝ) + 1 - A_good) *
              ∑ q ∈ compSet Q a, ((q.divisors.card : ℝ) ^ B_ap / (q : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
        _ ≤ C_2 * x * (Real.log x) ^ ((κ_ap : ℝ) + 1 - A_good) *
              (C_q * (2 : ℝ) ^ κ_q * (Real.log x) ^ (κ_q : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_q_comp (by positivity)
        _ = C_2 * C_q * (2 : ℝ) ^ κ_q * x * (Real.log x) ^ (-(3 : ℝ)) := by
            calc
              C_2 * x * (Real.log x) ^ ((κ_ap : ℝ) + 1 - A_good) *
                  (C_q * (2 : ℝ) ^ κ_q * (Real.log x) ^ (κ_q : ℝ))
                = C_2 * C_q * (2 : ℝ) ^ κ_q * x *
                    ((Real.log x) ^ ((κ_ap : ℝ) + 1 - A_good) * (Real.log x) ^ (κ_q : ℝ)) := by ring
              _ = C_2 * C_q * (2 : ℝ) ^ κ_q * x * (Real.log x) ^ (-(3 : ℝ)) := by rw [hexp_2]
        _ ≤ C_2 * C_q * (2 : ℝ) ^ κ_q * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_m3 (by positivity)
    calc
      ∑ q ∈ compSet Q a,
          ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
              (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ n ∉ goodSet δ A_good x), tauK k n
        ≤ ∑ q ∈ compSet Q a,
            ((∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
                  (smoothPart ⌊jLo δ x⌋₊ n : ℝ) ≤ x ^ ((1 : ℝ) / 5)), tauK k n) +
             (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
                  x ^ ((1 : ℝ) / 5) < (smoothPart ⌊jLo δ x⌋₊ n : ℝ)), tauK k n) +
             (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧
                  ∃ ℓ ∈ Finset.range (numIntervals δ A_good x),
                    hasTwoPrimesInStep (endpt δ A_good x ℓ) (endpt δ A_good x (ℓ + 1)) n),
              tauK k n)) := Finset.sum_le_sum hsplit_q
      _ = (∑ q ∈ compSet Q a,
            ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
                  (smoothPart ⌊jLo δ x⌋₊ n : ℝ) ≤ x ^ ((1 : ℝ) / 5)), tauK k n) +
          (∑ q ∈ compSet Q a,
            ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
                  x ^ ((1 : ℝ) / 5) < (smoothPart ⌊jLo δ x⌋₊ n : ℝ)), tauK k n) +
          (∑ q ∈ compSet Q a,
            ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a)) ∧
                  ∃ ℓ ∈ Finset.range (numIntervals δ A_good x),
                    hasTwoPrimesInStep (endpt δ A_good x ℓ) (endpt δ A_good x (ℓ + 1)) n),
              tauK k n) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ (C_1A * C_φ + C_1B_ap + C_2 * C_q * (2 : ℝ) ^ κ_q) * x *
            (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by
          have hsum3 : C_1A * C_φ * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) +
              C_1B_ap * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) +
              C_2 * C_q * (2 : ℝ) ^ κ_q * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) =
              (C_1A * C_φ + C_1B_ap + C_2 * C_q * (2 : ℝ) ^ κ_q) * x *
                (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by ring
          linarith only [hAP_1A, hAP_1B, hAP_2, hsum3]
  have h1_le_2x : (1 : ℝ) ≤ 2 * x ^ ((17 : ℝ) / 33) := by
    have h1 : (1 : ℝ) ≤ x ^ ((17 : ℝ) / 33) :=
      Real.one_le_rpow (by linarith only [hx_big]) (by norm_num)
    linarith only [h1]
  have hcop_all : ∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
      (fun n : ℕ => n ∉ goodSet δ A_good x), tauK k n ≤
      (C_1A + C_1B + C_2) * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by
    let S1 := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
      (fun n : ℕ => (((1 : ℕ) : ℤ) ∣ ((n : ℤ) - 0)) ∧ ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
        (smoothPart ⌊jLo δ x⌋₊ n : ℝ) ≤ x ^ ((1 : ℝ) / 5))
    let S2 := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
      (fun n : ℕ => ¬ hasPrimeInRange (jLo δ x) (jHi δ x) n ∧
        x ^ ((1 : ℝ) / 5) < (smoothPart ⌊jLo δ x⌋₊ n : ℝ))
    let S3 := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
      (fun n : ℕ => (((1 : ℕ) : ℤ) ∣ ((n : ℤ) - 0)) ∧
        ∃ ℓ ∈ Finset.range (numIntervals δ A_good x),
          hasTwoPrimesInStep (endpt δ A_good x ℓ) (endpt δ A_good x (ℓ + 1)) n)
    have hsub : (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n : ℕ => n ∉ goodSet δ A_good x) ⊆
        (S1 ∪ S2) ∪ S3 := by
      intro n hn
      obtain ⟨hnI, hng⟩ := Finset.mem_filter.mp hn
      rcases hnot_good_cases n hnI hng with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hnI, one_dvd _, h1.1, h1.2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hnI, h2.1, h2.2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, one_dvd _, h3⟩)
    have hS1 : ∑ n ∈ S1, tauK k n ≤ C_1A * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by
      have h := h1A x 1 0 hx_1A le_rfl h1_le_2x (Nat.coprime_one_left _)
      simp only [Nat.totient_one, Nat.cast_one, div_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left hexp_1A (by positivity))
    have hS2 : ∑ n ∈ S2, tauK k n ≤ C_1B * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by
      have hle : ∑ n ∈ S2, tauK k n ≤ ∑ n ∈ S2, (tauK k n) ^ 2 :=
        Finset.sum_le_sum fun n _ => tauK_le_sq k n
      exact (hle.trans (h1B_sq x hx_1B)).trans (mul_le_mul_of_nonneg_left hexp_m10 (by positivity))
    have hS3 : ∑ n ∈ S3, tauK k n ≤ C_2 * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by
      have h := h2 x 1 0 hx_2 le_rfl h1_le_2x (Nat.coprime_one_left _)
      simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, one_pow, div_one,
        mul_one] at h
      have hexp3 : (Real.log x) ^ ((κ_ap : ℝ) + 1 - A_good) ≤
          (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hlog_ge1 ?_
        dsimp [A_good]
        have hkq_nn : (0 : ℝ) ≤ (κ_q : ℝ) := Nat.cast_nonneg κ_q
        nlinarith only [hδ0, hk1R, hkq_nn]
      exact h.trans (mul_le_mul_of_nonneg_left hexp3 (by positivity))
    have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun n => tauK k n) (fun _ _ _ => tauK_nonneg _ _)
    have hle2 := sum_union_le_nonneg (S1 ∪ S2) S3 (fun n => tauK k n) (fun _ _ => tauK_nonneg _ _)
    have hle3 := sum_union_le_nonneg S1 S2 (fun n => tauK k n) (fun _ _ => tauK_nonneg _ _)
    have hsum3 : C_1A * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) +
        C_1B * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) +
        C_2 * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) =
        (C_1A + C_1B + C_2) * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by ring
    linarith only [hle1, hle2, hle3, hS1, hS2, hS3, hsum3]
  have hCop_total : ∑ q ∈ compSet Q a,
      (1 / (Nat.totient q : ℝ)) *
        (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
          (fun n : ℕ => Nat.Coprime n q ∧ n ∉ goodSet δ A_good x), tauK k n) ≤
      C_φ * (C_1A + C_1B + C_2) * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by
    calc
      ∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ)) *
          (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n : ℕ => Nat.Coprime n q ∧ n ∉ goodSet δ A_good x), tauK k n)
        ≤ ∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ)) *
            (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
              (fun n : ℕ => n ∉ goodSet δ A_good x), tauK k n) := by
          refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => tauK_nonneg _ _
          intro n hn
          obtain ⟨hnI, _, hng⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr ⟨hnI, hng⟩
      _ = (∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ))) *
            (∑ n ∈ (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
              (fun n : ℕ => n ∉ goodSet δ A_good x), tauK k n) := by rw [← Finset.sum_mul]
      _ ≤ C_φ * ((C_1A + C_1B + C_2) * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ))) :=
          mul_le_mul hsum_φ_comp hcop_all (Finset.sum_nonneg fun _ _ => tauK_nonneg _ _) hC_φ.le
      _ = C_φ * (C_1A + C_1B + C_2) * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by ring
  rw [Finset.sum_add_distrib]
  have hsum_C : (C_1A * C_φ + C_1B_ap + C_2 * C_q * (2 : ℝ) ^ κ_q) * x *
      (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) +
      C_φ * (C_1A + C_1B + C_2) * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) =
      C * x * (Real.log x) ^ (-(1 : ℝ) + 2 * δ * (k : ℝ)) := by
    dsimp [C]; ring
  linarith only [hAP_total, hCop_total, hsum_C]

end FouvryRadziwillDiv
