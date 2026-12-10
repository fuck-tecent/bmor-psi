import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcTargetCor19OneMultiplier.GeneralComparison

namespace GoldbachCor19

open Classical Finset Filter ArithmeticFunction KcThm26

noncomputable section

private lemma sum_union_le_nn {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_nn {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hau]
    exact (sum_union_le_nn hf).trans (add_le_add le_rfl ih)

private lemma psi_sub_theta_nat {X : ℕ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, (vonMangoldt n - if n.Prime then Real.log (n : ℝ) else 0) ≤
      2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hsub : Finset.Icc 0 X = insert 0 (Finset.Icc 1 X) := by
    ext n; simp only [mem_insert, mem_Icc]; omega
  rw [show (∑ n ∈ Finset.Icc 1 X, (vonMangoldt n - if n.Prime then Real.log (n : ℝ) else 0)) =
      ∑ n ∈ Finset.Icc 0 X, (vonMangoldt n - if n.Prime then Real.log (n : ℝ) else 0) by
    rw [hsub, sum_insert (by simp)]; simp]
  have heq : ∑ n ∈ Finset.Icc 0 X, (vonMangoldt n - if n.Prime then Real.log (n : ℝ) else 0) =
      Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) := by
    simp only [sum_sub_distrib, Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
      Nat.floor_natCast, ← sum_filter]
  rw [heq]
  exact Chebyshev.psi_sub_theta_le (show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX)

private lemma prime_ap_dyadic_recip_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ (m c U : ℕ), 1 ≤ m → Nat.Coprime c m → 2 ≤ U →
      16 * (C + 1) * (m : ℝ) * (Real.log (4 * (m : ℝ) * (U : ℝ))) ^ 2 ≤ Real.sqrt (U : ℝ) →
      1 / (4 * (m : ℝ) * Real.log (2 * (U : ℝ))) ≤
        ∑ p ∈ (Finset.Ioc U (2 * U)).filter (fun p => p.Prime ∧ Nat.mod p m = Nat.mod c m),
          (1 : ℝ) / (p : ℝ) := by
  obtain ⟨C, hC, hgrh⟩ := Conjectures.Goldbach.GrhProgressionError
    (fun Q _ χ s h0 h1 hz => LFunction_eq_zero_re Q χ s h0 h1 hz)
  refine ⟨C, hC, fun m c U hm hcop hU hbig => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hU2 : (2 : ℝ) ≤ U := by exact_mod_cast hU
  have hmpos : (0 : ℝ) < m := by linarith
  have hUpos : (0 : ℝ) < U := by linarith
  let P (k : ℕ) : Prop := Nat.mod k m = Nat.mod c m
  have h1 := abs_le.mp (show |(∑ k ∈ (Finset.range (2 * U + 1)).filter P, vonMangoldt k) -
      ((2 * U : ℕ) : ℝ) / (Nat.totient m : ℝ)| ≤
      C * Real.sqrt ((2 * U : ℕ) : ℝ) * (Real.log (2 * (m : ℝ) * ((2 * U : ℕ) : ℝ))) ^ 2 by
    convert hgrh m c (2 * U) (by omega) hcop (by omega))
  have h2 := abs_le.mp (show |(∑ k ∈ (Finset.range (U + 1)).filter P, vonMangoldt k) -
      (U : ℝ) / (Nat.totient m : ℝ)| ≤
      C * Real.sqrt (U : ℝ) * (Real.log (2 * (m : ℝ) * (U : ℝ))) ^ 2 by
    convert hgrh m c U (by omega) hcop hU)
  have hsplit : Finset.range (2 * U + 1) = Finset.range (U + 1) ∪ Finset.Ioc U (2 * U) := by
    ext k; simp only [mem_range, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (Finset.range (U + 1)) (Finset.Ioc U (2 * U)) := by
    rw [disjoint_left]; intro k hk1 hk2; simp only [mem_range, mem_Ioc] at hk1 hk2; omega
  have hpsi_diff :
      ∑ k ∈ (Finset.Ioc U (2 * U)).filter P, vonMangoldt k =
      (∑ k ∈ (Finset.range (2 * U + 1)).filter P, vonMangoldt k) -
      (∑ k ∈ (Finset.range (U + 1)).filter P, vonMangoldt k) := by
    rw [hsplit, filter_union, sum_union (disjoint_filter_filter hdisj)]; ring
  have hlog2U_pos : 0 < Real.log (2 * (U : ℝ)) := Real.log_pos (by linarith)
  have hlog4_ge1 : 1 ≤ Real.log (4 * (m : ℝ) * (U : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  have hlog_mono1 : Real.log (2 * (m : ℝ) * (U : ℝ)) ≤ Real.log (4 * (m : ℝ) * (U : ℝ)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlog_mono2 : Real.log (2 * (U : ℝ)) ≤ Real.log (4 * (m : ℝ) * (U : ℝ)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlog_mono3 : Real.log (2 * (U : ℝ)) ≤ (Real.log (4 * (m : ℝ) * (U : ℝ))) ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (2 * (U : ℝ)) ≤ 2 * Real.sqrt (U : ℝ) := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hUpos.le]; linarith
  have hphi_le : (Nat.totient m : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
  have hphi_pos : 0 < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hmain_ge : (U : ℝ) / (m : ℝ) ≤ ((2 * U : ℕ) : ℝ) / (Nat.totient m : ℝ) - (U : ℝ) / (Nat.totient m : ℝ) := by
    push_cast
    rw [show 2 * (U : ℝ) / (Nat.totient m : ℝ) - (U : ℝ) / (Nat.totient m : ℝ) = (U : ℝ) / (Nat.totient m : ℝ) by ring]
    exact div_le_div_of_nonneg_left hUpos.le hphi_pos hphi_le
  have herr_grh : C * Real.sqrt ((2 * U : ℕ) : ℝ) * (Real.log (2 * (m : ℝ) * ((2 * U : ℕ) : ℝ))) ^ 2 +
      C * Real.sqrt (U : ℝ) * (Real.log (2 * (m : ℝ) * (U : ℝ))) ^ 2 ≤
      4 * C * Real.sqrt (U : ℝ) * (Real.log (4 * (m : ℝ) * (U : ℝ))) ^ 2 := by
    have hlogeq : 2 * (m : ℝ) * ((2 * U : ℕ) : ℝ) = 4 * (m : ℝ) * (U : ℝ) := by push_cast; ring
    have hc2 : (Real.log (2 * (m : ℝ) * (U : ℝ))) ^ 2 ≤ (Real.log (4 * (m : ℝ) * (U : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) hlog_mono1 2
    rw [hlogeq, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left hsqrt_le hC.le, mul_nonneg (Real.sqrt_nonneg (U : ℝ)) hC.le,
      sq_nonneg (Real.log (4 * (m : ℝ) * (U : ℝ)))]
  have hpsi_lo : (U : ℝ) / (m : ℝ) - 4 * C * Real.sqrt (U : ℝ) * (Real.log (4 * (m : ℝ) * (U : ℝ))) ^ 2 ≤
      ∑ k ∈ (Finset.Ioc U (2 * U)).filter P, vonMangoldt k := by
    have ha : ((2 * U : ℕ) : ℝ) / (Nat.totient m : ℝ) -
        C * Real.sqrt ((2 * U : ℕ) : ℝ) * (Real.log (2 * (m : ℝ) * ((2 * U : ℕ) : ℝ))) ^ 2 ≤
        ∑ k ∈ (Finset.range (2 * U + 1)).filter P, vonMangoldt k := by linarith [h1.1]
    have hb : ∑ k ∈ (Finset.range (U + 1)).filter P, vonMangoldt k ≤
        (U : ℝ) / (Nat.totient m : ℝ) + C * Real.sqrt (U : ℝ) * (Real.log (2 * (m : ℝ) * (U : ℝ))) ^ 2 := by
      linarith [h2.2]
    linarith [hpsi_diff, hmain_ge, herr_grh]
  have hpp : ∑ k ∈ (Finset.Ioc U (2 * U)).filter P,
      (vonMangoldt k - if k.Prime then Real.log (k : ℝ) else 0) ≤
      4 * Real.sqrt (U : ℝ) * (Real.log (4 * (m : ℝ) * (U : ℝ))) ^ 2 := by
    have hnn : ∀ k : ℕ, 0 ≤ vonMangoldt k - if k.Prime then Real.log (k : ℝ) else 0 := fun k => by
      by_cases hp : k.Prime <;> simp [hp, vonMangoldt_apply_prime, vonMangoldt_nonneg]
    have hsub : (Finset.Ioc U (2 * U)).filter P ⊆ Finset.Icc 1 (2 * U) := fun k hk => by
      have := mem_Ioc.mp (mem_filter.mp hk).1; exact mem_Icc.mpr ⟨by omega, this.2⟩
    have hst := (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn k).trans (psi_sub_theta_nat (show 1 ≤ 2 * U by omega))
    rw [Nat.cast_mul, Nat.cast_ofNat] at hst
    exact hst.trans (by nlinarith [hsqrt_le, hlog_mono3, Real.sqrt_nonneg (U : ℝ)])
  have htheta_eq : ∑ k ∈ (Finset.Ioc U (2 * U)).filter (fun p => p.Prime ∧ P p), Real.log (k : ℝ) =
      ∑ k ∈ (Finset.Ioc U (2 * U)).filter P, (if k.Prime then Real.log (k : ℝ) else 0) := by
    rw [← sum_filter, filter_filter]
    exact sum_congr (by ext k; simp only [mem_filter]; tauto) (fun _ _ => rfl)
  have hsmall : 4 * (C + 1) * Real.sqrt (U : ℝ) * (Real.log (4 * (m : ℝ) * (U : ℝ))) ^ 2 ≤ (U : ℝ) / (2 * (m : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq := mul_le_mul_of_nonneg_right hbig (Real.sqrt_nonneg (U : ℝ))
    rw [Real.mul_self_sqrt hUpos.le] at hsq
    linarith
  have htheta_lo : (U : ℝ) / (2 * (m : ℝ)) ≤
      ∑ k ∈ (Finset.Ioc U (2 * U)).filter (fun p => p.Prime ∧ P p), Real.log (k : ℝ) := by
    rw [htheta_eq]
    have hsub_eq := sum_sub_distrib (s := (Finset.Ioc U (2 * U)).filter P)
      (f := vonMangoldt) (g := fun k => if k.Prime then Real.log (k : ℝ) else 0)
    have : (U : ℝ) / (m : ℝ) = 2 * ((U : ℝ) / (2 * (m : ℝ))) := by ring
    linarith
  have hrecip : ∑ p ∈ (Finset.Ioc U (2 * U)).filter (fun p => p.Prime ∧ P p), Real.log (p : ℝ) ≤
      (2 * (U : ℝ) * Real.log (2 * (U : ℝ))) *
        ∑ p ∈ (Finset.Ioc U (2 * U)).filter (fun p => p.Prime ∧ P p), (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hI := mem_Ioc.mp (mem_filter.mp hp).1
    have hppos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hp2U : (p : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast hI.2
    have hlogp : Real.log (p : ℝ) ≤ Real.log (2 * (U : ℝ)) := Real.log_le_log hppos hp2U
    have hratio : (1 : ℝ) ≤ 2 * (U : ℝ) / (p : ℝ) := (one_le_div hppos).mpr hp2U
    calc Real.log (p : ℝ) ≤ 1 * Real.log (2 * (U : ℝ)) := by linarith
      _ ≤ (2 * (U : ℝ) / (p : ℝ)) * Real.log (2 * (U : ℝ)) := mul_le_mul_of_nonneg_right hratio hlog2U_pos.le
      _ = 2 * (U : ℝ) * Real.log (2 * (U : ℝ)) * ((1 : ℝ) / (p : ℝ)) := by ring
  rw [div_le_iff₀ (by positivity)]
  nlinarith [div_mul_cancel₀ (U : ℝ) (show 2 * (m : ℝ) ≠ 0 by positivity)]

private lemma primeFactors_card_le_four_log {N : ℕ} (hN : 2 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 4 * Real.log (N : ℝ) := by
  have h2pow : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have hlog : (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity) (by exact_mod_cast h2pow : ((2 : ℝ) ^ N.primeFactors.card) ≤ (N : ℝ))
    rwa [Real.log_pow] at h
  have hl2 : (1 / 4 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) N.primeFactors.card]

private lemma inv_mod_exists {m a' b : ℕ} (hm : 1 ≤ m) (ha : Nat.Coprime a' m) (hb : Nat.Coprime b m) :
    ∃ c : ℕ, Nat.Coprime c m ∧ ∀ p : ℕ, Nat.mod p m = Nat.mod c m → Nat.mod (a' * p) m = Nat.mod b m := by
  haveI : NeZero m := ⟨by omega⟩
  let u : (ZMod m)ˣ := ((ZMod.isUnit_iff_coprime b m).mpr hb).unit *
    (((ZMod.isUnit_iff_coprime a' m).mpr ha).unit)⁻¹
  refine ⟨ZMod.val (u : ZMod m), (ZMod.isUnit_iff_coprime _ m).mp (by simpa [ZMod.natCast_zmod_val] using u.isUnit), ?_⟩
  intro p hp
  have hpeq : (p : ZMod m) = (u : ZMod m) := by
    rw [← ZMod.natCast_zmod_val (u : ZMod m)]
    exact (ZMod.natCast_eq_natCast_iff' p (ZMod.val (u : ZMod m)) m).mpr hp
  have hmul : ((a' * p : ℕ) : ZMod m) = (b : ZMod m) := by
    push_cast
    rw [hpeq]
    simp only [u, Units.val_mul, IsUnit.unit_spec]
    have ha_unit := ((ZMod.isUnit_iff_coprime a' m).mpr ha).unit_spec
    set ua : (ZMod m)ˣ := ((ZMod.isUnit_iff_coprime a' m).mpr ha).unit
    rw [← ha_unit, mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  exact (ZMod.natCast_eq_natCast_iff' (a' * p) b m).mp hmul

set_option maxHeartbeats 2400000 in
theorem cor19_main :
    ∀ (D β μ γ : ℝ), 0 ≤ D → 0 ≤ β → 0 ≤ μ → β + μ < γ → ∀ k : ℕ, 6 + 4 * (D + γ) < (k : ℝ) →
      ∃ B : ℝ, 2 ≤ B ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
        ∀ T : Finset ℕ, (∀ N ∈ T, Even N ∧ (X : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ 2 * X) →
          (T.card : ℝ) ≤ (Real.log X) ^ β →
          ∀ b m : ℕ, 1 ≤ m → (m : ℝ) ≤ (Real.log X) ^ μ → Nat.Coprime b m →
            ∃ (a : ℕ) (r : Fin k → ℕ), a = ∏ i : Fin k, r i ∧
              (∀ i : Fin k, Nat.Prime (r i)) ∧ Function.Injective r ∧
              (∀ N ∈ T, ∀ i : Fin k, ¬ (r i ∣ N)) ∧
              (a : ℝ) ≤ 2 * (Real.log X) ^ (B * ((7 : ℝ) ^ (k : ℝ) - 1) / 6) ∧
              Nat.mod a m = Nat.mod b m ∧
              ∀ N ∈ T, ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ N = p + a * q := by
  intro D β μ γ hD hβ hμ hβμγ k hkDγ
  have hk7 : 7 ≤ k := by
    by_contra hlt
    have hk6 : (k : ℝ) ≤ 6 := by exact_mod_cast (show k ≤ 6 by omega)
    linarith
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let δ : ℝ := (γ - (β + μ)) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let σ : ℝ := β + μ + 2 * δ
  have hσ0 : 0 < σ := by dsimp [σ]; linarith
  have hkσ : 6 + 4 * σ < ((k' + 1 : ℕ) : ℝ) := by dsimp [σ, δ]; linarith
  let Bmin : ℝ := 10 * (β + μ + γ + ((k' + 1 : ℕ) : ℝ) + 20)
  obtain ⟨B0, hB0min, hbadEv⟩ := badSet_k_reciprocal_small (γ := σ) (Bmin := Bmin) (k := k' + 1) hσ0 hkσ
  have hB0_2 : 2 ≤ B0 := (le_max_left ..).trans hB0min
  have hB0_big : Bmin ≤ B0 := (le_max_right ..).trans hB0min
  obtain ⟨Cgrh, hCgrh, hap⟩ := prime_ap_dyadic_recip_lower
  obtain ⟨Nbad, hNbad⟩ := eventually_atTop.mp hbadEv
  let B : ℝ := 2 * B0
  refine ⟨B, by dsimp [B]; linarith, ?_⟩
  let Dcap : ℝ := dCapK (k' + 1) B0
  let Mtop : ℝ := (7 : ℝ) ^ (k' + 1) * B0
  have hMtop : 20 ≤ Mtop := by
    have : (1 : ℝ) ≤ (7 : ℝ) ^ (k' + 1) := one_le_pow₀ (by norm_num)
    dsimp [Mtop, Bmin] at *; nlinarith
  have hL_pow_sub := (isLittleO_log_rpow_rpow_atTop Dcap (show (0 : ℝ) < 1 by norm_num)).bound zero_lt_one
  have hlogL_pow := (isLittleO_log_rpow_rpow_atTop ((k' + 1 : ℕ) : ℝ) hδ).bound
    (show 0 < 1 / (8 * Mtop) ^ (k' + 1) by positivity)
  have hlogL_sq := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (show 0 < 1 / (16 * (Cgrh + 1) * (4 * Mtop) ^ 2) by positivity)
  have hδbig := (tendsto_rpow_atTop hδ).eventually_ge_atTop (4 + 16 * ((k' + 1 : ℕ) : ℝ))
  have hXev : ∀ᶠ X : ℝ in atTop,
      16 ≤ Real.log X ∧
      (Nbad : ℝ) ≤ X ∧
      4 ≤ X ∧
      (Real.log X) ^ Dcap ≤ X ∧
      2 * Mtop ≤ Real.log X * Real.log (Real.log X) ∧
      (8 * Mtop * Real.log (Real.log X)) ^ (k' + 1) ≤ (Real.log X) ^ δ ∧
      16 * (Cgrh + 1) * (4 * Mtop * Real.log (Real.log X)) ^ 2 ≤ Real.log X ∧
      4 + 16 * ((k' + 1 : ℕ) : ℝ) ≤ (Real.log X) ^ δ ∧
      2 ≤ Real.log (Real.log X) := by
    have hl := Real.tendsto_log_atTop
    have hll := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    filter_upwards [hl.eventually_ge_atTop 16, eventually_ge_atTop (Nbad : ℝ),
      eventually_ge_atTop (4 : ℝ), hL_pow_sub, hl.eventually_ge_atTop Mtop,
      hll.eventually_ge_atTop 2, hl.eventually hlogL_pow, hl.eventually hlogL_sq,
      hl.eventually hδbig] with X h16 hNb h4 hDc hMt hll2 hlp hls hdb
    change 2 ≤ Real.log (Real.log X) at hll2
    have hLpos : 0 < Real.log X := by linarith
    have hllpos : 0 < Real.log (Real.log X) := by linarith
    refine ⟨h16, hNb, h4, ?_, by nlinarith, ?_, ?_, hdb, hll2⟩
    · change ‖Real.log X ^ Dcap‖ ≤ 1 * ‖X ^ (1 : ℝ)‖ at hDc
      simpa [Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _), Real.norm_of_nonneg (by linarith : 0 ≤ X)] using hDc
    · change ‖Real.log (Real.log X) ^ ((k' + 1 : ℕ) : ℝ)‖ ≤ _ * ‖Real.log X ^ δ‖ at hlp
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hllpos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _), Real.rpow_natCast] at hlp
      rw [mul_pow, ← le_div_iff₀' (by positivity : 0 < (8 * Mtop) ^ (k' + 1)), div_eq_inv_mul]
      simpa [one_div] using hlp
    · change ‖Real.log (Real.log X) ^ (2 : ℝ)‖ ≤ _ * ‖Real.log X ^ (1 : ℝ)‖ at hls
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hllpos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _), Real.rpow_one, Real.rpow_two] at hls
      have hpos : 0 < 16 * (Cgrh + 1) * (4 * Mtop) ^ 2 := by positivity
      have h := (le_div_iff₀' hpos).mp (by simpa [one_div, div_eq_inv_mul] using hls)
      linarith [show 16 * (Cgrh + 1) * (4 * Mtop * Real.log (Real.log X)) ^ 2 =
        16 * (Cgrh + 1) * (4 * Mtop) ^ 2 * (Real.log (Real.log X) * Real.log (Real.log X)) by ring]
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hXev
  refine ⟨X0, fun X hX T hT hTcard b m hm hmL hcopbm => ?_⟩
  obtain ⟨hL16, hNb, hX4, hDcX, hMt, hlp, hls, hdb, hll2⟩ := hX0 X hX
  let L : ℝ := Real.log X
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  let expLo (i : ℕ) : ℝ := (7 : ℝ) ^ i * B0 + 1 / 2
  let expHi (i : ℕ) : ℝ := 2 * (7 : ℝ) ^ i * B0
  let U (i : ℕ) : ℕ := ⌈L ^ expLo i⌉₊
  let Q (i : Fin (k' + 1)) : Finset ℕ := (Finset.Ioc (U i.val) (2 * U i.val)).filter Nat.Prime
  have hU_ge2 (i : Fin (k' + 1)) : 2 ≤ U i.val := by
    have h1 : (2 : ℝ) ≤ L ^ expLo i.val := (by linarith : (2 : ℝ) ≤ L).trans
      (by
        have h7ge : (1 : ℝ) ≤ (7 : ℝ) ^ i.val := one_le_pow₀ (by norm_num)
        exact (Real.rpow_one L).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ expLo i.val by dsimp [expLo]; nlinarith)))
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hU_ge2r (i : Fin (k' + 1)) : (2 : ℝ) ≤ (U i.val : ℝ) := by exact_mod_cast hU_ge2 i
  have hU_lo (i : Fin (k' + 1)) : L ^ expLo i.val ≤ (U i.val : ℝ) := Nat.le_ceil _
  have hU_hi (i : Fin (k' + 1)) : 2 * (U i.val : ℝ) ≤ L ^ expHi i.val := by
    have h7ge : (1 : ℝ) ≤ (7 : ℝ) ^ i.val := one_le_pow₀ (by norm_num)
    have h1 : (1 : ℝ) ≤ L ^ expLo i.val := Real.one_le_rpow hL1 (by dsimp [expLo]; positivity)
    have hcl : (U i.val : ℝ) ≤ 2 * L ^ expLo i.val := (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
    calc 2 * (U i.val : ℝ) ≤ 4 * L ^ expLo i.val := by linarith
      _ ≤ L ^ (1 : ℝ) * L ^ expLo i.val := by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = L ^ (expLo i.val + 1) := by rw [← Real.rpow_add hLpos]; ring_nf
      _ ≤ L ^ expHi i.val := Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [expLo, expHi]; nlinarith)
  have hQ_strict : ∀ {i j : Fin (k' + 1)}, i < j → ∀ p ∈ Q i, ∀ q ∈ Q j, p < q := by
    intro i j hij p hp q hq
    have hp_le : (p : ℝ) ≤ L ^ expHi i.val :=
      (show (p : ℝ) ≤ 2 * (U i.val : ℝ) by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2).trans (hU_hi i)
    have hq_gt : L ^ expLo j.val < (q : ℝ) := (hU_lo j).trans_lt (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hq).1).1)
    have hexp_lt : expHi i.val ≤ expLo j.val := by
      have h7j : (7 : ℝ) * (7 : ℝ) ^ i.val ≤ (7 : ℝ) ^ j.val := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) hij
      have h7ge : (1 : ℝ) ≤ (7 : ℝ) ^ i.val := one_le_pow₀ (by norm_num)
      dsimp [expHi, expLo]; nlinarith
    exact_mod_cast (hp_le.trans (Real.rpow_le_rpow_of_exponent_le hL1 hexp_lt)).trans_lt hq_gt
  have hlog4mU (i : Fin (k' + 1)) : Real.log (4 * (m : ℝ) * (U i.val : ℝ)) ≤ 4 * Mtop * Real.log L := by
    have h7le : (7 : ℝ) ^ i.val ≤ (7 : ℝ) ^ (k' + 1) := pow_le_pow_right₀ (by norm_num) i.isLt.le
    have harg : 4 * (m : ℝ) * (U i.val : ℝ) ≤ L ^ (4 * Mtop) := calc
      4 * (m : ℝ) * (U i.val : ℝ) ≤ (2 * L ^ μ) * L ^ expHi i.val := by
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hU0 : (0 : ℝ) ≤ U i.val := Nat.cast_nonneg _
        nlinarith [hU_hi i]
      _ ≤ L ^ (1 + μ) * L ^ expHi i.val := by
        rw [Real.rpow_add hLpos, Real.rpow_one]; gcongr; linarith
      _ = L ^ (1 + μ + expHi i.val) := (Real.rpow_add hLpos ..).symm
      _ ≤ L ^ (4 * Mtop) := Real.rpow_le_rpow_of_exponent_le hL1 (by
        have h7top : (1 : ℝ) ≤ (7 : ℝ) ^ (k' + 1) := one_le_pow₀ (by norm_num)
        dsimp [expHi, Mtop, Bmin] at hB0_big ⊢; nlinarith)
    exact (Real.log_le_log (by have := hU_ge2r i; positivity) harg).trans_eq (Real.log_rpow hLpos _)
  have hlog2U (i : Fin (k' + 1)) : Real.log (2 * (U i.val : ℝ)) ≤ 2 * Mtop * Real.log L := by
    have h7le : (7 : ℝ) ^ i.val ≤ (7 : ℝ) ^ (k' + 1) := pow_le_pow_right₀ (by norm_num) i.isLt.le
    exact (Real.log_le_log (by have := hU_ge2r i; positivity) ((hU_hi i).trans
      (Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [expHi, Mtop]; nlinarith)))).trans_eq (Real.log_rpow hLpos _)
  have hap_cond (i : Fin (k' + 1)) (q : ℕ) (hq1 : 1 ≤ q) (hqm : q ≤ m) :
      16 * (Cgrh + 1) * (q : ℝ) * (Real.log (4 * (q : ℝ) * (U i.val : ℝ))) ^ 2 ≤ Real.sqrt (U i.val : ℝ) := by
    have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hqr : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqm
    have hlq : Real.log (4 * (q : ℝ) * (U i.val : ℝ)) ≤ 4 * Mtop * Real.log L :=
      (Real.log_le_log (by have := hU_ge2r i; positivity) (by gcongr)).trans (hlog4mU i)
    have h7ge : (1 : ℝ) ≤ (7 : ℝ) ^ i.val := one_le_pow₀ (by norm_num)
    have hsq_ge : L ^ (1 + μ) ≤ Real.sqrt (U i.val : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      exact (Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [expLo, Bmin] at *; push_cast; nlinarith)).trans (hU_lo i)
    calc 16 * (Cgrh + 1) * (q : ℝ) * (Real.log (4 * (q : ℝ) * (U i.val : ℝ))) ^ 2
        ≤ (16 * (Cgrh + 1) * (4 * Mtop * Real.log L) ^ 2) * (m : ℝ) := by
          have hnn : 0 ≤ Real.log (4 * (q : ℝ) * (U i.val : ℝ)) := Real.log_nonneg (by have := hU_ge2r i; nlinarith)
          have hsq' := pow_le_pow_left₀ hnn hlq 2
          have hsq2 := mul_le_mul_of_nonneg_left hsq' (show 0 ≤ 16 * (Cgrh + 1) * (q : ℝ) by positivity)
          exact hsq2.trans (by
            rw [show 16 * (Cgrh + 1) * (q : ℝ) * (4 * Mtop * Real.log L) ^ 2 =
              (16 * (Cgrh + 1) * (4 * Mtop * Real.log L) ^ 2) * (q : ℝ) by ring]
            exact mul_le_mul_of_nonneg_left hqr (by positivity))
      _ ≤ L * L ^ μ := mul_le_mul hls hmL (Nat.cast_nonneg _) hLpos.le
      _ = L ^ (1 + μ) := by rw [Real.rpow_add hLpos, Real.rpow_one]
      _ ≤ Real.sqrt (U i.val : ℝ) := hsq_ge
  let PiAll := Fintype.piFinset Q
  let prodFn (f : Fin (k' + 1) → ℕ) : ℕ := ∏ i : Fin (k' + 1), f i
  have hprod_inj : Set.InjOn prodFn (PiAll : Set (Fin (k' + 1) → ℕ)) := by
    intro f hf g hg heq
    funext i
    have hfQ (j : Fin (k' + 1)) := Fintype.mem_piFinset.mp hf j
    have hgQ (j : Fin (k' + 1)) := Fintype.mem_piFinset.mp hg j
    have heq' : (∏ j : Fin (k' + 1), f j) = ∏ j : Fin (k' + 1), g j := heq
    have hdvd : f i ∣ ∏ j : Fin (k' + 1), g j := by rw [← heq']; exact dvd_prod_of_mem f (mem_univ i)
    have hpr : (f i).Prime := (mem_filter.mp (hfQ i)).2
    obtain ⟨j, _, hj⟩ : ∃ j ∈ (univ : Finset (Fin (k' + 1))), f i ∣ g j := by
      generalize (univ : Finset (Fin (k' + 1))) = s at hdvd ⊢
      induction s using Finset.induction_on with
      | empty => simp at hdvd; exact absurd hdvd hpr.ne_one
      | insert a u hau ih =>
        rw [Finset.prod_insert hau] at hdvd
        rcases hpr.dvd_mul.mp hdvd with h1 | h2
        · exact ⟨a, mem_insert_self .., h1⟩
        · obtain ⟨j, hj, hjd⟩ := ih h2
          exact ⟨j, mem_insert_of_mem hj, hjd⟩
    have hpeq : f i = g j := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp (hgQ j)).2).mp hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd hpeq (hQ_strict hij _ (hfQ i) _ (hgQ j)).ne
    · exact hpeq
    · exact absurd hpeq.symm (hQ_strict hji _ (hgQ j) _ (hfQ i)).ne
  let GoodRes := PiAll.filter (fun f => Nat.mod (prodFn f) m = Nat.mod b m)
  have hres_lo : L ^ (-(μ + δ)) ≤ ∑ f ∈ GoodRes, (1 : ℝ) / (prodFn f : ℝ) := by
    let PiInit := Fintype.piFinset (fun j : Fin k' => Q j.castSucc)
    have hlast_lo (g : Fin k' → ℕ) (hg : g ∈ PiInit) :
        1 / (8 * (m : ℝ) * Mtop * Real.log L) ≤
          ∑ p ∈ (Q (Fin.last k')).filter (fun p => Nat.mod ((∏ j : Fin k', g j) * p) m = Nat.mod b m),
            (1 : ℝ) / (p : ℝ) := by
      have hcop_g : Nat.Coprime (∏ j : Fin k', g j) m := Nat.Coprime.prod_left fun j _ => by
        have hgj := Fintype.mem_piFinset.mp hg j
        have hpr := (mem_filter.mp hgj).2
        have h7ge : (1 : ℝ) ≤ (7 : ℝ) ^ j.val := one_le_pow₀ (by norm_num)
        have hgt : m < g j := by
          have : (m : ℝ) < (g j : ℝ) := hmL.trans_lt ((Real.rpow_le_rpow_of_exponent_le hL1
            (by dsimp [expLo, Bmin] at *; nlinarith)).trans_lt
            ((hU_lo j.castSucc).trans_lt (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hgj).1).1)))
          exact_mod_cast this
        exact hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hgt)
      obtain ⟨c, hcopc, hcmul⟩ := inv_mod_exists hm hcop_g hcopbm
      have hbd := hap m c (U (Fin.last k').val) hm hcopc (hU_ge2 (Fin.last k'))
        (hap_cond (Fin.last k') m hm le_rfl)
      have hsub : (Finset.Ioc (U (Fin.last k').val) (2 * U (Fin.last k').val)).filter
            (fun p => p.Prime ∧ Nat.mod p m = Nat.mod c m) ⊆
          (Q (Fin.last k')).filter (fun p => Nat.mod ((∏ j : Fin k', g j) * p) m = Nat.mod b m) := by
        intro p hp
        obtain ⟨hI, hpr, hpc⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hI, hpr⟩, hcmul p hpc⟩
      have hlpos : 0 < Real.log (2 * (U (Fin.last k').val : ℝ)) := Real.log_pos (by have := hU_ge2r (Fin.last k'); linarith)
      have hle_den : 4 * (m : ℝ) * Real.log (2 * (U (Fin.last k').val : ℝ)) ≤ 8 * (m : ℝ) * Mtop * Real.log L := by
        nlinarith [hlog2U (Fin.last k'), show (0 : ℝ) < m by exact_mod_cast hm]
      exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hle_den).trans
        (hbd.trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity))
    have hinit_j (j : Fin k') : 1 / (8 * Mtop * Real.log L) ≤ ∑ p ∈ Q j.castSucc, (1 : ℝ) / (p : ℝ) := by
      have hbd := hap 1 0 (U j.val) le_rfl (Nat.coprime_one_right 0) (hU_ge2 j.castSucc)
        (hap_cond j.castSucc 1 le_rfl hm)
      have hsub : (Finset.Ioc (U j.val) (2 * U j.val)).filter (fun p => p.Prime ∧ Nat.mod p 1 = Nat.mod 0 1) ⊆
          Q j.castSucc := fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
      have hUr2 : (2 : ℝ) ≤ (U j.val : ℝ) := hU_ge2r j.castSucc
      have hlpos : 0 < Real.log (2 * (U j.val : ℝ)) := Real.log_pos (by linarith)
      have hl2j : Real.log (2 * (U j.val : ℝ)) ≤ 2 * Mtop * Real.log L := hlog2U j.castSucc
      have hle_den : 4 * (1 : ℝ) * Real.log (2 * (U j.val : ℝ)) ≤ 8 * Mtop * Real.log L := by linarith
      exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hle_den).trans
        (by simpa using hbd.trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity))
    have hsplit_sum :
        (∑ g ∈ PiInit, (1 / ((∏ j : Fin k', g j : ℕ) : ℝ)) *
          ∑ p ∈ (Q (Fin.last k')).filter (fun p => Nat.mod ((∏ j : Fin k', g j) * p) m = Nat.mod b m),
            (1 : ℝ) / (p : ℝ)) ≤ ∑ f ∈ GoodRes, (1 : ℝ) / (prodFn f : ℝ) := by
      have heq_sigma :
          (∑ g ∈ PiInit, (1 / ((∏ j : Fin k', g j : ℕ) : ℝ)) *
            ∑ p ∈ (Q (Fin.last k')).filter (fun p => Nat.mod ((∏ j : Fin k', g j) * p) m = Nat.mod b m),
              (1 : ℝ) / (p : ℝ)) =
          ∑ gp ∈ PiInit.sigma (fun g => (Q (Fin.last k')).filter (fun p => Nat.mod ((∏ j : Fin k', g j) * p) m = Nat.mod b m)),
            (1 : ℝ) / (prodFn (Fin.snoc gp.1 gp.2) : ℝ) := by
        rw [Finset.sum_sigma]
        refine sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun p _ => ?_
        have hpf : prodFn (Fin.snoc g p) = (∏ j : Fin k', g j) * p := by
          unfold prodFn; rw [Fin.prod_univ_castSucc]; simp [Fin.snoc]
        rw [hpf, Nat.cast_mul]; ring
      rw [heq_sigma]
      let emb : (g : Fin k' → ℕ) × ℕ → Fin (k' + 1) → ℕ := fun gp => Fin.snoc gp.1 gp.2
      have hinj : Set.InjOn emb (PiInit.sigma (fun g => (Q (Fin.last k')).filter
          (fun p => Nat.mod ((∏ j : Fin k', g j) * p) m = Nat.mod b m)) : Set _) := by
        intro ⟨g1, p1⟩ _ ⟨g2, p2⟩ _ heq
        have hp : p1 = p2 := by simpa [emb] using congrFun heq (Fin.last k')
        have hg : g1 = g2 := by funext j; simpa [emb] using congrFun heq j.castSucc
        subst hp; subst hg; rfl
      rw [← Finset.sum_image (f := fun f => (1 : ℝ) / (prodFn f : ℝ)) hinj]
      refine sum_le_sum_of_subset_of_nonneg (fun f hf => ?_) (fun _ _ _ => by positivity)
      obtain ⟨⟨g, p⟩, hgp, rfl⟩ := mem_image.mp hf
      obtain ⟨hg, hp⟩ := mem_sigma.mp hgp
      obtain ⟨hpQ, hmod⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [emb] using hpQ
        · simpa [emb] using Fintype.mem_piFinset.mp hg j
      · have hpf : prodFn (Fin.snoc g p) = (∏ j : Fin k', g j) * p := by
          unfold prodFn; rw [Fin.prod_univ_castSucc]; simp [Fin.snoc]
        simpa [emb, hpf] using hmod
    have hinit_prod : (1 / (8 * Mtop * Real.log L)) ^ k' ≤ ∑ g ∈ PiInit, (1 : ℝ) / ((∏ j : Fin k', g j : ℕ) : ℝ) := by
      have heq : (∑ g ∈ PiInit, (1 : ℝ) / ((∏ j : Fin k', g j : ℕ) : ℝ)) =
          ∏ j : Fin k', ∑ p ∈ Q j.castSucc, (1 : ℝ) / (p : ℝ) := by
        rw [prod_univ_sum]; refine sum_congr rfl fun g _ => ?_; simp [one_div]
      rw [heq]
      calc _ = ∏ _j : Fin k', (1 / (8 * Mtop * Real.log L)) := by simp
        _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hinit_j j)
    have hstep1 : (1 / (8 * Mtop * Real.log L)) ^ k' * (1 / (8 * (m : ℝ) * Mtop * Real.log L)) ≤
        (∑ g ∈ PiInit, (1 / ((∏ j : Fin k', g j : ℕ) : ℝ))) * (1 / (8 * (m : ℝ) * Mtop * Real.log L)) :=
      mul_le_mul_of_nonneg_right hinit_prod (by positivity)
    have hstep2 : (∑ g ∈ PiInit, (1 / ((∏ j : Fin k', g j : ℕ) : ℝ))) * (1 / (8 * (m : ℝ) * Mtop * Real.log L)) ≤
        ∑ g ∈ PiInit, (1 / ((∏ j : Fin k', g j : ℕ) : ℝ)) *
          ∑ p ∈ (Q (Fin.last k')).filter (fun p => Nat.mod ((∏ j : Fin k', g j) * p) m = Nat.mod b m),
            (1 : ℝ) / (p : ℝ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hlast_lo g hg) (by positivity)
    refine le_trans ?_ (hstep1.trans (hstep2.trans hsplit_sum))
    have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hden_pos : 0 < (m : ℝ) * (8 * Mtop * Real.log L) ^ (k' + 1) := by positivity
    have hden1_ne : (m : ℝ) ≠ 0 := hmposR.ne'
    have hden2_ne : 8 * Mtop * Real.log L ≠ 0 := by positivity
    have hrhs_eq : (1 / (8 * Mtop * Real.log L)) ^ k' * (1 / (8 * (m : ℝ) * Mtop * Real.log L)) =
        1 / ((m : ℝ) * (8 * Mtop * Real.log L) ^ (k' + 1)) := by
      rw [pow_succ, one_div_pow, one_div_mul_one_div,
        show (8 * Mtop * Real.log L) ^ k' * (8 * (m : ℝ) * Mtop * Real.log L) =
          (m : ℝ) * ((8 * Mtop * Real.log L) ^ k' * (8 * Mtop * Real.log L)) by ring]
    rw [hrhs_eq, Real.rpow_neg hLpos.le, ← one_div]
    refine one_div_le_one_div_of_le hden_pos ?_
    rw [Real.rpow_add hLpos]
    exact mul_le_mul hmL hlp (by positivity) (Real.rpow_nonneg hLpos.le μ)
  have hQ_recip_le_one (i : Fin (k' + 1)) : ∑ p ∈ Q i, (1 : ℝ) / (p : ℝ) ≤ 1 := by
    have hUpos : (0 : ℝ) < U i.val := by have := hU_ge2r i; linarith
    calc ∑ p ∈ Q i, (1 : ℝ) / (p : ℝ) ≤ ∑ _p ∈ Q i, (1 : ℝ) / (U i.val : ℝ) :=
          sum_le_sum fun p hp => one_div_le_one_div_of_le hUpos (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
      _ = ((Q i).card : ℝ) / (U i.val : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 := (div_le_one hUpos).mpr (by
          have := (card_le_card (filter_subset Nat.Prime (Finset.Ioc (U i.val) (2 * U i.val)))).trans_eq
            (show (Finset.Ioc (U i.val) (2 * U i.val)).card = U i.val by simp [Nat.card_Ioc]; omega)
          exact_mod_cast this)
  let BadCop := PiAll.filter (fun f => ∃ N ∈ T, ∃ i : Fin (k' + 1), f i ∣ N)
  have hcop_hi : ∑ f ∈ BadCop, (1 : ℝ) / (prodFn f : ℝ) ≤ L ^ (-(μ + δ)) / 4 := by
    have hsingleN (N : ℕ) (hNT : N ∈ T) :
        ∑ f ∈ PiAll.filter (fun f => ∃ i : Fin (k' + 1), f i ∣ N), (1 : ℝ) / (prodFn f : ℝ) ≤
          4 * ((k' + 1 : ℕ) : ℝ) * L ^ (1 - B0) := by
      have hNge4 : 4 ≤ N := by exact_mod_cast hX4.trans (hT N hNT).2.1
      have hNle2X : (N : ℝ) ≤ 2 * X := (hT N hNT).2.2
      have hNpos : 0 < N := by omega
      have hsub1 : PiAll.filter (fun f => ∃ i : Fin (k' + 1), f i ∣ N) ⊆
          (univ : Finset (Fin (k' + 1))).biUnion (fun i => N.primeFactors.biUnion (fun p =>
            PiAll.filter (fun f => f i = p))) := by
        intro f hf
        obtain ⟨hfP, i, hi⟩ := mem_filter.mp hf
        have hpr := (mem_filter.mp (Fintype.mem_piFinset.mp hfP i)).2
        exact mem_biUnion.mpr ⟨i, mem_univ i, mem_biUnion.mpr ⟨f i, Nat.mem_primeFactors.mpr ⟨hpr, hi, hNpos.ne'⟩,
          mem_filter.mpr ⟨hfP, rfl⟩⟩⟩
      have hcoord (i : Fin (k' + 1)) (p : ℕ) :
          ∑ f ∈ PiAll.filter (fun f => f i = p), (1 : ℝ) / (prodFn f : ℝ) ≤ L ^ (-B0) := by
        by_cases hpQ : p ∈ Q i
        · have hp_gt : L ^ B0 ≤ (p : ℝ) := (Real.rpow_le_rpow_of_exponent_le hL1
            (by dsimp [expLo]; have : (1 : ℝ) ≤ (7 : ℝ) ^ i.val := one_le_pow₀ (by norm_num); nlinarith)).trans
            ((hU_lo i).trans (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hpQ).1).1.le))
          have hsub_pi : PiAll.filter (fun f => f i = p) ⊆
              Fintype.piFinset (fun j => if j = i then {p} else Q j) := by
            intro f hf
            obtain ⟨hfP, hfi⟩ := mem_filter.mp hf
            exact Fintype.mem_piFinset.mpr fun j => by
              split_ifs with hji
              · subst hji; exact mem_singleton.mpr hfi
              · exact Fintype.mem_piFinset.mp hfP j
          calc _ ≤ ∑ f ∈ Fintype.piFinset (fun j => if j = i then {p} else Q j), (1 : ℝ) / (prodFn f : ℝ) :=
                sum_le_sum_of_subset_of_nonneg hsub_pi fun _ _ _ => by positivity
            _ = ∏ j : Fin (k' + 1), ∑ q ∈ (if j = i then {p} else Q j), (1 : ℝ) / (q : ℝ) := by
                rw [prod_univ_sum]; refine sum_congr rfl fun f _ => ?_; simp [prodFn, one_div]
            _ ≤ ∏ j : Fin (k' + 1), (if j = i then (1 : ℝ) / (p : ℝ) else 1) := by
                refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) fun j _ => ?_
                split_ifs with hji
                · simp
                · simpa using hQ_recip_le_one j
            _ = (1 : ℝ) / (p : ℝ) := by simp
            _ ≤ L ^ (-B0) := by rw [Real.rpow_neg hLpos.le, ← one_div]; exact one_div_le_one_div_of_le (by positivity) hp_gt
        · have hem : PiAll.filter (fun f => f i = p) = ∅ := by
            ext f; simp only [mem_filter, notMem_empty, iff_false, not_and]
            intro hfP hfi; exact hpQ (hfi ▸ Fintype.mem_piFinset.mp hfP i)
          rw [hem, sum_empty]; positivity
      have hcardN : (N.primeFactors.card : ℝ) ≤ 8 * L := by
        have h1 := primeFactors_card_le_four_log (by omega : 2 ≤ N)
        have h2 : Real.log (N : ℝ) ≤ 2 * L := (Real.log_le_log (by positivity) hNle2X).trans
          (by rw [Real.log_mul (by norm_num) (by linarith)]; linarith [Real.log_two_lt_d9])
        linarith
      -- Wait: bound directly by 8 * (k' + 1) * L ^ (1 - B0), actually tighten log(2X) ≤ 2*L gives 8, adjust via hdb:
      have hsum_bd := (sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => by positivity).trans
        ((sum_biUnion_le_nn (fun _ => by positivity)).trans (sum_le_sum fun i _ =>
          (sum_biUnion_le_nn (fun _ => by positivity)).trans
            ((sum_le_sum fun p _ => hcoord i p).trans (by rw [sum_const, nsmul_eq_mul]))))
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_bd
      -- Use exact N.primeFactors.card ≤ 2 * L (since 2 ^ r ≤ N ⇒ r ≤ log N / log 2 ≤ 2 * (L + 1) ≤ 4 * L)
      have hcardN4 : (N.primeFactors.card : ℝ) ≤ 4 * L := by
        have h2pow : 2 ^ N.primeFactors.card ≤ N := calc
          2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
          _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
          _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
        have hlog := Real.log_le_log (by positivity) (by exact_mod_cast h2pow : ((2 : ℝ) ^ N.primeFactors.card) ≤ (N : ℝ))
        rw [Real.log_pow] at hlog
        have h2X : Real.log (N : ℝ) ≤ L + 1 := (Real.log_le_log (by positivity) hNle2X).trans
          (by rw [Real.log_mul (by norm_num) (by linarith)]; linarith [Real.log_two_lt_d9])
        nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) N.primeFactors.card]
      calc _ ≤ ((k' + 1 : ℕ) : ℝ) * ((4 * L) * L ^ (-B0)) :=
            hsum_bd.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardN4 (by positivity)) (by positivity))
        _ = 4 * ((k' + 1 : ℕ) : ℝ) * L ^ (1 - B0) := by rw [Real.rpow_sub hLpos, Real.rpow_one, Real.rpow_neg hLpos.le, div_eq_mul_inv]; ring
    have hsubT : BadCop ⊆ T.biUnion (fun N => PiAll.filter (fun f => ∃ i : Fin (k' + 1), f i ∣ N)) := fun f hf => by
      obtain ⟨hfP, N, hNT, i, hi⟩ := mem_filter.mp hf
      exact mem_biUnion.mpr ⟨N, hNT, mem_filter.mpr ⟨hfP, i, hi⟩⟩
    calc ∑ f ∈ BadCop, (1 : ℝ) / (prodFn f : ℝ)
        ≤ ∑ N ∈ T, ∑ f ∈ PiAll.filter (fun f => ∃ i : Fin (k' + 1), f i ∣ N), (1 : ℝ) / (prodFn f : ℝ) :=
          (sum_le_sum_of_subset_of_nonneg hsubT fun _ _ _ => by positivity).trans (sum_biUnion_le_nn fun _ => by positivity)
      _ ≤ (T.card : ℝ) * (4 * ((k' + 1 : ℕ) : ℝ) * L ^ (1 - B0)) :=
          (sum_le_sum hsingleN).trans (by rw [sum_const, nsmul_eq_mul])
      _ ≤ L ^ β * (4 * ((k' + 1 : ℕ) : ℝ) * L ^ (1 - B0)) := mul_le_mul_of_nonneg_right hTcard (by positivity)
      _ = (4 * ((k' + 1 : ℕ) : ℝ)) * L ^ (β + 1 - B0) := by rw [mul_left_comm, ← Real.rpow_add hLpos]; congr 2; ring
      _ ≤ (L ^ δ / 4) * L ^ (-(μ + 2 * δ)) := by
          have hdbL : 4 + 16 * ((k' + 1 : ℕ) : ℝ) ≤ L ^ δ := hdb
          apply mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [δ, Bmin] at hB0_big ⊢; linarith))
            (by positivity) (by positivity)
      _ = L ^ (-(μ + δ)) / 4 := by
          rw [show (L ^ δ / 4) * L ^ (-(μ + 2 * δ)) = (L ^ δ * L ^ (-(μ + 2 * δ))) / 4 by ring, ← Real.rpow_add hLpos]
          congr 2; ring
  have hmem_fam (N : ℕ) (hNT : N ∈ T) (f : Fin (k' + 1) → ℕ) (hfP : f ∈ PiAll)
      (hcopN : ∀ i : Fin (k' + 1), ¬ (f i ∣ N)) : prodFn f ∈ familyK (k' + 1) B0 N := by
    have hXN : X ≤ (N : ℝ) := (hT N hNT).2.1
    have hN2X : (N : ℝ) ≤ 2 * X := (hT N hNT).2.2
    have hN3 : 3 ≤ N := by exact_mod_cast (by linarith : (3 : ℝ) ≤ N)
    let LN := Real.log (N : ℝ)
    have hLLN : L ≤ LN := Real.log_le_log (by linarith) hXN
    have hLN_le : LN ≤ L + 1 := (Real.log_le_log (by linarith) hN2X).trans
      (by rw [Real.log_mul (by norm_num) (by linarith)]; linarith [Real.log_two_lt_d9])
    have hLNpos : 0 < LN := by linarith
    have hratio_pow : (LN / L) ^ Mtop ≤ L ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos (div_pos hLNpos hLpos), Real.rpow_def_of_pos hLpos]
      apply Real.exp_le_exp.mpr
      have hlog_step : Real.log (LN / L) ≤ 1 / L := by
        have := Real.log_le_sub_one_of_pos (div_pos hLNpos hLpos)
        rw [div_sub_one hLpos.ne'] at this
        exact this.trans (div_le_div_of_nonneg_right (by linarith) hLpos.le)
      have hmul := mul_le_mul_of_nonneg_right hlog_step (by linarith : 0 ≤ Mtop)
      rw [one_div_mul_eq_div] at hmul
      exact hmul.trans ((div_le_iff₀ hLpos).mpr (by linarith))
    have hf_mark (i : Fin (k' + 1)) : f i ∈ markSet N (k' + 1) (markLamK B0 N) i := by
      have hfQ := Fintype.mem_piFinset.mp hfP i
      have hI := mem_Ioc.mp (mem_filter.mp hfQ).1
      have hpr := (mem_filter.mp hfQ).2
      have h7le : (7 : ℝ) ^ i.val ≤ (7 : ℝ) ^ (k' + 1) := pow_le_pow_right₀ (by norm_num) i.isLt.le
      have hexp_e (c : ℝ) : Real.exp (c * Real.log LN) = LN ^ c := by rw [Real.rpow_def_of_pos hLNpos, mul_comm]
      have hlo_mark : Real.exp (markLamK B0 N (i.val + 1)) < (f i : ℝ) := by
        simp only [markLamK, Nat.add_sub_cancel]; rw [hexp_e]
        have h1 : (LN / L) ^ ((7 : ℝ) ^ i.val * B0) ≤ L ^ (1 / 2 : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le ((one_le_div hLpos).mpr hLLN) (by dsimp [Mtop]; nlinarith)).trans hratio_pow
        have h2 : LN ^ ((7 : ℝ) ^ i.val * B0) ≤ L ^ expLo i.val := by
          rw [show LN = (LN / L) * L by field_simp [hLpos.ne'], Real.mul_rpow (by positivity) hLpos.le,
            show expLo i.val = 1 / 2 + (7 : ℝ) ^ i.val * B0 by dsimp [expLo]; ring, Real.rpow_add hLpos]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        exact h2.trans_lt ((hU_lo i).trans_lt (by exact_mod_cast hI.1))
      have hhi_mark : (f i : ℝ) ≤ Real.exp (2 * markLamK B0 N (i.val + 1)) := by
        simp only [markLamK, Nat.add_sub_cancel, ← mul_assoc]; rw [hexp_e]
        exact ((by exact_mod_cast hI.2 : (f i : ℝ) ≤ 2 * (U i.val : ℝ)).trans (hU_hi i)).trans
          (Real.rpow_le_rpow hLpos.le hLLN (by positivity))
      have hfi_leN : f i ≤ N := by
        have : (f i : ℝ) ≤ L ^ Dcap :=
          ((show (f i : ℝ) ≤ 2 * (U i.val : ℝ) by exact_mod_cast hI.2).trans (hU_hi i)).trans
          (Real.rpow_le_rpow_of_exponent_le hL1 (by
            have h := Finset.single_le_sum (f := fun j : Fin (k' + 1) => 2 * (7 : ℝ) ^ (j : ℕ) * B0)
              (fun _ _ => by positivity) (mem_univ i)
            rw [sum_geom_seven] at h; exact h))
        exact_mod_cast this.trans (hDcX.trans hXN)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.one_le, hfi_leN⟩, hpr, hcopN i, hlo_mark, hhi_mark⟩
    have ha_pos : 1 ≤ prodFn f := Finset.one_le_prod' fun i _ => (mem_filter.mp (Fintype.mem_piFinset.mp hfP i)).2.one_le
    have ha_leX : (prodFn f : ℝ) ≤ L ^ Dcap := by
      unfold prodFn; push_cast
      calc (∏ i : Fin (k' + 1), (f i : ℝ)) ≤ ∏ i : Fin (k' + 1), L ^ expHi i.val :=
            prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
              (show (f i : ℝ) ≤ 2 * (U i.val : ℝ) by exact_mod_cast (mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hfP i)).1).2).trans (hU_hi i)
        _ = L ^ (∑ i : Fin (k' + 1), expHi i.val) := (Real.rpow_sum_of_pos hLpos ..).symm
        _ = L ^ Dcap := by rw [show (∑ i : Fin (k' + 1), expHi i.val) = dCapK (k' + 1) B0 from sum_geom_seven (k' + 1) B0]
    have hdisj : ∀ i j : Fin (k' + 1), i ≠ j →
        Disjoint (markSet N (k' + 1) (markLamK B0 N) i) (markSet N (k' + 1) (markLamK B0 N) j) := by
      intro i j hij
      rw [disjoint_left]; intro p hpi hpj
      have hi_m := MinRed.mem_markSet.mp hpi
      have hj_m := MinRed.mem_markSet.mp hpj
      have hcmp : ∀ a b : Fin (k' + 1), a < b → 2 * markLamK B0 N (a.val + 1) ≤ markLamK B0 N (b.val + 1) := fun a b hab => by
        simp only [markLamK, Nat.add_sub_cancel]
        have h7b : (7 : ℝ) * (7 : ℝ) ^ a.val ≤ (7 : ℝ) ^ b.val := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hab
        have hllN : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg (by linarith)
        have h7le' : 2 * (7 : ℝ) ^ a.val ≤ (7 : ℝ) ^ b.val := by linarith [show (0 : ℝ) ≤ (7 : ℝ) ^ a.val by positivity]
        calc 2 * ((7 : ℝ) ^ a.val * B0 * Real.log (Real.log (N : ℝ)))
            = (2 * (7 : ℝ) ^ a.val) * (B0 * Real.log (Real.log (N : ℝ))) := by ring
          _ ≤ (7 : ℝ) ^ b.val * (B0 * Real.log (Real.log (N : ℝ))) :=
              mul_le_mul_of_nonneg_right h7le' (mul_nonneg (by linarith) hllN)
          _ = (7 : ℝ) ^ b.val * B0 * Real.log (Real.log (N : ℝ)) := by ring
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [hi_m.2.2.2.2, hj_m.2.2.2.1, Real.exp_le_exp.mpr (hcmp i j hlt)]
      · linarith [hj_m.2.2.2.2, hi_m.2.2.2.1, Real.exp_le_exp.mpr (hcmp j i hgt)]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha_pos, by exact_mod_cast ha_leX.trans (hDcX.trans hXN)⟩,
      (MinRed.inA_iff_prod hdisj (prodFn f)).mpr ⟨f, hf_mark, rfl⟩⟩
  let BadRep := PiAll.filter (fun f => (∀ N ∈ T, ∀ i : Fin (k' + 1), ¬ (f i ∣ N)) ∧
    ∃ N ∈ T, prodFn f ∈ badSetK (k' + 1) B0 N)
  have hrep_hi : ∑ f ∈ BadRep, (1 : ℝ) / (prodFn f : ℝ) ≤ L ^ (-(μ + δ)) / 4 := by
    have hsubT : BadRep ⊆ T.biUnion (fun N => PiAll.filter (fun f => prodFn f ∈ badSetK (k' + 1) B0 N)) := fun f hf => by
      obtain ⟨hfP, _, N, hNT, hfb⟩ := mem_filter.mp hf
      exact mem_biUnion.mpr ⟨N, hNT, mem_filter.mpr ⟨hfP, hfb⟩⟩
    have hsingle (N : ℕ) (hNT : N ∈ T) :
        ∑ f ∈ PiAll.filter (fun f => prodFn f ∈ badSetK (k' + 1) B0 N), (1 : ℝ) / (prodFn f : ℝ) ≤ L ^ (-σ) := by
      have hinj : Set.InjOn prodFn (PiAll.filter (fun f => prodFn f ∈ badSetK (k' + 1) B0 N) : Set _) :=
        hprod_inj.mono (by exact_mod_cast filter_subset _ PiAll)
      have hmaps : (PiAll.filter (fun f => prodFn f ∈ badSetK (k' + 1) B0 N)).image prodFn ⊆ badSetK (k' + 1) B0 N := by
        intro a ha; obtain ⟨f, hf, rfl⟩ := mem_image.mp ha; exact (mem_filter.mp hf).2
      rw [← sum_image (f := fun a : ℕ => (1 : ℝ) / (a : ℝ)) hinj]
      have hNge : Nbad ≤ N := by exact_mod_cast hNb.trans (hT N hNT).2.1
      have hll : L ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) (hT N hNT).2.1
      exact ((sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity).trans
        (hNbad N hNge (hT N hNT).1)).trans (Real.rpow_le_rpow_of_nonpos hLpos hll (by linarith))
    calc _ ≤ ∑ N ∈ T, ∑ f ∈ PiAll.filter (fun f => prodFn f ∈ badSetK (k' + 1) B0 N), (1 : ℝ) / (prodFn f : ℝ) :=
          (sum_le_sum_of_subset_of_nonneg hsubT fun _ _ _ => by positivity).trans (sum_biUnion_le_nn fun _ => by positivity)
      _ ≤ (T.card : ℝ) * L ^ (-σ) := (sum_le_sum hsingle).trans (by rw [sum_const, nsmul_eq_mul])
      _ ≤ L ^ β * L ^ (-σ) := mul_le_mul_of_nonneg_right hTcard (by positivity)
      _ = L ^ (-(μ + 2 * δ)) := by rw [← Real.rpow_add hLpos]; congr 1; dsimp [σ]; ring
      _ = L ^ (-(μ + δ)) / L ^ δ := by rw [← Real.rpow_sub hLpos]; congr 1; ring
      _ ≤ L ^ (-(μ + δ)) / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hne : (GoodRes \ (BadCop ∪ BadRep)).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
    have hle := (sum_le_sum_of_subset_of_nonneg hem fun _ _ _ => by positivity).trans
      (sum_union_le_nn (s := BadCop) (t := BadRep) (f := fun f => (1 : ℝ) / (prodFn f : ℝ)) fun _ => by positivity)
    have hpos : 0 < L ^ (-(μ + δ)) := Real.rpow_pos_of_pos hLpos _
    linarith [hres_lo, hcop_hi, hrep_hi]
  obtain ⟨f, hf⟩ := hne
  obtain ⟨hfG, hfNot⟩ := mem_sdiff.mp hf
  obtain ⟨hfP, hmod⟩ := mem_filter.mp hfG
  have hfNC : ∀ N ∈ T, ∀ i : Fin (k' + 1), ¬ (f i ∣ N) := by
    intro N hNT i hdvd
    exact hfNot (mem_union_left _ (mem_filter.mpr ⟨hfP, N, hNT, i, hdvd⟩))
  have hfNR : ∀ N ∈ T, prodFn f ∉ badSetK (k' + 1) B0 N := by
    intro N hNT hbad
    exact hfNot (mem_union_right _ (mem_filter.mpr ⟨hfP, hfNC, N, hNT, hbad⟩))
  refine ⟨prodFn f, f, rfl, fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hfP i)).2,
    fun i j hij => ?_, hfNC, ?_, hmod, fun N hNT => ?_⟩
  · rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (hQ_strict hlt _ (Fintype.mem_piFinset.mp hfP i) _ (Fintype.mem_piFinset.mp hfP j)).ne
    · exact heq
    · exact absurd hij.symm (hQ_strict hgt _ (Fintype.mem_piFinset.mp hfP j) _ (Fintype.mem_piFinset.mp hfP i)).ne
  · have ha_le : (prodFn f : ℝ) ≤ L ^ Dcap := by
      unfold prodFn; push_cast
      calc (∏ i : Fin (k' + 1), (f i : ℝ)) ≤ ∏ i : Fin (k' + 1), L ^ expHi i.val :=
            prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
              (show (f i : ℝ) ≤ 2 * (U i.val : ℝ) by exact_mod_cast (mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hfP i)).1).2).trans (hU_hi i)
        _ = L ^ (∑ i : Fin (k' + 1), expHi i.val) := (Real.rpow_sum_of_pos hLpos ..).symm
        _ = L ^ Dcap := by rw [show (∑ i : Fin (k' + 1), expHi i.val) = dCapK (k' + 1) B0 from sum_geom_seven (k' + 1) B0]
    have hDeq : Dcap = B * ((7 : ℝ) ^ ((k' + 1 : ℕ) : ℝ) - 1) / 6 := by
      dsimp [Dcap, dCapK, B]; rw [Real.rpow_natCast]
    rw [hDeq] at ha_le
    linarith [Real.rpow_nonneg hLpos.le (B * ((7 : ℝ) ^ ((k' + 1 : ℕ) : ℝ) - 1) / 6)]
  · have hfam := hmem_fam N hNT f hfP (hfNC N hNT)
    by_contra hno
    exact hfNR N hNT (mem_filter.mpr ⟨hfam, hno⟩)

end

end GoldbachCor19
