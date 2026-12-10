import Conjectures.Goldbach.F2tUnconditionalKpointChowlaNorm.Part27b2BSelbergAndRegime2Fq
import Conjectures.Goldbach.F2tExp2SubquadraticBreakthrough.ThreeDirBase

namespace F2tQ4b1

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2B
open scoped Classical

section PointwiseEulerBound

theorem sum_inv_nat_le_log (D : ℕ) (hD : 1 ≤ D) :
    (∑ k ∈ Finset.Icc 2 D, (1 : ℝ) / (k : ℝ)) ≤ Real.log (D : ℝ) := by
  induction D with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hn1 : 1 ≤ n := by omega
      have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
        have h1 : (1 : ℝ) - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
        rw [inv_div, h1] at hlog
        exact hlog
      linarith [ih hn1]

theorem eulerProd_le_exp_sum (S : Finset F2Poly) :
    (∏ P ∈ S, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ≤
      Real.exp (∑ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℤ))) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun P _ => by positivity) (fun P _ => ?_)
  rw [add_comm]
  exact Real.add_one_le_exp _

theorem eulerFac_pointwise_bound {M : F2Poly} {m : ℕ} (hM : M ≠ 0) (_hm : 2 ≤ m)
    (hdeg : M.natDegree ≤ m) :
    (∏ P ∈ (irredSuppK M).filter (fun P => 2 ≤ P.natDegree),
      (1 + (qK F2 : ℝ) ^ (-(P.natDegree : ℤ)))) ≤
      Real.exp 1 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) := by
  have hq2 : (qK F2 : ℝ) = 2 := by unfold qK; norm_num
  simp_rw [hq2]
  set D : ℕ := Nat.log 2 (m + 2) + 1
  have hD1 : 1 ≤ D := by omega
  have hDpow : m + 2 < 2 ^ D := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 2)
  set S := (irredSuppK M).filter (fun P => 2 ≤ P.natDegree)
  set Ssm := S.filter (fun P => P.natDegree ≤ D)
  set Slg := S.filter (fun P => ¬ P.natDegree ≤ D)
  have hsplit : (∏ P ∈ S, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) =
      (∏ P ∈ Ssm, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) *
      (∏ P ∈ Slg, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun P => P.natDegree ≤ D) _).symm
  rw [hsplit]
  -- Small primes: deg in [2, D]
  have hsm_le : (∏ P ∈ Ssm, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ≤ (D : ℝ) := by
    refine (eulerProd_le_exp_sum Ssm).trans ?_
    have hsub : Ssm ⊆ (Finset.Icc 2 D).biUnion (fun k => monicIrredFinsetK F2 k) := by
      intro P hP
      have hP1 := Finset.mem_filter.mp hP
      have hP2 := Finset.mem_filter.mp hP1.1
      refine Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hP2.2, hP1.2⟩, ?_⟩
      exact mem_monicIrredFinsetK_iff.mpr ⟨monic_of_mem_irredSuppK hP2.1,
        irreducible_of_mem_irredSuppK hP2.1, rfl⟩
    have hsum1 : (∑ P ∈ Ssm, (2 : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        ∑ k ∈ Finset.Icc 2 D, ∑ P ∈ monicIrredFinsetK F2 k, (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans_eq ?_
      refine Finset.sum_biUnion ?_
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro P hi hj
      exact hij ((mem_monicIrredFinsetK_iff.mp hi).2.2.symm.trans (mem_monicIrredFinsetK_iff.mp hj).2.2)
    have hsum2 : (∑ k ∈ Finset.Icc 2 D, ∑ P ∈ monicIrredFinsetK F2 k, (2 : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        ∑ k ∈ Finset.Icc 2 D, (1 : ℝ) / (k : ℝ) := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hcongr : (∑ P ∈ monicIrredFinsetK F2 k, (2 : ℝ) ^ (-(P.natDegree : ℤ))) =
          (Iq F2 k : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
        rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK_iff.mp hP).2.2]),
          Finset.sum_const, nsmul_eq_mul]; rfl
      rw [hcongr, zpow_neg, zpow_natCast]
      have hIq : (k : ℝ) * (Iq F2 k : ℝ) ≤ (2 : ℝ) ^ k := by
        have h := Iq_upper_bound (K := F2) hk1
        have hq : qK F2 = 2 := by unfold qK; norm_num
        rw [hq] at h; exact_mod_cast h
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [one_div, ← div_eq_mul_inv, div_le_iff₀ h2pos]
      calc (Iq F2 k : ℝ) = ((k : ℝ) * (Iq F2 k : ℝ)) * (k : ℝ)⁻¹ := by field_simp [hkpos.ne']
        _ ≤ (2 : ℝ) ^ k * (k : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hIq (by positivity)
        _ = (k : ℝ)⁻¹ * (2 : ℝ) ^ k := by ring
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
    calc Real.exp (∑ P ∈ Ssm, (2 : ℝ) ^ (-(P.natDegree : ℤ)))
        ≤ Real.exp (Real.log (D : ℝ)) :=
          Real.exp_le_exp.mpr ((hsum1.trans hsum2).trans (sum_inv_nat_le_log D hD1))
      _ = (D : ℝ) := Real.exp_log hDpos
  -- Large primes: deg > D, so at most m primes each <= 2^(-D) <= 1/(m+2)
  have hlg_le : (∏ P ∈ Slg, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ≤ Real.exp 1 := by
    refine (eulerProd_le_exp_sum Slg).trans (Real.exp_le_exp.mpr ?_)
    have hcard : Slg.card ≤ m := by
      have hprod_dvd : (∏ P ∈ Slg, P) ∣ M := by
        have hpw : (Slg : Set F2Poly).Pairwise (fun P Q => IsCoprime P Q) := by
          intro P hP Q hQ hne
          have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
          have hQm := monic_of_mem_irredSuppK (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
          have hPi := irreducible_of_mem_irredSuppK (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
          have hQi := irreducible_of_mem_irredSuppK (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
          exact hPi.coprime_iff_not_dvd.mpr (fun hd => hne (monic_prime_dvd_prime_eq hPm hQm
            (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi)
            (UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi) hd))
        exact Finset.prod_dvd_of_coprime hpw (fun P hP =>
          ((mem_irredSuppK_iff hM).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1).2.2)
      have hmon : ∀ P ∈ Slg, P.Monic := fun P hP =>
        monic_of_mem_irredSuppK (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
      have hdeg_prod := Polynomial.natDegree_prod_of_monic Slg id hmon
      have hle_M := Polynomial.natDegree_le_of_dvd hprod_dvd hM
      calc Slg.card = ∑ _P ∈ Slg, 1 := by simp
        _ ≤ ∑ P ∈ Slg, P.natDegree := Finset.sum_le_sum (fun P hP => by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2; omega)
        _ = (∏ P ∈ Slg, P).natDegree := hdeg_prod.symm
        _ ≤ M.natDegree := hle_M
        _ ≤ m := hdeg
    calc (∑ P ∈ Slg, (2 : ℝ) ^ (-(P.natDegree : ℤ)))
        ≤ ∑ _P ∈ Slg, (2 : ℝ) ^ (-(D : ℤ)) := by
          refine Finset.sum_le_sum (fun P hP => ?_)
          have hgt : D ≤ P.natDegree := by have := (Finset.mem_filter.mp hP).2; omega
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hgt)
      _ = (Slg.card : ℝ) * ((2 : ℝ) ^ D)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, zpow_neg, zpow_natCast]
      _ ≤ (m : ℝ) * ((2 : ℝ) ^ D)⁻¹ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ 1 := by
          have hmD : (m : ℝ) ≤ (2 : ℝ) ^ D := by
            have : m ≤ 2 ^ D := by omega
            exact_mod_cast this
          have h2p : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
          rw [← div_eq_mul_inv, div_le_one h2p]
          exact hmD
  calc (∏ P ∈ Ssm, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) *
        (∏ P ∈ Slg, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))))
      ≤ (D : ℝ) * Real.exp 1 := mul_le_mul hsm_le hlg_le (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = Real.exp 1 * (D : ℝ) := mul_comm _ _

theorem eulerFacSqK_pointwise_bound {M : F2Poly} {m : ℕ} (hM : M ≠ 0) (hm : 2 ≤ m)
    (hdeg : M.natDegree ≤ m) :
    eulerFacSqK M ≤ (Real.exp 1) ^ 2 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 2 := by
  unfold eulerFacSqK
  have h := eulerFac_pointwise_bound hM hm hdeg
  have hnn : 0 ≤ ∏ P ∈ (irredSuppK M).filter (fun P => 2 ≤ P.natDegree),
      (1 + (qK F2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  calc _ ≤ (Real.exp 1 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ hnn h 2
    _ = _ := by ring

end PointwiseEulerBound

section OneLinearSelbergAP

noncomputable def oneSievePrimes (z : ℕ) (A : F2Poly) : Finset F2Poly :=
  (smoothPrimesK F2 z).filter (fun P => ¬ (P ∣ A))

noncomputable def oneSieveSupports (z : ℕ) (A : F2Poly) : Finset (Finset F2Poly) :=
  (oneSievePrimes z A).powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ z)

noncomputable def oneSelbergG (S : Finset F2Poly) : ℝ :=
  ∏ P ∈ S, (1 / (2 : ℝ) ^ P.natDegree)

noncomputable def oneSelbergH (S : Finset F2Poly) : ℝ :=
  ∏ P ∈ S, ((2 : ℝ) ^ P.natDegree - 1)

theorem oneSelbergH_pos {z : ℕ} {A : F2Poly} {S : Finset F2Poly}
    (hS : S ⊆ oneSievePrimes z A) : 0 < oneSelbergH S := by
  unfold oneSelbergH
  refine Finset.prod_pos (fun P hP => ?_)
  have hPs := mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp (hS hP)).1
  have hd : 1 ≤ P.natDegree := Irreducible.natDegree_pos hPs.2.1
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ P.natDegree := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by norm_num) hd
  linarith

theorem oneSelbergG_pos (S : Finset F2Poly) : 0 < oneSelbergG S :=
  Finset.prod_pos (fun _ _ => by positivity)

theorem oneSelbergG_union_eq (S₁ S₂ : Finset F2Poly) :
    oneSelbergG (S₁ ∪ S₂) =
      oneSelbergG S₁ * oneSelbergG S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, oneSelbergH E := by
  have h1 : oneSelbergG (S₁ ∪ S₂) * oneSelbergG (S₁ ∩ S₂) = oneSelbergG S₁ * oneSelbergG S₂ :=
    Finset.prod_union_inter
  have hinv : (oneSelbergG (S₁ ∩ S₂))⁻¹ = ∑ E ∈ (S₁ ∩ S₂).powerset, oneSelbergH E := by
    unfold oneSelbergG oneSelbergH
    rw [← Finset.prod_one_add (S₁ ∩ S₂), ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun P _ => ?_)
    have h2p : (0 : ℝ) < (2 : ℝ) ^ P.natDegree := by positivity
    field_simp [h2p.ne']; ring
  rw [← hinv, ← h1, mul_inv_cancel_right₀ (oneSelbergG_pos _).ne']

private theorem oneSelberg_mobius_inv (z : ℕ) (A : F2Poly) (y : Finset F2Poly → ℝ) :
    let U := oneSieveSupports z A
    let lam : Finset F2Poly → ℝ := fun S =>
      (oneSelbergG S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
    ∀ E₀ ∈ U, (∑ S ∈ U.filter (fun S => E₀ ⊆ S), lam S * oneSelbergG S) = y E₀ := by
  intro U lam E₀ hE₀
  have hrew : ∀ S ∈ U.filter (fun S => E₀ ⊆ S),
      lam S * oneSelbergG S = ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E := by
    intro S _; dsimp only [lam]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (oneSelbergG_pos S).ne', one_mul]
  rw [Finset.sum_congr rfl hrew]
  have hswap : (∑ S ∈ U.filter (fun S => E₀ ⊆ S), ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E) =
      ∑ E ∈ U.filter (fun E => E₀ ⊆ E),
        y E * ∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) := by
    calc _ = ∑ S ∈ U, ∑ E ∈ U, if E₀ ⊆ S ∧ S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          by_cases h1 : E₀ ⊆ S
          · rw [ite_eq_left h1, Finset.sum_filter]
            exact Finset.sum_congr rfl (fun E _ => by simp [h1])
          · rw [ite_eq_right h1]; symm; exact Finset.sum_eq_zero (fun E _ => by simp [h1])
      _ = ∑ E ∈ U, ∑ S ∈ U, if E₀ ⊆ S ∧ S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 := Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun E _ => ?_)
          by_cases h2 : E₀ ⊆ E
          · rw [ite_eq_left h2, Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
          · rw [ite_eq_right h2]
            refine Finset.sum_eq_zero (fun S _ => ?_)
            have hnot : ¬ (E₀ ⊆ S ∧ S ⊆ E) := fun ⟨a, b⟩ => h2 (a.trans b)
            simp [hnot]
  rw [hswap]
  rw [Finset.sum_eq_single E₀]
  · have hsing : U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E₀) = {E₀} := by
      ext S; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, h1, h2⟩ => Finset.Subset.antisymm h2 h1,
        fun h => by subst h; exact ⟨hE₀, Subset.rfl, Subset.rfl⟩⟩
    rw [hsing]; simp
  · intro E hE hne
    have hE0E : E₀ ⊆ E := (Finset.mem_filter.mp hE).2
    have hEU : E ∈ U := (Finset.mem_filter.mp hE).1
    have hbij : (∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card)) =
        ∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ T.card := by
      refine Finset.sum_bij (fun S _ => E \ S) ?_ ?_ ?_ ?_
      · intro S hS
        have ⟨h1, _⟩ := (Finset.mem_filter.mp hS).2
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff Subset.rfl h1)
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 := (Finset.mem_filter.mp hS₁).2.2
        have h2 := (Finset.mem_filter.mp hS₂).2.2
        have e1 : E \ (E \ S₁) = S₁ := Finset.sdiff_sdiff_eq_self h1
        have e2 : E \ (E \ S₂) = S₂ := Finset.sdiff_sdiff_eq_self h2
        rw [← e1, ← e2, heq]
      · intro T hT
        have hTE : T ⊆ E \ E₀ := Finset.mem_powerset.mp hT
        refine ⟨E \ T, Finset.mem_filter.mpr ⟨?_, ?_, Finset.sdiff_subset⟩,
          Finset.sdiff_sdiff_eq_self (hTE.trans Finset.sdiff_subset)⟩
        · have hm := Finset.mem_filter.mp hEU
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp hm.1)),
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)).trans hm.2⟩
        · intro x hx
          exact Finset.mem_sdiff.mpr ⟨hE0E hx, fun hxT => (Finset.mem_sdiff.mp (hTE hxT)).2 hx⟩
      · intro S hS
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_filter.mp hS).2.2]
    rw [hbij]
    have hne_sd : (E \ E₀).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hne (Finset.Subset.antisymm h hE0E))
    have hzero : (∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ T.card) = 0 := by
      have hbin := Finset.sum_powerset_neg_one_pow_card (x := E \ E₀)
      have hne_e : E \ E₀ ≠ ∅ := hne_sd.ne_empty
      have hcast : (∑ T ∈ (E \ E₀).powerset, (-1 : ℤ) ^ T.card) = 0 := by
        simpa [hne_e] using hbin
      exact_mod_cast hcast
    rw [hzero, mul_zero]
  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hE₀, Subset.rfl⟩) hnot

theorem oneSelberg_optimal_form (z : ℕ) (A : F2Poly) :
    let U := oneSieveSupports z A
    let J := ∑ E ∈ U, (oneSelbergH E)⁻¹
    0 < J ∧ ∃ lam : Finset F2Poly → ℝ, lam ∅ = 1 ∧
      (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * oneSelbergG (S₁ ∪ S₂)) = J⁻¹ := by
  intro U J
  have hEmpty : (∅ : Finset F2Poly) ∈ U := by simp [U, oneSieveSupports]
  have hHpos : ∀ E ∈ U, 0 < oneSelbergH E := fun _ hE =>
    oneSelbergH_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)
  have hJpos : 0 < J := by
    have h1 := Finset.single_le_sum (fun E hE => inv_nonneg.mpr (hHpos E hE).le) hEmpty
    have h0 : (oneSelbergH ∅)⁻¹ = 1 := by simp [oneSelbergH]
    linarith
  let y : Finset F2Poly → ℝ := fun E => (-1 : ℝ) ^ E.card / (oneSelbergH E * J)
  let lam : Finset F2Poly → ℝ := fun S =>
    (oneSelbergG S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
  have hmob := oneSelberg_mobius_inv z A y
  refine ⟨hJpos, lam, ?_, ?_⟩
  · dsimp only [lam, y]
    rw [show oneSelbergG ∅ = 1 from rfl, inv_one, one_mul,
      show U.filter (fun E => ∅ ⊆ E) = U by ext E; simp]
    have hterm : ∀ E ∈ U, (-1 : ℝ) ^ (E.card - (∅ : Finset F2Poly).card) *
        ((-1 : ℝ) ^ E.card / (oneSelbergH E * J)) = (oneSelbergH E)⁻¹ / J := fun E _ => by
      simp only [Finset.card_empty, Nat.sub_zero]
      have hsq : (-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ E.card * ((-1 : ℝ) ^ E.card / (oneSelbergH E * J))
          = ((-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card) / (oneSelbergH E * J) := by ring
        _ = (oneSelbergH E)⁻¹ / J := by rw [hsq]; field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self hJpos.ne']
  · have hdiag : (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * oneSelbergG (S₁ ∪ S₂)) =
        ∑ E ∈ U, oneSelbergH E * (∑ S ∈ U.filter (fun S => E ⊆ S), lam S * oneSelbergG S) ^ 2 := by
      simp_rw [oneSelbergG_union_eq]
      have hpt : ∀ S₁ ∈ U, ∀ S₂ ∈ U,
          lam S₁ * lam S₂ * (oneSelbergG S₁ * oneSelbergG S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, oneSelbergH E) =
          ∑ E ∈ U, if E ⊆ S₁ ∧ E ⊆ S₂ then oneSelbergH E * (lam S₁ * oneSelbergG S₁) * (lam S₂ * oneSelbergG S₂) else 0 := by
        intro S₁ hS₁ S₂ _; rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_filter]
        have hsub : (S₁ ∩ S₂).powerset ⊆ U := fun E hE => by
          have hm1 := Finset.mem_filter.mp hS₁
          have hES₁ : E ⊆ S₁ := (Finset.mem_powerset.mp hE).trans Finset.inter_subset_left
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hES₁.trans (Finset.mem_powerset.mp hm1.1)),
            (Finset.sum_le_sum_of_subset_of_nonneg hES₁ (fun _ _ _ => Nat.zero_le _)).trans hm1.2⟩
        have hfeq : U.filter (fun E => E ⊆ S₁ ∧ E ⊆ S₂) = (S₁ ∩ S₂).powerset := by
          ext E; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hsub (Finset.mem_powerset.mpr (Finset.subset_inter h.1 h.2)), h⟩⟩
        rw [hfeq]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      calc _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, ∑ E ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then oneSelbergH E * (lam S₁ * oneSelbergG S₁) * (lam S₂ * oneSelbergG S₂) else 0 :=
            Finset.sum_congr rfl (fun S₁ hS₁ => Finset.sum_congr rfl (fun S₂ hS₂ => hpt S₁ hS₁ S₂ hS₂))
        _ = ∑ E ∈ U, ∑ S₁ ∈ U, ∑ S₂ ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then oneSelbergH E * (lam S₁ * oneSelbergG S₁) * (lam S₂ * oneSelbergG S₂) else 0 := by
            rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
        _ = _ := Finset.sum_congr rfl (fun E _ => by
            rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun S₁ _ => ?_)
            by_cases h1 : E ⊆ S₁
            · rw [ite_eq_left h1, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl (fun S₂ _ => by
                by_cases h2 : E ⊆ S₂
                · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]; ring
                · simp [h2])
            · simp [h1])
    rw [hdiag, Finset.sum_congr rfl (fun E hE => by rw [hmob E hE])]
    have hterm : ∀ E ∈ U, oneSelbergH E * y E ^ 2 = (oneSelbergH E)⁻¹ / J ^ 2 := fun E hE => by
      dsimp only [y]
      have hsq : ((-1 : ℝ) ^ E.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hHne := (hHpos E hE).ne'
      rw [div_pow, hsq, mul_pow]
      field_simp [hHne, hJpos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, sq, div_mul_eq_div_div, div_self hJpos.ne', one_div]

theorem eulerFac1_pointwise_bound {M : F2Poly} {m : ℕ} (hM : M ≠ 0) (hm : 2 ≤ m)
    (hdeg : M.natDegree ≤ m) :
    (∏ P ∈ irredSuppK M, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ≤
      3 * Real.exp 1 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) := by
  have hpart : (∏ P ∈ irredSuppK M, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) =
      (∏ P ∈ (irredSuppK M).filter (fun P => P.natDegree = 1), (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) *
      (∏ P ∈ (irredSuppK M).filter (fun P => 2 ≤ P.natDegree), (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (irredSuppK M) (fun P => P.natDegree = 1)]
    congr 1; congr 1; ext P; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by have := Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK h1); omega⟩,
      fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
  rw [hpart]
  have hdeg1_sub : (irredSuppK M).filter (fun P => P.natDegree = 1) ⊆ monicIrredFinsetK F2 1 := by
    intro P hP
    have hm := Finset.mem_filter.mp hP
    exact mem_monicIrredFinsetK_iff.mpr ⟨monic_of_mem_irredSuppK hm.1,
      irreducible_of_mem_irredSuppK hm.1, hm.2⟩
  have hdeg1_le : (∏ P ∈ (irredSuppK M).filter (fun P => P.natDegree = 1),
      (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ≤ 3 := by
    have hcard : ((irredSuppK M).filter (fun P => P.natDegree = 1)).card ≤ 2 := by
      calc ((irredSuppK M).filter (fun P => P.natDegree = 1)).card
          ≤ (monicIrredFinsetK F2 1).card := Finset.card_le_card hdeg1_sub
        _ = Iq F2 1 := rfl
        _ ≤ 2 := by
            have hup := Iq_upper_bound (K := F2) (d := 1) le_rfl
            have hq : qK F2 = 2 := by unfold qK; norm_num
            rw [hq] at hup; omega
    have hprod_eq : (∏ P ∈ (irredSuppK M).filter (fun P => P.natDegree = 1),
        (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) =
        (3 / 2 : ℝ) ^ ((irredSuppK M).filter (fun P => P.natDegree = 1)).card := by
      rw [Finset.prod_congr rfl (fun P hP => show (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) = 3 / 2 by
        rw [(Finset.mem_filter.mp hP).2]; norm_num), Finset.prod_const]
    rw [hprod_eq]
    calc (3 / 2 : ℝ) ^ ((irredSuppK M).filter (fun P => P.natDegree = 1)).card
        ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hcard
      _ ≤ 3 := by norm_num
  have hdeg2_le := eulerFac_pointwise_bound hM hm hdeg
  have hq2 : (qK F2 : ℝ) = 2 := by unfold qK; norm_num
  simp_rw [hq2] at hdeg2_le
  have hnn2 : 0 ≤ ∏ P ∈ (irredSuppK M).filter (fun P => 2 ≤ P.natDegree),
      (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) := Finset.prod_nonneg (fun _ _ => by positivity)
  calc _ ≤ 3 * (Real.exp 1 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ)) :=
        mul_le_mul hdeg1_le hdeg2_le hnn2 (by norm_num)
    _ = _ := by ring

theorem oneSelberg_J_lower_bound (z : ℕ) {A : F2Poly} (hA : A ≠ 0) :
    let U := oneSieveSupports z A
    let J := ∑ E ∈ U, (oneSelbergH E)⁻¹
    let Efac := ∏ P ∈ irredSuppK A, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))
    ((z + 1 : ℕ) : ℝ) / (2 * Efac) ≤ J := by
  intro U J Efac
  have hEfac_pos : 0 < Efac := Finset.prod_pos (fun _ _ => by positivity)
  rw [div_le_iff₀ (by positivity)]
  have hterm_ge : ∀ E ∈ U, (2 : ℝ) ^ (-((∑ P ∈ E, P.natDegree : ℕ) : ℤ)) ≤ (oneSelbergH E)⁻¹ := by
    intro E hE
    unfold oneSelbergH
    rw [← Finset.prod_inv_distrib, zpow_neg, zpow_natCast, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P hP => ?_)
    have hPs := mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1) hP)).1
    have hd : 1 ≤ P.natDegree := Irreducible.natDegree_pos hPs.2.1
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ P.natDegree := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by norm_num) hd
    exact inv_anti₀ (by linarith) (by linarith)
  have hJ_ge_G : (∑ E ∈ U, (2 : ℝ) ^ (-((∑ P ∈ E, P.natDegree : ℕ) : ℤ))) ≤ J :=
    Finset.sum_le_sum hterm_ge
  set AllM : Finset F2Poly := (Finset.range (z + 1)).biUnion (fun k =>
    letI : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
    (Finset.univ : Finset (MonicDegK F2 k)).image Subtype.val)
  have hdisj : (Finset.range (z + 1) : Set ℕ).PairwiseDisjoint
      (fun k =>
        letI : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
        (Finset.univ : Finset (MonicDegK F2 k)).image Subtype.val) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro M hMi hMj
    obtain ⟨Mi, _, rfl⟩ := Finset.mem_image.mp hMi
    obtain ⟨Mj, _, heq⟩ := Finset.mem_image.mp hMj
    exact hij (Mi.2.2.symm.trans ((congrArg Polynomial.natDegree heq).symm.trans Mj.2.2))
  have hAll_sum : (∑ M ∈ AllM, (2 : ℝ) ^ (-(M.natDegree : ℤ))) = ((z + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_biUnion hdisj]
    have hk : ∀ k ∈ Finset.range (z + 1),
        (∑ M ∈ (letI : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
          (Finset.univ : Finset (MonicDegK F2 k)).image Subtype.val),
          (2 : ℝ) ^ (-(M.natDegree : ℤ))) = 1 := by
      intro k _
      let _ : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
      rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h),
        Finset.sum_congr rfl (fun M _ => by rw [M.2.2]),
        Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul]
      have hq : qK F2 = 2 := by unfold qK; norm_num
      rw [hq, zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    rw [Finset.sum_congr rfl hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hS_sum : (∑ S ∈ AllM, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))) ≤ 2 := by
    rw [Finset.sum_biUnion hdisj]
    have hk : ∀ k ∈ Finset.range (z + 1),
        (∑ S ∈ (letI : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
          (Finset.univ : Finset (MonicDegK F2 k)).image Subtype.val),
          (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))) = (1 / 2 : ℝ) ^ k := by
      intro k _
      let _ : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
      rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h),
        Finset.sum_congr rfl (fun S _ => by rw [S.2.2]),
        Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul]
      have hq : qK F2 = 2 := by unfold qK; norm_num
      rw [hq, show -(2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← pow_add, two_mul],
        one_div, inv_pow]
      field_simp
    rw [Finset.sum_congr rfl hk, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (z + 1) := by positivity
    have hrew : (((1 / 2 : ℝ) ^ (z + 1) - 1) / (1 / 2 - 1)) = 2 - 2 * (1 / 2 : ℝ) ^ (z + 1) := by ring
    rw [hrew]; linarith
  have hcover : AllM ⊆ ((irredSuppK A).powerset ×ˢ U ×ˢ AllM).image
      (fun p => (∏ P ∈ p.1, P) * (∏ P ∈ p.2.1, P) * p.2.2 ^ 2) := by
    intro M hM
    obtain ⟨k, hk, hMk⟩ := Finset.mem_biUnion.mp hM
    obtain ⟨Mm, _, rfl⟩ := Finset.mem_image.mp hMk
    have hMd : Mm.1.natDegree ≤ z := by rw [Mm.2.2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set Eall := (irredSuppK Mm.1).filter (fun P => Odd (multK Mm.1 P))
    set Ebad := Eall.filter (fun P => P ∣ A)
    set Egood := Eall.filter (fun P => ¬ (P ∣ A))
    set G := ∏ P ∈ irredSuppK Mm.1, P ^ (multK Mm.1 P / 2)
    have hM_fac : Mm.1 = (∏ P ∈ Ebad, P) * (∏ P ∈ Egood, P) * G ^ 2 := by
      have hsplitE : (∏ P ∈ Eall, P) = (∏ P ∈ Ebad, P) * (∏ P ∈ Egood, P) :=
        (Finset.prod_filter_mul_prod_filter_not Eall (fun P => P ∣ A) id).symm
      rw [← hsplitE, monic_eq_prod_irredSuppK Mm.2.1,
        ← Finset.prod_filter_mul_prod_filter_not (irredSuppK Mm.1) (fun P => Odd (multK Mm.1 P))]
      have hG2 : G ^ 2 = (∏ P ∈ Eall, P ^ (2 * (multK Mm.1 P / 2))) *
          (∏ P ∈ (irredSuppK Mm.1).filter (fun P => ¬ Odd (multK Mm.1 P)), P ^ (2 * (multK Mm.1 P / 2))) := by
        dsimp only [G]
        rw [← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not (irredSuppK Mm.1) (fun P => Odd (multK Mm.1 P))]
        congr 1 <;> exact Finset.prod_congr rfl (fun _ _ => by rw [← pow_mul, mul_comm])
      rw [hG2, ← mul_assoc, ← Finset.prod_mul_distrib]; congr 1
      · exact Finset.prod_congr rfl (fun P hP => by
          rw [← pow_succ']; congr 1; rcases (Finset.mem_filter.mp hP).2 with ⟨r, hr⟩; omega)
      · exact Finset.prod_congr rfl (fun P hP => by
          congr 1; rcases Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hP).2 with ⟨r, hr⟩; omega)
    have hEbad_mem : Ebad ∈ (irredSuppK A).powerset := by
      refine Finset.mem_powerset.mpr (fun P hP => ?_)
      have h1 := Finset.mem_filter.mp hP
      have h2 := (Finset.mem_filter.mp h1.1).1
      exact (mem_irredSuppK_iff hA).mpr ⟨monic_of_mem_irredSuppK h2, irreducible_of_mem_irredSuppK h2, h1.2⟩
    have hEgood_mem : Egood ∈ U := by
      have hsub : Egood ⊆ oneSievePrimes z A := fun P hP => by
        have h1 := Finset.mem_filter.mp hP
        have h2 := (Finset.mem_filter.mp h1.1).1
        have hPr := prime_of_mem_irredSuppK h2
        have hPM := (dvd_iff_multK_pos (monic_of_mem_irredSuppK h2) hPr Mm.2.1.ne_zero).mpr (multK_pos_of_mem_irredSuppK h2)
        exact Finset.mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨monic_of_mem_irredSuppK h2, hPr.irreducible,
          le_trans (Polynomial.natDegree_le_of_dvd hPM Mm.2.1.ne_zero) hMd⟩, h1.2⟩
      have hdeg : (∑ P ∈ Egood, P.natDegree) ≤ z := by
        have hmon_eg : ∀ P ∈ Egood, P.Monic := fun P hP =>
          monic_of_mem_irredSuppK (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
        rw [← Polynomial.natDegree_prod_of_monic Egood (fun P => P) hmon_eg]
        exact le_trans (Polynomial.natDegree_le_of_dvd ⟨(∏ P ∈ Ebad, P) * G ^ 2, by rw [hM_fac]; ring⟩
          Mm.2.1.ne_zero) hMd
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hdeg⟩
    have hGm : G.Monic := Polynomial.monic_prod_of_monic _ _ (fun P hP => (monic_of_mem_irredSuppK hP).pow _)
    have hGd : G.natDegree ≤ z := by
      have hdvdG2 : G ^ 2 ∣ Mm.1 := ⟨(∏ P ∈ Ebad, P) * (∏ P ∈ Egood, P), by rw [hM_fac]; ring⟩
      have hle := Polynomial.natDegree_le_of_dvd hdvdG2 Mm.2.1.ne_zero
      rw [hGm.natDegree_pow] at hle; omega
    let _ : Fintype (MonicDegK F2 G.natDegree) := fintypeMonicDegK F2 _
    exact Finset.mem_image.mpr ⟨(Ebad, Egood, G), Finset.mem_product.mpr ⟨hEbad_mem,
      Finset.mem_product.mpr ⟨hEgood_mem, Finset.mem_biUnion.mpr ⟨G.natDegree, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨⟨G, hGm, rfl⟩, Finset.mem_univ _, rfl⟩⟩⟩⟩, hM_fac.symm⟩
  have hEfac_eq : Efac = ∑ E ∈ (irredSuppK A).powerset, (2 : ℝ) ^ (-((∑ P ∈ E, P.natDegree : ℕ) : ℤ)) := by
    dsimp only [Efac]; rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl (fun E _ => ?_)
    simp_rw [zpow_neg, zpow_natCast]
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum_le : ((z + 1 : ℕ) : ℝ) ≤
      (∑ E ∈ (irredSuppK A).powerset, (2 : ℝ) ^ (-((∑ P ∈ E, P.natDegree : ℕ) : ℤ))) *
      (∑ E ∈ U, (2 : ℝ) ^ (-((∑ P ∈ E, P.natDegree : ℕ) : ℤ))) *
      (∑ S ∈ AllM, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))) := by
    rw [← hAll_sum]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun M : F2Poly => (2 : ℝ) ^ (-(M.natDegree : ℤ)))
      hcover (fun _ _ _ => by positivity)
    have h2 := Finset.sum_image_le_of_nonneg
      (g := fun p : Finset F2Poly × Finset F2Poly × F2Poly => (∏ P ∈ p.1, P) * (∏ P ∈ p.2.1, P) * p.2.2 ^ 2)
      (f := fun M : F2Poly => (2 : ℝ) ^ (-(M.natDegree : ℤ)))
      (s := (irredSuppK A).powerset ×ˢ U ×ˢ AllM) (fun _ _ => by positivity)
    refine (h1.trans h2).trans_eq ?_
    rw [Finset.sum_product, mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun Eb hEb => ?_)
    rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Eg hEg => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun G hG => ?_)
    have hEbm : ∀ P ∈ Eb, P.Monic := fun P hP => monic_of_mem_irredSuppK (Finset.mem_powerset.mp hEb hP)
    have hEgm : ∀ P ∈ Eg, P.Monic := fun P hP => (mem_smoothPrimesK_iff.mp
      (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hEg).1) hP)).1).1
    obtain ⟨g, _, hGm'⟩ := Finset.mem_biUnion.mp hG
    obtain ⟨Gm, _, rfl⟩ := Finset.mem_image.mp hGm'
    have hm1 := Polynomial.monic_prod_of_monic Eb (fun P => P) hEbm
    have hm2 := Polynomial.monic_prod_of_monic Eg (fun P => P) hEgm
    dsimp only
    rw [Polynomial.natDegree_mul (hm1.mul hm2).ne_zero (Gm.2.1.pow 2).ne_zero,
      Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero,
      Polynomial.natDegree_prod_of_monic Eb (fun P => P) hEbm,
      Polynomial.natDegree_prod_of_monic Eg (fun P => P) hEgm,
      Gm.2.1.natDegree_pow,
      show -(((∑ P ∈ Eb, P.natDegree) + (∑ P ∈ Eg, P.natDegree) + 2 * Gm.1.natDegree : ℕ) : ℤ) =
        -((∑ P ∈ Eb, P.natDegree : ℕ) : ℤ) + (-((∑ P ∈ Eg, P.natDegree : ℕ) : ℤ) + -(2 * Gm.1.natDegree : ℤ)) by
          push_cast; ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hnnG : 0 ≤ ∑ E ∈ U, (2 : ℝ) ^ (-((∑ P ∈ E, P.natDegree : ℕ) : ℤ)) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hnnS : 0 ≤ ∑ S ∈ AllM, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ)) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  rw [← hEfac_eq] at hsum_le
  have hprod_le : Efac * (∑ E ∈ U, (2 : ℝ) ^ (-((∑ P ∈ E, P.natDegree : ℕ) : ℤ))) *
      (∑ S ∈ AllM, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))) ≤ Efac * J * 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hJ_ge_G hEfac_pos.le) hS_sum hnnS
      (mul_nonneg hEfac_pos.le (hnnG.trans hJ_ge_G))
  linarith

theorem card_degreeLT_one_linear_dvd {N : ℕ} {A r : F2Poly} (S : Finset F2Poly)
    (hmon : ∀ P ∈ S, P.Monic) (hpr : ∀ P ∈ S, Prime P) (hnd : ∀ P ∈ S, ¬ (P ∣ A))
    (hdeg : (∑ P ∈ S, P.natDegree) ≤ N) :
    letI : Fintype (Polynomial.degreeLT F2 N) := fintypeDegreeLTK F2 N
    (((Finset.univ : Finset (Polynomial.degreeLT F2 N)).filter
      (fun t => (∏ P ∈ S, P) ∣ A * t.1 + r)).card : ℝ) = (2 : ℝ) ^ N * oneSelbergG S := by
  let _ : Fintype (Polynomial.degreeLT F2 N) := fintypeDegreeLTK F2 N
  set D := ∏ P ∈ S, P
  have hDm : D.Monic := Polynomial.monic_prod_of_monic S id hmon
  have hDd : D.natDegree = ∑ P ∈ S, P.natDegree := Polynomial.natDegree_prod_of_monic S id hmon
  have hcop : IsCoprime A D := IsCoprime.prod_right (fun P hP =>
    ((hpr P hP).irreducible.coprime_iff_not_dvd.mpr (hnd P hP)).symm)
  obtain ⟨u, v, huv⟩ := hcop
  have hu : D ∣ A * u - 1 := ⟨-v, by linear_combination huv⟩
  set t0 := (u * r) %ₘ D
  have ht0_mod : t0 %ₘ D = t0 := by
    rw [Polynomial.modByMonic_eq_self_iff hDm]
    exact Polynomial.degree_modByMonic_lt (u * r) hDm
  have ht0_dvd : D ∣ A * t0 + r := by
    have hrem : D ∣ t0 - u * r := ⟨-(u * r /ₘ D), by linear_combination Polynomial.modByMonic_add_div (u * r) D⟩
    have h2 : (2 : F2Poly) = 0 := two_eq_zero_polyK (K := F2)
    rw [show A * t0 + r = A * (t0 - u * r) + (A * u - 1) * r + 2 * r by ring, h2, zero_mul, add_zero]
    exact dvd_add (dvd_mul_of_dvd_right hrem _) (dvd_mul_of_dvd_left hu _)
  have hiff : ∀ t : F2Poly, (D ∣ A * t + r) ↔ t %ₘ D = t0 := fun t => by
    constructor
    · intro hd
      have hdiff : D ∣ A * (t - t0) := by
        have hrew : A * (t - t0) = (A * t + r) - (A * t0 + r) := by ring
        rw [hrew]; exact dvd_sub hd ht0_dvd
      have hdt : D ∣ t - t0 := by
        obtain ⟨k, hk⟩ := hdiff
        exact ⟨u * k + v * (t - t0), by linear_combination u * hk - (t - t0) * huv⟩
      have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr hdt
      rw [Polynomial.sub_modByMonic, sub_eq_zero] at hmod
      rw [hmod, ht0_mod]
    · intro hmod
      have hdt : D ∣ t - t0 := by
        rw [← Polynomial.modByMonic_eq_zero_iff_dvd hDm, Polynomial.sub_modByMonic, hmod,
          ht0_mod, sub_self]
      have hrew : A * t + r = A * (t - t0) + (A * t0 + r) := by ring
      rw [hrew]; exact dvd_add (dvd_mul_of_dvd_right hdt _) ht0_dvd
  set M := N - D.natDegree
  let _ : Fintype (Polynomial.degreeLT F2 M) := fintypeDegreeLTK F2 M
  have hcard_eq : ((Finset.univ : Finset (Polynomial.degreeLT F2 N)).filter
      (fun t => D ∣ A * t.1 + r)).card = Fintype.card (Polynomial.degreeLT F2 M) := by
    symm
    refine Finset.card_bij (fun (q : Polynomial.degreeLT F2 M) _ =>
      (⟨q.1 * D + t0, by
        rw [Polynomial.mem_degreeLT]
        refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · by_cases hq0 : q.1 = 0
          · rw [hq0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq0 hDm.ne_zero),
              Polynomial.natDegree_mul hq0 hDm.ne_zero]
            have hlt := natDegree_lt_of_mem_degreeLTK q.2 hq0
            exact WithBot.coe_lt_coe.mpr (show q.1.natDegree + D.natDegree < N by dsimp only [M] at hlt; omega)
        · exact (Polynomial.degree_modByMonic_lt (u * r) hDm).trans_le
            (by rw [Polynomial.degree_eq_natDegree hDm.ne_zero]; exact WithBot.coe_le_coe.mpr (show D.natDegree ≤ N by omega))⟩ : Polynomial.degreeLT F2 N)) ?_ ?_ ?_
    · intro q _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr ?_⟩
      rw [Polynomial.add_modByMonic,
        (Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr (dvd_mul_left D q.1),
        zero_add, ht0_mod]
    · intro q1 _ q2 _ heq
      have hv : q1.1 * D + t0 = q2.1 * D + t0 := congrArg Subtype.val heq
      exact Subtype.ext (mul_right_cancel₀ hDm.ne_zero (add_right_cancel hv))
    · intro t ht
      have hmod := (hiff t.1).mp (Finset.mem_filter.mp ht).2
      have hdiv := Polynomial.modByMonic_add_div t.1 D
      rw [hmod] at hdiv
      have hqmem : t.1 /ₘ D ∈ Polynomial.degreeLT F2 M := by
        rw [Polynomial.mem_degreeLT]
        by_cases hq0 : t.1 /ₘ D = 0
        · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hq0]
          have hlt_t0 : t0.degree < (D * (t.1 /ₘ D)).degree := by
            refine (Polynomial.degree_modByMonic_lt (u * r) hDm).trans_le ?_
            rw [Polynomial.degree_eq_natDegree hDm.ne_zero,
              Polynomial.degree_eq_natDegree (mul_ne_zero hDm.ne_zero hq0),
              Polynomial.natDegree_mul hDm.ne_zero hq0]
            exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
          have htne : t.1 ≠ 0 := by
            intro h0; rw [h0, Polynomial.zero_divByMonic] at hq0; exact hq0 rfl
          have hd_eq : t.1.natDegree = (D * (t.1 /ₘ D)).natDegree := by
            have hdeg := Polynomial.degree_add_eq_right_of_degree_lt hlt_t0
            rw [hdiv] at hdeg
            exact Polynomial.natDegree_eq_of_degree_eq hdeg
          rw [Polynomial.natDegree_mul hDm.ne_zero hq0] at hd_eq
          have htlt := natDegree_lt_of_mem_degreeLTK t.2 htne
          exact WithBot.coe_lt_coe.mpr (show (t.1 /ₘ D).natDegree < M by dsimp only [M]; omega)
      refine ⟨⟨t.1 /ₘ D, hqmem⟩, Finset.mem_univ _, Subtype.ext ?_⟩
      dsimp only; rw [mul_comm, add_comm]; exact hdiv
  rw [hcard_eq, card_degreeLTK]
  have hq : qK F2 = 2 := by unfold qK; norm_num
  rw [hq, Nat.cast_pow, Nat.cast_ofNat]
  unfold oneSelbergG
  simp_rw [one_div]
  rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← hDd,
    show (2 : ℝ) ^ N = (2 : ℝ) ^ M * (2 : ℝ) ^ D.natDegree by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]]
  field_simp

theorem selberg_one_linear_ap_F2 {N z : ℕ} (hzN : 2 * z ≤ N)
    {A r : F2Poly} (hA : A ≠ 0) :
    letI : Fintype (Polynomial.degreeLT F2 N) := fintypeDegreeLTK F2 N
    (((Finset.univ : Finset (Polynomial.degreeLT F2 N)).filter
        (fun t => Irreducible (A * t.1 + r) ∧ z < (A * t.1 + r).natDegree)).card : ℝ) ≤
      (2 : ℝ) ^ N * 2 * (∏ P ∈ irredSuppK A, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) /
        ((z + 1 : ℕ) : ℝ) := by
  let _ : Fintype (Polynomial.degreeLT F2 N) := fintypeDegreeLTK F2 N
  set U := oneSieveSupports z A
  set J := ∑ E ∈ U, (oneSelbergH E)⁻¹
  set Efac := ∏ P ∈ irredSuppK A, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))
  obtain ⟨hJpos, lam, hlam0, hquad⟩ := oneSelberg_optimal_form z A
  set Tgood := (Finset.univ : Finset (Polynomial.degreeLT F2 N)).filter
    (fun t => Irreducible (A * t.1 + r) ∧ z < (A * t.1 + r).natDegree)
  have hpt_ge : ∀ t ∈ Tgood, (1 : ℝ) ≤
      (∑ S ∈ U, if (∏ P ∈ S, P) ∣ A * t.1 + r then lam S else 0) ^ 2 := by
    intro t ht; obtain ⟨hI, hd⟩ := (Finset.mem_filter.mp ht).2
    have honly : ∀ S ∈ U, ((∏ P ∈ S, P) ∣ A * t.1 + r) → S = ∅ := by
      intro S hS hdvd; by_contra hne
      obtain ⟨P, hPS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hPm := Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hPS)
      have hPs := mem_smoothPrimesK_iff.mp hPm.1
      have hPpr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPs.2.1
      have hdP : P ∣ A * t.1 + r := dvd_trans (Finset.dvd_prod_of_mem id hPS) hdvd
      rcases hI.dvd_iff.mp hdP with hu | hass
      · exact hPpr.not_isUnit hu
      · obtain ⟨u, hu⟩ := hass
        have hdu := congrArg Polynomial.natDegree hu
        rw [Polynomial.natDegree_mul hI.ne_zero u.ne_zero, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero] at hdu
        omega
    have hsum1 : (∑ S ∈ U, if (∏ P ∈ S, P) ∣ A * t.1 + r then lam S else 0) = 1 := by
      rw [Finset.sum_eq_single ∅]
      · simp [hlam0]
      · intro S hS hne; rw [ite_eq_right (fun hd => hne (honly S hS hd))]
      · intro hnot; exact absurd (by simp [U, oneSieveSupports]) hnot
    rw [hsum1]; norm_num
  have hcard_le : (Tgood.card : ℝ) ≤ (2 : ℝ) ^ N * J⁻¹ := by
    calc (Tgood.card : ℝ) = ∑ _t ∈ Tgood, (1 : ℝ) := by simp
      _ ≤ ∑ t : Polynomial.degreeLT F2 N,
            (∑ S ∈ U, if (∏ P ∈ S, P) ∣ A * t.1 + r then lam S else 0) ^ 2 :=
          (Finset.sum_le_sum hpt_ge).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
      _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ *
            (((Finset.univ : Finset (Polynomial.degreeLT F2 N)).filter
              (fun t => (∏ P ∈ S₁ ∪ S₂, P) ∣ A * t.1 + r)).card : ℝ) := by
          have hsq : ∀ t : Polynomial.degreeLT F2 N,
              (∑ S ∈ U, if (∏ P ∈ S, P) ∣ A * t.1 + r then lam S else 0) ^ 2 =
              ∑ S₁ ∈ U, ∑ S₂ ∈ U,
                if (∏ P ∈ S₁ ∪ S₂, P) ∣ A * t.1 + r then lam S₁ * lam S₂ else 0 := fun t => by
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_); rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
            have hmon : ∀ S ∈ U, ∀ P ∈ S, P.Monic := fun S hS P hP =>
              (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hP)).1).1
            have hpr : ∀ S ∈ U, ∀ P ∈ S, Prime P := fun S hS P hP =>
              UniqueFactorizationMonoid.irreducible_iff_prime.mp
                (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hP)).1).2.1
            have hiff : ((∏ P ∈ S₁, P) ∣ A * t.1 + r ∧ (∏ P ∈ S₂, P) ∣ A * t.1 + r) ↔
                (∏ P ∈ S₁ ∪ S₂, P) ∣ A * t.1 + r := by
              rw [prod_monic_primes_dvd_iff_K (hmon S₁ hS₁) (hpr S₁ hS₁),
                prod_monic_primes_dvd_iff_K (hmon S₂ hS₂) (hpr S₂ hS₂),
                prod_monic_primes_dvd_iff_K (fun P hP => (Finset.mem_union.mp hP).elim (hmon S₁ hS₁ P) (hmon S₂ hS₂ P))
                  (fun P hP => (Finset.mem_union.mp hP).elim (hpr S₁ hS₁ P) (hpr S₂ hS₂ P))]
              exact ⟨fun ⟨h1, h2⟩ P hP => (Finset.mem_union.mp hP).elim (h1 P) (h2 P),
                fun h => ⟨fun P hP => h P (Finset.mem_union_left _ hP), fun P hP => h P (Finset.mem_union_right _ hP)⟩⟩
            by_cases h1 : (∏ P ∈ S₁, P) ∣ A * t.1 + r
            · by_cases h2 : (∏ P ∈ S₂, P) ∣ A * t.1 + r
              · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
              · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun hu => h2 (hiff.mpr hu).2)]
            · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun hu => h1 (hiff.mpr hu).1)]
          simp_rw [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun S₁ _ => ?_)
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun S₂ _ => by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm])
      _ = (2 : ℝ) ^ N * ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * oneSelbergG (S₁ ∪ S₂) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
          have hmon : ∀ P ∈ S₁ ∪ S₂, P.Monic := fun P hP => (Finset.mem_union.mp hP).elim
            (fun h => (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) h)).1).1)
            (fun h => (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) h)).1).1)
          have hpr : ∀ P ∈ S₁ ∪ S₂, Prime P := fun P hP => (Finset.mem_union.mp hP).elim
            (fun h => UniqueFactorizationMonoid.irreducible_iff_prime.mp
              (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) h)).1).2.1)
            (fun h => UniqueFactorizationMonoid.irreducible_iff_prime.mp
              (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) h)).1).2.1)
          have hnd : ∀ P ∈ S₁ ∪ S₂, ¬ P ∣ A := fun P hP => (Finset.mem_union.mp hP).elim
            (fun h => (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) h)).2)
            (fun h => (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) h)).2)
          have hdeg : (∑ P ∈ S₁ ∪ S₂, P.natDegree) ≤ N := by
            have h1 := (Finset.mem_filter.mp hS₁).2; have h2 := (Finset.mem_filter.mp hS₂).2
            have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := Polynomial.natDegree); omega
          rw [card_degreeLT_one_linear_dvd (S₁ ∪ S₂) hmon hpr hnd hdeg]; ring
      _ = (2 : ℝ) ^ N * J⁻¹ := by rw [hquad]
  have hJlo := oneSelberg_J_lower_bound z hA
  have hEfac_pos : 0 < Efac := Finset.prod_pos (fun _ _ => by positivity)
  have hpos_num : (0 : ℝ) < ((z + 1 : ℕ) : ℝ) := by positivity
  have hJinv : J⁻¹ ≤ 2 * Efac / ((z + 1 : ℕ) : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hJpos, div_mul_eq_mul_div, one_le_div hpos_num]
    rw [div_le_iff₀ (by positivity)] at hJlo; linarith
  calc (Tgood.card : ℝ) ≤ (2 : ℝ) ^ N * J⁻¹ := hcard_le
    _ ≤ (2 : ℝ) ^ N * (2 * Efac / ((z + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hJinv (by positivity)
    _ = _ := by ring

end OneLinearSelbergAP

section TripleAlmostPrime

def HasLargePrime (m J0 : ℕ) (F : F2Poly) : Prop :=
  ∃ S P : F2Poly, F = S * P ∧ S.Monic ∧ S.natDegree ≤ J0 ∧ P.Monic ∧ Irreducible P ∧ m - J0 ≤ P.natDegree

private theorem monic_gcd_F2 (A B : F2Poly) (hA : A.Monic) (_hB : B.Monic) :
    (EuclideanDomain.gcd A B).Monic := by
  have hne : EuclideanDomain.gcd A B ≠ 0 := by
    intro h0
    have hA0 := EuclideanDomain.gcd_dvd_left A B
    rw [h0, zero_dvd_iff] at hA0
    exact hA.ne_zero hA0
  have hlc : (EuclideanDomain.gcd A B).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  rw [Polynomial.Monic]
  rcases f2_eq_zero_or_one (EuclideanDomain.gcd A B).leadingCoeff with h0 | h1
  · exact absurd h0 hlc
  · exact h1

private theorem isCoprime_divByMonic_gcd_F2 {A B : F2Poly} (hA : A.Monic) (hB : B.Monic) :
    let g := EuclideanDomain.gcd A B
    IsCoprime (A /ₘ g) (B /ₘ g) := by
  intro g
  have hgm := monic_gcd_F2 A B hA hB
  have hgA : g * (A /ₘ g) = A := by
    have h := Polynomial.modByMonic_add_div A g
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr (EuclideanDomain.gcd_dvd_left A B), zero_add] at h
    exact h
  have hgB : g * (B /ₘ g) = B := by
    have h := Polynomial.modByMonic_add_div B g
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr (EuclideanDomain.gcd_dvd_right A B), zero_add] at h
    exact h
  have hbez := EuclideanDomain.gcd_eq_gcd_ab A B
  refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
  apply mul_left_cancel₀ hgm.ne_zero
  calc g * (EuclideanDomain.gcdA A B * (A /ₘ g) + EuclideanDomain.gcdB A B * (B /ₘ g))
      = (g * (A /ₘ g)) * EuclideanDomain.gcdA A B + (g * (B /ₘ g)) * EuclideanDomain.gcdB A B := by ring
    _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [hgA, hgB]
    _ = g * 1 := by rw [← hbez, mul_one]

private theorem monic_divByMonic_of_dvd {A g : F2Poly} (hA : A.Monic) (hg : g.Monic) (hdvd : g ∣ A) :
    (A /ₘ g).Monic := by
  have hmul : g * (A /ₘ g) = A := by
    have h := Polynomial.modByMonic_add_div A g
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hg).mpr hdvd, zero_add] at h
    exact h
  have hne : A /ₘ g ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; exact hA.ne_zero hmul.symm
  have hlc : (A /ₘ g).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  rw [Polynomial.Monic]
  rcases f2_eq_zero_or_one (A /ₘ g).leadingCoeff with h0 | h1
  · exact absurd h0 hlc
  · exact h1

private theorem sum_inv_pow_monic_le (J0 : ℕ) :
    (∑ S ∈ (Finset.range (J0 + 1)).biUnion (fun k =>
      letI : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
      (Finset.univ : Finset (MonicDegK F2 k)).image Subtype.val),
      (2 : ℝ) ^ (-(S.natDegree : ℤ))) = ((J0 + 1 : ℕ) : ℝ) := by
  have hdisj : (Finset.range (J0 + 1) : Set ℕ).PairwiseDisjoint
      (fun k =>
        letI : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
        (Finset.univ : Finset (MonicDegK F2 k)).image Subtype.val) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro M hMi hMj
    obtain ⟨Mi, _, rfl⟩ := Finset.mem_image.mp hMi
    obtain ⟨Mj, _, heq⟩ := Finset.mem_image.mp hMj
    exact hij (Mi.2.2.symm.trans ((congrArg Polynomial.natDegree heq).symm.trans Mj.2.2))
  rw [Finset.sum_biUnion hdisj]
  have hk : ∀ k ∈ Finset.range (J0 + 1),
      (∑ M ∈ (letI : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
        (Finset.univ : Finset (MonicDegK F2 k)).image Subtype.val),
        (2 : ℝ) ^ (-(M.natDegree : ℤ))) = 1 := fun k _ => by
    let _ : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h),
      Finset.sum_congr rfl (fun M _ => by rw [M.2.2]),
      Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul]
    have hq : qK F2 = 2 := by unfold qK; norm_num
    rw [hq, zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]; field_simp
  rw [Finset.sum_congr rfl hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private theorem sum_inv_sq_pow_monic_le (J0 : ℕ) :
    (∑ S ∈ (Finset.range (J0 + 1)).biUnion (fun k =>
      letI : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
      (Finset.univ : Finset (MonicDegK F2 k)).image Subtype.val),
      (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))) ≤ 2 := by
  have hdisj : (Finset.range (J0 + 1) : Set ℕ).PairwiseDisjoint
      (fun k =>
        letI : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
        (Finset.univ : Finset (MonicDegK F2 k)).image Subtype.val) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro M hMi hMj
    obtain ⟨Mi, _, rfl⟩ := Finset.mem_image.mp hMi
    obtain ⟨Mj, _, heq⟩ := Finset.mem_image.mp hMj
    exact hij (Mi.2.2.symm.trans ((congrArg Polynomial.natDegree heq).symm.trans Mj.2.2))
  rw [Finset.sum_biUnion hdisj]
  have hk : ∀ k ∈ Finset.range (J0 + 1),
      (∑ S ∈ (letI : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
        (Finset.univ : Finset (MonicDegK F2 k)).image Subtype.val),
        (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))) = (1 / 2 : ℝ) ^ k := fun k _ => by
    let _ : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
    rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h),
      Finset.sum_congr rfl (fun S _ => by rw [S.2.2]),
      Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul]
    have hq : qK F2 = 2 := by unfold qK; norm_num
    rw [hq, show -(2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← pow_add, two_mul],
      one_div, inv_pow]; field_simp
  rw [Finset.sum_congr rfl hk, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (J0 + 1) := by positivity
  have hrew : (((1 / 2 : ℝ) ^ (J0 + 1) - 1) / (1 / 2 - 1)) = 2 - 2 * (1 / 2 : ℝ) ^ (J0 + 1) := by ring
  rw [hrew]; linarith

set_option maxHeartbeats 800000 in
theorem card_triple_almost_prime_le {m J0 : ℕ} (hm : 4 * J0 + 16 ≤ m)
    {a0 b0 c0 : F2Poly} (ha0 : a0.natDegree ≤ m) (hb0 : b0.natDegree ≤ m) (hc0 : c0.natDegree ≤ m) :
    letI : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
    (((Finset.univ : Finset (Polynomial.degreeLT F2 m × Polynomial.degreeLT F2 m)).filter
      (fun p => HasLargePrime m J0 (a0 + p.1.1) ∧ HasLargePrime m J0 (b0 + p.2.1) ∧
        HasLargePrime m J0 (c0 + p.1.1 + p.2.1))).card : ℝ) / (2 : ℝ) ^ (2 * m) ≤
      (2 : ℝ) ^ (-(m : ℤ)) +
      (2 : ℝ) * 10 ^ 8 * ((J0 + 1 : ℕ) : ℝ) ^ 3 *
        ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3 := by
  let _ : Fintype (Polynomial.degreeLT F2 m) := fintypeDegreeLTK F2 m
  set δ := a0 + b0 + c0
  have hδ_deg : δ.natDegree ≤ m := by
    calc (a0 + b0 + c0).natDegree
        ≤ max (a0 + b0).natDegree c0.natDegree := Polynomial.natDegree_add_le _ _
      _ ≤ max (max a0.natDegree b0.natDegree) c0.natDegree := max_le_max_right _ (Polynomial.natDegree_add_le _ _)
      _ ≤ m := max_le (max_le ha0 hb0) hc0
  set T := (Finset.univ : Finset (Polynomial.degreeLT F2 m × Polynomial.degreeLT F2 m)).filter
    (fun p => HasLargePrime m J0 (a0 + p.1.1) ∧ HasLargePrime m J0 (b0 + p.2.1) ∧
      HasLargePrime m J0 (c0 + p.1.1 + p.2.1))
  set Tzero := T.filter (fun p => a0 + p.1.1 + δ = 0)
  set Tmain := T.filter (fun p => a0 + p.1.1 + δ ≠ 0)
  have hT_split : T.card ≤ Tzero.card + Tmain.card := by
    have hsub : T ⊆ Tzero ∪ Tmain := fun p hp => by
      by_cases h0 : a0 + p.1.1 + δ = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h0⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Tzero has at most 2^m elements (unique x = a0 + delta, arbitrary y)
  have hTzero_le : (Tzero.card : ℝ) / (2 : ℝ) ^ (2 * m) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    have hcard : Tzero.card ≤ 2 ^ m := by
      have hsub : Tzero.image Prod.snd ⊆ Finset.univ := Finset.subset_univ _
      have hinj : ∀ p1 ∈ Tzero, ∀ p2 ∈ Tzero, p1.2 = p2.2 → p1 = p2 := by
        intro p1 hp1 p2 hp2 hy
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        have hx1 : p1.1.1 = p2.1.1 := by
          have : (a0 + p1.1.1 + δ) - (a0 + p2.1.1 + δ) = 0 := by rw [h1, h2, sub_self]
          have hsub : (a0 + p1.1.1 + δ) - (a0 + p2.1.1 + δ) = p1.1.1 - p2.1.1 := by ring
          rw [hsub, sub_eq_zero] at this; exact this
        exact Prod.ext (Subtype.ext hx1) hy
      calc Tzero.card = (Tzero.image Prod.snd).card := (Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h)).symm
        _ ≤ (Finset.univ : Finset (Polynomial.degreeLT F2 m)).card := Finset.card_le_card hsub
        _ = 2 ^ m := by rw [Finset.card_univ, card_degreeLTK]; unfold qK; norm_num
    rw [zpow_neg, zpow_natCast, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * m)),
      show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add, two_mul],
      inv_mul_cancel_left₀ (by positivity)]
    exact_mod_cast hcard
  -- For Tmain, fiber over 5-tuple (h0, g', S0', S1', S2') in AllJ^5
  set AllJ : Finset F2Poly := (Finset.range (J0 + 1)).biUnion (fun k =>
    letI : Fintype (MonicDegK F2 k) := fintypeMonicDegK F2 k
    (Finset.univ : Finset (MonicDegK F2 k)).image Subtype.val)
  have hAllJ_mem : ∀ Q : F2Poly, Q.Monic → Q.natDegree ≤ J0 → Q ∈ AllJ := fun Q hQm hQd => by
    let _ : Fintype (MonicDegK F2 Q.natDegree) := fintypeMonicDegK F2 Q.natDegree
    exact Finset.mem_biUnion.mpr ⟨Q.natDegree, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨⟨Q, hQm, rfl⟩, Finset.mem_univ _, rfl⟩⟩
  have hAllJ_mon : ∀ Q ∈ AllJ, Q.Monic ∧ Q.natDegree ≤ J0 := fun Q hQ => by
    obtain ⟨k, hk, hQk⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨Qm, _, rfl⟩ := Finset.mem_image.mp hQk
    exact ⟨Qm.2.1, by rw [Qm.2.2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩
  set Tuples := AllJ ×ˢ AllJ ×ˢ AllJ ×ˢ AllJ ×ˢ AllJ
  let Fib : (F2Poly × F2Poly × F2Poly × F2Poly × F2Poly) →
      Finset (Polynomial.degreeLT F2 m × Polynomial.degreeLT F2 m) := fun tup =>
    let h0 := tup.1
    let g' := tup.2.1
    let S0' := tup.2.2.1
    let S1' := tup.2.2.2.1
    let S2' := tup.2.2.2.2
    let g := h0 * g'
    let S0 := h0 * S0'
    let S1 := g * S1'
    let S2 := g * S2'
    Tmain.filter (fun p =>
      IsCoprime g' S0' ∧ IsCoprime S1' S2' ∧
      S0.natDegree ≤ J0 ∧ S1.natDegree ≤ J0 ∧ S2.natDegree ≤ J0 ∧
      (∃ P0 : F2Poly, a0 + p.1.1 = S0 * P0 ∧ P0.Monic ∧ Irreducible P0 ∧ m - J0 ≤ P0.natDegree) ∧
      (∃ P1 : F2Poly, b0 + p.2.1 = S1 * P1 ∧ P1.Monic ∧ Irreducible P1 ∧ m - J0 ≤ P1.natDegree) ∧
      (∃ P2 : F2Poly, c0 + p.1.1 + p.2.1 = S2 * P2 ∧ P2.Monic ∧ Irreducible P2 ∧ m - J0 ≤ P2.natDegree))
  have hTmain_cov : Tmain ⊆ Tuples.biUnion Fib := by
    intro p hp
    have hpT := (Finset.mem_filter.mp hp).1
    obtain ⟨⟨S0, P0, hA, hS0m, hS0d, hP0m, hP0i, hP0d⟩,
      ⟨S1, P1, hB, hS1m, hS1d, hP1m, hP1i, hP1d⟩,
      ⟨S2, P2, hC, hS2m, hS2d, hP2m, hP2i, hP2d⟩⟩ := (Finset.mem_filter.mp hpT).2
    set g := EuclideanDomain.gcd S1 S2
    have hgm := monic_gcd_F2 S1 S2 hS1m hS2m
    set S1' := S1 /ₘ g
    set S2' := S2 /ₘ g
    have hS1'm := monic_divByMonic_of_dvd hS1m hgm (EuclideanDomain.gcd_dvd_left S1 S2)
    have hS2'm := monic_divByMonic_of_dvd hS2m hgm (EuclideanDomain.gcd_dvd_right S1 S2)
    have hS1_eq : g * S1' = S1 := by
      have h := Polynomial.modByMonic_add_div S1 g
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr (EuclideanDomain.gcd_dvd_left S1 S2), zero_add] at h
    have hS2_eq : g * S2' = S2 := by
      have h := Polynomial.modByMonic_add_div S2 g
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr (EuclideanDomain.gcd_dvd_right S1 S2), zero_add] at h
    have hgd : g.natDegree ≤ J0 := (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left S1 S2) hS1m.ne_zero).trans hS1d
    have hS1'd : S1'.natDegree ≤ J0 := by
      have h : g.natDegree + S1'.natDegree = S1.natDegree := by
        rw [← Polynomial.natDegree_mul hgm.ne_zero hS1'm.ne_zero, hS1_eq]
      omega
    have hS2'd : S2'.natDegree ≤ J0 := by
      have h : g.natDegree + S2'.natDegree = S2.natDegree := by
        rw [← Polynomial.natDegree_mul hgm.ne_zero hS2'm.ne_zero, hS2_eq]
      omega
    set h0 := EuclideanDomain.gcd g S0
    have hh0m := monic_gcd_F2 g S0 hgm hS0m
    set g' := g /ₘ h0
    set S0' := S0 /ₘ h0
    have hg'm := monic_divByMonic_of_dvd hgm hh0m (EuclideanDomain.gcd_dvd_left g S0)
    have hS0'm := monic_divByMonic_of_dvd hS0m hh0m (EuclideanDomain.gcd_dvd_right g S0)
    have hg_eq : h0 * g' = g := by
      have h := Polynomial.modByMonic_add_div g h0
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hh0m).mpr (EuclideanDomain.gcd_dvd_left g S0), zero_add] at h
    have hS0_eq : h0 * S0' = S0 := by
      have h := Polynomial.modByMonic_add_div S0 h0
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hh0m).mpr (EuclideanDomain.gcd_dvd_right g S0), zero_add] at h
    have hh0d : h0.natDegree ≤ J0 := (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right g S0) hS0m.ne_zero).trans hS0d
    have hg'd : g'.natDegree ≤ J0 := by
      have h : h0.natDegree + g'.natDegree = g.natDegree := by
        rw [← Polynomial.natDegree_mul hh0m.ne_zero hg'm.ne_zero, hg_eq]
      omega
    have hS0'd : S0'.natDegree ≤ J0 := by
      have h : h0.natDegree + S0'.natDegree = S0.natDegree := by
        rw [← Polynomial.natDegree_mul hh0m.ne_zero hS0'm.ne_zero, hS0_eq]
      omega
    refine Finset.mem_biUnion.mpr ⟨(h0, g', S0', S1', S2'),
      Finset.mem_product.mpr ⟨hAllJ_mem h0 hh0m hh0d, Finset.mem_product.mpr ⟨hAllJ_mem g' hg'm hg'd,
        Finset.mem_product.mpr ⟨hAllJ_mem S0' hS0'm hS0'd, Finset.mem_product.mpr ⟨hAllJ_mem S1' hS1'm hS1'd,
          hAllJ_mem S2' hS2'm hS2'd⟩⟩⟩⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨hp, isCoprime_divByMonic_gcd_F2 hgm hS0m,
      isCoprime_divByMonic_gcd_F2 hS1m hS2m, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hS0_eq]; exact hS0d
    · rw [hg_eq, hS1_eq]; exact hS1d
    · rw [hg_eq, hS2_eq]; exact hS2d
    · rw [hS0_eq]; exact ⟨P0, hA, hP0m, hP0i, hP0d⟩
    · rw [hg_eq, hS1_eq]; exact ⟨P1, hB, hP1m, hP1i, hP1d⟩
    · rw [hg_eq, hS2_eq]; exact ⟨P2, hC, hP2m, hP2i, hP2d⟩
  -- Bound each fiber Fib(h0, g', S0', S1', S2')
  set z := m / 4
  have hz_pos : (m : ℝ) / 8 ≤ ((z / 2 + 1 : ℕ) : ℝ) := by
    have : m ≤ 8 * (z / 2 + 1) := by dsimp only [z]; omega
    have hR : (m : ℝ) ≤ 8 * ((z / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hz1_pos : (m : ℝ) / 4 ≤ ((z + 1 : ℕ) : ℝ) := by
    have : m ≤ 4 * (z + 1) := by dsimp only [z]; omega
    have hR : (m : ℝ) ≤ 4 * ((z + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hLog_pos : (0 : ℝ) < ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) := by positivity
  have hfib_le : ∀ tup ∈ Tuples,
      ((Fib tup).card : ℝ) ≤
        (2 : ℝ) ^ (2 * m) *
        (2 : ℝ) ^ (-(2 * tup.1.natDegree : ℤ)) *
        (2 : ℝ) ^ (-(2 * tup.2.1.natDegree : ℤ)) *
        (2 : ℝ) ^ (-(tup.2.2.1.natDegree : ℤ)) *
        (2 : ℝ) ^ (-(tup.2.2.2.1.natDegree : ℤ)) *
        (2 : ℝ) ^ (-(tup.2.2.2.2.natDegree : ℤ)) *
        (24 * 256 * (Real.exp 1) ^ 3 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 /
          (((z + 1 : ℕ) : ℝ) * ((z / 2 + 1 : ℕ) : ℝ) ^ 2)) := by
    intro ⟨h0, g', S0', S1', S2'⟩ htup
    have hh0m := (hAllJ_mon h0 (Finset.mem_product.mp htup).1).1
    have ht1 := Finset.mem_product.mp (Finset.mem_product.mp htup).2
    have hg'm := (hAllJ_mon g' ht1.1).1
    have ht2 := Finset.mem_product.mp ht1.2
    have hS0'm := (hAllJ_mon S0' ht2.1).1
    have ht3 := Finset.mem_product.mp ht2.2
    have hS1'm := (hAllJ_mon S1' ht3.1).1
    have hS2'm := (hAllJ_mon S2' ht3.2).1
    set g := h0 * g'; set S0 := h0 * S0'; set S1 := g * S1'; set S2 := g * S2'
    have hgm : g.Monic := hh0m.mul hg'm
    have hS0m : S0.Monic := hh0m.mul hS0'm
    have hS1m : S1.Monic := hgm.mul hS1'm
    have hS2m : S2.Monic := hgm.mul hS2'm
    by_cases hemp : (Fib (h0, g', S0', S1', S2')).Nonempty
    · obtain ⟨p0, hp0⟩ := hemp
      have hcond0 := (Finset.mem_filter.mp hp0).2
      have hcop_gS0 : IsCoprime g' S0' := hcond0.1
      have hcop_S12 : IsCoprime S1' S2' := hcond0.2.1
      have hS0d : S0.natDegree ≤ J0 := hcond0.2.2.1
      have hS1d : S1.natDegree ≤ J0 := hcond0.2.2.2.1
      have hS2d : S2.natDegree ≤ J0 := hcond0.2.2.2.2.1
      have hS0_deg_eq : S0.natDegree = h0.natDegree + S0'.natDegree :=
        Polynomial.natDegree_mul hh0m.ne_zero hS0'm.ne_zero
      have hg_deg_eq : g.natDegree = h0.natDegree + g'.natDegree :=
        Polynomial.natDegree_mul hh0m.ne_zero hg'm.ne_zero
      have hS1_deg_eq : S1.natDegree = g.natDegree + S1'.natDegree :=
        Polynomial.natDegree_mul hgm.ne_zero hS1'm.ne_zero
      have hS2_deg_eq : S2.natDegree = g.natDegree + S2'.natDegree :=
        Polynomial.natDegree_mul hgm.ne_zero hS2'm.ne_zero
      -- Project Fib onto x (first coord) and bound fibre over each x
      set Xset := (Fib (h0, g', S0', S1', S2')).image Prod.fst
      -- Bound #Xset using 1-variable Selberg AP sieve
      set N0 := m - g.natDegree - S0'.natDegree + 1
      have h2z_N0 : 2 * z ≤ N0 := by dsimp only [N0, z]; omega
      have hX_le : (Xset.card : ℝ) ≤
          (2 : ℝ) ^ N0 * 2 * (3 * Real.exp 1 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ)) /
            ((z + 1 : ℕ) : ℝ) := by
        obtain ⟨P0_0, hA0, _, _, _⟩ := hcond0.2.2.2.2.2.1
        obtain ⟨P1_0, hB0, _, _, _⟩ := hcond0.2.2.2.2.2.2.1
        obtain ⟨P2_0, hC0, _, _, _⟩ := hcond0.2.2.2.2.2.2.2
        have hgdvd0 : g ∣ a0 + p0.1.1 + δ := by
          have hsum : a0 + p0.1.1 + δ = (b0 + p0.2.1) + (c0 + p0.1.1 + p0.2.1) := by
            dsimp only [δ]
            have h2a := add_self_polyK (K := F2) a0
            have h2y := add_self_polyK (K := F2) p0.2.1
            calc a0 + p0.1.1 + (a0 + b0 + c0) = (a0 + a0) + (b0 + c0 + p0.1.1) := by ring
              _ = b0 + c0 + p0.1.1 := by rw [h2a, zero_add]
              _ = b0 + c0 + p0.1.1 + (p0.2.1 + p0.2.1) := by rw [h2y, add_zero]
              _ = (b0 + p0.2.1) + (c0 + p0.1.1 + p0.2.1) := by ring
          rw [hsum, hB0, hC0]
          exact dvd_add ⟨S1' * P1_0, by dsimp only [S1]; ring⟩ ⟨S2' * P2_0, by dsimp only [S2]; ring⟩
        set r0 := P0_0 %ₘ g'
        let _ : Fintype (Polynomial.degreeLT F2 N0) := fintypeDegreeLTK F2 N0
        set T0 := (Finset.univ : Finset (Polynomial.degreeLT F2 N0)).filter
          (fun t => Irreducible (g' * t.1 + r0) ∧ z < (g' * t.1 + r0).natDegree)
        have hXcard : Xset.card ≤ T0.card := by
          have hP0_deg_of : ∀ x ∈ Xset, ∃ P0 : F2Poly, a0 + x.1 = S0 * P0 ∧
              P0.Monic ∧ Irreducible P0 ∧ m - J0 ≤ P0.natDegree ∧
              g' ∣ P0 + P0_0 ∧ P0.natDegree ≤ m - S0.natDegree := by
            intro x hx
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
            have hcond := (Finset.mem_filter.mp hp).2
            obtain ⟨P0, hA, hP0m, hP0i, hP0d⟩ := hcond.2.2.2.2.2.1
            obtain ⟨P1, hB, _, _, _⟩ := hcond.2.2.2.2.2.2.1
            obtain ⟨P2, hC, _, _, _⟩ := hcond.2.2.2.2.2.2.2
            have hgdvd : g ∣ a0 + p.1.1 + δ := by
              have hsum : a0 + p.1.1 + δ = (b0 + p.2.1) + (c0 + p.1.1 + p.2.1) := by
                dsimp only [δ]
                have h2a := add_self_polyK (K := F2) a0
                have h2y := add_self_polyK (K := F2) p.2.1
                calc a0 + p.1.1 + (a0 + b0 + c0) = (a0 + a0) + (b0 + c0 + p.1.1) := by ring
                  _ = b0 + c0 + p.1.1 := by rw [h2a, zero_add]
                  _ = b0 + c0 + p.1.1 + (p.2.1 + p.2.1) := by rw [h2y, add_zero]
                  _ = (b0 + p.2.1) + (c0 + p.1.1 + p.2.1) := by ring
              rw [hsum, hB, hC]
              exact dvd_add ⟨S1' * P1, by dsimp only [S1]; ring⟩ ⟨S2' * P2, by dsimp only [S2]; ring⟩
            have hdiff_g : g ∣ S0 * (P0 + P0_0) := by
              have heq : S0 * (P0 + P0_0) = (a0 + p.1.1 + δ) + (a0 + p0.1.1 + δ) := by
                have h2d := add_self_polyK (K := F2) δ
                rw [mul_add, ← hA, ← hA0]
                calc a0 + p.1.1 + (a0 + p0.1.1) = a0 + p.1.1 + (a0 + p0.1.1) + (δ + δ) := by rw [h2d, add_zero]
                  _ = (a0 + p.1.1 + δ) + (a0 + p0.1.1 + δ) := by ring
              rw [heq]; exact dvd_add hgdvd hgdvd0
            have hg'dvd : g' ∣ S0' * (P0 + P0_0) := by
              obtain ⟨k, hk⟩ := hdiff_g
              refine ⟨k, mul_left_cancel₀ hh0m.ne_zero ?_⟩
              calc h0 * (S0' * (P0 + P0_0)) = S0 * (P0 + P0_0) := by dsimp only [S0]; ring
                _ = g * k := hk
                _ = h0 * (g' * k) := by dsimp only [g]; ring
            have hg'P : g' ∣ P0 + P0_0 := hcop_gS0.dvd_of_dvd_mul_left hg'dvd
            have hdegA : (a0 + p.1.1).natDegree ≤ m := by
              refine (Polynomial.natDegree_add_le _ _).trans (max_le ha0 ?_)
              by_cases hx0 : p.1.1 = 0
              · rw [hx0, Polynomial.natDegree_zero]; omega
              · exact (natDegree_lt_of_mem_degreeLTK p.1.2 hx0).le
            have hP0_le : P0.natDegree ≤ m - S0.natDegree := by
              have hd := congrArg Polynomial.natDegree hA
              rw [Polynomial.natDegree_mul hS0m.ne_zero hP0m.ne_zero] at hd; omega
            exact ⟨P0, hA, hP0m, hP0i, hP0d, hg'P, hP0_le⟩
          let φX : Polynomial.degreeLT F2 m → Polynomial.degreeLT F2 N0 := fun x =>
            if hx : x ∈ Xset then
              ⟨(Classical.choose (hP0_deg_of x hx)) /ₘ g', by
                set P0 := Classical.choose (hP0_deg_of x hx)
                have hspec : a0 + x.1 = S0 * P0 ∧ P0.Monic ∧ Irreducible P0 ∧ m - J0 ≤ P0.natDegree ∧
                    g' ∣ P0 + P0_0 ∧ P0.natDegree ≤ m - S0.natDegree := Classical.choose_spec (hP0_deg_of x hx)
                have hP0_eq : g' * (P0 /ₘ g') + r0 = P0 := by
                  have hrem : P0 %ₘ g' = r0 := by
                    have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd hg'm).mpr hspec.2.2.2.2.1
                    rw [Polynomial.add_modByMonic] at hmod
                    exact (add_eq_zero_iff_eq_polyK).mp hmod
                  rw [← hrem, add_comm]; exact Polynomial.modByMonic_add_div P0 g'
                rw [Polynomial.mem_degreeLT]
                by_cases hq0 : P0 /ₘ g' = 0
                · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
                · rw [Polynomial.degree_eq_natDegree hq0]
                  have hr_lt : r0.degree < (g' * (P0 /ₘ g')).degree := by
                    refine (Polynomial.degree_modByMonic_lt P0_0 hg'm).trans_le ?_
                    rw [Polynomial.degree_eq_natDegree hg'm.ne_zero,
                      Polynomial.degree_eq_natDegree (mul_ne_zero hg'm.ne_zero hq0),
                      Polynomial.natDegree_mul hg'm.ne_zero hq0]
                    exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
                  have hdegP : P0.natDegree = g'.natDegree + (P0 /ₘ g').natDegree := by
                    have hdeg := Polynomial.degree_add_eq_left_of_degree_lt hr_lt
                    rw [hP0_eq] at hdeg
                    rw [Polynomial.natDegree_eq_of_degree_eq hdeg, Polynomial.natDegree_mul hg'm.ne_zero hq0]
                  have hle : P0.natDegree ≤ m - S0.natDegree := hspec.2.2.2.2.2
                  exact WithBot.coe_lt_coe.mpr (show (P0 /ₘ g').natDegree < N0 by dsimp only [N0]; omega)⟩
            else 0
          have hφX_eq : ∀ x (hx : x ∈ Xset), a0 + x.1 = S0 * (g' * (φX x).1 + r0) ∧
              Irreducible (g' * (φX x).1 + r0) ∧ z < (g' * (φX x).1 + r0).natDegree := fun x hx => by
            dsimp only [φX]; rw [dite_eq_left hx]
            set P0 := Classical.choose (hP0_deg_of x hx)
            have hspec : a0 + x.1 = S0 * P0 ∧ P0.Monic ∧ Irreducible P0 ∧ m - J0 ≤ P0.natDegree ∧
                g' ∣ P0 + P0_0 ∧ P0.natDegree ≤ m - S0.natDegree := Classical.choose_spec (hP0_deg_of x hx)
            have hP0_eq : g' * (P0 /ₘ g') + r0 = P0 := by
              have hrem : P0 %ₘ g' = r0 := by
                have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd hg'm).mpr hspec.2.2.2.2.1
                rw [Polynomial.add_modByMonic] at hmod
                exact (add_eq_zero_iff_eq_polyK).mp hmod
              rw [← hrem, add_comm]; exact Polynomial.modByMonic_add_div P0 g'
            rw [hP0_eq]
            have hP0d : m - J0 ≤ P0.natDegree := hspec.2.2.2.1
            exact ⟨hspec.1, hspec.2.2.1, by dsimp only [z]; omega⟩
          refine Finset.card_le_card_of_injOn φX ?_ ?_
          · intro x hx
            have h := hφX_eq x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2⟩
          · intro x1 hx1 x2 hx2 heq
            have h1 := (hφX_eq x1 hx1).1
            have h2 := (hφX_eq x2 hx2).1
            rw [heq] at h1
            have hadd : a0 + x1.1 = a0 + x2.1 := h1.trans h2.symm
            exact Subtype.ext (add_left_cancel hadd)
        have hsel1 := selberg_one_linear_ap_F2 h2z_N0 (r := r0) hg'm.ne_zero
        have heul1 := eulerFac1_pointwise_bound hg'm.ne_zero (m := 2 * m) (by omega)
          (by have := (hAllJ_mon g' ht1.1).2; omega)
        calc (Xset.card : ℝ) ≤ (T0.card : ℝ) := by exact_mod_cast hXcard
          _ ≤ (2 : ℝ) ^ N0 * 2 * (∏ P ∈ irredSuppK g', (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) /
                ((z + 1 : ℕ) : ℝ) := hsel1
          _ ≤ (2 : ℝ) ^ N0 * 2 * (3 * Real.exp 1 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ)) /
                ((z + 1 : ℕ) : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left heul1 (by positivity)
      -- Now bound each y-fiber over x in Xset using selberg_two_linear_sieve_K
      set N := m - g.natDegree - S1'.natDegree - S2'.natDegree + 1
      have h2z_N : 2 * z ≤ N := by dsimp only [N, z]; omega
      have hY_le : ∀ x ∈ Xset,
          (((Fib (h0, g', S0', S1', S2')).filter (fun p => p.1 = x)).card : ℝ) ≤
            (2 : ℝ) ^ N * 256 * ((Real.exp 1) ^ 2 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 2) /
              ((z / 2 + 1 : ℕ) : ℝ) ^ 2 := by
        intro x hx
        set Yx := (Fib (h0, g', S0', S1', S2')).filter (fun p => p.1 = x)
        obtain ⟨p1, hp1, hp1x⟩ := Finset.mem_image.mp hx
        have hcond1 := (Finset.mem_filter.mp hp1).2
        have hne_ad : a0 + x.1 + δ ≠ 0 := hp1x ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
        obtain ⟨P1_0, hB1, _, _, _⟩ := hcond1.2.2.2.2.2.2.1
        obtain ⟨P2_0, hC1, _, _, _⟩ := hcond1.2.2.2.2.2.2.2
        have hgdvd1 : g ∣ a0 + x.1 + δ := by
          have hsum : a0 + x.1 + δ = (b0 + p1.2.1) + (c0 + p1.1.1 + p1.2.1) := by
            rw [hp1x]; dsimp only [δ]
            have h2a := add_self_polyK (K := F2) a0
            have h2y := add_self_polyK (K := F2) p1.2.1
            calc a0 + x.1 + (a0 + b0 + c0) = (a0 + a0) + (b0 + c0 + x.1) := by ring
              _ = b0 + c0 + x.1 := by rw [h2a, zero_add]
              _ = b0 + c0 + x.1 + (p1.2.1 + p1.2.1) := by rw [h2y, add_zero]
              _ = (b0 + p1.2.1) + (c0 + x.1 + p1.2.1) := by ring
          rw [hsum, hB1, hC1]
          exact dvd_add ⟨S1' * P1_0, by dsimp only [S1]; ring⟩ ⟨S2' * P2_0, by dsimp only [S2]; ring⟩
        set D := (a0 + x.1 + δ) /ₘ g
        have hgD : g * D = a0 + x.1 + δ := by
          have h := Polynomial.modByMonic_add_div (a0 + x.1 + δ) g
          rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr hgdvd1, zero_add] at h
        have hD_ne : D ≠ 0 := by intro h0; rw [h0, mul_zero] at hgD; exact hne_ad hgD.symm
        have hlin1 : S1' * P1_0 + S2' * P2_0 = D := by
          apply mul_left_cancel₀ hgm.ne_zero
          rw [hgD]
          have hsum : a0 + x.1 + δ = (b0 + p1.2.1) + (c0 + p1.1.1 + p1.2.1) := by
            rw [hp1x]; dsimp only [δ]
            have h2a := add_self_polyK (K := F2) a0
            have h2y := add_self_polyK (K := F2) p1.2.1
            calc a0 + x.1 + (a0 + b0 + c0) = (a0 + a0) + (b0 + c0 + x.1) := by ring
              _ = b0 + c0 + x.1 := by rw [h2a, zero_add]
              _ = b0 + c0 + x.1 + (p1.2.1 + p1.2.1) := by rw [h2y, add_zero]
              _ = (b0 + p1.2.1) + (c0 + x.1 + p1.2.1) := by ring
          rw [hsum, hB1, hC1]; dsimp only [S1, S2]; ring
        set r1 := P1_0 %ₘ S2'
        set q0 := P1_0 /ₘ S2'
        set r2 := P2_0 + S1' * q0
        have hr1_eq : S2' * q0 + r1 = P1_0 := by
          rw [add_comm]; exact Polynomial.modByMonic_add_div P1_0 S2'
        have hlin_r : S1' * r1 + S2' * r2 = D := by
          have h2 : S1' * (S2' * q0) + S2' * (S1' * q0) = 0 := by
            rw [show S2' * (S1' * q0) = S1' * (S2' * q0) by ring]; exact add_self_polyK _
          calc S1' * r1 + S2' * r2
              = S1' * r1 + S2' * P2_0 + S2' * (S1' * q0) := by dsimp only [r2]; ring
            _ = S1' * (S2' * q0 + r1) + S2' * P2_0 - (S1' * (S2' * q0) - S2' * (S1' * q0)) := by ring
            _ = S1' * P1_0 + S2' * P2_0 := by
                rw [hr1_eq, show S2' * (S1' * q0) = S1' * (S2' * q0) by ring, sub_self, sub_zero]
            _ = D := hlin1
        have hB_ne : S1' * S2' * (S1' * r1 + S2' * r2) ≠ 0 := by
          rw [hlin_r]; exact mul_ne_zero (mul_ne_zero hS1'm.ne_zero hS2'm.ne_zero) hD_ne
        let _ : Fintype (Polynomial.degreeLT F2 N) := fintypeDegreeLTK F2 N
        set T2 := (Finset.univ : Finset (Polynomial.degreeLT F2 N)).filter
          (fun t => Irreducible (S2' * t.1 + r1) ∧ z < (S2' * t.1 + r1).natDegree ∧
            Irreducible (S1' * t.1 + r2) ∧ z < (S1' * t.1 + r2).natDegree)
        have hP12_of : ∀ p ∈ Yx, ∃ P1 P2 : F2Poly, b0 + p.2.1 = S1 * P1 ∧ c0 + x.1 + p.2.1 = S2 * P2 ∧
            P1.Monic ∧ Irreducible P1 ∧ m - J0 ≤ P1.natDegree ∧
            P2.Monic ∧ Irreducible P2 ∧ m - J0 ≤ P2.natDegree ∧
            S2' ∣ P1 + P1_0 ∧ S1' * P1 + S2' * P2 = D ∧ P1.natDegree ≤ m - S1.natDegree := by
          intro p hp
          have hpF := (Finset.mem_filter.mp hp).1
          have hpx : p.1 = x := (Finset.mem_filter.mp hp).2
          have hcond := (Finset.mem_filter.mp hpF).2
          obtain ⟨P1, hB, hP1m, hP1i, hP1d⟩ := hcond.2.2.2.2.2.2.1
          obtain ⟨P2, hC, hP2m, hP2i, hP2d⟩ := hcond.2.2.2.2.2.2.2
          rw [hpx] at hC
          have hlin : S1' * P1 + S2' * P2 = D := by
            apply mul_left_cancel₀ hgm.ne_zero
            rw [hgD]
            have hsum : a0 + x.1 + δ = (b0 + p.2.1) + (c0 + x.1 + p.2.1) := by
              dsimp only [δ]
              have h2a := add_self_polyK (K := F2) a0
              have h2y := add_self_polyK (K := F2) p.2.1
              calc a0 + x.1 + (a0 + b0 + c0) = (a0 + a0) + (b0 + c0 + x.1) := by ring
                _ = b0 + c0 + x.1 := by rw [h2a, zero_add]
                _ = b0 + c0 + x.1 + (p.2.1 + p.2.1) := by rw [h2y, add_zero]
                _ = (b0 + p.2.1) + (c0 + x.1 + p.2.1) := by ring
            rw [hsum, hB, hC]; dsimp only [S1, S2]; ring
          have hdvdS2' : S2' ∣ P1 + P1_0 := by
            have heq : S1' * (P1 + P1_0) = S2' * (P2 + P2_0) := by
              have h0 : (S1' * P1 + S2' * P2) + (S1' * P1_0 + S2' * P2_0) = 0 := by
                rw [hlin, hlin1]; exact add_self_polyK D
              have hrew : S1' * (P1 + P1_0) + S2' * (P2 + P2_0) = 0 := by
                calc S1' * (P1 + P1_0) + S2' * (P2 + P2_0)
                    = (S1' * P1 + S2' * P2) + (S1' * P1_0 + S2' * P2_0) := by ring
                  _ = 0 := h0
              exact (add_eq_zero_iff_eq_polyK).mp hrew
            exact hcop_S12.symm.dvd_of_dvd_mul_left ⟨P2 + P2_0, heq⟩
          have hdegB : (b0 + p.2.1).natDegree ≤ m := by
            refine (Polynomial.natDegree_add_le _ _).trans (max_le hb0 ?_)
            by_cases hy0 : p.2.1 = 0
            · rw [hy0, Polynomial.natDegree_zero]; omega
            · exact (natDegree_lt_of_mem_degreeLTK p.2.2 hy0).le
          have hP1_le : P1.natDegree ≤ m - S1.natDegree := by
            have hd := congrArg Polynomial.natDegree hB
            rw [Polynomial.natDegree_mul hS1m.ne_zero hP1m.ne_zero] at hd; omega
          exact ⟨P1, P2, hB, hC, hP1m, hP1i, hP1d, hP2m, hP2i, hP2d, hdvdS2', hlin, hP1_le⟩
        let φY : (Polynomial.degreeLT F2 m × Polynomial.degreeLT F2 m) → Polynomial.degreeLT F2 N := fun p =>
          if hp : p ∈ Yx then
            ⟨(Classical.choose (hP12_of p hp)) /ₘ S2', by
              set P1 := Classical.choose (hP12_of p hp)
              obtain ⟨P2, hB, _, _, _, _, _, _, _, hdvdS2', _, hP1_le⟩ :=
                (Classical.choose_spec (hP12_of p hp) : ∃ P2 : F2Poly, b0 + p.2.1 = S1 * P1 ∧ c0 + x.1 + p.2.1 = S2 * P2 ∧
                  P1.Monic ∧ Irreducible P1 ∧ m - J0 ≤ P1.natDegree ∧
                  P2.Monic ∧ Irreducible P2 ∧ m - J0 ≤ P2.natDegree ∧
                  S2' ∣ P1 + P1_0 ∧ S1' * P1 + S2' * P2 = D ∧ P1.natDegree ≤ m - S1.natDegree)
              have hP1_eq : S2' * (P1 /ₘ S2') + r1 = P1 := by
                have hrem : P1 %ₘ S2' = r1 := by
                  have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd hS2'm).mpr hdvdS2'
                  rw [Polynomial.add_modByMonic] at hmod
                  exact (add_eq_zero_iff_eq_polyK).mp hmod
                rw [← hrem, add_comm]; exact Polynomial.modByMonic_add_div P1 S2'
              rw [Polynomial.mem_degreeLT]
              by_cases hq0 : P1 /ₘ S2' = 0
              · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
              · rw [Polynomial.degree_eq_natDegree hq0]
                have hr_lt : r1.degree < (S2' * (P1 /ₘ S2')).degree := by
                  refine (Polynomial.degree_modByMonic_lt P1_0 hS2'm).trans_le ?_
                  rw [Polynomial.degree_eq_natDegree hS2'm.ne_zero,
                    Polynomial.degree_eq_natDegree (mul_ne_zero hS2'm.ne_zero hq0),
                    Polynomial.natDegree_mul hS2'm.ne_zero hq0]
                  exact WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)
                have hdegP : P1.natDegree = S2'.natDegree + (P1 /ₘ S2').natDegree := by
                  have hdeg := Polynomial.degree_add_eq_left_of_degree_lt hr_lt
                  rw [hP1_eq] at hdeg
                  rw [Polynomial.natDegree_eq_of_degree_eq hdeg, Polynomial.natDegree_mul hS2'm.ne_zero hq0]
                have hP1_le' : P1.natDegree ≤ m - S1.natDegree := hP1_le
                exact WithBot.coe_lt_coe.mpr (show (P1 /ₘ S2').natDegree < N by dsimp only [N]; omega)⟩
          else 0
        have hφY_eq : ∀ p (hp : p ∈ Yx), b0 + p.2.1 = S1 * (S2' * (φY p).1 + r1) ∧
            Irreducible (S2' * (φY p).1 + r1) ∧ z < (S2' * (φY p).1 + r1).natDegree ∧
            Irreducible (S1' * (φY p).1 + r2) ∧ z < (S1' * (φY p).1 + r2).natDegree := fun p hp => by
          dsimp only [φY]; rw [dite_eq_left hp]
          set P1 := Classical.choose (hP12_of p hp)
          obtain ⟨P2, hB, _, _, hP1i, hP1d, _, hP2i, hP2d, hdvdS2', hlin, _⟩ :=
            (Classical.choose_spec (hP12_of p hp) : ∃ P2 : F2Poly, b0 + p.2.1 = S1 * P1 ∧ c0 + x.1 + p.2.1 = S2 * P2 ∧
              P1.Monic ∧ Irreducible P1 ∧ m - J0 ≤ P1.natDegree ∧
              P2.Monic ∧ Irreducible P2 ∧ m - J0 ≤ P2.natDegree ∧
              S2' ∣ P1 + P1_0 ∧ S1' * P1 + S2' * P2 = D ∧ P1.natDegree ≤ m - S1.natDegree)
          have hP1_eq : S2' * (P1 /ₘ S2') + r1 = P1 := by
            have hrem : P1 %ₘ S2' = r1 := by
              have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd hS2'm).mpr hdvdS2'
              rw [Polynomial.add_modByMonic] at hmod
              exact (add_eq_zero_iff_eq_polyK).mp hmod
            rw [← hrem, add_comm]; exact Polynomial.modByMonic_add_div P1 S2'
          have hP2_eq : S1' * (P1 /ₘ S2') + r2 = P2 := by
            apply mul_left_cancel₀ hS2'm.ne_zero
            have h1 : S2' * P2 = D + S1' * P1 := by
              have h2 := add_self_polyK (K := F2) (S1' * P1)
              calc S2' * P2 = (S1' * P1 + S1' * P1) + S2' * P2 := by rw [h2, zero_add]
                _ = (S1' * P1 + S2' * P2) + S1' * P1 := by ring
                _ = D + S1' * P1 := by rw [hlin]
            have h2 := add_self_polyK (K := F2) (S1' * r1)
            calc S2' * (S1' * (P1 /ₘ S2') + r2)
                = (S1' * r1 + S1' * r1) + S2' * (S1' * (P1 /ₘ S2') + r2) := by rw [h2, zero_add]
              _ = (S1' * r1 + S2' * r2) + S1' * (S2' * (P1 /ₘ S2') + r1) := by ring
              _ = D + S1' * P1 := by rw [hlin_r, hP1_eq]
              _ = S2' * P2 := h1.symm
          rw [hP1_eq, hP2_eq]
          have hP1d' : m - J0 ≤ P1.natDegree := hP1d
          exact ⟨hB, hP1i, by dsimp only [z]; omega, hP2i, by dsimp only [z]; omega⟩
        have hYcard : Yx.card ≤ T2.card := by
          refine Finset.card_le_card_of_injOn φY ?_ ?_
          · intro p hp
            have h := hφY_eq p hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
          · intro p1 hp1 p2 hp2 heq
            have h1 := (hφY_eq p1 hp1).1
            have h2 := (hφY_eq p2 hp2).1
            rw [heq] at h1
            have hy_eq : p1.2 = p2.2 := Subtype.ext (add_left_cancel (h1.trans h2.symm))
            have hx_eq : p1.1 = p2.1 := (Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm
            exact Prod.ext hx_eq hy_eq
        have hsel2 := selberg_two_linear_sieve_K (K := F2) h2z_N hB_ne
        have hq2 : (qK F2 : ℝ) = 2 := by unfold qK; norm_num
        rw [hq2] at hsel2
        have hD_deg : D.natDegree ≤ m := by
          have hdeg_ad : (a0 + x.1 + δ).natDegree ≤ m := by
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hδ_deg)
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ha0 ?_)
            by_cases hx0 : x.1 = 0
            · rw [hx0, Polynomial.natDegree_zero]; omega
            · exact (natDegree_lt_of_mem_degreeLTK x.2 hx0).le
          have hd := congrArg Polynomial.natDegree hgD
          rw [Polynomial.natDegree_mul hgm.ne_zero hD_ne] at hd; omega
        have hB_deg : (S1' * S2' * (S1' * r1 + S2' * r2)).natDegree ≤ 2 * m := by
          rw [hlin_r, Polynomial.natDegree_mul (mul_ne_zero hS1'm.ne_zero hS2'm.ne_zero) hD_ne,
            Polynomial.natDegree_mul hS1'm.ne_zero hS2'm.ne_zero]
          have h1 := (hAllJ_mon S1' ht3.1).2; have h2 := (hAllJ_mon S2' ht3.2).2; omega
        have heul2 := eulerFacSqK_pointwise_bound hB_ne (m := 2 * m) (by omega) hB_deg
        calc (Yx.card : ℝ) ≤ (T2.card : ℝ) := by exact_mod_cast hYcard
          _ ≤ (2 : ℝ) ^ N * 256 * eulerFacSqK (S1' * S2' * (S1' * r1 + S2' * r2)) /
                ((z / 2 + 1 : ℕ) : ℝ) ^ 2 := hsel2
          _ ≤ (2 : ℝ) ^ N * 256 * ((Real.exp 1) ^ 2 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 2) /
                ((z / 2 + 1 : ℕ) : ℝ) ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left heul2 (by positivity)
      -- Combine Xset and Yx bounds via fiberwise sum
      have hcard_sum : ((Fib (h0, g', S0', S1', S2')).card : ℝ) =
          ∑ x ∈ Xset, (((Fib (h0, g', S0', S1', S2')).filter (fun p => p.1 = x)).card : ℝ) := by
        have hnat : (Fib (h0, g', S0', S1', S2')).card =
            ∑ x ∈ Xset, ((Fib (h0, g', S0', S1', S2')).filter (fun p => p.1 = x)).card :=
          Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        exact_mod_cast hnat
      rw [hcard_sum]
      set Ybnd : ℝ := (2 : ℝ) ^ N * 256 * ((Real.exp 1) ^ 2 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 2) /
          ((z / 2 + 1 : ℕ) : ℝ) ^ 2
      have hsum_Y : (∑ x ∈ Xset, (((Fib (h0, g', S0', S1', S2')).filter (fun p => p.1 = x)).card : ℝ)) ≤
          (Xset.card : ℝ) * Ybnd := by
        calc _ ≤ ∑ _x ∈ Xset, Ybnd := Finset.sum_le_sum hY_le
          _ = (Xset.card : ℝ) * Ybnd := by rw [Finset.sum_const, nsmul_eq_mul]
      have hpow_id : (2 : ℝ) ^ N0 * (2 : ℝ) ^ N =
          4 * (2 : ℝ) ^ (2 * m) *
          (2 : ℝ) ^ (-(2 * h0.natDegree : ℤ)) *
          (2 : ℝ) ^ (-(2 * g'.natDegree : ℤ)) *
          (2 : ℝ) ^ (-(S0'.natDegree : ℤ)) *
          (2 : ℝ) ^ (-(S1'.natDegree : ℤ)) *
          (2 : ℝ) ^ (-(S2'.natDegree : ℤ)) := by
        have hexp : N0 + N + (2 * h0.natDegree + 2 * g'.natDegree + S0'.natDegree + S1'.natDegree + S2'.natDegree) =
            2 * m + 2 := by dsimp only [N0, N]; omega
        have hmul_eq : (2 : ℝ) ^ N0 * (2 : ℝ) ^ N *
            ((2 : ℝ) ^ (2 * h0.natDegree) * (2 : ℝ) ^ (2 * g'.natDegree) *
              (2 : ℝ) ^ S0'.natDegree * (2 : ℝ) ^ S1'.natDegree * (2 : ℝ) ^ S2'.natDegree) =
            4 * (2 : ℝ) ^ (2 * m) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
            show (4 : ℝ) * (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m + 2) by rw [pow_add]; ring,
            show N0 + N + (2 * h0.natDegree + 2 * g'.natDegree + S0'.natDegree + S1'.natDegree + S2'.natDegree) =
              2 * m + 2 from hexp]
        have hpos_all : (0 : ℝ) < (2 : ℝ) ^ (2 * h0.natDegree) * (2 : ℝ) ^ (2 * g'.natDegree) *
            (2 : ℝ) ^ S0'.natDegree * (2 : ℝ) ^ S1'.natDegree * (2 : ℝ) ^ S2'.natDegree := by positivity
        rw [show -(2 * (h0.natDegree : ℤ)) = -((2 * h0.natDegree : ℕ) : ℤ) by push_cast; ring,
          show -(2 * (g'.natDegree : ℤ)) = -((2 * g'.natDegree : ℕ) : ℤ) by push_cast; ring]
        simp_rw [zpow_neg, zpow_natCast]
        calc (2 : ℝ) ^ N0 * (2 : ℝ) ^ N
            = ((2 : ℝ) ^ N0 * (2 : ℝ) ^ N *
                ((2 : ℝ) ^ (2 * h0.natDegree) * (2 : ℝ) ^ (2 * g'.natDegree) *
                  (2 : ℝ) ^ S0'.natDegree * (2 : ℝ) ^ S1'.natDegree * (2 : ℝ) ^ S2'.natDegree)) *
              ((2 : ℝ) ^ (2 * h0.natDegree) * (2 : ℝ) ^ (2 * g'.natDegree) *
                (2 : ℝ) ^ S0'.natDegree * (2 : ℝ) ^ S1'.natDegree * (2 : ℝ) ^ S2'.natDegree)⁻¹ := by
              rw [mul_inv_cancel_right₀ hpos_all.ne']
          _ = 4 * (2 : ℝ) ^ (2 * m) *
              ((2 : ℝ) ^ (2 * h0.natDegree) * (2 : ℝ) ^ (2 * g'.natDegree) *
                (2 : ℝ) ^ S0'.natDegree * (2 : ℝ) ^ S1'.natDegree * (2 : ℝ) ^ S2'.natDegree)⁻¹ := by rw [hmul_eq]
          _ = _ := by simp only [mul_inv]; ring
      calc _ ≤ (Xset.card : ℝ) * Ybnd := hsum_Y
        _ ≤ ((2 : ℝ) ^ N0 * 2 * (3 * Real.exp 1 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ)) /
              ((z + 1 : ℕ) : ℝ)) * Ybnd := mul_le_mul_of_nonneg_right hX_le (by positivity)
        _ = ((2 : ℝ) ^ N0 * (2 : ℝ) ^ N) *
              (6 * 256 * (Real.exp 1) ^ 3 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 /
                (((z + 1 : ℕ) : ℝ) * ((z / 2 + 1 : ℕ) : ℝ) ^ 2)) := by dsimp only [Ybnd]; ring
        _ = _ := by rw [hpow_id]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  -- Sum over all 5-tuples in Tuples
  have hTmain_card : (Tmain.card : ℝ) ≤ ∑ tup ∈ Tuples, ((Fib tup).card : ℝ) := by
    have hnat : Tmain.card ≤ ∑ tup ∈ Tuples, (Fib tup).card :=
      (Finset.card_le_card hTmain_cov).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  set Cfac : ℝ := 24 * 256 * (Real.exp 1) ^ 3 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 /
      (((z + 1 : ℕ) : ℝ) * ((z / 2 + 1 : ℕ) : ℝ) ^ 2)
  have hsum_tup : (∑ tup ∈ Tuples, ((Fib tup).card : ℝ)) ≤
      (2 : ℝ) ^ (2 * m) * (4 * ((J0 + 1 : ℕ) : ℝ) ^ 3) * Cfac := by
    refine (Finset.sum_le_sum hfib_le).trans ?_
    have hprod_sum : (∑ tup ∈ Tuples,
        (2 : ℝ) ^ (2 * m) *
        (2 : ℝ) ^ (-(2 * tup.1.natDegree : ℤ)) *
        (2 : ℝ) ^ (-(2 * tup.2.1.natDegree : ℤ)) *
        (2 : ℝ) ^ (-(tup.2.2.1.natDegree : ℤ)) *
        (2 : ℝ) ^ (-(tup.2.2.2.1.natDegree : ℤ)) *
        (2 : ℝ) ^ (-(tup.2.2.2.2.natDegree : ℤ)) * Cfac) =
        (2 : ℝ) ^ (2 * m) *
        (∑ S ∈ AllJ, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))) *
        (∑ S ∈ AllJ, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))) *
        (∑ S ∈ AllJ, (2 : ℝ) ^ (-(S.natDegree : ℤ))) *
        (∑ S ∈ AllJ, (2 : ℝ) ^ (-(S.natDegree : ℤ))) *
        (∑ S ∈ AllJ, (2 : ℝ) ^ (-(S.natDegree : ℤ))) * Cfac := by
      dsimp only [Tuples]
      set A2 := ∑ S ∈ AllJ, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))
      set A1 := ∑ S ∈ AllJ, (2 : ℝ) ^ (-(S.natDegree : ℤ))
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product]
      calc (∑ h0 ∈ AllJ, ∑ g' ∈ AllJ, ∑ S0' ∈ AllJ, ∑ S1' ∈ AllJ, ∑ S2' ∈ AllJ,
            (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (-(2 * h0.natDegree : ℤ)) *
            (2 : ℝ) ^ (-(2 * g'.natDegree : ℤ)) * (2 : ℝ) ^ (-(S0'.natDegree : ℤ)) *
            (2 : ℝ) ^ (-(S1'.natDegree : ℤ)) * (2 : ℝ) ^ (-(S2'.natDegree : ℤ)) * Cfac)
          = ∑ h0 ∈ AllJ, (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (-(2 * h0.natDegree : ℤ)) *
              (∑ g' ∈ AllJ, (2 : ℝ) ^ (-(2 * g'.natDegree : ℤ)) *
                (∑ S0' ∈ AllJ, (2 : ℝ) ^ (-(S0'.natDegree : ℤ)) *
                  (∑ S1' ∈ AllJ, (2 : ℝ) ^ (-(S1'.natDegree : ℤ)) *
                    (∑ S2' ∈ AllJ, (2 : ℝ) ^ (-(S2'.natDegree : ℤ)) * Cfac)))) := by
            symm
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun h0 _ => Finset.sum_congr rfl (fun g' _ =>
              Finset.sum_congr rfl (fun S0' _ => Finset.sum_congr rfl (fun S1' _ =>
                Finset.sum_congr rfl (fun S2' _ => by ring)))))
        _ = (2 : ℝ) ^ (2 * m) * A2 * A2 * A1 * A1 * A1 * Cfac := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
            dsimp only [A1, A2]; ring
    rw [hprod_sum, sum_inv_pow_monic_le J0]
    have hS2 := sum_inv_sq_pow_monic_le J0
    have hS2_nn : 0 ≤ ∑ S ∈ AllJ, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ)) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hCfac_nn : 0 ≤ Cfac := by positivity
    have h1 : (∑ S ∈ AllJ, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))) *
        (∑ S ∈ AllJ, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))) ≤ 4 := by nlinarith
    have h2 : (2 : ℝ) ^ (2 * m) *
        ((∑ S ∈ AllJ, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))) *
          (∑ S ∈ AllJ, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ)))) *
        (((J0 + 1 : ℕ) : ℝ) ^ 3 * Cfac) ≤
        (2 : ℝ) ^ (2 * m) * 4 * (((J0 + 1 : ℕ) : ℝ) ^ 3 * Cfac) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show (2 : ℝ) ^ (2 * m) *
        (∑ S ∈ AllJ, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))) *
        (∑ S ∈ AllJ, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))) *
        ((J0 + 1 : ℕ) : ℝ) * ((J0 + 1 : ℕ) : ℝ) * ((J0 + 1 : ℕ) : ℝ) * Cfac =
        (2 : ℝ) ^ (2 * m) *
        ((∑ S ∈ AllJ, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ))) *
          (∑ S ∈ AllJ, (2 : ℝ) ^ (-(2 * S.natDegree : ℤ)))) *
        (((J0 + 1 : ℕ) : ℝ) ^ 3 * Cfac) by ring,
      show (2 : ℝ) ^ (2 * m) * 4 * (((J0 + 1 : ℕ) : ℝ) ^ 3 * Cfac) =
        (2 : ℝ) ^ (2 * m) * (4 * ((J0 + 1 : ℕ) : ℝ) ^ 3) * Cfac by ring]
  have hTmain_le : (Tmain.card : ℝ) / (2 : ℝ) ^ (2 * m) ≤
      (2 : ℝ) * 10 ^ 8 * ((J0 + 1 : ℕ) : ℝ) ^ 3 *
        ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3 := by
    have hdiv : (Tmain.card : ℝ) / (2 : ℝ) ^ (2 * m) ≤ 4 * ((J0 + 1 : ℕ) : ℝ) ^ 3 * Cfac := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * m))]
      calc (Tmain.card : ℝ) ≤ (2 : ℝ) ^ (2 * m) * (4 * ((J0 + 1 : ℕ) : ℝ) ^ 3) * Cfac :=
            hTmain_card.trans hsum_tup
        _ = 4 * ((J0 + 1 : ℕ) : ℝ) ^ 3 * Cfac * (2 : ℝ) ^ (2 * m) := by ring
    refine hdiv.trans ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hden_ge : (m : ℝ) ^ 3 / 256 ≤ ((z + 1 : ℕ) : ℝ) * ((z / 2 + 1 : ℕ) : ℝ) ^ 2 := by
      have hsq : ((m : ℝ) / 8) ^ 2 ≤ ((z / 2 + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hz_pos 2
      have hmul := mul_le_mul hz1_pos hsq (by positivity) (by positivity)
      linarith [show (m : ℝ) / 4 * ((m : ℝ) / 8) ^ 2 = (m : ℝ) ^ 3 / 256 by ring]
    have he1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he3 : (Real.exp 1) ^ 3 ≤ 22 := by
      have h1 : (Real.exp 1) ^ 3 ≤ (2.8 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 3
      linarith [show (2.8 : ℝ) ^ 3 = 21.952 by norm_num]
    have hCfac_le : 4 * Cfac ≤ (2 : ℝ) * 10 ^ 8 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3 := by
      dsimp only [Cfac]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 4 * (24 * 256 * (Real.exp 1) ^ 3 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3) * (m : ℝ) ^ 3 ≤
          4 * (24 * 256 * 22 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3) * (m : ℝ) ^ 3 := by
        have hnn : (0 : ℝ) ≤ ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ 3 := by positivity
        nlinarith
      have h2 : (2 : ℝ) * 10 ^ 8 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 * ((m : ℝ) ^ 3 / 256) ≤
          (2 : ℝ) * 10 ^ 8 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 *
            (((z + 1 : ℕ) : ℝ) * ((z / 2 + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)
      have hnn : (0 : ℝ) ≤ ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ 3 := by positivity
      nlinarith
    calc 4 * ((J0 + 1 : ℕ) : ℝ) ^ 3 * Cfac
        = ((J0 + 1 : ℕ) : ℝ) ^ 3 * (4 * Cfac) := by ring
      _ ≤ ((J0 + 1 : ℕ) : ℝ) ^ 3 * ((2 : ℝ) * 10 ^ 8 * ((Nat.log 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 / (m : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hCfac_le (by positivity)
      _ = _ := by ring
  have hT_splitR : (T.card : ℝ) ≤ (Tzero.card : ℝ) + (Tmain.card : ℝ) := by exact_mod_cast hT_split
  calc (T.card : ℝ) / (2 : ℝ) ^ (2 * m)
      ≤ ((Tzero.card : ℝ) + (Tmain.card : ℝ)) / (2 : ℝ) ^ (2 * m) :=
        div_le_div_of_nonneg_right hT_splitR (by positivity)
    _ = (Tzero.card : ℝ) / (2 : ℝ) ^ (2 * m) + (Tmain.card : ℝ) / (2 : ℝ) ^ (2 * m) := add_div _ _ _
    _ ≤ _ := add_le_add hTzero_le hTmain_le

end TripleAlmostPrime

end F2tQ4b1
