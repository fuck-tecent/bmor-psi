import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BasicSetup
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.TypeIEstimate
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.LargeSieve
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeAPBounds
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.JacobiBilinearCancellation
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughPairsEquidistribution

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

private lemma sum_inv_sq_Icc_le_two (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 := by
  have htel : ∀ M : ℕ, 1 ≤ M → ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 - 1 / (M : ℝ) := by
    intro M hM
    induction M with
    | zero => omega
    | succ m ihm =>
      by_cases hm : m = 0
      · subst hm; norm_num
      · have hm1 : 1 ≤ m := by omega
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne',
            div_le_div_iff₀ (sq_pos_of_pos hm1_pos) (mul_pos hm_pos hm1_pos)]
          push_cast; nlinarith
        linarith [ihm hm1]
  by_cases hN : N = 0
  · subst hN; simp
  · have := htel N (by omega)
    have hnn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

private lemma mobius_fourth_moment_per_char
    {ε Cd : ℝ} (hε : 0 < ε) (hCd_pos : 0 < Cd)
    (hdiv : ∀ k : ℕ, 1 ≤ k → ((Nat.divisors k).card : ℝ) ≤ Cd * (k : ℝ) ^ ε)
    {P₁ P₂ z₀ Q q : ℕ} (hq : q ∈ Finset.Icc 1 Q) (χ : DirichletCharacter ℂ q) (_hχ : χ ≠ 1) :
    ‖∑ b ∈ roughInterval P₁ P₂ z₀, χ (b : ZMod q)‖ ^ 4 ≤
      (Cd ^ 3 * (Q : ℝ) ^ (3 * ε)) *
        ∑ d ∈ (Nat.divisors q).filter (fun d => d ≤ P₂ ∧ Nat.Coprime d χ.conductor),
          ‖∑ m ∈ (Finset.Icc 1 (P₂ / d)).filter (fun m => d * m ∈ roughInterval P₁ P₂ z₀),
            χ.primitiveCharacter (m : ZMod χ.conductor)‖ ^ 4 := by
  set B := roughInterval P₁ P₂ z₀
  let B_d : ℕ → Finset ℕ := fun d => (Finset.Icc 1 (P₂ / d)).filter (fun m => d * m ∈ B)
  have hmobius_4 :
      ‖∑ b ∈ B, χ (b : ZMod q)‖ ^ 4 ≤
        (Cd ^ 3 * (Q : ℝ) ^ (3 * ε)) *
          ∑ d ∈ (Nat.divisors q).filter (fun d => d ≤ P₂ ∧ Nat.Coprime d χ.conductor),
            ‖∑ m ∈ B_d d, χ.primitiveCharacter (m : ZMod χ.conductor)‖ ^ 4 := by
    simp only [Finset.mem_Icc] at hq
    set f := χ.conductor
    set ψ := χ.primitiveCharacter
    have hfdvd : f ∣ q := DirichletCharacter.conductor_dvd_level χ
    -- Pointwise identity: chi(b) = sum_{d | q, d | b} mu(d) * psi(b)
    have hpt : ∀ b ∈ B, χ (b : ZMod q) =
        ∑ d ∈ (Nat.divisors q).filter (fun d => d ∣ b),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ψ (b : ZMod f) := by
      intro b hb
      rw [← Finset.sum_mul]
      have hdvd_eq : (Nat.divisors q).filter (fun d => d ∣ b) = Nat.divisors (Nat.gcd q b) := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        have hb_pos : 0 < b := by have := (mem_roughInterval_iff.mp hb).1; omega
        have hg_pos : Nat.gcd q b ≠ 0 := (Nat.gcd_pos_of_pos_left b (by omega)).ne'
        constructor
        · rintro ⟨⟨hdq, _⟩, hdb⟩; exact ⟨Nat.dvd_gcd hdq hdb, hg_pos⟩
        · rintro ⟨hdg, _⟩; exact ⟨⟨dvd_trans hdg (Nat.gcd_dvd_left q b), by omega⟩,
            dvd_trans hdg (Nat.gcd_dvd_right q b)⟩
      rw [hdvd_eq]
      have hmoeb : (∑ d ∈ Nat.divisors (Nat.gcd q b), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
          if Nat.gcd q b = 1 then 1 else 0 := by
        have h1 : (∑ d ∈ Nat.divisors (Nat.gcd q b), ArithmeticFunction.moebius d) =
            if Nat.gcd q b = 1 then 1 else 0 := by
          have h0 : ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (Nat.gcd q b)) =
              (1 : ArithmeticFunction ℤ) (Nat.gcd q b) := by
            rw [ArithmeticFunction.moebius_mul_coe_zeta]
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h0
          rw [← h0, Nat.sum_divisorsAntidiagonal
            (f := fun x y => ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)]
          apply Finset.sum_congr rfl; intro d hd
          have hg_pos : 0 < Nat.gcd q b := Nat.gcd_pos_of_pos_left b (by omega)
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hg_pos
          have hq_pos : Nat.gcd q b / d ≠ 0 := by
            have := Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.mem_divisors.mp hd).1) hd_pos
            omega
          simp [ArithmeticFunction.zeta_apply, hq_pos]
        have hcast : ((∑ d ∈ Nat.divisors (Nat.gcd q b), ArithmeticFunction.moebius d : ℤ) : ℂ) =
            ((if Nat.gcd q b = 1 then (1 : ℤ) else 0 : ℤ) : ℂ) := by exact_mod_cast h1
        rw [Int.cast_sum] at hcast
        split_ifs at hcast ⊢ <;> simpa using hcast
      rw [hmoeb]
      by_cases hcop : Nat.gcd q b = 1
      · rw [if_pos hcop, one_mul]
        have hch := DirichletCharacter.changeLevel_primitiveCharacter χ
        have hcop_bq : Nat.Coprime b q := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop
        have hu : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).mpr hcop_bq
        rcases hu with ⟨u, hu⟩
        have hval := DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter hfdvd u
        rw [hch] at hval
        rw [← hu, hval, hu, ZMod.cast_natCast hfdvd]
      · rw [if_neg hcop, zero_mul]
        apply MulChar.map_nonunit χ
        intro hu
        exact hcop ((ZMod.isUnit_iff_coprime b q).mp hu).symm
    have hsum_eq : ∑ b ∈ B, χ (b : ZMod q) =
        ∑ d ∈ (Nat.divisors q).filter (fun d => d ≤ P₂ ∧ Nat.Coprime d f),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ψ (d : ZMod f) *
            ∑ m ∈ B_d d, ψ (m : ZMod f) := by
      rw [Finset.sum_congr rfl hpt]
      have hswap : (∑ b ∈ B, ∑ d ∈ (Nat.divisors q).filter (fun d => d ∣ b),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ψ (b : ZMod f)) =
          ∑ d ∈ Nat.divisors q, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ∑ b ∈ B.filter (fun b => d ∣ b), ψ (b : ZMod f) := by
        have h1 : ∀ b ∈ B, (∑ d ∈ (Nat.divisors q).filter (fun d => d ∣ b),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ψ (b : ZMod f)) =
            ∑ d ∈ Nat.divisors q, if d ∣ b then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ψ (b : ZMod f) else 0 :=
          fun b _ => Finset.sum_filter _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d _
        rw [Finset.mul_sum, Finset.sum_filter]
      rw [hswap]
      symm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro d hd
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
      by_cases hcond : d ≤ P₂ ∧ Nat.Coprime d f
      · rw [if_pos hcond, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
        · intro m hm
          simp only [B_d, Finset.mem_filter] at hm
          exact Finset.mem_filter.mpr ⟨hm.2, ⟨m, rfl⟩⟩
        · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
        · intro b hb
          simp only [Finset.mem_filter] at hb
          rcases hb.2 with ⟨m, rfl⟩
          have hbm := mem_roughInterval_iff.mp hb.1
          refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
            (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩, hb.1⟩, rfl⟩
        · intro m _; rw [Nat.cast_mul, map_mul]
      · rw [if_neg hcond]
        by_cases hle : d ≤ P₂
        · have hncop : ¬ Nat.Coprime d f := fun hc => hcond ⟨hle, hc⟩
          have hzero : ∀ b ∈ B.filter (fun b => d ∣ b), ψ (b : ZMod f) = 0 := by
            intro b hb
            rcases (Finset.mem_filter.mp hb).2 with ⟨m, rfl⟩
            rw [Nat.cast_mul, map_mul]
            have hψ0 : ψ (d : ZMod f) = 0 :=
              MulChar.map_nonunit ψ (fun hu => hncop ((ZMod.isUnit_iff_coprime d f).mp hu))
            rw [hψ0, zero_mul]
          rw [Finset.sum_eq_zero hzero, mul_zero]
        · have hempty : B.filter (fun b => d ∣ b) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro b hb
            have hb' := Finset.mem_filter.mp hb
            have hbm := mem_roughInterval_iff.mp hb'.1
            have : d ≤ b := Nat.le_of_dvd (by omega) hb'.2
            omega
          rw [hempty, Finset.sum_empty, mul_zero]
    -- Apply Holder inequality: (sum_{d in T} a_d)^4 <= |T|^3 * sum_{d in T} a_d^4
    set T := (Nat.divisors q).filter (fun d => d ≤ P₂ ∧ Nat.Coprime d f)
    have hnorm_sum : ‖∑ b ∈ B, χ (b : ZMod q)‖ ≤ ∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ := by
      rw [hsum_eq]
      calc ‖∑ d ∈ T, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ψ (d : ZMod f) *
              ∑ m ∈ B_d d, ψ (m : ZMod f)‖
          ≤ ∑ d ∈ T, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) * ψ (d : ZMod f) *
              ∑ m ∈ B_d d, ψ (m : ZMod f)‖ := norm_sum_le _ _
        _ ≤ ∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ := by
            apply Finset.sum_le_sum; intro d _
            rw [norm_mul, norm_mul]
            have hmu_le1 : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast]
              have h1 : |ArithmeticFunction.moebius d| ≤ 1 := by
                by_cases hsq : Squarefree d
                · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
                · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
              exact_mod_cast h1
            have hψ_le1 : ‖ψ (d : ZMod f)‖ ≤ 1 := by
              have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos hfdvd (by omega)
              have : NeZero f := ⟨hf_pos.ne'⟩
              by_cases hu : IsUnit (d : ZMod f)
              · rcases hu with ⟨u, hu⟩
                rw [← hu]
                have hpow : ‖ψ (u : ZMod f)‖ ^ Fintype.card (ZMod f)ˣ = 1 := by
                  rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
                    Units.val_one, map_one, norm_one]
                have hpos : 0 < Fintype.card (ZMod f)ˣ := Fintype.card_pos
                by_contra hgt; push_neg at hgt
                have : 1 ^ Fintype.card (ZMod f)ˣ < ‖ψ (u : ZMod f)‖ ^ Fintype.card (ZMod f)ˣ :=
                  pow_lt_pow_left₀ hgt (by norm_num) hpos.ne'
                rw [one_pow] at this; linarith
              · rw [MulChar.map_nonunit ψ hu, norm_zero]; norm_num
            have hprod_le1 : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ‖ψ (d : ZMod f)‖ ≤ 1 := by
              nlinarith [norm_nonneg ((ArithmeticFunction.moebius d : ℤ) : ℂ), norm_nonneg (ψ (d : ZMod f))]
            nlinarith [norm_nonneg (∑ m ∈ B_d d, ψ (m : ZMod f))]
    have hholder : (∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖) ^ 4 ≤
        (T.card : ℝ) ^ 3 * ∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4 := by
      have hcs1 : (∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖) ^ 2 ≤
          (T.card : ℝ) * ∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ))
          (fun d => ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖)
        simpa [Finset.sum_const, nsmul_eq_mul] using h
      have hcs2 : (∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 2) ^ 2 ≤
          (T.card : ℝ) * ∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ))
          (fun d => ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 2)
        have h4 : ∀ d ∈ T, (‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 2) ^ 2 =
            ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4 := fun _ _ => by ring
        rw [Finset.sum_congr rfl h4] at h
        simpa [Finset.sum_const, nsmul_eq_mul] using h
      calc (∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖) ^ 4
          = ((∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖) ^ 2) ^ 2 := by ring
        _ ≤ ((T.card : ℝ) * ∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (T.card : ℝ) ^ 2 * (∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 2) ^ 2 := by ring
        _ ≤ (T.card : ℝ) ^ 2 * ((T.card : ℝ) * ∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = (T.card : ℝ) ^ 3 * ∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4 := by ring
    have hT_le : (T.card : ℝ) ^ 3 ≤ Cd ^ 3 * (Q : ℝ) ^ (3 * ε) := by
      have h1 : (T.card : ℝ) ≤ ((Nat.divisors q).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
      have h2 := hdiv q hq.1
      have h3 : (q : ℝ) ^ ε ≤ (Q : ℝ) ^ ε :=
        Real.rpow_le_rpow (Nat.cast_nonneg q) (by exact_mod_cast hq.2) hε.le
      have h4 : (T.card : ℝ) ≤ Cd * (Q : ℝ) ^ ε :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hCd_pos.le))
      calc (T.card : ℝ) ^ 3 ≤ (Cd * (Q : ℝ) ^ ε) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h4 3
        _ = Cd ^ 3 * ((Q : ℝ) ^ ε) ^ 3 := by ring
        _ = Cd ^ 3 * (Q : ℝ) ^ (3 * ε) := by
            rw [← Real.rpow_natCast ((Q : ℝ) ^ ε) 3,
              ← Real.rpow_mul (Nat.cast_nonneg Q)]
            congr 2; push_cast; ring
    calc ‖∑ b ∈ B, χ (b : ZMod q)‖ ^ 4
        ≤ (∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 4
      _ ≤ (T.card : ℝ) ^ 3 * ∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4 := hholder
      _ ≤ (Cd ^ 3 * (Q : ℝ) ^ (3 * ε)) * ∑ d ∈ T, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4 :=
          mul_le_mul_of_nonneg_right hT_le (Finset.sum_nonneg (fun _ _ => by positivity))
  exact hmobius_4

private lemma collect_primitive_fourth_moment
    {ε Cd : ℝ} (hε : 0 < ε) (hCd_pos : 0 < Cd)
    (hdiv : ∀ k : ℕ, 1 ≤ k → ((Nat.divisors k).card : ℝ) ≤ Cd * (k : ℝ) ^ ε)
    {P₁ P₂ z₀ Q : ℕ} (hQ_ge2 : 2 ≤ Q) :
    (∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
      (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖∑ b ∈ roughInterval P₁ P₂ z₀, χ (b : ZMod q)‖ ^ 4)) ≤
      (4 * Cd ^ 3 * (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1)) *
        ∑ d ∈ Finset.Icc 1 P₂, (1 / (Nat.totient d : ℝ)) *
          ∑ f ∈ Finset.Icc 2 Q,
            (1 / (Nat.totient f : ℝ)) *
              (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                ‖∑ m ∈ (Finset.Icc 1 (P₂ / d)).filter (fun m => d * m ∈ roughInterval P₁ P₂ z₀),
                  ψ (m : ZMod f)‖ ^ 4) := by
  set B := roughInterval P₁ P₂ z₀
  let B_d : ℕ → Finset ℕ := fun d => (Finset.Icc 1 (P₂ / d)).filter (fun m => d * m ∈ B)
  have hmobius_4 : ∀ q ∈ Finset.Icc 1 Q, ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ b ∈ B, χ (b : ZMod q)‖ ^ 4 ≤
        (Cd ^ 3 * (Q : ℝ) ^ (3 * ε)) *
          ∑ d ∈ (Nat.divisors q).filter (fun d => d ≤ P₂ ∧ Nat.Coprime d χ.conductor),
            ‖∑ m ∈ B_d d, χ.primitiveCharacter (m : ZMod χ.conductor)‖ ^ 4 :=
    fun q hq χ hχ => mobius_fourth_moment_per_char hε hCd_pos hdiv hq χ hχ
  set F_prim : ℕ → ℕ → ℝ := fun d f =>
    (1 / (Nat.totient f : ℝ)) *
      (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
        ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4)
  have hcollect : (∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
      (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖∑ b ∈ B, χ (b : ZMod q)‖ ^ 4)) ≤
      (4 * Cd ^ 3 * (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1)) *
        ∑ d ∈ Finset.Icc 1 P₂, (1 / (Nat.totient d : ℝ)) *
          ∑ f ∈ Finset.Icc 2 Q, F_prim d f := by
    have hper_q : ∀ q ∈ Finset.Icc 1 Q,
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖∑ b ∈ B, χ (b : ZMod q)‖ ^ 4) ≤
        (Cd ^ 3 * (Q : ℝ) ^ (3 * ε)) *
          ∑ d ∈ (Finset.Icc 1 P₂).filter (fun d => d ∣ q),
            ∑ f ∈ (Finset.Icc 2 Q).filter (fun f => f * d ∣ q),
              (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4) := by
      intro q hq
      have hq' := Finset.mem_Icc.mp hq
      let : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _
      have h1 : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
            ‖∑ b ∈ B, χ (b : ZMod q)‖ ^ 4) ≤
          (Cd ^ 3 * (Q : ℝ) ^ (3 * ε)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
              ∑ d ∈ (Nat.divisors q).filter (fun d => d ≤ P₂ ∧ Nat.Coprime d χ.conductor),
                ‖∑ m ∈ B_d d, χ.primitiveCharacter (m : ZMod χ.conductor)‖ ^ 4 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro χ hχ
        exact hmobius_4 q hq χ (Finset.mem_filter.mp hχ).2
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      -- Swap sum over chi and d in (Icc 1 P2).filter (d | q)
      have hsub_d : ∀ χ : DirichletCharacter ℂ q,
          (∑ d ∈ (Nat.divisors q).filter (fun d => d ≤ P₂ ∧ Nat.Coprime d χ.conductor),
            ‖∑ m ∈ B_d d, χ.primitiveCharacter (m : ZMod χ.conductor)‖ ^ 4) =
          ∑ d ∈ (Finset.Icc 1 P₂).filter (fun d => d ∣ q),
            if Nat.Coprime d χ.conductor then
              ‖∑ m ∈ B_d d, χ.primitiveCharacter (m : ZMod χ.conductor)‖ ^ 4 else 0 := by
        intro χ
        rw [← Finset.sum_filter]
        congr 1; ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hdq, _⟩, hle, hcop⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdq (by omega), hle⟩, hdq⟩, hcop⟩
        · rintro ⟨⟨⟨_, hle⟩, hdq⟩, hcop⟩
          exact ⟨⟨hdq, by omega⟩, hle, hcop⟩
      rw [Finset.sum_congr rfl (fun χ _ => hsub_d χ), Finset.sum_comm]
      apply Finset.sum_le_sum; intro d hd
      have hd' := Finset.mem_filter.mp hd
      -- Group chi with Coprime d chi.conductor by f = chi.conductor in (Icc 2 Q).filter (f * d | q)
      rw [← Finset.sum_filter]
      set Chi_d := ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1)).filter
        (fun χ => Nat.Coprime d χ.conductor)
      have hmap_f : ∀ χ ∈ Chi_d, χ.conductor ∈ (Finset.Icc 2 Q).filter (fun f => f * d ∣ q) := by
        intro χ hχ
        simp only [Chi_d, Finset.mem_filter, Finset.mem_univ, true_and] at hχ
        have hfdvd : χ.conductor ∣ q := DirichletCharacter.conductor_dvd_level χ
        have hpos : 1 ≤ χ.conductor := Nat.pos_of_dvd_of_pos hfdvd (by omega)
        have hle : χ.conductor ≤ q := Nat.le_of_dvd (by omega) hfdvd
        have hne1 : χ.conductor ≠ 1 := by
          intro h1
          have hprim1 : χ.primitiveCharacter = 1 := by
            have : Subsingleton (ZMod χ.conductor) := h1 ▸ inferInstance
            ext x
            have hx1 : x = 1 := Units.ext (Subsingleton.elim (x : ZMod χ.conductor) 1)
            rw [hx1, Units.val_one, map_one, map_one]
          have hch := DirichletCharacter.changeLevel_primitiveCharacter χ
          rw [hprim1, map_one] at hch
          exact hχ.1 hch.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          hχ.2.symm.mul_dvd_of_dvd_of_dvd hfdvd hd'.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmap_f]
      apply Finset.sum_le_sum; intro f hf
      let : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _
      let : DecidableEq (DirichletCharacter ℂ f) := Classical.decEq _
      let g : DirichletCharacter ℂ q → DirichletCharacter ℂ f := fun χ =>
        if h : χ.conductor = f then h ▸ χ.primitiveCharacter else 1
      have hg_mem : ∀ χ ∈ Chi_d.filter (fun χ => χ.conductor = f),
          g χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive) := by
        intro χ hχ
        have hcf : χ.conductor = f := (Finset.mem_filter.mp hχ).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, hcf, dite_true]
        subst hcf; exact DirichletCharacter.primitiveCharacter_isPrimitive χ
      have hg_inj : Set.InjOn g ((Chi_d.filter (fun χ => χ.conductor = f)) : Set (DirichletCharacter ℂ q)) := by
        intro χ₁ h₁ χ₂ h₂ heq
        have hc1 : χ₁.conductor = f := (Finset.mem_filter.mp h₁).2
        have hc2 : χ₂.conductor = f := (Finset.mem_filter.mp h₂).2
        dsimp only [g] at heq
        rw [dif_pos hc1, dif_pos hc2] at heq
        have hch1 := DirichletCharacter.changeLevel_primitiveCharacter χ₁
        have hch2 := DirichletCharacter.changeLevel_primitiveCharacter χ₂
        rw [← hch1, ← hch2]
        have hfdvd : f ∣ q := dvd_trans (dvd_mul_right f d) (Finset.mem_filter.mp hf).2
        have hcast1 : DirichletCharacter.changeLevel (DirichletCharacter.conductor_dvd_level χ₁) χ₁.primitiveCharacter =
            DirichletCharacter.changeLevel hfdvd (hc1 ▸ χ₁.primitiveCharacter) := by subst hc1; rfl
        have hcast2 : DirichletCharacter.changeLevel (DirichletCharacter.conductor_dvd_level χ₂) χ₂.primitiveCharacter =
            DirichletCharacter.changeLevel hfdvd (hc2 ▸ χ₂.primitiveCharacter) := by subst hc2; rfl
        rw [hcast1, hcast2, heq]
      have hterm_eq : ∀ χ ∈ Chi_d.filter (fun χ => χ.conductor = f),
          ‖∑ m ∈ B_d d, χ.primitiveCharacter (m : ZMod χ.conductor)‖ ^ 4 =
          ‖∑ m ∈ B_d d, (g χ) (m : ZMod f)‖ ^ 4 := by
        intro χ hχ
        have hcf : χ.conductor = f := (Finset.mem_filter.mp hχ).2
        dsimp only [g]; rw [dif_pos hcf]; subst hcf; rfl
      rw [Finset.sum_congr rfl hterm_eq]
      have himg : ∑ χ ∈ Chi_d.filter (fun χ => χ.conductor = f), ‖∑ m ∈ B_d d, (g χ) (m : ZMod f)‖ ^ 4 =
          ∑ ψ ∈ (Chi_d.filter (fun χ => χ.conductor = f)).image g, ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4 :=
        (Finset.sum_image (f := fun ψ : DirichletCharacter ℂ f => ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4) hg_inj).symm
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun ψ hψ => by rcases Finset.mem_image.mp hψ with ⟨χ, hχ, rfl⟩; exact hg_mem χ hχ)
        (fun _ _ _ => by positivity)
    -- Swap sum over q with (d, f) and apply sum_{q <= Q, f*d | q} 1/phi(q) <= 4*(log Q + 1)/(phi(f)*phi(d))
    calc (∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
            (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
              ‖∑ b ∈ B, χ (b : ZMod q)‖ ^ 4))
        ≤ ∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
            ((Cd ^ 3 * (Q : ℝ) ^ (3 * ε)) *
              ∑ d ∈ (Finset.Icc 1 P₂).filter (fun d => d ∣ q),
                ∑ f ∈ (Finset.Icc 2 Q).filter (fun f => f * d ∣ q),
                  (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
                  ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                    ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4)) := by
          apply Finset.sum_le_sum; intro q hq
          exact mul_le_mul_of_nonneg_left (hper_q q hq) (by positivity)
      _ = (Cd ^ 3 * (Q : ℝ) ^ (3 * ε)) *
            ∑ d ∈ Finset.Icc 1 P₂, ∑ f ∈ Finset.Icc 2 Q,
              ((∑ q ∈ (Finset.Icc 1 Q).filter (fun q => f * d ∣ q), (1 / (Nat.totient q : ℝ))) *
                (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                  ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4)) := by
          have h1 : ∀ q ∈ Finset.Icc 1 Q,
              (1 / (Nat.totient q : ℝ)) * ((Cd ^ 3 * (Q : ℝ) ^ (3 * ε)) *
                ∑ d ∈ (Finset.Icc 1 P₂).filter (fun d => d ∣ q),
                  ∑ f ∈ (Finset.Icc 2 Q).filter (fun f => f * d ∣ q),
                    (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
                    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                      ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4)) =
              (Cd ^ 3 * (Q : ℝ) ^ (3 * ε)) *
                ∑ d ∈ Finset.Icc 1 P₂, ∑ f ∈ Finset.Icc 2 Q,
                  if f * d ∣ q then (1 / (Nat.totient q : ℝ)) *
                    (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
                    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                      ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4) else 0 := by
            intro q _
            have hrew : (1 / (Nat.totient q : ℝ)) * ((Cd ^ 3 * (Q : ℝ) ^ (3 * ε)) *
                ∑ d ∈ (Finset.Icc 1 P₂).filter (fun d => d ∣ q),
                  ∑ f ∈ (Finset.Icc 2 Q).filter (fun f => f * d ∣ q),
                    (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
                    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                      ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4)) =
                (Cd ^ 3 * (Q : ℝ) ^ (3 * ε)) *
                  ((1 / (Nat.totient q : ℝ)) *
                    ∑ d ∈ (Finset.Icc 1 P₂).filter (fun d => d ∣ q),
                      ∑ f ∈ (Finset.Icc 2 Q).filter (fun f => f * d ∣ q),
                        (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
                        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                          ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4)) := by ring
            rw [hrew]; congr 1
            rw [Finset.mul_sum, Finset.sum_filter]
            apply Finset.sum_congr rfl; intro d _
            by_cases hdq : d ∣ q
            · rw [if_pos hdq, Finset.mul_sum, Finset.sum_filter]
            · rw [if_neg hdq]
              symm; apply Finset.sum_eq_zero; intro f _
              rw [if_neg (fun hfd => hdq (dvd_trans (dvd_mul_left d f) hfd))]
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro f _
          rw [Finset.sum_mul, ← Finset.sum_filter]
      _ ≤ (4 * Cd ^ 3 * (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1)) *
            ∑ d ∈ Finset.Icc 1 P₂, (1 / (Nat.totient d : ℝ)) *
              ∑ f ∈ Finset.Icc 2 Q, F_prim d f := by
          have hsum_q_le : ∀ d ∈ Finset.Icc 1 P₂, ∀ f ∈ Finset.Icc 2 Q,
              ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => f * d ∣ q), (1 / (Nat.totient q : ℝ)) ≤
                (4 * (Real.log (Q : ℝ) + 1)) * (1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient f : ℝ)) := by
            intro d hd f hf
            have hd' := Finset.mem_Icc.mp hd
            have hf' := Finset.mem_Icc.mp hf
            have hfd_pos : 0 < f * d := by nlinarith
            have hbij : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => f * d ∣ q), (1 / (Nat.totient q : ℝ)) ≤
                ∑ k ∈ ((Finset.Icc 1 Q).filter (fun q => f * d ∣ q)).image (fun q => q / (f * d)),
                  (1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient f : ℝ)) * (1 / (Nat.totient k : ℝ)) := by
              rw [Finset.sum_image]
              · apply Finset.sum_le_sum; intro q hq
                have hq' := Finset.mem_filter.mp hq
                have hq_icc := Finset.mem_Icc.mp hq'.1
                have hq_eq : f * d * (q / (f * d)) = q := Nat.mul_div_cancel' hq'.2
                have htot1 := totient_mul_ge (f * d) (q / (f * d))
                have htot2 := totient_mul_ge f d
                have htot : Nat.totient d * Nat.totient f * Nat.totient (q / (f * d)) ≤ Nat.totient q := by
                  calc Nat.totient d * Nat.totient f * Nat.totient (q / (f * d))
                      = Nat.totient f * Nat.totient d * Nat.totient (q / (f * d)) := by ring
                    _ ≤ Nat.totient (f * d) * Nat.totient (q / (f * d)) :=
                        Nat.mul_le_mul_right _ htot2
                    _ ≤ Nat.totient (f * d * (q / (f * d))) := htot1
                    _ = Nat.totient q := by rw [hq_eq]
                have hpd : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr (by omega))
                have hpf : (0 : ℝ) < (Nat.totient f : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr (by omega))
                have hpk : (0 : ℝ) < (Nat.totient (q / (f * d)) : ℝ) := by
                  exact_mod_cast (Nat.totient_pos.mpr (Nat.div_pos (Nat.le_of_dvd (by omega) hq'.2) hfd_pos))
                have htotR : (Nat.totient d : ℝ) * (Nat.totient f : ℝ) * (Nat.totient (q / (f * d)) : ℝ) ≤
                    (Nat.totient q : ℝ) := by exact_mod_cast htot
                rw [one_div_mul_one_div, one_div_mul_one_div]
                exact one_div_le_one_div_of_le (by positivity) htotR
              · intro q₁ h₁ q₂ h₂ heq
                have h1 := (Finset.mem_filter.mp h₁).2
                have h2 := (Finset.mem_filter.mp h₂).2
                dsimp only at heq
                rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
            have hsub : ((Finset.Icc 1 Q).filter (fun q => f * d ∣ q)).image (fun q => q / (f * d)) ⊆
                Finset.Icc 1 Q := by
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
              have hq' := Finset.mem_filter.mp hq
              have hq_icc := Finset.mem_Icc.mp hq'.1
              exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hq'.2) hfd_pos,
                (Nat.div_le_self q (f * d)).trans hq_icc.2⟩
            calc ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => f * d ∣ q), (1 / (Nat.totient q : ℝ))
                ≤ ∑ k ∈ Finset.Icc 1 Q,
                    (1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient f : ℝ)) * (1 / (Nat.totient k : ℝ)) :=
                  hbij.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
              _ = (1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient f : ℝ)) *
                    ∑ k ∈ Finset.Icc 1 Q, (1 / (Nat.totient k : ℝ)) := (Finset.mul_sum _ _ _).symm
              _ ≤ (1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient f : ℝ)) * (4 * (Real.log (Q : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left (sum_inv_totient_le Q (by omega)) (by positivity)
              _ = (4 * (Real.log (Q : ℝ) + 1)) * (1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient f : ℝ)) := by ring
          have hinner_le : (∑ d ∈ Finset.Icc 1 P₂, ∑ f ∈ Finset.Icc 2 Q,
                ((∑ q ∈ (Finset.Icc 1 Q).filter (fun q => f * d ∣ q), (1 / (Nat.totient q : ℝ))) *
                  (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
                  ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                    ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4))) ≤
              (4 * (Real.log (Q : ℝ) + 1)) *
                ∑ d ∈ Finset.Icc 1 P₂, (1 / (Nat.totient d : ℝ)) *
                  ∑ f ∈ Finset.Icc 2 Q, F_prim d f := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro d hd
            rw [← mul_assoc, Finset.mul_sum]
            apply Finset.sum_le_sum; intro f hf
            have hnn : 0 ≤ (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                  ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4) :=
              Finset.sum_nonneg (fun _ _ => by positivity)
            calc _ ≤ ((4 * (Real.log (Q : ℝ) + 1)) * (1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient f : ℝ))) *
                    (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
                    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                      ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4) :=
                  mul_le_mul_of_nonneg_right (hsum_q_le d hd f hf) hnn
              _ = 4 * (Real.log (Q : ℝ) + 1) * (1 / (Nat.totient d : ℝ)) * F_prim d f := by
                  dsimp only [F_prim]; ring
          calc (Cd ^ 3 * (Q : ℝ) ^ (3 * ε)) * _
              ≤ (Cd ^ 3 * (Q : ℝ) ^ (3 * ε)) *
                  ((4 * (Real.log (Q : ℝ) + 1)) *
                    ∑ d ∈ Finset.Icc 1 P₂, (1 / (Nat.totient d : ℝ)) *
                      ∑ f ∈ Finset.Icc 2 Q, F_prim d f) :=
                mul_le_mul_of_nonneg_left hinner_le (by positivity)
            _ = _ := by ring
  exact hcollect

/-- Main 4th moment bound over all non-principal characters up to modulus Q for roughInterval P1 P2 z0.
    Uses Mobius reduction to primitive characters + Brun pure sieve (f <= Q0) + large sieve (f > Q0). -/
theorem roughInterval_fourth_moment_sum_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ (P₁ P₂ z₀ k Q₀ Q : ℕ),
      1 ≤ P₁ → P₁ ≤ P₂ → 2 ≤ z₀ → 2 ≤ Q₀ → Q₀ ≤ Q →
      let E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
      (∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
          ‖∑ b ∈ roughInterval P₁ P₂ z₀, χ (b : ZMod q)‖ ^ 4)) ≤
        C_r * (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1) *
          ((Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
            (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
            (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2)) := by
  obtain ⟨Cd, hCd_pos, hdiv⟩ := divisor_card_le_rpow (ε := ε) hε
  obtain ⟨C_ls, hCls_pos, hls⟩ := general_set_fourth_moment_dyadic_large_sieve (3 * ε) (by positivity)
  refine ⟨max (512 * Cd ^ 3) (512 * Cd ^ 3 * C_ls), by positivity,
    fun P₁ P₂ z₀ k Q₀ Q hP₁ hP₁₂ hz₀ hQ₀ hQ₀Q => ?_⟩
  dsimp only
  set E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
  set B := roughInterval P₁ P₂ z₀
  have hQ_ge2 : 2 ≤ Q := le_trans hQ₀ hQ₀Q
  let B_d : ℕ → Finset ℕ := fun d => (Finset.Icc 1 (P₂ / d)).filter (fun m => d * m ∈ B)
  set F_prim : ℕ → ℕ → ℝ := fun d f =>
    (1 / (Nat.totient f : ℝ)) *
      (letI : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _;
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
        ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4)
  have hcollect : (∑ q ∈ Finset.Icc 1 Q, (1 / (Nat.totient q : ℝ)) *
      (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖∑ b ∈ B, χ (b : ZMod q)‖ ^ 4)) ≤
      (4 * Cd ^ 3 * (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1)) *
        ∑ d ∈ Finset.Icc 1 P₂, (1 / (Nat.totient d : ℝ)) *
          ∑ f ∈ Finset.Icc 2 Q, F_prim d f :=
    collect_primitive_fourth_moment hε hCd_pos hdiv hQ_ge2
  -- Step 3: Bound sum_{f in Icc 2 Q} F_prim d f for each d in Icc 1 P2
  -- Split f into [2, Q0] (Brun pure sieve) and [Q0 + 1, Q] (dyadic large sieve)
  have hper_d : ∀ d ∈ Finset.Icc 1 P₂,
      ∑ f ∈ Finset.Icc 2 Q, F_prim d f ≤
        8 * (Q₀ : ℝ) * (((P₂ : ℝ) / (d : ℝ)) * E) ^ 4 +
          8 * (Q₀ : ℝ) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
          16 * C_ls * (P₂ : ℝ) ^ (6 * ε) *
            (((P₂ : ℝ) / (d : ℝ)) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * ((P₂ : ℝ) / (d : ℝ)) ^ 2) := by
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    have hd_pos : 0 < d := by omega
    have hsplit_f : ∑ f ∈ Finset.Icc 2 Q, F_prim d f =
        (∑ f ∈ Finset.Icc 2 Q₀, F_prim d f) + ∑ f ∈ Finset.Icc (Q₀ + 1) Q, F_prim d f := by
      have hdisj : Disjoint (Finset.Icc 2 Q₀) (Finset.Icc (Q₀ + 1) Q) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [← Finset.sum_union hdisj]
      congr 1; ext f; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hsplit_f]
    -- Identify B_d d: either empty (if d has a prime factor < z0) or roughInterval (P1/d) (P2/d) z0
    have hBd_cases : B_d d = ∅ ∨ B_d d = roughInterval (P₁ / d) (P₂ / d) z₀ := by
      by_cases hd_rough : ∀ p : ℕ, Nat.Prime p → p < z₀ → ¬ p ∣ d
      · right
        ext m
        simp only [B_d, Finset.mem_filter, Finset.mem_Icc, mem_roughInterval_iff]
        constructor
        · rintro ⟨⟨_, hm_hi⟩, hdm⟩
          have hdm' := mem_roughInterval_iff.mp hdm
          have hm_lo : P₁ / d + 1 ≤ m := by
            by_contra hlt
            have h1 : m ≤ P₁ / d := by omega
            have h2 : d * m ≤ d * (P₁ / d) := Nat.mul_le_mul_left d h1
            have h3 : d * (P₁ / d) ≤ P₁ := Nat.mul_div_le P₁ d
            omega
          exact ⟨hm_lo, hm_hi, fun p hp hlt hpm => hdm'.2.2 p hp hlt (dvd_mul_of_dvd_right hpm d)⟩
        · rintro ⟨hm_lo, hm_hi, hm_rough⟩
          have hdm_lo : P₁ + 1 ≤ d * m := by
            have h1 : d * (P₁ / d + 1) ≤ d * m := Nat.mul_le_mul_left d hm_lo
            have h2 := Nat.div_add_mod P₁ d
            have h3 := Nat.mod_lt P₁ hd_pos
            nlinarith
          have hdm_hi : d * m ≤ P₂ := (Nat.mul_le_mul_left d hm_hi).trans (Nat.mul_div_le P₂ d)
          refine ⟨⟨le_trans (Nat.le_add_left 1 (P₁ / d)) hm_lo, hm_hi⟩, mem_roughInterval_iff.mpr ⟨hdm_lo, hdm_hi, ?_⟩⟩
          intro p hp hlt hpdm
          rcases hp.dvd_mul.mp hpdm with hpd | hpm
          · exact hd_rough p hp hlt hpd
          · exact hm_rough p hp hlt hpm
      · left
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        have hdm := (Finset.mem_filter.mp hm).2
        have hdm' := mem_roughInterval_iff.mp hdm
        push_neg at hd_rough
        rcases hd_rough with ⟨p, hp, hlt, hpd⟩
        exact hdm'.2.2 p hp hlt (dvd_mul_of_dvd_left hpd m)
    -- Small conductor bound (f in [2, Q0])
    have hsmall : ∑ f ∈ Finset.Icc 2 Q₀, F_prim d f ≤
        8 * (Q₀ : ℝ) * (((P₂ : ℝ) / (d : ℝ)) * E) ^ 4 +
          8 * (Q₀ : ℝ) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 := by
      have h4_ineq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
        intro a b ha hb
        have h1 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
        have h2 : (2 * a ^ 2 + 2 * b ^ 2) ^ 2 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
          nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
        calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
          _ ≤ (2 * a ^ 2 + 2 * b ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ ≤ 8 * a ^ 4 + 8 * b ^ 4 := h2
      have hper_f : ∀ f ∈ Finset.Icc 2 Q₀,
          F_prim d f ≤ 8 * (((P₂ : ℝ) / (d : ℝ)) * E) ^ 4 +
            8 * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 := by
        intro f hf
        have hf' := Finset.mem_Icc.mp hf
        have hf_pos : 0 < f := by omega
        have : NeZero f := ⟨hf_pos.ne'⟩
        have hphi_pos : (0 : ℝ) < (Nat.totient f : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hf_pos)
        dsimp only [F_prim]
        let : DecidablePred (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive) := Classical.decPred _
        have hper_ψ : ∀ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
            ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4 ≤
              8 * (((P₂ : ℝ) / (d : ℝ)) * E) ^ 4 +
                8 * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 := by
          intro ψ hψ
          have hψ_prim : ψ.IsPrimitive := (Finset.mem_filter.mp hψ).2
          have hψ_ne1 : ψ ≠ 1 := by
            intro h1
            have hc : ψ.conductor = f := hψ_prim
            rw [h1, DirichletCharacter.conductor_one] at hc
            omega
          rcases hBd_cases with hemp | hrough
          · rw [hemp, Finset.sum_empty, norm_zero, zero_pow (by norm_num)]
            positivity
          · rw [hrough]
            have hbd := roughInterval_char_sum_bound (P₁ := P₁ / d) (P₂ := P₂ / d) (k := k)
              (Nat.div_le_div_right (c := d) hP₁₂) hz₀ hf'.1 ψ hψ_ne1
            have hdiv_le : ((P₂ / d : ℕ) : ℝ) ≤ (P₂ : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
              exact_mod_cast Nat.div_mul_le_self P₂ d
            have hE_nn : 0 ≤ E := by
              dsimp only [E]
              have : 0 ≤ Real.log (z₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀))
              positivity
            have hle_sum : ‖∑ m ∈ roughInterval (P₁ / d) (P₂ / d) z₀, ψ (m : ZMod f)‖ ≤
                ((P₂ : ℝ) / (d : ℝ)) * E + ((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k) := by
              have h1 : ((P₂ / d : ℕ) : ℝ) * E ≤ ((P₂ : ℝ) / (d : ℝ)) * E :=
                mul_le_mul_of_nonneg_right hdiv_le hE_nn
              have h2 : ((f : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k) ≤
                  ((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k) := by
                have hfQ : (f : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hf'.2
                exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              exact hbd.trans (add_le_add h1 h2)
            exact (pow_le_pow_left₀ (norm_nonneg _) hle_sum 4).trans
              (h4_ineq _ _ (by positivity) (by positivity))
        have hcard_ψ : (((Finset.univ : Finset (DirichletCharacter ℂ f)).filter
            (fun ψ => ψ.IsPrimitive)).card : ℝ) ≤ (Nat.totient f : ℝ) := by
          have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive)).card ≤
              Fintype.card (DirichletCharacter ℂ f) := by
            rw [← Finset.card_univ]; exact Finset.card_filter_le _ _
          have h2 : Fintype.card (DirichletCharacter ℂ f) = Nat.totient f := by
            have hsum := DirichletCharacter.sum_characters_eq ℂ (n := f) (1 : ZMod f)
            simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ↓reduceIte] at hsum
            exact_mod_cast hsum
          exact_mod_cast (h2 ▸ h1)
        calc (1 / (Nat.totient f : ℝ)) *
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                ‖∑ m ∈ B_d d, ψ (m : ZMod f)‖ ^ 4
            ≤ (1 / (Nat.totient f : ℝ)) *
              (((Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive)).card : ℝ) *
                (8 * (((P₂ : ℝ) / (d : ℝ)) * E) ^ 4 +
                  8 * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4) := by
              rw [mul_assoc]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              calc _ ≤ ∑ _ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun ψ => ψ.IsPrimitive),
                      (8 * (((P₂ : ℝ) / (d : ℝ)) * E) ^ 4 +
                        8 * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4) := Finset.sum_le_sum hper_ψ
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * (8 * (((P₂ : ℝ) / (d : ℝ)) * E) ^ 4 +
                8 * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [one_div_mul_eq_div, div_le_one hphi_pos]; exact hcard_ψ
          _ = _ := one_mul _
      calc ∑ f ∈ Finset.Icc 2 Q₀, F_prim d f
          ≤ ∑ _f ∈ Finset.Icc 2 Q₀, (8 * (((P₂ : ℝ) / (d : ℝ)) * E) ^ 4 +
              8 * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4) := Finset.sum_le_sum hper_f
        _ = ((Finset.Icc 2 Q₀).card : ℝ) * (8 * (((P₂ : ℝ) / (d : ℝ)) * E) ^ 4 +
              8 * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Q₀ : ℝ) * (8 * (((P₂ : ℝ) / (d : ℝ)) * E) ^ 4 +
              8 * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [Nat.card_Icc]; exact_mod_cast (by omega : Q₀ + 1 - 2 ≤ Q₀)
        _ = _ := by ring
    -- Large conductor bound (f in [Q0 + 1, Q]) via dyadic large sieve
    have hlarge : ∑ f ∈ Finset.Icc (Q₀ + 1) Q, F_prim d f ≤
        16 * C_ls * (P₂ : ℝ) ^ (6 * ε) *
          (((P₂ : ℝ) / (d : ℝ)) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * ((P₂ : ℝ) / (d : ℝ)) ^ 2) := by
      by_cases hBd_emp : B_d d = ∅
      · have hzero : ∑ f ∈ Finset.Icc (Q₀ + 1) Q, F_prim d f = 0 := by
          apply Finset.sum_eq_zero; intro f _
          dsimp only [F_prim]; rw [hBd_emp]
          simp
        rw [hzero]; positivity
      · have hP2d_pos : 1 ≤ P₂ / d := by
          rcases Finset.nonempty_iff_ne_empty.mpr hBd_emp with ⟨m, hm⟩
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1)
          omega
        set K := Nat.log 2 (Q / Q₀) + 1
        have hcover : Finset.Icc (Q₀ + 1) Q ⊆
            (Finset.range K).biUnion (fun j => Finset.Icc (Q₀ * 2 ^ j + 1) (2 * (Q₀ * 2 ^ j))) := by
          intro f hf
          simp only [Finset.mem_Icc] at hf
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
          have hfq : 1 ≤ (f - 1) / Q₀ := Nat.div_pos (by omega) (by omega)
          set j := Nat.log 2 ((f - 1) / Q₀)
          have hj_lt : j < K := by
            dsimp only [j, K]
            have hle : (f - 1) / Q₀ ≤ Q / Q₀ := Nat.div_le_div_right (by omega)
            have := Nat.log_mono_right (b := 2) hle
            omega
          have hpow_le : 2 ^ j ≤ (f - 1) / Q₀ := Nat.pow_log_le_self 2 (by omega)
          have hlt_pow : (f - 1) / Q₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
          refine ⟨j, hj_lt, ?_, ?_⟩
          · have h1 : Q₀ * 2 ^ j ≤ Q₀ * ((f - 1) / Q₀) := Nat.mul_le_mul_left Q₀ hpow_le
            have h2 := Nat.mul_div_le (f - 1) Q₀
            omega
          · have h1 : f - 1 < Q₀ * 2 ^ (j + 1) := by
              have h2 := Nat.div_add_mod (f - 1) Q₀
              have h3 := Nat.mod_lt (f - 1) (by omega : 0 < Q₀)
              nlinarith
            have hpow_eq : Q₀ * 2 ^ (j + 1) = 2 * (Q₀ * 2 ^ j) := by ring
            omega
        have hbiUnion_le : ∑ f ∈ Finset.Icc (Q₀ + 1) Q, F_prim d f ≤
            ∑ j ∈ Finset.range K, ∑ f ∈ Finset.Icc (Q₀ * 2 ^ j + 1) (2 * (Q₀ * 2 ^ j)), F_prim d f := by
          have hnn : ∀ x : ℕ, 0 ≤ F_prim d x := fun _ => by dsimp only [F_prim]; positivity
          have hbu : ∀ s : Finset ℕ,
              ∑ f ∈ s.biUnion (fun j => Finset.Icc (Q₀ * 2 ^ j + 1) (2 * (Q₀ * 2 ^ j))), F_prim d f ≤
              ∑ j ∈ s, ∑ f ∈ Finset.Icc (Q₀ * 2 ^ j + 1) (2 * (Q₀ * 2 ^ j)), F_prim d f := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a t ha ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hu := Finset.sum_union_inter (s₁ := Finset.Icc (Q₀ * 2 ^ a + 1) (2 * (Q₀ * 2 ^ a)))
                (s₂ := t.biUnion (fun j => Finset.Icc (Q₀ * 2 ^ j + 1) (2 * (Q₀ * 2 ^ j))))
                (f := F_prim d)
              have hinter_nn : 0 ≤ ∑ f ∈ Finset.Icc (Q₀ * 2 ^ a + 1) (2 * (Q₀ * 2 ^ a)) ∩
                  t.biUnion (fun j => Finset.Icc (Q₀ * 2 ^ j + 1) (2 * (Q₀ * 2 ^ j))), F_prim d f :=
                Finset.sum_nonneg (fun x _ => hnn x)
              linarith
          exact (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun x _ _ => hnn x)).trans (hbu _)
        have hdiv_le : ((P₂ / d : ℕ) : ℝ) ≤ (P₂ : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hd_pos)]
          exact_mod_cast Nat.div_mul_le_self P₂ d
        have hp2d_rpow : ((P₂ / d : ℕ) : ℝ) ^ (6 * ε) ≤ (P₂ : ℝ) ^ (6 * ε) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self P₂ d) (by positivity)
        have hdyadic : ∀ j ∈ Finset.range K,
            ∑ f ∈ Finset.Icc (Q₀ * 2 ^ j + 1) (2 * (Q₀ * 2 ^ j)), F_prim d f ≤
              C_ls * (P₂ : ℝ) ^ (6 * ε) *
                ((((P₂ : ℝ) / (d : ℝ)) ^ 4 / (Q₀ : ℝ)) * ((1 / 2 : ℝ) ^ j) +
                  ((Q₀ : ℝ) * (2 : ℝ) ^ j) * ((P₂ : ℝ) / (d : ℝ)) ^ 2) := by
          intro j _
          have hR_pos : 1 ≤ Q₀ * 2 ^ j := Nat.mul_pos (by omega) (by positivity)
          have h1 := hls (P₂ / d) (Q₀ * 2 ^ j) (B_d d) hP2d_pos hR_pos (Finset.filter_subset _ _)
          refine h1.trans ?_
          have hpow4 : ((P₂ / d : ℕ) : ℝ) ^ 4 ≤ ((P₂ : ℝ) / (d : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le 4
          have hpow2 : ((P₂ / d : ℕ) : ℝ) ^ 2 ≤ ((P₂ : ℝ) / (d : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le 2
          have hRcast : ((Q₀ * 2 ^ j : ℕ) : ℝ) = (Q₀ : ℝ) * (2 : ℝ) ^ j := by push_cast; rfl
          rw [hRcast]
          have hdiv_eq : ((P₂ : ℝ) / (d : ℝ)) ^ 4 / ((Q₀ : ℝ) * (2 : ℝ) ^ j) =
              (((P₂ : ℝ) / (d : ℝ)) ^ 4 / (Q₀ : ℝ)) * ((1 / 2 : ℝ) ^ j) := by
            rw [one_div, inv_pow, div_mul_eq_div_div, div_eq_mul_inv]
          have h23 : 2 * (3 * ε) = 6 * ε := by ring
          rw [← hdiv_eq, h23]
          apply mul_le_mul (mul_le_mul_of_nonneg_left hp2d_rpow hCls_pos.le) _ (by positivity) (by positivity)
          exact add_le_add (div_le_div_of_nonneg_right hpow4 (by positivity))
            (mul_le_mul_of_nonneg_left hpow2 (by positivity))
        have hgeo1 : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
          have heq : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
          linarith
        have hgeo2 : ∑ j ∈ Finset.range K, (2 : ℝ) ^ j ≤ 4 * ((Q : ℝ) / (Q₀ : ℝ)) := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
          have hpowK : (2 : ℝ) ^ K ≤ 4 * ((Q : ℝ) / (Q₀ : ℝ)) := by
            dsimp only [K]; rw [pow_succ]
            have hlog_le : (2 : ℝ) ^ (Nat.log 2 (Q / Q₀)) ≤ ((Q / Q₀ : ℕ) : ℝ) := by
              exact_mod_cast Nat.pow_log_le_self 2 (by
                have : 1 ≤ Q / Q₀ := Nat.div_pos (by omega) (by omega); omega)
            have hdiv_Q : ((Q / Q₀ : ℕ) : ℝ) ≤ (Q : ℝ) / (Q₀ : ℝ) := by
              rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < Q₀))]
              exact_mod_cast Nat.div_mul_le_self Q Q₀
            linarith
          linarith
        calc ∑ f ∈ Finset.Icc (Q₀ + 1) Q, F_prim d f
            ≤ ∑ j ∈ Finset.range K, C_ls * (P₂ : ℝ) ^ (6 * ε) *
                ((((P₂ : ℝ) / (d : ℝ)) ^ 4 / (Q₀ : ℝ)) * ((1 / 2 : ℝ) ^ j) +
                  ((Q₀ : ℝ) * (2 : ℝ) ^ j) * ((P₂ : ℝ) / (d : ℝ)) ^ 2) :=
              hbiUnion_le.trans (Finset.sum_le_sum hdyadic)
          _ = C_ls * (P₂ : ℝ) ^ (6 * ε) *
                ((((P₂ : ℝ) / (d : ℝ)) ^ 4 / (Q₀ : ℝ)) * (∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j) +
                  (Q₀ : ℝ) * ((P₂ : ℝ) / (d : ℝ)) ^ 2 * (∑ j ∈ Finset.range K, (2 : ℝ) ^ j)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1; congr 1
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          _ ≤ C_ls * (P₂ : ℝ) ^ (6 * ε) *
                ((((P₂ : ℝ) / (d : ℝ)) ^ 4 / (Q₀ : ℝ)) * 2 +
                  (Q₀ : ℝ) * ((P₂ : ℝ) / (d : ℝ)) ^ 2 * (4 * ((Q : ℝ) / (Q₀ : ℝ)))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact add_le_add (mul_le_mul_of_nonneg_left hgeo1 (by positivity))
                (mul_le_mul_of_nonneg_left hgeo2 (by positivity))
          _ ≤ 16 * C_ls * (P₂ : ℝ) ^ (6 * ε) *
                (((P₂ : ℝ) / (d : ℝ)) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * ((P₂ : ℝ) / (d : ℝ)) ^ 2) := by
              have hQ0_ne : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q₀ ≠ 0)
              have hsimp : (Q₀ : ℝ) * ((P₂ : ℝ) / (d : ℝ)) ^ 2 * (4 * ((Q : ℝ) / (Q₀ : ℝ))) =
                  4 * ((Q : ℝ) * ((P₂ : ℝ) / (d : ℝ)) ^ 2) := by field_simp
              rw [hsimp]
              have hnn1 : 0 ≤ ((P₂ : ℝ) / (d : ℝ)) ^ 4 / (Q₀ : ℝ) := by positivity
              have hnn2 : 0 ≤ (Q : ℝ) * ((P₂ : ℝ) / (d : ℝ)) ^ 2 := by positivity
              have hnn3 : 0 ≤ C_ls * (P₂ : ℝ) ^ (6 * ε) := by positivity
              nlinarith
    linarith
  -- Step 4: Sum over d in Icc 1 P2 using 1/phi(d) <= 1, sum 1/d^2 <= 2, sum 1/phi(d) <= 4*(log P2 + 1)
  have hsum_d : (∑ d ∈ Finset.Icc 1 P₂, (1 / (Nat.totient d : ℝ)) *
      ∑ f ∈ Finset.Icc 2 Q, F_prim d f) ≤
      16 * (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
        32 * (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
        32 * C_ls * (P₂ : ℝ) ^ (6 * ε) *
          ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2) := by
    have hphi_ge1 : ∀ d ∈ Finset.Icc 1 P₂, (1 : ℝ) / (Nat.totient d : ℝ) ≤ 1 := by
      intro d hd
      have h1 : 1 ≤ Nat.totient d := Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
      rw [div_le_one (by exact_mod_cast h1)]; exact_mod_cast h1
    have hd_pow4_le : ∀ d ∈ Finset.Icc 1 P₂,
        (1 / (Nat.totient d : ℝ)) * (1 / ((d : ℝ) ^ 4)) ≤ 1 / ((d : ℝ) ^ 2) := by
      intro d hd
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have h4 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := by
        calc (d : ℝ) ^ 2 = (d : ℝ) ^ 2 * 1 := by ring
          _ ≤ (d : ℝ) ^ 2 * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hd2 (sq_nonneg _)
          _ = (d : ℝ) ^ 4 := by ring
      calc (1 / (Nat.totient d : ℝ)) * (1 / ((d : ℝ) ^ 4))
          ≤ 1 * (1 / ((d : ℝ) ^ 4)) := mul_le_mul_of_nonneg_right (hphi_ge1 d hd) (by positivity)
        _ = 1 / ((d : ℝ) ^ 4) := one_mul _
        _ ≤ 1 / ((d : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) h4
    have hd_pow2_le : ∀ d ∈ Finset.Icc 1 P₂,
        (1 / (Nat.totient d : ℝ)) * (1 / ((d : ℝ) ^ 2)) ≤ 1 / ((d : ℝ) ^ 2) := by
      intro d hd
      calc (1 / (Nat.totient d : ℝ)) * (1 / ((d : ℝ) ^ 2))
          ≤ 1 * (1 / ((d : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right (hphi_ge1 d hd) (by positivity)
        _ = 1 / ((d : ℝ) ^ 2) := one_mul _
    have hterm_d : ∀ d ∈ Finset.Icc 1 P₂,
        (1 / (Nat.totient d : ℝ)) * ∑ f ∈ Finset.Icc 2 Q, F_prim d f ≤
          (8 * (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
            16 * C_ls * (P₂ : ℝ) ^ (6 * ε) *
              ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2)) * (1 / ((d : ℝ) ^ 2)) +
          (8 * (Q₀ : ℝ) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4) *
            (1 / (Nat.totient d : ℝ)) := by
      intro d hd
      have h1 := mul_le_mul_of_nonneg_left (hper_d d hd) (by positivity : 0 ≤ 1 / (Nat.totient d : ℝ))
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hd).1; omega : d ≠ 0)
      have hrew : (1 / (Nat.totient d : ℝ)) *
            (8 * (Q₀ : ℝ) * (((P₂ : ℝ) / (d : ℝ)) * E) ^ 4 +
              8 * (Q₀ : ℝ) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
              16 * C_ls * (P₂ : ℝ) ^ (6 * ε) *
                (((P₂ : ℝ) / (d : ℝ)) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * ((P₂ : ℝ) / (d : ℝ)) ^ 2)) =
          (8 * (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
            16 * C_ls * (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ))) *
              ((1 / (Nat.totient d : ℝ)) * (1 / ((d : ℝ) ^ 4))) +
          (16 * C_ls * (P₂ : ℝ) ^ (6 * ε) * ((Q : ℝ) * (P₂ : ℝ) ^ 2)) *
              ((1 / (Nat.totient d : ℝ)) * (1 / ((d : ℝ) ^ 2))) +
          (8 * (Q₀ : ℝ) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4) *
              (1 / (Nat.totient d : ℝ)) := by
        field_simp; ring
      rw [hrew] at h1
      have hA := mul_le_mul_of_nonneg_left (hd_pow4_le d hd) (by positivity : 0 ≤
        8 * (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
          16 * C_ls * (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ)))
      have hB := mul_le_mul_of_nonneg_left (hd_pow2_le d hd) (by positivity : 0 ≤
        16 * C_ls * (P₂ : ℝ) ^ (6 * ε) * ((Q : ℝ) * (P₂ : ℝ) ^ 2))
      linarith
    calc ∑ d ∈ Finset.Icc 1 P₂, (1 / (Nat.totient d : ℝ)) * ∑ f ∈ Finset.Icc 2 Q, F_prim d f
        ≤ (8 * (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
            16 * C_ls * (P₂ : ℝ) ^ (6 * ε) *
              ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2)) *
            (∑ d ∈ Finset.Icc 1 P₂, (1 : ℝ) / ((d : ℝ) ^ 2)) +
          (8 * (Q₀ : ℝ) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4) *
            (∑ d ∈ Finset.Icc 1 P₂, (1 : ℝ) / (Nat.totient d : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hterm_d
      _ ≤ (8 * (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
            16 * C_ls * (P₂ : ℝ) ^ (6 * ε) *
              ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2)) * 2 +
          (8 * (Q₀ : ℝ) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4) *
            (4 * (Real.log (P₂ : ℝ) + 1)) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two P₂) (by positivity))
            (mul_le_mul_of_nonneg_left (sum_inv_totient_le P₂ (by omega)) (by positivity))
      _ = _ := by ring
  -- Combine Step 2 + Step 4
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) + 1 := by
    have : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))
    linarith
  have hlogP2_nn : 0 ≤ Real.log (P₂ : ℝ) + 1 := by
    have : 0 ≤ Real.log (P₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P₂))
    linarith
  refine (hcollect.trans (mul_le_mul_of_nonneg_left hsum_d (by positivity))).trans ?_
  set M := max (512 * Cd ^ 3) (512 * Cd ^ 3 * C_ls)
  have hM1 : 512 * Cd ^ 3 ≤ M := le_max_left _ _
  have hM2 : 512 * Cd ^ 3 * C_ls ≤ M := le_max_right _ _
  have hA_nn : 0 ≤ (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 := by positivity
  have hB_nn : 0 ≤ (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 := by positivity
  have hC_nn : 0 ≤ (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2) := by positivity
  have hQL_nn : 0 ≤ (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1) := by positivity
  have hCd3_pos : 0 < Cd ^ 3 := pow_pos hCd_pos 3
  have h1 : 64 * Cd ^ 3 ≤ M := by linarith
  have h2 : 128 * Cd ^ 3 ≤ M := by linarith
  have h3 : 128 * Cd ^ 3 * C_ls ≤ M := by linarith [mul_pos hCd3_pos hCls_pos]
  calc (4 * Cd ^ 3 * (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1)) *
        (16 * (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
          32 * (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
          32 * C_ls * (P₂ : ℝ) ^ (6 * ε) *
            ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2))
      = (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1) *
          ((64 * Cd ^ 3) * ((Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4) +
            (128 * Cd ^ 3) * ((Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) *
              (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4) +
            (128 * Cd ^ 3 * C_ls) * ((P₂ : ℝ) ^ (6 * ε) *
              ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2))) := by ring
    _ ≤ (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1) *
          (M * ((Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4) +
            M * ((Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) *
              (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4) +
            M * ((P₂ : ℝ) ^ (6 * ε) *
              ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ hQL_nn
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 hA_nn)
          (mul_le_mul_of_nonneg_right h2 hB_nn)) (mul_le_mul_of_nonneg_right h3 hC_nn)
    _ = _ := by ring

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
