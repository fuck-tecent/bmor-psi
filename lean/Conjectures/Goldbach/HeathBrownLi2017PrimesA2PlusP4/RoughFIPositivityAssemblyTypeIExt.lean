import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BoxRoughTypeI
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.TypeIExtendedFourier

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-!
# Extended Type I Estimate for `boxRoughCount X z₀`

Reuses `halfRoot_expSum_l2_bound` (`TypeIExtended.lean`), the 3-fold box smoothing and
divisor tail bounds (`TypeIExtendedFourier.lean`), and the non-coprime `gcd >= z₀`
decomposition (`BoxRoughTypeI.lean`) to prove an extended Type I level of distribution
`theta = 51/100` for `boxRoughCount X z₀` with `z₀ = floor((log X)^30)`.
-/

section RoughExtendedFourier

/-- Indicator of squares of elements of `boxRoughs X z₀` divisible by `g`. -/
noncomputable def boxRoughDivSqInd (X z₀ g n : ℕ) : ℂ :=
  if ∃ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), b ^ 2 = n then 1 else 0

lemma sum_norm_sq_boxRoughDivSqInd {X z₀ g : ℕ} (hX : 100000 ≤ X) :
    (∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2), ‖boxRoughDivSqInd X z₀ g n‖ ^ 2) =
      (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) := by
  classical
  have h1 : ∀ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
      ‖boxRoughDivSqInd X z₀ g n‖ ^ 2 =
        if ∃ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), b ^ 2 = n then (1 : ℝ) else 0 := by
    intro n _
    by_cases h : ∃ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), b ^ 2 = n
    · have hval : boxRoughDivSqInd X z₀ g n = 1 := by
        unfold boxRoughDivSqInd; split_ifs; rfl
      rw [hval, ite_eq_left_iff.mpr (fun hn => absurd h hn)]; simp
    · have hval : boxRoughDivSqInd X z₀ g n = 0 := by
        unfold boxRoughDivSqInd; split_ifs; rfl
      rw [hval, ite_eq_right_iff.mpr (fun hp => absurd hp h)]; simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hp1_ge4 : 4 ≤ boxP1 X := (box_params_ge hX).1
  have heq : (Finset.Icc 1 ((boxP2 X) ^ 2)).filter
        (fun n => ∃ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), b ^ 2 = n) =
      ((boxRoughs X z₀).filter (fun b => g ∣ b)).image (fun b => b ^ 2) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨_, b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      have hb' := mem_boxRoughs_iff.mp hb.1
      have hbI := Finset.mem_Icc.mp hb'.1
      exact ⟨⟨by nlinarith, Nat.pow_le_pow_left hbI.2 2⟩, b, hb, rfl⟩
  rw [heq]
  apply Finset.card_image_of_injOn
  intro b₁ _ b₂ _ h
  dsimp only at h
  nlinarith

lemma sum_boxRoughDivSqInd_eExp_eq {X z₀ g : ℕ} (hX : 100000 ≤ X) (θ : ℝ) :
    (∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2), boxRoughDivSqInd X z₀ g n * eExp ((n : ℝ) * θ)) =
      ∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), eExp (((b ^ 2 : ℕ) : ℝ) * θ) := by
  classical
  have h1 : ∀ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
      boxRoughDivSqInd X z₀ g n * eExp ((n : ℝ) * θ) =
        if ∃ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), b ^ 2 = n then
          eExp ((n : ℝ) * θ) else 0 := by
    intro n _
    by_cases h : ∃ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), b ^ 2 = n
    · have hval : boxRoughDivSqInd X z₀ g n = 1 := by
        unfold boxRoughDivSqInd; split_ifs; rfl
      rw [hval, ite_eq_left_iff.mpr (fun hn => absurd h hn)]; simp
    · have hval : boxRoughDivSqInd X z₀ g n = 0 := by
        unfold boxRoughDivSqInd; split_ifs; rfl
      rw [hval, ite_eq_right_iff.mpr (fun hp => absurd hp h)]; simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have hp1_ge4 : 4 ≤ boxP1 X := (box_params_ge hX).1
  have heq : (Finset.Icc 1 ((boxP2 X) ^ 2)).filter
        (fun n => ∃ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), b ^ 2 = n) =
      ((boxRoughs X z₀).filter (fun b => g ∣ b)).image (fun b => b ^ 2) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨_, b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      have hb' := mem_boxRoughs_iff.mp hb.1
      have hbI := Finset.mem_Icc.mp hb'.1
      exact ⟨⟨by nlinarith, Nat.pow_le_pow_left hbI.2 2⟩, b, hb, rfl⟩
  rw [heq]
  exact Finset.sum_image (f := fun n : ℕ => eExp ((n : ℝ) * θ))
    (fun b₁ _ b₂ _ h => by nlinarith)

lemma card_boxRoughs_dvd_le {X z₀ g : ℕ} (hX : 100000 ≤ X) (hg : 1 ≤ g) :
    ((boxRoughs X z₀).filter (fun b => g ∣ b)).card ≤ boxP2 X / g := by
  have hp1_ge4 : 4 ≤ boxP1 X := (box_params_ge hX).1
  have hsub : (boxRoughs X z₀).filter (fun b => g ∣ b) ⊆
      (Finset.Icc 1 (boxP2 X / g)).image (fun m => g * m) := by
    intro b hb
    simp only [Finset.mem_filter] at hb
    have hb' := mem_boxRoughs_iff.mp hb.1
    have hbI := Finset.mem_Icc.mp hb'.1
    rcases hb.2 with ⟨m, rfl⟩
    refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hm0
      have : m = 0 := by omega
      subst this; simp at hbI; omega
    · exact (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by rw [mul_comm]; exact hbI.2)
  calc ((boxRoughs X z₀).filter (fun b => g ∣ b)).card
      ≤ ((Finset.Icc 1 (boxP2 X / g)).image (fun m => g * m)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (boxP2 X / g)).card := Finset.card_image_le
    _ = boxP2 X / g := by rw [Nat.card_Icc]; simp

/-- Upper and lower sandwich of the coprime `boxRoughs X z₀` congruence sum by `smoothedCongSum`. -/
lemma sum_countEvenCong_rough_coprime_sandwich {X z₀ d L : ℕ} (hd : 1 ≤ d) (hodd : Odd d)
    (hL : 1 ≤ L) (_h2L : 2 * L ≤ boxK X) :
    let S := (boxRoughs X z₀).filter (fun b => Nat.Coprime b d)
    smoothedCongSum d 1 ((boxK X : ℤ) - 2 * (L : ℤ)) L S ≤
      (∑ b ∈ S, (countEvenCong (b ^ 2) d (boxK X) : ℝ)) ∧
    (∑ b ∈ S, (countEvenCong (b ^ 2) d (boxK X) : ℝ)) ≤
      smoothedCongSum d (1 - 2 * (L : ℤ)) (boxK X : ℤ) L S := by
  intro S
  have hrew : (∑ b ∈ S, (countEvenCong (b ^ 2) d (boxK X) : ℝ)) =
      ∑ b ∈ S, ∑ ν ∈ negOneSqRoots d,
        ∑ k ∈ Finset.Icc (1 : ℤ) (boxK X : ℤ),
          if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((b ^ 2 : ℕ) : ℤ) then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl; intro b hb
    have hcop : Nat.Coprime b d := (Finset.mem_filter.mp hb).2
    rw [countEvenCong_sq_eq_sum_halfRoot hd hodd hcop, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro ν _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun (k : ℕ) _ => (k : ℤ)) ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by exact_mod_cast hk.1.1, by exact_mod_cast hk.1.2⟩, hk.2⟩
    · intro a _ c _ h; exact_mod_cast h
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨k.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
      have hkc : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
      rw [hkc]; exact ⟨⟨by omega, by omega⟩, hk.2⟩
  rw [hrew]
  constructor
  · unfold smoothedCongSum
    apply Finset.sum_le_sum; intro b _
    apply Finset.sum_le_sum; intro ν _
    have hsub : Finset.Icc ((1 : ℤ) + 2) (((boxK X : ℤ) - 2 * (L : ℤ)) + 2 * (L : ℤ)) ⊆
        Finset.Icc (1 : ℤ) (boxK X : ℤ) := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    calc (∑ k ∈ Finset.Icc ((1 : ℤ) + 2) (((boxK X : ℤ) - 2 * (L : ℤ)) + 2 * (L : ℤ)),
          if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((b ^ 2 : ℕ) : ℤ) then
            boxConv3 1 ((boxK X : ℤ) - 2 * (L : ℤ)) L k else 0)
        ≤ ∑ k ∈ Finset.Icc ((1 : ℤ) + 2) (((boxK X : ℤ) - 2 * (L : ℤ)) + 2 * (L : ℤ)),
            if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((b ^ 2 : ℕ) : ℤ) then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum; intro k _
          split_ifs
          · exact boxConv3_le_one _ _ _ _
          · exact le_rfl
      _ ≤ ∑ k ∈ Finset.Icc (1 : ℤ) (boxK X : ℤ),
            if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((b ^ 2 : ℕ) : ℤ) then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> norm_num)
  · unfold smoothedCongSum
    apply Finset.sum_le_sum; intro b _
    apply Finset.sum_le_sum; intro ν _
    have hsub : Finset.Icc (1 : ℤ) (boxK X : ℤ) ⊆
        Finset.Icc ((1 - 2 * (L : ℤ)) + 2) ((boxK X : ℤ) + 2 * (L : ℤ)) := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    calc (∑ k ∈ Finset.Icc (1 : ℤ) (boxK X : ℤ),
          if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((b ^ 2 : ℕ) : ℤ) then (1 : ℝ) else 0)
        = ∑ k ∈ Finset.Icc (1 : ℤ) (boxK X : ℤ),
            if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((b ^ 2 : ℕ) : ℤ) then
              boxConv3 (1 - 2 * (L : ℤ)) (boxK X : ℤ) L k else 0 := by
          apply Finset.sum_congr rfl; intro k hk
          rw [Finset.mem_Icc] at hk
          rw [boxConv3_eq_one_of_mem hL hk.1 hk.2]
      _ ≤ ∑ k ∈ Finset.Icc ((1 - 2 * (L : ℤ)) + 2) ((boxK X : ℤ) + 2 * (L : ℤ)),
            if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((b ^ 2 : ℕ) : ℤ) then
              boxConv3 (1 - 2 * (L : ℤ)) (boxK X : ℤ) L k else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ => by split_ifs; exact boxConv3_nonneg _ _ _ _; exact le_rfl)

/-- Mobius expansion of `∑ b ∈ (boxRoughs X z₀).filter (Nat.Coprime · d), f b` over `d.divisors`,
    split at cutoff `G`. -/
lemma norm_sum_coprime_rough_le_mobius_split {X z₀ d G : ℕ} (hX : 100000 ≤ X)
    (hd : 1 ≤ d) (f : ℕ → ℂ) (hf1 : ∀ b ∈ boxRoughs X z₀, ‖f b‖ ≤ 1) :
    ‖∑ b ∈ (boxRoughs X z₀).filter (fun b => Nat.Coprime b d), f b‖ ≤
      (∑ g ∈ d.divisors.filter (fun g => g ≤ G),
        ‖∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), f b‖) +
      (∑ g ∈ d.divisors.filter (fun g => G < g),
        (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ)) := by
  have hp1_ge4 : 4 ≤ boxP1 X := (box_params_ge hX).1
  have hmob : (∑ b ∈ (boxRoughs X z₀).filter (fun b => Nat.Coprime b d), f b) =
      ∑ g ∈ d.divisors, (ArithmeticFunction.moebius g : ℂ) *
        ∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), f b := by
    have h1 : (∑ b ∈ (boxRoughs X z₀).filter (fun b => Nat.Coprime b d), f b) =
        ∑ b ∈ boxRoughs X z₀,
          (∑ g ∈ (Nat.gcd b d).divisors, (ArithmeticFunction.moebius g : ℂ)) * f b := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      have hmoeb : (∑ g ∈ (Nat.gcd b d).divisors, (ArithmeticFunction.moebius g : ℂ)) =
          if Nat.gcd b d = 1 then 1 else 0 := by
        have hZ : (∑ g ∈ (Nat.gcd b d).divisors, (ArithmeticFunction.moebius g : ℤ)) =
            if Nat.gcd b d = 1 then 1 else 0 := by
          have hg_pos : 0 < Nat.gcd b d := Nat.gcd_pos_of_pos_right b (by omega)
          have := ArithmeticFunction.moebius_mul_coe_zeta
          have happ := congr_arg (fun F : ArithmeticFunction ℤ => F (Nat.gcd b d)) this
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at happ
          have hsum_eq : (∑ x ∈ (Nat.gcd b d).divisorsAntidiagonal,
              ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
              ∑ g ∈ (Nat.gcd b d).divisors, ArithmeticFunction.moebius g := by
            rw [Nat.sum_divisorsAntidiagonal (f := fun x y =>
              ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)]
            apply Finset.sum_congr rfl; intro g hg
            have hdiv_pos : 0 < Nat.gcd b d / g :=
              Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.dvd_of_mem_divisors hg))
                (Nat.pos_of_mem_divisors hg)
            simp [ArithmeticFunction.zeta_apply, hdiv_pos.ne']
          rw [hsum_eq] at happ
          exact happ
        exact_mod_cast hZ
      rw [hmoeb]
      by_cases hcop : Nat.Coprime b d
      · simp [hcop]
      · simp [hcop]
    rw [h1]
    have h2 : ∀ b ∈ boxRoughs X z₀,
        (∑ g ∈ (Nat.gcd b d).divisors, (ArithmeticFunction.moebius g : ℂ)) * f b =
        ∑ g ∈ d.divisors, if g ∣ b then (ArithmeticFunction.moebius g : ℂ) * f b else 0 := by
      intro b hb
      have hb_pos : 0 < b := by
        have := (Finset.mem_Icc.mp (mem_boxRoughs_iff.mp hb).1).1; omega
      have hdiv_eq : (Nat.gcd b d).divisors = d.divisors.filter (fun g => g ∣ b) := by
        ext g
        simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hgb, hgd⟩, _⟩; exact ⟨⟨hgd, by omega⟩, hgb⟩
        · rintro ⟨⟨hgd, _⟩, hgb⟩
          exact ⟨⟨hgb, hgd⟩, (Nat.gcd_pos_of_pos_left d hb_pos).ne'⟩
      rw [hdiv_eq, Finset.sum_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro g _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro g _
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hmob]
  have hsplit : (∑ g ∈ d.divisors, (ArithmeticFunction.moebius g : ℂ) *
        ∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), f b) =
      (∑ g ∈ d.divisors.filter (fun g => g ≤ G), (ArithmeticFunction.moebius g : ℂ) *
        ∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), f b) +
      (∑ g ∈ d.divisors.filter (fun g => G < g), (ArithmeticFunction.moebius g : ℂ) *
        ∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), f b) := by
    have hcompl : d.divisors.filter (fun g => ¬ g ≤ G) = d.divisors.filter (fun g => G < g) := by
      ext g; simp only [Finset.mem_filter, not_le]
    rw [← hcompl]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hmu_le : ∀ g : ℕ, ‖(ArithmeticFunction.moebius g : ℂ)‖ ≤ 1 := by
    intro g
    rw [Complex.norm_intCast]
    have h2 : |ArithmeticFunction.moebius g| ≤ 1 := by
      by_cases hsq : Squarefree g
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        rcases neg_one_pow_eq_or ℤ (g.primeFactors.card) with h0 | h0 <;> simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    exact_mod_cast h2
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [norm_mul]
    calc ‖(ArithmeticFunction.moebius g : ℂ)‖ *
            ‖∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), f b‖
        ≤ 1 * ‖∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), f b‖ :=
          mul_le_mul_of_nonneg_right (hmu_le g) (norm_nonneg _)
      _ = _ := one_mul _
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [norm_mul]
    have hinner : ‖∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), f b‖ ≤
        (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) := by
      calc ‖∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), f b‖
          ≤ ∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), ‖f b‖ := norm_sum_le _ _
        _ ≤ ∑ _b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), (1 : ℝ) :=
            Finset.sum_le_sum fun b hb => hf1 b (Finset.mem_filter.mp hb).1
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    calc ‖(ArithmeticFunction.moebius g : ℂ)‖ *
            ‖∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b), f b‖
        ≤ 1 * (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) :=
          mul_le_mul (hmu_le g) hinner (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _

set_option maxHeartbeats 400000 in
/-- Fourier bound for `smoothedCongSum d A B L S` where `S = (boxRoughs X z₀).filter (Nat.Coprime · d)`,
    using Mobius inversion split at cutoff `G`. -/
lemma abs_smoothedCongSum_rough_sub_main_le {X z₀ d L G : ℕ} {A B : ℤ}
    (hX : 100000 ≤ X) (hd : 1 ≤ d) (hodd : Odd d) (hAB : A ≤ B) (hL : 1 ≤ L) :
    let S := (boxRoughs X z₀).filter (fun b => Nat.Coprime b d)
    |smoothedCongSum d A B L S - ((rho d : ℝ) / (d : ℝ)) * ((B - A + 1 : ℤ) : ℝ) * (S.card : ℝ)| ≤
      ∑ r ∈ Finset.Icc 1 (d / 2),
        ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2 *
          ((∑ g ∈ d.divisors.filter (fun g => g ≤ G),
              ∑ ν ∈ negOneSqRoots d,
                ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
                  boxRoughDivSqInd X z₀ g n *
                    eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
            (rho d : ℝ) *
              ∑ g ∈ d.divisors.filter (fun g => G < g),
                (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ)) := by
  intro S
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  -- Express `smoothedCongSum` as complex Fourier sum over `h ∈ range d`
  have hfour : (smoothedCongSum d A B L S : ℂ) =
      ((1 : ℂ) / (d : ℂ)) * ∑ h ∈ Finset.range d,
        (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
          (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
        (∑ ν ∈ negOneSqRoots d,
          ∑ b ∈ S, eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) := by
    unfold smoothedCongSum
    simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero]
    have hstep1 : (∑ b ∈ S, ∑ ν ∈ negOneSqRoots d,
        ∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
          if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((b ^ 2 : ℕ) : ℤ) then (boxConv3 A B L k : ℂ) else 0) =
        ((1 : ℂ) / (d : ℂ)) * ∑ b ∈ S, ∑ ν ∈ negOneSqRoots d,
          ∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
            (boxConv3 A B L k : ℂ) *
              ∑ h ∈ Finset.range d,
                eExp (((h : ℝ) * ((k - (halfRoot d ν : ℤ) * ((b ^ 2 : ℕ) : ℤ) : ℤ) : ℝ)) / (d : ℝ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [sum_eExp_div_eq_ite hd]
      split_ifs
      · have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        field_simp
      · simp
    rw [hstep1]; congr 1
    have hswap : ∀ b ∈ S, ∀ ν ∈ negOneSqRoots d,
        (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
          (boxConv3 A B L k : ℂ) *
            ∑ h ∈ Finset.range d,
              eExp (((h : ℝ) * ((k - (halfRoot d ν : ℤ) * ((b ^ 2 : ℕ) : ℤ) : ℤ) : ℝ)) / (d : ℝ))) =
        ∑ h ∈ Finset.range d,
          (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
            (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
          eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))) := by
      intro b _ ν _
      trans (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)), ∑ h ∈ Finset.range d,
          (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ))) *
            eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))))
      · apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _
        rw [mul_assoc, ← eExp_add]; congr 2; push_cast; ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h _
        rw [Finset.sum_mul]
    calc (∑ b ∈ S, ∑ ν ∈ negOneSqRoots d,
          ∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
            (boxConv3 A B L k : ℂ) *
              ∑ h ∈ Finset.range d,
                eExp (((h : ℝ) * ((k - (halfRoot d ν : ℤ) * ((b ^ 2 : ℕ) : ℤ) : ℤ) : ℝ)) / (d : ℝ)))
        = ∑ b ∈ S, ∑ ν ∈ negOneSqRoots d, ∑ h ∈ Finset.range d,
            (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
              (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
            eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))) := by
          apply Finset.sum_congr rfl; intro b hb
          apply Finset.sum_congr rfl; intro ν hν
          exact hswap b hb ν hν
      _ = ∑ h ∈ Finset.range d,
            (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
              (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
            (∑ ν ∈ negOneSqRoots d, ∑ b ∈ S,
              eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) := by
          rw [Finset.sum_comm]
          have h1 : ∀ ν ∈ negOneSqRoots d,
              (∑ b ∈ S, ∑ h ∈ Finset.range d,
                (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
                  (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
                eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) =
              ∑ h ∈ Finset.range d,
                (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
                  (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
                ∑ b ∈ S, eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))) := by
            intro ν _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro h _
            rw [← Finset.mul_sum]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro h _
          rw [← Finset.mul_sum]
  have hrange : Finset.range d = insert 0 (Finset.Icc 1 (d - 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 (d - 1) := by simp
  have hmain0 : ((1 : ℂ) / (d : ℂ)) *
      ((∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
          (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((0 : ℝ) / (d : ℝ)))) *
       (∑ ν ∈ negOneSqRoots d,
          ∑ b ∈ S, eExp (-(((b ^ 2 : ℕ) : ℝ) * ((0 : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))))) =
      (((rho d : ℝ) / (d : ℝ)) * ((B - A + 1 : ℤ) : ℝ) * (S.card : ℝ) : ℂ) := by
    have hW0 : (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
        (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((0 : ℝ) / (d : ℝ)))) =
        ((B - A + 1 : ℤ) : ℂ) := by
      simp only [zero_div]
      rw [sum_boxConv3_mul_eExp hAB hL 0]
      simp only [mul_zero, eExp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc1 : ((Finset.Icc A B).card : ℂ) = ((B - A + 1 : ℤ) : ℂ) := by
        rw [Int.card_Icc]
        have h1 : ((B + 1 - A).toNat : ℤ) = B - A + 1 := by
          rw [Int.toNat_of_nonneg (by omega)]; omega
        exact_mod_cast h1
      have hcL : ((Finset.Icc (1 : ℤ) (L : ℤ)).card : ℂ) = (L : ℂ) := by
        rw [Int.card_Icc]
        have h1 : (((L : ℤ) + 1 - 1).toNat : ℤ) = (L : ℤ) := by
          rw [Int.toNat_of_nonneg (by omega)]; omega
        exact_mod_cast h1
      rw [hc1, hcL]
      have hLne : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
      field_simp
    have hS0 : (∑ ν ∈ negOneSqRoots d,
        ∑ b ∈ S, eExp (-(((b ^ 2 : ℕ) : ℝ) * ((0 : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) =
        ((rho d : ℂ) * (S.card : ℂ)) := by
      simp only [zero_mul, zero_div, mul_zero, neg_zero, eExp_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, card_negOneSqRoots_eq_rho]
    rw [hW0, hS0]; push_cast; ring
  have hdiff : ((smoothedCongSum d A B L S -
        ((rho d : ℝ) / (d : ℝ)) * ((B - A + 1 : ℤ) : ℝ) * (S.card : ℝ) : ℝ) : ℂ) =
      ((1 : ℂ) / (d : ℂ)) * ∑ h ∈ Finset.Icc 1 (d - 1),
        (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
          (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
        (∑ ν ∈ negOneSqRoots d,
          ∑ b ∈ S, eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) := by
    rw [Complex.ofReal_sub, hfour, hrange, Finset.sum_insert h0_not, mul_add]
    simp only [Nat.cast_zero]
    rw [hmain0]; push_cast; ring
  -- Bound norm of each h in Icc 1 (d - 1)
  have hper_h : ∀ h ∈ Finset.Icc 1 (d - 1),
      ‖((1 : ℂ) / (d : ℂ)) *
        ((∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
            (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
         (∑ ν ∈ negOneSqRoots d,
            ∑ b ∈ S, eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))))‖ ≤
      ((1 : ℝ) / (2 * ((min h (d - h) : ℕ) : ℝ) * (L : ℝ) ^ 2)) *
        (min (L : ℝ) ((d : ℝ) / (2 * ((min h (d - h) : ℕ) : ℝ)))) ^ 2 *
        ((∑ g ∈ d.divisors.filter (fun g => g ≤ G),
            ∑ ν ∈ negOneSqRoots d,
              ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
                boxRoughDivSqInd X z₀ g n *
                  eExp ((n : ℝ) * ((((min h (d - h) : ℕ) : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖) +
          (rho d : ℝ) *
            ∑ g ∈ d.divisors.filter (fun g => G < g),
              (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ)) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    set r := min h (d - h)
    have hr1 : 1 ≤ r := by dsimp only [r]; omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hdist_ge : (r : ℝ) / (d : ℝ) ≤ distInt ((h : ℝ) / (d : ℝ)) :=
      distInt_div_ge_min hh.1 (by omega)
    have hdist_pos : 0 < distInt ((h : ℝ) / (d : ℝ)) := lt_of_lt_of_le (by positivity) hdist_ge
    -- Bound the boxConv3 Fourier factor
    have hW_le : ‖∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
          (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))‖ ≤
        ((d : ℝ) / (2 * (r : ℝ) * (L : ℝ) ^ 2)) *
          (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2 := by
      rw [sum_boxConv3_mul_eExp hAB hL ((h : ℝ) / (d : ℝ))]
      rw [norm_mul, norm_mul, norm_div, norm_one, norm_pow, norm_pow]
      have hAB_b := norm_sum_eExp_Icc_int_le_inv_dist A B hdist_pos
      have hL_b := norm_sum_eExp_Icc_int_le_min 1 (L : ℤ) hdist_pos
      have hcardL : ((Finset.Icc (1 : ℤ) (L : ℤ)).card : ℝ) = (L : ℝ) := by
        rw [Int.card_Icc]
        have h1 : ((L : ℤ) + 1 - 1).toNat = L := by omega
        exact_mod_cast h1
      rw [hcardL] at hL_b
      have hinv_le : 1 / (2 * distInt ((h : ℝ) / (d : ℝ))) ≤ (d : ℝ) / (2 * (r : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hdist_ge (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
        have heq : 2 * (d : ℝ) * ((r : ℝ) / (d : ℝ)) = 2 * (r : ℝ) := by field_simp
        nlinarith
      have hmin_le : min (L : ℝ) (1 / (2 * distInt ((h : ℝ) / (d : ℝ)))) ≤
          min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ))) := min_le_min le_rfl hinv_le
      have hL_sq : ‖((L : ℂ))‖ ^ 2 = (L : ℝ) ^ 2 := by simp
      rw [hL_sq]
      have h1 : ‖∑ k ∈ Finset.Icc A B, eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))‖ ≤
          (d : ℝ) / (2 * (r : ℝ)) := hAB_b.trans hinv_le
      have h2 : ‖∑ k ∈ Finset.Icc (1 : ℤ) (L : ℤ), eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))‖ ^ 2 ≤
          (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hL_b.trans hmin_le) 2
      have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
      calc (1 / (L : ℝ) ^ 2) * _ * _
          = (1 / (L : ℝ) ^ 2) * (_ * _) := by ring
        _ ≤ (1 / (L : ℝ) ^ 2) * (((d : ℝ) / (2 * (r : ℝ))) * (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = ((d : ℝ) / (2 * (r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2 := by
            ring
    -- Bound the S-exponential sum using Mobius split at G
    have hS_le : ‖∑ ν ∈ negOneSqRoots d,
          ∑ b ∈ S, eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖ ≤
        (∑ g ∈ d.divisors.filter (fun g => g ≤ G),
            ∑ ν ∈ negOneSqRoots d,
              ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
                boxRoughDivSqInd X z₀ g n *
                  eExp ((n : ℝ) * (((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖) +
          (rho d : ℝ) *
            ∑ g ∈ d.divisors.filter (fun g => G < g),
              (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) := by
      have hstep : ‖∑ ν ∈ negOneSqRoots d,
            ∑ b ∈ S, eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖ ≤
          ∑ ν ∈ negOneSqRoots d,
            ‖∑ b ∈ S, eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖ :=
        norm_sum_le _ _
      have hper_nu : ∀ ν ∈ negOneSqRoots d,
          ‖∑ b ∈ S, eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖ ≤
          (∑ g ∈ d.divisors.filter (fun g => g ≤ G),
            ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
              boxRoughDivSqInd X z₀ g n *
                eExp ((n : ℝ) * (((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖) +
          ∑ g ∈ d.divisors.filter (fun g => G < g),
            (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) := by
        intro ν _
        have hmob := norm_sum_coprime_rough_le_mobius_split (X := X) (z₀ := z₀) (d := d) (G := G)
          hX hd (fun b => eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))))
          (fun b _ => by
            unfold eExp
            rw [show 2 * ↑Real.pi * Complex.I * ↑(-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))) =
              ↑(2 * Real.pi * (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) * Complex.I by
                push_cast; ring, Complex.norm_exp_ofReal_mul_I])
        refine hmob.trans (add_le_add ?_ le_rfl)
        apply Finset.sum_le_sum; intro g _
        rw [sum_boxRoughDivSqInd_eExp_eq hX]
        by_cases hle : h ≤ d - h
        · have hreq : r = h := min_eq_left hle
          rw [hreq]
          -- Conjugate equality: `‖∑ e(-θ)‖ = ‖∑ e(θ)‖`
          have hconj : (∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b),
              eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) =
              starRingEnd ℂ (∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b),
                eExp (((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))) := by
            rw [map_sum]
            apply Finset.sum_congr rfl; intro b _
            unfold eExp
            rw [← Complex.exp_conj]
            congr 1
            simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
            push_cast; ring
          rw [hconj, Complex.norm_conj]
        · have hreq : r = d - h := min_eq_right (by omega)
          rw [hreq]
          -- Periodicity: `-h * halfRoot / d ≡ (d - h) * halfRoot / d (mod 1)`
          have hper : ∀ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b),
              eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))) =
              eExp (((b ^ 2 : ℕ) : ℝ) * ((((d - h : ℕ) : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))) := by
            intro b _
            have hdsub : ((d - h : ℕ) : ℝ) = (d : ℝ) - (h : ℝ) := Nat.cast_sub (by omega)
            have hshift : (((b ^ 2 : ℕ) : ℝ) * ((((d - h : ℕ) : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))) =
                -(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))) +
                  (((b ^ 2 * halfRoot d ν : ℕ) : ℤ) : ℝ) := by
              rw [hdsub]; push_cast; field_simp; ring
            rw [hshift, eExp_add_int]
          rw [Finset.sum_congr rfl hper]
      calc ‖∑ ν ∈ negOneSqRoots d,
              ∑ b ∈ S, eExp (-(((b ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖
          ≤ ∑ ν ∈ negOneSqRoots d,
              ((∑ g ∈ d.divisors.filter (fun g => g ≤ G),
                ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
                  boxRoughDivSqInd X z₀ g n *
                    eExp ((n : ℝ) * (((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖) +
              ∑ g ∈ d.divisors.filter (fun g => G < g),
                (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ)) :=
            hstep.trans (Finset.sum_le_sum hper_nu)
        _ = (∑ ν ∈ negOneSqRoots d, ∑ g ∈ d.divisors.filter (fun g => g ≤ G),
              ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
                boxRoughDivSqInd X z₀ g n *
                  eExp ((n : ℝ) * (((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖) +
            (rho d : ℝ) * ∑ g ∈ d.divisors.filter (fun g => G < g),
              (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_negOneSqRoots_eq_rho]
        _ = _ := by rw [Finset.sum_comm]
    rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hprod := mul_le_mul hW_le hS_le (norm_nonneg _) (by positivity)
    have hcoeff : (1 / (d : ℝ)) * ((d : ℝ) / (2 * (r : ℝ) * (L : ℝ) ^ 2)) =
        1 / (2 * (r : ℝ) * (L : ℝ) ^ 2) := by
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      field_simp
    have hfin := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity)
    set M_min : ℝ := (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2
    set S_rhs : ℝ := (∑ g ∈ d.divisors.filter (fun g => g ≤ G),
        ∑ ν ∈ negOneSqRoots d,
          ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
            boxRoughDivSqInd X z₀ g n *
              eExp ((n : ℝ) * (((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖) +
      (rho d : ℝ) *
        ∑ g ∈ d.divisors.filter (fun g => G < g),
          (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ)
    calc (1 / (d : ℝ)) * _
        ≤ (1 / (d : ℝ)) * (((d : ℝ) / (2 * (r : ℝ) * (L : ℝ) ^ 2)) * M_min * S_rhs) := hfin
      _ = ((1 / (d : ℝ)) * ((d : ℝ) / (2 * (r : ℝ) * (L : ℝ) ^ 2))) * M_min * S_rhs := by ring
      _ = (1 / (2 * (r : ℝ) * (L : ℝ) ^ 2)) * M_min * S_rhs := by rw [hcoeff]
  -- Sum over h ∈ Icc 1 (d - 1) and pair h with d - h (for odd d, d - 1 = 2 * (d / 2))
  have hnorm_eq : |smoothedCongSum d A B L S -
      ((rho d : ℝ) / (d : ℝ)) * ((B - A + 1 : ℤ) : ℝ) * (S.card : ℝ)| =
      ‖((smoothedCongSum d A B L S -
        ((rho d : ℝ) / (d : ℝ)) * ((B - A + 1 : ℤ) : ℝ) * (S.card : ℝ) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hdiff, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hper_h).trans ?_
  -- Pair `h ∈ Icc 1 (d/2)` with `d - h ∈ Icc (d/2 + 1) (d - 1)`
  rcases hodd with ⟨m, rfl⟩
  have hhalf : (2 * m + 1) / 2 = m := by omega
  rw [hhalf]
  have hsplit : Finset.Icc 1 (2 * m + 1 - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj]
  let F : ℕ → ℝ := fun r =>
    ((1 : ℝ) / (2 * (r : ℝ) * (L : ℝ) ^ 2)) *
      (min (L : ℝ) (((2 * m + 1 : ℕ) : ℝ) / (2 * (r : ℝ)))) ^ 2 *
      ((∑ g ∈ (2 * m + 1).divisors.filter (fun g => g ≤ G),
          ∑ ν ∈ negOneSqRoots (2 * m + 1),
            ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
              boxRoughDivSqInd X z₀ g n *
                eExp ((n : ℝ) * (((r : ℝ) * (halfRoot (2 * m + 1) ν : ℝ) / ((2 * m + 1 : ℕ) : ℝ))))‖) +
        (rho (2 * m + 1) : ℝ) *
          ∑ g ∈ (2 * m + 1).divisors.filter (fun g => G < g),
            (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ))
  have hbij : (∑ h ∈ Finset.Icc (m + 1) (2 * m), F (min h (2 * m + 1 - h))) =
      ∑ r ∈ Finset.Icc 1 m, F r := by
    refine Finset.sum_bij (fun h _ => 2 * m + 1 - h) ?_ ?_ ?_ ?_
    · intro h hh; simp only [Finset.mem_Icc] at hh ⊢; omega
    · intro a ha b hb heq; simp only [Finset.mem_Icc] at ha hb; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr
      exact ⟨2 * m + 1 - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro h hh; simp only [Finset.mem_Icc] at hh
      rw [min_eq_right (by omega)]
  have hlo : (∑ h ∈ Finset.Icc 1 m, F (min h (2 * m + 1 - h))) =
      ∑ r ∈ Finset.Icc 1 m, F r := by
    apply Finset.sum_congr rfl; intro h hh
    simp only [Finset.mem_Icc] at hh
    rw [min_eq_left (by omega)]
  change (∑ h ∈ Finset.Icc 1 m, F (min h (2 * m + 1 - h))) +
      (∑ h ∈ Finset.Icc (m + 1) (2 * m), F (min h (2 * m + 1 - h))) ≤ _
  rw [hlo, hbij, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro r _
  dsimp only [F]
  have h2 : ∀ a b c d_val : ℝ,
      (1 / (2 * a * b)) * c * d_val + (1 / (2 * a * b)) * c * d_val =
        (1 / (a * b)) * c * d_val := fun a b c d_val => by ring
  exact le_of_eq (h2 (r : ℝ) ((L : ℝ) ^ 2) _ _)

end RoughExtendedFourier

section GeneralFourierL2

/-- Per-frequency `r` Cauchy-Schwarz + `halfRoot_expSum_l2_bound` for an arbitrary coefficient
    sequence `c : ℕ → ℂ` with `∑ n ∈ Icc 1 N, ‖c n‖^2 ≤ M2`. -/
private lemma dyadic_fourier_per_r_general {N D₀ : ℕ}
    (hN : 1 ≤ N) (hD₀ : 1 ≤ D₀) {r : ℕ} (hr : r ∈ Finset.Icc 1 D₀)
    (c : ℕ → ℂ) {M2 : ℝ} (hM2_nn : 0 ≤ M2)
    (hc : (∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2) ≤ M2) :
    let Dset := (oddSqfModuli (2 * D₀)).filter (fun d => D₀ ≤ d)
    let log2D := Real.log ((2 * D₀ : ℕ) : ℝ) + 1
    (∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
      ‖∑ n ∈ Finset.Icc 1 N,
        c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
    32 * Real.sqrt ((D₀ : ℝ) * M2) * Real.sqrt log2D *
      (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
      (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
      Real.sqrt ((Nat.divisors r).card : ℝ) := by
  intro Dset log2D
  have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have h2D0_ge1 : 1 ≤ 2 * D₀ := by omega
  have hlog2D_ge1 : 1 ≤ log2D := by
    dsimp only [log2D]
    have h1 : (1 : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ) := by exact_mod_cast h2D0_ge1
    linarith [Real.log_nonneg h1]
  rw [Finset.mem_Icc] at hr
  set Pset := Dset.sigma (fun d => negOneSqRoots d)
  have hsig : (∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
      ‖∑ n ∈ Finset.Icc 1 N,
        c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) =
      ∑ p ∈ Pset, ‖∑ n ∈ Finset.Icc 1 N,
        c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖ := by
    rw [Finset.sum_sigma]
  rw [hsig]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Pset (fun _ => (1 : ℝ))
    (fun p => ‖∑ n ∈ Finset.Icc 1 N,
      c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hPcard : (Pset.card : ℝ) ≤ 2 * (D₀ : ℝ) * log2D := by
    have hcP : (Pset.card : ℝ) = ∑ d ∈ Dset, (rho d : ℝ) := by
      dsimp only [Pset]; rw [Finset.card_sigma, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro d _; rw [card_negOneSqRoots_eq_rho]
    rw [hcP]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun d => D₀ ≤ d) (oddSqfModuli (2 * D₀)))
      (f := fun d => (rho d : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
    have hbd := sum_rho_oddSqf_le h2D0_ge1
    have h2 : ((2 * D₀ : ℕ) : ℝ) = 2 * (D₀ : ℝ) := by push_cast; ring
    dsimp only [Dset, log2D]
    calc (∑ d ∈ (oddSqfModuli (2 * D₀)).filter (fun d => D₀ ≤ d), (rho d : ℝ))
        ≤ ((2 * D₀ : ℕ) : ℝ) * (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) := hsub.trans hbd
      _ = 2 * (D₀ : ℝ) * (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) := by rw [h2]
  have hl2 : (∑ p ∈ Pset, ‖∑ n ∈ Finset.Icc 1 N,
        c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2) ≤
      500 * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 *
        (((4 * (N : ℝ) + 4) * (r : ℝ) + 32 * (D₀ : ℝ)) * ((Nat.divisors r).card : ℝ)) * M2 := by
    have hraw := halfRoot_expSum_l2_bound hD₀ hN hr.1 c
    rw [show (∑ p ∈ Pset, ‖∑ n ∈ Finset.Icc 1 N,
        c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2) =
        ∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d, ‖∑ n ∈ Finset.Icc 1 N,
          c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖ ^ 2 from
      Finset.sum_sigma _ _ _]
    exact hraw.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  have hfac_sq : ((4 * (N : ℝ) + 4) * (r : ℝ) + 32 * (D₀ : ℝ)) ≤
      (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) ^ 2 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h4N : 4 * (N : ℝ) + 4 ≤ 9 * (N : ℝ) := by linarith
    have hsq1 : (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ)) ^ 2 = 9 * (N : ℝ) * (r : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (Nat.cast_nonneg r)]; ring
    have hsq2 : (6 * Real.sqrt (D₀ : ℝ)) ^ 2 = 36 * (D₀ : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D₀)]; ring
    have hcross : 0 ≤ 2 * (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ)) * (6 * Real.sqrt (D₀ : ℝ)) := by
      positivity
    nlinarith [show (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) ^ 2 =
      (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ)) ^ 2 +
      2 * (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ)) * (6 * Real.sqrt (D₀ : ℝ)) +
      (6 * Real.sqrt (D₀ : ℝ)) ^ 2 by ring]
  have hsum_sq_le : (∑ p ∈ Pset, ‖∑ n ∈ Finset.Icc 1 N,
      c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖) ^ 2 ≤
      (32 * Real.sqrt ((D₀ : ℝ) * M2) * Real.sqrt log2D *
        (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
        (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
        Real.sqrt ((Nat.divisors r).card : ℝ)) ^ 2 := by
    have hprod := mul_le_mul hPcard hl2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    have hstep := hcs.trans hprod
    have hrhs_eq : (32 * Real.sqrt ((D₀ : ℝ) * M2) * Real.sqrt log2D *
          (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
          (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
          Real.sqrt ((Nat.divisors r).card : ℝ)) ^ 2 =
        1024 * ((D₀ : ℝ) * M2) * log2D *
          (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 *
          (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) ^ 2 *
          ((Nat.divisors r).card : ℝ) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith), Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    rw [hrhs_eq]
    have h1000 : (2 * (D₀ : ℝ) * log2D) *
        (500 * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 *
          (((4 * (N : ℝ) + 4) * (r : ℝ) + 32 * (D₀ : ℝ)) * ((Nat.divisors r).card : ℝ)) * M2) ≤
        1024 * ((D₀ : ℝ) * M2) * log2D *
          (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 *
          (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) ^ 2 *
          ((Nat.divisors r).card : ℝ) := by
      have hre : (2 * (D₀ : ℝ) * log2D) *
          (500 * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 *
            (((4 * (N : ℝ) + 4) * (r : ℝ) + 32 * (D₀ : ℝ)) * ((Nat.divisors r).card : ℝ)) * M2) =
          1000 * ((D₀ : ℝ) * M2) * log2D * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 *
            ((4 * (N : ℝ) + 4) * (r : ℝ) + 32 * (D₀ : ℝ)) * ((Nat.divisors r).card : ℝ) := by ring
      rw [hre]
      have hfac1 : 1000 * ((D₀ : ℝ) * M2) * log2D * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 ≤
          1024 * ((D₀ : ℝ) * M2) * log2D * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 := by
        have : 0 ≤ ((D₀ : ℝ) * M2) * log2D * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hfac1 hfac_sq (by positivity) (by positivity)) (Nat.cast_nonneg _)
    exact hstep.trans h1000
  apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity)
  exact hsum_sq_le

set_option maxHeartbeats 400000 in
/-- Summed Fourier L2 bound over `1 <= r <= D₀` for an arbitrary sequence `c : ℕ → ℂ`. -/
lemma dyadic_fourier_l2_sum_bound_general {N D₀ L : ℕ}
    (hN : 1 ≤ N) (hD₀ : 1 ≤ D₀) (hL : 1 ≤ L)
    (c : ℕ → ℂ) {M2 : ℝ} (hM2_nn : 0 ≤ M2)
    (hc : (∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2) ≤ M2) :
    let Dset := (oddSqfModuli (2 * D₀)).filter (fun d => D₀ ≤ d)
    let H₀ := max 1 (D₀ / L)
    let log2D := Real.log ((2 * D₀ : ℕ) : ℝ) + 1
    let w : ℕ → ℝ := fun r =>
      ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) ^ 2
    (∑ r ∈ Finset.Icc 1 D₀, w r * ∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
      ‖∑ n ∈ Finset.Icc 1 N,
        c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
    4000 * Real.sqrt ((D₀ : ℝ) * M2) *
      (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
      (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3 := by
  intro Dset H₀ log2D w
  have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h2D0_ge1 : 1 ≤ 2 * D₀ := by omega
  have hlog2D_ge1 : 1 ≤ log2D := by
    dsimp only [log2D]
    have : (1 : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ) := by exact_mod_cast h2D0_ge1
    linarith [Real.log_nonneg this]
  have hH0_ge1 : 1 ≤ H₀ := le_max_left 1 _
  have hH0_le_D0 : H₀ ≤ D₀ := max_le hD₀ (Nat.div_le_self D₀ L)
  have hH0_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast hH0_ge1
  have hD0_div_L : (D₀ : ℝ) / (L : ℝ) ≤ 2 * (H₀ : ℝ) := by
    have h1 : D₀ ≤ (D₀ / L + 1) * L := by
      have := Nat.div_add_mod D₀ L
      have hlt := Nat.mod_lt D₀ (by omega : 0 < L)
      nlinarith
    have h2 : (D₀ : ℝ) ≤ ((D₀ / L : ℕ) + 1 : ℝ) * (L : ℝ) := by exact_mod_cast h1
    have h3 : ((D₀ / L : ℕ) : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast le_max_right 1 (D₀ / L)
    have h4 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH0_ge1
    rw [div_le_iff₀ hL_pos]; nlinarith
  have hlogH0_le : Real.log (H₀ : ℝ) + 1 ≤ log2D := by
    dsimp only [log2D]
    have hle : (H₀ : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : H₀ ≤ 2 * D₀)
    linarith [Real.log_le_log hH0_pos hle]
  have hlogD0_le : Real.log (D₀ : ℝ) + 1 ≤ log2D := by
    dsimp only [log2D]
    have hle : (D₀ : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : D₀ ≤ 2 * D₀)
    linarith [Real.log_le_log hD0_pos hle]
  have hsplit : Finset.Icc 1 D₀ = Finset.Icc 1 H₀ ∪ Finset.Icc (H₀ + 1) D₀ := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 H₀) (Finset.Icc (H₀ + 1) D₀) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  set A : ℝ := Real.sqrt ((D₀ : ℝ) * M2) * Real.sqrt log2D
  have hA_nn : 0 ≤ A := by positivity
  -- Low frequencies: `1 <= r <= H₀`, `w r <= 1 / r`, `r <= H₀`
  have hlo : (∑ r ∈ Finset.Icc 1 H₀, w r * ∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
      ‖∑ n ∈ Finset.Icc 1 N,
        c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
      32 * A * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
        (3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ)) * (2 * log2D ^ 2) := by
    have hterm : ∀ r ∈ Finset.Icc 1 H₀,
        w r * (∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
          ‖∑ n ∈ Finset.Icc 1 N,
            c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
        (32 * A * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
          (3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ))) *
          (Real.sqrt ((Nat.divisors r).card : ℝ) / (r : ℝ)) := by
      intro r hr
      have hrI := Finset.mem_Icc.mp hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrI.1
      have hr_le : (r : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hrI.2
      have hw_le : w r ≤ 1 / (r : ℝ) := by
        dsimp only [w]
        have hmin : min (L : ℝ) ((D₀ : ℝ) / (r : ℝ)) ≤ (L : ℝ) := min_le_left _ _
        have hmin_nn : 0 ≤ min (L : ℝ) ((D₀ : ℝ) / (r : ℝ)) := le_min (by positivity) (by positivity)
        calc ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) ^ 2
            ≤ ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin_nn hmin 2) (by positivity)
          _ = 1 / (r : ℝ) := by field_simp
      have hper := dyadic_fourier_per_r_general hN hD₀ (Finset.mem_Icc.mpr ⟨hrI.1, hrI.2.trans hH0_le_D0⟩)
        c hM2_nn hc
      have h1 : 1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ) ≤ 1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ) := by
        have : (r : ℝ) * (N : ℝ) ≤ (N : ℝ) * (H₀ : ℝ) := by
          rw [mul_comm (N : ℝ)]; exact mul_le_mul_of_nonneg_right hr_le (Nat.cast_nonneg N)
        linarith [div_le_div_of_nonneg_right this hD0_pos.le]
      have h2 : 3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ) ≤
          3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ) := by
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) ≤ Real.sqrt ((N : ℝ) * (H₀ : ℝ)) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
          exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr_le (Nat.cast_nonneg N))
        linarith
      have hper2 : (∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
          ‖∑ n ∈ Finset.Icc 1 N,
            c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
          32 * A * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
            (3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ)) *
            Real.sqrt ((Nat.divisors r).card : ℝ) := by
        have hm1 := mul_le_mul h1 h2 (by positivity) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 32 * A by positivity)
        have hm3 := mul_le_mul_of_nonneg_right hm2 (Real.sqrt_nonneg ((Nat.divisors r).card : ℝ))
        refine hper.trans ?_
        calc _ = (32 * A) * ((1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
              (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ))) *
              Real.sqrt ((Nat.divisors r).card : ℝ) := by dsimp only [A]; ring
          _ ≤ (32 * A) * ((1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
              (3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ))) *
              Real.sqrt ((Nat.divisors r).card : ℝ) := hm3
          _ = _ := by ring
      calc w r * _ ≤ (1 / (r : ℝ)) * _ :=
            mul_le_mul hw_le hper2 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
              (by positivity)
        _ = _ := by ring
    calc _ ≤ ∑ r ∈ Finset.Icc 1 H₀,
          (32 * A * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
            (3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ))) *
            (Real.sqrt ((Nat.divisors r).card : ℝ) / (r : ℝ)) := Finset.sum_le_sum hterm
      _ = (32 * A * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
            (3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ))) *
          ∑ r ∈ Finset.Icc 1 H₀, Real.sqrt ((Nat.divisors r).card : ℝ) / (r : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
          have hsum := sum_sqrt_tau_div_h_le hH0_ge1
          have hsq : (Real.log (H₀ : ℝ) + 1) ^ 2 ≤ log2D ^ 2 :=
            pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (H₀ : ℝ) by exact_mod_cast hH0_ge1)])
              hlogH0_le 2
          have hle2 : ∑ r ∈ Finset.Icc 1 H₀, Real.sqrt ((Nat.divisors r).card : ℝ) / (r : ℝ) ≤ 2 * log2D ^ 2 := by
            have h1 : (Real.log (H₀ : ℝ) + 1) ^ 2 ≤ 2 * log2D ^ 2 := by nlinarith
            linarith
          exact mul_le_mul_of_nonneg_left hle2 (by positivity)
  -- High frequencies: `H₀ + 1 <= r <= D₀`, `w r <= 4 * H₀^2 / r^3`
  have hhi : (∑ r ∈ Finset.Icc (H₀ + 1) D₀, w r * ∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
      ‖∑ n ∈ Finset.Icc 1 N,
        c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
      128 * A * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
        (3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ)) * (4 * log2D) := by
    have hterm : ∀ r ∈ Finset.Icc (H₀ + 1) D₀,
        w r * (∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
          ‖∑ n ∈ Finset.Icc 1 N,
            c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
        128 * A * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
          (3 * Real.sqrt (N : ℝ) * (H₀ : ℝ) ^ 2 *
              (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) / (H₀ : ℝ) +
            6 * Real.sqrt (D₀ : ℝ) * (H₀ : ℝ) ^ 2 *
              (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) ^ 2)) / (H₀ : ℝ)) := by
      intro r hr
      have hrI := Finset.mem_Icc.mp hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hr_gt : (H₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : H₀ ≤ r)
      have hw_le : w r ≤ 4 * (H₀ : ℝ) ^ 2 / ((r : ℝ) ^ 3) := by
        dsimp only [w]
        have hmin : min (L : ℝ) ((D₀ : ℝ) / (r : ℝ)) ≤ (D₀ : ℝ) / (r : ℝ) := min_le_right _ _
        have hmin_nn : 0 ≤ min (L : ℝ) ((D₀ : ℝ) / (r : ℝ)) := le_min (by positivity) (by positivity)
        have hsq := pow_le_pow_left₀ hmin_nn hmin 2
        have hdl : ((D₀ : ℝ) / (L : ℝ)) ^ 2 ≤ 4 * (H₀ : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hD0_div_L 2; linarith
        calc ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) ^ 2
            ≤ ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * ((D₀ : ℝ) / (r : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = ((D₀ : ℝ) / (L : ℝ)) ^ 2 / ((r : ℝ) ^ 3) := by ring
          _ ≤ 4 * (H₀ : ℝ) ^ 2 / ((r : ℝ) ^ 3) := div_le_div_of_nonneg_right hdl (by positivity)
      have hper := dyadic_fourier_per_r_general hN hD₀ (Finset.mem_Icc.mpr ⟨by omega, hrI.2⟩)
        c hM2_nn hc
      have hfac1 : 1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ) ≤
          ((r : ℝ) / (H₀ : ℝ)) * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) := by
        have hrH : 1 ≤ (r : ℝ) / (H₀ : ℝ) := (one_le_div hH0_pos).mpr hr_gt
        have heq : ((r : ℝ) / (H₀ : ℝ)) * ((N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) =
            (r : ℝ) * (N : ℝ) / (D₀ : ℝ) := by field_simp
        rw [mul_add, mul_one, heq]; linarith
      have hper2 : (∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
          ‖∑ n ∈ Finset.Icc 1 N,
            c n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
          32 * A * (((r : ℝ) / (H₀ : ℝ)) * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ))) *
            (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
            Real.sqrt ((Nat.divisors r).card : ℝ) := by
        refine hper.trans ?_
        have h1 := mul_le_mul_of_nonneg_left hfac1 (show 0 ≤ 32 * A by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1
          (show 0 ≤ (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
            Real.sqrt ((Nat.divisors r).card : ℝ) by positivity)
        calc _ = 32 * A * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
              ((3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
                Real.sqrt ((Nat.divisors r).card : ℝ)) := by dsimp only [A]; ring
          _ ≤ _ := h2
          _ = _ := by ring
      have hmul := mul_le_mul hw_le hper2
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      refine hmul.trans (le_of_eq ?_)
      have hsq_r : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
      have hne_r : (r : ℝ) ≠ 0 := hr_pos.ne'
      have hne_sr : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
      have hne_H : (H₀ : ℝ) ≠ 0 := hH0_pos.ne'
      field_simp
      rw [show 4 * 32 * A * Real.sqrt (r : ℝ) * (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
          Real.sqrt ((Nat.divisors r).card : ℝ) =
        A * Real.sqrt ((Nat.divisors r).card : ℝ) * 128 *
          ((Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) * 3 * Real.sqrt (N : ℝ) +
            Real.sqrt (r : ℝ) * 6 * Real.sqrt (D₀ : ℝ)) by ring, hsq_r]
    have hsum1 := Finset.sum_le_sum hterm
    have hrew : (∑ r ∈ Finset.Icc (H₀ + 1) D₀,
        128 * A * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
          (3 * Real.sqrt (N : ℝ) * (H₀ : ℝ) ^ 2 *
              (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) / (H₀ : ℝ) +
            6 * Real.sqrt (D₀ : ℝ) * (H₀ : ℝ) ^ 2 *
              (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) ^ 2)) / (H₀ : ℝ))) =
        128 * A * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
          (3 * Real.sqrt (N : ℝ) * (H₀ : ℝ) *
              (∑ r ∈ Finset.Icc (H₀ + 1) D₀,
                Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) +
            6 * Real.sqrt (D₀ : ℝ) * (H₀ : ℝ) *
              (∑ r ∈ Finset.Icc (H₀ + 1) D₀,
                Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) ^ 2))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1; congr 1
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
        have hne_H : (H₀ : ℝ) ≠ 0 := hH0_pos.ne'; field_simp
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
        have hne_H : (H₀ : ℝ) ≠ 0 := hH0_pos.ne'; field_simp
    rw [hrew] at hsum1
    have ht1 : (∑ r ∈ Finset.Icc (H₀ + 1) D₀,
        Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) ≤
        4 * log2D / Real.sqrt (H₀ : ℝ) := by
      have hraw := sum_sqrt_tau_div_h32_tail_le (M := D₀) hH0_ge1 hD₀
      have hdiv : (Real.log (D₀ : ℝ) + 1) / Real.sqrt (H₀ : ℝ) ≤ log2D / Real.sqrt (H₀ : ℝ) :=
        div_le_div_of_nonneg_right hlogD0_le (Real.sqrt_nonneg _)
      have heq : (∑ r ∈ Finset.Icc (H₀ + 1) D₀,
          Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) =
          ∑ r ∈ Finset.Icc (H₀ + 1) D₀,
            Real.sqrt ((Nat.divisors r).card : ℝ) / (r : ℝ) ^ ((3 : ℝ) / 2) := by
        apply Finset.sum_congr rfl; intro r hr
        have hr_pos : (0 : ℝ) < (r : ℝ) := by
          have := (Finset.mem_Icc.mp hr).1; exact_mod_cast (by omega : 0 < r)
        congr 1
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hr_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      rw [heq, mul_div_assoc]
      have hpos_rhs : 0 ≤ log2D / Real.sqrt (H₀ : ℝ) := by positivity
      linarith
    have ht2 : (∑ r ∈ Finset.Icc (H₀ + 1) D₀,
        Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) ^ 2)) ≤
        4 * log2D / (H₀ : ℝ) := by
      have hraw := sum_sqrt_tau_div_h2_tail_le (M := D₀) hH0_ge1 hD₀
      have hdiv : (Real.log (D₀ : ℝ) + 1) / (H₀ : ℝ) ≤ log2D / (H₀ : ℝ) :=
        div_le_div_of_nonneg_right hlogD0_le hH0_pos.le
      rw [mul_div_assoc]
      have hpos_rhs : 0 ≤ log2D / (H₀ : ℝ) := by positivity
      linarith
    have hcomb1 : 3 * Real.sqrt (N : ℝ) * (H₀ : ℝ) *
        (∑ r ∈ Finset.Icc (H₀ + 1) D₀,
          Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) ≤
        3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) * (4 * log2D) := by
      calc _ ≤ 3 * Real.sqrt (N : ℝ) * (H₀ : ℝ) * (4 * log2D / Real.sqrt (H₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left ht1 (by positivity)
        _ = 3 * (Real.sqrt (N : ℝ) * Real.sqrt (H₀ : ℝ)) * (4 * log2D) := by
            have hne : Real.sqrt (H₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hH0_pos).ne'
            have hsq : Real.sqrt (H₀ : ℝ) * Real.sqrt (H₀ : ℝ) = (H₀ : ℝ) :=
              Real.mul_self_sqrt hH0_pos.le
            field_simp; nlinarith
        _ = 3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) * (4 * log2D) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg N)]
    have hcomb2 : 6 * Real.sqrt (D₀ : ℝ) * (H₀ : ℝ) *
        (∑ r ∈ Finset.Icc (H₀ + 1) D₀,
          Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) ^ 2)) ≤
        6 * Real.sqrt (D₀ : ℝ) * (4 * log2D) := by
      calc _ ≤ 6 * Real.sqrt (D₀ : ℝ) * (H₀ : ℝ) * (4 * log2D / (H₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left ht2 (by positivity)
        _ = 6 * Real.sqrt (D₀ : ℝ) * (4 * log2D) := by
            have hne : (H₀ : ℝ) ≠ 0 := hH0_pos.ne'; field_simp
    refine hsum1.trans ?_
    calc _ ≤ 128 * A * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
          (3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) * (4 * log2D) +
            6 * Real.sqrt (D₀ : ℝ) * (4 * log2D)) :=
          mul_le_mul_of_nonneg_left (add_le_add hcomb1 hcomb2) (by positivity)
      _ = _ := by ring
  -- Combine low and high frequency bounds
  have hsqrt_le : Real.sqrt log2D ≤ log2D := by
    have h1 : Real.sqrt log2D ≤ log2D := by
      apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by linarith)
      rw [Real.sq_sqrt (by linarith)]; nlinarith
    exact h1
  have hlog2_le : log2D ≤ log2D ^ 2 := by nlinarith
  have h36 : 3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ) ≤
      6 * (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) := by
    linarith [Real.sqrt_nonneg ((N : ℝ) * (H₀ : ℝ))]
  have hA_le : A ≤ Real.sqrt ((D₀ : ℝ) * M2) * log2D :=
    mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
  set B_fac : ℝ := Real.sqrt ((D₀ : ℝ) * M2) * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
    (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ))
  have hB_nn : 0 ≤ B_fac := by positivity
  have hlo2 : 32 * A * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
      (3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ)) * (2 * log2D ^ 2) ≤
      384 * B_fac * log2D ^ 3 := by
    have hm1 := mul_le_mul hA_le h36 (by positivity) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hm1 (show 0 ≤ (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) * (64 * log2D ^ 2) by positivity)
    calc _ = (A * (3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ))) *
          ((1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) * (64 * log2D ^ 2)) := by ring
      _ ≤ (Real.sqrt ((D₀ : ℝ) * M2) * log2D *
            (6 * (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)))) *
          ((1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) * (64 * log2D ^ 2)) := hm2
      _ = 384 * B_fac * log2D ^ 3 := by dsimp only [B_fac]; ring
  have hhi2 : 128 * A * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
      (3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ)) * (4 * log2D) ≤
      3072 * B_fac * log2D ^ 3 := by
    have hm1 := mul_le_mul hA_le h36 (by positivity) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hm1
      (show 0 ≤ (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) * (512 * log2D) by positivity)
    have hlog3 : log2D ^ 2 ≤ log2D ^ 3 := pow_le_pow_right₀ hlog2D_ge1 (by norm_num)
    calc _ = (A * (3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ))) *
          ((1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) * (512 * log2D)) := by ring
      _ ≤ (Real.sqrt ((D₀ : ℝ) * M2) * log2D *
            (6 * (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)))) *
          ((1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) * (512 * log2D)) := hm2
      _ = 3072 * B_fac * log2D ^ 2 := by dsimp only [B_fac]; ring
      _ ≤ 3072 * B_fac * log2D ^ 3 := mul_le_mul_of_nonneg_left hlog3 (by positivity)
  have hB3_nn : 0 ≤ B_fac * log2D ^ 3 := by positivity
  linarith [hlo, hhi, hlo2, hhi2]

end GeneralFourierL2

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
