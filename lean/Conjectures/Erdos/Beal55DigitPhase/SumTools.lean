import Mathlib
import Conjectures.Erdos.Beal55DigitPhase.FourierDigits

open scoped BigOperators
open Finset

/- Adapted from Conjectures.Goldbach.MauduitRivat2010SumOfDigitsPrimesGelfond
   in goldbach-proofs at 9fa89c4cdf73341c84acc2a7f45eef5346152ebf (Apache-2.0).
   Renamed the namespace and adjusted module references for this proof. -/
namespace BealDigitMR

noncomputable section

lemma sum_inv_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := by omega
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hkpos : (0 : ℝ) < k := by positivity
        have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hdiv : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) =
            -Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div (ne_of_gt hkpos) (ne_of_gt hk1pos)]
          ring
        rw [hdiv]
        have hle := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
        have hsub : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [ne_of_gt hk1pos]; ring
        linarith
      linarith [ih hk1]


lemma fejer_kernel_lower {H : ℕ} (hH : 1 ≤ H) (x : ℝ) (hx : distInt x ≤ 1 / (6 * (H : ℝ))) :
    (H : ℝ) / 4 ≤ (1 / (H : ℝ)) * ‖∑ j ∈ range H, eAdd ((j : ℝ) * x)‖ ^ 2 := by
  have hHpos : (0 : ℝ) < H := by positivity
  set y : ℝ := x - (round x : ℝ)
  have hy_abs : |y| ≤ 1 / (6 * (H : ℝ)) := hx
  have hsum_eq : ∑ j ∈ range H, eAdd ((j : ℝ) * x) = ∑ j ∈ range H, eAdd ((j : ℝ) * y) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have harg : (j : ℝ) * x = (j : ℝ) * y + ((j * round x : ℤ) : ℝ) := by
      simp only [y]; push_cast; ring
    rw [harg, eAdd_add_int]
  rw [hsum_eq]
  have hre_ge : (H : ℝ) / 2 ≤ (∑ j ∈ range H, eAdd ((j : ℝ) * y)).re := by
    rw [Complex.re_sum]
    have hterm : ∀ j ∈ range H, (1 : ℝ) / 2 ≤ (eAdd ((j : ℝ) * y)).re := by
      intro j hj
      have hjlt : j < H := Finset.mem_range.mp hj
      have hre_cos : (eAdd ((j : ℝ) * y)).re = Real.cos (2 * Real.pi * ((j : ℝ) * y)) := by
        simp only [eAdd]
        have harg : (2 : ℂ) * Real.pi * Complex.I * (((j : ℝ) * y : ℝ) : ℂ) =
            ((2 * Real.pi * ((j : ℝ) * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_ofReal_mul_I_re]
      rw [hre_cos]
      have hang_abs : |2 * Real.pi * ((j : ℝ) * y)| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        have hjle : (j : ℝ) ≤ (H : ℝ) := by exact_mod_cast (le_of_lt hjlt)
        have h1 : (j : ℝ) * |y| ≤ (H : ℝ) * (1 / (6 * (H : ℝ))) :=
          mul_le_mul hjle hy_abs (abs_nonneg y) (le_of_lt hHpos)
        have h2 : (H : ℝ) * (1 / (6 * (H : ℝ))) = 1 / 6 := by field_simp [ne_of_gt hHpos]
        nlinarith [Real.pi_pos]
      have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos (2 * Real.pi * ((j : ℝ) * y)) := by
        rw [← Real.cos_abs (2 * Real.pi * ((j : ℝ) * y))]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, le_trans hang_abs (by nlinarith [Real.pi_pos])⟩
          ⟨by positivity, by nlinarith [Real.pi_pos]⟩
          hang_abs
      rw [Real.cos_pi_div_three] at hcos_ge
      exact hcos_ge
    calc (H : ℝ) / 2 = ∑ _j ∈ range H, ((1 : ℝ) / 2) := by simp; ring
      _ ≤ ∑ j ∈ range H, (eAdd ((j : ℝ) * y)).re := Finset.sum_le_sum hterm
  have hnorm_ge : (H : ℝ) / 2 ≤ ‖∑ j ∈ range H, eAdd ((j : ℝ) * y)‖ :=
    le_trans hre_ge (Complex.re_le_norm _)
  have hsq : ((H : ℝ) / 2) ^ 2 ≤ ‖∑ j ∈ range H, eAdd ((j : ℝ) * y)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hnorm_ge 2
  calc (H : ℝ) / 4 = (1 / (H : ℝ)) * ((H : ℝ) / 2) ^ 2 := by field_simp [ne_of_gt hHpos]; ring
    _ ≤ (1 / (H : ℝ)) * ‖∑ j ∈ range H, eAdd ((j : ℝ) * y)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)


def distMod (d : ℕ) (a : ℤ) : ℕ :=
  min (a % (d : ℤ)).toNat (d - (a % (d : ℤ)).toNat)

lemma distMod_le_half {d : ℕ} (hd : 0 < d) (a : ℤ) : 2 * distMod d a ≤ d := by
  unfold distMod
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hlt : (a % (d : ℤ)).toNat < d := by
    have h1 := Int.emod_lt_of_pos a hdZ
    have h0 := Int.emod_nonneg a (ne_of_gt hdZ)
    omega
  omega

lemma distMod_le_iff_exists_dvd {d S : ℕ} (hd : 0 < d) (a : ℤ)
    (h : distMod d a ≤ S) :
    ∃ s ∈ Finset.Icc (-(S : ℤ)) (S : ℤ), (d : ℤ) ∣ (a - s) := by
  unfold distMod at h
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  set c : ℕ := (a % (d : ℤ)).toNat
  have hcZ : (c : ℤ) = a % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a (ne_of_gt hdZ))
  have hclt : c < d := by
    have h1 := Int.emod_lt_of_pos a hdZ
    omega
  have hdvd_c : (d : ℤ) ∣ (a - (c : ℤ)) := by
    rw [hcZ]
    refine ⟨a / (d : ℤ), ?_⟩
    have := Int.mul_ediv_add_emod a (d : ℤ)
    linarith
  rcases le_or_gt c (d - c) with hle | hgt
  · have hcS : c ≤ S := by rwa [min_eq_left hle] at h
    refine ⟨(c : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdvd_c⟩
  · have hdcS : d - c ≤ S := by rwa [min_eq_right (le_of_lt hgt)] at h
    refine ⟨(c : ℤ) - (d : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rcases hdvd_c with ⟨k, hk⟩
    exact ⟨k + 1, by linarith⟩

def mainCosetTerm (Q M d : ℕ) (b : ℤ) : ℝ :=
  if distMod d b = 0 then (M : ℝ)
  else min (M : ℝ) ((Q : ℝ) / (2 * (distMod d b : ℝ)))

lemma mainCosetTerm_nonneg (Q M d : ℕ) (b : ℤ) : 0 ≤ mainCosetTerm Q M d b := by
  unfold mainCosetTerm
  split_ifs <;> positivity

lemma mainCosetTerm_le_M (Q M d : ℕ) (b : ℤ) : mainCosetTerm Q M d b ≤ (M : ℝ) := by
  unfold mainCosetTerm
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma linear_coset_reindex {Q M d B c : ℕ} (hQpos : 0 < Q) (hBpos : 0 < B)
    (hQ_eq : Q = d * B) {a a' b : ℤ} (ha_eq : a = (d : ℤ) * a')
    (hb_split : b = (d : ℤ) * (b / (d : ℤ)) + (c : ℤ)) (hcop : Int.gcd a' B = 1) :
    ∑ r₀ ∈ range B, ‖∑ m ∈ range M, eAdd (((a * (r₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))‖ =
    ∑ j ∈ range B, ‖∑ m ∈ range M, eAdd ((((c + d * j : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ := by
  have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
  have hBZ : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hBpos
  let phi : ℕ → ℕ := fun r₀ => ((a' * (r₀ : ℤ) + b / (d : ℤ)) % (B : ℤ)).toNat
  have hbez : a' * Int.gcdA a' B + (B : ℤ) * Int.gcdB a' B = 1 := by
    have h := Int.gcd_eq_gcd_ab a' B
    rw [hcop, Nat.cast_one] at h
    linarith
  refine Finset.sum_bij (fun r₀ _ => phi r₀) ?_ ?_ ?_ ?_
  · intro r₀ _
    have h1 := Int.emod_lt_of_pos (a' * (r₀ : ℤ) + b / (d : ℤ)) hBZ
    have h0 := Int.emod_nonneg (a' * (r₀ : ℤ) + b / (d : ℤ)) (ne_of_gt hBZ)
    have hphiZ : (phi r₀ : ℤ) = (a' * (r₀ : ℤ) + b / (d : ℤ)) % (B : ℤ) := Int.toNat_of_nonneg h0
    exact Finset.mem_range.mpr (by omega)
  · intro r₁ hr₁ r₂ hr₂ heq
    have hr1lt : (r₁ : ℤ) < (B : ℤ) := by exact_mod_cast (Finset.mem_range.mp hr₁)
    have hr2lt : (r₂ : ℤ) < (B : ℤ) := by exact_mod_cast (Finset.mem_range.mp hr₂)
    have hphi1 : (phi r₁ : ℤ) = (a' * (r₁ : ℤ) + b / (d : ℤ)) % (B : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hBZ))
    have hphi2 : (phi r₂ : ℤ) = (a' * (r₂ : ℤ) + b / (d : ℤ)) % (B : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hBZ))
    have hmodZ : (a' * (r₁ : ℤ) + b / (d : ℤ)) % (B : ℤ) = (a' * (r₂ : ℤ) + b / (d : ℤ)) % (B : ℤ) := by
      rw [← hphi1, ← hphi2, heq]
    have hdvd1 : (B : ℤ) ∣ a' * ((r₁ : ℤ) - (r₂ : ℤ)) := by
      have hsub : (B : ℤ) ∣ ((a' * (r₁ : ℤ) + b / (d : ℤ)) - (a' * (r₂ : ℤ) + b / (d : ℤ))) :=
        Int.modEq_iff_dvd.mp hmodZ.symm
      simpa [show (a' * (r₁ : ℤ) + b / (d : ℤ)) - (a' * (r₂ : ℤ) + b / (d : ℤ)) =
        a' * ((r₁ : ℤ) - (r₂ : ℤ)) by ring] using hsub
    have hcopZ : IsCoprime (B : ℤ) a' := ⟨Int.gcdB a' B, Int.gcdA a' B, by linarith⟩
    have hdvd2 : (B : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) := hcopZ.dvd_of_dvd_mul_left hdvd1
    rcases hdvd2 with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    rw [hk0, mul_zero] at hk
    omega
  · intro j hj
    have hjlt : j < B := Finset.mem_range.mp hj
    set r₀ : ℕ := ((Int.gcdA a' B * ((j : ℤ) - b / (d : ℤ))) % (B : ℤ)).toNat
    have hr0Z : (r₀ : ℤ) = (Int.gcdA a' B * ((j : ℤ) - b / (d : ℤ))) % (B : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hBZ))
    have hr0_lt : r₀ < B := by
      have h1 := Int.emod_lt_of_pos (Int.gcdA a' B * ((j : ℤ) - b / (d : ℤ))) hBZ
      omega
    refine ⟨r₀, Finset.mem_range.mpr hr0_lt, ?_⟩
    have hdvd : (B : ℤ) ∣ ((a' * (r₀ : ℤ) + b / (d : ℤ)) - (j : ℤ)) := by
      have hm1 : (r₀ : ℤ) ≡ Int.gcdA a' B * ((j : ℤ) - b / (d : ℤ)) [ZMOD (B : ℤ)] := by
        rw [hr0Z]; exact Int.mod_modEq _ _
      have hm2 := (hm1.mul_left a').add_right (b / (d : ℤ))
      have hm3 : a' * (Int.gcdA a' B * ((j : ℤ) - b / (d : ℤ))) + b / (d : ℤ) ≡ (j : ℤ) [ZMOD (B : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨Int.gcdB a' B * ((j : ℤ) - b / (d : ℤ)), ?_⟩
        have h1 : 1 - a' * Int.gcdA a' B = (B : ℤ) * Int.gcdB a' B := by linarith
        calc (j : ℤ) - (a' * (Int.gcdA a' B * ((j : ℤ) - b / (d : ℤ))) + b / (d : ℤ))
            = (1 - a' * Int.gcdA a' B) * ((j : ℤ) - b / (d : ℤ)) := by ring
          _ = ((B : ℤ) * Int.gcdB a' B) * ((j : ℤ) - b / (d : ℤ)) := by rw [h1]
          _ = (B : ℤ) * (Int.gcdB a' B * ((j : ℤ) - b / (d : ℤ))) := by ring
      exact (Int.modEq_iff_dvd.mp (hm2.trans hm3).symm)
    have hmod : (a' * (r₀ : ℤ) + b / (d : ℤ)) % (B : ℤ) = (j : ℤ) % (B : ℤ) :=
      (Int.modEq_iff_dvd.mpr hdvd).symm
    have hjmod : (j : ℤ) % (B : ℤ) = (j : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    simp only [phi, hmod, hjmod, Int.toNat_natCast]
  · intro r₀ _
    refine congrArg norm ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    have hphiZ : (phi r₀ : ℤ) = (a' * (r₀ : ℤ) + b / (d : ℤ)) % (B : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hBZ))
    set qk : ℤ := (a' * (r₀ : ℤ) + b / (d : ℤ)) / (B : ℤ)
    have hdiv : a' * (r₀ : ℤ) + b / (d : ℤ) = (B : ℤ) * qk + (phi r₀ : ℤ) := by
      rw [hphiZ]; exact (Int.mul_ediv_add_emod _ _).symm
    have harg : (((a * (r₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ)) =
        ((((c + d * phi r₀ : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ)) + ((qk * (m : ℤ) : ℤ) : ℝ) := by
      have hab : a * (r₀ : ℤ) + b = (Q : ℤ) * qk + ((c + d * phi r₀ : ℕ) : ℤ) := by
        rw [ha_eq, hb_split, hQ_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
        nlinarith
      rw [hab, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_mul, Int.cast_natCast]
      field_simp [hQne]
      ring
    rw [harg, eAdd_add_int]

lemma linear_coset_sum_bound {Q M : ℕ} (hQ : 1 ≤ Q) (hM : 1 ≤ M) (a b : ℤ) :
    let d := Int.gcd a Q
    ∑ n₀ ∈ range Q, ‖∑ m ∈ range M, eAdd (((a * (n₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))‖ ≤
      (d : ℝ) * mainCosetTerm Q M d b + (Q : ℝ) * (3 + Real.log (Q : ℝ)) := by
  intro d
  have hQpos : 0 < Q := by omega
  have hQne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
  have hd_dvd_Q : d ∣ Q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a Q)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_Q hQpos
  have hd_dvd_a : (d : ℤ) ∣ a := Int.gcd_dvd_left a Q
  set B := Q / d
  have hQ_eq : Q = d * B := (Nat.mul_div_cancel' hd_dvd_Q).symm
  have hBpos : 0 < B := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hQ_eq; omega)
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hBpos)
  set a' : ℤ := a / (d : ℤ)
  have ha_eq : a = (d : ℤ) * a' := (Int.mul_ediv_cancel' hd_dvd_a).symm
  have hcop : Int.gcd a' B = 1 := by
    have h1 : Int.gcd ((d : ℤ) * a') ((d * B : ℕ) : ℤ) = d * Int.gcd a' B := by
      simp only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
    rw [← ha_eq, ← hQ_eq] at h1
    change d = d * Int.gcd a' B at h1
    nlinarith
  -- Step 1: Collapse period of length B, getting d * ∑ r₀ ∈ range B, ...
  have hcollapse :
      ∑ n₀ ∈ range Q, ‖∑ m ∈ range M, eAdd (((a * (n₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))‖ =
      (d : ℝ) * ∑ r₀ ∈ range B, ‖∑ m ∈ range M, eAdd (((a * (r₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))‖ := by
    rw [hQ_eq, sum_range_mul d B]
    have hper : ∀ q₀ ∈ range d, ∀ r₀ ∈ range B,
        ‖∑ m ∈ range M, eAdd (((a * ((q₀ * B + r₀ : ℕ) : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / ((d * B : ℕ) : ℝ))‖ =
        ‖∑ m ∈ range M, eAdd (((a * (r₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / ((d * B : ℕ) : ℝ))‖ := by
      intro q₀ _ r₀ _
      refine congrArg norm ?_
      refine Finset.sum_congr rfl fun m _ => ?_
      have harg : (((a * ((q₀ * B + r₀ : ℕ) : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / ((d * B : ℕ) : ℝ)) =
          (((a * (r₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / ((d * B : ℕ) : ℝ)) + ((a' * (q₀ : ℤ) * (m : ℤ) : ℤ) : ℝ) := by
        rw [ha_eq]
        have hdRne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
        push_cast
        field_simp [hdRne, hBne]
        ring
      rw [harg, eAdd_add_int]
    have hsum_q0 : ∀ q₀ ∈ range d,
        ∑ r₀ ∈ range B,
          ‖∑ m ∈ range M, eAdd (((a * ((q₀ * B + r₀ : ℕ) : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / ((d * B : ℕ) : ℝ))‖ =
        ∑ r₀ ∈ range B,
          ‖∑ m ∈ range M, eAdd (((a * (r₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / ((d * B : ℕ) : ℝ))‖ :=
      fun q₀ hq₀ => Finset.sum_congr rfl fun r₀ hr₀ => hper q₀ hq₀ r₀ hr₀
    rw [Finset.sum_congr rfl hsum_q0]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hQ_eq]
  -- Step 2: Reindex r₀ ↦ j = ((a' * r₀ + b / d) % B).toNat (bijection on range B)
  set c : ℕ := (b % (d : ℤ)).toNat
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
  have hcZ : (c : ℤ) = b % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg b (ne_of_gt hdZ))
  have hclt : c < d := by have := Int.emod_lt_of_pos b hdZ; omega
  have hb_split : b = (d : ℤ) * (b / (d : ℤ)) + (c : ℤ) := by
    rw [hcZ]; exact (Int.mul_ediv_add_emod b (d : ℤ)).symm
  have hreindex :
      ∑ r₀ ∈ range B, ‖∑ m ∈ range M, eAdd (((a * (r₀ : ℤ) + b : ℤ) : ℝ) * (m : ℝ) / (Q : ℝ))‖ =
      ∑ j ∈ range B, ‖∑ m ∈ range M, eAdd ((((c + d * j : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ :=
    linear_coset_reindex hQpos hBpos hQ_eq ha_eq hb_split hcop
  rw [hcollapse, hreindex]
  -- Step 3: Bound ∑ j ∈ range B, ‖∑ m ∈ range M, eAdd (((c + d * j) / Q) * m)‖
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
  have hlogB_le : Real.log (B : ℝ) ≤ Real.log (Q : ℝ) := by
    have hBQ : B ≤ Q := Nat.div_le_self Q d
    exact Real.log_le_log (by positivity) (by exact_mod_cast hBQ)
  -- Helper: bound for a single residue u ∈ [0, Q) using min(u, Q - u)
  have hres_bound : ∀ u : ℕ, u < Q → 0 < min u (Q - u) →
      ‖∑ m ∈ range M, eAdd (((u : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤
        (Q : ℝ) / (2 * ((min u (Q - u) : ℕ) : ℝ)) := by
    intro u hu hmin_pos
    have hdist : ((min u (Q - u) : ℕ) : ℝ) / (Q : ℝ) ≤ distInt ((u : ℝ) / (Q : ℝ)) := by
      unfold distInt
      set k := round ((u : ℝ) / (Q : ℝ))
      have huR : 0 ≤ (u : ℝ) / (Q : ℝ) := by positivity
      have hu1 : (u : ℝ) / (Q : ℝ) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < Q)]; exact_mod_cast hu
      have hk01 : k = 0 ∨ k = 1 := by
        have h1 : |((u : ℝ) / (Q : ℝ)) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
        rw [abs_le] at h1
        have hge : (-1 : ℝ) < (k : ℝ) := by linarith
        have hle : (k : ℝ) < 2 := by linarith
        have hkge : (0 : ℤ) ≤ k := by
          have : (-1 : ℤ) < k := by exact_mod_cast hge
          omega
        have hkle : k ≤ 1 := by
          have : k < (2 : ℤ) := by exact_mod_cast hle
          omega
        omega
      rcases hk01 with hk0 | hk1
      · rw [hk0, Int.cast_zero, sub_zero, abs_of_nonneg huR]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (min_le_left u (Q - u))
      · rw [hk1, Int.cast_one, abs_of_neg (by linarith)]
        have heq : -((u : ℝ) / (Q : ℝ) - 1) = ((Q - u : ℕ) : ℝ) / (Q : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hu)]; field_simp [hQne]; ring
        rw [heq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (min_le_right u (Q - u))
    have hpos_dist : 0 < distInt ((u : ℝ) / (Q : ℝ)) :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hmin_pos) (by positivity)) hdist
    have hcomm : ∑ m ∈ range M, eAdd (((u : ℝ) / (Q : ℝ)) * (m : ℝ)) =
        ∑ m ∈ range M, eAdd ((m : ℝ) * ((u : ℝ) / (Q : ℝ))) :=
      Finset.sum_congr rfl fun m _ => by rw [mul_comm]
    rw [hcomm]
    calc ‖∑ m ∈ range M, eAdd ((m : ℝ) * ((u : ℝ) / (Q : ℝ)))‖
        ≤ 1 / (2 * distInt ((u : ℝ) / (Q : ℝ))) := norm_geom_eAdd_le_inv M _ hpos_dist
      _ ≤ 1 / (2 * (((min u (Q - u) : ℕ) : ℝ) / (Q : ℝ))) := by
          apply one_div_le_one_div_of_le (by positivity)
          linarith
      _ = (Q : ℝ) / (2 * ((min u (Q - u) : ℕ) : ℝ)) := by
          have hmp : ((min u (Q - u) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmin_pos)
          field_simp [hQne, hmp]
  -- Case B = 1 vs B ≥ 2
  by_cases hB1 : B = 1
  · have hdQ : d = Q := by rw [hQ_eq, hB1, mul_one]
    rw [hB1, Finset.sum_range_one]
    simp only [mul_zero, add_zero]
    have hmain : ‖∑ m ∈ range M, eAdd (((c : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤ mainCosetTerm Q M d b := by
      have hdm_eq : distMod d b = min c (Q - c) := by
        simp only [distMod, c, hdQ]
      unfold mainCosetTerm
      split_ifs with h0
      · have hcomm : ∑ m ∈ range M, eAdd (((c : ℝ) / (Q : ℝ)) * (m : ℝ)) =
            ∑ m ∈ range M, eAdd ((m : ℝ) * ((c : ℝ) / (Q : ℝ))) :=
          Finset.sum_congr rfl fun m _ => by rw [mul_comm]
        rw [hcomm]; exact norm_geom_eAdd_le M _
      · apply le_min
        · have hcomm : ∑ m ∈ range M, eAdd (((c : ℝ) / (Q : ℝ)) * (m : ℝ)) =
              ∑ m ∈ range M, eAdd ((m : ℝ) * ((c : ℝ) / (Q : ℝ))) :=
            Finset.sum_congr rfl fun m _ => by rw [mul_comm]
          rw [hcomm]; exact norm_geom_eAdd_le M _
        · rw [hdm_eq]
          have hpos : 0 < min c (Q - c) := Nat.pos_of_ne_zero (by rwa [← hdm_eq])
          exact hres_bound c (by omega) hpos
    have hnn : 0 ≤ (Q : ℝ) * (3 + Real.log (Q : ℝ)) := by positivity
    linarith [mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg d)]
  · have hB2 : 2 ≤ B := by omega
    -- Bound j = 0 and j = B - 1 together by mainCosetTerm Q M d b + B
    have hj0_jlast :
        ‖∑ m ∈ range M, eAdd ((((c + d * 0 : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ +
        ‖∑ m ∈ range M, eAdd ((((c + d * (B - 1) : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤
          mainCosetTerm Q M d b + (B : ℝ) := by
      have h2d_le_Q : 2 * d ≤ Q := by rw [hQ_eq]; nlinarith
      have hc_lt_Q : c < Q := by omega
      have hlast_eq : c + d * (B - 1) = Q - (d - c) := by
        have h1 : d * (B - 1) + d = Q := by
          have hB1 : B = (B - 1) + 1 := by omega
          rw [hQ_eq]
          conv_rhs => rw [hB1]
          ring
        omega
      have hlast_lt_Q : c + d * (B - 1) < Q := by rw [hlast_eq]; omega
      have hmin_0 : min c (Q - c) = c := by
        apply min_eq_left; omega
      have hmin_last : min (c + d * (B - 1)) (Q - (c + d * (B - 1))) = d - c := by
        rw [hlast_eq]
        have hsub : Q - (Q - (d - c)) = d - c := by omega
        rw [hsub]
        apply min_eq_right; omega
      have hdm_def : distMod d b = min c (d - c) := rfl
      have hcomm0 : ∀ u : ℕ, ‖∑ m ∈ range M, eAdd (((u : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤ (M : ℝ) := by
        intro u
        have : ∑ m ∈ range M, eAdd (((u : ℝ) / (Q : ℝ)) * (m : ℝ)) =
            ∑ m ∈ range M, eAdd ((m : ℝ) * ((u : ℝ) / (Q : ℝ))) :=
          Finset.sum_congr rfl fun m _ => by rw [mul_comm]
        rw [this]; exact norm_geom_eAdd_le M _
      rcases le_or_gt c (d - c) with hle | hgt
      · -- j = 0 is the main term, j = B - 1 has d - c ≥ d / 2 so ≤ Q / (2*(d-c)) ≤ B
        have hdm_c : distMod d b = c := by rw [hdm_def, min_eq_left hle]
        have h1 : ‖∑ m ∈ range M, eAdd ((((c + d * 0 : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤ mainCosetTerm Q M d b := by
          simp only [mul_zero, add_zero]
          unfold mainCosetTerm
          rw [hdm_c]
          split_ifs with hc0
          · exact hcomm0 c
          · apply le_min (hcomm0 c)
            have h := hres_bound c hc_lt_Q (by rw [hmin_0]; omega)
            rwa [hmin_0] at h
        have h2 : ‖∑ m ∈ range M, eAdd ((((c + d * (B - 1) : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤ (B : ℝ) := by
          have hdc_pos : 0 < d - c := by omega
          have h := hres_bound (c + d * (B - 1)) hlast_lt_Q (by rw [hmin_last]; exact hdc_pos)
          rw [hmin_last] at h
          have h2dc : (d : ℝ) ≤ 2 * ((d - c : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * (d - c))
          have hQB : (Q : ℝ) / (2 * ((d - c : ℕ) : ℝ)) ≤ (B : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have hQR : (Q : ℝ) = (d : ℝ) * (B : ℝ) := by exact_mod_cast hQ_eq
            nlinarith
          exact le_trans h hQB
        linarith
      · -- j = B - 1 is the main term, j = 0 has c > d - c so 2*c ≥ d, hence ≤ B
        have hdm_dc : distMod d b = d - c := by rw [hdm_def, min_eq_right (le_of_lt hgt)]
        have hdc_pos : 0 < d - c := by omega
        have h1 : ‖∑ m ∈ range M, eAdd ((((c + d * 0 : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤ (B : ℝ) := by
          simp only [mul_zero, add_zero]
          have hc_pos : 0 < c := by omega
          have h := hres_bound c hc_lt_Q (by rw [hmin_0]; exact hc_pos)
          rw [hmin_0] at h
          have h2c : (d : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast (by omega : d ≤ 2 * c)
          have hQB : (Q : ℝ) / (2 * (c : ℝ)) ≤ (B : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have hQR : (Q : ℝ) = (d : ℝ) * (B : ℝ) := by exact_mod_cast hQ_eq
            nlinarith
          exact le_trans h hQB
        have h2 : ‖∑ m ∈ range M, eAdd ((((c + d * (B - 1) : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤ mainCosetTerm Q M d b := by
          unfold mainCosetTerm
          rw [hdm_dc, if_neg (Nat.ne_of_gt hdc_pos)]
          apply le_min (hcomm0 _)
          have h := hres_bound (c + d * (B - 1)) hlast_lt_Q (by rw [hmin_last]; exact hdc_pos)
          rwa [hmin_last] at h
        linarith
    -- Bound middle terms j ∈ Ico 1 (B - 1)
    have hmid :
        ∑ j ∈ Finset.Ico 1 (B - 1),
          ‖∑ m ∈ range M, eAdd ((((c + d * j : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤
        (B : ℝ) * (1 + Real.log (B : ℝ)) := by
      have hterm : ∀ j ∈ Finset.Ico 1 (B - 1),
          ‖∑ m ∈ range M, eAdd ((((c + d * j : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ ≤
            ((B : ℝ) / 2) * ((1 : ℝ) / (j : ℝ) + (1 : ℝ) / ((B - 1 - j : ℕ) : ℝ)) := by
        intro j hj
        simp only [Finset.mem_Ico] at hj
        have hu_lt : c + d * j < Q := by
          have hdj : d * (j + 1) ≤ d * B := Nat.mul_le_mul_left d (by omega)
          rw [hQ_eq]; nlinarith
        have hmin_ge : d * min j (B - 1 - j) ≤ min (c + d * j) (Q - (c + d * j)) := by
          have h1 : d * j ≤ c + d * j := by omega
          have h2 : d * (B - 1 - j) ≤ Q - (c + d * j) := by
            have hQ1 : d * (B - 1 - j) + d * (j + 1) = Q := by
              rw [hQ_eq, ← mul_add]; congr 1; omega
            have hdj1 : c + d * j ≤ d * (j + 1) := by nlinarith
            omega
          apply le_min
          · exact le_trans (Nat.mul_le_mul_left d (min_le_left _ _)) h1
          · exact le_trans (Nat.mul_le_mul_left d (min_le_right _ _)) h2
        have hmin_pos : 0 < min (c + d * j) (Q - (c + d * j)) := by
          have : 0 < d * min j (B - 1 - j) := Nat.mul_pos hd_pos (by omega)
          omega
        have hrb := hres_bound (c + d * j) hu_lt hmin_pos
        have hle_min : (Q : ℝ) / (2 * ((min (c + d * j) (Q - (c + d * j)) : ℕ) : ℝ)) ≤
            ((B : ℝ) / 2) * ((1 : ℝ) / ((min j (B - 1 - j) : ℕ) : ℝ)) := by
          have hm1_pos : (0 : ℝ) < (d * min j (B - 1 - j) : ℕ) := by
            have : 0 < d * min j (B - 1 - j) := Nat.mul_pos hd_pos (by omega)
            exact_mod_cast this
          have hstep : (Q : ℝ) / (2 * ((min (c + d * j) (Q - (c + d * j)) : ℕ) : ℝ)) ≤
              (Q : ℝ) / (2 * ((d * min j (B - 1 - j) : ℕ) : ℝ)) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            have : ((d * min j (B - 1 - j) : ℕ) : ℝ) ≤ ((min (c + d * j) (Q - (c + d * j)) : ℕ) : ℝ) := by
              exact_mod_cast hmin_ge
            linarith
          have heq : (Q : ℝ) / (2 * ((d * min j (B - 1 - j) : ℕ) : ℝ)) =
              ((B : ℝ) / 2) * ((1 : ℝ) / ((min j (B - 1 - j) : ℕ) : ℝ)) := by
            have hQR : (Q : ℝ) = (d : ℝ) * (B : ℝ) := by exact_mod_cast hQ_eq
            have hdRne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
            have hmnne : ((min j (B - 1 - j) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [hQR, Nat.cast_mul]
            field_simp [hdRne, hmnne]
          rwa [heq] at hstep
        have hinv_le : (1 : ℝ) / ((min j (B - 1 - j) : ℕ) : ℝ) ≤
            (1 : ℝ) / (j : ℝ) + (1 : ℝ) / ((B - 1 - j : ℕ) : ℝ) := by
          rcases le_or_gt j (B - 1 - j) with hle' | hgt'
          · rw [min_eq_left hle']
            have : (0 : ℝ) ≤ 1 / ((B - 1 - j : ℕ) : ℝ) := by positivity
            linarith
          · rw [min_eq_right (le_of_lt hgt')]
            have : (0 : ℝ) ≤ 1 / (j : ℝ) := by positivity
            linarith
        exact le_trans hrb (le_trans hle_min (mul_le_mul_of_nonneg_left hinv_le (by positivity)))
      have hs1 : ∑ j ∈ Finset.Ico 1 (B - 1), (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (B : ℝ) := by
        have hsub : Finset.Ico 1 (B - 1) ⊆ Finset.Icc 1 B := by
          intro x hx; simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; omega
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
          (sum_inv_le_one_add_log B hBpos)
      have hs2 : ∑ j ∈ Finset.Ico 1 (B - 1), (1 : ℝ) / ((B - 1 - j : ℕ) : ℝ) ≤ 1 + Real.log (B : ℝ) := by
        have hbij : ∑ j ∈ Finset.Ico 1 (B - 1), (1 : ℝ) / ((B - 1 - j : ℕ) : ℝ) =
            ∑ l ∈ Finset.Ico 1 (B - 1), (1 : ℝ) / (l : ℝ) := by
          refine Finset.sum_bij (fun j _ => B - 1 - j) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
          · intro x hx y hy hxy; simp only [Finset.mem_Ico] at hx hy; omega
          · intro l hl; simp only [Finset.mem_Ico] at hl
            exact ⟨B - 1 - l, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        rw [hbij]; exact hs1
      calc ∑ j ∈ Finset.Ico 1 (B - 1),
              ‖∑ m ∈ range M, eAdd ((((c + d * j : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖
          ≤ ∑ j ∈ Finset.Ico 1 (B - 1),
              ((B : ℝ) / 2) * ((1 : ℝ) / (j : ℝ) + (1 : ℝ) / ((B - 1 - j : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((B : ℝ) / 2) *
              ((∑ j ∈ Finset.Ico 1 (B - 1), (1 : ℝ) / (j : ℝ)) +
               (∑ j ∈ Finset.Ico 1 (B - 1), (1 : ℝ) / ((B - 1 - j : ℕ) : ℝ))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ ((B : ℝ) / 2) * ((1 + Real.log (B : ℝ)) + (1 + Real.log (B : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (B : ℝ) * (1 + Real.log (B : ℝ)) := by ring
    -- Combine j = 0, j = B - 1, and Ico 1 (B - 1)
    have hsplitB :
        ∑ j ∈ range B, ‖∑ m ∈ range M, eAdd ((((c + d * j : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ =
        (‖∑ m ∈ range M, eAdd ((((c + d * 0 : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ +
         ‖∑ m ∈ range M, eAdd ((((c + d * (B - 1) : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖) +
        ∑ j ∈ Finset.Ico 1 (B - 1),
          ‖∑ m ∈ range M, eAdd ((((c + d * j : ℕ) : ℝ) / (Q : ℝ)) * (m : ℝ))‖ := by
      have hunion : range B = insert 0 (insert (B - 1) (Finset.Ico 1 (B - 1))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hnot0 : (0 : ℕ) ∉ insert (B - 1) (Finset.Ico 1 (B - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hnotlast : B - 1 ∉ Finset.Ico 1 (B - 1) := by simp
      rw [hunion, Finset.sum_insert hnot0, Finset.sum_insert hnotlast]
      ring
    rw [hsplitB]
    have hQR : (d : ℝ) * (B : ℝ) = (Q : ℝ) := by exact_mod_cast hQ_eq.symm
    have hB_tot : (mainCosetTerm Q M d b + (B : ℝ)) + (B : ℝ) * (1 + Real.log (B : ℝ)) ≤
        mainCosetTerm Q M d b + (B : ℝ) * (3 + Real.log (Q : ℝ)) := by
      nlinarith [show (0 : ℝ) ≤ B by positivity]
    calc (d : ℝ) * ((‖_‖ + ‖_‖) + ∑ j ∈ Finset.Ico 1 (B - 1), _)
        ≤ (d : ℝ) * (mainCosetTerm Q M d b + (B : ℝ) * (3 + Real.log (Q : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
      _ = (d : ℝ) * mainCosetTerm Q M d b + (Q : ℝ) * (3 + Real.log (Q : ℝ)) := by
          rw [mul_add, ← mul_assoc, hQR]

lemma divisors_pow_card_le {q : ℕ} (hq : 2 ≤ q) (μ : ℕ) :
    (q ^ μ).divisors.card ≤ (μ * q + 1) ^ (q + 1) := by
  have hqne : q ≠ 0 := by omega
  have hqpow_ne : q ^ μ ≠ 0 := pow_ne_zero μ hqne
  let B := μ * q + 1
  have hfac_lt : ∀ d ∈ (q ^ μ).divisors, ∀ i : Fin (q + 1), d.factorization i.1 < B := by
    intro d hd i
    have hd_dvd : d ∣ q ^ μ := (Nat.mem_divisors.mp hd).1
    have hd_ne : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (pow_pos (by omega) μ))
    have hle := (Nat.factorization_le_iff_dvd hd_ne hqpow_ne).mpr hd_dvd i.1
    rw [Nat.factorization_pow] at hle
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
    have hqf_le : q.factorization i.1 ≤ q := by
      by_cases hp : (i.1).Prime
      · have h1 : (i.1) ^ (q.factorization i.1) ∣ q := Nat.ordProj_dvd q i.1
        have h2 : (i.1) ^ (q.factorization i.1) ≤ q := Nat.le_of_dvd (by omega) h1
        have h3 : q.factorization i.1 < (i.1) ^ (q.factorization i.1) :=
          Nat.lt_pow_self hp.one_lt
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime q hp]; omega
    have hmul_le : μ * q.factorization i.1 ≤ μ * q := Nat.mul_le_mul_left μ hqf_le
    omega
  have hcard_le :
      (q ^ μ).divisors.card ≤ Fintype.card (Fin (q + 1) → Fin B) := by
    let emb : (q ^ μ).divisors → (Fin (q + 1) → Fin B) :=
      fun d i => ⟨d.1.factorization i.1, hfac_lt d.1 d.2 i⟩
    have hinj : Function.Injective emb := by
      intro d₁ d₂ heq
      apply Subtype.ext
      have hd1_dvd : d₁.1 ∣ q ^ μ := (Nat.mem_divisors.mp d₁.2).1
      have hd2_dvd : d₂.1 ∣ q ^ μ := (Nat.mem_divisors.mp d₂.2).1
      have hd1_ne : d₁.1 ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd1_dvd (pow_pos (by omega) μ))
      have hd2_ne : d₂.1 ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd2_dvd (pow_pos (by omega) μ))
      have hfac_eq : d₁.1.factorization = d₂.1.factorization := by
        ext p
        by_cases hplt : p < q + 1
        · have h := congrFun heq ⟨p, hplt⟩
          exact congrArg Fin.val h
        · have hzero : ∀ d : ℕ, d ∣ q ^ μ → d ≠ 0 → d.factorization p = 0 := by
            intro d hd hdne
            have hle := (Nat.factorization_le_iff_dvd hdne hqpow_ne).mpr hd p
            rw [Nat.factorization_pow] at hle
            simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
            have hq0 : q.factorization p = 0 := by
              apply Nat.factorization_eq_zero_of_not_dvd
              intro hpdvd
              have : p ≤ q := Nat.le_of_dvd (by omega) hpdvd
              omega
            rw [hq0, mul_zero] at hle
            omega
          rw [hzero d₁.1 hd1_dvd hd1_ne, hzero d₂.1 hd2_dvd hd2_ne]
      exact Nat.factorization_inj hd1_ne hd2_ne hfac_eq
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective emb hinj
  simpa [B, Fintype.card_pi] using hcard_le

lemma card_Icc_dvd_le (S : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    (((Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => (v : ℤ) ∣ s)).card : ℝ) ≤
      2 * (S : ℝ) / (v : ℝ) + 1 := by
  set K : ℕ := S / v
  have hsub :
      (Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => (v : ℤ) ∣ s) ⊆
      (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun t : ℤ => (v : ℤ) * t) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    rcases hs.2 with ⟨t, rfl⟩
    refine Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ?_, rfl⟩
    have hvZ : (0 : ℤ) < (v : ℤ) := by omega
    have hK_def : K = S / v := rfl
    have hle_pos : t ≤ (K : ℤ) := by
      rcases le_or_gt t 0 with ht0 | ht0
      · have hK0 : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg K
        omega
      · have htnat : t.toNat * v ≤ S := by
          have : (v : ℤ) * (t.toNat : ℤ) ≤ (S : ℤ) := by
            rw [Int.toNat_of_nonneg (by omega)]; exact hs.1.2
          have : v * t.toNat ≤ S := by exact_mod_cast this
          linarith
        have hdiv : t.toNat ≤ S / v := Nat.le_div_iff_mul_le (by omega) |>.mpr htnat
        omega
    have hge_neg : -(K : ℤ) ≤ t := by
      rcases le_or_gt 0 t with ht0 | ht0
      · omega
      · have hnt : (-t).toNat * v ≤ S := by
          have : (v : ℤ) * ((-t).toNat : ℤ) ≤ (S : ℤ) := by
            rw [Int.toNat_of_nonneg (by omega)]; linarith [hs.1.1]
          have : v * (-t).toNat ≤ S := by exact_mod_cast this
          linarith
        have hdiv : (-t).toNat ≤ S / v := Nat.le_div_iff_mul_le (by omega) |>.mpr hnt
        omega
    exact ⟨hge_neg, hle_pos⟩
  have hcard_nat :
      ((Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => (v : ℤ) ∣ s)).card ≤ 2 * K + 1 := by
    calc _ ≤ ((Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun t : ℤ => (v : ℤ) * t)).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.Icc (-(K : ℤ)) (K : ℤ)).card := Finset.card_image_le
      _ = 2 * K + 1 := by simp only [Int.card_Icc]; omega
  have hKR : (K : ℝ) ≤ (S : ℝ) / (v : ℝ) := by
    have hvpos : (0 : ℝ) < v := by positivity
    rw [le_div_iff₀ hvpos]
    have hnat : K * v ≤ S := by rw [mul_comm]; exact Nat.mul_div_le S v
    exact_mod_cast hnat
  have hcardR :
      (((Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => (v : ℤ) ∣ s)).card : ℝ) ≤
        2 * (K : ℝ) + 1 := by exact_mod_cast hcard_nat
  have hmul : 2 * (K : ℝ) ≤ 2 * (S : ℝ) / (v : ℝ) := by
    rw [mul_div_assoc]
    linarith
  linarith


lemma dyadic_mainCosetTerm_bound {Q M d : ℕ} (hQ : 1 ≤ Q) (hM : 1 ≤ M) (hd : 1 ≤ d)
    (hdQ : d ∣ Q) (b : ℤ) :
    let T₀ := Q / (2 * M) + 1
    let J := Nat.log 2 (Q + 1) + 1
    mainCosetTerm Q M d b ≤
      ∑ j ∈ range (J + 1),
        (if distMod d b ≤ 2 ^ j * T₀ then (2 * (M : ℝ)) / ((2 : ℝ) ^ j) else 0) := by
  intro T₀ J
  set u := distMod d b
  have hu_le_Q : u ≤ Q := by
    have h1 : 2 * u ≤ d := distMod_le_half (by omega) b
    have h2 : d ≤ Q := Nat.le_of_dvd (by omega) hdQ
    omega
  have hT₀_pos : 1 ≤ T₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hterm_nn : ∀ j ∈ range (J + 1),
      (0 : ℝ) ≤ (if u ≤ 2 ^ j * T₀ then (2 * (M : ℝ)) / ((2 : ℝ) ^ j) else 0) := by
    intro j _; split_ifs <;> positivity
  by_cases hu_small : u ≤ T₀
  · have h0_mem : 0 ∈ range (J + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum hterm_nn h0_mem
    have hcond0 : u ≤ 2 ^ 0 * T₀ := by simpa using hu_small
    rw [if_pos hcond0] at hsingle
    simp only [pow_zero, div_one] at hsingle
    have hm_le : mainCosetTerm Q M d b ≤ (M : ℝ) := mainCosetTerm_le_M Q M d b
    linarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
  · have hu_gt : T₀ < u := by omega
    have hu_pos : 0 < u := by omega
    set k := u / T₀
    have hk_pos : 1 ≤ k := Nat.div_pos (by omega) (by omega)
    set j := Nat.log 2 k + 1
    have hj_mem : j ∈ range (J + 1) := by
      refine Finset.mem_range.mpr ?_
      have hk_le : k ≤ Q + 1 := by
        have h1 : k ≤ u := Nat.div_le_self u T₀
        omega
      have hlog_le : Nat.log 2 k ≤ Nat.log 2 (Q + 1) := Nat.log_mono_right hk_le
      omega
    have hu_le_2j : u ≤ 2 ^ j * T₀ := by
      have hk_lt : k < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) k
      have hu_lt : u < (k + 1) * T₀ := by
        have hdm := Nat.div_add_mod u T₀
        have hmod := Nat.mod_lt u (by omega : 0 < T₀)
        change T₀ * k + u % T₀ = u at hdm
        nlinarith
      have h1 : (k + 1) * T₀ ≤ 2 ^ j * T₀ := Nat.mul_le_mul_right T₀ (by omega)
      omega
    have h2j_T0_le : 2 ^ j * T₀ ≤ 2 * u := by
      have hpow_le : 2 ^ (Nat.log 2 k) ≤ k := Nat.pow_log_le_self 2 (by omega)
      have h1 : 2 ^ (Nat.log 2 k) * T₀ ≤ k * T₀ := Nat.mul_le_mul_right T₀ hpow_le
      have h2 : k * T₀ ≤ u := by rw [mul_comm]; exact Nat.mul_div_le u T₀
      have h3 : 2 ^ j = 2 * 2 ^ (Nat.log 2 k) := by rw [pow_succ, mul_comm]
      rw [h3]
      nlinarith
    have hQ_le_2MT0 : Q ≤ 2 * M * T₀ := by
      have hlt : Q < (2 * M) * T₀ := Nat.lt_mul_div_succ Q (by omega : 0 < 2 * M)
      omega
    have hmain_le : mainCosetTerm Q M d b ≤ (2 * (M : ℝ)) / ((2 : ℝ) ^ j) := by
      have hmc : mainCosetTerm Q M d b ≤ (Q : ℝ) / (2 * (u : ℝ)) := by
        unfold mainCosetTerm
        have hu_ne : distMod d b ≠ 0 := Nat.ne_of_gt hu_pos
        rw [if_neg hu_ne]
        exact min_le_right _ _
      have hdiv_le : (Q : ℝ) / (2 * (u : ℝ)) ≤ (2 * (M : ℝ)) / ((2 : ℝ) ^ j) := by
        have hden1 : (0 : ℝ) < 2 * (u : ℝ) := by positivity
        have hden2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        rw [div_le_div_iff₀ hden1 hden2]
        have hnat : Q * 2 ^ j ≤ 2 * M * (2 * u) := by
          calc Q * 2 ^ j ≤ (2 * M * T₀) * 2 ^ j := Nat.mul_le_mul_right _ hQ_le_2MT0
            _ = 2 * M * (2 ^ j * T₀) := by ring
            _ ≤ 2 * M * (2 * u) := Nat.mul_le_mul_left _ h2j_T0_le
        have hR : (Q : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ (2 * (M : ℝ)) * (2 * (u : ℝ)) := by
          exact_mod_cast hnat
        simpa [Nat.cast_pow] using hR
      exact le_trans hmc hdiv_le
    have hsingle := Finset.single_le_sum hterm_nn hj_mem
    rw [if_pos hu_le_2j] at hsingle
    exact le_trans hmain_le hsingle


end

end BealDigitMR
