import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMIdealConvolution
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Count

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField Finset
open scoped Classical
noncomputable section
namespace CMGold.NP

variable {K : Type} [Field K] [NumberField K]

theorem card_idealDivisors_mul_le (D E : Ideal (𝓞 K)) :
    (idealDivisors (D * E)).card ≤ (idealDivisors D).card * (idealDivisors E).card := by
  by_cases h : D * E = 0
  · rw [h,idealDivisors_zero,card_empty]; exact Nat.zero_le _
  obtain ⟨hd,he⟩ := mul_ne_zero_iff.mp h
  have hs : idealDivisors (D * E) ⊆
      ((idealDivisors D) ×ˢ (idealDivisors E)).image (fun p => p.1 * p.2) := by
    intro I hi
    obtain ⟨A,B,ha,hb,hab⟩ := exists_dvd_and_dvd_of_dvd_mul ((mem_idealDivisors h).mp hi)
    exact mem_image.mpr ⟨(A,B),mem_product.mpr
      ⟨(mem_idealDivisors hd).mpr ha,(mem_idealDivisors he).mpr hb⟩,hab.symm⟩
  exact (card_le_card hs).trans (card_image_le.trans (le_of_eq (card_product _ _)))

private theorem recip_natural_split {d X : ℕ} (hd : 1 ≤ d) (hl : d ≤ X) :
    (d : ℝ)⁻¹ = ((X:ℝ) + 1)⁻¹ +
      ∑ n ∈ Icc 1 X, if d ≤ n then (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹ else 0 := by
  have he : (Icc 1 X).filter (fun n => d ≤ n) = Icc d X := by
    ext n
    simp only [mem_filter,mem_Icc]
    omega
  rw [← sum_filter,he]
  have h := sum_Icc_sub hl (fun n => -((n:ℝ)⁻¹))
  simp only [Nat.cast_add,Nat.cast_one,neg_sub_neg] at h
  rw [h]
  ring

private theorem recip_natural_step {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹ ∧
    (n:ℝ) * ((n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹) ≤ (n:ℝ)⁻¹ := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have hle : ((n:ℝ)+1)⁻¹ ≤ (n:ℝ)⁻¹ := by
    exact (inv_le_inv₀ (by positivity) h).mpr (by linarith)
  refine ⟨sub_nonneg.mpr hle,le_trans (le_of_eq ?_) hle⟩
  field_simp
  ring

theorem sum_idealBall_inv_le {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ X : ℕ, ((idealBall K X).card : ℝ) ≤ C * X) (X : ℕ) :
    (∑ I ∈ idealBall K X, (Ideal.absNorm I : ℝ)⁻¹) ≤ 2 * C * (1 + Real.log X) := by
  rw [sum_congr (s₂ := idealBall K X) rfl (fun I hI =>
    recip_natural_split (absNorm_pos (mem_idealBall.mp hI).1) (mem_idealBall.mp hI).2),
    sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  have head_le : ((idealBall K X).card : ℝ) * ((X:ℝ)+1)⁻¹ ≤ C := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact (hb X).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  have tail_le :
      (∑ n ∈ Icc 1 X, ∑ I ∈ idealBall K X,
          if Ideal.absNorm I ≤ n then (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹ else 0)
        ≤ C * (1 + Real.log X) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log X) hC)
    rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
    refine sum_le_sum fun n hn => ?_
    have he : (idealBall K X).filter (fun I => Ideal.absNorm I ≤ n) = idealBall K n := by
      ext I
      simp only [mem_filter,mem_idealBall]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (mem_Icc.mp hn).2⟩,h.2⟩⟩
    rw [← sum_filter,he,sum_const,nsmul_eq_mul,Rat.cast_inv,Rat.cast_natCast]
    obtain ⟨hp,hl⟩ := recip_natural_step (mem_Icc.mp hn).1
    refine (mul_le_mul_of_nonneg_right (hb n) hp).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hC
  refine (add_le_add head_le tail_le).trans ?_
  nlinarith [Real.log_natCast_nonneg X]

private def idealHarmonic (K : Type) [Field K] [NumberField K] (X : ℕ) : ℝ :=
  ∑ I ∈ idealBall K X, (Ideal.absNorm I : ℝ)⁻¹

private theorem idealHarmonic_nonneg (X : ℕ) : 0 ≤ idealHarmonic K X :=
  sum_nonneg fun _ _ => by positivity

private theorem idealHarmonic_mono {X Y : ℕ} (h : X ≤ Y) :
    idealHarmonic K X ≤ idealHarmonic K Y := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro I hi
  obtain ⟨hn,hl⟩ := mem_idealBall.mp hi
  exact mem_idealBall.mpr ⟨hn,hl.trans h⟩

private theorem sum_tau_le {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ X : ℕ, ((idealBall K X).card : ℝ) ≤ C * X) (X : ℕ) :
    (∑ I ∈ idealBall K X, ((idealDivisors I).card : ℝ)) ≤ C * X * idealHarmonic K X := by
  have he := sum_idealBall_divisors (K := K) X (fun _ _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [he,idealHarmonic,mul_sum]
  refine sum_le_sum fun D _ => ?_
  refine (hb _).trans ?_
  rw [mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left Nat.cast_div_le hC

private theorem sum_tau_inv_le (X : ℕ) :
    (∑ I ∈ idealBall K X, ((idealDivisors I).card : ℝ) * (Ideal.absNorm I : ℝ)⁻¹) ≤
    idealHarmonic K X ^ 2 := by
  have he := sum_idealBall_divisors (K := K) X
    (fun D E => (Ideal.absNorm (D * E) : ℝ)⁻¹)
  calc
    _ = ∑ I ∈ idealBall K X, ∑ D ∈ idealDivisors I, (Ideal.absNorm (D * idealDiv I D) : ℝ)⁻¹ := by
      refine sum_congr rfl fun I hi => ?_
      have hne := (mem_idealBall.mp hi).1
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun D hd => ?_
      rw [mul_idealDiv ((mem_idealDivisors hne).mp hd)]
    _ ≤ _ := by
      rw [he,sq]
      conv_rhs => lhs; unfold idealHarmonic
      rw [sum_mul]
      refine sum_le_sum fun D _ => ?_
      simp only [map_mul,Nat.cast_mul,mul_inv,← mul_sum]
      exact mul_le_mul_of_nonneg_left (idealHarmonic_mono (Nat.div_le_self _ _)) (by positivity)

private theorem sum_tau_sq_le {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ X : ℕ, ((idealBall K X).card : ℝ) ≤ C * X) (X : ℕ) :
    (∑ I ∈ idealBall K X, ((idealDivisors I).card : ℝ)^2) ≤
    C * X * idealHarmonic K X ^ 3 := by
  have hh := idealHarmonic_nonneg (K:=K) X
  calc
    _ ≤ ∑ I ∈ idealBall K X, ∑ D ∈ idealDivisors I,
        ((idealDivisors D).card:ℝ) * (idealDivisors (idealDiv I D)).card := by
      refine sum_le_sum fun I hi => ?_
      have hn := (mem_idealBall.mp hi).1
      rw [sq,← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun D hd => ?_
      have h := card_idealDivisors_mul_le D (idealDiv I D)
      rw [mul_idealDiv ((mem_idealDivisors hn).mp hd)] at h
      exact_mod_cast h
    _ ≤ (C * X * idealHarmonic K X) *
        (∑ D ∈ idealBall K X, ((idealDivisors D).card:ℝ) * (Ideal.absNorm D:ℝ)⁻¹) := by
      rw [sum_idealBall_divisors X (fun D E =>
        ((idealDivisors D).card : ℝ) * ((idealDivisors E).card:ℝ)),mul_sum]
      refine sum_le_sum fun D _ => ?_
      rw [← mul_sum]
      have hmon := idealHarmonic_mono (K:=K) (Nat.div_le_self X (Ideal.absNorm D))
      have hdiv : ((X / Ideal.absNorm D : ℕ):ℝ) ≤ (X:ℝ) * (Ideal.absNorm D:ℝ)⁻¹ := by
        rw [← div_eq_mul_inv]; exact Nat.cast_div_le
      refine (mul_le_mul_of_nonneg_left (sum_tau_le hC hb _) (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left hdiv hC) hmon (idealHarmonic_nonneg _) (by positivity))
        (by positivity)).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (sum_tau_inv_le X) (by positivity)).trans ?_
      exact le_of_eq (by ring)

theorem sum_idealDivisors_card_sq_le (K : Type) [Field K] [NumberField K]
    :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
    (∑ I ∈ idealBall K X, ((idealDivisors I).card:ℝ)^2) ≤ C * X * (1+Real.log X)^3 := by
  obtain ⟨C,hC,hb⟩ := card_idealBall_le K
  have hc : 0 < C := by linarith
  refine ⟨C * (2 * C)^3, by positivity, fun X => ?_⟩
  refine (sum_tau_sq_le hc.le hb X).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (idealHarmonic_nonneg X)
    (sum_idealBall_inv_le hc.le hb X) 3) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end CMGold.NP
end
