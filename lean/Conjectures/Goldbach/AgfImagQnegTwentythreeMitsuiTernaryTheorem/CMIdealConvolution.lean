import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMArithmetic

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField Finset
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

variable {I D E : Ideal (𝓞 K)} {M : Type*} [AddCommMonoid M]

theorem sum_idealLayer_divisors (F : Ideal (𝓞 K) → Ideal (𝓞 K) → M) (n : ℕ) :
    (∑ q ∈ n.divisorsAntidiagonal, ∑ e ∈ idealLayer K q.1 ×ˢ idealLayer K q.2, F e.1 e.2) =
    ∑ I ∈ idealLayer K n, ∑ D ∈ idealDivisors I, F D (idealDiv I D) := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2.1 * p.2.2,p.2.1⟩)
    (fun p _ => ⟨(Ideal.absNorm p.2, Ideal.absNorm (idealDiv p.1 p.2)), p.2, idealDiv p.1 p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨u,v⟩,D,E⟩ h
    simp only [mem_sigma,Nat.mem_divisorsAntidiagonal,mem_product,mem_idealLayer] at h
    obtain ⟨⟨huv,_⟩,⟨hd,hdm⟩,he,hem⟩ := h
    have hn := mul_ne_zero hd he
    exact mem_sigma.mpr ⟨mem_idealLayer.mpr ⟨hn,by rw [map_mul,hdm,hem,huv]⟩,
      (mem_idealDivisors hn).mpr (dvd_mul_right _ _)⟩
  · rintro ⟨I,D⟩ h
    obtain ⟨⟨hi,rfl⟩,hd⟩ := (show (I ≠ 0 ∧ Ideal.absNorm I = n) ∧ D ∈ idealDivisors I by
      simpa only [mem_sigma,mem_idealLayer] using h)
    rw [mem_idealDivisors hi] at hd
    exact mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨by rw [← map_mul,mul_idealDiv hd],(absNorm_pos hi).ne'⟩,
      mem_product.mpr ⟨mem_idealLayer.mpr ⟨ne_zero_of_dvd_ne_zero hi hd,rfl⟩,
        mem_idealLayer.mpr ⟨idealDiv_ne_zero hi hd,rfl⟩⟩⟩
  · rintro ⟨⟨u,v⟩,D,E⟩ h
    simp only [mem_sigma,mem_product,mem_idealLayer] at h
    obtain ⟨_,⟨hd,rfl⟩,_,rfl⟩ := h
    simp only [idealDiv_mul_right hd]
  · rintro ⟨I,D⟩ h
    simp only [mem_sigma,mem_idealLayer] at h
    simp only [mul_idealDiv ((mem_idealDivisors h.1.1).mp h.2)]
  · rintro ⟨q,D,E⟩ h
    simp only [mem_sigma,mem_product,mem_idealLayer] at h
    simp only [idealDiv_mul_right h.2.1.1]

theorem idealLayer_conv (f g : Ideal (𝓞 K) → ℂ) (n : ℕ) :
    LSeries.convolution (fun m => ∑ I ∈ idealLayer K m, f I)
      (fun m => ∑ I ∈ idealLayer K m, g I) n =
    ∑ I ∈ idealLayer K n, ∑ D ∈ idealDivisors I, f D * g (idealDiv I D) := by
  rw [LSeries.convolution_def,← sum_idealLayer_divisors (fun D E => f D * g E)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_mul_sum,sum_product' _ _ (fun D E => f D * g E)]

theorem sum_idealDivisors_swap (hI : I ≠ 0) (F : Ideal (𝓞 K) → Ideal (𝓞 K) → M) :
    (∑ D ∈ idealDivisors I, F D (idealDiv I D)) =
    ∑ E ∈ idealDivisors I, F (idealDiv I E) E := by
  have hm : ∀ D ∈ idealDivisors I, idealDiv I D ∈ idealDivisors I := by
    simp only [mem_idealDivisors hI]
    exact fun _ => idealDiv_dvd
  have hi : ∀ D ∈ idealDivisors I, idealDiv I (idealDiv I D) = D := by
    simp only [mem_idealDivisors hI]
    exact fun _ => idealDiv_idealDiv hI
  exact sum_bij' (fun D _ => idealDiv I D) (fun D _ => idealDiv I D) hm hm hi hi
    (fun D hD => by rw [hi D hD])

theorem dvd_idealDiv_iff (hI : I ≠ 0) (hd : D ∣ I) :
    E ∣ idealDiv I D ↔ D * E ∣ I := by
  rw [← mul_dvd_mul_iff_left (ne_zero_of_dvd_ne_zero hI hd),mul_idealDiv hd]

theorem sum_idealDivisors_pair (hI : I ≠ 0) (F : Ideal (𝓞 K) → Ideal (𝓞 K) → M) :
    (∑ D ∈ idealDivisors I, ∑ E ∈ idealDivisors (idealDiv I D), F D E) =
    ∑ J ∈ idealDivisors I, ∑ D ∈ idealDivisors J, F D (idealDiv J D) := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1 * p.2,p.1⟩)
    (fun p _ => ⟨p.2,idealDiv p.1 p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨D,E⟩ h
    simp only [mem_sigma,mem_idealDivisors hI] at h
    obtain ⟨hd,he⟩ := h
    rw [mem_idealDivisors (idealDiv_ne_zero hI hd),dvd_idealDiv_iff hI hd] at he
    exact mem_sigma.mpr ⟨(mem_idealDivisors hI).mpr he,
      (mem_idealDivisors (ne_zero_of_dvd_ne_zero hI he)).mpr (dvd_mul_right _ _)⟩
  · rintro ⟨J,D⟩ h
    simp only [mem_sigma,mem_idealDivisors hI] at h
    obtain ⟨hj,hd⟩ := h
    rw [mem_idealDivisors (ne_zero_of_dvd_ne_zero hI hj)] at hd
    have hd' := hd.trans hj
    exact mem_sigma.mpr ⟨(mem_idealDivisors hI).mpr hd',
      (mem_idealDivisors (idealDiv_ne_zero hI hd')).mpr ((dvd_idealDiv_iff hI hd').mpr
        (by rw [mul_idealDiv hd]; exact hj))⟩
  · rintro ⟨D,E⟩ h
    simp only [mem_sigma,mem_idealDivisors hI] at h
    simp only [idealDiv_mul_right (ne_zero_of_dvd_ne_zero hI h.1)]
  · rintro ⟨J,D⟩ h
    simp only [mem_sigma,mem_idealDivisors hI] at h
    simp only [mul_idealDiv ((mem_idealDivisors (ne_zero_of_dvd_ne_zero hI h.1)).mp h.2)]
  · rintro ⟨D,E⟩ h
    simp only [mem_sigma,mem_idealDivisors hI] at h
    simp only [idealDiv_mul_right (ne_zero_of_dvd_ne_zero hI h.1)]

theorem sum_idealDivisors_pair_swap (hI : I ≠ 0) (F : Ideal (𝓞 K) → Ideal (𝓞 K) → M) :
    (∑ D ∈ idealDivisors I, ∑ E ∈ idealDivisors (idealDiv I D), F D E) =
    ∑ E ∈ idealDivisors I, ∑ D ∈ idealDivisors (idealDiv I E), F D E := by
  rw [sum_idealDivisors_pair hI F,sum_idealDivisors_pair hI (fun E D => F D E)]
  refine sum_congr rfl fun J hJ => ?_
  exact sum_idealDivisors_swap (ne_zero_of_dvd_ne_zero hI ((mem_idealDivisors hI).mp hJ)) F

theorem sum_idealBall_divisors (X : ℕ) (F : Ideal (𝓞 K) → Ideal (𝓞 K) → M) :
    (∑ I ∈ idealBall K X, ∑ D ∈ idealDivisors I, F D (idealDiv I D)) =
    ∑ D ∈ idealBall K X, ∑ E ∈ idealBall K (X / Ideal.absNorm D), F D E := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2,idealDiv p.1 p.2⟩)
    (fun p _ => ⟨p.1 * p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I,D⟩ h
    simp only [mem_sigma,mem_idealBall] at h
    obtain ⟨⟨hi,hl⟩,hd⟩ := h
    rw [mem_idealDivisors hi] at hd
    have hn := ne_zero_of_dvd_ne_zero hi hd
    exact mem_sigma.mpr ⟨mem_idealBall.mpr ⟨hn,(absNorm_le_of_dvd hi hd).trans hl⟩,
      mem_idealBall.mpr ⟨idealDiv_ne_zero hi hd, (Nat.le_div_iff_mul_le (absNorm_pos hn)).mpr
        (by rw [mul_comm, ← map_mul,mul_idealDiv hd]; exact hl)⟩⟩
  · rintro ⟨D,E⟩ h
    simp only [mem_sigma,mem_idealBall] at h
    obtain ⟨⟨hd,_⟩,he,hl⟩ := h
    have hn := mul_ne_zero hd he
    exact mem_sigma.mpr ⟨mem_idealBall.mpr ⟨hn,by
      rw [map_mul,mul_comm]
      exact (Nat.le_div_iff_mul_le (absNorm_pos hd)).mp hl⟩,
      (mem_idealDivisors hn).mpr (dvd_mul_right _ _)⟩
  · rintro ⟨I,D⟩ h
    simp only [mem_sigma,mem_idealBall] at h
    simp only [mul_idealDiv ((mem_idealDivisors h.1.1).mp h.2)]
  · rintro ⟨D,E⟩ h
    simp only [mem_sigma,mem_idealBall] at h
    simp only [idealDiv_mul_right h.1.1]
  · exact fun _ _ => rfl

end CMGold
end
