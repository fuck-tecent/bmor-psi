import Conjectures.Goldbach.Anon16Fermat5p41.Part1Field

noncomputable section
namespace Fermat541.D41
open NumberField
theorem scale_term (i j : ℕ) (h : 23*41 ≤ j*41 + 23*i) :
    (5:𝓞 K)^23 ∣ 5^j*lambda^i := by
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd,
    ← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 41 ≠ 0),
    Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm i,pow_mul lambda,lambda_pow,mul_pow,
    ←pow_mul,mul_left_comm,←pow_add]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _


def BasisGap (r : ℕ) : Prop :=
  ∃ u : (𝓞 K)ˣ, ∀ {D : Type} [CommRing D] (φ : 𝓞 K →+* D),
    Prime (φ lambda) → IsUnit (5:D) → Gap (φ lambda) r (φ u.val)

theorem scaled_row {r : ℕ} (d a c x t k : 𝓞 K)
    (ha : (5:𝓞 K)^23 ∣ a) (hc : (5:𝓞 K)^23 ∣ c)
    (hinv : a*c=5^46)
    (hg : 5^69*d*a=x^2+lambda^(2*r+1)*(1+2*k+lambda*t)) :
    ∃ u : (𝓞 K)ˣ, ∀ {D : Type} [CommRing D] (φ : 𝓞 K →+* D),
      Prime (φ lambda) → IsUnit (5:D) → Gap (φ lambda) r (φ d * φ u.val) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨w,hw⟩ := hc
  have hi : u*w=1 := by
    apply mul_left_cancel₀ (by norm_num : (5:𝓞 K)^46 ≠ 0)
    rw [hu,hw] at hinv
    linear_combination hinv
  refine ⟨⟨u,w,hi,by rw [mul_comm,hi]⟩,?_⟩
  intro D inst φ hp h5
  change Gap (φ lambda) r (φ d * φ u)
  have hd : φ lambda ∣ (2:D) := by
    apply (h5.pow 23).dvd_mul_right.mp
    rw [←show φ lambda ^ 41 = 2 * 5^23 by rw [←map_pow,lambda_pow,map_mul,map_pow,map_ofNat,map_ofNat]]
    exact dvd_pow_self _ (by decide)
  have hh : Gap (φ lambda) r (φ d * φ u * ((5:D)^46)^2) := by
    refine ⟨φ x,1+2*φ k+φ lambda*φ t,?_,?_⟩
    · have he := congrArg φ hg
      rw [hu] at he
      simp only [map_mul,map_pow,map_add,map_one,map_ofNat] at he
      linear_combination he
    · intro h
      apply hp.not_isUnit
      apply isUnit_of_dvd_one
      have h' := dvd_sub h (dvd_mul_right (φ lambda) (φ t))
      rw [add_sub_cancel_right] at h'
      simpa only [add_sub_cancel_right] using dvd_sub h' (dvd_mul_of_dvd_left hd (φ k))
  obtain ⟨v,hv⟩ := (h5.pow 46).exists_right_inv
  have hn : ¬φ lambda ∣ v := fun h =>
    hp.not_isUnit (isUnit_of_dvd_one (hv ▸ dvd_mul_of_dvd_right h ((5:D)^46)))
  have H := hh.mul_square hp hn
  rwa [mul_assoc,←mul_pow,hv,one_pow,mul_one] at H


theorem from_row {r : ℕ} (a c x t k : 𝓞 K)
    (ha : (5:𝓞 K)^23 ∣ a) (hc : (5:𝓞 K)^23 ∣ c)
    (hinv : a*c=5^46)
    (hg : 5^69*a=x^2+lambda^(2*r+1)*(1+2*k+lambda*t)) : BasisGap r := by
  obtain ⟨u,hu⟩ := scaled_row (r:=r) 1 a c x t k ha hc hinv (by rw [mul_one]; exact hg)
  refine ⟨u,fun φ hp h5 => ?_⟩
  simpa only [map_one,one_mul] using hu φ hp h5

theorem row20 : BasisGap 20 := by
  refine ⟨-1,?_⟩
  intro D inst φ hp h5
  obtain ⟨v,hv⟩ := (h5.pow 23).exists_right_inv
  change Gap (φ lambda) 20 (φ (-1))
  refine ⟨1, -v, ?_, ?_⟩
  · rw [show 2*20+1=41 by decide,← map_pow,lambda_pow,map_mul,map_pow,
      map_ofNat,map_ofNat,map_neg,map_one,mul_neg,mul_assoc,hv]
    ring
  · rw [dvd_neg]
    intro hd
    exact hp.not_isUnit (isUnit_of_dvd_one (hv ▸ dvd_mul_of_dvd_right hd ((5:D)^23)))

end Fermat541.D41
end
