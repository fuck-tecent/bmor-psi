import Conjectures.Goldbach.Ogp12FactorWeighted.FwEndpoint
import Conjectures.Goldbach.Ogp12FiWeighted.Discard

/- Group weighted error terms by the least common multiple and apply the
   debit estimate of Ogp12FiWeighted.Discard at the squared modulus cutoff. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
noncomputable section

variable {X θ σ G : ℝ} {Q : Finset ℕ} {c : ℕ}

def fwPairLcm (z : ℕ × ℕ) := z.1.lcm z.2

lemma fw_lcm_pullback (hg : 1 ≤ G) (hQ : ∀ q ∈ Q, 1 ≤ q) (ht : ∀ q ∈ Q, tau q ≤ G^4)
    (g : ℕ → ℝ) (hn : ∀ u, 0 ≤ g u) :
    (∑ q ∈ Q, ∑ t ∈ Q, g (q.lcm t)) ≤ G^16 * ∑ u ∈ (Q ×ˢ Q).image fwPairLcm, g u := by
  let P := Q ×ˢ Q
  have hm : ∀ z ∈ P, fwPairLcm z ∈ P.image fwPairLcm := fun _ => mem_image_of_mem _
  have hcard (u) (hu : u ∈ P.image fwPairLcm) :
      ((P.filter fun z => fwPairLcm z = u).card : ℝ) ≤ G^16 := by
    obtain ⟨⟨q,t⟩,hqt,rfl⟩ := mem_image.mp hu
    obtain ⟨hq,ht'⟩ := mem_product.mp hqt
    let u := q.lcm t
    have hp : 0 < q*t := Nat.mul_pos (hQ q hq) (hQ t ht')
    have hd : u ∣ q*t := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    have hp' : 0 < u := Nat.pos_of_dvd_of_pos hd hp
    have hs : (P.filter fun z => fwPairLcm z = u) ⊆ u.divisors ×ˢ u.divisors := by
      intro z hz
      have he : z.1.lcm z.2 = u := (mem_filter.mp hz).2
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_left _ _,hp'.ne'⟩,
        Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_right _ _,hp'.ne'⟩⟩
    have hu : tau u ≤ G^4*G^4 :=
      (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hp.ne' hd))).trans
        ((tau_submul q t).trans (mul_le_mul (ht q hq) (ht t ht') (by unfold tau;positivity)
          (by positivity)))
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [card_product,Nat.cast_mul]
    change tau u*tau u ≤ _
    exact (mul_le_mul hu hu (by unfold tau;positivity) (by positivity)).trans_eq (by ring)
  rw [← sum_product' Q Q (fun q t => g (q.lcm t))]
  change ∑ z ∈ P, g (fwPairLcm z) ≤ _
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_le_sum fun u hu => ?_
  calc
    _ = ∑ _z ∈ P with fwPairLcm _z = u, g u := by
      refine sum_congr rfl fun z hz => congrArg g (mem_filter.mp hz).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard u hu) (hn _)

set_option maxRecDepth 4096 in
lemma fw_lcm_debit (W : Finset (ℤ × ℤ)) (hg : 1 ≤ G) (hx : (G^24)^8 ≤ X)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/4) (hq : Q ⊆ moduli X θ) (c : ℕ) :
    (∑ u ∈ (Q ×ˢ Q).image fwPairLcm, ∑ w ∈ W, ((dropped X (G^24) u c w).card:ℝ)) ≤
      144*X*(1+Real.log X)^256/G^24 := by
  have hg' : 1 ≤ G^24 := one_le_pow₀ hg
  have hx' := (one_le_pow₀ hg').trans hx
  let R := ⌊X^θ⌋₊
  have hr : 1 ≤ R := (modulus_range hx' hθ (by linarith)).1
  have hR : ((R^2:ℕ):ℝ)^2 ≤ X := by
    rw [Nat.cast_pow,← pow_mul]
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X^θ)) _).trans ?_
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ X)]
    refine (Real.rpow_le_rpow_of_exponent_le hx' ?_).trans_eq (Real.rpow_one X)
    push_cast
    linarith
  have hs : (Q ×ˢ Q).image fwPairLcm ⊆ Icc 1 (R^2) := by
    intro u hu
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hu
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨ha',ha''⟩ := mem_Icc.mp (hq ha)
    obtain ⟨hb',hb''⟩ := mem_Icc.mp (hq hb)
    have hd : a.lcm b ∣ a*b := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    have hp : 0 < a*b := Nat.mul_pos ha' hb'
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hp,
      (Nat.le_of_dvd hp hd).trans (by rw [sq];exact Nat.mul_le_mul ha'' hb'')⟩
  refine (sum_le_sum fun q _ => dropped_per_modulus (X:=X) (by positivity : 0 < G^24) q c W).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (debit_sum hg' hx (one_le_pow₀ hr) hR hs (fun _ => c)) (by norm_num : (0:ℝ) ≤ 16)).trans_eq
      (by rw [← mul_div_assoc,← mul_assoc,← mul_assoc,show (16:ℝ)*9=144 by norm_num])

set_option maxRecDepth 4096 in
theorem fw_lcm_total (W : Finset (ℤ × ℤ)) (hg : 1 ≤ G) (hx : (G^24)^8 ≤ X)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/4) (hQ : Q ⊆ fwUnits X θ σ c)
    (ht : ∀ q ∈ Q, tau q ≤ G^4) :
    (∑ q ∈ Q, ∑ t ∈ Q, ∑ w ∈ W, ((dropped X (G^24) (q.lcm t) c w).card:ℝ)) ≤
      144*X*(1+Real.log X)^256/G^8 := by
  have hx' : 1 ≤ X := (one_le_pow₀ (one_le_pow₀ hg)).trans hx
  have hq : Q ⊆ moduli X θ := fun q h => fw_all hx' (mem_filter.mp (hQ h)).1
  refine (fw_lcm_pullback hg (fun q h => (mem_Icc.mp (hq h)).1) ht
    (fun u => ∑ w ∈ W, ((dropped X (G^24) u c w).card:ℝ))
    (fun _ => sum_nonneg fun _ _ => by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_left (fw_lcm_debit W hg hx hθ hθ' hq c) (by positivity)).trans_eq
    (by field_simp)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
