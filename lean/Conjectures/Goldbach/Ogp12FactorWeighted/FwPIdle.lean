import Conjectures.Goldbach.Ogp12FactorWeighted.FwPIdleRow
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPCharge

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
open scoped Classical
noncomputable section

lemma fwReject_cond {X θ σ α β G : ℝ} {c q : ℕ} {w : ℤ × ℤ}
    (hw : w ∈ fwDirections X α β) (hq : q ∈ fwReject X θ σ α β G c w) :
    G^4 < tau q ∨ G < tau (rad w) ∨ Badd (G^8) q := by
  rw [fwReject] at hq
  split at hq
  · obtain ⟨hu,hn⟩ := mem_sdiff.mp hq
    by_cases h : Badd (G^8) q
    · exact Or.inr (Or.inr h)
    exact Or.inl (lt_of_not_ge fun he => hn (mem_filter.mpr ⟨hu, he,h⟩))
  next h =>
    exact Or.inr (Or.inl (lt_of_not_ge fun he => h (mem_filter.mpr ⟨hw,he⟩)))

lemma fwIdle_per {X θ σ α β G : ℝ} (hg : 1 ≤ G)
    (r c : ℕ) (η : ℕ → ℂ) (hη : ∀ q, ‖η q‖ ≤ 1) :
    G * (∑ w ∈ fwDirections X α β,
      fwEnergy r w idle (fwGrouped X α (fwReject X θ σ α β G c w) c η (fun _ => id) r w)) ≤
      16 * ∑ n ∈ Icc 1 ⌊X⌋₊ with n % r = c % r, fwCharge G r n := by
  let W := (fwDirections X α β).filter fun w => r ∈ fwReject X θ σ α β G c w
  let S := (W ×ˢ disc X).filter fun t =>
    1 ≤ pairNorm t ∧ pairNorm t ≤ ⌊X⌋₊ ∧ pairNorm t % r = c % r
  let I := (Icc 1 ⌊X⌋₊).filter fun n => n % r = c % r
  have hmap : ∀ t ∈ S, pairNorm t ∈ I := by
    intro t ht
    obtain ⟨_,hp,hu,he⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hu⟩,he⟩
  have h₀ : 0 ≤ G := by linarith
  calc
    _ ≤ G * (∑ w ∈ W, ((window X r c w).card:ℝ)) := by
      unfold W;rw [sum_filter]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun w hw => fwIdle_row r c _ η hη (fwDirection_size hw).1) h₀
    _ = ∑ _t ∈ S, G := by
      unfold S
      conv_rhs => rw [sum_filter,sum_product]
      rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,window]
      rfl
    _ ≤ 16 * ∑ n ∈ I, fwCharge G r n := by
      rw [← sum_fiberwise_of_maps_to hmap (fun _ => G),mul_sum]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hpos,_⟩ := mem_Icc.mp (mem_filter.mp hn).1
      rcases (S.filter fun t => pairNorm t = n).eq_empty_or_nonempty with hem|⟨t,ht⟩
      · rw [hem,sum_empty]; exact mul_nonneg (by norm_num) (fwCharge_nonneg _ _ _)
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      obtain ⟨hw,hq⟩ := mem_filter.mp (mem_product.mp (mem_filter.mp ht).1).1
      have hb : G^4 < tau r ∨ G < tau n ∨ Badd (G^8) r := by
        rcases fwReject_cond hw hq with h|h|h
        · exact Or.inl h
        · have hdiv : rad t.1 ∣ n := ⟨rad t.2,he.symm⟩
          exact Or.inr (Or.inl (h.trans_le (fw_T_mono hpos hdiv)))
        exact Or.inr (Or.inr h)
      rw [sum_const,nsmul_eq_mul,mul_comm]
      have ht' : ((S.filter fun t => pairNorm t = n).card:ℝ) ≤ 16 * tau n^3 := by
        unfold tau; exact_mod_cast pair_bound S hpos
      refine (mul_le_mul_of_nonneg_left ht' h₀).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (fwCharge_bound hg hb) (by norm_num)

theorem fwIdle {X θ σ α β G : ℝ} (hx : 1 ≤ X) (hg : 1 ≤ G) (hreg : Region θ σ)
    (c : ℕ) (η : ℕ → ℂ) (hη : ∀ q, ‖η q‖ ≤ 1) :
    (∑ r ∈ unitModuli X θ (fun _ => c), ∑ w ∈ fwDirections X α β,
      fwEnergy r w idle (fwGrouped X α (fwReject X θ σ α β G c w) c η (fun _ => id) r w)) ≤
      5000*X*(1+Real.log X)^256/G := by
  have hθ := hreg.left
  have hθ' := hreg.right
  have h₀ : 0 < G := by linarith
  obtain ⟨hr,_⟩ := modulus_range (θ := θ) hx (by linarith) (by linarith)
  have hR : (⌊X^θ⌋₊:ℝ)^2 ≤ X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X^θ)) 2).trans ?_
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ X)]
    exact (Real.rpow_le_rpow_of_exponent_le hx
      (by push_cast;linarith : θ * (↑(2:ℕ):ℝ) ≤ 1)).trans_eq (Real.rpow_one X)
  have hsub : unitModuli X θ (fun _ => c) ⊆ Icc 1 ⌊X^θ⌋₊ := filter_subset _ _
  rw [le_div_iff₀ h₀,mul_comm,mul_sum]
  refine (sum_le_sum fun r _ => fwIdle_per (θ := θ) (σ := σ) hg r c η hη).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (fwCharge_sum hg hr hR hsub (fun _ => c))
    (by norm_num : (0:ℝ) ≤ 16)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  have := Real.log_nonneg hx
  gcongr;norm_num

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
