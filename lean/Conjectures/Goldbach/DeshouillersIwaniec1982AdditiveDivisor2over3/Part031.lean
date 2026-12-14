import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part030

section
namespace DiAdditiveResearch.Arithmetic
open Set Real HeathBrown1979
noncomputable section

theorem radial_grid_log_budget {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (M : ℝ), 1 ≤ M → (N:ℝ) ≤ 20*M →
      ((radialGrid N).card:ℝ) ≤ C*(M^ν)^2 := by
  let D := (21:ℝ)^ν/(ν*Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨(D+2)^2,by positivity,?_⟩
  intro N M hM hN
  let k := Nat.log 2 N
  have hm0 := zero_lt_one.trans_le hM
  have ht : (1:ℝ) ≤ M^ν := Real.one_le_rpow hM hν.le
  have hp : (2:ℝ)^k ≤ (N:ℝ)+1 := by exact_mod_cast Nat.pow_log_le_add_one 2 N
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^k) hp
  rw [Real.log_pow] at hl
  have h1 := Real.log_le_rpow_div (show 0 ≤ (N:ℝ)+1 by positivity) hν
  have h2 := Real.rpow_le_rpow (by positivity : 0 ≤ (N:ℝ)+1) (show (N:ℝ)+1 ≤ 21*M by linarith) hν.le
  rw [Real.mul_rpow (by norm_num) hm0.le] at h2
  have h3 : (k:ℝ)*Real.log 2 ≤ (21:ℝ)^ν*M^ν/ν := hl.trans (h1.trans (div_le_div_of_nonneg_right h2 hν.le))
  have h4 : (k:ℝ) ≤ D*M^ν := by
    change _ ≤ (21:ℝ)^ν/(ν*Real.log 2)*M^ν
    rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hν hlog)]
    nlinarith only [(le_div_iff₀ hν).mp h3]
  have h5 : (k:ℝ)+2 ≤ (D+2)*M^ν := by nlinarith only [h4,ht]
  have eq : ((radialGrid N).card:ℝ) = ((k:ℝ)+2)^2 := by
    simp only [radialGrid,radialScales,Finset.card_product,Finset.card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,k,pow_two]
  rw [eq,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h5 2
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979
noncomputable section

theorem all_small_boxes {ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ 1/300) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (h g : ℕ) (M : ℝ),
      0 < g → g ∣ h → 1 ≤ h → 1 ≤ M → (h:ℝ) ≤ M →
      let N := weilDivisorLimit M h g
      let S := radialGrid N
      let T := M^ν
      ∀ (H : ℕ × ℕ → ℝ) (K : ℕ × ℕ → Finset ℤ) (L : ℕ × ℕ → ℤ → Finset ℤ),
        (∀ s ∈ S, K s ⊆ boxFrequencies (H s)) →
        (∀ s ∈ S, ∀ k ∈ K s, (L s k).Nonempty) →
        (∀ s ∈ S, ∀ k ∈ K s, ∀ l ∈ L s k, l ≠ 0 ∧ boxOscillation M (2^s.1) (2^s.2) g k l ≤ T) →
        ‖∑ s ∈ S, ∑ k ∈ K s, (2*(Real.pi:ℂ)*I*k)⁻¹ * ∑ l ∈ L s k, frequencyBlock W h g s.1 N M (2^s.2) k l‖ ≤
        D*(g:ℝ)^8*((h/g:ℕ):ℝ)^3*M^(2/3:ℝ)*
          ∫ x in (M/2)..(4*M), ‖deriv W x‖ + ‖W x‖/x := by
  obtain ⟨C,hC,Hblock⟩ := summed_small_box (by norm_num : (0:ℝ) < 1/30)
  obtain ⟨G,hG,Hgrid⟩ := radial_grid_log_budget hν
  let B := 2*(401:ℝ)^2*40000^3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨225*G*C*B,by positivity,?_⟩
  intro W hW h g M hg hd hh hM hh' N S T H K L hK hne hS
  have hm0 := zero_lt_one.trans_le hM
  have ht : 1 ≤ T := Real.one_le_rpow hM hν.le
  let V := ∫ x in (M/2)..(4*M), ‖deriv W x‖ + ‖W x‖/x
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg (by linarith)
    (fun x hx => add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (by linarith [hx.1])))
  by_cases hn : 1 ≤ N
  · have hN2 : (N:ℝ)^2 ≤ 20*M := (divisor_range_cost hM hh' hg).1
    have hnR : (1:ℝ) ≤ N := by exact_mod_cast hn
    have hN : (N:ℝ) ≤ 20*M := by nlinarith [sq_nonneg ((N:ℝ)-1)]
    have hc : (S.card:ℝ) ≤ G*T^2 := Hgrid N M hM hN
    let Y := C*(B*(g:ℝ)^8*((h/g:ℕ):ℝ)^3)*V
    have hY : 0 ≤ Y := by dsimp only [Y]; positivity
    let E := Y*(225*M^(2/3:ℝ))/T^2
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    have bound (s : ℕ × ℕ) (hs : s ∈ S) :
        ‖∑ k ∈ K s, (2*(Real.pi:ℂ)*I*k)⁻¹*∑ l ∈ L s k, frequencyBlock W h g s.1 N M (2^s.2) k l‖ ≤ E := by
      have hb := Hblock W hW h g s.1 s.2 N M (H s) T hg hd hh hn hM hh' ht hs (K s) (L s) (hK s hs) (hne s hs) (hS s hs)
      have he := weak_exponent_budget hM hν' (R:=(2:ℝ)^s.2) (X:=(N:ℝ)) (T:=T) (by positivity) (by positivity)
        (actual_box_scales hM hh' hg hs).2.1 (by linarith) rfl
      apply hb.trans
      apply (le_div_iff₀ (by positivity : 0 < T^2)).mpr
      exact (show _ = Y*((2:ℝ)^s.2*(N:ℝ)^(1/6+1/30:ℝ)*T^15) by dsimp only [Y,B,V]; ring).le.trans
        (mul_le_mul_of_nonneg_left he hY)
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum bound).trans
    simp only [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc hE).trans_eq ?_
    dsimp only [E,Y,V]
    field_simp [show T ≠ 0 by linarith] <;> ring
  · have z : N = 0 := by omega
    have hz (i : ℕ) (k l : ℤ) (r : ℝ) : frequencyBlock W h g i N M r k l = 0 := by simp [frequencyBlock,z]
    simp only [hz,Finset.sum_const_zero,mul_zero,norm_zero]
    change 0 ≤ _*V
    positivity
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979
noncomputable section
open Classical in
def modePortion (W : ℝ → ℂ) (h : ℕ) (M Δ η : ℝ) (P : ℕ → ℕ × ℕ → ℤ → ℤ → Prop) : ℂ :=
  4*∑ g ∈ h.divisors, ∑ s ∈ radialGrid (weilDivisorLimit M h g), ∑ k ∈ boxFrequencies (gridCutoff M Δ η g s),
    (2*(Real.pi:ℂ)*I*k)⁻¹ * ∑ l ∈ (Finset.Icc (-⌊transverseCutoff M η (2^s.2) g s.1 k⌋)
      ⌊transverseCutoff M η (2^s.2) g s.1 k⌋).filter (P g s k),
      frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l

def weakMode (M T : ℝ) (g : ℕ) (s : ℕ × ℕ) (k l : ℤ) :=
  l ≠ 0 ∧ boxOscillation M (2^s.1) (2^s.2) g k l ≤ T

theorem modePortion_all (W : ℝ → ℂ) (hW : ContDiff ℝ 2 W) (h : ℕ) {M : ℝ} (hM : 0 < M) (Δ η : ℝ) :
    modePortion W h M Δ η (fun _ _ _ _ => True) = finiteDualBoxSum h M Δ η W := by
  rw [finite_dual_frequency_blocks W hW h hM Δ η]
  simp [modePortion]

theorem modePortion_split (W : ℝ → ℂ) (h : ℕ) (M Δ η : ℝ) (P Q : ℕ → ℕ × ℕ → ℤ → ℤ → Prop) :
    modePortion W h M Δ η P = modePortion W h M Δ η (fun g s k l => P g s k l ∧ Q g s k l) +
      modePortion W h M Δ η (fun g s k l => P g s k l ∧ ¬Q g s k l) := by
  classical
  unfold modePortion
  rw [← mul_add,← Finset.sum_add_distrib]
  apply congrArg (fun z : ℂ => 4*z)
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_add]
  apply congrArg (fun z : ℂ => _*z)
  let F (l : ℤ) := frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l
  let S := (Finset.Icc (-⌊transverseCutoff M η (2^s.2) g s.1 k⌋) ⌊transverseCutoff M η (2^s.2) g s.1 k⌋).filter (P g s k)
  have H := Finset.sum_filter_add_sum_filter_not S (Q g s k) F
  simpa only [S,Finset.filter_filter,F] using H.symm

theorem true_weak_portion {ν : ℝ} (hn : 0 < ν) (hn' : ν ≤ 1/300) :
    ∀ h : ℕ, 1 ≤ h → ∃ D : ℝ, 0 ≤ D ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W → ∀ (M Δ η : ℝ),
      1 ≤ M → (h:ℝ) ≤ M →
      ‖modePortion W h M Δ η (weakMode M (M^ν))‖ ≤
        D*M^(2/3:ℝ)*(∫ x in (M/2)..(4*M), ‖deriv W x‖+‖W x‖/x) := by
  classical
  obtain ⟨C,hC,H⟩ := all_small_boxes hn hn'
  intro h hh
  let b (g : ℕ) := C*(g:ℝ)^8*((h/g:ℕ):ℝ)^3
  refine ⟨4*∑ g ∈ h.divisors,b g,by dsimp only [b]; positivity,?_⟩
  intro W hW M Δ η hM hhM
  let V := ∫ x in (M/2)..(4*M), ‖deriv W x‖+‖W x‖/x
  let L (g : ℕ) (s : ℕ × ℕ) (k : ℤ) := (Finset.Icc (-⌊transverseCutoff M η (2^s.2) g s.1 k⌋)
      ⌊transverseCutoff M η (2^s.2) g s.1 k⌋).filter (weakMode M (M^ν) g s k)
  let K (g : ℕ) (s : ℕ × ℕ) := (boxFrequencies (gridCutoff M Δ η g s)).filter (fun k => (L g s k).Nonempty)
  let term (g : ℕ) (s : ℕ × ℕ) (k : ℤ) := (2*(Real.pi:ℂ)*I*k)⁻¹ * ∑ l ∈ L g s k,
    frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l
  have eq (g : ℕ) (s : ℕ × ℕ) : ∑ k ∈ boxFrequencies (gridCutoff M Δ η g s), term g s k = ∑ k ∈ K g s, term g s k := by
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro k hk he
    have hempty : L g s k = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hz => he (Finset.mem_filter.mpr ⟨hk,hz⟩))
    simp [term,hempty]
  have row (g : ℕ) (hg : g ∈ h.divisors) :
      ‖∑ s ∈ radialGrid (weilDivisorLimit M h g), ∑ k ∈ boxFrequencies (gridCutoff M Δ η g s), term g s k‖ ≤ b g*M^(2/3:ℝ)*V := by
    simp_rw [eq]
    apply H W hW h g M (Nat.pos_of_mem_divisors hg) (Nat.dvd_of_mem_divisors hg) hh hM hhM (gridCutoff M Δ η g) (K g) (L g)
    · exact fun _ _ => Finset.filter_subset .. 
    · exact fun _ _ _ hk => (Finset.mem_filter.mp hk).2
    · exact fun _ _ _ _ _ hl => (Finset.mem_filter.mp hl).2
  change ‖(4:ℂ)*∑ g ∈ h.divisors, ∑ s ∈ _, ∑ k ∈ _, term g s k‖ ≤ _
  rw [norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum row)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_mul]
  dsimp only [V];ring
end
end DiAdditiveResearch.Arithmetic
end
