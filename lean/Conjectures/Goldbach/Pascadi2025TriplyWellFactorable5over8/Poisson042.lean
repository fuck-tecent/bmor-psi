import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Poisson040
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Center041

-- Fixed-residue adaptation of PoissonBudget, PoissonReduce.
section SourcePoissonBudget

namespace Pascal.Poisson

noncomputable section
open Filter Finset SwitchSqrt DistributionSwitch TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate

private theorem scale_mono {Q D M : ℝ} (hQ : 1 ≤ Q) (hD : 1 ≤ D) {W : ℝ} (hW : 1 ≤ W)
    (hsep : Q*D*W^10 ≤ M) : Q ≤ M ∧ D ≤ M := by
  have hQD : Q*D ≤ M := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hW)).trans hsep
  exact ⟨(le_mul_of_one_le_right (by linarith) hD).trans hQD,
    (le_mul_of_one_le_left (by linarith) hQ).trans hQD⟩

private theorem small_budget {Q D M N W : ℝ} (hQ : 1 ≤ Q) (hD : 1 ≤ D) (hM : 0 < M)
    (hN : 1 ≤ N) (hW : 1 ≤ W) (hsep : Q*D*W^10 ≤ M) :
    D^2*W^4/(M*N) ≤ (M/Q)/W^16 := by
  have hw0 : 0 < W := by linarith
  have hq0 : 0 < Q := by linarith
  have hm : 0 < M*N := mul_pos hM (by linarith)
  have hd : 0 ≤ D*W^10 := by positivity
  have hDM : D*W^10 ≤ M := by
    refine (le_mul_of_one_le_left hd hQ).trans ?_
    simpa only [mul_assoc] using hsep
  have h2 := mul_le_mul hsep hDM hd (by positivity : 0 ≤ M)
  have h3 : Q*D^2*W^20 ≤ M^2 := by
    convert h2 using 1 <;> ring
  have h4 : M^2 ≤ M^2*N := le_mul_of_one_le_right (sq_nonneg M) hN
  rw [div_div, div_le_div_iff₀ hm (by positivity)]
  have hp : W^20 = W^4*W^16 := by ring
  rw [hp] at h3
  calc
    _ = Q*D^2*(W^4*W^16) := by ring
    _ ≤ M^2 := h3
    _ ≤ M^2*N := h4
    _ = _ := by ring

private theorem long_power (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℕ, ∀ x : ℝ, 1 ≤ x → x^6 ≤ (x^δ)^L := by
  obtain ⟨L, hL⟩ := exists_nat_gt (6/δ)
  refine ⟨L, fun x hx => ?_⟩
  have hh := (div_lt_iff₀ hδ).mp hL
  rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hx
  norm_num
  linarith only [hh]

 
theorem oriented_error (J K a : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ (M N Q R S H : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ),
      0 < Q → Q ≤ N → 0 < R → 0 < S → M*N ≤ X →
      (Q:ℝ)*R*S*(X:ℝ)^(10*δ) ≤ M →
      32*(Q:ℝ)*((R:ℝ)*S)^2*(X:ℝ)^δ ≤ (H:ℝ)*M →
      T ⊆ bulkT R S → ColumnWeight X R S J K β → ShortWeight X N K F →
      q ∈ Icc Q (2*Q) →
      ‖weightedPairs N T β F q (pairCount a M) - Pascal.Zero.goodZero M N T β F q -
        (M:ℂ)*(orientedRaw a M H N T β F q + conj (orientedRaw a M H N T β F q))‖ ≤
        (M:ℝ)*(N:ℝ)^2/((Q:ℝ)^2*(X:ℝ)^δ) := by
  obtain ⟨L, hL⟩ := long_power δ hδ
  let P := L+8
  obtain ⟨C, hC, hCpt⟩ := residual_bound P
  have hp := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (32:ℕ), Pascal.Center.divisor_cap δ hδ 6,
    Pascal.Center.divisor_cap δ hδ J, Pascal.Center.log_cap δ hδ,
    hp.eventually_ge_atTop (1000*C*(1+(a:ℝ))), hp.eventually_ge_atTop (2:ℝ)] with X hX hτ6 hτJ hLog hCabs hTwo
  intro M N Q R S H T β F q hQ hQN hR hS hMN hSep hCut hT hβ hF hq
  let x : ℝ := X
  let W := x^δ
  let D : ℝ := ((R*S : ℕ):ℝ)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x := by linarith
  have hx32 : 32 ≤ x := by unfold x; exact_mod_cast hX
  have hW : 1 ≤ W := Real.one_le_rpow hx hδ.le
  have hW0 : 0 < W := by linarith
  change 1000*C*(1+(a:ℝ)) ≤ W at hCabs
  change 2 ≤ W at hTwo
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hQN' : (Q:ℝ) ≤ N := by exact_mod_cast hQN
  have hN : 0 < N := hQ.trans_le hQN
  have hN1 : (1:ℝ) ≤ N := hQ1.trans hQN'
  have hD1 : 1 ≤ D := by unfold D; exact_mod_cast Nat.mul_pos hR hS
  have hD0 : 0 < D := by linarith
  have hQ0 : 0 < (Q:ℝ) := by positivity
  have hW10 : W^10 = x^(10*δ) := by
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    push_cast
    ring
  have hsep : (Q:ℝ)*D*W^10 ≤ M := by
    rw [hW10]
    simpa only [D, x, Nat.cast_mul, mul_assoc] using hSep
  obtain ⟨hQM,hDM⟩ := scale_mono hQ1 hD1 hW hsep
  have hM : 0 < M := Nat.cast_pos.mp (hQ0.trans_le hQM)
  have hM0 : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hM1 : (1:ℝ) ≤ M := hQ1.trans hQM
  have hMH : M ≤ X := (Nat.le_mul_of_pos_right _ hN).trans hMN
  have hNH : N ≤ X := (Nat.le_mul_of_pos_left _ hM).trans hMN
  have hQX : Q ≤ X := (Nat.cast_le.mp hQM).trans hMH
  have hDX : R*S ≤ X := (Nat.cast_le.mp hDM).trans hMH
  have hDx : D ≤ x := by unfold D x; exact_mod_cast hDX
  have hQx : (Q:ℝ) ≤ x := by unfold x; exact_mod_cast hQX
  have hc : 32*(Q:ℝ)*D^2*W ≤ (H:ℝ)*M := by
    simpa only [D, W, x, Nat.cast_mul] using hCut
  have hH : 0 < H := by
    by_contra! h
    have h := Nat.eq_zero_of_le_zero h
    rw [h] at hc
    push_cast at hc
    have hp : 0 < 32*(Q:ℝ)*D^2*W := by positivity
    linarith
  have hH0 : (0:ℝ) < H := Nat.cast_pos.mpr hH
  obtain ⟨hql,hqu⟩ := mem_Icc.mp hq
  have hq0 := hQ.trans_le hql
  have hQ2 : (q:ℝ) ≤ 2*Q := by exact_mod_cast hqu
  have hhalf : (X:ℝ)^(δ/2) ≤ W := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hβW (t : ℕ) (ht : t ∈ T) : ‖β t‖ ≤ W := by
    have ht' := (mem_Icc.mp (mem_filter.mp (hT ht)).1).2
    exact ((hβ.size _ (hT ht)).trans (hτJ t (ht'.trans (by omega)))).trans hhalf
  have hFW (i : ℕ) (hi : i ∈ Ioc N (2*N)) : |F i| ≤ W := by
    have hi' := (mem_Ioc.mp hi).2
    refine (hF.size _ hi).trans ?_
    rw [mul_pow]
    calc
      _ ≤ (X:ℝ)^(δ/2)*(X:ℝ)^(δ/2) :=
        mul_le_mul hLog (hτ6 i (by omega)) (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
  let E := C*(2*x^4/W^P + (a:ℝ)/((M:ℝ)*N))
  have hE : 0 ≤ E := by unfold E; positivity
  have hPt (i : ℕ) (hi : i ∈ Ioc N (2*N)) (j : ℕ) (hj : j ∈ Ioc N (2*N))
      (t : ℕ) (ht : t ∈ T) (u : ℕ) (hu : u ∈ T)
      (hp : pairCond q i j) (hm : modCond i j t u) : ‖residual a M H q t u i j‖ ≤ E := by
    let d : ℝ := (q:ℝ)*t*u
    have hti := mem_Icc.mp (mem_filter.mp (hT ht)).1
    have hui := mem_Icc.mp (mem_filter.mp (hT hu)).1
    have ht0 : 0 < t := (Nat.mul_pos hR hS).trans_le hti.1
    have hu0 : 0 < u := (Nat.mul_pos hR hS).trans_le hui.1
    have hi0 : 0 < i := hN.trans (mem_Ioc.mp hi).1
    have hj0 : 0 < j := hN.trans (mem_Ioc.mp hj).1
    have hd0 : 0 ≤ d := by unfold d; positivity
    have htd : (t:ℝ) ≤ 4*D := by unfold D; exact_mod_cast hti.2
    have hud : (u:ℝ) ≤ 4*D := by unfold D; exact_mod_cast hui.2
    have hd : d ≤ 32*(Q:ℝ)*D^2 := by
      calc
        _ ≤ (2*(Q:ℝ))*(4*D)*(4*D) := mul_le_mul
          (mul_le_mul hQ2 htd (by positivity) (by positivity)) hud (by positivity) (by positivity)
        _ = _ := by ring
    have hdx : d ≤ x^4 := by
      calc
        _ ≤ 32*(Q:ℝ)*D^2 := hd
        _ ≤ x*x*x^2 := by gcongr
        _ = _ := by ring
    have hMd : 1+d/(M:ℝ) ≤ 2*x^4 := by
      have hdiv : d/(M:ℝ) ≤ d := (div_le_iff₀ hM0).mpr (le_mul_of_one_le_right hd0 hM1)
      linarith only [hdiv, hdx, (one_le_pow₀ hx : 1 ≤ x^4)]
    have hr : d/((H:ℝ)*M) ≤ W⁻¹ := by
      apply (div_le_iff₀ (mul_pos hH0 hM0)).mpr
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ hW0).mpr
      exact (mul_le_mul_of_nonneg_right hd hW0.le).trans hc
    have hNi : (N:ℝ) ≤ i := by exact_mod_cast (mem_Ioc.mp hi).1.le
    refine (hCpt a M H q t u i j hH hM hq0 ht0 hu0 hi0 hj0 hp hm).trans ?_
    unfold E
    apply mul_le_mul_of_nonneg_left _ hC.le
    refine add_le_add ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hNi hM0.le))
    rw [div_eq_mul_inv (2*x^4), ← inv_pow]
    exact mul_le_mul hMd (pow_le_pow_left₀ (by positivity) hr P) (by positivity) (by positivity)
  have hNorm := orientedPairs_norm_bound β F (residual a M H) hQ hql hQN hW0.le hW0.le hE
    hFW hβW hPt
  have hCard : (T.card:ℝ) ≤ 4*D := Pascal.Center.card_col_le hT (Nat.mul_pos hR hS)
  have hbound : ‖orientedPairs N T β F q (residual a M H)‖ ≤
      ((3*(N:ℝ)^2/Q) * (4*D)^2*W^2*W^2*E) := by
    refine hNorm.trans ?_
    gcongr
  have hCL : 192*C ≤ W := by
    have h : 0 ≤ C*(a:ℝ) := by positivity
    nlinarith only [hCabs,hC,h]
  have hCA : 96*C*(a:ℝ) ≤ W := by
    have h : 0 ≤ C*(a:ℝ) := by positivity
    nlinarith only [hCabs,hC,h]
  have hLarge : x^6 ≤ W^L := hL x hx
  have hHard : (192*C)*(D^2*x^4)*W^4/W^P ≤ (M:ℝ)/Q/W / 2 := by
    calc
      _ ≤ W*(x^6)*W^4/W^P := by
        have hdx : D^2*x^4 ≤ x^6 := by
          rw [show x^6 = x^2*x^4 by ring]
          gcongr
        gcongr
      _ ≤ W*W^L*W^4/W^P := by gcongr
      _ = 1/W^3 := by unfold P; rw [pow_add]; field_simp
      _ ≤ (M:ℝ)/Q/W / 2 := by
        rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hT : 2 ≤ W^2 := by
          
          nlinarith only [hW,hTwo,sq_nonneg (W-2)]
        have hW3 : 2*W ≤ W^3 := by
          have h := mul_le_mul_of_nonneg_right hT hW0.le
          simpa only [pow_succ W 2] using h
        have h := mul_le_mul hQM hW3 (by positivity) (by positivity)
        linarith only [h]
  have hSmall : (96*C*(a:ℝ))*(D^2*W^4/((M:ℝ)*N)) ≤ (M:ℝ)/Q/W / 2 := by
    have hh := small_budget hQ1 hD1 hM0 hN1 hW hsep
    calc
      _ ≤ W*((M:ℝ)/Q/W^16) := mul_le_mul hCA hh (by positivity) hW0.le
      _ = (M:ℝ)/Q/W^15 := by field_simp
      _ ≤ _ := by
        rw [div_div ((M:ℝ)/Q), div_le_div_iff₀ (by positivity) (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := pow_le_pow_right₀ hW (show 2 ≤ 15 by decide)
        have h' : 2*W ≤ W^2 := by
          have hW2 : 2 ≤ W := by linarith
          simpa only [sq] using mul_le_mul_of_nonneg_right hW2 hW0.le
        simpa only [mul_comm (2:ℝ)] using h'.trans h
  apply (oriented_error_of_bound a M H N T β F q hbound).trans
  have hsum := add_le_add hHard hSmall
  have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (N:ℝ)^2/Q by positivity)
  change _ ≤ (M:ℝ)*(N:ℝ)^2/((Q:ℝ)^2*W)
  convert h using 1 <;> try unfold E <;> ring_nf
  field_simp
  <;> ring

end

end Pascal.Poisson

end SourcePoissonBudget

section SourcePoissonReduce

namespace Pascal.Poisson

noncomputable section
open Filter Finset SwitchSqrt DistributionSwitch TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate

theorem sum_reduce (a M H N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
    (U : Finset ℕ) (hQ : 0 < Q) (hU : U ⊆ Icc Q (2*Q)) {E : ℝ} (hE : 0 ≤ E)
    (hErr : ∀ q ∈ U, ‖weightedPairs N T β F q (pairCount a M) - Pascal.Zero.goodZero M N T β F q -
      (M:ℂ)*(orientedRaw a M H N T β F q + conj (orientedRaw a M H N T β F q))‖ ≤ E) :
    (∑ q ∈ U, ‖weightedPairs N T β F q (pairCount a M) - Pascal.Zero.goodZero M N T β F q‖) ≤
      2*(M:ℝ)*(∑ q ∈ U, ‖orientedRaw a M H N T β F q‖)+2*(Q:ℝ)*E := by
  have hc : (U.card:ℝ) ≤ 2*(Q:ℝ) := by
    have hh := card_le_card hU
    rw [Nat.card_Icc] at hh
    exact_mod_cast (show U.card ≤ 2*Q by omega)
  calc
    _ ≤ ∑ q ∈ U, (2*(M:ℝ)*‖orientedRaw a M H N T β F q‖ + E) := by
      refine sum_le_sum fun q hq => ?_
      let L := weightedPairs N T β F q (pairCount a M)-Pascal.Zero.goodZero M N T β F q
      let R := orientedRaw a M H N T β F q
      have hT := norm_add_le ((M:ℂ)*(R+conj R)) (L-(M:ℂ)*(R+conj R))
      rw [show (M:ℂ)*(R+conj R) + (L-(M:ℂ)*(R+conj R)) = L by ring] at hT
      have hN : ‖(M:ℂ)*(R+conj R)‖ ≤ 2*(M:ℝ)*‖R‖ := by
        rw [norm_mul, Complex.norm_natCast]
        have h := norm_add_le R (conj R)
        rw [Complex.norm_conj] at h
        exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)
      exact hT.trans (add_le_add hN (hErr q hq))
    _ = 2*(M:ℝ)*(∑ q ∈ U, ‖orientedRaw a M H N T β F q‖)+(U.card:ℝ)*E := by
      rw [sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hc hE) _

theorem oriented_sum_reduction (J K a : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ (M N Q R S H : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ)
      (U : Finset ℕ),
      0 < Q → Q ≤ N → 0 < R → 0 < S → M*N ≤ X →
      (Q:ℝ)*R*S*(X:ℝ)^(10*δ) ≤ M →
      32*(Q:ℝ)*((R:ℝ)*S)^2*(X:ℝ)^δ ≤ (H:ℝ)*M →
      T ⊆ bulkT R S → ColumnWeight X R S J K β → ShortWeight X N K F →
      U ⊆ Icc Q (2*Q) →
      (∑ q ∈ U, ‖weightedPairs N T β F q (pairCount a M) - Pascal.Zero.goodZero M N T β F q‖) ≤
        2*(M:ℝ)*(∑ q ∈ U, ‖orientedRaw a M H N T β F q‖) +
          2*(M:ℝ)*(N:ℝ)^2/((Q:ℝ)*(X:ℝ)^δ) := by
  filter_upwards [oriented_error J K a δ hδ] with X hx
  intro M N Q R S H T β F U hQ hQN hR hS hMN hSep hCut hT hβ hF hU
  refine (sum_reduce a M H N Q T β F U hQ hU (by positivity)
    (fun q hq => hx M N Q R S H T β F q hQ hQN hR hS hMN hSep hCut hT hβ hF (hU hq))).trans_eq ?_
  have hz : (Q:ℝ) ≠ 0 := by positivity
  ring_nf
  field_simp

end

end Pascal.Poisson

end SourcePoissonReduce
