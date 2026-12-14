import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortDefs
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk4G3

/-! Prime sums for the high twists in a single-scale Matomäki--Radziwiłł window. -/

noncomputable section
namespace GranTwist
open Filter Finset Mr2016

private theorem prime_shift (H T u : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (g : ℕ → ℂ) (hg : primePhase g H T) {y y' : ℝ} (hy' : y' ≤ H) (t : ℝ) :
    primePoly (fun n => g n * χ (n:ZMod q) * (n:ℂ)^((u:ℂ)*Complex.I)) y y' t =
      primePoly (fun n => χ (n:ZMod q)) y y' (t-T-u) := by
  apply sum_congr rfl
  intro p hp
  obtain ⟨hm,hp⟩ := mem_filter.mp hp
  have hpl := (mem_Ioc.mp hm).2
  have hyp : 0 ≤ y' := by
    by_contra! hy'
    rw [Nat.floor_of_nonpos hy'.le] at hpl
    exact hp.ne_zero (Nat.eq_zero_of_le_zero hpl)
  have hpc : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hph : (p:ℝ) ≤ H := ((Nat.le_floor_iff hyp).mp hpl).trans hy'
  have he : g p = (p:ℂ)^((T:ℂ)*Complex.I) := by
    rw [hg p hp hph, Complex.cpow_def_of_ne_zero hpc, Complex.ofReal_mul, Complex.natCast_log]
    congr 1
    ring
  dsimp only
  rw [he, mul_comm _ (χ _), mul_assoc, mul_assoc, ← Complex.cpow_add _ _ hpc,
    ← Complex.cpow_add _ _ hpc, Complex.ofReal_sub, Complex.ofReal_sub]
  congr 2
  ring

/-- Simultaneous control on the full Mellin interval and both signs of the outer twist. -/
private theorem prime_all (hGRH : GRH) :
    ∀ᶠ X : ℝ in atTop, ∀ (H T : ℝ), H ≤ X → X ^ (21/20:ℝ) ≤ |T| → |T| ≤ X ^ 4 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.log X ^ 100 →
      ∀ (g : ℕ → ℂ), primePhase g H T → ∀ (u : ℝ), |u| ≤ 2*X →
      ∀ (y y' t : ℝ), Real.log (X^5) ^ 20 ≤ y → y ≤ y' → y' ≤ 2*y → y' ≤ H → |t| ≤ 10*X →
        ‖primePoly (fun n => g n * χ (n:ZMod q) * (n:ℂ)^((u:ℂ)*Complex.I)) y y' t‖ ≤
          y ^ (-(1/4:ℝ)) / 2 := by
  obtain ⟨Y₀, _, hgp⟩ := grh_prime_poly hGRH
  filter_upwards [eventually_ge_atTop Y₀, eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).eventually_ge_atTop 14]
    with X hXY hX h14
  intro H T hH hT ht' q _ χ hq g hg u hu y y' t hy hyy h2 hyH ht
  have hx : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hx5 : X ≤ X ^ 5 := le_self_pow₀ hx (by decide)
  have hT14 : 14*X ≤ |T| := by
    apply le_trans _ hT
    rw [show (21/20:ℝ) = 1/20+1 by norm_num,Real.rpow_add hx0,Real.rpow_one]
    exact mul_le_mul_of_nonneg_right h14 hx0.le
  have hyX : y ≤ X := hyy.trans (hyH.trans hH)
  have hlog := Real.log_le_log hx0 hx5
  have hq5 : (q:ℝ) ≤ Real.log (X^5)^100 :=
    hq.trans (pow_le_pow_left₀ (Real.log_nonneg hx) hlog _)
  have hτ : Real.sqrt y ≤ |t-T-u| := by
    have hs : Real.sqrt y ≤ X := (Real.sqrt_le_sqrt hyX).trans (Real.sqrt_le_self_iff.mpr (Or.inr hx))
    have ha : |T| ≤ |t| + |u| + |t-T-u| := by
      calc
        _ = |(t-u)-(t-T-u)| := by ring_nf
        _ ≤ |t-u| + |t-T-u| := abs_sub _ _
        _ ≤ _ := add_le_add_left (abs_sub _ _) _
    linarith
  have hτ' : |t-T-u| ≤ 10 * X^5 := by
    have h1 := abs_sub t T
    have h3 := abs_sub (t-T) u
    have h4 := pow_le_pow_right₀ hx (by decide : 4 ≤ 5)
    have h5 : 2*X ≤ X^5 := by
      have := pow_le_pow_right₀ hx (by decide : 2 ≤ 5)
      nlinarith
    linarith
  rw [prime_shift H T u q χ g hg hyH t]
  exact hgp (X^5) (hXY.trans hx5) q χ hq5 y y' (t-T-u) hy (hyX.trans hx5) hyy h2 hτ hτ'

theorem twist_grh (hGRH : GRH) :
    ∀ᶠ X : ℝ in atTop, ∀ (H T : ℝ), H ≤ X → X ^ (21/20:ℝ) ≤ |T| → |T| ≤ X ^ 4 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.log X ^ 100 →
      ∀ (g : ℕ → ℂ), (∀ p : ℕ, p.Prime → (p:ℝ) ≤ H →
        g p = Complex.exp (((T * Real.log (p:ℝ) : ℝ):ℂ) * Complex.I)) →
      ∀ (y y' : ℝ), Real.log (X^5) ^ 20 ≤ y → y ≤ y' → y' ≤ 2*y → y' ≤ H →
        ‖primePoly (fun n => g n * χ (n:ZMod q)) y y' 0‖ ≤ y ^ (-(1/4:ℝ)) / 2 := by
  filter_upwards [prime_all hGRH, eventually_ge_atTop 0] with X hs hx
  intro H T hH hT hT' q _ χ hq g hg y y' hy hyy h2 hyH
  have hh := hs H T hH hT hT' q χ hq g hg 0 (by simp; positivity) y y' 0 hy hyy h2 hyH
    (by simp; positivity)
  simpa only [Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one] using hh

theorem twist_g3 (hGRH : GRH) :
    ∀ᶠ X : ℝ in atTop, ∀ (P Q H T : ℝ), Real.log (X^5) ^ 20 ≤ P / 2 →
      P ≤ Q → 4 * Q ≤ H → H ≤ X → X ^ (21/20:ℝ) ≤ |T| → |T| ≤ X ^ 4 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.log X ^ 100 →
      ∀ (g : ℕ → ℂ), (∀ p : ℕ, p.Prime → (p:ℝ) ≤ H →
        g p = Complex.exp (((T * Real.log (p:ℝ) : ℝ):ℂ) * Complex.I)) →
      G3Hyp (fun n => g n * χ (n:ZMod q)) P Q X ∧
        ∀ u : ℝ, |u| ≤ 2*X →
          G3Hyp (fun n => g n * χ (n:ZMod q) * (n:ℂ)^((u:ℂ)*Complex.I)) P Q X := by
  filter_upwards [prime_all hGRH, eventually_ge_atTop 2] with X hs hx
  intro P Q H T hP hPQ hQ hH hT hT' q _ χ hq g hg
  have hx1 : 1 < X := by linarith
  have hx0 : 0 < X := by linarith
  have hx5 : X ≤ X ^ 5 := le_self_pow₀ hx1.le (by decide)
  have hlog : Real.log X ^ 20 ≤ Real.log (X^5) ^ 20 :=
    pow_le_pow_left₀ (Real.log_nonneg hx1.le) (Real.log_le_log hx0 hx5) _
  have hpos : 0 < Real.log X ^ 20 := pow_pos (Real.log_pos hx1) _
  have hp : 0 < P := by linarith
  have hq' : 0 < Q := hp.trans_le hPQ
  have hp1 : mrP P Q 1 = P := by simp [mrP, Real.exp_log hp]
  have hq1 : mrQ P Q 1 = Q := by simp [mrQ, Real.exp_log hq']
  have hj : mrJ P Q X = 1 := by
    have h1 : 1 ≤ (1:ℕ) ∧ Real.log X ^ 20 ≤ mrP P Q 1 := ⟨le_rfl, by rw [hp1]; linarith⟩
    have hh : ∃ j : ℕ, 1 ≤ j ∧ Real.log X ^ 20 ≤ mrP P Q j := ⟨1,h1⟩
    rw [mrJ, dite_eq_left hh]
    exact le_antisymm (Nat.find_min' hh h1) (Nat.find_spec hh).1
  have htt : mrT0 P Q X = Q := by rw [mrT0,hj,hq1]
  have h : ∀ u : ℝ, |u| ≤ 2*X →
      G3Hyp (fun n => g n * χ (n:ZMod q) * (n:ℂ)^((u:ℂ)*Complex.I)) P Q X := by
    intro u hu y y' t hy hyQ hyy h2 _ ht
    rw [htt] at hyQ
    rw [hj, hp1] at hy
    exact hs H T hH hT hT' q χ hq g hg u hu y y' t (by linarith) hyy h2 (by linarith) ht
  refine ⟨?_,h⟩
  simpa only [Complex.ofReal_zero, zero_mul, Complex.cpow_zero, mul_one] using h 0 (by simp; positivity)

/-- Remove the factor 1/p by discrete Abel summation. -/
theorem primePoly_abel (f : ℕ → ℂ) {y y' : ℝ} (hy : 0 ≤ y)
    (hyy : y ≤ y') (h2 : y' ≤ 2*y)
    (h : ∀ z : ℝ, y ≤ z → z ≤ y' → ‖primePoly f y z 0‖ ≤ y ^ (-(1/4:ℝ)) / 2) :
    ‖∑ p ∈ (Ioc ⌊y⌋₊ ⌊y'⌋₊).filter Nat.Prime, f p‖ ≤ 2*y*y^(-(1/4:ℝ)) := by
  let b := ⌊y'⌋₊
  let S := (Ioc ⌊y⌋₊ b).filter Nat.Prime
  let w (n : ℕ) := f n * (n:ℂ)⁻¹
  let B := y ^ (-(1/4:ℝ)) / 2
  have hb : (b:ℝ) ≤ y' := Nat.floor_le (hy.trans hyy)
  have hB : 0 ≤ B := by unfold B; positivity
  have hfull : ‖∑ p ∈ S, w p‖ ≤ B := by
    simpa only [primePoly, Complex.ofReal_zero, zero_mul, add_zero, Complex.cpow_neg_one]
      using h y' hyy le_rfl
  have hsub (k : ℕ) (hk : k ∈ range b) :
      ‖∑ p ∈ S, if p ≤ k then w p else 0‖ ≤ B := by
    rw [← sum_filter]
    have hkb := mem_range.mp hk
    by_cases hky : k ≤ ⌊y⌋₊
    · have he : (S.filter fun p => p ≤ k) = ∅ := by
        ext p
        simp only [S, mem_filter, mem_Ioc, notMem_empty, iff_false]
        omega
      rw [he, sum_empty, norm_zero]
      exact hB
    have hyk : y ≤ (k:ℝ) := ((Nat.floor_lt hy).mp (lt_of_not_ge hky)).le
    have hk' : (k:ℝ) ≤ y' := (Nat.cast_le.mpr hkb.le).trans hb
    have hs : (S.filter fun p => p ≤ k) = (Ioc ⌊y⌋₊ k).filter Nat.Prime := by
      ext p
      simp only [S, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hlo,_⟩,hp⟩,hhi⟩
        exact ⟨⟨hlo,hhi⟩,hp⟩
      · rintro ⟨⟨hlo,hhi⟩,hp⟩
        exact ⟨⟨⟨hlo,hhi.trans hkb.le⟩,hp⟩,hhi⟩
    rw [hs]
    simpa only [primePoly, Nat.floor_natCast, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.cpow_neg_one] using h k hyk hk'
  have hab : ∑ p ∈ S, f p =
      (b:ℂ) * (∑ p ∈ S, w p) - ∑ k ∈ range b, ∑ p ∈ S, if p ≤ k then w p else 0 := by
    rw [sum_comm (s := range b), mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hm,hprime⟩ := mem_filter.mp hp
    have hpb := (mem_Ioc.mp hm).2
    have hpc : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
    have hf : ((range b).filter fun k => p ≤ k) = Ico p b := by
      ext k
      simp only [mem_filter, mem_range, mem_Ico, and_comm]
    rw [← sum_filter, hf, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hpb]
    unfold w
    field_simp
    ring
  change ‖∑ p ∈ S, f p‖ ≤ _
  rw [hab]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_natCast]
  have hsum := (norm_sum_le _ _).trans (sum_le_sum hsub)
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  calc
    _ ≤ (b:ℝ) * B + b * B := add_le_add (mul_le_mul_of_nonneg_left hfull (Nat.cast_nonneg b)) hsum
    _ ≤ 2*y * B + 2*y * B := by gcongr <;> exact hb.trans h2
    _ = _ := by unfold B; ring

theorem twist_prime_sum (hGRH : GRH) :
    ∀ᶠ X : ℝ in atTop, ∀ (H T : ℝ), H ≤ X → X ^ (21/20:ℝ) ≤ |T| → |T| ≤ X ^ 4 →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.log X ^ 100 →
      ∀ (g : ℕ → ℂ), (∀ p : ℕ, p.Prime → (p:ℝ) ≤ H →
        g p = Complex.exp (((T * Real.log (p:ℝ) : ℝ):ℂ) * Complex.I)) →
      ∀ (y y' : ℝ), Real.log (X^5) ^ 20 ≤ y → y ≤ y' → y' ≤ 2*y → y' ≤ H →
        ‖∑ p ∈ (Ioc ⌊y⌋₊ ⌊y'⌋₊).filter Nat.Prime, g p * χ (p:ZMod q)‖ ≤ 2*y*y^(-(1/4:ℝ)) := by
  filter_upwards [twist_grh hGRH] with X hs
  intro H T hH hT hT' q _ χ hq g hg y y' hy hyy h2 hyH
  apply primePoly_abel (fun p => g p * χ (p:ZMod q)) (le_trans (by positivity) hy) hyy h2
  intro z hz hz'
  exact hs H T hH hT hT' q χ hq g hg y z hy hz (hz'.trans h2) (hz'.trans hyH)

/-- The unshifted, shifted and unweighted inputs for the short-window estimate. -/
theorem prime_input (hGRH : GRH) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, Scale X H →
      ∀ T : ℝ, X ^ (21/20:ℝ) ≤ |T| → |T| ≤ X^4 →
      ∀ g : ℕ → ℂ, primePhase g H T →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ wPar H →
        G3Hyp (fun n => g n * χ (n:ZMod q)) (smallP X) (smallQ H) X ∧
        G3Hyp (rot (smallQ H) (fun n => g n * χ (n:ZMod q))) (smallP X) (smallQ H) X ∧
        ∀ y y' : ℝ, smallP X / 2 ≤ y → y ≤ smallQ H → y ≤ y' → y' ≤ 2*y →
          ‖∑ p ∈ (Ioc ⌊y⌋₊ ⌊y'⌋₊).filter Nat.Prime, g p * χ (p:ZMod q)‖ ≤
            2*y*y^(-(1/4:ℝ)) := by
  filter_upwards [twist_g3 hGRH, twist_prime_sum hGRH] with X hG hS
  intro H hSc T hT hT' g hg q _ χ hq
  have hQ : 0 < smallQ H := (Real.exp_pos 1).trans_le (hSc.expP.trans hSc.PQ)
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hSc.QH
  have hq' : (q:ℝ) ≤ Real.log X ^ 100 := by
    refine hq.trans ?_
    unfold wPar
    exact (pow_le_pow_left₀ (zero_le_one.trans hSc.lh) (Real.log_le_log hH hSc.HX) 20).trans
      (pow_le_pow_right₀ hSc.lx (by decide))
  obtain ⟨h1,h2⟩ := hG (smallP X) (smallQ H) H T hSc.GP hSc.PQ hSc.QH hSc.HX hT hT'
    q χ hq' g hg
  have hu : |2*smallQ H| ≤ 2*X := by
    rw [abs_of_pos (by positivity)]
    linarith only [hSc.QH, hSc.HX, hQ]
  refine ⟨h1, h2 _ hu, ?_⟩
  intro y y' hy hyQ hyy hy2
  exact hS H T hSc.HX hT hT' q χ hq' g hg y y' (hSc.GP.trans hy) hyy hy2
    (by linarith only [hy2, hyQ, hSc.QH, hQ])

end GranTwist
