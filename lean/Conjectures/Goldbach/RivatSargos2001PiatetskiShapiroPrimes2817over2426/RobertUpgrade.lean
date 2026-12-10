import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertGrowth

/-! The exponent improvement in Robert, Part I, Lemma 6. -/
namespace RivatSargos2001
open Finset MeasureTheory
noncomputable section

theorem rs_power_upgrade (hs : rsSmallAlpha) {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 < η)
    (hprev : rsPowerBound β) : rsPowerBound (β/(1+β)+η) := by
  obtain ⟨C,hC,hrec⟩ := rs_lemma_five
  obtain ⟨V,hV,hv⟩ := hprev
  obtain ⟨W,hW,hw⟩ := hs η hη
  let T := (6/η)^6
  let Z := 64*W+64*C*V*T+128*16^3
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  refine ⟨Z,hZ,?_⟩
  intro N hN1
  have hN0 : 0 < N := by linarith
  let p := β/(1+β)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  by_cases hN : 16 ≤ N
  swap
  · have htr := rs_I_trivial hN0
    have hN3 := pow_le_pow_left₀ hN0.le (le_of_not_ge hN) 3
    have hn : 1 ≤ N^(p+η) := Real.one_le_rpow hN1 (by positivity)
    have hz : 128*(16:ℝ)^3 ≤ Z := by dsimp [Z]; linarith only [hW,mul_nonneg (mul_nonneg hC.le hV.le) hT]
    exact (htr.trans ((mul_le_mul_of_nonneg_left hN3 (by norm_num)).trans hz)).trans
      (le_mul_of_one_le_right hZ.le hn)
  let Y := N^(1/(1+β))
  let D := Y/(4*N)
  let t := 1/Real.sqrt N
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hN0 _
  have hD : 0 < D := by dsimp [D]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hYN : Y ≤ N := by
    conv_rhs => rw [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN1 ((div_le_one (by positivity)).mpr (by linarith))
  have hD1 : D ≤ 1/4 := by dsimp [D]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hDY : 4*D*N=Y := by dsimp [D]; field_simp
  have hYβ : Y^β = N^p := by
    dsimp [Y,p]
    rw [← Real.rpow_mul hN0.le]
    congr 1
    ring
  have hkey : D*N^p=1/4 := by
    have hprod : Y*N^p = N := by
      dsimp [Y,p]
      rw [← Real.rpow_add hN0]
      have he : 1/(1+β)+β/(1+β)=1 := by field_simp
      rw [he,Real.rpow_one]
    dsimp [D]
    field_simp
    linarith only [hprod]
  let B := C*(Real.log N)^6*(2*V*N^p)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb (δ : ℝ) (htδ : t ≤ δ) (hδD : δ ≤ D) :
      (∫ a : ℝ in δ..2*δ, rsSlice N a) ≤ B*δ := by
    have hδ : 0 < δ := ht.trans_le htδ
    have hδ1 : δ ≤ 1/4 := hδD.trans hD1
    have hδs : 1 ≤ Real.sqrt N*δ := by
      have hh := (div_le_iff₀ (Real.sqrt_pos.mpr hN0)).mp htδ
      linarith
    have hscale : 1 ≤ N*δ^2 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hδs 2
      simpa only [one_pow,mul_pow,Real.sq_sqrt hN0.le] using hh
    have hδN : 1 ≤ N*δ := by
      have hpow : δ^2 ≤ δ := by nlinarith only [mul_nonneg hδ.le (show 0 ≤ 1-δ by linarith)]
      exact hscale.trans (mul_le_mul_of_nonneg_left hpow hN0.le)
    have ha : 1 ≤ 2*δ*N := by linarith
    have hb' : 1 ≤ 4*δ*N := by linarith
    have hsize : 4*δ*N ≤ Y := by
      rw [← hDY]
      nlinarith only [mul_le_mul_of_nonneg_right hδD hN0.le]
    have hfirst : 2*δ*N ≤ Y := by linarith
    have hI1 := (hv ha).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hfirst hβ) hV.le)
    have hI2 := (hv hb').trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsize hβ) hV.le)
    rw [hYβ] at hI1 hI2
    have htot : rsI (2*δ*N)+rsI (4*δ*N) ≤ 2*V*N^p := by linarith
    have hr := hrec hN hδ hδ1 hscale
    apply hr.trans
    have hall := mul_le_mul_of_nonneg_left htot (show 0 ≤ C*δ*(Real.log N)^6 by positivity)
    dsimp [B]
    linarith only [hall]
  have hdy := rs_dyadic_integral (rs_slice_continuous N) (rs_slice_nonneg hN0) ht hD hB (hw hN) hb
  have hcomp := rs_compress_slice hN0 hD
  have hu := hcomp.trans (mul_le_mul_of_nonneg_left hdy (by norm_num : (0:ℝ) ≤ 16))
  have hi : rsI N ≤ 64*W*N^p*N^η+32*B := by
    apply (mul_le_mul_iff_right₀ hD).mp
    apply hu.trans_eq
    linear_combination (-64*W*N^η)*hkey
  have hlog := rs_log_sixth_absorb hη hN1
  change (Real.log N)^6 ≤ T*N^η at hlog
  have hlogs := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 64*C*V*N^p by positivity)
  have hpositive : 0 ≤ 128*(16:ℝ)^3*(N^p*N^η) := by positivity
  apply hi.trans
  change _ ≤ Z*N^(p+η)
  rw [Real.rpow_add hN0]
  dsimp only [B,Z]
  linarith only [hlogs,hpositive]

/-- Repeated strict improvements give every requested positive exponent. -/
theorem rs_all_positive_powers (hs : rsSmallAlpha) : ∀ ε : ℝ, 0 < ε → rsPowerBound ε := by
  let b := fun n : ℕ => (4:ℝ)/(n+1)
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hind (n : ℕ) : rsPowerBound (b n) := by
    induction n with
    | zero => simpa [b] using rs_power_initial
    | succ n ih =>
      have he : b n/(1+b n)=4/(n+5:ℝ) := by
        dsimp [b]; field_simp; ring
      have hstep : 0 < b (n+1) - b n/(1+b n) := by
        rw [he]
        dsimp [b]
        push_cast
        apply sub_pos.mpr
        apply div_lt_div_of_pos_left (by norm_num) (by positivity)
        linarith
      have h := rs_power_upgrade hs (hb n).le hstep ih
      simpa only [add_sub_cancel] using h
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_ge (4/ε)
  have hsmall : b n ≤ ε := by
    dsimp [b]
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := (div_le_iff₀ hε).mp hn
    nlinarith only [hh,hε]
  obtain ⟨V,hV,h⟩ := hind n
  exact ⟨V,hV,fun hN => (h hN).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hsmall) hV.le)⟩

end
end RivatSargos2001
