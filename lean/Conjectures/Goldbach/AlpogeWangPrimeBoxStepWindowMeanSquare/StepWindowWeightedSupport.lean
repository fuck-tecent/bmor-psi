import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowBandUniform
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowWeightedCDF

open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace StepWindowWeightedSupport
open scoped Classical

open StepWindowAggregateBand StepWindowBandUniform StepWindowWeightedCDF StepWindowSupportTiling

set_option maxHeartbeats 2500000 in
theorem grh_weighted_prefix (hGRH : StepWindowPrimeBlock.GRH) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (X Z : ℕ)
      (l u : Fin (k+1) → ℝ) (h : ℕ) (w : ℝ → ℝ) (a : ℤ → ℂ),
        64 ≤ X → 2 ≤ Z → Z ≤ X → d ≤ X → h ≤ X/32 →
        (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
        Function.support w ⊆ Set.Icc ((X : ℝ)/4) X →
        (∀ x y, |w x-w y| ≤ (1000/(X : ℝ))*|x-y|) →
        (∀ n : ℤ, w n ≠ 0 →
          a n = delta (fun m : ℤ => extendedCDF k d χ Z X l u m) n) →
        (∑' s : ℤ, ‖∑ j ∈ Finset.range h, (w (s+(j : ℤ)) : ℂ)*a (s+(j : ℤ))‖^2) ≤
          C*(X : ℝ)*(1+Real.log (2*(X : ℝ)))^(8*(k+1))*((h : ℝ)+(if χ = 1 then (h : ℝ)^2/(Z : ℝ) else 0)) := by
  obtain hC := band_uniform hGRH
  intro k
  obtain ⟨C,hC,hBand⟩ := hC k
  refine ⟨1001^2*6*C, by positivity,?_⟩
  intro d _ χ X Z l u h w a hX hZ hZX hd hH hw hsup hl ha
  let R : ℕ := X/32
  let S := Finset.Ico R (64*R)
  let T := S.image (fun n : ℕ => (n : ℤ)+1)
  let G (n : ℤ) := extendedCDF k d χ Z X l u n
  let L := 1+Real.log (2*(X : ℝ))
  let B := C*(X : ℝ)*L^(8*(k+1))
  let E := 6*B*((h : ℝ)+(if χ = 1 then (h : ℝ)^2/(Z : ℝ) else 0))
  have hXr : (64 : ℝ) ≤ X := by exact_mod_cast hX
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hZXr : (Z : ℝ) ≤ X := by exact_mod_cast hZX
  have hdx : (d : ℝ) ≤ X := by exact_mod_cast hd
  have hX0 : 0 < (X : ℝ) := by linarith
  have hZ0 : 0 < (Z : ℝ) := by linarith
  have hL0 : 0 ≤ L := by dsimp [L]; have hh := Real.log_nonneg (by linarith : (1:ℝ)≤2*(X:ℝ)); linarith
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hE0 : 0 ≤ E := by dsimp only [E]; split_ifs <;> positivity
  have hs (s : ℤ) (hs : s ∉ T) (j : ℕ) (hj : j < h) : (w (((s+(j : ℤ) : ℤ) : ℝ)) : ℂ) = 0 := by
    by_contra! hne
    have hne' : w ((s+(j : ℤ) : ℤ) : ℝ) ≠ 0 := Complex.ofReal_ne_zero.mp hne
    have hh := band_contains X h hX hH s ⟨j,hj,(hsup hne').1,(hsup hne').2⟩
    have hR := (band_base X hX).1
    have h0 : 0 ≤ s-1 := by omega
    let n := (s-1).toNat
    have hn : (n : ℤ) = s-1 := Int.toNat_of_nonneg h0
    apply hs
    refine Finset.mem_image.mpr ⟨n, Finset.mem_Ico.mpr ⟨?_,?_⟩,by omega⟩
    · exact_mod_cast (show (R : ℤ) ≤ n by rw [hn]; exact hh.1)
    · exact_mod_cast (show (64*R : ℕ) > n from by
        exact_mod_cast (show (n : ℤ) < (64*R : ℕ) by rw [hn]; exact hh.2))
  have hprefix (K : ℕ) (hK : K ≤ h) :
      (∑ s ∈ T, ‖G (s+(K : ℤ)-1)-G (s-1)‖^2) ≤ E := by
    by_cases hK0 : K=0
    · simp [hK0,hE0]
    have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
    let F (n : ℕ) := ‖G ((n+K : ℕ) : ℤ)-G (n : ℤ)‖^2
    have he :
        (∑ s ∈ T, ‖G (s+(K : ℤ)-1)-G (s-1)‖^2) = ∑ n ∈ S, F n := by
      change (∑ s ∈ S.image (fun n : ℕ => (n : ℤ)+1),
        ‖G (s+(K : ℤ)-1)-G (s-1)‖^2) = _
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n _ => ?_
        change ‖G (((n : ℤ)+1)+(K : ℤ)-1)-G ((n : ℤ)+1-1)‖^2 =
          ‖G ((n+K : ℕ) : ℤ)-G (n : ℤ)‖^2
        rw [show ((n : ℤ)+1)+(K : ℤ)-1 = ((n+K : ℕ) : ℤ) by push_cast; ring, add_sub_cancel_right]
      · intro n _ m _ hm
        exact_mod_cast (add_right_cancel hm)
    rw [he]
    change (∑ n ∈ Finset.Ico R (64*R), F n) ≤ _
    rw [show (64 : ℕ) = 2^6 by norm_num, sum_bands R 6 F]
    have hscale (j : ℕ) (hj : j ∈ Finset.range 6) :
        (∑ i ∈ Finset.range (2^j*R), F (2^j*R+i)) ≤
          B*((h : ℝ)+(if χ = 1 then (h : ℝ)^2/(Z : ℝ) else 0)) := by
      let r : ℕ := 2^j*R
      have hR1 : 1 ≤ R := (band_base X hX).1
      have hb := band_base X hX
      have hr : R ≤ r := le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ (by decide))
      have hri : X ≤ 64*r := hb.2.1.trans (Nat.mul_le_mul_left 64 hr)
      have hj' : j ≤ 6 := (Finset.mem_range.mp hj).le
      have hru : r ≤ 2*X := (Nat.mul_le_mul_right R (show (2 : ℕ)^j ≤ 2^6 from
        pow_le_pow_right' (by decide) hj')).trans hb.2.2
      have hKK : K ≤ r := hK.trans (hH.trans hr)
      have hreal := hBand d χ (X : ℝ) (Z : ℝ) l u r K (by linarith) hZr hZXr hdx
        ((by omega : 0<R).trans_le hr) hKpos hKK
        (by exact_mod_cast hri) (by exact_mod_cast hru)
      have hE' : (K : ℝ)+(if χ = 1 then (K : ℝ)^2/(Z : ℝ) else 0) ≤
          (h : ℝ)+(if χ = 1 then (h : ℝ)^2/(Z : ℝ) else 0) := by
        by_cases hc : χ = 1
        · simp only [ite_eq_left hc]; gcongr
        · simp only [ite_eq_right hc, add_zero]; exact_mod_cast hK
      have hh := hreal.trans (mul_le_mul_of_nonneg_left hE' hB0)
      simpa only [F,G,Int.cast_natCast,Nat.add_assoc,r] using hh
    exact (Finset.sum_le_sum hscale).trans_eq (by simp [E,nsmul_eq_mul]; ring)
  have hv : ∀ n : ℤ, ‖(w n : ℂ)‖ ≤ 1 ∧ ‖(w (((n+1 : ℤ) : ℝ)) : ℂ)-(w n : ℂ)‖ ≤ 1000/(X : ℝ) := by
    intro n
    constructor
    · simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw n).1] using (hw n).2
    · rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      have ht := hl (((n+1 : ℤ) : ℝ)) n
      simpa only [Int.cast_add,Int.cast_one,add_sub_cancel_left,abs_one,mul_one] using ht
  have he := weightedCDF T h G a (fun n : ℤ => (w n : ℂ)) 1 (1000/(X : ℝ)) E
    (by norm_num) (by positivity) hE0 hv
    (fun n hn => ha n (Complex.ofReal_ne_zero.mp hn)) hs hprefix
  simp only [Int.cast_add,Int.cast_natCast] at he
  refine he.trans ?_
  have hhX : (h : ℝ) ≤ X := by
    exact_mod_cast hH.trans (Nat.div_le_self X 32)
  have hhT : 1+(h : ℝ)*(1000/(X : ℝ)) ≤ 1001 := by
    calc
      _ ≤ 1+(X : ℝ)*(1000/(X : ℝ)) := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hhX (by positivity))
      _ = _ := by field_simp <;> norm_num
  have hh0 : 0 ≤ 1+(h : ℝ)*(1000/(X : ℝ)) := by positivity
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh0 hhT 2) hE0).trans_eq ?_
  dsimp [E,B,L]
  ring

end StepWindowWeightedSupport
end
