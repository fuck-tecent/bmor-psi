import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FifthDerivativeTest

/-! # Averaging the correlations of unequal shifts

The diagonal and the off-diagonal terms are counted separately. In
particular, a small shift is counted once in the mean over shifts.
-/

namespace RivatSargos2001

open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
  (eK eK_norm eK_neg complex_sum_sq_le complex_sum_norm_sq supported_interval_sum_shift
   correlation_norm_symm interval_eK_correlation backwardDifferences)

noncomputable section

private theorem shifted_indicator_sum {α β : Type*} [DecidableEq β]
    (S : Finset α) (D : Finset β) (φ : α → β) (hi : Function.Injective φ)
    (C : β → ℝ) (hn : ∀ d ∈ D, 0 ≤ C d) :
    (∑ k ∈ S, if φ k ∈ D then C (φ k) else 0) ≤ ∑ d ∈ D, C d := by
  classical
  let T := S.filter fun k => φ k ∈ D
  change _ ≤ _
  rw [← Finset.sum_filter]
  calc
    (∑ k ∈ T, C (φ k)) = ∑ d ∈ T.image φ, C d := (sum_image (fun _ _ _ _ h => hi h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro d hd
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
      exact (mem_filter.mp hk).2) (fun d hd _ => hn d hd)

private theorem matrix_row_bound {ι κ : Type*} (S : Finset ι) (H : Finset κ)
    (hH : H.Nonempty) (a : ι → κ → ℂ) (W : ℂ) (B : ℝ)
    (hsum : ∀ h ∈ H, ∑ x ∈ S, a x h = W)
    (hrow : ∀ h ∈ H, (∑ k ∈ H, ∑ x ∈ S, (a x h * (starRingEnd ℂ) (a x k)).re) ≤ B) :
    (H.card : ℝ)*‖W‖^2 ≤ S.card*B := by
  classical
  let F (x : ι) := ∑ h ∈ H, a x h
  have hsum' : (∑ x ∈ S, F x) = (H.card:ℂ)*W := by
    rw [show (∑ x ∈ S, F x) = ∑ h ∈ H, ∑ x ∈ S, a x h from sum_comm]
    rw [sum_congr rfl hsum]
    simp
  have hE : (∑ x ∈ S, ‖F x‖^2) ≤ (H.card:ℝ)*B := by
    simp only [F,complex_sum_norm_sq]
    rw [Finset.sum_comm]
    calc
      _ = ∑ h ∈ H, ∑ k ∈ H, ∑ x ∈ S, (a x h * (starRingEnd ℂ) (a x k)).re := by
        apply sum_congr rfl
        intro h _
        rw [sum_comm]
      _ ≤ ∑ _h ∈ H, B := sum_le_sum hrow
      _ = _ := by simp
  have hh := (complex_sum_sq_le S F).trans (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _))
  rw [hsum',norm_mul,Complex.norm_natCast,mul_pow] at hh
  have hp : 0 < (H.card:ℝ) := by exact_mod_cast card_pos.mpr hH
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith only [hh]

def phaseCorr (f : ℝ → ℝ) (p q h : ℤ) : ℝ :=
  ‖∑ n ∈ Finset.Icc p (q-h), eK (f n - f ((n:ℝ) + h))‖

def shiftMean (L : ℕ) (F : ℤ → ℝ) : ℝ :=
  (∑ h ∈ Finset.Ico (1:ℤ) L, F h)/(L:ℝ)

/-- An interval Weyl step with the mean over nonzero positive shifts. -/
theorem interval_vdc_mean (f : ℝ → ℝ) (p q : ℤ) (L : ℕ)
    (hL : 1 ≤ L) {U : ℝ} (hLU : (L:ℝ) ≤ U) (hs : ((Finset.Icc p q).card:ℝ) ≤ U) :
    ‖∑ n ∈ Finset.Icc p q, eK (f n)‖^2 ≤ 2*U^2/(L:ℝ) + 4*U*shiftMean L (phaseCorr f p q) := by
  classical
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  have hU := hLr.trans_le hLU
  let I := Finset.Icc p q
  let S := Finset.Icc (p-(L:ℤ)) q
  let H := Finset.Icc (1:ℤ) L
  let D := Finset.Ico (1:ℤ) L
  let z (n : ℤ) := if n ∈ I then eK (f n) else 0
  let C := phaseCorr f p q
  have hn (d : ℤ) : 0 ≤ C d := norm_nonneg _
  have hm : 0 ≤ shiftMean L C := div_nonneg (sum_nonneg fun h _ => hn h) hLr.le
  by_cases hpq : p ≤ q
  · have hz : ∀ n, n ∉ I → z n = 0 := fun n hn' => by simp only [z,ite_eq_right hn']
    have hzs : (∑ n ∈ I, z n) = ∑ n ∈ I, eK (f n) :=
      sum_congr rfl fun n hi => by simp only [z,ite_eq_left hi]
    let corr (h k : ℤ) := ∑ x ∈ S, z (x+h)*(starRingEnd ℂ) (z (x+k))
    have hcorr (h k : ℤ) (hh : h ∈ H) (hk : k ∈ H) (hlt : k < h) : ‖corr h k‖ = C (h-k) := by
      have hhh := Finset.mem_Icc.mp hh
      have hkk := Finset.mem_Icc.mp hk
      have he := supported_interval_sum_shift (fun n => z (n+(h-k))*(starRingEnd ℂ) (z n))
        p q L k (by omega) hkk.2 (fun n hnot => by rw [hz n hnot]; simp)
      have hc : corr h k = ∑ n ∈ I, z (n+(h-k))*(starRingEnd ℂ) (z n) := by
        rw [← he]
        apply sum_congr rfl
        intro n _
        rw [show n+k+(h-k)=n+h by ring]
      rw [hc]
      dsimp only [z, C, I, phaseCorr]
      simp only [Int.cast_add]
      exact interval_eK_correlation f p q (h-k) (by omega)
    have hd (h : ℤ) (hh : h ∈ H) : (corr h h).re ≤ I.card := by
      have h0 := Finset.mem_Icc.mp hh
      simp only [corr, Complex.re_sum,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
      rw [supported_interval_sum_shift (fun n => ‖z n‖^2) p q L h (by omega) h0.2
        (fun n hn' => by rw [hz n hn']; simp)]
      change (∑ n ∈ I, ‖z n‖^2) ≤ (I.card:ℝ)
      calc
        _ = ∑ _n ∈ I,(1:ℝ) := sum_congr rfl fun n hn' => by simp only [z,ite_eq_left hn',eK_norm,one_pow]
        _ ≤ (I.card:ℝ) := by simp
    have hrow (h : ℤ) (hh : h ∈ H) : (∑ k ∈ H, (corr h k).re) ≤ I.card+2*(∑ d ∈ D,C d) := by
      have hkbound (k : ℤ) (hk : k ∈ H) : (corr h k).re ≤
          (if h=k then (I.card:ℝ) else 0) +
          (if h-k ∈ D then C (h-k) else 0) + (if k-h ∈ D then C (k-h) else 0) := by
        have hhh := Finset.mem_Icc.mp hh
        have hkk := Finset.mem_Icc.mp hk
        rcases lt_trichotomy k h with hlt | rfl | hgt
        · have hpos : h-k ∈ D := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
          have hneg : k-h ∉ D := fun hu => by have := (Finset.mem_Ico.mp hu).1; omega
          simpa only [ite_eq_right hlt.ne',ite_eq_left hpos,ite_eq_right hneg,zero_add,add_zero]
            using (show (corr h k).re ≤ C (h-k) from (Complex.re_le_norm _).trans_eq (hcorr h k hh hk hlt))
        · have hzero : (0:ℤ) ∉ D := by simp [D]
          simpa only [ite_true,sub_self,ite_eq_right hzero,add_zero] using hd k hk
        · have hpos : k-h ∈ D := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
          have hneg : h-k ∉ D := fun hu => by have := (Finset.mem_Ico.mp hu).1; omega
          have he : ‖corr h k‖ = ‖corr k h‖ :=
            correlation_norm_symm S (fun x => z (x+h)) (fun x => z (x+k))
          simpa only [ite_eq_right hgt.ne,ite_eq_left hpos,ite_eq_right hneg,zero_add]
            using (show (corr h k).re ≤ C (k-h) from (Complex.re_le_norm _).trans_eq (he.trans (hcorr k h hk hh hgt)))
      have hsum := sum_le_sum hkbound
      simp only [sum_add_distrib] at hsum
      have hdiag : (∑ k ∈ H, if h=k then (I.card:ℝ) else 0) = I.card := by simp [hh]
      rw [hdiag] at hsum
      have hminus := shifted_indicator_sum H D (fun k => h-k) (fun _ _ he => by dsimp at he; omega) C (fun d _ => hn d)
      have hplus := shifted_indicator_sum H D (fun k => k-h) (fun _ _ he => by dsimp at he; omega) C (fun d _ => hn d)
      linarith only [hsum,hminus,hplus]
    have hH : H.Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by exact_mod_cast hL⟩⟩
    have hb := matrix_row_bound S H hH (fun x h => z (x+h)) (∑ n ∈ I,z n)
      (I.card+2*(∑ d ∈ D,C d)) (fun h hh => supported_interval_sum_shift z p q L h
        (by have := (Finset.mem_Icc.mp hh).1; omega) (Finset.mem_Icc.mp hh).2 hz)
      (fun h hh => by simpa only [corr,Complex.re_sum] using hrow h hh)
    have hcH : H.card = L := by simp [H,Int.card_Icc]
    have hcS : S.card = I.card + L := by
      simp only [S,I,Int.card_Icc]
      omega
    rw [hcH,hcS, hzs,Nat.cast_add] at hb
    have htot : 0 ≤ ∑ d ∈ D,C d := sum_nonneg fun d _ => hn d
    have hbd : ((I.card:ℝ)+L)*(I.card+2*(∑ d ∈ D,C d)) ≤
        (2*U)*(U+2*(∑ d ∈ D,C d)) := by gcongr; linarith only [hs,hLU]
    change _ ≤ 2*U^2/(L:ℝ) + 4*U*((∑ d ∈ D,C d)/(L:ℝ))
    apply (mul_le_mul_iff_right₀ hLr).mp
    calc
      _ ≤ (2*U)*(U+2*(∑ d ∈ D,C d)) := hb.trans hbd
      _ = _ := by field_simp; ring
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hpq),sum_empty,norm_zero,zero_pow (by decide : 2≠0)]
    change 0 ≤ 2*U^2/(L:ℝ) + 4*U*shiftMean L C
    positivity

theorem shiftMean_nonneg (L : ℕ) (F : ℤ → ℝ) (h : ∀ d ∈ Ico (1:ℤ) L, 0 ≤ F d) :
    0 ≤ shiftMean L F := div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

theorem shiftMean_mono (L : ℕ) {F G : ℤ → ℝ}
    (h : ∀ d ∈ Ico (1:ℤ) L, F d ≤ G d) : shiftMean L F ≤ shiftMean L G :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem shiftMean_add (L : ℕ) (F G : ℤ → ℝ) :
    shiftMean L (fun h => F h + G h) = shiftMean L F + shiftMean L G := by
  simp only [shiftMean,sum_add_distrib,add_div]

theorem shiftMean_mul (L : ℕ) (z : ℝ) (F : ℤ → ℝ) :
    shiftMean L (fun h => z * F h) = z * shiftMean L F := by
  simp only [shiftMean,←mul_sum,mul_div_assoc]

private theorem shift_card (L : ℕ) : (Ico (1:ℤ) L).card ≤ L := by
  simp only [Int.card_Ico]
  omega

theorem shiftMean_const (L : ℕ) {c : ℝ} (hc : 0 ≤ c) : shiftMean L (fun _ => c) ≤ c := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simpa [shiftMean] using hc
  unfold shiftMean
  rw [div_le_iff₀ (by exact_mod_cast hL : 0 < (L:ℝ))]
  simp only [sum_const,nsmul_eq_mul]
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast shift_card L) hc

theorem shiftMean_square (L : ℕ) (F : ℤ → ℝ) :
    (shiftMean L F)^2 ≤ shiftMean L (fun h => (F h)^2) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [shiftMean]
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  let D := Ico (1:ℤ) L
  have hh := sq_sum_le_card_mul_sum_sq (s := D) (f := F)
  have hc : (D.card:ℝ) ≤ L := by exact_mod_cast shift_card L
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hc (sum_nonneg fun i _ => sq_nonneg (F i)))
  unfold shiftMean
  rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos hl) hl]
  nlinarith only [mul_le_mul_of_nonneg_right hh' hl.le]

private theorem shiftMean_fourth (L : ℕ) (F : ℤ → ℝ) :
    (shiftMean L F)^4 ≤ shiftMean L (fun h => (F h)^4) := by
  have h := shiftMean_square L F
  have h' := shiftMean_square L (fun h => F h^2)
  simp only [←pow_mul,show 2*2=4 by decide] at h'
  rw [show 4=2*2 by decide,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans h'

def phaseSize (U : ℝ) (f : ℝ → ℝ) (p q : ℤ) : ℝ :=
  ‖∑ n ∈ Icc p q, eK (f n)‖ / U

def phaseShift (h : ℤ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - f (x+h)

theorem normalized_vdc_mean (f : ℝ → ℝ) (p q : ℤ) (L : ℕ)
    (hL : 1 ≤ L) {U : ℝ} (hLU : (L:ℝ) ≤ U) (hs : ((Icc p q).card:ℝ) ≤ U) :
    phaseSize U f p q ^ 2 ≤ 2*(1/(L:ℝ)) +
      4*shiftMean L (fun h => phaseSize U (phaseShift h f) p (q-h)) := by
  have hU : 0 < U := (show 0 < (L:ℝ) by exact_mod_cast hL).trans_le hLU
  have h := interval_vdc_mean f p q L hL hLU hs
  unfold phaseSize
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hU)).mpr
  apply h.trans_eq
  dsimp only [phaseShift,phaseCorr,shiftMean]
  rw [←Finset.sum_div]
  field_simp

private theorem vdc_moment_step (f : ℝ → ℝ) (p q : ℤ) (L : ℕ)
    (hL : 1 ≤ L) {U : ℝ} (hLU : (L:ℝ) ≤ U) (hs : ((Icc p q).card:ℝ) ≤ U) :
    let X := 1/(L:ℝ)
    let Z := phaseSize U f p q
    let Y := fun h => phaseSize U (phaseShift h f) p (q-h)
    Z^2 ≤ 4*(X + shiftMean L Y) ∧
    Z^4 ≤ 32*(X^2 + shiftMean L (fun h => Y h^2)) ∧
    Z^8 ≤ 2048*(X^4 + shiftMean L (fun h => Y h^4)) := by
  intro X Z Y
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hm : 0 ≤ shiftMean L Y := shiftMean_nonneg _ _ fun h _ => div_nonneg (norm_nonneg _)
    ((show 0 < (L:ℝ) by exact_mod_cast hL).le.trans hLU)
  have h2 : Z^2 ≤ 4*(X+shiftMean L Y) := by
    have h := normalized_vdc_mean f p q L hL hLU hs
    change Z^2 ≤ 2*X+4*shiftMean L Y at h
    linarith only [h,hX]
  have hs2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
  have hh4 : Z^4 ≤ 32*(X^2+(shiftMean L Y)^2) := by
    nlinarith only [hs2,sq_nonneg (X-shiftMean L Y)]
  have hs4 := pow_le_pow_left₀ (pow_nonneg (sq_nonneg Z) 2) (show (Z^2)^2 ≤ _ by
    simpa only [←pow_mul] using hh4) 2
  refine ⟨h2,?_,?_⟩
  · linarith only [hh4,shiftMean_square L Y]
  · nlinarith only [hs4,sq_nonneg (X^2-(shiftMean L Y)^2),shiftMean_fourth L Y]

private theorem shiftMean_affine {F G : ℤ → ℝ} (L : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (hf : ∀ h ∈ Ico (1:ℤ) L, F h ≤ a+b*G h) :
    shiftMean L F ≤ a+b*shiftMean L G := by
  apply (shiftMean_mono L hf).trans
  rw [shiftMean_add,shiftMean_mul]
  exact add_le_add_left (shiftMean_const L ha) _

def threeShiftMean (L₁ L₂ L₃ : ℕ) (F : ℤ → ℤ → ℤ → ℝ) : ℝ :=
  shiftMean L₁ (fun a => shiftMean L₂ (fun b => shiftMean L₃ (F a b)))

private theorem smaller_card (p q h : ℤ) (hh : 1 ≤ h) :
    ((Icc p (q-h)).card:ℝ) ≤ (Icc p q).card :=
  Nat.cast_le.mpr (card_le_card (Icc_subset_Icc le_rfl (by omega)))

theorem three_vdc_means (f : ℝ → ℝ) (p q : ℤ) (L₁ L₂ L₃ : ℕ)
    (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) (h₃ : 1 ≤ L₃) {U : ℝ}
    (hu₁ : (L₁:ℝ) ≤ U) (hu₂ : (L₂:ℝ) ≤ U) (hu₃ : (L₃:ℝ) ≤ U)
    (hs : ((Icc p q).card:ℝ) ≤ U) :
    let Y := fun a b c => phaseSize U (phaseShift c (phaseShift b (phaseShift a f))) p (q-a-b-c)
    phaseSize U f p q ^ 8 ≤ 2048*((1/(L₁:ℝ))^4 +
      32*((1/(L₂:ℝ))^2+4/(L₃:ℝ)) + 128*threeShiftMean L₁ L₂ L₃ Y) := by
  intro Y
  let Z₁ := fun a => phaseSize U (phaseShift a f) p (q-a)
  let Z₂ := fun a b => phaseSize U (phaseShift b (phaseShift a f)) p (q-a-b)
  have hdepth₃ (a : ℤ) (ha : a ∈ Ico (1:ℤ) L₁) (b : ℤ) (hb : b ∈ Ico (1:ℤ) L₂) :
      Z₂ a b ^ 2 ≤ 4/(L₃:ℝ)+4*shiftMean L₃ (Y a b) := by
    have hsz := (smaller_card p (q-a) b (mem_Ico.mp hb).1).trans
      ((smaller_card p q a (mem_Ico.mp ha).1).trans hs)
    have H := (vdc_moment_step (phaseShift b (phaseShift a f)) p (q-a-b) L₃ h₃ hu₃ hsz).1
    change Z₂ a b ^ 2 ≤ 4*(1/(L₃:ℝ)+shiftMean L₃ (Y a b)) at H
    exact H.trans_eq (by ring)
  have hdepth₂ (a : ℤ) (ha : a ∈ Ico (1:ℤ) L₁) : Z₁ a ^ 4 ≤
      32*((1/(L₂:ℝ))^2+4/(L₃:ℝ)) + 128*shiftMean L₂ (fun b => shiftMean L₃ (Y a b)) := by
    have hs' := (smaller_card p q a (mem_Ico.mp ha).1).trans hs
    have H := (vdc_moment_step (phaseShift a f) p (q-a) L₂ h₂ hu₂ hs').2.1
    have H' := shiftMean_affine L₂ (by positivity : 0 ≤ 4/(L₃:ℝ)) (hdepth₃ a ha)
    change Z₁ a ^ 4 ≤ 32*((1/(L₂:ℝ))^2 + shiftMean L₂ (fun b => Z₂ a b ^ 2)) at H
    linarith only [H,H']
  have htop := (vdc_moment_step f p q L₁ h₁ hu₁ hs).2.2
  have H := shiftMean_affine L₁ (by positivity : 0 ≤ 32*((1/(L₂:ℝ))^2+4/(L₃:ℝ))) hdepth₂
  change phaseSize U f p q ^ 8 ≤ 2048*((1/(L₁:ℝ))^4 + shiftMean L₁ (fun a => Z₁ a^4)) at htop
  change shiftMean L₁ (fun a => Z₁ a ^ 4) ≤ _ + 128*threeShiftMean L₁ L₂ L₃ Y at H
  linarith only [htop,H]

def shiftRoot (h : ℤ) : ℝ := Real.sqrt (h:ℝ)
def shiftInvRoot (h : ℤ) : ℝ := 1/Real.sqrt (h:ℝ)

theorem shiftMean_root (L : ℕ) : shiftMean L shiftRoot ≤ Real.sqrt L := by
  apply (shiftMean_mono L (G := fun _ => Real.sqrt L) (fun d hd => ?_)).trans
    (shiftMean_const L (Real.sqrt_nonneg _))
  exact Real.sqrt_le_sqrt (by exact_mod_cast (mem_Ico.mp hd).2.le)

private theorem inverse_root_sum (n : ℕ) :
    ∑ i ∈ Ico (1:ℤ) ((n:ℤ)+1), shiftInvRoot i ≤ 2*Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcast : ((n+1:ℕ):ℤ) = (n:ℤ)+1 := by push_cast; rfl
    rw [hcast,←Finset.insert_Ico_right_eq_Ico_add_one (show (1:ℤ) ≤ n+1 by omega),
      sum_insert Finset.right_notMem_Ico]
    have hs : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have hrec : 1/Real.sqrt ((n:ℝ)+1) ≤ 2*(Real.sqrt ((n:ℝ)+1)-Real.sqrt n) := by
      apply (div_le_iff₀ hs).mpr
      nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1),Real.sq_sqrt (Nat.cast_nonneg n),
        sq_nonneg (Real.sqrt ((n:ℝ)+1)-Real.sqrt n)]
    simp only [shiftInvRoot,Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.cast_succ]
    dsimp only [shiftInvRoot] at ih
    linarith only [hrec,ih]

theorem shiftMean_invRoot (L : ℕ) (hL : 1 ≤ L) : shiftMean L shiftInvRoot ≤ 2/Real.sqrt L := by
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  apply (div_le_iff₀ hLr).mpr
  have hsub : Ico (1:ℤ) L ⊆ Ico (1:ℤ) (L+1) := Ico_subset_Ico_right (by omega)
  calc
    _ ≤ ∑ i ∈ Ico (1:ℤ) (L+1), shiftInvRoot i := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))
    _ ≤ 2*Real.sqrt L := inverse_root_sum L
    _ = _ := by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hLr)]
      nlinarith only [Real.sq_sqrt hLr.le]

private theorem shiftMean_mul_right (L : ℕ) (z : ℝ) (F : ℤ → ℝ) :
    shiftMean L (fun h => F h*z) = shiftMean L F*z := by
  simp only [shiftMean,←sum_mul]
  ring

private theorem threeShift_separable (L₁ L₂ L₃ : ℕ) (u : ℝ) (F G H : ℤ → ℝ) :
    threeShiftMean L₁ L₂ L₃ (fun a b c => u*F a*G b*H c) =
      u*shiftMean L₁ F*shiftMean L₂ G*shiftMean L₃ H := by
  simp only [threeShiftMean,shiftMean_mul,shiftMean_mul_right]

private theorem threeShift_add (L₁ L₂ L₃ : ℕ) (F G : ℤ → ℤ → ℤ → ℝ) :
    threeShiftMean L₁ L₂ L₃ (fun a b c => F a b c+G a b c) =
      threeShiftMean L₁ L₂ L₃ F+threeShiftMean L₁ L₂ L₃ G := by
  simp only [threeShiftMean,shiftMean_add]

private theorem threeShift_mono (L₁ L₂ L₃ : ℕ) {F G : ℤ → ℤ → ℤ → ℝ}
    (h : ∀ a ∈ Ico (1:ℤ) L₁, ∀ b ∈ Ico (1:ℤ) L₂, ∀ c ∈ Ico (1:ℤ) L₃, F a b c ≤ G a b c) :
    threeShiftMean L₁ L₂ L₃ F ≤ threeShiftMean L₁ L₂ L₃ G :=
  shiftMean_mono _ fun a ha => shiftMean_mono _ fun b hb => shiftMean_mono _ (h a ha b hb)

set_option maxHeartbeats 650000 in
theorem fifth_leaf_average (f : ℕ → ℝ → ℝ) (p q : ℤ) (L₁ L₂ L₃ : ℕ)
    (h₁ : 1 ≤ L₁) (h₂ : 1 ≤ L₂) (h₃ : 1 ≤ L₃) {U lam A : ℝ} (hU : 0 < U)
    (hlam : 0 < lam) (hA : 1 ≤ A) (hs : ((Icc p q).card:ℝ) ≤ U)
    (hd : ∀ j < 5, ∀ t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1), HasDerivAt (f j) (f (j+1) t) t)
    (h5 : ∀ t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1), lam ≤ f 5 t ∧ f 5 t ≤ A*lam) :
    let Y := fun a b c => phaseSize U (phaseShift c (phaseShift b (phaseShift a (f 0)))) p (q-a-b-c)
    threeShiftMean L₁ L₂ L₃ Y ≤
      (8*A*Real.sqrt lam)*Real.sqrt L₁*Real.sqrt L₂*Real.sqrt L₃ +
      (8/(U*Real.sqrt lam))*(2/Real.sqrt L₁)*(2/Real.sqrt L₂)*(2/Real.sqrt L₃) := by
  intro Y
  let α := 8*A*Real.sqrt lam
  let β := 8/(U*Real.sqrt lam)
  have hA0 := zero_lt_one.trans_le hA
  let F := fun a b c => α*shiftRoot a*shiftRoot b*shiftRoot c
  let G := fun a b c => β*shiftInvRoot a*shiftInvRoot b*shiftInvRoot c
  have hpoint (a b c : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
      Y a b c ≤ F a b c+G a b c := by
    have ha0 : 0 < (a:ℝ) := by exact_mod_cast ha
    have hb0 : 0 < (b:ℝ) := by exact_mod_cast hb
    have hc0 : 0 < (c:ℝ) := by exact_mod_cast hc
    have he := fifth_derivative_leaf hc hb ha f hlam hA hs hd h5
    have hQ : q-a-b-c=q-(c+b+a) := by ring
    change ‖∑ n ∈ Icc p (q-a-b-c),eK (backwardDifferences [(c:ℝ),b,a] (f 0) n)‖/U ≤ _
    rw [hQ]
    apply (div_le_div_of_nonneg_right he hU.le).trans_eq
    dsimp only [F,G,α,β,shiftRoot,shiftInvRoot]
    rw [Real.sqrt_mul hlam.le,Real.sqrt_mul (mul_pos hc0 hb0).le,Real.sqrt_mul hc0.le]
    field_simp
  have hav := threeShift_mono L₁ L₂ L₃ (G := fun a b c => F a b c+G a b c)
    (fun a ha b hb c hc => hpoint a b c (mem_Ico.mp ha).1 (mem_Ico.mp hb).1 (mem_Ico.mp hc).1)
  rw [threeShift_add,threeShift_separable L₁ L₂ L₃ α shiftRoot shiftRoot shiftRoot,
    threeShift_separable L₁ L₂ L₃ β shiftInvRoot shiftInvRoot shiftInvRoot] at hav
  apply hav.trans
  have hnR (L : ℕ) : 0 ≤ shiftMean L shiftRoot := shiftMean_nonneg _ _ fun _ _ => Real.sqrt_nonneg _
  have hnI (L : ℕ) : 0 ≤ shiftMean L shiftInvRoot :=
    shiftMean_nonneg _ _ fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have mul3 (x a b c a' b' c' : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') : x*a*b*c ≤ x*a'*b'*c' := by
    have ha' := ha.trans h1
    have hb' := hb.trans h2
    gcongr
  exact add_le_add
    (mul3 α _ _ _ _ _ _ (by dsimp [α]; positivity) (hnR _) (hnR _) (hnR _)
      (shiftMean_root _) (shiftMean_root _) (shiftMean_root _))
    (mul3 β _ _ _ _ _ _ (by dsimp [β]; positivity) (hnI _) (hnI _) (hnI _)
      (shiftMean_invRoot _ h₁) (shiftMean_invRoot _ h₂) (shiftMean_invRoot _ h₃))

private theorem eighth_root_estimate {Z X Y A : ℝ} (hZ : 0 ≤ Z) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hA : 1 ≤ A) (hh : Z^8 ≤ (8:ℝ)^8*A*(X^8+Y^8)) : Z ≤ 16*A*(X+Y) := by
  have hA0 := zero_lt_one.trans_le hA
  have hXY := add_nonneg hX hY
  have hS : X^8+Y^8 ≤ 2*(X+Y)^8 := by
    have hx := pow_le_pow_left₀ hX (le_add_of_nonneg_right hY) 8
    have hy := pow_le_pow_left₀ hY (le_add_of_nonneg_left hX) 8
    linarith only [hx,hy]
  have hA8 : A ≤ A^8 := by
    simpa only [pow_one] using pow_le_pow_right₀ hA (by decide : 1 ≤ 8)
  apply (pow_le_pow_iff_left₀ hZ (by positivity : 0 ≤ 16*A*(X+Y)) (by decide : 8≠0)).mp
  apply hh.trans
  calc
    _ ≤ (8:ℝ)^8*A*(2*(X+Y)^8) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = ((8:ℝ)^8*2*A)*(X+Y)^8 := by ring
    _ ≤ ((16:ℝ)^8*A^8)*(X+Y)^8 := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hXY _)
      nlinarith only [hA8,hA0]
    _ = _ := by ring

private theorem size_le_one (f : ℝ → ℝ) (p q : ℤ) {U : ℝ} (hU : 0 < U)
    (hs : ((Icc p q).card:ℝ) ≤ U) : phaseSize U f p q ≤ 1 := by
  apply (div_le_one hU).mpr
  have hh := norm_sum_le (Icc p q) (fun n : ℤ => eK (f (n:ℝ)))
  simpa only [eK_norm,sum_const,nsmul_eq_mul,mul_one] using hh.trans (by simpa only [eK_norm,sum_const,nsmul_eq_mul,mul_one] using hs)

private theorem eighth_moment_numeric {Z T X Y A : ℝ} (hX : 0 ≤ X) (hsmall : X ≤ A*X)
    (hlarge : Y ≤ A*Y) (hfirst : Z ≤ 2048*(X+32*(X+4*X)+128*T)) (hleaf : T ≤ 16*A*X+64*Y) :
    Z ≤ (8:ℝ)^8*A*(X+Y) := by
  nlinarith only [hfirst,hleaf,hsmall,hlarge,hX]

private theorem fifth_discrete_size (f : ℕ → ℝ → ℝ) (p q : ℤ) (k : ℕ)
    {U lam A : ℝ} (hU : 0 < U) (hk : 1 ≤ k) (hA : 1 ≤ A)
    (hs : ((Icc p q).card:ℝ) ≤ U) (hlo : 1/(k:ℝ)^30 ≤ lam) (hhi : lam ≤ 4/(k:ℝ)^30)
    (hd : ∀ j < 5, ∀ t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1), HasDerivAt (f j) (f (j+1) t) t)
    (h5 : ∀ t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1), lam ≤ f 5 t ∧ f 5 t ≤ A*lam) :
    phaseSize U (f 0) p q ≤ 16*A*(1/(k:ℝ)+(k:ℝ)/U^(1/8:ℝ)) := by
  let K : ℝ := k
  have hK1 : 1 ≤ K := by dsimp [K]; exact_mod_cast hk
  have hK := zero_lt_one.trans_le hK1
  have hA0 := zero_lt_one.trans_le hA
  have hlam : 0 < lam := (by positivity : 0 < 1/K^30).trans_le hlo
  have hroot : (U^(1/8:ℝ))^8 = U := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hU.le]
    norm_num
  by_cases hcap : K^8 ≤ U
  · let Y := fun a b c => phaseSize U (phaseShift c (phaseShift b (phaseShift a (f 0)))) p (q-a-b-c)
    have hcap' (j : ℕ) (hj : j ≤ 8) : ((k^j:ℕ):ℝ) ≤ U := by
      rw [Nat.cast_pow]; exact (pow_le_pow_right₀ hK1 hj).trans hcap
    have hfirst := three_vdc_means (f 0) p q (k^2) (k^4) (k^8) (one_le_pow₀ hk)
      (one_le_pow₀ hk) (one_le_pow₀ hk) (hcap' _ (by decide)) (hcap' _ (by decide)) (hcap' _ (by decide)) hs
    have hleaf := fifth_leaf_average f p q (k^2) (k^4) (k^8) (one_le_pow₀ hk) (one_le_pow₀ hk)
      (one_le_pow₀ hk) hU hlam hA hs hd h5
    change threeShiftMean (k^2) (k^4) (k^8) Y ≤ _ at hleaf
    simp only [Nat.cast_pow] at hfirst
    change phaseSize U (f 0) p q ^ 8 ≤ 2048*((1/(K^2))^4 +
      32*((1/(K^4))^2+4/(K^8)) + 128*threeShiftMean (k^2) (k^4) (k^8) Y) at hfirst
    have hS2 : Real.sqrt (K^2) = K := Real.sqrt_sq hK.le
    have hS4 : Real.sqrt (K^4) = K^2 := by
      simpa only [←pow_mul] using Real.sqrt_sq (pow_nonneg hK.le 2)
    have hS8 : Real.sqrt (K^8) = K^4 := by
      simpa only [←pow_mul] using Real.sqrt_sq (pow_nonneg hK.le 4)
    simp only [Nat.cast_pow] at hleaf
    change threeShiftMean (k^2) (k^4) (k^8) Y ≤
      8*A*Real.sqrt lam*Real.sqrt (K^2)*Real.sqrt (K^4)*Real.sqrt (K^8) +
        (8/(U*Real.sqrt lam))*(2/Real.sqrt (K^2))*(2/Real.sqrt (K^4))*(2/Real.sqrt (K^8)) at hleaf
    rw [hS2,hS4,hS8] at hleaf
    have hr : Real.sqrt lam ≤ 2/K^15 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt hlam.le,div_pow,←pow_mul]
      norm_num
      exact hhi
    have hr' : 1/K^15 ≤ Real.sqrt lam := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hlam.le,div_pow,one_pow,←pow_mul]
      exact hlo
    have hrβ : 8/(U*Real.sqrt lam) ≤ (8/U)*K^15 := by
      rw [←div_div]
      apply (div_le_iff₀ (Real.sqrt_pos.mpr hlam)).mpr
      have h1 := (div_le_iff₀ (pow_pos hK 15)).mp hr'
      calc
        8/U ≤ (8/U)*(Real.sqrt lam*K^15) := le_mul_of_one_le_right (by positivity) h1
        _ = _ := by ring
    have hly : threeShiftMean (k^2) (k^4) (k^8) Y ≤ 16*A/K^8+64*(K^8/U) := by
      apply hleaf.trans
      calc
        _ ≤ 8*A*(2/K^15)*K*K^2*K^4 + ((8/U)*K^15)*(2/K)*(2/K^2)*(2/K^4) := by gcongr
        _ = _ := by field_simp; ring
    have hdiag : (1/K^2)^4=1/K^8 := by rw [div_pow,one_pow,←pow_mul]
    have hdiag' : (1/K^4)^2=1/K^8 := by rw [div_pow,one_pow,←pow_mul]
    have hsmall : 1/K^8 ≤ A*(1/K^8) := le_mul_of_one_le_left (by positivity) hA
    have hlarge : K^8/U ≤ A*(K^8/U) := le_mul_of_one_le_left (by positivity) hA
    have hposX : 0 ≤ 1/K^8 := by positivity
    rw [hdiag,hdiag'] at hfirst
    apply eighth_root_estimate (div_nonneg (norm_nonneg _) hU.le) (by positivity) (by positivity) hA
    change phaseSize U (f 0) p q ^ 8 ≤ (8:ℝ)^8*A*((1/K)^8+(K/U^(1/8:ℝ))^8)
    rw [div_pow (1:ℝ) K 8,one_pow,div_pow K (U^(1/8:ℝ)) 8,hroot]
    rw [show 4/K^8=4*(1/K^8) by ring] at hfirst
    rw [show 16*A/K^8=16*A*(1/K^8) by ring] at hly
    exact eighth_moment_numeric hposX hsmall hlarge hfirst hly
  · have hKroot : U^(1/8:ℝ) ≤ K := by
      apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hU.le _) hK.le (by decide : 8≠0)).mp
      rw [hroot]
      exact (lt_of_not_ge hcap).le
    have hone := (one_le_div (Real.rpow_pos_of_pos hU _)).mpr hKroot
    apply (size_le_one (f 0) p q hU hs).trans
    have hsum : 1 ≤ 1/K+K/U^(1/8:ℝ) := by linarith only [hone, (by positivity : 0 ≤ 1/K)]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hA]) hsum

/-- Full classical fifth derivative estimate for a signed derivative chain.
The length scale U need only dominate the number of integers. -/
theorem fifth_derivative_signed (f : ℕ → ℝ → ℝ) (p q : ℤ) {U lam A : ℝ}
    (hU : 0 < U) (hlam : 0 < lam) (hA : 1 ≤ A) (hs : ((Icc p q).card:ℝ) ≤ U)
    (hd : ∀ j < 5, ∀ t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1), HasDerivAt (f j) (f (j+1) t) t)
    (h5 : ∀ t ∈ Set.Icc (p:ℝ) ((q:ℝ)+1), lam ≤ f 5 t ∧ f 5 t ≤ A*lam) :
    ‖∑ n ∈ Icc p q, eK (f 0 n)‖ ≤
      32*A*(U*lam^(1/30:ℝ) + U^(7/8:ℝ)*lam^(-(1/30:ℝ))) := by
  have hA0 := zero_lt_one.trans_le hA
  let Y := lam ^ (-(1/30:ℝ))
  have hY : 0 < Y := Real.rpow_pos_of_pos hlam _
  have hroot : 0 < U^(1/8:ℝ) := Real.rpow_pos_of_pos hU _
  have hrec : 1/Y = lam^(1/30:ℝ) := by simp [Y,Real.rpow_neg hlam.le]
  have unitBound : phaseSize U (f 0) p q ≤ 32*A*(1/Y + Y/U^(1/8:ℝ)) := by
    by_cases hsmall : 30 ≤ Y
    · let k := ⌈Y⌉₊
      have hKlo : Y ≤ (k:ℝ) := Nat.le_ceil _
      have hKhi : (k:ℝ) ≤ (31/30:ℝ) * Y := by
        have h := Nat.ceil_lt_add_one hY.le
        change (⌈Y⌉₊:ℝ) ≤ _
        linarith only [h,hsmall]
      have hk : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ (k:ℝ) by linarith only [hsmall,hKlo])
      have hk0 : 0 < (k:ℝ) := hY.trans_le hKlo
      have hYpow : Y^30 * lam = 1 := by
        dsimp [Y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
        norm_num [Real.rpow_neg_one,hlam.ne']
      have hlo : 1/(k:ℝ)^30 ≤ lam := by
        apply (div_le_iff₀ (pow_pos hk0 30)).mpr
        have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hY.le hKlo 30) hlam.le
        linarith only [hYpow,h]
      have hhi : lam ≤ 4/(k:ℝ)^30 := by
        apply (le_div_iff₀ (pow_pos hk0 30)).mpr
        have h := pow_le_pow_left₀ hk0.le hKhi 30
        rw [mul_pow] at h
        have hratio : (31/30:ℝ)^30 ≤ 4 := by norm_num
        have h' := mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right hratio
          (pow_nonneg hY.le 30))) hlam.le
        linarith only [h',hYpow]
      apply (fifth_discrete_size f p q k hU hk hA hs hlo hhi hd h5).trans
      have h1 := div_le_div_of_nonneg_left zero_le_one hY hKlo
      have h2 := div_le_div_of_nonneg_right (show (k:ℝ) ≤ 2*Y by linarith only [hKhi,hY.le]) hroot.le
      have hsum : 1/(k:ℝ)+(k:ℝ)/U^(1/8:ℝ) ≤ 2*(1/Y+Y/U^(1/8:ℝ)) := by
        simp only [mul_div_assoc] at h2
        linarith only [h1,h2,show 0 ≤ 1/Y by positivity]
      calc
        _ ≤ 16*A*(2*(1/Y+Y/U^(1/8:ℝ))) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := by ring
    · apply (size_le_one (f 0) p q hU hs).trans
      have hY30 := (lt_of_not_ge hsmall).le
      have hpos : 1 ≤ 32 * (1/Y) := by
        rw [←mul_div_assoc,mul_one,one_le_div hY]
        linarith only [hY30]
      have hfirst := le_mul_of_one_le_left (by positivity : 0 ≤ 32*(1/Y)) hA
      nlinarith only [hpos,hfirst,mul_nonneg hA0.le (div_nonneg hY.le hroot.le)]
  have hmul := (div_le_iff₀ hU).mp unitBound
  apply hmul.trans_eq
  have huExp : U/U^(1/8:ℝ) = U^(7/8:ℝ) := by
    rw [show U/U^(1/8:ℝ) = U^(1:ℝ)/U^(1/8:ℝ) by rw [Real.rpow_one], ← Real.rpow_sub hU]
    norm_num
  rw [hrec,←huExp]
  dsimp only [Y]
  ring

/-- The classical two-term fifth derivative test (Rivat–Sargos, Lemma 9).
The interval may have arbitrary real endpoints. All differentiability
and bound assumptions are imposed on the original closed interval. -/
theorem fifth_derivative_test (a b : ℝ) (hlen : 1 ≤ b-a) {lam A : ℝ}
    (hlam : 0 < lam) (hA : 1 ≤ A) (f : ℝ → ℝ) (hf : ContDiffOn ℝ 5 f (Set.Icc a b))
    (h5 : ∀ t ∈ Set.Icc a b,
      |iteratedDerivWithin 5 f (Set.Icc a b) t| ∈ Set.Icc lam (A*lam)) :
    ‖∑ n ∈ Icc ⌈a⌉ ⌊b⌋, eK (f n)‖ ≤
      64*A*((b-a)*lam^(1/30:ℝ) + (b-a)^(7/8:ℝ)*lam^(-(1/30:ℝ))) := by
  have hab : a < b := by linarith only [hlen]
  have hL : 0 < b-a := sub_pos.mpr hab
  have hA0 := zero_lt_one.trans_le hA
  let p : ℤ := ⌈a⌉
  let q : ℤ := ⌊b⌋
  let U := 2*(b-a)
  have hU : 0 < U := by dsimp [U]; positivity
  have hp : a ≤ (p:ℝ) := Int.le_ceil _
  have hq : (q:ℝ) ≤ b := Int.floor_le _
  have hs : ((Icc p q).card:ℝ) ≤ U := by
    by_cases hpq : p ≤ q
    · have h1 : ((q+1-p).toNat:ℤ) = q+1-p := Int.toNat_of_nonneg (by omega)
      have h2 : ((q+1-p).toNat:ℝ) = (q:ℝ)+1-p := by exact_mod_cast h1
      rw [Int.card_Icc,h2]
      dsimp [U]
      linarith only [hp,hq,hlen]
    · simpa [Icc_eq_empty_of_lt (lt_of_not_ge hpq)] using hU.le
  obtain ⟨g,hg,heq,hder⟩ := extend_phase_Icc 5 hab hf
  let G := fun j : ℕ => iteratedDeriv j g
  have hband (t : ℝ) : |G 5 t| ∈ Set.Icc lam (A*lam) := by
    change |iteratedDeriv 5 g t| ∈ _
    rw [hder t]
    exact h5 _ (Set.projIcc a b hab.le t).property
  have hchain j (hj : j < 5) (t : ℝ) : HasDerivAt (G j) (G (j+1) t) t := by
    change HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j+1) g t) t
    rw [iteratedDeriv_succ]
    exact ((hg.differentiable_iteratedDeriv j (by exact_mod_cast hj)) t).hasDerivAt
  have hsum : (∑ n ∈ Icc p q, eK (f n)) = ∑ n ∈ Icc p q, eK (G 0 n) := by
    apply sum_congr rfl
    intro n hn
    have hz := mem_Icc.mp hn
    have hx : (n:ℝ) ∈ Set.Icc a b := ⟨hp.trans (by exact_mod_cast hz.1),
      (show (n:ℝ) ≤ q by exact_mod_cast hz.2).trans hq⟩
    simpa [G] using congrArg eK (heq hx).symm
  have hZ : ‖∑ n ∈ Icc p q,eK (G 0 n)‖ ≤
      32*A*(U*lam^(1/30:ℝ)+U^(7/8:ℝ)*lam^(-(1/30:ℝ))) := by
    by_cases hp' : ∀ t, 0 ≤ G 5 t
    · exact fifth_derivative_signed G p q hU hlam hA hs (fun j hj t _ => hchain j hj t)
        (fun t _ => by simpa only [Set.mem_Icc, abs_of_nonneg (hp' t)] using hband t)
    · push Not at hp'
      obtain ⟨s,hneg⟩ := hp'
      have hnon (t : ℝ) : G 5 t ≤ 0 := by
        by_contra! ht
        have hc : ContinuousOn (G 5) Set.univ := (hg.continuous_iteratedDeriv' 5).continuousOn
        obtain ⟨v,_,hv⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ s) (Set.mem_univ t)
          hc (show (0:ℝ) ∈ Set.Icc (G 5 s) (G 5 t) from ⟨hneg.le,ht.le⟩)
        have h := (hband v).1
        rw [hv,abs_zero] at h
        linarith only [h,hlam]
      have hminus := fifth_derivative_signed (fun j t => -G j t) p q hU hlam hA hs
        (fun j hj t _ => (hchain j hj t).neg)
        (fun t _ => by simpa only [Set.mem_Icc,abs_of_nonpos (hnon t)] using hband t)
      rw [← Complex.norm_conj,map_sum]
      simpa only [← eK_neg] using hminus
  rw [hsum]
  apply hZ.trans
  have hpow : U^(7/8:ℝ) ≤ 2*(b-a)^(7/8:ℝ) := by
    dsimp [U]
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hL.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL.le _)
    calc
      _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have hlast := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hlam.le (-(1/30:ℝ)))
  calc
    _ ≤ 32*A*(U*lam^(1/30:ℝ)+(2*(b-a)^(7/8:ℝ))*lam^(-(1/30:ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hlast _) (by positivity)
    _ = _ := by dsimp only [U]; ring

end
end RivatSargos2001
