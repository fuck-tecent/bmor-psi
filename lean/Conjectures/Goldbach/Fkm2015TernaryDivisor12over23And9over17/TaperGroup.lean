import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TaperVariation
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Grouped

/-!
Reduction of a sum with two varying Fourier weights to bounds for
rectangular averages. The axes use one Abel summation each.
-/
noncomputable section
namespace Dwork.FKM
open Finset

private def signs : Finset ℤ := {1,-1}

private lemma sign_abs {s : ℤ} (hs : s ∈ signs) : |s| = 1 := by
  simp only [signs,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl <;> norm_num

private lemma signs_card : signs.card = 2 := by decide

private lemma split_signs (f : ℤ → ℂ) (D : ℕ) :
    (∑ u ∈ Icc (-D:ℤ) D, f u) = f 0 + ∑ s ∈ signs, ∑ u ∈ Icc 1 D, f (s*u) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have he : Icc (-↑(D+1):ℤ) ↑(D+1) =
        insert (-↑(D+1):ℤ) (insert (↑(D+1):ℤ) (Icc (-D:ℤ) D)) := by
      ext x; simp only [mem_Icc,mem_insert]; omega
    rw [he,sum_insert (by simp only [mem_insert,mem_Icc];omega),
      sum_insert (by simp only [mem_Icc];omega), ih]
    simp_rw [sum_Icc_succ_top (a:=1) (b:=D) (by omega), sum_add_distrib]
    simp [signs, show (1:ℤ) ≠ -1 by decide]
    ring

private def axes (D : ℕ) (F G : ℤ → ℂ) : ℂ :=
  F 0 * G 0 +
    F 0 * (∑ t ∈ signs, ∑ v ∈ Icc 1 D, G (t*v)) +
    (∑ s ∈ signs, ∑ u ∈ Icc 1 D, F (s*u)) * G 0

private lemma split_axes (F G K : ℤ → ℂ) (D : ℕ) :
    (∑ u ∈ Icc (-D:ℤ) D, ∑ v ∈ Icc (-D:ℤ) D, F u * G v * K (u*v)) =
      axes D F G * K 0 +
      ∑ s ∈ signs, ∑ t ∈ signs, ∑ u ∈ Icc 1 D, ∑ v ∈ Icc 1 D,
        F (s*u) * G (t*v) * K ((s*t)*((u*v:ℕ):ℤ)) := by
  rw [split_signs]
  simp_rw [split_signs]
  simp only [zero_mul,mul_zero,sum_add_distrib]
  rw [axes,add_mul,add_mul]
  simp only [mul_sum,sum_mul]
  rw [← add_assoc]
  refine congrArg _ (sum_congr rfl fun s _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => sum_congr rfl fun v _ => ?_
  rw [Nat.cast_mul,mul_mul_mul_comm s t]

private lemma abel_norm (D : ℕ) (F : ℕ → ℂ) (w : ℕ → ℝ) (hF : F (D+1) = 0)
    (hw : ∀ j : ℕ, 1 ≤ j → ‖F j - F (j+1)‖ ≤ w j) :
    (∑ j ∈ Icc 1 D, ‖F j‖) ≤ ∑ j ∈ Icc 1 D, (j:ℝ) * w j := by
  by_cases hD : 1 ≤ D
  · let g (n : ℕ) := ((n:ℝ)-1) * ‖F n‖
    have h : (∑ j ∈ Icc 1 D, (g (j+1) - g j)) = 0 := by
      rw [sum_Icc_sub hD]; simp [g,hF]
    rw [← sub_zero (∑ j ∈ Icc 1 D, ‖F j‖), ← h, ← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    calc
      _ = (j:ℝ) * (‖F j‖ - ‖F (j+1)‖) := by unfold g; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((norm_sub_norm_le _ _).trans
        (hw j (mem_Icc.mp hj).1)) (Nat.cast_nonneg _)
  · simp [show D=0 by omega]

theorem twHat_norm_sum {Q T α B : ℝ} (D : ℕ) (hQ : 0 < Q) (hD : Q ≤ D)
    (hT : 1/2 ≤ T) (hTQ : T ≤ Q) (hB : 1 ≤ B) (hα : |α| * T ≤ B)
    {s : ℤ} (hs : |s| = 1) :
    (∑ j ∈ Icc 1 D, ‖twHat Q T α (s*j)‖) ≤ 10^6*B^2*Q*(1+Real.log D) := by
  obtain ⟨w,_,hd,_,hw,_⟩ := twHat_variation D hQ (by linarith : 0 < T) hB
  refine le_trans (abel_norm D (fun j => twHat Q T α (s*j)) w ?_ ?_) hw
  · push_cast
    exact twHat_endpoint hs hD
  intro j hj
  push_cast
  exact hd hQ le_rfl hT le_rfl hTQ hα hs j hj

private lemma off_axis {Q T α X B : ℝ} (D : ℕ) (hQ : 0 < Q) (hD : Q ≤ D) (hX : Q ≤ X)
    (hT : 1/2 ≤ T) (hTQ : T ≤ Q) (hB : 1 ≤ B) (hα : |α| * T ≤ B) :
    ‖∑ s ∈ signs, ∑ j ∈ Icc 1 D, twHat Q T α (s*j)‖ ≤
      2*(10^6*B^2*X*(1+Real.log D)) := by
  have hl := Real.log_natCast_nonneg D
  have h : 10^6*B^2*Q*(1+Real.log D) ≤ 10^6*B^2*X*(1+Real.log D) := by gcongr
  refine (norm_sum_le _ _).trans ?_
  convert sum_le_card_nsmul signs (fun s => ‖∑ j ∈ Icc 1 D, twHat Q T α (s*j)‖)
    _ (fun s hs => (norm_sum_le _ _).trans
      ((twHat_norm_sum D hQ hD hT hTQ hB hα (sign_abs hs)).trans h)) using 1
  rw [nsmul_eq_mul,signs_card]
  norm_num

private lemma axes_cost {Q F α R β X Y B : ℝ} (D : ℕ) (hY : 0<Y) (hB : 1 ≤ B)
    (hR : 1/2 ≤ R) (hb : |β| * R ≤ B)
    (hq : 0 < Q ∧ Q ≤ X ∧ Q ≤ D ∧ 1/2 ≤ F ∧ F ≤ Y ∧ F ≤ Q ∧ R ≤ Q ∧ |α| * F ≤ B) :
    ‖axes D (twHat Q F α) (twHat Q R β)‖ ≤ 10^8*B^2*(1+Real.log D)*(Y+R)*X := by
  obtain ⟨hq,hX,hD,hF,hFY,hFQ,hRQ,ha⟩ := hq
  have hL := Real.log_natCast_nonneg D
  have ht : 0 < X := hq.trans_le hX
  have hr : 0 < R := by linarith
  have h₁ : ‖twHat Q F α 0‖ ≤ 6*Y := (norm_twHat_le hq hF _ _).trans (by gcongr)
  have h₂ := norm_twHat_le hq hR β 0
  have h₃ := off_axis D hq hD hX hF hFQ hB ha
  have h₄ := off_axis D hq hD hX hR hRQ hB hb
  let E := B^2 * (1+Real.log D) * X
  have hr' : R ≤ E := by
    have hc : 1 ≤ B^2 * (1+Real.log D) := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hB) (by linarith)
    exact (hRQ.trans hX).trans (le_mul_of_one_le_left ht.le hc)
  have h₅ := mul_le_mul_of_nonneg_left hr' hY.le
  have h₆ := mul_nonneg hr.le (hr.trans_le hr').le
  rw [axes]
  refine (norm_add_le _ _).trans ?_
  refine le_trans (add_le_add_left (norm_add_le _ _) _) ?_
  rw [norm_mul,norm_mul,norm_mul]
  refine le_trans (add_le_add
    (add_le_add (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))
      (mul_le_mul h₁ h₄ (norm_nonneg _) (by positivity)))
    (mul_le_mul h₃ h₂ (norm_nonneg _) (by positivity))) ?_
  have h₇ := mul_nonneg hY.le (hr.trans_le hr').le
  dsimp only [E] at h₅ h₆ h₇
  linarith only [h₅,h₆,h₇]

private lemma quadrant {ι : Type*} (I : Finset ι) (D : ℕ)
    (Q F α : ι → ℝ) (R β : ℝ) (K : ι → ℤ → ℂ)
    (X Y B Z L₁ L₂ : ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hB : 1 ≤ B) (hR : 1/2 ≤ R)
    (hb : |β| * R ≤ B) (hZ : 1 ≤ Z) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hd : ∀ n ∈ Icc 1 (D^2), (n.divisors.card : ℝ) ≤ Z)
    (hq : ∀ i ∈ I, 0 < Q i ∧ Q i ≤ X ∧ Q i ≤ D ∧ 1/2 ≤ F i ∧ F i ≤ Y ∧
      F i ≤ Q i ∧ R ≤ Q i ∧ |α i| * F i ≤ B)
    (hK : ∀ σ : ℤ, |σ| = 1 → ∀ A ∈ Icc 1 D, ∀ E ∈ Icc 1 D, ∀ b : ι → ℂ,
      (∀ i ∈ I, ‖b i‖ ≤ 1) →
      (∑ w ∈ Icc 1 (A*E), ‖∑ i ∈ I, b i * K i (σ*w)‖^2) ≤
        (L₁ * Real.sqrt ((A:ℝ)*E) + L₂)^2)
    {s t : ℤ} (hs : |s|=1) (ht : |t|=1) :
    ‖∑ i ∈ I, ∑ u ∈ Icc 1 D, ∑ v ∈ Icc 1 D,
      twHat (Q i) (F i) (α i) (s*u) * twHat (Q i) R β (t*v) *
        K i ((s*t)*((u*v:ℕ):ℤ))‖ ≤
      10^12*Z*B^4*(1+Real.log D)^2*(L₁*X^2 + L₂*X*Real.sqrt (Y*R)) := by
  have hR' : 0<R := by linarith
  have hL := Real.log_natCast_nonneg D
  obtain ⟨f,hf,hdf,_,hf₁,hf₂⟩ := twHat_variation D hX hY hB
  obtain ⟨g,hg,hdg,_,hg₁,hg₂⟩ := twHat_variation D hX hR' hB
  have hZ' := zero_le_one.trans hZ
  have hst : |s*t|=1 := by rw [abs_mul,hs,ht,one_mul]
  refine (grouped I D (fun i u => twHat (Q i) (F i) (α i) (s*u))
    (fun i v => twHat (Q i) R β (t*v)) (fun i w => K i ((s*t)*w))
    f g Z L₁ L₂ hZ hL₁ hL₂ hd ?_ ?_ (fun u _ => hf u) (fun v _ => hg v)
    ?_ ?_ (hK _ hst)).trans ?_
  · intro i hi
    push_cast
    exact twHat_endpoint hs (hq i hi).2.2.1
  · intro i hi
    push_cast
    exact twHat_endpoint ht (hq i hi).2.2.1
  · intro i hi u hu
    obtain ⟨hp,hx,_,ha,hy,hfv,_,hα⟩ := hq i hi
    push_cast
    exact hdf hp hx ha hy hfv hα hs u (mem_Icc.mp hu).1
  · intro i hi v hv
    obtain ⟨hp,hx,_,_,_,_,hr,_⟩ := hq i hi
    push_cast
    exact hdg hp hx hR le_rfl hr hb ht v (mem_Icc.mp hv).1
  · have hg₁' : 0 ≤ (∑ v ∈ Icc 1 D, (v:ℝ)*g v) :=
      sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (hg v)
    have hg₂' : 0 ≤ (∑ v ∈ Icc 1 D, Real.sqrt v*g v) :=
      sum_nonneg fun v _ => mul_nonneg (Real.sqrt_nonneg _) (hg v)
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hf₁ hL₁) hg₁ hg₁' (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hf₂ hL₂) hg₂ hg₂' (by positivity))) hZ').trans_eq ?_
    have heq : Real.sqrt (X*Y)*Real.sqrt (X*R) = X*Real.sqrt (Y*R) := by
      rw [← Real.sqrt_mul (by positivity), show X*Y*(X*R) = X^2*(Y*R) by ring,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hX.le]
    linear_combination (10^12*Z*B^4*(1+Real.log D)^2*L₂)*heq

private theorem four_signs {ι : Type*} (I : Finset ι) (f : ι → ℤ → ℤ → ℂ) (c : ℝ)
    (hf : ∀ s ∈ signs, ∀ t ∈ signs, ‖∑ i ∈ I, f i s t‖ ≤ c) :
    ‖∑ i ∈ I, ∑ s ∈ signs, ∑ t ∈ signs, f i s t‖ ≤ 4*c := by
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ signs, ∑ _t ∈ signs, c := by
      refine sum_le_sum fun s hs => ?_
      rw [sum_comm]
      exact (norm_sum_le _ _).trans (sum_le_sum (hf s hs))
    _ = 4*c := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,signs_card];push_cast; ring

theorem twHat_grouped {ι : Type*} (I : Finset ι) (D : ℕ)
    (Q F α : ι → ℝ) (R β : ℝ) (K : ι → ℤ → ℂ)
    (X Y B Z L₁ L₂ H : ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hB : 1 ≤ B) (hR : 1/2 ≤ R)
    (hb : |β| * R ≤ B) (hZ : 1 ≤ Z) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hd : ∀ n ∈ Icc 1 (D^2), (n.divisors.card : ℝ) ≤ Z)
    (hq : ∀ i ∈ I, 0 < Q i ∧ Q i ≤ X ∧ Q i ≤ D ∧ 1/2 ≤ F i ∧ F i ≤ Y ∧
      F i ≤ Q i ∧ R ≤ Q i ∧ |α i| * F i ≤ B)
    (h0 : (∑ i ∈ I, ‖K i 0‖) ≤ H)
    (hK : ∀ σ : ℤ, |σ| = 1 → ∀ A ∈ Icc 1 D, ∀ E ∈ Icc 1 D, ∀ b : ι → ℂ,
      (∀ i ∈ I, ‖b i‖ ≤ 1) →
      (∑ w ∈ Icc 1 (A*E), ‖∑ i ∈ I, b i * K i (σ*w)‖^2) ≤
        (L₁ * Real.sqrt ((A:ℝ)*E) + L₂)^2) :
    ‖∑ i ∈ I, ∑ u ∈ Icc (-D:ℤ) D, ∑ v ∈ Icc (-D:ℤ) D,
        twHat (Q i) (F i) (α i) u * twHat (Q i) R β v * K i (u*v)‖ ≤
      10^8*B^2*(1+Real.log D)*(Y+R)*X*H +
      10^13*Z*B^4*(1+Real.log D)^2*(L₁*X^2 + L₂*X*Real.sqrt (Y*R)) := by
  have hR' : 0<R := by linarith
  have hL := Real.log_natCast_nonneg D
  have hZ' := zero_le_one.trans hZ
  let c := 10^12*Z*B^4*(1+Real.log D)^2*(L₁*X^2 + L₂*X*Real.sqrt (Y*R))
  let A := 10^8*B^2*(1+Real.log D)*(Y+R)*X
  let f (i : ι) := twHat (Q i) (F i) (α i)
  let g (i : ι) := twHat (Q i) R β
  let rect (i : ι) (s t : ℤ) := ∑ u ∈ Icc 1 D, ∑ v ∈ Icc 1 D,
    f i (s*u) * g i (t*v) * K i ((s*t)*((u*v:ℕ):ℤ))
  have hn : 0 ≤ A := by unfold A; positivity
  have haxes : ‖∑ i ∈ I, axes D (f i) (g i) * K i 0‖ ≤ A*H := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h0 hn))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (axes_cost D hY hB hR hb (hq i hi)) (norm_nonneg _)
  have hrect : ‖∑ i ∈ I, ∑ s ∈ signs, ∑ t ∈ signs, rect i s t‖ ≤ 4*c := by
    refine four_signs I rect c ?_
    intro s hs t ht
    exact quadrant I D Q F α R β K X Y B Z L₁ L₂ hX hY hB hR hb hZ hL₁ hL₂ hd hq hK
      (sign_abs hs) (sign_abs ht)
  change ‖∑ i ∈ I, ∑ u ∈ Icc (-D:ℤ) D, ∑ v ∈ Icc (-D:ℤ) D, f i u * g i v * K i (u*v)‖ ≤ _
  simp_rw [split_axes, sum_add_distrib]
  refine (norm_add_le _ _).trans ((add_le_add haxes hrect).trans ?_)
  change A*H + 4*c ≤ A*H + _
  refine add_le_add_right ?_ _
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ 10*c := by linarith
    _ = _ := by unfold c; ring

end Dwork.FKM
