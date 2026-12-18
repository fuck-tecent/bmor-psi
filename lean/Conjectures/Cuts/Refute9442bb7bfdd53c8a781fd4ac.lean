import Conjectures.Cuts.Refute9442bb7bfdd53c8a781fd4ac.PrimeGap186.StepDot4

import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace TriangleD05cV2Zeros
open Real

theorem short_zeros (rh : RiemannHypothesis) {T : ℝ} (ht : Real.exp 20 ≤ T) :
    ∃ t : ℝ, T ≤ t ∧ t ≤ T+100 ∧ riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) = 0 := by
  have hT : 21 ≤ T := by linarith [add_one_le_exp 20]
  have hp : 0 < T := by linarith
  have hlog : 20 ≤ log T := by simpa using log_le_log (exp_pos _) ht
  have hl' : log (T+100) ≤ log T + 5 := by
    have h := log_le_log (by positivity : 0 < T + 100) (show T + 100 ≤ T*6 by linarith)
    rw [log_mul hp.ne' (by norm_num)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  have hπ : log (2*π) ≤ 3 := by
    have h := log_le_log (show 0 < 2*π by positivity)
      (show 2*π ≤ (2:ℝ)^3 by linarith [pi_lt_four])
    rw [log_pow] at h
    norm_num at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : 0 < 2*π*exp 1 := by positivity
  have h1 : log T - 4 ≤ log (T/(2*π*exp 1)) := by
    rw [log_div hp.ne' he.ne',log_mul (by positivity) (by positivity),log_exp]
    linarith
  have h2 := log_le_log (div_pos hp he)
    (div_le_div_of_nonneg_right (by linarith : T ≤ T+100) he.le)
  have h3 := mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ (T+100)/(2*π))
  have h4 := mul_le_mul (show (12:ℝ) ≤ 100/(2*π) from
    (le_div_iff₀ (by positivity)).mpr (by linarith [pi_lt_four])) h1 (by linarith)
    (by positivity)
  rw [add_div,add_mul] at h3
  obtain ⟨A,hA,ha⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T (by linarith)
  obtain ⟨B,hB,hb⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (T+100) (by linarith)
  by_contra! h
  have hsub : B ⊆ A := by
    intro ρ hρ
    obtain ⟨hpos,hlt,hi,hi',hz⟩ := (hB ρ).mp hρ
    refine (hA ρ).mpr ⟨hpos,hlt,hi,?_,hz⟩
    have hρ' := rh ρ hz (by
      rintro ⟨n, hn⟩
      rw [hn] at hi
      simp at hi) (by rintro rfl; simp at hi)
    have hc : (1 / 2 : ℂ) + Complex.I * (ρ.im : ℂ) = ρ := by
      simpa only [hρ', Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_comm]
        using Complex.re_add_im ρ
    by_contra! hle
    exact h ρ.im hle.le hi' (hc.symm ▸ hz)
  have hba : ((∑ ρ ∈ B, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
      ((∑ ρ ∈ A, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  rw [add_div,add_mul] at hb
  linarith only [h3,h4,(abs_le.mp ha).2,(abs_le.mp hb).1,hba,hl',hlog]

end TriangleD05cV2Zeros

namespace TriangleD05cV2Weight
noncomputable section

def bands (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter
    (fun m : ℕ => Real.exp (Real.rpow (Real.log x) (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ m ∧
                  (2 : ℝ) ^ m < x)

def color (x y : ℝ) : Bool × Bool :=
  (decide (0 ≤ (Complex.exp (Complex.I * (y:ℂ) * (Real.log x:ℂ))).re),
   decide (0 ≤ (Complex.exp (Complex.I * (y:ℂ) * (Real.log x:ℂ))).im))

def kernel (x y z : ℝ) : ℝ :=
  4 / (4 + (y-z)^2) *
    (Complex.exp (Complex.I * ((y-z:ℝ):ℂ) * (Real.log x:ℂ))).re

def F {n : ℕ} (x : ℝ) (γ : Fin n → ℝ) (T : ℝ) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n, if γ j ≤ T ∧ γ k ≤ T then kernel x (γ j) (γ k) else 0

end
end TriangleD05cV2Weight

namespace TriangleD05cV2Weight
open Finset

theorem points (rh : RiemannHypothesis) {x A : ℝ} (hA : Real.exp 20 ≤ A) :
    ∃ (n : ℕ) (v : Fin n → ℝ),
      (∀ i, A ≤ v i ∧ riemannZeta ((1/2:ℂ)+Complex.I*(v i:ℂ))=0) ∧
      (∀ i j, i ≠ j → 2 < |v i - v j|) ∧
      ∀ T : ℝ, A*2 ≤ T → T < x →
        T/1000 ≤ ∑ i, if v i ≤ T then (1:ℝ) else 0 := by
  choose w hw using fun i : ℕ =>
    TriangleD05cV2Zeros.short_zeros rh (show Real.exp 20 ≤ A + 200*(i:ℝ) by
      linarith [Nat.cast_nonneg (α:=ℝ) i])
  let n := ⌈x⌉₊
  let v (i : Fin n) := w i.val
  have gap {i j : Fin n} (hij : i.val < j.val) : 2 < v j - v i := by
    have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    unfold v
    linarith only [(hw j.val).1,(hw i.val).2.1,hh]
  refine ⟨n,v,fun i => ⟨?_,(hw i.val).2.2⟩,?_,?_⟩
  · unfold v
    linarith [(hw i.val).1,Nat.cast_nonneg (α:=ℝ) i.val]
  · intro i j hj
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hj (Fin.ext h)) with h|h
    · rw [abs_sub_comm]
      exact (gap h).trans_le (le_abs_self _)
    exact (gap h).trans_le (le_abs_self _)
  intro T ht ht'
  have h0 : 1000 ≤ T := by
    have he : Real.exp 20 = Real.exp 5^4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hf := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5+1)
      (Real.add_one_le_exp 5) 4
    linarith
  let m := ⌈T/1000⌉₊
  have hmn : m ≤ n := Nat.ceil_mono (by linarith : T/1000 ≤ x)
  change T/1000 ≤ ∑ i : Fin n, if w i.val ≤ T then (1:ℝ) else 0
  rw [Fin.sum_univ_eq_sum_range (fun i => if w i ≤ T then (1:ℝ) else 0)]
  calc
    _ ≤ (m:ℝ) := Nat.le_ceil _
    _ = ∑ i ∈ range m, if w i ≤ T then (1:ℝ) else 0 := by
      rw [sum_congr (g := fun _ => (1:ℝ)) rfl ?_]
      · simp
      intro i hi
      have hh : (i:ℝ) < T/1000 := Nat.lt_ceil.mp (mem_range.mp hi)
      rw [ite_eq_left (by linarith [(hw i).2.1] : w i ≤ T)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hmn)
      fun i _ _ => by split <;> norm_num

noncomputable def flock {n : ℕ} (x : ℝ) (v : Fin n → ℝ) (c : Bool × Bool) : Finset (Fin n) :=
  univ.filter (fun i => v i ≤ x ∧ color x (v i) = c)

theorem by_color {n : ℕ} (x : ℝ) (v : Fin n → ℝ) {T : ℝ} (ht : T < x) :
    (∑ c, ∑ i ∈ flock x v c, if v i ≤ T then (1:ℝ) else 0) =
      ∑ i, if v i ≤ T then (1:ℝ) else 0 := by
  simp only [flock,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  by_cases h : v i ≤ T
  · simp [h,h.trans ht.le]
  · simp [h]

end TriangleD05cV2Weight

namespace TriangleD05cV2Weight
open MeasureTheory
open scoped ComplexConjugate

private theorem same_sign {u v : ℝ} (h : decide (0 ≤ u) = decide (0 ≤ v)) :
    0 ≤ u*v := by
  by_cases hu : 0 ≤ u
  · exact mul_nonneg hu (of_decide_eq_true (h.symm.trans (decide_eq_true hu)))
  · have hv : ¬ 0 ≤ v := of_decide_eq_false (h.symm.trans (decide_eq_false hu))
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hu) (le_of_not_ge hv)

theorem kernel_nonneg {x y z : ℝ} (h : color x y = color x z) :
    0 ≤ kernel x y z := by
  let p : ℝ → ℂ := fun t => Complex.I*(t:ℂ)*(Real.log x:ℂ)
  have hr := same_sign (congrArg Prod.fst h)
  have hi := same_sign (congrArg Prod.snd h)
  change 0 ≤ (Complex.exp (p y)).re * (Complex.exp (p z)).re at hr
  change 0 ≤ (Complex.exp (p y)).im * (Complex.exp (p z)).im at hi
  have hp : p (y-z)=p y+conj (p z) := by
    unfold p
    push_cast
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring
  unfold kernel
  refine mul_nonneg (by positivity) ?_
  change 0 ≤ (Complex.exp (p (y-z))).re
  rw [hp,Complex.exp_add,Complex.exp_conj,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  linarith

theorem kernel_self (x y : ℝ) : kernel x y y = 1 := by
  unfold kernel
  simp

private theorem term_integrable {T : ℝ} (hT : 0 < T) (c a b : ℝ) :
    IntervalIntegrable (fun u => (if a ≤ u ∧ b ≤ u then c else 0) / u^2) volume T (T*2) := by
  have hle : T ≤ T*2 := by linarith
  have hc : ContinuousOn (fun u : ℝ => c/u^2) (Set.Icc T (T*2)) :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun _ hu => pow_ne_zero 2 (hT.trans_le hu.1).ne')
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
  have hm : MeasurableSet (Set.Ici a ∩ Set.Ici b) := measurableSet_Ici.inter measurableSet_Ici
  have hi := (hc.integrableOn_Icc (μ := volume)).indicator hm
  have hfun : (fun u : ℝ => (if a ≤ u ∧ b ≤ u then c else 0) / u^2) =
      (Set.Ici a ∩ Set.Ici b).indicator (fun u => c/u^2) := by
    funext u
    classical
    by_cases hu : a ≤ u ∧ b ≤ u <;> simp [Set.indicator_apply,hu]
  exact hfun ▸ hi

theorem integral_bound {n : ℕ} (x : ℝ) (γ : Fin n → ℝ) {T d : ℝ}
    (hT : 0 < T) (hd : 0 ≤ d) (hb : ∀ u, T ≤ u → d ≤ F x γ u) :
    d/(4*T) ≤ ∫ u in T..T*2, F x γ u / u^2 := by
  have hle : T ≤ T*2 := by linarith
  have hi : IntervalIntegrable (fun u => F x γ u/u^2) volume T (T*2) := by
    let g (j k : Fin n) (u : ℝ) :=
      (if γ j≤u ∧ γ k≤u then kernel x (γ j) (γ k) else 0) / u^2
    have hg : IntervalIntegrable (∑ j : Fin n, ∑ k : Fin n, g j k) volume T (T*2) :=
      IntervalIntegrable.sum Finset.univ (fun j _ => IntervalIntegrable.sum Finset.univ
        (fun k _ => term_integrable hT (kernel x (γ j) (γ k)) (γ j) (γ k)))
    convert hg using 1
    funext u
    simp [F,g,Finset.sum_div,Finset.sum_apply]
  have hbound := intervalIntegral.integral_mono_on hle
    (intervalIntegrable_const (c := d/(T*2)^2)) hi (fun u hu =>
      (div_le_div_of_nonneg_left hd (pow_pos (hT.trans_le hu.1) 2)
        (pow_le_pow_left₀ (hT.le.trans hu.1) hu.2 2)).trans
          (div_le_div_of_nonneg_right (hb u hu.1) (sq_nonneg u)))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hbound
  refine (le_of_eq ?_).trans hbound
  field_simp
  ring

end TriangleD05cV2Weight

namespace TriangleD05cV2Weight
open Finset

theorem copies {n k : ℕ} {x A : ℝ} (hA : 0 < A)
    (v : Fin n → ℝ) (hv : ∀ i, A ≤ v i ∧
      riemannZeta ((1/2:ℂ)+Complex.I*(v i:ℂ))=0)
    (hs : ∀ i j, i ≠ j → 2 < |v i-v j|)
    (hd : ∀ s : ℝ, A-1 ≤ s → (k:ℝ) ≤ 10*Real.log (|s|+3))
    (c : Bool × Bool) :
    ∃ (m : ℕ) (γ : Fin m → ℝ),
      (∀ i, 0 < γ i ∧ γ i ≤ x ∧ riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) ∧
      (∀ s : ℝ, ((univ.filter (fun j : Fin m => s ≤ γ j ∧ γ j < s+1)).card:ℝ) ≤
        10*Real.log (|s|+3)) ∧
      ∀ T u : ℝ, T ≤ u →
        (k:ℝ)^2 * (∑ i ∈ flock x v c, if v i ≤ T then (1:ℝ) else 0) ≤ F x γ u := by
  let S := flock x v c
  let m := Fintype.card (↥S × Fin k)
  let e : Fin m ≃ ↥S × Fin k := (Fintype.equivFin _).symm
  let γ (x : Fin m) := v (e x).1
  have hS (i : ↥S) : v i ≤ x ∧ color x (v i) = c := (mem_filter.mp i.prop).2
  refine ⟨m,γ,(fun i => ⟨hA.trans_le (hv _).1, (hS (e i).1).1,(hv _).2⟩),?_,?_⟩
  · intro s
    by_cases h0 : A-1 ≤ s
    · apply le_trans _ (hd s h0)
      apply Nat.cast_le.mpr
      rw [← Fintype.card_fin k,← Finset.card_univ]
      apply card_le_card_of_injOn (fun x => (e x).2) (fun _ _ => mem_univ _)
      intro x hx y hy he
      obtain ⟨hx₁,hx₂⟩ := (mem_filter.mp hx).2
      obtain ⟨hy₁,hy₂⟩ := (mem_filter.mp hy).2
      refine e.injective (Prod.ext (Subtype.ext ?_) he)
      by_contra hn
      have hh : 2 < |γ x - γ y| := hs _ _ hn
      exact hh.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
    · have he : (univ.filter (fun j : Fin m => s ≤ γ j ∧ γ j < s+1)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have h1 := (mem_filter.mp hi).2.2
        have h2 : A ≤ γ i := (hv (e i).1).1
        linarith
      rw [he,card_empty,Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg s]))
  intro T u htu
  have hsum (f : ℝ → ℝ) : (∑ i, f (γ i)) = (k:ℝ) * ∑ i ∈ S, f (v i) := by
    have he : (∑ x : Fin m, f (γ x)) = ∑ y : ↥S × Fin k, f (v y.1) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [he,Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
    rw [sum_subtype S (p:=fun i => i ∈ S) (fun i => Iff.rfl)]
  let g (a b : ℝ) := if a ≤ u ∧ b ≤ u then kernel x a b else 0
  change _ ≤ ∑ i, ∑ j, g (γ i) (γ j)
  simp_rw [hsum (g _)]
  rw [←mul_sum,hsum (fun a => ∑ j ∈ S, g a (v j)),← mul_assoc,← sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sum_le_sum
  intro i hi
  apply le_trans _ (single_le_sum (f:=fun j => g (v i) (v j)) ?_ hi)
  · unfold g
    rw [kernel_self]
    split_ifs <;> norm_num
    grind
  · intro j hj
    unfold g
    split
    · exact kernel_nonneg ((hS ⟨i,hi⟩).2.trans (hS ⟨j,hj⟩).2.symm)
    · exact le_rfl

end TriangleD05cV2Weight

namespace TriangleD05cV2Weight
open Real

theorem scale (C : ℝ) (hc : 0 < C) : ∃ (x : ℝ) (k : ℕ) (S : Finset ℕ),
    16 ≤ x ∧ 0 < k ∧ Real.exp 20 ≤ (2:ℝ)^(2*k) ∧
    (∀ s : ℝ, (2:ℝ)^(2*k)-1 ≤ s → (k:ℝ) ≤ 10*Real.log (|s|+3)) ∧
    S ⊆ bands x ∧ (∀ m ∈ S, (2:ℝ)^(2*k)*2 ≤ 2^m ∧ (2:ℝ)^m < x) ∧
    4*C*(Real.log x)^2 < (S.card:ℝ)*((k:ℝ)^2/4000) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 20 (256000*C))
  obtain ⟨hk1,hk2⟩ := max_lt_iff.mp hk
  have hk0 : (0:ℝ) < k := by linarith
  have hk' : 0 < k := by exact_mod_cast hk0
  let y := (2:ℝ)^(2*k)
  have hy0 : 0 < y := by unfold y; positivity
  have hl : (k:ℝ) ≤ log y ∧ log y ≤ 2*k := by
    unfold y
    rw [log_pow]
    push_cast
    constructor
    · nlinarith [log_two_gt_d9]
    · nlinarith [log_two_lt_d9]
  have hy : exp 20 ≤ y := (le_log_iff_exp_le hy0).mp (by linarith [hl.1])
  have hy1 : 16 ≤ y := by linarith [add_one_le_exp 20]
  have hdy : y^2 = (2:ℝ)^(4*k) := by
    unfold y
    rw [← pow_mul, show 2*k*2 = 4*k by omega]
  let S := Finset.Ico (3*k) (4*k)
  have range_m (m : ℕ) (hm : m ∈ S) : y * 2 ≤ 2^m ∧ (2:ℝ)^m < y^2 := by
    obtain ⟨hm1,hm2⟩ := Finset.mem_Ico.mp hm
    rw [hdy]
    constructor
    · unfold y
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · exact pow_lt_pow_right₀ (by norm_num) hm2
  refine ⟨y^2,k,S,by nlinarith,hk',hy,?_,?_,range_m,?_⟩
  · intro s hs
    have hl' := log_le_log hy0 (by change y-1 ≤ s at hs; linarith [le_abs_self s] :
      y ≤ |s| + 3)
    linarith [hl.1]
  · intro m hm
    obtain ⟨hm1,hm2⟩ := range_m m hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_,hm2⟩
    · have h := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
        (by positivity : 0 < (2:ℝ)^m) hm2.le
      rw [logb_pow] at h
      have hb : logb 2 2 = 1 := by simp [logb,div_self (ne_of_gt
        (log_pos (by norm_num : (1:ℝ) < 2)))]
      rw [hb,mul_one] at h
      exact Nat.lt_succ_of_le (Nat.le_floor h)
    · have ht : 0 ≤ log y := by linarith [hl.1]
      have hle : (log (y^2)) ^ (2/3:ℝ) ≤ log y := by
        rw [log_pow, Nat.cast_ofNat]
        apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) ht
        rw [← Real.rpow_mul_natCast (by positivity),
          show (2/3:ℝ) * ((3:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        nlinarith [mul_nonneg (sq_nonneg (log y)) (by linarith [hl.1] : 0 ≤ log y - 4)]
      exact ((exp_le_exp.mpr hle).trans_eq (exp_log hy0)).trans (by linarith)
  · have hs : S.card = k := by
      unfold S
      rw [Nat.card_Ico]
      omega
    rw [hs,log_pow,Nat.cast_ofNat]
    have hpow := pow_le_pow_left₀ (by linarith [hl.1] : 0 ≤ 2 * log y)
      (by linarith [hl.2] : 2 * log y ≤ 4 * k) 2
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (by positivity)) ?_
    nlinarith only [mul_lt_mul_of_pos_right hk2 (sq_pos_of_pos hk0)]

end TriangleD05cV2Weight

namespace TriangleD05cV2Weight
open Finset

theorem obstruction (rh : RiemannHypothesis) (C : ℝ) (hc : 0 < C)
    (hu : ∀ (x : ℝ) (n : ℕ) (γ : Fin n → ℝ), 16 ≤ x →
      (∀ i, 0 < γ i ∧ γ i ≤ x ∧ riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) →
      (∀ s : ℝ, ((univ.filter (fun j : Fin n => s ≤ γ j ∧ γ j < s+1)).card:ℝ) ≤
        10*Real.log (|s|+3)) →
      ∀ d : ℕ → ℝ, (∀ m, 0 ≤ d m) →
      (∀ m t, (2:ℝ)^m ≤ t → d m ≤ F x γ t) →
      (∑ m ∈ bands x, d m/(4*(2:ℝ)^m)) ≤ C*(Real.log x)^2) : False := by
  obtain ⟨x,k,S,hx,_,hA,hd,hS,hb,hk⟩ := scale C hc
  obtain ⟨n,v,hv,hs,hcnt⟩ := points rh (x:=x) hA
  let d (c : Bool × Bool) (m : ℕ) :=
    (k:ℝ)^2 * ∑ i ∈ flock x v c, if v i ≤ (2:ℝ)^m then (1:ℝ) else 0
  have dn (c : Bool × Bool) (m : ℕ) : 0 ≤ d c m :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => by split <;> norm_num)
  have upper (c : Bool × Bool) :
      ∑ m ∈ S, d c m/(4*(2:ℝ)^m) ≤ C*(Real.log x)^2 := by
    obtain ⟨j,γ,hγ,hden,he⟩ := copies (by positivity) v hv hs hd c
    have h := hu x j γ hx hγ hden (d c) (dn c) (fun m => he _)
    exact le_trans (sum_le_sum_of_subset_of_nonneg hS
      (fun m _ _ => div_nonneg (dn c m) (by positivity))) h
  have lower (m : ℕ) (hm : m ∈ S) :
      (k:ℝ)^2/4000 ≤ ∑ c, d c m/(4*(2:ℝ)^m) := by
    obtain ⟨hl,hr⟩ := hb m hm
    unfold d
    rw [←sum_div,←mul_sum,by_color x v hr]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left (hcnt _ hl hr) (sq_nonneg (k:ℝ))]
  have h := sum_le_sum lower
  rw [sum_const,nsmul_eq_mul,sum_comm] at h
  apply hk.not_ge
  apply h.trans
  apply (sum_le_sum (fun c _ => upper c)).trans
  simp [sum_const,nsmul_eq_mul,Fintype.card_prod]
  exact le_of_eq (by ring)

end TriangleD05cV2Weight

theorem Conjectures.Cuts.Refute9442bb7bfdd53c8a781fd4ac : ¬ (RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧
    ∀ (x : ℝ) (n : ℕ) (γ : Fin n → ℝ),
      16 ≤ x →
      (∀ j : Fin n, 0 < γ j ∧ γ j ≤ 2 * x ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      let w : ℝ → ℝ := fun d => 4 / (4 + d ^ 2)
      let F : ℝ → ℝ := fun T =>
        ∑ j : Fin n, ∑ k : Fin n,
          if γ j ≤ T ∧ γ k ≤ T then
            w (γ j - γ k) *
              (Complex.exp (Complex.I * ((γ j - γ k : ℝ) : ℂ) * (Real.log x : ℂ))).re
          else 0
      let L : ℕ := ⌊Real.logb 2 x⌋₊
      (∑ m ∈ (Finset.range (L + 1)).filter
          (fun m : ℕ => Real.exp (Real.rpow (Real.log x) (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ m ∧
                        (2 : ℝ) ^ m < x),
        ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F t / t ^ 2) ≤ C * (Real.log x) ^ 2) := by
  intro h
  obtain ⟨C,hc,hu⟩ := h riemannHypothesis
  apply TriangleD05cV2Weight.obstruction riemannHypothesis C hc
  intro x n γ hx hv hd d hn he
  have h := hu x n γ hx (fun i =>
    ⟨(hv i).1,by linarith [(hv i).2.1],(hv i).2.2⟩) hd
  apply le_trans _ h
  apply Finset.sum_le_sum
  intro m _
  rw [pow_succ]
  exact TriangleD05cV2Weight.integral_bound x γ (by positivity) (hn m) (he m)
