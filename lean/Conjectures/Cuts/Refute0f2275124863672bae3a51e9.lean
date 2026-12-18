import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace TriangleR096Zeros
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

end TriangleR096Zeros

namespace TriangleR096Band

theorem band (rh : RiemannHypothesis) (B : ℝ) (hb : 0 < B) :
    ∃ T : ℝ, ∃ n r : ℕ, ∃ v : Fin n → ℝ,
      (∀ j, T+1 ≤ v j ∧ v j ≤ T + (⌊Real.sqrt T⌋₊:ℝ) ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(v j:ℂ))=0) ∧
      (∀ i j, i ≠ j → 2 < |v i - v j|) ∧
      (∀ t : ℝ, T ≤ t → t ≤ T+1 → 100 ≤ t ∧ 1 ≤ Real.log t ∧
        (r:ℝ) ≤ 10*Real.log t ∧
        B * (⌊Real.sqrt t⌋₊:ℝ) * Real.log t < (n:ℝ)*r*((r:ℝ)-1)) := by
  let c : ℝ := 2000*B+1000
  let n := max 1 ⌈Real.exp c⌉₊
  let D : ℝ := 200*(n:ℝ)
  let T : ℝ := D^2
  let s := Real.log T
  let r := ⌊s⌋₊
  have hn : 1 ≤ n := le_max_left _ _
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hD : (n:ℝ) ≤ D := by dsimp [D]; linarith
  have hD' : 200 ≤ D := by dsimp [D]; linarith
  have hD0 : 0 < D := by linarith
  have hT : D ≤ T := by dsimp [T]; nlinarith
  have hT0 : 0 < T := hD0.trans_le hT
  have hTe : Real.exp c ≤ T := (Nat.le_ceil _).trans
    ((show (⌈Real.exp c⌉₊:ℝ) ≤ (n:ℝ) by exact_mod_cast le_max_right 1 ⌈Real.exp c⌉₊).trans
      (hD.trans hT))
  have h20 : Real.exp 20 ≤ T :=
    (Real.exp_le_exp.mpr (show 20 ≤ c by dsimp [c]; linarith)).trans hTe
  have hs : c ≤ s := (Real.le_log_iff_exp_le hT0).mpr hTe
  have hs10 : 1000 ≤ s := by dsimp [c] at hs; linarith
  have hs0 : 0 < s := by linarith
  have h100 : 100 ≤ T := by linarith
  have hFloor : (⌊Real.sqrt T⌋₊:ℝ) = D := by
    have he : Real.sqrt T = D := Real.sqrt_sq hD0.le
    rw [he,show D=((200*n:ℕ):ℝ) by simp [D],Nat.floor_natCast]
  have hcj (j : Fin n) : Real.exp 20 ≤ T+1+200*(j.val:ℝ) := by
    refine h20.trans ?_
    linarith [show 0 ≤ (j.val:ℝ) by positivity]
  choose v hv using fun j : Fin n => TriangleR096Zeros.short_zeros rh (hcj j)
  have hGap {i j : Fin n} (hij : i.val < j.val) : 2 < v j - v i := by
    have hlo := (hv j).1
    have hhi := (hv i).2.1
    have hcast : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hij)
    linarith only [hlo,hhi,hcast]
  refine ⟨T,n,r,v,?_,?_,?_⟩
  · intro j
    obtain ⟨hl,hu,hz⟩ := hv j
    have hj1 : (j.val:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    have hj0 : 0 ≤ (j.val:ℝ) := by positivity
    exact ⟨by linarith,by rw [hFloor]; dsimp [D]; linarith,hz⟩
  · intro i j hij
    rcases lt_trichotomy i.val j.val with h | h | h
    · simpa only [abs_sub_comm (v i) (v j),abs_of_pos ((by norm_num : (0:ℝ) < 2).trans (hGap h))]
        using hGap h
    · exact (hij (Fin.ext h)).elim
    · exact (hGap h).trans_le (le_abs_self _)
  · intro t ht ht'
    have ht0 : 0 < t := hT0.trans_le ht
    have hloglo : s ≤ Real.log t := Real.log_le_log hT0 ht
    have hloghi : Real.log t ≤ 2*s := by
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
      have hl := Real.log_le_log ht0 (show t ≤ T*2 by linarith)
      rw [Real.log_mul hT0.ne' (by norm_num)] at hl
      change Real.log t ≤ 2*Real.log T
      change 1000 ≤ Real.log T at hs10
      linarith
    have hrU : (r:ℝ) ≤ s := Nat.floor_le hs0.le
    have hrL : s < (r:ℝ)+1 := Nat.lt_floor_add_one s
    have h₁ : s/2 ≤ (r:ℝ) := by linarith
    have h₂ : s/2 ≤ (r:ℝ)-1 := by linarith
    have hroot : (⌊Real.sqrt t⌋₊:ℝ) ≤ 201*(n:ℝ) := calc
      _ ≤ Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg _)
      _ ≤ D+1 := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity,?_⟩
        change t ≤ T+1 at ht'
        dsimp [T] at ht'
        nlinarith
      _ ≤ _ := by dsimp [D]; linarith
    refine ⟨h100.trans ht, by linarith, by linarith,?_⟩
    calc
      _ ≤ B*(201*(n:ℝ))*(2*s) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hroot hb.le
        · exact hloghi
        · exact (hs0.trans_le hloglo).le
        · positivity
      _ < (n:ℝ)*(s/2)*(s/2) := by
        have hbig : 0 < s/4 - 402*B := by dsimp [c] at hs; linarith
        nlinarith only [mul_pos (mul_pos hn0 hs0) hbig]
      _ ≤ _ := by
        have hs2 : 0 ≤ s/2 := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ hn0.le) h₂ hs2 (by positivity)

end TriangleR096Band

open MeasureTheory

namespace TriangleR096Band
noncomputable section

def g : ℝ → ℝ := fun t => if |t| ≤ 1 then (Real.cos (Real.pi * t / 2)) ^ 2 else 0
def b0 : ℝ → ℝ := fun d => ∫ t : ℝ, g (t + d) * g (t - d)
def b : ℤ → ℝ → ℂ := fun r d =>
  ∫ t : ℝ, ((g (t + d) * g (t - d) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi * (r : ℝ) * t : ℝ) : ℂ))

private def e (k : ℤ) (x : ℝ) := Complex.exp ((k * (Real.pi : ℂ) * Complex.I) * (x:ℂ))

private theorem e_integral (k : ℤ) :
    (∫ x in (-1:ℝ)..1, e k x) = if k = 0 then (2 : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk,e, intervalIntegral.integral_const,Complex.real_smul]
    norm_num
  have hne : (k:ℂ)*Real.pi*Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  unfold e
  rw [integral_exp_mul_complex hne, ite_eq_right hk]
  have hc : Complex.exp ((k:ℂ)*Real.pi*Complex.I*(↑(1:ℝ):ℂ)) =
      Complex.exp ((k:ℂ)*Real.pi*Complex.I*(↑(-1:ℝ):ℂ)) := by
    rw [← one_mul (Complex.exp (_ * (↑(-1:ℝ):ℂ))), ← Complex.exp_int_mul_two_pi_mul_I k,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hc,sub_self,zero_div]

private theorem e_cos (k : ℤ) (x : ℝ) :
    (Real.cos ((k:ℝ) * Real.pi * x) : ℂ) = (e k x + e (-k) x)/2 := by
  rw [Complex.ofReal_cos,Complex.cos]
  unfold e
  push_cast
  ring_nf

private theorem e_mul (k j : ℤ) (x : ℝ) : e k x * e j x = e (k+j) x := by
  unfold e
  rw [← Complex.exp_add,Int.cast_add]
  congr 1
  ring

private theorem fourier_window (x : ℝ) (hx : |x| ≤ 1) :
    ((g x * g x:ℝ):ℂ) = 3/8 + (1/4) * (e 1 x + e (-1) x) + (1/16) * (e 2 x + e (-2) x) := by
  have h1 : (Real.cos (Real.pi*x) : ℂ) = (e 1 x + e (-1) x)/2 := by
    simpa using e_cos 1 x
  have h2 : (Real.cos (2*(Real.pi*x)) : ℂ) = (e 2 x + e (-2) x)/2 := by
    simpa [mul_assoc] using e_cos 2 x
  have ht : g x * g x = 3/8 + 1/2 * Real.cos (Real.pi*x) + 1/8 * Real.cos (2*(Real.pi*x)) := by
    unfold g
    rw [ite_eq_left hx, Real.cos_two_mul,show Real.pi*x = 2*(Real.pi*x/2) by ring]
    rw [Real.cos_two_mul]
    ring_nf
  rw [ht]
  push_cast at h1 h2 ⊢
  rw [h1,h2]
  ring

private theorem window_e (r : ℤ) (x : ℝ) (hx : |x| ≤ 1) :
    ((g (x+0) * g (x-0):ℝ):ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (r:ℝ) * x:ℝ):ℂ)) =
    3/8 * e (-2*r) x + 1/4 * (e (1-2*r) x + e (-1-2*r) x) +
      1/16 * (e (2-2*r) x + e (-2-2*r) x) := by
  rw [add_zero, sub_zero, fourier_window x hx]
  have h : Complex.exp (-Complex.I * ((2 * Real.pi * (r:ℝ) * x:ℝ):ℂ)) = e (-2*r) x := by
    unfold e
    congr 1
    push_cast
    ring
  rw [h,add_mul,add_mul, mul_assoc (1/4:ℂ),mul_assoc (1/16:ℂ), add_mul,add_mul,e_mul,e_mul,e_mul,e_mul]
  simp only [neg_mul,sub_eq_add_neg]

private theorem eval_b (r : ℤ) :
    b r 0 = 3/8 * (if -2*r = 0 then (2 : ℂ) else 0)
      + 1/4 * ((if 1-2*r = 0 then 2 else 0) + (if -1-2*r = 0 then 2 else 0))
      + 1/16 * ((if 2-2*r = 0 then 2 else 0) + (if -2-2*r = 0 then 2 else 0)) := by
  let f : ℝ → ℂ := fun x => ((g (x+0)*g (x-0) : ℝ):ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi * (r:ℝ) * x:ℝ):ℂ))
  have ho : ∀ x ∉ Set.Icc (-1:ℝ) 1, f x = 0 := by
    intro x hx
    have hx' : ¬ |x| ≤ 1 := fun h => hx (abs_le.mp h)
    simp [f,g,hx']
  have hi (k : ℤ) : IntervalIntegrable (e k) volume (-1:ℝ) 1 := by
    apply Continuous.intervalIntegrable
    unfold e
    fun_prop
  change (∫ x, f x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho, integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  refine (intervalIntegral.integral_congr (g := fun x => 3/8 * e (-2*r) x +
      1/4 * (e (1-2*r) x + e (-1-2*r) x) + 1/16 * (e (2-2*r) x + e (-2-2*r) x)) ?_).trans ?_
  · intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
    exact window_e r x (abs_le.mpr hx)
  · rw [intervalIntegral.integral_add (((hi _).const_mul _).add (((hi _).add (hi _)).const_mul _))
        (((hi _).add (hi _)).const_mul _),intervalIntegral.integral_add ((hi _).const_mul _)
        (((hi _).add (hi _)).const_mul _)]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi _) (hi _),
      e_integral]

theorem mass_eq : b0 0 = 3/4 := by
  have h := eval_b 0
  have h0 : b 0 0 = (b0 0 : ℂ) := by
    simp only [b,b0,Int.cast_zero, mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one]
    exact integral_ofReal
  rw [h0] at h
  apply Complex.ofReal_injective
  push_cast
  norm_num at h ⊢
  linear_combination h

theorem mass : 0 < b0 0 := by rw [mass_eq]; norm_num

theorem b_eq (r : ℤ) (hr : r ≠ 0) :
    b r 0 = if r = 1 ∨ r = -1 then 1/8 else 0 := by
  rw [eval_b]
  split_ifs <;> first | omega | norm_num

end
end TriangleR096Band

namespace TriangleR096Band
open Finset

private theorem abs_sum_parts {n : ℕ} (f : Fin n → ℝ) (B : ℝ)
    (h : ∀ S : Finset (Fin n), |∑ i ∈ S, f i| ≤ B) : ∑ i, |f i| ≤ 2*B := by
  have hp := (abs_le.mp (h (univ.filter fun i => 0 ≤ f i))).2
  have hn := (abs_le.mp (h (univ.filter fun i => ¬ 0 ≤ f i))).1
  have habs (x : ℝ) : |x| = if 0 ≤ x then x else -x := by
    split
    · exact abs_of_nonneg (by assumption)
    · exact abs_of_neg (by linarith)
  simp_rw [habs]
  rw [Finset.sum_ite,Finset.sum_neg_distrib]
  linarith

theorem uniform_bound {n : ℕ} (f : Fin n → ℂ) (B : ℝ)
    (h : ∀ S : Finset (Fin n), ‖∑ i ∈ S, f i‖ ≤ B) : ∑ i, ‖f i‖ ≤ 4*B := by
  have hr := abs_sum_parts (fun i => (f i).re) B (fun S => by
    rw [← Complex.re_sum]
    exact (Complex.abs_re_le_norm _).trans (h S))
  have hi := abs_sum_parts (fun i => (f i).im) B (fun S => by
    rw [← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans (h S))
  refine (sum_le_sum (s:=univ) (fun i _ => Complex.norm_le_abs_re_add_abs_im (f i))).trans ?_
  rw [sum_add_distrib]
  linarith

noncomputable def near {M : ℕ} (γ : Fin M → ℝ) : Finset (Fin M × Fin M) :=
  univ.filter (fun p : Fin M × Fin M => p.1 ≠ p.2 ∧ |γ p.1 - γ p.2| ≤ 2)

theorem inflate {n r : ℕ} {v : Fin n → ℝ} (hs : ∀ i j, i ≠ j → 2 < |v i - v j|)
    (S : Finset (Fin n)) :
    ∃ (M : ℕ) (γ : Fin M → ℝ),
      (∀ x, ∃ i, γ x = v i) ∧
      (∀ t : ℝ, (univ.filter (fun i : Fin M => t ≤ γ i ∧ γ i < t+1)).card ≤ r) ∧
      ∀ f : ℝ → ℝ → ℂ,
        (∑ p ∈ near γ, f (γ p.1) (γ p.2)) =
          (r:ℂ) * ((r:ℂ)-1) * ∑ i ∈ S, f (v i) (v i) := by
  let M := Fintype.card (↥S × Fin r)
  let e : Fin M ≃ ↥S × Fin r := (Fintype.equivFin _).symm
  let γ (x : Fin M) := v (e x).1
  refine ⟨M,γ,(fun x => ⟨(e x).1,rfl⟩),?_,?_⟩
  · intro t
    rw [← Fintype.card_fin r,← Finset.card_univ]
    apply card_le_card_of_injOn (fun x => (e x).2) (fun _ _ => mem_univ _)
    intro x hx y hy he
    obtain ⟨hx₁,hx₂⟩ := (mem_filter.mp hx).2
    obtain ⟨hy₁,hy₂⟩ := (mem_filter.mp hy).2
    refine e.injective (Prod.ext (Subtype.ext ?_) he)
    by_contra hn
    have hh : 2 < |γ x - γ y| := hs _ _ hn
    exact hh.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  intro f
  have all (x : Fin M) :
      (∑ y : Fin M, if |γ x-γ y| ≤ 2 then f (γ x) (γ y) else 0) =
        (r:ℂ)* f (γ x) (γ x) := by
    calc
      _ = ∑ y : ↥S × Fin r, if (e x).1=y.1 then f (γ x) (γ x) else 0 := by
        apply Fintype.sum_equiv e
        intro y
        by_cases h : (e x).1=(e y).1
        · have hv : γ x = γ y := by simp only [γ,h]
          simp [h,hv]
        · have h' : ¬ |γ x-γ y| ≤ 2 := (hs _ _ (fun hh => h (Subtype.ext hh))).not_ge
          simp [h,h']
      _ = _ := by
        rw [Fintype.sum_prod_type,Finset.sum_comm]
        change (∑ _ : Fin r, ∑ y : ↥S, if (e x).1=y then f (γ x) (γ x) else 0) = _
        simp [nsmul_eq_mul]
  have off (x : Fin M) :
      (∑ y : Fin M, if x ≠ y ∧ |γ x-γ y| ≤ 2 then f (γ x) (γ y) else 0) =
        ((r:ℂ)-1) * f (γ x) (γ x) := by
    have h : (∑ y : Fin M, if x ≠ y ∧ |γ x-γ y| ≤ 2 then f (γ x) (γ y) else 0) =
        (∑ y : Fin M, if |γ x-γ y| ≤ 2 then f (γ x) (γ y) else 0) -
          ∑ y : Fin M, if x=y then f (γ x) (γ x) else 0 := by
      rw [←sum_sub_distrib]
      apply sum_congr rfl
      intro y _
      by_cases he : x=y
      · subst y
        simp
      · simp [he]
    rw [h,all,Fintype.sum_ite_eq]
    ring
  rw [near,sum_filter,Fintype.sum_prod_type]
  change (∑ x : Fin M, ∑ y : Fin M, if x ≠ y ∧ |γ x-γ y| ≤ 2 then f (γ x) (γ y) else 0) = _
  simp_rw [off]
  rw [← Finset.mul_sum]
  have hγ : (∑ x : Fin M, f (γ x) (γ x)) =
      ∑ y : ↥S × Fin r, f (v y.1) (v y.1) := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hγ,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
  rw [sum_subtype S (p:=fun i => i ∈ S) (fun i => Iff.rfl)]
  ring

end TriangleR096Band

namespace TriangleR096Band
open Finset

theorem obstruction (rh : RiemannHypothesis) (C : ℝ) (hC : 0 < C)
    (f : ℝ → ℝ → ℝ → ℂ)
    (hu : ∀ (T : ℝ) (M : ℕ) (γ : Fin M → ℝ), 100 ≤ T →
      (∀ a, T ≤ γ a ∧ γ a ≤ T + (⌊Real.sqrt T⌋₊:ℝ) ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(γ a:ℂ))=0) →
      (∀ t : ℝ, ((univ.filter (fun a => t ≤ γ a ∧ γ a < t+1)).card:ℝ) ≤ 10*Real.log T) →
        ‖∑ p ∈ near γ, f T (γ p.1) (γ p.2)‖ ≤ C * (⌊Real.sqrt T⌋₊:ℝ) * Real.log T)
    (hl : ∀ (T : ℝ) (n : ℕ) (v : Fin n → ℝ), 1 ≤ Real.log T → 0 < T →
      ∃ t, T ≤ t ∧ t ≤ T+1 ∧ (n:ℝ) / 16 ≤ ∑ i, ‖f t (v i) (v i)‖) : False := by
  obtain ⟨T,n,r,v,hv,hs,hq⟩ := band rh (64*C) (by positivity)
  have ht : T ≤ T+1 := by linarith
  obtain ⟨t,ht1,ht2,hlo⟩ := hl T n v (hq T le_rfl ht).2.1 (by linarith [(hq T le_rfl ht).1])
  obtain ⟨ht0,_,hr,hbig⟩ := hq t ht1 ht2
  let k := (⌊Real.sqrt t⌋₊:ℝ)
  have hk : (⌊Real.sqrt T⌋₊:ℝ) ≤ k :=
    Nat.cast_le.mpr (Nat.floor_mono (Real.sqrt_le_sqrt ht1))
  let A : ℂ := (r:ℂ)*((r:ℂ)-1)
  let F (i : Fin n) := A * f t (v i) (v i)
  have hsub (S : Finset (Fin n)) : ‖∑ i ∈ S, F i‖ ≤ C*k*Real.log t := by
    obtain ⟨M,γ,hγ,hunit,hpair⟩ := inflate (r:=r) hs S
    have hzone (a : Fin M) : t ≤ γ a ∧ γ a ≤ t + (⌊Real.sqrt t⌋₊:ℝ) ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(γ a:ℂ))=0 := by
      obtain ⟨i,hi⟩ := hγ a
      rw [hi]
      exact ⟨ht2.trans (hv i).1,(hv i).2.1.trans (add_le_add ht1 hk),(hv i).2.2⟩
    have h := hu t M γ ht0 hzone (fun u => (Nat.cast_le.mpr (hunit u)).trans hr)
    rw [hpair] at h
    unfold F
    rw [←mul_sum]
    exact h
  have h := uniform_bound F _ hsub
  simp only [F,norm_mul,← Finset.mul_sum] at h
  have habs : (r:ℝ) * ((r:ℝ)-1) ≤ ‖A‖ := by
    unfold A
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Complex.sub_re,Complex.natCast_re,Complex.one_re] using
        Complex.re_le_norm ((r:ℂ)-1)) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hlo (norm_nonneg A)
  have h2 := mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg (α:=ℝ) n)
  change 64*C*k*Real.log t < _ at hbig
  linarith only [h,h1,h2,hbig]

end TriangleR096Band

namespace TriangleR096Band
open Finset Real
noncomputable section

def freq (T : ℝ) : Finset ℤ :=
  let R : ℕ := ⌈Real.sqrt (Real.log T)⌉₊
  (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun r : ℤ => r ≠ 0)

def coef (T x y : ℝ) : ℂ :=
  ∑ r ∈ freq T,
    b r ((x-y)/2) * Complex.exp (Complex.I *
      (((4/3:ℝ)*Real.log T * (x+y) + 2*π*(r:ℝ)*((x+y)/2-T-1/2):ℝ):ℂ))

private theorem two_tones (u v : ℝ) :
    (1/8:ℂ)* Complex.exp (Complex.I * ((u+v:ℝ):ℂ)) +
    (1/8:ℂ)* Complex.exp (Complex.I * ((u-v:ℝ):ℂ)) =
    Complex.exp (Complex.I * (u:ℂ)) * (Real.cos v : ℂ) / 4 := by
  rw [Complex.ofReal_add,Complex.ofReal_sub,mul_add,mul_sub,Complex.exp_add,
    sub_eq_add_neg,Complex.exp_add,Complex.ofReal_cos,Complex.cos]
  ring_nf

private theorem diagonal (T x : ℝ) (hl : 1 ≤ Real.log T) :
    ‖coef T x x‖ = |Real.cos (2*π*(x-T-1/2))|/4 := by
  have hR : 1 ≤ ⌈Real.sqrt (Real.log T)⌉₊ := by
    have h : 1 ≤ Real.sqrt (Real.log T) := by simpa using Real.sqrt_le_sqrt hl
    exact_mod_cast h.trans (Nat.le_ceil _)
  have hsub : ({1,-1}:Finset ℤ) ⊆ freq T := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    simp only [freq,mem_filter,mem_Icc]
    omega
  have hreduce (F : ℤ → ℂ) :
      ∑ r ∈ freq T, b r 0 * F r = b 1 0 * F 1 + b (-1) 0 * F (-1) := by
    rw [←sum_subset hsub]
    · rw [sum_insert (by decide),sum_singleton]
    intro r hr hx
    have hn := (mem_filter.mp hr).2
    rw [b_eq r hn,ite_eq_right (by simpa only [mem_insert,mem_singleton] using hx),zero_mul]
  rw [coef,sub_self,zero_div,hreduce,b_eq _ (by norm_num),b_eq _ (by norm_num)]
  simp only [true_or,or_true,ite_true,Int.cast_one,Int.cast_neg,mul_one,mul_neg,
    neg_mul,←sub_eq_add_neg]
  rw [two_tones,norm_div,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul,
    Complex.norm_real,Real.norm_eq_abs,show ‖(4:ℂ)‖ = 4 by norm_num,add_self_div_two]

private theorem two_angles (T x : ℝ) (hl : 1 ≤ Real.log T)
    (hm : 1 ≤ Real.log (T+1/4)) :
    (1:ℝ)/4 ≤ ‖coef T x x‖ + ‖coef (T+1/4) x x‖ := by
  rw [diagonal T x hl,diagonal _ _ hm,
    show 2*π*(x-(T+1/4)-1/2) = 2*π*(x-T-1/2)-π/2 by ring,
    Real.cos_sub_pi_div_two]
  let u := 2*π*(x-T-1/2)
  have sqb (y:ℝ) (hy : |y| ≤ 1) : y^2 ≤ |y| := by
    rw [←sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) hy
  linarith only [sqb (Real.cos u) (Real.abs_cos_le_one u),
    sqb (Real.sin u) (Real.abs_sin_le_one u),Real.sin_sq_add_cos_sq u]

theorem detune (T : ℝ) (n : ℕ) (v : Fin n → ℝ) (hl : 1 ≤ Real.log T)
    (hT : 0 < T) :
    ∃ t, T ≤ t ∧ t ≤ T+1 ∧ (n:ℝ)/16 ≤ ∑ i, ‖coef t (v i) (v i)‖ := by
  have hm := hl.trans (Real.log_le_log hT (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1/4)))
  have hsum := sum_le_sum (s:=univ) (fun i _ => two_angles T (v i) hl hm)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  by_cases h : (n:ℝ)/16 ≤ ∑ i, ‖coef T (v i) (v i)‖
  · exact ⟨T,le_rfl,by linarith,h⟩
  · exact ⟨T+1/4,by linarith,by linarith,by linarith⟩

end
end TriangleR096Band

theorem Conjectures.Cuts.Refute0f2275124863672bae3a51e9 : ¬ (∃ C : ℝ, 0 < C ∧
  ∀ (T : ℝ) (M : ℕ) (γ : Fin M → ℝ),
    100 ≤ T →
    let K : ℕ := ⌊Real.sqrt T⌋₊
    let R : ℕ := ⌈Real.sqrt (Real.log T)⌉₊
    let g : ℝ → ℝ := fun t => if |t| ≤ 1 then (Real.cos (Real.pi * t / 2)) ^ 2 else 0
    let b : ℤ → ℝ → ℂ := fun r d =>
      ∫ t : ℝ, ((g (t + d) * g (t - d) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (r : ℝ) * t : ℝ) : ℂ))
    (∀ a : Fin M, T ≤ γ a ∧ γ a ≤ T + (K : ℝ) ∧ riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ a : ℂ)) = 0) →
    (∀ t : ℝ, ((Finset.univ.filter (fun a : Fin M => t ≤ γ a ∧ γ a < t + 1)).card : ℝ) ≤ 10 * Real.log T) →
    let G : ℕ := max 1 ⌈(K : ℝ) * (Real.log T) ^ 2 / 3⌉₊
    ∀ m : Fin (G + 1),
      let L : ℝ := (4 / 3 : ℝ) * Real.log T + ((m.1 : ℝ) / (G : ℝ)) * ((1 / 3 : ℝ) * Real.log T)
      ‖∑ r ∈ (Finset.Icc (-(R : ℤ)) (R : ℤ)).filter (fun r : ℤ => r ≠ 0),
        ∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => p.1 ≠ p.2 ∧ |γ p.1 - γ p.2| ≤ 2),
          b r ((γ p.1 - γ p.2) / 2) *
            Complex.exp (Complex.I *
              ((L * (γ p.1 + γ p.2) + 2 * Real.pi * (r : ℝ) * ((γ p.1 + γ p.2) / 2 - T - 1 / 2) : ℝ) : ℂ))‖
        ≤ C * (K : ℝ) * Real.log T) := by
  rintro ⟨C,hC,h⟩
  refine TriangleR096Band.obstruction riemannHypothesis C hC TriangleR096Band.coef ?_ TriangleR096Band.detune
  intro T M γ ht hv hcount
  have h' := h T M γ ht hv hcount 0
  simp only [Fin.val_zero,Nat.cast_zero,zero_div,zero_mul,add_zero] at h'
  unfold TriangleR096Band.coef
  rw [Finset.sum_comm]
  exact h'
