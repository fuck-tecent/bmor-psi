import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.AnalyticTools.GammaLaplace

namespace TriangleD062Zeros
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

end TriangleD062Zeros

namespace TriangleD062Lap
noncomputable section

def z (X : ℕ) : ℂ := 1/(X:ℂ)+Complex.I

def factor (X : ℕ) (a : ℝ) : ℂ :=
  Complex.exp (-((a/(X:ℝ)^4:ℝ):ℂ)) * Complex.Gamma ((1/2:ℂ)+Complex.I*(a:ℂ)) *
    z X ^ (-(1:ℂ)-Complex.I*(a:ℂ))

def coeff (X : ℕ) (a b : ℝ) : ℂ :=
  Complex.exp (-(((a+b)/(X:ℝ)^4:ℝ):ℂ)) *
    (Complex.Gamma ((1/2:ℂ)+Complex.I*(a:ℂ)) *
      Complex.Gamma ((1/2:ℂ)+Complex.I*(b:ℂ)) /
      Complex.Gamma ((2:ℂ)+Complex.I*((a+b:ℝ):ℂ)))

def wave (X : ℕ) (a b u : ℝ) : ℂ :=
  coeff X a b * Complex.exp (Complex.I * (((a+b)*Real.log u:ℝ):ℂ))

def weight (X : ℕ) (u : ℝ) : ℂ := (u:ℂ) * Complex.exp (-z X * u)

def test (X : ℕ) (a b : ℝ) : ℂ :=
  ∫ u in Set.Icc (X:ℝ) (2*(X:ℝ)), weight X u * ((wave X a b u).re:ℂ)

end
end TriangleD062Lap

namespace TriangleD062Lap

theorem growth (η C : ℝ) (he : 0 < η) (hc : 0 < C) :
    ∃ X n r : ℕ, 10^40 ≤ X ∧ Real.exp 20 ≤ 5*(X:ℝ)/8 ∧
      200*(n:ℝ)+100 ≤ (X:ℝ)/8 ∧
      (∀ s : ℝ, 5*(X:ℝ)/8 - 1 ≤ s → (r:ℝ) ≤ 10*Real.log (|s|+3)) ∧
      C*(X:ℝ)^4 * Real.rpow (Real.log X) (4-η) + ((n:ℝ)*r)^4/10^14 <
        ((n:ℝ)*r/500)^4 := by
  let K : ℝ := 10^30*C+1
  have hK : 0 < K := by dsimp [K]; positivity
  let T := K ^ (1/η)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (10^40:ℝ) (Real.exp (max 21 T)))
  have hn40 := (le_max_left _ _).trans_lt hn
  have hnL := (le_max_right _ _).trans_lt hn
  have hn1 : 1 ≤ (n:ℝ) := by linarith
  let X : ℕ := 4000*n
  have hX : (X:ℝ)=4000*(n:ℝ) := by simp [X]
  have hXn : (n:ℝ) ≤ X := by rw [hX]; linarith
  have hX40 : (10^40:ℝ) ≤ X := hn40.le.trans hXn
  have hX0 : 0 < (X:ℝ) := by linarith
  have hlog := (Real.log_lt_log (Real.exp_pos _) (hnL.trans_le hXn))
  rw [Real.log_exp] at hlog
  let L := Real.log (X:ℝ)
  have hL : 21 ≤ L := (le_max_left _ _).trans hlog.le
  have hT : T < L := (le_max_right _ _).trans_lt hlog
  have hL0 : 0 < L := by linarith
  have hlarg : 10^30*C < L^η := by
    have h := Real.rpow_lt_rpow (by positivity : 0 ≤ T) hT he
    rw [show T^η=K by
      dsimp [T]
      rw [← Real.rpow_mul hK.le,one_div,inv_mul_cancel₀ he.ne',Real.rpow_one]] at h
    dsimp [K] at h
    linarith
  let r := ⌊L⌋₊
  have hr := Nat.floor_le hL0.le
  have hr' := Nat.lt_floor_add_one L
  have hrf : L/2 ≤ (r:ℝ) := by linarith
  refine ⟨X,n,r,?_,?_,?_,?_,?_⟩
  · exact_mod_cast hX40
  · have hh := Real.exp_le_exp.mpr (show 20 ≤ Real.log (X:ℝ) by linarith only [hL])
    rw [Real.exp_log hX0] at hh
    have hnlarge := (Real.exp_le_exp.mpr (le_max_left (21:ℝ) T)).trans hnL.le
    have he21 : Real.exp 20 ≤ Real.exp 21 := Real.exp_le_exp.mpr (by norm_num)
    rw [hX]
    linarith only [he21.trans hnlarge,hn1]
  · rw [hX]
    linarith
  · intro s hs
    have hs0 : 0 < |s|+3 := by positivity
    have hle : (X:ℝ) ≤ (|s|+3)*2 := by linarith [le_abs_self s]
    have h := Real.log_le_log hX0 hle
    rw [Real.log_mul hs0.ne' (by norm_num)] at h
    have hh : 1 ≤ Real.log (|s|+3) := (Real.le_log_iff_exp_le hs0).mpr
      (by linarith [Real.exp_one_lt_d9,abs_nonneg s])
    linarith only [hr,h,hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · change C*(X:ℝ)^4 * L^(4-η) + ((n:ℝ)*r)^4/10^14 < ((n:ℝ)*r/500)^4
    have hprod : (X:ℝ)*L ≤ 8000*((n:ℝ)*r) := by
      rw [hX]
      have h := mul_le_mul_of_nonneg_left hrf (show 0 ≤ (n:ℝ) by positivity)
      linarith only [h]
    have hpow := pow_le_pow_left₀ (show 0 ≤ (X:ℝ)*L by positivity) hprod 4
    have hed : L^(4-η)*L^η = L^4 := by
      rw [← Real.rpow_add hL0, sub_add_cancel]
      norm_num
    have hbig : C*(X:ℝ)^4*L^(4-η) < ((X:ℝ)*L)^4/10^30 := by
      apply (lt_div_iff₀ (by norm_num : (0:ℝ)<10^30)).mpr
      calc
        C*(X:ℝ)^4*L^(4-η)*10^30 = ((X:ℝ)^4*L^(4-η))*(10^30*C) := by ring
        _ < ((X:ℝ)^4*L^(4-η))*L^η :=
          mul_lt_mul_of_pos_left hlarg (by positivity)
        _ = ((X:ℝ)*L)^4 := by rw [mul_assoc, hed, mul_pow]
    have hbound := (div_le_div_of_nonneg_right hpow (by positivity : 0 ≤ (10:ℝ)^30))
    have hr4 : 0 ≤ ((n:ℝ)*r)^4 := by positivity
    rw [div_pow]
    nlinarith only [hbig,hbound,hr4]

end TriangleD062Lap

namespace TriangleD062Lap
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

private theorem uniform_bound {n : ℕ} (f : Fin n → ℂ) (B : ℝ)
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

private theorem batch (rh : RiemannHypothesis) {X n : ℕ}
    (he : Real.exp 20 ≤ 5*(X:ℝ)/8) (hn : 200*(n:ℝ)+100 ≤ (X:ℝ)/8) :
    ∃ v : Fin n → ℝ, (∀ i, 5*(X:ℝ)/8 ≤ v i ∧ v i ≤ 3*(X:ℝ)/4 ∧
      riemannZeta ((1/2:ℂ)+Complex.I*(v i:ℂ))=0) ∧
      ∀ i j, i ≠ j → 2 < |v i - v j| := by
  have hbase (j : Fin n) : Real.exp 20 ≤ 5*(X:ℝ)/8 + 200*j.val := by
    linarith [show 0 ≤ (j.val:ℝ) by positivity]
  choose v hv using fun j : Fin n => TriangleD062Zeros.short_zeros rh (hbase j)
  have gap {i j : Fin n} (h : i.val < j.val) : 2 < v j - v i := by
    have hcast : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hcast,(hv i).2.1,(hv j).1]
  refine ⟨v,?_,?_⟩
  · intro j
    have hj : (j.val:ℝ) ≤ n := by exact_mod_cast j.isLt.le
    obtain ⟨hlo,hhi,hz⟩ := hv j
    exact ⟨by linarith [show 0 ≤ (j.val:ℝ) by positivity],by linarith,hz⟩
  · intro i j h
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => h (Fin.ext he)) with hi|hj
    · rw [abs_sub_comm]
      exact (gap hi).trans_le (le_abs_self _)
    · exact (gap hj).trans_le (le_abs_self _)

private theorem amplify {X n r : ℕ} (hX : 100 ≤ X)
    (v : Fin n → ℝ)
    (hv : ∀ i, 5*(X:ℝ)/8 ≤ v i ∧ v i ≤ 3*(X:ℝ)/4 ∧
      riemannZeta ((1/2:ℂ)+Complex.I*(v i:ℂ))=0)
    (hs : ∀ i j, i ≠ j → 2 < |v i - v j|)
    (hd : ∀ s : ℝ, 5*(X:ℝ)/8 - 1 ≤ s → (r:ℝ) ≤ 10*Real.log (|s|+3))
    (fl : ∀ {X : ℕ} {a : ℝ}, 100 ≤ X → 5*(X:ℝ)/8 ≤ a → a ≤ 3*(X:ℝ)/4 →
      1/100 ≤ ‖factor X a‖) :
    ∃ (m : ℕ) (γ : Fin m → ℝ), (m:ℝ) ≤ (n:ℝ)*r ∧
      (∀ i, 5*(X:ℝ)/8 ≤ γ i ∧ γ i ≤ 3*(X:ℝ)/4 ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) ∧
      (∀ s : ℝ, ((univ.filter (fun j : Fin m => s ≤ γ j ∧ γ j < s+1)).card:ℝ) ≤
        10*Real.log (|s|+3)) ∧ (n:ℝ)*r/500 ≤ ‖∑ i, factor X (γ i)‖ := by
  let e : Fin (n*r) ≃ Fin n × Fin r := finProdFinEquiv.symm
  let f : Fin (n*r) → ℂ := fun t => factor X (v (e t).1)
  have hSel : ∃ S : Finset (Fin (n*r)), (n:ℝ)*r/500 ≤ ‖∑ i ∈ S, f i‖ := by
    by_contra! H
    have hsmall := uniform_bound f ((n:ℝ)*r/500) (fun S => (H S).le)
    have hlow : (∑ _ : Fin (n*r), (1:ℝ)/100) ≤ ∑ i, ‖f i‖ := by
      apply sum_le_sum
      intro i _
      exact fl hX (hv (e i).1).1 (hv (e i).1).2.1
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at hlow
    have hzero := H ∅
    rw [sum_empty,norm_zero] at hzero
    linarith
  obtain ⟨S,hS⟩ := hSel
  let m := Fintype.card ↥S
  let g : Fin m ≃ ↥S := (Fintype.equivFin _).symm
  let γ (i : Fin m) := v (e (g i)).1
  refine ⟨m,γ,?_,(fun i => hv (e (g i)).1),?_,?_⟩
  · have hm : m ≤ n*r := by
      simpa only [m,Fintype.card_coe,Fintype.card_fin] using card_le_univ S
    exact_mod_cast hm
  · intro s
    by_cases h0 : 5*(X:ℝ)/8-1 ≤ s
    · apply le_trans _ (hd s h0)
      apply Nat.cast_le.mpr
      rw [← Fintype.card_fin r,← Finset.card_univ]
      apply card_le_card_of_injOn (fun x => (e (g x)).2) (fun _ _ => mem_univ _)
      intro x hx y hy he
      obtain ⟨hx₁,hx₂⟩ := (mem_filter.mp hx).2
      obtain ⟨hy₁,hy₂⟩ := (mem_filter.mp hy).2
      refine g.injective (Subtype.ext (e.injective (Prod.ext ?_ he)))
      by_contra hn
      have hh : 2 < |γ x - γ y| := hs _ _ hn
      exact hh.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
    · have hempty : univ.filter (fun j : Fin m => s ≤ γ j ∧ γ j < s+1) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have h1 := (mem_filter.mp hi).2.2
        have h2 : 5*(X:ℝ)/8 ≤ γ i := (hv (e (g i)).1).1
        linarith
      rw [hempty,card_empty,Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg s]))
  · have eq : (∑ i, factor X (γ i)) = ∑ i : ↥S, f i :=
      Fintype.sum_equiv g _ _ (fun _ => rfl)
    rw [eq]
    rw [sum_subtype S (p:=fun i => i ∈ S) (fun i => Iff.rfl)] at hS
    exact hS

theorem impossible (rh : RiemannHypothesis) (η C : ℝ) (he : 0 < η)
    (_he' : η < 1) (hc : 0 < C)
    (fl : ∀ {X : ℕ} {a : ℝ}, 100 ≤ X → 5*(X:ℝ)/8 ≤ a → a ≤ 3*(X:ℝ)/4 →
      1/100 ≤ ‖factor X a‖)
    (hl : ∀ (X n : ℕ) (γ : Fin n → ℝ), 10^40 ≤ X →
      (∀ i, 5*(X:ℝ)/8 ≤ γ i ∧ γ i ≤ 3*(X:ℝ)/4 ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) →
      (∀ s : ℝ, ((Finset.univ.filter (fun j : Fin n => s ≤ γ j ∧ γ j < s+1)).card:ℝ) ≤
        10*Real.log (|s|+3)) →
      ‖∑ i, factor X (γ i)‖^4 ≤ C*(X:ℝ)^4 * Real.rpow (Real.log X) (4-η) +
        (n:ℝ)^4/10^14) : False := by
  obtain ⟨X,n,r,hX,hbase,hn,hd,hbig⟩ := growth η C he hc
  obtain ⟨v,hv,hs⟩ := batch rh hbase hn
  obtain ⟨m,γ,hm,hγ,hunit,hlow⟩ :=
    amplify (show 100 ≤ X by omega) v hv hs hd fl
  apply hbig.not_ge
  refine (pow_le_pow_left₀ (by positivity) hlow 4).trans ?_
  refine (hl X m γ hX hγ hunit).trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 4) (by norm_num)

end TriangleD062Lap

namespace TriangleD062Lap

open Finset

private theorem total {n : ℕ} (f : Fin n → ℂ) (g : Fin n → Fin n → ℂ)
    (h : ∀ i j, ‖f i * f j - 2*g i j‖ ≤ 1/10^8) :
    ‖∑ i, f i‖^4 ≤ 8*‖∑ i, ∑ j, g i j‖^2 + (n:ℝ)^4/10^14 := by
  have hb : ‖∑ i, ∑ j, (f i*f j - 2*g i j)‖ ≤ (n:ℝ)^2/10^8 := by
    calc
      _ ≤ ∑ i, ‖∑ j, (f i*f j - 2*g i j)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1:ℝ)/10^8 := by
        apply sum_le_sum
        intro i _
        exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => h i j)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  simp only [sum_sub_distrib,←mul_sum,←sum_mul] at hb
  have bs : ‖∑ i, f i‖^2 ≤ (n:ℝ)^2/10^8 + 2*‖∑ i, ∑ j, g i j‖ := by
    have hs := norm_le_norm_sub_add ((∑ i, f i)*(∑ j, f j)) (2*∑ i, ∑ j, g i j)
    rw [norm_mul, norm_mul (2:ℂ), Complex.norm_ofNat] at hs
    rw [sq]
    exact hs.trans (add_le_add hb le_rfl)
  rw [show 4 = 2 * 2 by norm_num, pow_mul, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) bs 2).trans ?_
  nlinarith only [sq_nonneg ((n:ℝ)^2/10^8 - 2*‖∑ i, ∑ j, g i j‖),
    sq_nonneg ((n:ℝ)^2)]

theorem combine (rh : RiemannHypothesis) (η C : ℝ) (he : 0 < η)
    (he' : η < 1) (hc : 0 < C)
    (fl : ∀ {X : ℕ} {a : ℝ}, 100 ≤ X → 5*(X:ℝ)/8 ≤ a → a ≤ 3*(X:ℝ)/4 →
      1/100 ≤ ‖factor X a‖)
    (hh : ∀ {X : ℕ} {a b : ℝ}, 10^40 ≤ X → 5*(X:ℝ)/8 ≤ a → a ≤ 3*(X:ℝ)/4 →
      5*(X:ℝ)/8 ≤ b → b ≤ 3*(X:ℝ)/4 →
      ‖factor X a * factor X b - 2*test X a b‖ ≤ 1/10^8)
    (hl : ∀ (X n : ℕ) (γ : Fin n → ℝ), 100 ≤ X →
      (∀ i, 0 < γ i ∧ γ i ≤ (X:ℝ)^4 * (Real.log X)^2 ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) →
      (∀ s : ℝ, ((Finset.univ.filter (fun j : Fin n => s ≤ γ j ∧ γ j < s+1)).card:ℝ) ≤
        10*Real.log (|s|+3)) →
      ‖∑ i, ∑ j, test X (γ i) (γ j)‖^2 ≤ C*(X:ℝ)^4 * Real.rpow (Real.log X) (4-η)) :
    False := by
  apply impossible rh η (8*C) he he' (by positivity) fl
  intro X n γ hX hv hd
  have hX' : 100 ≤ X := by omega
  have hx : 100 ≤ (X:ℝ) := by exact_mod_cast hX'
  have h1 : 1 ≤ Real.log (X:ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hcut : 3*(X:ℝ)/4 ≤ (X:ℝ)^4 * (Real.log X)^2 := calc
    _ ≤ (X:ℝ) := by linarith
    _ ≤ (X:ℝ)^4 := le_self_pow₀ (by linarith) (by norm_num)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
  have ht := hl X n γ hX' (fun i =>
    ⟨by linarith [(hv i).1],(hv i).2.1.trans hcut,(hv i).2.2⟩) hd
  apply (total (fun i => factor X (γ i)) (fun i j => test X (γ i) (γ j))
    (fun i j => hh hX (hv i).1 (hv i).2.1 (hv j).1 (hv j).2.1)).trans
  exact add_le_add (by linarith only [ht]) le_rfl

end TriangleD062Lap

namespace TriangleD062Lap
open Real
open scoped ComplexConjugate

/- These three norm identities follow Y01.1 at
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/8f5953016/lean/Conjectures/TriangleLogSaving/Y011.lean
using Gamma reflection and recurrence. -/

private lemma gammaHalf (x : ℝ) :
    ‖Complex.Gamma (1/2 + Complex.I * (x:ℂ))‖ ^ 2 = π / cosh (π*x) := by
  let z : ℂ := 1/2 + Complex.I * (x:ℂ)
  have hc : conj z = 1-z := by simp [z,map_ofNat]; ring
  have hs : Complex.sin (π * z) = (cosh (π*x) : ℂ) := by
    rw [show (π:ℂ)*z = π/2 + ((π*x:ℝ):ℂ)*Complex.I by unfold z; push_cast; ring,
      Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      Complex.cos_mul_I, Complex.ofReal_cosh]
    ring
  apply Complex.ofReal_injective
  change ((‖Complex.Gamma z‖^2 : ℝ) : ℂ) = _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.Gamma_conj, hc,
    Complex.Gamma_mul_Gamma_one_sub, hs, Complex.ofReal_div]

private lemma gammaOne (x : ℝ) (hx : 0 < x) :
    ‖Complex.Gamma (Complex.I * (x:ℂ) + 1)‖ ^ 2 = x * π / sinh (π*x) := by
  let z : ℂ := Complex.I * (x:ℂ)
  have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hx.ne')
  have hc : conj (z+1) = 1-z := by simp [z]; ring
  have hs : Complex.sin (π * z) = (sinh (π*x) : ℂ)*Complex.I := by
    rw [show (π:ℂ)*z = ((π*x:ℝ):ℂ)*Complex.I by unfold z; push_cast; ring,
      Complex.sin_mul_I, Complex.ofReal_sinh]
  apply Complex.ofReal_injective
  change ((‖Complex.Gamma (z+1)‖^2 : ℝ) : ℂ) = _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.Gamma_conj, hc,
    Complex.Gamma_add_one _ hz, mul_assoc, Complex.Gamma_mul_Gamma_one_sub, hs,
    Complex.ofReal_div, Complex.ofReal_mul]
  have h0 : (sinh (π*x) : ℂ) ≠ 0 := by
    exact_mod_cast (sinh_pos_iff.mpr (by positivity : 0 < π*x)).ne'
  unfold z
  have hi := Complex.I_ne_zero
  field_simp

private lemma gammaTwo (x : ℝ) (hx : 0 < x) :
    ‖Complex.Gamma (Complex.I * (x:ℂ) + 1 + 1)‖ ^ 2 =
    (1+x^2) * (x * π / sinh (π*x)) := by
  have hz : Complex.I * (x:ℂ) + 1 ≠ 0 := by
    intro h
    have ht := congrArg Complex.re h
    simp at ht
  rw [Complex.Gamma_add_one _ hz, norm_mul, mul_pow, gammaOne _ hx,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

private theorem cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : cosh x ≤ exp x := by
  rw [cosh_eq]
  linarith [exp_le_exp.mpr (show -x ≤ x by linarith)]

private theorem z_fields (X : ℕ) : (z X).re = 1/(X:ℝ) ∧ (z X).im=1 := by
  rw [z,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_div]
  simp

private theorem exp_neg_one_lower : (1:ℝ)/3 ≤ exp (-1) := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) (by linarith [exp_one_lt_d9])

private theorem damp_lower {X a : ℝ} (hx : 1 ≤ X) (ha : a ≤ X) :
    (1:ℝ)/3 ≤ exp (-a/X^4) := by
  have hx0 : 0 < X := by linarith
  have hpow := pow_le_pow_right₀ hx (by decide : 1 ≤ (4:ℕ))
  rw [pow_one] at hpow
  refine exp_neg_one_lower.trans (exp_le_exp.mpr ?_)
  rw [le_div_iff₀ (by positivity)]
  linarith

private theorem gammaHalf_scaled_lower {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ ‖Complex.Gamma ((1/2:ℂ)+Complex.I*(a:ℂ))‖ * exp (π*a/2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,gammaHalf,one_pow,pow_two,← exp_add,
    show π*a/2+π*a/2=π*a by ring,div_mul_eq_mul_div]
  apply (le_div_iff₀ (cosh_pos _)).mpr
  rw [one_mul]
  exact (cosh_le_exp_of_nonneg (by positivity)).trans
    (le_mul_of_one_le_left (exp_pos _).le (by linarith [pi_gt_three]))

theorem factor_lower {X : ℕ} {a : ℝ} (hx : 100 ≤ X) (ha : 5*(X:ℝ)/8 ≤ a)
    (ha' : a ≤ 3*(X:ℝ)/4) :
    1/100 ≤ ‖factor X a‖ := by
  have hf : (100:ℝ) ≤ X := by exact_mod_cast hx
  have hx1 : 1 ≤ (X:ℝ) := by linarith
  have hx0 : 0 < (X:ℝ) := by linarith
  have ha0 : 0 ≤ a := by linarith
  have haX : a ≤ (X:ℝ) := by linarith
  obtain ⟨hr,hi⟩ := z_fields X
  have hn1 : 1 ≤ ‖z X‖ := by simpa [hi] using Complex.abs_im_le_norm (z X)
  have hn0 : 0 < ‖z X‖ := by linarith
  have hz0 : z X ≠ 0 := norm_pos_iff.mp hn0
  have hn2 : ‖z X‖ ≤ 2 := calc
    _ ≤ |(z X).re|+|(z X).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = 1/(X:ℝ)+1 := by rw [hr,hi,abs_of_pos (by positivity),abs_one]
    _ ≤ 2 := by linarith [(div_le_one hx0).mpr hx1]
  have hθ0 : 0 ≤ (z X).arg := Complex.arg_nonneg_iff.mpr (by rw [hi]; norm_num)
  have hθ1 : (z X).arg ≤ π/2 := Complex.arg_le_pi_div_two_iff.mpr (Or.inl (by rw [hr]; positivity))
  have hcos : cos (z X).arg ≤ 1/(X:ℝ) := by
    rw [Complex.cos_arg hz0,hr]
    exact div_le_self (by positivity) hn1
  have hθ := mul_le_sin (show 0 ≤ π/2-(z X).arg by linarith)
    (show π/2-(z X).arg ≤ π/2 by linarith)
  rw [sin_pi_div_two_sub] at hθ
  have hgap : π/2-(z X).arg ≤ 2/(X:ℝ) := by
    have h := hθ.trans hcos
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ π/2 by positivity)
    have heq : π/2*(2/π*(π/2-(z X).arg))=π/2-(z X).arg := by field_simp [pi_ne_zero]
    rw [heq] at h'
    refine h'.trans ?_
    have hp : π/2 ≤ (2:ℝ) := by linarith [pi_lt_four]
    simpa only [div_eq_mul_inv,one_mul] using
      mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr hx0.le)
  have he : -2 ≤ a*((z X).arg-π/2) := by
    have hm := mul_le_mul_of_nonneg_left hgap ha0
    have hax : a*(2/(X:ℝ)) ≤ 2 := by
      exact (mul_le_mul_of_nonneg_right haX (by positivity)).trans (by field_simp <;> norm_num)
    linarith only [hm,hax]
  have he' : (1:ℝ)/9 ≤ exp (a*((z X).arg-π/2)) := by
    have h := mul_le_mul exp_neg_one_lower exp_neg_one_lower (by norm_num) (exp_pos _).le
    rw [← exp_add,show (-1:ℝ)+(-1) = -2 by norm_num] at h
    norm_num at h ⊢
    exact h.trans (exp_le_exp.mpr he)
  have hnorm :
      ‖z X ^ (-(1:ℂ)-Complex.I*(a:ℂ))‖ = exp (a*(z X).arg)/‖z X‖ := by
    rw [Complex.cpow_def_of_ne_zero hz0,Complex.norm_exp]
    have hh : (Complex.log (z X)*(-(1:ℂ)-Complex.I*(a:ℂ))).re =
        a*(z X).arg-log ‖z X‖ := by
      simp [Complex.mul_re,Complex.mul_im,Complex.log_re,Complex.log_im]
      ring
    rw [hh,exp_sub,exp_log hn0]
  rw [factor,norm_mul,norm_mul,hnorm,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,← neg_div]
  have heq : exp (a*(z X).arg)=exp (π*a/2)*exp (a*((z X).arg-π/2)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [heq,← mul_div_assoc]
  apply (le_div_iff₀ hn0).mpr
  have hh :
      (1:ℝ)/3 * 1 * (1/9) ≤
        exp (-a/(X:ℝ)^4) *
        (‖Complex.Gamma ((1/2:ℂ)+Complex.I*(a:ℂ))‖ * exp (π*a/2)) *
        exp (a*((z X).arg-π/2)) :=
    mul_le_mul
      (mul_le_mul (damp_lower hx1 haX) (gammaHalf_scaled_lower ha0) (by norm_num) (exp_pos _).le)
      he' (by positivity) (by positivity)
  have hnormle := mul_le_mul_of_nonneg_left hn2 (show 0 ≤ (1:ℝ)/100 by norm_num)
  nlinarith only [hh,hnormle]

private theorem quotient_upper {X a b : ℝ} (hX : 0 < X)
    (htX : X ≤ a+b) :
    ‖Complex.Gamma ((1/2:ℂ)+Complex.I*(a:ℂ)) * Complex.Gamma ((1/2:ℂ)+Complex.I*(b:ℂ)) /
      Complex.Gamma ((2:ℂ)+Complex.I*((a+b:ℝ):ℂ))‖ ≤ 100/(X*sqrt X) := by
  let t := a+b
  have ht : 0 < t := hX.trans_le htX
  have hπ : 0 < π := pi_pos
  have hca : 0 < cosh (π*a) := cosh_pos _
  have hcb : 0 < cosh (π*b) := cosh_pos _
  have hs : 0 < sinh (π*t) := sinh_pos_iff.mpr (by positivity)
  have hexp (s : ℝ) : exp s ≤ 2*cosh s := by
    rw [cosh_eq]
    linarith [exp_pos (-s)]
  have hsin : sinh (π*t) ≤ 4*(cosh (π*a)*cosh (π*b)) := calc
    _ ≤ exp (π*t) := by rw [sinh_eq]; linarith [exp_pos (π*t),exp_pos (-(π*t))]
    _ = exp (π*a)*exp (π*b) := by rw [← exp_add]; congr 1; dsimp [t]; ring
    _ ≤ (2*cosh (π*a))*(2*cosh (π*b)) :=
      mul_le_mul (hexp _) (hexp _) (exp_pos _).le (by positivity)
    _ = _ := by ring
  have hden : X^3 ≤ t*(1+t^2) := by
    have h := pow_le_pow_left₀ hX.le htX 3
    nlinarith only [h,ht]
  have hsq : (100/(X*sqrt X))^2 = 10000/X^3 := by
    rw [div_pow,mul_pow,sq_sqrt hX.le]
    norm_num
    ring
  have hz : (2:ℂ)+Complex.I*((a+b:ℝ):ℂ)=Complex.I*(t:ℂ)+1+1 := by
    change (2:ℂ)+Complex.I*(t:ℂ)=_
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_div,div_pow,norm_mul,mul_pow,hz,gammaHalf,gammaHalf,gammaTwo _ ht,hsq]
  have hcalc : π/cosh (π*a)*(π/cosh (π*b)) / ((1+t^2)*(t*π/sinh (π*t))) =
      (π*sinh (π*t))/((t*(1+t^2))*(cosh (π*a)*cosh (π*b))) := by
    field_simp [hca.ne',hcb.ne',hs.ne',ht.ne',hπ.ne']
  rw [hcalc]
  refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
  have h1 := mul_le_mul_of_nonneg_left hsin (show 0≤π*X^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hden (show 0≤cosh (π*a)*cosh (π*b) by positivity)
  have h3 := mul_le_mul_of_nonneg_right (show 4*π ≤ (10000:ℝ) by linarith [pi_lt_four])
    (show 0≤X^3*(cosh (π*a)*cosh (π*b)) by positivity)
  nlinarith only [h1,h2,h3]

theorem coeff_upper {X : ℕ} {a b : ℝ} (hx : 100 ≤ X)
    (h1 : 5*(X:ℝ)/8 ≤ a) (h2 : a ≤ 3*(X:ℝ)/4)
    (h3 : 5*(X:ℝ)/8 ≤ b) (h4 : b ≤ 3*(X:ℝ)/4) :
    ‖coeff X a b‖ ≤ 100/((X:ℝ)*Real.sqrt X) := by
  have hx' : (100:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : 0 < (X:ℝ) := by linarith
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have ht : (X:ℝ) ≤ a+b := by linarith
  have he : exp (-((a+b)/(X:ℝ)^4)) ≤ 1 := by
    rw [← exp_zero]
    exact exp_le_exp.mpr (neg_nonpos.mpr (by positivity))
  unfold coeff
  rw [norm_mul,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
  calc
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact quotient_upper hx0 ht

end TriangleD062Lap

namespace TriangleD062Lap
open Set MeasureTheory AnalyticNumberTheory.AnalyticTools
noncomputable section

def s (v : ℝ) : ℂ := 2 + Complex.I * (v:ℂ)
def K (X : ℕ) (v : ℝ) : ℝ → ℂ := gammaLaplaceKernel (s v) (z X)
def den (X : ℕ) (v x : ℝ) := s v - z X * (x:ℂ)
def prim (X : ℕ) (v x : ℝ) := Complex.exp (-z X * x) * (x:ℂ)^(s v) / den X v x
def rem (X : ℕ) (v x : ℝ) := z X * (Complex.exp (-z X * x) * (x:ℂ)^(s v)) /
  (den X v x)^2

theorem s_re (v : ℝ) : (s v).re = 2 := by simp [s]
theorem z_re (X : ℕ) : (z X).re = 1/(X:ℝ) := by
  rw [z,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_div]
  simp
theorem z_im (X : ℕ) : (z X).im = 1 := by
  rw [z,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_div]
  simp

private theorem aux_deriv {X : ℕ} {v x : ℝ} (hx : 0 < x) (hd : den X v x ≠ 0) :
    HasDerivAt (prim X v) (K X v x + rem X v x) x := by
  have hsn : s v ≠ 0 := by
    intro h
    have h0 := s_re v
    rw [h, Complex.zero_re] at h0
    norm_num at h0
  have hcast : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have a := (hcast.const_mul (-z X)).cexp
  have b := hasDerivAt_ofReal_cpow_const hx.ne' hsn
  have d := (hcast.const_mul (z X)).const_sub (s v)
  convert (a.mul b).div d hd using 1
  all_goals try rfl
  simp only [K, gammaLaplaceKernel,rem,den,Pi.mul_apply]
  have hxc := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_sub _ _ hxc,Complex.cpow_one]
  unfold den at hd
  field_simp
  ring

private theorem cpCont {a b : ℝ} (ha : 0 ≤ a) {w : ℂ} (hw : 0 < w.re) :
    ContinuousOn (fun t : ℝ => (t:ℂ)^w) (Icc a b) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  exact (Complex.continuousAt_cpow_const_of_re_pos
    (Or.inl (by rw [Complex.ofReal_re]; exact ha.trans hx.1)) hw).comp
      Complex.continuous_ofReal.continuousAt

theorem K_int (X : ℕ) (v : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (K X v) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact ContinuousOn.mul (show ContinuousOn (fun t : ℝ => Complex.exp (-z X * t)) _ by fun_prop)
    (cpCont ha (w:=s v - 1) (by simp [s_re]))

private theorem p_norm {X : ℕ} {v x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (-z X * x) * (x:ℂ)^(s v)‖ =
      Real.exp (-(1/(X:ℝ)) * x) * x^2 := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_nonneg hx
    (by rw [s_re]; norm_num),s_re]
  simp [Complex.mul_re,z_re]

private theorem aux_prim {X : ℕ} {v x : ℝ} (hX : 100 ≤ X) (hx : 0 ≤ x)
    (hd : x/4 ≤ ‖den X v x‖) (hne : den X v x ≠ 0) : ‖prim X v x‖ ≤ 4*X := by
  have hxp : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have he : Real.exp (-(1/(X:ℝ))*x) * x ≤ (X:ℝ) := by
    rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    have h := Real.add_one_le_exp (1/(X:ℝ)*x)
    have h0 := mul_le_mul_of_nonneg_right h hxp.le
    have he : (1/(X:ℝ)*x+1)*X = x+X := by field_simp
    rw [he] at h0
    linarith
  rw [prim,norm_div,p_norm hx,div_le_iff₀ (norm_pos_iff.mpr hne)]
  nlinarith only [mul_le_mul_of_nonneg_right he hx, mul_le_mul_of_nonneg_left hd hxp.le]

private theorem aux_rem {X : ℕ} {v x : ℝ} (hX : 100 ≤ X) (hx : 0 ≤ x)
    (hd : x/4 ≤ ‖den X v x‖) (hne : den X v x ≠ 0) :
    ‖rem X v x‖ ≤ 32*Real.exp (-(1/(X:ℝ))*x) := by
  have h1 : 1 ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hz : ‖z X‖ ≤ 2 := by
    refine (norm_add_le (1/(X:ℂ)) Complex.I).trans ?_
    rw [norm_div, norm_one, Complex.norm_natCast, Complex.norm_I]
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) h1]
  rw [rem,norm_div,norm_pow,norm_mul,p_norm hx,div_le_iff₀ (by positivity)]
  have he := (Real.exp_pos (-(1/(X:ℝ))*x)).le
  nlinarith only [mul_le_mul_of_nonneg_right hz (mul_nonneg he (sq_nonneg x)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) he]

private theorem exp_int_bound {X : ℕ} {a b : ℝ} (hX : 100 ≤ X) (ha : 0 ≤ a) :
    (∫ u in a..b, Real.exp (-(1/(X:ℝ))*u)) ≤ (X:ℝ) := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have d (x : ℝ) :
      HasDerivAt (fun t : ℝ => -(X:ℝ) * Real.exp (-(1/(X:ℝ))*t))
        (Real.exp (-(1/(X:ℝ))*x)) x := by
    convert (((hasDerivAt_id' x).const_mul (-(1/(X:ℝ)))).exp.const_mul (-(X:ℝ))) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1 : Real.exp (-(1/(X:ℝ))*a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) ha)
  nlinarith only [mul_nonneg hx.le (Real.exp_pos (-(1/(X:ℝ))*b)).le,
    mul_le_mul_of_nonneg_left h1 hx.le]

theorem outside {X : ℕ} {v a b : ℝ}
    (hX : 100 ≤ X) (ha : 0 ≤ a) (hab : a ≤ b)
    (hs : ∀ u ∈ Icc a b, 0 < |v-u| ∧ u/4 ≤ |v-u|) :
    ‖∫ u in a..b, K X v u‖ ≤ 40*X := by
  have hd (u : ℝ) (hu : u ∈ Icc a b) : u/4 ≤ ‖den X v u‖ ∧ den X v u ≠ 0 := by
    have h : |v-u| ≤ ‖den X v u‖ := by
      simpa [den,s,Complex.mul_im,z_im] using Complex.abs_im_le_norm (den X v u)
    exact ⟨(hs u hu).2.trans h,norm_pos_iff.mp ((hs u hu).1.trans_le h)⟩
  have hw : ContinuousOn (fun u : ℝ => Complex.exp (-z X * u) * (u:ℂ)^(s v)) (Icc a b) :=
    ContinuousOn.mul (by fun_prop) (cpCont ha (by rw [s_re]; norm_num))
  have hden : ContinuousOn (den X v) (Icc a b) := by unfold den; fun_prop
  have hc : ContinuousOn (prim X v) (Icc a b) :=
    hw.div hden (fun u hu => (hd u hu).2)
  have hr : IntervalIntegrable (rem X v) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    have hc0 : ContinuousOn (fun _ : ℝ => z X) (Icc a b) := continuousOn_const
    exact (hc0.mul hw).div (hden.pow 2)
      (fun u hu => pow_ne_zero 2 (hd u hu).2)
  have hk := K_int X v ha hab
  have hfund : (∫ u in a..b, K X v u + rem X v u) = prim X v b - prim X v a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
      (fun u hu => aux_deriv (ha.trans_lt hu.1) (hd u (Ioo_subset_Icc_self hu)).2) (hk.add hr)
  rw [intervalIntegral.integral_add hk hr] at hfund
  have hrem : ‖∫ u in a..b, rem X v u‖ ≤ 32*X := by
    have h' : ‖∫ u in a..b, rem X v u‖ ≤ ∫ u in a..b, 32 * Real.exp (-(1/(X:ℝ))*u) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hab _ (Continuous.intervalIntegrable
        (by fun_prop) _ _)
      apply Filter.Eventually.of_forall
      intro u hu
      have he := hd u (Ioc_subset_Icc_self hu)
      exact aux_rem hX (ha.trans hu.1.le) he.1 he.2
    rw [intervalIntegral.integral_const_mul] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (exp_int_bound hX ha) (by norm_num))
  have h1 := hd a (left_mem_Icc.mpr hab)
  have h2 := hd b (right_mem_Icc.mpr hab)
  rw [eq_sub_of_add_eq hfund]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) hrem).trans
  linarith only [aux_prim hX ha h1.1 h1.2,aux_prim hX (ha.trans hab) h2.1 h2.2]

end
end TriangleD062Lap

namespace TriangleD062Lap
open Filter Set MeasureTheory AnalyticNumberTheory.AnalyticTools

theorem window_pos {X : ℕ} {v : ℝ} (hX : 100 ≤ X)
    (hl : 5*(X:ℝ)/4 ≤ v) (hh : v ≤ 3*(X:ℝ)/2) :
    ‖z X ^ (-(s v)) * Complex.Gamma (s v) - ∫ x in (X:ℝ)..2*X, K X v x‖ ≤ 80*X := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hu := outside (v:=v) (a:=0) (b:=(X:ℝ)) hX le_rfl hx.le (by
    intro u hu
    obtain ⟨_,he⟩ := hu
    rw [abs_of_nonneg (by linarith : 0 ≤ v-u)]
    constructor <;> linarith)
  have hs : 0 < (s v).re := by rw [s_re]; norm_num
  have hz : 0 < (z X).re := by rw [z_re]; positivity
  have hlim := intervalIntegral_tendsto_integral_Ioi (0:ℝ)
    (integrable_gammaLaplaceKernel hs hz) tendsto_id
  rw [← integral_gammaLaplaceKernel_rightHalfPlane hs hz]
  refine le_of_tendsto ((hlim.sub_const (∫ x in (X:ℝ)..2*X, K X v x)).norm) ?_
  filter_upwards [eventually_ge_atTop (2*(X:ℝ))] with t ht
  have ht' := outside (v:=v) hX (by positivity : 0 ≤ 2*(X:ℝ)) ht (by
    intro u hu
    have h := hu.1
    rw [abs_of_nonpos (by linarith : v-u ≤ 0)]
    constructor <;> linarith)
  change ‖(∫ x in (0:ℝ)..t, K X v x) - ∫ x in (X:ℝ)..2*X, K X v x‖ ≤ _
  have hg : (X:ℝ) ≤ 2*X := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (K_int X v le_rfl (hx.le.trans hg))
        (K_int X v (by positivity) ht),
    ← intervalIntegral.integral_add_adjacent_intervals (K_int X v le_rfl hx.le)
        (K_int X v hx.le hg), add_right_comm, add_sub_cancel_right]
  apply (norm_add_le _ _).trans
  linarith only [hu,ht']

theorem window_neg {X : ℕ} {v : ℝ} (hX : 100 ≤ X)
    (hl : 5*(X:ℝ)/4 ≤ v) :
    ‖∫ x in (X:ℝ)..2*X, K X (-v) x‖ ≤ 40*X := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  apply outside hX hx.le (by linarith)
  intro u hu
  have h := hu.1
  rw [abs_of_nonpos (by linarith : -v-u ≤ 0)]
  constructor <;> linarith

end TriangleD062Lap

namespace TriangleD062Lap
open Set MeasureTheory AnalyticNumberTheory.AnalyticTools
open scoped ComplexConjugate

private theorem kernel_formula (X : ℕ) (v : ℝ) {x : ℝ} (hx : 0 < x) :
    K X v x = weight X x * Complex.exp (Complex.I * ((v*Real.log x:ℝ):ℂ)) := by
  have hxc := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [K,gammaLaplaceKernel,s,show (2:ℂ)+Complex.I*v-1 = 1 + Complex.I*v by ring,
    Complex.cpow_add _ _ hxc,Complex.cpow_one,Complex.cpow_def_of_ne_zero hxc,
    Complex.ofReal_mul,Complex.ofReal_log hx.le,weight]
  rw [show Complex.log (x:ℂ)*(Complex.I*v)=Complex.I*(v*Complex.log (x:ℂ)) by ring]
  ring

private theorem separate_point (X : ℕ) (a b : ℝ) {x : ℝ} (hx : 0 < x) :
    2 * (weight X x * ((wave X a b x).re:ℂ)) =
      coeff X a b * K X (a+b) x + conj (coeff X a b) * K X (-(a+b)) x := by
  have he (u : ℂ) : 2 * (u.re:ℂ) = u + conj u := by
    rw [Complex.add_conj]
    push_cast
    rfl
  rw [mul_left_comm,he,wave,map_mul,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    kernel_formula _ _ hx,kernel_formula _ _ hx, neg_mul (a+b), Complex.ofReal_neg]
  rw [neg_mul Complex.I,mul_neg Complex.I]
  ring

private theorem separate (X : ℕ) (a b : ℝ) (hX : 100 ≤ X) :
    2 * test X a b =
      coeff X a b * (∫ x in (X:ℝ)..2*X, K X (a+b) x) +
      conj (coeff X a b) * (∫ x in (X:ℝ)..2*X, K X (-(a+b)) x) := by
  have hp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hab : (X:ℝ) ≤ 2*X := by linarith
  rw [test,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((K_int X (a+b) hp.le hab).const_mul _) ((K_int X (-(a+b)) hp.le hab).const_mul _)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  exact separate_point X a b (hp.trans_le hx.1)

private theorem exact_term (X : ℕ) (a b : ℝ) :
    factor X a * factor X b =
      coeff X a b * (z X ^ (-(s (a+b))) * Complex.Gamma (s (a+b))) := by
  have hz : z X ≠ 0 := by
    intro h
    have hp := z_im X
    rw [h,Complex.zero_im] at hp
    norm_num at hp
  have hg : Complex.Gamma (s (a+b)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [s_re]; norm_num)
  have he : Complex.exp (-(((a+b)/(X:ℝ)^4:ℝ):ℂ)) =
      Complex.exp (-((a/(X:ℝ)^4:ℝ):ℂ)) * Complex.exp (-((b/(X:ℝ)^4:ℝ):ℂ)) := by
    rw [← Complex.exp_add,add_div,Complex.ofReal_add,neg_add]
  have hs : -s (a+b) = (-(1:ℂ)-Complex.I*(a:ℂ)) + (-(1:ℂ)-Complex.I*(b:ℂ)) := by
    unfold s
    push_cast
    ring
  unfold factor coeff
  rw [he,hs,Complex.cpow_add _ _ hz]
  unfold s at *
  field_simp

theorem factor_test {X : ℕ} {a b : ℝ} (hx : 10^40 ≤ X)
    (h1 : 5*(X:ℝ)/8 ≤ a) (h2 : a ≤ 3*(X:ℝ)/4)
    (h3 : 5*(X:ℝ)/8 ≤ b) (h4 : b ≤ 3*(X:ℝ)/4) :
    ‖factor X a * factor X b - 2*test X a b‖ ≤ 1/10^8 := by
  have hX : 100 ≤ X := by omega
  have hx' : (10:ℝ)^40 ≤ X := by exact_mod_cast hx
  have hx0 : 0 < (X:ℝ) := by linarith
  have hv : 5*(X:ℝ)/4 ≤ a+b := by linarith
  have hpos := window_pos hX hv (by linarith)
  have hneg := window_neg hX hv
  have hc := coeff_upper hX h1 h2 h3 h4
  rw [exact_term,separate X a b hX,← sub_sub,← mul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul (conj _), Complex.norm_conj]
  apply le_trans (add_le_add (mul_le_mul hc hpos (norm_nonneg _) (by positivity))
    (mul_le_mul hc hneg (norm_nonneg _) (by positivity)))
  have hs : (10:ℝ)^20 ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by positivity) hx0.le]
    norm_num at hx' ⊢
    exact hx'
  field_simp
  linarith

end TriangleD062Lap

namespace TriangleD062Lap
noncomputable section
open MeasureTheory Set

def Target : Prop :=
(∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) →
  ∃ η1 C : ℝ, 0 < η1 ∧ η1 < 1 ∧ 0 < C ∧
    ∀ (X : ℕ) (M : ℕ) (γ : Fin M → ℝ),
      10 ≤ X →
      let U : ℝ := ((X : ℝ) ^ 4)
      let PU : ℝ → ℝ := fun v => U / (Real.pi * (1 + U ^ 2 * v ^ 2))
      let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
      let SU : ℝ → ℝ := fun u =>
        ∫ v in Set.Icc (-1 : ℝ) 1,
          ∫ w in Set.Icc (-1 : ℝ) 1,
            PU v * PU w * Real.exp (-(v + w) / 2) *
              (∑ a ∈ Finset.Icc 2 (2 * X + 4),
                ∑ b ∈ Finset.Icc 2 (2 * X + 4),
                  if (a : ℝ) * Real.exp (-v) + (b : ℝ) * Real.exp (-w) ≤ u
                  then z a * z b else 0)
      (∀ i : Fin M, 0 < γ i ∧ γ i ≤ U * (Real.log (X : ℝ)) ^ 2 ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun i : Fin M => s0 ≤ γ i ∧ γ i < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      let P : ℝ → ℂ := fun u =>
        ∑ i : Fin M, ∑ j : Fin M,
          Complex.exp (-(((γ i + γ j) / U : ℝ) : ℂ)) *
          (Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) *
            Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) /
            Complex.Gamma ((2 : ℂ) + Complex.I * ((γ i + γ j : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (((γ i + γ j) * Real.log u : ℝ) : ℂ))
      (∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)), (SU u / u - 2 * (P u).re) ^ 2 / u)
        ≤ C * Real.rpow (Real.log (X : ℝ)) (4 - η1)

private def smoothCount (X : ℕ) : ℝ → ℝ :=
      let U : ℝ := ((X : ℝ) ^ 4)
      let PU : ℝ → ℝ := fun v => U / (Real.pi * (1 + U ^ 2 * v ^ 2))
      let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
      let SU : ℝ → ℝ := fun u =>
        ∫ v in Set.Icc (-1 : ℝ) 1,
          ∫ w in Set.Icc (-1 : ℝ) 1,
            PU v * PU w * Real.exp (-(v + w) / 2) *
              (∑ a ∈ Finset.Icc 2 (2 * X + 4),
                ∑ b ∈ Finset.Icc 2 (2 * X + 4),
                  if (a : ℝ) * Real.exp (-v) + (b : ℝ) * Real.exp (-w) ≤ u
                  then z a * z b else 0)
      SU

private theorem count_meas (X : ℕ) : Measurable (smoothCount X) := by
  unfold smoothCount
  dsimp only
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  let d : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
  let P : ℝ → ℝ := fun v => (X:ℝ)^4 / (Real.pi * (1 + ((X:ℝ)^4)^2 * v^2))
  change Measurable fun t : (ℝ × ℝ) × ℝ =>
    P t.1.2 * P t.2 * Real.exp (-(t.1.2 + t.2) / 2) *
      (∑ a ∈ Finset.Icc 2 (2 * X + 4),
        ∑ b ∈ Finset.Icc 2 (2 * X + 4),
          if (a:ℝ) * Real.exp (-t.1.2) + (b:ℝ) * Real.exp (-t.2) ≤ t.1.1
          then d a * d b else 0)
  have hP : Measurable P := by unfold P; fun_prop
  refine Measurable.mul ?_ ?_
  · exact ((hP.comp measurable_fst.snd).mul (hP.comp measurable_snd)).mul (by fun_prop)
  · let F := fun (a b : ℕ) (t : (ℝ × ℝ) × ℝ) =>
      if (a:ℝ) * Real.exp (-t.1.2) + (b:ℝ) * Real.exp (-t.2) ≤ t.1.1
      then d a * d b else 0
    refine Finset.measurable_fun_sum (f := fun a t => ∑ b ∈ Finset.Icc 2 (2*X+4), F a b t)
      (Finset.Icc 2 (2*X+4)) ?_
    intro a _
    refine Finset.measurable_fun_sum (f := F a) (Finset.Icc 2 (2*X+4)) ?_
    intro b _
    unfold F
    apply Measurable.ite
    · exact measurableSet_le (by fun_prop) (by fun_prop)
    · exact measurable_const
    · exact measurable_const

private theorem count_bound (X : ℕ) : ∃ B : ℝ, ∀ u, ‖smoothCount X u‖ ≤ B := by
  let M := (X : ℝ)^4
  let P := fun v : ℝ => M / (Real.pi * (1 + M ^ 2 * v ^ 2))
  let Z := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) - 1
  let T := Finset.Icc 2 (2 * X + 4)
  let K := ∑ a ∈ T, ∑ b ∈ T, ‖Z a * Z b‖
  have p : ∀ v, ‖P v‖ ≤ M := by
    intro v
    have hm : 0 ≤ M := by unfold M; positivity
    have hpi : 1 ≤ Real.pi * (1 + M^2 * v^2) :=
      one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
        (le_add_of_nonneg_right (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ P v by unfold P; positivity)]
    exact div_le_self hm hpi
  have hi : volume.real (Icc (-1:ℝ) 1) = 2 := by norm_num [Real.volume_real_Icc]
  have hv : volume (Icc (-1:ℝ) 1) < ⊤ := measure_Icc_lt_top
  refine ⟨M * M * Real.exp 1 * K * 2 * 2, fun u => ?_⟩
  unfold smoothCount
  dsimp only
  rw [← hi]
  refine norm_setIntegral_le_of_norm_le_const hv fun v hv' =>
    norm_setIntegral_le_of_norm_le_const hv fun w hw' => ?_
  rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (mul_le_mul (mul_le_mul (p v) (p w) (norm_nonneg _) (by unfold M; positivity))
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)) ?_ (norm_nonneg _) (by positivity)
  · rw [hi]; linarith [hv'.1,hw'.1]
  · unfold K T Z
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ =>
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_))
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg ((ArithmeticFunction.vonMangoldt a - 1 : ℝ) *
        (ArithmeticFunction.vonMangoldt b - 1))

private theorem err_integrable {X : ℕ} (hX : 1 ≤ (X:ℝ)) (p : ℝ → ℝ)
    (hp : ContinuousOn p (Icc (X:ℝ) (2*(X:ℝ)))) :
    IntegrableOn (fun u => (smoothCount X u / u - 2 * p u)^2 / u)
      (Icc (X:ℝ) (2*(X:ℝ))) := by
  obtain ⟨B,hB⟩ := count_bound X
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have hb0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  have hd0 : 0 ≤ D := le_trans (norm_nonneg _) (hD X ⟨le_rfl,by linarith⟩)
  refine Integrable.of_bound ?_ ((B + 2*D)^2) ?_
  · have ha := (count_meas X).aestronglyMeasurable (μ := volume.restrict (Icc (X:ℝ) (2*(X:ℝ))))
    have hb := hp.aestronglyMeasurable measurableSet_Icc (μ := volume)
    exact ((((ha.aemeasurable.div aemeasurable_id).sub (hb.aemeasurable.const_mul 2)).pow_const
      (2 : ℕ)).div aemeasurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu1 : 1 ≤ u := hX.trans hu.1
  rw [norm_div, Real.norm_of_nonneg (by linarith : 0 ≤ u), norm_pow]
  refine (div_le_self (by positivity) hu1).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, Real.norm_of_nonneg (by linarith : 0 ≤ u)]
    exact (div_le_self (norm_nonneg _) hu1).trans (hB u)
  · rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hD u hu) (by norm_num)

private theorem weight_le {X : ℕ} {u : ℝ} (hu : 0 ≤ u) : ‖weight X u‖ ≤ u := by
  rw [weight, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu, Complex.norm_exp]
  refine mul_le_of_le_one_right hu (Real.exp_le_one_iff.mpr ?_)
  simp only [z, Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.I_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero, one_div, Complex.inv_re,
    Complex.natCast_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (div_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))) hu

private theorem pointwise {X : ℕ} {u : ℝ} (hx : (0:ℝ) < X) (hu : 0 < u)
    (h : u ≤ 2*X) (p s J : ℝ) :
    2 * J * ‖weight X u * (p:ℂ)‖ ≤
      J^2 / (X:ℝ) + 4 * (X:ℝ)^4 * ((s - 2*p)^2/u + s^2/u) := by
  have hw : ‖weight X u * (p:ℂ)‖ ^ 2 ≤ u^2 * p^2 := by
    rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (weight_le hu.le) _) (sq_nonneg _)
  have he : 2*p^2 ≤ (s - 2*p)^2 + s^2 := by nlinarith only [sq_nonneg (s-p)]
  have he' : u^2 * p^2 ≤ 4 * (X:ℝ)^3 * ((s - 2*p)^2/u + s^2/u) := by
    rw [← add_div, ← mul_div_assoc, le_div_iff₀ hu]
    have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le h 3) (sq_nonneg p)
    nlinarith only [hc, mul_le_mul_of_nonneg_left he (show 0 ≤ 4*(X:ℝ)^3 by positivity)]
  have hg := mul_le_mul_of_nonneg_left (hw.trans he') (sq_nonneg (X:ℝ))
  apply (mul_le_mul_iff_right₀ hx).mp
  rw [mul_add, mul_div_cancel₀ _ hx.ne']
  nlinarith only [hg, sq_nonneg (J - X * ‖weight X u * (p:ℂ)‖)]

private theorem norm_bound {X : ℕ} (hX : 1 ≤ (X:ℝ)) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Icc (X:ℝ) (2*(X:ℝ)))) (B : ℝ)
    (h : (∫ u in Icc (X:ℝ) (2*(X:ℝ)), (smoothCount X u / u - 2 * p u)^2 / u) ≤ B)
    (h0 : (∫ u in Icc (X:ℝ) (2*(X:ℝ)), (smoothCount X u / u)^2 / u) ≤ B) :
    ‖∫ u in Icc (X:ℝ) (2*(X:ℝ)), weight X u * (p u:ℂ)‖^2 ≤ 8*(X:ℝ)^4*B := by
  let I := Icc (X:ℝ) (2*(X:ℝ))
  let w := fun u : ℝ => weight X u * (p u:ℂ)
  let e := fun u : ℝ => (smoothCount X u / u - 2*p u)^2/u
  let f := fun u : ℝ => (smoothCount X u / u)^2/u
  have hw : IntegrableOn w I := by
    exact (show ContinuousOn w I from (show Continuous (weight X) by
      unfold weight; fun_prop).continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hp)).integrableOn_Icc
  have he : IntegrableOn e I := err_integrable hX p hp
  have hf : IntegrableOn f I := by
    simpa only [mul_zero, sub_zero] using err_integrable hX (fun _ => 0) continuousOn_const
  let J := ‖∫ u in I, w u‖
  have hx : 0 < (X:ℝ) := by linarith
  have hvol : volume.real I = X := by
    rw [Real.volume_real_Icc, show 2*(X:ℝ) - X = X by ring, max_eq_left hx.le]
  have hk : IntegrableOn (fun _ : ℝ => J^2 / X) I := integrable_const _
  have hh : (∫ u in I, 2 * J * ‖w u‖) ≤
      ∫ u in I, J^2 / X + 4*(X:ℝ)^4 * (e u + f u) := by
    refine setIntegral_mono_on (hw.norm.const_mul _) (hk.add ((he.add hf).const_mul _))
      measurableSet_Icc fun u hu => ?_
    exact pointwise hx (hx.trans_le hu.1) hu.2 _ _ _
  have hef : IntegrableOn (fun u => e u + f u) I := he.add hf
  rw [integral_const_mul, integral_add hk (hef.const_mul (4*(X:ℝ)^4)),
    integral_const_mul, integral_add he hf, setIntegral_const, hvol, smul_eq_mul,
    mul_div_cancel₀ _ hx.ne'] at hh
  have hj : J ≤ ∫ u in I, ‖w u‖ := norm_integral_le_integral_norm _
  have hh' := (mul_le_mul_of_nonneg_left hj (by unfold J; positivity : 0 ≤ 2*J)).trans hh
  change (∫ u in I, e u) ≤ B at h
  change (∫ u in I, f u) ≤ B at h0
  change J^2 ≤ 8*(X:ℝ)^4*B
  nlinarith only [hh', mul_le_mul_of_nonneg_left (add_le_add h h0)
    (by positivity : 0 ≤ 4*(X:ℝ)^4)]

private theorem cont_wave {X : ℕ} (hX : 1 ≤ (X:ℝ)) (a b : ℝ) :
    ContinuousOn (wave X a b) (Icc (X:ℝ) (2*(X:ℝ))) := by
  unfold wave
  have hl : ContinuousOn Real.log (Icc (X:ℝ) (2*(X:ℝ))) :=
    Real.continuousOn_log.mono (by
      intro u hu
      have h : 0 < u := by linarith [hu.1]
      exact h.ne')
  exact continuousOn_const.mul ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul hl))).cexp)

private theorem lin_test {X n : ℕ} (hX : 1 ≤ (X:ℝ)) (γ : Fin n → ℝ) :
    (∑ i, ∑ j, test X (γ i) (γ j)) =
    ∫ u in Icc (X:ℝ) (2*(X:ℝ)), weight X u *
      (((∑ i, ∑ j, wave X (γ i) (γ j) u).re):ℂ) := by
  let I := Icc (X:ℝ) (2*(X:ℝ))
  let F := fun (i j : Fin n) (u : ℝ) => weight X u * ((wave X (γ i) (γ j) u).re:ℂ)
  have hf : ∀ i j, IntegrableOn (F i j) I := by
    intro i j
    exact ((show Continuous (weight X) by unfold weight; fun_prop).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (Complex.continuous_re.comp_continuousOn (cont_wave hX (γ i) (γ j))))).integrableOn_Icc
  have hf' (i : Fin n) : IntegrableOn (fun u => ∑ j, F i j u) I :=
    integrable_finsetSum _ fun j _ => hf i j
  simp only [Complex.re_sum, Complex.ofReal_sum, Finset.mul_sum]
  rw [integral_finsetSum (f := fun i u => ∑ j, F i j u) Finset.univ (fun i _ => hf' i)]
  exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum (f := F i) Finset.univ
    (fun j _ => hf i j)).symm)

theorem cauchy (h : Target) (rh : RiemannHypothesis) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧
    ∀ (X n : ℕ) (γ : Fin n → ℝ), 100 ≤ X →
      (∀ i, 0 < γ i ∧ γ i ≤ (X:ℝ)^4 * (Real.log X)^2 ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(γ i:ℂ))=0) →
      (∀ s : ℝ, ((Finset.univ.filter (fun j : Fin n => s ≤ γ j ∧ γ j < s+1)).card:ℝ) ≤
        10*Real.log (|s|+3)) →
      ‖∑ i, ∑ j, test X (γ i) (γ j)‖^2 ≤ C*(X:ℝ)^4 * Real.rpow (Real.log X) (4-η) := by
  obtain ⟨η,C,hη,hη',hc,H⟩ := h (by
    intro s hs h0 h1
    refine rh s hs ?_ ?_
    · rintro ⟨m,rfl⟩
      norm_num [Complex.mul_re] at h0
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · rintro rfl
      simp at h1)
  refine ⟨η,8*C,hη,hη',by positivity,?_⟩
  intro X n γ hX hv hd
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx' : 10 ≤ X := by omega
  have H0 := H X 0 (fun _ => 0) hx' (fun i => Fin.elim0 i) (by
    intro t
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [abs_nonneg t])))
  let P : ℝ → ℝ := fun u => (∑ i, ∑ j, wave X (γ i) (γ j) u).re
  have hP : ContinuousOn P (Icc (X:ℝ) (2*(X:ℝ))) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => cont_wave hx (γ i) (γ j))
  rw [lin_test hx γ, show 8*C*(X:ℝ)^4 * Real.rpow (Real.log X) (4-η) =
      8*(X:ℝ)^4 * (C * Real.rpow (Real.log X) (4-η)) by ring]
  refine norm_bound hx hP _ (H X n γ hx' hv hd) ?_
  dsimp only at H0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re, mul_zero, sub_zero] at H0
  exact H0

end
end TriangleD062Lap

theorem Conjectures.Cuts.Refute711f3c1b826964527eb4f0aa : ¬ ((∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) →
  ∃ η1 C : ℝ, 0 < η1 ∧ η1 < 1 ∧ 0 < C ∧
    ∀ (X : ℕ) (M : ℕ) (γ : Fin M → ℝ),
      10 ≤ X →
      let U : ℝ := ((X : ℝ) ^ 4)
      let PU : ℝ → ℝ := fun v => U / (Real.pi * (1 + U ^ 2 * v ^ 2))
      let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
      let SU : ℝ → ℝ := fun u =>
        ∫ v in Set.Icc (-1 : ℝ) 1,
          ∫ w in Set.Icc (-1 : ℝ) 1,
            PU v * PU w * Real.exp (-(v + w) / 2) *
              (∑ a ∈ Finset.Icc 2 (2 * X + 4),
                ∑ b ∈ Finset.Icc 2 (2 * X + 4),
                  if (a : ℝ) * Real.exp (-v) + (b : ℝ) * Real.exp (-w) ≤ u
                  then z a * z b else 0)
      (∀ i : Fin M, 0 < γ i ∧ γ i ≤ U * (Real.log (X : ℝ)) ^ 2 ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun i : Fin M => s0 ≤ γ i ∧ γ i < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      let P : ℝ → ℂ := fun u =>
        ∑ i : Fin M, ∑ j : Fin M,
          Complex.exp (-(((γ i + γ j) / U : ℝ) : ℂ)) *
          (Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ i : ℂ)) *
            Complex.Gamma ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) /
            Complex.Gamma ((2 : ℂ) + Complex.I * ((γ i + γ j : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (((γ i + γ j) * Real.log u : ℝ) : ℂ))
      (∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)), (SU u / u - 2 * (P u).re) ^ 2 / u)
        ≤ C * Real.rpow (Real.log (X : ℝ)) (4 - η1)) := by
  intro h
  obtain ⟨η,C,he,he',hc,hl⟩ := TriangleD062Lap.cauchy h riemannHypothesis
  exact TriangleD062Lap.combine riemannHypothesis η C he he' hc TriangleD062Lap.factor_lower TriangleD062Lap.factor_test hl
