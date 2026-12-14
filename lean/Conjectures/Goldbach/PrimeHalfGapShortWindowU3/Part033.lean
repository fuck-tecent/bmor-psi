import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Base
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part001
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part005
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part032

/- Dec12RowEdges.  -/
section
open Finset GreenTao
namespace PrimeHalfGap.Dispersion.RowForms

def gapForm {N : ℕ} (j : Fin 4) (x : Fin 4 → ZMod N) : ZMod N :=
  ![x 1+x 2+x 3, x 0-x 2-2*x 3, x 0+x 1-x 3, x 0+2*x 1+x 2] j

theorem gapForm_indep {N : ℕ} (j : Fin 4) (f : ZMod N → ℝ) :
    IndepOf j (fun x => f (gapForm j x)) := by
  intro x y h
  fin_cases j <;> simp [gapForm] <;> congr 1 <;>
    first | rw [h 1 (by decide),h 2 (by decide),h 3 (by decide)]
          | rw [h 0 (by decide),h 2 (by decide),h 3 (by decide)]
          | rw [h 0 (by decide),h 1 (by decide),h 3 (by decide)]
          | rw [h 0 (by decide),h 1 (by decide),h 2 (by decide)]

private def edgeEquiv (N : ℕ) :
    (Fin 4 → ZMod N) ≃ ZMod N × ZMod N × ZMod N × ZMod N where
  toFun x := (x 1, x 3, x 0+x 1-x 3, x 1+x 2+x 3)
  invFun p := ![p.2.2.1-p.1+p.2.1, p.1, p.2.2.2-p.1-p.2.1, p.2.1]
  left_inv x := by funext j; fin_cases j <;> simp <;> ring
  right_inv := by rintro ⟨u,v,m,d⟩; simp; constructor <;> ring

theorem gapForm_average {N : ℕ} [NeZero N] (f : Fin 4 → ZMod N → ℝ) :
    (∑ x : Fin 4 → ZMod N, ∏ j, f j (gapForm j x)) / (N:ℝ)^4 =
      (∑ m : ZMod N, ∑ d : ZMod N, f 0 d * f 1 (m-d) * f 2 m * f 3 (m+d)) / (N:ℝ)^2 := by
  let F (m d : ZMod N) := f 0 d * f 1 (m-d) * f 2 m * f 3 (m+d)
  have h : (∑ x : Fin 4 → ZMod N, ∏ j, f j (gapForm j x)) =
      ∑ p : ZMod N × ZMod N × ZMod N × ZMod N, F p.2.2.1 p.2.2.2 := by
    apply Fintype.sum_equiv (edgeEquiv N)
    intro x
    rw [Fin.prod_univ_four]
    simp only [F,edgeEquiv,Equiv.coe_fn_mk,gapForm,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [show x 0+x 1-x 3-(x 1+x 2+x 3) = x 0-x 2-2*x 3 by ring,
        show x 0+x 1-x 3+(x 1+x 2+x 3) = x 0+2*x 1+x 2 by ring]
    rfl
  rw [h]
  simp only [Fintype.sum_prod_type, sum_const,card_univ,ZMod.card,nsmul_eq_mul,F]
  field_simp

private def splitEquiv (N : ℕ) :
    (Fin 4 → ZMod N) ≃ ZMod N × (Fin 3 → ZMod N) where
  toFun x := (x 0,fun i => x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by funext j; cases j using Fin.cases <;> simp
  right_inv := by rintro ⟨z,y⟩; simp

theorem gapForm_cut {N : ℕ} [NeZero N] {f : ZMod N → ℝ} {η : ℝ}
    (hf : CutSmall 3 N f η) :
    HCutSmall 4 N 0 (fun x => f (gapForm 0 x)) η := by
  intro u hu hi h₀
  let v (i : Fin 3) (y : Fin 3 → ZMod N) := u i.succ (Fin.cons 0 y)
  have hv : CutTest 3 v := by
    refine ⟨fun i y => hu i.succ _,?_⟩
    intro i a b h
    apply hi i.succ
    intro j hj
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp [h j (by simpa using hj)]
  have he : (∑ x : Fin 4 → ZMod N, f (gapForm 0 x) * ∏ i ∈ univ.erase 0, u i x) =
      ∑ p : ZMod N × (Fin 3 → ZMod N), f (∑ i, p.2 i) * ∏ i, v i p.2 := by
    apply Fintype.sum_equiv (splitEquiv N)
    intro x
    have hvx (i : Fin 3) : v i ((splitEquiv N x).2) = u i.succ x := by
      apply h₀
      intro j hj
      cases j using Fin.cases with
      | zero => contradiction
      | succ j => simp [splitEquiv]
    rw [Fin.sum_univ_three,Fin.prod_univ_three]
    simp only [hvx]
    rw [show (univ.erase (0:Fin 4)) = {1,2,3} by decide]
    simp [gapForm,splitEquiv,mul_assoc]
  simp only [he,Fintype.sum_prod_type,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  have h := hf v hv
  unfold cutCorr at h
  convert h using 2
  field_simp

end PrimeHalfGap.Dispersion.RowForms
end

/- Dec12RowForms.  -/
section
open Finset GreenTao
namespace PrimeHalfGap.Dispersion.RowForms

theorem progForm_four {N : ℕ} (j : Fin 4) (x : Fin 4 → ZMod N) :
    progForm j x = gapForm j x := by
  fin_cases j <;> norm_num [progForm, Fin.sum_univ_four, coeff, gapForm] <;> ring

theorem half_gap_linear_forms (η : ℝ) (hη : 0 < η) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N.Prime → N₀ ≤ N →
      ∀ b : Fin 4 → ℕ, HLinearForms 4 N (fun j x => gtNu 4 w N (b j) (gapForm j x)) η := by
  simpa only [progForm_four] using progressions_with_step_linear_forms 4 (by decide) η hη

end PrimeHalfGap.Dispersion.RowForms
end

/- Dec12RowMajorant.  -/
section
open Filter Finset GreenTao
namespace PrimeHalfGap.Dispersion.RowForms

noncomputable def rowPrime (w N b : ℕ) (x : ZMod N) : ℝ :=
  let W := gtW w
  let n := W * x.val + b
  if gtR 4 N < n ∧ n ≤ N^2 then ((W.totient:ℝ)/W) * weight n else 0

theorem rowPrime_nonneg (w N b : ℕ) (x : ZMod N) : 0 ≤ rowPrime w N b x := by
  dsimp only [rowPrime,weight]
  split_ifs <;> positivity

theorem row_log_mass (w : ℕ) :
    ∀ᶠ N : ℕ in atTop, let W := gtW w
      ((W.totient:ℝ)/W) * (2 * Real.log N) ≤ 4096 * selbergG W (gtR 4 N) := by
  let W := gtW w
  let d := ((W.totient:ℝ)/W)
  have hW : 0 < W := TZPS.primorial_pos _
  have hd : 0 < d := div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)) (Nat.cast_pos.mpr hW)
  obtain ⟨C,_,hC⟩ := TZPS.sqfHarmonic_approx hW
  let a := 1 / (gtExpo 4:ℝ)
  have ha : 0 < a := by norm_num [a,gtExpo]
  have ha' : a < 1 := by norm_num [a,gtExpo]
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [PrimeCube.level_bounds ha ha',
    hl.eventually_ge_atTop ((2*(C+d*Real.log 2))/(d*a))] with N hf hN
  let R := gtR 4 N
  obtain ⟨hR,_,hlog⟩ := hf
  have h := (abs_le.mp (hC R hR)).1
  have hN' := (div_le_iff₀ (mul_pos hd ha)).mp hN
  change 2*(C+d*Real.log 2) ≤ Real.log (N:ℝ)*(d*a) at hN'
  change a*Real.log (N:ℝ) ≤ _ + Real.log (R:ℝ) at hlog
  have hh := mul_le_mul_of_nonneg_left hlog hd.le
  change -C ≤ selbergG W R - d * Real.log (R:ℝ) at h
  change d * (2 * Real.log (N:ℝ)) ≤ 4096 * selbergG W R
  norm_num [a,gtExpo] at hh hN'
  linarith only [h,hN',hh]

theorem rowPrime_majorized (w : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, ∀ x : ZMod N, rowPrime w N b x ≤ 4096 * gtNu 4 w N b x := by
  filter_upwards [row_log_mass w] with N h
  intro b x
  let W := gtW w
  let n := W * x.val + b
  have hnn : 0 ≤ 4096 * gtNu 4 w N b x :=
    mul_nonneg (by norm_num) (selbergNu_nonneg _ _ _ _)
  by_cases hr : gtR 4 N < n ∧ n ≤ N^2
  · change (if gtR 4 N < n ∧ n ≤ N^2 then ((W.totient:ℝ)/W) * weight n else 0) ≤ _
    rw [ite_eq_left hr, weight]
    split_ifs with hp
    · rw [gtNu,selbergNu_of_prime _ _ _ _ hp hr.1]
      apply le_trans _ h
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ht := Real.log_le_log (Nat.cast_pos.mpr hp.pos)
        (show (n:ℝ) ≤ (N:ℝ)^2 by exact_mod_cast hr.2)
      simpa only [Real.log_pow,Nat.cast_ofNat] using ht
    · rw [mul_zero]
      exact hnn
  · change (if gtR 4 N < n ∧ n ≤ N^2 then ((W.totient:ℝ)/W) * weight n else 0) ≤ _
    rw [ite_eq_right hr]
    exact hnn

theorem half_gap_envelope (η : ℝ) (hη : 0 < η) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N.Prime → N₀ ≤ N →
      ∀ b : Fin 4 → ℕ, ∃ ν : Fin 4 → ZMod N → ℝ,
        HLinearForms 4 N (fun j x => ν j (gapForm j x)) η ∧
        ∀ j x, rowPrime w N (b j) x ≤ 4096 * ν j x := by
  obtain ⟨w₀,hw⟩ := half_gap_linear_forms η hη
  refine ⟨w₀,?_⟩
  intro w hw'
  obtain ⟨A,hA⟩ := hw w hw'
  obtain ⟨B,hB⟩ := eventually_atTop.mp (rowPrime_majorized w)
  exact ⟨max A B,fun N _ hp hN b => ⟨fun j => gtNu 4 w N (b j),
    hA N hp ((le_max_left ..).trans hN) b, fun j => hB N ((le_max_right ..).trans hN) (b j)⟩⟩

end PrimeHalfGap.Dispersion.RowForms
end
