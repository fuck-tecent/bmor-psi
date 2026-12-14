import Mathlib
import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle015
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle028

section
section
open Finset Real
open SmoothPred.D5

namespace SmoothPred.L5




theorem terminal_log_difference_sum (s : List ℝ) (N : ℕ) (hN : 0 < N)
    {A B x₀ v : ℝ} (hA : 0 < A) (hv : 0 < v)
    (hs : ∀ h ∈ s, 0 < h)
    (hX : A ≤ x₀) (hY : x₀+(N:ℝ)+s.sum ≤ B)
    (hLo : v*(((s.length+1).factorial:ℝ)*B^(-((s.length:ℝ)+2)))*s.prod ≤ 1) :
    let lo := v*(((s.length+1).factorial:ℝ)*B^(-((s.length:ℝ)+2)))*s.prod
    let hi := v*(((s.length+1).factorial:ℝ)*A^(-((s.length:ℝ)+2)))*s.prod
    ‖∑ j ∈ range N, e (v*(-1:ℝ)^(s.length+1)*
      forwardDifferences s Real.log (x₀+(j:ℝ)))‖ ≤
      5*(hi/lo)*(N:ℝ)*√lo+10/√lo := by
  dsimp only
  let lo := v*(((s.length+1).factorial:ℝ)*B^(-((s.length:ℝ)+2)))*s.prod
  let hi := v*(((s.length+1).factorial:ℝ)*A^(-((s.length:ℝ)+2)))*s.prod
  have hP : 0 < s.prod := List.prod_pos (fun h hh => hs h hh)
  have hS : 0 ≤ s.sum := List.sum_nonneg (fun h hh => (hs h hh).le)
  have hB : 0 < B := by linarith
  have hFact : 0 < ((s.length+1).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hlo : 0 < lo := mul_pos (mul_pos hv (mul_pos hFact (Real.rpow_pos_of_pos hB _))) hP
  have hhi : 0 < hi := mul_pos (mul_pos hv (mul_pos hFact (Real.rpow_pos_of_pos hA _))) hP
  let u := v*(-1:ℝ)^(s.length+1)
  let f (j : ℕ) (x : ℝ) := u * forwardDifferences s (realLogTower j) (x₀+x)
  have hDiff (j : ℕ) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) (N:ℝ)) :
      HasDerivAt (f j) (f (j+1) y) y := by
    have h1 : A ≤ x₀+y := by linarith [hy.1]
    have h2 : x₀+y+s.sum ≤ B := by linarith [hy.2]
    have h := forwardDifferences_hasDerivAt s (fun h hh => (hs h hh).le) _ _
      (fun t ht => realLogTower_hasDerivAt j (hA.trans_le ht.1)) h1 h2
    have h' : HasDerivAt (fun x : ℝ => forwardDifferences s (realLogTower j) (x₀+x))
        (forwardDifferences s (realLogTower (j+1)) (x₀+y)) y := by
      have hx := h.comp y ((hasDerivAt_id y).const_add x₀)
      simpa only [Function.comp_def,id_eq,mul_one] using hx
    exact h'.const_mul u
  have hVal (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) (N:ℝ)) :
      lo ≤ f 2 y ∧ f 2 y ≤ (hi/lo)*lo := by
    have h1 : A ≤ x₀+y := by linarith [hy.1]
    have h2 : x₀+y+s.sum ≤ B := by linarith [hy.2]
    obtain ⟨hl,hh⟩ := log_forward_second_bounds hA s (fun h hh => (hs h hh).le) h1 h2
    have hlo' := mul_le_mul_of_nonneg_left hl hv.le
    have hhi' := mul_le_mul_of_nonneg_left hh hv.le
    rw [div_mul_cancel₀ _ hlo.ne']
    simpa only [f,u,lo,hi,mul_assoc] using And.intro hlo' hhi'
  simpa only [f,u,realLogTower] using
    real_second_derivative_exp_sum (f 0) (f 1) (f 2) N hN hlo hLo
      (div_nonneg hhi.le hlo.le) (hDiff 0) (hDiff 1) hVal

end SmoothPred.L5
end


section
open Finset Real
open SmoothPred.D5

namespace SmoothPred.L5

private theorem log_step_bounds {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ log (x+1)-log x ∧ log (x+1)-log x ≤ 1/x := by
  have hp : 0 < x+1 := by linarith
  have hl := one_sub_inv_le_log_of_pos (div_pos hp hx)
  have hu := log_le_sub_one_of_pos (div_pos hp hx)
  rw [log_div hp.ne' hx.ne',inv_div] at hl
  rw [log_div hp.ne' hx.ne'] at hu
  have hl' : 1-x/(x+1)=1/(x+1) := by field_simp [hp.ne']; ring
  have hu' : (x+1)/x-1=1/x := by field_simp [hx.ne']; ring
  exact ⟨by rwa [hl'] at hl,by rwa [hu'] at hu⟩

private theorem log_step_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    log (y+1)-log y ≤ log (x+1)-log x := by
  have hy := hx.trans_le hxy
  have hpx : 0 < x+1 := by linarith
  have hpy : 0 < y+1 := by linarith
  rw [←log_div hpy.ne' hy.ne', ←log_div hpx.ne' hx.ne']
  refine log_le_log (div_pos hpy hy) ?_
  rw [div_le_div_iff₀ hy hx]
  nlinarith only [hxy]



theorem small_log_progression {x₀ v B : ℝ} (hx : 0 < x₀) (hv : 0 < v)
    (hv' : 2*v ≤ x₀) (n : ℕ) (hB : x₀+(n:ℝ)+1 ≤ B) :
    ‖∑ j ∈ range (n+1), e (v*log (x₀+(j:ℝ)))‖ ≤ B/v := by
  let δ := v/B
  have hB0 : 0 < B := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hδ : 0 < δ := div_pos hv hB0
  have hd : δ ≤ 1/2 := by
    dsimp [δ]
    rw [div_le_iff₀ hB0]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  let f (j : ℕ) := v*log (x₀+(j:ℝ))
  have hcell (j : ℕ) (hj : j ≤ n) :
      δ ≤ f (j+1)-f j-(0:ℤ) ∧ f (j+1)-f j-(0:ℤ) ≤ 1-δ := by
    have hjr : (j:ℝ)≤n := Nat.cast_le.mpr hj
    let x := x₀+(j:ℝ)
    have hxp : 0 < x := by dsimp [x]; positivity
    have hx1 : x+1 ≤ B := by dsimp [x]; linarith
    obtain ⟨hl,hu⟩ := log_step_bounds hxp
    have hl' : v/B ≤ v*(log (x+1)-log x) := by
      calc
        _ = v*(1/B) := by ring
        _ ≤ v*(1/(x+1)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith) hx1) hv.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hl hv.le
    have hu' : v*(log (x+1)-log x) ≤ 1/2 := by
      refine (mul_le_mul_of_nonneg_left hu hv.le).trans ?_
      rw [←div_eq_mul_one_div,div_le_iff₀ hxp]
      dsimp [x]
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    simp only [Int.cast_zero,sub_zero,f,Nat.cast_succ]
    constructor
    · simpa [x, mul_sub, add_assoc] using hl'
    · have h := hu'.trans (show 1/2 ≤ 1-δ by linarith)
      simpa [x,mul_sub, add_assoc] using h
  have hmono : (∀ j<n, f (j+2)-f (j+1) ≤ f (j+1)-f j) ∨
      (∀ j<n, f (j+1)-f j ≤ f (j+2)-f (j+1)) := by
    apply Or.inl
    intro j _
    have h := log_step_antitone (x:=x₀+(j:ℝ)) (y:=x₀+(j:ℝ)+1)
      (by positivity) (by linarith)
    have he : x₀+(j:ℝ)+1+1 = x₀+(j:ℝ)+2 := by ring
    rw [he] at h
    simpa [f, Nat.cast_add, mul_sub,add_assoc] using mul_le_mul_of_nonneg_left h hv.le
  have hu := kusmin_landau hδ f n 0 hcell hmono
  simpa only [f,δ,one_div,inv_div] using hu

end SmoothPred.L5
end


section
open Finset Real
open SmoothPred.D5
open scoped ComplexConjugate

namespace SmoothPred.L5

private theorem e_neg_phase (x : ℝ) : e (-x) = conj (e x) := by
  have he : e 0 = 1 := by simp [e]
  simpa [he] using e_sub 0 x

private theorem norm_sum_neg_phase (S : Finset ℕ) (f : ℕ → ℝ) :
    ‖∑ j ∈ S, e (-f j)‖ = ‖∑ j ∈ S, e (f j)‖ := by
  simp only [e_neg_phase, ← map_sum, Complex.norm_conj]

private theorem neg_pow_one_or_neg (n : ℕ) :
    (-1:ℝ)^n = 1 ∨ (-1:ℝ)^n = -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    rcases ih with h|h
    · right; simp [h]
    · left; simp [h]


theorem terminal_log_difference_sum_abs (s : List ℝ) (N : ℕ) (hN : 0 < N)
    {A B x₀ v : ℝ} (hA : 0 < A) (hv : v ≠ 0)
    (hs : ∀ h ∈ s, 0 < h)
    (hX : A ≤ x₀) (hY : x₀+(N:ℝ)+s.sum ≤ B)
    (hLo : |v| *(((s.length+1).factorial:ℝ)*B^(-((s.length:ℝ)+2)))*s.prod ≤ 1) :
    let lo := |v| *(((s.length+1).factorial:ℝ)*B^(-((s.length:ℝ)+2)))*s.prod
    let hi := |v| *(((s.length+1).factorial:ℝ)*A^(-((s.length:ℝ)+2)))*s.prod
    ‖∑ j ∈ range N, e (v*forwardDifferences s Real.log (x₀+(j:ℝ)))‖ ≤
      5*(hi/lo)*(N:ℝ)*√lo+10/√lo := by
  dsimp only
  have h := terminal_log_difference_sum s N hN hA (abs_pos.mpr hv) hs hX hY hLo
  have he : |v| *(-1:ℝ)^(s.length+1) = v ∨ |v| *(-1:ℝ)^(s.length+1) = -v := by
    rcases neg_pow_one_or_neg (s.length+1) with hh|hh <;> rw [hh]
    · by_cases hv0 : 0 ≤ v
      · left; simp [abs_of_nonneg hv0]
      · right; simp [abs_of_nonpos (le_of_not_ge hv0)]
    · by_cases hv0 : 0 ≤ v
      · right; simp [abs_of_nonneg hv0]
      · left; simp [abs_of_nonpos (le_of_not_ge hv0)]
  rcases he with h1|h1
  · simpa only [h1] using h
  · rw [h1] at h
    simpa only [neg_mul,norm_sum_neg_phase] using h


theorem small_log_progression_abs {x₀ v B : ℝ} (hx : 0 < x₀) (hv : v ≠ 0)
    (hv' : 2*|v| ≤ x₀) (n : ℕ) (hB : x₀+(n:ℝ)+1 ≤ B) :
    ‖∑ j ∈ range (n+1), e (v*log (x₀+(j:ℝ)))‖ ≤ B/|v| := by
  have h := small_log_progression hx (abs_pos.mpr hv) hv' n hB
  by_cases hv0 : 0 ≤ v
  · simpa only [abs_of_nonneg hv0] using h
  · rw [abs_of_nonpos (le_of_not_ge hv0)] at h
    simpa only [neg_mul,norm_sum_neg_phase,abs_of_nonpos (le_of_not_ge hv0)] using h

end SmoothPred.L5
end


section
open Finset Real Filter
open scoped BigOperators Topology
open SmoothPred.D5

namespace SmoothPred.L5

noncomputable def a4ShiftH (N : ℕ) (ω : ℝ) : ℕ := ⌊(N:ℝ)^ω⌋₊

noncomputable def a4ShiftLower (N : ℕ) (ω : ℝ) : ℕ := ⌈(N:ℝ)^(ω/2)⌉₊




theorem a4_floor_shift_constraints {N : ℕ} {ω : ℝ} (hN : 0<N)
    (hω : 0<ω) (hω1 : ω≤1) (hlarge : 4≤(N:ℝ)^(3*ω/8)) :
    let H := a4ShiftH N ω
    let b := a4ShiftLower N ω
    0<b ∧ 0<H ∧ b≤H ∧ H≤N ∧ (b:ℝ)/(H:ℝ)≤(N:ℝ)^(-ω/8) ∧
      ∀ d : ℕ, b≤d → d<H → (N:ℝ)^(ω/2)≤(d:ℝ) ∧ (d:ℝ)≤(N:ℝ)^ω := by
  dsimp only
  let H := a4ShiftH N ω
  let b := a4ShiftLower N ω
  have hN1 : (1:ℝ)≤(N:ℝ) := by exact_mod_cast hN
  have hNf := zero_lt_one.trans_le hN1
  have hpow1 : 1≤(N:ℝ)^(ω/2) := Real.one_le_rpow hN1 (by positivity)
  have hpow2 : (4:ℝ)≤(N:ℝ)^ω := hlarge.trans
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hH_up : (H:ℝ)≤(N:ℝ)^ω := Nat.floor_le (by positivity)
  have hH_dn : (N:ℝ)^ω/2≤(H:ℝ) := by
    have hh := Nat.lt_floor_add_one ((N:ℝ)^ω)
    change (N:ℝ)^ω < (H:ℝ)+1 at hh
    linarith
  have hb_up : (b:ℝ)≤2*(N:ℝ)^(ω/2) := by
    have hb' := Nat.ceil_lt_add_one (show (0:ℝ)≤(N:ℝ)^(ω/2) by positivity)
    change (b:ℝ) < (N:ℝ)^(ω/2)+1 at hb'
    linarith
  have hb_dn : (N:ℝ)^(ω/2)≤(b:ℝ) := Nat.le_ceil _
  have hHpos : 0<(H:ℝ) := by linarith
  have hbpos : 0<(b:ℝ) := by linarith
  have hcost : (b:ℝ)/(H:ℝ)≤(N:ℝ)^(-ω/8) := calc
    _ ≤ (2*(N:ℝ)^(ω/2))/((N:ℝ)^ω/2) := by
      apply (div_le_div_iff₀ hHpos (by positivity)).mpr
      calc
        _ ≤ 2*(N:ℝ)^(ω/2)*((N:ℝ)^ω/2) :=
          mul_le_mul_of_nonneg_right hb_up (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hH_dn (by positivity)
    _ = 4*(N:ℝ)^(-ω/2) := by
      rw [div_div_eq_mul_div, mul_comm (2*(N:ℝ)^(ω/2)) 2,←mul_assoc,
        show (2:ℝ)*2=4 by norm_num,mul_div_assoc,← Real.rpow_sub hNf]
      have he : ω/2-ω= -ω/2 := by ring
      rw [he]
    _ ≤ (N:ℝ)^(3*ω/8)*(N:ℝ)^(-ω/2) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hNf]
      have he : 3*ω/8+-ω/2= -ω/8 := by ring
      rw [he]
  have hcap : (H:ℝ)≤(N:ℝ) := hH_up.trans (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hN1 hω1))
  have hBH : (b:ℝ)≤(H:ℝ) := (div_le_one hHpos).mp
    (hcost.trans (by simpa only [Real.rpow_zero] using (Real.rpow_le_rpow_of_exponent_le hN1 (show -ω/8≤0 by linarith))))
  refine ⟨by exact_mod_cast hbpos,by exact_mod_cast hHpos,by exact_mod_cast hBH,
    by exact_mod_cast hcap,hcost,?_⟩
  intro d hbd hdH
  exact ⟨hb_dn.trans (Nat.cast_le.mpr hbd), (Nat.cast_le.mpr hdH.le).trans hH_up⟩



theorem a4_normalized_second_budget {X m lo C C₀ a₀ b₀ ε : ℝ}
    (hX : 1≤X) (hm : 0 ≤ m) (hmX : m≤X)
    (hlo : 0<lo) (hC : 0≤C) (hC₀ : C≤C₀) (ha₀ : 0<a₀) (hb₀ : 0≤b₀)
    (hL : a₀*X^(-2+ε)≤lo) (hU : lo≤b₀*X^(-ε)) :
    5*C*m*√lo+10/√lo ≤ (5*C₀*√b₀+10/√a₀)*X*X^(-ε/2) := by
  have hXpos := zero_lt_one.trans_le hX
  have hC0pos : 0≤C₀ := hC.trans hC₀
  have hslo : √a₀*X^(-1+ε/2)≤√lo := calc
    _ = √(a₀*X^(-2+ε)) := by
      rw [Real.sqrt_mul ha₀.le,Real.sqrt_eq_rpow (X^(-2+ε)),← Real.rpow_mul hXpos.le]
      have he : (-2+ε)*(1/2:ℝ)= -1+ε/2 := by ring
      rw [he]
    _ ≤ _ := Real.sqrt_le_sqrt hL
  have hshi : √lo≤√b₀*X^(-ε/2) := calc
    _ ≤ √(b₀*X^(-ε)) := Real.sqrt_le_sqrt hU
    _ = _ := by
      rw [Real.sqrt_mul hb₀, Real.sqrt_eq_rpow (X^(-ε)),← Real.rpow_mul hXpos.le]
      have he : (-ε)*(1/2:ℝ)= -ε/2 := by ring
      rw [he]
  have h1 : 5*C*m*√lo≤5*C₀*√b₀*X*X^(-ε/2) := calc
    _ ≤ (5*C₀*X)*(√b₀*X^(-ε/2)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC₀ (by norm_num)) hmX hm (by positivity))
        hshi (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring
  have ht : X^(-1+ε/2)*(X*X^(-ε/2))=1 := by
    nth_rw 2 [← Real.rpow_one X]
    rw [← Real.rpow_add hXpos,← Real.rpow_add hXpos]
    have he : -1+ε/2+(1+-ε/2)=0 := by ring
    rw [he,Real.rpow_zero]
  have hs0 : 0<√a₀ := Real.sqrt_pos.mpr ha₀
  have hn0 : 0<√lo := Real.sqrt_pos.mpr hlo
  have h2 : 10/√lo≤(10/√a₀)*X*X^(-ε/2) := calc
    _ ≤ 10/(√a₀*X^(-1+ε/2)) := by
      apply (div_le_div_iff₀ hn0 (by positivity)).mpr
      exact mul_le_mul_of_nonneg_left hslo (by norm_num)
    _ = _ := by
      apply (div_eq_iff (mul_pos hs0 (Real.rpow_pos_of_pos hXpos _)).ne').mpr
      symm
      calc
        _ = (10/√a₀*√a₀)*(X^(-1+ε/2)*(X*X^(-ε/2))) := by ring
        _ = _ := by rw [ht,mul_one,div_mul_cancel₀ _ hs0.ne']
  calc
    _ ≤ 5*C₀*√b₀*X*X^(-ε/2)+(10/√a₀)*X*X^(-ε/2) := add_le_add h1 h2
    _ = _ := by ring



theorem a4_absorb_terminal_constant {X D ε : ℝ} (hX : 0<X)
    (hD : D≤X^(ε/4)) :
    D*X*X^(-ε/2) ≤ X*X^(-ε/4) := calc
  _ ≤ (X^(ε/4)*X)*X^(-ε/2) := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hD hX.le) (by positivity)
  _ = X*(X^(ε/4)*X^(-ε/2)) := by ring
  _ = _ := by
    rw [← Real.rpow_add hX]
    have he : ε/4+-ε/2= -ε/4 := by ring
    rw [he]


private theorem a4_forwardDifferences_step_comm (s : List ℝ) (d : ℝ)
    (f : ℝ→ℝ) (x : ℝ) :
    forwardDifferences s (fun y => f (y+d)-f y) x =
      forwardDifferences s f (x+d)-forwardDifferences s f x := by
  induction s generalizing x with
  | nil => rfl
  | cons h t ih =>
      simp only [forwardDifferences,ih]
      rw [show x+h+d=x+d+h by ring]
      ring



theorem a4_discrete_real_forward (lags : List ℕ) (x₀ : ℝ) (f : ℝ→ℝ) (n : ℕ) :
    a4PhaseDifferences lags (fun k => f (x₀+(k:ℝ))) n =
      forwardDifferences (lags.map (fun h : ℕ => (h:ℝ))) f (x₀+(n:ℝ)) := by
  induction lags generalizing f n with
  | nil => rfl
  | cons d ds ih =>
      rw [a4PhaseDifferences]
      have hf : (fun k : ℕ => f (x₀+((k+d:ℕ):ℝ))-f (x₀+(k:ℝ))) =
          fun k : ℕ => (fun y => f (y+(d:ℝ))-f y) (x₀+(k:ℝ)) := by
        funext k
        push_cast
        rw [add_assoc]
      rw [hf,ih (fun y => f (y+(d:ℝ))-f y) n,a4_forwardDifferences_step_comm]
      rfl

noncomputable def a4LogLo (v B : ℝ) (lags : List ℕ) : ℝ :=
  |v| * (((lags.length+1).factorial:ℝ)*B^(-((lags.length:ℝ)+2)))*
    (lags.map (fun h : ℕ => (h:ℝ))).prod

noncomputable def a4LogHi (v A : ℝ) (lags : List ℕ) : ℝ :=
  |v| * (((lags.length+1).factorial:ℝ)*A^(-((lags.length:ℝ)+2)))*
    (lags.map (fun h : ℕ => (h:ℝ))).prod

private theorem a4_cast_lags_sum (lags : List ℕ) :
    (lags.map (fun d : ℕ => (d:ℝ))).sum=(lags.sum:ℝ) := by
  induction lags with
  | nil => simp
  | cons d ds ih => simp only [List.map_cons,List.sum_cons,ih,Nat.cast_add]




theorem a4_signed_terminal_window {N l r : ℕ} {A B x₀ v C₀ a₀ b₀ ε : ℝ}
    (hN : 0<N) (hr : r≤N) (hA : 0<A) (hv : v≠0)
    (hX : A≤x₀+(l:ℝ)) (hY : x₀+(r:ℝ)≤B)
    (lags : List ℕ) (hpos : ∀ d∈lags, 0<d)
    (ha₀ : 0<a₀) (hb₀ : 0≤b₀)
    (hL : a₀*(N:ℝ)^(-2+ε)≤a4LogLo v B lags)
    (hU : a4LogLo v B lags≤b₀*(N:ℝ)^(-ε))
    (hLo1 : a4LogLo v B lags≤1)
    (hR : a4LogHi v A lags / a4LogLo v B lags≤C₀) :
    ‖∑ n∈Ico l (r-lags.sum), a4ExpPhase (2*π)
        (a4PhaseDifferences lags (fun k => v*log (x₀+(k:ℝ))) n)‖ ≤
      (5*C₀*√b₀+10/√a₀)*(N:ℝ)*(N:ℝ)^(-ε/2) := by
  let s := lags.map (fun d : ℕ => (d:ℝ))
  let lo := a4LogLo v B lags
  let hi := a4LogHi v A lags
  let m := r-lags.sum-l
  have hN1 : (1:ℝ)≤(N:ℝ) := by exact_mod_cast hN
  have hnF : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hlop : 0<lo := (mul_pos ha₀ (Real.rpow_pos_of_pos hnF _)).trans_le hL
  have hs : ∀ d∈s, (0:ℝ)<d := by
    intro d hd
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    exact_mod_cast hpos k hk
  have hhip : 0<hi := by
    have hfact : 0<((lags.length+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    exact mul_pos (mul_pos (abs_pos.mpr hv) (mul_pos hfact (Real.rpow_pos_of_pos hA _)))
      (List.prod_pos hs)
  have hratio : 0≤hi/lo := (div_pos hhip hlop).le
  have hC0 : 0≤C₀ := hratio.trans hR
  have hsum_real : s.sum=(lags.sum:ℝ) := a4_cast_lags_sum lags
  by_cases hm : 0 < m
  · have hidx : l+m=r-lags.sum := by dsimp [m] at *; omega
    have hdom : x₀+(l:ℝ)+(m:ℝ)+s.sum≤B := by
      have hidx' : l+m+lags.sum=r := by dsimp [m] at *; omega
      have hcast : (l:ℝ)+(m:ℝ)+(lags.sum:ℝ)=(r:ℝ) := by exact_mod_cast hidx'
      rw [hsum_real]
      linarith
    have hlo' : |v| * (((s.length+1).factorial:ℝ)*B^(-((s.length:ℝ)+2)))*s.prod≤1 := by
      simpa [s,a4LogLo] using hLo1
    have hbase := terminal_log_difference_sum_abs s m hm hA hv hs hX hdom hlo'
    have hbase' :
        ‖∑ j∈range m,e (v*forwardDifferences s Real.log ((x₀+(l:ℝ))+(j:ℝ)))‖≤
          5*(hi/lo)*(m:ℝ)*√lo+10/√lo := by
      simpa [s,lo,hi,a4LogLo,a4LogHi] using hbase
    have hin : (∑ n∈Ico l (r-lags.sum),a4ExpPhase (2*π)
        (a4PhaseDifferences lags (fun k => v*log (x₀+(k:ℝ))) n)) =
        ∑ j∈range m,e (v*forwardDifferences s Real.log ((x₀+(l:ℝ))+(j:ℝ))) := by
      let F (n : ℕ) := a4ExpPhase (2*π)
        (a4PhaseDifferences lags (fun k => v*log (x₀+(k:ℝ))) n)
      change (∑ n∈Ico l (r-lags.sum),F n)=_
      have hshift : (∑ n∈Ico l (l+m),F n)=∑ j∈range m,F (l+j) := by
        simpa only [zero_add,Nat.add_comm m l,Nat.Ico_zero_eq_range] using
          (sum_Ico_add F 0 m l).symm
      rw [← hidx,hshift]
      apply sum_congr rfl
      intro j _
      change a4ExpPhase (2*π) (a4PhaseDifferences lags (fun k => v*log (x₀+(k:ℝ))) (l+j)) = _
      rw [a4_discrete_real_forward lags x₀ (fun t => v*log t),forwardDifferences_const_mul]
      unfold a4ExpPhase e s
      push_cast
      rw [add_assoc]
    rw [hin]
    have hmN : (m:ℝ)≤(N:ℝ) := by
      exact_mod_cast (show m≤N by dsimp [m]; omega)
    exact hbase'.trans (a4_normalized_second_budget hN1 (Nat.cast_nonneg _) hmN
      hlop hratio hR ha₀ hb₀ hL hU)
  · have hie : Ico l (r-lags.sum)=∅ := Ico_eq_empty_of_le (by dsimp [m] at hm; omega)
    rw [hie,sum_empty,norm_zero]
    positivity





theorem a4_high_log_from_scales {N l r j J : ℕ} {ω A B x₀ v C₀ a₀ b₀ : ℝ}
    (hN : 0<N) (hr : r≤N) (hj : j≤J)
    (hω : 0<ω) (hω1 : ω≤1) (hlarge : 4≤(N:ℝ)^(3*ω/8))
    (hA : 0<A) (hv : v≠0) (hX : A≤x₀+(l:ℝ)) (hY : x₀+(r:ℝ)≤B)
    (ha₀ : 0<a₀) (hb₀ : 0≤b₀)
    (hconst : 5*C₀*√b₀+10/√a₀≤(N:ℝ)^(ω/8))
    (hscales : ∀ lags : List ℕ, lags.length=j →
      (∀ d∈lags, (N:ℝ)^(ω/2)≤(d:ℝ) ∧ (d:ℝ)≤(N:ℝ)^ω) →
      a₀*(N:ℝ)^(-2+ω/2)≤a4LogLo v B lags ∧
      a4LogLo v B lags≤b₀*(N:ℝ)^(-ω/2) ∧
      a4LogLo v B lags≤1 ∧ a4LogHi v A lags/a4LogLo v B lags≤C₀) :
    ‖∑ n∈Ico l r,e (v*log (x₀+(n:ℝ)))‖≤8*(N:ℝ)*(N:ℝ)^(-(ω/8)/(2:ℝ)^J) := by
  obtain ⟨hb,hH,hbH,hHN,hcost,hlags⟩ := a4_floor_shift_constraints hN hω hω1 hlarge
  have hNf : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hcost' : (a4ShiftLower N ω:ℝ)/(a4ShiftH N ω:ℝ)≤(N:ℝ)^(-(ω/8)) := by
    rw [show -(ω/8) = -ω/8 by ring]
    exact hcost
  have heq : (ω/2)/4=ω/8 := by ring
  have hc : 5*C₀*√b₀+10/√a₀≤(N:ℝ)^((ω/2)/4) := by simpa only [heq] using hconst
  exact a4_log_phase_caller_bound hH hHN hbH hr hj (ω/8) (2*π) (by positivity)
    (fun k => v*log (x₀+(k:ℝ))) hcost' (fun lags hlen hg => by
      have hg' d hd := hlags d (hg d hd).1 (hg d hd).2
      have hpos d hd : 0<d := hb.trans_le ((hg d hd).1)
      obtain ⟨hL,hU,hlo1,hR⟩ := hscales lags hlen hg'
      have hU' : a4LogLo v B lags≤b₀*(N:ℝ)^(-(ω/2)) := by
        rw [show -(ω/2) = -ω/2 by ring]
        exact hU
      have hbase := a4_signed_terminal_window hN hr hA hv hX hY lags hpos ha₀ hb₀ hL hU' hlo1 hR
      exact hbase.trans ((a4_absorb_terminal_constant hNf hc).trans_eq (by rw [show -(ω/2)/4=-(ω/8) by ring])))

end SmoothPred.L5
end

end


section
namespace SmoothPred.L5
open Finset Filter Real
open scoped Topology BigOperators
open SmoothPred.D5

noncomputable section


def a4ActualOmega (J : ℕ) : ℝ := 1 / (20 * ((J:ℝ) + 1))


def a4ActualLowerConstant (C : ℝ) (J : ℕ) : ℝ := C ^ (-((J:ℝ)+2))
def a4ActualUpperConstant (J : ℕ) : ℝ := (J+1).factorial
def a4ActualRatioConstant (C : ℝ) (J : ℕ) : ℝ := (C ^ ((J:ℝ)+2)) ^ 2

theorem a4ActualOmega_bounds (J : ℕ) :
    let ω := a4ActualOmega J
    0 < ω ∧ ω ≤ 1 ∧ ω/2 ≤ 1/3 ∧ -1 + (J:ℝ)*ω ≤ -ω/2 := by
  dsimp only
  let ω := a4ActualOmega J
  have hw : 0 < ω := by dsimp [ω, a4ActualOmega]; positivity
  have hJ : 0 ≤ (J:ℝ) := by positivity
  have heq : ((J:ℝ)+1)*ω = 1/20 := by
    dsimp [ω,a4ActualOmega]
    field_simp
  have hprod := mul_nonneg hJ hw.le
  exact ⟨hw, by nlinarith only [heq,hprod], by nlinarith only [heq,hprod],
    by nlinarith only [heq,hw]⟩





theorem a4_actual_log_scales {X v C : ℝ} {J j : ℕ}
    (hX : 1≤X) (hC : 1≤C) (hj : j≤J)
    (hVlow : X^((1:ℝ)/3)≤|v|)
    (hVlo : X^j < |v|) (hVhi : |v|≤X^(j+1))
    (hfactorial : a4ActualUpperConstant J ≤ X^(a4ActualOmega J/2))
    (lags : List ℕ) (hlen : lags.length=j)
    (hs : ∀ d∈lags, X^(a4ActualOmega J/2)≤(d:ℝ) ∧ (d:ℝ)≤X^(a4ActualOmega J)) :
    let ω := a4ActualOmega J
    a4ActualLowerConstant C J * X^(-2+ω/2) ≤ a4LogLo v (C*X) lags ∧
    a4LogLo v (C*X) lags ≤ a4ActualUpperConstant J * X^(-ω/2) ∧
    a4LogLo v (C*X) lags ≤ 1 ∧
    a4LogHi v (X/C) lags / a4LogLo v (C*X) lags ≤ a4ActualRatioConstant C J := by
  let ω := a4ActualOmega J
  change a4ActualLowerConstant C J * X^(-2+ω/2) ≤ a4LogLo v (C*X) lags ∧
    a4LogLo v (C*X) lags ≤ a4ActualUpperConstant J * X^(-ω/2) ∧
    a4LogLo v (C*X) lags ≤ 1 ∧
    a4LogHi v (X/C) lags / a4LogLo v (C*X) lags ≤ a4ActualRatioConstant C J
  obtain ⟨hw, -, hwthird, hwexp⟩ := a4ActualOmega_bounds J
  have hx := zero_lt_one.trans_le hX
  have hc := zero_lt_one.trans_le hC
  let s := lags.map (fun d : ℕ => (d:ℝ))
  have hs' (d : ℝ) (hd : d∈s) : X^(ω/2)≤d ∧ d≤X^ω := by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hd
    exact hs n hn
  have hslen : s.length=j := by simpa [s] using hlen
  obtain ⟨hl, hu, hr⟩ := a4_log_box_curvature hX hC hw hwthird hVlow J j hj hVlo hVhi s hslen hs'
  have hlo : a4ActualLowerConstant C J * X^(-2+ω/2) ≤ a4LogLo v (C*X) lags := by
    simpa [a4ActualLowerConstant, a4LogLo, s, hlen, ω] using hl
  have hu' : a4LogLo v (C*X) lags ≤ a4ActualUpperConstant J * X^(-1+(J:ℝ)*ω) := by
    simpa [a4ActualUpperConstant, a4LogLo, s, hlen, ω] using hu
  have hr' : a4LogHi v X lags / a4LogLo v (C*X) lags ≤ C^((J:ℝ)+2) := by
    simpa [a4LogHi, a4LogLo, s, hlen] using hr
  have hu'' : a4LogLo v (C*X) lags ≤ a4ActualUpperConstant J * X^(-ω/2) :=
    hu'.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hX hwexp)
      (by unfold a4ActualUpperConstant; positivity))
  refine ⟨hlo, hu'', ?_, ?_⟩
  · refine hu''.trans ?_
    calc
      _ ≤ X^(ω/2)*X^(-ω/2) :=
        mul_le_mul_of_nonneg_right hfactorial (rpow_nonneg hx.le _)
      _ = 1 := by rw [← rpow_add hx, show ω/2+-ω/2 = 0 by ring, rpow_zero]
  · have hpower : (X/C)^(-((j:ℝ)+2)) = C^((j:ℝ)+2) * X^(-((j:ℝ)+2)) := by
      rw [div_rpow hx.le hc.le, rpow_neg hc.le, div_inv_eq_mul, mul_comm]
    have hinflate : a4LogHi v (X/C) lags = C^((j:ℝ)+2) * a4LogHi v X lags := by
      unfold a4LogHi
      rw [hlen,hpower]
      ring
    rw [hinflate,mul_div_assoc,a4ActualRatioConstant,pow_two]
    have hNlo : 0 < a4LogLo v (C*X) lags :=
      (mul_pos (rpow_pos_of_pos hc _) (rpow_pos_of_pos hx _)).trans_le hlo
    have hNhi : 0 ≤ a4LogHi v X lags := by
      unfold a4LogHi
      refine mul_nonneg (by positivity) (List.prod_nonneg ?_)
      intro d hd
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hd
      positivity
    exact mul_le_mul
      (rpow_le_rpow_of_exponent_le hC (add_le_add (Nat.cast_le.mpr hj) le_rfl))
      hr' (div_nonneg hNhi hNlo.le) (by positivity)



theorem a4_high_log_affine_box {N l r J : ℕ} {C θ v : ℝ}
    (hN : 1<N) (hr : r≤N) (hC : 1≤C)
    (hleft : (N:ℝ)/C≤θ+(l:ℝ)) (hright : θ+(r:ℝ)≤C*(N:ℝ))
    (hvlow : (N:ℝ)^((1:ℝ)/3)≤|v|) (hvhigh : |v|≤(N:ℝ)^(J+1))
    (hshift : 4≤(N:ℝ)^(3*a4ActualOmega J/8))
    (hfactorial : a4ActualUpperConstant J ≤ (N:ℝ)^(a4ActualOmega J/2))
    (hterminal : 5*a4ActualRatioConstant C J*√(a4ActualUpperConstant J) +
      10/√(a4ActualLowerConstant C J) ≤ (N:ℝ)^(a4ActualOmega J/8)) :
    ‖∑ n∈Ico l r, e (v*log (θ+(n:ℝ)))‖ ≤
      8*(N:ℝ)*(N:ℝ)^(-(a4ActualOmega J/8)/(2:ℝ)^J) := by
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hv1 : 1 < |v| := (Real.one_lt_rpow hn (by norm_num : 0<(1:ℝ)/3)).trans_le hvlow
  have hv : v≠0 := by rintro rfl; norm_num at hv1
  obtain ⟨j,hj,hVlo,hVhi⟩ := a4_exists_level hv1 J hvhigh
  obtain ⟨hw,hw1, -, -⟩ := a4ActualOmega_bounds J
  have hca : 0 < a4ActualLowerConstant C J := by
    unfold a4ActualLowerConstant
    exact rpow_pos_of_pos (zero_lt_one.trans_le hC) _
  have hcb : 0 ≤ a4ActualUpperConstant J := by unfold a4ActualUpperConstant; positivity
  refine a4_high_log_from_scales (by omega : 0<N) hr hj hw hw1 hshift
    (div_pos (by positivity) (zero_lt_one.trans_le hC)) hv hleft hright
    hca hcb hterminal ?_
  exact a4_actual_log_scales hn.le hC hj hvlow hVlo hVhi hfactorial



theorem eventually_a4_high_log_affine_box (J : ℕ) {C : ℝ} (hC : 1≤C) :
    ∀ᶠ N : ℕ in atTop, ∀ l r : ℕ, r≤N →
      ∀ θ v : ℝ, (N:ℝ)/C≤θ+(l:ℝ) → θ+(r:ℝ)≤C*(N:ℝ) →
      (N:ℝ)^((1:ℝ)/3)≤|v| → |v|≤(N:ℝ)^(J+1) →
      ‖∑ n∈Ico l r, e (v*log (θ+(n:ℝ)))‖ ≤
        8*(N:ℝ)*(N:ℝ)^(-(a4ActualOmega J/8)/(2:ℝ)^J) := by
  obtain ⟨hw, -, -, -⟩ := a4ActualOmega_bounds J
  have hg (a d : ℝ) (ha : 0<a) :
      ∀ᶠ N : ℕ in atTop, d≤(N:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop d
  filter_upwards [eventually_gt_atTop (1:ℕ),
    hg (3*a4ActualOmega J/8) 4 (by positivity),
    hg (a4ActualOmega J/2) (a4ActualUpperConstant J) (by positivity),
    hg (a4ActualOmega J/8)
      (5*a4ActualRatioConstant C J*√(a4ActualUpperConstant J) +
        10/√(a4ActualLowerConstant C J)) (by positivity)]
    with N hn hshift hfac hconst l r hr θ v hl hu hvlow hvhigh
  exact a4_high_log_affine_box hn hr hC hl hu hvlow hvhigh hshift hfac hconst



theorem a4_height_local_of_ambient {X N v D δ : ℝ} {J : ℕ}
    (hX : 1≤X) (hN : X^δ≤N) (hv : |v|≤X^D) (hJ : D≤δ*((J+1:ℕ):ℝ)) :
    |v|≤N^(J+1) := by
  calc
    _ ≤ X^D := hv
    _ ≤ X^(δ*((J+1:ℕ):ℝ)) := Real.rpow_le_rpow_of_exponent_le hX hJ
    _ = (X^δ)^(J+1) := by
      rw [Real.rpow_mul (zero_le_one.trans hX), Real.rpow_natCast]
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans hX) _) hN _




theorem norm_affine_log_stride (s θ v : ℝ) {l r : ℕ} (hs : 0<s)
    (hpos : ∀ n ∈ Ico l r, 0<θ+(n:ℝ)) :
    ‖∑ n∈Ico l r, e (v*log (s*(θ+(n:ℝ))))‖ =
      ‖∑ n∈Ico l r, e (v*log (θ+(n:ℝ)))‖ := by
  have hsum : (∑ n∈Ico l r, e (v*log (s*(θ+(n:ℝ))))) =
      e (v*log s) * ∑ n∈Ico l r, e (v*log (θ+(n:ℝ))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [Real.log_mul hs.ne' (hpos n hn).ne', mul_add, e_add]
  rw [hsum,norm_mul,e_norm,one_mul]

end

end SmoothPred.L5

end


section
namespace SmoothPred.CResidual
open Finset Filter Real Mellin D5 L5
open scoped Topology BigOperators Classical
noncomputable section

theorem c9kernel_shift (M : ℕ) (u : ℝ) :
    kernel (Ioc (M/2) M) u =
      ∑ j ∈ Ico (M/2) M, e ((u/(2*π))*log (1+(j:ℝ))) := by
  symm
  unfold Mellin.kernel
  refine sum_bij' (fun j _ => j+1) (fun i _ => i-1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Ico] at hj
    rw [mem_Ioc]
    omega
  · intro i hi
    rw [mem_Ioc] at hi
    rw [mem_Ico]
    omega
  · intros; omega
  · intro i hi
    rw [mem_Ioc] at hi
    omega
  · intro j _
    have he : 2*π*((u/(2*π))*log (1+(j:ℝ))) = log (1+(j:ℝ))*u := by
      field_simp [Real.pi_ne_zero]
    unfold e wave
    rw [he,Complex.ofReal_mul,Nat.cast_add,Nat.cast_one,add_comm (j:ℝ),mul_assoc]

theorem c9kernel_low {M : ℕ} {u : ℝ} (hM : 0<M) (hu : u ≠ 0)
    (hlo : 2*|u/(2*π)| ≤ (M:ℝ)/2) :
    ‖kernel (Ioc (M/2) M) u‖ ≤ (2*π*((M:ℝ)+1))/|u| := by
  let l := M / 2
  let n := M - l - 1
  have hn : M-l=n+1 := by dsimp [n,l]; omega
  have hml : (M:ℝ) ≤ 2*(l:ℝ)+1 := by
    exact_mod_cast (show M ≤ 2*l+1 by dsimp [l]; omega)
  have hmn : (M:ℝ) = (l:ℝ)+n+1 := by
    exact_mod_cast (show M = l+n+1 by dsimp [l,n]; omega)
  have hp : 0 < 2*π := by positivity
  have hpos : 0 < 1+(l:ℝ) := by positivity
  have hv : u/(2*π) ≠ 0 := div_ne_zero hu hp.ne'
  have h := small_log_progression_abs hpos hv (by linarith : 2*|u/(2*π)| ≤ 1+(l:ℝ))
    n (show 1+(l:ℝ)+n+1 ≤ (M:ℝ)+1 by linarith)
  rw [c9kernel_shift]
  change ‖∑ j ∈ Ico l M, e ((u/(2*π))*log (1+(j:ℝ)))‖ ≤ _
  rw [Finset.sum_Ico_eq_sum_range,hn]
  simp only [Nat.cast_add,← add_assoc]
  refine h.trans_eq ?_
  rw [abs_div,abs_of_pos hp]
  field_simp

def c9Exponent (J : ℕ) := (a4ActualOmega J/8)/(2:ℝ)^J

theorem c9Exponent_pos (J : ℕ) : 0 < c9Exponent J := by
  have h := (a4ActualOmega_bounds J).1
  unfold c9Exponent
  positivity

theorem eventually_c9_kernel (J : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ u : ℝ, 1 ≤ |u| → |u| ≤ (M:ℝ)^(J+1) →
      ‖kernel (Ioc (M/2) M) u‖ ≤ 2*π*((M:ℝ)+1) / |u| +
        8*(M:ℝ)*(M:ℝ)^(-c9Exponent J) := by
  have hstart : ∀ᶠ M : ℕ in atTop, 4 ≤ (M:ℝ)^((2:ℝ)/3) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℕ),hstart,
    eventually_a4_high_log_affine_box J (C:=2) (by norm_num)]
    with M hM hs hhigh u hu hv
  have hm : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hp : 0 < 2*π := by positivity
  have hml : (M:ℝ) ≤ 2*((M/2:ℕ):ℝ)+1 := by
    exact_mod_cast (show M ≤ 2*(M/2)+1 by omega)
  have hm1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM.le
  by_cases hi : (M:ℝ)^((1:ℝ)/3) ≤ |u/(2*π)|
  · have hu' : |u/(2*π)| ≤ (M:ℝ)^(J+1) := by
      rw [abs_div,abs_of_pos hp]
      exact (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans hv
    rw [c9kernel_shift]
    refine (hhigh (M/2) M le_rfl 1 (u/(2*π)) (by linarith) (by linarith) hi hu').trans ?_
    unfold c9Exponent
    rw [neg_div]
    exact le_add_of_nonneg_left (by positivity)
  · have hcut : 4 * (M:ℝ)^((1:ℝ)/3) ≤ M := calc
      _ ≤ (M:ℝ)^((2:ℝ)/3) * (M:ℝ)^((1:ℝ)/3) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by rw [← Real.rpow_add hm, show (2:ℝ)/3+1/3=1 by norm_num, Real.rpow_one]
    have huu : u ≠ 0 := by intro hh; norm_num [hh] at hu
    exact (c9kernel_low (by omega : 0<M) huu (by linarith)).trans
      (le_add_of_nonneg_right (by positivity))



end
end SmoothPred.CResidual

end


section
open Finset MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Function

noncomputable section

namespace SmoothPred.Mellin



theorem norm_sq_le_unit_window {f d : ℝ → ℂ} (hd : ∀ t, HasDerivAt f (d t) t)
    (hc : Continuous d) (x : ℝ) :
    ‖f x‖ ^ 2 ≤ ∫ t in (x - 1 / 2)..(x + 1 / 2), 2 * ‖f t‖ ^ 2 + ‖d t‖ ^ 2 := by
  let a := x - 1 / 2
  let b := x + 1 / 2
  let g (t : ℝ) := ‖f t‖ ^ 2
  let dg (t : ℝ) := 2 * inner ℝ (f t) (d t)
  let e (t : ℝ) := g t + ‖d t‖ ^ 2
  let V := ∫ t in a..b, e t
  have hf : Continuous f := Differentiable.continuous (fun t => (hd t).differentiableAt)
  have hg : Continuous g := hf.norm.pow 2
  have hgd (t : ℝ) : HasDerivAt g (dg t) t := (hd t).norm_sq
  have hgdc : Continuous dg := continuous_const.mul (hf.inner hc)
  have he : Continuous e := hg.add (hc.norm.pow 2)
  have he0 (t : ℝ) : 0 ≤ e t := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hax : a ≤ x := by dsimp [a]; linarith
  have hxb : x ≤ b := by dsimp [b]; linarith
  have hvar (u v : ℝ) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
      |g v - g u| ≤ V := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgd t)
      (hgdc.intervalIntegrable u v)]
    refine (intervalIntegral.abs_integral_le_integral_abs huv).trans ?_
    apply le_trans (intervalIntegral.integral_mono huv (hgdc.abs.intervalIntegrable u v)
      (he.intervalIntegrable u v) ?_)
      (intervalIntegral.integral_mono_interval hu huv hv
        (Filter.Eventually.of_forall he0) (he.intervalIntegrable a b))
    intro t
    change |2 * inner ℝ (f t) (d t)| ≤ ‖f t‖ ^ 2 + ‖d t‖ ^ 2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)).trans
      (by nlinarith [sq_nonneg (‖f t‖ - ‖d t‖)])
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc a b) : g x ≤ g t + V := by
    rcases le_total t x with htx | hxt
    · have h := (abs_le.mp (hvar t x ht.1 htx hxb)).2
      linarith
    · have h := (abs_le.mp (hvar x t hax hxt ht.2)).1
      linarith
  have hV : Continuous (fun t => g t + V) := hg.add continuous_const
  have h := intervalIntegral.integral_mono_on (hax.trans hxb)
    (continuous_const.intervalIntegrable a b : IntervalIntegrable (fun _ => g x) volume a b)
    (hV.intervalIntegrable a b) hpoint
  change (∫ t in a..b, g x) ≤ ∫ t in a..b, g t + V at h
  have hlen : b - a = 1 := by dsimp [a, b]; ring
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add (hg.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b : IntervalIntegrable (fun _ => V) volume a b),
    intervalIntegral.integral_const, hlen, one_smul, one_smul] at h
  change g x ≤ ∫ t in a..b, 2 * g t + ‖d t‖ ^ 2
  have heq (t : ℝ) : 2 * g t + ‖d t‖ ^ 2 = g t + e t := by dsimp [e]; ring
  simp_rw [heq]
  rwa [intervalIntegral.integral_add (hg.intervalIntegrable a b) (he.intervalIntegrable a b)]



theorem sum_unit_windows_le {ι : Type*} (S : Finset ι) (u : ι → ℝ) {w : ℝ → ℝ}
    (hw : Continuous w) (hw0 : ∀ t, 0 ≤ w t) {a b : ℝ} (hab : a ≤ b)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |u i - u j|)
    (hbound : ∀ i ∈ S, a ≤ u i - 1 / 2 ∧ u i + 1 / 2 ≤ b) :
    (∑ i ∈ S, ∫ t in (u i - 1 / 2)..(u i + 1 / 2), w t) ≤ ∫ t in a..b, w t := by
  let W (i : ι) := Set.Ioc (u i - 1 / 2) (u i + 1 / 2)
  have hpair : Set.Pairwise (↑S : Set ι) (Disjoint on W) := by
    intro i hi j hj hij
    have h := hsep i hi j hj hij
    rcases le_total (u i) (u j) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
      exact Set.Ioc_disjoint_Ioc_of_le (show u i + 1 / 2 ≤ u j - 1 / 2 by linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
      exact (Set.Ioc_disjoint_Ioc_of_le (show u j + 1 / 2 ≤ u i - 1 / 2 by linarith)).symm
  have hsubset : (⋃ i ∈ S, W i) ⊆ Set.Ioc a b := by
    refine iUnion₂_subset fun i hi => ?_
    exact Set.Ioc_subset_Ioc (hbound i hi).1 (hbound i hi).2
  have hint : ∀ i ∈ S, IntegrableOn w (W i) volume := fun i _ =>
    (hw.intervalIntegrable (u i - 1 / 2) (u i + 1 / 2)).1
  have heq : (∑ i ∈ S, ∫ t in (u i - 1 / 2)..(u i + 1 / 2), w t) =
      ∑ i ∈ S, ∫ t in W i, w t :=
    Finset.sum_congr rfl fun i _ => intervalIntegral.integral_of_le (by linarith)
  rw [intervalIntegral.integral_of_le hab, heq,
    ← integral_biUnion_finset S (fun _ _ => measurableSet_Ioc) hpair hint]
  exact setIntegral_mono_set (hw.intervalIntegrable a b).1
    (Filter.Eventually.of_forall hw0) hsubset.eventuallySubset


theorem sampled_mean_square_le {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    {f d : ℝ → ℂ} (hd : ∀ t, HasDerivAt f (d t) t) (hc : Continuous d)
    {a b : ℝ} (hab : a ≤ b)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |u i - u j|)
    (hbound : ∀ i ∈ S, a ≤ u i - 1 / 2 ∧ u i + 1 / 2 ≤ b) :
    (∑ i ∈ S, ‖f (u i)‖ ^ 2) ≤
      2 * (∫ t in a..b, ‖f t‖ ^ 2) + ∫ t in a..b, ‖d t‖ ^ 2 := by
  have hf : Continuous f := Differentiable.continuous (fun t => (hd t).differentiableAt)
  have h₂ : Continuous (fun t => 2 * ‖f t‖ ^ 2) := continuous_const.mul (hf.norm.pow 2)
  have h₁ : Continuous (fun t => ‖d t‖ ^ 2) := hc.norm.pow 2
  have hsum := (Finset.sum_le_sum (s := S) (fun i _ => norm_sq_le_unit_window hd hc (u i))).trans
    (sum_unit_windows_le S u (show Continuous (fun t => 2 * ‖f t‖ ^ 2 + ‖d t‖ ^ 2) from h₂.add h₁) (fun _ => by positivity) hab hsep hbound)
  rwa [intervalIntegral.integral_add (h₂.intervalIntegrable a b) (h₁.intervalIntegrable a b),
    intervalIntegral.integral_const_mul] at hsum



theorem sampled_card_le {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    {f d : ℝ → ℂ} (hd : ∀ t, HasDerivAt f (d t) t) (hc : Continuous d)
    {a b R A B : ℝ} (hab : a ≤ b) (hR : 0 < R)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |u i - u j|)
    (hbound : ∀ i ∈ S, a ≤ u i - 1 / 2 ∧ u i + 1 / 2 ≤ b)
    (hlarge : ∀ i ∈ S, R ≤ ‖f (u i)‖)
    (hA : (∫ t in a..b, ‖f t‖ ^ 2) ≤ A) (hB : (∫ t in a..b, ‖d t‖ ^ 2) ≤ B) :
    (S.card : ℝ) ≤ (2 * A + B) / R ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hR)).2
  calc
    (S.card : ℝ) * R ^ 2 = ∑ _i ∈ S, R ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, ‖f (u i)‖ ^ 2 := Finset.sum_le_sum fun i hi =>
      pow_le_pow_left₀ hR.le (hlarge i hi) _
    _ ≤ 2 * (∫ t in a..b, ‖f t‖ ^ 2) + ∫ t in a..b, ‖d t‖ ^ 2 :=
      sampled_mean_square_le S u hd hc hab hsep hbound
    _ ≤ 2 * A + B := add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num)) hB

end SmoothPred.Mellin
end

end


section
namespace SmoothPred.SparseEnergy

open Finset

noncomputable section


def primeTuples (s : Finset ℕ) (j : ℕ) : Finset (Fin j → ℕ) :=
  Fintype.piFinset (fun _ : Fin j => s)

def tupleProduct {j : ℕ} (a : Fin j → ℕ) : ℕ :=
  ∏ i, a i

def productFiber (s : Finset ℕ) (j k : ℕ) : Finset (Fin j → ℕ) :=
  (primeTuples s j).filter (fun a => tupleProduct a = k)



theorem productFiber_card_le (s : Finset ℕ) (hprime : ∀ p ∈ s, Nat.Prime p)
    (j k : ℕ) : (productFiber s j k).card ≤ j.factorial := by
  classical
  have hperm : ∀ a ∈ productFiber s j k, (List.ofFn a).Perm k.primeFactorsList := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    refine Nat.primeFactorsList_unique (by simpa only [List.prod_ofFn, tupleProduct] using ha'.2) ?_
    exact List.forall_mem_ofFn_iff.mpr (fun i => hprime _ (Fintype.mem_piFinset.mp ha'.1 i))
  by_cases hf : (productFiber s j k).Nonempty
  · obtain ⟨a, ha⟩ := hf
    have hlen : k.primeFactorsList.length = j := by
      simpa only [List.length_ofFn] using (hperm a ha).length_eq.symm
    calc
      (productFiber s j k).card ≤ k.primeFactorsList.permutations.toFinset.card := by
        apply Finset.card_le_card_of_injOn (fun a : Fin j → ℕ => List.ofFn a)
        · intro b hb
          exact List.mem_toFinset.mpr (List.mem_permutations.mpr (hperm b hb))
        · exact List.ofFn_injective.injOn
      _ ≤ k.primeFactorsList.permutations.length := List.toFinset_card_le _
      _ = j.factorial := by rw [List.length_permutations, hlen]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hf, Finset.card_empty]
    exact Nat.zero_le _


def productCoefficient (s : Finset ℕ) (j : ℕ) (w : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ a ∈ productFiber s j k, ∏ i, w (a i)

private theorem productCoefficient_sq_le (s : Finset ℕ) (hprime : ∀ p ∈ s, Nat.Prime p)
    (j : ℕ) (w : ℕ → ℂ) (k : ℕ) :
    ‖productCoefficient s j w k‖ ^ 2 ≤
      (j.factorial : ℝ) * ∑ a ∈ productFiber s j k, ‖∏ i, w (a i)‖ ^ 2 := by
  let F := productFiber s j k
  let f : (Fin j → ℕ) → ℂ := fun a => ∏ i, w (a i)
  have hcard : (F.card : ℝ) ≤ (j.factorial : ℝ) := by
    exact_mod_cast productFiber_card_le s hprime j k
  change ‖∑ a ∈ F, f a‖ ^ 2 ≤ (j.factorial : ℝ) * ∑ a ∈ F, ‖f a‖ ^ 2
  calc
    _ ≤ (∑ a ∈ F, ‖f a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (F.card : ℝ) * ∑ a ∈ F, ‖f a‖ ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) (fun a => ‖f a‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)


theorem productCoefficient_energy (s K : Finset ℕ) (hprime : ∀ p ∈ s, Nat.Prime p)
    (j : ℕ) (w : ℕ → ℂ) (hK : ∀ a ∈ primeTuples s j, tupleProduct a ∈ K) :
    (∑ k ∈ K, ‖productCoefficient s j w k‖ ^ 2) ≤
      (j.factorial : ℝ) * (∑ p ∈ s, ‖w p‖ ^ 2) ^ j := by
  have hweights :
      (∑ a ∈ primeTuples s j, ‖∏ i, w (a i)‖ ^ 2) = (∑ p ∈ s, ‖w p‖ ^ 2) ^ j := by
    simp only [norm_prod, ← Finset.prod_pow]
    exact (Finset.sum_pow' s (fun p => ‖w p‖ ^ 2) j).symm
  calc
    _ ≤ ∑ k ∈ K, (j.factorial : ℝ) * ∑ a ∈ productFiber s j k, ‖∏ i, w (a i)‖ ^ 2 :=
      Finset.sum_le_sum fun k _ => productCoefficient_sq_le s hprime j w k
    _ = (j.factorial : ℝ) * ∑ a ∈ primeTuples s j, ‖∏ i, w (a i)‖ ^ 2 := by
      rw [← Finset.mul_sum]
      exact congrArg ((j.factorial : ℝ) * ·)
        (Finset.sum_fiberwise_of_maps_to hK (fun a => ‖∏ i, w (a i)‖ ^ 2))
    _ = _ := by rw [hweights]


def mellinPhase (u : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((u * Real.log n : ℝ) : ℂ) * Complex.I)

theorem mellinPhase_norm (u : ℝ) (n : ℕ) : ‖mellinPhase u n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem mellinPhase_add (u v : ℝ) (n : ℕ) :
    mellinPhase (u + v) n = mellinPhase u n * mellinPhase v n := by
  unfold mellinPhase
  rw [add_mul, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem mellinPhase_tupleProduct {s : Finset ℕ} (hprime : ∀ p ∈ s, Nat.Prime p)
    {j : ℕ} {a : Fin j → ℕ} (ha : a ∈ primeTuples s j) (u : ℝ) :
    mellinPhase u (tupleProduct a) = ∏ i, mellinPhase u (a i) := by
  have hne (i : Fin j) : (a i : ℝ) ≠ 0 := by
    exact_mod_cast (hprime _ (Fintype.mem_piFinset.mp ha i)).ne_zero
  unfold mellinPhase tupleProduct
  rw [Nat.cast_prod, Real.log_prod (fun i _ => hne i), Finset.mul_sum,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]


theorem productCoefficient_expansion (s K : Finset ℕ) (hprime : ∀ p ∈ s, Nat.Prime p)
    (j : ℕ) (w : ℕ → ℂ) (hK : ∀ a ∈ primeTuples s j, tupleProduct a ∈ K) (u : ℝ) :
    (∑ p ∈ s, w p * mellinPhase u p) ^ j =
      ∑ k ∈ K, productCoefficient s j w k * mellinPhase u k := by
  rw [Finset.sum_pow']
  change (∑ a ∈ primeTuples s j, ∏ i, w (a i) * mellinPhase u (a i)) = _
  calc
    _ = ∑ a ∈ primeTuples s j, (∏ i, w (a i)) * mellinPhase u (tupleProduct a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.prod_mul_distrib, mellinPhase_tupleProduct hprime ha]
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to hK
        (fun a => (∏ i, w (a i)) * mellinPhase u (tupleProduct a))]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold productCoefficient productFiber
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]


def primePolynomial (s : Finset ℕ) (P : ℝ) (v : ℕ → ℂ) (u : ℝ) : ℂ :=
  ((P⁻¹ : ℝ) : ℂ) * ∑ p ∈ s, v p * mellinPhase u p


def shiftedPrimeWeight (P : ℝ) (v : ℕ → ℂ) (v₀ : ℝ) (p : ℕ) : ℂ :=
  ((P⁻¹ : ℝ) : ℂ) * v p * mellinPhase v₀ p

def primePowerCoeff (s : Finset ℕ) (P : ℝ) (v : ℕ → ℂ) (v₀ : ℝ) (j k : ℕ) : ℂ :=
  productCoefficient s j (shiftedPrimeWeight P v v₀) k


theorem tupleProduct_mem_Icc {s : Finset ℕ} (hprime : ∀ p ∈ s, Nat.Prime p)
    {P T : ℝ} {j : ℕ} (hupper : ∀ p ∈ s, (p : ℝ) < 2 * P) (hT : (2 * P) ^ j ≤ T)
    {a : Fin j → ℕ} (ha : a ∈ primeTuples s j) :
    tupleProduct a ∈ Finset.Icc 1 ⌊T⌋₊ := by
  have haS (i : Fin j) : a i ∈ s := Fintype.mem_piFinset.mp ha i
  refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor ?_⟩
  · exact Finset.prod_pos fun i _ => (hprime _ (haS i)).pos
  · calc
      (tupleProduct a : ℝ) = ∏ i, (a i : ℝ) := by rw [tupleProduct, Nat.cast_prod]
      _ ≤ ∏ _ : Fin j, (2 * P) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hupper _ (haS i)).le)
      _ = (2 * P) ^ j := by simp
      _ ≤ T := hT

theorem primePolynomial_pow_expansion (s : Finset ℕ) (hprime : ∀ p ∈ s, Nat.Prime p)
    {P T : ℝ} {j : ℕ} (hupper : ∀ p ∈ s, (p : ℝ) < 2 * P) (hT : (2 * P) ^ j ≤ T)
    (v : ℕ → ℂ) (v₀ u : ℝ) :
    primePolynomial s P v (u + v₀) ^ j =
      ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, primePowerCoeff s P v v₀ j k * mellinPhase u k := by
  have hshift : primePolynomial s P v (u + v₀) =
      ∑ p ∈ s, shiftedPrimeWeight P v v₀ p * mellinPhase u p := by
    unfold primePolynomial
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mellinPhase_add, shiftedPrimeWeight]
    ring
  rw [hshift]
  exact productCoefficient_expansion s _ hprime j _ (fun a ha =>
    tupleProduct_mem_Icc hprime hupper hT ha) u


theorem primePolynomial_pow_energy (s : Finset ℕ) (hprime : ∀ p ∈ s, Nat.Prime p)
    {P T : ℝ} {j : ℕ} (hP : 0 < P) (hupper : ∀ p ∈ s, (p : ℝ) < 2 * P)
    (hT : (2 * P) ^ j ≤ T) (v : ℕ → ℂ) (hv : ∀ p ∈ s, ‖v p‖ ≤ 1) (v₀ : ℝ) :
    (∑ k ∈ Finset.Icc 1 ⌊T⌋₊, ‖primePowerCoeff s P v v₀ j k‖ ^ 2) ≤
      (j.factorial : ℝ) * (2 / P) ^ j := by
  have hcardNat : s.card ≤ ⌊2 * P⌋₊ := by
    calc
      s.card ≤ (Finset.Icc 1 ⌊2 * P⌋₊).card := by
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_Icc.mpr ⟨(hprime p hp).pos, Nat.le_floor (hupper p hp).le⟩
      _ = _ := by simp [Nat.card_Icc]
  have hcard : (s.card : ℝ) ≤ 2 * P :=
    (by exact_mod_cast hcardNat : (s.card : ℝ) ≤ (⌊2 * P⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hInv : 0 ≤ P⁻¹ := inv_nonneg.mpr hP.le
  have hweight (p : ℕ) (hp : p ∈ s) : ‖shiftedPrimeWeight P v v₀ p‖ ≤ P⁻¹ := by
    rw [shiftedPrimeWeight, norm_mul, mellinPhase_norm, mul_one, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hInv]
    exact mul_le_of_le_one_right hInv (hv p hp)
  have hsquares : (∑ p ∈ s, ‖shiftedPrimeWeight P v v₀ p‖ ^ 2) ≤ 2 / P := by
    calc
      _ ≤ ∑ _p ∈ s, (P⁻¹) ^ 2 := Finset.sum_le_sum fun p hp =>
        pow_le_pow_left₀ (norm_nonneg _) (hweight p hp) 2
      _ = (s.card : ℝ) * (P⁻¹) ^ 2 := by simp
      _ ≤ (2 * P) * (P⁻¹) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = 2 / P := by field_simp [hP.ne'] <;> ring
  refine (productCoefficient_energy s _ hprime j _ (fun a ha =>
    tupleProduct_mem_Icc hprime hupper hT ha)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsquares j) (Nat.cast_nonneg _)

end
end SmoothPred.SparseEnergy

end


section
namespace SmoothPred.Mellin
open Finset Real SparseEnergy
noncomputable section

def diffCoeff (c : ℕ → ℂ) (n : ℕ) := c n * (Complex.I * log n)

theorem deriv_poly (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (poly S c) (poly S (diffCoeff c) t) t := by
  unfold poly
  apply HasDerivAt.fun_sum
  intro i _
  let z := Complex.I * (log i : ℂ)
  have hd : HasDerivAt (fun y : ℝ => z * (y : ℂ)) z t := by
    simpa only [mul_one] using! ((hasDerivAt_id (t : ℂ)).const_mul z).comp_ofReal
  have he := ((Complex.hasDerivAt_exp _).comp t hd).const_mul (c i)
  convert he using 1
  · rfl
  · dsimp [diffCoeff,wave,z]
    ring

theorem prime_large_samples {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p)
    {P T : ℝ} {j : ℕ} (hP : 0 < P) (hu : ∀ p ∈ s, (p : ℝ) < 2 * P)
    (hT : (2 * P) ^ j ≤ T) (v : ℕ → ℂ) (hv : ∀ p ∈ s, ‖v p‖ ≤ 1) (v₀ : ℝ)
    {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R)
    (hsep : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → 1 ≤ |u i - u k|)
    (hb : ∀ i ∈ S, a ≤ u i - 1 / 2 ∧ u i + 1 / 2 ≤ b)
    (hl : ∀ i ∈ S, R ≤ ‖primePolynomial s P v (u i + v₀)‖) :
    let N := ⌊T⌋₊
    (S.card : ℝ) ≤ (2 + (log N)^2) * (b-a + 4*N*(1+log N)) *
      (j.factorial * (2/P)^j) / (R^j)^2 := by
  let N := ⌊T⌋₊
  let J := Icc 1 N
  let c := primePowerCoeff s P v v₀ j
  let D := b-a + 4*N*(1+log N)
  let E : ℝ := j.factorial * (2/P)^j
  have hD : 0 ≤ D := by
    have h := Real.log_natCast_nonneg N
    exact add_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hJ : ∀ i ∈ J, i ∈ Icc 1 N := fun _ h => h
  have hc : ∑ i ∈ J, ‖c i‖^2 ≤ E := primePolynomial_pow_energy s hp hP hu hT v hv v₀
  have hd : ∑ i ∈ J, ‖diffCoeff c i‖^2 ≤ (log N)^2 * E := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hm := Real.log_le_log (by linarith : (0:ℝ) < i) (Nat.cast_le.mpr hi2)
    simp only [diffCoeff,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hi'),mul_pow]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.log_nonneg hi') hm 2) (sq_nonneg _)
  have hlarge : ∀ i ∈ S, R^j ≤ ‖poly J c (u i)‖ := by
    intro i hi
    have h := pow_le_pow_left₀ hR.le (hl i hi) j
    rw [← norm_pow, primePolynomial_pow_expansion s hp hu hT v v₀ (u i)] at h
    have he : ∀ k : ℕ, mellinPhase (u i) k = wave (log k) (u i) := by
      intro k
      unfold mellinPhase wave
      congr 1
      push_cast
      ring
    simp_rw [he] at h
    exact h
  have h := sampled_card_le S u (deriv_poly J c)
    (show Continuous (poly J (diffCoeff c)) by unfold poly wave; fun_prop)
    hab (pow_pos hR j) hsep hb hlarge
    ((mean_square hJ a b hab c).trans (mul_le_mul_of_nonneg_left hc hD))
    ((mean_square hJ a b hab (diffCoeff c)).trans (mul_le_mul_of_nonneg_left hd hD))
  refine h.trans_eq ?_
  dsimp [D,E,N]
  ring

end
end SmoothPred.Mellin

end


section
namespace SmoothPred.CResidual
open Finset Filter Real Mellin SparseEnergy
open scoped Topology BigOperators Classical
noncomputable section

def gridAt (S : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < S.card then ((S.orderIsoOfFin rfl) ⟨i,h⟩).val else 0

theorem grid_mem {S : Finset ℕ} {i : ℕ} (hi : i < S.card) : gridAt S i ∈ S := by
  rw [gridAt,dite_eq_left hi]
  exact Subtype.property _

theorem grid_mono {S : Finset ℕ} {i j : ℕ} (hi : i < j) (hj : j < S.card) :
    gridAt S i < gridAt S j := by
  rw [gridAt,gridAt,dite_eq_left (hi.trans hj),dite_eq_left hj]
  exact (S.orderIsoOfFin rfl).strictMono (show (⟨i,hi.trans hj⟩:Fin S.card) < ⟨j,hj⟩ from hi)

theorem grid_gap (S : Finset ℕ) (v : ℝ) (i j : ℕ) (hij : i < j) (hj : j < S.card) :
    (j:ℝ)-i ≤ (gridAt S j + v) - (gridAt S i + v) := by
  have h : j+gridAt S i ≤ gridAt S j+i := by
    induction j,hij using Nat.le_induction with
    | base =>
      have := grid_mono (Nat.lt_succ_self i) hj
      omega
    | succ j hji ih =>
      have hstep : gridAt S j < gridAt S (j+1) := grid_mono (Nat.lt_succ_self j) hj
      have := ih (by omega)
      omega
  have h' : (j:ℝ)+gridAt S i ≤ (gridAt S j:ℝ)+i := by exact_mod_cast h
  linarith

theorem sum_grid (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range S.card, f (gridAt S i)) = ∑ i ∈ S, f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (gridAt S i)),
      ← Finset.sum_coe_sort S f]
  refine Fintype.sum_equiv (S.orderIsoOfFin rfl).toEquiv _ _ ?_
  intro i
  simp only [gridAt,dite_eq_left i.isLt]
  rfl



theorem grid_samples {W S : Finset ℕ} {K : ℕ} (hS : S ⊆ range K)
    (v : ℝ) (c : ℕ → ℂ) {E F X J : ℝ}
    (he : 0 ≤ E) (hf : 0 ≤ F) (hK : (K:ℝ) ≤ X)
    (hc : (S.card:ℝ) ≤ J)
    (hC9 : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ X → ‖kernel W t‖ ≤ E/|t| + F) :
    (∑ i ∈ S, ‖poly W c ((i:ℝ)+v)‖^2) ≤
      (W.card + E*(2*(1+log K)) + J*F) * ∑ k ∈ W, ‖c k‖^2 := by
  let u := fun i => (gridAt S i:ℝ) + v
  have hspan : ∀ i < S.card, ∀ j < S.card, |u i-u j| ≤ X := by
    intro i hi j hj
    have hi' := (Nat.cast_le.mpr (mem_range.mp (hS (grid_mem hi))).le : (gridAt S i:ℝ) ≤ K)
    have hj' := (Nat.cast_le.mpr (mem_range.mp (hS (grid_mem hj))).le : (gridAt S j:ℝ) ≤ K)
    unfold u
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (gridAt S i),Nat.cast_nonneg (α:=ℝ) (gridAt S j)]
  have hs := sparse_sampling (m:=S.card) (u:=u) he hf hC9 (grid_gap S v) hspan c
  have hlog : log S.card ≤ log K := by
    rcases eq_zero_or_pos S.card with h|h
    · simpa [h] using Real.log_natCast_nonneg K
    · have h' := card_le_card hS
      rw [card_range] at h'
      exact Real.log_le_log (by positivity) (Nat.cast_le.mpr h')
  rw [← sum_grid S (fun i => ‖poly W c ((i:ℝ)+v)‖^2)]
  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) (by norm_num)) he))
    (mul_le_mul_of_nonneg_right hc hf)

def sampleBudget (K : ℕ) (T P δ : ℝ) (j : ℕ) : ℝ :=
  let N := ⌊T⌋₊
  (2+(log N)^2) * ((K:ℝ)+2+4*N*(1+log N)) *
      ((j.factorial:ℝ)*(2/P)^j)/(δ^j)^2

set_option maxHeartbeats 800000 in
theorem grid_large_count (K : ℕ) (t v₀ : ℝ) (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) {P T δ : ℝ} {j : ℕ} (hP : 0 < P)
    (hu : ∀ p ∈ s, (p:ℝ) < 2*P) (hT : (2*P)^j ≤ T)
    (v : ℕ → ℂ) (hv : ∀ p ∈ s, ‖v p‖ ≤ 1) (hδ : 0 < δ) :
    let S := (range K).filter fun i : ℕ => δ < ‖primePolynomial s P v (((i:ℝ)+t)+v₀)‖
    (S.card:ℝ) ≤ sampleBudget K T P δ j := by
  let S := (range K).filter fun i : ℕ => δ < ‖primePolynomial s P v (((i:ℝ)+t)+v₀)‖
  let u := fun i : ℕ => (i:ℝ)+t
  have hsep : ∀ i ∈ S, ∀ k ∈ S, i ≠ k → 1 ≤ |u i-u k| := by
    intro i _ k _ hik
    unfold u
    rcases lt_or_gt_of_ne hik with h|h
    · have h' : (i:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast h
      exact (by linarith : 1 ≤ -((i:ℝ)+t-(k+t))).trans (neg_le_abs _)
    · have h' : (k:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast h
      exact (by linarith : 1 ≤ (i:ℝ)+t-(k+t)).trans (le_abs_self _)
  have hb : ∀ i ∈ S, t-1 ≤ u i-1/2 ∧ u i+1/2 ≤ t+K+1 := by
    intro i hi
    have h : (i:ℝ) ≤ K := Nat.cast_le.mpr (mem_range.mp (mem_filter.mp hi).1).le
    unfold u
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
  have ha : t-1 ≤ t+K+1 := by linarith [Nat.cast_nonneg (α:=ℝ) K]
  have h := prime_large_samples S u s hp hP hu hT v hv v₀ ha hδ hsep hb
     (fun _ hi => (mem_filter.mp hi).2.le)
  change (S.card:ℝ) ≤ _
  simpa only [sampleBudget,show t+(K:ℝ)+1-(t-1)=(K:ℝ)+2 by ring] using h



end
end SmoothPred.CResidual

end


section
namespace SmoothPred.CResidual
open Finset Filter Real Mellin SparseEnergy MeasureTheory
open scoped Topology BigOperators Classical
noncomputable section

theorem prime_norm_le {s : Finset ℕ} {P : ℝ} (hP : 0 < P) (v : ℕ → ℂ)
    (hv : ∀ p ∈ s, ‖v p‖ ≤ 1) (u : ℝ) :
    ‖primePolynomial s P v u‖ ≤ (s.card:ℝ)/P := by
  unfold primePolynomial
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ P⁻¹),
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p ∈ s, (1:ℝ) := by
        apply sum_le_sum
        intro p hp
        rw [norm_mul,mellinPhase_norm,mul_one]
        exact hv p hp
    _ = _ := by simp

def sparseRate (W : Finset ℕ) (K : ℕ) (E F J : ℝ) : ℝ :=
  W.card + E*(2*(1+log K)) + J*F



theorem grid_split (K : ℕ) (p m n : ℕ → ℂ) {D ε δ Z : ℝ}
    (hp : ∀ i ∈ range K, ‖p i‖ ≤ D)
    (hn : ∀ i ∈ range K, ‖n i‖ ≤ ε)
    (he : (∑ i ∈ (range K).filter (fun i => δ < ‖p i‖), ‖m i‖^2) ≤ Z) :
    (∑ i ∈ range K, ‖p i * m i * n i‖^2) ≤
      δ^2 * (∑ i ∈ range K, ‖m i*n i‖^2) + D^2*ε^2*Z := by
  let pred := fun i => δ < ‖p i‖
  have hl : (∑ i ∈ (range K).filter pred, ‖p i*m i*n i‖^2) ≤ D^2*ε^2*Z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have hr := (mem_filter.mp hi).1
    rw [norm_mul,norm_mul,mul_pow,mul_pow,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) (hp i hr) _)
      (pow_le_pow_left₀ (norm_nonneg _) (hn i hr) _)
      (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hs : (∑ i ∈ (range K).filter (fun i => ¬pred i), ‖p i*m i*n i‖^2) ≤
      δ^2 * (∑ i ∈ range K, ‖m i*n i‖^2) := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun i => ¬pred i) (range K)) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro i hi
    have hi' : ‖p i‖ ≤ δ := le_of_not_gt (mem_filter.mp hi).2
    rw [mul_assoc,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi' _) (sq_nonneg _)
  rw [← sum_filter_add_sum_filter_not (range K) pred,add_comm]
  exact add_le_add hs hl

theorem translate_integral {f : ℝ → ℝ} (hf : Continuous f) (K : ℕ) (a : ℝ) :
    (∫ u in a..(a+K), f u) =
      ∫ t in (0:ℝ)..1, ∑ i ∈ range K, f ((i:ℝ)+(a+t)) := by
  let g := fun i : ℕ => fun t : ℝ => f ((i:ℝ)+(a+t))
  have hg : ∀ i ∈ range K, IntervalIntegrable (g i) volume 0 1 := by
    intro i _
    exact (hf.comp (show Continuous (fun t : ℝ => (i:ℝ)+(a+t)) by fun_prop)).intervalIntegrable _ _
  have ha : ∀ i < K, IntervalIntegrable f volume (a+(i:ℝ)) (a+((i+1:ℕ):ℝ)) :=
    fun _ _ => hf.intervalIntegrable _ _
  have h := intervalIntegral.sum_integral_adjacent_intervals (a:=fun i : ℕ => a+(i:ℝ)) ha
  simp only [Nat.cast_zero,add_zero] at h
  rw [← h,intervalIntegral.integral_finsetSum (f:=g) hg]
  apply sum_congr rfl
  intro i _
  have he : g i = fun t => f ((a+(i:ℝ))+t) := by
    ext t
    dsimp only [g]
    congr 1
    ring
  rw [he,intervalIntegral.integral_comp_add_left,add_zero,Nat.cast_add,Nat.cast_one,add_assoc]

theorem grid_to_integral {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (K : ℕ) (a c z : ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i ∈ range K, f ((i:ℝ)+(a+t))) ≤
      c * (∑ i ∈ range K, g ((i:ℝ)+(a+t))) + z) :
    (∫ u in a..(a+K), f u) ≤ c * (∫ u in a..(a+K), g u) + z := by
  rw [translate_integral hf,translate_integral hg]
  have hfa : Continuous (fun t : ℝ => ∑ i ∈ range K, f ((i:ℝ)+(a+t))) := by fun_prop
  have hga : Continuous (fun t : ℝ => ∑ i ∈ range K, g ((i:ℝ)+(a+t))) := by fun_prop
  have hc : Continuous (fun t : ℝ => c * ∑ i ∈ range K, g ((i:ℝ)+(a+t))) := continuous_const.mul hga
  have hz : Continuous (fun _ : ℝ => z) := continuous_const
  have hb := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    (hfa.intervalIntegrable 0 1) ((hc.add hz).intervalIntegrable 0 1) h
  simp only [Pi.add_apply] at hb
  rw [intervalIntegral.integral_add (hc.intervalIntegrable 0 1) (hz.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,one_smul] at hb
  exact hb

set_option maxHeartbeats 1200000 in


theorem c8_grid (K : ℕ) (a v₀ : ℝ) (s W : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) {P T δ ε : ℝ} {j : ℕ} (hP : 0 < P)
    (hu : ∀ p ∈ s, (p:ℝ)<2*P) (hT : (2*P)^j ≤ T)
    (v : ℕ → ℂ) (hv : ∀ p ∈ s, ‖v p‖ ≤ 1) (hδ : 0 < δ)
    (c : ℕ → ℂ) (n : ℝ → ℂ) (hn : Continuous n)
    (hl : ∀ t ∈ Set.Icc a (a+K), ‖n t‖ ≤ ε)
    {E F X : ℝ} (he : 0 ≤ E) (hf : 0 ≤ F) (hK : (K:ℝ) ≤ X)
    (hC9 : ∀ t : ℝ, 1 ≤ |t| → |t| ≤ X → ‖kernel W t‖ ≤ E/|t| + F) :
    (∫ u in a..(a+K), ‖primePolynomial s P v (u+v₀)*poly W c u*n u‖^2) ≤
      δ^2 * (∫ u in a..(a+K), ‖poly W c u*n u‖^2) +
      ((s.card:ℝ)/P)^2*ε^2*(sparseRate W K E F (sampleBudget K T P δ j) *
        ∑ k ∈ W, ‖c k‖^2) := by
  have hc : Continuous (poly W c) := by unfold poly wave; fun_prop
  have hprime : Continuous (fun u : ℝ => primePolynomial s P v (u+v₀)) := by
    unfold primePolynomial mellinPhase
    fun_prop
  apply grid_to_integral (((hprime.mul hc).mul hn).norm.pow 2) ((hc.mul hn).norm.pow 2)
  intro t ht
  let u := fun i : ℕ => (i:ℝ)+(a+t)
  let S := (range K).filter fun i => δ < ‖primePolynomial s P v (u i+v₀)‖
  have hcount : (S.card:ℝ) ≤ sampleBudget K T P δ j :=
    grid_large_count K (a+t) v₀ s hp hP hu hT v hv hδ
  have hsample := grid_samples (S:=S) (K:=K) (filter_subset _ _) (a+t) c he hf hK hcount hC9
  apply grid_split K (fun i => primePolynomial s P v (u i+v₀))
    (fun i => poly W c (u i)) (fun i => n (u i))
    (fun i _ => prime_norm_le hP v hv _) _ hsample
  intro i hi
  apply hl
  have hi' : (i:ℝ)+1 ≤ K := by exact_mod_cast mem_range.mp hi
  unfold u
  constructor <;> linarith [ht.1,ht.2,Nat.cast_nonneg (α:=ℝ) i]



end
end SmoothPred.CResidual

end


section
namespace SmoothPred.CResidual
open Finset Mellin MeasureTheory
open scoped BigOperators Classical

private theorem prod_wave (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    wave (Real.log (m*n : ℕ)) t = wave (Real.log m) t * wave (Real.log n) t := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Real.log_mul hm' hn', wave, wave, wave, ← Complex.exp_add]
  push_cast
  congr 1
  ring



theorem product_mean_square {S T : Finset ℕ} {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hs : ∀ m ∈ S, m ∈ Icc 1 M) (ht : ∀ n ∈ T, n ∈ Icc 1 N)
    (c d : ℕ → ℂ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : ∀ m ∈ S, ‖c m‖ ≤ C) (hd : ∀ n ∈ T, ‖d n‖ ≤ D)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, ‖poly S c t * poly T d t‖^2) ≤
      (b-a+4*((M*N:ℕ):ℝ)*(1+Real.log (M*N:ℕ))) *
        (((M*N:ℕ):ℝ) * (1+Real.log (M*N:ℕ))^4 * (C*D)^2) := by
  let U := Icc 1 (M*N)
  let V := S ×ˢ T
  let g (p : ℕ × ℕ) := p.1 * p.2
  let fib (k : ℕ) := V.filter fun p => g p = k
  let e (k : ℕ) : ℂ := ∑ p ∈ fib k, c p.1 * d p.2
  have hg (p : ℕ × ℕ) (hp : p ∈ V) : g p ∈ U := by
    obtain ⟨hpS,hpT⟩ := mem_product.mp hp
    obtain ⟨hp1,hpM⟩ := mem_Icc.mp (hs _ hpS)
    obtain ⟨hp2,hpN⟩ := mem_Icc.mp (ht _ hpT)
    exact mem_Icc.mpr ⟨Nat.mul_pos hp1 hp2, Nat.mul_le_mul hpM hpN⟩
  have hpoly (t : ℝ) : poly S c t * poly T d t = poly U e t := by
    symm
    unfold poly e
    simp_rw [sum_mul]
    have hrewrite : (∑ x ∈ U, ∑ i ∈ fib x, c i.1 * d i.2 * wave (Real.log x) t) =
        ∑ i ∈ V, c i.1 * d i.2 * wave (Real.log (g i)) t := by
      calc
        _ = ∑ x ∈ U, ∑ i ∈ fib x, c i.1 * d i.2 * wave (Real.log (g i)) t := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun i hi => ?_
          rw [(mem_filter.mp hi).2]
        _ = _ := sum_fiberwise_of_maps_to hg _
    rw [hrewrite]
    rw [sum_product]
    apply sum_congr rfl
    intro m hm
    simp only [mul_sum]
    apply sum_congr rfl
    intro n hn
    dsimp [g]
    rw [prod_wave _ _ (mem_Icc.mp (hs m hm)).1 (mem_Icc.mp (ht n hn)).1]
    ring
  have hfib (k : ℕ) (hk : k ∈ U) : (fib k).card ≤ k.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      have he := (mem_filter.mp hp).2
      exact Nat.mem_divisors.mpr ⟨⟨p.2, he.symm⟩, Nat.ne_of_gt (mem_Icc.mp hk).1⟩
    · intro p hp q hq he
      have hpg := (mem_filter.mp hp).2
      have hqg := (mem_filter.mp hq).2
      have hS := (mem_product.mp (mem_filter.mp hp).1).1
      have hp0 : 0 < p.1 := (mem_Icc.mp (hs _ hS)).1
      have hpq : p.1 * p.2 = p.1 * q.2 := by
        change p.1 * p.2 = k at hpg
        change q.1 * q.2 = k at hqg
        exact hpg.trans (he ▸ hqg.symm)
      exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hp0 hpq)
  have hpoint (k : ℕ) (hk : k ∈ U) : ‖e k‖ ≤ (k.divisors.card : ℝ) * (C*D) := by
    unfold e
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ fib k, C*D := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpS,hpT⟩ := mem_product.mp (mem_filter.mp hp).1
        rw [norm_mul]
        exact mul_le_mul (hc _ hpS) (hd _ hpT) (norm_nonneg _) hC
      _ = ((fib k).card : ℝ) * (C*D) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hfib k hk) (mul_nonneg hC hD)
  simp_rw [hpoly]
  refine (mean_square (S := U) (N := M*N) (fun _ h => h) a b hab e).trans ?_
  have hlog : 0 ≤ Real.log (M*N : ℕ) := Real.log_nonneg (by exact_mod_cast Nat.mul_pos hM hN)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ k ∈ U, ((k.divisors.card : ℝ) * (C*D))^2 :=
      sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hpoint k hk) 2
    _ = (∑ k ∈ U, (k.divisors.card : ℝ)^2) * (C*D)^2 := by simp_rw [mul_pow, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa using sum_divisors_pow_le 2 (N := M*N) (Nat.mul_pos hM hN))
      (sq_nonneg _)


end SmoothPred.CResidual

end


section
namespace SmoothPred.CResidual
open Finset Filter Real Mellin SparseEnergy MeasureTheory
open scoped Topology BigOperators Classical
noncomputable section

def longClass (N Z d b : ℕ) := (longSet N Z).filter fun n => n % d = b

theorem longClass_bounds {N Z d b n : ℕ} (hn : n ∈ longClass N Z d b) :
    n ∈ Icc 1 N := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1
  exact mem_Icc.mpr ⟨by omega,h₂⟩

theorem dyadic_bounds {M m : ℕ} (hm : m ∈ Ioc (M/2) M) : m ∈ Icc 1 M := by
  rw [mem_Ioc] at hm
  rw [mem_Icc]
  omega

theorem prime_card {s : Finset ℕ} {P : ℝ} (hP : 0<P)
    (hp : ∀ p ∈ s, Nat.Prime p) (hu : ∀ p ∈ s, (p:ℝ)<2*P) :
    (s.card:ℝ)/P ≤ 2 := by
  apply (div_le_iff₀ hP).mpr
  have hs : s ⊆ Icc 1 ⌊2*P⌋₊ := fun p h => mem_Icc.mpr
    ⟨(hp p h).pos,Nat.le_floor (hu p h).le⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

theorem rate_bound {M K : ℕ} {J ξ : ℝ} (hM : 0<M)
    (hJ : J ≤ (M:ℝ)^ξ) :
    sparseRate (Ioc (M/2) M) K (2*π*((M:ℝ)+1)) (8*(M:ℝ)*(M:ℝ)^(-ξ)) J ≤
      64*(M:ℝ)*(1+log K) := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm' : (0:ℝ) < M := by exact_mod_cast hM
  have hc : ((Ioc (M/2) M).card:ℝ) ≤ M := by
    rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le M (M/2)
  have hF : J*(8*(M:ℝ)*(M:ℝ)^(-ξ)) ≤ 8*M := by
    calc
      _ ≤ (M:ℝ)^ξ * (8*(M:ℝ)*(M:ℝ)^(-ξ)) :=
        mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = 8*(M:ℝ) := by
        rw [← mul_assoc,mul_comm ((M:ℝ)^ξ),mul_assoc,← Real.rpow_add hm',add_neg_cancel,
          Real.rpow_zero,mul_one]
  have hE : 2*π*((M:ℝ)+1) ≤ 16*M := by
    have hπ : π ≤ 4 := Real.pi_lt_four.le
    nlinarith only [hm,hπ,mul_le_mul_of_nonneg_right hπ hm'.le]
  have hK := Real.log_natCast_nonneg K
  have hE' := mul_le_mul_of_nonneg_right hE (by positivity : 0 ≤ 2*(1+log K))
  unfold sparseRate
  nlinarith only [hc,hF,hE',hm',mul_nonneg hm'.le hK]

theorem dyadic_energy {M : ℕ} {C : ℝ} {c : ℕ → ℂ}
    (hc : ∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ C) :
    ∑ m ∈ Ioc (M/2) M, ‖c m‖^2 ≤ (M:ℝ)*C^2 := by
  calc
    _ ≤ ∑ _m ∈ Ioc (M/2) M, C^2 :=
      sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) (hc m hm) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le M (M/2))) (sq_nonneg _)

def c8Bound (M N K : ℕ) (δ C D B : ℝ) : ℝ :=
  let X : ℝ := (M*N:ℕ)
  X^2 * (δ^2 * (K/X + 4*(1+log X)) * (1+log X)^4 * (C*D)^2 +
    256*C^2*(1+log K)/B^2)

set_option maxHeartbeats 1500000 in



theorem eventually_c8_physical (J : ℕ) :
    ∀ᶠ M : ℕ in atTop,
    ∀ {N Z R d b K : ℕ} {L P T δ C D B : ℝ} {j : ℕ} (a v₀ : ℝ)
      (s : Finset ℕ) (v c r : ℕ → ℂ),
      0<N → 0<B → 0≤C → 0≤D →
      0<d → d≤R → b<d →
      (∀ p ∈ s, Nat.Prime p) → 0<P → (∀ p ∈ s, (p:ℝ)<2*P) →
      (2*P)^j ≤ T → (∀ p ∈ s, ‖v p‖ ≤ 1) → 0<δ →
      (K:ℝ) ≤ (M:ℝ)^(J+1) →
      (∀ t ∈ Set.Icc a (a+K), |t| ≤ L) →
      (∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ C) →
      (∀ n ∈ longSet N Z, ‖r n‖ ≤ D) →
      CZero (longSet N Z) R L (N/B) r →
      sampleBudget K T P δ j ≤ (M:ℝ)^(c9Exponent J) →
      (∫ u in a..(a+K), ‖primePolynomial s P v (u+v₀) *
        poly (Ioc (M/2) M) c u * poly (longClass N Z d b) r u‖^2) ≤
        c8Bound M N K δ C D B := by
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_c9_kernel J]
    with M hM hC9 N Z R d b K L P T δ C D B j a v₀ s v c r
      hN hB hC hD hd hdR hb hp hP hu hT hv hδ hK hL hc hr hzero hsample
  let W := Ioc (M/2) M
  let A := longClass N Z d b
  let E := 2*π*((M:ℝ)+1)
  let F := 8*(M:ℝ)*(M:ℝ)^(-c9Exponent J)
  let X : ℝ := (M*N:ℕ)
  have hx : 0 < X := by unfold X; positivity
  have hK0 := Real.log_natCast_nonneg K
  have hcont : Continuous (poly A r) := by unfold poly wave; fun_prop
  have hl : ∀ t ∈ Set.Icc a (a+K), ‖poly A r t‖ ≤ (N:ℝ)/B :=
    fun t ht => hzero d hd hdR b hb t (hL t ht)
  have he : 0 ≤ E := by unfold E; positivity
  have hf : 0 ≤ F := by unfold F; positivity
  have h := c8_grid K a v₀ s W hp hP hu hT v hv hδ c (poly A r) hcont hl he hf hK hC9
  have hprod := product_mean_square (S:=W) (T:=A) hM hN
    (fun _ hm => dyadic_bounds hm) (fun _ hn => longClass_bounds hn)
    c r hC hD hc (fun _ hn => hr _ (mem_filter.mp hn).1) a (a+K)
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hs := dyadic_energy hc
  have hbudget := rate_bound (M:=M) (K:=K) hM hsample
  have hse : sparseRate W K E F (sampleBudget K T P δ j) * (∑ k ∈ W, ‖c k‖^2) ≤
      (64*(M:ℝ)*(1+log K)) * (M*C^2) :=
    mul_le_mul hbudget hs (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hconst : ((s.card:ℝ)/P)^2*((N:ℝ)/B)^2 ≤ 2^2*((N:ℝ)/B)^2 :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (prime_card hP hp hu) 2) (sq_nonneg _)
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hprod (sq_nonneg _))
    ((mul_le_mul_of_nonneg_left hse (by positivity)).trans
      (mul_le_mul_of_nonneg_right hconst (by positivity)))).trans_eq ?_)
  unfold c8Bound
  dsimp only
  rw [Nat.cast_mul]
  field_simp
  ring


end
end SmoothPred.CResidual

end


section
namespace SmoothPred.CResidual
open Finset Filter Real
open scoped Topology BigOperators Classical
noncomputable section



theorem exists_moment {Y P : ℝ} (hy : 1 ≤ Y) (hp : 0 < P)
    (hL : 1 ≤ log Y)
    (hb : (log Y)^((1:ℝ)/10)/2 ≤ log P) :
    ∃ j : ℕ, (2*P)^j ≤ Y^2 ∧ Y^2 ≤ (2*P)^(j+1) ∧
      (j:ℝ) ≤ 4*(log Y)^((9:ℝ)/10) := by
  let L := log Y
  have hl : 0<L := zero_lt_one.trans_le hL
  have hp2 : 0 < 2*P := by positivity
  have hy' := zero_lt_one.trans_le hy
  have hlp : L^((1:ℝ)/10)/2 ≤ log (2*P) := by
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hp.ne']
    exact hb.trans (le_add_of_nonneg_left (Real.log_nonneg (by norm_num)))
  have hpos := (by positivity : 0<L^((1:ℝ)/10)/2).trans_le hlp
  let j := ⌊2*L/log (2*P)⌋₊
  have hlo : (j:ℝ)*log (2*P) ≤ 2*L :=
    (le_div_iff₀ hpos).mp (Nat.floor_le (by positivity))
  have hhi := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one (2*L/log (2*P)))
  refine ⟨j,?_,?_,?_⟩
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    norm_num
    exact hlo
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    push_cast
    exact hhi.le
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < L^((1:ℝ)/10)/2)
    refine ((mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg j)).trans hlo).trans_eq ?_
    change 2*L = 4*L^((9:ℝ)/10) * (L^((1:ℝ)/10)/2)
    rw [← mul_div_assoc, mul_assoc, ← Real.rpow_add hl,
      show (9:ℝ)/10+1/10=1 by norm_num,Real.rpow_one]
    ring

theorem sample_prefactor {Y K : ℕ} (hy : 1 ≤ Y) (hK : (K:ℝ) ≤ (Y:ℝ)^2)
    {L : ℝ} (hl : 1 ≤ L) (hlog : log Y = L) :
    (2+(log (⌊(Y:ℝ)^2⌋₊:ℝ))^2) *
      ((K:ℝ)+2+4*(⌊(Y:ℝ)^2⌋₊:ℝ)*(1+log (⌊(Y:ℝ)^2⌋₊:ℝ))) ≤
      90*L^3*(Y:ℝ)^2 := by
  have hy' : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  have hn : (⌊(Y:ℝ)^2⌋₊:ℝ) = (Y:ℝ)^2 := by
    rw [← Nat.cast_pow, Nat.floor_natCast]
  rw [hn,Real.log_pow,hlog]
  push_cast
  have h1 : 2+(2*L)^2 ≤ 6*L^2 := by nlinarith
  have h2 : (K:ℝ)+2+4*(Y:ℝ)^2*(1+2*L) ≤ 15*L*(Y:ℝ)^2 := by
    have hy2 : 1 ≤ (Y:ℝ)^2 := by nlinarith
    nlinarith only [hK,hy2,mul_le_mul_of_nonneg_right hl (sq_nonneg (Y:ℝ))]
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
theorem sample_power_bound {Y K j : ℕ} {L P A : ℝ} (hy : 1 ≤ Y)
    (hK : (K:ℝ) ≤ (Y:ℝ)^2) (hL : 200 ≤ L) (hlog : log Y = L)
    (hp : 0<P) (hj : (j:ℝ) ≤ 4*L^((9:ℝ)/10))
    (hhi : (Y:ℝ)^2 ≤ (2*P)^(j+1)) :
    sampleBudget K ((Y:ℝ)^2) P (L^(-A)) j ≤
      L^4 * P * (L^(2+2*A))^j := by
  have hl : 1 ≤ L := by linarith
  have hl' := zero_lt_one.trans_le hl
  have hfac : (j.factorial:ℝ) ≤ (j:ℝ)^j := by exact_mod_cast Nat.factorial_le_pow j
  have hpre := sample_prefactor hy hK hl hlog
  have hj' : (j:ℝ) ≤ 4*L := by
    refine hj.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    simpa using Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (9:ℝ)/10≤1)
  have hbase : 4*(j:ℝ)*(L^A)^2 ≤ L^(2+2*A) := by
    rw [Real.rpow_add hl',Real.rpow_two, mul_comm (2:ℝ) A, Real.rpow_mul hl'.le,
      Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hj',hL]) (sq_nonneg _)
  unfold sampleBudget
  dsimp only
  calc
    _ ≤ (90*L^3*(2*P)^(j+1)) * ((j:ℝ)^j*(2/P)^j) / ((L^(-A))^j)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul (hpre.trans (mul_le_mul_of_nonneg_left hhi (by positivity)))
        (mul_le_mul_of_nonneg_right hfac (by positivity)) (by positivity) (by positivity)
    _ = 180 * L^3 * P * (4*(j:ℝ)*(L^A)^2)^j := by
      rw [Real.rpow_neg hl'.le,inv_pow,inv_pow,div_inv_eq_mul,pow_succ (2*P) j,
        mul_pow (4*(j:ℝ)) ((L^A)^2),← pow_mul (L^A) 2 j, Nat.mul_comm 2 j,pow_mul]
      have he : (2*P)^j * ((j:ℝ)^j*(2/P)^j) = (4*(j:ℝ))^j := by
        rw [← mul_pow,← mul_pow]
        congr 1
        field_simp; ring
      rw [show 90*L^3*((2*P)^j*(2*P))*((j:ℝ)^j*(2/P)^j) =
        180*L^3*P*((2*P)^j*((j:ℝ)^j*(2/P)^j)) by ring,he]
      ring
    _ ≤ _ := by
      have h90 : 180*L^3 ≤ L^4 := by
        rw [show L^4 = L*L^3 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right h90 hp.le)
        (pow_le_pow_left₀ (by positivity) hbase j) (by positivity) (by positivity)


set_option maxHeartbeats 1500000 in
theorem sample_log_bound {M Y L P ν A δ : ℝ} {j : ℕ}
    (_hδ : 0 < δ) (hν : 0 < ν) (ha : 0 < A)
    (hy : 0 < Y) (hm : Y^δ ≤ M) (hL : 1 ≤ L) (hlog : log Y = L)
    (hl : 1 ≤ log L) (hp : 0 < P) (hpu : log P ≤ L^((1:ℝ)/5))
    (hj : (j:ℝ) ≤ 4*L^((9:ℝ)/10))
    (hsmall : log L ≤ (δ*ν/(5+4*(2+2*A))) * L^((1:ℝ)/10)) :
    L^4 * P * (L^(2+2*A))^j ≤ M^ν := by
  have hL' := zero_lt_one.trans_le hL
  have hm' := (Real.rpow_pos_of_pos hy δ).trans_le hm
  have hl' := zero_lt_one.trans_le hl
  have hx : 1 ≤ L^((9:ℝ)/10) := Real.one_le_rpow hL (by norm_num)
  have hu : log P ≤ L^((9:ℝ)/10)*log L := by
    exact (hpu.trans (Real.rpow_le_rpow_of_exponent_le hL
      (by norm_num : (1:ℝ)/5 ≤ 9/10))).trans
      (le_mul_of_one_le_right (by positivity) hl)
  have hc : 0 < 5+4*(2+2*A) := by positivity
  have hterm : (5+4*(2+2*A))*L^((9:ℝ)/10)*log L ≤ δ*ν*L := by
    refine (mul_le_mul_of_nonneg_left hsmall (by positivity :
      0 ≤ (5+4*(2+2*A))*L^((9:ℝ)/10))).trans_eq ?_
    rw [show (5+4*(2+2*A))*L^((9:ℝ)/10) *
      (δ*ν/(5+4*(2+2*A))*L^((1:ℝ)/10)) =
       (5+4*(2+2*A))*(δ*ν/(5+4*(2+2*A)))*
         (L^((9:ℝ)/10)*L^((1:ℝ)/10)) by ring,
      mul_div_cancel₀ _ hc.ne',← Real.rpow_add hL',show (9:ℝ)/10+1/10=1 by norm_num,
      Real.rpow_one]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hp.ne',
    Real.log_pow,Real.log_pow,Real.log_rpow hL',Real.log_rpow hm']
  push_cast
  have hfinal := Real.log_le_log (Real.rpow_pos_of_pos hy _) hm
  rw [Real.log_rpow hy,hlog] at hfinal
  have h1 := mul_le_mul_of_nonneg_right hx hl'.le
  have h2 := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ (2+2*A)*log L)
  have h3 := mul_le_mul_of_nonneg_left hfinal hν.le
  linarith only [h1,h2,h3,hu,hterm]



theorem eventually_sample_budget {δ ν A : ℝ} (hδ : 0<δ) (hν : 0<ν) (ha : 0<A) :
    ∀ᶠ Y : ℕ in atTop, ∀ (M K : ℕ) (P : ℝ), (Y:ℝ)^δ ≤ M →
      (K:ℝ) ≤ (Y:ℝ)^2 → 0<P →
      (Real.log Y)^((1:ℝ)/10)/2 ≤ Real.log P →
      Real.log P ≤ (Real.log Y)^((1:ℝ)/5) →
      ∃ j : ℕ, (2*P)^j ≤ (Y:ℝ)^2 ∧
        sampleBudget K ((Y:ℝ)^2) P ((Real.log Y)^(-A)) j ≤ (M:ℝ)^ν := by
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/10)).bound
    (by positivity : 0 < δ*ν/(5+4*(2+2*A)))
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htt := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually_ge_atTop 200,
    htt.eventually_ge_atTop 1,ht.eventually hsmall] with Y hy hl hll hs M K P hm hk hp hpb hpu
  have hy' : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  change 200 ≤ log Y at hl
  change 1 ≤ log (log Y) at hll
  change ‖log (log Y)‖ ≤ _ * ‖(log Y)^((1:ℝ)/10)‖ at hs
  have h1 : 1 ≤ log Y := by linarith
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ log (log Y)),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ log Y) _)] at hs
  obtain ⟨j,hlow,hhigh,hj⟩ := exists_moment hy' hp h1 hpb
  refine ⟨j,hlow,(sample_power_bound hy hk hl rfl hp hj hhigh).trans ?_⟩
  exact sample_log_bound hδ hν ha (zero_lt_one.trans_le hy') hm h1 rfl hll hp hpu hj hs




end
end SmoothPred.CResidual

end


section
namespace SmoothPred.CResidual
open Finset Filter Real Mellin SparseEnergy MeasureTheory
open scoped Topology BigOperators Classical
noncomputable section


def corrCost (C P : ℝ) := 2*C+P+5

def cutoffCost (C D G P : ℝ) := 2*C+2*D+G+P+10

theorem log_height {Y : ℝ} {n : ℕ} (hy : 1≤Y) (hn : (n:ℝ) ≤ Y^2) :
    log n ≤ 2*log Y := by
  rcases eq_zero_or_pos n with h|h
  · rw [h,Nat.cast_zero,Real.log_zero]
    exact mul_nonneg (by norm_num) (Real.log_nonneg hy)
  · have hh := Real.log_le_log (by positivity : (0:ℝ)<n) hn
    rw [Real.log_pow] at hh
    push_cast at hh
    exact hh

theorem pow_sq_real {L : ℝ} (hl : 0 < L) (s : ℝ) :
    (L^s)^2 = L^(s+s) := by rw [sq,Real.rpow_add hl]

set_option maxHeartbeats 1800000 in
theorem c8_log_bound {L G C D B A P X Y Z : ℝ}
    (hl : 2048 ≤ L) (hg : 1 ≤ G) (hc : 0 ≤ C) (hd : 0 ≤ D) (hp : 0 ≤ P)
    (hb : corrCost C P ≤ B) (ha : cutoffCost C D G P ≤ A)
    (_hx : 0 ≤ X) (hx' : X ≤ L^G)
    (hy : 0 ≤ Y) (hy' : Y ≤ 3*L) (hz : Z ≤ 3*L) :
    (L^(-A))^2 * (X + 4*Y) * Y^4 * (L^C * L^D)^2 +
        256*(L^C)^2*Z/(L^B)^2 ≤ L^(-P) := by
  have hL : 1 ≤ L := by linarith
  have hL' := zero_lt_one.trans_le hL
  have hLG : L ≤ L^G := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL hg
  have hsum : X+4*Y ≤ 13*L^G := by linarith only [hx',hy',hLG]
  have hreg : (L^(-A))^2 * (X + 4*Y) * Y^4 * (L^C * L^D)^2 ≤
      1053 * L^((-P-1):ℝ) := by
    calc
      _ ≤ (L^(-A))^2 * (13*L^G) * (3*L)^4 * (L^C * L^D)^2 := by
        gcongr
      _ = 1053 * L^((-A+-A)+G+4+((C+D)+(C+D))) := by
        rw [pow_sq_real hL',← Real.rpow_add hL' C D,pow_sq_real hL',
          Real.rpow_add hL' ((-A+-A)+G+4),Real.rpow_add hL' ((-A+-A)+G) 4,
          Real.rpow_add hL' (-A+-A) G,
          show L^((4:ℝ)) = L^4 by norm_cast]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le hL
        unfold cutoffCost at ha
        linarith
  have hexc : 256*(L^C)^2*Z/(L^B)^2 ≤ 768 * L^((-P-1):ℝ) := by
    calc
      _ ≤ 256*(L^C)^2*(3*L)/(L^B)^2 := by gcongr
      _ = 768 * L^((C+C)+1-(B+B)) := by
        rw [pow_sq_real hL',pow_sq_real hL',Real.rpow_sub hL',
          Real.rpow_add hL' (C+C),Real.rpow_one]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le hL
        unfold corrCost at hb
        linarith
  refine (add_le_add hreg hexc).trans ?_
  rw [← add_mul]
  calc
    _ ≤ L * L^(-P-1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [Real.rpow_sub hL',Real.rpow_one,mul_div_cancel₀ _ hL'.ne']

theorem c8Bound_le {Y M N K : ℕ} {G C D B A P : ℝ}
    (hy : 1 ≤ Y) (hl : 2048 ≤ log Y) (hm : M ≤ Y) (hn : N ≤ Y)
    (hk : (K:ℝ) ≤ (Y:ℝ)^2) (hg : 1 ≤ G) (hc : 0 ≤ C) (hd : 0 ≤ D) (hp : 0 ≤ P)
    (hb : corrCost C P ≤ B) (ha : cutoffCost C D G P ≤ A)
    (hK : (K:ℝ)/((M*N:ℕ):ℝ) ≤ (log Y)^G) :
    c8Bound M N K ((log Y)^(-A)) ((log Y)^C) ((log Y)^D) ((log Y)^B) ≤
      ((M*N:ℕ):ℝ)^2*(log Y)^(-P) := by
  have hy' : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  have hmn : ((M*N:ℕ):ℝ) ≤ (Y:ℝ)^2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul hm hn
  have hlog₁ := log_height hy' hmn
  have hlog₂ := log_height hy' hk
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact c8_log_bound hl hg hc hd hp hb ha (by positivity) hK
    (by linarith [Real.log_natCast_nonneg (M*N)]) (by linarith) (by linarith)

set_option maxHeartbeats 1800000 in


theorem eventual_c8_saving {δ C D G P B : ℝ} {J : ℕ}
    (hδ : 0 < δ) (hJ : 2 ≤ δ*((J+1:ℕ):ℝ))
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hG : 1 ≤ G) (hP : 0 ≤ P) (hB : corrCost C P ≤ B) :
    ∀ᶠ Y : ℕ in atTop,
    ∀ {M N Z R d b K : ℕ} {L Q : ℝ} (a v₀ : ℝ) (s : Finset ℕ) (v c r : ℕ → ℂ),
      (Y:ℝ)^δ ≤ M → M ≤ Y → 0<N → N ≤ Y →
      0<d → d≤R → b<d →
      (∀ p ∈ s, Nat.Prime p) → 0<Q → (∀ p ∈ s, (p:ℝ)<2*Q) →
      (log Y)^((1:ℝ)/10)/2 ≤ log Q → log Q ≤ (log Y)^((1:ℝ)/5) →
      (∀ p ∈ s, ‖v p‖ ≤ 1) →
      (K:ℝ) ≤ (Y:ℝ)^2 → (K:ℝ)/((M*N:ℕ):ℝ) ≤ (log Y)^G →
      (∀ t ∈ Set.Icc a (a+K), |t| ≤ L) →
      (∀ m ∈ Ioc (M/2) M, ‖c m‖ ≤ (log Y)^C) →
      (∀ n ∈ longSet N Z, ‖r n‖ ≤ (log Y)^D) →
      CZero (longSet N Z) R L (N/((log Y)^B)) r →
      (∫ u in a..(a+K), ‖primePolynomial s Q v (u+v₀) *
        poly (Ioc (M/2) M) c u * poly (longClass N Z d b) r u‖^2) ≤
        ((M*N:ℕ):ℝ)^2 * (log Y)^(-P) := by
  let A := cutoffCost C D G P
  have hA : 0 < A := by unfold A cutoffCost; linarith
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.mp (eventually_c8_physical J)
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually_ge_atTop 2048,
    ht'.eventually_ge_atTop (M₀:ℝ),
    eventually_sample_budget hδ (c9Exponent_pos J) hA]
    with Y hy hl hm₀ hsample M N Z R d b K L Q a v₀ s v c r
      hm hmy hn hny hd hR hb hp hq hu hq₁ hq₂ hv hk hK hL hc hr hzero
  change 2048 ≤ log Y at hl
  have hl' : 0 < log Y := by linarith
  have hy' : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
  have hm' : M₀ ≤ M := Nat.cast_le.mp (le_trans hm₀ hm)
  have hheight : (K:ℝ) ≤ (M:ℝ)^(J+1) :=
    L5.a4_height_local_of_ambient (v:=(K:ℝ)) (D:=2) hy' hm
      (by rw [abs_of_nonneg (by positivity),Real.rpow_two]; exact hk) hJ |>.trans' (le_abs_self _)
  obtain ⟨j,hj,hs⟩ := hsample M K Q hm hk hq hq₁ hq₂
  have h := hM₀ M hm' a v₀ s v c r hn
    (by positivity : 0<(log Y)^B) (by positivity : 0≤(log Y)^C) (by positivity : 0≤(log Y)^D)
    hd hR hb hp hq hu hj hv (by positivity : 0 < (log Y)^(-A))
    hheight hL hc hr hzero hs
  exact h.trans (c8Bound_le hy hl hmy hny hk hG hC hD hP hB le_rfl hK)



end
end SmoothPred.CResidual

end


section
namespace SmoothPred.CResidual
open Finset Filter Real Mellin SparseEnergy MeasureTheory
open scoped Topology BigOperators Classical
noncomputable section

variable {ι : Type*}

theorem weighted_cs (S : Finset ι) (w : ι → ℝ) (g : ι → ℝ) (x : ι → ℂ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, ‖x i‖ ≤ w i * g i) :
    ‖∑ i ∈ S, x i‖^2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * (g i)^2 := by
  have h : ‖∑ i ∈ S, x i‖ ≤ ∑ i ∈ S, Real.sqrt (w i) * (Real.sqrt (w i) * g i) := by
    refine (norm_sum_le S _).trans (sum_le_sum fun i hi => ?_)
    rw [← mul_assoc,Real.mul_self_sqrt (hw i hi)]
    exact hx i hi
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ((sum_mul_sq_le_sq_mul_sq S
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * g i)).trans_eq ?_)
  congr 1
  · exact sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  · apply sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (hw i hi)]

theorem weighted_integral (S : Finset ι) (w : ι → ℝ)
    (g x : ι → ℝ → ℂ) (a b Z : ℝ) (hab : a ≤ b)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hg : ∀ i ∈ S, Continuous (g i)) (hc : ∀ i ∈ S, Continuous (x i))
    (hx : ∀ i ∈ S, ∀ u, ‖x i u‖ ≤ w i * ‖g i u‖)
    (hz : ∀ i ∈ S, (∫ u in a..b, ‖g i u‖^2) ≤ Z) :
    (∫ u in a..b, ‖∑ i ∈ S, x i u‖^2) ≤ (∑ i ∈ S, w i)^2 * Z := by
  have hxcont := (continuous_finsetSum S hc).norm.pow 2
  have hgc (i) (hi : i∈S) : Continuous (fun u => w i * ‖g i u‖^2) :=
    continuous_const.mul ((hg i hi).norm.pow 2)
  have hsum : Continuous (fun u => (∑ i ∈ S, w i) * ∑ i ∈ S, w i * ‖g i u‖^2) :=
    continuous_const.mul (continuous_finsetSum S hgc)
  have hbound (u : ℝ) (_ : u ∈ Set.Icc a b) :
      ‖∑ i ∈ S, x i u‖^2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * ‖g i u‖^2 :=
    weighted_cs S w (fun i => ‖g i u‖) (fun i => x i u) hw (fun i hi => hx i hi u)
  refine (intervalIntegral.integral_mono_on hab (hxcont.intervalIntegrable _ _)
    (hsum.intervalIntegrable _ _) hbound).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f:=fun i u => w i * ‖g i u‖^2)
      (fun i hi => (hgc i hi).intervalIntegrable a b),
    sq (∑ i ∈ S, w i),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg hw)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hz i hi) (hw i hi)

def peak (s : Finset ℕ) : ℝ :=
  if hs : s.Nonempty then (s.max' hs : ℝ) else 0

theorem peak_nonneg (s : Finset ℕ) : 0 ≤ peak s := by
  unfold peak
  split <;> positivity

theorem peak_def {s : Finset ℕ} (hs : s.Nonempty) : peak s = (s.max' hs:ℝ) := by
  rw [peak,dite_eq_left hs]

def row (m : ℕ) (s : Finset ℕ) (v : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ p ∈ s, v p * wave (log (m*p:ℕ)) u

def markedPoly (S : Finset ι) (m : ι → ℕ) (s : ι → Finset ℕ)
    (v : ι → ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ i ∈ S, row (m i) (s i) (v i) u

theorem wave_mellin (p : ℕ) (u : ℝ) : wave (log p) u = mellinPhase u p := by
  unfold wave mellinPhase
  congr 1
  push_cast
  ring

theorem row_exact {m : ℕ} (hm : 0 < m) (s : Finset ℕ) (v : ℕ → ℂ)
    (hp : ∀ p ∈ s, Nat.Prime p) (u : ℝ) :
    row m s v u = wave (log m) u *
      ((peak s : ℂ) * primePolynomial s (peak s) v u) := by
  rcases s.eq_empty_or_nonempty with he|hs
  · simp [he,row,primePolynomial]
  have hh : (0:ℝ) < peak s := by
    rw [peak_def hs]
    exact_mod_cast (hp _ (s.max'_mem hs)).pos
  rw [primePolynomial,← mul_assoc (peak s : ℂ),Complex.ofReal_inv,
     mul_inv_cancel₀ (by exact_mod_cast hh.ne'),one_mul,mul_sum]
  apply sum_congr rfl
  intro p h
  have hmul : wave (log (m*p:ℕ)) u = wave (log m) u * wave (log p) u := by
    rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast (hp p h).ne_zero),
      wave,wave,wave,← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [hmul,← wave_mellin]
  ring

theorem peak_mass (S : Finset ι) (m : ι → ℕ) (s : ι → Finset ℕ)
    {B : ℝ} (hB : 0 < B) (hm : ∀ i ∈ S, 0 < m i)
    (hbox : ∀ i ∈ S, ∀ p ∈ s i, (m i:ℝ)*p ≤ 4*B) :
    (∑ i ∈ S, peak (s i)) ≤ 4*B*(∑ i ∈ S, (m i:ℝ)⁻¹) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hmi : 0 < (m i:ℝ) := by exact_mod_cast hm i hi
  rcases (s i).eq_empty_or_nonempty with he|hs
  · simp only [he,peak,Finset.not_nonempty_empty,dite_false]
    positivity
  rw [peak_def hs,← div_eq_mul_inv,le_div_iff₀ hmi,mul_comm]
  exact hbox i hi _ ((s i).max'_mem hs)


set_option maxHeartbeats 1200000 in
theorem marked_transfer (S : Finset ι) (m : ι → ℕ) (s : ι → Finset ℕ)
    (v : ι → ℕ → ℂ) (f g : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b) {B Z : ℝ}
    (hB : 0 < B) (hZ : 0 ≤ Z) (hm : ∀ i ∈ S, 0 < m i)
    (hp : ∀ i ∈ S, ∀ p ∈ s i, Nat.Prime p)
    (hbox : ∀ i ∈ S, ∀ p ∈ s i, (m i:ℝ)*p ≤ 4*B)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ i ∈ S, (s i).Nonempty →
      (∫ u in a..b, ‖primePolynomial (s i) (peak (s i)) (v i) u * f u * g u‖^2) ≤ Z) :
    (∫ u in a..b, ‖markedPoly S m s v u * f u * g u‖^2) ≤
      (4*B*(∑ i ∈ S, (m i:ℝ)⁻¹))^2 * Z := by
  let w := fun i => peak (s i)
  let y := fun i u => primePolynomial (s i) (peak (s i)) (v i) u * f u * g u
  let x := fun i u => row (m i) (s i) (v i) u * f u * g u
  have hw : ∀ i ∈ S, 0 ≤ w i := fun i _ => peak_nonneg (s i)
  have hy : ∀ i ∈ S, Continuous (y i) := by
    intro i _
    unfold y primePolynomial mellinPhase
    fun_prop
  have hx : ∀ i ∈ S, Continuous (x i) := by
    intro i _
    unfold x row wave
    fun_prop
  have hxy : ∀ i ∈ S, ∀ u, ‖x i u‖ ≤ w i * ‖y i u‖ := by
    intro i hi u
    unfold x w y
    rw [row_exact (hm i hi) (s i) (v i) (hp i hi)]
    simp only [norm_mul,wave_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (peak_nonneg (s i)),mul_assoc]
    exact le_rfl
  have hz : ∀ i ∈ S, (∫ u in a..b, ‖y i u‖^2) ≤ Z := by
    intro i hi
    rcases (s i).eq_empty_or_nonempty with he|hs
    · simpa [y,he,primePolynomial] using hZ
    exact h i hi hs
  have ht := weighted_integral S w y x a b Z hab hw hy hx hxy hz
  simp only [markedPoly,sum_mul]
  exact ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg hw) (peak_mass S m s hB hm hbox) 2) hZ)





end
end SmoothPred.CResidual

end
