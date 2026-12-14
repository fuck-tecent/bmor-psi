import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series03
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series43
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series46
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series61
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series64
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series66
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series68
import Mathlib.Tactic.ClearExcept

-- Adapted for this bundle from SuperPolyChar2.Part64LowScalar. See entry for licenses and changes.
section Part64LowScalar
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part36b1b
open SuperPolyChar2.Part63 Part34
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite69x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
private theorem compactLow_pos_pow (j : ℕ) : 0 < (qK K:ℝ)^j :=
  pow_pos (qK_cast_pos (K := K)) _

set_option maxHeartbeats 4000000 in
private theorem compactLow_pow_mono {j l : ℕ} (h : j ≤ l) :
    (qK K:ℝ)^j ≤ (qK K:ℝ)^l :=
  pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 2).trans (qK_cast_ge_two (K:=K))) h

set_option maxHeartbeats 4000000 in
private theorem compactLow_cubic_mono {j j' H : ℕ} (h : j ≤ j') :
    compactLowCubicRate K j' H ≤ compactLowCubicRate K j H := by
  unfold compactLowCubicRate
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (compactLow_pos_pow j))
    (Real.sqrt_le_sqrt (compactLow_pow_mono h))) le_rfl

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_density_le_one (j : ℕ) (D M : K[X]) :
    compactLowWitnessDensity j D M ≤ 1 := by
  have hS : compactLowWitnessPool j D M ⊆ monicIrredFinsetK K j :=
    fun _ hp => (mem_lowDiagonalWitnessSet.mp hp).1
  have hC : (monicIrredFinsetK K j).card ≤ qK K^j := by
    unfold monicIrredFinsetK
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ,card_monicDegK]
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  rw [compactLowWitnessDensity, div_le_one (pow_pos hq _)]
  exact_mod_cast (card_le_card hS).trans hC

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_factor_square {F : K[X]} (hF : F.Monic) :
    ∃ (Q s : K[X]), Q.Monic ∧ Squarefree Q ∧ s.Monic ∧ F = s^2*Q := by
  obtain ⟨hS,hQ,hSQ,h⟩ := sqPartK_props hF
  exact ⟨sqfCoreK F, sqPartK F, hQ, hSQ, hS, h⟩

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compactLow_density_inv_test {j : ℕ} {D M : K[X]}
    (hj : 7 ≤ j) (hDM : D*M ≠ 0) (hsize : 8*(D*M).natDegree ≤ qK K^j) :
    1 ≤ (4*(j:ℝ))*compactLowWitnessDensity j D M := by
  have hj₀ : (0:ℝ) < j := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 7) hj)
  have hP := goldbachLow_witness_density_lower hj hDM hsize
  rw [mul_comm]
  exact (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) hj₀)).mp hP

set_option maxHeartbeats 4000000 in
theorem goldbachLow_cell_explicit_from_average
    (hAvgFull : GoldbachLowActualAverageStatement K) :
    ∃ Cq : ℝ, 0 < Cq ∧
    ∀ {n i j r b : ℕ} {h : K[X]},
      20000 ≤ n → 100*i ≤ 11*n → 100*j ≤ 11*n → 7 ≤ r → 500*r ≤ n →
      12000*b ≤ n → (n-1-i-j+r) % 2=1 → 16*n ≤ qK K^r →
      h.Monic → h.natDegree=n →
      |goldbachCofactorCell n h i j / (qK K:ℝ)^(n-1)| ≤
        compactLowError n r Cq h + ((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) +
          ((j+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) := by
  unfold GoldbachLowActualAverageStatement at hAvgFull
  obtain ⟨Cq,hCq,hAvg⟩ := hAvgFull
  refine ⟨Cq,hCq,?_⟩
  intro n i j r b h hn hi hj hr7 hrn hb hParity hBig hmH hdH
  have hh := hmH.ne_zero
  have hr : 0 < r := by omega
  let a := n-1-i-j
  let k := (a+r)/2
  let m := (a+1-r)/2
  let H := n/1000
  let u := H/3
  let ρ (i : Fin 2) := if i=0 then 12*n/100 else 13*n/100
  let N : ℝ := (n:ℝ)+1
  have hN : 1 ≤ N := by unfold N; linarith [show (0:ℝ) ≤ n by positivity]
  have hN' : 0 ≤ N := zero_le_one.trans hN
  obtain ⟨ha,haH,hk₀,hH₀,hra,hm,hk,hiGap,hjGap,hroom,hother,hρfit,hρlt,hρn,hkn,hrho7,hρ₀n,hku,hHu,hiFit,hjFit,hub⟩ :=
    goldbach_low_geometry hn hi hj hr7 hrn hParity
  have hij : i+j ≤ n-1 := by clear * - hi hj hn; omega
  have hi' : i ≤ n := by clear * - hi; omega
  have hj' : j ≤ n := by clear * - hj; omega
  have hk' : k ≤ n := by unfold k a; clear * - hrn; omega
  have hdeg' : h.natDegree ≤ n := hdH.le
  have hb' : b ≤ n/12000 := by clear * - hb; omega
  have hρinj : Function.Injective ρ := by
    intro s t hst
    fin_cases s <;> fin_cases t
    · rfl
    · exact (hρlt.ne hst).elim
    · exact (hρlt.ne' hst).elim
    · rfl
  have hρr (i : Fin 2) : r ≤ ρ i := by
    fin_cases i
    · change r ≤ 12*n/100
      clear * - hjGap
      omega
    · change r ≤ 13*n/100
      clear * - hiGap
      omega
  have hρ1 (i : Fin 2) : 0 < ρ i := hr.trans_le (hρr i)
  have hρle (i : Fin 2) : ρ i ≤ n := by
    fin_cases i
    · change 12*n/100 ≤ n
      exact hρlt.le.trans hρn
    · exact hρn
  have hQN (t : ℕ) : 0 < (qK K:ℝ)^t := compactLow_pos_pow _
  have hn₁ : 1 ≤ n := (by decide : 1 ≤ 20000).trans hn
  have hR₀ : 0 ≤ compactLowError n r Cq h := by
    have q₀ : 0 ≤ (qK K:ℝ) := Nat.cast_nonneg _
    have N₀ : 0 ≤ ((n:ℝ)+1) := add_nonneg (Nat.cast_nonneg _) zero_le_one
    have hCub : 0 ≤ compactLowCubicRate K (n/10) (n/1000) := by
      unfold compactLowCubicRate
      exact Real.rpow_nonneg (add_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (mul_nonneg (by norm_num) (inv_nonneg.mpr (pow_nonneg q₀ _)))) _
    unfold compactLowError
    dsimp only
    exact add_nonneg
      (add_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg hCq.le (mul_nonneg (by norm_num) (pow_nonneg N₀ _)))
          (Real.rpow_nonneg q₀ _)))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg N₀ _)))
        (add_nonneg (add_nonneg (add_nonneg hCub (div_nonneg (Nat.cast_nonneg _) (pow_nonneg q₀ _)))
          (div_nonneg (Nat.cast_nonneg _) (pow_nonneg q₀ _)))
          (div_nonneg zero_le_one (pow_nonneg q₀ _))))
  refine goldbach_low_affine_bound (n:=n) (H:=h) (i:=i) (j:=j) (b:=b) hij hn₁ hmH hdH
    (compactLowError n r Cq h) hR₀ ?_
  intro D M hDM hDMh hDsmall hMsmall
  obtain ⟨Q₀,s₀,hQm₀,hQsq₀,hs₀,hMfac⟩ := compactLow_factor_square M.property.1
  obtain ⟨Q₁,s₁,hQm₁,hQsq₁,hs₁,hDfac⟩ := compactLow_factor_square D.property.1
  have hDeg₀ : 2*s₀.natDegree+Q₀.natDegree=j := by
    rw [← natDegree_pow,←(hs₀.pow 2).natDegree_mul hQm₀,←hMfac]
    exact M.property.2
  have hDeg₁ : 2*s₁.natDegree+Q₁.natDegree=i := by
    rw [← natDegree_pow,←(hs₁.pow 2).natDegree_mul hQm₁,←hDfac]
    exact D.property.2
  have hs₀b : s₀.natDegree ≤ b := le_of_not_gt (fun h =>
    hMsmall ⟨s₀,hs₀,h,⟨Q₀,hMfac⟩⟩)
  have hs₁b : s₁.natDegree ≤ b := le_of_not_gt (fun h =>
    hDsmall ⟨s₁,hs₁,h,⟨Q₁,hDfac⟩⟩)
  let e₀ := (compactAxisLift D.val h M.val).1
  let e₁ := (compactAxisLift D.val h M.val).2
  have hdim : i+j+a+1=n := by
    calc
      _ = (a+i+j)+1 := by ac_rfl
      _ = (n-1)+1 := congrArg (fun x : ℕ => x+1) ha
      _ = n := Nat.sub_add_cancel hn₁
  have hHshape : h.IsMonicOfDegree (i+j+a+1) := ⟨hdH.trans hdim.symm,hmH⟩
  obtain ⟨he₀,hlift,he₁⟩ := axisOne_lift_stats
    (show D.val.IsMonicOfDegree i from ⟨D.property.2,D.property.1⟩)
    (show M.val.IsMonicOfDegree j from ⟨M.property.2,M.property.1⟩) hDM hHshape
  change e₀.degree < M.val.degree at he₀
  change M.val*e₁=D.val*e₀+h at hlift
  change e₁.IsMonicOfDegree (i+a+1) at he₁
  let s (t : Fin 2) := if t=0 then s₀ else s₁
  let Q (t : Fin 2) := if t=0 then Q₀ else Q₁
  let e (t : Fin 2) := if t=0 then e₀ else e₁
  have facM : M.val = (s 0)^2*Q 0 := hMfac
  have facD : D.val = (s 1)^2*Q 1 := hDfac
  have hDcop : IsCoprime D.val h := hDMh.of_isCoprime_of_dvd_left (dvd_mul_right ..)
  have hMcop : IsCoprime M.val h := hDMh.of_isCoprime_of_dvd_left (dvd_mul_left ..)
  have hsize : 8*(D.val*M.val*h).natDegree ≤ qK K^r := by
    have hdm := D.property.1.natDegree_mul M.property.1
    rw [D.property.2,M.property.2] at hdm
    have hh0 := natDegree_mul_le (p := D.val*M.val) (q := h)
    rw [hdm] at hh0
    clear * - hh0 hBig hij hdeg'
    omega
  have hDMH : D.val*M.val*h ≠ 0 := mul_ne_zero (D.property.1.mul M.property.1).ne_zero hh
  let Axes := goldbachLowAxes r Q₁ e₁ (D.val*M.val*h)
  have ⟨hAxes,hCard⟩ := goldbachLow_axes_lower (Q:=Q₁) (b:=e₁) hr7 hDMH hsize
  have hAxis (π : K[X]) (hπ : π∈ Axes) : π.IsMonicOfDegree r ∧ Irreducible π ∧
      IsCoprime π (D.val*M.val*h) ∧ coeffTrace π ≠ lowForbiddenTrace Q₁ e₁ := by
    obtain ⟨hm,hi,hnd,ht⟩ := goldbachLow_axes_stats hπ
    exact ⟨hm,hi,hi.coprime_iff_not_dvd.mpr hnd,ht⟩
  have hPsize : 8*(D.val*M.val).natDegree ≤ qK K^r := by
    exact (Nat.mul_le_mul_left 8 (natDegree_le_of_dvd (dvd_mul_right ..) hDMH)).trans hsize
  let p (t : Fin 2) := compactLowWitnessDensity (ρ t) D.val M.val
  let C := p 0*p 1
  have hP (t : Fin 2) : 1 ≤ (4*(ρ t:ℝ))*p t := by
    have hρt : 7 ≤ ρ t := by
      fin_cases t
      · exact hrho7
      · exact hrho7.trans hρlt.le
    exact compactLow_density_inv_test hρt (D.property.1.mul M.property.1).ne_zero
      (hPsize.trans (Nat.pow_le_pow_right Fintype.card_pos (hρr t)))
  have hp0 (t : Fin 2) : 0 ≤ p t :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hp (t : Fin 2) : 0 < p t := by
    by_contra! hneg
    have h0 : p t = 0 := le_antisymm hneg (hp0 t)
    have ht := hP t
    rw [h0,mul_zero] at ht
    norm_num at ht
  have hCup : C ≤ 1 := by
    exact (mul_le_mul (compactLow_density_le_one (ρ 0) D.val M.val)
      (compactLow_density_le_one (ρ 1) D.val M.val) (hp0 1) zero_le_one).trans_eq (one_mul _)
  have hC : 0 < C := mul_pos (hp 0) (hp 1)
  have hInv (t : Fin 2) : 1/p t ≤ 4*N := by
    apply (div_le_iff₀ (hp t)).2
    apply (hP t).trans
    apply mul_le_mul_of_nonneg_right _ (hp0 t)
    have hn' : (ρ t:ℝ) ≤ n := by exact_mod_cast hρle t
    unfold N
    linarith
  have hCinv : 1/C ≤ 16*N^2 := by
    calc
      _ = (1/p 0)*(1/p 1) := by unfold C; field_simp [(hp 0).ne',(hp 1).ne']
      _ ≤ (4*N)*(4*N) := mul_le_mul (hInv 0) (hInv 1) (div_nonneg zero_le_one (hp 1).le) (by positivity)
      _ = _ := by ring
  have hA0 : (0:ℝ) < Axes.card := by exact_mod_cast card_pos.mpr hAxes
  have hAr : 1/(Axes.card:ℝ) ≤ 4*(r:ℝ)/(qK K:ℝ)^r := by
    apply (div_le_div_iff₀ hA0 (hQN r)).2
    rw [one_mul,mul_assoc]
    exact_mod_cast hCard
  have hs (t : Fin 2) : (s t).Monic := by fin_cases t; exact hs₀; exact hs₁
  have hQm (t : Fin 2) : (Q t).Monic := by fin_cases t; exact hQm₀; exact hQm₁
  have hQsq (t : Fin 2) : Squarefree (Q t) := by fin_cases t; exact hQsq₀; exact hQsq₁
  have he0 : (e 0).degree < ((2*(s 0).natDegree+(Q 0).natDegree+a:ℕ):WithBot ℕ) := by
    change e₀.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ)
    rw [hDeg₀]
    exact he₀.trans_le (by rw [degree_eq_natDegree M.property.1.ne_zero,M.property.2]; exact_mod_cast (Nat.le_add_right j a))
  have he1 : (e 1).IsMonicOfDegree (2*(s 1).natDegree+(Q 1).natDegree+a+1) := by
    change e₁.IsMonicOfDegree (2*s₁.natDegree+Q₁.natDegree+a+1)
    rwa [hDeg₁]
  have hGap (t : Fin 2) : 2*(s t).natDegree+(Q t).natDegree+r+6*H+3 ≤ ρ t := by
    fin_cases t
    · change 2*s₀.natDegree+Q₀.natDegree+r+6*H+3 ≤ 12*n/100
      rwa [hDeg₀]
    · change 2*s₁.natDegree+Q₁.natDegree+r+6*H+3 ≤ 13*n/100
      rwa [hDeg₁]
  have hsb (t : Fin 2) : (s t).natDegree ≤ b := by fin_cases t; exact hs₀b; exact hs₁b
  have ub : b ≤ u := by
    have ht : n/5000 ≤ u-n/12000 := hub
    clear * - hn ht hb'
    omega
  have hsu (t : Fin 2) : (s t).natDegree ≤ u := (hsb t).trans ub
  have hFit (t : Fin 2) : (s t).natDegree+(Q t).natDegree+2*u ≤ k := by
    fin_cases t
    · change s₀.natDegree+Q₀.natDegree+2*u ≤ k
      have ht : j+2*u≤ k := hjFit
      clear * - hDeg₀ ht
      omega
    · change s₁.natDegree+Q₁.natDegree+2*u ≤ k
      have ht : i+2*u≤ k := hiFit
      clear * - hDeg₁ ht
      omega
  let B' (t : Fin 2) : ℝ := ((((s t).natDegree+(Q t).natDegree+k)/ρ t:ℕ):ℝ)
  let B := B' 0*B' 1
  have hB'₀ (t : Fin 2) : 0 ≤ B' t := by unfold B'; positivity
  have hB' (t : Fin 2) : B' t ≤ 2*N := by
    have ht : (s t).natDegree+(Q t).natDegree ≤ n := by
      fin_cases t
      · change s₀.natDegree+Q₀.natDegree ≤ n
        clear * - hDeg₀ hj'
        omega
      · change s₁.natDegree+Q₁.natDegree ≤ n
        clear * - hDeg₁ hi'
        omega
    have hdiv : (((s t).natDegree+(Q t).natDegree+k)/ρ t:ℕ) ≤ 2*n :=
      (Nat.div_le_self ..).trans (by simpa only [two_mul] using Nat.add_le_add ht hk')
    have hreal : B' t ≤ 2*(n:ℝ) := by unfold B'; exact_mod_cast hdiv
    unfold N
    linarith
  have hB0 : 0 ≤ B := mul_nonneg (hB'₀ 0) (hB'₀ 1)
  have hB : B ≤ 4*N^2 := (mul_le_mul (hB' 0) (hB' 1) (hB'₀ 1) (by positivity)).trans_eq (by ring)
  let L := (r+(Q 0).natDegree+(Q 1).natDegree+h.natDegree)/2
  have hL : L ≤ 2*n := by
    unfold L
    change (r+Q₀.natDegree+Q₁.natDegree+h.natDegree)/2 ≤ 2*n
    clear * - hDeg₀ hDeg₁ hdeg' hij hrn
    omega
  have hL' : ((L/ρ 0:ℕ):ℝ) ≤ 2*N := by
    have hdiv : L/ρ 0 ≤ 2*n := (Nat.div_le_self ..).trans hL
    have hz : ((L/ρ 0:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hdiv
    unfold N
    linarith
  have hLow : n/10 ≤ min k (ρ 0) := le_min
    ((show n/10 ≤ n/3 by clear * - n; omega).trans hkn) hρ₀n
  have hCross : ((L/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)) ≤ 2*N*(1/(qK K:ℝ)^(n/10)) := by
    refine (div_le_div_of_nonneg_right hL' (hQN _).le).trans ?_
    exact (div_le_div_of_nonneg_left (by positivity) (hQN _) (compactLow_pow_mono hLow)).trans_eq (by ring)
  have hThick (t : Fin 2) :
      ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s t).natDegree) ≤ ((n+1:ℕ):ℝ)/(qK K:ℝ)^(n/5000) := by
    have ht : n/5000 ≤ u-(s t).natDegree := by
      exact hub.trans (Nat.sub_le_sub_left ((hsb t).trans hb') _)
    have hK : ((k+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_le_succ hk')
    exact (div_le_div_of_nonneg_right hK (hQN _).le).trans
      (div_le_div_of_nonneg_left (by positivity) (hQN _) (compactLow_pow_mono ht))
  let Y (Z : MonicDegK K a) := if IsCoprime h (D.val*(M.val*Z.val+e₀)) then
      (muK (M.val*Z.val+e₀):ℝ)*(muK (D.val*Z.val+e₁):ℝ) else 0
  have hCorr := hAvg (n:=n) (a:=a) (r:=r) (k:=k) (m:=m) (u:=u) (h:=h)
    ((by decide : 2000≤20000).trans hn) hh hdeg' haH hk₀ hr hra hm hk s Q e ρ hs hQm hQsq he0 he1
    (by rw [←facM]; exact hMcop) (by rw [←facD]; exact hDcop)
    (by rw [←facM,←facD]; exact hlift) hρinj hGap hroom hother hρfit hsu hku hHu hFit Axes hAxes
    (fun P hp => by rw [←facM,←facD]; exact hAxis P hp)
    (by rw [←facM,←facD]; exact hC.ne')
  dsimp only at hCorr
  simp only [compactLowActualRow,Fin.prod_univ_two,←facM,←facD] at hCorr
  change |𝔼 Z : MonicDegK K a, Y Z| ≤ _ at hCorr
  have hCorr' : |𝔼 Z : MonicDegK K a, Y Z| ≤ compactLowError n r Cq h := by
    refine hCorr.trans ?_
    unfold compactLowError
    refine add_le_add (add_le_add (Real.sqrt_le_sqrt ?_) ?_) ?_
    · exact compactLow_scalar_variance hN hB0 hB hC hCup hCinv hA0 (hQN r) (by positivity) hAr
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (compactLow_scalar_gate hB0 hB hC hCinv) hCq.le) (by positivity)
    · let E (t : Fin 2) := ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s t).natDegree)
      let T₀ : ℝ := ((L/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0))
      let T₁ : ℝ := 1/(qK K:ℝ)^(n/10)
      let T : ℝ := (monicDivisorsK h).card
      let R := compactLowCubicRate K (ρ 0) H
      have hR : 0 ≤ R := by
        unfold R compactLowCubicRate
        exact Real.rpow_nonneg (add_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
          (mul_nonneg (by norm_num) (inv_nonneg.mpr (hQN _).le))) _
      have hTn : 0 ≤ T := Nat.cast_nonneg _
      have hEn (i : Fin 2) : 0 ≤ E i := div_nonneg (Nat.cast_nonneg _) (hQN _).le
      have h₀ : 0 ≤ T₀ := div_nonneg (Nat.cast_nonneg _) (hQN _).le
      have h₁ : 0 ≤ T₁ := div_nonneg zero_le_one (hQN _).le
      have hSc := compactLow_scalar_main (T:=T) (R:=R) (E₀:=E 0) (E₁:=E 1) (T₀:=T₀) (T₁:=T₁)
        hN' hB0 hB (hB'₀ 1) (hB' 1) hC hCinv hTn hR (hEn 0) (hEn 1) h₀ h₁ hCross
      have hEq : B' 1*T₀ = B' 1*((L/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)) := by
        unfold T₀
        ring
      rw [hEq] at hSc
      refine hSc.trans ?_
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add (compactLow_cubic_mono hρ₀n) (hThick 0)) (hThick 1)) le_rfl)
        (mul_nonneg hTn (by positivity))
  have hEq : (𝔼 Z : MonicDegK K a, if IsCoprime h (e₀+M.val*Z.val)
       then (muK (e₀+M.val*Z.val):ℝ)*(muK (D.val*Z.val+e₁):ℝ) else 0) =
       𝔼 Z : MonicDegK K a, Y Z := by
    apply expect_congr rfl
    intro Z _
    unfold Y
    have hJ : IsCoprime h (D.val*(M.val*Z.val+e₀)) ↔ IsCoprime h (M.val*Z.val+e₀) :=
      ⟨fun hn => hn.of_isCoprime_of_dvd_right (dvd_mul_left ..),fun hn => hDcop.symm.mul_right hn⟩
    rw [hJ,add_comm e₀ (M.val*Z.val)]
  change |𝔼 Z : MonicDegK K a, if IsCoprime h (e₀+M.val*Z.val)
       then (muK (e₀+M.val*Z.val):ℝ)*(muK (D.val*Z.val+e₁):ℝ) else 0| ≤ _
  rw [hEq]
  exact hCorr'

set_option maxHeartbeats 4000000 in
theorem goldbachLow_cell_power_from_average
    (hAvgFull : GoldbachLowActualAverageStatement K) (B : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ h : K[X], h.Monic → h.natDegree = n →
    ∀ i j : ℕ, 100*i ≤ 11*n → 100*j ≤ 11*n →
      |goldbachCofactorCell n h i j / (qK K:ℝ)^(n-1)| * (n:ℝ)^B ≤ 1 := by
  obtain ⟨Cq, hCq, hRaw⟩ := goldbachLow_cell_explicit_from_average hAvgFull
  filter_upwards [goldbach_low_parameters_eventually (K:=K) (9+(B+2)*2),
    goldbach_low_error_power (K:=K) Cq hCq.le B] with n hPar hE
  intro h hm hd i j hi hj
  obtain ⟨hn, hbcut, _, hR⟩ := hPar
  obtain ⟨h7, hrn, hParity, hBig, _⟩ := hR i j
  exact (mul_le_mul_of_nonneg_right
    (hRaw (h:=h) hn hi hj h7 hrn hbcut hParity hBig hm hd)
    (by positivity : (0:ℝ) ≤ (n:ℝ)^B)).trans (hE h hm.ne_zero hd.le i j hi hj)

end
end SuperPolyChar2.Part64

end Part64LowScalar

-- Adapted for this bundle from SuperPolyChar2.Part64LowEnd. See entry for licenses and changes.
section Part64LowEnd
namespace SuperPolyChar2.Part64
open Polynomial Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem goldbachLow_cell_explicit :
    ∃ Cq : ℝ, 0 < Cq ∧
    ∀ {n i j r b : ℕ} {h : K[X]},
      20000 ≤ n → 100*i ≤ 11*n → 100*j ≤ 11*n → 7 ≤ r → 500*r ≤ n →
      12000*b ≤ n → (n-1-i-j+r) % 2=1 → 16*n ≤ qK K^r →
      h.Monic → h.natDegree=n →
      |goldbachCofactorCell n h i j / (qK K:ℝ)^(n-1)| ≤
        compactLowError n r Cq h + ((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) +
          ((j+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) :=
  goldbachLow_cell_explicit_from_average (goldbachLow_actual_average (K:=K))

set_option maxHeartbeats 4000000 in
theorem goldbachLow_cell_power (B : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], H.Monic → H.natDegree=n → ∀ i j : ℕ,
      100*i≤11*n → 100*j≤11*n →
      |goldbachCofactorCell n H i j / (qK K:ℝ)^(n-1)| * (n:ℝ)^B≤1 :=
  goldbachLow_cell_power_from_average (goldbachLow_actual_average (K:=K)) B

end
end SuperPolyChar2.Part64

end Part64LowEnd

-- Adapted for this bundle from SuperPolyChar2.Part64CollarActual. See entry for licenses and changes.
section Part64CollarActual
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter MeasureTheory
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86CaseTwo SuperPolyChar2.Part63.S94Splice
open SuperPolyChar2.Part63.S86.CaseOne
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance localFinite69x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unsigned_collar_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0< C ∧ ∀ x : ℝ, 20000< x → ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], Admissible n H → ∀ m k : ℕ, n-1≤ m → m≤ n → n-1≤ k → k≤ n →
      unsignedCollar x m k H ≤ s86MovingScale m H * (C*smoothCollarRate x) := by
  obtain ⟨B,b₀,L⟩ := unequal_light_uniform K
  let D := heavyConst K * expAbsorptionConst
  have d₀ : 0≤ D := mul_nonneg heavyConst_nonneg expAbsorptionConst_pos.le
  refine ⟨B+D+1,by positivity,?_⟩
  intro x hx
  have xp : 0< x := by linarith
  have rp : 0< smoothCollarRate x := rate_pos (by linarith)
  obtain ⟨E,e₀,T⟩ := collar_trichotomy (K:=K) hx
  obtain ⟨N,EN⟩ := eventually_atTop.1 ((exceptional_decay (K:=K) E (one_div_pos.mpr xp)).eventually
    (gt_mem_nhds (show 0< smoothCollarRate x/9 by positivity)))
  filter_upwards [L x hx,eventually_ge_atTop (N+1),eventually_ge_atTop 3] with n HN J Q
  intro H ha m k ml mu kl ku
  let σ := movingSingular H
  let R := smoothCollarRate x
  let q := (qK K:ℝ)^m
  have q₀ : 0< q := pow_pos (qK_cast_pos (K:=K)) _
  have σ₁ : (1:ℝ)/9≤σ := movingSingular_ge_ninth ha.2.2
  have σ₀ : 0<σ := by linarith
  have Lm := HN H ha.1.ne_zero ha.2.1.le ha.2.2 k m kl ku ml mu
  have P := T Q ml mu kl ku ha.1.ne_zero ha.2.2
  have e : E*(m:ℝ)^2*(qK K:ℝ)^(-(1/x)*m/4:ℝ) ≤ σ*R := by
    apply ((EN m (show N≤ m by omega)).le).trans
    have z := mul_le_mul_of_nonneg_right σ₁ rp.le
    linarith only [z]
  change unsignedCollar x m k H ≤ (q*σ)*((B+D+1)*R)
  have LB : (∑ F∈ family x m H,entry x m H (guardedGamma k) F)/q ≤ σ*(B*R) := by
    apply (div_le_iff₀ q₀).mpr
    exact Lm.trans_eq (by unfold s86MovingScale q σ R; ring)
  have HB : heavyConst K*σ*Real.exp (-(3:ℝ)/(100*(1/x)))≤σ*(D*R) := by
    exact (mul_le_mul_of_nonneg_left (exp_absorb (show (2:ℝ)≤ x by linarith)) (mul_nonneg heavyConst_nonneg σ₀.le)).trans_eq
      (by unfold D R; ring)
  exact ((div_le_iff₀ q₀).mp (P.trans (add_le_add (add_le_add LB HB) e))).trans_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CollarTerms (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, 0< C ∧ ∀ x : ℝ, 20000< x → ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], Admissible n H →
      |movingGatedBracket (n-1) H (movingSmoothCollar (n-1) (s86SmoothDegreeWeight x (n-1)))
          (fixedGammaUnnormalized n)| / scale n H +
      |movingGatedBracket (n-1) H (fixedGammaUnnormalized (n-1))
          (movingSmoothCollar n (s86SmoothDegreeWeight x n))| / scale n H
      ≤ C*smoothCollarRate x

omit [CharP K 2] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem left_collar_to_unsigned {n : ℕ} (hn : 0 < n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree=n) (x : ℝ) :
    |movingGatedBracket (n-1) H (movingSmoothCollar (n-1) (s86SmoothDegreeWeight x (n-1)))
      (fixedGammaUnnormalized n)| ≤ unsignedCollar x (n-1) n H := by
  unfold movingGatedBracket unsignedCollar
  apply (abs_sum_le_sum_abs _ _).trans_eq
  rw [monics,sum_image Subtype.val_injective.injOn]
  apply sum_congr rfl
  intro F _
  by_cases e : IsCoprime H F.val
  · have h := monic_add_full hm hd (by rw [F.prop.2]; omega)
    simp only [e,ite_true,abs_mul,absoluteEntry,guardedGamma,ite_eq_left h]
  · simp only [e,ite_false,abs_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem right_collar_to_unsigned {n : ℕ} (hn : 0 < n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree=n) (x : ℝ) :
    |movingGatedBracket (n-1) H (fixedGammaUnnormalized (n-1))
      (movingSmoothCollar n (s86SmoothDegreeWeight x n))| ≤ unsignedCollar x n (n-1) H := by
  unfold movingGatedBracket unsignedCollar
  let f (G : K[X]) := if IsCoprime H G then absoluteEntry x n (n-1) H G else 0
  apply (abs_sum_le_sum_abs _ _).trans
  have eq :
      (∑ F : MonicDegK K (n-1), |if IsCoprime H F.val then
        fixedGammaUnnormalized (n-1) F.val * movingSmoothCollar n (s86SmoothDegreeWeight x n) (F.val+H)
        else 0|) =
      ∑ F∈ monics K (n-1), f (F+H) := by
    rw [monics,sum_image Subtype.val_injective.injOn]
    apply sum_congr rfl
    intro F _
    have hit : F.val+H+H=F.val := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    by_cases e : IsCoprime H F.val
    · have ee := (equal_coprime_reflection H F.val).mpr e
      simp only [f,e,ee,ite_true,absoluteEntry,guardedGamma,hit,ite_eq_left F.prop,abs_mul]
      ring
    · have ee : ¬ IsCoprime H (F.val+H) := fun h=> e ((equal_coprime_reflection H F.val).mp h)
      simp only [f,e,ee,ite_false,abs_zero]
  rw [eq,trace_reflect_add_sum hn hm hd f]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun j _ _ => by
    unfold f
    split
    · exact absoluteEntry_nonneg ..
    · exact le_rfl)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unequal_collar_terms : CollarTerms K := by
  obtain ⟨C,c₀,U⟩ := unsigned_collar_uniform K
  let q := (qK K:ℝ)
  have q₀ : 0< q := qK_cast_pos (K:=K)
  refine ⟨(1+q)*C,by positivity,?_⟩
  intro x hx
  filter_upwards [U x hx,eventually_ge_atTop 3] with n W N
  intro H ha
  let σ := movingSingular H
  let R := smoothCollarRate x
  have σ₀ : 0<σ := (by norm_num : (0:ℝ)<1/9).trans_le (movingSingular_ge_ninth ha.2.2)
  have p : 0< scale n H := mul_pos (pow_pos q₀ _) σ₀
  have L := (left_collar_to_unsigned (show 0 < n by omega) ha.1 ha.2.1 x).trans
    (W H ha (n-1) n (by omega) (by omega) (by omega) (by omega))
  have RR := (right_collar_to_unsigned (show 0 < n by omega) ha.1 ha.2.1 x).trans
    (W H ha n (n-1) (by omega) (by omega) (by omega) (by omega))
  have eq₁ : s86MovingScale (n-1) H = scale n H := rfl
  have eq₂ : s86MovingScale n H = scale n H * q := by
    unfold s86MovingScale scale q
    conv_lhs => rw [show n=(n-1)+1 by omega,pow_succ]
    ring
  rw [eq₁] at L
  rw [eq₂] at RR
  have LC : |movingGatedBracket (n-1) H (movingSmoothCollar (n-1) (s86SmoothDegreeWeight x (n-1)))
      (fixedGammaUnnormalized n)| / scale n H ≤ C*R := (div_le_iff₀ p).mpr (L.trans_eq (by unfold R; ring))
  have RC : |movingGatedBracket (n-1) H (fixedGammaUnnormalized (n-1))
      (movingSmoothCollar n (s86SmoothDegreeWeight x n))| / scale n H ≤ q*C*R :=
    (div_le_iff₀ p).mpr (RR.trans_eq (by unfold R; ring))
  exact (add_le_add LC RC).trans_eq (by ring)

end
end SuperPolyChar2.Part64

end Part64CollarActual

-- Adapted for this bundle from SuperPolyChar2.Part64ActualAssembly. See entry for licenses and changes.
section Part64ActualAssembly
namespace SuperPolyChar2.Part64

open Polynomial Filter Part63 Part46f GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem critical_collar_actual : CriticalCollarBound K := by
  obtain ⟨C, _, hc⟩ := unequal_collar_terms (K:=K)
  exact ⟨C,hc⟩

set_option maxHeartbeats 4000000 in
theorem uniform_limit_of_inner_box
    (axisOne : GoldbachAxisOneInner K) (axisTwo : GoldbachAxisTwoInner K)
    (low : ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree = n →
      ∀ d e : ℕ, 100*d ≤ 11*n → 100*e ≤ 11*n →
        |goldbachCofactorCell n H d e / (qK K:ℝ)^(n-1)| * (n:ℝ)^5 ≤ 1) :
    UniformLimit K :=
  uniform_limit_of_signed_boxes (goldbach_signed_box_of_inner axisOne axisTwo low)
    critical_collar_actual

set_option maxHeartbeats 4000000 in
theorem uniform_limit_of_reflected_axis_and_low
    (axisTwo : GoldbachAxisTwoInner K)
    (low : ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree = n →
      ∀ d e : ℕ, 100*d ≤ 11*n → 100*e ≤ 11*n →
        |goldbachCofactorCell n H d e / (qK K:ℝ)^(n-1)| * (n:ℝ)^5 ≤ 1) :
    UniformLimit K :=
  uniform_limit_of_inner_box (goldbach_axisOneInner K) axisTwo low

end
end SuperPolyChar2.Part64

end Part64ActualAssembly

-- Adapted for this bundle from SuperPolyChar2.Part64StrongGoldbach. See entry for licenses and changes.
section Part64StrongGoldbach
namespace SuperPolyChar2.Part64

set_option maxHeartbeats 4000000 in
theorem even_strong_goldbach_asymptotic (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    UniformLimit K :=
  uniform_limit_of_reflected_axis_and_low (goldbach_axis_two_inner_actual K)
    (goldbachLow_cell_power (K:=K) 5)

end SuperPolyChar2.Part64

set_option maxHeartbeats 4000000 in
theorem strong_goldbach_f2t :
    ∃ N₀ : ℕ, ∀ F : Polynomial (ZMod 2), N₀ ≤ F.natDegree →
      (Polynomial.X ^ 2 + Polynomial.X) ∣ F →
      ∃ P Q : Polynomial (ZMod 2), Irreducible P ∧ Irreducible Q ∧
        P.natDegree = F.natDegree ∧ Q.natDegree < F.natDegree ∧ F = P + Q :=
  SuperPolyChar2.Part64.strong_goldbach_f2t_of_uniformLimit
    (SuperPolyChar2.Part64.even_strong_goldbach_asymptotic (ZMod 2))

end Part64StrongGoldbach

