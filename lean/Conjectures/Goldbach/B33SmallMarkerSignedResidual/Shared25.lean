import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared12
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared13
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared14
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared22
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared24
import Mathlib

section

namespace B33SuperlogScale
open Filter Real
noncomputable section

theorem log_cost_le_power {Z Y A ε : ℝ} (hZ : 0 < Z) (hε : 0 < ε)
    (ht : 1 ≤ Real.log Z) (hA : A/ε ≤ Real.log Z)
    (hY : Real.exp ((Real.log Z)^12) ≤ Y) : Z^A ≤ Y^ε := by
  have ht0 : 0 ≤ Real.log Z := by linarith
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hlog : (Real.log Z)^12 ≤ Real.log Y := by
    have hh := Real.log_le_log (Real.exp_pos _) hY
    simpa only [Real.log_exp] using hh
  have hA' : A ≤ ε*Real.log Z := by
    have hh := (div_le_iff₀ hε).mp hA
    nlinarith
  have hp : (Real.log Z)^2 ≤ (Real.log Z)^12 := pow_le_pow_right₀ ht (by norm_num)
  rw [Real.rpow_def_of_pos hZ,Real.rpow_def_of_pos hY0]
  apply Real.exp_le_exp.mpr
  calc
    Real.log Z*A ≤ ε*(Real.log Z)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hA' ht0]
    _ ≤ ε*(Real.log Z)^12 := mul_le_mul_of_nonneg_left hp hε.le
    _ ≤ Real.log Y*ε := by nlinarith [mul_le_mul_of_nonneg_left hlog hε.le]

theorem eventually_log_cost (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ Y : ℝ,
      Real.exp ((Real.log Z)^12) ≤ Y → Z^A ≤ Y^ε := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (A/ε)),
    eventually_gt_atTop (0 : ℝ)] with Z hlog hZ
  intro Y hY
  exact log_cost_le_power hZ hε ((le_max_left _ _).trans hlog)
    ((le_max_right _ _).trans hlog) hY

theorem eventually_log_cost_comp {α : Type*} {l : Filter α} (F : α → ℝ)
    (hF : Tendsto F l atTop) (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ Y : ℝ,
      Real.exp ((Real.log (F n))^12) ≤ Y → (F n)^A ≤ Y^ε :=
  hF.eventually (eventually_log_cost A ε hε)

theorem eventually_constant_log_cost_comp {α : Type*} {l : Filter α} (F : α → ℝ)
    (hF : Tendsto F l atTop) (K A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ Y : ℝ,
      Real.exp ((Real.log (F n))^12) ≤ Y → K*(F n)^A ≤ Y^ε := by
  filter_upwards [eventually_log_cost_comp F hF (A+1) ε hε,
    hF.eventually_ge_atTop K,hF.eventually_gt_atTop 0] with n hpow hK hFn
  intro Y hY
  calc
    _ ≤ (F n)*(F n)^A := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hFn.le _)
    _ = (F n)^(A+1) := by rw [Real.rpow_add hFn,Real.rpow_one]; ring
    _ ≤ _ := hpow Y hY

theorem log_scale_tendsto (c : ℝ) : Tendsto (fun n : ℕ => c+Real.log n) atTop atTop :=
  tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem eventually_nat_log_cost (c K A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ Y : ℝ,
      Real.exp ((Real.log (c+Real.log n))^12) ≤ Y →
      K*(c+Real.log n)^A ≤ Y^ε :=
  eventually_constant_log_cost_comp _ (log_scale_tendsto c) K A ε hε

end
end B33SuperlogScale

end

section

namespace B33SmoothRankinBudget
open Filter Real B33SmoothRankin
noncomputable section

def L (N : ℕ) : ℝ := 2+Real.log N
def t (N : ℕ) : ℝ := Real.log (L N)
def smallCut (N : ℕ) : ℕ := ⌊(N : ℝ)^(1/16 : ℝ)⌋₊
def smoothCut (N : ℕ) : ℕ := ⌈2*Real.exp ((t N)^12)⌉₊

theorem eventual_exponent (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in atTop, ∀ u d : ℝ,
      (x-2)/32 ≤ u → 2 ≤ d → d ≤ 2*(Real.log x)^12 →
      -u/d+4*Real.exp 1*(1+d) ≤ -A*Real.log x := by
  have h12 := (Real.isLittleO_pow_exp_atTop (n := 12)).const_mul_left (256*Real.exp 1)
  have h24 := (Real.isLittleO_pow_exp_atTop (n := 24)).const_mul_left (512*Real.exp 1)
  have h13 := (Real.isLittleO_pow_exp_atTop (n := 13)).const_mul_left (64*A)
  have h0 := (Real.isLittleO_pow_exp_atTop (n := 0)).const_mul_left 2
  have hpoly : (fun z : ℝ => 64*z^12*(4*Real.exp 1*(1+2*z^12)+A*z)+2) =o[atTop] Real.exp := by
    apply (((h12.add h24).add h13).add h0).congr_left
    intro z
    ring
  filter_upwards [Real.tendsto_log_atTop.eventually (hpoly.bound (by norm_num : (0 : ℝ) < 1)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0 : ℝ)] with x hb ht hx
  intro u d hu hd hdup
  let z := Real.log x
  have hz : 1 ≤ z := ht
  have hz0 : 0 ≤ z := by linarith
  have hd0 : 0 < d := by linarith
  have hbound : 64*z^12*(4*Real.exp 1*(1+2*z^12)+A*z)+2 ≤ x := by
    calc
      _ ≤ |64*z^12*(4*Real.exp 1*(1+2*z^12)+A*z)+2| := le_abs_self _
      _ ≤ Real.exp (Real.log x) := by
        simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul] using hb
      _ = x := Real.exp_log hx
  have hp0 : 0 ≤ 4*Real.exp 1*(1+d)+A*z := by positivity
  have hp : 4*Real.exp 1*(1+d)+A*z ≤ 4*Real.exp 1*(1+2*z^12)+A*z := by
    nlinarith [Real.exp_pos 1]
  have hm : d*(4*Real.exp 1*(1+d)+A*z) ≤ (x-2)/32 := by
    calc
      _ ≤ (2*z^12)*(4*Real.exp 1*(1+2*z^12)+A*z) :=
        mul_le_mul hdup hp hp0 (by positivity)
      _ ≤ _ := by nlinarith only [hbound]
  have hquot : 4*Real.exp 1*(1+d)+A*z ≤ u/d :=
    (le_div_iff₀ hd0).mpr (by nlinarith only [hm,hu])
  change -u/d+4*Real.exp 1*(1+d) ≤ -A*z
  rw [neg_div]
  linarith only [hquot]

theorem eventual_smooth_tail (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in atTop, ∀ U D B : ℕ,
      (N : ℝ)^(1/32 : ℝ) ≤ U → 2 ≤ Real.log D →
      Real.log D ≤ 2*(t N)^12 → smoothTail U B D ≤ (L N)^(-A) := by
  have hL := B33SuperlogScale.log_scale_tendsto 2
  filter_upwards [hL.eventually (eventual_exponent A hA),eventually_ge_atTop (2 : ℕ)] with N hbudget hN
  intro U D B hU hD hDup
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL0 : 0 < L N := by dsimp [L]; linarith [Real.log_natCast_nonneg N]
  have hU0 : (0 : ℝ) < U := (Real.rpow_pos_of_pos hN0 _).trans_le hU
  have hUnat : 0 < U := by exact_mod_cast hU0
  have hlogU : Real.log N/32 ≤ Real.log U := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hU
    rw [Real.log_rpow hN0] at hh
    linarith
  have hexp := hbudget (Real.log U) (Real.log D) (by linarith only [hlogU]) hD hDup
  calc
    _ ≤ Real.exp (-Real.log U/Real.log D+4*Real.exp 1*(1+Real.log D)) :=
      smooth_tail_bound U B D hUnat hD
    _ ≤ Real.exp (-A*Real.log (L N)) := Real.exp_le_exp.mpr hexp
    _ = _ := by rw [Real.rpow_def_of_pos hL0]; congr 1; ring

theorem eventual_cutoff_geometry :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)^(1/32 : ℝ) ≤ smallCut N ∧
      2 ≤ Real.log (smoothCut N) ∧ Real.log (smoothCut N) ≤ 2*(t N)^12 := by
  have hNt := (Real.tendsto_log_atTop.comp (B33SuperlogScale.log_scale_tendsto 2)).eventually_ge_atTop 2
  have hNp := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/32)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hNt,hNp,eventually_ge_atTop (1 : ℕ)] with N ht hpow hN
  change (2 : ℝ) ≤ (N : ℝ)^(1/32 : ℝ) at hpow
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht' : 2 ≤ t N := ht
  have ht0 : 0 ≤ t N := by linarith
  have ht12 : 2 ≤ (t N)^12 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht' 12
    norm_num at hp
    linarith
  have hidentity : (N : ℝ)^(1/16 : ℝ)=((N : ℝ)^(1/32 : ℝ))^2 := by
    rw [←Real.rpow_mul_natCast hN0.le]
    norm_num
  have hsmall : (N : ℝ)^(1/32 : ℝ) ≤ smallCut N := by
    have hh := Nat.lt_floor_add_one ((N : ℝ)^(1/16 : ℝ))
    change (N : ℝ)^(1/32 : ℝ) ≤ (⌊(N : ℝ)^(1/16 : ℝ)⌋₊ : ℝ)
    nlinarith [sq_nonneg ((N : ℝ)^(1/32 : ℝ)-1)]
  have hDlower : 2*Real.exp ((t N)^12) ≤ (smoothCut N : ℝ) := Nat.le_ceil _
  have hDupper : (smoothCut N : ℝ) < 2*Real.exp ((t N)^12)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hD0 : (0 : ℝ) < smoothCut N := (by positivity : 0 < 2*Real.exp ((t N)^12)).trans_le hDlower
  have hloglo : 2 ≤ Real.log (smoothCut N) := by
    have he : Real.exp 2 ≤ (smoothCut N : ℝ) := by
      calc
        _ ≤ Real.exp ((t N)^12) := Real.exp_le_exp.mpr ht12
        _ ≤ 2*Real.exp ((t N)^12) := by linarith [Real.exp_pos ((t N)^12)]
        _ ≤ _ := hDlower
    have hh := Real.log_le_log (Real.exp_pos 2) he
    simpa only [Real.log_exp] using hh
  have hloghi : Real.log (smoothCut N) ≤ 2*(t N)^12 := by
    have he1 : 1 ≤ Real.exp ((t N)^12) := by
      simpa using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ (t N)^12 by positivity)
    have h3 : (smoothCut N : ℝ) ≤ 3*Real.exp ((t N)^12) := by linarith
    have hh := Real.log_le_log hD0 h3
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (Real.exp_ne_zero _),Real.log_exp] at hh
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  exact ⟨hsmall,hloglo,hloghi⟩

theorem smooth_tail_arbitrary_log_saving (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in atTop, ∀ B : ℕ,
      smoothTail (smallCut N) B (smoothCut N) ≤ (L N)^(-A) := by
  filter_upwards [eventual_smooth_tail A hA,eventual_cutoff_geometry] with N hb hg
  intro B
  exact hb (smallCut N) (smoothCut N) B hg.1 hg.2.1 hg.2.2

theorem smooth_tail_original_log_saving (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in atTop, ∀ B : ℕ,
      smoothTail (smallCut N) B (smoothCut N) ≤ (1+Real.log N)^(-A) := by
  filter_upwards [smooth_tail_arbitrary_log_saving A hA] with N hb
  intro B
  apply (hb B).trans
  apply Real.rpow_le_rpow_of_nonpos
  · linarith [Real.log_natCast_nonneg N]
  · dsimp [L]; linarith
  · linarith

theorem eventual_smooth_cut_le_small :
    ∀ᶠ N : ℕ in atTop, smoothCut N ≤ smallCut N := by
  have he := (B33SuperlogScale.log_scale_tendsto 2).eventually
    (eventual_exponent 0 (by norm_num))
  filter_upwards [he,eventual_cutoff_geometry,eventually_ge_atTop (2 : ℕ)] with N hbudget hg hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hU0 : (0 : ℝ) < smallCut N := (Real.rpow_pos_of_pos hN0 _).trans_le hg.1
  have hD0 : (0 : ℝ) < smoothCut N :=
    (by positivity : 0 < 2*Real.exp ((t N)^12)).trans_le (Nat.le_ceil _)
  have hlogU : Real.log N/32 ≤ Real.log (smallCut N) := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hg.1
    rw [Real.log_rpow hN0] at hh
    linarith
  have hh := hbudget (Real.log (smallCut N)) (Real.log (smoothCut N))
    (by linarith only [hlogU]) hg.2.1 hg.2.2
  rw [neg_div] at hh
  simp only [zero_mul,neg_zero] at hh
  have hφ : 1 ≤ Real.exp (1 : ℝ) := by
    simpa using Real.exp_le_exp.mpr (by norm_num : (0 : ℝ) ≤ 1)
  have hc : 1 ≤ 4*Real.exp 1*(1+Real.log (smoothCut N)) := by
    have hp := mul_le_mul_of_nonneg_right hφ
      (show 0 ≤ 1+Real.log (smoothCut N) by linarith [hg.2.1])
    nlinarith [hg.2.1]
  have hdpos : 0 < Real.log (smoothCut N) := by linarith [hg.2.1]
  have hquot : 1 ≤ Real.log (smallCut N)/Real.log (smoothCut N) := by linarith
  have hlog := (le_div_iff₀ hdpos).mp hquot
  have hpow := Real.exp_le_exp.mpr (show Real.log (smoothCut N) ≤ Real.log (smallCut N) by simpa using hlog)
  rw [Real.exp_log hD0,Real.exp_log hU0] at hpow
  exact_mod_cast hpow

end
end B33SmoothRankinBudget

end

section

namespace B33RankinOriginalN

open Finset Filter Real B33RankinSmoothSource B33RankinSmoothGeometry
open B33RankinGeometrySource B33SmoothRankin B33BoundaryAssemble B33DivisorMoment
open B33FrozenData
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def cofactorMax (n : ℕ) : ℕ := ⌊(n:ℝ)^(7/16+15/4096:ℝ)⌋₊

private theorem finite_log_envelope (a : ℕ) {N L H T E : ℝ}
    (hN : 0 ≤ N) (hL : 2 ≤ L) (hH : 0 ≤ H) (hHL : H ≤ L) (hT : 0 ≤ T)
    (hTs : T ≤ 1/(L^(a+40))^2) (hEs : E ≤ N/(L^(a+40))^2) :
    L^2*sqrt ((N*H*T+E)*(N*H^63))+
      2*N*L^5*sqrt (H^16*(H*T)) ≤ N/L^a := by
  have hL₀ : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  let V := L^(a+40)
  have hV : 0 < V := by dsimp only [V]; positivity
  have hH63 : H^63 ≤ L^63 := pow_le_pow_left₀ hH hHL 63
  have hH17 : H^17 ≤ L^18 :=
    (pow_le_pow_left₀ hH hHL 17).trans (pow_le_pow_right₀ hL₁ (by decide))
  have hs : N*H*T+E ≤ 2*N*L/V^2 := by
    have ht : N*H*T ≤ N*L/V^2 := calc
      _ ≤ N*L*(1/V^2) := mul_le_mul (mul_le_mul_of_nonneg_left hHL hN) hTs hT
        (mul_nonneg hN hL₀.le)
      _ = _ := by ring
    have he : E ≤ N*L/V^2 := hEs.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hN hL₁) (sq_nonneg V))
    exact (add_le_add ht he).trans_eq (by ring)
  have hGinside : (N*H*T+E)*(N*H^63) ≤ 2*(N*L^32/V)^2 := by
    calc
      _ ≤ (2*N*L/V^2)*(N*L^63) := mul_le_mul hs
        (mul_le_mul_of_nonneg_left hH63 hN) (mul_nonneg hN (pow_nonneg hH _)) (by positivity)
      _ = _ := by ring
  have hGsqrt : sqrt ((N*H*T+E)*(N*H^63)) ≤ 2*(N*L^32/V) := by
    apply sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [hGinside,sq_nonneg (N*L^32/V)]
  have hG : L^2*sqrt ((N*H*T+E)*(N*H^63)) ≤ N/(2*L^a) := calc
    _ ≤ L^2*(2*(N*L^32/V)) := mul_le_mul_of_nonneg_left hGsqrt (sq_nonneg L)
    _ = 2*N*L^34/V := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ hV (by positivity)).mpr
      have h6 : 4 ≤ L^6 := (by norm_num : (4:ℝ) ≤ 2^6).trans
        (pow_le_pow_left₀ (by norm_num) hL 6)
      have hpow : V=L^a*L^34*L^6 := by dsimp only [V]; rw [pow_add]; ring
      calc
        (2*N*L^34)*(2*L^a) = (N*L^a*L^34)*4 := by ring
        _ ≤ (N*L^a*L^34)*L^6 := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = N*V := by rw [hpow]; ring
  have hPinside : H^16*(H*T) ≤ (L^9/V)^2 := calc
    _ = H^17*T := by ring
    _ ≤ L^18*(1/V^2) := mul_le_mul hH17 hTs hT (by positivity)
    _ = _ := by ring
  have hPsqrt : sqrt (H^16*(H*T)) ≤ L^9/V := sqrt_le_iff.mpr ⟨by positivity,hPinside⟩
  have hP : 2*N*L^5*sqrt (H^16*(H*T)) ≤ N/(2*L^a) := calc
    _ ≤ 2*N*L^5*(L^9/V) := mul_le_mul_of_nonneg_left hPsqrt (by positivity)
    _ = 2*N*L^14/V := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ hV (by positivity)).mpr
      have h26 : 4 ≤ L^26 := (by norm_num : (4:ℝ) ≤ 2^26).trans
        (pow_le_pow_left₀ (by norm_num) hL 26)
      have hpow : V=L^a*L^14*L^26 := by dsimp only [V]; rw [pow_add]; ring
      calc
        (2*N*L^14)*(2*L^a) = (N*L^a*L^14)*4 := by ring
        _ ≤ (N*L^a*L^14)*L^26 := mul_le_mul_of_nonneg_left h26 (by positivity)
        _ = N*V := by rw [hpow]; ring
  exact (add_le_add hG hP).trans_eq (by ring)

private theorem eventual_endpoint_error (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,(small n:ℝ)*(cofactorMax n:ℝ) ≤ (n:ℝ)/(L n^(a+40))^2 := by
  filter_upwards [B33LogPower.eventually_log_le_rpow (2*(a+40))
    (s:=497/4096) (c:=1) (by norm_num) (by norm_num),eventually_ge_atTop (1:ℕ)]
      with n hlog hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hE : (small n:ℝ)*(cofactorMax n:ℝ) ≤ (n:ℝ)^(3599/4096:ℝ) := by
    have hs : (small n:ℝ) ≤ (n:ℝ)^(7/16:ℝ) := Nat.floor_le (by positivity)
    have ha : (cofactorMax n:ℝ) ≤ (n:ℝ)^(7/16+15/4096:ℝ) := Nat.floor_le (by positivity)
    exact (mul_le_mul hs ha (by positivity) (by positivity)).trans_eq
      (by rw [←Real.rpow_add hn₀]; norm_num)
  apply (le_div_iff₀ (by positivity : 0 < (L n^(a+40))^2)).mpr
  have hlog' : (L n^(a+40))^2 ≤ (n:ℝ)^(497/4096:ℝ) := by
    simpa only [←pow_mul,mul_comm (a+40) 2,one_mul] using hlog
  exact (mul_le_mul hE hlog' (sq_nonneg _) (by positivity)).trans_eq
    (by rw [←Real.rpow_add hn₀]; norm_num)

theorem original_rankin_log_saving (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (P : Finset ℕ) (mask : Mask),
      (∀ p ∈ P,0 < p) →
      onShell n (B33CenteredMixed.smallPrimes n) P (fun _ => 0) (fun _ => (n:ℤ)) mask →
      |centered n (B33CenteredMixed.smallPrimes n) P
        (badMask n (badDivisors (U n) (cofactorMax n) (B33SmoothRankinBudget.smoothCut n)) mask)| ≤
          (n:ℝ)/(L n)^a := by
  have hL2 : ∀ᶠ n : ℕ in atTop,2 ≤ L n := by
    have hh := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    filter_upwards [hh] with n hn
    change 1 ≤ Real.log (n:ℝ) at hn
    unfold L
    linarith only [hn]
  filter_upwards [B33SmoothRankinBudget.smooth_tail_original_log_saving
      ((2*(a+40):ℕ):ℝ) (by positivity),B33SmoothRankinBudget.eventual_smooth_cut_le_small,
    eventual_endpoint_error a,hL2,eventually_ge_atTop (1:ℕ)] with n ht hD hE hL hn
  intro P mask hp hMask
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hA : cofactorMax n ≤ n := Nat.floor_le_of_le
    (Real.rpow_le_self_of_one_le hn₁ (by norm_num))
  have hQ : small n ≤ n := Nat.floor_le_of_le
    (Real.rpow_le_self_of_one_le hn₁ (by norm_num))
  have hB := original_smooth_centered n (small n) (cofactorMax n)
    (B33SmoothRankinBudget.smoothCut n) hn (B33CenteredMixed.smallPrimes n) P mask
    (fun q hq => by
      have hs := B33FrozenGridReduction.small_specs hq
      exact mem_Ioc.mpr ⟨hs.1.pos,hs.2.2.1⟩) hQ hA hD
    (fun q hq => ⟨(B33FrozenGridReduction.small_specs hq).1,
      (B33FrozenGridReduction.small_specs hq).2.1⟩) hp hMask
  apply hB.trans
  apply finite_log_envelope a (Nat.cast_nonneg n) hL (real_harmonic_nonneg n)
    (harmonic_le_one_add_log n) (sum_nonneg (fun _ _ => by positivity)) _ hE
  have hh := ht n
  change smoothTail (U n) n (B33SmoothRankinBudget.smoothCut n) ≤
    (L n)^(-((2*(a+40):ℕ):ℝ)) at hh
  rw [Real.rpow_neg (by linarith : 0 ≤ L n),Real.rpow_natCast] at hh
  have hpow : (L n)^(2*(a+40))=((L n)^(a+40))^2 := by
    rw [show 2*(a+40)=(a+40)*2 by omega,pow_mul]
  rw [hpow] at hh
  simpa only [smoothTail,one_div] using hh

end
end B33RankinOriginalN

end

section

namespace B33HighRankinSupport

open Finset Filter Real B33SelectorMaskSource B33RankinOriginalN B33RankinSmoothGeometry
open B33RankinGeometrySource B33SmoothRankin B33MixedConductorForm B33FrozenData
open B33CenteredMixed B33FrozenGridReduction B33FrozenGridMasks
open scoped Classical
noncomputable section

def smoothPart (D a : ℕ) : ℕ :=
  (a.primeFactorsList.filter (fun p => p ∈ generatorPrimes D)).prod

theorem smooth_part_mem (D a : ℕ) :
    smoothPart D a ∈ Nat.factoredNumbers (generatorPrimes D) :=
  Nat.prod_mem_factoredNumbers _ _

theorem smooth_part_dvd (D a : ℕ) (ha : 0 < a) : smoothPart D a ∣ a := by
  have hsub : List.Sublist (a.primeFactorsList.filter (fun p => p ∈ generatorPrimes D)) a.primeFactorsList :=
    List.filter_sublist
  obtain ⟨k,hk⟩ := hsub.prod_dvd_prod
  refine ⟨k,?_⟩
  simpa only [smoothPart,Nat.prod_primeFactorsList ha.ne'] using hk

theorem high_cofactor_upper (n q e p u : ℕ) (hn : 1 ≤ n) (hp : p ∈ largePrimes n)
    (h : selectedMask n (mesh n) (highChoice n 70) q e p u) :
    common n e*u ≤ cofactorMax n := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hp₀ : 0 < p := (large_specs hp).1.pos
  have hchoice : highChoice n 70 p.log2 (common n e*u).log2 := h.2.2
  have hbase : (n:ℝ)^(9/16-1/256+1/4096:ℝ) < ((2^p.log2:ℕ):ℝ) :=
    lt_of_not_ge hchoice.2
  have hpp : ((2^p.log2:ℕ):ℝ) ≤ (p:ℝ) := by exact_mod_cast Nat.log2_self_le hp₀.ne'
  have hprod : (p:ℝ)*((common n e*u:ℕ):ℝ) < (n:ℝ) := by
    exact_mod_cast sharp_lt (grid_sharp h.1)
  have hpa : (n:ℝ)^(9/16-1/256+1/4096:ℝ)*((common n e*u:ℕ):ℝ) < n :=
    (mul_le_mul_of_nonneg_right (hbase.trans_le hpp).le (Nat.cast_nonneg _)).trans_lt hprod
  have hid : (n:ℝ)^(9/16-1/256+1/4096:ℝ)*(n:ℝ)^(7/16+15/4096:ℝ)=n := by
    rw [←Real.rpow_add hn₀]
    norm_num
  apply Nat.le_floor
  apply le_of_lt
  apply (mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hn₀ (9/16-1/256+1/4096:ℝ))).mp
  rwa [hid]

theorem smooth_bad_witness (n D a : ℕ) (ha : 0 < a) (hA : a ≤ cofactorMax n)
    (hU : U n < smoothPart D a) :
    divisorBad (badDivisors (U n) (cofactorMax n) D) a := by
  have hdiv := smooth_part_dvd D a ha
  exact ⟨smoothPart D a,mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨hU,(Nat.le_of_dvd ha hdiv).trans hA⟩,smooth_part_mem D a⟩,hdiv⟩

theorem high_good_smooth_part (n q e p u : ℕ) (hn : 1 ≤ n) (he : 0 < e)
    (hp : p ∈ largePrimes n)
    (hh : selectedMask n (mesh n) (highChoice n 70) q e p u)
    (hgood : ¬ divisorBad (badDivisors (U n) (cofactorMax n)
        (B33SmoothRankinBudget.smoothCut n)) (common n e*u)) :
    smoothPart (B33SmoothRankinBudget.smoothCut n) (common n e*u) ≤ U n := by
  by_contra hbad
  have hsharp := grid_sharp hh.1
  have hu : 0 < u := (Nat.zero_le _).trans_lt (mem_Ioc.mp hsharp.1).1
  have hg : 0 < common n e := Nat.gcd_pos_of_pos_right n he
  exact hgood (smooth_bad_witness n (B33SmoothRankinBudget.smoothCut n) (common n e*u)
    (Nat.mul_pos hg hu) (high_cofactor_upper n q e p u hn hp hh) (lt_of_not_ge hbad))

end
end B33HighRankinSupport

end

section

namespace B33ExceptionalPrimeDivisors

open Finset Real B33RankinGeometrySource B33MovingBoundaryMass
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def badPrimes (n D U : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun r => D<r ∧ r≤U)

theorem prime_factor_card (n : ℕ) (hn : 1 ≤ n) :
    (n.primeFactors.card:ℝ) ≤ 2*L n := by
  have hn₀ : 0 < n := by omega
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)) ≤ (n:ℝ) := by
    rw [←Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn₀ (Nat.prod_primeFactors_dvd n)
  have htwo : (2:ℝ)^n.primeFactors.card ≤ (n:ℝ) := by
    apply le_trans _ hprod
    simpa only [prod_const] using prod_le_prod₀ (s:=n.primeFactors)
      (f:=fun _ : ℕ => (2:ℝ)) (g:=fun p : ℕ => (p:ℝ))
      (fun _ _ => by positivity)
      (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
  have hlog := log_le_log (by positivity : (0:ℝ) < 2^n.primeFactors.card) htwo
  rw [log_pow] at hlog
  have h2 : (1/2:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hh := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n.primeFactors.card : (0:ℝ)≤_)
  unfold L
  linarith only [hlog,hh]

theorem bad_prime_positive (n D U r : ℕ) (hr : r ∈ badPrimes n D U) : 0 < r :=
  (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).pos

theorem bad_prime_card (n D U : ℕ) (hn : 1 ≤ n) :
    ((badPrimes n D U).card:ℝ) ≤ 2*L n := by
  exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (prime_factor_card n hn)

theorem bad_prime_reciprocal (n D U : ℕ) (hn : 1 ≤ n) (hD : 0 < D) :
    (∑ r ∈ badPrimes n D U,1/(r:ℝ)) ≤ 2*L n/(D:ℝ) := by
  calc
    _ ≤ ∑ _r ∈ badPrimes n D U,1/(D:ℝ) := by
      apply sum_le_sum
      intro r hr
      exact one_div_le_one_div_of_le (by exact_mod_cast hD)
        (by exact_mod_cast (mem_filter.mp hr).2.1.le)
    _ = ((badPrimes n D U).card:ℝ)/(D:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (bad_prime_card n D U hn) (Nat.cast_nonneg D)

theorem prime_coprime_bad {q n D U r : ℕ} (hq : q.Prime) (hUq : U < q)
    (hr : r ∈ badPrimes n D U) : q.Coprime r := by
  have hrP := Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
  apply (Nat.coprime_primes hq hrP).mpr
  have hrq : r < q := (mem_filter.mp hr).2.2.trans_lt hUq
  exact hrq.ne'

theorem bad_target_prime (n g D U a r : ℕ) (hn : 1 ≤ n) (hgN : g ∣ n)
    (hr : r.Prime) (hDr : D < r) (hrU : r ≤ U) (hra : r ∣ a)
    (hnot : ¬ r.Coprime (n/g)) : divisorBad (badPrimes n D U) a := by
  have hrdiv : r ∣ n/g := by
    by_contra hh
    exact hnot (hr.coprime_iff_not_dvd.mpr hh)
  have hrN : r ∣ n := hrdiv.trans (Nat.div_dvd_of_dvd hgN)
  exact ⟨r,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hrN,by omega⟩,hDr,hrU⟩,hra⟩

end
end B33ExceptionalPrimeDivisors

end

section

namespace B33AbsoluteTailScales

open Finset Filter Real B33DivisorMoment B33FrozenData
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def primeMesh (a n : ℕ) : ℕ := ⌈8*(L n)^(2*(a+40)+2)⌉₊

structure Scales (a n : ℕ) : Prop where
  hn : 1 ≤ n
  hL : 2 ≤ L n
  hU : 1 ≤ U n
  hH : 2 ≤ primeMesh a n
  hD : 0 < B33SmoothRankinBudget.smoothCut n
  collision : (L n)/(primeMesh a n:ℝ)+2/((B33SmoothRankinBudget.smoothCut n:ℝ)+1) ≤
    1/(L n^(a+40))^2
  edge : 1/((primeMesh a n-1:ℕ):ℝ) ≤ 1/(L n^(a+40))^2
  prime : 2*L n/(B33SmoothRankinBudget.smoothCut n:ℝ) ≤ 1/(L n^(a+40))^2
  endpoint : (small n:ℝ)*((U n)^2:ℕ) ≤ (n:ℝ)/(L n^(a+40))^2
  primeCard : 2*L n ≤ ((U n)^2:ℕ)

private theorem finite_scale_cost {L V H D : ℝ} (hL : 2 ≤ L) (hV : 1 ≤ V)
    (hH : 8*V^2*L^2 ≤ H) (hD : 16*V^2*L^2 ≤ D) :
    2 ≤ H ∧ 0 < D ∧
      L/H+2/(D+1) ≤ 1/V^2 ∧ 1/(H-1) ≤ 1/V^2 ∧ 2*L/D ≤ 1/V^2 ∧ 2*L ≤ D := by
  have hL₀ : 0 ≤ L := by linarith
  have hV₂ : 1 ≤ V^2 := by nlinarith only [hV,sq_nonneg (V-1)]
  have hL₂ : 4 ≤ L^2 := by nlinarith only [hL,sq_nonneg (L-2)]
  have hLP : L ≤ L^2 := by nlinarith only [hL,sq_nonneg (L-1)]
  have hP4 : 4*V^2 ≤ V^2*L^2 := by
    simpa only [mul_comm (V^2)] using mul_le_mul_of_nonneg_left hL₂ (sq_nonneg V)
  have hPL : L*V^2 ≤ V^2*L^2 := by
    simpa only [mul_comm (V^2)] using mul_le_mul_of_nonneg_left hLP (sq_nonneg V)
  have hPV : 0 ≤ L*V^2 := mul_nonneg hL₀ (sq_nonneg V)
  have hH32 : 32*V^2 ≤ H := by linarith only [hH,hP4]
  have hD64 : 64*V^2 ≤ D := by linarith only [hD,hP4]
  have hHL : 4*L*V^2 ≤ H := by nlinarith only [hH,hPL,hPV]
  have hDL : 4*L*V^2 ≤ D := by nlinarith only [hD,hPL,hPV]
  have hH₀ : 0 < H := by linarith only [hH32,hV₂]
  have hD₀ : 0 < D := by linarith only [hD64,hV₂]
  have hV₀ : 0 < V^2 := by linarith only [hV₂]
  have h1 : L/H ≤ 1/(4*V^2) := (div_le_div_iff₀ hH₀ (by positivity)).mpr
    (by nlinarith only [hHL])
  have h2 : 2/(D+1) ≤ 1/(4*V^2) :=
    (div_le_div_iff₀ (by linarith only [hD₀]) (by positivity)).mpr
      (by nlinarith only [hD64,hV₂])
  have hsum : L/H+2/(D+1) ≤ 1/V^2 := calc
    _ ≤ 1/(4*V^2)+1/(4*V^2) := add_le_add h1 h2
    _ = 1/(2*V^2) := by field_simp <;> norm_num
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hV₀ (by nlinarith only [hV₂])
  have hedge : 1/(H-1) ≤ 1/V^2 := div_le_div_of_nonneg_left (by norm_num) hV₀
    (by linarith only [hH32,hV₂])
  have hprime : 2*L/D ≤ 1/V^2 := (div_le_div_iff₀ hD₀ hV₀).mpr
    (by nlinarith only [hDL,hL₀,sq_nonneg V])
  have hDlarge : 2*L ≤ D := by
    have hh := mul_le_mul_of_nonneg_left hV₂ (show 0 ≤ 4*L by positivity)
    nlinarith only [hDL,hh,hL₀]
  exact ⟨by linarith only [hH32,hV₂],hD₀,hsum,hedge,hprime,hDlarge⟩

private theorem superlog_lower (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,16*(L n)^(2*(a+40)+2) ≤ (B33SmoothRankinBudget.smoothCut n:ℝ) := by
  filter_upwards [B33SuperlogScale.eventually_nat_log_cost 2 16
    ((2*(a+40)+2:ℕ):ℝ) 1 (by norm_num)] with n hc
  have hY : exp ((log (2+log n))^12) ≤ (B33SmoothRankinBudget.smoothCut n:ℝ) := by
    have hh := Nat.le_ceil (2*exp ((log (2+log n))^12))
    change exp ((log (2+log n))^12) ≤ (⌈2*exp ((log (2+log n))^12)⌉₊:ℝ)
    linarith only [hh,exp_pos ((log (2+log n))^12)]
  have hh := hc (B33SmoothRankinBudget.smoothCut n:ℝ) hY
  simp only [rpow_natCast,rpow_one] at hh
  have hL₀ : 0 ≤ L n := by unfold L; linarith [log_natCast_nonneg n]
  have hLL : L n ≤ 2+log n := by unfold L; linarith
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀ hLL (2*(a+40)+2))
    (by norm_num : (0:ℝ) ≤ 16)).trans hh

private theorem endpoint_budget (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,(small n:ℝ)*((U n)^2:ℕ) ≤ (n:ℝ)/(L n^(a+40))^2 := by
  filter_upwards [B33LogPower.eventually_log_le_rpow (2*(a+40))
    (s:=7/16) (c:=1) (by norm_num) (by norm_num),eventually_ge_atTop (1:ℕ)] with n hl hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L n := by unfold L; linarith [log_natCast_nonneg n]
  have hu := B33ScaleLoss.U_bound (n:=n)
  have hs : (small n:ℝ) ≤ (n:ℝ)^(7/16:ℝ) := Nat.floor_le (by positivity)
  have hU₂ : (((U n)^2:ℕ):ℝ) ≤ (n:ℝ)^(1/8:ℝ) := by
    push_cast
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2).trans_eq
      (by rw [←rpow_mul_natCast hn₀.le]; norm_num)
  have hE : (small n:ℝ)*((U n)^2:ℕ) ≤ (n:ℝ)^(9/16:ℝ) :=
    (mul_le_mul hs hU₂ (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [←rpow_add hn₀]; norm_num)
  have hlog : (L n^(a+40))^2 ≤ (n:ℝ)^(7/16:ℝ) := by
    have hpow : (L n)^(2*(a+40))=((L n)^(a+40))^2 := by
      rw [show 2*(a+40)=(a+40)*2 by omega,pow_mul]
    simpa only [hpow,one_mul] using hl
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (L n^(a+40))^2)).mpr
  exact (mul_le_mul hE hlog (sq_nonneg _) (by positivity)).trans_eq
    (by rw [←rpow_add hn₀]; norm_num)

theorem eventual_scales (a : ℕ) : ∀ᶠ n : ℕ in atTop,Scales a n := by
  have hL2 : ∀ᶠ n : ℕ in atTop,2 ≤ L n := by
    have hh := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    filter_upwards [hh] with n hn
    change 1 ≤ log (n:ℝ) at hn
    unfold L
    linarith only [hn]
  filter_upwards [superlog_lower a,endpoint_budget a,hL2,
    B33SmoothRankinBudget.eventual_smooth_cut_le_small,eventually_ge_atTop (1:ℕ)]
      with n hd he hl hDU hn
  let V := (L n)^(a+40)
  have hL₁ : 1 ≤ L n := by linarith only [hl]
  have hV : 1 ≤ V := one_le_pow₀ hL₁
  have hp : (L n)^(2*(a+40)+2)=V^2*(L n)^2 := by
    dsimp only [V]
    rw [pow_add,show 2*(a+40)=(a+40)*2 by omega,pow_mul]
  have hH := Nat.le_ceil (8*(L n)^(2*(a+40)+2))
  change 8*(L n)^(2*(a+40)+2) ≤ (primeMesh a n:ℝ) at hH
  rw [hp] at hd hH
  simp only [←mul_assoc] at hd hH
  have hb := finite_scale_cost hl hV hH hd
  have hHnat : 2 ≤ primeMesh a n := by exact_mod_cast hb.1
  have hDnat : 0 < B33SmoothRankinBudget.smoothCut n := by exact_mod_cast hb.2.1
  have hU : 1 ≤ U n := Nat.le_floor
    (one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num : (0:ℝ) ≤ 1/16))
  have hE : 1 ≤ primeMesh a n := by omega
  have hedge : 1/((primeMesh a n-1:ℕ):ℝ) ≤ 1/V^2 := by
    rw [Nat.cast_sub hE,Nat.cast_one]
    exact hb.2.2.2.1
  have hCard : 2*L n ≤ (((U n)^2:ℕ):ℝ) := by
    have hu₀ : (1:ℝ) ≤ U n := by exact_mod_cast hU
    have hD : (B33SmoothRankinBudget.smoothCut n:ℝ) ≤ U n := by exact_mod_cast hDU
    have hh : 2*L n ≤ (U n:ℝ) := hb.2.2.2.2.2.trans hD
    push_cast
    nlinarith only [hh,hu₀,sq_nonneg ((U n:ℝ)-1)]
  exact ⟨hn,hl,hU,hHnat,hDnat,hb.2.2.1,hedge,hb.2.2.2.2.1,he,hCard⟩

end
end B33AbsoluteTailScales

end

section

namespace B33ProductWindowShrink

open Finset B33MovingBoundaryGrid
open scoped Classical
noncomputable section

def lowerEdge (l H : ℕ) : Finset ℕ := Ioc l (l+l/(H-1))
def upperEdge (u H : ℕ) : Finset ℕ := Icc (u-u/H) u

def shrunk (l u rL rR b : ℕ) : Prop := l < rL*b ∧ rR*b ≤ u

theorem shrink_subset (l u rL rR r b : ℕ) (hrL : rL ≤ r) (hrR : r ≤ rR)
    (h : shrunk l u rL rR b) : r*b ∈ Ioc l u :=
  mem_Ioc.mpr ⟨h.1.trans_le (Nat.mul_le_mul_right b hrL),
    (Nat.mul_le_mul_right b hrR).trans h.2⟩

theorem shrink_loss (l u H rL rR r b : ℕ) (hH : 2 ≤ H)
    (hrL : rL ≤ r) (hrR : r ≤ rR) (hw : H*(rR-rL) ≤ r)
    (ha : r*b ∈ Ioc l u) (hnot : ¬ shrunk l u rL rR b) :
    r*b ∈ lowerEdge l H ∨ r*b ∈ upperEdge u H := by
  let a := r*b
  have hla : l < a := (mem_Ioc.mp ha).1
  have hau : a ≤ u := (mem_Ioc.mp ha).2
  have hLprod : rL*b ≤ a := Nat.mul_le_mul_right b hrL
  have hRprod : a ≤ rR*b := Nat.mul_le_mul_right b hrR
  have hdL : H*(a-rL*b) ≤ a := by
    have hdiff : r-rL ≤ rR-rL := Nat.sub_le_sub_right hrR rL
    have hh := Nat.mul_le_mul_right b
      ((Nat.mul_le_mul_left H hdiff).trans hw)
    simpa only [a,Nat.mul_sub_right_distrib,mul_assoc] using hh
  have hdR : H*(rR*b-a) ≤ a := by
    have hdiff : rR-r ≤ rR-rL := Nat.sub_le_sub_left hrL rR
    have hh := Nat.mul_le_mul_right b
      ((Nat.mul_le_mul_left H hdiff).trans hw)
    simpa only [a,Nat.mul_sub_right_distrib,mul_assoc] using hh
  by_cases hl : l < rL*b
  · right
    have hu : u < rR*b := lt_of_not_ge (fun hu => hnot ⟨hl,hu⟩)
    have hδ : H*(u-a) ≤ u :=
      ((Nat.mul_le_mul_left H (Nat.sub_le_sub_right hu.le a)).trans hdR).trans hau
    have hH₀ : 0 < H := by omega
    have hdiv : u-a ≤ u/H := (Nat.le_div_iff_mul_le hH₀).mpr (by simpa only [mul_comm] using hδ)
    exact mem_Icc.mpr ⟨by dsimp only [a] at *; omega,hau⟩
  · left
    have hlL : rL*b ≤ l := Nat.le_of_not_gt hl
    have hδ : H*(a-l) ≤ a := (Nat.mul_le_mul_left H
      (Nat.sub_le_sub_left hlL a)).trans hdL
    have hH₀ : 0 < H-1 := by omega
    have hstep : H=(H-1)+1 := by omega
    have hm : (H-1)*(a-l) ≤ l := by
      have heq : H*(a-l)=(H-1)*(a-l)+(a-l) :=
        (congrArg (fun z : ℕ => z*(a-l)) hstep).trans (by ring)
      rw [heq] at hδ
      have hasub : a-l+l=a := Nat.sub_add_cancel hla.le
      omega
    have hdiv : a-l ≤ l/(H-1) :=
      (Nat.le_div_iff_mul_le hH₀).mpr (by simpa only [mul_comm] using hm)
    exact mem_Ioc.mpr ⟨hla,by dsimp only [a] at *; omega⟩

theorem actual_cell_shrink_loss (l u T H r b : ℕ) (hH : 2 ≤ H) (hTr : T ≤ r)
    (ha : r*b ∈ Ioc l u)
    (hnot : ¬ shrunk l u (left T H (cell T H r)) (right T H (cell T H r)) b) :
    r*b ∈ lowerEdge l H ∨ r*b ∈ upperEdge u H := by
  exact shrink_loss l u H _ _ r b hH (anchors T H r).1 (anchors T H r).2
    (anchor_width hTr) ha hnot

end
end B33ProductWindowShrink

end

section

namespace B33OriginalProductWindow

open Finset B33FineAtCommonRectangle B33FrozenData B33ProductWindowShrink
open B33OriginalCofactorInterval
open scoped Classical
noncomputable section

theorem cofactor_box_scaled (n g H j k u : ℕ) (hg : 0 < g) :
    u ∈ cofactorBox n g H j k ↔ g*u ∈ cofactorBox n 1 H j k := by
  have hl : B2 n/g < u ↔ B2 n < g*u := by
    rw [Nat.div_lt_iff_lt_mul hg,mul_comm u g]
  have hu : u ≤ B3 n/g ↔ g*u ≤ B3 n := by
    rw [Nat.le_div_iff_mul_le hg,mul_comm u g]
  simp only [cofactorBox,mem_filter,mem_Ioc,Nat.div_one,one_mul,hl,hu]

theorem original_interval_bounds (n H j k : ℕ) (hne : (cofactorBox n 1 H j k).Nonempty) :
    ∃ l u : ℕ,B2 n ≤ l ∧ u ≤ B3 n ∧ l < u ∧ cofactorBox n 1 H j k=Ioc l u := by
  obtain ⟨l,Len,hbox⟩ := cofactor_box_interval n 1 H j k (by norm_num)
  have hLen : 0 < Len := by
    by_contra hn
    have hL : Len=0 := by omega
    rw [hL,add_zero,Ioc_self] at hbox
    rw [hbox] at hne
    simpa using hne
  have hlo : l+1 ∈ cofactorBox n 1 H j k := by
    rw [hbox]
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hup : l+Len ∈ cofactorBox n 1 H j k := by
    rw [hbox]
    exact mem_Ioc.mpr ⟨by omega,le_rfl⟩
  have hlB := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hlo).1).1
  have huB := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hup).1).1
  simp only [Nat.div_one] at hlB huB
  exact ⟨l,l+Len,by omega,huB.2,by omega,hbox⟩

def longInterval (l u g rL rR : ℕ) : Finset ℕ := Ioc (l/(rL*g)) (u/(rR*g))

theorem long_interval_iff (l u g rL rR v : ℕ) (hg : 0 < g) (hrL : 0 < rL) (hrR : 0 < rR) :
    v ∈ longInterval l u g rL rR ↔ shrunk l u rL rR (g*v) := by
  simp only [longInterval,mem_Ioc,shrunk]
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hrL hg),Nat.le_div_iff_mul_le (Nat.mul_pos hrR hg)]
  simp only [mul_assoc,mul_comm v,mul_left_comm v]

theorem shrunk_in_original_box (n g H j k l u rL rR r v : ℕ) (hg : 0 < g)
    (hbox : cofactorBox n 1 H j k=Ioc l u) (hrL : 0 < rL) (hrR : 0 < rR)
    (hr₀ : rL ≤ r) (hr₁ : r ≤ rR) (hv : v ∈ longInterval l u g rL rR) :
    r*v ∈ cofactorBox n g H j k := by
  rw [cofactor_box_scaled n g H j k (r*v) hg,hbox]
  have h := shrink_subset l u rL rR r (g*v) hr₀ hr₁
    ((long_interval_iff l u g rL rR v hg hrL hrR).mp hv)
  simpa only [mul_left_comm g r] using h

theorem original_box_shrink_loss (n g H j k l u F rL rR r v : ℕ)
    (hg : 0 < g) (hbox : cofactorBox n 1 H j k=Ioc l u)
    (hF : 2 ≤ F) (hrL : 0 < rL) (hrR : 0 < rR) (hr₀ : rL ≤ r) (hr₁ : r ≤ rR)
    (hw : F*(rR-rL) ≤ r) (ha : r*v ∈ cofactorBox n g H j k)
    (hv : v ∉ longInterval l u g rL rR) :
    g*(r*v) ∈ lowerEdge l F ∨ g*(r*v) ∈ upperEdge u F := by
  have hactual : r*(g*v) ∈ Ioc l u := by
    rw [cofactor_box_scaled n g H j k (r*v) hg,hbox] at ha
    simpa only [mul_left_comm g r] using ha
  have hnot : ¬ shrunk l u rL rR (g*v) :=
    fun h => hv ((long_interval_iff l u g rL rR v hg hrL hrR).mpr h)
  simpa only [mul_left_comm g r] using shrink_loss l u F rL rR r (g*v) hF hr₀ hr₁ hw hactual hnot

end
end B33OriginalProductWindow

end

section

namespace B33ProductBoundaryMass

open Finset B33ProductWindowShrink
open scoped Classical
noncomputable section

theorem lower_reciprocal (l H : ℕ) (hl : 0 < l) :
    (∑ a ∈ lowerEdge l H,1/(a:ℝ)) ≤ 1/((H-1:ℕ):ℝ) := by
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  calc
    _ ≤ ∑ _a ∈ lowerEdge l H,1/(l:ℝ) := sum_le_sum (fun a ha =>
      one_div_le_one_div_of_le hlR (by exact_mod_cast (mem_Ioc.mp ha).1.le))
    _ = ((l/(H-1):ℕ):ℝ)/(l:ℝ) := by
      simp only [lowerEdge,sum_const,nsmul_eq_mul,mul_one_div,Nat.card_Ioc,Nat.add_sub_cancel_left]
    _ ≤ ((l:ℝ)/((H-1:ℕ):ℝ))/(l:ℝ) := div_le_div_of_nonneg_right Nat.cast_div_le hlR.le
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [show (l:ℝ)*((H-1:ℕ):ℝ)⁻¹*(l:ℝ)⁻¹=
        ((l:ℝ)*(l:ℝ)⁻¹)*((H-1:ℕ):ℝ)⁻¹ by ring,mul_inv_cancel₀ hlR.ne',one_mul]

theorem upper_reciprocal (u H : ℕ) (hu : 0 < u) (hH : 2 ≤ H) :
    (∑ a ∈ upperEdge u H,1/(a:ℝ)) ≤ 2/(H:ℝ)+2/(u:ℝ) := by
  have huR : (0:ℝ) < u := by exact_mod_cast hu
  have hHR : (0:ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hd : 2*(u/H) ≤ u := (Nat.mul_le_mul_right (u/H) hH).trans (Nat.mul_div_le u H)
  have hdu := Nat.div_le_self u H
  have hsub := Nat.sub_add_cancel hdu
  have hhalf : u ≤ 2*(u-u/H) := by omega
  have hr (a : ℕ) (ha : a ∈ upperEdge u H) : 1/(a:ℝ) ≤ 2/(u:ℝ) := by
    have haa : u ≤ 2*a := hhalf.trans (Nat.mul_le_mul_left 2 (mem_Icc.mp ha).1)
    have haaR : (u:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast haa
    exact (one_div_le_one_div_of_le (by positivity : (0:ℝ) < (u:ℝ)/2)
      (by linarith only [haaR])).trans_eq (by field_simp)
  have hc : ((upperEdge u H).card:ℝ) ≤ (u:ℝ)/(H:ℝ)+1 := by
    have hcard : (upperEdge u H).card=u/H+1 := by
      simp only [upperEdge,Nat.card_Icc]
      omega
    rw [hcard,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.cast_div_le (α:=ℝ) (m:=u) (n:=H)) le_rfl
  calc
    _ ≤ ∑ _a ∈ upperEdge u H,2/(u:ℝ) := sum_le_sum hr
    _ = ((upperEdge u H).card:ℝ)*(2/(u:ℝ)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((u:ℝ)/(H:ℝ)+1)*(2/(u:ℝ)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp <;> ring

def boundarySet {ι : Type*} (N : ℕ) (I : Finset ι) (l u : ι → ℕ) (H : ℕ) : Finset ℕ :=
  (I.biUnion (fun i => lowerEdge (l i) H ∪ upperEdge (u i) H)) ∩ Ioc 0 N

theorem boundary_card {ι : Type*} (N : ℕ) (I : Finset ι) (l u : ι → ℕ) (H : ℕ) :
    (boundarySet N I l u H).card ≤ N := by
  exact (card_le_card inter_subset_right).trans_eq (by simp only [Nat.card_Ioc,Nat.sub_zero])

theorem boundary_reciprocal {ι : Type*} (N : ℕ) (I : Finset ι) (l u : ι → ℕ) (H : ℕ)
    (hH : 2 ≤ H) (hl : ∀ i ∈ I,0 < l i) (hu : ∀ i ∈ I,0 < u i) :
    (∑ a ∈ boundarySet N I l u H,1/(a:ℝ)) ≤
      ∑ i ∈ I,(1/((H-1:ℕ):ℝ)+2/(H:ℝ)+2/(u i:ℝ)) := by
  let S := boundarySet N I l u H
  calc
    _ ≤ ∑ a ∈ S,∑ i ∈ I,
        ((if a ∈ lowerEdge (l i) H then 1/(a:ℝ) else 0)+
          (if a ∈ upperEdge (u i) H then 1/(a:ℝ) else 0)) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨i,hi,haedge⟩ := mem_biUnion.mp (mem_inter.mp ha).1
      have hs := single_le_sum (s:=I)
        (f:=fun i => (if a ∈ lowerEdge (l i) H then 1/(a:ℝ) else 0)+
          (if a ∈ upperEdge (u i) H then 1/(a:ℝ) else 0))
        (fun _ _ => add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)) hi
      apply le_trans _ hs
      rcases mem_union.mp haedge with hleft | hright
      · rw [if_pos hleft]
        exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · rw [if_pos hright]
        exact le_add_of_nonneg_left (by split_ifs <;> positivity)
    _ = ∑ i ∈ I,((∑ a ∈ S.filter (fun a => a ∈ lowerEdge (l i) H),1/(a:ℝ))+
        (∑ a ∈ S.filter (fun a => a ∈ upperEdge (u i) H),1/(a:ℝ))) := by
      rw [sum_comm]
      simp only [sum_filter,sum_add_distrib]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      apply (add_le_add
        ((sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
          (fun _ _ _ => by positivity)).trans (lower_reciprocal (l i) H (hl i hi)))
        ((sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
          (fun _ _ _ => by positivity)).trans (upper_reciprocal (u i) H (hu i hi) hH))).trans_eq
      ring

end
end B33ProductBoundaryMass

end

section

namespace B33OriginalThinBoundary

open Finset B33FrozenData B33FrozenRectangles B33FrozenGridReduction B33FineAtCommonRectangle
open B33OriginalProductWindow B33ProductBoundaryMass B33ProductWindowShrink
open B33RankinOriginalN B33RankinGeometrySource
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def WindowSpec (n j k : ℕ) (w : ℕ×ℕ) : Prop :=
  B2 n ≤ w.1 ∧ w.2 ≤ B3 n ∧ w.1 < w.2 ∧ cofactorBox n 1 (mesh n) j k=Ioc w.1 w.2

private theorem window_exists (n j k : ℕ) (hne : (cofactorBox n 1 (mesh n) j k).Nonempty) :
    ∃ w : ℕ×ℕ,WindowSpec n j k w := by
  obtain ⟨l,u,hl,hu,hlu,hbox⟩ := original_interval_bounds n (mesh n) j k hne
  exact ⟨(l,u),hl,hu,hlu,hbox⟩

def endpoints (n : ℕ) (z : ℕ×ℕ) : ℕ×ℕ :=
  if h : (cofactorBox n 1 (mesh n) z.1 z.2).Nonempty then Classical.choose (window_exists n z.1 z.2 h)
  else (B2 n,B2 n)

def activeBoxes (n : ℕ) : Finset (ℕ×ℕ) :=
  ((dyadicRange n) ×ˢ range (4*mesh n)).filter
    (fun z => (cofactorBox n 1 (mesh n) z.1 z.2).Nonempty)

def fineMesh (n : ℕ) : ℕ := B33AbsoluteTailScales.primeMesh 100 n

def thinDivisors (n : ℕ) : Finset ℕ := boundarySet (cofactorMax n) (activeBoxes n)
  (fun z => (endpoints n z).1) (fun z => (endpoints n z).2) (fineMesh n)

theorem endpoint_specs (n : ℕ) (z : ℕ×ℕ) (hz : z ∈ activeBoxes n) :
    WindowSpec n z.1 z.2 (endpoints n z) := by
  have hne := (mem_filter.mp hz).2
  simpa only [endpoints,dif_pos hne] using Classical.choose_spec (window_exists n z.1 z.2 hne)

theorem active_boxes_card (n : ℕ) (hn : 1 ≤ n) : ((activeBoxes n).card:ℝ) ≤ 36*(L n)^71 := by
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hc : ((activeBoxes n).card:ℝ) ≤
      ((dyadicRange n).card:ℝ)*((range (4*mesh n)).card:ℝ) := by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans_eq (card_product _ _)
  exact hc.trans ((mul_le_mul (B33LowConductorSum.dyadic_count hn)
    (B33LowConductorSum.mesh_count n) (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring))

theorem thin_card (n : ℕ) : (thinDivisors n).card ≤ cofactorMax n := boundary_card _ _ _ _ _

theorem thin_positive (n d : ℕ) (hd : d ∈ thinDivisors n) : 0 < d :=
  (mem_Ioc.mp (mem_inter.mp hd).2).1

set_option maxHeartbeats 800000 in

theorem thin_reciprocal (n : ℕ) (hn : 1 ≤ n) (hB : 0 < B2 n) (hF : 2 ≤ fineMesh n) :
    (∑ d ∈ thinDivisors n,1/(d:ℝ)) ≤ 36*(L n)^71*
      (1/((fineMesh n-1:ℕ):ℝ)+2/(fineMesh n:ℝ)+2/(B2 n:ℝ)) := by
  have hu (z : ℕ×ℕ) (hz : z ∈ activeBoxes n) : B2 n ≤ (endpoints n z).2 := by
    have hspec := endpoint_specs n z hz
    exact hspec.1.trans hspec.2.2.1.le
  have hbR : (0:ℝ) < B2 n := by exact_mod_cast hB
  have huR (z : ℕ×ℕ) (hz : z ∈ activeBoxes n) : (B2 n:ℝ) ≤ ((endpoints n z).2:ℝ) := by
    exact_mod_cast hu z hz
  have hs := boundary_reciprocal (cofactorMax n) (activeBoxes n)
    (fun z => (endpoints n z).1) (fun z => (endpoints n z).2) (fineMesh n) hF
    (fun z hz => hB.trans_le (endpoint_specs n z hz).1)
    (fun z hz => hB.trans_le (hu z hz))
  apply hs.trans
  calc
    _ ≤ ∑ _z ∈ activeBoxes n,
        (1/((fineMesh n-1:ℕ):ℝ)+2/(fineMesh n:ℝ)+2/(B2 n:ℝ)) := by
      apply sum_le_sum
      intro z hz
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hbR (huR z hz))
    _ = ((activeBoxes n).card:ℝ)*
        (1/((fineMesh n-1:ℕ):ℝ)+2/(fineMesh n:ℝ)+2/(B2 n:ℝ)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (active_boxes_card n hn) (by positivity)

theorem actual_loss_bad (n g j k rL rR r v : ℕ) (hg : 0 < g)
    (hj : j ∈ dyadicRange n) (hk : k ∈ range (4*mesh n)) (hF : 2 ≤ fineMesh n)
    (hrL : 0 < rL) (hrR : 0 < rR) (hr₀ : rL ≤ r) (hr₁ : r ≤ rR)
    (hw : fineMesh n*(rR-rL) ≤ r) (ha : r*v ∈ cofactorBox n g (mesh n) j k)
    (hA : g*(r*v) ≤ cofactorMax n)
    (hv : v ∉ longInterval (endpoints n (j,k)).1 (endpoints n (j,k)).2 g rL rR) :
    divisorBad (thinDivisors n) (g*(r*v)) := by
  have hascaled := (cofactor_box_scaled n g (mesh n) j k (r*v) hg).mp ha
  have hz : (j,k) ∈ activeBoxes n := mem_filter.mpr
    ⟨mem_product.mpr ⟨hj,hk⟩,⟨g*(r*v),hascaled⟩⟩
  have hspec := endpoint_specs n (j,k) hz
  have he := original_box_shrink_loss n g (mesh n) j k _ _ (fineMesh n) rL rR r v hg
    hspec.2.2.2 hF hrL hrR hr₀ hr₁ hw ha hv
  have hapos : 0 < g*(r*v) := (Nat.zero_le _).trans_lt (hspec.1.trans_lt
    (mem_Ioc.mp (hspec.2.2.2 ▸ hascaled)).1)
  refine ⟨g*(r*v),mem_inter.mpr ⟨mem_biUnion.mpr ⟨(j,k),hz,?_⟩,mem_Ioc.mpr ⟨hapos,hA⟩⟩,dvd_rfl⟩
  exact mem_union.mpr he

end
end B33OriginalThinBoundary

end

section

namespace B33TauDominatedGeometry

open Finset ArithmeticFunction B33BoundaryAssemble B33BoundaryReindex
open B33MixedConductorForm B33MovingBoundaryMass B33RankinGeometrySource
open B33CompatibleGeometryCount B33FrozenData
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def geometry (n : ℕ) (Q P : Finset ℕ) (D : Mask) (W : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q,vonMangoldt q*∑ e ∈ Ioc 0 (U n),(moebius e:ℝ)*
    ∑ p ∈ P,vonMangoldt p*∑ u ∈ geoTerms n q e p (D q e p), W (common n e*u)

def signedMass (n U : ℕ) (S : Finset (ℕ×ℕ))
    (D : (ℕ×ℕ) → ℕ → ℕ → ℝ) (W : ℕ → ℝ) : ℝ :=
  ∑ j ∈ S,vonMangoldt j.1*
    (∑ p ∈ (remainder n j).divisors,vonMangoldt p*W (remainder n j/p)*
      (∑ e ∈ (Ioc 0 U).filter (fun d => d ∣ j.2),(moebius e:ℝ)*D j p e))

private theorem tagged_abs_le {b : ℕ} (hb : 0 < b) (U : ℕ) (f : ℕ → ℝ)
    (hf : ∀ d ∈ (Ioc 0 U).filter (fun d => d ∣ b),|f d| ≤ 1) :
    |∑ e ∈ (Ioc 0 U).filter (fun d => d ∣ b),(moebius e:ℝ)*f e| ≤ tau b := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ (Ioc 0 U).filter (fun d => d ∣ b),(1:ℝ) := by
      apply sum_le_sum
      intro e he
      rw [abs_mul]
      simpa using mul_le_mul (B33Kernel.moebius_abs_le e) (hf e he) (abs_nonneg _) zero_le_one
    _ ≤ _ := by
      unfold tau
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_le_card (show (Ioc 0 U).filter (fun d => d ∣ b) ⊆ b.divisors from
        fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hb.ne'⟩)

theorem signed_le (n U : ℕ) (S : Finset (ℕ×ℕ)) (hS : ∀ j ∈ S,valid n j)
    (D : (ℕ×ℕ) → ℕ → ℕ → ℝ) (hD : ∀ j p e,|D j p e| ≤ 1)
    (W : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hW : ∀ a,0 < a → |W a| ≤ C*tau a) :
    |signedMass n U S D W| ≤ C*absoluteMass n S := by
  unfold signedMass absoluteMass
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  let m := remainder n j
  have hm : 0 < m := Nat.sub_pos_of_lt (hS j hj).2.2
  have hb := (hS j hj).2.1
  rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
  calc
    _ ≤ vonMangoldt j.1*(∑ p ∈ m.divisors,C*((vonMangoldt p*tau (m/p))*tau j.2)) := by
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro p hp
      have hpos : 0 < m/p := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hp))
        (Nat.pos_of_mem_divisors hp)
      rw [abs_mul,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hW _ hpos) vonMangoldt_nonneg)
        (tagged_abs_le hb U (D j p) (fun e _ => hD j p e)) (abs_nonneg _)
        (by unfold tau; positivity)).trans_eq (by ring)
    _ = _ := by simp only [mul_sum,sum_mul]; apply sum_congr rfl; intro p _; ring

theorem geometry_eq (n : ℕ) (Q P : Finset ℕ) (D : Mask) (W : ℕ → ℝ) (lo hi : ℕ → ℤ)
    (hq : ∀ q ∈ Q,0 < q) (hp : ∀ p ∈ P,0 < p)
    (hD : onShell n Q P lo hi D) :
    geometry n Q P D W =
      signedMass n (U n) (shellPairs n Q lo hi)
        (geometryIndicator n P D) W := by
  let B := Ioc 0 n
  let E := Ioc 0 (U n)
  let C (q b p e : ℕ) : Prop := q*b<n ∧ e ∣ b ∧ p ∣ n-q*b ∧
    common n e ∣ (n-q*b)/p ∧ D q e p (((n-q*b)/p)/common n e)
  let F (q b p e : ℕ) : ℝ :=
    (moebius e:ℝ)*(vonMangoldt p*W ((n-q*b)/p))
  have hterm (q : ℕ) (hqQ : q ∈ Q) :
      (∑ e ∈ E,(moebius e:ℝ)*∑ p ∈ P,vonMangoldt p*∑ u ∈ geoTerms n q e p (D q e p),
        W (common n e*u)) =
      ∑ b ∈ B,∑ p ∈ P,∑ e ∈ E,(if C q b p e then F q b p e else 0) := by
    calc
      _ = ∑ e ∈ E,(moebius e:ℝ)*∑ p ∈ P,vonMangoldt p*∑ b ∈ otherTerms n q e p (D q e p),
          W ((n-q*b)/p) := by
        apply sum_congr rfl
        intro e he
        apply congrArg (fun x : ℝ => (moebius e:ℝ)*x)
        exact sum_congr rfl (fun p hpP => congrArg (fun x : ℝ => vonMangoldt p*x)
          (B33BoundaryReindex.geometry (hq q hqQ) (mem_Ioc.mp he).1 (hp p hpP) (D q e p)
            W))
      _ = ∑ e ∈ E,∑ p ∈ P,∑ b ∈ B,(if C q b p e then F q b p e else 0) := by
        simp_rw [otherTerms,sum_filter,mul_sum,mul_ite,mul_zero]
        rfl
      _ = _ := by
        conv_lhs =>
          enter [2,e]
          rw [sum_comm]
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_comm)
  have hpair (q b : ℕ) (hqQ : q ∈ Q) (hb : b ∈ B) :
      (∑ p ∈ P,∑ e ∈ E,(if C q b p e then F q b p e else 0)) =
      if valid n (q,b) ∧ (remainder n (q,b):ℤ) ∈ Ioc (lo q) (hi q) then
        ∑ p ∈ (remainder n (q,b)).divisors,vonMangoldt p*
          W (remainder n (q,b)/p)*
          (∑ e ∈ E.filter (fun e => e ∣ b),(moebius e:ℝ)*geometryIndicator n P D (q,b) p e)
      else 0 := by
    let m := n-q*b
    by_cases h : valid n (q,b) ∧ (remainder n (q,b):ℤ) ∈ Ioc (lo q) (hi q)
    · rw [ite_eq_left h]
      have hbN : q*b<n := h.1.2.2
      have hm : m ≠ 0 := (Nat.sub_pos_of_lt hbN).ne'
      have hr : remainder n (q,b) = m := rfl
      rw [hr]
      have hf : P.filter (fun p => p ∣ m) = m.divisors.filter (fun p => p ∈ P) := by
        ext p
        simp [Nat.mem_divisors,hm,and_comm]
      let W (p e : ℕ) : Prop := e ∣ b ∧ common n e ∣ m/p ∧ D q e p ((m/p)/common n e)
      calc
        _ = ∑ p ∈ P.filter (fun p => p ∣ m),∑ e ∈ E,(if W p e then F q b p e else 0) := by
          rw [sum_filter]
          apply sum_congr rfl
          intro p _
          by_cases hpd : p ∣ m
          · simp [C,W,m,hbN,hpd]
          · rw [ite_eq_right hpd]
            exact sum_eq_zero (fun e _ => by simp [C,m,hpd])
        _ = _ := by
          rw [hf,sum_filter]
          apply sum_congr rfl
          intro p _
          by_cases hpP : p ∈ P
          · rw [ite_eq_left hpP,mul_sum,sum_filter]
            apply sum_congr rfl
            intro e _
            by_cases hed : e ∣ b <;>
              simp [W,geometryIndicator,hpP,hed,F,m,remainder,mul_ite,mul_comm,mul_left_comm]
          · rw [ite_eq_right hpP]
            simp [geometryIndicator,hpP]
    · rw [ite_eq_right h]
      apply sum_eq_zero
      intro p hpP
      apply sum_eq_zero
      intro e he
      apply ite_eq_right
      rintro ⟨hbQ,_,hpD,hgD,hu⟩
      have heq : p*(common n e*((m/p)/common n e)) = m := by
        rw [Nat.mul_div_cancel' hgD,Nat.mul_div_cancel' hpD]
      have hh := (hD q hqQ e he p hpP _ hu).2
      rw [heq] at hh
      exact h ⟨⟨hq q hqQ,(mem_Ioc.mp hb).1,hbQ⟩,hh⟩
  unfold geometry signedMass shellPairs
  rw [sum_filter]
  refine Eq.trans ?_ (Finset.sum_product Q B _).symm
  apply sum_congr rfl
  intro q hqQ
  rw [hterm q hqQ,mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [hpair q b hqQ hb,mul_ite,mul_zero]

theorem geometry_eq_exceptional (n : ℕ) (Q P D : Finset ℕ) (mask : Mask) (W : ℕ → ℝ)
    (hq : ∀ q ∈ Q,0 < q) (hp : ∀ p ∈ P,0 < p)
    (hMask : onShell n Q P (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    geometry n Q P (badMask n D mask) W=
      signedMass n (U n) (exceptionalPairs n Q D)
        (geometryIndicator n P (badMask n D mask)) W := by
  rw [geometry_eq n Q P (badMask n D mask) W (fun _ => 0) (fun _ => (n:ℤ)) hq hp
    (fun q hq e he p hp u hu => hMask q hq e he p hp u hu.1)]
  unfold signedMass exceptionalPairs
  rw [sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases hj : divisorBad D (remainder n j)
  · simp only [hj,ite_true]
  · simp only [hj,ite_false]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro p hp
    have hz : (∑ e ∈ (Ioc 0 (U n)).filter (fun d => d ∣ j.2),
        (moebius e:ℝ)*geometryIndicator n P (badMask n D mask) j p e)=0 := by
      apply sum_eq_zero
      intro e _
      rw [bad_indicator_zero n P D mask j p e hp hj,mul_zero]
    rw [hz,mul_zero]

theorem bad_geometry (n : ℕ) (Q P D : Finset ℕ) (mask : Mask)
    (W : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hW : ∀ a,0 < a → |W a| ≤ C*tau a)
    (hq : ∀ q ∈ Q,0 < q) (hp : ∀ p ∈ P,0 < p)
    (hd : ∀ s ∈ D,0 < s) (hqn : ∀ q ∈ Q,q.Coprime n)
    (hMask : onShell n Q P (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    |geometry n Q P (badMask n D mask) W| ≤ C*((L n)^2*Real.sqrt
      (((n:ℝ)*(∑ q ∈ Q,1/(q:ℝ))*(∑ s ∈ D,1/(s:ℝ))+
        (Q.card:ℝ)*(D.card:ℝ))*((n:ℝ)*(harmonic n:ℝ)^63))) := by
  have hS (j : ℕ×ℕ) (hj : j ∈ exceptionalPairs n Q D) :
      j.1 ∈ Q ∧ valid n j ∧ ∃ s ∈ D,s ∣ remainder n j := by
    obtain ⟨hj,hbad⟩ := mem_filter.mp hj
    obtain ⟨hjprod,hvalid,_⟩ := mem_filter.mp hj
    exact ⟨(mem_product.mp hjprod).1,hvalid,hbad⟩
  rw [geometry_eq_exceptional n Q P D mask W hq hp hMask]
  apply (signed_le n (U n) (exceptionalPairs n Q D) (fun j hj => (hS j hj).2.1)
    (geometryIndicator n P (badMask n D mask))
    (fun _ _ _ => by unfold geometryIndicator; split_ifs <;> norm_num) W C hC hW).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply (mass_le n (exceptionalPairs n Q D) (fun j hj => (hS j hj).2.1)).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (compatible_bad_pair_count n Q D (exceptionalPairs n Q D) hq hd hqn hS)
    (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (B33DivisorMoment.real_harmonic_nonneg n) 63)))

end
end B33TauDominatedGeometry

end

section

namespace B33TauDominatedPrincipal

open Finset ArithmeticFunction B33BoundaryAssemble B33BoundaryReindex
open B33MixedConductorForm B33MovingBoundaryMass B33FrozenData
open B33RankinGeometrySource B33RankinPrincipalWeights B33RankinPrincipalRow
open B33RankinHarmonicMass
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def principal (n : ℕ) (Q P : Finset ℕ) (D : Mask) (W : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q,vonMangoldt q*∑ e ∈ Ioc 0 (U n),(moebius e:ℝ)*
    ((∑ p ∈ P,vonMangoldt p*∑ u ∈ (cofactors n e).filter (principalMask n q e D p),
      W (common n e*u))/(modulus n q e).totient)

def pointRow (n q e : ℕ) (P : Finset ℕ) (mask : Mask) (W : ℕ → ℝ) (a : ℕ) : ℝ :=
  if common n e ∣ a then W a*
    (∑ p ∈ P,if principalMask n q e mask p (a/common n e) then vonMangoldt p else 0)
  else 0

theorem principal_row_reindex (n q e : ℕ) (P : Finset ℕ) (mask : Mask) (W : ℕ → ℝ) (he : 0 < e) :
    (∑ p ∈ P,vonMangoldt p*∑ u ∈ (cofactors n e).filter (principalMask n q e mask p),
      W (common n e*u))=
      ∑ a ∈ Ioc 0 n,pointRow n q e P mask W a := by
  have hg : 0 < common n e := Nat.gcd_pos_of_pos_right n he
  calc
    _ = ∑ u ∈ cofactors n e,W (common n e*u)*
        (∑ p ∈ P,if principalMask n q e mask p u then vonMangoldt p else 0) := by
      simp only [sum_filter,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro p _
      split_ifs <;> ring
    _ = ∑ a ∈ (Ioc 0 n).filter (fun a => common n e ∣ a),
        W a*
          (∑ p ∈ P,if principalMask n q e mask p (a/common n e) then vonMangoldt p else 0) := by
      rw [←cofactor_reindex n e he]
      apply sum_congr rfl
      intro u _
      rw [Nat.mul_div_cancel_left u hg]
    _ = _ := by rw [sum_filter]; rfl

theorem point_bound (n q e a : ℕ) (P D : Finset ℕ) (mask : Mask) (W : ℕ → ℝ) (hW : ∀ a,0 < a → |W a| ≤ tau a)
    (hq : q.Prime) (he : 0 < e) (hqe : q.Coprime e) (ha : a ∈ Ioc 0 n)
    (hp : ∀ p ∈ P,0 < p)
    (hMask : ∀ p ∈ P,∀ u,mask q e p u → p*(common n e*u)<n) :
    |(moebius e:ℝ)*pointRow n q e P (badMask n D mask) W a/
        ((modulus n q e).totient:ℝ)| ≤
      if divisorBad D a then
        (2*(n:ℝ)*L n/(q:ℝ))*(tau a/(a:ℝ))*((a.gcd e:ℝ)/(e.totient:ℝ))
      else 0 := by
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hR : 0 ≤ (2*(n:ℝ)*L n/(q:ℝ))*(tau a/(a:ℝ))*
      ((a.gcd e:ℝ)/(e.totient:ℝ)) := by unfold tau; positivity
  by_cases hbad : divisorBad D a
  · rw [if_pos hbad]
    by_cases hga : common n e ∣ a
    · by_cases hunit : (a/common n e).Coprime (modulus n q e)
      · by_cases hs : Squarefree e
        · have hgcd := gcd_of_principal_unit n q e (a/common n e) hunit
          rw [Nat.mul_div_cancel' hga] at hgcd
          have hpoint : pointRow n q e P (badMask n D mask) W a=
              W a*
                (∑ p ∈ P,if mask q e p (a/common n e) then vonMangoldt p else 0) := by
            unfold pointRow
            rw [if_pos hga]
            apply congrArg (fun z : ℝ => W a*z)
            apply sum_congr rfl
            intro p _
            have hpred : principalMask n q e (badMask n D mask) p (a/common n e) ↔
                mask q e p (a/common n e) := by
              dsimp only [principalMask,badMask]
              rw [Nat.mul_div_cancel' hga]
              exact ⟨fun h => h.1.1,fun h => ⟨⟨h,hbad⟩,hunit⟩⟩
            simp only [hpred]
          have hsum := prime_mask_sum n a P (fun p => mask q e p (a/common n e))
            (mem_Ioc.mp ha).1 hp (fun p hpP hm => by
              simpa only [Nat.mul_div_cancel' hga] using hMask p hpP (a/common n e) hm)
          have hsum₀ : 0 ≤ ∑ p ∈ P,
              if mask q e p (a/common n e) then vonMangoldt p else 0 := by
            apply sum_nonneg
            intro p _
            split_ifs <;> first | exact vonMangoldt_nonneg | exact le_rfl
          have hφ : 0 ≤ ((modulus n q e).totient:ℝ) := Nat.cast_nonneg _
          rw [hpoint,abs_div,abs_mul,abs_mul,abs_of_nonneg hsum₀,abs_of_nonneg hφ]
          rw [←mul_assoc]
          have htr : |(moebius e:ℝ)| * |W a| ≤ tau a := by
            simpa only [one_mul] using mul_le_mul (B33Kernel.moebius_abs_le e)
              (hW a (mem_Ioc.mp ha).1) (abs_nonneg _) zero_le_one
          calc
            _ ≤ (tau a*((n:ℝ)/(a:ℝ)*L n))/((modulus n q e).totient:ℝ) := by
              apply div_le_div_of_nonneg_right _ hφ
              exact mul_le_mul htr hsum hsum₀ (by unfold tau; positivity)
            _ = (tau a*((n:ℝ)/(a:ℝ)*L n))*(1/((modulus n q e).totient:ℝ)) := by ring
            _ ≤ (tau a*((n:ℝ)/(a:ℝ)*L n))*
                (2*(common n e:ℝ)/((q:ℝ)*(e.totient:ℝ))) :=
              mul_le_mul_of_nonneg_left (principal_inverse_totient n q e hq he hqe hs)
                (by unfold tau; positivity)
            _ = _ := by
              rw [hgcd]
              simp only [div_eq_mul_inv,mul_inv_rev]
              ring
        · simp only [moebius_eq_zero_of_not_squarefree hs,Int.cast_zero,zero_mul,zero_div,abs_zero]
          exact hR
      · simpa only [pointRow,if_pos hga,principalMask,hunit,and_false,ite_false,
          sum_const_zero,mul_zero,zero_div,abs_zero] using hR
    · simpa only [pointRow,if_neg hga,mul_zero,zero_div,abs_zero] using hR
  · rw [if_neg hbad]
    by_cases hga : common n e ∣ a
    · simp only [pointRow,if_pos hga,principalMask,badMask,Nat.mul_div_cancel' hga,
        hbad,and_false,false_and,ite_false,sum_const_zero,mul_zero,zero_div,abs_zero,le_refl]
    · simp only [pointRow,if_neg hga,mul_zero,zero_div,abs_zero,le_refl]

def badCofactors (n : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (Ioc 0 n).filter (divisorBad D)

theorem principal_cofactor_expansion (n : ℕ) (Q P : Finset ℕ) (mask : Mask) (W : ℕ → ℝ) :
    principal n Q P mask W = ∑ q ∈ Q,vonMangoldt q*
      (∑ a ∈ Ioc 0 n,∑ e ∈ Ioc 0 (U n),
        (moebius e:ℝ)*pointRow n q e P mask W a/((modulus n q e).totient:ℝ)) := by
  unfold principal
  apply sum_congr rfl
  intro q _
  apply congrArg (fun z : ℝ => vonMangoldt q*z)
  calc
    _ = ∑ e ∈ Ioc 0 (U n),∑ a ∈ Ioc 0 n,
        (moebius e:ℝ)*pointRow n q e P mask W a/((modulus n q e).totient:ℝ) := by
      apply sum_congr rfl
      intro e he
      rw [principal_row_reindex n q e P mask W (mem_Ioc.mp he).1,sum_div,mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := sum_comm

theorem original_bad_principal_weight (n : ℕ) (Q P D : Finset ℕ) (mask : Mask) (W : ℕ → ℝ) (hW : ∀ a,0 < a → |W a| ≤ tau a)
    (hq : ∀ q ∈ Q,q.Prime ∧ U n < q) (hp : ∀ p ∈ P,0 < p)
    (hMask : onShell n Q P (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    |principal n Q P (badMask n D mask) W| ≤
      2*(n:ℝ)*L n*(∑ q ∈ Q,vonMangoldt q/(q:ℝ))*(harmonic (U n):ℝ)^2*
        (∑ a ∈ badCofactors n D,(tau a)^2/(a:ℝ)) := by
  let B := ∑ a ∈ badCofactors n D,(tau a)^2/(a:ℝ)
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hB : 0 ≤ B := by dsimp only [B]; apply sum_nonneg; intro a _; unfold tau; positivity
  have hrow (q : ℕ) (hqQ : q ∈ Q) (a : ℕ) (ha : a ∈ Ioc 0 n) :
      (∑ e ∈ Ioc 0 (U n),|(moebius e:ℝ)*pointRow n q e P (badMask n D mask) W a/
        ((modulus n q e).totient:ℝ)|) ≤
      if divisorBad D a then
        (2*(n:ℝ)*L n/(q:ℝ))*(harmonic (U n):ℝ)^2*((tau a)^2/(a:ℝ)) else 0 := by
    have hpoint (e : ℕ) (he : e ∈ Ioc 0 (U n)) :=
      point_bound n q e a P D mask W hW (hq q hqQ).1 (mem_Ioc.mp he).1
        ((hq q hqQ).1.coprime_iff_not_dvd.mpr (fun hdiv =>
          (not_le_of_gt ((mem_Ioc.mp he).2.trans_lt (hq q hqQ).2))
            (Nat.le_of_dvd (mem_Ioc.mp he).1 hdiv))) ha hp
        (fun p hpP u hu => (hMask q hqQ e he p hpP u hu).1)
    by_cases hbad : divisorBad D a
    · simp only [if_pos hbad] at hpoint ⊢
      calc
        _ ≤ ∑ e ∈ Ioc 0 (U n),(2*(n:ℝ)*L n/(q:ℝ))*(tau a/(a:ℝ))*
            ((a.gcd e:ℝ)/(e.totient:ℝ)) := sum_le_sum hpoint
        _ = (2*(n:ℝ)*L n/(q:ℝ))*(tau a/(a:ℝ))*
            (∑ e ∈ Ioc 0 (U n),(a.gcd e:ℝ)/(e.totient:ℝ)) := by rw [mul_sum]
        _ ≤ (2*(n:ℝ)*L n/(q:ℝ))*(tau a/(a:ℝ))*(tau a*(harmonic (U n):ℝ)^2) :=
          mul_le_mul_of_nonneg_left (gcd_inverse_totient a (U n) (mem_Ioc.mp ha).1)
            (by unfold tau; positivity)
        _ = _ := by ring
    · simpa only [if_neg hbad,sum_const_zero] using sum_le_sum hpoint
  have hrowSum (q : ℕ) (hqQ : q ∈ Q) :
      (∑ a ∈ Ioc 0 n,∑ e ∈ Ioc 0 (U n),
        |(moebius e:ℝ)*pointRow n q e P (badMask n D mask) W a/
          ((modulus n q e).totient:ℝ)|) ≤
        (2*(n:ℝ)*L n/(q:ℝ))*(harmonic (U n):ℝ)^2*B := by
    calc
      _ ≤ ∑ a ∈ Ioc 0 n,if divisorBad D a then
          (2*(n:ℝ)*L n/(q:ℝ))*(harmonic (U n):ℝ)^2*((tau a)^2/(a:ℝ)) else 0 :=
        sum_le_sum (hrow q hqQ)
      _ = _ := by
        dsimp only [B,badCofactors]
        rw [←sum_filter,←mul_sum]
  rw [principal_cofactor_expansion]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ q ∈ Q,vonMangoldt q*
        (∑ a ∈ Ioc 0 n,∑ e ∈ Ioc 0 (U n),
          |(moebius e:ℝ)*pointRow n q e P (badMask n D mask) W a/
            ((modulus n q e).totient:ℝ)|) := by
      apply sum_le_sum
      intro q _
      rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ q ∈ Q,vonMangoldt q*
        ((2*(n:ℝ)*L n/(q:ℝ))*(harmonic (U n):ℝ)^2*B) :=
      sum_le_sum (fun q hqQ => mul_le_mul_of_nonneg_left (hrowSum q hqQ) vonMangoldt_nonneg)
    _ = _ := by
      change _ = 2*(n:ℝ)*L n*(∑ q ∈ Q,vonMangoldt q/(q:ℝ))*(harmonic (U n):ℝ)^2*B
      simp only [mul_sum,sum_mul]
      apply sum_congr rfl
      intro q _
      ring

theorem original_bad_principal (n : ℕ) (Q P D : Finset ℕ) (mask : Mask) (W : ℕ → ℝ) (hW : ∀ a,0 < a → |W a| ≤ tau a)
    (hq : ∀ q ∈ Q,q.Prime ∧ U n < q) (hp : ∀ p ∈ P,0 < p)
    (hd : ∀ s ∈ D,0 < s)
    (hMask : onShell n Q P (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    |principal n Q P (badMask n D mask) W| ≤
      2*(n:ℝ)*L n*(∑ q ∈ Q,vonMangoldt q/(q:ℝ))*(harmonic (U n):ℝ)^2*
        Real.sqrt ((harmonic n:ℝ)^16*((harmonic n:ℝ)*(∑ s ∈ D,1/(s:ℝ)))) := by
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  exact (original_bad_principal_weight n Q P D mask W hW hq hp hMask).trans
    (mul_le_mul_of_nonneg_left
      (bad_divisor_square n D (badCofactors n D) hd (filter_subset _ _)
        (fun _ ha => (mem_filter.mp ha).2))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) hL)
        (sum_nonneg (fun _ _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))))
          (sq_nonneg _)))

end
end B33TauDominatedPrincipal

end

section

namespace B33TauDominatedSource

open Finset Filter Real ArithmeticFunction B33BoundaryAssemble B33DivisorMoment
open B33RankinGeometrySource B33RankinPrincipalSource B33CompatibleGeometryCount
open B33MovingBoundaryMass B33FrozenData
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def centered (n : ℕ) (Q P : Finset ℕ) (mask : Mask) (W : ℕ → ℝ) : ℝ :=
  B33TauDominatedGeometry.geometry n Q P mask W-
    B33TauDominatedPrincipal.principal n Q P mask W

theorem original_weight (n : ℕ) (Q P : Finset ℕ) (mask : Mask) :
    centered n Q P mask (fun a => B33TrueShift.trunc (U n) (a:ℤ))=
      B33BoundaryAssemble.centered n Q P mask := rfl

theorem centered_add (n : ℕ) (Q P : Finset ℕ) (mask : Mask) (W Z : ℕ → ℝ) :
    centered n Q P mask (fun a => W a+Z a)=centered n Q P mask W+centered n Q P mask Z := by
  unfold centered B33TauDominatedGeometry.geometry B33TauDominatedPrincipal.principal
  simp only [sum_add_distrib,mul_add,add_div]
  ring

theorem centered_mul (n : ℕ) (Q P : Finset ℕ) (mask : Mask) (W : ℕ → ℝ) (C : ℝ) :
    centered n Q P mask (fun a => C*W a)=C*centered n Q P mask W := by
  have hG : B33TauDominatedGeometry.geometry n Q P mask (fun a => C*W a)=
      C*B33TauDominatedGeometry.geometry n Q P mask W := by
    simp only [B33TauDominatedGeometry.geometry,mul_sum]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro u _
    ring
  have hP : B33TauDominatedPrincipal.principal n Q P mask (fun a => C*W a)=
      C*B33TauDominatedPrincipal.principal n Q P mask W := by
    simp only [B33TauDominatedPrincipal.principal,sum_div,mul_sum]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro u _
    ring
  unfold centered
  rw [hG,hP,mul_sub]

theorem centered_congr (n : ℕ) (Q P : Finset ℕ) (mask : Mask) (W Z : ℕ → ℝ)
    (h : ∀ q ∈ Q,∀ e ∈ Ioc 0 (U n),∀ p ∈ P,∀ u ∈ B33BoundaryReindex.cofactors n e,
      mask q e p u → W (B33MixedConductorForm.common n e*u)=Z (B33MixedConductorForm.common n e*u)) :
    centered n Q P mask W=centered n Q P mask Z := by
  have hgeom : B33TauDominatedGeometry.geometry n Q P mask W=
      B33TauDominatedGeometry.geometry n Q P mask Z := by
    unfold B33TauDominatedGeometry.geometry
    apply sum_congr rfl
    intro q hq
    apply congrArg (fun z : ℝ => vonMangoldt q*z)
    apply sum_congr rfl
    intro e he
    apply congrArg (fun z : ℝ => (moebius e:ℝ)*z)
    apply sum_congr rfl
    intro p hp
    apply congrArg (fun z : ℝ => vonMangoldt p*z)
    apply sum_congr rfl
    intro u hu
    exact h q hq e he p hp u (mem_filter.mp hu).1 (mem_filter.mp hu).2.2.1
  have hpr : B33TauDominatedPrincipal.principal n Q P mask W=
      B33TauDominatedPrincipal.principal n Q P mask Z := by
    unfold B33TauDominatedPrincipal.principal
    apply sum_congr rfl
    intro q hq
    apply congrArg (fun z : ℝ => vonMangoldt q*z)
    apply sum_congr rfl
    intro e he
    apply congrArg (fun z : ℝ => (moebius e:ℝ)*(z/((B33MixedConductorForm.modulus n q e).totient:ℝ)))
    apply sum_congr rfl
    intro p hp
    apply congrArg (fun z : ℝ => vonMangoldt p*z)
    apply sum_congr rfl
    intro u hu
    exact h q hq e he p hp u (mem_filter.mp hu).1 (mem_filter.mp hu).2.1
  unfold centered
  rw [hgeom,hpr]

theorem original_bad_centered (n : ℕ) (hn : 1 ≤ n) (P D : Finset ℕ) (mask : Mask) (W : ℕ → ℝ) (hW : ∀ a,0 < a → |W a| ≤ tau a)
    (hp : ∀ p ∈ P,0 < p) (hd : ∀ d ∈ D,0 < d)
    (hMask : onShell n (B33CenteredMixed.smallPrimes n) P (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    |centered n (B33CenteredMixed.smallPrimes n) P (badMask n D mask) W| ≤
      (L n)^2*sqrt
        (((n:ℝ)*(harmonic n:ℝ)*(∑ d ∈ D,1/(d:ℝ))+(small n:ℝ)*(D.card:ℝ))*
          ((n:ℝ)*(harmonic n:ℝ)^63))+
      2*(n:ℝ)*(L n)^5*sqrt
        ((harmonic n:ℝ)^16*((harmonic n:ℝ)*(∑ d ∈ D,1/(d:ℝ)))) := by
  let Q := B33CenteredMixed.smallPrimes n
  have hq (q : ℕ) (hqQ : q ∈ Q) := B33FrozenGridReduction.small_specs hqQ
  have hQ : Q ⊆ Ioc 0 n := by
    intro q hqQ
    exact mem_Ioc.mpr ⟨(hq q hqQ).1.pos,(hq q hqQ).2.2.1.trans
      (Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)))⟩
  have hrec : (∑ q ∈ Q,1/(q:ℝ)) ≤ (harmonic n:ℝ) := by
    rw [real_harmonic_eq_sum]
    simpa only [one_div] using sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => 1/(q:ℝ)) hQ
      (fun _ _ _ => by positivity)
  have hQc : (Q.card:ℝ) ≤ small n := by
    have hsub : Q ⊆ Ioc 0 (small n) := fun q hqQ =>
      mem_Ioc.mpr ⟨(hq q hqQ).1.pos,(hq q hqQ).2.2.1⟩
    exact_mod_cast (card_le_card hsub).trans_eq (by simp only [Nat.card_Ioc,Nat.sub_zero])
  have hG := B33TauDominatedGeometry.bad_geometry n Q P D mask W 1 (by norm_num)
    (by simpa only [one_mul] using hW) (fun q hqQ => (hq q hqQ).1.pos) hp hd
    (fun q hqQ => (hq q hqQ).2.2.2) hMask
  have hgeom : |B33TauDominatedGeometry.geometry n Q P (badMask n D mask) W| ≤ (L n)^2*sqrt
      (((n:ℝ)*(harmonic n:ℝ)*(∑ d ∈ D,1/(d:ℝ))+(small n:ℝ)*(D.card:ℝ))*
        ((n:ℝ)*(harmonic n:ℝ)^63)) := by
    simp only [one_mul] at hG
    apply hG.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg n)
      (pow_nonneg (real_harmonic_nonneg n) 63))
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrec
      (Nat.cast_nonneg n)) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_right hQc (Nat.cast_nonneg _))
  have hP := B33TauDominatedPrincipal.original_bad_principal n Q P D mask W hW
    (fun q hqQ => ⟨(hq q hqQ).1,(hq q hqQ).2.1⟩) hp hd hMask
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hMass : (∑ q ∈ Q,vonMangoldt q/(q:ℝ)) ≤ (L n)^2 :=
    B33WeightedMain.prime_mass_bound hn Q (fun q hqQ => by
      obtain ⟨hq₀,hqn⟩ := mem_Ioc.mp (hQ hqQ)
      exact mem_Icc.mpr ⟨hq₀,hqn⟩)
  have hHU : (harmonic (U n):ℝ) ≤ L n :=
    (real_harmonic_mono (B33ScaleLoss.U_le hn)).trans (harmonic_le_one_add_log n)
  have hcoef : 2*(n:ℝ)*L n*(∑ q ∈ Q,vonMangoldt q/(q:ℝ))*(harmonic (U n):ℝ)^2 ≤
      2*(n:ℝ)*(L n)^5 := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hMass (by positivity))
      (pow_le_pow_left₀ (real_harmonic_nonneg _) hHU 2) (sq_nonneg _) (by positivity)).trans_eq
        (by ring)
  unfold centered
  exact (abs_sub _ _).trans (add_le_add hgeom
    (hP.trans (mul_le_mul_of_nonneg_right hcoef (sqrt_nonneg _))))

theorem original_bad_log_of_mass (a n : ℕ) (hn : 1 ≤ n) (hL : 2 ≤ L n)
    (P D : Finset ℕ) (mask : Mask) (W : ℕ → ℝ)
    (hW : ∀ a,0 < a → |W a| ≤ tau a)
    (hp : ∀ p ∈ P,0 < p) (hd : ∀ d ∈ D,0 < d)
    (hMask : onShell n (B33CenteredMixed.smallPrimes n) P (fun _ => 0) (fun _ => (n:ℤ)) mask)
    (hMass : (∑ d ∈ D,1/(d:ℝ)) ≤ 1/(L n^(a+40))^2)
    (hError : (small n:ℝ)*(D.card:ℝ) ≤ (n:ℝ)/(L n^(a+40))^2) :
    |centered n (B33CenteredMixed.smallPrimes n) P (badMask n D mask) W| ≤ (n:ℝ)/(L n)^a := by
  exact (original_bad_centered n hn P D mask W hW hp hd hMask).trans
    (B33BadSourceEnvelope.finite_log_envelope a (Nat.cast_nonneg n) hL
      (real_harmonic_nonneg n) (harmonic_le_one_add_log n)
      (sum_nonneg (fun _ _ => by positivity)) hMass hError)

end
end B33TauDominatedSource

end

section

namespace B33OriginalAbsoluteTails

open Finset Filter Real B33BoundaryAssemble B33RankinGeometrySource B33BadSourceEnvelope
open B33AbsoluteTailScales B33FrozenData B33DivisorMoment
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

theorem collision_log_saving (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (P : Finset ℕ) (mask : Mask),(∀ p ∈ P,0 < p) →
      onShell n (B33CenteredMixed.smallPrimes n) P (fun _ => 0) (fun _ => (n:ℤ)) mask →
      |centered n (B33CenteredMixed.smallPrimes n) P
        (badMask n (B33CollisionDivisors.products (B33SmoothRankinBudget.smoothCut n)
          (U n) (primeMesh a n)) mask)| ≤ (n:ℝ)/(L n)^a := by
  filter_upwards [eventual_scales a] with n hs
  intro P mask hp hMask
  apply original_bad_log_of_mass a n hs.hn hs.hL P _ mask hp
    (fun d hd => (B33CollisionDivisors.product_bounds _ _ _ d hd).1) hMask
  · have hh := B33CollisionDivisors.product_reciprocal
      (B33SmoothRankinBudget.smoothCut n) (U n) (primeMesh a n)
      (lt_of_lt_of_le (by norm_num : 0 < 2) hs.hH)
    have hHU : (harmonic (U n):ℝ) ≤ L n :=
      (real_harmonic_mono (B33ScaleLoss.U_le hs.hn)).trans (harmonic_le_one_add_log n)
    exact hh.trans ((add_le_add (div_le_div_of_nonneg_right hHU (Nat.cast_nonneg _)) le_rfl).trans
      hs.collision)
  · have hc : ((B33CollisionDivisors.products (B33SmoothRankinBudget.smoothCut n)
        (U n) (primeMesh a n)).card:ℝ) ≤ ((U n)^2:ℕ) := by
      exact_mod_cast B33CollisionDivisors.product_card (B33SmoothRankinBudget.smoothCut n)
        (U n) (primeMesh a n)
    exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (small n))).trans hs.endpoint

theorem threshold_log_saving (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (P : Finset ℕ) (mask : Mask),(∀ p ∈ P,0 < p) →
      onShell n (B33CenteredMixed.smallPrimes n) P (fun _ => 0) (fun _ => (n:ℤ)) mask →
      |centered n (B33CenteredMixed.smallPrimes n) P
        (badMask n (B33ThresholdDivisors.edgeDivisors (U n) (primeMesh a n)) mask)| ≤
          (n:ℝ)/(L n)^a := by
  filter_upwards [eventual_scales a] with n hs
  intro P mask hp hMask
  apply original_bad_log_of_mass a n hs.hn hs.hL P _ mask hp
    (fun d hd => B33ThresholdDivisors.edge_positive _ _ d hd) hMask
  · exact (B33ThresholdDivisors.edge_reciprocal (U n) (primeMesh a n) hs.hU).trans hs.edge
  · have hcNat : (B33ThresholdDivisors.edgeDivisors (U n) (primeMesh a n)).card ≤ (U n)^2 :=
      (B33ThresholdDivisors.edge_card _ _).trans ((Nat.div_le_self _ _).trans
        (by nlinarith only [hs.hU]))
    have hc : ((B33ThresholdDivisors.edgeDivisors (U n) (primeMesh a n)).card:ℝ) ≤ ((U n)^2:ℕ) :=
      by exact_mod_cast hcNat
    exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (small n))).trans hs.endpoint

theorem target_prime_log_saving (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ (P : Finset ℕ) (mask : Mask),(∀ p ∈ P,0 < p) →
      onShell n (B33CenteredMixed.smallPrimes n) P (fun _ => 0) (fun _ => (n:ℤ)) mask →
      |centered n (B33CenteredMixed.smallPrimes n) P
        (badMask n (B33ExceptionalPrimeDivisors.badPrimes n
          (B33SmoothRankinBudget.smoothCut n) (U n)) mask)| ≤ (n:ℝ)/(L n)^a := by
  filter_upwards [eventual_scales a] with n hs
  intro P mask hp hMask
  apply original_bad_log_of_mass a n hs.hn hs.hL P _ mask hp
    (fun d hd => B33ExceptionalPrimeDivisors.bad_prime_positive _ _ _ d hd) hMask
  · exact (B33ExceptionalPrimeDivisors.bad_prime_reciprocal n
      (B33SmoothRankinBudget.smoothCut n) (U n) hs.hn hs.hD).trans hs.prime
  · have hc : ((B33ExceptionalPrimeDivisors.badPrimes n
        (B33SmoothRankinBudget.smoothCut n) (U n)).card:ℝ) ≤ ((U n)^2:ℕ) :=
      (B33ExceptionalPrimeDivisors.bad_prime_card n _ _ hs.hn).trans hs.primeCard
    exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (small n))).trans hs.endpoint

end
end B33OriginalAbsoluteTails

end
