import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared12
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared13
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared2
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared3
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared9
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.TwistD
import Mathlib
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section

namespace B33FrozenGridReduction

open Finset Filter ArithmeticFunction
open B33FrozenData (U small big)
open B33CenteredMixed B33BoundaryAssemble B33FrozenGridMasks B33MixedConductorForm
open B33MovingBoundaryGrid (includes)
open B33TargetBridge
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

theorem small_specs {n q : ℕ} (hq : q ∈ smallPrimes n) :
    q.Prime ∧ U n < q ∧ q ≤ small n ∧ q.Coprime n := by
  obtain ⟨hI,hp,hn⟩ := mem_filter.mp hq
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hI
  exact ⟨hp,hl,hh,hn⟩

theorem large_specs {n p : ℕ} (hp : p ∈ largePrimes n) :
    p.Prime ∧ U n < p ∧ big n < p ∧ p ≤ n := by
  obtain ⟨hP,hpP,_⟩ := mem_filter.mp hp
  obtain ⟨hI,hU⟩ := mem_filter.mp hP
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hI
  exact ⟨hpP,hU,hl,hh⟩

theorem large_coprime {n p q e : ℕ} (hn : 1 ≤ n) (hp : p ∈ largePrimes n)
    (hq : q ∈ smallPrimes n) (he : e ∈ Ioc 0 (U n)) :
    p.Coprime (q*e) := by
  obtain ⟨hpP,hpU,hpB,_⟩ := large_specs hp
  obtain ⟨hqP,_,hqs,_⟩ := small_specs hq
  obtain ⟨he₀,heU⟩ := mem_Ioc.mp he
  have hqp : q < p := hqs.trans_lt ((B33FrozenData.small_le_big hn).trans_lt hpB)
  exact Nat.Coprime.mul_right ((Nat.coprime_primes hpP hqP).2 hqp.ne')
    (hpP.coprime_iff_not_dvd.2 (fun hd => (not_le_of_gt (heU.trans_lt hpU)) (Nat.le_of_dvd he₀ hd)))

theorem sharp_eq {n : ℕ} (hn : 1 ≤ n) :
    centeredMixed n = (2:ℂ)*(centered n (smallPrimes n) (largePrimes n) (sharp n):ℂ) := by
  let Q := smallPrimes n
  let P := largePrimes n
  rw [centered_formula hn,centered_kernel n Q P (sharp n) (fun _ _ _ _ _ _ _ h => sharp_lt h)]
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  calc
    _ = ∑ q ∈ Q,(vonMangoldt q:ℂ)*∑ e ∈ Ioc 0 (U n),(moebius e:ℂ)*
        ∑ p ∈ P,(vonMangoldt p:ℂ)*centeredRow n p q e := by
      simp only [Complex.ofReal_mul]
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      exact sum_congr rfl (fun p _ => by ring)
    _ = _ := by
      apply sum_congr rfl
      intro q hq
      apply congrArg (fun x : ℂ => (vonMangoldt q:ℂ)*x)
      apply sum_congr rfl
      intro e he
      apply congrArg (fun x : ℂ => (moebius e:ℂ)*x)
      apply sum_congr rfl
      intro p hp
      obtain ⟨hqP,_,_,hqN⟩ := small_specs hq
      have hP := (large_specs hp).1.pos
      have he₀ := (mem_Ioc.mp he).1
      rw [B33CenteredGrid.row_eq hqP.pos he₀ hqN (large_coprime hn hp hq he),mul_sum]
      apply sum_congr _ (fun _ _ => by unfold B33CenteredGrid.weight; ring)
      change (band n e).filter (fun u => includes n q p (common n e*u)) =
        (B33BoundaryReindex.cofactors n e).filter (sharp n q e p)
      ext u
      constructor
      · intro hu
        have hh : sharp n q e p u := mem_filter.mp hu
        exact mem_filter.mpr ⟨sharp_mem_cofactors he₀ hP hh,hh⟩
      · intro hu
        exact mem_filter.mpr (mem_filter.mp hu).2

def gridMixed (n H : ℕ) : ℂ :=
  (2:ℂ)*(centered n (smallPrimes n) (largePrimes n) (grid n H):ℂ)

theorem sharp_sub_grid {n : ℕ} (hn : 1 ≤ n) (H V : ℕ) :
    centeredMixed n-gridMixed n H =
      (2:ℂ)*((centered n (smallPrimes n) (largePrimes n) (lowerLost n H V)+
        centered n (smallPrimes n) (largePrimes n) (upperLost n H V):ℝ):ℂ) := by
  let Q := smallPrimes n
  let P := largePrimes n
  have hsharp := centered_partition n Q P (sharp n) (grid n H) (lost n H)
    (fun _ _ _ _ _ _ _ h => sharp_lt h) (sharp_split n H) (fun _ _ _ _ h hl => hl.2 h)
  have hlost := centered_partition n Q P (lost n H) (lowerLost n H V) (upperLost n H V)
    (fun _ _ _ _ _ _ _ h => sharp_lt h.1) (lost_split n H V) (fun _ _ _ _ h hl => hl.2 h.2)
  rw [sharp_eq hn,gridMixed,←mul_sub,←Complex.ofReal_sub,hsharp,add_sub_cancel_left,hlost]

theorem grid_error (a : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ H V : ℕ,n ≤ H*V → (V:ℝ) ≤ (n:ℝ)/(L n)^(2*a+68) →
      ‖centeredMixed n-gridMixed n H‖ ≤ 24*(n:ℝ)/(L n)^a := by
  filter_upwards [centered_shell_log_rates a,eventually_ge_atTop (1:ℕ)] with n h hn
  intro H V hHV hV
  let Q := smallPrimes n
  let P := largePrimes n
  have hQ : Q ⊆ Icc 1 n := by
    intro q hq
    obtain ⟨hqP,_,hqs,_⟩ := small_specs hq
    have hqn : small n ≤ n := Nat.floor_le_of_le
      (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))
    exact mem_Icc.mpr ⟨hqP.pos,hqs.trans hqn⟩
  have hq q (hq : q ∈ Q) : q.Prime ∧ U n < q ∧ q ≤ small n := by
    obtain ⟨hp,hu,hh,_⟩ := small_specs hq
    exact ⟨hp,hu,hh⟩
  have hp p (hp : p ∈ P) : 0 < p := (large_specs hp).1.pos
  have hlo := h Q P hQ hq hp (loShell n V) (loShellEnd n V) (lowerLost n H V)
    (lower_onShell n H V Q P) (fun q _ => (shell_width n V q).1.trans_le hV)
  have hhi := h Q P hQ hq hp (hiShell n V) (hiShellEnd n V) (upperLost n H V)
    (upper_onShell n H V Q P hHV) (fun q _ => (shell_width n V q).2.trans_le hV)
  rw [sharp_sub_grid hn H V,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    show ‖(2:ℂ)‖=2 by norm_num]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hlo hhi))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

def mesh (n : ℕ) : ℕ := ⌈2*(L n)^70⌉₊

set_option maxRecDepth 4096 in
theorem grid_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,‖centeredMixed n-gridMixed n (mesh n)‖ ≤ ε*(n:ℝ) := by
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop (24/ε)
  filter_upwards [grid_error 1,hlog,B33LogPower.eventually_log_le_rpow 70
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2)] with n he hlog hpow
  let V := ⌊(n:ℝ)/(L n)^70⌋₊
  have hL : 0 < L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hV : (V:ℝ) ≤ (n:ℝ)/(L n)^70 := Nat.floor_le (by positivity)
  have hV₁ : 2 ≤ (n:ℝ)/(L n)^70 := by
    apply (le_div_iff₀ (pow_pos hL _)).2
    rw [Real.rpow_one] at hpow
    linarith
  have hV₂ : (n:ℝ)/(L n)^70/2 ≤ V := by
    have hf := Nat.lt_floor_add_one ((n:ℝ)/(L n)^70)
    change (n:ℝ)/(L n)^70 < (V:ℝ)+1 at hf
    linarith
  have hprod : n ≤ mesh n*V := by
    have hm : 2*(L n)^70 ≤ (mesh n:ℝ) := Nat.le_ceil _
    have hh := mul_le_mul hm hV₂ (by positivity) (by positivity)
    have hh' : (n:ℝ) ≤ ((mesh n:ℝ)*(V:ℝ)) := calc
      _ = (2*(L n)^70)*((n:ℝ)/(L n)^70/2) := by field_simp
      _ ≤ _ := hh
    exact_mod_cast hh'
  have hh := he (mesh n) V hprod hV
  have hlarge : 24/ε ≤ L n := by
    change 24/ε ≤ Real.log (n:ℝ) at hlog
    unfold L
    linarith
  rw [pow_one] at hh
  apply hh.trans
  apply (div_le_iff₀ hL).2
  have hg := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 hlarge) (Nat.cast_nonneg n)
  linarith only [hg]

theorem frozen_iff_grid (hRH : RiemannHypothesis) :
    FrozenTarget ↔ lowerSmall (fun n => gridMixed n (mesh n)) :=
  (frozen_iff_centeredMixed hRH).trans (lowerSmall_transfer _ _ (fun _ => grid_small))

end
end B33FrozenGridReduction

end

section

namespace B33BadSourceEnvelope
open Finset Filter Real ArithmeticFunction B33BoundaryAssemble B33DivisorMoment
open B33RankinGeometrySource B33RankinPrincipalSource B33CompatibleGeometryCount
open B33FrozenData
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

theorem finite_log_envelope (a : ℕ) {N L H T E : ℝ}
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

theorem original_bad_centered (n : ℕ) (hn : 1 ≤ n) (P D : Finset ℕ) (mask : Mask)
    (hp : ∀ p ∈ P,0 < p) (hd : ∀ d ∈ D,0 < d)
    (hMask : onShell n (B33CenteredMixed.smallPrimes n) P (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    |centered n (B33CenteredMixed.smallPrimes n) P (badMask n D mask)| ≤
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
  have hG := compatible_bad_geometry n Q P D mask (fun q hqQ => (hq q hqQ).1.pos) hp hd
    (fun q hqQ => (hq q hqQ).2.2.2) hMask
  have hgeom : |geometry n Q P (badMask n D mask)| ≤ (L n)^2*sqrt
      (((n:ℝ)*(harmonic n:ℝ)*(∑ d ∈ D,1/(d:ℝ))+(small n:ℝ)*(D.card:ℝ))*
        ((n:ℝ)*(harmonic n:ℝ)^63)) := by
    apply hG.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg n)
      (pow_nonneg (real_harmonic_nonneg n) 63))
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrec
      (Nat.cast_nonneg n)) (sum_nonneg (fun _ _ => by positivity)))
      (mul_le_mul_of_nonneg_right hQc (Nat.cast_nonneg _))
  have hP := original_bad_principal n Q P D mask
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
    (P D : Finset ℕ) (mask : Mask) (hp : ∀ p ∈ P,0 < p) (hd : ∀ d ∈ D,0 < d)
    (hMask : onShell n (B33CenteredMixed.smallPrimes n) P (fun _ => 0) (fun _ => (n:ℤ)) mask)
    (hMass : (∑ d ∈ D,1/(d:ℝ)) ≤ 1/(L n^(a+40))^2)
    (hError : (small n:ℝ)*(D.card:ℝ) ≤ (n:ℝ)/(L n^(a+40))^2) :
    |centered n (B33CenteredMixed.smallPrimes n) P (badMask n D mask)| ≤ (n:ℝ)/(L n)^a := by
  exact (original_bad_centered n hn P D mask hp hd hMask).trans
    (finite_log_envelope a (Nat.cast_nonneg n) hL (real_harmonic_nonneg n)
      (harmonic_le_one_add_log n) (sum_nonneg (fun _ _ => by positivity)) hMass hError)

end
end B33BadSourceEnvelope

end

section

namespace B33CollisionDivisors

open Finset B33DivisorMoment
open scoped Classical
noncomputable section

def partners (D U H r : ℕ) : Finset ℕ :=
  (Ioc D U).filter (fun s => r ≤ s ∧ H*(s-r) ≤ r)

def pairs (D U H : ℕ) : Finset (ℕ×ℕ) :=
  ((Ioc D U) ×ˢ (Ioc D U)).filter (fun z => z.1 ≤ z.2 ∧ H*(z.2-z.1) ≤ z.1)

def products (D U H : ℕ) : Finset ℕ := (pairs D U H).image (fun z => z.1*z.2)

theorem partner_card (D U H r : ℕ) (hH : 0 < H) :
    (partners D U H r).card ≤ r/H+1 := by
  have hc : (partners D U H r).card ≤ (Icc 0 (r/H)).card := by
    apply card_le_card_of_injOn (fun s => s-r)
    · intro s hs
      obtain ⟨_,hrs,hsr⟩ := mem_filter.mp hs
      exact mem_Icc.mpr ⟨Nat.zero_le _,(Nat.le_div_iff_mul_le hH).mpr (by simpa [mul_comm] using hsr)⟩
    · intro s hs t ht hst
      have hrs := (mem_filter.mp hs).2.1
      have hrt := (mem_filter.mp ht).2.1
      change s-r=t-r at hst
      omega
  simpa only [Nat.card_Icc,Nat.sub_zero] using hc

theorem partner_reciprocal (D U H r : ℕ) (hH : 0 < H) (hr : 0 < r) :
    (∑ s ∈ partners D U H r,1/(s:ℝ)) ≤ 1/(H:ℝ)+1/(r:ℝ) := by
  have hrr : (0:ℝ) < r := by exact_mod_cast hr
  have hcast : ((r/H:ℕ):ℝ) ≤ (r:ℝ)/(H:ℝ) := Nat.cast_div_le
  calc
    _ ≤ ∑ _s ∈ partners D U H r,1/(r:ℝ) := by
      apply sum_le_sum
      intro s hs
      exact one_div_le_one_div_of_le hrr (by exact_mod_cast (mem_filter.mp hs).2.1)
    _ = ((partners D U H r).card:ℝ)/(r:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ (((r/H:ℕ):ℝ)+1)/(r:ℝ) := div_le_div_of_nonneg_right
      (by exact_mod_cast partner_card D U H r hH) hrr.le
    _ ≤ ((r:ℝ)/(H:ℝ)+1)/(r:ℝ) := div_le_div_of_nonneg_right
      (by linarith only [hcast]) hrr.le
    _ = _ := by field_simp

theorem pair_reciprocal (D U H : ℕ) (hH : 0 < H) :
    (∑ z ∈ pairs D U H,1/((z.1*z.2:ℕ):ℝ)) ≤
      (harmonic U:ℝ)/(H:ℝ)+2/((D:ℝ)+1) := by
  have hI : Ioc D U=Ioo D (U+1) := by ext r; simp only [mem_Ioc,mem_Ioo]; omega
  have hinv : (∑ r ∈ Ioc D U,(1/(r:ℝ))^2) ≤ 2/((D:ℝ)+1) := by
    rw [hI]
    simpa only [one_div,inv_pow] using (sum_Ioo_inv_sq_le (α:=ℝ) D (U+1))
  have hrec : (∑ r ∈ Ioc D U,1/(r:ℝ)) ≤ (harmonic U:ℝ) := by
    rw [real_harmonic_eq_sum]
    simpa only [one_div] using sum_le_sum_of_subset_of_nonneg
      (f:=fun r : ℕ => 1/(r:ℝ)) (Ioc_subset_Ioc (Nat.zero_le D) le_rfl)
      (fun _ _ _ => by positivity)
  calc
    _ = ∑ r ∈ Ioc D U,(1/(r:ℝ))*(∑ s ∈ partners D U H r,1/(s:ℝ)) := by
      unfold pairs partners
      rw [sum_filter,sum_product]
      apply sum_congr rfl
      intro r _
      rw [sum_filter,mul_sum]
      apply sum_congr rfl
      intro s _
      split_ifs <;> simp only [Nat.cast_mul,one_div,mul_inv_rev,mul_zero] <;> ring
    _ ≤ ∑ r ∈ Ioc D U,(1/(r:ℝ))*(1/(H:ℝ)+1/(r:ℝ)) := by
      apply sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left (partner_reciprocal D U H r hH
        ((Nat.zero_le D).trans_lt (mem_Ioc.mp hr).1)) (by positivity)
    _ = (∑ r ∈ Ioc D U,1/(r:ℝ))/(H:ℝ)+(∑ r ∈ Ioc D U,(1/(r:ℝ))^2) := by
      simp only [mul_add,sum_add_distrib,div_eq_mul_inv,sum_mul,pow_two,one_mul]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hrec (Nat.cast_nonneg H)) hinv

theorem product_reciprocal (D U H : ℕ) (hH : 0 < H) :
    (∑ d ∈ products D U H,1/(d:ℝ)) ≤
      (harmonic U:ℝ)/(H:ℝ)+2/((D:ℝ)+1) := by
  exact (sum_image_le_of_nonneg (s:=pairs D U H) (g:=fun z => z.1*z.2)
    (f:=fun d : ℕ => 1/(d:ℝ)) (fun _ _ => by positivity)).trans (pair_reciprocal D U H hH)

theorem product_bounds (D U H d : ℕ) (hd : d ∈ products D U H) : 0 < d ∧ d ≤ U^2 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  obtain ⟨hz,_⟩ := mem_filter.mp hz
  obtain ⟨hr,hs⟩ := mem_product.mp hz
  exact ⟨Nat.mul_pos ((Nat.zero_le D).trans_lt (mem_Ioc.mp hr).1)
    ((Nat.zero_le D).trans_lt (mem_Ioc.mp hs).1),
    by simpa only [pow_two] using Nat.mul_le_mul (mem_Ioc.mp hr).2 (mem_Ioc.mp hs).2⟩

theorem product_card (D U H : ℕ) : (products D U H).card ≤ U^2 := by
  have hsub : products D U H ⊆ Ioc 0 (U^2) := by
    intro d hd
    exact mem_Ioc.mpr (product_bounds D U H d hd)
  simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card hsub

theorem prime_coprime_product {q D U H d : ℕ} (hq : q.Prime) (hUq : U < q)
    (hd : d ∈ products D U H) : q.Coprime d := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  obtain ⟨hz,_⟩ := mem_filter.mp hz
  obtain ⟨hr,hs⟩ := mem_product.mp hz
  apply Nat.Coprime.mul_right
  · exact hq.coprime_iff_not_dvd.mpr (fun hdiv =>
      (not_le_of_gt ((mem_Ioc.mp hr).2.trans_lt hUq))
        (Nat.le_of_dvd ((Nat.zero_le D).trans_lt (mem_Ioc.mp hr).1) hdiv))
  · exact hq.coprime_iff_not_dvd.mpr (fun hdiv =>
      (not_le_of_gt ((mem_Ioc.mp hs).2.trans_lt hUq))
        (Nat.le_of_dvd ((Nat.zero_le D).trans_lt (mem_Ioc.mp hs).1) hdiv))

theorem same_cell_product (D U H T r s : ℕ)
    (hr : r ∈ Ioc D U) (hs : s ∈ Ioc D U) (hTr : T ≤ r) (hTs : T ≤ s)
    (hcell : B33MovingBoundaryGrid.cell T H r=B33MovingBoundaryGrid.cell T H s) :
    r*s ∈ products D U H := by
  have hgap (r s : ℕ) (hTr : T ≤ r) (hrs : r ≤ s)
      (hc : B33MovingBoundaryGrid.cell T H r=B33MovingBoundaryGrid.cell T H s) :
      H*(s-r) ≤ r := by
    have hrl := (B33MovingBoundaryGrid.anchors T H r).1
    have hsu := (B33MovingBoundaryGrid.anchors T H s).2
    rw [←hc] at hsu
    have hw := B33MovingBoundaryGrid.anchor_width (H:=H) hTr
    exact (Nat.mul_le_mul_left H (show s-r ≤
      B33MovingBoundaryGrid.right T H (B33MovingBoundaryGrid.cell T H r)-
        B33MovingBoundaryGrid.left T H (B33MovingBoundaryGrid.cell T H r) by omega)).trans hw
  rcases le_total r s with hrs | hsr
  · exact mem_image.mpr ⟨(r,s),mem_filter.mpr
      ⟨mem_product.mpr ⟨hr,hs⟩,hrs,hgap r s hTr hrs hcell⟩,rfl⟩
  · exact mem_image.mpr ⟨(s,r),mem_filter.mpr
      ⟨mem_product.mpr ⟨hs,hr⟩,hsr,hgap s r hTs hsr hcell.symm⟩,mul_comm s r⟩

end
end B33CollisionDivisors

end

section

namespace B33SmoothRankin
open Finset Real
open scoped Classical
noncomputable section

private def rankinWeight (β : ℝ) (d : ℕ) : ℝ := (d : ℝ)^(-1+β)

private theorem prime_rankin_small {p : ℕ} (hp : p.Prime) {β : ℝ} (hβ : β ≤ 1/2) :
    rankinWeight β p ≤ 3/4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hs : 4/3 ≤ Real.sqrt (p : ℝ) := by
    nlinarith [Real.sq_sqrt hp0, Real.sqrt_nonneg (p : ℝ)]
  calc
    _ ≤ (p : ℝ)^(-(1/2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (Real.sqrt (p : ℝ))⁻¹ := by rw [Real.rpow_neg hp0, ← Real.sqrt_eq_rpow]
    _ ≤ _ := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)

private theorem prime_rankin_pow (β : ℝ) (p j : ℕ) :
    rankinWeight β (p^j) = (rankinWeight β p)^j := by
  unfold rankinWeight
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]

theorem rankin_support_euler {β : ℝ} (hβ : β ≤ 1/2) (S T : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ d ∈ T, d ∈ Nat.factoredNumbers S) :
    (∑ d ∈ T, (d : ℝ)^(-1+β)) ≤
      Real.exp (4 * ∑ p ∈ S, (p : ℝ)^(-1+β)) := by
  let f := rankinWeight β
  have hf (d : ℕ) : 0 ≤ f d := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hf1 : f 1 = 1 := by simp [f,rankinWeight]
  have hmul {a b : ℕ} (_ : a.Coprime b) : f (a*b) = f a * f b := by
    dsimp [f,rankinWeight]
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
  have hgeom {p : ℕ} (hp : p.Prime) : Summable (fun j : ℕ => ‖f (p^j)‖) := by
    have hlt : f p < 1 := (prime_rankin_small hp hβ).trans_lt (by norm_num)
    simpa only [f,Real.norm_eq_abs,prime_rankin_pow,abs_of_nonneg (pow_nonneg (hf p) _)] using
      summable_geometric_of_lt_one (hf p) hlt
  obtain ⟨_,hprod⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf1 (fun h => hmul h) (fun hp => hgeom hp) S
  have hpure : S.filter Nat.Prime = S := filter_eq_self.mpr hS
  calc
    (∑ d ∈ T, f d) =
        ∑ d ∈ T.subtype (fun d => d ∈ Nat.factoredNumbers S), f d :=
      (sum_subtype_of_mem f hT).symm
    _ ≤ ∑' d : Nat.factoredNumbers S, f d := hprod.summable.sum_le_tsum _ (fun d _ => hf d)
    _ = ∏ p ∈ S, ∑' j : ℕ, f (p^j) := by rw [hprod.tsum_eq,hpure]
    _ ≤ ∏ p ∈ S, Real.exp (4 * f p) := by
      refine prod_le_prod₀ (fun p _ => tsum_nonneg fun j => hf (p^j)) fun p hp => ?_
      have hu := prime_rankin_small (hS p hp) hβ
      have hlt : f p < 1 := hu.trans_lt (by norm_num)
      simp only [f,prime_rankin_pow]
      rw [tsum_geometric_of_lt_one (hf p) hlt]
      calc
        (1 - f p)⁻¹ ≤ 1+4*f p := (inv_le_iff_one_le_mul₀ (sub_pos.mpr hlt)).mpr
          (by nlinarith [mul_nonneg (hf p) (show 0 ≤ 3-4*f p by linarith)])
        _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (4*f p)
    _ = _ := by rw [← Real.exp_sum, mul_sum]; rfl

def generatorPrimes (D : ℕ) : Finset ℕ := (Icc 2 D).filter Nat.Prime

def smoothTail (U N D : ℕ) : ℝ :=
  ∑ s ∈ (Ioc U N).filter (fun s => s ∈ Nat.factoredNumbers (generatorPrimes D)), 1/(s : ℝ)

theorem generator_mass (D : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hcut : β*Real.log D ≤ 1) :
    (∑ p ∈ generatorPrimes D, (p : ℝ)^(-1+β)) ≤
      Real.exp 1*(1+Real.log D) := by
  have hpoint (p : ℕ) (hp : p ∈ generatorPrimes D) :
      (p : ℝ)^(-1+β) ≤ Real.exp 1/(p : ℝ) := by
    obtain ⟨hpD,hprime⟩ := mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hpD' : (p : ℝ) ≤ D := by exact_mod_cast (mem_Icc.mp hpD).2
    have hl := Real.log_le_log hp0 hpD'
    have hexp : Real.exp (Real.log p*β) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hl hβ]
    rw [Real.rpow_add hp0,Real.rpow_neg_one,Real.rpow_def_of_pos hp0]
    simpa only [div_eq_mul_inv,mul_comm] using
      mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hp0.le)
  calc
    _ ≤ ∑ p ∈ generatorPrimes D, Real.exp 1/(p : ℝ) := sum_le_sum hpoint
    _ ≤ ∑ p ∈ Icc 1 D, Real.exp 1/(p : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      have hh := mem_Icc.mp (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨by omega,hh.2⟩
    _ = Real.exp 1*(harmonic D : ℝ) := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
        div_eq_mul_inv,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log D) (Real.exp_pos 1).le

theorem finite_smooth_rankin (U N D : ℕ) (hU : 0 < U) {β : ℝ}
    (hβ : 0 ≤ β) (hβhalf : β ≤ 1/2) :
    smoothTail U N D ≤ (U : ℝ)^(-β)*
      Real.exp (4*∑ p ∈ generatorPrimes D,(p : ℝ)^(-1+β)) := by
  let T := (Ioc U N).filter (fun s => s ∈ Nat.factoredNumbers (generatorPrimes D))
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hmass := rankin_support_euler hβhalf (generatorPrimes D) T
    (fun p hp => (mem_filter.mp hp).2) (fun s hs => (mem_filter.mp hs).2)
  calc
    _ ≤ (U : ℝ)^(-β)*(∑ s ∈ T,(s : ℝ)^(-1+β)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro s hs
      have hUs : (U : ℝ) ≤ s := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hs).1).1.le
      have hs0 : (0 : ℝ) < s := hU0.trans_le hUs
      have hpay : 1 ≤ (U : ℝ)^(-β)*(s : ℝ)^β := by
        rw [Real.rpow_neg hU0.le,←div_eq_inv_mul,
          le_div_iff₀ (Real.rpow_pos_of_pos hU0 _),one_mul]
        exact Real.rpow_le_rpow hU0.le hUs hβ
      calc
        _ ≤ (1/(s : ℝ))*((U : ℝ)^(-β)*(s : ℝ)^β) :=
          le_mul_of_one_le_right (by positivity) hpay
        _ = _ := by rw [Real.rpow_add hs0,Real.rpow_neg_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hU0.le _)

theorem smooth_tail_bound (U N D : ℕ) (hU : 0 < U) (hD : 2 ≤ Real.log D) :
    smoothTail U N D ≤
      Real.exp (-Real.log U/Real.log D+4*Real.exp 1*(1+Real.log D)) := by
  have hlog : 0 < Real.log (D : ℝ) := by linarith
  let β : ℝ := 1/Real.log D
  have hβ0 : 0 ≤ β := by dsimp [β]; positivity
  have hβhalf : β ≤ 1/2 := by
    dsimp [β]
    apply (div_le_iff₀ hlog).mpr
    linarith
  have hβcut : β*Real.log D ≤ 1 := by dsimp [β]; rw [div_mul_cancel₀ _ hlog.ne']
  have hm := generator_mass D hβ0 hβcut
  calc
    _ ≤ (U : ℝ)^(-β)*Real.exp (4*∑ p ∈ generatorPrimes D,(p : ℝ)^(-1+β)) :=
      finite_smooth_rankin U N D hU hβ0 hβhalf
    _ ≤ (U : ℝ)^(-β)*Real.exp (4*(Real.exp 1*(1+Real.log D))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm (by norm_num))
    _ = _ := by
      rw [Real.rpow_def_of_pos (by exact_mod_cast hU : (0 : ℝ) < U),←Real.exp_add]
      congr 1
      dsimp [β]
      ring

end
end B33SmoothRankin

end

section

namespace B33RankinSmoothGeometry

open Finset B33RankinGeometrySource B33RankinGeometryCount B33MovingBoundaryMass
open B33BoundaryAssemble B33FrozenData B33SmoothRankin B33DivisorMoment
open scoped Classical
noncomputable section

def badDivisors (U A D : ℕ) : Finset ℕ :=
  (Ioc U A).filter (fun s => s ∈ Nat.factoredNumbers (generatorPrimes D))

theorem bad_divisor_positive (U A D s : ℕ) (hs : s ∈ badDivisors U A D) : 0 < s :=
  (Nat.zero_le U).trans_lt (mem_Ioc.mp (mem_filter.mp hs).1).1

theorem bad_divisor_card (U A D : ℕ) : (badDivisors U A D).card ≤ A :=
  (card_le_card (filter_subset _ _)).trans (by simp only [Nat.card_Ioc]; omega)

theorem bad_divisor_reciprocal (U A D N : ℕ) (hAN : A ≤ N) :
    (∑ s ∈ badDivisors U A D,1/(s:ℝ)) ≤ smoothTail U N D := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  exact filter_subset_filter _ (Ioc_subset_Ioc_right hAN)

theorem prime_coprime_smooth {q s D : ℕ} (hq : q.Prime) (hDq : D < q)
    (hs : s ∈ Nat.factoredNumbers (generatorPrimes D)) : q.Coprime s := by
  apply hq.coprime_iff_not_dvd.mpr
  intro hdiv
  have hmem := Nat.mem_factoredNumbers'.mp hs q hq hdiv
  have hqD := (mem_Icc.mp (mem_filter.mp hmem).1).2
  omega

theorem original_smooth_geometry (n Qmax A D : ℕ) (Q P : Finset ℕ) (mask : Mask)
    (hQ : Q ⊆ Ioc 0 Qmax) (hQN : Qmax ≤ n) (hAN : A ≤ n) (hDU : D ≤ U n)
    (hq : ∀ q ∈ Q,q.Prime ∧ U n < q) (hp : ∀ p ∈ P,0 < p)
    (hMask : onShell n Q P (fun _ => 0) (fun _ => (n:ℤ)) mask) :
    |geometry n Q P (badMask n (badDivisors (U n) A D) mask)| ≤
      (B33RHKernelMain.L n)^2*Real.sqrt
        (((n:ℝ)*(harmonic n:ℝ)*smoothTail (U n) n D+(Qmax:ℝ)*(A:ℝ))*
          ((n:ℝ)*(harmonic n:ℝ)^63)) := by
  let B := badDivisors (U n) A D
  have hB (s : ℕ) (hs : s ∈ B) : 0 < s := bad_divisor_positive (U n) A D s hs
  have hcop (q : ℕ) (hqQ : q ∈ Q) (s : ℕ) (hs : s ∈ B) : q.Coprime s :=
    prime_coprime_smooth (hq q hqQ).1 (hDU.trans_lt (hq q hqQ).2) (mem_filter.mp hs).2
  have hrec : (∑ q ∈ Q,1/(q:ℝ)) ≤ (harmonic n:ℝ) := by
    rw [real_harmonic_eq_sum]
    simpa only [one_div] using sum_le_sum_of_subset_of_nonneg
      (f:=fun q : ℕ => 1/(q:ℝ)) (hQ.trans (Ioc_subset_Ioc_right hQN))
      (fun _ _ _ => by positivity)
  have hQc : (Q.card:ℝ) ≤ Qmax := by
    exact_mod_cast (card_le_card hQ).trans (by simp only [Nat.card_Ioc,Nat.sub_zero]; exact le_rfl)
  have hBc : (B.card:ℝ) ≤ A := by exact_mod_cast bad_divisor_card (U n) A D
  have htail₀ : 0 ≤ smoothTail (U n) n D := sum_nonneg (fun _ _ => by positivity)
  have hcount : (n:ℝ)*(∑ q ∈ Q,1/(q:ℝ))*(∑ s ∈ B,1/(s:ℝ))+
      (Q.card:ℝ)*(B.card:ℝ) ≤
        (n:ℝ)*(harmonic n:ℝ)*smoothTail (U n) n D+(Qmax:ℝ)*(A:ℝ) := by
    apply add_le_add
    · exact mul_le_mul
        (mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg n))
        (bad_divisor_reciprocal (U n) A D n hAN)
        (sum_nonneg (fun _ _ => by positivity))
        (mul_nonneg (Nat.cast_nonneg n) (real_harmonic_nonneg n))
    · exact mul_le_mul hQc hBc (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact (original_bad_geometry n Q P B mask (fun q hqQ => (hq q hqQ).1.pos) hp hB hcop hMask).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right hcount (mul_nonneg (Nat.cast_nonneg n)
        (pow_nonneg (real_harmonic_nonneg n) 63)))) (sq_nonneg _))

end
end B33RankinSmoothGeometry

end

section

namespace B33ThresholdDivisors

open Finset B33SmoothRankin B33RankinSmoothGeometry
open scoped Classical
noncomputable section

def edgeDivisors (U H : ℕ) : Finset ℕ :=
  (Ioc U (U+U/(H-1))).filter
    (fun m => m ∈ Nat.factoredNumbers (generatorPrimes U))

theorem edge_positive (U H m : ℕ) (hm : m ∈ edgeDivisors U H) : 0 < m :=
  (Nat.zero_le U).trans_lt (mem_Ioc.mp (mem_filter.mp hm).1).1

theorem edge_card (U H : ℕ) : (edgeDivisors U H).card ≤ U/(H-1) := by
  exact (card_le_card (filter_subset _ _)).trans
    (by simp only [Nat.card_Ioc,Nat.add_sub_cancel_left]; exact le_rfl)

theorem edge_reciprocal (U H : ℕ) (hU : 0 < U) :
    (∑ m ∈ edgeDivisors U H,1/(m:ℝ)) ≤ 1/((H-1:ℕ):ℝ) := by
  have hUr : (0:ℝ) < U := by exact_mod_cast hU
  calc
    _ ≤ ∑ _m ∈ edgeDivisors U H,1/(U:ℝ) := by
      apply sum_le_sum
      intro m hm
      exact one_div_le_one_div_of_le hUr
        (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hm).1).1.le)
    _ = ((edgeDivisors U H).card:ℝ)/(U:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ ((U/(H-1):ℕ):ℝ)/(U:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast edge_card U H) hUr.le
    _ ≤ ((U:ℝ)/((H-1:ℕ):ℝ))/(U:ℝ) := div_le_div_of_nonneg_right Nat.cast_div_le hUr.le
    _ = _ := by field_simp

theorem bounded_smooth (U x : ℕ) (hx : 0 < x) (hxU : x ≤ U) :
    x ∈ Nat.factoredNumbers (generatorPrimes U) := by
  apply Nat.mem_factoredNumbers'.mpr
  intro p hp hpdiv
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,(Nat.le_of_dvd hx hpdiv).trans hxU⟩,hp⟩

theorem threshold_change (U H r0 r d a : ℕ) (hH : 2 ≤ H)
    (hr0 : 0 < r0) (hr0r : r0 ≤ r) (hrU : r ≤ U) (hd : 0 < d)
    (hcell : H*(r-r0) ≤ r) (hleft : r0*d ≤ U) (hright : U < r*d)
    (hdiv : r*d ∣ a) :
    d ≤ U ∧ r*d ∈ edgeDivisors U H ∧ r*d ∣ a := by
  have hdU : d ≤ U := (Nat.le_mul_of_pos_left d hr0).trans hleft
  have hrr : 0 < r := hr0.trans_le hr0r
  have hwidth : (H-1)*(r*d-U) ≤ U := by
    have hprod : H*((r-r0)*d) ≤ r*d := by
      simpa only [mul_assoc] using Nat.mul_le_mul_right d hcell
    have heq : (r-r0)*d=r*d-r0*d := Nat.sub_mul r r0 d
    have hHd : H=(H-1)+1 := by omega
    have hsub₂ := Nat.sub_add_cancel hright.le
    rw [heq] at hprod
    have hdiff : (r*d-U)+(U-r0*d)=r*d-r0*d := by omega
    have hh : H*(r*d-U) ≤ r*d := calc
      _ ≤ H*((r*d-U)+(U-r0*d)) := Nat.mul_le_mul_left H (Nat.le_add_right _ _)
      _ = H*(r*d-r0*d) := by rw [hdiff]
      _ ≤ _ := hprod
    have hexp : (H-1)*(r*d-U)+(r*d-U)=H*(r*d-U) := calc
      _ = ((H-1)+1)*(r*d-U) := by ring
      _ = _ := by rw [←hHd]
    omega
  have hmU : r*d ≤ U+U/(H-1) := by
    have hh : r*d-U ≤ U/(H-1) := (Nat.le_div_iff_mul_le (by omega : 0 < H-1)).mpr
      (by simpa only [mul_comm] using hwidth)
    omega
  refine ⟨hdU,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hright,hmU⟩,?_⟩,hdiv⟩
  exact Nat.mul_mem_factoredNumbers (bounded_smooth U r hrr hrU) (bounded_smooth U d hd hdU)

theorem prime_coprime_edge {q U H m : ℕ} (hq : q.Prime) (hUq : U < q)
    (hm : m ∈ edgeDivisors U H) : q.Coprime m :=
  prime_coprime_smooth hq hUq (mem_filter.mp hm).2

theorem cell_threshold_change (U H T r d a : ℕ) (hH : 2 ≤ H) (hT : 0 < T)
    (hTr : T ≤ r) (hrU : r ≤ U) (hd : 0 < d)
    (hleft : B33MovingBoundaryGrid.left T H (B33MovingBoundaryGrid.cell T H r)*d ≤ U)
    (hright : U < r*d) (hdiv : r*d ∣ a) :
    d ≤ U ∧ r*d ∈ edgeDivisors U H ∧ r*d ∣ a := by
  let r0 := B33MovingBoundaryGrid.left T H (B33MovingBoundaryGrid.cell T H r)
  have hW : B33MovingBoundaryGrid.cellWidth T H ≤ T :=
    max_le hT (Nat.div_le_self _ _)
  have hW₀ : 0 < B33MovingBoundaryGrid.cellWidth T H :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hr0 : 0 < r0 := Nat.mul_pos (Nat.div_pos (hW.trans hTr) hW₀) hW₀
  have hrl := (B33MovingBoundaryGrid.anchors T H r).1
  have hru := (B33MovingBoundaryGrid.anchors T H r).2
  have hwidth := B33MovingBoundaryGrid.anchor_width (H:=H) hTr
  have hgap : H*(r-r0) ≤ r :=
    (Nat.mul_le_mul_left H (show r-r0 ≤
      B33MovingBoundaryGrid.right T H (B33MovingBoundaryGrid.cell T H r)-r0 by omega)).trans hwidth
  exact threshold_change U H r0 r d a hH hr0 hrl hrU hd hgap hleft hright hdiv

end
end B33ThresholdDivisors

end

section

namespace B33PrimeWindowGRH

open Finset ArithmeticFunction
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def primeWindow (n lo hi : ℕ) : Finset ℕ :=
  (Ico lo hi).filter (fun p => p.Prime ∧ p.Coprime n)

def primePrefix {c : ℕ} (χ : DirichletCharacter ℂ c) (N : ℕ) : ℂ :=
  ∑ p ∈ (range N).filter Nat.Prime,(vonMangoldt p:ℂ)*χ (p:ZMod c)

theorem prefix_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (N c : ℕ) [NeZero c],16 ≤ N → c ≤ N →
      ∀ χ : DirichletCharacter ℂ c,χ ≠ 1 →
      ‖primePrefix χ N‖ ≤ K*(Real.log N)^2*Real.sqrt N := by
  obtain ⟨K,hK,hb⟩ := TwistedGRH.sharp_twisted_bound hGRH
  refine ⟨K+2,by linarith,?_⟩
  intro N c inst hN hcN χ hχ
  let f : ℕ → ℂ := fun p => χ (p:ZMod c)*(vonMangoldt p:ℂ)
  have hf (p : ℕ) : ‖f p‖ ≤ vonMangoldt p := by
    dsimp only [f]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (DirichletCharacter.norm_le_one χ _)
  have hs := TwistedGRHResidue.prime_sum_norm_le N f hf
  have hlog : 1 ≤ Real.log (N:ℝ) := TwistedGRH.log_ge_one_of_16 (by exact_mod_cast hN)
  have hsharp : ‖∑ p ∈ range N,f p‖ ≤ K*Real.log N^2*Real.sqrt N := by
    simpa [f,TwistedGRH.exo] using hb N 0 hN (by norm_num) c χ hχ hcN
  have he : (∑ p ∈ (range N).filter Nat.Prime,f p)=primePrefix χ N := by
    exact sum_congr rfl (fun p _ => mul_comm _ _)
  rw [he] at hs
  have hlog2 : Real.log (N:ℝ) ≤ Real.log (N:ℝ)^2 := by nlinarith only [hlog]
  calc
    _ ≤ ‖∑ p ∈ range N,f p‖+2*Real.sqrt N*Real.log N := hs
    _ ≤ K*Real.log N^2*Real.sqrt N+2*Real.sqrt N*Real.log N^2 := add_le_add hsharp (mul_le_mul_of_nonneg_left hlog2 (by positivity))
    _ = _ := by ring

theorem window_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (n lo hi c : ℕ) [NeZero c],1 ≤ n → 16 ≤ lo → c ≤ lo →
      lo ≤ hi → hi ≤ n+1 → ∀ χ : DirichletCharacter ℂ c,χ ≠ 1 →
        ‖∑ p ∈ primeWindow n lo hi,(vonMangoldt p:ℂ)*χ (p:ZMod c)‖ ≤
          K*(L n)^2*Real.sqrt hi := by
  obtain ⟨K,hK,hp⟩ := prefix_bound hGRH
  refine ⟨2*K+1,by positivity,?_⟩
  intro n lo hi c inst hn hlo hc hlohi hhN χ hχ
  let f : ℕ → ℂ := fun p => (vonMangoldt p:ℂ)*χ (p:ZMod c)
  let P := (Ico lo hi).filter Nat.Prime
  let R := P.filter (fun p => ¬p.Coprime n)
  have hu : primeWindow n lo hi=P.filter (fun p => p.Coprime n) := by
    ext p
    simp [primeWindow,P,and_assoc]
  have he : (∑ p ∈ P,f p) = primePrefix χ hi-primePrefix χ lo := by
    simp only [P,primePrefix,sum_filter]
    exact sum_Ico_eq_sub (fun p => if p.Prime then f p else 0) hlohi
  have hrem : (∑ p ∈ primeWindow n lo hi,f p) =
      (∑ p ∈ P,f p)-(∑ p ∈ R,f p) := by
    rw [hu,←sum_filter_add_sum_filter_not P (fun p => p.Coprime n),add_sub_cancel_right]
  have hR : R ⊆ n.divisors := by
    intro p hR
    obtain ⟨hP,hno⟩ := mem_filter.mp hR
    have hprime := (mem_filter.mp hP).2
    exact Nat.mem_divisors.2 ⟨not_not.mp (fun hd => hno (hprime.coprime_iff_not_dvd.2 hd)),
      (Nat.zero_lt_of_lt hn).ne'⟩
  have hsmall : ‖∑ p ∈ R,f p‖ ≤ Real.log n := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ p ∈ R,vonMangoldt p := by
        apply sum_le_sum
        intro p _
        dsimp [f]
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
        exact mul_le_of_le_one_right vonMangoldt_nonneg (DirichletCharacter.norm_le_one χ _)
      _ ≤ ∑ p ∈ n.divisors,vonMangoldt p :=
        sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => vonMangoldt_nonneg)
      _ = _ := vonMangoldt_sum
  have hL : 1 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hhi : (1:ℝ) ≤ hi := by exact_mod_cast (show 1 ≤ hi by omega)
  have hloR : (1:ℝ) ≤ lo := by exact_mod_cast (show 1 ≤ lo by omega)
  have hLog : Real.log (hi:ℝ) ≤ L n := by
    have h1 : (0:ℝ)<n := by exact_mod_cast hn
    have h2 : (hi:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hhN
    have h := Real.log_le_log (show (0:ℝ)<hi by linarith) h2
    have hn1 : (n:ℝ)+1=(n:ℝ)*(1+(1/(n:ℝ))) := by field_simp
    rw [hn1,Real.log_mul h1.ne' (by positivity)] at h
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<1+(1/(n:ℝ)) by positivity)
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hd := one_div_le_one_div_of_le zero_lt_one hnR
    unfold L
    linarith
  have hmo (x : ℕ) (hx : 1 ≤ x) (hxh : x ≤ hi) :
      K*Real.log (x:ℝ)^2*Real.sqrt x ≤ K*(L n)^2*Real.sqrt hi := by
    have hxr : (1:ℝ) ≤ x := by exact_mod_cast hx
    have hh : (x:ℝ)≤hi := by exact_mod_cast hxh
    have hlogx := (Real.log_le_log (by linarith : (0:ℝ)<x) hh).trans hLog
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hxr) hlogx 2) hK.le)
      (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg _) (by positivity)
  have hlogR : Real.log (n:ℝ) ≤ (L n)^2*Real.sqrt hi := by
    have hs : 1 ≤ Real.sqrt (hi:ℝ) := (Real.sqrt_one).symm.trans_le (Real.sqrt_le_sqrt hhi)
    have hLlog : Real.log (n:ℝ) ≤ (L n)^2 := by unfold L at *; nlinarith only [hL]
    exact hLlog.trans (le_mul_of_one_le_right (sq_nonneg _) hs)
  rw [hrem,he]
  calc
    _ ≤ ‖primePrefix χ hi-primePrefix χ lo‖+‖∑ p ∈ R,f p‖ := norm_sub_le _ _
    _ ≤ (‖primePrefix χ hi‖+‖primePrefix χ lo‖)+Real.log n := add_le_add (norm_sub_le _ _) hsmall
    _ ≤ (K*(L n)^2*Real.sqrt hi+K*(L n)^2*Real.sqrt hi)+(L n)^2*Real.sqrt hi := add_le_add (add_le_add ((hp hi c (hlo.trans hlohi) (hc.trans hlohi) χ hχ).trans (hmo hi (by omega) le_rfl))
        ((hp lo c hlo hc χ hχ).trans (hmo lo (by omega) hlohi))) hlogR
    _ = _ := by ring

end
end B33PrimeWindowGRH

end

section

namespace B33GridPrimeWindow

open Finset ArithmeticFunction B33MovingBoundaryGrid B33CenteredMixed B33PrimeWindowGRH
open B33FrozenData (U big)
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def start (n q A H k : ℕ) : ℕ :=
  (max (max (big n:ℤ) (U n:ℤ)) (lowerProduct n q/(left A H k:ℤ))).toNat+1

def stop (n q A H k : ℕ) : ℕ :=
  (min (n:ℤ) (upperProduct n q/(right A H k:ℤ))).toNat+1

theorem stop_le (n q A H k : ℕ) : stop n q A H k ≤ n+1 := by
  unfold stop
  exact Nat.add_le_add_right (Int.toNat_le.mpr (min_le_left _ _)) _

theorem cell_window (n q A H k : ℕ) (hleft : 0 < left A H k) :
    (largePrimes n).filter (fun p => includesCell n q p A H k) =
      primeWindow n (start n q A H k) (stop n q A H k) := by
  have hright : 0 < right A H k :=
    hleft.trans_le (Nat.le_add_right _ _)
  have hlZ : (0:ℤ) < left A H k := by exact_mod_cast hleft
  have hrZ : (0:ℤ) < right A H k := by exact_mod_cast hright
  let a := max (max (big n:ℤ) (U n:ℤ)) (lowerProduct n q/(left A H k:ℤ))
  let b := min (n:ℤ) (upperProduct n q/(right A H k:ℤ))
  have ha : 0 ≤ a := (Int.natCast_nonneg (big n)).trans ((le_max_left _ _).trans (le_max_left _ _))
  ext p
  simp only [largePrimes,B33MixedPrimeScreening.primeBand,B33MixedPrimeScreening.upperBand,
    primeWindow,mem_filter,mem_Ioc,mem_Ico,includesCell,Nat.cast_mul]
  have h₁ : lowerProduct n q < (p:ℤ)*(left A H k:ℤ) ↔
      lowerProduct n q/(left A H k:ℤ) < p := (Int.ediv_lt_iff_lt_mul hlZ).symm
  have h₂ : (p:ℤ)*(right A H k:ℤ) ≤ upperProduct n q ↔
      (p:ℤ) ≤ upperProduct n q/(right A H k:ℤ) := (Int.le_ediv_iff_mul_le hrZ).symm
  rw [h₁,h₂]
  have hA : (((big n<p ∧ p≤n) ∧ U n<p) ∧ p.Prime ∧ p.Coprime n) ∧
        (lowerProduct n q/(left A H k:ℤ)<p ∧ (p:ℤ)≤upperProduct n q/(right A H k:ℤ)) ↔
      (a<p ∧ (p:ℤ)≤b) ∧ p.Prime ∧ p.Coprime n := by
    simp [a,b,max_lt_iff,le_min_iff]
    tauto
  refine hA.trans ?_
  have hstart : a.toNat+1 ≤ p ↔ a < (p:ℤ) := by
    have hh := Int.toNat_of_nonneg ha
    omega
  have hstop : ∀ h : a<(p:ℤ), p<b.toNat+1 ↔ (p:ℤ)≤b := by
    intro h
    by_cases hb : 0 ≤ b
    · have hh := Int.toNat_of_nonneg hb
      omega
    · have hp : 0 < p := by exact_mod_cast ha.trans_lt h
      have hbn : b.toNat=0 := Int.toNat_eq_zero.mpr (le_of_not_ge hb)
      have hb0 := lt_of_not_ge hb
      rw [hbn,zero_add]
      omega
  change ((a<(p:ℤ) ∧ (p:ℤ)≤b) ∧ p.Prime ∧ p.Coprime n) ↔
    ((a.toNat+1≤p ∧ p<b.toNat+1) ∧ p.Prime ∧ p.Coprime n)
  rw [hstart]
  by_cases h : a<(p:ℤ)
  · rw [hstop h]
  · simp [h]

theorem grid_character_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (n q A H k c : ℕ) [NeZero c],1 ≤ n →
      0 < left A H k → 16 ≤ start n q A H k → c ≤ start n q A H k →
      ∀ χ : DirichletCharacter ℂ c,χ ≠ 1 →
      ‖∑ p ∈ (largePrimes n).filter (fun p => includesCell n q p A H k),
          (vonMangoldt p:ℂ)*χ (p:ZMod c)‖ ≤ K*(L n)^2*Real.sqrt (stop n q A H k) := by
  obtain ⟨K,hK,h⟩ := window_bound hGRH
  refine ⟨K,hK,?_⟩
  intro n q A H k c inst hn hleft hlo hc χ hχ
  rw [cell_window n q A H k hleft]
  by_cases hI : start n q A H k ≤ stop n q A H k
  · exact h n _ _ c hn hlo hc hI (stop_le n q A H k) χ hχ
  · unfold primeWindow
    rw [Ico_eq_empty (not_lt_of_ge (le_of_not_ge hI)),filter_empty,sum_empty,norm_zero]
    have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
    positivity

end
end B33GridPrimeWindow

end

section

namespace B33DyadicPrimeWindow

open Finset ArithmeticFunction B33GridPrimeWindow B33CenteredMixed
open B33MovingBoundaryGrid B33RHKernelMain
open scoped Classical
noncomputable section

def primes (n q A H k P : ℕ) : Finset ℕ :=
  ((largePrimes n).filter (fun p => includesCell n q p A H k)).filter
    (fun p => p ∈ Ico P (2*P))

theorem primes_eq_window (n q A H k P : ℕ) (hleft : 0 < left A H k) :
    primes n q A H k P=B33PrimeWindowGRH.primeWindow n
      (max (start n q A H k) P) (min (stop n q A H k) (2*P)) := by
  unfold primes
  rw [cell_window n q A H k hleft]
  ext p
  simp only [B33PrimeWindowGRH.primeWindow,mem_filter,mem_Ico,max_le_iff,lt_min_iff]
  tauto

theorem character_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (n q A H k P c : ℕ) [NeZero c],1 ≤ n →
      0 < left A H k → 16 ≤ start n q A H k → c ≤ start n q A H k →
      ∀ χ : DirichletCharacter ℂ c,χ ≠ 1 →
      ‖∑ p ∈ primes n q A H k P,(vonMangoldt p:ℂ)*χ (p:ZMod c)‖ ≤
        K*(L n)^2*Real.sqrt (stop n q A H k) := by
  obtain ⟨K,hK,hwindow⟩ := B33PrimeWindowGRH.window_bound hGRH
  refine ⟨K,hK,?_⟩
  intro n q A H k P c inst hn hleft hlo hc χ hχ
  rw [primes_eq_window n q A H k P hleft]
  let lo := max (start n q A H k) P
  let hi := min (stop n q A H k) (2*P)
  by_cases hI : lo ≤ hi
  · have hb := hwindow n lo hi c hn (hlo.trans (le_max_left _ _))
      (hc.trans (le_max_left _ _)) hI
      ((min_le_left _ _).trans (stop_le n q A H k)) χ hχ
    exact hb.trans (by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.sqrt_le_sqrt
      exact_mod_cast (min_le_left (stop n q A H k) (2*P)))
  · change ‖∑ p ∈ B33PrimeWindowGRH.primeWindow n lo hi,
        (vonMangoldt p:ℂ)*χ (p:ZMod c)‖ ≤ _
    simp only [B33PrimeWindowGRH.primeWindow,Ico_eq_empty (not_lt_of_ge (le_of_not_ge hI)),
      filter_empty,sum_empty,norm_zero]
    positivity

end
end B33DyadicPrimeWindow

end

section

namespace B33RectangleEnergy

open Finset B33CenteredRectangleKernel B33DivisorMoment
open B33MovingBoundaryMass (tau)
open scoped Classical
noncomputable section

def rectangle (c r : ℕ) (A P : Finset ℕ) (x y : ℕ → ℂ) : ℂ :=
  ∑ p ∈ P,∑ u ∈ A,y p*x u*error c r p (u:ℤ)

theorem congruence {c : ℕ} [NeZero c] (r p u : ℕ) :
    ((c:ℤ) ∣ (r:ℤ)-(p:ℤ)*(u:ℤ)) ↔ (u:ZMod c)*(p:ZMod c)=(r:ZMod c) := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Int.cast_natCast,Int.cast_natCast,sub_eq_zero,mul_comm (p:ZMod c),eq_comm]

theorem norm_bound {c r lo hi : ℕ} [NeZero c] (A P : Finset ℕ) (hA : A ⊆ Ioc lo hi)
    (x y : ℕ → ℂ) (hr : IsUnit (r:ZMod c)) (hP : ∀ p ∈ P,IsUnit (p:ZMod c))
    (E : ℝ) (hE : 0 ≤ E)
    (hb : ∀ χ : DirichletCharacter ℂ c,χ ≠ 1 → ‖∑ p ∈ P,y p*χ (p:ZMod c)‖ ≤ E) :
    ‖rectangle c r A P x y‖ ≤
      E*Real.sqrt (((1+(hi-lo)/c:ℕ):ℝ)*(∑ u ∈ A,‖x u‖^2)) := by
  let A' := A.filter (fun u => u.Coprime c)
  have hA' : A' ⊆ Ioc lo hi := (filter_subset _ _).trans hA
  have ha (u : ℕ) (hu : u ∈ A') : IsUnit (u:ZMod c) :=
    (ZMod.isUnit_iff_coprime u c).2 (mem_filter.mp hu).2
  have hprincipal : (∑ p ∈ P,y p*(1:DirichletCharacter ℂ c) (p:ZMod c)) =
      ∑ p ∈ P,y p := by
    exact sum_congr rfl (fun p hp => by rw [MulChar.one_apply (hP p hp),mul_one])
  have hrect : rectangle c r A P x y =
      (∑ u ∈ A',∑ p ∈ P,if (u:ZMod c)*(p:ZMod c)=(r:ZMod c) then x u*y p else 0) -
        (∑ u ∈ A',x u)*(∑ p ∈ P,y p)/(c.totient:ℂ) := by
    unfold rectangle
    rw [sum_comm,sum_mul,sum_div]
    have hcut : (∑ u ∈ A,∑ p ∈ P,y p*x u*error c r p (u:ℤ)) =
        ∑ u ∈ A',∑ p ∈ P,y p*x u*error c r p (u:ℤ) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro u hu hu'
      have huc : ¬u.Coprime c := fun h => hu' (mem_filter.mpr ⟨hu,h⟩)
      have huN : ¬IsUnit (u:ZMod c) := fun h => huc ((ZMod.isUnit_iff_coprime u c).1 h)
      apply sum_eq_zero
      intro p _
      have hn : ¬(u:ZMod c)*(p:ZMod c)=(r:ZMod c) := by
        intro hh
        exact huN (isUnit_of_mul_isUnit_left (hh ▸ hr))
      unfold error
      rw [Int.natAbs_natCast,ite_eq_right huc,ite_eq_right (fun hh => hn ((congruence r p u).1 hh))]
      simp
    rw [hcut,←sum_sub_distrib]
    apply sum_congr rfl
    intro u hu
    have huc : u.Coprime c := (mem_filter.mp hu).2
    rw [mul_sum, sum_div, ←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    unfold error
    rw [Int.natAbs_natCast,ite_eq_left huc]
    by_cases h : (u:ZMod c)*(p:ZMod c)=(r:ZMod c)
    · rw [ite_eq_left h,ite_eq_left ((congruence r p u).2 h)]
      ring
    · rw [ite_eq_right h,ite_eq_right (fun hh => h ((congruence r p u).1 hh))]
      ring
  have h := B33UnbalancedRectangle.energy_bound A' P hA' x y (r:ZMod c) hr ha E hE hb
  rw [hprincipal,←hrect] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hE
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (by positivity)

theorem short_weight_energy {g V hi : ℕ} (hg : 0 < g) (A : Finset ℕ) (hA : A ⊆ Ioc 0 hi) :
    (∑ u ∈ A,‖(B33TrueShift.trunc V ((g*u:ℕ):ℤ):ℂ)‖^2) ≤
      (tau g)^2*((hi:ℝ)*(harmonic hi:ℝ)^3) := by
  calc
    _ ≤ ∑ u ∈ A,(tau g)^2*(tau u)^2 := by
      apply sum_le_sum
      intro u hu
      rw [Complex.norm_real,Real.norm_eq_abs,←mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (B33PrincipalBoundary.scaled_trunc_abs hg (mem_Ioc.mp (hA hu)).1) 2
    _ ≤ _ := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _)).trans
        (sum_divisor_second_power_le hi)

end
end B33RectangleEnergy

end

section

namespace B33CoarseProjection

open Finset B33CenteredRectangleKernel B33RectangleEnergy
open scoped Classical
noncomputable section

def coarse (q d a p : ℕ) (u : ℤ) : ℂ :=
  if u.natAbs.Coprime d then error q a p u/(d.totient:ℂ) else 0

def fine (q d a p : ℕ) (u : ℤ) : ℂ :=
  (if ((q*d:ℕ):ℤ) ∣ (a:ℤ)-(p:ℤ)*u then 1 else 0) -
    (if u.natAbs.Coprime d ∧ (q:ℤ) ∣ (a:ℤ)-(p:ℤ)*u then 1 else 0)/(d.totient:ℂ)

theorem kernel_split {q d a p : ℕ} (hqd : q.Coprime d) (u : ℤ) :
    error (q*d) a p u = fine q d a p u+coarse q d a p u := by
  unfold fine coarse error
  simp only [Nat.totient_mul hqd,Nat.cast_mul,Nat.coprime_mul_iff_right]
  by_cases hd : u.natAbs.Coprime d
  · have h₁ : (if u.natAbs.Coprime q ∧ u.natAbs.Coprime d then (1:ℂ) else 0) =
        (if u.natAbs.Coprime q then 1 else 0) := if_congr (and_iff_left hd) rfl rfl
    have h₂ : (if u.natAbs.Coprime d ∧ (q:ℤ) ∣ (a:ℤ)-(p:ℤ)*u then (1:ℂ) else 0) =
        (if (q:ℤ) ∣ (a:ℤ)-(p:ℤ)*u then 1 else 0) := if_congr (and_iff_right hd) rfl rfl
    rw [h₁,h₂,if_pos hd]
    ring
  · simp [hd]

def fineRectangle (q d a : ℕ) (A P : Finset ℕ) (x y : ℕ → ℂ) : ℂ :=
  ∑ p ∈ P,∑ u ∈ A,y p*x u*fine q d a p u

def coarseRectangle (q d a : ℕ) (A P : Finset ℕ) (x y : ℕ → ℂ) : ℂ :=
  rectangle q a (A.filter (fun u => u.Coprime d)) P x y/(d.totient:ℂ)

theorem rectangle_split {q d a : ℕ} (hqd : q.Coprime d) (A P : Finset ℕ) (x y : ℕ → ℂ) :
    rectangle (q*d) a A P x y =
      fineRectangle q d a A P x y+coarseRectangle q d a A P x y := by
  unfold fineRectangle coarseRectangle rectangle
  simp_rw [kernel_split hqd,mul_add,sum_add_distrib]
  congr 1
  simp only [sum_div,sum_filter]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro u _
  unfold coarse
  rw [Int.natAbs_natCast]
  split_ifs with h <;> simp [mul_div_assoc]

end
end B33CoarseProjection

end

section

namespace B33FrozenRectangles

open Finset ArithmeticFunction
open B33FrozenData (U B3)
open B33CenteredMixed (largePrimes smallPrimes)
open B33FrozenGridMasks B33MovingBoundaryGrid B33MixedConductorForm
open B33FrozenGridReduction (gridMixed mesh)
open scoped Classical
noncomputable section

def dyadicRange (n : ℕ) : Finset ℕ := range ((B3 n).log2+1)

def cofactorsAt (n e j : ℕ) : Finset ℕ :=
  (band n e).filter (fun u => (common n e*u).log2=j)

def rectangleAt (n q e H j k : ℕ) : ℂ :=
  B33RectangleEnergy.rectangle (modulus n q e) (residue n e)
    ((cofactorsAt n e j).filter (fun u => cell (2^j) H (common n e*u)=k))
    ((largePrimes n).filter (fun p => includesCell n q p (2^j) H k))
    (fun u => (B33TrueShift.trunc (U n) ((common n e*u:ℕ):ℤ):ℂ))
    (fun p => (vonMangoldt p:ℂ))

theorem cofactor_pos {n e u : ℕ} (hu : u ∈ band n e) : 0 < u :=
  (Nat.zero_le _).trans_lt (mem_Ioc.mp hu).1

theorem dyadic_index {n e u : ℕ} (he : 0 < e) (hu : u ∈ band n e) :
    (common n e*u).log2 ∈ dyadicRange n := by
  have hg := Nat.gcd_pos_of_pos_right n he
  have hB : common n e*u ≤ B3 n := calc
    _ = u*common n e := Nat.mul_comm _ _
    _ ≤ _ := (Nat.le_div_iff_mul_le hg).1 (mem_Ioc.mp hu).2
  have hpos := Nat.mul_pos hg (cofactor_pos hu)
  have hB₀ := hpos.trans_le hB
  exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_log2 hB₀.ne').2
    ((Nat.log2_self_le hpos.ne').trans hB)))

theorem dyadic_upper {n e j u : ℕ} (hu : u ∈ cofactorsAt n e j) :
    common n e*u < 2*(2^j) := by
  have h := Nat.lt_log2_self (n := common n e*u)
  rw [(mem_filter.mp hu).2,pow_succ,Nat.mul_comm (2^j) 2] at h
  exact h

theorem grid_formula (n H : ℕ) (hH : 0 < H) :
    gridMixed n H = (2:ℂ)*
      (∑ q ∈ smallPrimes n,(vonMangoldt q:ℂ)*∑ e ∈ Ioc 0 (U n),(moebius e:ℂ)*
        ∑ j ∈ dyadicRange n,∑ k ∈ range (4*H),rectangleAt n q e H j k) := by
  rw [gridMixed,B33BoundaryAssemble.centered_kernel _ _ _ _ (fun _ _ _ _ _ _ _ h =>
    sharp_lt (grid_sharp h))]
  apply congrArg (fun z : ℂ => (2:ℂ)*z)
  apply sum_congr rfl
  intro q hq
  apply congrArg (fun z : ℂ => (vonMangoldt q:ℂ)*z)
  apply sum_congr rfl
  intro e he
  apply congrArg (fun z : ℂ => (moebius e:ℂ)*z)
  let P := largePrimes n
  let g := common n e
  let W (p u : ℕ) := B33CenteredGrid.weight n p q e u
  have he₀ := (mem_Ioc.mp he).1
  calc
    _ = ∑ p ∈ P,∑ u ∈ band n e,
      (if includesCell n q p (dyadic (g*u)) H (cell (dyadic (g*u)) H (g*u)) then W p u else 0) := by
      apply sum_congr rfl
      intro p hp
      rw [←sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext u
      constructor
      · intro hu
        exact mem_filter.mpr (mem_filter.mp hu).2
      · intro hu
        have hh : grid n H q e p u := mem_filter.mp hu
        have hp₀ := (B33FrozenGridReduction.large_specs hp).1.pos
        exact mem_filter.mpr ⟨sharp_mem_cofactors he₀ hp₀ (grid_sharp hh),hh⟩
    _ = ∑ j ∈ dyadicRange n,∑ p ∈ P,∑ u ∈ cofactorsAt n e j,
      (if includesCell n q p (2^j) H (cell (2^j) H (g*u)) then W p u else 0) := by
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [←sum_fiberwise_of_maps_to (fun u hu => dyadic_index he₀ hu)]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro u hu
      unfold dyadic
      rw [(mem_filter.mp hu).2]
    _ = _ := by
      apply sum_congr rfl
      intro j _
      exact grid_sum n q g (2^j) H hH P (cofactorsAt n e j)
        (fun u hu => dyadic_upper hu) W

def rectangleSum (n : ℕ) : ℂ :=
  (2:ℂ)*(∑ q ∈ smallPrimes n,(vonMangoldt q:ℂ)*∑ e ∈ Ioc 0 (U n),(moebius e:ℂ)*
    ∑ j ∈ dyadicRange n,∑ k ∈ range (4*mesh n),rectangleAt n q e (mesh n) j k)

theorem frozen_iff_rectangles (hRH : RiemannHypothesis) :
    B33TargetBridge.FrozenTarget ↔ B33TargetBridge.lowerSmall rectangleSum := by
  have hmesh (n : ℕ) : 0 < mesh n := by
    apply Nat.ceil_pos.mpr
    have hL : 0 < B33RHKernelMain.L n := by
      unfold B33RHKernelMain.L
      linarith [Real.log_natCast_nonneg n]
    positivity
  have hfun : (fun n => gridMixed n (mesh n)) = rectangleSum := by
    funext n
    exact grid_formula n (mesh n) (hmesh n)
  rw [←hfun]
  exact B33FrozenGridReduction.frozen_iff_grid hRH

end
end B33FrozenRectangles

end

section

namespace B33FrozenRectangleGRH

open Finset ArithmeticFunction B33MovingBoundaryGrid B33FrozenRectangles B33GridPrimeWindow
open B33MixedConductorForm B33FrozenGridReduction
open B33FrozenData (U)
open B33FrozenGridMasks (band)
open B33CenteredMixed (largePrimes smallPrimes)
open B33RHKernelMain (L)
open B33MovingBoundaryMass (tau)
open scoped Classical
noncomputable section

def cofactorUpper (n e j : ℕ) : ℕ := 2*(2^j)/common n e

theorem left_pos_of_nonempty {n e H j k : ℕ} (he : 0 < e)
    (hA : ((cofactorsAt n e j).filter (fun u => cell (2^j) H (common n e*u)=k)).Nonempty) :
    0 < left (2^j) H k := by
  obtain ⟨u,hu⟩ := hA
  obtain ⟨huA,hk⟩ := mem_filter.mp hu
  obtain ⟨huB,hj⟩ := mem_filter.mp huA
  have hg := Nat.gcd_pos_of_pos_right n he
  have hz := Nat.mul_pos hg (cofactor_pos huB)
  have ha := Nat.log2_self_le hz.ne'
  change 2^(common n e*u).log2 ≤ common n e*u at ha
  rw [hj] at ha
  have hM : cellWidth (2^j) H ≤ 2^j :=
    max_le (Nat.one_le_pow _ _ (by decide)) (Nat.div_le_self _ _)
  have hM₀ : 0 < cellWidth (2^j) H := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hk₀ : 0 < k := hk ▸ Nat.div_pos (hM.trans ha) hM₀
  exact Nat.mul_pos hk₀ hM₀

theorem rectangle_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ (n q e H j k : ℕ),1 ≤ n → q ∈ smallPrimes n →
      e ∈ Ioc 0 (U n) → 16 ≤ start n q (2^j) H k →
      modulus n q e ≤ start n q (2^j) H k →
      ‖rectangleAt n q e H j k‖ ≤
        (K*(L n)^2*Real.sqrt (stop n q (2^j) H k))*
          Real.sqrt (((1+cofactorUpper n e j/modulus n q e:ℕ):ℝ)*
            ((tau (common n e))^2*((cofactorUpper n e j:ℝ)*(harmonic (cofactorUpper n e j):ℝ)^3))) := by
  obtain ⟨K,hK,hchar⟩ := grid_character_bound hGRH
  refine ⟨K,hK,?_⟩
  intro n q e H j k hn hq he hlo hc
  let g := common n e
  let c := modulus n q e
  let A := (cofactorsAt n e j).filter (fun u => cell (2^j) H (g*u)=k)
  let P := (largePrimes n).filter (fun p => includesCell n q p (2^j) H k)
  let hi := cofactorUpper n e j
  let E := K*(L n)^2*Real.sqrt (stop n q (2^j) H k)
  obtain ⟨hqP,_,_,hqN⟩ := small_specs hq
  have he₀ := (mem_Ioc.mp he).1
  have hg := Nat.gcd_pos_of_pos_right n he₀
  have hE : 0 ≤ E := by dsimp [E]; positivity
  by_cases hA : A.Nonempty
  · let : NeZero c := ⟨(mod_positive hqP.pos he₀).ne'⟩
    have hr : IsUnit (residue n e:ZMod c) :=
      (ZMod.isUnit_iff_coprime _ _).2 (residue_coprime hqN he₀)
    have hP (p : ℕ) (hp : p ∈ P) : IsUnit (p:ZMod c) :=
      (ZMod.isUnit_iff_coprime _ _).2 ((large_coprime hn (mem_filter.mp hp).1 hq he).coprime_dvd_right
        ⟨g,(modulus_mul_common n q e).symm⟩)
    have hsub : A ⊆ Ioc 0 hi := by
      intro u hu
      have huA := (mem_filter.mp hu).1
      have hupper : u*g ≤ 2*(2^j) := (Nat.mul_comm _ _).trans_le (dyadic_upper huA).le
      exact mem_Ioc.mpr ⟨cofactor_pos (mem_filter.mp huA).1,(Nat.le_div_iff_mul_le hg).2 hupper⟩
    have hleft := left_pos_of_nonempty he₀ hA
    have hb := B33RectangleEnergy.norm_bound A P hsub
      (fun u => (B33TrueShift.trunc (U n) ((g*u:ℕ):ℤ):ℂ)) (fun p => (vonMangoldt p:ℂ))
      hr hP E hE (hchar n q (2^j) H k c hn hleft hlo hc)
    apply hb.trans
    rw [Nat.sub_zero]
    apply mul_le_mul_of_nonneg_left _ hE
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (B33RectangleEnergy.short_weight_energy hg A hsub) (by positivity)
  · have hEmpty := not_nonempty_iff_eq_empty.mp hA
    have hZero : rectangleAt n q e H j k = 0 := by
      unfold rectangleAt B33RectangleEnergy.rectangle
      change (∑ p ∈ P,∑ u ∈ A,_) = 0
      simp [hEmpty]
    rw [hZero,norm_zero]
    exact mul_nonneg hE (Real.sqrt_nonneg _)

end
end B33FrozenRectangleGRH

end

section

namespace B33LowConductor

open Finset Filter Real B33GridPrimeWindow B33MixedConductorForm B33FrozenRectangleGRH
open B33FrozenData (U big)
open B33CenteredMixed (smallPrimes)
open B33FrozenRectangles (rectangleAt)
open B33RHKernelMain (L)
open B33MovingBoundaryMass (tau)
noncomputable section

theorem big_lt_start (n q A H k : ℕ) : big n < start n q A H k := by
  unfold start
  apply Nat.lt_succ_of_le
  have h : (big n:ℤ) ≤ max (max (big n:ℤ) (U n:ℤ))
      (B33MovingBoundaryGrid.lowerProduct n q/(B33MovingBoundaryGrid.left A H k:ℤ)) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hh := Int.toNat_le_toNat h
  simpa only [Int.toNat_natCast] using hh

theorem modulus_le_start {n q e A H k : ℕ} (hlow : ((q*e:ℕ):ℝ) ≤ (n:ℝ)^(59/128:ℝ)) :
    modulus n q e ≤ start n q A H k := by
  have hc : modulus n q e ≤ q*e := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
  have hf : big n+1 ≤ start n q A H k := big_lt_start n q A H k
  have hqR : ((q*e:ℕ):ℝ) ≤ (start n q A H k:ℝ) := calc
    _ ≤ (n:ℝ)^(59/128:ℝ) := hlow
    _ ≤ ((big n:ℝ)+1) := (Nat.lt_floor_add_one ((n:ℝ)^(59/128:ℝ))).le
    _ ≤ _ := by exact_mod_cast hf
  exact hc.trans (by exact_mod_cast hqR)

theorem low_rectangle_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ᶠ n : ℕ in atTop,∀ q e H j k : ℕ,
      q ∈ smallPrimes n → e ∈ Ioc 0 (U n) → ((q*e:ℕ):ℝ) ≤ (n:ℝ)^(59/128:ℝ) →
      ‖rectangleAt n q e H j k‖ ≤
        (K*(L n)^2*Real.sqrt (stop n q (2^j) H k))*
          Real.sqrt (((1+cofactorUpper n e j/modulus n q e:ℕ):ℝ)*
            ((tau (common n e))^2*((cofactorUpper n e j:ℝ)*(harmonic (cofactorUpper n e j):ℝ)^3))) := by
  obtain ⟨K,hK,hb⟩ := rectangle_bound hGRH
  refine ⟨K,hK,?_⟩
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hfun := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 59/128)).comp hcast
  have hbig : ∀ᶠ n : ℕ in atTop, (16:ℝ) ≤ (n:ℝ)^(59/128:ℝ) :=
    hfun.eventually_ge_atTop (16:ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ),hbig] with n hn hbig
  intro q e H j k hq he hlow
  have hs : 16 ≤ start n q (2^j) H k := by
    have hf : big n+1 ≤ start n q (2^j) H k := big_lt_start n q (2^j) H k
    have h : (n:ℝ)^(59/128:ℝ) ≤ (start n q (2^j) H k:ℝ) :=
      (Nat.lt_floor_add_one ((n:ℝ)^(59/128:ℝ))).le.trans (by exact_mod_cast hf)
    exact_mod_cast hbig.trans h
  exact hb n q e H j k hn hq he hs (modulus_le_start hlow)

end
end B33LowConductor

end

section

namespace B33CoarseRectangleGRH

open Finset Filter ArithmeticFunction B33MixedConductorForm B33FrozenRectangles
open B33FrozenGridReduction B33FrozenRectangleGRH B33GridPrimeWindow
open B33CenteredMixed (smallPrimes largePrimes)
open B33FrozenData (U big)
open B33MovingBoundaryGrid (cell includesCell)
open B33MovingBoundaryMass (tau)
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def coarseAt (n q e H j k : ℕ) : ℂ :=
  B33CoarseProjection.coarseRectangle q (e/common n e) (residue n e)
    ((cofactorsAt n e j).filter (fun u => cell (2^j) H (common n e*u)=k))
    ((largePrimes n).filter (fun p => includesCell n q p (2^j) H k))
    (fun u => (B33TrueShift.trunc (U n) ((common n e*u:ℕ):ℤ):ℂ))
    (fun p => (vonMangoldt p:ℂ))

def fineAt (n q e H j k : ℕ) : ℂ :=
  B33CoarseProjection.fineRectangle q (e/common n e) (residue n e)
    ((cofactorsAt n e j).filter (fun u => cell (2^j) H (common n e*u)=k))
    ((largePrimes n).filter (fun p => includesCell n q p (2^j) H k))
    (fun u => (B33TrueShift.trunc (U n) ((common n e*u:ℕ):ℤ):ℂ))
    (fun p => (vonMangoldt p:ℂ))

theorem small_factor_coprime {n q e : ℕ} (hq : q ∈ smallPrimes n) (he : e ∈ Ioc 0 (U n)) :
    q.Coprime (e/common n e) := by
  obtain ⟨hp,hU,_,_⟩ := small_specs hq
  obtain ⟨he₀,heU⟩ := mem_Ioc.mp he
  have hqe : q.Coprime e := hp.coprime_iff_not_dvd.2
    (fun hd => not_lt_of_ge (Nat.le_of_dvd he₀ hd) (heU.trans_lt hU))
  exact hqe.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))

theorem rectangle_split {n q e H j k : ℕ} (hq : q ∈ smallPrimes n) (he : e ∈ Ioc 0 (U n)) :
    rectangleAt n q e H j k=fineAt n q e H j k+coarseAt n q e H j k :=
  B33CoarseProjection.rectangle_split (small_factor_coprime hq he) _ _ _ _

theorem coarse_rectangle_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ᶠ n : ℕ in atTop,∀ q e H j k : ℕ,
      q ∈ smallPrimes n → e ∈ Ioc 0 (U n) →
      ‖coarseAt n q e H j k‖ ≤
        ((K*(L n)^2*Real.sqrt (stop n q (2^j) H k))*
          Real.sqrt (((1+cofactorUpper n e j/q:ℕ):ℝ)*
            ((tau (common n e))^2*((cofactorUpper n e j:ℝ)*(harmonic (cofactorUpper n e j):ℝ)^3)))) /
          ((e/common n e).totient:ℝ) := by
  obtain ⟨K,hK,hχ⟩ := grid_character_bound hGRH
  refine ⟨K,hK,?_⟩
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hfun := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<59/128)).comp hcast
  have hbig : ∀ᶠ n : ℕ in atTop,(16:ℝ)≤(n:ℝ)^(59/128:ℝ) :=
    hfun.eventually_ge_atTop (16:ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ),hbig] with n hn hbig
  intro q e H j k hq he
  let g := common n e
  let d := e/g
  let T := (cofactorsAt n e j).filter (fun u => cell (2^j) H (g*u)=k)
  let A := T.filter (fun u => u.Coprime d)
  let P := (largePrimes n).filter (fun p => includesCell n q p (2^j) H k)
  let t := cofactorUpper n e j
  let E := K*(L n)^2*Real.sqrt (stop n q (2^j) H k)
  obtain ⟨hqP,_,hqs,hqN⟩ := small_specs hq
  have he₀ := (mem_Ioc.mp he).1
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n he₀
  have hs := B33LowConductor.big_lt_start n q (2^j) H k
  have hs₁ : 16 ≤ start n q (2^j) H k := by
    have hh : (n:ℝ)^(59/128:ℝ) ≤ (start n q (2^j) H k:ℝ) :=
      (Nat.lt_floor_add_one ((n:ℝ)^(59/128:ℝ))).le.trans (by exact_mod_cast hs)
    exact_mod_cast hbig.trans hh
  have hs₂ : q ≤ start n q (2^j) H k :=
    (hqs.trans (B33FrozenData.small_le_big hn)).trans hs.le
  have hE : 0≤E := by dsimp [E]; positivity
  change ‖B33RectangleEnergy.rectangle q (residue n e) A P
    (fun u => (B33TrueShift.trunc (U n) ((g*u:ℕ):ℤ):ℂ)) (fun p => (vonMangoldt p:ℂ)) /
      (d.totient:ℂ)‖ ≤ _ / (d.totient:ℝ)
  rw [norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hT : T.Nonempty
  · letI : NeZero q := ⟨hqP.ne_zero⟩
    have hqdiv : q ∣ modulus n q e := dvd_mul_right q d
    have hr : IsUnit (residue n e:ZMod q) :=
      (ZMod.isUnit_iff_coprime _ _).2 ((residue_coprime hqN he₀).coprime_dvd_right hqdiv)
    have hp (p : ℕ) (hp : p ∈ P) : IsUnit (p:ZMod q) :=
      (ZMod.isUnit_iff_coprime _ _).2 ((large_coprime hn (mem_filter.mp hp).1 hq he).coprime_dvd_right
        (dvd_mul_right q e))
    have hsub : A ⊆ Ioc 0 t := by
      intro u hu
      have huA := (mem_filter.mp (mem_filter.mp hu).1).1
      have hupper : u*g ≤ 2*(2^j) := (Nat.mul_comm _ _).trans_le (dyadic_upper huA).le
      exact mem_Ioc.mpr ⟨cofactor_pos (mem_filter.mp huA).1,(Nat.le_div_iff_mul_le hg).2 hupper⟩
    have hleft := left_pos_of_nonempty he₀ hT
    have hb := B33RectangleEnergy.norm_bound A P hsub
      (fun u => (B33TrueShift.trunc (U n) ((g*u:ℕ):ℤ):ℂ)) (fun p => (vonMangoldt p:ℂ))
      hr hp E hE (hχ n q (2^j) H k q hn hleft hs₁ hs₂)
    apply hb.trans
    rw [Nat.sub_zero]
    apply mul_le_mul_of_nonneg_left _ hE
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (B33RectangleEnergy.short_weight_energy hg A hsub) (by positivity)
  · have hEmpty := not_nonempty_iff_eq_empty.mp hT
    have hAE : A=∅ := by simp [A,hEmpty]
    unfold B33RectangleEnergy.rectangle
    rw [hAE]
    simp only [sum_empty,sum_const_zero,norm_zero]
    exact mul_nonneg hE (Real.sqrt_nonneg _)

end
end B33CoarseRectangleGRH

end

section

namespace B33DyadicCoarseRectangle

open Finset Filter ArithmeticFunction B33MixedConductorForm B33FrozenRectangles
open B33FrozenGridReduction B33FrozenRectangleGRH B33GridPrimeWindow
open B33CenteredMixed B33FrozenData B33MovingBoundaryGrid B33MovingBoundaryMass
open B33RHKernelMain (L)
open scoped Classical
noncomputable section

def coarseAt (n q e H j k P : ℕ) : ℂ :=
  B33CoarseProjection.coarseRectangle q (e/common n e) (residue n e)
    ((cofactorsAt n e j).filter (fun u => cell (2^j) H (common n e*u)=k))
    (B33DyadicPrimeWindow.primes n q (2^j) H k P)
    (fun u => (B33TrueShift.trunc (U n) ((common n e*u:ℕ):ℤ):ℂ))
    (fun p => (vonMangoldt p:ℂ))

def fineAt (n q e H j k P : ℕ) : ℂ :=
  B33CoarseProjection.fineRectangle q (e/common n e) (residue n e)
    ((cofactorsAt n e j).filter (fun u => cell (2^j) H (common n e*u)=k))
    (B33DyadicPrimeWindow.primes n q (2^j) H k P)
    (fun u => (B33TrueShift.trunc (U n) ((common n e*u:ℕ):ℤ):ℂ))
    (fun p => (vonMangoldt p:ℂ))

def rectangleAt (n q e H j k P : ℕ) : ℂ :=
  B33RectangleEnergy.rectangle (modulus n q e) (residue n e)
    ((cofactorsAt n e j).filter (fun u => cell (2^j) H (common n e*u)=k))
    (B33DyadicPrimeWindow.primes n q (2^j) H k P)
    (fun u => (B33TrueShift.trunc (U n) ((common n e*u:ℕ):ℤ):ℂ))
    (fun p => (vonMangoldt p:ℂ))

theorem rectangle_split {n q e H j k P : ℕ}
    (hq : q ∈ smallPrimes n) (he : e ∈ Ioc 0 (U n)) :
    rectangleAt n q e H j k P=fineAt n q e H j k P+coarseAt n q e H j k P :=
  B33CoarseProjection.rectangle_split (B33CoarseRectangleGRH.small_factor_coprime hq he) _ _ _ _

theorem coarse_rectangle_bound (hGRH : TwistedGRH.GRHH) :
    ∃ K : ℝ,0 < K ∧ ∀ᶠ n : ℕ in atTop,∀ q e H j k P : ℕ,
      q ∈ smallPrimes n → e ∈ Ioc 0 (U n) →
      ‖coarseAt n q e H j k P‖ ≤
        ((K*(L n)^2*Real.sqrt (stop n q (2^j) H k))*
          Real.sqrt (((1+cofactorUpper n e j/q:ℕ):ℝ)*
            ((tau (common n e))^2*((cofactorUpper n e j:ℝ)*
              (harmonic (cofactorUpper n e j):ℝ)^3)))) / ((e/common n e).totient:ℝ) := by
  obtain ⟨K,hK,hχ⟩ := B33DyadicPrimeWindow.character_bound hGRH
  refine ⟨K,hK,?_⟩
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hfun := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<59/128)).comp hcast
  have hbig : ∀ᶠ n : ℕ in atTop,(16:ℝ) ≤ (n:ℝ)^(59/128:ℝ) := hfun.eventually_ge_atTop 16
  filter_upwards [eventually_ge_atTop (1:ℕ),hbig] with n hn hbig
  intro q e H j k P₀ hq he
  let g := common n e
  let d := e/g
  let T := (cofactorsAt n e j).filter (fun u => cell (2^j) H (g*u)=k)
  let A := T.filter (fun u => u.Coprime d)
  let P := B33DyadicPrimeWindow.primes n q (2^j) H k P₀
  let t := cofactorUpper n e j
  let E := K*(L n)^2*Real.sqrt (stop n q (2^j) H k)
  obtain ⟨hqP,_,hqs,hqN⟩ := small_specs hq
  have he₀ := (mem_Ioc.mp he).1
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n he₀
  have hs := B33LowConductor.big_lt_start n q (2^j) H k
  have hs₁ : 16 ≤ start n q (2^j) H k := by
    have hh : (n:ℝ)^(59/128:ℝ) ≤ (start n q (2^j) H k:ℝ) :=
      (Nat.lt_floor_add_one ((n:ℝ)^(59/128:ℝ))).le.trans (by exact_mod_cast hs)
    exact_mod_cast hbig.trans hh
  have hs₂ : q ≤ start n q (2^j) H k :=
    (hqs.trans (B33FrozenData.small_le_big hn)).trans hs.le
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  change ‖B33RectangleEnergy.rectangle q (residue n e) A P
    (fun u => (B33TrueShift.trunc (U n) ((g*u:ℕ):ℤ):ℂ)) (fun p => (vonMangoldt p:ℂ)) /
      (d.totient:ℂ)‖ ≤ _ / (d.totient:ℝ)
  rw [norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hT : T.Nonempty
  · letI : NeZero q := ⟨hqP.ne_zero⟩
    have hqdiv : q ∣ modulus n q e := dvd_mul_right q d
    have hr : IsUnit (residue n e:ZMod q) :=
      (ZMod.isUnit_iff_coprime _ _).2 ((residue_coprime hqN he₀).coprime_dvd_right hqdiv)
    have hp (p : ℕ) (hp : p ∈ P) : IsUnit (p:ZMod q) :=
      (ZMod.isUnit_iff_coprime _ _).2
        ((large_coprime hn (mem_filter.mp (mem_filter.mp hp).1).1 hq he).coprime_dvd_right
          (dvd_mul_right q e))
    have hsub : A ⊆ Ioc 0 t := by
      intro u hu
      have huA := (mem_filter.mp (mem_filter.mp hu).1).1
      have hupper : u*g ≤ 2*(2^j) := (Nat.mul_comm _ _).trans_le (dyadic_upper huA).le
      exact mem_Ioc.mpr ⟨cofactor_pos (mem_filter.mp huA).1,
        (Nat.le_div_iff_mul_le hg).2 hupper⟩
    have hleft := left_pos_of_nonempty he₀ hT
    have hb := B33RectangleEnergy.norm_bound A P hsub
      (fun u => (B33TrueShift.trunc (U n) ((g*u:ℕ):ℤ):ℂ)) (fun p => (vonMangoldt p:ℂ))
      hr hp E hE (hχ n q (2^j) H k P₀ q hn hleft hs₁ hs₂)
    apply hb.trans
    rw [Nat.sub_zero]
    apply mul_le_mul_of_nonneg_left _ hE
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (B33RectangleEnergy.short_weight_energy hg A hsub) (by positivity)
  · have hEmpty := not_nonempty_iff_eq_empty.mp hT
    have hAE : A=∅ := by simp [A,hEmpty]
    unfold B33RectangleEnergy.rectangle
    rw [hAE]
    simp only [sum_empty,sum_const_zero,norm_zero]
    exact mul_nonneg hE (Real.sqrt_nonneg _)

end
end B33DyadicCoarseRectangle

end

section

namespace B33FiniteCauchy

open Finset
open scoped Classical
noncomputable section

theorem norm_sum_mul_sq {ι : Type*} (A : Finset ι) (b f : ι → ℂ) :
    ‖∑ i ∈ A,b i*f i‖^2  ≤
      (∑ i ∈ A,‖b i‖^2)*(∑ i ∈ A,‖f i‖^2) := by
  have hn : ‖∑ i ∈ A,b i*f i‖  ≤  ∑ i ∈ A,‖b i‖*‖f i‖ := by
    simpa only [norm_mul] using norm_sum_le A (fun i => b i*f i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (sum_mul_sq_le_sq_mul_sq A (fun i => ‖b i‖) (fun i => ‖f i‖))

theorem smooth_cauchy {ι : Type*} (A B : Finset ι) (b f : ι → ℂ)
    (ψ : ι → ℝ) (hAB : A ⊆ B)
    (hψ : ∀ i ∈ B,0  ≤  ψ i) (hψA : ∀ i ∈ A,1  ≤  ψ i) :
    ‖∑ i ∈ A,b i*f i‖^2  ≤
      (∑ i ∈ A,‖b i‖^2)*(∑ i ∈ B,ψ i*‖f i‖^2) := by
  apply (norm_sum_mul_sq A b f).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun _ _ => sq_nonneg _))
  calc
    _  ≤  ∑ i ∈ A,ψ i*‖f i‖^2 := sum_le_sum (fun i hi =>
      le_mul_of_one_le_left (sq_nonneg _) (hψA i hi))
    _  ≤  _ := sum_le_sum_of_subset_of_nonneg hAB
      (fun i hi _ => mul_nonneg (hψ i hi) (sq_nonneg _))

theorem bounded_smooth_cauchy {ι : Type*} (A B : Finset ι) (b f : ι → ℂ)
    (ψ : ι → ℝ) {F : ℝ} (hF : 0  ≤  F) (hb : ∀ i ∈ A,‖b i‖  ≤  F)
    (hAB : A ⊆ B) (hψ : ∀ i ∈ B,0  ≤  ψ i) (hψA : ∀ i ∈ A,1  ≤  ψ i) :
    ‖∑ i ∈ A,b i*f i‖^2  ≤
      F^2*(A.card:ℝ)*(∑ i ∈ B,ψ i*‖f i‖^2) := by
  have hEnergy : (∑ i ∈ A,‖b i‖^2)  ≤  F^2*(A.card:ℝ) := by
    calc
      _  ≤  ∑ _i ∈ A,F^2 := sum_le_sum (fun i hi =>
        pow_le_pow_left₀ (norm_nonneg _) (hb i hi) 2)
      _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
  exact (smooth_cauchy A B b f ψ hAB hψ hψA).trans
    (mul_le_mul_of_nonneg_right hEnergy
      (sum_nonneg (fun i hi => mul_nonneg (hψ i hi) (sq_nonneg _))))

theorem double_sum_mul_sq {ι κ : Type*} (A : Finset ι) (B : Finset κ)
    (b f : ι → κ → ℂ) :
    ‖∑ i ∈ A,∑ j ∈ B,b i j*f i j‖^2  ≤
      (∑ i ∈ A,∑ j ∈ B,‖b i j‖^2)*
        (∑ i ∈ A,∑ j ∈ B,‖f i j‖^2) := by
  simpa only [sum_product] using
    norm_sum_mul_sq (A ×ˢ B) (fun z => b z.1 z.2) (fun z => f z.1 z.2)

end
end B33FiniteCauchy

end

section

namespace B33MobiusNormalization

open B33MovingBoundaryMass
open scoped Classical
noncomputable section

def shortWeight (U g u : ℕ) : ℂ :=
  (B33TrueShift.trunc U ((g*u:ℕ):ℤ):ℂ)/(tau g:ℂ)

theorem tau_pos {g : ℕ} (hg : 0<g) : 0<tau g := by
  unfold tau
  exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hg.ne'⟩⟩

theorem shortWeight_norm {g u U : ℕ} (hg : 0<g) (hu : 0<u) :
    ‖shortWeight U g u‖ ≤ tau u := by
  rw [shortWeight,norm_div,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (tau_pos hg)]
  exact (div_le_iff₀ (tau_pos hg)).2
    ((B33PrincipalBoundary.scaled_trunc_abs hg hu).trans_eq (mul_comm _ _))

theorem shortWeight_restore {g : ℕ} (hg : 0<g) (U u : ℕ) :
    (tau g:ℂ)*shortWeight U g u=(B33TrueShift.trunc U ((g*u:ℕ):ℤ):ℂ) := by
  have hτ : (tau g:ℂ)≠0 := by exact_mod_cast (tau_pos hg).ne'
  unfold shortWeight
  field_simp

theorem pair_weight_bound {g u w U : ℕ} {F : ℝ}
    (hg : 0<g) (hu : 0<u) (hw : 0<w) (hF : 0 ≤ F)
    (htu : tau u ≤ F) (htw : tau w ≤ F) :
    ‖shortWeight U g u*star (shortWeight U g w)‖ ≤ F^2 := by
  rw [norm_mul,norm_star,pow_two]
  exact mul_le_mul ((shortWeight_norm hg hu).trans htu)
    ((shortWeight_norm hg hw).trans htw) (norm_nonneg _) hF

end
end B33MobiusNormalization

end
