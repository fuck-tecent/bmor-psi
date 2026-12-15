import Conjectures.Goldbach.FfsumGap.GapPair
import Conjectures.Goldbach.FfsumGap.GapDiagonal
import Conjectures.Goldbach.FfsumGap.GapTransfer

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/


/- Source Part64AxisOneEndpoint -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part34 Part36b1b Part63
open scoped Classical
noncomputable section
noncomputable local instance AxisOneEndpointfintypeDegreeLTK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance AxisOneEndpointfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

/- From Part63CompactAxisUniformPair -/
set_option maxHeartbeats 4000000 in
theorem fullPairParams {J : ℕ} (hJ : 0 < J) :
    ∃ R : ℕ, 0 < R ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, 2 ≤ q →
    ∃ v H D : ℕ, J*v ≤ n ∧ 1 ≤ H ∧ 8*H ≤ v ∧ 1 ≤ D ∧ n ≤ R*D ∧ 8*n ≤ q^D ∧
      (2*D+1)*8^(2*J+1) ≤ H ∧ (Nat.clog 2 n)^2+2*D ≤ H/3 ∧
      ∀ r d u : ℕ, 16*n/J ≤ r → d+r+v < 2*(J*u) → 6*H+2 ≤ u ∧ 4*n ≤ q^u := by
  let L := 8^(2*J+1)
  let R₀ := 32*J^2*L
  have hL : 8 ≤ L := Nat.pow_le_pow_right (by decide : 0 < 8)
    (show 1 ≤ 2*J+1 by omega)
  have hR₀ : 0 < R₀ := by unfold R₀; positivity
  refine ⟨2*R₀,by positivity,2^(10+16*R₀),?_⟩
  intro n hn q hq
  let u := Nat.clog 2 n
  let D := n/R₀
  let H := (4*L)*D
  let v := (8*J)*H
  have hlog : 10+16*R₀ ≤ u :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.log_le_clog _ _)
  have hsq : 8*u^2 ≤ D := compact_axis_square_cut (J:=16*R₀) (by positivity) hn
    (b:=u^2) le_rfl (by rw [Nat.mul_div_mul_left n R₀ (by decide : 0 < 16)])
  have hu : 1 ≤ u := by omega
  have hu₂ : u ≤ u^2 := by simpa [sq] using (Nat.mul_le_mul_left u hu)
  have hD : 1 ≤ D := by omega
  have hH : 8*D ≤ H := Nat.mul_le_mul_right D (by omega)
  have hv : 8*H ≤ v := Nat.mul_le_mul_right H (by omega)
  have hJv : J*v ≤ n := by
    calc
      _ = R₀*D := by unfold v H R₀; ring
      _ ≤ n := Nat.mul_div_le n R₀
  have hR : n ≤ 2*R₀*D := by
    have hlt : n < R₀*(D+1) := Nat.lt_mul_div_succ n hR₀
    refine hlt.le.trans ((Nat.mul_le_mul_left R₀ (show D+1 ≤ 2*D by omega)).trans ?_)
    exact le_of_eq (by ring)
  have hpow : 8*n ≤ q^D := by
    have hp : n ≤ q^u :=
      (Nat.le_pow_clog (by decide : 1 < 2) n).trans (Nat.pow_le_pow_left hq _)
    have h8 : 8 ≤ q^3 := Nat.pow_le_pow_left hq 3
    refine (Nat.mul_le_mul h8 hp).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨v,H,D,hJv,by omega,by omega,hD,hR,hpow,?_,?_,?_⟩
  · change (2*D+1)*L ≤ 4*L*D
    exact (Nat.mul_le_mul_right L (show 2*D+1 ≤ 4*D by omega)).trans (by exact le_of_eq (by ring))
  · change u^2+2*D ≤ H/3
    omega
  · intro r d w hr hd
    have hvr : 16*v ≤ r := by
      apply le_trans _ hr
      rw [Nat.le_div_iff_mul_le hJ,mul_assoc,Nat.mul_comm v]
      exact Nat.mul_le_mul_left _ hJv
    have h₂ : 2*(J*(6*H+2)) ≤ 16*v := by
      apply le_trans (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_left J (show 6*H+2 ≤ 8*H by omega)))
      change 2*(J*(8*H)) ≤ 16*(8*J*H)
      have he : 2*(J*(8*H)) = 2*(8*J*H) := by ring
      rw [he]
      exact Nat.mul_le_mul_right _ (by decide)
    have hw : 6*H+2 < w := Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_mul_lt_mul_left (show 2*(J*(6*H+2)) < 2*(J*w) by omega))
    exact ⟨hw.le,(show 4*n ≤ 8*n by omega).trans
      (hpow.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩

set_option maxHeartbeats 4000000 in
theorem axisOne_long_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (C B : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d l z : ℕ,
    3*(Nat.clog 2 n)^2+l ≤ d → 68*n ≤ J*(n-2*d) → (z:ℝ)+1 ≤ δ*(n:ℝ) →
    ∀ h : K[X], IsMonicOfDegree h (n+1+gapN) →
    ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n+1-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C) →
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C) →
    (∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z) →
    (∀ M, ∀ E ∈ L M, ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) →
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n+1-d-l)
      (compactAxisCoupled h α β (compactAxisShortTag L γ)) / (qK K:ℂ)^(n+1)‖ * (n:ℝ)^B ≤ 1 := by
  obtain ⟨R,hR,N₁,hN₁⟩ := fullPairParams hJ
  obtain ⟨N₂,hN₂⟩ := axisOne_offdiagonal_uniform K hJ C B
  let p := 2*compactAxisAlphaCut (B+3) (2*C+2) C
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  have hq' : (1:ℝ) < qK K := by exact_mod_cast hq
  obtain ⟨δ,hδ,hδR,habs⟩ := compact_axis_gain_absorb (qK K:ℝ) hq' hR J C (2*(B+p)+2)
  obtain ⟨A,hA,hτ⟩ := compact_axis_tau_envelope K hδ
  obtain ⟨N₃,hN₃⟩ := habs A hA
  refine ⟨δ,hδ,max (max 4 (qK K^gapN)) (max N₁ (max N₂ N₃)),?_⟩
  intro n hn d l z hg hw hz h hh α β L γ hα hβ hL hγ
  obtain ⟨hn₀,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₀,hg₀⟩ := max_le_iff.mp hn₀
  obtain ⟨hn₁,hn''⟩ := max_le_iff.mp hn'
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn''
  obtain ⟨v,H,D,hJv,hH,hv',hd₀,hRD,hpoly,hD,hbH,hsch⟩ := hN₁ n hn₁ _ hq
  have hgr : rise ≤ H := by have := gap_spec; have := (gap_size hg₀).2; omega
  have hv : 6*H+2+rise ≤ v := by omega
  obtain ⟨r,k,m,hr,_,_,ha,hm,hk,hmon,ht,hρ,hpay⟩ := hN₂ n hn₂ d l v hg hw hJv (by omega)
  let T : K[X] → K[X] → Finset K[X] := fun M F =>
    if F = 0 then ∅ else (L M).filter (fun E => E ∣ F)
  have hT (M F) : T M F ⊆ monicDivisorsK F := by
    by_cases hf : F = 0
    · simp [T,hf]
    intro E hE
    rw [show T M F = (L M).filter (fun E => E ∣ F) from ite_eq_right hf] at hE
    exact (mem_monicDivisorsK hf).mpr ⟨(hL _ _ (mem_filter.mp hE).1).1,(mem_filter.mp hE).2⟩
  have hTag (M F : K[X]) (hf : F ≠ 0) :
      compactAxisTag T γ M F = compactAxisShortTag L γ M F := by
    simp only [compactAxisTag,T,ite_eq_right hf,compactAxisShortTag]
  have hsame : compactAxisCoupled h α β (compactAxisShortTag L γ) =
      compactAxisCoupled h α β (compactAxisTag T γ) := by
    funext D₀ A₀ M F
    by_cases hf : F = 0
    · simp [compactAxisCoupled,hf,muK_zero]
    · simp only [compactAxisCoupled,hTag M F hf]
  have hγ' (M F) (E) (hE : E ∈ T M F) :
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C := by
    by_cases hf : F = 0
    · simp [T,hf] at hE
    rw [show T M F = (L M).filter (fun E => E ∣ F) from ite_eq_right hf] at hE
    exact hγ _ _ (mem_filter.mp hE).1
  have hshort : 2*z ≤ H := by
    have hRD' : (n:ℝ) ≤ (R:ℝ)*D := by exact_mod_cast hRD
    have hsz : (2:ℝ)*(z:ℝ) ≤ D := by
      calc
        (2:ℝ)*(z:ℝ) ≤ 2*δ*n := by linarith only [hz]
        _ ≤ 2*δ*((R:ℝ)*D) := mul_le_mul_of_nonneg_left hRD' (by positivity)
        _ ≤ D := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) hδR
    have hd : 2*z ≤ D := by exact_mod_cast hsz
    omega
  have hq0 : 0 < (qK K:ℝ) := zero_lt_one.trans hq'
  have hcard : (qK K:ℝ)^(z+1) ≤ (qK K:ℝ)^(δ*(n:ℝ)) := by
    rw [← Real.rpow_natCast (qK K:ℝ) (z+1),Nat.cast_add,Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le hq'.le hz
  rw [hsame]
  refine (hpay h hh α β T γ hα hβ hT hγ').2 ?_
  exact (axisOne_signed_cross_bound ⟨0,hJ⟩ hmon.injective hh hn₀ ha hm hk hr hρ ht
    hH hv hgr hpoly hD hbH hsch β _ L γ hTag hL hβ hγ
    (mul_pos hA (Real.rpow_pos_of_pos hq0 _)) hcard (hτ n) hshort).trans
      (hN₃ n hn₃ D hRD)

set_option maxHeartbeats 4000000 in
theorem axisOne_source_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0<J) (C B : ℕ) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ d l z : ℕ,
    3*(Nat.clog 2 n)^2+l≤d → 68*n≤J*(n-2*d) → (z:ℝ)+1≤η*(n:ℝ) →
    ∀ h : K[X], IsMonicOfDegree h (n+1+gapN) →
    ∀ (α β : K[X]→ℂ) (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ),
    (∀ A : MonicDegK K (n+1-d), ‖α A.val‖≤compactDivisorMass A.val^C) →
    (∀ D : MonicDegK K d, ‖β D.val‖≤compactDivisorMass D.val^C) →
    (∀ M E, E∈L M → E.Monic ∧ E.natDegree≤z) →
    (∀ M E, E∈L M → ‖γ M E‖≤compactDivisorMass M^C * compactDivisorMass E^C) →
    ‖axisOneSourceSum (n+1+gapN) h d l α β (compactAxisShortTag L γ) / (qK K:ℂ)^(n+1)‖ *
      (n:ℝ)^B≤1 := by
  obtain ⟨η,hη,N,hN⟩ := axisOne_long_uniform K hJ C B
  refine ⟨η,hη,max N 1,?_⟩
  intro n hn d l z hdi hwin hz h hh α β L γ hα hβ hL hγ
  have hn₁ : 1≤n := (le_max_right _ _).trans hn
  have hd : 2*d≤n := by
    by_contra! h
    rw [show n-2*d=0 by omega,Nat.mul_zero] at hwin
    omega
  have hdl : d+l≤n+1 := by omega
  have he : l+(n+1-d-l)=n+1-d := by omega
  have hp := hN n ((le_max_left _ _).trans hn) d l z hdi hwin hz h hh α β L γ
    (by rwa [he]) hβ hL hγ
  rw [axisOne_source_eq (by omega : d+l≤n+1+gapN-gapN) (by omega : gapN≤n+1+gapN)
    hh α β (compactAxisShortTag L γ),show n+1+gapN-gapN=n+1 by omega]
  exact hp

end
end SuperPolyChar2.Gap


/- Source Part64AxisOneBrun -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Filter
open scoped Topology

set_option maxHeartbeats 4000000 in
theorem goldbach_axisOneInner (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    GoldbachAxisOneInner K := by
  intro J hJ B
  obtain ⟨η,hη,N,hN⟩ := axisOne_source_uniform K hJ 2 B
  refine ⟨η,1,hη, eventually_atTop.mpr ⟨N,?_⟩⟩
  intro m hm H hH d e z hd hw hz α β L ξ hW
  exact hN m hm d e z hd hw hz H hH α β L ξ hW.1 hW.2.1 hW.2.2.1 hW.2.2.2

set_option maxHeartbeats 4000000 in
theorem goldbach_brun_one_actual (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    GoldbachBrunOnePower K :=
  goldbach_onePower_from_inner (goldbach_axisOneInner K)

end SuperPolyChar2.Gap
