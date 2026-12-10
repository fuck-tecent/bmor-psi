import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.WeylShiftBlocks
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.ShiftBlockScale

namespace RivatSargos2001
noncomputable section
open Finset Real
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)

def fiSum (γ : ℝ) (M H N : ℕ) (a : ℕ → ℂ) (b : ℕ × ℕ → ℂ) :=
  ∑ j ∈ shiftBlock H N, b j*(∑ m ∈ Ioc M (2*M),a m*eK ((m:ℝ)^γ*((j.1:ℝ)*(j.2:ℝ)^γ)))

/-- The centered-shift depth is within a constant of M to the three fifths. -/
theorem fi_shift_depth (M : ℕ) (hM : 16 ≤ M) : ∃ k : ℕ,
    let L := (2:ℕ)^k
    4*L≤M ∧ (L:ℝ)^5≤(M:ℝ)^3 ∧ (M:ℝ)^(3/5:ℝ) ≤ 8*L := by
  have hMr : (16:ℝ)≤M := by exact_mod_cast hM
  have hM₁ : (1:ℝ)≤M := by linarith
  let T := (M:ℝ)^(3/5:ℝ)
  have hT₁ : 4≤T := by
    have hh := Real.le_sqrt_of_sq_le (by linarith : (4:ℝ)^2≤M)
    rw [Real.sqrt_eq_rpow] at hh
    exact hh.trans (Real.rpow_le_rpow_of_exponent_le hM₁ (by norm_num))
  have hTM : T≤M := by simpa [T] using Real.rpow_le_rpow_of_exponent_le hM₁ (by norm_num : (3/5:ℝ)≤1)
  let R := ⌊T/4⌋₊
  have hR : 0<R := Nat.floor_pos.mpr (by linarith)
  let k := Nat.log 2 R
  let L := (2:ℕ)^k
  have hl : L≤R := Nat.pow_log_le_self 2 hR.ne'
  have hu : R<2*L := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) R
    simpa [k,L,pow_succ,Nat.mul_comm] using h
  have hlow : (L:ℝ) ≤ T/4 := (by exact_mod_cast hl : (L:ℝ)≤R).trans (Nat.floor_le (by positivity : 0 ≤ T/4))
  have hupp : T/4 < (2*L:ℕ) :=
    (Nat.lt_floor_add_one (T/4)).trans_le (by exact_mod_cast (show R+1 ≤ 2*L by omega))
  refine ⟨k,by exact_mod_cast (by linarith only [hlow,hTM] : 4*(L:ℝ)≤M),?_,?_⟩
  · have hb := pow_le_pow_left₀ (Nat.cast_nonneg L) (by linarith only [hlow,hT₁] : (L:ℝ) ≤ T) 5
    have hp : T^5 = (M:ℝ)^3 := by
      dsimp [T]
      rw [← Real.rpow_natCast ((M:ℝ)^(3/5:ℝ)) 5, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    exact hb.trans_eq hp
  · push_cast at hupp
    linarith only [hupp]

/-- A bound for the original trilinear sum using the actual symmetric-shift
    and rational spacing estimates. L is a freely chosen dyadic shift depth. -/
theorem fi_trilinear_depth {γ : ℝ} (hg : 0<γ) (hg1 : γ<1) :
    ∃ C : ℝ, 0<C ∧ ∀ (M H N k : ℕ), let L := (2:ℕ)^k
      4*L≤M → (L:ℝ)^5≤(M:ℝ)^3 → 1≤H → 1≤N → 1≤fiFrequency γ M H N →
      ∀ (a : ℕ → ℂ) (b : ℕ × ℕ → ℂ), (∀ m ∈ Ioc M (2*M), ‖a m‖≤1) →
      (∀ j ∈ shiftBlock H N, ‖b j‖≤1) →
      let U := fiFrequency γ M H N
      let D := fiLog M H N L U
      let A := (H:ℝ)*N
      (L:ℝ)^2*‖fiSum γ M H N a b‖^2 ≤ A*(M+2*(L:ℝ))*((L:ℝ)*A*M+
        (k:ℝ)*(2*L*(Real.exp (2*Real.pi)*√(C*D^5*M*A*(1+(M:ℝ)/U)*(U*(L:ℝ)^2+A*L))))) := by
  obtain ⟨C,hC,h⟩ := fi_shift_block_uniform hg hg1
  refine ⟨C,hC,?_⟩
  intro M H N k L hLM hpow hH hN hU a b ha hb U D A
  have hcard : ((shiftBlock H N).card:ℝ)=A := by
    dsimp only [shiftBlock,A]
    rw [card_product,Nat.card_Ico,Nat.card_Ioc]
    push_cast [show 2*H-H=H by omega,show 2*N-N=N by omega]
    ring
  have hh := symmetricWeyl_block_bound (shiftBlock H N) (fun j => (j.1:ℝ)*(j.2:ℝ)^γ)
    M k γ a b ha hb (B:=Real.exp (2*Real.pi)*√(C*D^5*M*A*(1+(M:ℝ)/U)*(U*(L:ℝ)^2+A*L))) (by
      intro l hl w hw
      have hq := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (mem_range.mp hl).le
      simpa only [one_mul] using h M H N L (2^l) (by positivity) hq hLM hpow hH hN hU w
        (fun _ => 1) hw (by simp))
  simpa only [fiSum,hcard] using hh

def fiFourth (M A U : ℝ) :=
  M^(14/5:ℝ)*A^4+M^3*A^3*U+M^4*A^3+M^(17/5:ℝ)*A^4/U

private theorem fi_fourth_algebra {M A U C D L k E S : ℝ}
    (hM : 1≤M) (hA : 0<A) (hU : 0<U) (hC : 0<C) (hD : 0<D)
    (hL : 0<L) (hLM : L≤M) (hdepth : M^(3/5:ℝ)≤8*L) (hk : 0≤k) (hE : 0<E)
    (hS : L^2*S^2 ≤ A*(M+2*L)*(L*A*M+k*(2*L*(E*√(C*D^5*M*A*(1+M/U)*(U*L^2+A*L)))))) :
    S^4 ≤ (1152+4608*(k^2*E^2*C*D^5))*fiFourth M A U := by
  have hMp : 0<M := by linarith only [hM]
  let P := C*D^5*M*A*(1+M/U)*(U*L^2+A*L)
  have hP : 0≤P := by dsimp [P]; positivity
  let t := 3*M^2*A^2/L
  let v := 6*M*A*k*E*√P/L
  have hs : S^2≤t+v := by
    have he : L^2*(t+v) = A*(3*M)*(L*A*M+k*(2*L*(E*√P))) := by
      dsimp [t,v]; field_simp; ring
    apply le_of_mul_le_mul_left (a:=L^2) _ (by positivity)
    rw [he]
    exact hS.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hLM] : M+2*L≤3*M) hA.le) (by positivity))
  have hsq := (pow_le_pow_left₀ (sq_nonneg S) hs 2).trans
    (by nlinarith only [sq_nonneg (t-v)] : (t+v)^2≤2*t^2+2*v^2)
  let V := k^2*E^2*C*D^5
  have hV : 0≤V := by dsimp [V]; positivity
  let t₀ := M^4*A^4/L^2
  let t₁ := M^3*A^3*U
  let t₂ := M^3*A^4/L
  let t₃ := M^4*A^3
  let t₄ := M^4*A^4/(U*L)
  have heq : 2*t^2+2*v^2 = 18*t₀+72*V*(t₁+t₂+t₃+t₄) := by
    dsimp only [t,v,t₀,t₁,t₂,t₃,t₄,V]
    simp only [div_pow,mul_pow,Real.sq_sqrt hP]
    dsimp [P]; field_simp; ring
  have hratio : t₂≤t₀ := by
    dsimp only [t₂,t₀]
    field_simp
    exact hLM
  have hm3 : M^(14/5:ℝ)*(M^(3/5:ℝ))^2 = M^4 := by
    rw [← Real.rpow_natCast (M^(3/5:ℝ)) 2,← Real.rpow_mul hMp.le,← Real.rpow_add hMp]
    norm_num
  have hm4 : M^(17/5:ℝ)*M^(3/5:ℝ) = M^4 := by rw [← Real.rpow_add hMp]; norm_num
  have ht₀ : t₀ ≤ 64*(M^(14/5:ℝ)*A^4) := by
    dsimp only [t₀]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [← hm3]
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hMp.le _) hdepth 2)
      (by positivity : 0≤M^(14/5:ℝ)*A^4)
    linarith only [h]
  have ht₄ : t₄ ≤ 8*(M^(17/5:ℝ)*A^4/U) := by
    dsimp only [t₄]
    rw [← hm4]
    field_simp
    linarith only [hdepth]
  have hsum : t₁+t₂+t₃+t₄ ≤ 64*fiFourth M A U := by
    dsimp only [fiFourth,t₁,t₃]
    linarith only [hratio.trans ht₀,ht₄,
      show 0≤M^3*A^3*U by positivity, show 0≤M^4*A^3 by positivity,
      show 0≤M^(17/5:ℝ)*A^4/U by positivity]
  have hfirst : t₀≤64*fiFourth M A U := by
    dsimp only [fiFourth]
    linarith only [ht₀,show 0≤M^3*A^3*U by positivity, show 0≤M^4*A^3 by positivity,
      show 0≤M^(17/5:ℝ)*A^4/U by positivity]
  rw [heq] at hsq
  change S^4 ≤ (1152+4608*V)*fiFourth M A U
  linarith only [hsq,mul_le_mul_of_nonneg_left hsum hV,hfirst]

/-- The fourth powers of the four terms of the fixed-shift estimate.
    The single logarithmic scale controls the sizes of all summation variables. -/
theorem fi_trilinear_fourth {γ : ℝ} (hg : 0<γ) (hg1 : γ<1) :
    ∃ C : ℝ, 0<C ∧ ∀ (M H N : ℕ),16≤M → 1≤H → 1≤N → 1≤fiFrequency γ M H N →
    ∀ (a : ℕ → ℂ) (b : ℕ × ℕ → ℂ), (∀ m ∈ Ioc M (2*M), ‖a m‖≤1) →
      (∀ j ∈ shiftBlock H N, ‖b j‖≤1) →
      ‖fiSum γ M H N a b‖^4 ≤ C*(1+Real.log ((M:ℝ)*H*N))^7*
        fiFourth M ((H:ℝ)*N) (fiFrequency γ M H N) := by
  obtain ⟨C,hC,h⟩ := fi_trilinear_depth hg hg1
  let V := (1/Real.log 2)^2*(Real.exp (2*Real.pi))^2*C*100^5
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hV : 0<V := by dsimp [V]; positivity
  refine ⟨1152+4608*V,by positivity,?_⟩
  intro M H N hM hH hN hU a b ha hb
  obtain ⟨k,hKM,hpow,hdepth⟩ := fi_shift_depth M hM
  let L := (2:ℕ)^k
  let A := (H:ℝ)*N
  let U := fiFrequency γ M H N
  let D := fiLog M H N L U
  let x := (M:ℝ)*H*N
  let T := 1+Real.log x
  have hMr : 1≤(M:ℝ) := by exact_mod_cast (by omega : 1≤M)
  have hHr : 1≤(H:ℝ) := by exact_mod_cast hH
  have hNr : 1≤(N:ℝ) := by exact_mod_cast hN
  have hL : (0:ℝ)<L := by dsimp [L]; positivity
  have hLM : (L:ℝ)≤M := by exact_mod_cast (by change 4*L≤M at hKM; omega : L≤M)
  have hxM : (M:ℝ)≤x := (le_mul_of_one_le_right (Nat.cast_nonneg _) hHr).trans
    (le_mul_of_one_le_right (by positivity) hNr)
  have hMH : 1≤(M:ℝ)*H := by simpa using mul_le_mul hMr hHr (by norm_num : 0≤(1:ℝ)) (Nat.cast_nonneg _)
  have hxN : (N:ℝ)≤x := le_mul_of_one_le_left (Nat.cast_nonneg _) hMH
  have hxH : (H:ℝ)≤x := (le_mul_of_one_le_left (Nat.cast_nonneg _) hMr).trans
    (le_mul_of_one_le_right (by positivity) hNr)
  have hx₁ := hMr.trans hxM
  have hxpos : 0<x := by linarith only [hx₁]
  have hT : 1≤T := by dsimp [T]; linarith only [Real.log_nonneg hx₁]
  have hMp : 0<(M:ℝ) := by linarith
  have hHp : 0<(H:ℝ) := by linarith
  have hNp : 0<(N:ℝ) := by linarith
  have hUp : 0<U := by change 1≤U at hU; linarith
  have hlog_m (R : ℝ) (hR : 1≤R) (hRx : R≤x) : 0≤Real.log (2*R) ∧ Real.log (2*R)≤2*T := by
    have hlog₂ := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    rw [Real.log_mul (by norm_num) (by linarith : R≠0)]
    refine ⟨by linarith only [h₂,Real.log_nonneg hR],?_⟩
    dsimp [T]
    linarith only [Real.log_le_log (by linarith : 0<R) hRx,hlog₂,Real.log_nonneg hx₁]
  have hgpow : (N:ℝ)^γ ≤ N := by simpa using Real.rpow_le_rpow_of_exponent_le hNr hg1.le
  have hgneg : (M:ℝ)^(γ-1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hMr (by linarith)
  have hUA : U≤A := (mul_le_of_le_one_right (by positivity) hgneg).trans
    (mul_le_mul_of_nonneg_left hgpow (Nat.cast_nonneg _))
  have hUL : U*(L:ℝ)≤x := (mul_le_mul hUA hLM hL.le (by dsimp [A]; positivity)).trans_eq (by dsimp [A,x]; ring)
  have hzlog := Real.log_le_log (by positivity : 0<64*U*(L:ℝ)+2)
    (by linarith only [hUL,hx₁] : 64*U*(L:ℝ)+2 ≤ 66*x)
  rw [Real.log_mul (by norm_num) hxpos.ne'] at hzlog
  have hzlog' := Real.log_le_sub_one_of_pos (by norm_num : 0<(66:ℝ))
  have hzpos := Real.log_nonneg (by linarith only [mul_nonneg hUp.le hL.le] : 1 ≤64*U*(L:ℝ)+2)
  have hm := hlog_m M hMr hxM
  have hh := hlog_m H hHr hxH
  have hn := hlog_m N hNr hxN
  have hD : 0<D := by dsimp [D,fiLog]; linarith only [hm.1,hh.1,hn.1,hzpos]
  have hDT : D ≤ 100*T := by
    dsimp only [D,fiLog]
    linarith only [hm.2,hh.2,hn.2,hzlog,hzlog',hT,show Real.log x = T-1 by dsimp [T]; ring]
  have hkl : (k:ℝ)*Real.log 2 ≤ Real.log x := by
    have hl := Real.log_le_log hL (hLM.trans hxM)
    simpa only [L,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] using hl
  have hkt : (k:ℝ)≤(1/Real.log 2)*T := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ h₂]
    dsimp [T]; linarith only [hkl]
  have hnrm := fi_fourth_algebra hMr (by dsimp [A]; positivity : 0<A) hUp hC hD hL hLM hdepth
    (Nat.cast_nonneg k) (Real.exp_pos (2*Real.pi)) (h M H N k hKM hpow hH hN hU a b ha hb)
  apply hnrm.trans
  apply mul_le_mul_of_nonneg_right _ (by dsimp [fiFourth]; positivity)
  have ht₁ : 1≤T^7 := one_le_pow₀ hT
  have ht₂ := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hkt 2)
    (pow_le_pow_left₀ hD.le hDT 5) (pow_nonneg hD.le _) (by positivity)
  have ht₃ := mul_le_mul_of_nonneg_left ht₂ (by positivity : 0≤(Real.exp (2*Real.pi))^2*C)
  change 1152+4608*((k:ℝ)^2*_*C*D^5) ≤ (1152+4608*V)*T^7
  dsimp [V]
  linarith only [ht₁,ht₃]

end
end RivatSargos2001
