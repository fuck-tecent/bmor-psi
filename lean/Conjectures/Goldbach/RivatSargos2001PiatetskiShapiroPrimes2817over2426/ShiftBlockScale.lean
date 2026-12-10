import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.ShiftBlockSieve

namespace RivatSargos2001
noncomputable section
open Finset Real
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK)

def fiFrequency (γ M H N : ℝ) := (H*N^γ)*M^(γ-1)

def fiLog (M H N L U : ℝ) :=
  2+Real.log (2*M)+Real.log (2*H)+Real.log (2*N)+Real.log (64*U*L+2)

private theorem fi_scale_algebra {C M Q H N P V γ L D : ℝ}
    (hC : 0 < C) (hM : 0<M) (hQ : 1≤Q) (hQL : Q≤L)
    (hH : 0<H) (hN : 0<N) (hP : 0<P) (hV : 0<V) (hg : 0<γ)
    (hU : 1≤P*V) (hD : 1≤D) (hDM : 0≤1+Real.log (2*M))
    (hDM' : 1+Real.log (2*M)≤D) (hD₂ : 2+Real.log (2*H)+Real.log (2*N)≤D)
    (hDZ : 1+Real.log (64*(P*V)*Q+2)≤D) :
    C*(1+Real.log (2*M))^3*(M*Q+((1/(4*P))/(Q*V))*(M*Q)^2)*
        (6*(2*(8*Q*V)*(4*P)+1)*(1+Real.log (2*(8*Q*V)*(4*P)+2))*
        ((256/γ)*((1/(8*Q*V))/P)*H^2*N^2+16*H*N*(2+Real.log (2*H)+Real.log (2*N)))) ≤
      (390*C*(256/γ+16))*D^5*M*(H*N)*(1+M/(P*V))*((P*V)*L^2+(H*N)*L) := by
  let U := P*V
  let A := H*N
  have hUp : 0<U := mul_pos hP hV
  have hAp : 0<A := mul_pos hH hN
  have hQp : 0<Q := by linarith only [hQ]
  have hDp : 0<D := by linarith only [hD]
  have hZ : 1 ≤ U*Q := by simpa using mul_le_mul hU hQ (by norm_num : 0 ≤ (1:ℝ)) hUp.le
  have hXX : 2*(8*Q*V)*(4*P) = 64*U*Q := by dsimp [U]; ring
  rw [hXX]
  have hinside : M*Q+((1/(4*P))/(Q*V))*(M*Q)^2 ≤ M*Q*(1+M/U) := by
    dsimp [U]
    field_simp
    linarith only [hM]
  have hX := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hDM hDM' 3) hC.le)
    hinside (by positivity : 0≤M*Q+((1/(4*P))/(Q*V))*(M*Q)^2) (by positivity : 0≤C*D^3)
  have hco : 6*(64*U*Q+1)*(1+Real.log (64*U*Q+2)) ≤ 390*(U*Q)*D := by
    have hlog : 0 ≤ Real.log (64*U*Q+2) := Real.log_nonneg (by linarith only [hZ])
    exact mul_le_mul (by linarith only [hZ]) hDZ (by linarith only [hlog]) (by positivity)
  have htermEq : (256/γ)*((1/(8*Q*V))/P)*H^2*N^2 = (256/γ)*(A^2/(U*Q))/8 := by
    dsimp [U,A]; ring
  have he₁ : (256/γ)*(A^2/(U*Q))/8 ≤ ((256/γ)*D)*(A^2/(U*Q)) := by
    have hprod := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (256/γ)*(A^2/(U*Q)))
    nlinarith only [hprod,mul_nonneg (by positivity : 0≤256/γ) (by positivity : 0≤A^2/(U*Q))]
  have he₂ : 16*H*N*(2+Real.log (2*H)+Real.log (2*N)) ≤ (16*D)*A :=
    (mul_le_mul_of_nonneg_left hD₂ (by positivity : 0≤16*H*N)).trans_eq (by dsimp [A]; ring)
  have hY : (256/γ)*((1/(8*Q*V))/P)*H^2*N^2+16*H*N*(2+Real.log (2*H)+Real.log (2*N)) ≤
      ((256/γ+16)*D)*(A+A^2/(U*Q)) := by
    rw [htermEq]
    linarith only [add_le_add he₁ he₂,
      mul_nonneg (by positivity : 0≤(256/γ)*D) hAp.le,
      mul_nonneg (by positivity : 0≤16*D) (by positivity : 0≤A^2/(U*Q))]
  have hcomp : 0≤6*(64*U*Q+1)*(1+Real.log (64*U*Q+2)) := by
    have := Real.log_nonneg (by linarith only [hZ] : 1 ≤64*U*Q+2)
    positivity
  have hlast := mul_le_mul_of_nonneg_left hY hcomp
  have hmajor := mul_le_mul_of_nonneg_right hco (by positivity : 0≤((256/γ+16)*D)*(A+A^2/(U*Q)))
  calc
    _ ≤ (C*(1+Real.log (2*M))^3*(M*Q+((1/(4*P))/(Q*V))*(M*Q)^2))*
        ((390*(U*Q)*D)*(((256/γ+16)*D)*(A+A^2/(U*Q)))) :=
      mul_le_mul_of_nonneg_left (hlast.trans hmajor) (by positivity)
    _ ≤ (C*D^3*(M*Q*(1+M/U)))*((390*(U*Q)*D)*(((256/γ+16)*D)*(A+A^2/(U*Q)))) :=
      mul_le_mul_of_nonneg_right hX (by positivity)
    _ = (390*C*(256/γ+16))*D^5*M*A*(1+M/U)*(U*Q^2+A*Q) := by
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQp.le hQL 2) hUp.le)
        (mul_le_mul_of_nonneg_left hQL hAp.le)

theorem fi_shift_block_uniform {γ : ℝ} (hg : 0<γ) (hg1 : γ<1) :
    ∃ C : ℝ, 0<C ∧ ∀ (M H N L Q : ℕ), 0<Q → Q≤L → 4*L≤M → (L:ℝ)^5≤(M:ℝ)^3 →
      1≤H → 1≤N → 1≤fiFrequency γ M H N →
      ∀ (a b : ℕ × ℕ → ℂ), (∀ i ∈ shiftBlock Q M, ‖a i‖≤1) →
      (∀ j ∈ shiftBlock H N, ‖b j‖≤1) →
      let U := fiFrequency γ M H N
      let D := fiLog M H N L U
      let A := (H:ℝ)*N
      ‖∑ i ∈ shiftBlock Q M,a i*(∑ j ∈ shiftBlock H N,b j*
        eK (symmetricShift γ i.1 i.2*((j.1:ℝ)*(j.2:ℝ)^γ)))‖ ≤
        Real.exp (2*Real.pi)*√(C*D^5*M*A*(1+(M:ℝ)/U)*(U*(L:ℝ)^2+A*L)) := by
  obtain ⟨K,hK,h⟩ := fouvryIwaniec_shift_block hg hg1
  refine ⟨390*K*(256/γ+16),by positivity,?_⟩
  intro M H N L Q hQ hQL hLM hpow hH hN hU a b ha hb U D A
  have hQM : 4*Q≤M := by omega
  have hQr : 1≤(Q:ℝ) := by exact_mod_cast hQ
  have hQLr : (Q:ℝ)≤L := by exact_mod_cast hQL
  have hMr : 1≤(M:ℝ) := by exact_mod_cast (by omega : 1≤M)
  have hHr : 1≤(H:ℝ) := by exact_mod_cast hH
  have hNr : 1≤(N:ℝ) := by exact_mod_cast hN
  have hUp : 0<U := by change 1≤U at hU; linarith only [hU]
  have hpowQ := (pow_le_pow_left₀ (Nat.cast_nonneg Q) hQLr 5).trans hpow
  apply (h M Q H N hQ hQM hpowQ hH hN a b ha hb).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.sqrt_le_sqrt
  have hm := Real.log_nonneg (by linarith only [hMr] : 1≤2*(M:ℝ))
  have hh := Real.log_nonneg (by linarith only [hHr] : 1≤2*(H:ℝ))
  have hn := Real.log_nonneg (by linarith only [hNr] : 1≤2*(N:ℝ))
  have hf := Real.log_nonneg (by linarith only [mul_nonneg hUp.le (Nat.cast_nonneg L)] : 1≤64*U*(L:ℝ)+2)
  have hz := Real.log_le_log (by positivity : 0<64*U*(Q:ℝ)+2)
    (add_le_add_left (mul_le_mul_of_nonneg_left hQLr (by positivity : 0≤64*U)) 2)
  have ht := fi_scale_algebra (H:=(H:ℝ)) (N:=(N:ℝ)) (M:=(M:ℝ)) (P:=(H:ℝ)*(N:ℝ)^γ)
    (V:=(M:ℝ)^(γ-1)) hK (by linarith) hQr hQLr (by linarith) (by linarith)
    (by positivity) (by positivity) hg hU (by dsimp [D,fiLog]; linarith only [hm,hh,hn,hf] : 1≤D)
    (by linarith only [hm]) (by dsimp [D,fiLog]; linarith only [hh,hn,hf])
    (by dsimp [D,fiLog]; linarith only [hm,hf])
    (by change 1+Real.log (64*U*(Q:ℝ)+2) ≤ D; dsimp [D,fiLog]; linarith only [hm,hh,hn,hz])
  simpa only [A,U,fiFrequency,mul_assoc] using ht

end
end RivatSargos2001
