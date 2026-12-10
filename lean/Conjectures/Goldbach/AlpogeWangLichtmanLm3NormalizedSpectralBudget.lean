import Mathlib
open Finset
private lemma lichtmanShape {R S θ:ℝ} (hr:1 ≤ R) (hs:1 ≤ S) (hθ:0 ≤ θ) (ht:θ ≤ 7/32) :
    R*S^2*((R^2*S)^(2*θ))*(2*S^2)^(1-θ)*(2*(R*S))^(1-2*θ)
      ≤ 4 * R^(2+2*θ)*S^(5-2*θ) := by
  have rp : 0 < R := by linarith
  have sp : 0 < S := by linarith
  have t1 : (2:ℝ)^(1-θ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (show 1-θ ≤ 1 by linarith)
  have t2 : (2:ℝ)^(1-2*θ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (show 1-2*θ ≤ 1 by linarith)
  rw [Real.mul_rpow (by positivity : 0 ≤ R^2) sp.le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ S^2),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ R*S),
    Real.mul_rpow rp.le sp.le]
  calc
    _ ≤ R*S^2*((R^2)^(2*θ)*S^(2*θ))*(2*(S^2)^(1-θ))*(2*(R^(1-2*θ)*S^(1-2*θ))) := by gcongr
    _ = 4 * (R^(1:ℝ)*(R^2)^(2*θ)*R^(1-2*θ)) *
          ((S^2)^(1:ℝ)*S^(2*θ)*(S^2)^(1-θ)*S^(1-2*θ)) := by simp only [Real.rpow_one]; ring
    _ = _ := by
      have pw (x:ℝ) (hx:0 ≤ x) (a:ℝ) : (x^2)^a = x^(2*a) := by
        rw [Real.rpow_mul hx]; norm_num
      rw [pw R rp.le,pw S sp.le,pw S sp.le]
      repeat rw [←Real.rpow_add rp]
      repeat rw [←Real.rpow_add sp]
      congr 2 <;> ring
theorem Conjectures.Goldbach.AlpogeWangLichtmanLm3NormalizedSpectralBudget : (by
  classical
  exact
    ∀ (θ X R S G J L E H : ℝ) (m K : ℕ) (b : ℕ → ℝ),
      0 ≤ θ → θ ≤ 7/32 → 1 ≤ X → 1 ≤ R → 1 ≤ S → 1 ≤ G →
      0 ≤ J → J ≤ S → 1 ≤ L → 0 ≤ E → 0 ≤ H → 0 < m →
      J ≤ L*R^2*S^2/X →
      (∀ h : ℕ, 0 < h → 0 ≤ b h ∧ b h ≤ E*J^2*S^2/(h : ℝ)) →
      let support := (Finset.Icc 1 K).filter (fun h => h.primeFactors ⊆ m.primeFactors)
      (∑ h ∈ support, (h : ℝ)^(θ-1)) ≤ H →
      let A : ℝ := m
      let C := R
      let D := R*S
      let S₀ := S^2/G
      let N := J*S/G
      let spectral :=
        (∑ h ∈ support, (A*(h : ℝ))^θ *
          (C*S₀*(N/(h : ℝ)+S₀)*(C+D)+A*N*S₀)*b h) +
        (C*S₀*(C*D)^(2*θ)*(N+S₀)^(1-θ)*(C+D)^(1-2*θ)+D^2*N)*b 1
      spectral/(R^4*S^6) ≤ 4*E*L^3 *
        (H*(A^θ*R^2*S^5/X^2 + A^(1+θ)*R^2*S^5/X^3) +
          R^(2+2*θ)*S^(5-2*θ)/X^2 + R^4*S^5/X^3)) := by
  classical
  intro θ X R S G J L E H m K b hθ ht hX hR hS hG hJ hJS hL hE hH hm hcut hb support hSupp A C D S₀ N spectral
  have r : 0 < R := by linarith
  have s : 0 < S := by linarith
  have x : 0 < X := by linarith
  have g : 0 < G := by linarith
  have l : 0 < L := by linarith
  have a : 0 < A := by dsimp only [A]; exact_mod_cast hm
  have h0 : 0 ≤ S₀ := by dsimp only [S₀]; positivity
  have n0 : 0 ≤ N := by dsimp only [N]; positivity
  have hS₀ : S₀ ≤ S^2 := div_le_self (by positivity) hG
  have n₁ : N ≤ J*S := div_le_self (by positivity) hG
  have n₂ : N ≤ S^2 := n₁.trans (by rw [sq]; gcongr)
  have rcd : C+D ≤ 2*(R*S) := by dsimp only [C,D]; nlinarith only [mul_nonneg r.le (sub_nonneg.mpr hS)]
  let Q := R^4*S^6
  have q : 0 < Q := by dsimp only [Q]; positivity
  let W := L^3*Q/X^2
  let Y := L^3*Q*R^2*S^5/X^3
  have lpow : L^2 ≤ L^3 := by simpa using pow_le_pow_right₀ hL (show 2 ≤ 3 by decide)
  have jw : J^2*S^2 ≤ W := calc
    _ ≤ (L*R^2*S^2/X)^2*S^2 := by gcongr
    _ = L^2*Q/X^2 := by dsimp only [Q]; ring
    _ ≤ W := by dsimp only [W]; gcongr
  have jy : J^3*S^5 ≤ Y := calc
    _ ≤ (L*R^2*S^2/X)^3*S^5 := by gcongr
    _ = Y := by dsimp only [Y,Q]; ring
  have ap : A^(1+θ) = A*A^θ := by rw [Real.rpow_add a,Real.rpow_one]
  let M := E*(4*A^θ*R^2*S^5*W+A^(1+θ)*Y)
  have mpos : 0 ≤ M := by dsimp only [M,W,Y,Q]; positivity
  have point {h:ℕ} (hh:h ∈ support) :
      (A*(h:ℝ))^θ*(C*S₀*(N/(h:ℝ)+S₀)*(C+D)+A*N*S₀)*b h ≤ (h:ℝ)^(θ-1)*M := by
    have hp := (mem_Icc.mp (mem_filter.mp hh).1).1
    have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hp
    have hp' : 0 < (h:ℝ) := by linarith
    obtain ⟨bn₁,bn₂⟩ := hb _ hp
    have hn : N/(h:ℝ)+S₀ ≤ 2*S^2 := by linarith only [div_le_self n0 hh1,n₂,hS₀]
    have spb : C*S₀*(N/(h:ℝ)+S₀)*(C+D)+A*N*S₀ ≤ 4*R^2*S^5 + A*J*S^3 := calc
      _ ≤ R*S^2*(2*S^2)*(2*(R*S))+A*(J*S)*S^2 := by dsimp only [C]; gcongr
      _ = _ := by ring
    calc
      _ ≤ (A*(h:ℝ))^θ*(4*R^2*S^5 + A*J*S^3)*(E*J^2*S^2/(h:ℝ)) := by gcongr
      _ = (h:ℝ)^(θ-1)*(E*(4*A^θ*R^2*S^5*(J^2*S^2)+A^(1+θ)*(J^3*S^5))) := by
        rw [Real.rpow_sub hp',Real.rpow_one,Real.mul_rpow a.le hp'.le,ap]; ring
      _ ≤ _ := by dsimp only [M]; gcongr
  have sm := (sum_le_sum fun h hh => point hh)
  rw [←sum_mul] at sm
  have main := sm.trans (mul_le_mul_of_nonneg_right hSupp mpos)
  let P := R^(2+2*θ)*S^(5-2*θ)
  have hps : 0 ≤ P := by dsimp only [P]; positivity
  have sb : C*S₀*(C*D)^(2*θ)*(N+S₀)^(1-θ)*(C+D)^(1-2*θ) ≤ 4*P := calc
    _ ≤ R*S^2*(R^2*S)^(2*θ)*(2*S^2)^(1-θ)*(2*(R*S))^(1-2*θ) := by
      have cd : C*D = R^2*S := by dsimp only [C,D]; ring
      have ns : N+S₀ ≤ 2*S^2 := by linarith
      have h1 : 0 ≤ 1-θ := by linarith
      have h2 : 0 ≤ 1-2*θ := by linarith
      rw [cd]
      gcongr
    _ ≤ _ := by simpa only [P,mul_assoc] using lichtmanShape hR hS hθ ht
  have db : D^2*N ≤ R^2*J*S^3 := calc
    _ ≤ (R*S)^2*(J*S) := by dsimp only [D]; gcongr
    _ = _ := by ring
  have b1n := (hb 1 Nat.one_pos).1
  have b1 : b 1 ≤ E*J^2*S^2 := by simpa using (hb 1 Nat.one_pos).2
  have extra : (C*S₀*(C*D)^(2*θ)*(N+S₀)^(1-θ)*(C+D)^(1-2*θ)+D^2*N)*b 1
      ≤ E*(4*P*W+R^2*Y) := calc
    _ ≤ (4*P+R^2*J*S^3)*(E*J^2*S^2) := by gcongr
    _ = E*(4*P*(J^2*S^2)+R^2*(J^3*S^5)) := by ring
    _ ≤ _ := by gcongr
  apply (div_le_iff₀ q).mpr
  refine (add_le_add main extra).trans ?_
  calc
    _ ≤ H*(E*(4*A^θ*R^2*S^5*W+4*A^(1+θ)*Y))+E*(4*P*W+4*R^2*Y) := by
      dsimp only [M]
      gcongr <;> nlinarith only [Real.rpow_nonneg a.le (1+θ),sq_nonneg R]
    _ = _ := by dsimp only [P,W,Y,Q]; ring