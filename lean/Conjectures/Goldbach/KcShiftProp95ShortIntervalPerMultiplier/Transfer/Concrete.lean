import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.ExtConcrete
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.MinorScale
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Prop1017.Sum
namespace KcShift95.Transfer
open scoped BigOperators
open Classical Finset
noncomputable section

def cellPrm (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (θ₂ ι ϱ δ A₀ : ℝ)
    (η ψ : ℝ → ℝ) (M N₀ Y D : ℕ) (U : Finset ℕ) (T : ℕ → ℝ × ℝ) (d₁ γ₀ : ℝ) : PrmW where
  θ₂ := θ₂
  ι := ι
  ϱ := ϱ
  δ := δ
  A₀ := A₀
  k := k
  η := η
  ψ := ψ
  H := H
  lam := lam
  M := M
  N₀ := N₀
  Y := Y
  D := D
  g₁ := 1/5
  g₂ := 7/10
  U := U
  T := T
  ext := Wide.Born.G3 H (N:ℝ) k lam T Y D d₁ γ₀ ((M:ℝ)*N₀)
  N := N

def g3CutExp (k : ℕ) (ι d₁ γ₀ : ℝ) : ℝ := (k:ℝ)*ι+8*KcSec10.Cells.K0of d₁+γ₀+3
def g3Cμ (k : ℕ) : ℝ := 2^(k+9)
def g3CZ (k : ℕ) : ℝ := 144*2^k
def g3Budget (k : ℕ) (ι d₁ γ₀ E C A₀ : ℝ) : ℝ :=
  (k:ℝ)*ι+10*KcSec10.Cells.K0of d₁+γ₀+3+(E+4*C+3*A₀)

theorem hyp_cellPrm (H : ℕ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ)
    (θ₂ ι ϱ δ A₀ C E B₀ : ℝ) (η ψ : ℝ → ℝ) (M N₀ Y D : ℕ)
    (U : Finset ℕ) (T : ℕ → ℝ × ℝ) (d₁ γ₀ : ℝ)
    (hN : N ≠ 0) (hθ₀ : 0 < θ₂) (hθ₁ : θ₂ < 1/2) (hι : 0 < ι) (hθι : θ₂+ι < ϱ)
    (hϱ : ϱ < 1-θ₂) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1/2) (hA : 0 < A₀) (hk : 1 ≤ k)
    (hη : KcShiftTII.IsBump η) (hψ : KcShiftTII.IsCutoff ψ)
    (hH : 4 ≤ H) (hL20 : Real.exp 20 ≤ Real.log (H:ℝ)) (hB2 : 2 ≤ B₀)
    (hf : KcThm26.Family H k lam B₀ θ₂)
    (hcop : ∀ i : Fin k, ∀ p ∈ KcThm26.markSet H k lam i, ¬ (p:ℤ) ∣ N)
    (hM : (H:ℝ)^δ ≤ M) (hN₀ : (H:ℝ)^δ ≤ N₀) (hMN : M*N₀ ≤ 4*H)
    (hY : 1 ≤ Y) (hNY : |(N:ℝ)| ≤ (Y:ℝ)*M*N₀) (hAY : (KcThm26.AY H k lam Y).Nonempty)
    (hD : 1 ≤ D) (hDhi : D ≤ (4*Y)^(2*KcShiftTII.Jpar (H:ℝ) ι))
    (hd : 0 ≤ d₁) (hγ : 0 ≤ γ₀) (hBig : g3Budget k ι d₁ γ₀ E C A₀ ≤ B₀)
    (hZ : g3CZ k * Real.log (H:ℝ)^(g3CutExp k ι d₁ γ₀) ≤ Real.exp (Real.log (H:ℝ)^θ₂)) :
    let P := cellPrm H N k lam θ₂ ι ϱ δ A₀ η ψ M N₀ Y D U T d₁ γ₀
    HypW P ∧ KcSec10.W.ExtCond H k lam ι A₀ C E Y D (g3CutExp k ι d₁ γ₀) (g3Cμ k) (g3CZ k) P.ext := by
  dsimp only
  let P := cellPrm H N k lam θ₂ ι ϱ δ A₀ η ψ M N₀ Y D U T d₁ γ₀
  have hx : 1 < (H:ℝ) := by exact_mod_cast (by omega : 1 < H)
  have hL : 1 ≤ Real.log (H:ℝ) := by
    have := Real.add_one_le_exp (20:ℝ)
    linarith
  have hExt : KcSec10.W.ExtCond H k lam ι A₀ C E Y D
      (g3CutExp k ι d₁ γ₀) (g3Cμ k) (g3CZ k) P.ext :=
    KcShift95.Switch.extCond_G3 (N:ℝ) hf hB2 hθ₁ hL20 hk T Y D d₁ γ₀ ((M:ℝ)*N₀)
      ι A₀ C E hd hγ hι.le hD hBig
  refine ⟨?_,hExt⟩
  refine ⟨hN,hcop,hθ₀,hθ₁,hι,hθι,hϱ,hδ₀,hδ₁,hA,hk,by norm_num [P,cellPrm],
    hη.2.2,hψ.2.2.2.2,hψ.2.2.1,hH,?_,hf.2.1,hf.2.2,hM,hN₀,hMN,hY,hNY,hAY,hD,hDhi,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right hB2 (Real.log_nonneg hL)).trans hf.1
  · exact KcShift95.Switch.G3_add_int H (N:ℝ) k lam T Y D d₁ γ₀ ((M:ℝ)*N₀)
  · intro c hc
    obtain ⟨hcI,hpc⟩ := mem_filter.mp hc
    obtain ⟨_,_,Z,hCZ,hZ01,hcZ⟩ := hExt c (mem_Icc.mp hcI).1 (mem_Icc.mp hcI).2 hpc
    refine ⟨Z,hCZ.trans ?_,hcZ⟩
    unfold ZB Lg
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ (by positivity)) (by positivity)
end
end KcShift95.Transfer
