import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part002

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Balance.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
namespace Zsqrt3Chen.GoldenTypeI

theorem balanced_generator {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hr1 : 3<r) (A : Ideal GZ) (hA : A≠⊥) :
    ∃ q : GZ, Ideal.span ({q} : Set GZ) = A ∧ 0<σ r q ∧ 0 < |σ s q| ∧
      σ r q ≤ 5*Real.sqrt (HinzVaughan.normI A) ∧
      σ r q + |σ s q| ≤ 19/4*Real.sqrt (HinzVaughan.normI A) := by
  let : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
  obtain ⟨d,hd⟩ := (inferInstance : A.IsPrincipal).principal
  change A = Ideal.span ({d} : Set GZ) at hd
  have hd0 : d ≠ 0 := by rintro rfl; exact hA (hd.trans Ideal.span_singleton_zero)
  obtain ⟨q,hq,hrq,hsq,hp,hrb,hsb⟩ := balanced_modulus_associate htr hnm hr1
    (W:=1) (H:=1) (by norm_num) (by norm_num) hd0
  let N : ℝ := (Nat.card (GZ ⧸ A) : ℝ)
  have hpN : N = σ r q*|σ s q| := by
    dsimp [N]
    rw [hd,←hq,GoldenModulus.golden_quotient_card,Nat.cast_natAbs,Int.cast_abs,
      σ_norm htr hnm,abs_mul,abs_of_pos hrq]
  have hN : 0<N := hpN ▸ mul_pos hrq hsq
  have hEq : N*Real.sqrt (1/N) = Real.sqrt N := by
    have hl : 0≤N*Real.sqrt (1/N) := by positivity
    have hr : 0≤Real.sqrt N := Real.sqrt_nonneg _
    have h : (N*Real.sqrt (1/N))^2 = (Real.sqrt N)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity : 0≤1/N),Real.sq_sqrt hN.le]
      field_simp
    have h' := (sq_eq_sq_iff_abs_eq_abs _ _).mp h
    rwa [abs_of_nonneg hl,abs_of_nonneg hr] at h'
  have hhb : 1/σ r q + 1/|σ s q| ≤ 19/4*Real.sqrt (1/N) := by
    unfold N
    rw [hd]
    simpa only [one_mul] using hsb
  have hx := mul_le_mul_of_nonneg_left hhb hN.le
  have hx' : N*(1/σ r q + 1/|σ s q|) = σ r q + |σ s q| := by rw [hpN]; field_simp <;> ring
  rw [hx',show N*(19/4*Real.sqrt (1/N))=19/4*(N*Real.sqrt (1/N)) by ring,hEq] at hx
  exact ⟨q,hq.trans hd.symm,hrq,hsq,show σ r q≤5*Real.sqrt N by linarith,hx⟩


end Zsqrt3Chen.GoldenTypeI
