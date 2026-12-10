import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.FamilyAndSeries
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.ExceptionalUnion

open scoped BigOperators

namespace KcShiftCor82

theorem result_of_uniform_l1 (hInput : UniformInput) : Result := by
  classical
  intro D β γ Ash hD hβ hβγ hAsh k hk
  obtain ⟨B₂, hB₂, hB⟩ := hInput D β γ Ash hD hβ hβγ hAsh k hk
  refine ⟨B₂, hB₂, ?_⟩
  intro B hBB
  obtain ⟨U, hU, x₀, hx₀, hL1⟩ := hB B hBB
  refine ⟨U + 1, by linarith, x₀, hx₀, ?_⟩
  intro x hx Ns hNs hN
  let L : ℝ := Real.log x
  let δ : ℝ := (γ - β) / 2
  let τ : ℝ := x * L ^ (-D - δ)
  let M : ℝ := U * x * L ^ (-D - γ)
  have hx3 : 3 ≤ x := hx₀.trans hx
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hτ : 0 < τ := mul_pos hxpos (Real.rpow_pos_of_pos hLpos _)
  have hbound : ∀ N ∈ Ns, ∀ u v : ℕ → ℝ,
      (∀ a ∈ mset k B x, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
        (∑ a ∈ mset k B x, |intervalError x N a (u a) (v a)|) ≤ M := by
    intro N hNN u v huv
    exact hL1 x hx N (hN N hNN).1 (hN N hNN).2.1 (hN N hNN).2.2 u v huv
  obtain ⟨E, hEA, hEmass, hgood⟩ :=
    exceptional_union (mset k B x) Ns (fun N a u v => intervalError x N a u v)
      Sa x τ M hxpos.le hτ
      (fun a ha => positive_of_mem_mset ha)
      (fun N _ a _ => Sa_ge_one N a) hbound
  have hratio : M / τ = U * L ^ (δ - γ) := by
    have hpow : L ^ (-D - δ) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
    calc
      M / τ = U * (L ^ (-D - γ) / L ^ (-D - δ)) := by
        dsimp only [M, τ]
        field_simp [hxpos.ne', hpow]
        <;> ring
      _ = U * L ^ ((-D - γ) - (-D - δ)) := by
        exact (congrArg (fun z : ℝ => U * z)
          (Real.rpow_sub hLpos (-D - γ) (-D - δ))).symm
      _ = U * L ^ (δ - γ) := by
        congr 2
        ring
  have hmass : (Ns.card : ℝ) * (M / τ) ≤ (U + 1) * L ^ (-δ) := by
    rw [hratio]
    calc
      (Ns.card : ℝ) * (U * L ^ (δ - γ)) ≤ L ^ β * (U * L ^ (δ - γ)) :=
        mul_le_mul_of_nonneg_right hNs (mul_nonneg hU.le (Real.rpow_nonneg hLpos.le _))
      _ = U * (L ^ β * L ^ (δ - γ)) := by ring
      _ = U * L ^ (β + (δ - γ)) := by rw [Real.rpow_add hLpos]
      _ = U * L ^ (-δ) := by
        have he : β + (δ - γ) = -δ := by dsimp only [δ]; ring
        rw [he]
      _ ≤ (U + 1) * L ^ (-δ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hLpos.le _)
  refine ⟨E, hEA, hEmass.trans hmass, ?_⟩
  intro a ha hnot N hNN u v hu huv hv
  change |intervalError x N a u v| ≤
    L ^ (-D - δ) * Sa N a * x / (a : ℝ)
  calc
    |intervalError x N a u v| ≤ τ * Sa N a / (a : ℝ) :=
      hgood a ha hnot N hNN u v hu huv hv
    _ = L ^ (-D - δ) * Sa N a * x / (a : ℝ) := by
      dsimp only [τ]
      ring

end KcShiftCor82
