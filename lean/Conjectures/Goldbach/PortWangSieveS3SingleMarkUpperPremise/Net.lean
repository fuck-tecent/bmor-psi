import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Facets
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Majorant
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Account
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Displacement

section

/-! The two parts of the exceptional sum use the same mark grid
and the same first-cut convention. -/
noncomputable section
namespace WangS3.Ledger
open Finset Filter Slices
open scoped Classical

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2500000 in
theorem terminal : Kernel.evenLimits.check 128 g h := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2500000 in
theorem initial_sum : Kernel.subtotal 128 u v 1024 ≤ 7040000000000 := by decide +kernel

theorem later (η : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
    (∑ i : Long 128, due (long 128 i) η k N) ≤ 704/1000000 := by
  refine Kernel.late cert ?_ ?_ η
  · intro j _ i ys hr
    exact Kernel.even_cap (by decide) terminal hr
  exact Kernel.marked_initial (T:=1408) (T':=1408) (Z:=70628) (W:=95172)
    (g:=g) (h:=h) (by decide) (by decide) (by decide) initial_sum

theorem paid (η : ℝ) (_hp : 0 < η) (_hu : η < 1/100000) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
      bill (fees (zones 128)) η k N ≤ 108/100000 := by
  filter_upwards [early_due η,later η] with N ha hb k hl hu
  rw [bill_eq,Fintype.sum_sum_type]
  exact (add_le_add (ha k hl hu) (hb k hl hu)).trans (by norm_num)

end WangS3.Ledger
end

end
