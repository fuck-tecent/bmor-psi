import Conjectures.Goldbach.Anon05Conditional.AcDensity
import Conjectures.Goldbach.Anon05Conditional.AcShell
import Conjectures.Goldbach.Anon05Conditional.AcWeights
import Conjectures.Goldbach.Anon05Conditional.AcReduce
import Conjectures.Goldbach.Anon05Sign.AsPFinish
import Conjectures.Goldbach.Anon05Sign.AsPDist
import Conjectures.Goldbach.Anon05Sign.AsALow
import Conjectures.Goldbach.Anon05Sign.AsSMedium
import Conjectures.Goldbach.Anon05Sign.AsHigh

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
open As05
namespace Ac05


theorem conditional (prior : AsDiskAll) : (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let _U := fun X : ℕ => Real.log (Real.log X)
    let Z := fun z : ℤ × ℤ => (⟨z.1,z.2⟩ : GaussianInt)
    let l := fun z : GaussianInt => (-1 : ℤ)^(UniqueFactorizationMonoid.factors z).card
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let T := (S X).filter (fun z => Squarefree (Z z) ∧ Squarefree (Z z + 1))
    ∀ s t : ℤ, |s| = 1 → |t| = 1 → |((T.filter (fun z => l (Z z) = s ∧ l (Z z+1) = t)).card : ℝ)/T.card - 1/4| ≤ C / (Real.log X)^γ) := by
  obtain ⟨c,hc,hsep⟩ := distinct_bound lowRadial medium high
  have hden := density shell
  obtain ⟨K,hk,hd⟩ := prior
  let α := min (1/200000:ℝ) (c/40)
  have ha : 0 < α := lt_min (by norm_num) (by positivity)
  have hb := b_pos
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop.eventually hsep).and
      ((tendsto_natCast_atTop_atTop.eventually
        (tendsto_log_atTop.eventually (eventually_ge_atTop 24))).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3:ℝ))).and (log_bound 2))))
  refine Ac05.reduce (K*π) (α*b) (by positivity) (by positivity) n ?_ hden
  intro X hx
  obtain ⟨hsep',hl,hx3,hs⟩ := hn X hx
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hs
  let l := log X
  let L := min (l^(1/200000 : ℝ)) (exp (D X l X X M 0/40))
  have hl1 : 1 ≤ l := by dsimp [l]; linarith
  have hL : l^α ≤ L := shift_loss hl1 ((dist_eq X).symm ▸ hsep')
  have hq : l^(4/200000 : ℝ) ≤ l :=
    Real.rpow_le_self_of_one_le hl1 (by norm_num)
  have hL1 : 1 ≤ L^(1/100 : ℝ) := Real.one_le_rpow
    ((Real.one_le_rpow hl1 ha.le).trans hL) (by norm_num)
  have hs' := shift_size hx3 hl hs
  have gen (g : Fn) (hg : B g) (η : G) (hη : N η = 1) :
      ‖corr X M g η 1 0‖ ≤ K*π*X/(log X)^(α*b) := by
    have hu := hd X l X X M g 0 0 hx3 MB hg MU hq hs' η 1
      hη.ge (hη.le.trans hL1) one_ne_zero
    change ‖∑' z : G, if N z ≤ X ∧ 1 ∣ z-0 then M z*g (z+η) else 0‖/(π*X) ≤ K*L^(-b) at hu
    rw [corr_sum] at hu
    exact shift_decay (by linarith) hk hl1 ha hL hu
  exact ⟨gen _ MB 1 N_one,gen _ WB 1 N_one,gen _ WB (-1) (by simp)⟩

end Ac05
