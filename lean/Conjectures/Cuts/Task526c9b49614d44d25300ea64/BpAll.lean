import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineB

noncomputable section
namespace Ap2PowBpAll
open Ap2PowMomentEngine Ap2PowSignedOps Ap2PowScalarChain

private theorem mkBiasPackFast_b240_ne {k : ℕ} (hk : k ≤ 4) :
    (mkBiasPackFast k).b240 ≠ 0 := by
  dsimp only [mkBiasPackFast]
  have hN : 0 < NGrid k ∧ NGrid k < 2 ^ 28 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  exact biasFast_ne_zero (by decide) hN.1 hN.2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def bp0Fast : {bp : BiasPack // bp = mkBiasPackFast 0} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private theorem bp0_ne : bp0Fast.1.b240 ≠ 0 := by
  rw [bp0Fast.2]
  exact mkBiasPackFast_b240_ne (k := 0) (by decide)

def bp0 : {bp : BiasPack // bp = mkBiasPack 0} :=
  ⟨bp0Fast.1, bp0Fast.2.trans (mkBiasPackFast_eq (by decide))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def bp1Fast :
    {bp : BiasPack // bp = if bp0Fast.1.b240 = 0 then bp0Fast.1 else mkBiasPackFast 1} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private theorem bp1Fast_eq : bp1Fast.1 = mkBiasPackFast 1 := by
  simpa only [bp0_ne, ↓reduceIte] using bp1Fast.2

private theorem bp1_ne : bp1Fast.1.b240 ≠ 0 := by
  rw [bp1Fast_eq]
  exact mkBiasPackFast_b240_ne (k := 1) (by decide)

def bp1 : {bp : BiasPack // bp = mkBiasPack 1} :=
  ⟨bp1Fast.1, bp1Fast_eq.trans (mkBiasPackFast_eq (by decide))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def bp2Fast :
    {bp : BiasPack // bp = if bp1Fast.1.b240 = 0 then bp1Fast.1 else mkBiasPackFast 2} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private theorem bp2Fast_eq : bp2Fast.1 = mkBiasPackFast 2 := by
  simpa only [bp1_ne, ↓reduceIte] using bp2Fast.2

private theorem bp2_ne : bp2Fast.1.b240 ≠ 0 := by
  rw [bp2Fast_eq]
  exact mkBiasPackFast_b240_ne (k := 2) (by decide)

def bp2 : {bp : BiasPack // bp = mkBiasPack 2} :=
  ⟨bp2Fast.1, bp2Fast_eq.trans (mkBiasPackFast_eq (by decide))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def bp3Fast :
    {bp : BiasPack // bp = if bp2Fast.1.b240 = 0 then bp2Fast.1 else mkBiasPackFast 3} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private theorem bp3Fast_eq : bp3Fast.1 = mkBiasPackFast 3 := by
  simpa only [bp2_ne, ↓reduceIte] using bp3Fast.2

private theorem bp3_ne : bp3Fast.1.b240 ≠ 0 := by
  rw [bp3Fast_eq]
  exact mkBiasPackFast_b240_ne (k := 3) (by decide)

def bp3 : {bp : BiasPack // bp = mkBiasPack 3} :=
  ⟨bp3Fast.1, bp3Fast_eq.trans (mkBiasPackFast_eq (by decide))⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private noncomputable def bp4Fast :
    {bp : BiasPack // bp = if bp3Fast.1.b240 = 0 then bp3Fast.1 else mkBiasPackFast 4} := by
  refine ⟨?v, ?h⟩; case h => reduce; rfl

private theorem bp4Fast_eq : bp4Fast.1 = mkBiasPackFast 4 := by
  simpa only [bp3_ne, ↓reduceIte] using bp4Fast.2

def bp4 : {bp : BiasPack // bp = mkBiasPack 4} :=
  ⟨bp4Fast.1, bp4Fast_eq.trans (mkBiasPackFast_eq (by decide))⟩

end Ap2PowBpAll
end
