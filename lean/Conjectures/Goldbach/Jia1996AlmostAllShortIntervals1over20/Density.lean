import Conjectures.Goldbach.Selberg1943Huxley1972AlmostAllShortIntervals1over6.Transfer

open Filter Finset MeasureTheory SelbergShortTransfer
open scoped Topology
open private SelbergShortTransfer.density_from_moment from Conjectures.Goldbach.Selberg1943Huxley1972AlmostAllShortIntervals1over6.Transfer

namespace JiaShort

-- 沿用题库 3b439423 中 SelbergShortTransfer.from_grh 的模一特化，
-- 保留均方界允许的全部指数 0 < α < 1。
theorem weighted (hGRH : SingleN2sSelberg.GRHProp)
    (α δ : ℝ) (ha : 0 < α) (ha1 : α < 1) (hδ : 0 < δ) :
    Tendsto (fun X : ℕ => let H := ⌊(X : ℝ)^α⌋₊
      (((Finset.Icc X (2*X)).filter (fun n => δ*(H : ℝ) < err n H)).card : ℝ)/(X : ℝ))
      atTop (𝓝 0) := by
  classical
  obtain ⟨C,hC,hs⟩ := SingleN2sSelberg.selberg_primitive_mean_square hGRH
  apply SelbergShortTransfer.density_from_moment (C := 2*C) (by positivity) ha ha1 hδ
  intro X H hX hH hsize
  have hx : (1000 : ℝ) ≤ X := by exact_mod_cast hX
  have hh : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h := hs 1 (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one
    (2*(X : ℝ)) (H : ℝ) (by linarith) (by norm_num; linarith) hh (by linarith)
  have hi := SingleN2sSelberg.intervalIntegrable_S_sharp (1 : DirichletCharacter ℂ 1)
    (X := 2*(X : ℝ)) (h := (H : ℝ)) (by positivity)
  have hmax : ⌊4*(2*(X : ℝ))⌋₊ = 8*X := by
    rw [show 4*(2*(X : ℝ)) = ((8*X : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hχ (m : ℕ) : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    rw [Subsingleton.elim (m : ZMod 1) (1 : ZMod 1), map_one]
  have hleft : (2*(X : ℝ))/8 = (X : ℝ)/4 := by ring
  have hright : 2*(2*(X : ℝ)) = 4*(X : ℝ) := by ring
  dsimp only [] at h hi
  simp only [hleft, hright, hmax, hχ, one_mul, ite_true, Complex.ofReal_natCast] at h hi
  refine ⟨hi,h.trans_eq ?_⟩
  ring

end JiaShort
