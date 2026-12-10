import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SquarefullDecomposition
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.FrozenSmallPartReduction

section

open scoped BigOperators Classical MatrixGroups

namespace BlomerPascadiResearch

theorem frozen_small_squarefull_part {ε : ℝ} (hε : 0<ε) : ∃ C : ℝ,0<C ∧ smallPartBound C ε := by
  obtain ⟨A,hA,hgate⟩ := mixed_fourth_gate (show 0<2*ε by positivity)
  let C := max 1 (65536*A)
  have hC : 1≤C := le_max_left _ _
  have hC2 : 65536*A≤C^2 := (le_max_right ..).trans (le_self_pow₀ hC (by decide : (2:ℕ)≠0))
  refine ⟨C,by linarith,?_⟩
  intro q d a b hq ho hd hcop hc hsize ha hb
  let c := q*d
  have hcN : 0<c := Nat.mul_pos (Nat.pos_of_ne_zero hq.ne_zero) hd
  have hcR : 0<(c:ℝ) := by exact_mod_cast hcN
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero (q*d) := ⟨hcN.ne'⟩
  let : Fintype (RingLine (ZMod d)) := Fintype.ofFinite _
  let : Fintype (RingLine (ZMod (q*d))) := Fintype.ofFinite _
  let : Fintype (modulusHom (dvd_mul_left d q)).range := Fintype.ofFinite _
  let : Fintype (modulusHom (dvd_mul_left d q)).rangeRestrict.ker := Fintype.ofFinite _
  let basis := stdOrthonormalBasis ℂ (supportedSpace (mixedEnd (d:=d) hq))
  let H := c.sqrt/8+1
  let R := A*(c:ℝ)^(31/16+2*ε:ℝ)
  have hR : 0≤R := mul_nonneg hA.le (Real.rpow_nonneg hcR.le _)
  obtain ⟨hH,hH2,_,_⟩ := squarefree_window hc
  have hs : H^2≤c := (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans hH2
  have hτ := hgate q d H hq basis ho hcop hH hs hsize
  have hu (i : ℕ) (hi : i∈unitInterval c c.sqrt) : IsUnit (i:ZMod c) := by
    rw [← ZMod.coe_unitOfCoprime i (Finset.mem_filter.mp hi).2]
    exact Units.isUnit _
  have hmain := square_box_from_spectral (c:=q*d) hc hR (fun b' =>
    mixed_packet_energy hq hcop basis hR hτ _ _ b' hu) a b ha hb
  let X := (c:ℝ)^(47/32+ε:ℝ)
  have hX : 0≤X := Real.rpow_nonneg hcR.le _
  have hp : (c:ℝ)*(c:ℝ)^(31/16+2*ε:ℝ)=X^2 := by
    dsimp only [X]
    nth_rw 1 [← Real.rpow_one (c:ℝ)]
    rw [← Real.rpow_add hcR,← Real.rpow_mul_natCast hcR.le]
    congr 1
    push_cast; ring
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (mul_nonneg (by linarith : 0≤C) hX)
  calc
    _ ≤ 65536*(c:ℝ)*R := hmain
    _ = (65536*A)*((c:ℝ)*(c:ℝ)^(31/16+2*ε:ℝ)) := by dsimp only [R]; ring
    _ ≤ C^2*X^2 := by rw [hp]; gcongr
    _ = _ := (mul_pow ..).symm

theorem all_moduli_square_box {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (c : ℕ) (a b : ℕ → ℂ),0<c → (∀ m,‖a m‖≤1) → (∀ n,‖b n‖≤1) →
    ‖∑ m∈unitInterval c c.sqrt,∑ n∈unitInterval c c.sqrt,a m*b n*frozenKernel c m n‖ ≤ C*(c:ℝ)^(47/32+ε:ℝ) := by
  obtain ⟨A,hA,hs⟩ := frozen_small_squarefull_part hε
  exact frozen_remaining_from_small_parts hε hA hs

end BlomerPascadiResearch

end
