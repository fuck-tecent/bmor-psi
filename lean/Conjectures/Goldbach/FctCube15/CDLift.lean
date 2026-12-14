import Conjectures.Goldbach.FctCube15.CDPadic

namespace FctCube15.CD

open Polynomial

private theorem pd_pow4 {H : ℚ[X]} {n : ℕ}
    (h : PD (n+1) (H-X^2)) : PD (n+2) (H^2-X^4) := by
  have h' : PD 1 (H+X^2) := by
    rw [show H+X^2 = H-X^2 + (C (2 : ℚ))*X^2 by rw [map_ofNat]; ring]
    exact (h.weaken (by omega)).add ((PD.const Div2.two).left (PD.xp 2))
  rw [show H^2-X^4 = (H-X^2)*(H+X^2) by ring]
  exact h.mul h'

private theorem pd_low {L D B : ℚ[X]} {n : ℕ}
    (hl : L.natDegree ≤ 3) (hq : PD 0 L) (hd : PD 1 (D-1))
    (he : PD n (L*D + X^4*B)) : PD n L := by
  suffices ∀ i : ℕ, i ≤ n → PD i L from this n le_rfl
  intro i
  induction i with
  | zero => exact fun _ => hq
  | succ i ih =>
    intro hi
    have hp := (he.weaken hi).sub ((ih (by omega)).mul hd)
    rw [show L*D + X^4*B - L*(D-1) = L + X^4*B by ring] at hp
    intro k
    by_cases hk : 4 ≤ k
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < k)]
      exact Div2.zero _
    · simpa [coeff_add,coeff_X_pow_mul',hk] using hp k

private theorem pd_first {L G : ℚ[X]} {n : ℕ}
    (hl : PD n L) (hg : G.natDegree ≤ 1) (h1 : G.coeff 1=1)
    (h0 : L.coeff 0=125*G.coeff 0) : PD n (G-X) := by
  have hu : Div2 1 ((125:ℚ)-1) := by
    rw [show (125:ℚ)-1=2*(62:ℕ) by norm_num]
    exact Div2.two.left (Div2.nat 62)
  have hx := (hl 0).left hu.odd.2
  rw [h0, show 125*G.coeff 0*(125:ℚ)⁻¹ = G.coeff 0 by ring] at hx
  have he := eq_X_add_C_of_natDegree_le_one hg
  rw [h1, C_1,one_mul] at he
  rw [show G-X=C (G.coeff 0) by linear_combination he]
  exact PD.const hx

theorem step_lift {U L G H D : ℚ[X]} {n : ℕ}
    (hu : PD 1 (U-X^2)) (hs : Step U L G H D)
    (hh : PD (n+1) (H-X^2)) : PD (n+2) (U-X^2) := by
  obtain ⟨_,_,_,dl,il,dg,ig,h1,h0,_,id,_,he⟩ := hs
  have iu : PD 0 U := by simpa using hu.integral.add (PD.xp 2)
  have hi := iu.right (pd_pow4 hh)
  rw [show U*(H^2-X^4) = L*D + X^4*(G^2-U) by linear_combination he] at hi
  have pl := pd_low dl il.integral id hi
  have pg := pd_first pl dg h1 h0
  have pd : PD 0 D := by simpa using id.integral.add PD.one
  have hg : PD 0 G := by simpa using ig.integral.add PD.var
  have he' := hi.sub (pl.left pd)
  rw [add_sub_cancel_left] at he'
  have hu' : PD (n+2) (G^2-U) := by
    intro k
    simpa only [coeff_X_pow_mul] using he' (k+4)
  rw [show U-X^2 = (G-X)*(G+X) - (G^2-U) by ring]
  exact (pg.left (hg.add PD.var)).sub hu'

end FctCube15.CD
