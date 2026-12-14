import Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17Cells
import Conjectures.Goldbach.AntoQuatOneThirteenAllspaceOddprimeIffConjecture.Q17Second

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,1,7,7).

namespace Q17
open Q17MaxCore Finset Filter Joint
open scoped Classical
noncomputable section

set_option maxHeartbeats 800000 in
theorem tiles (P : Params) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, TileBound P C T := by
  obtain ⟨C,hC,h1⟩ := firstMajor P
  obtain ⟨E,hE,h2⟩ := secondMajor P
  refine ⟨E+((P.D:ℝ)*P.A)*C, by positivity,?_⟩
  filter_upwards [h1,h2,eventually_ready P] with T h1 h2 h
  intro q hq a _ha β hβ i hi j hj
  let u (n : ℕ) : ℂ := (θ (P.pn n):ℂ)*e (-β*(n:ℝ))
  have hu : ∀ n ∈ Ioc (P.lo T) (P.hi T), ‖u n‖ ≤ L T^2 := by
    intro n hn
    obtain ⟨hp,_⟩ := h.size n hn 1 (mem_Icc.mpr ⟨le_rfl,h.hpos⟩)
    unfold u
    rw [norm_mul,h4_norm_e,mul_one]
    exact (Ready.theta_bound hp.1 hp.2).trans (by nlinarith only [h.hL])
  have one := h1 q hq i hi β hβ
  have two := h2 q hq i hi j hj u hu
  have hadj : (if IsUnit ((P.c'+(P.D:ℤ)*((i:ℤ)-(P.A:ℤ)*j) : ℤ) : ZMod (P.D*P.A*q)) then
              (P.D:ℂ)*P.A*H T/(P.D*P.A*q).totient else 0) = D2 P q i j * (H T:ℂ) := by
    unfold D2
    split <;> ring
  rw [hadj] at two
  exact combine_tile (I := (Ioc (P.lo T) (P.hi T)).filter (fun n : ℕ => (n:ZMod q) = i))
    (u := u) (g := fun n => ∑ t ∈ (Icc 1 (H T)).filter (fun t : ℕ => (t:ZMod q)=j),
      (θ (P.pt n t):ℂ)) (d := D1 P q i) (Jm := P.poly.Jint T β)
    (C := C) (E := E) (T := T) (by positivity)
    (d2_bound P i j (mem_Icc.mp hq).1) (h4_norm_e ((a:ℝ)/q * ((P.g j:ℝ) - (i:ℝ)))) one two

end
end Q17
