import Conjectures.Goldbach.AntoQuatOneThirteenAllspaceOddprimeIffConjecture.Q17SecondSizes

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,1,7,7).

namespace Q17
open Q17MaxCore Finset Filter
open scoped Classical
namespace Second

lemma moduli_limit (T R H : ℕ) (ht : 1 ≤ T) (hr : 200*R ≤ T) (hh : H ≤ T) :
    100*(R*(H+1)) ≤ T^2 := by
  calc
    _ ≤ 100*(R*(2*T)) := by gcongr; omega
    _ = (200*R)*T := by ring
    _ ≤ T*T := Nat.mul_le_mul_right _ hr
    _ = _ := (sq T).symm

lemma floor_upper {T : ℕ} {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ (T:ℝ)) : ⌊x⌋₊ ≤ T :=
  Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le hx).trans ht)

end Second

open Second

set_option maxHeartbeats 800000 in
theorem secondMajor (P : Params) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ q ∈ Icc 1 (Qcut T), ∀ i ∈ range q, ∀ j ∈ range q,
      ∀ u : ℕ → ℂ, (∀ n ∈ Ioc (P.lo T) (P.hi T), ‖u n‖ ≤ L T ^ 2) →
        ‖∑ n ∈ (Ioc (P.lo T) (P.hi T)).filter (fun n : ℕ => (n:ZMod q) = i), u n *
          ((∑ t ∈ (Icc 1 (H T)).filter (fun t : ℕ => (t:ZMod q)=j),
              (θ (P.c' + (P.D:ℤ)*((n:ℤ) - (P.A:ℤ)*t)) : ℂ)) -
            (if IsUnit ((P.c'+(P.D:ℤ)*((i:ℤ)-(P.A:ℤ)*j) : ℤ) : ZMod (P.D*P.A*q)) then
              (P.D:ℂ)*P.A*H T/(P.D*P.A*q).totient else 0))‖ ≤
          C * H T * (T:ℝ)^2 / L T ^ 200 := by
  obtain ⟨K,C,hK,hC,raw⟩ := secondRaw
  have hw : 0 < P.W := by unfold Params.W; have := P.ha; omega
  have hd := P.hD
  have ha := P.hA
  have hm : 0 < M P.D P.W P.A C := by unfold M; positivity
  refine ⟨K*Real.sqrt (6*(P.D:ℝ)*P.W) + M P.D P.W P.A C, by positivity, ?_⟩
  filter_upwards [First.h4_eventually_L_ge 2, First.pow_small 1000 1 1 (by norm_num) (by norm_num),
    eventually_ge_atTop 1000, eventually_ge_atTop (100*P.c'.natAbs),
    eventually_ge_atTop (200*(P.D*P.A)), eventually_ge_atTop (12*P.D*P.W+2)]
      with T hl hp ht hc hr hv
  rw [Real.rpow_one, one_mul] at hp
  have hl1 : 1 ≤ L T := by linarith
  have htp : 1 ≤ T := by omega
  have hs : T^2 ≤ P.D*(P.W*T^2) :=
    (Nat.le_mul_of_pos_left _ hw).trans (Nat.le_mul_of_pos_left _ hd)
  have hst : T ≤ P.D*(P.W*T^2) := (Nat.le_self_pow (by decide : 2 ≠ 0) T).trans hs
  have hh : H T ≤ T := floor_upper (by positivity : 0 ≤ L T ^ 1000) hp
  have hH : 0 < H T := Nat.floor_pos.mpr (one_le_pow₀ hl1)
  intro q hq i _ j _ u hu
  obtain ⟨hq0,hq1⟩ := mem_Icc.mp hq
  have hqT : q ≤ T := hq1.trans (floor_upper (by positivity : 0 ≤ L T^20)
    ((pow_le_pow_right₀ hl1 (by decide : 20 ≤ 1000)).trans hp))
  have hqB : 100*(P.D*P.A*q) ≤ P.D*(P.W*T^2) :=
    (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left _ (Nat.le_succ q))).trans
      ((moduli_limit T _ q htp hr hqT).trans hs)
  unfold Params.lo Params.hi at hu ⊢
  rw [mul_assoc 3,mul_assoc 5] at hu ⊢
  refine (raw P (P.W*T^2) (H T) q i j _ u hq0 hH (ht.trans hst) (hc.trans hst)
    ((moduli_limit T _ _ htp hr hh).trans hs) hqB (sq_nonneg _) hu).trans ?_
  unfold APbudget
  refine (add_le_add (power_error P.D P.W T K hK hl hp)
    (root_error P.D P.W P.A T C hC hl hv)).trans_eq ?_
  rw [add_mul, add_mul, add_div]
end Q17
