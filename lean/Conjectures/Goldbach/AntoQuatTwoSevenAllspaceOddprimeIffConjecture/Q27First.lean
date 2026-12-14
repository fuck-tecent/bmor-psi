import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27FirstShift

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25First.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).
-- Quadratic sums adapted from bowenzhu433-tech, goldbach-proofs 712a92994,
-- AgfQuatOneThreeMaximalAllspaceUniversalConjecture, Core and Tracks 1, 2 and 4.

namespace Q27
open Q27MaxCore Finset Filter
open scoped Classical

namespace First

def scale (P : Params) : ℕ := P.c.natAbs + P.D * (5 * P.W)

lemma scale_pos (P : Params) : 0 < scale P := by
  have := P.hD
  have hw : 0 < P.W := by unfold Params.W; have := P.ha; omega
  unfold scale
  positivity

lemma span (P : Params) (T : ℕ) (ht : P.c.natAbs+4 ≤ T) :
    T ≤ leftEnd P (P.lo T) ∧ P.lo T ≤ P.hi T ∧
      ∀ k ≤ P.hi T - P.lo T, leftEnd P (P.lo T) + P.D*k ≤ scale P * T^2 := by
  have hw : 3 ≤ P.W := by unfold Params.W; have := P.ha; have := P.hb; have := P.hb4; omega
  have hh : 2*T ≤ P.lo T := by
    unfold Params.lo
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    calc
      _ ≤ 3 * 3 * T^2 := by nlinarith [show 4 ≤ T by omega]
      _ ≤ 3 * P.W * T^2 := by gcongr
  have hle : P.lo T ≤ P.hi T := by
    unfold Params.lo Params.hi
    exact (Nat.div_le_self _ _).trans (by gcongr; omega)
  have hit : P.lo T ≤ P.D * P.lo T :=
    Nat.le_mul_of_pos_left _ P.hD
  have hlow : T ≤ leftEnd P (P.lo T) := by
    unfold leftEnd
    have hcast : (P.lo T:ℤ) ≤ (P.D:ℤ) * P.lo T := by exact_mod_cast hit
    omega
  refine ⟨hlow, hle, ?_⟩
  intro k hk
  have h1 : leftEnd P (P.lo T) ≤ P.c.natAbs + P.D * P.lo T := by
    unfold leftEnd
    have hcast : (↑(P.D*P.lo T:ℕ):ℤ) = (P.D:ℤ) * P.lo T := by push_cast; rfl
    omega
  have h2 : P.lo T + k ≤ P.hi T := by omega
  calc
    _ ≤ P.c.natAbs + P.D * P.lo T + P.D*k := Nat.add_le_add_right h1 _
    _ = P.c.natAbs + P.D*(P.lo T+k) := by ring
    _ ≤ P.c.natAbs * T^2 + P.D*(P.hi T) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)) (Nat.mul_le_mul_left _ h2)
    _ = _ := by unfold scale Params.hi; ring

noncomputable def osc (P : Params) : ℝ := 2 * Real.pi * (5 * P.W)

lemma budget (P : Params) (T : ℕ) (β δ C : ℝ)
    (ht : 1 ≤ T) (hl : 1 ≤ L T) (hpow : L T ^ 220 ≤ (T:ℝ))
    (hβ : |β| ≤ Δ T) (hd : |δ| ≤ P.D) (hc : 0 < C) :
    2 * (C * (T:ℝ)^2 / L T ^ 220) *
      (1 + 2 * Real.pi * |β| * (↑(P.hi T-P.lo T : ℕ):ℝ)) +
        |δ| * (2 * Real.pi * |β| * (↑(P.hi T-P.lo T : ℕ):ℝ)) ≤
      (2*C*(1+osc P)+(P.D:ℝ)*osc P) * (T:ℝ)^2 / L T ^ 200 := by
  have htt : (1:ℝ) ≤ T := by exact_mod_cast ht
  have htp : (0:ℝ) < T := zero_lt_one.trans_le htt
  have hlp : 0 < L T := zero_lt_one.trans_le hl
  have hr : 1 ≤ (T:ℝ)^2 / L T ^ 220 :=
    (one_le_div (by positivity)).mpr (hpow.trans (by nlinarith only [htt]))
  have hm : (↑(P.hi T-P.lo T : ℕ):ℝ) ≤ 5*(P.W:ℝ)*T^2 := by
    exact_mod_cast (show P.hi T-P.lo T ≤ 5*P.W*T^2 from Nat.sub_le _ _)
  have hosc : 0 ≤ osc P := by unfold osc; positivity
  have hB : 2 * Real.pi * |β| * (↑(P.hi T-P.lo T : ℕ):ℝ) ≤ osc P * L T ^ 20 := by
    calc
      _ ≤ 2 * Real.pi * Δ T * (5 * (P.W:ℝ)*T^2) := by
        have := (abs_nonneg β).trans hβ
        gcongr
      _ = _ := by unfold Δ osc; field_simp
  have h1 : 1 + 2 * Real.pi * |β| * (↑(P.hi T-P.lo T : ℕ):ℝ) ≤
      (1+osc P) * L T ^ 20 := by
    rw [add_mul, one_mul]
    exact add_le_add (one_le_pow₀ hl) hB
  have h2 : |δ| ≤ (P.D:ℝ) * ((T:ℝ)^2 / L T ^ 220) :=
    hd.trans (le_mul_of_one_le_right (by positivity) hr)
  calc
    _ ≤ 2 * (C * (T:ℝ)^2 / L T ^ 220) * ((1+osc P) * L T ^ 20) +
        (P.D:ℝ) * ((T:ℝ)^2 / L T ^ 220) * (osc P * L T ^ 20) := by
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul h2 hB (by positivity) (by positivity))
    _ = _ := by
      rw [show L T ^ 220 = L T ^ 200 * L T ^ 20 from pow_add _ 200 20]
      field_simp

end First

open First

theorem firstMajor (P : Params) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ q ∈ Icc 1 (Qcut T),
      ∀ j ∈ range q, ∀ β : ℝ, |β| ≤ Δ T →
      ‖(∑ n ∈ (Ioc (P.lo T) (P.hi T)).filter (fun n : ℕ => (n:ZMod q) = j),
        (θ (P.c + P.D*n) : ℂ) * e (-β * (n:ℝ))) -
      (if IsUnit ((P.c + P.D*j : ℤ) : ZMod (P.D*q)) then (P.D:ℂ)/(P.D*q).totient else 0) *
        (∫ x in (P.lo T:ℝ)..(P.hi T:ℝ), e (-β*x))‖ ≤ C * (T:ℝ)^2 / L T ^ 200 := by
  obtain ⟨C,hC,hbv⟩ := uniform_bv (scale P) (scale_pos P)
  have ho : 0 ≤ osc P := by unfold osc; positivity
  have hd : (0:ℝ) < P.D := by exact_mod_cast P.hD
  refine ⟨2*C*(1+osc P)+(P.D:ℝ)*osc P, by positivity, ?_⟩
  filter_upwards [hbv, h4_eventually_L_ge 1, eventually_ge_atTop (P.c.natAbs + 4),
    pow_small 20 (1/4) (1/P.D) (by norm_num) (by positivity),
    pow_small 220 1 1 (by norm_num) (by norm_num)] with T hBV hl ht hqmax hpow
  rw [Real.rpow_one, one_mul] at hpow
  have hlp : 0 < L T := zero_lt_one.trans_le hl
  have htr : (1:ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  obtain ⟨hx,hlo,hmax⟩ := span P T ht
  intro q hq j _ β hβ
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
  have hmod : (↑(P.D*q:ℕ):ℝ) ≤ (T:ℝ)^(1/4:ℝ) := by
    have hq' : (q:ℝ) ≤ L T ^ 20 :=
      (show (q:ℝ) ≤ Qcut T by exact_mod_cast hq2).trans (Nat.floor_le (by positivity))
    rw [Nat.cast_mul]
    have he := mul_le_mul_of_nonneg_left (hq'.trans hqmax) hd.le
    rwa [← mul_assoc, mul_one_div, div_self hd.ne', one_mul] at he
  have hqm : P.D*q ≤ T := by
    have h1 := hmod.trans (Real.rpow_le_rpow_of_exponent_le htr (by norm_num : (1/4:ℝ) ≤ 1))
    rw [Real.rpow_one] at h1
    exact_mod_cast h1
  have hE := abelBound (wt P q j) (P.lo T) (P.hi T - P.lo T) β
    (2 * (C * (T:ℝ)^2 / L T^220)) (density P q j) (by positivity)
    (fun k hk => classErr P (P.lo T) k q j T (scale P) hq1 hqm hx (hmax k hk)
      hmod _ (by positivity) hBV)
  have hfinal := hE.trans (budget P T β (density P q j) C (by omega) hl hpow hβ
    (density_bound P q j hq1) hC)
  rw [Nat.add_sub_of_le hlo, ← Nat.cast_add, Nat.add_sub_of_le hlo] at hfinal
  have eqS :
      (∑ n ∈ Ioc (P.lo T) (P.hi T), (wt P q j n : ℂ) * e (-β * (n:ℝ))) =
        ∑ n ∈ (Ioc (P.lo T) (P.hi T)).filter (fun n : ℕ => (n:ZMod q) = j),
          (θ (P.c + P.D*n) : ℂ) * e (-β * (n:ℝ)) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    unfold wt
    split <;> simp
  have eqD : (density P q j : ℂ) =
      (if IsUnit ((P.c + P.D*j : ℤ) : ZMod (P.D*q)) then (P.D:ℂ)/(P.D*q).totient else 0) := by
    unfold density residue
    split <;> simp
  rw [eqS, eqD] at hfinal
  exact hfinal

end Q27
