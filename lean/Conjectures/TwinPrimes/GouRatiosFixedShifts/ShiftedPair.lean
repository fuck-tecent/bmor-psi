import Conjectures.TwinPrimes.GouRatiosFixedShifts.PairFormula
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Translation

open Complex MeasureTheory GouLegendre
namespace GouFixed
noncomputable section

theorem pair_translate {ω η ε : ℝ} (hω : ω ≤ 1/2) (hRC : RC ω) (hRH : RiemannHypothesis)
    (hη : 0 < η) (hη' : η ≤ 1/50) (hε : 0 < ε) :
    ∃ C Q : ℝ, 0 < C ∧ 8 ≤ Q ∧ ∀ a b u v : ℝ,
      Q ≤ a → a ≤ b → b ≤ 3*a/2 → |u|+|v| ≤ Real.sqrt (a/2) →
      let d : ℂ := (1/2+η : ℝ)
      let z : ℂ := (2*η : ℝ) + ((u+v : ℝ):ℂ)*I
      ‖(∫ t in a..b, Zl (d+((t+u:ℝ):ℂ)*I) * Zl (d+((v-t:ℝ):ℂ)*I)) -
          Kmain a b z‖ ≤ C * b ^ (1-ω+ε) := by
  obtain ⟨K,Q,hK,hQ,hB⟩ := pair_formula (by linarith : ω ≤ 1) hRC hRH hη hη' hε
  obtain ⟨D,hD,hDC⟩ := PC_line_bound hRH (by linarith : 0<2*η) (by linarith : 2*η≤1/8) hε
  let e := 1-ω+ε
  have he : 0 ≤ e := by dsimp [e]; linarith
  let k := (2:ℝ) ^ e
  let k' := (2:ℝ) ^ (1+ε)
  refine ⟨K*k+K*k'+2*D*k', max (2*Q) (4*Real.pi+16), by dsimp [k,k']; positivity,
    (by linarith : 8≤2*Q).trans (le_max_left _ _), ?_⟩
  intro a b u v ha hab hba huv d z
  have hq := (le_max_left _ _).trans ha
  have hπ := (le_max_right _ _).trans ha
  have ha8 : 8 ≤ a := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hs := Real.sq_sqrt (by linarith : 0≤a/2)
  have hs0 := Real.sqrt_nonneg (a/2)
  have hs4 : Real.sqrt (a/2) ≤ a/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha8) (by linarith : 0≤a)]
  have hu := abs_le.mp (by linarith [abs_nonneg v] : |u|≤Real.sqrt (a/2))
  have hshift := (abs_add_le u v).trans huv
  have ha' : Q ≤ a+u := by linarith
  have hab' : a+u ≤ b+u := by linarith
  have hba' : b+u ≤ 2*(a+u) := by linarith
  have hsr : |u+v| ≤ (a+u)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact hshift.trans (Real.sqrt_le_sqrt (by linarith))
  have raw := hB (a+u) (b+u) (u+v) ha' hab' hba' hsr
  let f (x : ℝ) := Zl (d+(x:ℂ)*I)*Zl (d+((u+v:ℝ):ℂ)*I-(x:ℂ)*I)
  have harg (t : ℝ) : d+((v-t:ℝ):ℂ)*I=d+((u+v:ℝ):ℂ)*I-((t+u:ℝ):ℂ)*I := by
    push_cast; ring
  simp_rw [harg]
  change ‖(∫ t in a..b, f (t+u)) - Kmain a b z‖ ≤ _
  rw [intervalIntegral.integral_comp_add_right]
  have hW := Wfun_translate (u:=u) (z:=z) (a:=a) (b:=b)
    (by dsimp [z]; simp; linarith) (by linarith) (by linarith)
    (by linarith [Real.pi_lt_four]) (by linarith [Real.pi_lt_four])
  have hdif : Kmain (a+u) (b+u) z - Kmain a b z =
      Cfun z * (Wfun (a+u) (b+u) z-Wfun a b z) := by
    unfold Kmain
    rw [show b+u-(a+u)=b-a by ring]
    ring
  have hC := (hDC (u+v)).2
  have hkmain : ‖Kmain (a+u) (b+u) z - Kmain a b z‖ ≤
      D*(1+|u+v|)^ε * (2*|u|) := by
    rw [hdif, norm_mul]
    exact mul_le_mul hC hW (norm_nonneg _) (by positivity)
  have hbs := Real.sq_sqrt (by linarith : 0≤b)
  have hsb : 1 ≤ Real.sqrt b := by simpa using Real.sqrt_le_sqrt hb1
  have hsB : 1+|u+v| ≤ 2*Real.sqrt b := by
    have := hshift.trans (Real.sqrt_le_sqrt (by linarith : a/2≤b))
    linarith
  have huB : |u| ≤ Real.sqrt b := (abs_le.mpr hu).trans (Real.sqrt_le_sqrt (by linarith))
  have hsmall : (Real.sqrt b)^(1+ε) ≤ b^e := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hb1 (by dsimp [e]; linarith)
  have heps : (1+|u+v|)^(1+ε) ≤ k'*b^e := by
    refine (Real.rpow_le_rpow (by positivity) hsB (by linarith)).trans ?_
    rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hsmall (by positivity)
  have huE : (1+|u+v|)^ε * |u| ≤ k'*b^e := by
    refine (mul_le_mul (Real.rpow_le_rpow (by positivity) hsB hε.le) huB (abs_nonneg _) (by positivity)).trans ?_
    have hsB' : Real.sqrt b ≤ 2*Real.sqrt b := by linarith
    refine (mul_le_mul_of_nonneg_left hsB' (Real.rpow_nonneg (by positivity) ε)).trans ?_
    rw [← Real.rpow_add_one (by positivity : 2*Real.sqrt b ≠ 0), add_comm ε,
      Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hsmall (by positivity)
  have hbig : (b+u)^e ≤ k*b^e := by
    have hh : b+u ≤ 2*b := by linarith
    simpa only [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by linarith : 0≤b)]
      using Real.rpow_le_rpow (by linarith : 0≤b+u) hh he
  calc
    _ ≤ ‖(∫ x in (a+u)..(b+u), f x)-Kmain (a+u) (b+u) z‖ +
        ‖Kmain (a+u) (b+u) z-Kmain a b z‖ := by simpa only [dist_eq_norm] using dist_triangle (∫ x in (a+u)..(b+u), f x) (Kmain (a+u) (b+u) z) (Kmain a b z)
    _ ≤ (K*(b+u)^e+K*(1+|u+v|)^(1+ε)) + D*(1+|u+v|)^ε*(2*|u|) :=
        (add_le_add raw hkmain)
    _ ≤ _ := by
      dsimp only [e] at *
      nlinarith only [mul_le_mul_of_nonneg_left hbig hK.le,
        mul_le_mul_of_nonneg_left heps hK.le, mul_le_mul_of_nonneg_left huE hD.le]

end
end GouFixed
