import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.BudgetDefs

/-!
The amplification budget at the residual prime-modulus scales. The two
joint bounds on M/p and M*T/p retain the product constraint on the original
three sides. This is needed even after allowing for the power saving
already built into the target.
-/

noncomputable section
open Filter

namespace Dwork.FKM
namespace OuterBudget

private lemma amplification_cost {X M T L Z B E K : ℝ} {p : ℕ}
    (hx : 1 ≤ X) (hp : (0 : ℝ) < p)
    (hp1 : 51 / 100 * Real.log X ≤ Real.log p)
    (hM : 1 ≤ M) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (hMM : Real.log M ≤ Real.log p + 38 / 10000 * Real.log X)
    (hMT : Real.log M + Real.log T ≤ Real.log p + 462 / 10000 * Real.log X)
    (hTT : Real.log T ≤ 894 / 10000 * Real.log X)
    (hLL : Real.log L = 8 / 100 * Real.log X)
    (hZ : 5 ≤ Z) (hZZ : Real.log Z = 1 / 10000 * Real.log X)
    (hB : B = 5 * X ^ (4 / 10000 : ℝ))
    (hE : 1 ≤ E) (hEZ : E ≤ Z) (hK : 1 ≤ K) (hKZ : K ≤ Z) :
    K*Z^3*B^4*E^4*ampCost p L M T ≤ (p:ℝ)^2*X^(-(1/1000:ℝ)) := by
  have x0 : 0 < X := by positivity
  have hl := Real.log_nonneg hx
  have m0 : 0 < M := by positivity
  have z0 : 0 < Z := by positivity
  have h5 : Real.log 5 ≤ 1 / 10000 * Real.log X :=
    (Real.log_le_log (by norm_num) hZ).trans_eq hZZ
  have hsum : Real.log (M + (p : ℝ)) ≤ Real.log p + 39 / 10000 * Real.log X := by
    let Y := (p : ℝ) * X ^ (38 / 10000 : ℝ)
    have Y0 : 0 < Y := by unfold Y; positivity
    have hY : Real.log Y = Real.log p + 38 / 10000 * Real.log X := by
      rw [show Y = _ from rfl, Real.log_mul hp.ne' (by positivity), Real.log_rpow x0]
    have h1 : M ≤ Y :=
      (Real.log_le_log_iff m0 Y0).mp (hMM.trans_eq hY.symm)
    have h2 : (p : ℝ) ≤ Y :=
      le_mul_of_one_le_right hp.le (Real.one_le_rpow hx (by norm_num))
    have h3 : M + (p : ℝ) ≤ 5 * Y := by linarith
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by norm_num) Y0.ne', hY] at h4
    linarith only [h4, h5]
  have haxis : Real.log (2*M*L + M) ≤ 1 / 10000 * Real.log X + Real.log M + Real.log L := by
    have h1 : 2*M*L + M ≤ 5*M*L := by nlinarith [le_mul_of_one_le_right m0.le hL]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) m0.ne'] at h2
    linarith only [h2, h5]
  have hprice : ampCost p L M T ≤ 5 * ((p:ℝ)^2 * X ^ (-(15 / 1000 : ℝ))) := by
    let Y := (p:ℝ)^2 * X ^ (-(15 / 1000 : ℝ))
    have hY : Real.log Y = 2 * Real.log p + -(15 / 1000) * Real.log X := by
      unfold Y
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow x0]
      norm_num
    have h0 : 0 < Y := by unfold Y; positivity
    rw [ampCost, show 5 * ((p:ℝ)^2 * X ^ (-(15 / 1000 : ℝ))) = Y + Y + Y + Y + Y by unfold Y; ring]
    refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
    all_goals
      apply (Real.log_le_log_iff (by positivity) h0).mp
      rw [hY]
      simp (disch := positivity) only [Real.log_mul, Real.log_sqrt, Real.log_div]
      linarith only [hl, hp1, hTT, hLL, hMT, hsum, haxis]
  have b0 : 0 < B := by rw [hB]; positivity
  refine (mul_le_mul_of_nonneg_left hprice (by positivity :
    0 ≤ K * Z^3 * B^4 * E^4)).trans ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [hB]
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow]
  push_cast
  linarith only [hl, h5, hZZ, Real.log_le_log (by positivity) hEZ,
    Real.log_le_log (by positivity) hKZ]

private lemma log_factor {X p : ℝ} {D : ℕ}
    (hx : 6 ≤ X) (hp : 1 ≤ p) (hpx : p ≤ X)
    (hd : (D : ℝ) ≤ 2 * p * X^3)
    (hY : 160001 ≤ X ^ (1 / 20000 : ℝ)) :
    1 ≤ 1 + Real.log (p * (2*X^3)^2 + D) ∧
    1 + Real.log (p * (2*X^3)^2 + D) ≤ X ^ (1 / 10000 : ℝ) := by
  have h1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by positivity
  have h2 : 1 ≤ p * (2*X^3)^2 + D := by
    have hh : 1 ≤ 2 * X ^ 3 := by linarith [one_le_pow₀ h1 (n := 3)]
    exact (one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ hh)).trans
      (le_add_of_nonneg_right (by positivity))
  have h3 : p * (2*X^3)^2 + D ≤ X^8 := by
    calc
      _ ≤ X * (2*X^3)^2 + 2 * X * X^3 := by gcongr; exact hd.trans (by gcongr)
      _ = 4 * X^7 + 2 * X^4 := by ring
      _ ≤ 4 * X^7 + 2 * X^7 := by gcongr; norm_num
      _ = 6 * X^7 := by ring
      _ ≤ X * X^7 := by gcongr
      _ = _ := by ring
  refine ⟨le_add_of_nonneg_right (Real.log_nonneg h2), ?_⟩
  have h4 := Real.log_le_log (by linarith) h3
  rw [Real.log_pow] at h4
  push_cast at h4
  have h5 := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 20000)
  rw [show (1 / 10000 : ℝ) = 1 / 20000 + 1 / 20000 by norm_num, Real.rpow_add hx0]
  nlinarith only [h4, h5, hY]


private theorem of_large {K : ℝ} (hK : 1 ≤ K) {X p U V W : ℕ}
    (hr : HardRange X p U V W) (hx : 6 ≤ (X:ℝ))
    (hY : 160001 ≤ (X:ℝ)^(1/20000:ℝ)) (hKZ : K ≤ (X:ℝ)^(1/10000:ℝ)) :
    let P := freqScale X p U
    let R := freqScale X p V
    let T := freqScale X p W
    let L := (X:ℝ)^(8/100:ℝ)
    let C := (X:ℝ)^3
    let Z := (X:ℝ)^(1/10000:ℝ)
    let D := ⌊2*(p:ℝ)*C⌋₊
    let E := 1 + Real.log ((p:ℝ)*(2*C)^2 + D)
    let B := 5*(X:ℝ)^(4/10000:ℝ)
    Paid X p P R T L C Z E D B K ∧ L ^ 2 ≤ (p : ℝ) ∧ P * R * L ^ 2 ≤ C := by
  let P := freqScale X p U
  let R := freqScale X p V
  let T := freqScale X p W
  let L := (X:ℝ)^(8/100:ℝ)
  let C := (X:ℝ)^3
  let Z := (X:ℝ)^(1/10000:ℝ)
  let D := ⌊2*(p:ℝ)*C⌋₊
  let E := 1 + Real.log ((p:ℝ)*(2*C)^2 + D)
  let B := 5*(X:ℝ)^(4/10000:ℝ)
  change Paid X p P R T L C Z E D B K ∧ L ^ 2 ≤ (p : ℝ) ∧ P * R * L ^ 2 ≤ C
  have hx1 : (1:ℝ) ≤ X := by linarith
  have hx0 : (0:ℝ) < X := by positivity
  have hpx : (p:ℝ) ≤ X := by
    have h := hr.qhi.trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (522/1000:ℝ) ≤ 1))
    rwa [Real.rpow_one] at h
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hr.prime.pos
  have hp0 : (0:ℝ) < p := by positivity
  have hu : (0:ℝ) < U := by exact_mod_cast hr.upos
  have huv : (U:ℝ) ≤ V := by exact_mod_cast hr.uv
  have hvw : (V:ℝ) ≤ W := by exact_mod_cast hr.vw
  have hv := hu.trans_le huv
  have hw := hv.trans_le hvw
  have hpL := Real.log_le_log (by positivity) hr.qlo
  have hpH := Real.log_le_log hp0 hr.qhi
  have huL := Real.log_le_log (by positivity) hr.ulo
  have hwL := Real.log_le_log (by positivity) hr.wlo
  have hwH := Real.log_le_log hw hr.whi
  have hvol := Real.log_le_log (by positivity) hr.vollo
  rw [Real.log_rpow hx0] at hpL hpH huL hwL hwH hvol
  rw [Real.log_mul (by positivity) hw.ne', Real.log_mul hu.ne' hv.ne'] at hvol
  have hxp : 0 < Real.log X := Real.log_pos (by linarith)
  have hP0 : 0 < P := by unfold P freqScale; positivity
  have hR0 : 0 < R := by unfold R freqScale; positivity
  have hT0 : 0 < T := by unfold T freqScale; positivity
  have hL0 : 0 < L := by unfold L; positivity
  have hZ0 : 0 < Z := by unfold Z; positivity
  have hC0 : 0 < C := by unfold C; positivity
  have hP' : Real.log P = Real.log p - Real.log U + 4/10000 * Real.log X := by
    unfold P freqScale
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div hp0.ne' hu.ne', Real.log_rpow hx0]
  have hR' : Real.log R = Real.log p - Real.log V + 4/10000 * Real.log X := by
    unfold R freqScale
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div hp0.ne' hv.ne', Real.log_rpow hx0]
  have hT' : Real.log T = Real.log p - Real.log W + 4/10000 * Real.log X := by
    unfold T freqScale
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div hp0.ne' hw.ne', Real.log_rpow hx0]
  have hM' := Real.log_mul hP0.ne' hR0.ne'
  have hL' : Real.log L = 8/100 * Real.log X := Real.log_rpow hx0 _
  have hC' : Real.log C = 3 * Real.log X := by unfold C; rw [Real.log_pow]; norm_num
  have hZ' : Real.log Z = 1/10000 * Real.log X := Real.log_rpow hx0 _
  have hZ : 32 ≤ Z := (show (32:ℝ) ≤ 160001 by norm_num).trans
    (hY.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
  have h32 : Real.log 32 ≤ 1/10000 * Real.log X :=
    (Real.log_le_log (by norm_num) hZ).trans_eq hZ'
  have h8 : Real.log 8 ≤ 1/10000 * Real.log X :=
    (Real.log_le_log (by norm_num) (by norm_num : (8:ℝ) ≤ 32)).trans h32
  have h2 : Real.log 2 ≤ 1/10000 * Real.log X :=
    (Real.log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 32)).trans h32
  have hMM : Real.log (P*R) ≤ Real.log p + 38/10000 * Real.log X := by
    linarith only [hM',hP',hR',hvol,hpH,hwH]
  have hMT : Real.log (P*R) + Real.log T ≤ Real.log p + 462/10000 * Real.log X := by
    linarith only [hM',hP',hR',hT',hvol,hpH]
  have hTT : Real.log T ≤ 894/10000 * Real.log X := by linarith only [hT',hpH,hwL]
  have hPP : Real.log P ≤ 3064/10000 * Real.log X := by linarith only [hP',hpH,huL]
  have hTR : T ≤ R := by
    unfold T R freqScale
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hp0.le hv hvw) (by positivity)
  have hRP : R ≤ P := by
    unfold R P freqScale
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hp0.le hu huv) (by positivity)
  have hPm : P ≤ (X:ℝ)^(3064/10000:ℝ) := by
    apply (Real.log_le_log_iff hP0 (by positivity)).mp
    rwa [Real.log_rpow hx0]
  have hT : 1 ≤ T := by
    apply (Real.log_le_log_iff (by norm_num) hT0).mp
    rw [Real.log_one]
    linarith only [hT',hwH,hpL,hxp]
  have hR := hT.trans hTR
  have hP := hR.trans hRP
  have hM := one_le_mul_of_one_le_of_one_le hP hR
  have hL : 1 ≤ L := Real.one_le_rpow hx1 (by norm_num)
  have hC : 1 ≤ C := one_le_pow₀ hx1
  have hD : 1 ≤ D := by
    have hd : (1:ℝ) ≤ 2 * (p:ℝ) * C :=
      one_le_mul_of_one_le_of_one_le (by linarith) hC
    exact Nat.le_floor (by simpa using hd)
  obtain ⟨hE,hEZ⟩ := log_factor (D := D) hx hp1 hpx
    (Nat.floor_le (show 0 ≤ 2 * (p:ℝ) * C by positivity)) hY
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_rpow hx1 (by norm_num))
  refine ⟨⟨hP,hR,hT,hM,hL,hC,by linarith,hE,hB,hD,?_,?_,?_,hTR,hRP,hPm,hRP.trans hPm,
    ?_,?_,?_,?_⟩,?_,?_⟩
  · apply (Real.log_lt_log_iff hp0 hC0).mp
    linarith only [hC',hpH,hxp]
  · apply (Real.log_lt_log_iff (by positivity) hp0).mp
    rw [Real.log_mul (by positivity) hT0.ne', Real.log_mul (by norm_num) hL0.ne']
    linarith only [h8,hL',hTT,hpL,hxp]
  · apply (Real.log_lt_log_iff (by positivity) hC0).mp
    rw [Real.log_mul (by positivity) hL0.ne', Real.log_mul (by norm_num) (by positivity)]
    linarith only [h32,hL',hMM,hC',hpH,hxp]
  · apply (Real.log_le_log_iff hT0 (by positivity)).mp
    rwa [Real.log_rpow hx0]
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow hx0]
    linarith only [hMM,hpH]
  · have ex : 2*R < L^4 := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by norm_num) hR0.ne', Real.log_pow]
      push_cast
      linarith only [h2,hL',hPP,Real.log_le_log hR0 hRP,hxp]
    linarith
  · exact amplification_cost hx1 hp0 hpL hM hT hL hMM hMT hTT hL'
      (by linarith : 5 ≤ Z) hZ' rfl hE hEZ hK hKZ
  · apply (Real.log_le_log_iff (by positivity) hp0).mp
    rw [Real.log_pow]
    push_cast
    linarith only [hL',hpL,hxp]
  · apply (Real.log_le_log_iff (by positivity) hC0).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith only [hMM,hL',hC',hpH,hxp]

end OuterBudget

theorem eventually_budget2 (K : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∀ {p U V W : ℕ}, HardRange X p U V W →
    let P := freqScale X p U
    let R := freqScale X p V
    let T := freqScale X p W
    let L := (X:ℝ)^(8/100:ℝ)
    let C := (X:ℝ)^3
    let Z := (X:ℝ)^(1/10000:ℝ)
    let D := ⌊2*(p:ℝ)*C⌋₊
    let E := 1 + Real.log ((p:ℝ)*(2*C)^2 + D)
    let B := 5*(X:ℝ)^(4/10000:ℝ)
    OuterBudget.Paid X p P R T L C Z E D B K ∧ L ^ 2 ≤ (p : ℝ) ∧ P * R * L ^ 2 ≤ C := by
  have ht (e : ℝ) (he : 0 < e) :
      Tendsto (fun X : ℕ => (X : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 6,
    (ht (1/20000) (by norm_num)).eventually (eventually_ge_atTop 160001),
    (ht (1/10000) (by norm_num)).eventually (eventually_ge_atTop K)]
    with X hx hY hKZ p U V W hr
  exact OuterBudget.of_large hK hr (by exact_mod_cast hx) hY hKZ

theorem eventually_budget (K : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∀ {p U V W : ℕ}, HardRange X p U V W →
    let P := freqScale X p U
    let R := freqScale X p V
    let T := freqScale X p W
    let L := (X:ℝ)^(8/100:ℝ)
    let C := (X:ℝ)^3
    let Z := (X:ℝ)^(1/10000:ℝ)
    let D := ⌊2*(p:ℝ)*C⌋₊
    let E := 1 + Real.log ((p:ℝ)*(2*C)^2 + D)
    let B := 5*(X:ℝ)^(4/10000:ℝ)
    OuterBudget.Paid X p P R T L C Z E D B K := by
  filter_upwards [eventually_budget2 K hK] with X h p U V W hr
  exact (h hr).1

end Dwork.FKM
