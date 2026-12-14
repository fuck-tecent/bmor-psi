import Mathlib
import Conjectures.Goldbach.DeepPrimeMovingDiagonal

/- The integer coefficient argument and interval energy computation adapt
   the Bessel, moving square, and Parseval arguments in the Goldbach proof
   DeepPrimeMovingDiagonal, SHA256 f41b4291899545f9683295edc93f329c09a1ce1b21a6bc633a6d3622cfaddc0b.
   That proof credits muxkin for the interval method and OpenAI math for
   the Vaughan estimate, both under Apache-2.0. -/

namespace ArcEnergy
noncomputable section
open Finset Filter MeasureTheory TypeTwoDiagonal GoldbachTransitionSquare

def arcs (X : ℕ) := {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ ∃ a q : ℕ,
  0 < q ∧ a ≤ q ∧ a.Coprime q ∧ X^2 ≤ q^5 ∧ q^5 ≤ X^3 ∧
  |x-(a:ℝ)/q| ≤ 1/(q:ℝ)^2}

lemma arcs_measurable (X : ℕ) : MeasurableSet (arcs X) := by
  unfold arcs
  rw [Set.ofPred_and]
  apply measurableSet_Icc.inter
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun q => ?_
  simp only [Set.ofPred_and]
  repeat' first | apply MeasurableSet.inter | exact MeasurableSet.const _
  exact measurableSet_le (f := fun t : ℝ => |t - (a : ℝ) / q|)
    (g := fun _ : ℝ => 1/(q:ℝ)^2) (by fun_prop) measurable_const

def wave (n : ℤ) (x : ℝ) := GoldbachTransitionSquare.phase (-(n:ℝ)*x)

def coeff (U : Set ℝ) (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ x, U.indicator (fun y => f y * wave n y) x ∂unitMeasure

lemma bessel (U : Set ℝ) (hU : MeasurableSet U) (f : ℝ → ℂ)
    (hf : Continuous f) (B : Finset ℤ) :
    (∑ n ∈ B, ‖coeff U f n‖^2) ≤ mass Set.univ f := by
  let g := U.indicator f
  have hg : MemLp g 2 unitMeasure := by
    apply MemLp.indicator hU.nullMeasurableSet
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    exact ((hf.norm.pow 2).intervalIntegrable (μ := volume) 0 1).1
  have hc (n : ℤ) : fourierCoeffOn zero_lt_one g n = coeff U f n := by
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul, coeff,
      intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    by_cases h : t ∈ U
    · simp only [g,Set.indicator_of_mem h,smul_eq_mul,fourier_coe_apply]
      rw [mul_comm]
      congr 2
      dsimp [wave,GoldbachTransitionSquare.phase]
      push_cast
      ring
    · simp [g,h]
  have h := sum_le_hasSum B (fun i _ => sq_nonneg ‖fourierCoeffOn zero_lt_one g i‖)
    (hasSum_sq_fourierCoeffOn zero_lt_one hg)
  have en (t : ℝ) : ‖g t‖^2 = U.indicator (fun t => ‖f t‖^2) t := by
    by_cases ht : t ∈ U <;> simp [g,ht]
  apply le_trans _ (mass_le_full U hU f hf)
  simpa only [hc,sub_zero,inv_one,one_smul,en,intervalIntegral.integral_of_le zero_le_one,
    mass,unitMeasure] using h

lemma difference (U : Set ℝ) (hU : MeasurableSet U) (p q : ℝ → ℂ)
    (hp : Continuous p) (hq : Continuous q) (n : ℤ)
    {T : ℝ} (hT : 0<T) (hcap : ∀ x ∈ U, ‖p x + q x‖ ≤ T) :
    coeff U (fun t => (p t)^2) n - coeff U (fun t => (q t)^2) n =
      coeff U (fun t => clip T (p t+q t)*(p t-q t)) n := by
  have he : Continuous (wave n) := by unfold wave GoldbachTransitionSquare.phase; fun_prop
  have hi (f : ℝ → ℂ) (hf : Continuous f) :
      Integrable (U.indicator (fun t => f t ^ 2 * wave n t)) unitMeasure :=
    (continuous_unit_integrable ((hf.pow 2).mul he)).indicator hU
  unfold coeff
  rw [←integral_sub (hi p hp) (hi q hq)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  by_cases ha : t ∈ U
  · simp only [Set.indicator_of_mem ha,clip,max_eq_left (hcap t ha),div_self hT.ne',
      Complex.ofReal_one,one_mul]
    ring
  · simp [ha]

lemma moving (U : Set ℝ) (hU : MeasurableSet U) (h : ℕ) (B : Finset ℤ)
    (P : ℕ → ℝ → ℂ) (hc : ∀ j, Continuous (P j)) (h0 : P 0 = fun _ => 0)
    (L : ℝ) (diff : ∀ l r : ℕ, l ≤ r →
      mass Set.univ (fun t => P r t-P l t) ≤ ((r-l:ℕ):ℝ) * L^2)
    (cut : ℤ → ℕ) (hcut : ∀ i ∈ B, cut i ≤ 2^h)
    (T : ℝ) (hT : 0<T) (cap : ∀ j, ∀ t ∈ U, ‖P j t‖ ≤ T) :
    (∑ i ∈ B, ‖coeff U (fun t => (P (cut i) t)^2) i‖^2) ≤
      ((h:ℝ)+1)^2*(2*T)^2*((2:ℝ)^h*L^2) := by
  classical
  let e := Equiv.intEquivNat
  let S := B.map e.toEmbedding
  let b (i j : ℕ) := coeff U (fun t => (P j t)^2) (e.symm i)
  let F i j := b i (j+1) - b i j
  let E := fun _ : ℕ => L^2
  have tel (i l r : ℕ) (hlr : l ≤ r) : blockSum (F i) l r = b i r-b i l := by
    unfold blockSum
    rw [sum_Ico_eq_sub _ hlr]
    simp only [F, sum_range_sub]
    abel
  have h2 : 0<2*T := by positivity
  have common (A : Finset ℕ) (_ : A ⊆ S) (l r : ℕ) (_ : r ≤ 2^h) :
      (∑ i ∈ A, ‖blockSum (F i) l r‖^2) ≤ (2*T)^2*blockSum E l r := by
    by_cases hl : l ≤ r
    · let g := fun t => clip (2*T) (P r t + P l t)*(P r t - P l t)
      have hg : Continuous g := ((clip_continuous h2).comp ((hc r).add (hc l))).mul ((hc r).sub (hc l))
      have eq i : blockSum (F i) l r = coeff U g (e.symm i) := by
        rw [tel i l r hl]
        apply difference U hU _ _ (hc r) (hc l) _ h2
        intro t ht
        exact (norm_add_le ..).trans ((add_le_add (cap r t ht) (cap l t ht)).trans_eq (by ring))
      have bound := bessel U hU g hg (A.map e.symm.toEmbedding)
      rw [sum_map] at bound
      have en := (clipped_product_mass _ _ ((hc r).add (hc l)) ((hc r).sub (hc l)) h2).trans
        (mul_le_mul_of_nonneg_left (diff l r hl) (sq_nonneg _))
      simp only [eq]
      apply bound.trans
      simp only [blockSum,E,sum_const,Nat.card_Ico,nsmul_eq_mul]
      exact en
    · simp [blockSum,Ico_eq_empty_of_le (le_of_lt (lt_of_not_ge hl))]
  have bd := dyadic_prefix_bound S F E (fun _ => sq_nonneg _) (2^h) _ (sq_nonneg _)
    common (fun i => cut (e.symm i)) h 0 S (Subset.rfl) (by simp)
  simp only [zero_add,S,sum_map,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] at bd
  have ee : blockSum E 0 (2^h) = (2:ℝ)^h * L^2 := by simp [blockSum,E]
  rw [ee] at bd
  apply le_trans (le_of_eq (sum_congr rfl (fun i hi => ?_))) bd
  rw [min_eq_right (hcut i hi),tel (e i) 0 (cut i) (Nat.zero_le _)]
  simp [b,h0,coeff]

def P (X j : ℕ) := fourierSum (min j X) ArithmeticFunction.vonMangoldt

lemma interval_energy (X l r : ℕ) (hl : l ≤ r) :
    mass Set.univ (fun t => P X r t-P X l t) ≤ ((r-l:ℕ):ℝ)*(Real.log X)^2 := by
  let w : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  let a := min l X + 1
  let b := min r X + 1
  have hab : a ≤ b := by unfold a b; omega
  let f (j : ℕ) := if j ∈ Ico a b then w j else 0
  have incl : Ico a b ⊆ range (X+1) :=
    fun i hi => mem_range.mpr (by have := (mem_Ico.mp hi).2; unfold b at this; omega)
  have eq : (fun t => P X r t-P X l t) = fourierSum X f := by
    funext t
    dsimp only [P,fourierSum,f]
    rw [←sum_Ico_eq_sub _ hab]
    simp only [apply_ite (fun x : ℝ => (x:ℂ)),Complex.ofReal_zero,ite_mul,zero_mul,
      sum_ite_mem,inter_eq_right.mpr incl]
    rfl
  rw [eq]
  have par : mass Set.univ (fourierSum X f) = ∑ j ∈ range (X+1), (f j)^2 := by
    simpa only [mass,Set.indicator_univ,unitMeasure,fourierSum,GoldbachTransitionSquare.phase,
      intervalIntegral.integral_of_le zero_le_one] using GoldbachTransitionFourier.continuous_parseval X f
  rw [par]
  simp only [f,ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    sum_ite_mem,inter_eq_right.mpr incl]
  have hb (j : ℕ) (hj : j ∈ Ico a b) : w j ^ 2 ≤ Real.log X ^ 2 := by
    have hj' := mem_Ico.mp hj
    unfold a b at hj'
    exact pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
      (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
        (by exact_mod_cast (by omega : 0<j)) (by exact_mod_cast (by omega : j≤X)))) 2
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold a b; omega)) (sq_nonneg _)

lemma P_eq (X j : ℕ) (hj : j ≤ X) (x : ℝ) :
    P X j x = ∑ k ∈ Icc 1 j,
      (ArithmeticFunction.vonMangoldt k : ℂ)*GoldbachTransitionSquare.phase (k*x) := by
  rw [P,min_eq_left hj,fourierSum,Nat.range_succ_eq_Icc_zero,←add_sum_Ioc_eq_sum_Icc (Nat.zero_le j)]
  have hset : Ioc 0 j = Icc 1 j := by ext; simp [Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero]
  simp [hset]

lemma coeff_eq (X : ℕ) (f : ℝ → ℂ) (n : ℤ) :
    coeff (arcs X) f n = ∫ t in arcs X, f t * wave n t := by
  have hs : arcs X ⊆ Set.Icc (0:ℝ) 1 := fun _ h => h.1
  rw [coeff,unitMeasure,integral_indicator (arcs_measurable X),Measure.restrict_congr_set Ioc_ae_eq_Icc,
    Measure.restrict_restrict_of_subset hs]

lemma denominator (X q : ℕ) (hx : 0 < X) (hl : X^2 ≤ q^5) (hu : q^5 ≤ X^3) :
    (X:ℝ)^(2/5:ℝ) ≤ q ∧ (q:ℝ) ≤ (X:ℝ)^(3/5:ℝ) ∧
    (X:ℝ)/Real.sqrt q ≤ (X:ℝ)^(4/5:ℝ) ∧
    Real.sqrt ((X:ℝ)*q) ≤ (X:ℝ)^(4/5:ℝ) := by
  have hp : 0 < (X:ℝ) := by positivity
  have hlo : (X:ℝ)^(2/5:ℝ) ≤ q := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (X:ℝ)^2)
      (by exact_mod_cast hl : (X:ℝ)^2 ≤ (q:ℝ)^5) (by norm_num : (0:ℝ) ≤ 1/5)
    rwa [←Real.rpow_natCast_mul hp.le, ←Real.rpow_natCast_mul (Nat.cast_nonneg q),
      show ((5:ℕ):ℝ)*(1/5) = 1 by norm_num,Real.rpow_one,
      show ((2:ℕ):ℝ)*(1/5) = 2/5 by norm_num] at h
  have hup : (q:ℝ) ≤ (X:ℝ)^(3/5:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (q:ℝ)^5)
      (by exact_mod_cast hu : (q:ℝ)^5 ≤ (X:ℝ)^3) (by norm_num : (0:ℝ) ≤ 1/5)
    rwa [←Real.rpow_natCast_mul (Nat.cast_nonneg q),←Real.rpow_natCast_mul hp.le,
      show ((5:ℕ):ℝ)*(1/5) = 1 by norm_num,Real.rpow_one,
      show ((3:ℕ):ℝ)*(1/5) = 3/5 by norm_num] at h
  refine ⟨hlo,hup,?_,?_⟩
  · refine (div_le_div_of_nonneg_left hp.le (by positivity) (Real.sqrt_le_sqrt hlo)).trans_eq ?_
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le,
      show (4/5:ℝ) = 1 - (2/5)*(1/2) by norm_num,Real.rpow_sub hp,Real.rpow_one]
  · refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hup hp.le)).trans_eq ?_
    rw [←Real.rpow_one_add' hp.le (by norm_num : (1:ℝ)+3/5 ≠ 0),Real.sqrt_eq_rpow,←Real.rpow_mul hp.le]
    norm_num

def cap (X : ℕ) : ℝ := 48600 * (Real.log X)^4 * (X:ℝ)^(4/5:ℝ)

lemma cap_bound : ∀ᶠ X : ℕ in atTop, ∀ j, ∀ t ∈ arcs X, ‖P X j t‖ ≤ cap X := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp OAI.Problem337.Vaughan.eventually_vonMangoldt_sum_log_bound
  have tend := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).comp tendsto_natCast_atTop_atTop
  have logg := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),tend.eventually_ge_atTop (M:ℝ),
    logg.eventually_ge_atTop 1] with X hx hM' hL
  change 1 ≤ Real.log X at hL
  change (M:ℝ) ≤ (X:ℝ)^(2/5:ℝ) at hM'
  intro j t ht
  obtain ⟨_,a,q,hq,_,hc,hl,hu,ha⟩ := ht
  obtain ⟨hlo,hup,h1,h2⟩ := denominator X q hx hl hu
  have hmx : M ≤ q := by exact_mod_cast (hM'.trans hlo)
  let y := min j X
  have hy : y ≤ X := min_le_right ..
  have hyr : (y:ℝ) ≤ X := by exact_mod_cast hy
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  let Z := (X:ℝ)^(4/5:ℝ)
  have hz : 0 ≤ Z := by unfold Z; positivity
  by_cases hqy : q ≤ y
  · have hy0 : (0:ℝ) < y := by exact_mod_cast (hq.trans_le hqy)
    have hy1 : (1:ℝ) ≤ y := by exact_mod_cast (hq.trans_le hqy)
    have hv := hM y (hmx.trans hqy) t (a:ℤ) q hq hc.isCoprime (by simpa using ha) hqy
    rw [←GBMoving.sum_vaughan_eq] at hv
    change ‖P X j t‖ ≤ 16200*(Real.log y)^4*((y:ℝ)/Real.sqrt q+
      (y:ℝ)^(4/5:ℝ)+Real.sqrt ((y:ℝ)*q)) at hv
    have he : (y:ℝ)/Real.sqrt q+(y:ℝ)^(4/5:ℝ)+Real.sqrt ((y:ℝ)*q) ≤ Z+Z+Z := by
      exact add_le_add (add_le_add ((div_le_div_of_nonneg_right hyr (Real.sqrt_nonneg _)).trans h1)
        (Real.rpow_le_rpow hy0.le hyr (by norm_num)))
        ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hyr (Nat.cast_nonneg q))).trans h2)
    calc
      _ ≤ _ := hv
      _ ≤ 16200*(Real.log X)^4*(Z+Z+Z) := by
        have := Real.log_nonneg hy1
        have := Real.log_le_log hy0 hyr
        gcongr
      _ = cap X := by unfold cap Z; ring
  · have hyz : (y:ℝ) ≤ Z :=
      (le_trans (by exact_mod_cast (le_of_not_ge hqy) : (y:ℝ) ≤ q) hup).trans
        (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    have eq : P X j t = P X y t := by simp [P,y]
    rw [eq,P_eq X y hy]
    have hb (k : ℕ) (hk : k ∈ Icc 1 y) :
        ‖(ArithmeticFunction.vonMangoldt k : ℂ)*GoldbachTransitionSquare.phase (k*t)‖ ≤ Real.log X := by
      rw [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
        (by exact_mod_cast (mem_Icc.mp hk).1) (by exact_mod_cast ((mem_Icc.mp hk).2.trans hy)))
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum hb).trans
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    have hL4 : Real.log X ≤ Real.log X ^4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 4)
    calc
      _ ≤ Z*Real.log X ^4 := mul_le_mul hyz hL4 (by linarith) hz
      _ ≤ cap X := by unfold cap Z; nlinarith [mul_nonneg hz (show 0 ≤ Real.log X ^4 by positivity)]

lemma scale (X : ℕ) (hx : 1 ≤ X) (hL : 1 ≤ Real.log X) :
    let h := Nat.log 2 X + 1
    X ≤ 2^h ∧ ((h:ℝ)+1)^2*(2*cap X)^2*((2:ℝ)^h*Real.log X^2) ≤
      (4^2*(2*48600)^2*2:ℝ) * (X:ℝ)^(13/5:ℝ) * Real.log X^12 := by
  intro h
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1<2) X).le,?_⟩
  have hn := Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
  have hp : (2:ℝ)^Nat.log 2 X ≤ X := by exact_mod_cast hn
  have hp' : (2:ℝ)^h ≤ 2*(X:ℝ) := by unfold h; rw [pow_succ]; linarith
  have hl : (h:ℝ)+1 ≤ 4*Real.log X := by
    have t := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at t
    unfold h
    push_cast
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X)]
  calc
    _ ≤ (4*Real.log X)^2*(2*cap X)^2*(2*(X:ℝ)*Real.log X^2) := by gcongr
    _ = _ := by
      have he : (X:ℝ)^(13/5:ℝ) = (X:ℝ) * ((X:ℝ)^(4/5:ℝ))^2 := by
        rw [←Real.rpow_mul_natCast (Nat.cast_nonneg X),
          ←Real.rpow_one_add' (Nat.cast_nonneg X) (by norm_num : (1:ℝ)+4/5*((2:ℕ):ℝ) ≠ 0)]
        norm_num
      rw [he]
      unfold cap
      ring

end
end ArcEnergy

open ArcEnergy

theorem Conjectures.Goldbach.MinorArcMovingPrefixCoefficientEnergy : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let S := fun (t : ℕ) (x : ℝ) => ∑ j ∈ Finset.Icc 1 t,
      (ArithmeticFunction.vonMangoldt j : ℂ)*e (j*x)
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let U := {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ ∃ a q : ℕ,
        0 < q ∧ a ≤ q ∧ a.Coprime q ∧ X^2 ≤ q^5 ∧ q^5 ≤ X^3 ∧
        |x-(a:ℝ)/q| ≤ 1/(q:ℝ)^2}
      ∀ B : Finset ℤ, ∀ t : ℤ → ℕ, (∀ n ∈ B, X ≤ 2*t n ∧ t n ≤ X) →
        (∑ n ∈ B, ‖∫ x in U, (S (t n) x)^2 * e (-(n:ℝ)*x)‖^2) ≤
          C * (X:ℝ)^(13/5:ℝ) * Real.log X^12) := by
  classical
  intro e S
  have logg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨X₀,hX₀⟩ := Filter.eventually_atTop.mp
    (cap_bound.and ((Filter.eventually_ge_atTop (1:ℕ)).and (logg.eventually_ge_atTop 1)))
  refine ⟨4^2*(2*48600)^2*2,by norm_num,X₀,?_⟩
  intro X hX U B t ht
  obtain ⟨hc,hx,hL⟩ := hX₀ X hX
  change 1 ≤ Real.log X at hL
  obtain ⟨hh,hb⟩ := scale X hx hL
  have hp : 0 < cap X := by
    have h := lt_of_lt_of_le zero_lt_one hL
    unfold cap
    positivity
  have h0 : P X 0 = fun _ => 0 := by funext; simp [P,GoldbachTransitionSquare.fourierSum]
  have hm := moving (arcs X) (arcs_measurable X) (Nat.log 2 X+1) B (P X)
    (fun j => GoldbachTransitionSquare.continuous_fourierSum _ _) h0 (Real.log X)
    (interval_energy X) t (fun i hi => ((ht i hi).2.trans hh)) _ hp hc
  apply le_trans _ (hm.trans hb)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro n hn
  rw [coeff_eq]
  simp_rw [P_eq X (t n) (ht n hn).2]
  rfl
