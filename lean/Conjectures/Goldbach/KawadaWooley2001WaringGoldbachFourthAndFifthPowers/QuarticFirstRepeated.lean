import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDichotomy
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticPrimeMinor
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticWeightSum

namespace KawadaWooley.QuarticFirstRepeated
open Finset MeasureTheory Filter QuarticRanges QuarticMonomial QuarticWeight QuarticPrimeMinor
open AnalyticNumberTheory.ExponentialSums AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

def block (Q α : ℝ) := genExpSum (fun _ => 1) (fun n : ℕ => (n:ℤ)^4) (dyadic Q) α
def L (Q : ℝ) := ⌊2*Q⌋₊ - ⌊Q⌋₊
theorem ends {Q : ℝ} (hQ : 0 ≤ Q) : ⌊Q⌋₊ + L Q = ⌊2*Q⌋₊ :=
  Nat.add_sub_of_le (Nat.floor_mono (by linarith))
theorem eq_sum {Q : ℝ} (hQ : 0 ≤ Q) (α : ℝ) : block Q α =
    ∑ n ∈ Ioc ⌊Q⌋₊ (⌊Q⌋₊+L Q), AnalyticNumberTheory.ExponentialSums.e (α*(n:ℝ)^4) := by
  simp [ends hQ,block,genExpSum,dyadic,AnalyticNumberTheory.ExponentialSums.e,AnalyticNumberTheory.AdditiveNumberTheory.e]
theorem block_norm (Q α : ℝ) : ‖block Q α‖ ≤ cardinality Q := by
  unfold block genExpSum cardinality
  exact (norm_sum_le _ _).trans_eq (by simp [AnalyticNumberTheory.AdditiveNumberTheory.norm_e])

private theorem secondary :
    ∃ E : ℝ, 0 < E ∧ ∀ {P x : ℝ} {a q : ℕ}, 4096 ≤ P → 0 < q → a.Coprime q →
      (q:ℝ)*(1+|x-(a:ℝ)/q| * P^4) < P^(1/2:ℝ) →
      ‖block (size P 1) x‖ ≤ E*w4 q*size P 1 := by
  obtain ⟨D,hD,hd⟩ := major_estimate (show (0:ℝ)<1/8 by norm_num)
  refine ⟨128+D,by linarith,?_⟩
  intro P x a q hP hq hcop h
  have hp1 : 1 ≤ P := by linarith
  have hp : 0 < P := by linarith
  have hr : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hr1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have : NeZero q := ⟨hq.ne'⟩
  let Q := size P 1
  let β := x-(a:ℝ)/q
  have hQ : 1 ≤ Q := size_ge_one hp1 _
  have hQp : Q ≤ P := by
    change P^rangeExponent 1 ≤ P
    conv_rhs => rw [← Real.rpow_one P]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num [rangeExponent])
  have hroot : P^(1/2:ℝ) ≤ P/64 := by
    rw [←Real.sqrt_eq_rpow]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<64)).2
    have ht : 64 ≤ Real.sqrt P := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith [Real.sq_sqrt hp.le]
  have hdiff : |β| *P^4*(q:ℝ) ≤ P^(1/2:ℝ) := by dsimp [β]; linarith only [h,hr]
  have hsmall : |β| *Q^3*q ≤ 1/64 := by
    apply le_of_mul_le_mul_right (a := P) _ hp
    calc _ ≤ |β| *P^3*q*P := by gcongr
         _ = |β| *P^4*q := by ring
         _ ≤ _ := hdiff.trans (by linarith only [hroot])
  have hqpow : (q:ℝ) ≤ P^(1/2:ℝ) := by
    exact (le_mul_of_one_le_right hr.le (le_add_of_nonneg_right (by positivity) : 1 ≤ 1+|x-(a:ℝ)/q| *P^4)).trans h.le
  have hqQ : (q:ℝ) ≤ w4 q*Q := by
    have hh : (q:ℝ)^(3/2:ℝ) ≤ Q := calc
      _ ≤ (P^(1/2:ℝ))^(3/2:ℝ) := Real.rpow_le_rpow hr.le hqpow (by norm_num)
      _ = P^((1/2:ℝ)*(3/2)) := (Real.rpow_mul hp.le _ _).symm
      _ ≤ Q := Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num [Q,size,rangeExponent])
    calc (q:ℝ) = (q:ℝ)^(-(1/2):ℝ)*(q:ℝ)^(3/2:ℝ) := by rw [←Real.rpow_add hr]; norm_num
         _ ≤ w4 q*Q := mul_le_mul (w4_bounds hq).1 hh (by positivity) (w4_nonneg _)
  have he := hd a ⌊Q⌋₊ (L Q) Q β hcop (by linarith) (Nat.lt_floor_add_one Q).le
    (by rw [ends (by linarith)]; exact Nat.floor_le (by linarith)) hsmall
  rw [show (a:ℝ)/q+β=x by dsimp [β];ring,←eq_sum (by linarith : 0≤Q)] at he
  norm_num at he
  have ht : 128*w4 q*Q/(1+|β| *Q^4) ≤ 128*w4 q*Q :=
    div_le_self (by have := w4_nonneg q; positivity) (le_add_of_nonneg_right (by positivity))
  change ‖block Q x‖ ≤ (128+D)*w4 q*Q
  linarith only [he,ht,mul_le_mul_of_nonneg_left hqQ hD.le]

/-- Cauchy kernels centered at all numerators, majorizing the fourth power of
the quartic approximation kernel. -/
def ker (P c x : ℝ) := (1+(P^4*(x-c))^2)⁻¹
def envelope (P : ℝ) (K : ℕ) (x : ℝ) :=
  ∑ q ∈ Icc 1 K, ∑ a ∈ range (2*q+1), w4 q^6 * ker P ((a:ℝ)/q) x

private theorem ker_cont (P c : ℝ) : Continuous (ker P c) :=
  (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).pow 2)).inv₀
    (fun _ => (by positivity : 0 < 1+(_ : ℝ)^2).ne')
theorem env_cont (P : ℝ) (K : ℕ) : Continuous (envelope P K) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_const.mul (ker_cont _ _)
private theorem ker_nn (P c x : ℝ) : 0 ≤ ker P c x := by unfold ker; positivity
theorem env_nn (P : ℝ) (K : ℕ) (x : ℝ) : 0 ≤ envelope P K x :=
  sum_nonneg fun q _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (ker_nn ..)

theorem env_term {P x : ℝ} {q a K : ℕ} (hq : q ∈ Icc 1 K) (ha : a ≤ 2*q) :
    w4 q^6 * ker P ((a:ℝ)/q) x ≤ envelope P K x :=
  (single_le_sum (s := range (2*q+1)) (f := fun a : ℕ => w4 q^6*ker P ((a:ℝ)/q) x)
    (fun _ _ => mul_nonneg (by positivity) (ker_nn ..)) (mem_range.mpr (by omega : a < 2*q+1))).trans
    (single_le_sum (s := Icc 1 K) (f := fun q : ℕ => ∑ a ∈ range (2*q+1), w4 q^6*ker P ((a:ℝ)/q) x)
      (fun q _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (ker_nn ..)) hq)

theorem env_integral :
    ∃ D : ℝ, 0 < D ∧ ∀ P : ℝ, 0 < P → ∀ K : ℕ, (∫ x in (0:ℝ)..1, envelope P K x) ≤ D/P^4 := by
  let W (q : ℕ) := (q:ℝ)*w4 q^6
  have hw : Summable W := by
    have h := weight_moment_summable (η := 1) (ξ := 6) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1
    funext q
    change (q:ℝ)*w4 q^6 = (q:ℝ)^(1:ℝ)*(w4 q)^(6:ℝ)
    rw [Real.rpow_one,show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hW (q : ℕ) : 0 ≤ W q := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  let T := ∑' q : ℕ, W q
  have hT : 0 ≤ T := tsum_nonneg hW
  refine ⟨3*Real.pi*(1+T),by positivity,?_⟩
  intro P hp K
  have hi (c : ℝ) : (∫ x in (0:ℝ)..1, ker P c x) ≤ Real.pi/P^4 := by
    have hg := (integrable_inv_one_add_mul_sq (show P^4≠0 by positivity)).comp_sub_right c
    have he := integral_sub_right_eq_self (μ := volume) (f := fun x : ℝ => (1+(P^4*x)^2)⁻¹) c
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    apply (setIntegral_le_integral (f := ker P c) hg (Filter.Eventually.of_forall (ker_nn P c))).trans_eq
    simpa [ker,integral_univ_inv_one_add_mul_sq,abs_of_pos (pow_pos hp 4)] using he
  unfold envelope
  rw [intervalIntegral.integral_finsetSum]
  · calc
      _ ≤ ∑ q ∈ Icc 1 K, 3 * W q * (Real.pi/P^4) := by
        apply sum_le_sum
        intro q hq
        rw [intervalIntegral.integral_finsetSum]
        · simp_rw [intervalIntegral.integral_const_mul]
          have he := sum_le_sum (s := range (2*q+1)) (fun (a : ℕ) _ =>
            mul_le_mul_of_nonneg_left (hi ((a:ℝ)/q)) (show 0≤w4 q^6 by positivity))
          simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at he
          apply he.trans
          have hqr : 1 ≤ (q:ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
          dsimp [W]
          calc _ ≤ (3*(q:ℝ))*(w4 q^6*(Real.pi/P^4)) :=
                     mul_le_mul_of_nonneg_right (by linarith) (by positivity)
               _ = _ := by ring
        · intro a _; exact ((ker_cont P _).const_mul _).intervalIntegrable _ _
      _ = (3* ∑ q ∈ Icc 1 K, W q)*(Real.pi/P^4) := by rw [←sum_mul,←mul_sum]
      _ ≤ 3*T*(Real.pi/P^4) := by gcongr; exact hw.sum_le_tsum _ (fun i _ => hW i)
      _ ≤ _ := by rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ (by positivity); nlinarith only [Real.pi_pos]
  · intro q _; exact (continuous_finsetSum _ fun a _ => (ker_cont P _).const_mul _).intervalIntegrable _ _

theorem first_zero (P x : ℝ) : fj P 0 x = block P x := by
  simp only [fj,block,size,rangeExponent,Matrix.cons_val_zero,Real.rpow_one]

theorem full_norm (P x : ℝ) : ‖F P x‖ =
    ‖block P x‖ * ‖fj P 1 x‖ * ‖fj P 2 x‖ * ‖fj P 3 x‖ * ‖fj P 4 x‖^2 := by
  simp only [F,j6,Fin.prod_univ_succ]
  norm_num [norm_mul,first_zero]
  ring

set_option maxHeartbeats 1600000 in
private theorem pointwise {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {P x : ℝ}, 4096 ≤ P → x ∈ Set.Icc (0:ℝ) 1 →
      ‖fj P 0 x * F P x‖^2 ≤ A*P^(7/4+2*ε:ℝ)*‖F P x‖^2 +
        B*(P*mass P)^2*envelope P ⌊P^(1/2:ℝ)⌋₊ x := by
  obtain ⟨C,hC,hd⟩ := quartic_dichotomy hε
  obtain ⟨E,hE,he⟩ := secondary
  refine ⟨C^2,(4*C^2*E)^2,by positivity,by positivity,?_⟩
  intro P x hP hx
  have hp1 : 1 ≤ P := by linarith
  have hp : 0 < P := by linarith
  have hk := hd (A := ⌊P⌋₊) (L := L P) hp1 hx.1 (Nat.lt_floor_add_one P).le
    (by rw [ends hp.le]; exact Nat.floor_le (by linarith))
  rw [←eq_sum hp.le] at hk
  rcases hk with hs | ⟨a,q,hq,hcop,hden,hs⟩
  · have hh := pow_le_pow_left₀ (norm_nonneg _) hs 2
    rw [mul_pow,←Real.rpow_mul_natCast hp.le,
        show (7/8+ε)*((2:ℕ):ℝ)=7/4+2*ε by push_cast; ring] at hh
    rw [norm_mul,mul_pow,first_zero]
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (env_nn ..)))
  have hw := w4_nonneg q
  let w := w4 q
  let t := |x-(a:ℝ)/q| *P^4
  let Q := size P 1
  have ht : 0 ≤ t := mul_nonneg (abs_nonneg _) (by positivity)
  have hr : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hr1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hrp : (q:ℝ) ≤ P^(1/2:ℝ) := (le_mul_of_one_le_right hr.le (by linarith : 1≤1+t)).trans hden.le
  have hp4 : P^(1/2:ℝ) ≤ P^4 := by
    rw [←Real.rpow_natCast P 4]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    norm_num
  have hclose : |x-(a:ℝ)/q| ≤ 1 := by
    apply le_of_mul_le_mul_right (a := P^4) _ (pow_pos hp _)
    have h := mul_le_mul_of_nonneg_right hr1 (show 0≤1+t by linarith)
    dsimp [t] at *
    nlinarith only [h,hden.le,hp4]
  have ha : a ≤ 2*q := by
    have h : (a:ℝ)/q ≤ 2 := by linarith only [(abs_le.mp hclose).1,hx.2]
    exact_mod_cast (div_le_iff₀ hr).mp h
  have henv := env_term (P := P) (x := x) (mem_Icc.mpr ⟨hq,Nat.le_floor hrp⟩) ha
  have hQ := he hP hq hcop hden
  let H := cardinality (size P 2)*cardinality (size P 3)*cardinality (size P 4)^2
  have hc (i : Fin 5) : 0 ≤ cardinality (size P i) := Nat.cast_nonneg _
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg (hc _) (hc _)) (sq_nonneg _)
  have hm0 := (dyadic_card_bounds hp1).1
  have hm1 := (dyadic_card_bounds (size_ge_one hp1 1)).1
  have hm : P*Q*H ≤ 4*mass P := by
    have hcard : cardinality (size P 0) = cardinality P := by norm_num [size,rangeExponent]
    have hm := mul_le_mul (show P ≤ 2*cardinality P by linarith)
      (show Q ≤ 2*cardinality Q by linarith only [hm1]) (zero_le_one.trans (size_ge_one hp1 _)) (by dsimp [cardinality]; positivity)
    unfold mass
    rw [hcard]
    dsimp [H] at *
    nlinarith only [mul_le_mul_of_nonneg_right hm hH]
  have hCw : 0 ≤ C*w*P/(1+t) := div_nonneg (mul_nonneg (mul_nonneg hC.le hw) hp.le) (by linarith)
  have hEw : 0 ≤ E*w*Q := mul_nonneg (mul_nonneg hE.le hw) (zero_le_one.trans (size_ge_one hp1 1))
  have hbig : ‖fj P 0 x * F P x‖ ≤ (4*C^2*E)*(P*mass P)*w^3/(1+t)^2 := by
    rw [norm_mul,full_norm,first_zero]
    calc
      _ ≤ (C*w*P/(1+t))*((C*w*P/(1+t))*(E*w*Q)*cardinality (size P 2)*
            cardinality (size P 3)*cardinality (size P 4)^2) := by
              have hb (j : Fin 5) : ‖fj P j x‖ ≤ cardinality (size P j) := block_norm _ _
              have hn₁ := mul_le_mul hs hQ (norm_nonneg _) hCw
              have hn₂ := mul_le_mul hn₁ (hb 2) (norm_nonneg _) (mul_nonneg hCw hEw)
              have hn₃ := mul_le_mul hn₂ (hb 3) (norm_nonneg _) (mul_nonneg (mul_nonneg hCw hEw) (hc _))
              have hn₄ := mul_le_mul hn₃ (pow_le_pow_left₀ (norm_nonneg _) (hb 4) 2) (sq_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg hCw hEw) (hc _)) (hc _))
              exact mul_le_mul hs hn₄ (by positivity) hCw
      _ = (C^2*E*P*w^3/(1+t)^2)*(P*Q*H) := by dsimp [H]; simp only [div_eq_mul_inv,←inv_pow]; ring
      _ ≤ (C^2*E*P*w^3/(1+t)^2)*(4*mass P) :=
        mul_le_mul_of_nonneg_left hm (by dsimp [w]; positivity)
      _ = _ := by ring
  have hker : ((1+t)^4)⁻¹ ≤ ker P ((a:ℝ)/q) x := by
    unfold ker
    apply inv_anti₀ (by positivity)
    have heq : (P^4*(x-(a:ℝ)/q))^2 = t^2 := by dsimp [t]; rw [mul_pow,mul_pow,sq_abs]; ring
    rw [heq]
    nlinarith only [ht,sq_nonneg t,pow_nonneg ht 3,pow_nonneg ht 4]
  have hmajor : ‖fj P 0 x * F P x‖^2 ≤ (4*C^2*E)^2*(P*mass P)^2*envelope P ⌊P^(1/2:ℝ)⌋₊ x := by
    calc
      _ ≤ ((4*C^2*E)*(P*mass P)*w^3/(1+t)^2)^2 := pow_le_pow_left₀ (norm_nonneg _) hbig 2
      _ = (4*C^2*E)^2*(P*mass P)^2*(w^6*((1+t)^4)⁻¹) := by simp only [div_eq_mul_inv,←inv_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hker (by positivity : 0≤w^6)).trans henv) (by positivity)
  exact hmajor.trans (le_add_of_nonneg_left (by positivity))

/-- The quartic instance of Kawada–Wooley Lemma 4.2 for the actual repeated largest
dyadic factor. Summing q*w4(q)^6 gives the major-arc contribution without a log. -/
theorem largest_repeated {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {P : ℝ}, 4096 ≤ P →
      (∫ x in (0:ℝ)..1, ‖fj P 0 x*F P x‖^2) ≤
        A*P^(7/4+2*ε:ℝ)*(∫ x in (0:ℝ)..1, ‖F P x‖^2) +
        B*(mass P)^2/P^2 := by
  obtain ⟨A,B,hA,hB,hpoint⟩ := pointwise hε
  obtain ⟨D,hD,hint⟩ := env_integral
  refine ⟨A,B*D,hA,by positivity,?_⟩
  intro P hP
  have hp : 0 < P := by linarith
  let K := ⌊P^(1/2:ℝ)⌋₊
  have hf : Continuous (F P) := continuous_finsetProd _ fun i _ => continuous_genExpSum _ _ _
  have hg : Continuous (fj P 0) := continuous_genExpSum _ _ _
  have h₁ : Continuous (fun x => A*P^(7/4+2*ε:ℝ)*‖F P x‖^2) := (hf.norm.pow 2).const_mul _
  have h₂ := (env_cont P K).const_mul (B*(P*mass P)^2)
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ)≤1)
    (((hg.mul hf).norm.pow 2).intervalIntegrable 0 1) ((h₁.add h₂).intervalIntegrable 0 1) (fun x hx => hpoint hP hx)
  simp only [Pi.add_apply,Pi.pow_apply,Pi.mul_apply] at h
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  apply h.trans
  apply add_le_add_right
  calc _ ≤ B*(P*mass P)^2*(D/P^4) := mul_le_mul_of_nonneg_left (hint P hp K) (by positivity)
       _ = _ := by field_simp

/-- Unconditional contribution of points where the repeated largest block exceeds
the Weyl threshold. This bound does not depend on any six-factor mean assumption. -/
theorem largest_large_values {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {P : ℝ}, 4096 ≤ P →
      let T := Set.Ioc (0:ℝ) 1 ∩ {x | A*P^(7/4+2*ε:ℝ) ≤ ‖fj P 0 x‖^2}
      (∫ x in T, ‖fj P 0 x*F P x‖^2) ≤ B*(mass P)^2/P^2 := by
  obtain ⟨A,B,hA,hB,hm⟩ := pointwise hε
  obtain ⟨D,hD,hint⟩ := env_integral
  refine ⟨2*A,2*B*D,by positivity,by positivity,?_⟩
  intro P hP T
  have hp : 0 < P := by linarith
  let K := ⌊P^(1/2:ℝ)⌋₊
  have hg : Continuous (fj P 0) := continuous_genExpSum _ _ _
  have hf : Continuous (F P) := continuous_finsetProd _ fun i _ => continuous_genExpSum _ _ _
  have hT : MeasurableSet T := measurableSet_Ioc.inter (measurableSet_le measurable_const (hg.norm.pow 2).measurable)
  have hsub : T ⊆ Set.Ioc (0:ℝ) 1 := Set.inter_subset_left
  let V := 2*B*(P*mass P)^2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hz : Continuous (fun x => V * envelope P K x) := (env_cont P K).const_mul _
  have hi := ((hg.mul hf).norm.pow 2).intervalIntegrable 0 1 (μ := volume)
  have hj := hz.intervalIntegrable 0 1 (μ := volume)
  calc
    _ ≤ ∫ x in T, V*envelope P K x := by
      apply setIntegral_mono_on (hi.1.mono_set hsub) (hj.1.mono_set hsub) hT
      intro x hx
      have ha := hm hP (Set.Ioc_subset_Icc_self hx.1)
      have hb := mul_le_mul_of_nonneg_right hx.2 (sq_nonneg ‖F P x‖)
      change ‖fj P 0 x*F P x‖^2 ≤ V*envelope P K x
      change (2*A*P^(7/4+2*ε:ℝ))*‖F P x‖^2 ≤ ‖fj P 0 x‖^2*‖F P x‖^2 at hb
      rw [norm_mul,mul_pow] at ha ⊢
      dsimp only [V,K]
      linarith only [ha,hb]
    _ ≤ ∫ x in Set.Ioc (0:ℝ) 1, V*envelope P K x := setIntegral_mono_set hj.1
      (Eventually.of_forall (fun x => mul_nonneg hV (env_nn ..))) (Eventually.of_forall hsub)
    _ = V*(∫ x in (0:ℝ)..1, envelope P K x) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_const_mul]
    _ ≤ V*(D/P^4) := mul_le_mul_of_nonneg_left (hint P hp K) hV
    _ = _ := by dsimp [V]; field_simp

set_option maxHeartbeats 600000 in
/-- Lemma 4.4 at the repeated largest factor follows from the separately needed
six-factor estimate (4.3). The constant is uniform for the actual dyadic counts. -/
theorem largest_of_six_factor_mean {δ D : ℝ} (hδ : δ ≤ 1/8) (hD : 0 ≤ D)
    (hm : ∀ᶠ P : ℝ in atTop, (∫ x in (0:ℝ)..1, ‖F P x‖^2) ≤ D*P^δ*mass P) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ P : ℝ in atTop,
      (∫ x in (0:ℝ)..1, ‖fj P 0 x*F P x‖^2) ≤ B*(mass P*size P 0)^2*(Real.log P)^2/P^4 := by
  obtain ⟨A,B,hA,hB,hr⟩ := largest_repeated (show (0:ℝ)<1/64 by norm_num)
  refine ⟨64*A*D+B,by positivity,?_⟩
  filter_upwards [hm,eventually_ge_atTop (4096:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with P hm hP hlog
  have hp : 0 < P := by linarith
  have hp1 : 1 ≤ P := by linarith
  have hmass := (mass_bounds hp1).1
  have hm0 : 0 ≤ mass P := by unfold mass cardinality; positivity
  have hex : P^(7/4+2*(1/64):ℝ)*P^δ*P^2 ≤ 64*mass P := by
    rw [←Real.rpow_two P,←Real.rpow_add hp,←Real.rpow_add hp]
    apply (Real.rpow_le_rpow_of_exponent_le hp1 _).trans hmass
    linarith
  have hsmall : A*P^(7/4+2*(1/64):ℝ)*(D*P^δ*mass P) ≤ 64*A*D*(mass P)^2/P^2 := by
    apply (le_div_iff₀ (pow_pos hp 2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hex (show 0≤A*D*mass P by positivity)]
  have hlog2 : 1 ≤ (Real.log P)^2 := by nlinarith [sq_nonneg (Real.log P-1)]
  calc
    _ ≤ A*P^(7/4+2*(1/64):ℝ)*(D*P^δ*mass P) + B*(mass P)^2/P^2 :=
      (hr hP).trans (add_le_add_left (mul_le_mul_of_nonneg_left hm (by positivity)) _)
    _ ≤ 64*A*D*(mass P)^2/P^2 + B*(mass P)^2/P^2 := add_le_add_left hsmall _
    _ = (64*A*D+B)*(mass P*size P 0)^2/P^4 := by
      simp only [size,rangeExponent,Matrix.cons_val_zero,Real.rpow_one]
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact le_mul_of_one_le_right (by positivity) hlog2

/-- For the interface in QuarticMinorBridge, only indices 1 through 4 remain
after the six-factor estimate is supplied. -/
theorem all_repeated_of_four {δ D C : ℝ} (hδ : δ ≤ 1/8) (hD : 0 ≤ D)
    (hm : ∀ᶠ P : ℝ in atTop, (∫ x in (0:ℝ)..1, ‖F P x‖^2) ≤ D*P^δ*mass P)
    (hrest : ∀ᶠ P : ℝ in atTop, ∀ j : Fin 5, j ≠ 0 →
      (∫ x in (0:ℝ)..1, ‖fj P j x*F P x‖^2) ≤ C*(mass P*size P j)^2*(Real.log P)^2/P^4) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ P : ℝ in atTop, ∀ j : Fin 5,
      (∫ x in (0:ℝ)..1, ‖fj P j x*F P x‖^2) ≤ B*(mass P*size P j)^2*(Real.log P)^2/P^4 := by
  obtain ⟨A,hA,ha⟩ := largest_of_six_factor_mean hδ hD hm
  refine ⟨max A C,hA.trans_le (le_max_left ..),?_⟩
  filter_upwards [ha,hrest] with P ha hr j
  by_cases hj : j=0
  · subst j
    exact ha.trans (by gcongr; exact le_max_left ..)
  · exact (hr j hj).trans (by gcongr; exact le_max_right ..)

end
end KawadaWooley.QuarticFirstRepeated
