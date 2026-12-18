import Mathlib
open Filter MeasureTheory
open scoped Topology Real
noncomputable section
private def tailP (A N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc A N).filter Nat.Prime, Real.log p / (p:ℝ)^2
private def zone (v : ℝ) (K : ℕ) :=
  (Finset.Icc (2:ℕ) K).filter fun p => Nat.Prime p ∧ (K:ℝ)^v < p
private def ampl (v : ℝ) (K p : ℕ) : ℝ :=
  Real.sqrt ((K:ℝ)^v*Real.log K) * (Real.log ((K:ℝ)/p)/(p*Real.log K))
private def ww (v : ℝ) (K : ℕ) := ∑ p ∈ zone v K, (ampl v K p)^2
private def osc (z x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((-2*z*Real.cos (2*π*x):ℝ):ℂ))
private def jj (z : ℝ) : ℂ := ∫ x in Set.Icc (0:ℝ) 1, osc z x
private def phi119 (v t : ℝ) (K : ℕ) : ℂ :=
  let X := Fin (K+1) → ℝ
  let Y := fun x : X => ∑ p ∈ zone v K,
    (-2*Real.log ((K:ℝ)/p)/(p*Real.log K)) *
       Real.cos (2*Real.pi*x (Fin.ofNat (K+1) p))
  ∫ x in Set.Icc (0:X) (fun _ => 1),
    Complex.exp (Complex.I * ((t*Real.sqrt ((K:ℝ)^v*Real.log K)*Y x : ℝ):ℂ))


private def gwt (u : ℝ) := (1-u)^2/u
private def band (v w : ℝ) (K : ℕ) :=
  (Finset.Ioc ⌊(K:ℝ)^v⌋₊ ⌊(K:ℝ)^w⌋₊).filter Nat.Prime
private lemma band_mem {p K : ℕ} {v w : ℝ} (hK : 2 ≤ K) :
    p ∈ band v w K ↔ Nat.Prime p ∧ (K:ℝ)^v < p ∧ (p:ℝ) ≤ (K:ℝ)^w := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
  simp only [band,Finset.mem_filter,Finset.mem_Ioc,Nat.floor_lt (Real.rpow_nonneg hk.le v),
    Nat.le_floor_iff (Real.rpow_nonneg hk.le w)]
  tauto

private lemma bz (v : ℝ) (K : ℕ) (hK : 2 ≤ K) : band v 1 K = zone v K := by
  ext p
  rw [band_mem hK,zone,Finset.mem_filter,Finset.mem_Icc,Real.rpow_one,Nat.cast_le]
  exact ⟨fun ⟨hp,hl,hu⟩ => ⟨⟨hp.two_le,hu⟩,hp,hl⟩, fun ⟨⟨_,hu⟩,hp,hl⟩ => ⟨hp,hl,hu⟩⟩

private lemma gwt_ant {v w : ℝ} (h : 0 < v) (hl : v ≤ w) (hu : w ≤ 1) :
    gwt w ≤ gwt v := by
  unfold gwt
  have hi : 0 ≤ 1-w := by linarith
  gcongr

private lemma factor_sq (v : ℝ) (K p : ℕ) (hK : 2 ≤ K) (hp : p.Prime) :
    (ampl v K p)^2 =
    gwt (Real.log p/Real.log K)*((K:ℝ)^v*(Real.log p/(p:ℝ)^2)) := by
  have hk : 1 < (K:ℝ) := by exact_mod_cast (by omega : 1 < K)
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h1 := Real.log_pos hk
  have h2 := Real.log_pos hp'
  unfold ampl gwt
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.log_div (by positivity) (by positivity)]
  field_simp

private lemma band_weights (v w : ℝ) (hv : 0 < v) (hw : w ≤ 1) (K : ℕ) (hK : 2 ≤ K) :
    gwt w * ((K:ℝ)^v * tailP ⌊(K:ℝ)^v⌋₊ ⌊(K:ℝ)^w⌋₊) ≤ ∑ p ∈ band v w K, (ampl v K p)^2 ∧
    (∑ p ∈ band v w K, (ampl v K p)^2) ≤ gwt v * ((K:ℝ)^v * tailP ⌊(K:ℝ)^v⌋₊ ⌊(K:ℝ)^w⌋₊) := by
  have hk : 1 < (K:ℝ) := by exact_mod_cast (by omega : 1 < K)
  have h1 := Real.log_pos hk
  have h (p : ℕ) (hp : p ∈ band v w K) :
      gwt w * ((K:ℝ)^v * (Real.log p/(p:ℝ)^2)) ≤ (ampl v K p)^2 ∧
      (ampl v K p)^2 ≤ gwt v * ((K:ℝ)^v * (Real.log p/(p:ℝ)^2)) := by
    obtain ⟨hpr,ha,hb⟩ := (band_mem hK).mp hp
    have hp1 : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
    have hp0 : 0 < (p:ℝ) := by linarith
    have hl := Real.log_pos hp1
    have he : v ≤ Real.log p / Real.log K := by
      rw [le_div_iff₀ h1, ← Real.log_rpow (by positivity : (0:ℝ) < K)]
      exact Real.log_le_log (by positivity) ha.le
    have hu : Real.log p / Real.log K ≤ w := by
      rw [div_le_iff₀ h1, ← Real.log_rpow (by positivity : (0:ℝ) < K)]
      exact Real.log_le_log hp0 hb
    rw [factor_sq v K p hK hpr]
    exact ⟨mul_le_mul_of_nonneg_right (gwt_ant (hv.trans_le he) hu hw) (by positivity),
      mul_le_mul_of_nonneg_right (gwt_ant hv he (hu.trans hw)) (by positivity)⟩
  unfold tailP
  simp only [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun p hp => (h p hp).1,Finset.sum_le_sum fun p hp => (h p hp).2⟩

private lemma jj_aux (f : ℝ → ℂ) (U : ℝ) (h : ∀ x, ‖f x‖ ≤ U) :
    ‖∫ x in Set.Icc (0:ℝ) 1, f x‖ ≤ U := by
  refine (norm_setIntegral_le_of_norm_le_const (f := f) (C := U)
    (s := Set.Icc (0:ℝ) 1) (μ := volume) measure_Icc_lt_top (fun x _ => h x)).trans_eq ?_
  simp [Measure.real, Real.volume_Icc]

private lemma jj_norm (z : ℝ) : ‖jj z‖ ≤ 1 := by
  exact jj_aux (osc z) 1 (fun x => by rw [osc, Complex.norm_exp_I_mul_ofReal])

private lemma jj_cos (r : ℝ) (hr : r ≠ 0) (hs : Real.sin r = 0) :
    (∫ x in Set.Icc (0:ℝ) 1, (Real.cos (r*x) : ℂ)) = 0 := by
  rw [integral_complex_ofReal, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_left Real.cos hr, integral_cos]
  simp [hs]

private def jj_poly (z x : ℝ) : ℂ :=
  (1 - (z:ℂ)^2) + (Complex.I * (-2*(z:ℂ))) * (Real.cos (2*π*x):ℂ) +
    (-((z:ℂ)^2)) * (Real.cos (2*(2*π)*x):ℂ)

private lemma jj_poly_int (z : ℝ) :
    (∫ x in Set.Icc (0:ℝ) 1, jj_poly z x) = 1 - (z:ℂ)^2 := by
  have h1 := jj_cos (2*π) (by positivity) Real.sin_two_pi
  have h2 := jj_cos (2*(2*π)) (by positivity) (by
    rw [Real.sin_two_mul (2*π), Real.sin_two_pi]
    ring)
  have hi (c : ℂ) (r : ℝ) :
      IntegrableOn (fun x => c * (Real.cos (r*x):ℂ)) (Set.Icc (0:ℝ) 1) :=
    (show Continuous (fun x : ℝ => c * (Real.cos (r*x):ℂ)) by
      fun_prop).continuousOn.integrableOn_Icc
  have hc : IntegrableOn (fun _ : ℝ => 1 - (z:ℂ)^2) (Set.Icc (0:ℝ) 1) :=
    continuous_const.continuousOn.integrableOn_Icc
  have hic : IntegrableOn (fun x : ℝ => 1 - (z:ℂ)^2 +
      Complex.I * (-2*(z:ℂ)) * (Real.cos (2*π*x):ℂ)) (Set.Icc (0:ℝ) 1) :=
    (show Continuous (fun x : ℝ => 1 - (z:ℂ)^2 +
      Complex.I * (-2*(z:ℂ)) * (Real.cos (2*π*x):ℂ)) by fun_prop).integrableOn_Icc
  unfold jj_poly
  rw [integral_add hic
        (hi (-((z:ℂ)^2)) (2*(2*π))),
      integral_add hc (hi (Complex.I * (-2*(z:ℂ))) (2*π)),
      integral_const_mul, h1, integral_const_mul, h2]
  simp [Measure.real, Real.volume_Icc]

set_option maxHeartbeats 600000 in
private lemma jj_err (z x : ℝ) (hz : |z| ≤ 1) :
    ‖osc z x - jj_poly z x‖ ≤ (8 * Real.exp 2) * |z|^3 := by
  let w : ℂ := Complex.I * ((-2*z*Real.cos (2*π*x):ℝ):ℂ)
  have hw : ‖w‖ ≤ 2*|z| := by
    simp only [w, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have he := Complex.norm_exp_sub_sum_le_norm_mul_exp w 3
  have hsum : (∑ m ∈ Finset.range 3, w^m / (m.factorial:ℂ)) = jj_poly z x := by
    have hp : (∑ m ∈ Finset.range 3, w^m / (m.factorial:ℂ)) = 1 + w + w^2 / 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hp]
    unfold jj_poly
    rw [mul_assoc 2 (2*π) x, Real.cos_two_mul (2*π*x)]
    dsimp only [w]
    push_cast
    rw [mul_pow Complex.I, Complex.I_sq]
    ring
  rw [hsum] at he
  exact he.trans ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw 3)
    (Real.exp_le_exp.mpr (show ‖w‖ ≤ 2 by linarith))
    (Real.exp_pos _).le (by positivity)).trans_eq (by ring))

private lemma jj_gauss (z : ℝ) (hz : |z| ≤ 1) :
    ‖(Real.exp (-(z^2)):ℂ) - (1 - (z:ℂ)^2)‖ ≤ |z|^3 := by
  have hz' : ‖-(z^2)‖ = |z|^2 := by rw [Real.norm_eq_abs, abs_neg, abs_pow]
  have hg := Real.norm_exp_sub_one_sub_id_le (show ‖-(z^2)‖ ≤ 1 by
    rw [hz']
    simpa using pow_le_pow_left₀ (abs_nonneg z) hz 2)
  rw [hz'] at hg
  have he : (Real.exp (-(z^2)):ℂ) - (1-(z:ℂ)^2) =
      ((Real.exp (-(z^2)) - 1 - -(z^2):ℝ):ℂ) := by
    push_cast
    ring
  rw [he, Complex.norm_real]
  exact hg.trans (calc
    _ = |z|^3 * |z| := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hz)

private lemma jj_approx : ∃ B : ℝ, 0 < B ∧ ∀ z : ℝ, |z| ≤ 1 →
    ‖jj z - (Real.exp (-(z^2)):ℂ)‖ ≤ B * |z|^3 := by
  refine ⟨8 * Real.exp 2 + 1, by positivity, ?_⟩
  intro z hz
  have h := jj_aux (fun x => osc z x - jj_poly z x) _ (fun x => jj_err z x hz)
  have ho : Continuous (osc z) := by unfold osc; fun_prop
  have hp : Continuous (jj_poly z) := by unfold jj_poly; fun_prop
  rw [integral_sub ho.continuousOn.integrableOn_Icc hp.continuousOn.integrableOn_Icc,
    jj_poly_int] at h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (1-(z:ℂ)^2) _).trans ?_
  rw [norm_sub_rev (1-(z:ℂ)^2)]
  exact (add_le_add h (jj_gauss z hz)).trans_eq (by ring)


private lemma zone_prod119 (v : ℝ) (K : ℕ) (F : ℕ → ℂ) :
    (∏ i : Fin (K+1), if i.val ∈ zone v K then F i.val else 1) =
      ∏ p ∈ zone v K, F p := by
  rw [← Finset.prod_filter (fun i : Fin (K+1) => i.val ∈ zone v K) (fun i => F i.val)]
  refine Finset.prod_bij (fun i _ => i.val) (fun _ hi => (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ he => Fin.ext he) ?_ (fun _ _ => rfl)
  intro p hp
  have hle : p ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  exact ⟨⟨p, Nat.lt_succ_of_le hle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩

private lemma phi_prod (v t : ℝ) (K : ℕ) :
    phi119 v t K = ∏ p ∈ zone v K, jj (t * ampl v K p) := by
  let H : Fin (K+1) → ℝ → ℂ := fun i x =>
    if i.val ∈ zone v K then osc (t * ampl v K i.val) x else 1
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hbox : (volume : Measure (Fin (K+1) → ℝ)).restrict
      (Set.Icc (0 : Fin (K+1) → ℝ) (fun _ => 1)) =
      Measure.pi (fun _ : Fin (K+1) => μ) := by
    rw [← Set.pi_univ_Icc, volume_pi]
    exact Measure.restrict_pi_pi (fun _ : Fin (K+1) => (volume : Measure ℝ))
      (fun _ => Set.Icc (0 : ℝ) 1)
  have hfac (x : Fin (K+1) → ℝ) :
      (∏ i, H i (x i)) = ∏ p ∈ zone v K, osc (t * ampl v K p) (x (Fin.ofNat (K+1) p)) := by
    rw [← zone_prod119 v K (fun p => osc (t * ampl v K p) (x (Fin.ofNat (K+1) p)))]
    apply Finset.prod_congr rfl
    intro i _
    have he : Fin.ofNat (K+1) i.val = i := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt i.isLt
    simp only [H, he]
  have hprod : phi119 v t K =
      ∫ x : Fin (K+1) → ℝ, ∏ i, H i (x i) ∂(Measure.pi (fun _ : Fin (K+1) => μ)) := by
    simp only [phi119]
    rw [hbox]
    apply integral_congr_ae
    filter_upwards with x
    rw [hfac, Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro p _
    unfold osc ampl
    push_cast
    congr 1
    ring
  rw [hprod, integral_fintype_prod_eq_prod (E := fun _ : Fin (K+1) => ℝ)
    (μ := fun _ : Fin (K+1) => μ) H,
    ← zone_prod119 v K (fun p => jj (t * ampl v K p))]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i.val ∈ zone v K
  · simp only [H, hi, ite_true, μ, jj]
  · simp only [H, hi, ite_false, μ, setIntegral_const, Real.volume_real_Icc_of_le zero_le_one,
      sub_zero, one_smul]

private lemma product_diff (I : Finset ℕ) (f g : ℕ → ℂ)
    (hf : ∀ i ∈ I, ‖f i‖ ≤ 1) (hg : ∀ i ∈ I, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ I, f i) - ∏ i ∈ I, g i‖ ≤ ∑ i ∈ I, ‖f i - g i‖ := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hfS : ∀ i ∈ S, ‖f i‖ ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgS : ∀ i ∈ S, ‖g i‖ ≤ 1 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hp : ‖∏ i ∈ S, f i‖ ≤ 1 := by
      rw [Complex.norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) hfS
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    rw [show f a * (∏ i ∈ S, f i) - g a * (∏ i ∈ S, g i) =
      (f a - g a) * (∏ i ∈ S, f i) + g a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hp)
      ((mul_le_of_le_one_left (norm_nonneg _) (hg a (Finset.mem_insert_self _ _))).trans
        (ih hfS hgS))



private lemma pntTailStep (a n : ℕ) (han : a ≤ n) :
    tailP a (n+1) = tailP a n +
      (Chebyshev.theta ((n+1:ℕ):ℝ) - Chebyshev.theta n) / ((n+1:ℕ):ℝ)^2 := by
  simp only [tailP, Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
  rw [Finset.sum_Ioc_succ_top han, Finset.sum_Ioc_succ_top (Nat.zero_le n), add_sub_cancel_left]
  by_cases h : Nat.Prime (n+1) <;> simp [h]

private def errTail119 (a n : ℕ) : ℝ :=
  tailP a n - (1/(a:ℝ) - 1/(n:ℝ)) - (Chebyshev.theta n - n)/(n:ℝ)^2

private lemma pntTailStepError (a n : ℕ) (han : a ≤ n) (hn : 0 < (n:ℝ)) :
    errTail119 a (n+1) = errTail119 a n +
      ((Chebyshev.theta n - n)*(1/(n:ℝ)^2 - 1/((n:ℝ)+1)^2) -
        1/((n:ℝ)*((n:ℝ)+1)^2)) := by
  unfold errTail119
  rw [pntTailStep a n han, Nat.cast_add, Nat.cast_one]
  have ha : 1/(a:ℝ) - 1/(a:ℝ) = 0 := sub_self _
  generalize 1/(a:ℝ) = u
  field_simp
  ring

private lemma pntTailInc (x e t : ℝ) (hx : 0 < x) (he : 0 < e) (ht : |t| ≤ e*x) :
    |t*(1/x^2 - 1/(x+1)^2) - 1/(x*(x+1)^2)| ≤
      2*e/x - 2*e/(x+1) + 1/x^2 - 1/(x+1)^2 := by
  have hD : 0 ≤ 1/x^2 - 1/(x+1)^2 := by
    field_simp
    nlinarith
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hD, abs_of_pos (by positivity : 0 < 1/(x*(x+1)^2))]
  refine (add_le_add_left (mul_le_mul_of_nonneg_right ht hD) _).trans ?_
  have hp : 0 ≤ e*x+x+1 := by positivity
  field_simp
  nlinarith only [hp]

private lemma pntTailEnd (a n T t e : ℝ) (ha : 0 < a) (hn : 0 < n)
    (he : 0 < e) (ht : |t| ≤ e*n)
    (h : |T - (1/a - 1/n) - t/n^2| ≤ 3*e/a - 2*e/n + 1/a^2 - 1/n^2) :
    |a*T-1| ≤ 4*e + 1/a + a/n := by
  have hid : a*T-1 = a*(T - (1/a - 1/n) - t/n^2) + a*(t/n^2) - a/n := by
    field_simp
    ring
  rw [hid]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_div, abs_of_pos (sq_pos_of_pos hn),
    abs_of_pos (div_pos ha hn)]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h ha.le)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht (sq_nonneg n)) ha.le))
    le_rfl).trans ?_
  have hp : 0 ≤ a*(e*n^2 + a*e*n + a) := by positivity
  field_simp
  nlinarith only [hp]

private lemma pntTailBound (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ a n : ℕ, B ≤ a → a ≤ n →
      |(a:ℝ)*tailP a n - 1| ≤ 4*ε + 1/(a:ℝ) + (a:ℝ)/n := by
  have hh : ∀ᶠ n : ℕ in atTop, |Chebyshev.theta n - n| ≤ ε*(n:ℝ) := by
    have hθ := Chebyshev.isEquivalent_theta_id.isLittleO.bound he
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hθ] with n hn
    simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      using hn
  obtain ⟨B, hB⟩ := eventually_atTop.1 hh
  refine ⟨max B 1, le_max_right _ _, ?_⟩
  intro a n ha han
  have ha1 : 1 ≤ a := (le_max_right B 1).trans ha
  have ha0 : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hBa : B ≤ a := (le_max_left B 1).trans ha
  have hp (m : ℕ) (ham : a ≤ m) : 0 < (m:ℝ) := by
    exact_mod_cast (show 0 < m by omega)
  apply pntTailEnd a n (tailP a n) (Chebyshev.theta n - n) ε ha0 (hp n han) he
    (hB n (hBa.trans han))
  change |errTail119 a n| ≤ 3*ε/a - 2*ε/n + 1/(a:ℝ)^2 - 1/(n:ℝ)^2
  refine Nat.le_induction ?_ ?_ n han
  · simp only [errTail119, tailP, Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty,
      sub_self, zero_sub, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos ha0)]
    field_simp
    nlinarith only [hB a hBa]
  intro m ham ih
  rw [pntTailStepError a m ham (hp m ham), Nat.cast_add, Nat.cast_one]
  refine (abs_add_le _ _).trans ?_
  have hh' := pntTailInc m ε (Chebyshev.theta m - m) (hp m ham) he (hB m (hBa.trans ham))
  linarith only [ih, hh']

private lemma pntTail (A N : ℕ → ℕ) (ha : Tendsto A atTop atTop)
    (hr : Tendsto (fun k => (A k : ℝ) / N k) atTop (𝓝 0))
    (hle : ∀ᶠ k in atTop, A k ≤ N k) :
    Tendsto (fun k => (A k:ℝ) * tailP (A k) (N k)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨B, _, hB⟩ := pntTailBound (ε/8) (by positivity)
  have hinv : Tendsto (fun k => 1 / (A k:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp ha
  filter_upwards [ha.eventually (eventually_ge_atTop B), hle,
    hinv.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity)),
    hr.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))] with k hk hkn hi hrk
  rw [Real.dist_eq]
  exact (hB _ _ hk hkn).trans_lt (by linarith only [hi, hrk])



private lemma floor_tail (v w : ℝ) (hv : 0 < v) (hvw : v < w) :
    Tendsto (fun K : ℕ => (K:ℝ)^v * tailP ⌊(K:ℝ)^v⌋₊ ⌊(K:ℝ)^w⌋₊) atTop (𝓝 1) := by
  have hw := hv.trans hvw
  have hk := tendsto_natCast_atTop_atTop (R := ℝ)
  have hv' := (tendsto_rpow_atTop hv).comp hk
  have hw' := (tendsto_rpow_atTop hw).comp hk
  let A := fun K : ℕ => ⌊(K:ℝ)^v⌋₊
  let N := fun K : ℕ => ⌊(K:ℝ)^w⌋₊
  have hA : Tendsto A atTop atTop := tendsto_nat_floor_atTop.comp hv'
  have hN : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp hw'
  have h1 : Tendsto (fun K => (A K:ℝ)/(K:ℝ)^v) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hv'
  have h2 : Tendsto (fun K => (N K:ℝ)/(K:ℝ)^w) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hw'
  have h3 : Tendsto (fun K : ℕ => (K:ℝ)^v / (K:ℝ)^w) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hvw)).comp hk).congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with k h
    simp only [Function.comp_apply,neg_sub,Real.rpow_sub h]
  have hr : Tendsto (fun k => (A k:ℝ)/(N k:ℝ)) atTop (𝓝 0) := by
    have hh := (h1.div h2 one_ne_zero).mul h3
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop 0), hN.eventually (eventually_ge_atTop 1)]
      with k hk' hn
    have h0 : 0 < (N k:ℝ) := by exact_mod_cast (by omega : 0 < N k)
    simp only [Pi.div_apply]
    field_simp
  have hle : ∀ᶠ k in atTop, A k ≤ N k := by
    filter_upwards [hk.eventually (eventually_ge_atTop 1)] with k h
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h hvw.le)
  have hlim := (pntTail A N hA hr hle).div h1 one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hA.eventually (eventually_ge_atTop 1),hk.eventually (eventually_gt_atTop 0)]
    with k ha hk'
  have h0 : 0 < (A k:ℝ) := by exact_mod_cast (by omega : 0 < A k)
  change (A k:ℝ) * tailP (A k) (N k) / ((A k:ℝ)/(k:ℝ)^v) =
    (k:ℝ)^v * tailP (A k) (N k)
  field_simp


private lemma var_limit (v : ℝ) (hv : 0 < v) (hv1 : v < 1) :
    Tendsto (ww v) atTop (𝓝 (gwt v)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    have hc : ContinuousAt gwt v := by unfold gwt; fun_prop (disch := positivity)
    have hct : Tendsto gwt (𝓝[>] v) (𝓝 (gwt v)) := hc.continuousWithinAt
    obtain ⟨w,hw,hw1,hbw⟩ := (eventually_mem_nhdsWithin.and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hv1)).and
        (hct.eventually_const_lt hb))).exists
    have hwv : v < w := hw
    have hlim := (floor_tail v w hv hwv).const_mul (gwt w)
    rw [mul_one] at hlim
    filter_upwards [eventually_ge_atTop 2,hlim.eventually_const_lt hbw] with k hk hlu
    refine hlu.trans_le ((band_weights v w hv hw1.le k hk).1.trans ?_)
    unfold ww
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    rw [← bz v k hk]
    intro p h
    obtain ⟨hp,hl,hu⟩ := (band_mem hk).mp h
    exact (band_mem hk).mpr ⟨hp,hl,hu.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ k)) hw1.le)⟩
  · intro b hb
    have hlim := (floor_tail v 1 hv hv1).const_mul (gwt v)
    rw [mul_one] at hlim
    filter_upwards [eventually_ge_atTop 2,hlim.eventually_lt_const hb] with k hk h
    have h1 := (band_weights v 1 hv le_rfl k hk).2
    rw [bz v k hk] at h1
    exact h1.trans_lt h


private def small119 (v : ℝ) (K : ℕ) := Real.sqrt (Real.log K / (K:ℝ)^v)
private lemma small_tends (v : ℝ) (hv : 0 < v) :
    Tendsto (small119 v) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop hv).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt
  rw [Real.sqrt_zero] at h
  exact h

private lemma amp_small (v : ℝ) (K : ℕ) (hk : 2 ≤ K) (p : ℕ) (h : p ∈ zone v K) :
    |ampl v K p| ≤ small119 v K := by
  obtain ⟨hI,_,hvp⟩ := Finset.mem_filter.mp h
  obtain ⟨hp,hpk⟩ := Finset.mem_Icc.mp hI
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hk' : 1 < (K:ℝ) := by exact_mod_cast (by omega : 1 < K)
  have hp0 : 0 < (p:ℝ) := by linarith
  have hK := Real.log_pos hk'
  have h0 := Real.log_nonneg (show 1 ≤ (K:ℝ)/p by
    rw [le_div_iff₀ hp0, one_mul]; exact_mod_cast hpk)
  have hu : Real.log ((K:ℝ)/p) ≤ Real.log K := by
    rw [Real.log_div (by positivity) hp0.ne']
    linarith [Real.log_pos hp']
  have ha : Real.log ((K:ℝ)/p) / (p * Real.log K) ≤ 1/(K:ℝ)^v := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (p:ℝ)]
    exact mul_le_mul hu hvp.le (by positivity) hK.le
  unfold ampl small119
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
  have hl : 0 < (K:ℝ)^v := by positivity
  have hs : 0 < Real.sqrt ((K:ℝ)^v) := by positivity
  field_simp
  rw [Real.sq_sqrt hl.le]


private lemma gauss_prod (v t : ℝ) (K : ℕ) :
    (∏ p ∈ zone v K, (Real.exp (-((t * ampl v K p)^2)) : ℂ)) =
    (Real.exp (-(t^2)*ww v K) : ℂ) := by
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  unfold ww
  simp only [Finset.mul_sum,mul_pow, neg_mul]

private lemma dist_est (v t B : ℝ) (hb : 0 < B)
    (hc : ∀ z : ℝ, |z| ≤ 1 → ‖jj z - (Real.exp (-(z^2)):ℂ)‖ ≤ B * |z|^3)
    (K : ℕ) (hk : 2 ≤ K) (ht : |t| * small119 v K ≤ 1) :
    ‖phi119 v t K - (Real.exp (-(t^2)*ww v K):ℂ)‖ ≤
      B * (|t| * small119 v K) * (t^2 * ww v K) := by
  rw [phi_prod, ← gauss_prod]
  refine (product_diff _ _ _ (fun _ _ => jj_norm _) ?_).trans ?_
  · intro p _
    rw [Complex.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (sq_nonneg _)
  unfold ww
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hu : |t * ampl v K p| ≤ |t| * small119 v K := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (amp_small v K hk p hp) (abs_nonneg _)
  refine (hc _ (hu.trans ht)).trans ?_
  rw [pow_succ, sq_abs, mul_pow]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hb.le).trans_eq (by ring)


theorem Conjectures.TriangleLogSaving.Am119 : (open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∀ v : ℝ, 1/2 ≤ v → v < 1 → ∀ t : ℝ,
 let φ := fun K : ℕ =>
   let X := Fin (K+1) → ℝ
   let I : Finset ℕ := (Finset.Icc (2:ℕ) K).filter fun (p : ℕ) => p.Prime ∧ (K:ℝ)^v < p
   let Y := fun x : X => ∑ p ∈ I,
     (-2*Real.log ((K:ℝ)/p)/(p*Real.log K)) *
       Real.cos (2*Real.pi*x (Fin.ofNat (K+1) p))
   ∫ x in Set.Icc (0:X) (fun _ => 1),
     e (t*Real.sqrt ((K:ℝ)^v*Real.log K)*Y x)
 Filter.Tendsto φ Filter.atTop
   (nhds (Real.exp (-(t^2)*(1-v)^2/v):ℂ))) := by
  intro e v hv hv1 t φ
  have hv0 : 0 < v := by linarith
  obtain ⟨B,hb,hc⟩ := jj_approx
  have hV := var_limit v hv0 hv1
  have hg : Tendsto (fun K => (Real.exp (-(t^2)*ww v K):ℂ)) atTop
      (𝓝 (Real.exp (-(t^2)*(1-v)^2/v):ℂ)) := by
    rw [mul_div_assoc]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (hV.const_mul (-(t^2))))
  have ht := (small_tends v hv0).const_mul |t|
  rw [mul_zero] at ht
  have hbnd := (ht.const_mul B).mul (hV.const_mul (t^2))
  rw [mul_zero,zero_mul] at hbnd
  have hdiff : Tendsto (fun K => phi119 v t K - (Real.exp (-(t^2)*ww v K):ℂ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbnd
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 2,ht.eventually_lt_const one_pos] with k hk hm
    exact dist_est v t B hb hc k hk hm.le
  have hh := hdiff.add hg
  rw [zero_add] at hh
  change Tendsto (phi119 v t) atTop _
  exact hh.congr (fun k => sub_add_cancel _ _)
