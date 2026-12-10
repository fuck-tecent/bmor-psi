import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.NearComplete
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.NearOscillation
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.PrimeMinorMoment

open Finset Filter Real

noncomputable section

namespace KcCriticalNear

theorem floor_signal {Y : ℝ} (hY : 0 ≤ Y) (d : ℕ) (x : ℝ) :
    KcSqrtLogArcs.primeSum Y d x =
      unweighted ⌊Y⌋₊ (⌊2*Y⌋₊ - ⌊Y⌋₊) d (2*x) := by
  let u := ⌊Y⌋₊
  let v := ⌊2*Y⌋₊
  have huv : u ≤ v := Nat.floor_mono (by linarith)
  unfold KcSqrtLogArcs.primeSum KcSqrtLogArcs.primes unweighted
  apply sum_bij' (fun n _ => n-(u+1)) (fun i _ => u+1+i)
  · intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    change n ∈ Ioc u v at hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    refine mem_filter.mpr ⟨mem_range.mpr (by change _ < v-u; omega),?_⟩
    change (u+1+(n-(u+1))).Prime
    rwa [show u+1+(n-(u+1))=n by omega]
  · intro i hi
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    change i ∈ range (v-u) at hi
    have hi' := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by change u < u+1+i ∧ u+1+i ≤ v; omega),hp⟩
  · intro n hn
    have hh := (mem_Ioc.mp (mem_filter.mp hn).1).1
    change u < n at hh
    omega
  · intro i _
    omega
  · intro n hn
    have hh := (mem_Ioc.mp (mem_filter.mp hn).1).1
    change u < n at hh
    unfold angular wave
    rw [show ⌊Y⌋₊+1+(n-(u+1))=n by change u+1+(n-(u+1))=n; omega]
    congr 1
    push_cast
    ring

private theorem model_bound (u k d : ℕ) (hu : 2 ≤ u) (hk : k ≤ u+1) (hd : 1 ≤ d)
    (Y β : ℝ) (hY : 4 ≤ Y) (hYu : Y ≤ 2*u) (hkY : (k:ℝ) ≤ 2*Y)
    (hinv : inverseLog u 0 ≤ (log Y)⁻¹)
    (hsize : |β| *d*(2*(u:ℝ)+2)^(d-1) ≤ 1/2) :
    ‖∑ i ∈ range k, (inverseLog u i : ℂ)*angular u d β i‖ ≤
      ((2 + 2*(2:ℝ)^(d-1))*Y/log Y)/(1+Y^d*|β|) := by
  let J := ‖∑ i ∈ range k, (inverseLog u i : ℂ)*angular u d β i‖
  have hy0 : 0 < Y := by linarith
  have hlY := Real.log_pos (show 1 < Y by linarith)
  have hu0 : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hl (i : ℕ) : 0 < Real.log ((u+1+i : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < u+1+i by omega))
  have htriv : J ≤ 2*Y/log Y := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ range k, (log Y)⁻¹ := by
        apply sum_le_sum
        intro i _
        rw [norm_mul, show ‖angular u d β i‖ = 1 from wave_norm _,mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < inverseLog u i from inv_pos.mpr (hl i))]
        apply le_trans _ hinv
        apply inv_anti₀ (hl 0)
        apply Real.log_le_log (by positivity)
        exact_mod_cast (show u+1+0 ≤ u+1+i by omega)
      _ = (k : ℝ)/log Y := by rw [sum_const,card_range,nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right hkY hlY.le
  have hosc : J*(Y^d*|β|) ≤ 2*(2:ℝ)^(d-1)*Y/log Y := by
    by_cases hb : β = 0
    · subst β; simp only [abs_zero,mul_zero]; positivity
    have H := inverseLog_sum_bound hu hk hd hb hsize
    have hr := (mul_le_mul_of_nonneg_right (H.trans (mul_le_mul_of_nonneg_right hinv
      (by positivity))) (by positivity : 0 ≤ Y^d*|β|))
    apply hr.trans
    have hp : Y^d = Y^(d-1)*Y := by
      conv_lhs => rw [show d = d-1+1 by omega, pow_succ]
    have hpow := pow_le_pow_left₀ hy0.le hYu (d-1)
    rw [mul_pow] at hpow
    rw [hp]
    field_simp [hlY.ne', hb, hu0.ne']
    nlinarith [mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ 2*Y)]
  change J ≤ _
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_add,mul_one]
  calc _ ≤ 2*Y/log Y + 2*(2:ℝ)^(d-1)*Y/log Y := add_le_add htriv hosc
       _ = _ := by ring

private theorem model_decay {δ C θ m b q : ℝ} (hC : 0 ≤ C)
    (htδ : θ ≤ δ) (ht1 : θ ≤ 1)
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (C*q^(-δ))*(m/(1+b)) ≤ C*m*(q*(1+b))^(-θ) := by
  have hx : 1 ≤ 1+b := by linarith
  rw [Real.mul_rpow (by linarith) (by linarith)]
  calc
    _ = C*m*(q^(-δ)*(1+b)^(-(1:ℝ))) := by rw [Real.rpow_neg_one]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hm)
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg htδ))
        (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg ht1)) (by positivity) (by positivity)

private theorem grh_budget {Y C : ℝ} {q v : ℕ}
    (hY : 4 ≤ Y) (hL : 1 ≤ log Y) (hC : 0 < C) (hq : 1 ≤ q) (hqY : (q:ℝ) ≤ Y)
    (hv : 1 ≤ v) (hvY : (v:ℝ) ≤ 2*Y) :
    errorSize C q v ≤ (32*C+8)*sqrt Y*(log Y)^2 := by
  have hy : 0 < Y := by linarith
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have v1 : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hs : sqrt v ≤ 2*sqrt Y := by
    calc
      _ ≤ sqrt (4*Y) := sqrt_le_sqrt (by linarith)
      _ = _ := by rw [sqrt_mul (by norm_num)]; norm_num
  have hqv : 2*(q:ℝ)*v ≤ Y^4 := by
    calc
      _ ≤ 2*Y*(2*Y) := by gcongr
      _ ≤ Y^4 := by nlinarith [sq_nonneg (Y^2-2), sq_nonneg (Y^2-4), sq_nonneg (Y-2)]
  have he := log_le_log (by positivity : 0 < 2*(q:ℝ)*v) hqv
  rw [log_pow] at he
  have hl := log_le_log (by linarith : 0 < (v:ℝ)) (show (v:ℝ) ≤ Y^2 by nlinarith)
  rw [log_pow] at hl
  have hn : 0 ≤ log (2*(q:ℝ)*v) := log_nonneg (by nlinarith)
  unfold errorSize
  calc
    _ ≤ C*(2*sqrt Y)*(4*log Y)^2 + 2*(2*sqrt Y)*(2*log Y) := by gcongr <;> norm_num at * <;> assumption
    _ ≤ _ := by nlinarith [mul_nonneg (sqrt_nonneg Y) (mul_nonneg (by linarith : 0 ≤ log Y) (sub_nonneg.mpr hL))]

theorem near_field (d : ℕ) (hd : 2 ≤ d)
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2) :
    ∃ θ K : ℝ, 0 < θ ∧ 0 < K ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (x : ℝ) (a q : ℕ), 1 ≤ q → a.Coprime q →
        KcSqrtLogArcs.psi (Y^d) x a q ≤ Y^((1:ℝ)/8) →
        ‖KcSqrtLogArcs.primeSum Y d x‖ ≤ K*(Y/log Y)*
          ((KcSqrtLogArcs.psi (Y^d) x a q)^(-θ) + Y^(-(1:ℝ)/8)) := by
  obtain ⟨δ,Cm,hδ,hCm,hm⟩ := rational_mean_decay d hd
  obtain ⟨Ce,hCe,H⟩ := near_unweighted hGRH
  let θ := min δ 1
  let D := 1 + 2*Real.pi*(3:ℝ)^d
  let E := (32*Ce+8)*D
  let B := 2+2*(2:ℝ)^(d-1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨θ,max (Cm*B) E,lt_min hδ zero_lt_one,lt_max_of_lt_right hE,?_⟩
  have hlog := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/8 by norm_num)).bound (c:=1) (by norm_num)
  have hconst := (tendsto_rpow_atTop (show (0:ℝ)<7/8 by norm_num)).eventually_ge_atTop
    (2*(d:ℝ)*(3:ℝ)^(d-1))
  filter_upwards [eventually_ge_atTop (4:ℝ), eventually_ge_atTop (Real.exp 1), hlog, hconst]
    with Y hY hyexp hlog hconst
  intro x a q hq hac hnear
  have hq0 : 0 < q := hq
  have : NeZero q := ⟨hq0.ne'⟩
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0:ℝ) < q := by linarith
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hL : 1 ≤ log Y := (Real.le_log_iff_exp_le hY0).mpr hyexp
  have hL0 : 0 < log Y := by linarith
  rw [Real.norm_eq_abs, abs_of_pos hL0, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hY0 _), one_mul] at hlog
  let u := ⌊Y⌋₊
  let v := ⌊2*Y⌋₊
  let k := v-u
  let β := 2*x-(a:ℝ)/q
  let b := Y^d*|β|
  let ψ := KcSqrtLogArcs.psi (Y^d) x a q
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have heψ : ψ = (q:ℝ)*(1+b) := by
    change (q:ℝ)+Y^d*|(q:ℝ)*(2*x)-a| = (q:ℝ)*(1+Y^d*|2*x-(a:ℝ)/q|)
    rw [show (q:ℝ)*(2*x)-a = (q:ℝ)*(2*x-(a:ℝ)/q) by field_simp, abs_mul, abs_of_pos hqp]
    ring
  have hψ0 : 0 < ψ := by rw [heψ]; positivity
  have hq' : (q:ℝ) ≤ Y^((1:ℝ)/8) := by
    apply le_trans _ hnear
    change _ ≤ ψ
    rw [heψ]
    nlinarith
  have hb' : b ≤ Y^((1:ℝ)/8) := by
    apply le_trans _ hnear
    change _ ≤ ψ
    rw [heψ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hqr) hb]
  have hqY := hq'.trans (show Y^((1:ℝ)/8) ≤ Y from
    (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1:ℝ)/8 ≤ 1)).trans_eq (Real.rpow_one Y))
  have huu := Nat.floor_le hY0.le
  have hul := Nat.lt_floor_add_one Y
  have hvl := Nat.floor_le (show 0 ≤ 2*Y by linarith)
  change (u:ℝ) ≤ Y at huu
  change Y < (u:ℝ)+1 at hul
  change (v:ℝ) ≤ 2*Y at hvl
  have huv : u ≤ v := Nat.floor_mono (by linarith)
  have huk : u+k=v := by dsimp [k]; omega
  have hk : k ≤ u+1 := by
    have h : (v:ℝ) < (2*u+2:ℕ) := by push_cast; linarith
    have h' : v < 2*u+2 := by exact_mod_cast h
    omega
  have hku : (k:ℝ) ≤ 2*Y := (Nat.cast_le.mpr (by omega : k ≤ v)).trans hvl
  have hu : 2 ≤ u := Nat.le_floor (by push_cast; linarith)
  have hqu : q ≤ u := Nat.le_floor hqY
  have hinv : inverseLog u 0 ≤ (log Y)⁻¹ := by
    apply inv_anti₀ hL0
    apply Real.log_le_log hY0
    push_cast
    linarith
  have hv0 : 0 ≤ inverseLog u 0 := by
    apply inv_nonneg.mpr
    apply Real.log_nonneg
    push_cast
    linarith
  have hfactor : 2*(u:ℝ)+2 ≤ 3*Y := by linarith
  have hsize : |β| * d*(2*(u:ℝ)+2)^(d-1) ≤ 1/2 := by
    apply (mul_le_mul_iff_left₀ hY0).mp
    have he : Y^(d-1)*Y = Y^d := by rw [← pow_succ]; congr 1; omega
    calc
      _ ≤ |β| *d*((3*Y)^(d-1))*Y := by gcongr
      _ = (d:ℝ)*3^(d-1)*b := by rw [mul_pow]; dsimp [b]; rw [← he]; ring
      _ ≤ ((Y^((7:ℝ)/8))/2)*Y^((1:ℝ)/8) := by
        apply mul_le_mul _ hb' hb (by positivity)
        linarith
      _ = _ := by rw [div_mul_eq_mul_div, ← Real.rpow_add hY0]; norm_num; ring
  have hmod := model_bound u k d hu hk (by omega) Y β hY (by linarith) hku hinv hsize
  have hsig := H u k q d hu hqu (a:ℤ) β
  have ha' : Int.gcd (a : ℤ) q = 1 := by exact_mod_cast hac
  have hmean := hm q (a:ℤ) ha'
  have htheta := model_decay hCm.le (min_le_left δ 1) (min_le_right δ 1)
    (m:=B*Y/log Y) (by positivity) hb hqr
  have hJ : ‖mean q (rationalFactor q d (a:ℤ))*
      (∑ i ∈ range k, (inverseLog u i : ℂ)*angular u d β i)‖ ≤
      Cm*B*(Y/log Y)*ψ^(-θ) := by
    rw [norm_mul]
    refine (mul_le_mul hmean hmod (norm_nonneg _) (by positivity)).trans ?_
    exact htheta.trans_eq (by rw [heψ]; ring)
  have hbud := grh_budget hY hL hCe hq hqY (show 1 ≤ v by omega) hvl
  have hW : 1+2*Real.pi*|β| * ((u+k+1 : ℕ) : ℝ)^d ≤ D*(1+b) := by
    have ht : ((u+k+1 : ℕ) : ℝ) ≤ 3*Y := by rw [huk]; push_cast; linarith
    have t := pow_le_pow_left₀ (Nat.cast_nonneg _) ht d
    rw [mul_pow] at t
    have HH := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2*Real.pi*|β|)
    dsimp [D,b]
    nlinarith [Real.pi_pos, pow_nonneg (by norm_num : (0:ℝ) ≤ 3) d,
      mul_nonneg (pow_nonneg hY0.le d) (abs_nonneg β),
      mul_nonneg Real.pi_pos.le (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) d)]
  have herr : (q:ℝ)*errorSize Ce q (u+k)*
       (inverseLog u 0*(1+2*Real.pi*|β| * ((u+k+1 : ℕ) : ℝ)^d)) ≤ E*(Y/log Y)*Y^(-(1:ℝ)/8) := by
    rw [huk]
    have hw' := mul_le_mul hinv hW (by positivity) (inv_nonneg.mpr hL0.le)
    rw [huk] at hw'
    calc
      _ ≤ ((q:ℝ)*((32*Ce+8)*sqrt Y*(log Y)^2))*((log Y)⁻¹*(D*(1+b))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hbud hqp.le) hw' (by positivity) (by positivity)
      _ = E*(sqrt Y*(log Y)^2)*ψ/log Y := by dsimp [E]; rw [heψ]; ring
      _ ≤ E*(sqrt Y*(Y^((1:ℝ)/8))^2)*Y^((1:ℝ)/8)/log Y := by gcongr
      _ = E*(Y/log Y)*Y^(-(1:ℝ)/8) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Y^((1:ℝ)/8)) 2, ← Real.rpow_mul hY0.le]
        rw [show E*(Y^(1/(2:ℝ))*Y^((1/8:ℝ)*(2:ℕ)))*Y^(1/(8:ℝ))/log Y =
            E*((Y^(1/(2:ℝ))*Y^((1/8:ℝ)*(2:ℕ)))*Y^(1/(8:ℝ)))/log Y by ring]
        rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]
        rw [show (1:ℝ)/2 + (1/8)*(2:ℕ)+1/8 = 1+(-(1:ℝ)/8) by norm_num]
        rw [Real.rpow_add hY0, Real.rpow_one]; ring
  have eq : (a:ℤ)/ (q:ℝ) + β = 2*x := by dsimp [β]; push_cast; ring
  rw [eq] at hsig
  rw [floor_signal hY0.le]
  change ‖unweighted u k d (2*x)‖ ≤ max (Cm*B) E*(Y/log Y)*(ψ^(-θ) + Y^(-(1:ℝ)/8))
  refine (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add hJ (hsig.trans herr)).trans ?_)
  calc
    _ ≤ max (Cm*B) E*(Y/log Y)*ψ^(-θ) +
        max (Cm*B) E*(Y/log Y)*Y^(-(1:ℝ)/8) := by gcongr <;> apply_rules [le_max_left,le_max_right]
    _ = _ := by ring

end KcCriticalNear
