import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertGrowth

/-! Dyadic splitting of an initial interval in the integer frequency and
comparison of quartic windows of comparable width. -/
namespace RivatSargos2001
open Finset MeasureTheory
noncomputable section

theorem rs_widen_weighted (S : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    {L W : ℝ} (hL : 0 < L) (hW : 0 < W) (q : ℕ) (hq : W ≤ q*L) :
    (∫ y : ℝ in -W..W, rsProfile S a y) ≤ 8*(q:ℝ)*rsWideMoment S L := by
  let b := fun j : ℕ => -((q:ℝ)*L)+(j:ℝ)*(2*L)
  let F := rsProfile S a
  have hi := intervalIntegral.sum_integral_adjacent_intervals (n := q) (a := b)
    (fun j _ => (rs_profile_continuous S a).intervalIntegrable (μ := volume) (b j) (b (j+1)))
  have h0 : b 0 = -((q:ℝ)*L) := by simp [b]
  have hq' : b q = (q:ℝ)*L := by dsimp [b]; ring
  rw [h0,hq'] at hi
  calc
    _ ≤ ∫ y : ℝ in -((q:ℝ)*L)..(q:ℝ)*L, F y :=
      intervalIntegral.integral_mono_interval (by linarith) (neg_le_self hW.le) hq
        (Filter.Eventually.of_forall (rs_profile_nonneg S a)) ((rs_profile_continuous S a).intervalIntegrable _ _)
    _ = _ := hi.symm
    _ ≤ ∑ _j ∈ range q, (8*rsWideMoment S L) := by
      apply sum_le_sum
      intro j _
      rw [show b (j+1)=b j+2*L by dsimp [b]; push_cast; ring]
      exact rs_translated_fixed_sixth S a ha hL (b j)
    _ = _ := by simp [nsmul_eq_mul]; ring

def rsLayer : ℕ → Finset ℕ
  | 0 => range 2
  | j+1 => Ioc (2^j) (2^(j+1))

theorem rs_layer_band (j : ℕ) : rsLayer (j+1) = rsBand ((2^j:ℕ):ℝ) := by
  unfold rsLayer rsBand
  have h : (2:ℝ)*((2^j:ℕ):ℝ) = ((2^(j+1):ℕ):ℝ) := by push_cast; ring
  rw [h,Nat.floor_natCast,Nat.floor_natCast]

private theorem rs_layer_sum (f : ℕ → ℂ) (K : ℕ) :
    ∑ n ∈ range (2^K+1), f n = ∑ j ∈ range (K+1), ∑ n ∈ rsLayer j, f n := by
  induction K with
  | zero => simp [rsLayer]
  | succ K ih =>
    rw [show K+1+1=(K+1)+1 from rfl, sum_range_succ (f := fun j => ∑ n ∈ rsLayer j, f n),
      ← ih]
    have he : range (2^(K+1)+1) = range (2^K+1) ∪ rsLayer (K+1) := by
      ext n
      simp only [rsLayer,mem_union,mem_range,mem_Ioc,pow_succ]
      omega
    have hd : Disjoint (range (2^K+1)) (rsLayer (K+1)) := by
      apply disjoint_left.mpr
      intro n h1 h2
      have h := mem_range.mp h1
      have h' := (mem_Ioc.mp h2).1
      omega
    rw [he,sum_union hd]

/-- On the full initial interval through 2^K, the sixth moment is bounded
by the sum of the moments of its dyadic pieces with one fifth power of the
number of levels. Coefficients can vanish to select any smaller interval. -/
theorem rs_full_to_layers (K : ℕ) (a : ℕ → ℂ) {L : ℝ} (hL : 0 < L) :
    (∫ y : ℝ in -L..L, rsProfile (range (2^K+1)) a y) ≤
      ((K+1:ℕ):ℝ)^5*∑ j ∈ range (K+1), ∫ y : ℝ in -L..L, rsProfile (rsLayer j) a y := by
  let w := fun x y n => a n*typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*y)
  let W := fun j x y => ‖∑ n ∈ rsLayer j, w x y n‖^6
  have hcont (j : ℕ) (y : ℝ) : Continuous (fun x => W j x y) := by dsimp [W,w,typeIPhase]; fun_prop
  have hinner (y : ℝ) : rsProfile (range (2^K+1)) a y ≤ ((K+1:ℕ):ℝ)^5*∑ j ∈ range (K+1), rsProfile (rsLayer j) a y := by
    have hp (x : ℝ) : ‖∑ n ∈ range (2^K+1), w x y n‖^6 ≤
        ((K+1:ℕ):ℝ)^5*∑ j ∈ range (K+1), W j x y := by
      rw [rs_layer_sum]
      have hh := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
        (f := fun j => ‖∑ n ∈ rsLayer j, w x y n‖) (range (K+1))
        (by norm_num : (1:ℝ) ≤ (6:ℝ)) (fun _ _ => norm_nonneg _)
      norm_num only [show (6:ℝ)-1=5 by norm_num,Real.rpow_ofNat,card_range] at hh
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 6).trans hh
    have h1 : Continuous (fun x => ‖∑ n ∈ range (2^K+1), w x y n‖^6) := by dsimp [w,typeIPhase]; fun_prop
    have h2 : Continuous (fun x => ((K+1:ℕ):ℝ)^5*∑ j ∈ range (K+1), W j x y) :=
      continuous_const.mul (continuous_finsetSum (range (K+1)) (fun j _ => hcont j y))
    have hh := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
      (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _) (fun x _ => hp x)
    change (∫ x : ℝ in 0..1, ‖∑ n ∈ range (2^K+1), w x y n‖^6) ≤ _
    refine hh.trans_eq ?_
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum
      (fun j _ => (hcont j y).intervalIntegrable _ _)]
    rfl
  have hh := intervalIntegral.integral_mono_on (μ := volume) (neg_le_self hL.le)
    ((rs_profile_continuous (range (2^K+1)) a).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_finsetSum (range (K+1)) (fun j _ => rs_profile_continuous (rsLayer j) a))).intervalIntegrable _ _)
    (fun y _ => hinner y)
  refine hh.trans_eq ?_
  change (∫ y : ℝ in -L..L, ((K+1:ℕ):ℝ)^5*∑ j ∈ range (K+1), rsProfile (rsLayer j) a y) = _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum
    (fun j _ => (rs_profile_continuous (rsLayer j) a).intervalIntegrable _ _)]

end
end RivatSargos2001

/-! Passage from dyadic supports to initial intervals of integer frequencies. -/
namespace RivatSargos2001
open Finset MeasureTheory
noncomputable section

theorem rs_wide_subset (S T : Finset ℕ) (hST : S ⊆ T) {L : ℝ} (hL : 0 < L) :
    rsWideMoment S L ≤ 8*rsWideMoment T L := by
  have h := rs_disjoint_translated_sixth ({()}:Finset Unit) (fun _ => S) T
    (fun _ _ => hST) (by intro i _ j _ hij; exact (hij (Subsingleton.elim i j)).elim)
    (fun _ => 1) (fun _ _ => by simp) hL (-L)
  simpa only [sum_singleton,show -L+2*L=L by ring,rsWideMoment] using h

private theorem rs_first_layer {L : ℝ} (hL : 0 < L) : rsWideMoment (rsLayer 0) L ≤ 128*L := by
  let S := rsLayer 0
  have hcard : (S.card:ℝ) = 2 := by norm_num [S,rsLayer]
  have hpt (x y : ℝ) :
      ‖∑ n ∈ S, (1:ℂ)*typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*y)‖^6 ≤ (2:ℝ)^6 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    have hh (n : ℕ) : ‖(1:ℂ)*typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*y)‖ = 1 := by
      rw [one_mul]; exact Complex.norm_exp_ofReal_mul_I _
    simpa only [hh,sum_const,nsmul_eq_mul,mul_one] using hcard.le
  have hp (y : ℝ) : rsProfile S (fun _ => 1) y ≤ (2:ℝ)^6 := by
    have hc : Continuous (fun x : ℝ => ‖∑ n ∈ S, (1:ℂ)*typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*y)‖^6) := by
      unfold typeIPhase; fun_prop
    have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
      (hc.intervalIntegrable _ _) intervalIntegrable_const (fun x _ => hpt x y)
    simpa only [rsProfile,intervalIntegral.integral_const,sub_zero,one_smul] using h
  have h := intervalIntegral.integral_mono_on (μ := volume) (neg_le_self hL.le)
    ((rs_profile_continuous S (fun _ => 1)).intervalIntegrable _ _) intervalIntegrable_const (fun y _ => hp y)
  refine h.trans_eq ?_
  simp only [intervalIntegral.integral_const,smul_eq_mul]
  ring

private theorem rs_initial_depth (H : ℕ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, 2*H+1 ≤ 2^K ∧ ((2^K:ℕ):ℝ) ≤ 6*(H:ℝ) ∧
      ((K+1:ℕ):ℝ)^6 ≤ ((6/η)^6 * (12:ℝ)^η/(Real.log 2)^6)*(H:ℝ)^η := by
  let K := Nat.log 2 (2*H+1)+1
  have hlo := Nat.lt_pow_succ_log_self (by norm_num : 1<2) (2*H+1)
  have hhi := Nat.pow_log_le_self 2 (show 2*H+1≠0 by omega)
  have hhi' : 2^K ≤ 6*H := by dsimp [K]; rw [pow_succ]; omega
  have he : 2^(K+1) ≤ 12*H := by rw [pow_succ]; omega
  refine ⟨K,hlo.le,by exact_mod_cast hhi',?_⟩
  have hr : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^(K+1))
    (show (2:ℝ)^(K+1) ≤ 12*(H:ℝ) by exact_mod_cast he)
  rw [Real.log_pow] at hl
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ ((K+1:ℕ):ℝ)*Real.log 2) hl 6
  have hp' := hp.trans (rs_log_sixth_absorb hη (show 1 ≤ 12*(H:ℝ) by linarith))
  rw [mul_pow,Real.mul_rpow (by norm_num) (by positivity)] at hp'
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0<(Real.log 2)^6)]
  linarith

private theorem rs_band_window_scale {η C₀ H M L V : ℝ} (hη : 0 < η) (hC : 0 < C₀)
    (hH : 1 ≤ H) (hM : 1 ≤ M) (hMH : M ≤ 6*H) (hL : 0 < L) (hW : L ≤ C₀/H^3)
    (hV : 0 < V) (hI : rsI M ≤ V*M^η) :
    rsWideMoment (rsBand M) L ≤ (8*(⌈216*C₀⌉₊:ℝ)*V*(6:ℝ)^η)*H^η := by
  let q := ⌈216*C₀⌉₊
  have hpH : 0 < H := by linarith
  have hpM : 0 < M := by linarith
  have hL' := (le_div_iff₀ (by positivity : 0<H^3)).mp hW
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpM.le hMH 3) hL.le
  have hq : L ≤ (q:ℝ)*(1/M^3) := by
    rw [mul_one_div,le_div_iff₀ (by positivity : 0<M^3)]
    apply le_trans _ (Nat.le_ceil (216*C₀))
    nlinarith only [hp,hL']
  have h := rs_widen_weighted (rsBand M) (fun _ => 1) (fun _ _ => by simp)
    (by positivity : 0 < 1/M^3) hL q hq
  have hpow := Real.rpow_le_rpow hpM.le hMH hη.le
  rw [Real.mul_rpow (by norm_num) hpH.le] at hpow
  calc
    _ ≤ 8*(q:ℝ)*rsI M := h
    _ ≤ 8*(q:ℝ)*(V*((6:ℝ)^η*H^η)) := mul_le_mul_of_nonneg_left (hI.trans (mul_le_mul_of_nonneg_left hpow hV.le)) (by positivity)
    _ = _ := by dsimp [q]; ring

theorem rs_initial_window_of_powers (hpow : ∀ η : ℝ, 0 < η → rsPowerBound η)
    (ε C₀ : ℝ) (hε : 0 < ε) (hC : 0 < C₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ℕ} {L : ℝ}, 1 ≤ H → 0 < L → L ≤ C₀/(H:ℝ)^3 →
      rsWideMoment (range (2*H+2)) L ≤ B*(H:ℝ)^ε := by
  let η := ε/2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨V,hV,hI⟩ := hpow η hη
  let P := 128*C₀ + 8*(⌈216*C₀⌉₊:ℝ)*V*(6:ℝ)^η
  let A := (6/η)^6 * (12:ℝ)^η/(Real.log 2)^6
  have hP : 0 < P := by dsimp [P]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨8*A*P,by positivity,?_⟩
  intro H L hH hL hW
  have hHr : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hHp : 0 < (H:ℝ) := by linarith
  have hpowH := Real.one_le_rpow hHr hη.le
  obtain ⟨K,hlow,hhigh,hK⟩ := rs_initial_depth H hH hη
  have hsub : range (2*H+2) ⊆ range (2^K+1) := by
    intro n hn; exact mem_range.mpr (by have := mem_range.mp hn; omega)
  have hP' : ∀ j ∈ range (K+1), rsWideMoment (rsLayer j) L ≤ P*(H:ℝ)^η := by
    intro j hj
    cases j with
    | zero =>
      have hL' : L ≤ C₀ := hW.trans (div_le_self hC.le (one_le_pow₀ hHr))
      have h1 : 128*C₀ ≤ P := by dsimp [P]; exact le_add_of_nonneg_right (by positivity)
      exact (rs_first_layer hL).trans ((by linarith : 128*L ≤ P).trans (le_mul_of_one_le_right hP.le hpowH))
    | succ j =>
      have hje : j ≤ K := by have := mem_range.mp hj; omega
      let M : ℝ := ((2^j:ℕ):ℝ)
      have hM : 1 ≤ M := by dsimp [M]; exact_mod_cast (Nat.one_le_two_pow (n := j))
      have hMK : M ≤ 6*(H:ℝ) := le_trans (by
        dsimp [M]; exact_mod_cast (pow_le_pow_right₀ (by norm_num: 1≤(2:ℕ)) hje)) hhigh
      rw [rs_layer_band]
      have hh := rs_band_window_scale hη hC hHr hM hMK hL hW hV (hI hM)
      apply hh.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [P]
      linarith
  have hsum := sum_le_sum hP'
  have hs : (∑ j ∈ range (K+1), rsWideMoment (rsLayer j) L) ≤ ((K+1:ℕ):ℝ)*(P*(H:ℝ)^η) := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using hsum
  have hfull := rs_full_to_layers K (fun _ => 1) hL
  calc
    _ ≤ 8*rsWideMoment (range (2^K+1)) L := rs_wide_subset _ _ hsub hL
    _ ≤ 8*(((K+1:ℕ):ℝ)^5*(((K+1:ℕ):ℝ)*(P*(H:ℝ)^η))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact hfull.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    _ = 8*(((K+1:ℕ):ℝ)^6)*(P*(H:ℝ)^η) := by ring
    _ ≤ 8*(A*(H:ℝ)^η)*(P*(H:ℝ)^η) := by gcongr
    _ = (8*A*P)*(H:ℝ)^ε := by
      rw [show ε=η+η by dsimp [η]; ring,Real.rpow_add hHp]; ring

/-- Maximum over every possible endpoint of an initial segment of frequencies through 2H+1. -/
def rsInitialMax (H : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) (p : ℝ × ℝ) :=
  (range (2*H+3)).sup' (nonempty_range_iff.mpr (by omega))
    (fun q => ‖rsPrefix S (rsWave a p) q‖^6)

theorem rs_initial_max_of_powers (hpow : ∀ η : ℝ, 0 < η → rsPowerBound η)
    (ε C₀ : ℝ) (hε : 0 < ε) (hC : 0 < C₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ℕ} {L : ℝ}, 1 ≤ H → 0 < L → L ≤ C₀/(H:ℝ)^3 →
      ∀ (S : Finset ℕ), S ⊆ range (2*H+2) → ∀ (a : ℕ → ℂ), (∀ n ∈ S, ‖a n‖ ≤ 1) →
      ∀ t : ℝ, (∫ y : ℝ in t..t+2*L, ∫ x : ℝ in 0..1, rsInitialMax H S a (y,x)) ≤ B*(H:ℝ)^ε := by
  let η := ε/2
  have hη : 0 < η := by dsimp [η]; positivity
  let A := (6/η)^6 * (12:ℝ)^η/(Real.log 2)^6
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨V,hV,hI⟩ := rs_initial_window_of_powers hpow η C₀ hη hC
  refine ⟨64*A*V,by positivity,?_⟩
  intro H L hH hL hW S hS a ha t
  have hpH : 0 < (H:ℝ) := by exact_mod_cast (show 0<H by omega)
  obtain ⟨K,hK,_,hA'⟩ := rs_initial_depth H hH hη
  have hlow : 2*H+2 < 2^(K+1) := by rw [pow_succ]; omega
  have hc : Continuous (rsInitialMax H S a) := by
    unfold rsInitialMax
    apply Continuous.finset_sup'_apply
    intro q _
    unfold rsPrefix rsWave typeIPhase
    fun_prop
  have hm := rs_max_sixth_continuous S a (K+1)
  have hpc {p : ℝ × ℝ} : rsInitialMax H S a p ≤ rsMaxSixth S a (K+1) p := by
    apply Finset.sup'_le
    intro q hq
    apply Finset.le_sup' (f := fun q => ‖rsPrefix S (rsWave a p) q‖^6)
    exact mem_range.mpr (by have := mem_range.mp hq; omega)
  have ht : t ≤ t+2*L := by linarith
  have hF := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun y x => rsInitialMax H S a (y,x)) hc 0 1
  have hG := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun y x => rsMaxSixth S a (K+1) (y,x)) hm 0 1
  have hle := intervalIntegral.integral_mono_on (μ := volume) ht (hF.intervalIntegrable _ _)
    (hG.intervalIntegrable _ _) (fun y _ => intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ)≤1)
      ((hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) ((hm.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) (fun _ _ => hpc))
  have hloc := rs_local_max_sixth S a ha (K+1) hL t
  have hwide := (rs_wide_subset S _ hS hL).trans (mul_le_mul_of_nonneg_left (hI hH hL hW) (by norm_num))
  calc
    _ ≤ 8*((K+1:ℕ):ℝ)^6*rsWideMoment S L := hle.trans hloc
    _ ≤ 8*(A*(H:ℝ)^η)*(8*(V*(H:ℝ)^η)) := by
      apply mul_le_mul _ hwide (by
        apply intervalIntegral.integral_nonneg (neg_le_self hL.le)
        exact fun y _ => rs_profile_nonneg _ _ y) (by positivity)
      exact mul_le_mul_of_nonneg_left hA' (by norm_num)
    _ = (64*A*V)*(H:ℝ)^ε := by
      rw [show ε=η+η by dsimp [η]; ring,Real.rpow_add hpH]; ring

end
end RivatSargos2001
