import Conjectures.TriangleLogSaving.Q03.CutSolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace StepVariance
open CutAvg MeasureTheory Finset
open AnalyticNumberTheory.RiemannZeta
open scoped ComplexConjugate
noncomputable section

def rootPh (d x : ℝ) := e (d * Real.log x)
def mellin (Z : ZetaZeroEnumeration) (s : Finset ℕ) (b : ℕ → ℂ) (x : ℝ) :=
  ∑ n ∈ s, b n * rootPh (Z.zero n).im x

theorem pos_int {f : ℝ → ℂ} (hf : ∀ t : ℝ, 0 < t → ContinuousAt f t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact fun t ht => (hf t ((lt_min ha hb).trans_le ht.1)).continuousWithinAt

theorem sq_int {f : ℝ → ℂ} (hf : ∀ t : ℝ, 0 < t → ContinuousAt f t)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t => ‖f t‖^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact fun t ht => ((hf t ((lt_min ha hb).trans_le ht.1)).norm.pow 2).continuousWithinAt

theorem ph_cont (d t : ℝ) (ht : 0 < t) : ContinuousAt (rootPh d) t := by
  unfold rootPh e
  fun_prop (disch := positivity)

theorem mel_cont (Z : ZetaZeroEnumeration) (s : Finset ℕ) (b : ℕ → ℂ) (t : ℝ)
    (ht : 0 < t) : ContinuousAt (mellin Z s b) t := by
  unfold mellin rootPh e
  fun_prop (disch := positivity)

theorem ph_mul (d : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    rootPh d (x*y) = rootPh d x * rootPh d y := by
  unfold rootPh e
  rw [Real.log_mul hx.ne' hy.ne',← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem ph_cross (d w t : ℝ) : rootPh d t * conj (rootPh w t) = rootPh (d-w) t := by
  unfold rootPh e
  rw [←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,←Complex.exp_add]
  push_cast
  congr 1
  ring

theorem ph_pow (d : ℝ) {x : ℝ} (hx : 0 < x) :
    rootPh d x = (x:ℂ)^(Complex.I*d) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),←Complex.ofReal_log hx.le]
  unfold rootPh e
  push_cast
  congr 1
  ring

def J (a b d : ℝ) := ∫ x in a..b, rootPh d x

theorem int_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℝ) :
    ‖J a b d‖ ≤ (a+b)/‖Complex.I*d+1‖ := by
  have h : J a b d = ∫ x in a..b, (x:ℂ)^(Complex.I*d) := by
    apply intervalIntegral.integral_congr
    exact fun x hx => ph_pow d ((lt_min ha hb).trans_le hx.1)
  have hr : (Complex.I*d).re = 0 := by simp [Complex.mul_re]
  rw [h,integral_cpow (Or.inl (by rw [hr];norm_num)),norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hb,Complex.norm_cpow_eq_rpow_re_of_pos ha,
    Complex.add_re,hr,Complex.one_re,zero_add,Real.rpow_one,Real.rpow_one,add_comm]

theorem integral_product {M : ℝ} (hM : 0 < M) (w v : ℂ) :
    ‖J 1 2 (w.im-v.im) * J (M/2) (4*M) (w.im-v.im)‖ ≤ 14*M*gap w v := by
  let d := w.im-v.im
  have hd : ‖Complex.I*d+1‖ * ‖Complex.I*d+1‖ = 1+d^2 := by
    rw [←pow_two,Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.mul_re,
      Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [norm_mul]
  apply (mul_le_mul (int_bound zero_lt_one (by norm_num : (0:ℝ)<2) d)
    (int_bound (by positivity : 0 < M/2) (by positivity : 0 < 4*M) d)
    (norm_nonneg _) (by positivity)).trans
  rw [div_mul_div_comm,hd,gap,mul_one_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem int_sum {s : Finset ℕ} {a b : ℝ} {f : ℕ → ℝ → ℂ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  rw [show (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, f i by funext t;rw [Finset.sum_apply]]
  exact IntervalIntegrable.sum s hf

theorem mel_expand (Z : ZetaZeroEnumeration) (s : Finset ℕ) (b : ℕ → ℂ)
    {u : ℝ} (hu : 0 < u) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((∫ t in x..y, ‖mellin Z s b (u*t)‖^2:ℝ):ℂ) =
    ∑ i ∈ s, ∑ j ∈ s, b i * conj (b j) * rootPh ((Z.zero i).im-(Z.zero j).im) u *
      J x y ((Z.zero i).im-(Z.zero j).im) := by
  let f := fun i j t => b i * conj (b j) * rootPh ((Z.zero i).im-(Z.zero j).im) u *
    rootPh ((Z.zero i).im-(Z.zero j).im) t
  have hf (i j : ℕ) : IntervalIntegrable (f i j) volume x y :=
    (pos_int (ph_cont _) hx hy).const_mul _
  have he {t : ℝ} (ht : 0 < t) :
      ((‖mellin Z s b (u*t)‖^2:ℝ):ℂ) = ∑ i ∈ s, ∑ j ∈ s, f i j t := by
    rw [Complex.ofReal_pow,←Complex.mul_conj',mellin,map_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold f
    rw [map_mul,mul_mul_mul_comm,ph_cross,ph_mul _ hu ht]
    ring
  rw [←intervalIntegral.integral_ofReal]
  calc
    _ = ∫ t in x..y, ∑ i ∈ s, ∑ j ∈ s, f i j t :=
      intervalIntegral.integral_congr (fun _ ht => he ((lt_min hx hy).trans_le ht.1))
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (s:=s) (f:=fun i t => ∑ j ∈ s, f i j t)
        (fun i _ => int_sum (fun j _ => hf i j))]
      apply sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum (fun j _ => hf i j)]
      exact sum_congr rfl (fun j _ => intervalIntegral.integral_const_mul _ _)

end
end StepVariance

namespace StepVariance
open CutAvg MeasureTheory Finset
open AnalyticNumberTheory.RiemannZeta
open scoped ComplexConjugate
noncomputable section

def dilate (Z : ZetaZeroEnumeration) (s : Finset ℕ) (b : ℕ → ℂ) (M u : ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, b i * conj (b j) * rootPh ((Z.zero i).im-(Z.zero j).im) u *
      J (M/2) (4*M) ((Z.zero i).im-(Z.zero j).im)

theorem dilate_int (Z : ZetaZeroEnumeration) (s : Finset ℕ) (b : ℕ → ℂ) (M : ℝ) :
    IntervalIntegrable (dilate Z s b M) volume 1 2 := by
  apply int_sum
  intro i _
  apply int_sum
  intro j _
  exact ((pos_int (ph_cont _) (by norm_num) (by norm_num)).const_mul _).mul_const _

theorem dilate_eval (Z : ZetaZeroEnumeration) (s : Finset ℕ) (b : ℕ → ℂ) (M : ℝ) :
    (∫ u in (1:ℝ)..2, dilate Z s b M u) =
    ∑ i ∈ s, ∑ j ∈ s, (b i * conj (b j)) *
      (J 1 2 ((Z.zero i).im-(Z.zero j).im) * J (M/2) (4*M) ((Z.zero i).im-(Z.zero j).im)) := by
  let f := fun i j u => b i * conj (b j) * rootPh ((Z.zero i).im-(Z.zero j).im) u *
      J (M/2) (4*M) ((Z.zero i).im-(Z.zero j).im)
  have hf (i j : ℕ) : IntervalIntegrable (f i j) volume 1 2 :=
    ((pos_int (ph_cont _) (by norm_num) (by norm_num)).const_mul _).mul_const _
  change (∫ u in (1:ℝ)..2, ∑ i ∈ s, ∑ j ∈ s, f i j u) = _
  rw [intervalIntegral.integral_finsetSum (s:=s) (f:=fun i t => ∑ j ∈ s, f i j t)
    (fun i _ => int_sum (fun j _ => hf i j))]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => hf i j)]
  apply sum_congr rfl
  intro j _
  unfold f
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,mul_assoc]
  rfl

theorem dilate_low (Z : ZetaZeroEnumeration) (s : Finset ℕ) (b : ℕ → ℂ)
    {M : ℝ} (hM : 0 < M) :
    (∫ t in M..4*M, ‖mellin Z s b t‖^2) ≤
      2*‖∫ u in (1:ℝ)..2, dilate Z s b M u‖ := by
  let f := fun t => ‖mellin Z s b t‖^2
  let D := dilate Z s b M
  have hi := dilate_int Z s b M
  have he (u : ℝ) (hu : 0 < u) :
      (↑(∫ t in M/2..4*M, f (u*t)):ℂ) = D u :=
    mel_expand Z s b hu (by positivity) (by positivity)
  have ho (u : ℝ) (hu : 0 < u) : ‖D u‖ = ∫ t in M/2..4*M, f (u*t) := by
    rw [←he u hu,Complex.norm_real,Real.norm_of_nonneg]
    exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have h₁ (u : ℝ) (hu : u ∈ Set.Icc (1:ℝ) 2) :
      (∫ t in M..4*M, f t) ≤ 2*‖D u‖ := by
    have hp : 0 < u := zero_lt_one.trans_le hu.1
    have hsub := intervalIntegral.integral_mono_interval
      (show u*(M/2) ≤ M by nlinarith [hu.2]) (by linarith : M ≤ 4*M)
      (show 4*M ≤ u*(4*M) by nlinarith [hu.1])
      (Filter.Eventually.of_forall (fun t => sq_nonneg (‖mellin Z s b t‖)))
      (sq_int (mel_cont Z s b) (by positivity) (by positivity))
    rw [ho u hp,intervalIntegral.integral_comp_mul_left f hp.ne',smul_eq_mul,←mul_assoc]
    apply hsub.trans
    apply le_mul_of_one_le_left
    · exact intervalIntegral.integral_nonneg (by nlinarith) (fun _ _ => sq_nonneg _)
    · rw [←div_eq_mul_inv,le_div_iff₀ hp,one_mul]
      exact hu.2
  have h₂ := intervalIntegral.integral_mono_on (show (1:ℝ) ≤ 2 by norm_num)
    (intervalIntegrable_const (c:=∫ t in M..4*M, f t)) (hi.norm.const_mul 2) h₁
  have eq : (↑(∫ u in (1:ℝ)..2, ‖D u‖):ℂ) = ∫ u in (1:ℝ)..2, D u := by
    rw [←intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro u hu
    have hp : 0 < u := (show 0 < min (1:ℝ) 2 by norm_num).trans_le hu.1
    change (↑‖D u‖:ℂ) = D u
    rw [ho u hp,he u hp]
  have hn := congrArg norm eq
  rw [Complex.norm_real,Real.norm_of_nonneg (intervalIntegral.integral_nonneg
    (by norm_num : (1:ℝ) ≤ 2) (fun _ _ => norm_nonneg _))] at hn
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at h₂
  norm_num at h₂
  exact h₂.trans_eq (congrArg (fun t : ℝ => 2*t) hn)

theorem dilate_upper (Z : ZetaZeroEnumeration) (s : Finset ℕ) (b : ℕ → ℂ)
    {M : ℝ} (hM : 0 < M) :
    ‖∫ u in (1:ℝ)..2, dilate Z s b M u‖ ≤
    14*M*(∑ i ∈ s, ∑ j ∈ s, (‖b i‖*‖b j‖)*gap (Z.zero i) (Z.zero j)) := by
  rw [dilate_eval,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul,norm_mul,Complex.norm_conj]
  apply (mul_le_mul_of_nonneg_left (integral_product hM (Z.zero i) (Z.zero j))
    (by positivity : 0 ≤ ‖b i‖*‖b j‖)).trans_eq
  ring

def massLog (w : ℂ) := Real.log (|w.im|+2)
def energyB (Z : ZetaZeroEnumeration) (s : Finset ℕ) (b : ℕ → ℂ) :=
  ∑ i ∈ s, ‖b i‖^2 * massLog (Z.zero i)

theorem zero_mean (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (b : ℕ → ℂ) (M : ℝ), 0 < M →
      (∫ t in M..4*M, ‖mellin Z s b t‖^2) ≤ C*M*energyB Z s b := by
  obtain ⟨A,hA,h⟩ := tsum_hadamard_zeros_inv_one_add_sq_le
    Z.mem_strip Z.count_fiber Z.finite_norm_le
  refine ⟨56*A,by positivity,fun s b M hM => ?_⟩
  let g := fun i j => gap (Z.zero i) (Z.zero j)
  have he (i : ℕ) : (∑ j ∈ s, ‖b i‖^2 * g i j) ≤
      A*(‖b i‖^2 * massLog (Z.zero i)) := by
    rw [←mul_sum]
    have hb := h (Z.zero i).im
    exact (mul_le_mul_of_nonneg_left ((hb.1.sum_le_tsum s (fun _ _ => by positivity)).trans
      hb.2) (sq_nonneg _)).trans_eq (by unfold massLog;ring)
  have hf : (∑ i ∈ s, ∑ j ∈ s, ‖b i‖^2 * g i j) ≤ A*energyB Z s b := by
    rw [energyB,mul_sum]
    exact sum_le_sum (fun i _ => he i)
  have hg : (∑ i ∈ s, ∑ j ∈ s, ‖b j‖^2 * g j i) ≤ A*energyB Z s b := by
    rw [sum_comm]
    exact hf
  have hh : (∑ i ∈ s, ∑ j ∈ s, ‖b i‖*‖b j‖ * g i j) ≤
      A*energyB Z s b + A*energyB Z s b := by
    apply le_trans _ (add_le_add hf hg)
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hs : g j i = g i j := by unfold g gap;rw [sub_sq_comm (Z.zero j).im]
    rw [hs,←add_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold g gap; positivity)
    nlinarith [sq_nonneg (‖b i‖-‖b j‖)]
  apply (dilate_low Z s b hM).trans
  apply (mul_le_mul_of_nonneg_left (dilate_upper Z s b hM) (by norm_num : (0:ℝ) ≤ 2)).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 14*M)) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

end
end StepVariance

namespace StepVariance
open CutAvg Finset AnalyticNumberTheory.RiemannZeta
noncomputable section

def ell (x : ℝ) := Real.log (4*x)
def unitCoef (_ : ℕ) : ℂ := 1
def invCoef (Z : ZetaZeroEnumeration) (n : ℕ) := (Z.zero n)⁻¹

theorem ell_one {T : ℝ} (hT : 1 ≤ T) : 1 ≤ ell T := by
  apply (show 1 ≤ Real.log 4 by linarith [Real.log_four_eq,Real.log_two_gt_d9]).trans
  exact Real.log_le_log (by norm_num) (by linarith)

theorem ell_pos {T : ℝ} (hT : 1 ≤ T) : 0 < ell T := zero_lt_one.trans_le (ell_one hT)

theorem mass_pos (w : ℂ) : 0 < massLog w := Real.log_pos (by linarith [abs_nonneg w.im])

theorem low_card (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset ℕ,
      (∀ n ∈ s, |(Z.zero n).im| ≤ T) → (s.card:ℝ) ≤ C*T*ell T := by
  obtain ⟨C,hC,h⟩ := tsum_hadamard_zeros_inv_one_add_sq_le
    Z.mem_strip Z.count_fiber Z.finite_norm_le
  refine ⟨8*C,by positivity,fun T hT s hs => ?_⟩
  let b := fun n => zeroBucket (Z.zero n).im
  let v := range (⌊T⌋₊+1)
  have hm : ∀ n ∈ s, b n ∈ v := fun n hn =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hs n hn)))
  have hb (k : ℕ) (hk : k ∈ v) : (∑ n ∈ s.filter (fun n => b n=k), (1:ℝ)) ≤ 4*C*ell T := by
    let u := s.filter (fun n => b n=k)
    have h₁ := ((h k).1.sum_le_tsum u (fun _ _ => by positivity)).trans (h k).2
    have h₂ := ((h (-(k:ℝ))).1.sum_le_tsum u (fun _ _ => by positivity)).trans (h (-(k:ℝ))).2
    rw [abs_of_nonneg (by positivity : 0 ≤ (k:ℝ))] at h₁
    rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ))] at h₂
    have hl : Real.log (k+2:ℝ) ≤ ell T := by
      have h₀ : (k:ℝ) ≤ T := (Nat.cast_le.mpr (Nat.le_of_lt_succ
        (mem_range.mp hk))).trans (Nat.floor_le (by linarith : 0 ≤ T))
      exact Real.log_le_log (by positivity) (by linarith)
    have he : (∑ n ∈ u, (1:ℝ)) ≤
        ∑ n ∈ u, 2*(lorentz (k:ℝ) (Z.zero n).im + lorentz (-(k:ℝ)) (Z.zero n).im) := by
      apply sum_le_sum
      intro n hn
      have hx := bucket_lorentz (Z.zero n).im
      rw [show zeroBucket (Z.zero n).im = k from (mem_filter.mp hn).2] at hx
      linarith
    rw [←mul_sum,sum_add_distrib] at he
    apply he.trans
    unfold lorentz
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hl hC.le]
  have hd : (v.card:ℝ) ≤ 2*T := by
    rw [show v.card = ⌊T⌋₊+1 by simp [v],Nat.cast_add_one]
    linarith [Nat.floor_le (by linarith : 0 ≤ T)]
  have hp := ell_pos hT
  calc
    (s.card:ℝ) = ∑ _ ∈ s, (1:ℝ) := by simp
    _ = ∑ k ∈ v, ∑ n ∈ s.filter (fun n => b n=k), (1:ℝ) := by
      rw [sum_fiberwise_of_maps_to hm]
    _ ≤ ∑ _ ∈ v, 4*C*ell T := sum_le_sum hb
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 4*C*ell T)).trans_eq (by ring)

theorem low_energy (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset ℕ,
      (∀ n ∈ s, |(Z.zero n).im| ≤ T) → energyB Z s unitCoef ≤ C*T*(ell T)^2 := by
  obtain ⟨C,hC,h⟩ := low_card Z
  refine ⟨C,hC,fun T hT s hs => ?_⟩
  have hp (n : ℕ) (hn : n ∈ s) : ‖unitCoef n‖^2*massLog (Z.zero n) ≤ ell T := by
    rw [unitCoef,norm_one,one_pow,one_mul]
    exact Real.log_le_log (by positivity) (by linarith [hs n hn])
  apply (sum_le_sum hp).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (h T hT s hs) (ell_pos hT).le).trans_eq (by ring)

theorem ell_pow {T : ℝ} (hT : 1 ≤ T) (j : ℕ) :
    ell (T*2^j) ≤ ((j:ℝ)+1)*ell T := by
  have he : Real.log 2 ≤ ell T := Real.log_le_log (by norm_num) (by linarith)
  have h₀ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) j)
  rw [ell,←mul_assoc,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  unfold ell at h₀ ⊢
  linarith

theorem high_energy (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset ℕ,
      (∀ n ∈ s, T < |(Z.zero n).im|) → energyB Z s (invCoef Z) ≤ C*(ell T)^2/T := by
  obtain ⟨C,hC,h⟩ := low_energy Z
  refine ⟨44*C,by positivity,fun T hT s hs => ?_⟩
  have ht : 0 < T := by linarith
  let B := fun j : ℕ => 2*(j:ℝ)^2+12*j+22
  let D := 2*C*(ell T)^2/T
  have hd : 0 ≤ D := by unfold D;positivity
  have step (j : ℕ) (r : Finset ℕ) (hr : ∀ n ∈ r, |(Z.zero n).im| ≤ T*2^(j+1))
      (hr' : ∀ n ∈ r, T*2^j < |(Z.zero n).im|) :
      energyB Z r (invCoef Z) ≤ D*((j:ℝ)+2)^2/2^j := by
    have hh : 1 ≤ T*2^(j+1) := one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ (by norm_num))
    have hb : energyB Z r (invCoef Z) ≤ energyB Z r unitCoef / (T*2^j)^2 := by
      rw [energyB,energyB,sum_div]
      apply sum_le_sum
      intro n hn
      rw [unitCoef,invCoef,norm_inv,norm_one,one_pow,one_mul,inv_pow,mul_comm,←div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (mass_pos _).le (by positivity)
        (pow_le_pow_left₀ (by positivity) ((hr' n hn).le.trans (Complex.abs_im_le_norm _)) 2)
    apply (hb.trans (div_le_div_of_nonneg_right (h _ hh r hr) (by positivity))).trans
    have he := ell_pow hT (j+1)
    rw [Nat.cast_add_one,add_assoc,one_add_one_eq_two] at he
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ell_pos hh).le he 2) (by positivity : 0 ≤ C*(T*2^(j+1))))
      (by positivity : 0 ≤ (T*2^j)^2)).trans_eq
    unfold D
    rw [pow_succ]
    field_simp
  have segmentS (j : ℕ) (r : Finset ℕ) (hr : ∀ n ∈ r, |(Z.zero n).im| ≤ T*2^j)
      (hr' : ∀ n ∈ r, T < |(Z.zero n).im|) :
      energyB Z r (invCoef Z) ≤ D*(22-B j/2^j) := by
    induction j generalizing r with
    | zero =>
      have he : r = ∅ := eq_empty_iff_forall_notMem.mpr (fun n hn =>
        (not_le_of_gt (hr' n hn)) (by simpa using hr n hn))
      simp [he,energyB,B]
    | succ j ih =>
      let p := fun n => |(Z.zero n).im| ≤ T*2^j
      have hx := ih (r.filter p) (fun n hn => (mem_filter.mp hn).2)
        (fun n hn => hr' n (mem_filter.mp hn).1)
      have hy := step j (r.filter (fun n => ¬p n)) (fun n hn => hr n (mem_filter.mp hn).1)
        (fun n hn => lt_of_not_ge (mem_filter.mp hn).2)
      rw [energyB,←sum_filter_add_sum_filter_not r p]
      apply (add_le_add hx hy).trans_eq
      unfold B
      rw [pow_succ,Nat.cast_add_one]
      field_simp
      ring
  rcases s.eq_empty_or_nonempty with he|hne
  · rw [he,energyB,sum_empty]
    positivity
  obtain ⟨m,_,hm⟩ := s.exists_max_image (fun n => |(Z.zero n).im|) hne
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (|(Z.zero m).im|/T) (by norm_num : (1:ℝ)<2)
  rw [div_lt_iff₀ ht,mul_comm] at hj
  apply (segmentS j s (fun n hn => (hm n hn).trans hj.le) hs).trans
  exact (mul_le_mul_of_nonneg_left (sub_le_self (22:ℝ)
    (show 0 ≤ B j/2^j by unfold B;positivity)) hd).trans_eq (by unfold D;ring)

end
end StepVariance

namespace StepVariance
open CutAvg MeasureTheory Finset
noncomputable section

def regular (f : ℝ → ℂ) := ∀ t : ℝ, 0 < t → ContinuousAt f t
def smooth (F V : ℝ → ℂ) := ∀ t : ℝ, 0 < t → HasDerivAt F (V t) t
def sqArea (f : ℝ → ℂ) (a b : ℝ) := ∫ x in a..b, ‖f x‖^2

theorem area_mono {f : ℝ → ℂ} (hf : regular f)
    {a b c d : ℝ} (hc : 0 < c) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    sqArea f a b ≤ sqArea f c d :=
  intervalIntegral.integral_mono_interval hca hab hbd
    (Filter.Eventually.of_forall (fun x => sq_nonneg (‖f x‖)))
    (sq_int hf hc (hc.trans_le (hca.trans (hab.trans hbd))))

theorem area_pos (f : ℝ → ℂ) {a b : ℝ} (h : a ≤ b) :
    0 ≤ sqArea f a b := intervalIntegral.integral_nonneg h (fun _ _ => sq_nonneg _)

theorem norm_int_sq {V : ℝ → ℂ} (hv : regular V) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖∫ t in a..b, V t‖ ^ 2 ≤ (b-a)*sqArea V a b := by
  rcases hab.eq_or_lt with he|h
  · simp [he]
  let m := ∫ t in a..b, ‖V t‖
  have hw := (pos_int hv ha (ha.trans h)).norm
  have hs := sq_int hv ha (ha.trans h)
  have hh := intervalIntegral.integral_mono_on hab (hw.const_mul (2*(b-a)*m))
    ((hs.const_mul ((b-a)^2)).add (intervalIntegrable_const (c:=m^2)))
    (fun t _ => show 2*(b-a)*m*‖V t‖ ≤ (b-a)^2*‖V t‖^2+m^2 by
      linarith only [sq_nonneg ((b-a)*‖V t‖-m)])
  rw [intervalIntegral.integral_add (hs.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at hh
  have hz : m^2 ≤ (b-a)*sqArea V a b := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    unfold m sqArea at *
    linarith only [hh]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (intervalIntegral.norm_integral_le_integral_norm hab) 2).trans hz

theorem variation_sq {F V : ℝ → ℂ} (hf : smooth F V) (hv : regular V)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖F b-F a‖^2 ≤ (b-a)*sqArea V a b := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=F) (f':=V) (a:=a) (b:=b)
    (fun t ht => hf t ((lt_min ha (ha.trans_le hab)).trans_le ht.1))
    (pos_int hv ha (ha.trans_le hab))
  rw [←he]
  exact norm_int_sq hv ha hab

theorem square_le_two (a b : ℂ) : ‖a‖^2 ≤ 2*‖b‖^2+2*‖b-a‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add a b) 2).trans
  rw [norm_sub_rev]
  linarith only [sq_nonneg (‖b‖-‖b-a‖)]

theorem sample_sq {F V : ℝ → ℂ} (hf : smooth F V) (hv : regular V)
    {a : ℝ} (ha : 0 < a) :
    ‖F a‖^2 ≤ 2*sqArea F a (a+1)+2*sqArea V a (a+1) := by
  have h : a ≤ a+1 := by linarith
  have hk : regular F := fun t ht => (hf t ht).continuousAt
  have he (b : ℝ) (hb : b ∈ Set.Icc a (a+1)) : ‖F a‖^2 ≤ 2*‖F b‖^2 + 2*sqArea V a (a+1) := by
    have hx := (variation_sq hf hv ha hb.1).trans
      (mul_le_of_le_one_left (area_pos V hb.1) (by linarith [hb.2]))
    linarith only [hx.trans (area_mono hv ha le_rfl hb.1 hb.2),square_le_two (F a) (F b)]
  have hs := sq_int hk ha (ha.trans_le h)
  have hi := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c:=‖F a‖^2))
    ((hs.const_mul 2).add (intervalIntegrable_const (c:=2*sqArea V a (a+1)))) he
  rw [intervalIntegral.integral_add (hs.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul,add_sub_cancel_left,one_mul,one_mul] at hi
  exact hi

theorem sample_sum {F V : ℝ → ℂ} (hf : smooth F V) (hv : regular V)
    {M : ℕ} (hM : 0 < M) {s : Finset ℕ} (hs : s ⊆ Ico M (4*M)) :
    (∑ j ∈ s, ‖F j‖^2) ≤ 2*sqArea F M (4*M)+2*sqArea V M (4*M) := by
  have hi (f : ℝ → ℂ) (hf' : regular f) :
      (∑ j ∈ Ico M (4*M), sqArea f j (j+1)) = sqArea f M (4*M) := by
    have he := intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun n : ℕ => (n:ℝ))
      (f:=fun t => ‖f t‖^2) (by omega : M ≤ 4*M) (fun i hi => sq_int hf'
        (by exact_mod_cast hM.trans_le hi.1) (by positivity))
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,sqArea] using he
  apply (sum_le_sum_of_subset_of_nonneg hs (f:=fun j : ℕ => ‖F j‖^2)
    (fun _ _ _ => sq_nonneg _)).trans
  apply (sum_le_sum (s:=Ico M (4*M)) (fun j hj => sample_sq hf hv
    (by exact_mod_cast hM.trans_le (mem_Ico.mp hj).1 : 0 < (j:ℝ)))).trans_eq
  rw [sum_add_distrib,←mul_sum,←mul_sum,hi F (fun t ht => (hf t ht).continuousAt),hi V hv]

theorem shift_sum {F V : ℝ → ℂ} (hf : smooth F V) (hv : regular V)
    {M h : ℕ} (hM : 0 < M) (hh : h ≤ M) :
    (∑ j ∈ Ico M (2*M), ‖F (j+h)-F j‖^2) ≤ (h:ℝ)^2*sqArea V M (4*M) := by
  have hstep (j : ℕ) (hj : j ∈ Ico M (2*M)) :
      ‖F (j+h)-F j‖^2 ≤ h*∑ i ∈ range h, sqArea V (j+i) (j+i+1) := by
    have hjp : 0 < (j:ℝ) := by exact_mod_cast hM.trans_le (mem_Ico.mp hj).1
    have he := intervalIntegral.sum_integral_adjacent_intervals (a:=fun i : ℕ => (j:ℝ)+i)
      (f:=fun t => ‖V t‖^2) (n:=h) (fun i _ => sq_int hv (by positivity) (by positivity))
    have hw : (∑ i ∈ range h, sqArea V (j+i) (j+i+1)) = sqArea V j (j+h) := by
      simpa only [Nat.cast_add_one,←add_assoc,Nat.cast_zero,add_zero,sqArea] using he
    rw [hw]
    simpa only [add_sub_cancel_left] using variation_sq hf hv hjp
      (by simp : (j:ℝ) ≤ j+h)
  have hinner (i : ℕ) (hi : i ∈ range h) :
      (∑ j ∈ Ico M (2*M), sqArea V (j+i) (j+i+1)) ≤ sqArea V M (4*M) := by
    have he := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a:=fun j : ℕ => (j:ℝ)+i) (f:=fun t => ‖V t‖^2) (by omega : M ≤ 2*M)
      (fun j hj => sq_int hv (by have hp := hM.trans_le hj.1; positivity)
        (by positivity))
    have h₁ : (∑ j ∈ Ico M (2*M), sqArea V (j+i) (j+i+1)) =
        sqArea V (M+i) (2*M+i) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_right_comm _ (1:ℝ) (i:ℝ),Nat.cast_mul,Nat.cast_ofNat,
        sqArea] using he
    rw [h₁]
    exact area_mono hv (by positivity) (by simp)
      (by linarith [Nat.cast_nonneg (α:=ℝ) M])
      (by exact_mod_cast (show 2*M+i ≤ 4*M by have := mem_range.mp hi;omega))
  apply (sum_le_sum hstep).trans
  rw [←mul_sum,sum_comm]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hinner) (Nat.cast_nonneg _)).trans_eq
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end
end StepVariance

namespace StepVariance
open CutAvg MeasureTheory Finset AnalyticNumberTheory.RiemannZeta
noncomputable section

def F (Z : ZetaZeroEnumeration) (s : Finset ℕ) (x : ℝ) := ∑ i ∈ s, (x:ℂ)^(Z.zero i)/Z.zero i
def V (Z : ZetaZeroEnumeration) (s : Finset ℕ) (x : ℝ) := ∑ i ∈ s, (x:ℂ)^(Z.zero i-1)

theorem F_smooth (Z : ZetaZeroEnumeration) (s : Finset ℕ) : smooth (F Z s) (V Z s) := by
  intro t ht
  unfold F V
  apply HasDerivAt.fun_sum
  intro i _
  have hi := Z.zero_ne_zero i
  exact ((hasDerivAt_ofReal_cpow_const ht.ne' hi).div_const _).congr_deriv
    (by field_simp)

theorem V_reg (Z : ZetaZeroEnumeration) (s : Finset ℕ) : regular (V Z s) := by
  intro t ht
  unfold V
  fun_prop (disch := exact Complex.ofReal_mem_slitPlane.mpr ht)

theorem F_reg (Z : ZetaZeroEnumeration) (s : Finset ℕ) : regular (F Z s) :=
  fun t ht => (F_smooth Z s t ht).continuousAt

theorem F_value (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) (s : Finset ℕ)
    {t : ℝ} (ht : 0 < t) :
    F Z s t = (Real.sqrt t:ℂ)*mellin Z s (invCoef Z) t := by
  rw [F,mellin,mul_sum]
  apply sum_congr rfl
  intro i _
  have h := point_pow ht (Z.zero i).im
  rw [point_eta (strip_re rh (Z.mem_strip i))] at h
  rw [h,div_eq_mul_inv,invCoef,rootPh]
  ring

theorem V_value (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) (s : Finset ℕ)
    {t : ℝ} (ht : 0 < t) :
    V Z s t = (Real.sqrt t:ℂ)/(t:ℂ)*mellin Z s unitCoef t := by
  rw [V,mellin,mul_sum]
  apply sum_congr rfl
  intro i _
  have h := point_pow ht (Z.zero i).im
  rw [point_eta (strip_re rh (Z.mem_strip i))] at h
  rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr ht.ne'),Complex.cpow_one,h,unitCoef,
    one_mul,rootPh]
  ring

theorem F_int (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    (s : Finset ℕ) {M : ℝ} (hM : 0 < M) :
    sqArea (F Z s) M (4*M) ≤ 4*M*(∫ t in M..4*M, ‖mellin Z s (invCoef Z) t‖^2) := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith)
    (sq_int (F_reg Z s) hM (by positivity))
    ((sq_int (mel_cont Z s (invCoef Z)) hM (by positivity)).const_mul _)
  intro t ht
  rw [F_value rh Z s (hM.trans_le ht.1),norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (Real.sqrt_nonneg t),mul_pow,Real.sq_sqrt (hM.le.trans ht.1)]
  exact mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)

theorem V_int (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration)
    (s : Finset ℕ) {M : ℝ} (hM : 0 < M) :
    sqArea (V Z s) M (4*M) ≤ M⁻¹*(∫ t in M..4*M, ‖mellin Z s unitCoef t‖^2) := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith)
    (sq_int (V_reg Z s) hM (by positivity))
    ((sq_int (mel_cont Z s unitCoef) hM (by positivity)).const_mul _)
  intro t ht
  have hp := hM.trans_le ht.1
  rw [V_value rh Z s hp,norm_mul,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg t),Complex.norm_real,Real.norm_of_nonneg hp.le,
    mul_pow,div_pow,Real.sq_sqrt hp.le,show t/t^2=t⁻¹ by field_simp]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hM ht.1) (sq_nonneg _)

theorem derivative_area (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ M T : ℝ, 0 < M → 1 ≤ T → ∀ s : Finset ℕ,
    (∀ n ∈ s, |(Z.zero n).im| ≤ T) → sqArea (V Z s) M (4*M) ≤ C*T*(ell T)^2 := by
  obtain ⟨A,hA,ha⟩ := zero_mean Z
  obtain ⟨D,hD,hd⟩ := low_energy Z
  refine ⟨A*D,by positivity,fun M T hM hT s hs => ?_⟩
  apply (V_int rh Z s hM).trans
  apply (mul_le_mul_of_nonneg_left ((ha s unitCoef M hM).trans
    (mul_le_mul_of_nonneg_left (hd T hT s hs) (by positivity))) (by positivity : 0 ≤ M⁻¹)).trans_eq
  field_simp

theorem high_area (rh : RiemannHypothesis) (Z : ZetaZeroEnumeration) :
    ∃ C : ℝ, 0 < C ∧ ∀ M T : ℝ, 0 < M → 1 ≤ T → ∀ s : Finset ℕ,
    (∀ n ∈ s, T < |(Z.zero n).im|) → sqArea (F Z s) M (4*M) ≤ C*M^2*(ell T)^2/T := by
  obtain ⟨A,hA,ha⟩ := zero_mean Z
  obtain ⟨D,hD,hd⟩ := high_energy Z
  refine ⟨4*A*D,by positivity,fun M T hM hT s hs => ?_⟩
  apply (F_int rh Z s hM).trans
  apply (mul_le_mul_of_nonneg_left ((ha s (invCoef Z) M hM).trans
    (mul_le_mul_of_nonneg_left (hd T hT s hs) (by positivity))) (by positivity : 0 ≤ 4*M)).trans_eq
  ring

end
end StepVariance
