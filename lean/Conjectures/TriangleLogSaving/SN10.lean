import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section

private def nnI := Set.Icc (-(1/2:ℝ)) (1/2)
private def nnE (n : ℕ) (x : ℝ) := Complex.exp (Complex.I * ((2*Real.pi*(n:ℝ)*x:ℝ):ℂ))
private def nnZ (s : Finset ℕ) (f : ℕ → ℂ) (x : ℝ) := ∑ n ∈ s, f n * nnE n x
private def nnK (h : ℕ) (x : ℝ) := ∑ j ∈ range h, nnE j x

private lemma nnEc (n : ℕ) : Continuous (nnE n) := by unfold nnE; fun_prop
private lemma nnZc (s : Finset ℕ) (f : ℕ → ℂ) : Continuous (nnZ s f) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (nnEc n)
private lemma nnKc (h : ℕ) : Continuous (nnK h) :=
  continuous_finsetSum _ fun n _ => nnEc n
private lemma nnEn (n : ℕ) (x : ℝ) : ‖nnE n x‖ = 1 := by simp [nnE,Complex.norm_exp]
private lemma nnEa (i j : ℕ) (x : ℝ) : nnE (i+j) x = nnE i x * nnE j x := by
  unfold nnE
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma nnOrtho (n m : ℕ) :
    (∫ x in nnI, nnE n x * conj (nnE m x)) = if n = m then (1:ℂ) else 0 := by
  by_cases he : n = m
  · subst m
    simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,nnEn,nnI]
    norm_num
  rw [ite_eq_right he]
  let c := ((n:ℂ)-(m:ℂ)) * (2 * (Real.pi:ℂ) * Complex.I)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he))
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hc' : Complex.exp c = 1 := by
    simpa [c] using Complex.exp_int_mul_two_pi_mul_I ((n:ℤ)-m)
  have eq : (fun x => nnE n x * conj (nnE m x)) = fun x : ℝ => Complex.exp (c*x) := by
    funext x
    unfold nnE c
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    ring
  unfold nnI
  rw [eq,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2),
    integral_exp_mul_complex hc]
  rw [show c * ((1/2:ℝ):ℂ) = c * ((-(1/2:ℝ)):ℂ) + c by push_cast; ring,Complex.exp_add,hc']
  simp

private lemma nnIntSum {s : Finset ℕ} {F : ℕ → ℝ → ℂ} (h : ∀ n, Continuous (F n)) :
    (∫ x in nnI, ∑ n ∈ s, F n x) = ∑ n ∈ s, ∫ x in nnI, F n x :=
  integral_finsetSum s fun n _ => (h n).continuousOn.integrableOn_Icc

private lemma nnCoeff (s : Finset ℕ) (f : ℕ → ℂ) (m : ℕ) :
    (∫ x in nnI, nnZ s f x * conj (nnE m x)) = if m ∈ s then f m else 0 := by
  have he (n : ℕ) : Continuous (fun x => f n * (nnE n x * conj (nnE m x))) :=
    continuous_const.mul ((nnEc n).mul (nnEc m).star)
  simp only [nnZ,sum_mul,mul_assoc]
  rw [nnIntSum he]
  simp only [integral_const_mul,nnOrtho,mul_ite,mul_one,mul_zero]
  simp

private lemma nnParseval (s : Finset ℕ) (f : ℕ → ℂ) :
    (∫ x in nnI, ‖nnZ s f x‖^2) = ∑ n ∈ s, ‖f n‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  have he : (fun x => ((‖nnZ s f x‖^2:ℝ):ℂ)) =
      fun x => ∑ m ∈ s, conj (f m)*(nnZ s f x * conj (nnE m x)) := by
    funext x
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    unfold nnZ
    rw [map_sum,mul_sum]
    exact sum_congr rfl fun m _ => by rw [map_mul]; ring
  rw [he,nnIntSum (F := fun m x => conj (f m)*(nnZ s f x * conj (nnE m x)))
    (fun m => continuous_const.mul ((nnZc s f).mul (nnEc m).star))]
  refine sum_congr rfl fun m hm => ?_
  rw [integral_const_mul,nnCoeff,ite_eq_left hm,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private lemma nnTriple (s : Finset ℕ) (f g : ℕ → ℂ) (B : ℕ) :
    (∫ x in nnI, nnZ s f x * nnZ s g x * conj (nnK (B+1) x)) =
    ∑ n ∈ s, ∑ m ∈ s with n+m ≤ B, f n * g m := by
  have hc (n m : ℕ) : Continuous (fun x => f n*g m*(nnE (n+m) x * conj (nnK (B+1) x))) :=
    continuous_const.mul ((nnEc _).mul (nnKc _).star)
  have he (j : ℕ) : (∫ x in nnI, nnE j x * conj (nnK (B+1) x)) =
      if j ≤ B then (1:ℂ) else 0 := by
    simp only [nnK,map_sum,mul_sum]
    rw [nnIntSum (F := fun m x => nnE j x * conj (nnE m x))
      (fun m => (nnEc _).mul (nnEc _).star)]
    simp [nnOrtho]
  have eq (x : ℝ) : nnZ s f x * nnZ s g x * conj (nnK (B+1) x) =
      ∑ n ∈ s, ∑ m ∈ s, f n*g m*(nnE (n+m) x * conj (nnK (B+1) x)) := by
    unfold nnZ
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun m _ => by rw [nnEa]; ring
  simp_rw [eq]
  rw [nnIntSum (F := fun n x => ∑ m ∈ s, f n*g m*(nnE (n+m) x * conj (nnK (B+1) x)))
    (fun n => continuous_finsetSum _ fun m _ => hc n m)]
  refine sum_congr rfl fun n _ => ?_
  rw [nnIntSum (hc n),sum_filter]
  simp only [integral_const_mul,he,mul_ite,mul_one,mul_zero]

private def nnShort (s : Finset ℕ) (f : ℕ → ℂ) (h k : ℕ) :=
  ∑ n ∈ s with n ≤ k ∧ k < n+h, f n

private lemma nnConv (s : Finset ℕ) (f : ℕ → ℂ) (h b : ℕ) (hb : ∀ n ∈ s, n ≤ b) (x : ℝ) :
    nnZ s f x * nnK h x = nnZ (range (b+h)) (nnShort s f h) x := by
  simp only [nnZ,nnK,nnShort,sum_filter,sum_mul]
  rw [sum_comm (s := range (b+h))]
  refine sum_congr rfl fun n hn => ?_
  rw [mul_sum]
  simp only [ite_mul,zero_mul,← sum_filter]
  refine sum_bij (fun j _ => n+j) ?_ ?_ ?_ ?_
  · intro j hj
    have h₁ := hb n hn
    rw [mem_range] at hj
    simp only [mem_filter,mem_range]
    omega
  · intro i _ j _ he
    omega
  · intro k hk
    simp only [mem_filter,mem_range] at hk
    exact ⟨k-n,mem_range.mpr (by omega),by omega⟩
  · intro j _
    rw [nnEa,mul_assoc]

private lemma nnDiscrete (s : Finset ℕ) (f : ℕ → ℂ) (h b : ℕ)
    (hb : ∀ n ∈ s, n ≤ b) :
    (∫ y : ℝ, ‖∑ n ∈ s.filter (fun n : ℕ => y < (n:ℝ) ∧ (n:ℝ) ≤ y+(h:ℝ)), f n‖^2) =
      ∑ k ∈ range (b+h), ‖nnShort s f h k‖^2 := by
  let U (k : ℕ) := Set.Ico ((k:ℝ)-h) ((k:ℝ)-h+1)
  let F (k : ℕ) (y : ℝ) := (U k).indicator (fun _ => ‖nnShort s f h k‖^2) y
  have he (y : ℝ) :
      ‖∑ n ∈ s.filter (fun n : ℕ => y < (n:ℝ) ∧ (n:ℝ) ≤ y+(h:ℝ)), f n‖^2 =
        ∑ k ∈ range (b+h), F k y := by
    by_cases hy : 0 ≤ y+(h:ℝ) ∧ y+(h:ℝ) < (b:ℝ)+h
    · let k := ⌊y+(h:ℝ)⌋₊
      have hk : (k:ℝ) ≤ y+h := Nat.floor_le hy.1
      have hk' : y+h < (k:ℝ)+1 := Nat.lt_floor_add_one _
      have hk₀ : k ∈ range (b+h) := by
        apply mem_range.mpr
        exact_mod_cast (show (k:ℝ) < (b:ℝ)+h from hk.trans_lt hy.2)
      have hmem : y ∈ U k := ⟨by linarith,by linarith⟩
      rw [sum_eq_single_of_mem k hk₀]
      · unfold F nnShort
        rw [Set.indicator_of_mem hmem]
        have hset : s.filter (fun n : ℕ => y < (n:ℝ) ∧ (n:ℝ) ≤ y+h) =
            s.filter (fun n : ℕ => n ≤ k ∧ k < n+h) := by
          ext n
          simp only [mem_filter]
          constructor
          · rintro ⟨hn,h₁,h₂⟩
            exact ⟨hn,Nat.le_floor h₂,by exact_mod_cast (show (k:ℝ) < (n:ℝ)+h by linarith)⟩
          · rintro ⟨hn,h₁,h₂⟩
            have h₃ : (k:ℝ)+1 ≤ (n:ℝ)+h := by exact_mod_cast h₂
            exact ⟨hn,by linarith,(Nat.cast_le.mpr h₁).trans hk⟩
        rw [hset]
      · intro j _ hj
        apply Set.indicator_of_notMem
        intro hj'
        have e : ⌊y+(h:ℝ)⌋₊ = j := (Nat.floor_eq_iff hy.1).mpr
          ⟨by linarith [hj'.1],by linarith [hj'.2]⟩
        exact hj e.symm
    · have hz : s.filter (fun n : ℕ => y < (n:ℝ) ∧ (n:ℝ) ≤ y+h) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨hn,h₁,h₂⟩ := mem_filter.mp hn
        exact hy ⟨(Nat.cast_nonneg _).trans h₂, by linarith [show (n:ℝ) ≤ b by exact_mod_cast hb n hn]⟩
      rw [hz,sum_empty,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      symm
      apply sum_eq_zero
      intro j hj
      apply Set.indicator_of_notMem
      intro hj'
      have hle : (j:ℝ)+1 ≤ (b:ℝ)+h := by exact_mod_cast mem_range.mp hj
      exact hy ⟨by linarith [hj'.1,Nat.cast_nonneg (α := ℝ) j], by linarith [hj'.2]⟩
  simp_rw [he]
  rw [integral_finsetSum (f := F) _ (fun k _ =>
    (integrableOn_const (s := U k) (C := ‖nnShort s f h k‖^2) measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico)]
  refine sum_congr rfl fun k _ => ?_
  unfold F U
  rw [integral_indicator measurableSet_Ico,setIntegral_const,Real.volume_real_Ico_of_le (by linarith)]
  simp

private lemma nnGeom (h : ℕ) (x : ℝ) :
    ‖nnK h x‖ * ‖nnE 1 x - 1‖ = ‖nnE h x - 1‖ := by
  have he (n : ℕ) : nnE n x = nnE 1 x ^ n := by
    induction n with
    | zero => simp [nnE]
    | succ n ih => rw [nnEa,ih,pow_succ]
  rw [← norm_mul]
  unfold nnK
  rw [show (∑ j ∈ range h, nnE j x) = ∑ j ∈ range h, nnE 1 x ^ j from sum_congr rfl (fun j _ => he j)]
  rw [geom_sum_mul,he h]

private lemma nnChord (n : ℕ) (x : ℝ) (h : (n:ℝ)*|x| ≤ 1/2) :
    4*((n:ℝ)*|x|) ≤ ‖nnE n x - 1‖ := by
  rw [nnE,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have eq : |2*Real.pi*(n:ℝ)*x/2| = Real.pi*((n:ℝ)*|x|) := by
    rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(n:ℝ)),abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  have he := Real.mul_abs_le_abs_sin (x := 2*Real.pi*n*x/2)
    (by rw [eq]; nlinarith [Real.pi_pos])
  rw [eq,← mul_assoc,div_mul_cancel₀ _ Real.pi_ne_zero] at he
  linarith

private lemma nnKLower (h : ℕ) (x : ℝ) (hx : (h:ℝ)*|x| ≤ 1/2) :
    (h:ℝ)/2 ≤ ‖nnK h x‖ := by
  by_cases h₀ : x = 0
  · subst x
    simp [nnK,nnE]
    <;> linarith
  have hu : ‖nnE 1 x - 1‖ ≤ 8*|x| := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(↑(1:ℕ):ℝ))]
    push_cast
    nlinarith [Real.pi_le_four,abs_nonneg x]
  have he := nnChord h x hx
  rw [← nnGeom] at he
  apply le_of_mul_le_mul_right _ (abs_pos.mpr h₀)
  nlinarith [mul_le_mul_of_nonneg_left hu (norm_nonneg (nnK h x))]

private def nnWeight (X x : ℝ) := if x = 0 then X else min X (1/|x|)

private lemma nnKUpper {X x : ℝ} (hx : x ∈ nnI) (hX : 4 ≤ X) :
    ‖nnK (⌊2*X⌋₊+1) x‖ ≤ 3*nnWeight X x := by
  let h := ⌊2*X⌋₊+1
  have hu : ‖nnK h x‖ ≤ 3*X := by
    refine (norm_sum_le _ _).trans ?_
    simp only [nnEn,sum_const,card_range,nsmul_eq_mul,mul_one,h,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2*X by linarith)]
  unfold nnWeight
  split_ifs with e
  · exact hu
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
  refine le_min hu ?_
  have hb := nnChord 1 x (by simpa using (abs_le.mpr hx : |x| ≤ 1/2))
  rw [Nat.cast_one,one_mul] at hb
  have hc := mul_le_mul_of_nonneg_left hb (norm_nonneg (nnK h x))
  rw [nnGeom] at hc
  have hd := (norm_sub_le (nnE h x) 1)
  rw [nnEn,norm_one] at hd
  rw [← mul_div_assoc,le_div_iff₀ (abs_pos.mpr e)]
  change ‖nnK h x‖ * |x| ≤ _
  nlinarith

private lemma nnW0 {X : ℝ} (hx : 4 ≤ X) (x : ℝ) :
    0 ≤ nnWeight X x ∧ nnWeight X x ≤ X ∧ nnWeight X x * |x| ≤ 1 := by
  unfold nnWeight
  split_ifs with he
  · subst x; simp; linarith
  exact ⟨le_min (by linarith) (by positivity),min_le_left _ _,
    (le_div_iff₀ (abs_pos.mpr he)).mp (min_le_right _ _)⟩

private lemma nnWdom {X x : ℝ} (hx : 4 ≤ X) (hy : x ∈ nnI) :
    nnWeight X x ≤ 16 * ∑ j ∈ range ⌊X⌋₊, ‖nnK (j+1) x‖^2 / ((j:ℝ)+1)^2 := by
  let W := nnWeight X x
  let k := max 1 ⌊W/2⌋₊
  have h := nnW0 hx x
  have hk : W ≤ 4*(k:ℝ) := by
    have h₁ : (1:ℝ) ≤ k := by exact_mod_cast (le_max_left 1 ⌊W/2⌋₊)
    have h₂ : (⌊W/2⌋₊:ℝ) ≤ k := by exact_mod_cast (le_max_right 1 ⌊W/2⌋₊)
    linarith [Nat.lt_floor_add_one (W/2)]
  have hk' : k ≤ ⌊X⌋₊ := max_le (Nat.le_floor (by push_cast; linarith))
    (Nat.floor_mono (show W/2 ≤ X by unfold W; linarith [h.2.1]))
  have hkh : (k:ℝ)*|x| ≤ 1/2 := by
    unfold k
    rw [Nat.cast_max,max_mul_of_nonneg _ _ (abs_nonneg x)]
    refine max_le (by simpa using (abs_le.mpr hy : |x| ≤ 1/2)) ?_
    have h₁ := Nat.floor_le (show 0 ≤ W/2 from div_nonneg h.1 (by norm_num))
    have h₂ : W*|x| ≤ 1 := h.2.2
    nlinarith [mul_le_mul_of_nonneg_right h₁ (abs_nonneg x)]
  let F := fun j : ℕ => ‖nnK (j+1) x‖^2 / ((j:ℝ)+1)^2
  have hle : (∑ _j ∈ range k, (1:ℝ)/4) ≤ ∑ j ∈ range ⌊X⌋₊, F j := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hk') (f := F)
      (fun _ _ _ => by unfold F; positivity))
    refine sum_le_sum fun j hj => ?_
    have ha : ((j+1:ℕ):ℝ) ≤ k := by exact_mod_cast mem_range.mp hj
    have hb := nnKLower (j+1) x ((mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans hkh)
    push_cast at hb
    unfold F
    rw [le_div_iff₀ (by positivity : 0 < ((j:ℝ)+1)^2)]
    nlinarith [norm_nonneg (nnK (j+1) x), Nat.cast_nonneg (α := ℝ) j]
  rw [sum_const,card_range,nsmul_eq_mul] at hle
  change W ≤ 16 * ∑ j ∈ range ⌊X⌋₊, F j
  linarith

private lemma nnWint {X : ℝ} (hx : 4 ≤ X) (s : Finset ℕ) (f : ℕ → ℂ) :
    IntegrableOn (fun x => ‖nnZ s f x‖^2 * nnWeight X x) nnI := by
  have hm : Measurable (nnWeight X) := by
    unfold nnWeight
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const (by fun_prop)
  have hi : IntegrableOn (fun x => ‖nnZ s f x‖^2 * X) nnI :=
    (((nnZc s f).norm.pow 2).mul continuous_const).continuousOn.integrableOn_Icc
  apply Integrable.mono' hi ((((nnZc s f).norm.pow 2).measurable.mul hm).aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.mul_apply,Pi.pow_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (nnW0 hx x).1)]
  exact mul_le_mul_of_nonneg_left (nnW0 hx x).2.1 (sq_nonneg _)

private lemma nnHarm {X : ℝ} (hx : 4 ≤ X) :
    ∑ j ∈ range ⌊X⌋₊, ((j:ℝ)+1)⁻¹ ≤ 3 * Real.log X := by
  have hp : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h := harmonic_le_one_add_log ⌊X⌋₊
  have hl := Real.log_le_log (show (0:ℝ) < ⌊X⌋₊ by exact_mod_cast hp)
    (Nat.floor_le (show 0 ≤ X by linarith))
  have ht := Real.log_le_log (show (0:ℝ) < 2 by norm_num) (show 2 ≤ X by linarith)
  have he := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,Nat.cast_add,Nat.cast_one] at h
  linarith

private lemma nnEnergy {X B : ℝ} (hx : 4 ≤ X) (hp : 0 ≤ B)
    (s : Finset ℕ) (f : ℕ → ℂ) (b : ℕ) (hb : ∀ n ∈ s, n ≤ b)
    (hs : ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ X →
      ∑ k ∈ range (b+h), ‖nnShort s f h k‖^2 ≤ (h:ℝ)*B) :
    (∫ x in nnI, ‖nnZ s f x‖^2 * nnWeight X x) ≤ 48*B*Real.log X := by
  let F (j : ℕ) (x : ℝ) := ‖nnZ s f x * nnK (j+1) x‖^2 / ((j:ℝ)+1)^2
  have hi (j : ℕ) : IntegrableOn (F j) nnI :=
    ((((nnZc s f).mul (nnKc _)).norm.pow 2).div_const _).continuousOn.integrableOn_Icc
  have hj : IntegrableOn (fun x => ∑ j ∈ range ⌊X⌋₊, F j x) nnI :=
    integrable_finsetSum _ (fun j _ => hi j)
  refine le_trans (integral_mono_ae (nnWint hx s f) (hj.const_mul 16) ?_) ?_
  · filter_upwards [ae_restrict_mem (s := nnI) measurableSet_Icc] with x hxi
    refine (mul_le_mul_of_nonneg_left (nnWdom hx hxi) (sq_nonneg _)).trans_eq ?_
    simp only [F,norm_mul,mul_pow,mul_left_comm (‖nnZ s f x‖^2) (16:ℝ),mul_sum,mul_div_assoc]
  rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]
  calc
    _ ≤ 16 * ∑ j ∈ range ⌊X⌋₊, B*((j:ℝ)+1)⁻¹ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj' => ?_) (by norm_num)
      have hle := (Nat.le_floor_iff (show 0 ≤ X by linarith)).mp (mem_range.mp hj' : j+1 ≤ ⌊X⌋₊)
      have h := hs (j+1) (by omega) hle
      unfold F
      simp_rw [nnConv s f _ b hb]
      rw [integral_div,nnParseval,div_le_iff₀ (by positivity)]
      push_cast at h
      exact h.trans_eq (by field_simp)
    _ ≤ _ := by
      rw [← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left (nnHarm hx) hp]

private def nnA (X : ℝ) (b n : ℕ) := if n ≤ b then Real.sqrt (X/n) else 0
private def nnD (X : ℝ) (b n : ℕ) := nnA X b n - nnA X b (n+1)
private lemma nnDsum (X : ℝ) {n b : ℕ} (hn : n ≤ b) :
    ∑ k ∈ Icc n b, nnD X b k = Real.sqrt (X/n) := by
  rw [show Icc n b = Ico n (b+1) by ext i; simp only [mem_Icc,mem_Ico]; omega]
  have h := sum_Ico_sub (nnA X b) (show n ≤ b+1 by omega)
  simp only [nnD,sum_sub_distrib] at h ⊢
  rw [← neg_sub, h]
  simp [nnA,hn]

private lemma nnDpos {X : ℝ} (hx : 4 ≤ X) {a b : ℕ} (ha : X/2 ≤ (a:ℝ)) :
    ∀ k ∈ Icc a b, 0 ≤ nnD X b k := by
  intro k hk
  obtain ⟨hak,hkb⟩ := mem_Icc.mp hk
  have hp : 0 < (k:ℝ) := by linarith [Nat.cast_le (α := ℝ) |>.mpr hak]
  unfold nnD nnA
  rw [if_pos hkb,sub_nonneg]
  split
  · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by linarith) hp (by push_cast;linarith))
  · exact Real.sqrt_nonneg _

private lemma nnAbel (X : ℝ) (a b : ℕ) (f : ℕ → ℂ) (x : ℝ) :
    nnZ (Icc a b) (fun n => f n * (Real.sqrt (X/n) : ℂ)) x =
    ∑ k ∈ Icc a b, (nnD X b k : ℂ) * nnZ (Icc a k) f x := by
  have h (k : ℕ) (hk : k ∈ Icc a b) :
      Icc a k = (Icc a b).filter (· ≤ k) := by
    rw [mem_Icc] at hk
    ext n; simp only [mem_Icc,mem_filter]; omega
  unfold nnZ
  have he : ∀ k ∈ Icc a b, (nnD X b k : ℂ) * (∑ n ∈ Icc a k, f n * nnE n x) =
      ∑ n ∈ Icc a b, if n ≤ k then (nnD X b k : ℂ) * (f n * nnE n x) else 0 := by
    intro k hk
    rw [h k hk,mul_sum,sum_filter]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_filter,show (Icc a b).filter (n ≤ ·) = Icc n b by
    rw [mem_Icc] at hn
    ext k; simp only [mem_Icc,mem_filter]; omega,← sum_mul,← Complex.ofReal_sum,
    nnDsum X (mem_Icc.mp hn).2]
  ring

private lemma nnCS (s : Finset ℕ) (d : ℕ → ℝ) (z : ℕ → ℂ) (hd : ∀ i ∈ s, 0 ≤ d i) :
    ‖∑ i ∈ s, (d i : ℂ)*z i‖^2 ≤ (∑ i ∈ s, d i) * ∑ i ∈ s, d i * ‖z i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have hc := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (d i)) (fun i => Real.sqrt (d i)*‖z i‖)
  simp only [← mul_assoc,← sq,mul_pow] at hc
  have hh : (∑ i ∈ s, Real.sqrt (d i)^2) = ∑ i ∈ s, d i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hd i hi)
  rw [hh] at hc
  have he : (∑ i ∈ s, ‖(d i:ℂ)*z i‖) = ∑ i ∈ s, Real.sqrt (d i)^2*‖z i‖ := by
    refine sum_congr rfl fun i hi => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hd i hi),Real.sq_sqrt (hd i hi)]
  rw [he]
  exact hc.trans_eq (congrArg _ (sum_congr rfl fun i hi => by rw [Real.sq_sqrt (hd i hi)]))

private lemma nnWeighted {X B : ℝ} (hx : 4 ≤ X) (hp : 0 ≤ B)
    (a b : ℕ) (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b) (f : ℕ → ℂ)
    (hs : ∀ k ∈ Icc a b, ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ X →
      ∑ i ∈ range (k+h), ‖nnShort (Icc a k) f h i‖^2 ≤ (h:ℝ)*B) :
    (∫ x in nnI, ‖nnZ (Icc a b) (fun n => f n * (Real.sqrt (X/n) : ℂ)) x‖^2 *
      nnWeight X x) ≤ 192*B*Real.log X := by
  let s := Icc a b
  let d := nnD X b
  let E (k : ℕ) (x : ℝ) := ‖nnZ (Icc a k) f x‖^2 * nnWeight X x
  have hd : ∀ i ∈ s, 0 ≤ d i := nnDpos hx ha
  have hm : (∑ i ∈ s, d i) ≤ 2 := by
    unfold s d
    rw [nnDsum X hab,Real.sqrt_le_iff]
    exact ⟨by norm_num,(div_le_iff₀ (by linarith : (0:ℝ) < a)).mpr (by linarith)⟩
  have hn : 0 ≤ ∑ i ∈ s, d i := sum_nonneg hd
  have hi (k : ℕ) : IntegrableOn (fun x => d k * E k x) nnI :=
    (nnWint hx (Icc a k) f).const_mul _
  have hj : IntegrableOn (fun x => ∑ k ∈ s, d k * E k x) nnI :=
    integrable_finsetSum _ (fun k _ => hi k)
  refine le_trans (integral_mono_ae (nnWint hx _ _) (hj.const_mul (∑ i ∈ s, d i)) ?_) ?_
  · filter_upwards with x
    rw [nnAbel]
    refine (mul_le_mul_of_nonneg_right (nnCS s d (fun k => nnZ (Icc a k) f x) hd)
      (nnW0 hx x).1).trans_eq ?_
    simp only [E,mul_assoc,sum_mul]
  rw [integral_const_mul,integral_finsetSum _ (fun k _ => hi k)]
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  calc
    _ ≤ (∑ i ∈ s, d i) * ∑ k ∈ s, d k * (48*B*Real.log X) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) hn
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (nnEnergy hx hp (Icc a k) f k
        (fun i hi' => (mem_Icc.mp hi').2) (hs k hk)) (hd k hk)
    _ ≤ _ := by
      rw [← sum_mul,← mul_assoc,← sq]
      have ht := pow_le_pow_left₀ hn hm 2
      exact (mul_le_mul_of_nonneg_right ht (show 0 ≤ 48*B*Real.log X by positivity)).trans_eq (by ring)

private lemma nnPair {X B : ℝ} (hx : 4 ≤ X) (s : Finset ℕ) (f g : ℕ → ℂ)
    (hf : (∫ x in nnI, ‖nnZ s f x‖^2 * nnWeight X x) ≤ B)
    (hg : (∫ x in nnI, ‖nnZ s g x‖^2 * nnWeight X x) ≤ B) :
    ‖∑ n ∈ s, ∑ m ∈ s.filter (fun m : ℕ => (n:ℝ)+(m:ℝ) ≤ 2*X), f n * g m‖ ≤ 6*B := by
  have he (n m : ℕ) : (n:ℝ)+(m:ℝ) ≤ 2*X ↔ n+m ≤ ⌊2*X⌋₊ := by
    rw [Nat.le_floor_iff (by linarith : 0 ≤ 2*X),Nat.cast_add]
  simp_rw [he]
  rw [← nnTriple]
  let T := fun x => nnZ s f x * nnZ s g x * conj (nnK (⌊2*X⌋₊+1) x)
  have hi : IntegrableOn T nnI :=
    (((nnZc s f).mul (nnZc s g)).mul (nnKc _).star).continuousOn.integrableOn_Icc
  have hu := nnWint hx s f
  have hv := nnWint hx s g
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (integral_mono_ae hi.norm ((hu.add hv).const_mul 3) ?_) ?_
  · filter_upwards [ae_restrict_mem (s := nnI) measurableSet_Icc] with x hmem
    simp only [norm_mul,RCLike.norm_conj,Pi.add_apply]
    have hz : ‖nnZ s f x‖ * ‖nnZ s g x‖ ≤ ‖nnZ s f x‖^2 + ‖nnZ s g x‖^2 := by
      nlinarith [sq_nonneg (‖nnZ s f x‖ - ‖nnZ s g x‖)]
    refine (mul_le_mul hz (nnKUpper hmem hx) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  simp only [Pi.add_apply,integral_const_mul,integral_add hu hv]
  linarith

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SN10 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
let J : ℕ → ℕ → Finset ℕ := fun a b => Finset.Icc a b
let ok : ℝ → ℕ → ℕ → ℝ → Prop := fun X a b t =>
  X/2 ≤ (a:ℝ) ∧ a ≤ b ∧ (b:ℝ) ≤ 2*X ∧ |t| ≤ 3*Real.sqrt X
let f : ℝ → ℝ → ℕ → ℂ := fun X t n => (z n:ℂ)*e (t*Real.log ((n:ℝ)/X))
(∃ C : ℝ, 0 < C ∧ ∀ (X t H : ℝ) (a b : ℕ), 4 ≤ X → ok X a b t → 1 ≤ H → H ≤ X →
  (∫ y : ℝ, ‖∑ n ∈ (J a b).filter (fun n : ℕ => y < (n:ℝ) ∧ (n:ℝ) ≤ y+H), f X t n‖^2) ≤
    C*H*X*Real.log X^8) →
∃ C : ℝ, 0 < C ∧ ∀ (X t u : ℝ) (a b : ℕ), 4 ≤ X → ok X a b t → ok X a b u →
  let F : ℝ → ℕ → ℂ := fun s n => f X s n * (Real.sqrt (X/(n:ℝ)) : ℂ)
  let Z : ℝ → ℂ := fun r => ∑ n ∈ J a b, F t n * e (2*Real.pi*(n:ℝ)*r)
  (∫ r in Set.Icc (-(1/2:ℝ)) (1/2), ‖Z r‖^2 * (if r = 0 then X else min X (1/|r|))) ≤ C*X*Real.log X^9 ∧
  ‖(∑ n ∈ J a b, ∑ m ∈ (J a b).filter (fun m : ℕ => (n:ℝ)+(m:ℝ) ≤ 2*X), F t n * F u m) / (X:ℂ)‖ ≤ C*Real.log X^9) := by
  intro e z J ok f hh
  obtain ⟨C,hC,h⟩ := hh
  refine ⟨1152*C,by positivity,?_⟩
  intro X t u a b hx ht hu F Z
  have hX : 0 < X := by linarith
  have hL : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  let B := C*X*Real.log X^8
  have hp : 0 ≤ B := by unfold B; positivity
  have hv (s : ℝ) (hs : ok X a b s) :
      (∫ x in nnI, ‖nnZ (Icc a b) (F s) x‖^2 * nnWeight X x) ≤ 192*B*Real.log X := by
    apply nnWeighted hx hp a b hs.1 hs.2.1 (f X s)
    intro k hk m hm hl
    rw [← nnDiscrete _ _ _ _ (fun n hn => (mem_Icc.mp hn).2)]
    have hk' : ok X a k s := ⟨hs.1,(mem_Icc.mp hk).1,
      (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans hs.2.2.1,hs.2.2.2⟩
    exact (h X s m a k hx hk' (by exact_mod_cast hm) hl).trans_eq (by unfold B; ring)
  constructor
  · refine (hv t ht).trans ?_
    unfold B
    nlinarith only [show 0 ≤ C*X*Real.log X^9 by positivity]
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hX,div_le_iff₀ hX]
    exact (nnPair hx (Icc a b) (F t) (F u) (hv t ht) (hv u hu)).trans_eq (by unfold B; ring)
