import Mathlib

open MeasureTheory Set Finset

private theorem unit_bound (f : ℝ → ℝ) (B : ℝ) (h : ∀ x ∈ Set.Ioc (0 : ℝ) 1, |f x| ≤ B) :
    |∫ x in Set.Ioc (0 : ℝ) 1, f x| ≤ B := by
  simpa [Real.volume_real_Ioc,Real.norm_eq_abs] using
    norm_setIntegral_le_of_norm_le_const (μ := volume) (f := f) measure_Ioc_lt_top
      (fun x hx => (Real.norm_eq_abs _).trans_le (h x hx))

private theorem unit_integrable (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (h : ∀ x, |f x| ≤ B) :
    IntegrableOn f (Set.Ioc (0 : ℝ) 1) :=
  (integrableOn_const (C := B) measure_Ioc_lt_top.ne).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (h x))

private theorem unit_shift (f : ℝ → ℝ) (a : ℝ) :
    (∫ x in Set.Ioc (a-1) a, f x) = ∫ t in Set.Ioc (0 : ℝ) 1, f (t+(a-1)) := by
  have h := intervalIntegral.integral_comp_add_right (a:=0) (b:=1) f (a-1)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by linarith)] at h
  simpa using h.symm


theorem Conjectures.Goldbach.AlpogeWangPrimeBoxCellAverageRampVariation :
by
  classical
  exact
    ∀ (X : ℕ) (G w : ℝ → ℝ) (M K : ℝ),
      8 ≤ X → 0 ≤ M → 0 ≤ K →
      (∀ x, |G x| ≤ M) → (∀ x y, |G x-G y| ≤ K*|x-y|) →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      Function.support w ⊆ Set.Icc ((X : ℝ)/4) (X : ℝ) →
      (∀ x y, |w x-w y| ≤ (1000/(X : ℝ))*|x-y|) →
      let ρ := fun n : ℕ => w (n : ℝ) *
        ∫ y in Set.Ioc ((n : ℝ)-1) (n : ℝ), G (Real.log y/Real.log (X : ℝ))
      |ρ (2*X)| + (∑ n ∈ Finset.Ico 1 (2*X), |ρ (n+1)-ρ n|) ≤
        2000*M + 16*K/Real.log (X : ℝ) ∧
      (∀ n ∈ Finset.Icc 1 (2*X),
        |ρ n-w (n : ℝ)*G 1| ≤ K*Real.log 8/Real.log (X : ℝ)) := by
  classical
  intro X G w M K hX hM hK hG hLip hw hsup hwLip
  let A : ℝ := X
  let L := Real.log A
  have hA : 8 ≤ A := by dsimp [A]; exact_mod_cast hX
  have hAp : 0 < A := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  let f := fun (n : ℕ) (t : ℝ) => G (Real.log (t+((n:ℝ)-1))/L)
  let b := fun n : ℕ => ∫ t in Set.Ioc (0:ℝ) 1, f n t
  have hGc : Continuous G :=
    (LipschitzWith.of_dist_le_mul (K:=⟨K,hK⟩) fun x y => by rw [Real.dist_eq,Real.dist_eq]; exact hLip x y).continuous
  have hf (n : ℕ) : IntegrableOn (f n) (Set.Ioc (0:ℝ) 1) :=
    unit_integrable _ (hGc.measurable.comp (by fun_prop)) M (fun _ => hG _)
  have hb (n : ℕ) : |b n| ≤ M := unit_bound _ _ fun _ _ => hG _
  have hsupp (n : ℕ) (hn : w (n:ℝ) ≠ 0) : A/4 ≤ (n:ℝ) ∧ (n:ℝ) ≤ A := hsup hn
  let R := fun n : ℕ => w (n:ℝ)*b n
  have hrepr (n : ℕ) : w (n:ℝ)*(∫ y in Set.Ioc ((n:ℝ)-1) (n:ℝ), G (Real.log y/Real.log (X:ℝ))) = R n := by
    unfold R b f L A
    rw [unit_shift]
  dsimp only
  simp_rw [hrepr]
  have hinc (n : ℕ) : |R (n+1)-R n| ≤ 1000/A*M + K*(8/A)/L := by
    have hd : |w ((n+1:ℕ):ℝ)-w (n:ℝ)| ≤ 1000/A := by
      simpa [A] using hwLip ((n+1:ℕ):ℝ) (n:ℝ)
    have h1 := mul_le_mul hd (hb (n+1)) (abs_nonneg _) (by positivity)
    have h2 : |w (n:ℝ)*(b (n+1)-b n)| ≤ K*(8/A)/L := by
      by_cases hz : w (n:ℝ) = 0
      · rw [hz,zero_mul,abs_zero]; positivity
      have hs := hsupp n hz
      have hj : |b (n+1)-b n| ≤ K*(8/A)/L := by
        unfold b
        rw [← integral_sub (hf (n+1)) (hf n)]
        apply unit_bound
        intro t ht
        let y := t+((n:ℝ)-1)
        have hy : A/8 ≤ y := by dsimp [y]; linarith [ht.1, hs.1]
        have hyp : 0 < y := by linarith
        have hlog : Real.log (y+1)-Real.log y ≤ 8/A := by
          rw [← Real.log_div (by positivity) hyp.ne']
          apply (Real.log_le_sub_one_of_pos (by positivity)).trans
          apply (le_div_iff₀ hAp).mpr
          field_simp
          linarith
        have hy' : 0 ≤ Real.log (y+1)-Real.log y :=
          sub_nonneg.mpr (Real.log_le_log hyp (by linarith))
        have ht' : t+(((n+1:ℕ):ℝ)-1) = y+1 := by dsimp [y]; push_cast; ring
        dsimp only [f]
        rw [ht']
        apply (hLip _ _).trans
        change K*|Real.log (y+1)/L-Real.log y/L| ≤ _
        rw [← sub_div,abs_div,abs_of_nonneg hy',abs_of_pos hL,mul_div_assoc]
        gcongr
      rw [abs_mul,abs_of_nonneg (hw _).1]
      exact (mul_le_mul_of_nonneg_right (hw _).2 (abs_nonneg _)).trans (by simpa using hj)
    dsimp only [R]
    rw [show w ((n+1:ℕ):ℝ)*b (n+1)-w (n:ℝ)*b n =
      (w ((n+1:ℕ):ℝ)-w (n:ℝ))*b (n+1)+w (n:ℝ)*(b (n+1)-b n) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add h1 h2
  constructor
  · have hz : w ((2*X:ℕ):ℝ) = 0 := by
      by_contra h
      have hs := (hsupp (2*X) h).2
      change _ ≤ (X:ℝ) at hs
      push_cast at hs
      dsimp [A] at hA
      linarith
    simp only [R,hz,zero_mul,abs_zero,zero_add]
    calc
      _ ≤ ∑ _n ∈ Finset.Ico 1 (2*X), (1000/A*M+K*(8/A)/L) := Finset.sum_le_sum fun n _ => hinc n
      _ ≤ (2*A)*(1000/A*M+K*(8/A)/L) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [A]
        exact_mod_cast (show (Finset.Ico 1 (2*X)).card ≤ 2*X by simp)
      _ = _ := by change _ = 2000*M+16*K/L; field_simp; ring
  · intro n _
    by_cases hz : w (n:ℝ) = 0
    · simp only [R,hz,zero_mul,sub_zero,abs_zero]
      positivity
    have hs := hsupp n hz
    have hj : |b n-G 1| ≤ K*Real.log 8/L := by
      have hc : (∫ _t in Set.Ioc (0:ℝ) 1, G 1) = G 1 := by simp [Real.volume_real_Ioc]
      unfold b
      rw [← hc,← integral_sub (hf n) (integrableOn_const measure_Ioc_lt_top.ne)]
      apply unit_bound
      intro t ht
      let y := t+((n:ℝ)-1)
      have hy : A/8 ≤ y := by dsimp [y]; linarith [ht.1,hs.1]
      have hyp : 0 < y := by linarith
      have hyA : y ≤ A := by dsimp [y]; linarith [ht.2,hs.2]
      have hly : Real.log y ≤ L := Real.log_le_log hyp hyA
      have hl8 : L-Real.log y ≤ Real.log 8 := by
        dsimp [L]; rw [← Real.log_div hAp.ne' hyp.ne']
        exact Real.log_le_log (by positivity) ((div_le_iff₀ hyp).mpr (by linarith))
      apply (hLip _ _).trans
      change K*|Real.log y/L-1| ≤ _
      rw [show Real.log y/L-1 = (Real.log y-L)/L by field_simp,
        abs_div,abs_of_pos hL,abs_of_nonpos (sub_nonpos.mpr hly),mul_div_assoc]
      gcongr
      linarith
    dsimp only [R]
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw _).1]
    exact (mul_le_mul_of_nonneg_right (hw _).2 (abs_nonneg _)).trans (by simpa using hj)
