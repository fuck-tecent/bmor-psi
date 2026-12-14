import Conjectures.Goldbach.AlpogeWangPrimeBoxDecomposedSubintervalMean.Core

noncomputable section
open Finset Real
namespace PrimeBoxEstimate

theorem discrete_end {k : ℕ} (X l u : ℕ) (z : ℝ) (s : (Fin k → ℝ) → ℝ) :
    let P := (Finset.Icc ⌈z⌉₊ X).filter Nat.Prime
    (∑ n ∈ Finset.Ioc l u, log X *
      ∑ p ∈ (Fintype.piFinset (fun _ : Fin k => P)).filter (fun p => StrictMono p ∧ (∏ i, p i)=n),
        s (fun i => log (p i) / log n)) =
    log X * ∑ p ∈ Fintype.piFinset (fun _ : Fin k => P), shellScore z l u s (fun i => p i) := by
  classical
  intro P
  rw [tuple_sum_by_product,Finset.sum_filter]
  congr 1
  apply sum_congr rfl
  intro p hp
  have hcut (i) : z ≤ (p i:ℝ) := Nat.ceil_le.mp ((mem_Icc.mp (mem_filter.mp ((Fintype.mem_piFinset.mp hp) i)).1).1)
  have hm : StrictMono (fun i => (p i:ℝ)) ↔ StrictMono p := by
    exact ⟨fun h _ _ hij => Nat.cast_lt.mp (h hij),fun h _ _ hij => Nat.cast_lt.mpr (h hij)⟩
  have he : (fun i => (p i:ℝ)) ∈ active z l u ↔ StrictMono p ∧ (∏ i,p i) ∈ Ioc l u := by
    simp [active,hm,hcut,← Nat.cast_prod,Finset.mem_Ioc]
  by_cases h : StrictMono p ∧ (∏ i,p i) ∈ Ioc l u
  · simp only [ite_eq_left h,shellScore,Set.indicator_of_mem (he.mpr h),Nat.cast_prod]
    rfl
  · simp only [ite_eq_right h,shellScore,Set.indicator_of_notMem (mt he.mp h)]

end PrimeBoxEstimate
end

noncomputable section
open Finset Set MeasureTheory Real Filter
namespace PrimeBoxEstimate

private lemma ae_injective_coords {k : ℕ} :
    ∀ᵐ x : Fin k → ℝ, Function.Injective x := by
  have HH (i j : Fin k) (hij : i≠j) : ∀ᵐ x : Fin k → ℝ, x i ≠ x j := by
    let S : Submodule ℝ (Fin k → ℝ) := LinearMap.ker
      (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin k => ℝ) i - LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin k => ℝ) j)
    have hS : S ≠ ⊤ := by
      intro htop
      have hx : (Pi.single i 1 : Fin k → ℝ) ∈ S := by rw [htop]; trivial
      change (Pi.single i 1 : Fin k → ℝ) i - (Pi.single i 1 : Fin k → ℝ) j = 0 at hx
      simp [Pi.single_eq_of_ne hij.symm] at hx
    have hzero := Measure.addHaar_submodule volume S hS
    have hout : ∀ᵐ x : Fin k → ℝ, x ∉ S := by rw [ae_iff];simpa using hzero
    apply hout.mono
    intro x hx h
    exact hx (show x i - x j = 0 by rw [h,sub_self])
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ae_all_iff.mpr (HH i j)))] with x hx
  exact fun i j he => by_contra fun h => hx i j h he

def stripFn {k : ℕ} (z l u : ℝ) (s : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) :=
  let S := ∑ i, x i
  if exp S ∈ Set.Ioc l u then
    exp S * ((ordered k (log z/S)).indicator s (fun i => x i/S) * ∏ i, (x i)⁻¹)
  else 0

private lemma log_point {k : ℕ} {z l u : ℝ} (hz : 1<z) (hl : 1<l)
    (s : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) (hinj : Function.Injective x) :
    exp (∑ i, x i) * (shellScore z l u s (fun i => exp (x i)) * ∏ i, (x i)⁻¹) =
      stripFn z l u s x := by
  let S := ∑ i, x i
  have hn : normalized (fun i => exp (x i)) = fun i => x i / S := by
    funext i; simp [normalized,← Real.exp_sum,S]
  by_cases he : exp S ∈ Set.Ioc l u
  · have hS : 0<S := Real.exp_lt_exp.mp (by simpa using hl.trans he.1)
    have hactive : (fun i => exp (x i)) ∈ active z l u ↔ (fun i => x i / S) ∈ ordered k (log z/S) := by
      have hm : StrictMono (fun i => exp (x i)) ↔ Monotone (fun i => x i / S) := by
        constructor
        · intro hh i j hij
          exact div_le_div_of_nonneg_right (exp_le_exp.mp (hh.monotone hij)) hS.le
        · intro hh i j hij
          apply exp_lt_exp.mpr
          exact lt_of_le_of_ne ((div_le_div_iff_of_pos_right hS).mp (hh hij.le)) (fun h => hij.ne (hinj h))
      have hz' (i) : z ≤ exp (x i) ↔ log z/S ≤ x i/S := by
        rw [div_le_div_iff_of_pos_right hS,log_le_iff_le_exp (zero_lt_one.trans hz)]
      have hsum : ∑ i, x i/S = 1 := by rw [← sum_div];exact div_self hS.ne'
      simp only [active,ordered,Set.mem_ofPred_eq,← exp_sum,hm,hz',hsum,he.1,he.2,and_true,S]
    simp only [stripFn,he,ite_true,shellScore,S] at *
    by_cases ha : (fun i => exp (x i)) ∈ active z l u
    · simp [ha,hactive.mp ha,hn]
    · simp [ha,mt hactive.mpr ha]
  · have ha : (fun i => exp (x i)) ∉ active z l u := by
      intro h;apply he;simpa [S,exp_sum] using h.2.2
    simp [stripFn,he,shellScore,ha,S] at *

theorem product_to_strip {k : ℕ} {X t l u : ℝ} (hX : 8≤X) (ht : 0<t) (hl : X/4≤l) (hu : u≤X)
    (s : (Fin k → ℝ) → ℝ) :
    let z := (2*X)^t
    (∫ p, (∏ i, logDensity z X (p i)) * shellScore z l u s p) =
      ∫ x, stripFn z l u s x := by
  intro z
  have hz : 1<z := one_lt_rpow (by linarith) ht
  let F := fun x : Fin k → ℝ => shellScore z l u s (fun i => exp (x i))
  rw [← integral_congr_ae (f:=fun x => exp (∑ i, x i)*(F x * ∏ i,(x i)⁻¹))
    (ae_injective_coords.mono (fun x hx => log_point hz (by linarith) s x hx)), ← exp_density F]
  rw [← integral_indicator (by
    change MeasurableSet {x : Fin k → ℝ | ∀ i, 0 < x i}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i))]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : ∀ i, 0<p i
  · rw [Set.indicator_of_mem hp]
    have he : F (fun i => log (p i)) = shellScore z l u s p := by
      dsimp only [F];simp_rw [exp_log (hp _)]
    rw [he]
    by_cases ha : p ∈ active z l u
    · have hbox (i) : p i ∈ Set.Icc z X := ⟨ha.2.1 i,by
        apply le_trans _ (ha.2.2.2.trans hu)
        simpa only [max_eq_left (hz.le.trans (ha.2.1 _))] using Finset.le_prod_max_one (mem_univ i) p⟩
      simp [logDensity,hbox,mul_comm]
    · simp [shellScore,ha]
  · have ha : p ∉ active z l u := fun hh => hp (fun i => zero_lt_one.trans (hz.trans_le (hh.2.1 i)))
    rw [Set.indicator_of_notMem (s:={q : Fin k → ℝ | ∀ i, 0<q i}) hp];simp [shellScore,ha]

theorem strip_integrable {k : ℕ} {X t l u M : ℝ} (hX : 8≤X) (ht : 0<t) (hl : X/4≤l) (hu : u≤X)
    (s : (Fin k → ℝ) → ℝ) (hM : 0≤M) (hb : ∀ x ∈ ordered k t, |s x|≤M)
    (hm : Measurable ((ordered k t).indicator s)) : Integrable (stripFn ((2*X)^t) l u s) := by
  let z := (2*X)^t
  have hz : 1<z := one_lt_rpow (by linarith) ht
  have hz0 := log_pos hz
  let S : Set (Fin k → ℝ) := Set.Icc (fun _ => log z) (fun _ => log X)
  let B := X*M*(log z)⁻¹^k
  have hI : Integrable (S.indicator (fun _ => B)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (C:=B) (isCompact_Icc.measure_lt_top (μ:=volume)).ne)
  apply Integrable.congr _ (ae_injective_coords.mono (fun x hx => log_point hz (by linarith) s x hx))
  apply hI.mono' (by
    have hmf := measurable_shellScore hX ht hl hu s hm
    apply Measurable.aestronglyMeasurable
    exact (by fun_prop : Measurable (fun x : Fin k → ℝ => exp (∑ i,x i))).mul
      ((hmf.comp (by fun_prop)).mul (by fun_prop)))
  filter_upwards with x
  by_cases ha : (fun i => exp (x i)) ∈ active z l u
  · have hxlo (i) : log z ≤ x i := (log_le_iff_le_exp (zero_lt_one.trans hz)).mpr (ha.2.1 i)
    have hxhi (i) : x i ≤ log X := by
      apply (le_log_iff_exp_le (by linarith)).mpr
      apply le_trans _ (ha.2.2.2.trans hu)
      simpa only [max_eq_left (hz.le.trans (ha.2.1 _))] using Finset.le_prod_max_one (mem_univ i) (fun j => exp (x j))
    rw [Set.indicator_of_mem (s:=S) ⟨hxlo,hxhi⟩,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
    have hprod := prod_le_prod₀ (s:=univ) (f:=fun i => (x i)⁻¹) (g:=fun _ => (log z)⁻¹)
      (fun i _ => inv_nonneg.mpr (hz0.le.trans (hxlo i))) (fun i _ => inv_anti₀ hz0 (hxlo i))
    have he : exp (∑ i,x i) ≤ X := by simpa [exp_sum] using ha.2.2.2.trans hu
    rw [abs_of_nonneg (prod_nonneg (fun i _ => inv_nonneg.mpr (hz0.le.trans (hxlo i))))]
    dsimp only [B];rw [mul_assoc]
    exact mul_le_mul he (mul_le_mul (shellScore_bound hX ht hl hu s hM hb _) (by simpa using hprod)
      (prod_nonneg fun i _ => inv_nonneg.mpr (hz0.le.trans (hxlo i))) hM) (mul_nonneg (abs_nonneg _) (prod_nonneg fun i _ => inv_nonneg.mpr (hz0.le.trans (hxlo i)))) (by linarith)
  · simp only [shellScore,Set.indicator_of_notMem ha,zero_mul,mul_zero,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by dsimp [B];positivity) _

end PrimeBoxEstimate
end

noncomputable section
open Finset MeasureTheory Set Real
namespace PrimeBoxEstimate

private lemma moving_integrable {n : ℕ} {X t l u M : ℝ} (hX : 8≤X) (ht : 0<t) (hl : X/4≤l)
    (hlu : l≤u) (hu : u≤X) (hM : 0≤M) (s : (Fin (n+2) → ℝ) → ℝ)
    (hb : ∀ x ∈ ordered (n+2) t, |s x| ≤ M) (hm : Measurable ((ordered (n+2) t).indicator s)) :
    IntervalIntegrable (fun y => (log X/log y) * ∫ q, sliceWeight s (t*log (2*X)/log y) q) volume l u := by
  let T := fun y => t*log (2*X)/log y
  let p := slicePoint (k:=n+1) 1
  have hp : Measurable p := by
    apply Measurable.of_eval;intro i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [p,slicePoint,Fin.snoc_last];fun_prop
    · simpa [p,slicePoint] using measurable_pi_apply (X:=fun _ : Fin (n+1) => ℝ) j
  let S := {v : ℝ × (Fin (n+1) → ℝ) | ∀ i, T v.1 ≤ p v.2 i}
  have hS : MeasurableSet S := by
    dsimp only [S]; simp only [ofPred_forall]; apply MeasurableSet.iInter;intro i
    exact measurableSet_le (by dsimp [T];fun_prop) (((measurable_pi_apply i).comp hp).comp measurable_snd)
  let V := S.indicator (fun v => (ordered (n+2) t).indicator s (p v.2) * ∏ i,(p v.2 i)⁻¹)
  have hV : Measurable V := ((hm.comp (hp.comp measurable_snd)).mul
    (Finset.measurable_prod _ fun i _ => (((measurable_pi_apply i).comp hp).comp measurable_snd).inv)).indicator hS
  let g := fun y => (log X/log y) * ∫ q, V (y,q)
  have hg : Measurable g := (measurable_const.div measurable_log).mul hV.stronglyMeasurable.integral_prod_right'.measurable
  have he (y : ℝ) (hy : y ∈ Set.Icc l u) : sliceWeight s (T y) = fun q => V (y,q) := by
    have hyl := log_pos (show 1<y by linarith [hy.1])
    have hT : t ≤ T y := (le_div_iff₀ hyl).mpr
      (mul_le_mul_of_nonneg_left (log_le_log (by linarith [hy.1]) (by linarith [hy.2])) ht.le)
    funext q
    by_cases hx : p q ∈ ordered (n+2) (T y)
    · have hx0 : p q ∈ ordered (n+2) t := ⟨hx.1,fun i => hT.trans (hx.2.1 i),hx.2.2⟩
      have hq : (y,q) ∈ S := hx.2.1
      simp [sliceWeight,V,hq,hx0,hx,p] at *
    · by_cases hq : (y,q) ∈ S
      · have hx0 : p q ∉ ordered (n+2) t := fun hh => hx ⟨hh.1,hq,hh.2.2⟩
        simp [sliceWeight,V,hq,hx0,hx,p] at *
      · simp [sliceWeight,V,hq,hx,p] at *
  let μ := ∫ q, sliceWeight s t q
  let E := ((9*t*log 8+3*log 4)*(M*t⁻¹^(n+2)))/log X
  have hi : IntervalIntegrable g volume l u := by
    apply IntervalIntegrable.mono_fun (f:=fun _ : ℝ => |μ|+E) intervalIntegrable_const hg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_uIoc] with y hy
    rw [uIoc_of_le hlu] at hy
    have hy' : y∈Set.Icc l u := ⟨hy.1.le,hy.2⟩
    have hh := moving_slice_density ht hM hX (hl.trans hy.1.le) (hy.2.trans hu) s hb hm
    change |(log X/log y)*(∫ q, sliceWeight s (T y) q)-μ| ≤ E at hh
    rw [he y hy'] at hh
    change |g y| ≤ abs (|μ|+E)
    refine le_trans ?_ (le_abs_self _)
    calc |g y| = |(g y-μ)+μ| := by rw [sub_add_cancel]
         _ ≤ _ := abs_add_le .. 
         _ ≤ _ := by dsimp only [g] at *;linarith
  apply hi.congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  rw [uIoc_of_le hlu] at hy
  simp [g,he y ⟨hy.1.le,hy.2⟩,T]

theorem continuum_window {n : ℕ} {X t l u M : ℝ} (hX : 8≤X) (ht : 0<t) (hl : X/4≤l)
    (hlu : l≤u) (hu : u≤X) (hM : 0≤M) (s : (Fin (n+2) → ℝ) → ℝ)
    (hb : ∀ x ∈ ordered (n+2) t, |s x| ≤ M) (hm : Measurable ((ordered (n+2) t).indicator s)) :
    let z := (2*X)^t
    |log X*(∫ p, (∏ i, logDensity z X (p i)) * shellScore z l u s p) -
      (u-l)*(∫ q, sliceWeight s t q)| ≤
      ((9*t*log 8+3*log 4)*(M*t⁻¹^(n+2)))*X/log X := by
  intro z
  rw [product_to_strip hX ht hl hu,integral_sum_slice _ (strip_integrable hX ht hl hu s hM hb hm)]
  let g := fun y => (log X/log y)*(∫ q, sliceWeight s (t*log (2*X)/log y) q)
  have hl0 : 0<l := by linarith
  have hu0 := hl0.trans_le hlu
  have hzlog : log z = t*log (2*X) := log_rpow (by linarith) _
  have he (v : ℝ) : log X*(∫ q, stripFn z l u s (slicePoint v q)) =
      (Set.Ioc (log l) (log u)).indicator (fun v => g (exp v)*exp v) v := by
    have hsum (q : Fin (n+1) → ℝ) : ∑ i,slicePoint v q i=v := by rw [Fin.sum_univ_castSucc];simp [slicePoint]
    have hiff : exp v ∈ Set.Ioc l u ↔ v ∈ Set.Ioc (log l) (log u) := by
      simp [Set.mem_Ioc,log_lt_iff_lt_exp hl0,le_log_iff_exp_le hu0]
    by_cases hv : v ∈ Set.Ioc (log l) (log u)
    · have hv0 : 0<v := (log_pos (by linarith : 1<l)).trans hv.1
      simp only [stripFn,hsum,hiff.mpr hv,ite_true,integral_const_mul,indicator_of_mem hv]
      rw [normalize_slice hv0]
      simp only [g,log_exp,sliceWeight,hzlog]
      ring
    · simp [stripFn,hsum,hiff,hv]
  have heq := integral_congr_ae (ae_of_all volume he)
  rw [integral_const_mul] at heq
  rw [heq]
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le (log_le_log hl0 hlu)]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g:=g)
    (a:=log l) (b:=log u) continuous_exp.continuousOn (fun x _ => hasDerivAt_exp x)
      (fun x _ => (exp_pos x).le)
  simp only [Function.comp_apply,exp_log hl0,exp_log hu0] at hsub
  rw [hsub]
  exact moving_slice_window ht hM hX hl hlu hu s hb hm (moving_integrable hX ht hl hlu hu hM s hb hm)

end PrimeBoxEstimate
end

open PrimeBoxEstimate Real MeasureTheory Finset

private abbrev MeanStatement : Prop :=
by
  classical
  exact
    let ordered := fun (k : ℕ) (t : ℝ) =>
      {x : Fin k → ℝ | Monotone x ∧ (∀ i, t ≤ x i) ∧ (∑ i, x i)=1}
    let same := fun (k : ℕ) (W : Finset (Finset (Fin k) × ℚ)) (x y : Fin k → ℝ) =>
      ∀ wall ∈ W,
        (((∑ i ∈ wall.1, x i) < (wall.2 : ℝ)) ↔ ((∑ i ∈ wall.1, y i) < (wall.2 : ℝ))) ∧
        (((∑ i ∈ wall.1, x i) = (wall.2 : ℝ)) ↔ ((∑ i ∈ wall.1, y i) = (wall.2 : ℝ)))
    let scoreAt := fun (k X Z : ℕ) (score : (Fin k → ℝ) → ℝ) (n : ℕ) =>
      let primes := (Finset.Icc Z X).filter Nat.Prime
      let tuples : Finset (Fin k → ℕ) :=
        (Fintype.piFinset (fun _ : Fin k => primes)).filter
          (fun p => StrictMono p ∧ (∏ i, p i)=n)
      Real.log (X : ℝ) * ∑ p ∈ tuples, score (fun i => Real.log (p i : ℝ)/Real.log (n : ℝ))
    let zeroLine := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    zeroLine →
    ∀ (t : ℝ) (k : ℕ), 1/15 < t → t < 1/6 → ∀ (hkpos : 0 < k), (k : ℝ)*t ≤ 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (X l u : ℕ) (W : Finset (Finset (Fin k) × ℚ))
          (score : (Fin k → ℝ) → ℝ) (M : ℝ),
          8 ≤ X → (X : ℝ)/4 ≤ (l : ℝ) → l ≤ u → u ≤ X → 0 ≤ M →
          (∀ x ∈ ordered k t, |score x| ≤ M) →
          (∀ x ∈ ordered k t, ∀ y ∈ ordered k t, same k W x y → score x = score y) →
          let Z : ℕ := ⌈(2*(X : ℝ))^t⌉₊
          let V := scoreAt k X Z score
          let μ : ℝ := if hk : k = 1 then score (fun _ => 1) else
            ∫ z : (Fin (k-1) → ℝ),
              let hdim : (k-1)+1 = k := by omega
              let x' : Fin ((k-1)+1) → ℝ := Fin.snoc (α := fun _ => ℝ) z (1-∑ j, z j)
              let x : Fin k → ℝ := fun i => x' (Fin.cast hdim.symm i)
              if x ∈ ordered k t then score x * (∏ i, (x i)⁻¹) else 0
          |(∑ n ∈ Finset.Ioc l u, V n)-((u : ℝ)-(l : ℝ))*μ| ≤
            C*M*((W.card : ℝ)+1)*(X : ℝ)/Real.log (X : ℝ)

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxDecomposedSubintervalMean : MeanStatement := by
  classical
  intro hGRH t k ht ht6 hk _
  cases k with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      obtain ⟨C,hC,H⟩ := one_dim_subinterval hGRH
      refine ⟨C,hC,?_⟩
      intro X l u W s M hX hl hlu hu hM hb _ Z V μ
      have hs : |s (fun _ => 1)| ≤ M := hb _ ⟨monotone_const,fun _ => by dsimp;linarith,by simp⟩
      simpa only [μ,↓reduceDIte] using H t X l u W s M ht6.le hX hl hlu hu hM hs
    | succ n =>
      have ht0 : 0<t := by linarith
      obtain ⟨C,hC,H⟩ := shell_comparison (n+1) hGRH t ht0 ht6.le
      let D := (9*t*log 8+3*log 4)*t⁻¹^(n+2)
      have hD : 0≤D := by dsimp [D];positivity
      refine ⟨C+D,by linarith,?_⟩
      intro X l u W s M hX hl hlu hu hM hb hc Z V μ
      let z := (2*(X:ℝ))^t
      let P := (Icc ⌈z⌉₊ X).filter Nat.Prime
      let f := shellScore z l u s
      let A := ∑ p ∈ Fintype.piFinset (fun _ : Fin (n+2) => P), f (fun i => p i)
      let B := ∫ p, (∏ i, logDensity z X (p i))*f p
      have hAB : |A-B| ≤ C*(W.card+1)*M*X/(log X)^2 := H X l u W s M hX hl hu hM hb hc
      have hXR : 8≤(X:ℝ) := by exact_mod_cast hX
      have hL := log_pos (show 1<(X:ℝ) by linarith)
      have hB := continuum_window hXR ht0 hl (Nat.cast_le.mpr hlu) (Nat.cast_le.mpr hu) hM s hb (measurable_score t W s hc)
      have hV : (∑ v ∈ Finset.Ioc l u, V v) = log X * A := discrete_end X l u z s
      have hμ : μ = ∫ q, sliceWeight s t q := by
        dsimp only [μ]
        rw [dite_eq_right (by omega)]
        apply integral_congr_ae;filter_upwards with q
        split
        next h =>
          change slicePoint 1 q ∈ ordered (n+2) t at h
          rw [sliceWeight, Set.indicator_of_mem h]
          rfl
        next h =>
          change slicePoint 1 q ∉ ordered (n+2) t at h
          simp only [sliceWeight, Set.indicator_of_notMem h, zero_mul]
      rw [hV,hμ]
      refine (abs_sub_le (log X*A) (log X*B) _).trans ?_
      rw [← mul_sub,abs_mul,abs_of_pos hL]
      apply (add_le_add (mul_le_mul_of_nonneg_left hAB hL.le) hB).trans
      have hh : D*M ≤ D*((W.card:ℝ)+1)*M := by
        apply mul_le_mul_of_nonneg_right _ hM
        exact le_mul_of_one_le_right hD (by linarith [Nat.cast_nonneg (α:=ℝ) W.card])
      dsimp only [D] at *
      field_simp
      simp only [one_div] at *
      nlinarith only [hh]
