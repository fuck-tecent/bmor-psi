import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Rough2

section

open Filter ArithmeticFunction Finset
open scoped Classical Topology ArithmeticFunction Moebius
noncomputable section
variable [hRHFact : Fact RiemannHypothesis]
include hRHFact

open B33CopiedB22Aux
namespace B33CopiedB22TiltedBands

noncomputable section

open B33CopiedB22SquarefreeCount B33CopiedB22PrimeProduct

theorem squarefree_dyadic_harmonic {f : ℕ → ℝ} {K : ℝ} (hf : ∀ p, 0 ≤ f p)
    (hK : 0 ≤ K) (hfK : ∀ p, p.Prime → f p ≤ K)
    (hfs : ∀ p, p.Prime → f p ≤ Real.sqrt (p : ℝ))
    (Y : ℕ) (hY : 2 ≤ Y) :
    (∑ m ∈ Ioc (Y/2) Y, squarefreeWeight f m/(m : ℝ)) ≤
      ((8+4*K*Real.log 4)/Real.log (Y : ℝ)) *
        ∏ p ∈ (Ioc 0 Y).filter Nat.Prime, (1+f p/(p : ℝ)) := by
  let x : ℝ := Y
  let P := ∏ p ∈ (Ioc 0 Y).filter Nat.Prime, (1+f p/(p : ℝ))
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : 1 < x := by dsimp [x]; exact_mod_cast (show 1 < Y by omega)
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hP : 1 ≤ P := by
    exact one_le_prod₀ (fun p _ => le_add_of_nonneg_right (div_nonneg (hf p) (Nat.cast_nonneg _)))
  have hm (m : ℕ) (hm : m ∈ Ioc (Y/2) Y) : x/2 ≤ (m : ℝ) := by
    obtain ⟨hm,hmY⟩ := mem_Ioc.mp hm
    have hN : Y ≤ m*2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp hm |>.le
    have hr : x ≤ (m : ℝ)*2 := by dsimp [x]; exact_mod_cast hN
    linarith
  have hSmall : 2*(Real.sqrt x*Real.sqrt (Real.sqrt x))/x ≤ 8/Real.log x := by
    have hE : Real.sqrt x*Real.sqrt (Real.sqrt x) = x^(3/4 : ℝ) := by
      simp only [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul hx.le,
        ← Real.rpow_add hx]
      norm_num
    rw [hE]
    have hLogBound := Real.log_le_rpow_div hx.le (show (0 : ℝ) < 1/4 by norm_num)
    apply (le_div_iff₀ hlog).mpr
    have he : 2*x^(3/4 : ℝ)/x = 2*(x^(1/4 : ℝ))⁻¹ := by
      have hxmain := Real.rpow_add hx (3/4 : ℝ) (1/4 : ℝ)
      rw [show (3/4 : ℝ)+1/4=1 by ring,Real.rpow_one] at hxmain
      calc
        _ = 2*x^(3/4 : ℝ)/(x^(3/4 : ℝ)*x^(1/4 : ℝ)) := by conv_lhs => enter [2]; rw [hxmain]
        _ = _ := by field_simp
    rw [he]
    have hpow := Real.rpow_pos_of_pos hx (1/4 : ℝ)
    have hM := mul_le_mul_of_nonneg_left hLogBound (show 0 ≤ 2*(x^(1/4 : ℝ))⁻¹ by positivity)
    refine hM.trans_eq ?_
    field_simp
    norm_num
  calc
    _ ≤ ∑ m ∈ Ioc (Y/2) Y, (2/x)*squarefreeWeight f m := by
      refine sum_le_sum fun m hm' => ?_
      calc
        _ ≤ squarefreeWeight f m/(x/2) := div_le_div_of_nonneg_left
          (weight_nonneg hf _) (by positivity) (hm m hm')
        _ = _ := by ring
    _ ≤ (2/x)*∑ m ∈ Ioc 0 Y, squarefreeWeight f m := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le _)) (fun m _ _ => weight_nonneg hf m))
        (by positivity)
    _ ≤ (2/x)*(Real.sqrt x*Real.sqrt (Real.sqrt x)+(2*K*Real.log 4*x/Real.log x)*P) :=
      mul_le_mul_of_nonneg_left (squarefree_count_le hf hK hfK hfs Y (by omega)) (by positivity)
    _ = 2*(Real.sqrt x*Real.sqrt (Real.sqrt x))/x + (4*K*Real.log 4/Real.log x)*P := by
      field_simp
      ring
    _ ≤ (8/Real.log x)*P+(4*K*Real.log 4/Real.log x)*P := by
      exact add_le_add (hSmall.trans (le_mul_of_one_le_right (by positivity) hP)) le_rfl
    _ = _ := by dsimp only [P,x]; ring

theorem correction_dyadic_band {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ C > (0 : ℝ), ∀ (Z Y : ℕ), 2 ≤ Z → Z ≤ Y → ∀ f : ℕ → ℝ,
      (∀ p, 0 ≤ f p) → (∀ p, f p ≤ 1-u) → (∀ p ≤ Z, f p = 0) →
      (∑ m ∈ Ioc (Y/2) Y, squarefreeWeight f m/(m : ℝ)) ≤
        C / Real.log (Z : ℝ) * (Real.log (Y : ℝ)/Real.log (Z : ℝ))^(-u) := by
  obtain ⟨M,hM,hproduct⟩ := prime_interval_tilt_product
  have hcap : 0 ≤ 1-u := by linarith
  refine ⟨(8+4*(1-u)*Real.log 4)*Real.exp (M*(1-u)),by positivity,?_⟩
  intro Z Y hZ hZY f hf hfu hzero
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hYr : (2 : ℝ) ≤ Y := by exact_mod_cast hZ.trans hZY
  have hlgZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by linarith)
  have hlgY : 0 < Real.log (Y : ℝ) := Real.log_pos (by linarith)
  have hsqrt (p : ℕ) (hp : p.Prime) : f p ≤ Real.sqrt (p : ℝ) := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hs := Real.sqrt_le_sqrt hp'
    rw [Real.sqrt_one] at hs
    exact (hfu p).trans ((by linarith : 1-u ≤ 1).trans hs)
  have hE :
      (∏ p ∈ (Ioc 0 Y).filter Nat.Prime, (1+f p/(p : ℝ))) ≤
        Real.exp (M*(1-u)) * (Real.log (Y : ℝ)/Real.log (Z : ℝ))^(1-u) := by
    have hsubset : intervalPrimes Z Y ⊆ (Ioc 0 Y).filter Nat.Prime := by
      intro p hp
      change p ∈ (Ioc Z Y).filter Nat.Prime at hp
      obtain ⟨hpI,hpP⟩ := mem_filter.mp hp
      obtain ⟨hp₀,hpY⟩ := mem_Ioc.mp hpI
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hp₀,hpY⟩,hpP⟩
    have he :
        (∏ p ∈ intervalPrimes Z Y, (1+f p/(p : ℝ))) =
          ∏ p ∈ (Ioc 0 Y).filter Nat.Prime, (1+f p/(p : ℝ)) := by
      refine prod_subset hsubset fun p hp hx => ?_
      have hp' := mem_filter.mp hp
      have hpZ : p ≤ Z := by
        by_contra! h
        exact hx (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,(mem_Ioc.mp hp'.1).2⟩,hp'.2⟩)
      simp [hzero p hpZ]
    rw [← he]
    exact (prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (div_nonneg (hf p) (Nat.cast_nonneg _))) (fun p _ =>
      (add_le_add) le_rfl (div_le_div_of_nonneg_right (hfu p) (Nat.cast_nonneg _)))).trans
        (hproduct Z Y hZ hZY (1-u) hcap)
  have hs : (∑ m ∈ Ioc (Y/2) Y, squarefreeWeight f m/(m : ℝ)) ≤
      ((8+4*(1-u)*Real.log 4)/Real.log (Y : ℝ))*
        (Real.exp (M*(1-u))*(Real.log (Y : ℝ)/Real.log (Z : ℝ))^(1-u)) :=
    (squarefree_dyadic_harmonic hf hcap (fun p _ => hfu p) hsqrt Y (by omega)).trans
      (mul_le_mul_of_nonneg_left hE (by positivity))
  refine hs.trans_eq ?_
  have hr : 0 < Real.log (Y : ℝ)/Real.log (Z : ℝ) := div_pos hlgY hlgZ
  rw [sub_eq_add_neg (1 : ℝ) u, Real.rpow_add hr,Real.rpow_one]
  field_simp

end
end B33CopiedB22TiltedBands

namespace B33CopiedB22RoughLogBands

noncomputable section

open B33CopiedB22SquarefreeCount B33CopiedB22TiltedBands

private def dyadicIndex (b : ℕ) : ℕ := Nat.log 2 (b-1)+1

private theorem dyadicIndex_mem {b : ℕ} (hb : 2 ≤ b) :
    b ∈ Ioc (2^dyadicIndex b/2) (2^dyadicIndex b) ∧ 2^dyadicIndex b ≤ 2*b := by
  have hb' : b-1 ≠ 0 := by omega
  have hlo := Nat.pow_log_le_self 2 hb'
  have hup := Nat.lt_pow_succ_log_self (show 1 < (2 : ℕ) by decide) (b-1)
  have he : 2^dyadicIndex b = 2^(Nat.log 2 (b-1))*2 := by rw [dyadicIndex,pow_succ]
  have hhalf : 2^dyadicIndex b/2 = 2^(Nat.log 2 (b-1)) := by
    rw [he,Nat.mul_div_cancel _ (by decide : (0 : ℕ) < 2)]
  exact ⟨mem_Ioc.mpr ⟨by omega,by dsimp only [dyadicIndex]; omega⟩,by omega⟩

theorem card_nat_of_real_span (s : Finset ℕ) {lo hi : ℝ} (hI : lo ≤ hi)
    (hs : ∀ k ∈ s, lo ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi) :
    (s.card : ℝ) ≤ hi-lo+1 := by
  by_cases h : s.Nonempty
  · let L := s.min' h
    let H := s.max' h
    have hl := hs L (min'_mem _ _)
    have hh := hs H (max'_mem _ _)
    have hLH : L ≤ H := min'_le _ _ (max'_mem _ _)
    have hsub : s ⊆ Icc L H := fun k hk => mem_Icc.mpr ⟨min'_le _ _ hk,le_max' _ _ hk⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hcr : (s.card : ℝ) ≤ ((H+1-L : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub (hLH.trans (Nat.le_succ _)), Nat.cast_succ] at hcr
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    linarith

theorem squarefree_log_band_of_dyadic (Z J : ℕ) (hZ : 2 ≤ Z) (V : ℝ)
    (hV : Real.log (Z : ℝ) ≤ V) (hVJ : V ≤ Real.log (J : ℝ))
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (B : ℝ) (hB : 0 ≤ B)
    (hDyad : ∀ Y : ℕ, Z ≤ Y → V ≤ Real.log (Y : ℝ) →
      (∑ b ∈ Ioc (Y/2) Y, squarefreeWeight f b/(b : ℝ)) ≤ B) :
    (∑ b ∈ (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ)),
      squarefreeWeight f b/(b : ℝ)) ≤
      ((Real.log (J : ℝ)-V)/Real.log 2+2)*B := by
  let A := (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ))
  let K := (range (Nat.log 2 J+2)).filter
    (fun j : ℕ => V ≤ (j : ℝ)*Real.log 2 ∧ (j : ℝ)*Real.log 2 ≤ Real.log (J : ℝ)+Real.log 2)
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hlogZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by linarith)
  have hV₀ : 0 < V := hlogZ.trans_le hV
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ₀ : (0 : ℝ) < J := by
    by_contra! h
    have hZ' : (J : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hZ',Real.log_zero] at hVJ
    linarith
  have hchoose (b : ℕ) (hb : b ∈ A) :
      dyadicIndex b ∈ K ∧ b ∈ Ioc (2^dyadicIndex b/2) (2^dyadicIndex b) := by
    obtain ⟨hbI,hbV⟩ := mem_filter.mp hb
    obtain ⟨hb₀,hbJ⟩ := mem_Ioc.mp hbI
    have hb2 : 2 ≤ b := by
      by_contra! h
      have he : b=1 := by omega
      rw [he,Nat.cast_one,Real.log_one] at hbV
      linarith
    obtain ⟨hM,hUp⟩ := dyadicIndex_mem hb2
    have h2b : (0 : ℝ) < b := by positivity
    have hY₀ : (0 : ℝ) < ((2^dyadicIndex b : ℕ) : ℝ) := by positivity
    have hYup : ((2^dyadicIndex b : ℕ) : ℝ) ≤ 2*(J : ℝ) := by
      exact_mod_cast hUp.trans (Nat.mul_le_mul_left 2 hbJ)
    have hL := Real.log_le_log h2b (show (b : ℝ) ≤ ((2^dyadicIndex b : ℕ) : ℝ) by
      exact_mod_cast (mem_Ioc.mp hM).2)
    have hH := Real.log_le_log hY₀ hYup
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hL hH
    rw [Real.log_mul (by norm_num) hJ₀.ne'] at hH
    have hJlog := Nat.log_mono_right (b := 2) (show b-1 ≤ J from (Nat.sub_le _ _).trans hbJ)
    refine ⟨mem_filter.mpr ⟨mem_range.mpr ?_,hbV.trans hL,by linarith⟩,hM⟩
    dsimp [dyadicIndex]
    omega
  have hcard : (K.card : ℝ) ≤ (Real.log (J : ℝ)-V)/Real.log 2+2 := by
    have h₁ : V/Real.log 2 ≤ (Real.log (J : ℝ)+Real.log 2)/Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) hlog2.le
    have h := card_nat_of_real_span K h₁ (fun j hj =>
      ⟨(div_le_iff₀ hlog2).mpr (mem_filter.mp hj).2.1,
        (le_div_iff₀ hlog2).mpr (mem_filter.mp hj).2.2⟩)
    refine h.trans_eq ?_
    field_simp
    ring
  rw [← sum_fiberwise_of_maps_to (fun b hb => (hchoose b hb).1)]
  calc
    _ ≤ ∑ j ∈ K, B := by
      refine sum_le_sum fun j hj => ?_
      let Y := 2^j
      have hlogY : Real.log (Y : ℝ) = (j : ℝ)*Real.log 2 := by
        dsimp [Y]; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      have hlogY' := (mem_filter.mp hj).2.1
      rw [← hlogY] at hlogY'
      have hY : Z ≤ Y := by
        exact_mod_cast (Real.log_le_log_iff (by positivity : (0 : ℝ) < Z)
          (by dsimp [Y]; positivity)).mp (hV.trans hlogY')
      have hsub : A.filter (fun b => dyadicIndex b=j) ⊆ Ioc (Y/2) Y := by
        intro b hb
        obtain ⟨hA,he⟩ := mem_filter.mp hb
        simpa only [he] using (hchoose b hA).2
      calc
        _ ≤ ∑ b ∈ Ioc (Y/2) Y, squarefreeWeight f b/(b : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => div_nonneg (weight_nonneg hf _) (Nat.cast_nonneg _))
        _ ≤ B := hDyad Y hY hlogY'
    _ = (K.card : ℝ)*B := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hB

theorem squarefree_log_band_decay {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ C > (0 : ℝ), ∀ (Z J : ℕ), 2 ≤ Z → ∀ V : ℝ, Real.log (Z : ℝ) ≤ V →
      V ≤ Real.log (J : ℝ) → ∀ f : ℕ → ℝ,
      (∀ p, 0 ≤ f p) → (∀ p, f p ≤ 1-u) → (∀ p ≤ Z, f p=0) →
      (∑ b ∈ (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ)),
        squarefreeWeight f b/(b : ℝ)) ≤
        ((Real.log (J : ℝ)-V)/Real.log 2+2) *
          (C/Real.log (Z : ℝ)*(V/Real.log (Z : ℝ))^(-u)) := by
  obtain ⟨C,hC,hDyad⟩ := correction_dyadic_band hu hu'
  refine ⟨C,hC,fun Z J hZ V hV hVJ f hf hfu hz => ?_⟩
  have hlogZ : 0 < Real.log (Z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hV₀ : 0 < V := hlogZ.trans_le hV
  apply squarefree_log_band_of_dyadic Z J hZ V hV hVJ f hf _ (by positivity)
  intro Y hY hVY
  refine (hDyad Z Y hZ hY f hf hfu hz).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (div_pos hV₀ hlogZ)
      (div_le_div_of_nonneg_right hVY hlogZ.le) (neg_nonpos.mpr hu)) (by positivity)

end
end B33CopiedB22RoughLogBands

namespace B33CopiedB22PositiveTiltBands

noncomputable section

open B33CopiedB22SquarefreeCount B33CopiedB22TiltedBands B33CopiedB22PrimeProduct B33CopiedB22RoughLogBands

theorem mixed_prime_product {v : ℝ} (hv : 0 ≤ v) :
    ∃ C > (0 : ℝ), ∀ Z K Y : ℕ, 2 ≤ Z → Z ≤ K → K ≤ Y →
      ∀ f : ℕ → ℝ, (∀ p, 0 ≤ f p) → (∀ p ≤ Z, f p = 0) →
      (∀ p ≤ K, f p ≤ v) → (∀ p, K < p → f p ≤ 1) →
      (∏ p ∈ (Ioc 0 Y).filter Nat.Prime, (1+f p/(p : ℝ))) ≤
        C*(Real.log (Y : ℝ)/Real.log (Z : ℝ))*
          (Real.log (K : ℝ)/Real.log (Z : ℝ))^(v-1) := by
  obtain ⟨A,hA,hP⟩ := prime_interval_tilt_product
  refine ⟨Real.exp (A*v)*Real.exp A,by positivity,?_⟩
  intro Z K Y hZ hZK hKY f hf hz hvK hvY
  have hZY := hZK.trans hKY
  have hsub : intervalPrimes Z Y ⊆ (Ioc 0 Y).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpI,hp⟩ := mem_filter.mp hp
    obtain ⟨hpZ,hpY⟩ := mem_Ioc.mp hpI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hpZ,hpY⟩,hp⟩
  have he : (∏ p ∈ intervalPrimes Z Y, (1+f p/(p : ℝ))) =
      ∏ p ∈ (Ioc 0 Y).filter Nat.Prime, (1+f p/(p : ℝ)) := by
    refine prod_subset hsub fun p hp hout => ?_
    have hpI := mem_filter.mp hp
    have hpZ : p ≤ Z := by
      by_contra! h
      exact hout (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,(mem_Ioc.mp hpI.1).2⟩,hpI.2⟩)
    simp [hz p hpZ]
  have hu : intervalPrimes Z K ∪ intervalPrimes K Y = intervalPrimes Z Y := by
    ext p
    simp only [intervalPrimes,mem_union,mem_filter,mem_Ioc]
    constructor
    · rintro (⟨⟨hlo,hhi⟩,hp⟩ | ⟨⟨hlo,hhi⟩,hp⟩)
      · exact ⟨⟨hlo,hhi.trans hKY⟩,hp⟩
      · exact ⟨⟨hZK.trans_lt hlo,hhi⟩,hp⟩
    · rintro ⟨⟨hlo,hhi⟩,hp⟩
      by_cases h : p ≤ K
      · exact Or.inl ⟨⟨hlo,h⟩,hp⟩
      · exact Or.inr ⟨⟨lt_of_not_ge h,hhi⟩,hp⟩
  have hd : Disjoint (intervalPrimes Z K) (intervalPrimes K Y) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hp).1).2) (mem_Ioc.mp (mem_filter.mp hq).1).1
  rw [← he,← hu,prod_union hd]
  have h0 : ∀ p, 0 ≤ 1+f p/(p : ℝ) := fun p =>
    (add_nonneg) zero_le_one (div_nonneg (hf p) (Nat.cast_nonneg _))
  have hleft := (prod_le_prod₀ (s := intervalPrimes Z K) (fun p _ => h0 p)
    (fun p hp => add_le_add le_rfl
      (div_le_div_of_nonneg_right (hvK p (mem_Ioc.mp (mem_filter.mp hp).1).2)
        (Nat.cast_nonneg _)))).trans (hP Z K hZ hZK v hv)
  have hright := (prod_le_prod₀ (s := intervalPrimes K Y) (fun p _ => h0 p)
    (fun p hp => add_le_add le_rfl
      (div_le_div_of_nonneg_right (hvY p (mem_Ioc.mp (mem_filter.mp hp).1).1)
        (Nat.cast_nonneg _)))).trans (hP K Y (hZ.trans hZK) hKY 1 zero_le_one)
  have hlogZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  calc
    _ ≤ (Real.exp (A*v)*(Real.log (K : ℝ)/Real.log (Z : ℝ))^v)*
        (Real.exp (A*1)*(Real.log (Y : ℝ)/Real.log (K : ℝ))^(1 : ℝ)) :=
      mul_le_mul hleft hright (prod_nonneg fun p _ => h0 p) (by positivity)
    _ = _ := by
      rw [Real.rpow_one,mul_one,sub_eq_add_neg,Real.rpow_add (div_pos hlogK hlogZ),
        Real.rpow_neg_one]
      field_simp

theorem mixed_squarefree_bands {v : ℝ} (hv : 0 ≤ v) :
    ∃ C > (0 : ℝ), ∀ Z K : ℕ, 2 ≤ Z → Z ≤ K →
      ∀ f : ℕ → ℝ, (∀ p, 0 ≤ f p) → (∀ p, f p ≤ 1) →
      (∀ p ≤ Z, f p = 0) → (∀ p ≤ K, f p ≤ v) →
      ∀ J : ℕ, K ≤ J →
        ((∑ b ∈ Ioc 0 J, squarefreeWeight f b/(b : ℝ)) ≤
            C*(Real.log (J : ℝ)/Real.log (Z : ℝ))*
              (Real.log (K : ℝ)/Real.log (Z : ℝ))^(v-1)) ∧
        (∀ V : ℝ, Real.log (K : ℝ) ≤ V → V ≤ Real.log (J : ℝ) →
          (∑ b ∈ (Ioc 0 J).filter (fun b : ℕ => V ≤ Real.log (b : ℝ)),
            squarefreeWeight f b/(b : ℝ)) ≤
            ((Real.log (J : ℝ)-V)/Real.log 2+2)*
              (C/Real.log (Z : ℝ)*(Real.log (K : ℝ)/Real.log (Z : ℝ))^(v-1))) := by
  obtain ⟨A,hA,hP⟩ := mixed_prime_product hv
  let D := (8+4*Real.log 4)*A
  have hD : 0 < D := by dsimp [D]; positivity
  have hAD : A ≤ D := by
    dsimp only [D]
    have h : 1 ≤ 8+4*Real.log 4 := by linarith [Real.log_nonneg (by norm_num : 1 ≤ (4 : ℝ))]
    exact le_mul_of_one_le_left hA.le h
  refine ⟨D,hD,fun Z K hZ hZK f hf hf₁ hz hvK J hKJ => ?_⟩
  have hlogZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hp (p : ℕ) (hp : p.Prime) : f p ≤ Real.sqrt (p : ℝ) := by
    apply (hf₁ p).trans
    have h : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h
  let W := Real.log (Z : ℝ)
  let R := (Real.log (K : ℝ)/W)^(v-1)
  have hW : 0 < W := hlogZ
  have hR : 0 ≤ R := Real.rpow_nonneg (div_nonneg hlogK.le hW.le) _
  constructor
  · refine (squarefree_harmonic_euler hf J).trans ?_
    refine (hP Z K J hZ hZK hKJ f hf hz hvK (fun p _ => hf₁ p)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAD (by positivity)) hR
  · intro V hV hVJ
    change _ ≤ _ * (D/W*R)
    apply squarefree_log_band_of_dyadic K J (hZ.trans hZK) V hV hVJ f hf _ (by positivity)
    intro Y hKY _
    have hlogY : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
    refine (squarefree_dyadic_harmonic hf (K := 1) zero_le_one (fun p _ => hf₁ p) hp
      Y (hZ.trans (hZK.trans hKY))).trans ?_
    refine (mul_le_mul_of_nonneg_left (hP Z K Y hZ hZK hKY f hf hz hvK (fun p _ => hf₁ p))
      (by positivity)).trans_eq ?_
    change (8+4*1*Real.log 4)/Real.log (Y : ℝ)*(A*(Real.log (Y : ℝ)/W)*R) = D/W*R
    dsimp only [D]
    field_simp <;> ring

end
end B33CopiedB22PositiveTiltBands

namespace B33CopiedB22TiltedPrimeDensity

noncomputable section

open B33CopiedB22RoughMoment B33CopiedB22PrimeProduct
open B33CopiedMertens

def sievePrimes (K : ℕ) : Finset ℕ := primesUpTo K

def tiltWeight (Z : ℕ) (u : ℝ) (p : ℕ) : ℝ :=
  if p ≤ Z then 1 else 1-u

def diagonalWeight (Z K : ℕ) (u : ℝ) (p : ℕ) : ℝ :=
  if p ≤ Z then u else if p ≤ K then u/(1-(1-u)/(p : ℝ)) else 1

theorem actual_diagonalWeight {Z K p : ℕ} {u : ℝ} (hp : p.Prime) (hpZ : Z < p) :
    localDensity (sievePrimes K) (tiltWeight Z u) p = diagonalWeight Z K u p := by
  by_cases h : p ≤ K
  · simp [localDensity,sievePrimes,tiltWeight,diagonalWeight,mem_primesUpTo,hp,h,not_le.mpr hpZ]
  · simp [localDensity,sievePrimes,diagonalWeight,mem_primesUpTo,hp,h,not_le.mpr hpZ]

theorem diagonalWeight_bounds {Z K : ℕ} {u : ℝ} (hZ : 2 ≤ Z) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (∀ p, u ≤ diagonalWeight Z K u p ∧ diagonalWeight Z K u p ≤ 1) ∧
      (∀ p, Z < p → p ≤ K → diagonalWeight Z K u p ≤ u+(p : ℝ)⁻¹) := by
  have hb (p : ℕ) (hp : Z < p) : 0 < 1-(1-u)/(p : ℝ) ∧
      1-u ≥ (1-u)/(p : ℝ) := by
    have h₁ : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have h₂ : 0 < (p : ℝ) := zero_lt_one.trans h₁
    have h₃ : 0 ≤ 1-u := by linarith
    exact ⟨sub_pos.mpr ((div_lt_one h₂).mpr (by linarith)),
      (div_le_iff₀ h₂).mpr (le_mul_of_one_le_right h₃ h₁.le)⟩
  constructor
  · intro p
    by_cases hp : p ≤ Z
    · simp [diagonalWeight,hp,hu']
    · by_cases hk : p ≤ K
      · simp only [diagonalWeight,ite_eq_right hp,ite_eq_left hk]
        have hpb := hb p (not_le.mp hp)
        refine ⟨(le_div_iff₀ hpb.1).mpr ?_,(div_le_one hpb.1).mpr (by linarith only [hpb.2])⟩
        rw [mul_sub,mul_one]
        exact sub_le_self _ (by positivity)
      · simp [diagonalWeight,hp,hk,hu']
  · intro p hp hk
    have hpb := hb p hp
    have h₁ : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have h₂ : 0 < (p : ℝ) := zero_lt_one.trans h₁
    rw [diagonalWeight,ite_eq_right (not_le.mpr hp),ite_eq_left hk]
    apply (div_le_iff₀ hpb.1).mpr
    have hc : (p : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ h₂).mpr h₁.le
    have hprod : u*(1-u)+(1-u)*(p : ℝ)⁻¹ ≤ 1 := by
      refine (add_le_add_right (mul_le_mul_of_nonneg_left hc (show 0 ≤ 1-u by linarith)) _).trans ?_
      nlinarith only [sq_nonneg u]
    have hh : 0 ≤ (1-u*(1-u)-(1-u)*(p : ℝ)⁻¹)*(p : ℝ)⁻¹ :=
      mul_nonneg (by linarith only [hprod]) (inv_nonneg.mpr h₂.le)
    rw [div_eq_mul_inv]
    nlinarith only [hh]

theorem tiltedDensity_upper {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ C > (0 : ℝ), ∀ Z K : ℕ, 2 ≤ Z → Z ≤ K →
      sieveDensity (sievePrimes K) (tiltWeight Z u) ≤
        C/Real.log (Z : ℝ)*(Real.log (K : ℝ)/Real.log (Z : ℝ))^(u-1) := by
  obtain ⟨A,hA,hM⟩ := mertensSecond
  obtain ⟨B,hB,hInt⟩ := mertens_prime_interval
  let a := mertensSecondConstant - A/Real.log 2
  refine ⟨Real.exp (-a+(1-u)*B),Real.exp_pos _,?_⟩
  intro Z K hZ hZK
  have hZ' : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogZ : 0 < Real.log (Z : ℝ) := hlog2.trans_le (Real.log_le_log (by norm_num) hZ')
  have hlogK : 0 < Real.log (K : ℝ) :=
    hlogZ.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast hZK))
  have hsumZ : Real.log (Real.log (Z : ℝ))+a ≤ primeReciprocalSum Z := by
    have h := hM (Z : ℝ) hZ'
    rw [Nat.floor_natCast] at h
    have h' := h.trans (div_le_div_of_nonneg_left hA.le hlog2
      (Real.log_le_log (by norm_num) hZ'))
    dsimp only [a]
    linarith [(abs_le.mp h').1]
  have hsumI : Real.log (Real.log (K : ℝ))-Real.log (Real.log (Z : ℝ))-B ≤
      ∑ p ∈ intervalPrimes Z K, (1 : ℝ)/(p : ℝ) := by
    linarith [(abs_le.mp (hInt Z K hZ hZK)).1]
  have he : primesUpTo Z ∪ intervalPrimes Z K = sievePrimes K := by
    ext p
    simp only [sievePrimes,mem_union,mem_primesUpTo,intervalPrimes,mem_filter,mem_Ioc]
    constructor
    · rintro (⟨hp,hl⟩ | ⟨⟨_,hl⟩,hp⟩)
      · exact ⟨hp,hl.trans hZK⟩
      · exact ⟨hp,hl⟩
    · rintro ⟨hp,hl⟩
      exact (le_or_gt p Z).elim (fun h => Or.inl ⟨hp,h⟩) (fun h => Or.inr ⟨⟨h,hl⟩,hp⟩)
  have hd : Disjoint (primesUpTo Z) (intervalPrimes Z K) :=
    disjoint_left.mpr fun p hp h =>
      (not_lt_of_ge (mem_primesUpTo.mp hp).2) (mem_Ioc.mp (mem_filter.mp h).1).1
  have hs : (∑ p ∈ sievePrimes K, tiltWeight Z u p/(p : ℝ)) =
      primeReciprocalSum Z+(1-u)*∑ p ∈ intervalPrimes Z K, (1 : ℝ)/(p : ℝ) := by
    rw [← he,sum_union hd,mul_sum]
    congr 1
    · exact sum_congr rfl fun p hp => by rw [tiltWeight,ite_eq_left (mem_primesUpTo.mp hp).2]
    · exact sum_congr rfl fun p hp => by
        rw [tiltWeight,ite_eq_right (not_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).1),mul_one_div]
  unfold sieveDensity
  calc
    _ ≤ ∏ p ∈ sievePrimes K, Real.exp (-(tiltWeight Z u p/(p : ℝ))) := by
      refine prod_le_prod₀ (fun p hp => ?_) fun p _ => ?_
      · have hp' := (mem_primesUpTo.mp hp).1
        have hP : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_le
        have hw : tiltWeight Z u p ≤ 1 := by
          by_cases hpZ : p ≤ Z <;> simp [tiltWeight,hpZ,hu]
        exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hP)).mpr (hw.trans hP))
      · simpa [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(tiltWeight Z u p/(p : ℝ)))
    _ = Real.exp (-(∑ p ∈ sievePrimes K, tiltWeight Z u p/(p : ℝ))) := by rw [← Real.exp_sum,sum_neg_distrib]
    _ ≤ Real.exp (-(Real.log (Real.log (Z : ℝ))+a+(1-u)*
        (Real.log (Real.log (K : ℝ))-Real.log (Real.log (Z : ℝ))-B))) := by
      rw [Real.exp_le_exp,neg_le_neg_iff,hs]
      exact add_le_add hsumZ (mul_le_mul_of_nonneg_left hsumI (by linarith))
    _ = _ := by
      have hinv : (Real.log (Z : ℝ))⁻¹ = Real.exp (-Real.log (Real.log (Z : ℝ))) := by
        rw [Real.exp_neg,Real.exp_log hlogZ]
      rw [Real.rpow_def_of_pos (div_pos hlogK hlogZ),Real.log_div hlogK.ne' hlogZ.ne',div_eq_mul_inv,
        hinv,← Real.exp_add,← Real.exp_add]
      congr 1
      ring

end
end B33CopiedB22TiltedPrimeDensity

namespace B33CopiedB22RoughEuler

noncomputable section

open B33CopiedB22TiltConvolution B33CopiedB22RoughHarmonicBound
open B33CopiedMertens

private def rankinWeight (β : ℝ) (d : ℕ) : ℝ := (d : ℝ)^(-1+β)

private theorem prime_rankin_small {p : ℕ} (hp : p.Prime) {β : ℝ} (hβ : β ≤ 1/2) :
    rankinWeight β p ≤ 3/4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hs : 4/3 ≤ Real.sqrt (p : ℝ) := by
    nlinarith [Real.sq_sqrt hp0, Real.sqrt_nonneg (p : ℝ)]
  calc
    _ ≤ (p : ℝ)^(-(1/2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (Real.sqrt (p : ℝ))⁻¹ := by rw [Real.rpow_neg hp0, ← Real.sqrt_eq_rpow]
    _ ≤ _ := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)

private theorem prime_rankin_pow (β : ℝ) (p j : ℕ) :
    rankinWeight β (p^j) = (rankinWeight β p)^j := by
  unfold rankinWeight
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]

theorem rankin_support_euler {β : ℝ} (hβ : β ≤ 1/2) (S T : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ d ∈ T, d ∈ Nat.factoredNumbers S) :
    (∑ d ∈ T, (d : ℝ)^(-1+β)) ≤
      Real.exp (4 * ∑ p ∈ S, (p : ℝ)^(-1+β)) := by
  let f := rankinWeight β
  have hf (d : ℕ) : 0 ≤ f d := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hf1 : f 1 = 1 := by simp [f,rankinWeight]
  have hmul {a b : ℕ} (_ : a.Coprime b) : f (a*b) = f a * f b := by
    dsimp [f,rankinWeight]
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
  have hgeom {p : ℕ} (hp : p.Prime) : Summable (fun j : ℕ => ‖f (p^j)‖) := by
    have hlt : f p < 1 := (prime_rankin_small hp hβ).trans_lt (by norm_num)
    simpa only [f,Real.norm_eq_abs,prime_rankin_pow,abs_of_nonneg (pow_nonneg (hf p) _)] using
      summable_geometric_of_lt_one (hf p) hlt
  obtain ⟨_,hprod⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf1 (fun h => hmul h) (fun hp => hgeom hp) S
  have hpure : S.filter Nat.Prime = S := filter_eq_self.mpr hS
  calc
    (∑ d ∈ T, f d) =
        ∑ d ∈ T.subtype (fun d => d ∈ Nat.factoredNumbers S), f d :=
      (sum_subtype_of_mem f hT).symm
    _ ≤ ∑' d : Nat.factoredNumbers S, f d := hprod.summable.sum_le_tsum _ (fun d _ => hf d)
    _ = ∏ p ∈ S, ∑' j : ℕ, f (p^j) := by rw [hprod.tsum_eq,hpure]
    _ ≤ ∏ p ∈ S, Real.exp (4 * f p) := by
      refine prod_le_prod₀ (fun p _ => tsum_nonneg fun j => hf (p^j)) fun p hp => ?_
      have hu := prime_rankin_small (hS p hp) hβ
      have hlt : f p < 1 := hu.trans_lt (by norm_num)
      simp only [f,prime_rankin_pow]
      rw [tsum_geometric_of_lt_one (hf p) hlt]
      calc
        (1 - f p)⁻¹ ≤ 1+4*f p := (inv_le_iff_one_le_mul₀ (sub_pos.mpr hlt)).mpr
          (by nlinarith [mul_nonneg (hf p) (show 0 ≤ 3-4*f p by linarith)])
        _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (4*f p)
    _ = _ := by rw [← Real.exp_sum, mul_sum]; rfl

private theorem forbidden_prime_indicator (S : Finset ℕ) {d : ℕ} (hd : d ≠ 0) :
    forbiddenSupportWeight (fun p => p ∉ S) d =
      if d ∈ Nat.factoredNumbers S then 1 else 0 := by
  rw [forbiddenSupportWeight,prodPrimeFactors_apply hd]
  have hm := Nat.mem_factoredNumbers_iff_primeFactors_subset (m := d) (s := S)
  by_cases h : d.primeFactors ⊆ S
  · rw [ite_eq_left (hm.mpr ⟨hd,h⟩)]
    exact (prod_congr rfl fun p hp => ite_eq_right (not_not_intro (h hp))).trans prod_const_one
  · rw [ite_eq_right (fun H => h (hm.mp H).2)]
    obtain ⟨p,hp,hS⟩ := Finset.not_subset.mp h
    exact prod_eq_zero hp (ite_eq_left hS)

private theorem forbidden_rankin_total {β : ℝ} (hβ : β ≤ 1/2) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (D : ℕ) :
    (∑ d ∈ Ioc 0 D, forbiddenSupportWeight (fun p => p ∉ S) d * (d : ℝ)^(-1+β)) ≤
      Real.exp (4*∑ p ∈ S, (p : ℝ)^(-1+β)) := by
  rw [show (∑ d ∈ Ioc 0 D, forbiddenSupportWeight (fun p => p ∉ S) d * (d : ℝ)^(-1+β)) =
      ∑ d ∈ (Ioc 0 D).filter (fun d => d ∈ Nat.factoredNumbers S), (d : ℝ)^(-1+β) by
    rw [sum_filter]
    refine sum_congr rfl fun d hd => ?_
    rw [forbidden_prime_indicator S (mem_Ioc.mp hd).1.ne']
    split_ifs <;> simp]
  exact rankin_support_euler hβ S _ hS (fun _ hd => (mem_filter.mp hd).2)

theorem rough_harmonic_rankin :
    ∃ C > (0 : ℝ), ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      ∀ D T : ℕ, 0 < T → T ≤ D → ∀ β : ℝ, 0 ≤ β → β ≤ 1/2 →
      |∑ j ∈ Ioc 0 D, roughMoebius (fun p => p ∉ S) (fun _ => 1) j/(j : ℝ)| ≤
        C*(((D/T : ℕ) : ℝ)^(-1/10 : ℝ) + (T : ℝ)^(-β)) *
          Real.exp (4*∑ p ∈ S, (p : ℝ)^(-1+β)) := by
  obtain ⟨C,hC,h⟩ := rough_harmonic_split_verified
  refine ⟨C,hC,fun S hS D T hT hTD β hβ hβ' => ?_⟩
  let F := forbiddenSupportWeight (fun p => p ∉ S)
  let M := Real.exp (4*∑ p ∈ S, (p : ℝ)^(-1+β))
  have hM := forbidden_rankin_total hβ' S hS D
  have hsum : (∑ d ∈ Ioc 0 D, F d/(d : ℝ)) ≤ M := by
    refine (sum_le_sum (fun d hd => ?_)).trans hM
    have hd₀ := (mem_Ioc.mp hd).1
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd₀
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hdR (by linarith))
      (forbiddenSupportWeight_nonneg _ _)
  have htail :
      (∑ d ∈ Ioc T D, F d/(d : ℝ)) ≤ (T : ℝ)^(-β)*M :=
    (harmonic_rankin_tail F (forbiddenSupportWeight_nonneg _) T D hT hβ).trans
      (mul_le_mul_of_nonneg_left hM (by positivity))
  calc
    _ ≤ C*((D/T : ℕ) : ℝ)^(-1/10 : ℝ)*(∑ d ∈ Ioc 0 D, F d/(d : ℝ)) +
          C*∑ d ∈ Ioc T D, F d/(d : ℝ) := h (fun p => p ∉ S) D T hT hTD
    _ ≤ C*((D/T : ℕ) : ℝ)^(-1/10 : ℝ)*M + C*((T : ℝ)^(-β)*M) :=
      (add_le_add) (mul_le_mul_of_nonneg_left hsum (by positivity))
        (mul_le_mul_of_nonneg_left htail hC.le)
    _ = _ := by unfold M; ring

end
end B33CopiedB22RoughEuler

namespace B33CopiedB22RoughTarget

noncomputable section

open B33CopiedB22RoughEuler B33CopiedB22TiltConvolution B33CopiedB22AffineDensity
open B33CopiedMertens

def forbiddenPrimes (W : ℝ) (c : ℕ) : Finset ℕ :=
  primesUpTo ⌊Real.exp W⌋₊ ∪ c.primeFactors

theorem forbiddenPrimes_prime {W : ℝ} {c p : ℕ} (hp : p ∈ forbiddenPrimes W c) : p.Prime := by
  rcases mem_union.mp hp with h | h
  · exact (mem_primesUpTo.mp h).1
  · exact Nat.prime_of_mem_primeFactors h

theorem mem_forbiddenPrimes {W : ℝ} {c p : ℕ} (hc : c ≠ 0) (hp : p.Prime) :
    p ∈ forbiddenPrimes W c ↔ (p : ℝ) ≤ Real.exp W ∨ p ∣ c := by
  simp only [forbiddenPrimes,mem_union,mem_primesUpTo,Nat.mem_primeFactors,hp,
    true_and,Nat.le_floor_iff (Real.exp_nonneg W)]
  simp [hc]

theorem forbidden_rankin_mass :
    ∃ C > (0 : ℝ), ∀ W : ℝ, 2 ≤ W → ∀ c : ℕ, 0 < c → Real.log (c : ℝ) ≤ Real.exp (W-1) →
      Real.exp (4 * ∑ p ∈ forbiddenPrimes W c, (p : ℝ)^(-1+1/W)) ≤
        C * W^(4*Real.exp 1) := by
  obtain ⟨M,hM,hPr⟩ := mertensSecond
  let K := mertensSecondConstant + M/Real.log 2
  let D := Real.exp 1*K+1/Real.log 2
  refine ⟨Real.exp (4*D),Real.exp_pos _,fun W hW c hc hcW => ?_⟩
  let Z := ⌊Real.exp W⌋₊
  let S := primesUpTo Z
  let U := c.primeFactors \ S
  have hW₀ : 0 < W := by linarith
  have hE : (2 : ℝ) ≤ Real.exp W := by linarith [Real.add_one_le_exp W]
  have hZ : 2 ≤ Z := Nat.le_floor hE
  have hZup : (Z : ℝ) ≤ Real.exp W := Nat.floor_le (Real.exp_nonneg _)
  have hZr : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hZp : (0 : ℝ) < Z := by linarith
  have hZlog : Real.log (Z : ℝ) ≤ W := by
    simpa only [Real.log_exp] using Real.log_le_log hZp hZup
  have hZlog₀ := Real.log_pos (by linarith : (1 : ℝ) < Z)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : (∑ p ∈ S, (p : ℝ)^(-1+1/W)) ≤ Real.exp 1*(Real.log W + K) := by
    have hm := hPr (Z : ℝ) hZr
    rw [Nat.floor_natCast] at hm
    have hr := Real.log_le_log hZlog₀ hZlog
    have hZ2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hZr
    have hUB : primeReciprocalSum Z ≤ Real.log W + K := by
      dsimp [K]
      linarith [(abs_le.mp hm).2,div_le_div_of_nonneg_left hM.le hlog2 hZ2]
    calc
      _ ≤ ∑ p ∈ S, Real.exp 1*(1/(p : ℝ)) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hP,hZp'⟩ := mem_primesUpTo.mp hp
        have hp₀ : (0 : ℝ) < p := by exact_mod_cast hP.pos
        have hpLog : Real.log (p : ℝ) ≤ W :=
          (Real.log_le_log hp₀ (by exact_mod_cast hZp')).trans hZlog
        have hpow : (p : ℝ)^(1/W) ≤ Real.exp 1 := by
          rw [Real.rpow_def_of_pos hp₀]
          apply Real.exp_le_exp.mpr
          rwa [mul_one_div,div_le_one hW₀]
        rw [Real.rpow_add hp₀,Real.rpow_neg_one,mul_comm]
        simpa only [one_div] using mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hp₀.le)
      _ = Real.exp 1*primeReciprocalSum Z := by unfold S primeReciprocalSum; rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hUB (Real.exp_nonneg _)
  have hlarge : (∑ p ∈ U, (p : ℝ)^(-1+1/W)) ≤ 1/Real.log 2 := by
    have hCard : (U.card : ℝ) ≤ Real.log (c : ℝ)/Real.log 2 := by
      apply (le_div_iff₀ hlog2).mpr
      have hsub : (U.card : ℝ) ≤ (c.primeFactors.card : ℝ) := by
        exact_mod_cast card_le_card (sdiff_subset (s := c.primeFactors) (t := S))
      exact (mul_le_mul_of_nonneg_right hsub hlog2.le).trans (prime_factor_divisor_card_log hc)
    calc
      _ ≤ ∑ p ∈ U, Real.exp (1-W) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hp
        have hP := Nat.prime_of_mem_primeFactors hp₁
        have hP₀ : (0 : ℝ) < p := by exact_mod_cast hP.pos
        have hPZ : Z < p := by
          by_contra! h
          exact hp₂ (mem_primesUpTo.mpr ⟨hP,h⟩)
        have hfloor := Nat.lt_floor_add_one (Real.exp W)
        have hPlo : Real.exp W ≤ (p : ℝ) := hfloor.le.trans (by exact_mod_cast Nat.succ_le_of_lt hPZ)
        have hExpSign : -1+1/W ≤ 0 := by
          linarith [(div_le_one hW₀).mpr (show (1 : ℝ) ≤ W by linarith)]
        have h := Real.rpow_le_rpow_of_nonpos (Real.exp_pos W) hPlo hExpSign
        rw [Real.rpow_def_of_pos (Real.exp_pos W),Real.log_exp] at h
        refine h.trans_eq ?_
        congr 1
        field_simp
        ring
      _ = (U.card : ℝ)*Real.exp (1-W) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (Real.exp (W-1)/Real.log 2)*Real.exp (1-W) := by
        exact mul_le_mul_of_nonneg_right
          (hCard.trans (div_le_div_of_nonneg_right hcW hlog2.le)) (Real.exp_nonneg _)
      _ = _ := by
        rw [div_mul_eq_mul_div,← Real.exp_add,show W-1+(1-W)=0 by ring,Real.exp_zero]
  have hdis : Disjoint U S := sdiff_disjoint
  have hunion : U ∪ S = forbiddenPrimes W c := by
    dsimp [U,S,forbiddenPrimes,Z]
    rw [sdiff_union_self_eq_union,union_comm]
  have hbound : (∑ p ∈ forbiddenPrimes W c, (p : ℝ)^(-1+1/W)) ≤ Real.exp 1*Real.log W+D := by
    rw [← hunion,sum_union hdis]
    dsimp [D]
    linarith
  calc
    _ ≤ Real.exp (4*D + (4*Real.exp 1)*Real.log W) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add,Real.rpow_def_of_pos hW₀,mul_comm (Real.log W) (4*Real.exp 1)]

theorem ordinary_rough_target_bound :
    ∃ C > (0 : ℝ), ∀ W : ℝ, 2 ≤ W → ∀ c : ℕ, 0 < c → Real.log (c : ℝ) ≤ Real.exp (W-1) →
      ∀ D T : ℕ, 0 < T → T ≤ D →
      |∑ j ∈ Ioc 0 D, roughMoebius (fun p => p ∉ forbiddenPrimes W c) (fun _ => 1) j/(j : ℝ)| ≤
        C * W^(4*Real.exp 1) *
          (((D/T : ℕ) : ℝ)^(-1/10 : ℝ) + (T : ℝ)^(-(1/W))) := by
  obtain ⟨A,hA,h⟩ := rough_harmonic_rankin
  obtain ⟨B,hB,hM⟩ := forbidden_rankin_mass
  refine ⟨A*B,by positivity,fun W hW c hc hlog D T hT hTD => ?_⟩
  have hW₀ : 0 < W := by linarith
  have hβ : 1/W ≤ (1/2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hW
  have hsum := h (forbiddenPrimes W c) (fun _ hp => forbiddenPrimes_prime hp) D T hT hTD
    (1/W) (by positivity) hβ
  refine hsum.trans ?_
  calc
    _ ≤ A*(((D/T : ℕ) : ℝ)^(-1/10 : ℝ) + (T : ℝ)^(-(1/W))) * (B*W^(4*Real.exp 1)) :=
      mul_le_mul_of_nonneg_left (hM W hW c hc hlog) (by positivity)
    _ = _ := by ring

end
end B33CopiedB22RoughTarget

namespace B33CopiedB22DiagonalInner

noncomputable section

open B33CopiedB22RoughTarget B33CopiedB22TiltConvolution
open B33CopiedB22RoughMoment

def roughSquarefrees (Z D : ℕ) : Finset ℕ :=
  (Ioc 0 D).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, Z < p)

def harmonicCoefficient (Z : ℕ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  roughMoebius (fun p => Z < p) f d/(d : ℝ)

private theorem roughMoebius_apply {Z d : ℕ} {f : ℕ → ℝ} (hd : 0 < d)
    (hr : ∀ p ∈ d.primeFactors, Z < p) :
    roughMoebius (fun p => Z < p) f d = (ArithmeticFunction.moebius d : ℝ)*supportWeight f d.primeFactors := by
  unfold roughMoebius supportWeight
  rw [pmul_apply,prodPrimeFactors_apply hd.ne',intCoe_apply]
  exact congrArg ((ArithmeticFunction.moebius d : ℝ)*·)
    (prod_congr rfl fun p hp => ite_eq_left (hr p hp))

private theorem coefficient_zero_off_support {Z D d : ℕ} {f : ℕ → ℝ}
    (hd : d ∈ Ioc 0 D) (h : d ∉ roughSquarefrees Z D) : harmonicCoefficient Z f d = 0 := by
  have hd₀ := (mem_Ioc.mp hd).1
  unfold harmonicCoefficient roughMoebius
  rw [pmul_apply,prodPrimeFactors_apply hd₀.ne',intCoe_apply]
  by_cases hsq : Squarefree d
  · have hn : ¬∀ p ∈ d.primeFactors, Z < p := fun h' => h (mem_filter.mpr ⟨hd,hsq,h'⟩)
    push_neg at hn
    obtain ⟨p,hp,hpZ⟩ := hn
    rw [prod_eq_zero hp (ite_eq_right (not_lt_of_ge hpZ)),mul_zero,zero_div]
  · rw [moebius_eq_zero_of_not_squarefree hsq,Int.cast_zero,zero_mul,zero_div]

private theorem forbidden_at_coprime {Z c j : ℕ} (hZ : 0 < Z) (hc : 0 < c) (hj : 0 < j)
    (hcop : c.Coprime j) (f : ℕ → ℝ) :
    roughMoebius (fun p => p ∉ forbiddenPrimes (Real.log (Z : ℝ)) c) f j =
      roughMoebius (fun p => Z < p) f j := by
  have hZr : (0 : ℝ) < Z := by exact_mod_cast hZ
  unfold roughMoebius
  simp only [pmul_apply,prodPrimeFactors_apply hj.ne']
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hjd := Nat.dvd_of_mem_primeFactors hp
  have hnc : ¬ p ∣ c := fun hcd => hp'.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hcd hjd)
  have h₀ := mem_forbiddenPrimes (W := Real.log (Z : ℝ)) hc.ne' hp'
  rw [Real.exp_log hZr,or_iff_left hnc,Nat.cast_le] at h₀
  have h : p ∉ forbiddenPrimes (Real.log (Z : ℝ)) c ↔ Z < p := (not_congr h₀).trans not_le
  simp only [h]

private theorem forbidden_at_common_prime {Z c j : ℕ} (hc : 0 < c) (hj : 0 < j)
    (hcop : ¬c.Coprime j) (f : ℕ → ℝ) :
    roughMoebius (fun p => p ∉ forbiddenPrimes (Real.log (Z : ℝ)) c) f j = 0 := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show c.gcd j ≠ 1 from hcop)
  have hpc := hpd.trans (Nat.gcd_dvd_left c j)
  have hpj := hpd.trans (Nat.gcd_dvd_right c j)
  have hpF := Nat.mem_primeFactors.mpr ⟨hp,hpj,hj.ne'⟩
  have hForb := (mem_forbiddenPrimes (W := Real.log (Z : ℝ)) hc.ne' hp).mpr (Or.inr hpc)
  unfold roughMoebius
  rw [pmul_apply,prodPrimeFactors_apply hj.ne',prod_eq_zero hpF
    (ite_eq_right (not_not_intro hForb)),mul_zero]

theorem harmonic_divisor_factorization {Z c j : ℕ}
    (hZ : 0 < Z) (hc : 0 < c) (hj : 0 < j) (f : ℕ → ℝ) :
    harmonicCoefficient Z f (c*j) = harmonicCoefficient Z f c *
      (roughMoebius (fun p => p ∉ forbiddenPrimes (Real.log (Z : ℝ)) c) f j/(j : ℝ)) := by
  unfold harmonicCoefficient
  by_cases hf : c.Coprime j
  · rw [forbidden_at_coprime hZ hc hj hf f,
      (roughMoebius_multiplicative (fun p => Z < p) f).map_mul_of_coprime hf,Nat.cast_mul]
    exact mul_div_mul_comm (roughMoebius (fun p => Z < p) f c)
      (roughMoebius (fun p => Z < p) f j) (c : ℝ) (j : ℝ)
  · have hs : ¬Squarefree (c*j) := fun h => hf (Nat.coprime_of_squarefree_mul h)
    rw [forbidden_at_common_prime hc hj hf f,zero_div,mul_zero,roughMoebius,pmul_apply,
      intCoe_apply,moebius_eq_zero_of_not_squarefree hs,Int.cast_zero,zero_mul,zero_div]

theorem diagonal_inner_eq_prefix {Z D c : ℕ} (hZ : 0 < Z) (hc : 0 < c) (f : ℕ → ℝ) :
    (∑ d ∈ (roughSquarefrees Z D).filter (fun d => c ∣ d),
      (ArithmeticFunction.moebius d : ℝ)*supportWeight (fun p => f p/(p : ℝ)) d.primeFactors) =
      harmonicCoefficient Z f c * (∑ j ∈ Ioc 0 (D/c),
        roughMoebius (fun p => p ∉ forbiddenPrimes (Real.log (Z : ℝ)) c) f j/(j : ℝ)) := by
  calc
    _ = ∑ d ∈ (roughSquarefrees Z D).filter (fun d => c ∣ d), harmonicCoefficient Z f d := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hdI,hsq,hR⟩ := mem_filter.mp (mem_filter.mp hd).1
      have he : supportWeight (fun p => f p/(p : ℝ)) d.primeFactors =
          supportWeight f d.primeFactors/(d : ℝ) := by
        unfold supportWeight
        rw [prod_div_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hsq]
      rw [he,harmonicCoefficient,roughMoebius_apply (mem_Ioc.mp hdI).1 hR,mul_div_assoc]
    _ = ∑ d ∈ (Ioc 0 D).filter (fun d => c ∣ d), harmonicCoefficient Z f d := by
      refine sum_subset (fun d hd =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩) ?_
      intro d hd hn
      exact coefficient_zero_off_support (mem_filter.mp hd).1
        (fun hm => hn (mem_filter.mpr ⟨hm,(mem_filter.mp hd).2⟩))
    _ = ∑ j ∈ Ioc 0 (D/c), harmonicCoefficient Z f (c*j) :=
      sum_multiples_rescale D c hc _
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun j hj => harmonic_divisor_factorization hZ hc (mem_Ioc.mp hj).1 f

end
end B33CopiedB22DiagonalInner

namespace B33CopiedB22LongRoughPrefix

noncomputable section

open B33CopiedB22RoughTarget B33CopiedB22TiltConvolution

private theorem square_root_cut {D : ℕ} (hD : 64 ≤ D) :
    ∃ T : ℕ, 0 < T ∧ T ≤ D ∧ (D : ℝ)^(1/3 : ℝ) ≤ (T : ℝ) ∧
      (D : ℝ)^(1/2 : ℝ)/2 ≤ ((D/T : ℕ) : ℝ) := by
  let x : ℝ := D
  let U := Real.sqrt x
  let T := ⌊U⌋₊
  have hx : (64 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hD
  have hx₀ : 0 < x := by linarith
  have hU2 : U^2 = x := Real.sq_sqrt hx₀.le
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hU8 : 8 ≤ U := by nlinarith
  have hUpos : 0 < U := by linarith
  have hT : (T : ℝ) ≤ U := Nat.floor_le hU0
  have hl := Nat.lt_floor_add_one U
  change U < (T : ℝ)+1 at hl
  have hTr : (0 : ℝ) < T := by linarith
  have hT0 : 0 < T := by exact_mod_cast hTr
  have hTD : T ≤ D := by
    have h := hT.trans (show U ≤ x by nlinarith)
    dsimp [x] at h
    exact_mod_cast h
  have hTlow : U/2 ≤ (T : ℝ) := by linarith
  have hUs : x^(1/3 : ℝ) ≤ U/2 := by
    have h2 : (2 : ℝ) ≤ x^(1/6 : ℝ) := by
      have he : (64 : ℝ)^(1/6 : ℝ) = 2 := by
        rw [show (64 : ℝ) = (2 : ℝ)^6 by norm_num,
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), show (6 : ℕ)*(1/6 : ℝ)=1 by norm_num, Real.rpow_one]
      exact he.ge.trans (Real.rpow_le_rpow (by norm_num) hx (by norm_num))
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ x^(1/3 : ℝ)*x^(1/6 : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = U := by dsimp [U]; rw [← Real.rpow_add hx₀,Real.sqrt_eq_rpow]; norm_num
  have hmod : (((Nat.mod D T) : ℕ) : ℝ) < T := by exact_mod_cast Nat.mod_lt D hT0
  have hq : (T : ℝ)*((D/T : ℕ) : ℝ)+(((Nat.mod D T) : ℕ) : ℝ) = x := by
    dsimp [x]
    exact_mod_cast Nat.div_add_mod D T
  have hq0 : (0 : ℝ) ≤ (D/T : ℕ) := Nat.cast_nonneg _
  have hQ : U/2 ≤ ((D/T : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_left _ hUpos
    have hu := mul_le_mul_of_nonneg_right hT hq0
    nlinarith [mul_nonneg hU0 (show 0 ≤ U-2 by linarith)]
  refine ⟨T,hT0,hTD,hUs.trans hTlow,?_⟩
  rw [← Real.sqrt_eq_rpow]
  exact hQ

theorem ordinary_rough_long_prefix_bound :
    ∃ C > (0 : ℝ), ∀ W : ℝ, 2 ≤ W → ∀ c : ℕ, 0 < c → Real.log (c : ℝ) ≤ Real.exp (W-1) →
      ∀ D : ℕ, 64 ≤ D →
      |∑ j ∈ Ioc 0 D, roughMoebius (fun p => p ∉ forbiddenPrimes W c) (fun _ => 1) j/(j : ℝ)| ≤
        C * W^(4*Real.exp 1) *
          (2*(D : ℝ)^(-1/20 : ℝ)+Real.exp (-(Real.log (D : ℝ))/(3*W))) := by
  obtain ⟨C,hC,h⟩ := ordinary_rough_target_bound
  refine ⟨C,hC,fun W hW c hc hlog D hD => ?_⟩
  obtain ⟨T,hT,hTD,hTL,hQ⟩ := square_root_cut hD
  have hD₀ : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hW₀ : 0 < W := by linarith
  have hbase : (0 : ℝ) < (D : ℝ)^(1/2 : ℝ)/2 := by positivity
  have hleft : ((D/T : ℕ) : ℝ)^(-1/10 : ℝ) ≤ 2*(D : ℝ)^(-1/20 : ℝ) := by
    calc
      _ ≤ ((D : ℝ)^(1/2 : ℝ)/2)^(-1/10 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hbase hQ (by norm_num)
      _ = (D : ℝ)^(-1/20 : ℝ)*(2 : ℝ)^(1/10 : ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hD₀.le,
          show (-1/10 : ℝ) = -(1/10) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, show (1/2 : ℝ)*(-(1/10)) = -1/20 by norm_num]
      _ ≤ _ := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  have hright : (T : ℝ)^(-(1/W)) ≤ Real.exp (-(Real.log (D : ℝ))/(3*W)) := by
    calc
      _ ≤ ((D : ℝ)^(1/3 : ℝ))^(-(1/W)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hTL (by linarith [show 0 ≤ 1/W by positivity])
      _ = _ := by
        rw [← Real.rpow_mul hD₀.le, Real.rpow_def_of_pos hD₀]
        congr 1
        field_simp
  refine (h W hW c hc hlog D T hT hTD).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add hleft hright) (by positivity)

theorem ordinary_rough_long_prefix_log_saving {α σ B : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∀ W : ℝ, L^α ≤ W → W ≤ L →
      ∀ c : ℕ, 0 < c → Real.log (c : ℝ) ≤ L →
      ∀ D : ℕ, Real.exp (W*L^σ) ≤ (D : ℝ) →
      |∑ j ∈ Ioc 0 D, roughMoebius (fun p => p ∉ forbiddenPrimes W c) (fun _ => 1) j/(j : ℝ)| ≤ L^(-B) := by
  obtain ⟨C,hC,hR⟩ := ordinary_rough_long_prefix_bound
  let K := 4*Real.exp 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC₀ : 0 < 1/(3*C) := by positivity
  have ht1 := (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop (2 : ℝ))
  have ht2 := (tendsto_rpow_atTop hσ).eventually (eventually_ge_atTop (64 : ℝ))
  have hlog := (isLittleO_log_rpow_atTop hα).bound (show (0 : ℝ) < 1/2 by norm_num)
  have hlittle := ((isLittleO_rpow_exp_pos_mul_atTop ((K+B)/σ)
    (show (0 : ℝ) < 1/20 by norm_num)).comp_tendsto (tendsto_rpow_atTop hσ)).bound hC₀
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht1, ht2, hlog, hlittle] with L hL hLα hLσ hlog hfree
    W hLW hWL c hc hcL D hD
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hW : 2 ≤ W := hLα.trans hLW
  have hW₀ : 0 < W := by linarith
  have hCexp : Real.log (c : ℝ) ≤ Real.exp (W-1) := by
    have hLogL : Real.log L ≤ W-1 := by
      change ‖Real.log L‖ ≤ (1/2 : ℝ)*‖L^α‖ at hlog
      rw [Real.norm_of_nonneg (Real.log_nonneg hL),Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _)] at hlog
      linarith
    exact hcL.trans ((Real.exp_log hL₀).symm.le.trans (Real.exp_le_exp.mpr hLogL))
  have hDr : (64 : ℝ) ≤ D := by
    have h := Real.add_one_le_exp (W*L^σ)
    have ht : (64 : ℝ) ≤ W*L^σ := hLσ.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    linarith
  have hD₀ : (0 : ℝ) < D := by linarith
  have hLD : W*L^σ ≤ Real.log (D : ℝ) := by
    simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos _) hD)
  have hterm1 : (D : ℝ)^(-1/20 : ℝ) ≤ Real.exp (-(L^σ)/20) := by
    rw [Real.rpow_def_of_pos hD₀]
    apply Real.exp_le_exp.mpr
    nlinarith [le_mul_of_one_le_left (show 0 ≤ L^σ by positivity) (show 1 ≤ W by linarith)]
  have hterm2 : Real.exp (-(Real.log (D : ℝ))/(3*W)) ≤ Real.exp (-(L^σ)/20) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ (by positivity : 0 < (3 : ℝ)*W)).mpr
    nlinarith [mul_nonneg (show 0 ≤ W by positivity) (show 0 ≤ L^σ by positivity)]
  have hWpow : W^K ≤ L^K := Real.rpow_le_rpow hW₀.le hWL hK
  have hpay : 3*C*L^(K+B) ≤ Real.exp ((1/20 : ℝ)*L^σ) := by
    change ‖(L^σ)^((K+B)/σ)‖ ≤ (1/(3*C))*‖Real.exp ((1/20 : ℝ)*L^σ)‖ at hfree
    rw [← Real.rpow_mul hL₀.le,show σ*((K+B)/σ)=K+B by field_simp,
      Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _),Real.norm_of_nonneg (Real.exp_nonneg _),
      one_div,mul_comm ((3*C)⁻¹), ← div_eq_mul_inv] at hfree
    simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < (3 : ℝ)*C)).mp hfree
  have hmain := hR W hW c hc hCexp D (by exact_mod_cast hDr)
  calc
    _ ≤ C*(L^K)*(3*Real.exp (-(L^σ)/20)) := by
      refine hmain.trans ?_
      have ht := add_le_add (mul_le_mul_of_nonneg_left hterm1 (by norm_num : (0 : ℝ) ≤ 2)) hterm2
      have ht' : 2*(D : ℝ)^(-1/20 : ℝ)+Real.exp (-(Real.log (D : ℝ))/(3*W)) ≤
        3*Real.exp (-(L^σ)/20) := ht.trans_eq (by ring)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hWpow hC.le) ht' (by positivity) (by positivity)
    _ = (3*C*L^(K+B))*(Real.exp (-(L^σ)/20))*L^(-B) := by
      rw [show 3*C*L^(K+B)*Real.exp (-(L^σ)/20)*L^(-B) =
        3*C*(L^(K+B)*L^(-B))*Real.exp (-(L^σ)/20) by ring,
        ← Real.rpow_add hL₀,show K+B+(-B)=K by ring]
      ring
    _ ≤ _ := by
      refine mul_le_of_le_one_left (Real.rpow_nonneg hL₀.le _) ?_
      rw [show -(L^σ)/20 = -((1/20 : ℝ)*L^σ) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr hpay

end
end B33CopiedB22LongRoughPrefix

end

end
