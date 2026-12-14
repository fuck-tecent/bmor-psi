import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.PageGap
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTPrimeDistributionPageProgressions

open Complex Finset AnalyticNumberTheory.DirichletLFunctions
open scoped Classical
namespace AnalyticNumberTheory.PrimeDistribution

private abbrev PagePair := Σ d : ℕ, DirichletCharacter ℂ d
private def pageGapBad (e : PagePair) (δ : ℝ) : Prop :=
  ∃ hd : 2 ≤ e.1,
    letI : NeZero e.1 := ⟨by omega⟩
    e.2.IsPrimitive ∧ IsReal e.2 ∧ e.2 ≠ 1 ∧
      DirichletCharacter.LFunction e.2 ((1-δ : ℝ) : ℂ) = 0

private theorem pageGapBad_pos (e : PagePair) (δ : ℝ) (he : pageGapBad e δ) : 0<δ := by
  rcases e with ⟨d,χ⟩
  obtain ⟨hd,_,_,hn,h⟩ := he
  have hd' : 2≤d := hd
  let : NeZero d := ⟨(Nat.zero_lt_two.trans_le hd').ne'⟩
  by_contra! hδ
  have hr : 1 ≤ ((1-δ : ℝ) : ℂ).re := by simp; linarith
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hn) hr h

set_option maxHeartbeats 1500000 in
theorem page_arbitrarily_large_full_zero_free :
    ∃ c : ℝ, 0<c ∧ c≤1/4 ∧ ∀ K₀ : ℝ, ∃ Q : ℝ, 2≤Q ∧ K₀≤Q ∧
      ∀ {q : ℕ} [NeZero q], (q:ℝ)≤Q → ∀ {χ : DirichletCharacter ℂ q},
        χ≠1 → ∀ {s : ℂ}, 1-c/Real.log ((Q+2)*(|s.im|+2))≤s.re →
        DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨a,ha,hzfr⟩ := zeroFreeRegion
  obtain ⟨b,_,hb,_,hpage⟩ := page_theorem
  let c := min (a/2) (min b (1/4))
  have hc : 0<c := lt_min (by positivity) (lt_min hb (by norm_num))
  have hca2 : c≤a/2 := min_le_left ..
  have hca : c≤a := by linarith
  have hcb : c≤b := (min_le_right ..).trans (min_le_left ..)
  have hc4 : c≤1/4 := (min_le_right ..).trans (min_le_right ..)
  have huniq : ∀ Q : ℝ, 2≤Q → ∀ e f : PagePair, ∀ u v : ℝ,
      (e.1 : ℝ)≤Q → (f.1 : ℝ)≤Q →
      u≤c/Real.log (Q+2) → v≤c/Real.log (Q+2) → pageGapBad e u → pageGapBad f v → u=v := by
    intro Q hQ e f u v heQ hfQ hu hv he hf
    obtain ⟨exc,hexc⟩ := hpage Q hQ
    have hlogQ : 0<Real.log (Q+2) := Real.log_pos (by linarith)
    have identify (z : PagePair) (δ : ℝ) (hzQ : (z.1 : ℝ)≤Q)
        (hδ : δ≤c/Real.log (Q+2)) (hz : pageGapBad z δ) : z=exc := by
      rcases z with ⟨d,χ⟩
      obtain ⟨hd,hp,hr,hn,hz⟩ := hz
      letI : NeZero d := ⟨(Nat.zero_lt_two.trans_le (show 2≤d from hd)).ne'⟩
      by_contra hne
      have hδ' := hδ.trans (div_le_div_of_nonneg_right hcb hlogQ.le)
      have hi : 1-δ ∈ Set.Icc (1-b/Real.log (Q+2)) 1 :=
        ⟨by linarith, by linarith only [pageGapBad_pos ⟨d,χ⟩ δ ⟨hd,hp,hr,hn,hz⟩]⟩
      exact (hexc hd hzQ hp hr hn hne).1 (1-δ) hi hz
    have hef := (identify e u heQ hu he).trans (identify f v hfQ hv hf).symm
    subst f
    rcases e with ⟨d,χ⟩
    obtain ⟨hd,_,_,hn,hzu⟩ := he
    obtain ⟨_,_,_,_,hzv⟩ := hf
    letI : NeZero d := ⟨(Nat.zero_lt_two.trans_le (show 2≤d from hd)).ne'⟩
    have hdR : (2:ℝ)≤d := by exact_mod_cast hd
    have hld : 0<Real.log (2*(d:ℝ)) := Real.log_pos (by linarith)
    have hbdd : Real.log (2*(d:ℝ)) ≤ 2*Real.log (Q+2) := by
      have h : 2*(d:ℝ) ≤ (Q+2)^2 := by
        change (d:ℝ)≤Q at heQ
        nlinarith only [heQ,hQ,sq_nonneg Q]
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        (Real.log_le_log (by linarith : 0<2*(d:ℝ)) h)
    have hratio : c/Real.log (Q+2) ≤ a/Real.log (2*(d:ℝ)) := by
      apply (div_le_div_iff₀ hlogQ hld).2
      have h1 := mul_le_mul_of_nonneg_left hbdd hc.le
      have h2 := mul_le_mul_of_nonneg_right hca2 hlogQ.le
      nlinarith only [h1,h2]
    have hzone : 1-a/Real.log ((d:ℝ)*(|(((1-u : ℝ):ℂ)).im|+2)) ≤
        (((1-u : ℝ):ℂ)).re := by
      simp only [ofReal_im,abs_zero,zero_add,ofReal_re,mul_comm (d:ℝ) 2]
      linarith only [hu.trans hratio]
    have hz := hzfr χ ((1-u : ℝ):ℂ) (.inl hn) hzone hzu
    have hsame := hz.2.2.2.2.2 (1-v) (by linarith only [hv.trans hratio]) hzv
    simp only [ofReal_re] at hsame
    linarith only [hsame]
  refine ⟨c,hc,hc4,fun K₀ => ?_⟩
  obtain ⟨Q,hQ,hK,hgood⟩ := SignedArcs.arbitrarily_large_empty_exception_window
    (fun e : PagePair => e.1) pageGapBad hc pageGapBad_pos huniq K₀
  have hl : 1≤Real.log (Q+2) := (Real.le_log_iff_exp_le (by linarith)).mpr
    (Real.exp_one_lt_d9.le.trans (by linarith))
  refine ⟨Q,hQ,hK,fun {q} _ hq {χ} hχ {s} hs hz => ?_⟩
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hcond : 3≤χ.conductor := three_le_conductor_of_ne_one hχ
  have hcQ : (χ.conductor:ℝ)≤Q := ((Nat.cast_le (α:=ℝ)).mpr
    (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)).trans hq
  have hp : χ.primitiveCharacter ≠ 1 := by
    intro he
    have he' := χ.changeLevel_primitiveCharacter
    rw [he,DirichletCharacter.changeLevel_one] at he'
    exact hχ he'.symm
  let L := Real.log ((Q+2)*(|s.im|+2))
  have hlL : Real.log (Q+2) ≤ L := Real.log_le_log (by linarith)
    (le_mul_of_one_le_right (by linarith) (by linarith [abs_nonneg s.im]))
  have hL : 1≤L := hl.trans hlL
  have hs0 : 0<s.re := by
    change 1-c/L≤s.re at hs
    linarith [(div_le_self hc.le hL).trans hc4]
  have hs1 : s.re<1 := lt_of_not_ge fun hh =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hh hz
  have htrans := (LFunction_changeLevel_strip_zero_order χ.conductor_dvd_level
    χ.primitiveCharacter hs0 hs1).1
  rw [χ.changeLevel_primitiveCharacter] at htrans
  have hzp := htrans.mp hz
  have hplog : 0<Real.log ((χ.conductor:ℝ)*(|s.im|+2)) := Real.log_pos (by
    have h3 : (3:ℝ)≤χ.conductor := by exact_mod_cast hcond
    nlinarith [abs_nonneg s.im])
  have hple : Real.log ((χ.conductor:ℝ)*(|s.im|+2)) ≤ L :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hwidth : c/L ≤ a/Real.log ((χ.conductor:ℝ)*(|s.im|+2)) :=
    div_le_div₀ ha.le hca hplog hple
  obtain ⟨hr,_,hi,_,_,_⟩ := hzfr χ.primitiveCharacter s (.inl hp)
    ((sub_le_sub_left hwidth 1).trans hs) hzp
  have hreal : (s.re:ℂ)=s := Complex.ext rfl (by simpa using hi.symm)
  have hcβ : 1-c/Real.log (Q+2) ≤ s.re :=
    (sub_le_sub_left (div_le_div_of_nonneg_left hc.le (by linarith) hlL) 1).trans hs
  have he : pageGapBad ⟨χ.conductor,χ.primitiveCharacter⟩ (1-s.re) := by
    refine ⟨show 2 ≤ χ.conductor from by omega,χ.primitiveCharacter_isPrimitive,hr,hp,?_⟩
    rw [sub_sub_cancel,hreal]
    exact hzp
  apply hgood (⟨χ.conductor,χ.primitiveCharacter⟩ : PagePair) (1-s.re) hcQ _ he
  linarith only [hcβ]

theorem page_arbitrarily_large_full_partial :
    ∃ c Z : ℝ, 0<c ∧ c≤1/4 ∧ 0<Z ∧ ∀ Q₀ : ℝ,
    ∃ Q : ℝ, 2≤Q ∧ Q₀≤Q ∧
      ∀ {q : ℕ} [NeZero q], (q:ℝ)≤Q → ∀ {χ : DirichletCharacter ℂ q},
      χ≠1 → ∀ {N k : ℕ} {Y : ℝ}, Real.exp 16≤Y → Q+2≤Real.exp (Real.sqrt (Real.log Y)) →
      k∈Icc 1 N → ‖psiChar k χ‖≤pagePartialError N Y c Z := by
  obtain ⟨c,hc,hc4,H⟩ := page_arbitrarily_large_full_zero_free
  obtain ⟨Z,hZ,HZ⟩ := norm_logDeriv_LFunction_re_gt_one_le
  refine ⟨c,Z,hc,hc4,hZ,fun Q₀ => ?_⟩
  obtain ⟨Q,hQ,hQ₀,hreg⟩ := H Q₀
  have hh {q : ℕ} [NeZero q] (hq : (q:ℝ)≤Q) {χ : DirichletCharacter ℂ q}
      (hχ : χ≠1) (N : ℕ) :=
    norm_psiChar_halfInteger_page hc hc4 hZ hQ hq hχ (HZ _) (fun hs => hreg hq hχ hs) N
  refine ⟨Q,hQ,hQ₀,fun {q} _ hq {χ} hχ {N k} {Y} hY hQY hk => ?_⟩
  have hC := pageCharacterConstant_pos hc hZ
  obtain ⟨hk1,hkN⟩ := mem_Icc.mp hk
  have hkr : (1:ℝ)≤k := by exact_mod_cast hk1
  have hkR : (k:ℝ)≤N := by exact_mod_cast hkN
  by_cases hsmall : (k:ℝ)≤Y
  · apply (norm_psiChar_le_const_mul_self (Nat.cast_nonneg k) χ).trans
    apply le_trans _ (le_max_left ..)
    have hl := Real.log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))
    nlinarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) k)]
  let x : ℝ := k+1/2
  have hx : Y≤x := by dsimp [x]; linarith
  have hY0 : 0<Y := (Real.exp_pos _).trans_le hY
  have hlog := Real.sqrt_le_sqrt (Real.log_le_log hY0 hx)
  have Hk := hh hq hχ k (hY.trans hx) (hQY.trans (Real.exp_le_exp.mpr hlog))
  have hfloor : ⌊x⌋₊=k := (Nat.floor_eq_iff (by dsimp [x]; positivity)).2
    (by dsimp [x]; constructor <;> linarith)
  have hpsi : psiChar k χ = psiChar x χ := by simp only [psiChar,Nat.floor_natCast,hfloor]
  rw [hpsi]
  apply Hk.trans (le_trans _ (le_max_right ..))
  change pageCharacterConstant c Z*x*Real.exp (-(c/256)*Real.sqrt (Real.log x)) ≤ _
  apply mul_le_mul _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlog (by linarith)))
    (Real.exp_pos _).le (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (show x≤2*(N:ℝ) by dsimp [x]; linarith) hC.le]

end AnalyticNumberTheory.PrimeDistribution
