import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk047

-- FaltArchRealReciprocalPivot
section
namespace DotFaltArchRootMass
open Polynomial DotFaltGraphSaturation DotFaltIntegralJet DotFaltActualTensorJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
set_option maxHeartbeats 3500000 in
theorem real_reciprocal_pivot {g A B : ℕ} (c : ℤ) (hc : c ≠ 0)
    (w : NumeratorColumn g A B → ℤ) (m : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (r s R₀ W₀ T M : ℝ) (hr : 0<r) (hs : 0<s) (hR : 0≤R₀) (hW : 0<W₀)
    (hT : 0≤T) (hM : 1≤M) (hVM : R₀+W₀≤M)
    (hHM : 1+|(c:ℝ)| * T^(2*g+1)≤M)
    (hcap : |(c:ℝ)⁻¹| * (R₀+W₀)^2+|(c:ℝ)⁻¹| * T≤T^(2*g+2))
    (J : Fin 2 →₀ ℕ) (u v u' v' : PowerSeries (PowerSeries ℝ))
    (hu : v^2=u+(c:PowerSeries (PowerSeries ℝ))*u^(2*g+2))
    (hu' : v'^2=u'+(c:PowerSeries (PowerSeries ℝ))*u'^(2*g+2))
    (hU : realRectMass r s hr.le hs.le (J 0) (J 1) u≤T)
    (hU' : realRectMass r s hr.le hs.le (J 0) (J 1) u'≤T)
    (hV : realRectMass r s hr.le hs.le (J 0) (J 1) v≤R₀)
    (hW' : realRectMass r s hr.le hs.le (J 0) (J 1) (v'+v)≤W₀)
    (P : MvPowerSeries (Fin 2) ℝ)
    (hP : P=flattenTwo (normalizedRecipNumerator g A B (c:PowerSeries (PowerSeries ℝ))
      u v u' v' (freeColumnNumerator w)))
    (hW₀ : MvPowerSeries.constantCoeff (flattenTwo (v'+v))≠0)
    (hC₀ : MvPowerSeries.constantCoeff (flattenTwo (1+(c:PowerSeries (PowerSeries ℝ))*
      secantSum (2*g+2) u u'))≠0)
    (hP₀ : MvPowerSeries.coeff J P≠0)
    (hmin : ∀ I≤J,I≠J → MvPowerSeries.coeff I P=0) :
    ‖MvPowerSeries.constantCoeff (flattenTwo (1+(c:PowerSeries (PowerSeries ℝ))*
      secantSum (2*g+2) u u'))‖^m * ‖MvPowerSeries.coeff J P‖ * (r^(J 0)*s^(J 1)) ≤
    ‖MvPowerSeries.constantCoeff (flattenTwo (v'+v))‖^m *
      (((1+|(c:ℝ)| * (2*g+2)*T^(2*g+1))^m*(columnMass (freeColumnNumerator w)*M^(2*(A+B))))/W₀^m) := by
  let n := 2*g+2
  have hn : 1<n := by omega
  let μ := graphMass R₀ W₀ hR hW.le
  have hμ : μ 1=1 := graphMass_one ..
  let k : FullGraphBase := C (C ((c:ℝ)⁻¹))
  have hcℝ : (c:ℝ)≠0 := by exact_mod_cast hc
  have hk : (c:FullGraphBase)*(-k) = -1 := by
    change C (C (c:ℝ)) * -(C (C ((c:ℝ)⁻¹))) = -1
    rw [←map_neg,←map_neg,←map_mul,←map_mul,mul_neg,mul_inv_cancel₀ hcℝ,map_neg,map_one,map_neg,map_one]
  have hμk : μ (-k)=|(c:ℝ)⁻¹| := by
    rw [map_neg_eq_map]
    change polynomialMass (firstGraphMass R₀ hR) W₀ (C (C ((c:ℝ)⁻¹)))=_
    rw [polynomialMass_C]
    change polynomialMass realScalarMass R₀ (C ((c:ℝ)⁻¹))=_
    rw [polynomialMass_C]
    exact Real.norm_eq_abs _
  let x := graphX
  let z := graphW - x
  have hx : μ x=R₀ := graphMass_X ..
  have hw : μ graphW=W₀ := graphMass_W ..
  have hz : μ z≤R₀+W₀ := by
    have hh := map_add_le_add μ graphW (-x)
    rw [←sub_eq_add_neg,map_neg_eq_map,hx,hw,add_comm] at hh
    exact hh
  have hcap₁ (V : FullGraphBase) (hV₁ : μ V≤R₀+W₀) :
      μ (-(-k)*V^2)+μ (-k)*T≤T^n := by
    have hh : μ (-(-k)*V^2) ≤ |(c:ℝ)⁻¹| * (R₀+W₀)^2 := by
      refine (map_mul_le_mul μ _ _).trans ?_
      rw [map_neg_eq_map μ (-k),hμk]
      exact mul_le_mul_of_nonneg_left
        ((map_pow_le_pow' hμ.le _ _).trans (pow_le_pow_left₀ (apply_nonneg _ _) hV₁ _)) (abs_nonneg _)
    rw [hμk]
    exact (add_le_add hh le_rfl).trans hcap
  let A₁ := recipComparisonFirst g (-k) x
  let f₁ := AdjoinRoot.of A₁
  let A₂ := recipComparisonSecond g (-k) x graphW
  let f₂ := AdjoinRoot.of A₂
  let f := f₂.comp f₁
  let D := AdjoinRoot A₂
  have hx' : μ x≤R₀+W₀ := hx.le.trans (le_add_of_nonneg_right hW.le)
  let hm₁ := graphLinearRelation_monic n hn (-(-k)*x^2) (-k)
  let hd₁ := graphLinearRelation_degree n hn (-(-k)*x^2) (-k)
  let ρ₁ := rootLinearSeminorm μ T hT A₁ hm₁ n hn hd₁ _ _
    (graphLinearRelation_root n (-(-k)*x^2) (-k)) (hcap₁ x hx')
  letI : Nontrivial (AdjoinRoot A₁) :=
    (AdjoinRoot.nontrivial_iff_of_monic hm₁).mpr (by rw [degree_eq_natDegree hm₁.ne_zero,hd₁]; exact_mod_cast (show 0<n by omega))
  have hρ₁ (a : FullGraphBase) : ρ₁ (f₁ a)=μ a := rootMass_of_pos μ T A₁ hm₁ (hd₁ ▸ (show 0<n by omega)) a
  let hm₂ := graphLinearRelation_monic n hn (-f₁ (-k)*(f₁ z)^2) (f₁ (-k))
  let hd₂ := graphLinearRelation_degree n hn (-f₁ (-k)*(f₁ z)^2) (f₁ (-k))
  have hcap₂ : ρ₁ (-f₁ (-k)*(f₁ z)^2)+ρ₁ (f₁ (-k))*T≤T^n := by
    rw [←map_neg,←map_pow,←map_mul,hρ₁,hρ₁]
    exact hcap₁ z hz
  let ρ := rootLinearSeminorm ρ₁ T hT A₂ hm₂ n hn hd₂ _ _
    (graphLinearRelation_root n (-f₁ (-k)*(f₁ z)^2) (f₁ (-k))) hcap₂
  have hρ₂ (a : AdjoinRoot A₁) : ρ (f₂ a)=ρ₁ a :=
    rootMass_of_pos ρ₁ T A₂ hm₂ (hd₂ ▸ (show 0<n by omega)) a
  have hρ (a : FullGraphBase) : ρ (f a)=μ a := (hρ₂ _).trans (hρ₁ _)
  have hρone : ρ 1=1 := by rw [←map_one f,hρ,hμ]
  have hρ₁one : ρ₁ 1=1 := by rw [←map_one f₁,hρ₁,hμ]
  let U : D := f₂ (AdjoinRoot.root A₁)
  let U' : D := AdjoinRoot.root A₂
  let V : D := f x
  let V' : D := f z
  let W : D := f graphW
  let Q : D := normalizedRecipNumerator g A B (c:D) U V U' V' (freeColumnNumerator w)
  let C₀ : D := 1+(c:D)*secantSum n U U'
  have hshift (q : D) : ρ (W^m*q)=W₀^m*ρ q := by
    change ρ ((f graphW)^m*q)=_
    rw [←map_pow]
    exact rootMass_scale_exact ρ₁ T _ (f₁ (graphW^m))
      (fun y => rootMass_scale_exact μ T _ (graphW^m) (graphMass_shift R₀ W₀ hR hW.le m) A₁ hm₁ y)
      A₂ hm₂ q
  have hdiv : W^m ∣ C₀^m*Q := reciprocal_comparison_dvd c hc (-k) x graphW hk w m hN
  have hρC (i : ℤ) : ρ (i:D)=|(i:ℝ)| := by rw [←map_intCast f i,hρ,graphMass_int]
  have hρU : ρ U=T := by
    change ρ (f₂ (AdjoinRoot.root A₁))=_
    rw [hρ₂]
    change rootMass μ T A₁ hm₁ (AdjoinRoot.root A₁)=_
    rw [rootMass_root_pos μ T A₁ hm₁ (hd₁ ▸ hn),hμ,one_mul]
  have hρU' : ρ U'=T := by
    change rootMass ρ₁ T A₂ hm₂ (AdjoinRoot.root A₂)=_
    rw [rootMass_root_pos ρ₁ T A₂ hm₂ (hd₂ ▸ hn),hρ₁one,one_mul]
  have hρV : ρ V≤M := (hρ _).le.trans (hx'.trans hVM)
  have hρV' : ρ V'≤M := (hρ _).le.trans (hz.trans hVM)
  have hH (a : D) (ha : ρ a=T) : ρ (1+(c:D)*a^(2*g+1))≤M := by
    exact (map_add_le_add ρ _ _).trans
      ((add_le_add hρone.le ((map_mul_le_mul ρ _ _).trans (by
        rw [hρC]
        exact mul_le_mul_of_nonneg_left ((map_pow_le_pow' hρone.le a _).trans_eq (by rw [ha])) (abs_nonneg _)))).trans hHM)
  have hρQ := reciprocal_columnMass_bound w ρ M hM hρone.le (fun i => (hρC i).le) (c:D)
    U V U' V' hρV hρV' (hH U hρU) (hH U' hρU')
  have hSec : ρ (secantSum n U U')≤(n:ℝ)*T^(n-1) := by
    unfold secantSum
    have hsum (s : Finset ℕ) (a : ℕ → D) : ρ (∑ i ∈ s, a i)≤∑ i ∈ s,ρ (a i) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi]
        exact (map_add_le_add ρ _ _).trans (add_le_add (le_refl _) ih)
    refine (hsum _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range n, T^(n-1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h := Finset.mem_range.mp hi
        refine (map_mul_le_mul ρ _ _).trans ?_
        rw [show T^(n-1)=T^i*T^(n-1-i) by rw [←pow_add,show i+(n-1-i)=n-1 by omega]]
        exact mul_le_mul ((map_pow_le_pow' hρone.le _ _).trans_eq (by rw [hρU']))
          ((map_pow_le_pow' hρone.le _ _).trans_eq (by rw [hρU]))
          (apply_nonneg _ _) (pow_nonneg hT _)
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hρC₀ : ρ C₀≤1+|(c:ℝ)| * (2*g+2)*T^(2*g+1) := by
    refine (map_add_le_add ρ _ _).trans (add_le_add hρone.le ((map_mul_le_mul ρ _ _).trans ?_))
    rw [hρC,mul_assoc]
    have hd : n-1=2*g+1 := by omega
    rw [hd] at hSec
    exact mul_le_mul_of_nonneg_left (by simpa only [n,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hSec) (abs_nonneg _)
  have hρUQ := (map_mul_le_mul ρ (C₀^m) Q).trans (mul_le_mul
    ((map_pow_le_pow' hρone.le _ _).trans (pow_le_pow_left₀ (apply_nonneg _ _) hρC₀ _))
    hρQ (apply_nonneg _ _) (by positivity))
  let ν := realRectMass r s hr.le hs.le (J 0) (J 1)
  have hν : ν 1≤1 := (realRectMass_one ..).le
  let e : ℝ →+* PowerSeries (PowerSeries ℝ) := PowerSeries.C.comp PowerSeries.C
  have he (a : ℝ) : ν (e a)≤|a| := by
    change realRectMass r s hr.le hs.le (J 0) (J 1) (PowerSeries.C (PowerSeries.C a))≤_
    unfold realRectMass
    rw [finiteSeriesSeminorm_C]
    unfold realInnerMass
    rw [finiteSeriesSeminorm_C]
    exact (Real.norm_eq_abs a).le
  let E₀ := graphEval e v (v'+v)
  have ev : E₀ x=v := graphEval_X ..
  have ew : E₀ graphW=v'+v := graphEval_W ..
  have ev' : E₀ z=v' := by change E₀ (graphW - x)=_; rw [map_sub,ew,ev,add_sub_cancel_right]
  have ekc : (c:PowerSeries (PowerSeries ℝ))*E₀ (-k)=-1 := by
    have h := congrArg E₀ hk
    simpa only [map_mul,map_neg,map_intCast,map_one] using h
  have eh (u₀ v₀ k₀ : PowerSeries (PowerSeries ℝ)) (hk₀ : (c:PowerSeries (PowerSeries ℝ))*k₀=-1)
      (hu₀ : v₀^2=u₀+(c:PowerSeries (PowerSeries ℝ))*u₀^n) :
      u₀^n=(-k₀)*v₀^2+k₀*u₀ := by
    linear_combination k₀*hu₀ + u₀^n*hk₀
  have E₁q : A₁.eval₂ E₀ u=0 := by
    rw [graphLinearRelation_eval,map_mul,map_neg,map_pow,ev,eh u v _ ekc hu]
    simp only [map_neg]
    ring
  let E₁ := AdjoinRoot.lift E₀ u E₁q
  have e₁ (a : FullGraphBase) : E₁ (f₁ a)=E₀ a := AdjoinRoot.lift_of _
  have E₂q : A₂.eval₂ E₁ u'=0 := by
    rw [graphLinearRelation_eval,eh u' v' _ ekc hu']
    change _ - (E₁ (f₁ (-k)) * u' + E₁ (-f₁ (-k) * (f₁ z)^2))=0
    rw [map_mul,map_neg,map_pow,e₁ (-k),e₁ z,ev']
    simp only [map_neg,e₁] <;> ring
  let E := AdjoinRoot.lift E₁ u' E₂q
  have e₂ (a : AdjoinRoot A₁) : E (f₂ a)=E₁ a := AdjoinRoot.lift_of _
  have eU : E U=u := (e₂ _).trans (AdjoinRoot.lift_root _)
  have eU' : E U'=u' := AdjoinRoot.lift_root _
  have eV : E V=v := (e₂ _).trans ((e₁ _).trans ev)
  have eV' : E V'=v' := (e₂ _).trans ((e₁ _).trans ev')
  have eW : E W=v'+v := (e₂ _).trans ((e₁ _).trans ew)
  have eQ : flattenTwo (E Q)=P := by
    rw [hP]
    change flattenTwo (E (normalizedRecipNumerator g A B (c:D) U V U' V' _))=_
    rw [normalizedRecipNumerator_map,map_intCast,eU,eV,eU',eV']
  have eC : E C₀=1+(c:PowerSeries (PowerSeries ℝ))*secantSum (2*g+2) u u' := by
    simp [C₀,n,secantSum,eU,eU']
  have hE₁ (a : AdjoinRoot A₁) : ν (E₁ a)≤ρ₁ a :=
    rootMass_eval_bound μ ν hT hν A₁ hm₁ E₁
      (fun a => by rw [e₁]; exact graphMass_eval ν hν R₀ W₀ hR hW.le e he v (v'+v) hV hW' a)
      (by change ν (E₁ (AdjoinRoot.root A₁))≤T; exact (congrArg ν (AdjoinRoot.lift_root E₁q)).le.trans hU) a
  have hE (a : D) : ν (E a)≤ρ a :=
    rootMass_eval_bound ρ₁ ν hT hν A₂ hm₂ E (fun a => (congrArg ν (e₂ a)).le.trans (hE₁ a))
      ((congrArg ν eU').le.trans hU') a
  have h := real_full_graph_via_quotient_mass ρ r s hr hs J m E hE W (C₀^m) Q hdiv
    (W₀^m) _ (pow_pos hW _) hshift hρUQ (by rwa [eW])
    (by rw [map_pow,map_pow,map_pow,eC]; exact pow_ne_zero _ hC₀) (by rwa [eQ]) (by simpa only [eQ] using hmin)
  simpa only [eW,eQ,map_pow,eC,norm_pow] using h
end DotFaltArchRootMass
end
