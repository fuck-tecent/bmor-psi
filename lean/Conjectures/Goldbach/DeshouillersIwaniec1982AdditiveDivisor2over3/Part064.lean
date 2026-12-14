import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part063
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part035

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 Filter
noncomputable section
open Classical

set_option maxHeartbeats 600000 in
theorem global_retained_power {ν ε : ℝ} (hn : 0 < ν) (hn' : ν < 1/6)
    (he : 0 < ε) (he' : ε ≤ 1/2) (h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℝ in atTop, ∀ (Δ η : ℝ), M^(2/3:ℝ) ≤ Δ → η ≤ 1 →
      ∀ (W : ℝ → ℂ), ContDiff ℝ 2 W →
      ‖modePortion W h M Δ η (retainedMode M Δ (M^ν))‖ ≤ C*M^(2/3+13*ν/2+14*ε)*cutoffVariation W M := by
  obtain ⟨D,hD,main⟩ := signed_box_power hn hn' he he' h
  obtain ⟨K,hK,grid⟩ := radial_grid_log_budget hn
  refine ⟨8*(h.divisors.card:ℝ)*K*D,by positivity,?_⟩
  filter_upwards [main,eventually_ge_atTop (1600:ℝ),eventually_ge_atTop (h:ℝ)] with M Hbox hm hh
  intro Δ η hΔ hη W hW
  let N := ⌊M^6⌋₊
  let q := 2/3+9*ν/2+14*ε
  let E := D*M^q*cutoffVariation W M
  have hm1 : 1 ≤ M := by linarith
  have hm0 := zero_lt_one.trans_le hm1
  have Δ1 := (Real.one_le_rpow hm1 (by norm_num : (0:ℝ)≤2/3)).trans hΔ
  have hV : 0 ≤ cutoffVariation W M := intervalIntegral.integral_nonneg (by linarith)
    (fun x hx => add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (by linarith [hx.1])))
  have hE : 0 ≤ E := by dsimp only [E];positivity
  let Z (g : ℕ) (s : ℕ × ℕ) := ∑ k∈boxFrequencies (gridCutoff M Δ η g s),(2*(Real.pi:ℂ)*I*k)⁻¹*
    ∑ l∈(Finset.Icc (-⌊transverseCutoff M η (2^s.2) g s.1 k⌋) ⌊transverseCutoff M η (2^s.2) g s.1 k⌋).filter
      (retainedMode M Δ (M^ν) g s k),frequencyBlock W h g s.1 (weilDivisorLimit M h g) M (2^s.2) k l
  have gs (g : ℕ) (hg : g∈h.divisors) (s : ℕ × ℕ) (hs : s ∈ radialGrid (weilDivisorLimit M h g)) : ‖Z g s‖ ≤ 2*E := by
    obtain ⟨i,j⟩ := s
    let S := boxFrequencies (gridCutoff M Δ η g (i,j))
    have eq : Z g (i,j) = _ := physical_signed_rows W h g i j (T:=M^ν) hm hh hg hs Δ1 hη
    have bp (f : Bool) : ‖weightedFrequencySum W h g i j M Δ (M^ν) f (signedRows S N f) (Finset.Icc 1 N)‖ ≤ E :=
      Hbox g i j Δ hg hs hΔ W hW f _ _ (Finset.filter_subset ..) (Finset.Subset.rfl)
    rw [eq];exact (norm_add_le ..).trans ((add_le_add (bp false) (bp true)).trans_eq (by ring))
  have gsum (g : ℕ) (hg : g∈h.divisors) : ‖∑ s∈radialGrid (weilDivisorLimit M h g),Z g s‖ ≤ K*(M^ν)^2*(2*E) := by
    let n := weilDivisorLimit M h g
    have n2 := (divisor_range_cost hm1 hh (Nat.pos_of_mem_divisors hg)).1
    have nle : n ≤ n^2 := by cases n <;> simp [pow_two]
    have nM : (n:ℝ) ≤ 20*M := (by exact_mod_cast nle : (n:ℝ) ≤ (n:ℝ)^2).trans n2
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum (gs g hg)).trans
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (grid n M hm1 nM) (by positivity)
  change ‖(4:ℂ)*∑ g∈h.divisors,∑ s∈radialGrid (weilDivisorLimit M h g),Z g s‖ ≤ _
  rw [norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum gsum)) (by norm_num : (0:ℝ)≤4)).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  have id : M^(2/3+13*ν/2+14*ε) = (M^ν)^2*M^q := by
    rw [sq,←Real.rpow_add hm0,←Real.rpow_add hm0];dsimp only [q];congr 1;ring
  rw [id];dsimp only [E];exact le_of_eq (by ring)
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 600000 in
theorem smoothed_two_thirds {δ : ℝ} (hδ : 0 < δ) (h : ℕ) (hh : 1 ≤ h) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℝ in atTop, ∀ Δ A B : ℝ,
    M^(2/3:ℝ) ≤ Δ → Δ ≤ M → 0 ≤ A → 0 ≤ B →
    ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W → (∀ x∉Icc (M/2) (4*M), W x = 0) →
    W =ᶠ[𝓝 (M/2)] 0 → W =ᶠ[𝓝 (4*M)] 0 → (∀ x,‖W x‖ ≤ A) →
    (∀ i ≤ N,∀ x∈Icc (M/2) (4*M),Δ^i*‖iteratedDeriv i W x‖ ≤ B) →
    ‖(∑ m∈Finset.Icc 1 ⌊4*M⌋₊, ((m.divisors.card*(m+h).divisors.card:ℕ):ℂ)*W (m:ℝ)) -
      (∫ x in (M/2)..(4*M), W x*((estermannC2 h:ℂ)*(Real.log x)^2+(estermannC1 h:ℂ)*Real.log x+(estermannC0 h:ℂ)))‖ ≤
      C*(A+B+cutoffVariation W M)*M^(2/3+δ) := by
  let ν := min (1/600:ℝ) (δ/100)
  have hn : 0 < ν := lt_min (by norm_num) (by positivity)
  have hn1 : ν ≤ 1/600 := min_le_left .. 
  have hn2 : ν ≤ δ/100 := min_le_right ..
  obtain ⟨n,C,D,E,hC,hD,hE,pre⟩ := smoothed_divisor_stationary (η:=1) (by norm_num) (by norm_num) hδ hn (by linarith) h hh
  obtain ⟨k,F,hF,tail⟩ := stationary_retained_error hn
  obtain ⟨G,hG,spec⟩ := global_retained_power hn (by linarith) hn (by linarith) h
  let K := C+D*h.divisors.card+2*E+F*h.divisors.card+G
  have kp : 0 < K := by dsimp only [K];positivity
  refine ⟨max (n+2) (k+1),K,kp,?_⟩
  filter_upwards [spec,eventually_ge_atTop (4:ℝ),eventually_ge_atTop (h:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually_ge_atTop (h:ℝ)] with M spec hm hhM hhM'
  intro Δ A B hΔ hd hA hB W hW hs hL hR hw hJ
  have hm1 : 1 ≤ M := by linarith
  have Δ1 := (Real.one_le_rpow hm1 (by norm_num : (0:ℝ)≤2/3)).trans hΔ
  have st := pre hm Δ1 hd hhM' hA hB W hW hs hL hR hw (fun i hi => hJ i (hi.trans (le_max_left ..)))
  have lng := tail W hW h M Δ 1 B Δ1 hd le_rfl hhM hB hs hL hR (fun i hi => hJ i (hi.trans (le_max_right ..)))
  have sb := spec Δ 1 hΔ le_rfl W (hW.of_le (by norm_num))
  let p := M^(2/3+δ)
  let V := cutoffVariation W M
  have hv : 0 ≤ V := intervalIntegral.integral_nonneg (by linarith)
    (fun x hx => add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) (by linarith [hx.1])))
  have p1 : 1 ≤ p := Real.one_le_rpow hm1 (by linarith)
  have p0 : M^(2/3:ℝ) ≤ p := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have pg : M^(2/3+13*ν/2+14*ν) ≤ p := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have tri (a b c : ℂ) : ‖a‖ ≤ ‖a-b‖+‖b-c‖+‖c‖ := by
    calc ‖a‖ = ‖((a-b)+(b-c))+c‖ := by ring_nf
         _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
  apply (tri _ _ _).trans ((add_le_add (add_le_add st lng) sb).trans _)
  change C*A*p + D*h.divisors.card*B+E*(M^(2/3:ℝ)*V+B)+F*h.divisors.card*B+G*M^(2/3+13*ν/2+14*ν)*V ≤ K*(A+B+V)*p
  have step : C*A*p + D*h.divisors.card*B+E*(M^(2/3:ℝ)*V+B)+F*h.divisors.card*B+G*M^(2/3+13*ν/2+14*ν)*V ≤
      (C*A + D*h.divisors.card*B + E*(V+B)+F*h.divisors.card*B+G*V)*p := by
    have e := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right p0 hv)
       (show B ≤ B*p by nlinarith only [mul_le_mul_of_nonneg_left p1 hB])) hE
    have inc (d : ℝ) (d0 : 0 ≤ d) : d*B ≤ d*B*p := by nlinarith only [mul_le_mul_of_nonneg_left p1 (mul_nonneg d0 hB)]
    nlinarith only [e,inc (D*h.divisors.card) (by positivity),inc (F*h.divisors.card) (by positivity),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pg hG) hv]
  apply step.trans (mul_le_mul_of_nonneg_right _ (zero_le_one.trans p1))
  let S := A+B+V
  have ua : A ≤ S := by dsimp only [S];linarith
  have ub : B ≤ S := by dsimp only [S];linarith
  have uv : V ≤ S := by dsimp only [S];linarith
  have uvb : V+B ≤ S := by dsimp only [S];linarith
  change _ ≤ K*S
  dsimp only [K]
  nlinarith only [mul_le_mul_of_nonneg_left ua hC.le,mul_le_mul_of_nonneg_left ub (mul_nonneg hD (Nat.cast_nonneg h.divisors.card)),
    mul_le_mul_of_nonneg_left ub (mul_nonneg hF (Nat.cast_nonneg h.divisors.card)),mul_le_mul_of_nonneg_left uv hG,
    mul_le_mul_of_nonneg_left uvb hE,mul_nonneg hE (hA.trans ua)]
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979 Filter MeasureTheory
noncomputable section

def sharpDensity (h : ℕ) (x : ℝ) := estermannC2 h*(Real.log x)^2+estermannC1 h*Real.log x+estermannC0 h
def sharpMain (h : ℕ) (x : ℝ) := x*(estermannC2 h*(Real.log x)^2+
  (estermannC1 h-2*estermannC2 h)*Real.log x+(estermannC0 h-estermannC1 h+2*estermannC2 h))

theorem leading_coefficient (h : ℕ) (hh : 1 ≤ h) :
    estermannC2 h=(6/Real.pi^2)*∑ d∈h.divisors,(1:ℝ)/(d:ℝ) := by
  unfold estermannC2 ramanujanLogSum
  simpa [sigmaNegOne] using tsum_ramanujanSumReal_div_sq hh

theorem sharpMain_derivative (h : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (sharpMain h) (sharpDensity h x) x := by
  let a := estermannC2 h
  let b := estermannC1 h
  let c := estermannC0 h
  have lg := Real.hasDerivAt_log hx.ne'
  have deriv := (hasDerivAt_id x).mul ((((lg.pow 2).const_mul a).add (lg.const_mul (b-2*a))).add_const (c-b+2*a))
  apply deriv.congr_deriv
  dsimp only [sharpDensity,a,b,c,id,Pi.add_apply,Pi.pow_apply];field_simp [hx.ne'];ring

theorem int_sharpDensity (h : ℕ) {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b,sharpDensity h x) = sharpMain h b-sharpMain h a := by
  have hp (x : ℝ) (hx : x∈uIcc a b) : 0<x := ha.trans_le (by rw [uIcc_of_le hab] at hx;exact hx.1)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => sharpMain_derivative h (hp x hx))
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have lg := Real.continuousAt_log (hp x hx).ne'
  exact ((continuousAt_const.mul (lg.pow 2)).add (continuousAt_const.mul lg)).add continuousAt_const

theorem dyadic_power_transfer (F : ℝ → ℝ) {q : ℝ} (hq : 0 < q)
    (localBound : ∀ R : ℝ,∃ B : ℝ,∀ x∈Icc (1:ℝ) R,|F x| ≤ B)
    {C : ℝ} (C0 : 0 ≤ C) (H : ∀ᶠ x : ℝ in atTop, |F (2*x)-F x| ≤ C*x^q) :
    ∃ D : ℝ,0<D ∧ ∀ x:ℝ,1 ≤ x → |F x| ≤ D*x^q := by
  obtain ⟨T,ht⟩ := eventually_atTop.1 H
  let R := 2*max T 2
  obtain ⟨B,hB⟩ := localBound R
  have p : 1 < (2:ℝ)^q := Real.one_lt_rpow (by norm_num) hq
  let D := max (max B 1) (C/((2:ℝ)^q-1))
  have db := (le_max_left B 1).trans (le_max_left .. : max B 1 ≤ D)
  have dp : 0 < D := zero_lt_one.trans_le ((le_max_right B 1).trans (le_max_left ..))
  have dc : C ≤ D*((2:ℝ)^q-1) := (div_le_iff₀ (by linarith)).mp (le_max_right .. : C/((2:ℝ)^q-1) ≤ D)
  refine ⟨D,dp,?_⟩
  have ind (n : ℕ) : ∀ x:ℝ,⌊x⌋₊=n → 1≤x → |F x| ≤ D*x^q := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x nx hx
      by_cases xr : x ≤ R
      · exact (hB x ⟨hx,xr⟩).trans (db.trans (le_mul_of_one_le_right dp.le (Real.one_le_rpow hx hq.le)))
      · have rr : 2*max T 2 < x := lt_of_not_ge xr
        have h1 : 1 ≤ x/2 := by linarith [le_max_right T 2]
        have t1 : T ≤ x/2 := by linarith [le_max_left T 2]
        have sub : ⌊x/2⌋₊ < n := by
          rw [←nx];apply Nat.lt_of_succ_le;apply Nat.le_floor
          push_cast;linarith [Nat.floor_le (zero_le_one.trans h1),le_max_right T 2]
        have t2 := ht (x/2) t1
        rw [show 2*(x/2)=x by ring] at t2
        have ix := ih _ sub (x/2) rfl h1
        have eq : x^q = (2:ℝ)^q*(x/2)^q := by rw [←Real.mul_rpow (by norm_num) (by linarith : 0 ≤ x/2)];congr 1;ring
        calc |F x| = |(F x-F (x/2))+F (x/2)| := by ring_nf
             _ ≤ _ := abs_add_le _ _
             _ ≤ _ := add_le_add t2 ix
             _ ≤ _ := by rw [eq];nlinarith only [mul_le_mul_of_nonneg_right dc (Real.rpow_nonneg (by linarith : 0 ≤ x/2) q)]
  exact fun x hx => ind _ x rfl hx
end
end DiAdditiveResearch.Arithmetic
end
