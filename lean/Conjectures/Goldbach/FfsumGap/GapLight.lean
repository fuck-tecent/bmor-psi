import Conjectures.Goldbach.FfsumGap.GapSplice

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/


/- Source Part64CollarHeavyFourier -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter MeasureTheory
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1 SuperPolyChar2.Part52LocalDensity
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86CaseTwo
open scoped Classical Topology FourierTransform
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance CollarHeavyFourierfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

export SuperPolyChar2.Part64 (GoodPair unequal_heavy_frequency)
set_option maxHeartbeats 4000000 in
private theorem cut_ratio (x t : ℝ) :
    x/((freqCut x t:ℝ)+1) ≤ 1000*(1+|t|) := by
  have gp := gap_pos
  apply (div_le_iff₀ (by positivity)).mpr
  have H := (div_lt_iff₀ (by positivity : (0:ℝ)<1000*(1+|t|))).mp (freqCut_next x t)
  linarith only [H]

set_option maxHeartbeats 4000000 in
theorem unequal_heavy_decay {n m k : ℕ} {h : K[X]} {δ : ℝ}
    (hn : 3*gapN≤ n) (hmN : n-gapN≤ m ∧ m≤n) (hkN : n-gapN≤ k ∧ k≤n)
    (hd : 0<δ) (hd1 : δ≤1) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h) (ξ t : ℝ) :
    (δ*(m:ℝ)*(k:ℝ)) *
      ((∑ F : MonicDegK K m, if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then
        (∏ P∈irredSuppK F.val,freqWeight (δ*m) ξ P.natDegree) *
          (∏ P∈irredSuppK (F.val+h),freqWeight k t P.natDegree) else 0) /
        (qK K:ℝ)^m) ≤
      freqDecayConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) *
        (1+|ξ|)^(FExp+1)*(1+|t|)^(YExp+1) := by
  have gp := gap_pos
  let u := ((freqCut (δ*m) ξ : ℕ):ℝ)+1
  let v := ((freqCut k t : ℕ):ℝ)+1
  let P := 1+|ξ|
  let Q := 1+|t|
  let σ := movingSingular h
  let C := freqConst K
  let R := Real.exp (-(1:ℝ)/(25*δ))
  let S := Real.exp (1/10:ℝ)
  have hm : 0< m := by omega
  have hk : 0< k := by omega
  have nh : 0 < (n:ℝ) := by exact_mod_cast (show 0< n by omega)
  have pu : 0<u := by dsimp [u]; positivity
  have pv : 0<v := by dsimp [v]; positivity
  have pP : 0<P := by dsimp [P]; positivity
  have pQ : 0<Q := by dsimp [Q]; positivity
  have σ0 : 0≤σ := (by norm_num : (0:ℝ)≤1/9).trans (movingSingular_ge_ninth hadm)
  have C0 : 0≤C := by unfold C freqConst Part52JointBinBound.rate; positivity
  have R0 : 0≤R := by dsimp [R]; positivity
  have S0 : 0≤S := by dsimp [S]; positivity
  have hF : δ*m/u≤1000*P := cut_ratio (δ*m) ξ
  have hY : (k:ℝ)/v≤1000*Q := cut_ratio k t
  have capm : (n:ℝ)+1≤2*m := by exact_mod_cast (show n+1≤2*m by omega)
  have capk : (n:ℝ)+1≤2*k := by exact_mod_cast (show n+1≤2*k by omega)
  have cutF : ((n:ℝ)+1)/u≤(2000/δ)*P := by
    have D := mul_le_mul_of_nonneg_left hF (show 0≤2/δ by positivity)
    have e1 : (2/δ)*(δ*m/u) = 2*m/u := by field_simp
    have e2 : (2/δ)*(1000*P) = (2000/δ)*P := by ring
    rw [e1,e2] at D
    exact (div_le_div_of_nonneg_right capm pu.le).trans D
  have cutY : ((n:ℝ)+1)/v≤2000*Q := by
    have H := mul_le_mul_of_nonneg_left hY (show (0:ℝ)≤2 by norm_num)
    have e : 2*((k:ℝ)/v)=2*k/v := by ring
    rw [e] at H
    exact (div_le_div_of_nonneg_right capk pv.le).trans
      (H.trans_eq (by ring))
  have h := unequal_heavy_frequency hm hk hmN.2 (by omega) hkN.2 hd hd1 h0 hadm ξ t
  have h' := mul_le_mul_of_nonneg_left h (show 0≤δ*(m:ℝ)*(k:ℝ) by positivity)
  apply h'.trans
  change δ*(m:ℝ)*(k:ℝ)*((R*S)*(C*σ/(u*v)*(((n:ℝ)+1)/u)^FExp*(((n:ℝ)+1)/v)^YExp)) ≤ _
  have scalar :
      (δ*m/u)*((k:ℝ)/v)*((((n:ℝ)+1)/u)^FExp)*(((n:ℝ)+1)/v)^YExp ≤
        (1000*P)*(1000*Q)*(((2000/δ)*P)^FExp)*((2000*Q)^YExp) :=
    mul_le_mul (mul_le_mul (mul_le_mul hF hY (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) cutF _) (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) cutY _) (by positivity) (by positivity)
  have Abs := heavy_rankin_absorb FExp (x:=δ⁻¹) (by positivity)
  have ER : Real.exp (-δ⁻¹/25) = R := by unfold R; congr 1; ring
  have ES : Real.exp (-3*δ⁻¹/100) = Real.exp (-(3:ℝ)/(100*δ)) := by congr 1; ring
  rw [ER,ES] at Abs
  calc
    _ = (C*σ*R*S)*((δ*m/u)*((k:ℝ)/v)*((((n:ℝ)+1)/u)^FExp)*(((n:ℝ)+1)/v)^YExp) := by
      field_simp
    _ ≤ (C*σ*R*S)*((1000*P)*(1000*Q)*(((2000/δ)*P)^FExp)*((2000*Q)^YExp)) :=
      mul_le_mul_of_nonneg_left scalar (by positivity)
    _ = (C*σ*S*(1000:ℝ)^2*(2000:ℝ)^(FExp+YExp)*P^(FExp+1)*Q^(YExp+1))*(δ⁻¹^FExp*R) := by
      rw [mul_pow,mul_pow,div_eq_mul_inv,mul_pow,pow_add (2000:ℝ),pow_succ P,pow_succ Q]
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left Abs (by positivity)).trans_eq
      unfold freqDecayConst C S σ P Q
      ring

set_option maxHeartbeats 4000000 in
theorem unequal_heavy_schwartz {n m k : ℕ} {h : K[X]} {δ : ℝ}
    (hn : 3*gapN≤ n) (hmN : n-gapN≤ m ∧ m≤n) (hkN : n-gapN≤ k ∧ k≤n)
    (hd : 0<δ) (hd1 : δ≤1) (h0 : h ≠ 0) (hadm : qK K = 2 → X*(X+1)∣h)
    (f g : SchwartzMap ℝ ℂ) (a b : ℝ) :
    (δ*(m:ℝ)*(k:ℝ)) *
      ((∑ F : MonicDegK K m, if GoodPair n h F.val ∧ heavySmoothRegion δ m F.val then
        ‖schwartzMu f (δ*m) a F.val‖*‖schwartzMu g k b (F.val+h)‖ else 0) /
        (qK K:ℝ)^m) ≤
      freqDecayConst K * movingSingular h * Real.exp (-(3:ℝ)/(100*δ)) *
        FourierMoment f (FExp+1) * FourierMoment g (YExp+1) := by
  have gp := gap_pos
  let q : ℝ := qK K
  let c : ℝ := δ*(m:ℝ)*(k:ℝ)/q^m
  let E (F : MonicDegK K m) := GoodPair n h F.val ∧ heavySmoothRegion δ m F.val
  let A (F : MonicDegK K m) ξ := S86CaseTwo.spectrum f (δ*m) F.val ξ
  let B (F : MonicDegK K m) t := S86CaseTwo.spectrum g k (F.val+h) t
  let W (F : MonicDegK K m) ξ t := if E F then A F ξ*B F t else 0
  let H (ξ t : ℝ) := c*∑ F : MonicDegK K m, W F ξ t
  let ff (ξ : ℝ) := (1+|ξ|)^(FExp+1)*‖(𝓕 f : SchwartzMap ℝ ℂ) ξ‖
  let gg (t : ℝ) := (1+|t|)^(YExp+1)*‖(𝓕 g : SchwartzMap ℝ ℂ) t‖
  let M := freqDecayConst K*movingSingular h*Real.exp (-(3:ℝ)/(100*δ))
  have q0 : 0<q := by dsimp [q]; exact_mod_cast (qK_pos (K:=K))
  have c0 : 0≤c := by dsimp [c]; positivity
  have ffI : Integrable ff := schwartz_weighted_L1 (𝓕 f) _
  have ggI : Integrable gg := schwartz_weighted_L1 (𝓕 g) _
  have A0 (F : MonicDegK K m) (ξ : ℝ) : 0≤A F ξ := spectrum_nonneg _ _ _ _
  have B0 (F : MonicDegK K m) (t : ℝ) : 0≤B F t := spectrum_nonneg _ _ _ _
  have W0 (F : MonicDegK K m) (ξ t : ℝ) : 0≤W F ξ t := by
    unfold W
    split
    · exact mul_nonneg (A0 F ξ) (B0 F t)
    · exact le_rfl
  have H0 (ξ t : ℝ) : 0≤H ξ t := mul_nonneg c0 (sum_nonneg (fun F _ => W0 F ξ t))
  have P (F : MonicDegK K m) :
      (if E F then ‖schwartzMu f (δ*m) a F.val‖*‖schwartzMu g k b (F.val+h)‖ else 0)
        ≤ ∫ ξ : ℝ, ∫ t : ℝ, W F ξ t := by
    by_cases hE : E F
    · simp only [W,hE,ite_true,integral_const_mul,integral_mul_const]
      have f1 := schwartz_mobius_majorant F.prop.1 f (δ*m) a
      have g1 := schwartz_mobius_majorant hE.1.2.1 g k b
      exact mul_le_mul f1 g1 (norm_nonneg _) (integral_nonneg (A0 F))
    · simp [W,hE]
  have Wi (F : MonicDegK K m) (ξ : ℝ) : Integrable (W F ξ) := by
    by_cases hg : E F
    · simp only [W,hg,ite_true]
      exact (spectrum_integrable g k (F.val+h)).const_mul _
    · simp [W,hg]
  have Wj (F : MonicDegK K m) : Integrable (fun ξ : ℝ => ∫ t : ℝ,W F ξ t) := by
    by_cases hg : E F
    · simp only [W,hg,ite_true,integral_const_mul]
      exact (spectrum_integrable f (δ*m) F.val).mul_const _
    · simp [W,hg]
  have Csum : (∑ F : MonicDegK K m, ∫ ξ : ℝ, ∫ t : ℝ,W F ξ t) =
      ∫ ξ : ℝ, ∫ t : ℝ, ∑ F : MonicDegK K m,W F ξ t := by
    rw [←integral_finsetSum _ (fun F _ => Wj F)]
    simp_rw [integral_finsetSum _ (fun F _ => Wi F _)]
  have Hpoint (ξ t : ℝ) : H ξ t ≤ M * ff ξ * gg t := by
    have J := unequal_heavy_decay hn hmN hkN hd hd1 h0 hadm ξ t
    unfold H
    have HT :
        (∑ F : MonicDegK K m, W F ξ t) =
          (‖(𝓕 f : SchwartzMap ℝ ℂ) ξ‖*‖(𝓕 g : SchwartzMap ℝ ℂ) t‖) *
            ∑ F : MonicDegK K m, if E F then
              (∏ P∈irredSuppK F.val,freqWeight (δ*m) ξ P.natDegree) *
              (∏ P∈irredSuppK (F.val+h),freqWeight k t P.natDegree) else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro F _
      by_cases hg : E F <;> simp [W,hg,A,B,S86CaseTwo.spectrum]
      ring
    rw [HT]
    have Hn := mul_le_mul_of_nonneg_left J (mul_nonneg
      (norm_nonneg ((𝓕 f : SchwartzMap ℝ ℂ) ξ)) (norm_nonneg ((𝓕 g : SchwartzMap ℝ ℂ) t)))
    apply le_trans _ (Hn.trans_eq _)
    · dsimp only [c,q,E]
      simp only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,le_refl]
    · unfold M ff gg
      ring
  have pointInner (ξ : ℝ) : (∫ t : ℝ,H ξ t) ≤ ∫ t : ℝ,M*ff ξ*gg t :=
    integral_mono_of_nonneg (ae_of_all _ (H0 ξ)) (ggI.const_mul _) (ae_of_all _ (Hpoint ξ))
  have ii : Integrable (fun ξ : ℝ => ∫ t : ℝ,M*ff ξ*gg t) := by
    simp_rw [integral_const_mul,mul_assoc]
    exact (ffI.mul_const _).const_mul _
  have pointOuter : (∫ ξ : ℝ, ∫ t : ℝ,H ξ t) ≤ ∫ ξ : ℝ, ∫ t : ℝ,M*ff ξ*gg t :=
    integral_mono_of_nonneg (ae_of_all _ (fun ξ => integral_nonneg (H0 ξ))) ii
      (ae_of_all _ pointInner)
  calc
    _ = c * ∑ F : MonicDegK K m,
      if E F then ‖schwartzMu f (δ*m) a F.val‖*‖schwartzMu g k b (F.val+h)‖ else 0 := by
      unfold c E; ring
    _ ≤ c*∑ F : MonicDegK K m, ∫ ξ : ℝ, ∫ t : ℝ,W F ξ t :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun F _ => P F)) c0
    _ = ∫ ξ : ℝ, ∫ t : ℝ,H ξ t := by
      rw [Csum]
      unfold H
      simp_rw [integral_const_mul]
    _ ≤ _ := pointOuter
    _ = ∫ ξ : ℝ, (M*ff ξ)*(∫ t : ℝ,gg t) := by simp_rw [integral_const_mul]
    _ = (M*(∫ t : ℝ,gg t))*(∫ ξ : ℝ,ff ξ) := by
      rw [←integral_const_mul]
      exact integral_congr_ae (ae_of_all _ (fun _ => by ring))
    _ = _ := by unfold M FourierMoment ff gg; ring

end
end SuperPolyChar2.Gap


/- Source Part64CollarLight -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Polynomial Finset Filter
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A GoldbachF2tExp2CorrAux.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86.CaseOne SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52LocalDensity
open SuperPolyChar2.Part63.EulerRelative
open scoped Classical Topology FourierTransform
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem divisor_majorant_nonneg (D Y : K[X]) (k z : ℕ) {u : K[X]→ℝ}
    (u₀ : ∀ P,0≤u P) (u₁ : ∀ P∈primeBand K 2 z, u P≤1) :
    0≤expansion (moduli D k z u) (upperCoeff D z u) Y := by
  have gp := gap_pos
  rw [expansion_eq]
  apply mul_nonneg
  · exact sum_nonneg fun T _ => by split; exact tagWeight_nonneg T; exact le_rfl
  · apply le_trans _ (low_pointwise D Y z u₀ u₁)
    apply prod_nonneg
    intro P _
    unfold divFactor
    split
    · exact u₀ P
    · exact zero_le_one

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
private theorem opposite_gate {h U : K[X]} {r : ℕ} {d : Fin r → ℕ}
    {P : Fin r→K[X]} (hc : IsCoprime h U) (hp : P ∈ primeBox h d) :
    IsCoprime (h*U) (U*(∏ i,P i)+h) := by
  have gp := gap_pos
  have hcop : IsCoprime h (∏ i,P i) := IsCoprime.prod_right (fun i _ => by
    obtain ⟨hi,hd⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hp i)
    exact ((mem_monicIrredFinsetK_iff.mp hi).2.1.coprime_iff_not_dvd.mpr hd).symm)
  apply IsCoprime.mul_left
  · simpa only [mul_one] using (hc.mul_right hcop).add_mul_left_right 1
  · rw [add_comm]
    exact hc.symm.add_mul_left_right _

set_option maxHeartbeats 4000000 in
def guardedPhase (k : ℕ) (t : ℝ) (Y : K[X]) : ℝ :=
  if Y.Monic ∧ Y.natDegree=k then phaseProduct k t Y else 0

set_option maxHeartbeats 4000000 in
def guardedGamma (k : ℕ) (Y : K[X]) : ℝ :=
  if Y.Monic ∧ Y.natDegree=k then |fixedGammaUnnormalized k Y| else 0

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem guardedGamma_nonneg (k : ℕ) (Y : K[X]) : 0 ≤ guardedGamma k Y := by
  have gp := gap_pos
  unfold guardedGamma
  split
  · positivity
  · exact le_rfl

set_option maxHeartbeats 4000000 in
private theorem ceil_gap {x : ℝ} (hx : 1≤x) {n l : ℕ}
    (H : n-gapN≤l) : ⌈(n:ℝ)/x⌉₊ ≤ ⌈(l:ℝ)/x⌉₊+gapN := by
  have gp := gap_pos
  have x₀ : 0<x := by linarith
  have h : (n:ℝ) ≤ l+gapN := by exact_mod_cast (show n≤l+gapN by omega)
  have hn : (n:ℝ)/x ≤ (l:ℝ)/x + gapN := by
    rw [div_le_iff₀ x₀, add_mul,div_mul_cancel₀ _ x₀.ne']
    nlinarith only [h,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) gapN)]
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add]
  exact hn.trans (add_le_add (Nat.le_ceil _) le_rfl)

set_option maxHeartbeats 4000000 in
private theorem ceil_small {x : ℝ} (hx : 20000<x) {l : ℕ} (h : 1≤(l:ℝ)/x) :
    1000*⌈(l:ℝ)/x⌉₊ ≤ l := by
  have gp := gap_pos
  have x₀ : 0<x := by linarith
  have ca := Nat.ceil_lt_add_one (show 0 ≤ (l:ℝ)/x by positivity)
  have H : 20000*((l:ℝ)/x) ≤ l := by
    rw [←mul_div_assoc,div_le_iff₀ x₀]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hx.le (Nat.cast_nonneg (α:=ℝ) l)
  exact_mod_cast (show (1000:ℝ)*⌈(l:ℝ)/x⌉₊≤l by linarith only [h,ca,H])

set_option maxHeartbeats 4000000 in
private theorem tagBudget_mono' {x : ℝ} (hx : 0<x) {k n : ℕ} (kn : k≤n) :
    tagBudget K x k ≤ tagBudget K x n := by
  have gp := gap_pos
  unfold tagBudget
  have h : (k:ℝ)/x ≤ (n:ℝ)/x := div_le_div_of_nonneg_right (by exact_mod_cast kn) hx.le
  exact pow_le_pow_right₀ (by linarith [qK_cast_ge_two (K:=K)])
    (by have q := Nat.ceil_mono h; omega)

set_option maxHeartbeats 4000000 in
theorem unequal_light_box_spectrum {x : ℝ} (hx : 20000<x) {n k l : ℕ} (hn : 50000*gapN ≤ n)
    (hk : n-gapN≤k ∧ k≤n) (hl : n-gapN≤l ∧ l≤n) (ly : 1≤(l:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h U : K[X]} (h0 : h ≠ 0) (dh : h.natDegree≤n)
    (adm : qK K=2 → X*(X+1)∣h) (um : U.Monic) (uc : IsCoprime h U)
    (ud : 5*U.natDegree≤2*l) {r : ℕ} (hr : r ≤ ⌊x⌋₊) {d : Fin r→ℕ}
    (hd : ∀ i,(l:ℝ)/x≤d i) (he : (∑ i,d i)=l-U.natDegree) (t : ℝ) :
    (k:ℝ)*boxMass h U (guardedPhase k t) d ≤
      ((principalCost K + (qK K:ℝ)^gapN)*movingSingular h*(ratio U)^2*volume K d) *
        (1 + |t|)^(YExp+1) := by
  have gp := gap_pos
  let q : ℝ := qK K
  let z := freqCut k t
  let m := k/100 + 12*z
  let a := ⌈(l:ℝ)/x⌉₊
  let W := tagBudget K x n
  let u := phase (K:=K) k t
  let E := moduli (h*U) k z u
  let β := upperCoeff (h*U) z u
  let V := movingSingular h * (ratio U)^2 * (1 + |t|)^(YExp+1)
  let H := principalCost K * V / k
  let num := ((m:ℝ)+1)*W*(((m:ℝ)+1+h.natDegree)^r+r*(m:ℝ)*Real.exp 3)
  let err := num/q^a
  have q₀ : 0<q := qK_cast_pos (K:=K)
  have q₁ : 1≤q := by linarith [qK_cast_ge_two (K:=K)]
  have x₀ : 0<x := by linarith
  have k₁ : 0<k := by omega
  have k₀ : 0<(k:ℝ) := by exact_mod_cast k₁
  have ha : 0<a := Nat.ceil_pos.mpr (by linarith)
  have hz : 1000*z≤k := by
    have e := freqCut_degrees (δ:=1) (by norm_num) le_rfl k t t
    have f := le_max_right (freqCut ((1:ℝ)*k) t) (freqCut k t)
    unfold z
    omega
  have hm : 1000*m≤22*k := by unfold m; omega
  have hd' (i) : a≤d i := Nat.ceil_le.mpr (hd i)
  have hroom : 2*(m+a)≤∑ i,d i := by
    have A := ceil_small hx ly
    rw [he]
    unfold a
    omega
  have hspec (M) (hM : M∈E) : M.Monic ∧ IsCoprime h M ∧ M.natDegree≤ m := by
    obtain ⟨h1,h2,h3⟩ := modulus_spec hM
    exact ⟨h1,h2.of_isCoprime_of_dvd_left (dvd_mul_right ..),h3⟩
  have w₀ : 0≤W := by unfold W tagBudget; positivity
  have u₀ (P : K[X]) : 0≤u P := freqWeight_nonneg ..
  have hβ (M) (hM : M∈E) : |β M| ≤ W :=
    (coeff_budget hM u₀ x₀).trans (tagBudget_mono' x₀ hk.2)
  have hmaj (P) (hp : P∈primeBox h d) :
      guardedPhase k t (U*(∏ i,P i)+h) ≤ expansion E β (U*(∏ i,P i)+h) := by
    let Y := U*(∏ i,P i)+h
    by_cases hy : Y.Monic ∧ Y.natDegree=k
    · rw [show guardedPhase k t Y = phaseProduct k t Y by rw [guardedPhase,ite_eq_left hy]]
      have pack := pack_upper hy.1 (opposite_gate uc hp) z u₀
        (fun _ => freqWeight_le_two ..) (phase_low k₁ t)
      rw [hy.2] at pack
      exact pack
    · rw [show guardedPhase k t Y=0 by rw [guardedPhase,ite_eq_right hy]]
      exact divisor_majorant_nonneg (h*U) Y k z u₀ (phase_low k₁ t)
  have hs := movingSingular_ge_ninth adm
  have hs₀ : 0 ≤ movingSingular h := by linarith
  have hv : 1/9 ≤ V :=
    hs.trans (le_trans (le_mul_of_one_le_right hs₀ (one_le_pow₀ (ratio_ge_one um)))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg t)))))
  have hH : 0≤H := div_nonneg (mul_nonneg (principalCost_nonneg K) (by linarith)) k₀.le
  have principal : (∑ M∈E,β M*density U M) ≤ H := by
    apply (le_div_iff₀' k₀).mpr
    apply (phase_principal h0 adm um k₁ t).trans_eq
    unfold V
    ring
  have error : (k:ℝ)*err ≤ q^gapN*V := by
    let b := ⌈(n:ℝ)/x⌉₊
    have bab : b≤a+gapN := ceil_gap (by linarith only [hx]) hl.1
    have p : q^b≤q^a*q^gapN := by rw [←pow_add]; exact pow_le_pow_right₀ q₁ bab
    have G : 1/q^a ≤ q^gapN/q^b := by
      apply (div_le_div_iff₀ (pow_pos q₀ _) (pow_pos q₀ _)).mpr
      rw [one_mul,mul_comm (q^gapN)]
      exact p
    have N : (k:ℝ)≤n := by exact_mod_cast hk.2
    have ee : (n:ℝ)*(num/q^b) ≤ 1/9 := paid m r _ (by omega) hr dh
    have dn : 0≤num := by unfold num; positivity
    calc
      _ ≤ (n:ℝ)*err := mul_le_mul_of_nonneg_right N (by positivity)
      _ ≤ (n:ℝ)*(num*(q^gapN/q^b)) := by
        unfold err
        rw [div_eq_mul_one_div]
        gcongr
      _ = q^gapN*((n:ℝ)*(num/q^b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ee.trans hv) (pow_nonneg q₀.le _)
  have R := common_power h0 U ha hd' hroom E β hspec w₀ hβ hmaj hH principal
  apply (mul_le_mul_of_nonneg_left R k₀.le).trans
  change (k:ℝ)*((H+err)*volume K d) ≤ _
  rw [←mul_assoc,mul_add,show (k:ℝ)*H=principalCost K*V by unfold H;field_simp]
  apply (mul_le_mul_of_nonneg_right (add_le_add le_rfl error) (volume_nonneg d)).trans_eq
  unfold V q
  ring

open MeasureTheory (Integrable integral_nonneg integral_mono_of_nonneg integral_const_mul
  integral_finsetSum ae_of_all)

set_option maxHeartbeats 4000000 in
def unequalBoxCost (K : Type*) [Field K] [Fintype K] : ℝ :=
  (principalCost K + (qK K:ℝ)^gapN)*FourierMoment spliceSchwartz (YExp+1)

set_option maxHeartbeats 4000000 in
omit [CharP K 2] in
theorem unequalBoxCost_nonneg : 0≤unequalBoxCost K :=
  mul_nonneg (add_nonneg (principalCost_nonneg K) (by positivity))
    (integral_nonneg fun _ => by positivity)

set_option maxHeartbeats 4000000 in
theorem unequal_light_fixed_box {x : ℝ} (hx : 20000<x) {n k l : ℕ} (hn : 50000*gapN ≤ n)
    (hk : n-gapN≤k ∧ k≤n) (hl : n-gapN≤l ∧ l≤n) (ly : 1≤(l:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h U : K[X]} (h0 : h ≠ 0) (dh : h.natDegree≤n)
    (adm : qK K=2 → X*(X+1)∣h) (um : U.Monic) (uc : IsCoprime h U)
    (ud : 5*U.natDegree≤2*l) {r : ℕ} (hr : r ≤ ⌊x⌋₊) {d : Fin r→ℕ}
    (hd : ∀ i,(l:ℝ)/x≤d i) (he : (∑ i,d i)=l-U.natDegree) :
    boxMass h U (guardedGamma k) d ≤
      unequalBoxCost K * movingSingular h * (ratio U)^2 * volume K d := by
  have gp := gap_pos
  let Y (P : Fin r → K[X]) := U*(∏ i,P i)+h
  let A (P : Fin r → K[X]) (t : ℝ) :=
    if (Y P).Monic ∧ (Y P).natDegree=k then
      (k:ℝ)*S86CaseTwo.spectrum spliceSchwartz k (Y P) t else 0
  let L (t : ℝ) := ‖(𝓕 spliceSchwartz : SchwartzMap ℝ ℂ) t‖
  let B (t : ℝ) := (1+|t|)^(YExp+1)*L t
  let C := (principalCost K + (qK K:ℝ)^gapN)*movingSingular h*(ratio U)^2*volume K d
  have bi : Integrable B := schwartz_weighted_L1 (𝓕 spliceSchwartz) _
  have ai (P) : Integrable (A P) := by
    by_cases P0 : (Y P).Monic ∧ (Y P).natDegree=k
    · simpa only [A,ite_eq_left P0] using (spectrum_integrable spliceSchwartz k (Y P)).const_mul (k:ℝ)
    · simp only [A,ite_eq_right P0]; exact MeasureTheory.integrable_zero _ _ _
  have an (P) (t : ℝ) : 0≤A P t := by
    unfold A
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (spectrum_nonneg _ _ _ _)
    · exact le_rfl
  have M (P : Fin r → K[X]) (_ : P∈primeBox h d) :
      guardedGamma k (Y P) ≤ ∫ t : ℝ,A P t := by
    by_cases P0 : (Y P).Monic ∧ (Y P).natDegree=k
    · simp only [guardedGamma,A,ite_eq_left P0]
      rw [fixedGammaUnnormalized,abs_mul,abs_of_nonneg (Nat.cast_nonneg k),
        fixedGamma_abs,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (schwartz_mobius_majorant P0.1 spliceSchwartz k 0)
        (Nat.cast_nonneg k)
    · simp only [guardedGamma,A,ite_eq_right P0,MeasureTheory.integral_zero,le_refl]
  have point (t : ℝ) : (∑ P ∈ primeBox h d,A P t) ≤ C*B t := by
    have e : (∑ P ∈ primeBox h d,A P t) =
        (k:ℝ)*boxMass h U (guardedPhase k t) d * L t := by
      rw [boxMass,mul_sum,sum_mul]
      apply sum_congr rfl
      intro P _
      by_cases P0 : (Y P).Monic ∧ (Y P).natDegree=k
      · simp only [Y] at P0
        unfold A guardedPhase L phaseProduct phase S86CaseTwo.spectrum Y
        rw [ite_eq_left P0,ite_eq_left P0]
        ring
      · simp only [Y] at P0
        unfold A guardedPhase Y
        rw [ite_eq_right P0,ite_eq_right P0,mul_zero,zero_mul]
    rw [e]
    exact (mul_le_mul_of_nonneg_right
      (unequal_light_box_spectrum hx hn hk hl ly paid h0 dh adm um uc ud hr hd he t)
      (norm_nonneg _)).trans_eq (mul_assoc ..)
  apply (sum_le_sum M).trans
  rw [←integral_finsetSum _ (fun P _ => ai P)]
  apply (integral_mono_of_nonneg (ae_of_all _ (fun t => sum_nonneg fun P _ => an P t))
    (bi.const_mul C) (ae_of_all _ point)).trans_eq
  rw [integral_const_mul]
  change C*FourierMoment spliceSchwartz (YExp+1) = _
  unfold C unequalBoxCost
  ring

set_option maxHeartbeats 4000000 in
theorem unequal_light_boxes {x : ℝ} (hx : 20000<x) {n k l : ℕ} (hn : 50000*gapN ≤ n)
    (hk : n-gapN≤k ∧ k≤n) (hl : n-gapN≤l ∧ l≤n) (ly : 1≤(l:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h : K[X]} (h0 : h≠0) (dh : h.natDegree≤n)
    (adm : qK K=2 → X*(X+1)∣h) :
    BoxEstimate x l h (guardedGamma k) (s86MovingScale l h * unequalBoxCost K) := by
  have gp := gap_pos
  intro U um uc ud _ r _ rr d dd de
  apply (unequal_light_fixed_box hx hn hk hl ly paid h0 dh adm um uc ud rr dd de).trans_eq
  have hdeg : U.natDegree ≤ l := by omega
  rw [volume_eq,de, ←mul_div_assoc]
  apply congrArg (fun t : ℝ => t / ∏ i,(d i:ℝ))
  unfold s86MovingScale S86.ThreeSmallest.sieve ratio size
  have hp := pow_pos (qK_cast_pos (K:=K)) U.natDegree
  rw [show (qK K:ℝ)^l = (qK K:ℝ)^(l-U.natDegree) * (qK K:ℝ)^U.natDegree from
    by rw [←pow_add,Nat.sub_add_cancel hdeg]]
  field_simp

set_option maxHeartbeats 4000000 in
theorem unequal_light_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, 20000<x → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], h≠0 → h.natDegree≤n → (qK K=2 → X*(X+1)∣h) →
      ∀ k l : ℕ, n-gapN≤k → k≤n → n-gapN≤l → l≤n →
      (∑ F∈family x l h, entry x l h (guardedGamma k) F) ≤
        s86MovingScale l h * (C * smoothCollarRate x) := by
  have gp := gap_pos
  obtain ⟨C,C₀,T⟩ := family_bound
  have D₀ : 0≤unequalBoxCost K := unequalBoxCost_nonneg
  refine ⟨unequalBoxCost K*C,mul_nonneg D₀ C₀,?_⟩
  intro x hx
  filter_upwards [paid_eventually (K:=K) hx, eventually_ge_atTop (50000*gapN),
    eventually_ge_atTop (⌈x⌉₊+gapN)] with n P N₀ N₁
  intro h hh hd HA k l k₁ k₂ l₁ l₂
  have ly : 1≤(l:ℝ)/x := by
    rw [le_div_iff₀ (by linarith only [hx] : 0<x),one_mul]
    exact Nat.ceil_le.mp (show ⌈x⌉₊≤l by omega)
  have pos : 0 ≤ s86MovingScale l h * unequalBoxCost K :=
    mul_nonneg (mul_nonneg (by positivity)
      ((by norm_num : (0:ℝ)≤1/9).trans (movingSingular_ge_ninth HA))) D₀
  exact (T x hx l ly h _ _ (guardedGamma_nonneg k) pos
      (unequal_light_boxes hx N₀ ⟨k₁,k₂⟩ ⟨l₁,l₂⟩ ly P hh hd HA)).trans_eq (by ring)

end
end SuperPolyChar2.Gap
