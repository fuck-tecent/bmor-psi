import Mathlib
import Conjectures.Goldbach.KcOmegaShift2SatheLimit

/-! The shifted-prime Sathe input is the verified KcOmegaShift2SatheLimit theorem.
The proof detects a fixed squarefree factor-count layer by a finite difference. -/

namespace TwinSatheCurvature
open Finset
open scoped BigOperators
noncomputable section

private def fdWeight (J i : ℕ) : ℝ := ((-1 : ℤ)^(J-i) * J.choose i : ℤ)
private def node (J i : ℕ) : ℝ := (i : ℝ) / (J+1)
private def gain (J : ℕ) : ℝ := (J.factorial : ℝ) / ((J : ℝ)+1)^J
private def weightSum (J : ℕ) : ℝ := ∑ i ∈ range (J+1), |fdWeight J i|

private theorem node_bounds {J i : ℕ} (hi : i ∈ range (J+1)) :
    0 ≤ node J i ∧ node J i ≤ 1 := by
  have hij : i ≤ J := by simpa using (mem_range.mp hi)
  refine ⟨by unfold node; positivity, ?_⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ) < J+1)).mpr
  linarith [show (i:ℝ) ≤ J by exact_mod_cast hij]

private theorem moments (J k : ℕ) (hk : k ≤ J) :
    (∑ i ∈ range (J+1), fdWeight J i * (node J i)^k) = if k=J then gain J else 0 := by
  have hdiff := fwdDiff_iter_eq_sum_shift (1 : ℝ) (fun y : ℝ => y^k) J 0
  have hs : (∑ i ∈ range (J+1), fdWeight J i * (i:ℝ)^k) =
      ((fwdDiff (1:ℝ))^[J] (fun y : ℝ => y^k)) 0 := by
    simpa only [fdWeight, zsmul_eq_mul, nsmul_eq_mul, mul_one, zero_add] using hdiff.symm
  have scale : (∑ i ∈ range (J+1), fdWeight J i * (node J i)^k) =
      (∑ i ∈ range (J+1), fdWeight J i * (i:ℝ)^k) / ((J:ℝ)+1)^k := by
    simp only [node, div_pow, mul_div_assoc, sum_div]
  rw [scale, hs]
  rcases lt_or_eq_of_le hk with hlt | rfl
  · rw [fwdDiff_iter_pow_eq_zero_of_lt hlt, ite_eq_right hlt.ne]
    simp
  · rw [fwdDiff_iter_eq_factorial, ite_eq_left rfl]
    rfl

private theorem moment_bound (J k : ℕ) :
    |∑ i ∈ range (J+1), fdWeight J i * (node J i)^k| ≤ weightSum J := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  obtain ⟨h0,h1⟩ := node_bounds hi
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 h1)

/-- A nonzero coefficient in a fixed layer is detectable on a real interval.
Lower coefficients are arbitrary; only the higher coefficients need a common bound. -/
theorem detect_coefficient (J : ℕ) (v U : ℝ) (hv : 0 < v) (hU : 0 < U) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (b : ℕ → ℝ), J < N → v ≤ |b J| →
        (∀ k, J < k → k < N → |b k| ≤ U) →
        ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1/2 ∧ c ≤ |∑ k ∈ range N, b k * z^k| := by
  let W := weightSum J + 1
  have hw0 : 0 ≤ weightSum J := sum_nonneg fun _ _ => abs_nonneg _
  have hW : 0 < W := by dsimp [W]; linarith
  have hM : 0 < gain J := by unfold gain; positivity
  let r := min (1/2:ℝ) (v*gain J/(4*U*W))
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr : r ≤ 1/2 := min_le_left _ _
  have hsmall : 4*U*W*r ≤ v*gain J := by
    have hle : r ≤ v*gain J/(4*U*W) := min_le_right _ _
    have he := (le_div_iff₀ (show 0 < 4*U*W by positivity)).mp hle
    linarith only [he]
  let c := v*gain J*r^J/(4*W)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro N b hJN hJ hb
  let m := fun k => ∑ i ∈ range (J+1), fdWeight J i * (node J i)^k
  let term := fun k => b k * r^k * m k
  let P := fun z : ℝ => ∑ k ∈ range N, b k * z^k
  let d := ∑ i ∈ range (J+1), fdWeight J i * P (r*node J i)
  have hswap : d = ∑ k ∈ range N, term k := by
    dsimp only [d,P,term,m]
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro i _
    rw [mul_pow]; ring
  have hhead : (∑ k ∈ range (J+1), term k) = b J * r^J * gain J := by
    rw [sum_range_succ]
    have hz : ∑ k ∈ range J, term k = 0 := by
      apply sum_eq_zero
      intro k hk
      have h := mem_range.mp hk
      simp [term, m, moments J k h.le, h.ne]
    rw [hz,zero_add]
    simp [term,m,moments]
  let tail := ∑ k ∈ Ico (J+1) N, term k
  have hid : d = b J * r^J * gain J + tail := by
    rw [hswap, ← sum_range_add_sum_Ico term (by omega : J+1 ≤ N), hhead]
  have htail : |tail| ≤ 2*U*W*r^(J+1) := by
    have hgeom : (∑ k ∈ Ico (J+1) N, r^k) ≤ 2*r^(J+1) := by
      apply (geom_sum_Ico_le_of_lt_one hr0.le (by linarith : r < 1)).trans
      apply (div_le_iff₀ (by linarith : 0 < 1-r)).mpr
      nlinarith [mul_nonneg (pow_nonneg hr0.le (J+1)) (show 0 ≤ 1-2*r by linarith)]
    calc |tail| ≤ ∑ k ∈ Ico (J+1) N, |term k| := abs_sum_le_sum_abs _ _
         _ ≤ ∑ k ∈ Ico (J+1) N, (U*W)*r^k := by
           apply sum_le_sum
           intro k hk
           obtain ⟨hj,hN⟩ := mem_Ico.mp hk
           have hmk : |m k| ≤ W := (moment_bound J k).trans (by dsimp only [W]; linarith)
           dsimp only [term]
           rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0.le _)]
           calc |b k| * r^k * |m k| ≤ U * r^k * W :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hb k (by omega) hN) (pow_nonneg hr0.le _))
                    hmk (abs_nonneg _) (by positivity)
                _ = _ := by ring
         _ ≤ (U*W)*(2*r^(J+1)) := by
           rw [← mul_sum]
           exact mul_le_mul_of_nonneg_left hgeom (by positivity)
         _ = _ := by ring
  have he : |b J * r^J * gain J| ≤ |d| + |tail| := by
    calc _ = |d-tail| := by rw [hid]; ring_nf
         _ ≤ _ := abs_sub _ _
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr0 J), abs_of_pos hM] at he
  have hsignal : v*gain J*r^J ≤ |b J| * r^J * gain J := by
    calc _ = v*r^J*gain J := by ring
         _ ≤ _ := by gcongr
  have htiny := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hr0.le J)
  rw [pow_succ] at htail
  by_contra! no
  have hbound : |d| ≤ W*c := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc (∑ i ∈ range (J+1), |fdWeight J i * P (r*node J i)|) ≤
        ∑ i ∈ range (J+1), |fdWeight J i| * c := by
          apply sum_le_sum
          intro i hi
          obtain ⟨h0,h1⟩ := node_bounds hi
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact (no _ (mul_nonneg hr0.le h0) ((mul_le_of_le_one_right hr0.le h1).trans hr)).le
         _ ≤ _ := by
           rw [← sum_mul]
           exact mul_le_mul_of_nonneg_right (by dsimp only [W,weightSum]; linarith) hc.le
  have hcEq : 4*W*c = v*gain J*r^J := by dsimp only [c]; field_simp
  have hpos : 0 < v*gain J*r^J := by positivity
  nlinarith only [hpos, he, hsignal, htail, htiny, hbound, hcEq]

end
end TwinSatheCurvature

namespace TwinSatheCurvature
open Filter
open scoped Topology Classical
noncomputable section

/-- Convert a Sathe limit along all slowly growing integer ranks into a single
band of ranks on which a specified relative-error test holds uniformly. -/
theorem uniform_band (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (G : ℕ → ℕ → Prop)
    (h : ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ x in atTop, (f x : ℝ) ≤ δ*L x) →
      ∀ᶠ x in atTop, G x (f x)) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ x in atTop, ∀ j : ℕ, K ≤ j → (K : ℝ)*j ≤ L x → G x j := by
  classical
  by_contra bad
  have fail (i b : ℕ) : ∃ x : ℕ, b < x ∧ ∃ j : ℕ, i+2 ≤ j ∧
      ((i+2 : ℕ) : ℝ)*j ≤ L x ∧ ¬ G x j := by
    by_contra! good
    apply bad
    refine ⟨i+2, by omega, eventually_atTop.mpr ⟨b+1,?_⟩⟩
    intro x hx j hj hlj
    exact good x (by omega) j hj hlj
  choose pick hpick using fail
  let u : ℕ → ℕ := Nat.rec (pick 0 0) (fun i b => pick (i+1) b)
  have hus (i : ℕ) : u i < u (i+1) := (hpick (i+1) (u i)).1
  have hmono : StrictMono u := strictMono_nat_of_lt_succ hus
  have atBad (i : ℕ) : ∃ j : ℕ, i+2 ≤ j ∧ ((i+2 : ℕ) : ℝ)*j ≤ L (u i) ∧ ¬G (u i) j := by
    cases i with
    | zero => exact (hpick 0 0).2
    | succ i => exact (hpick (i+1) (u i)).2
  choose rank hrank using atBad
  let base := fun x : ℕ => ⌊Real.sqrt (L x)⌋₊
  have hsqrt : Tendsto (fun x => Real.sqrt (L x)) atTop atTop := Real.tendsto_sqrt_atTop.comp hL
  have hbase : Tendsto base atTop atTop := tendsto_nat_floor_atTop.comp hsqrt
  have hbsmall (δ : ℝ) (hd : 0 < δ) : ∀ᶠ x in atTop, (base x : ℝ) ≤ δ*L x := by
    filter_upwards [(tendsto_atTop.1 hsqrt) (1/δ), (tendsto_atTop.1 hL) 0] with x hx h0
    have hmul := (div_le_iff₀ hd).mp hx
    calc (base x : ℝ) ≤ Real.sqrt (L x) := Nat.floor_le (Real.sqrt_nonneg _)
         _ ≤ (Real.sqrt (L x)*δ) * Real.sqrt (L x) :=
           le_mul_of_one_le_left (Real.sqrt_nonneg _) hmul
         _ = δ * L x := by nlinarith only [Real.sq_sqrt h0,congrArg (δ * ·) (Real.sq_sqrt h0)]
  let f : ℕ → ℕ := fun x =>
    @dite ℕ (∃ i : ℕ, u i = x) (Classical.propDecidable _)
      (fun hx => rank (Classical.choose hx)) (fun _ => base x)
  have along (i : ℕ) : f (u i) = rank i := by
    have hx : ∃ a : ℕ, u a = u i := ⟨i,rfl⟩
    dsimp only [f]
    rw [dite_eq_left hx,hmono.injective (Classical.choose_spec hx)]
  have off {x : ℕ} (hx : ¬ ∃ a : ℕ, u a = x) : f x = base x := by simp only [f,dite_eq_right hx]
  have hf : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 (fun M => ?_)
    filter_upwards [(tendsto_atTop.1 hbase) M, eventually_ge_atTop (u M)] with x h1 h2
    rcases Classical.em (∃ i : ℕ, u i = x) with hx | hx
    · obtain ⟨i,rfl⟩ := hx
      have hi := hmono.le_iff_le.mp h2
      rw [along]
      exact le_trans (by omega : M ≤ i+2) (hrank i).1
    · rw [off (x := x) hx]; exact h1
  have hsmall (δ : ℝ) (hd : 0 < δ) : ∀ᶠ x in atTop, (f x : ℝ) ≤ δ * L x := by
    obtain ⟨M, hM⟩ := exists_nat_ge (1/δ)
    filter_upwards [hbsmall δ hd, eventually_ge_atTop (u M)] with x h1 h2
    rcases Classical.em (∃ i : ℕ, u i = x) with hx | hx
    · obtain ⟨i,rfl⟩ := hx
      have hi : M ≤ i := hmono.le_iff_le.mp h2
      have hi' : (M : ℝ) ≤ (i+2 : ℕ) := by exact_mod_cast (show M ≤ i+2 by omega)
      have hone := (div_le_iff₀ hd).mp (hM.trans hi')
      rw [along]
      calc (rank i : ℝ) ≤ (((i+2 : ℕ) : ℝ)*δ)*(rank i : ℝ) :=
             le_mul_of_one_le_left (by positivity) hone
           _ = δ * (((i+2 : ℕ) : ℝ)*(rank i : ℝ)) := by ring
           _ ≤ δ * L (u i) := mul_le_mul_of_nonneg_left (hrank i).2.1 hd.le
    · rw [off (x := x) hx]; exact h1
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h f hf hsmall)
  exact (hrank M).2.2 (along M ▸ hM (u M) (hmono.id_le M))

end
end TwinSatheCurvature

namespace TwinSatheCurvature
open Filter Finset ArithmeticFunction
open scoped BigOperators Topology Classical
noncomputable section

def ell (x : ℕ) : ℝ := Real.log (Real.log (x : ℝ))
def density (x : ℕ) : ℝ := (x : ℝ) / Real.log (x : ℝ)^2
def scale (x : ℕ) : ℝ := density x / ell x
def mass (x j : ℕ) : ℕ :=
  ((range (x+1)).filter fun p => p.Prime ∧ Squarefree (p+2) ∧ (p+2).primeFactors.card = j).card
def model (C : ℝ) (x j : ℕ) : ℝ :=
  2*C*(x:ℝ)*(ell x)^(j-1) / (((j-1).factorial:ℝ)*(Real.log (x:ℝ))^2)
def denom (x j : ℕ) : ℝ := scale x * (ell x)^j
def coeff (x j : ℕ) : ℝ := (-1:ℝ)^j * (mass x j : ℝ) / denom x j

theorem ell_top : Tendsto ell atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

private theorem signed_sum (x : ℕ) (t : ℝ) :
    (∑ p ∈ (Icc 1 x).filter Nat.Prime,
      (ArithmeticFunction.moebius (p+2) : ℝ)*t^ArithmeticFunction.cardFactors (p+2)) =
    ∑ j ∈ range (x+4), (mass x j : ℝ)*(-t)^j := by
  let P := (range (x+1)).filter Nat.Prime
  let S := P.filter (fun p => Squarefree (p+2))
  let label := fun p : ℕ => (p+2).primeFactors.card
  have hpSet : (Icc 1 x).filter Nat.Prime = P := by
    ext p
    simp only [P,mem_filter,mem_Icc,mem_range]
    constructor
    · rintro ⟨⟨_,hb⟩,hp⟩; exact ⟨by omega,hp⟩
    · rintro ⟨hb,hp⟩; exact ⟨⟨hp.pos,by omega⟩,hp⟩
  have hlabel (p : ℕ) (hp : p ∈ S) : label p ∈ range (x+4) := by
    have hpX := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
    have hsub : (p+2).primeFactors ⊆ range (p+3) := by
      intro d hd
      have he := Nat.le_of_dvd (by omega : 0 < p+2) (Nat.dvd_of_mem_primeFactors hd)
      exact mem_range.mpr (by omega)
    have hc := card_le_card hsub
    rw [card_range] at hc
    apply mem_range.mpr
    dsimp only [label]
    omega
  have hmass (j : ℕ) : (S.filter (fun p => label p = j)).card = mass x j := by
    apply congrArg card
    ext p
    simp only [S,P,label,mem_filter]
    tauto
  rw [hpSet]
  calc
    _ = ∑ p ∈ S, (-t)^(label p) := by
      unfold S
      conv_rhs => rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hs : Squarefree (p+2)
      · have hΩ : ArithmeticFunction.cardFactors (p+2) = label p :=
          ((cardDistinctFactors_eq_cardFactors_iff_squarefree (by omega : p+2 ≠ 0)).mpr hs).symm.trans
            cardDistinctFactors_eq_card_primeFactors
        rw [ite_eq_left hs, moebius_apply_of_squarefree hs, hΩ]
        push_cast
        rw [← mul_pow]
        congr 1
        ring
      · rw [ite_eq_right hs, moebius_eq_zero_of_not_squarefree hs]
        simp
    _ = ∑ j ∈ range (x+4), ∑ p ∈ S with label p = j, (-t)^(label p) := by
      rw [sum_fiberwise_eq_sum_filter, filter_true_of_mem hlabel]
    _ = _ := by
      apply sum_congr rfl
      intro j _
      calc _ = ∑ _p ∈ S.filter (fun p => label p = j), (-t)^j := by
             apply sum_congr rfl
             intro p hp
             rw [(mem_filter.mp hp).2]
           _ = _ := by rw [sum_const,nsmul_eq_mul,hmass]

theorem normalized_sum (x : ℕ) (z : ℝ) (hs : 0 < scale x) (hl : 0 < ell x) :
    (∑ p ∈ (Icc 1 x).filter Nat.Prime,
       (ArithmeticFunction.moebius (p+2) : ℝ) * (z/ell x)^ArithmeticFunction.cardFactors (p+2)) =
      scale x * ∑ k ∈ range (x+4), coeff x k*z^k := by
  rw [signed_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp only [coeff,denom]
  rw [show -(z/ell x) = (-1)*(z/ell x) by ring, mul_pow, div_pow]
  field_simp [hs.ne', hl.ne']

theorem model_scale (C : ℝ) {x j : ℕ} (hx : 0 < Real.log (x:ℝ)) (hl : 0 < ell x)
    (hj : 1 ≤ j) : model C x j = (2*C / (j-1).factorial)*denom x j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp only [model,denom,scale,density,Nat.succ_sub_one,pow_succ]
  field_simp

theorem log_window {x : ℕ} (hx : 16 ≤ x) (hl : 1 ≤ ell x) :
    ell x ≤ Real.log (Real.log ((x:ℝ)+16)) ∧
      Real.log (Real.log ((x:ℝ)+16)) ≤ 2*ell x := by
  have h16 : (16:ℝ) ≤ x := by exact_mod_cast hx
  have hxpos : (0:ℝ) < x := by linarith
  have hlog : 0 < Real.log (x:ℝ) := Real.log_pos (by linarith)
  have hbase := Real.log_le_log hxpos (show (x:ℝ) ≤ x+16 by linarith)
  refine ⟨Real.log_le_log hlog hbase,?_⟩
  have hd : (x:ℝ)+16 ≤ (x:ℝ)^2 := by nlinarith [mul_nonneg (show 0 ≤ (x:ℝ)-16 by linarith) hxpos.le]
  have hb := Real.log_le_log (by positivity : 0 < (x:ℝ)+16) hd
  rw [Real.log_pow] at hb
  have hfinal := Real.log_le_log (hlog.trans_le hbase) hb
  rw [Real.log_mul (by norm_num) hlog.ne'] at hfinal
  norm_cast at hfinal
  push_cast at hfinal
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  change _ ≤ 2 * Real.log (Real.log (x:ℝ))
  change 1 ≤ Real.log (Real.log (x:ℝ)) at hl
  linarith

end
end TwinSatheCurvature

namespace TwinSatheCurvature
open Filter Finset
open scoped BigOperators Topology Classical
noncomputable section

def Good (C : ℝ) (x j : ℕ) : Prop :=
  |(mass x j : ℝ) - model C x j| ≤ (1/2)*model C x j

private theorem abs_coeff (x j : ℕ) (hd : 0 < denom x j) :
    |coeff x j| = (mass x j : ℝ)/denom x j := by
  simp [coeff, abs_div, abs_mul, abs_of_pos hd]

private theorem large_rank (x j K : ℕ) (hx : 0 < x) (hlog : 0 < Real.log (x:ℝ))
    (hl : 0 < ell x) (hj : 2 ≤ j) (hout : ell x ≤ (K : ℝ)*j)
    (hLL : 4*(K : ℝ) ≤ Real.log (ell x)) : (x : ℝ) ≤ denom x j := by
  have hsub : ((j-1 : ℕ) : ℝ) = (j:ℝ)-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have htwo : 2*(ell x) ≤ ((j-1 : ℕ) : ℝ)*Real.log (ell x) := by
    have hK : (0 : ℝ) ≤ K := by positivity
    have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have h1 := mul_le_mul_of_nonneg_left hLL (show 0 ≤ ((j-1 : ℕ):ℝ) by positivity)
    rw [hsub] at h1 ⊢
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hj2)]
  have hpow : Real.log (x:ℝ)^2 ≤ ell x^(j-1) := by
    calc Real.log (x:ℝ)^2 = Real.exp (2*ell x) := by
           rw [two_mul, Real.exp_add, ell, Real.exp_log hlog, pow_two]
         _ ≤ _ := Real.exp_le_exp.mpr htwo
         _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hl]
  have hsplit : ell x^j = ell x^(j-1)*ell x := by
    conv_lhs => rw [show j = (j-1)+1 by omega, pow_succ]
  have hp : (x:ℝ) ≤ density x * ell x^(j-1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hpow (by unfold density; positivity))
    unfold density
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hlog.ne')]
  unfold denom scale
  rw [hsplit]
  calc (x:ℝ) ≤ _ := hp
       _ = _ := by field_simp

private theorem coeff_window (C : ℝ) (hC : 0 < C) (K : ℕ) (hK : 2 ≤ K)
    (hgood : ∀ᶠ x in atTop, ∀ j : ℕ, K ≤ j → (K : ℝ)*j ≤ ell x → Good C x j) :
    ∀ᶠ x in atTop, K < x+4 ∧ 0 < scale x ∧ 1 ≤ ell x ∧ 16 ≤ x ∧
      C/((K-1).factorial : ℝ) ≤ |coeff x K| ∧
      ∀ j : ℕ, K < j → j < x+4 → |coeff x j| ≤ 3*C+2 := by
  filter_upwards [hgood, (tendsto_atTop.1 ell_top) ((K:ℝ)*K),
    (tendsto_atTop.1 ell_top) 1,
    (tendsto_atTop.1 (Real.tendsto_log_atTop.comp ell_top)) (4*(K:ℝ)),
    eventually_ge_atTop (max K 16)] with x good hKK hl hLL hx
  have hx16 : 16 ≤ x := (le_max_right _ _).trans hx
  have hlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hl0 : 0 < ell x := by linarith
  have hs : 0 < scale x := by unfold scale density; positivity
  have hd (j : ℕ) : 0 < denom x j := mul_pos hs (pow_pos hl0 j)
  have hu (j : ℕ) (hj : K ≤ j) (hg : Good C x j) :
      C/((j-1).factorial : ℝ) ≤ |coeff x j| ∧ |coeff x j| ≤ 3*C := by
    have hF : (1:ℝ) ≤ (j-1).factorial := by exact_mod_cast Nat.factorial_pos (j-1)
    have hmodel := model_scale C hlog hl0 (by omega : 1 ≤ j)
    have he := abs_le.mp hg
    rw [hmodel] at he
    rw [abs_coeff x j (hd j),le_div_iff₀ (hd j), div_le_iff₀ (hd j)]
    have hfacpos : (0 : ℝ) < (j-1).factorial := by positivity
    have hcoef : 2*C / ((j-1).factorial:ℝ) ≤ 2*C :=
      div_le_self (by positivity) hF
    have hmain := mul_le_mul_of_nonneg_right hcoef (hd j).le
    have hdbl : 2*C / ((j-1).factorial:ℝ) = 2*(C/(j-1).factorial) := by ring
    rw [hdbl] at he
    constructor
    · linarith [he.1]
    · rw [hdbl] at hmain
      linarith [he.2]
  refine ⟨by omega, hs, hl, hx16, (hu K le_rfl (good K le_rfl hKK)).1, ?_⟩
  intro j hj _
  by_cases hin : (K:ℝ)*j ≤ ell x
  · exact (hu j hj.le (good j hj.le hin)).2.trans (by linarith)
  · have hdj := large_rank x j K (by omega) hlog hl0 (by omega) (le_of_not_ge hin) hLL
    have hc : mass x j ≤ x+1 := (card_le_card (filter_subset ..)).trans_eq (card_range _)
    have hc' : (mass x j : ℝ) ≤ 2*(x:ℝ) := by
      have hc1 : (mass x j : ℝ) ≤ (x:ℝ)+1 := by exact_mod_cast hc
      linarith [show (16:ℝ) ≤ x by exact_mod_cast hx16]
    rw [abs_coeff x j (hd j), div_le_iff₀ (hd j)]
    have hbig := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 3*C+2 by linarith) (hd j).le
    linarith

/-- The antecedent is precisely the squarefree half of the published shifted-prime
Sathe estimate, used at relative error one half. -/
theorem curvature_of_sathe (C : ℝ) (hC : 0 < C)
    (sathe : ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ x in atTop, (f x : ℝ) ≤ δ*ell x) →
      ∀ᶠ x in atTop, Good C x (f x)) :
    ∃ c : ℝ, 0<c ∧ ∃ X₀ : ℕ, 16≤X₀ ∧ ∀ X≥X₀,
      let L := Real.log (Real.log ((X:ℝ)+16))
      ∃ t : ℝ, 0≤t ∧ t≤1/L ∧
        c*(X:ℝ)/((Real.log (X:ℝ))^2*L^2) ≤
          |∑ p ∈ (Icc 1 X).filter Nat.Prime,
            (ArithmeticFunction.moebius (p+2):ℝ)*t^ArithmeticFunction.cardFactors (p+2)| := by
  obtain ⟨J,hJ,hg⟩ := uniform_band ell ell_top (Good C) sathe
  obtain ⟨c,hc,det⟩ := detect_coefficient J (C / (J-1).factorial) (3*C+2) (by positivity) (by positivity)
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp (coeff_window C hC J hJ hg)
  refine ⟨c,hc,max X₀ 16, le_max_right _ _,?_⟩
  intro x hx
  obtain ⟨hN,hs,hl,h16,hlo,hhi⟩ := hX₀ x ((le_max_left _ _).trans hx)
  obtain ⟨z,hz,hz',hval⟩ := det (x+4) (coeff x) hN hlo hhi
  let L := Real.log (Real.log ((x:ℝ)+16))
  obtain ⟨hL,hL'⟩ := log_window h16 hl
  have hl0 : 0 < ell x := by linarith
  have hL0 : 0 < L := hl0.trans_le hL
  refine ⟨z/ell x, div_nonneg hz hl0.le, ?_, ?_⟩
  · apply (div_le_div_iff₀ hl0 hL0).mpr
    have h := mul_le_mul_of_nonneg_right hz' hL0.le
    change L ≤ 2*ell x at hL'
    linarith
  · rw [normalized_sum x z hs hl0, abs_mul, abs_of_pos hs]
    apply le_trans _ (mul_le_mul_of_nonneg_left hval hs.le)
    have hlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hL1 : 1 ≤ L := hl.trans hL
    have h2 : ell x ≤ L^2 := hL.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hL1) hL0.le])
    change c*(x:ℝ)/((Real.log (x:ℝ))^2*L^2) ≤ scale x*c
    unfold scale density
    have hnum : 0 ≤ c*(x:ℝ) := by positivity
    calc _ ≤ c*(x:ℝ)/((Real.log (x:ℝ))^2*ell x) :=
           div_le_div_of_nonneg_left hnum (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity))
         _ = _ := by ring

end
end TwinSatheCurvature

theorem Conjectures.TwinPrimes.RedBFiniteTwinsDampedCurvature : (by
  classical
  exact
    (∃ B : ℕ, ∀ p>B, Nat.Prime p → ¬Nat.Prime (p+2)) →
      ∃ c : ℝ, 0<c ∧ ∃ X₀ : ℕ, 16≤X₀ ∧ ∀ X≥X₀,
        let L := Real.log (Real.log ((X : ℝ)+16))
        ∃ t : ℝ, 0≤t ∧ t≤1/L ∧
          c*(X : ℝ)/((Real.log (X : ℝ))^2*L^2) ≤
            |∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
              (ArithmeticFunction.moebius (p+2) : ℝ)*t^ArithmeticFunction.cardFactors (p+2)|) := by
  classical
  intro _
  let C : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
  have hC : 0 < C := KcOmegaShift2SatheLimit.C2_pos
  apply TwinSatheCurvature.curvature_of_sathe C hC
  intro f hf hsmall
  have large (M : ℕ) : ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x → M ≤ f x :=
    Filter.eventually_atTop.mp ((Filter.tendsto_atTop.1 hf) M)
  have small (δ : ℝ) (hδ : 0 < δ) : ∃ X₁ : ℕ, ∀ x : ℕ, X₁ ≤ x →
      (f x : ℝ) ≤ δ * Real.log (Real.log (x:ℝ)) :=
    Filter.eventually_atTop.mp (hsmall δ hδ)
  obtain ⟨N,hN⟩ := Conjectures.Goldbach.KcOmegaShift2SatheLimit f large small (1/2) (by norm_num)
  exact Filter.eventually_atTop.mpr ⟨N,fun x hx => (hN x hx).2⟩
