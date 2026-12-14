import Mathlib
import Conjectures.Goldbach.LiuSmoothBbridge
import Conjectures.Goldbach.LiuSmoothCvariance
import Conjectures.Goldbach.LiuSmoothCaggregate
import Conjectures.Goldbach.LiuSmoothCsplit

namespace LiuRev
open Filter
noncomputable section
open scoped Classical

def specSum (W : ℝ → ℂ) (X : ℝ) (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) :=
  ∑' γ : ℝ,
    let s := (1/2:ℂ)+(γ:ℂ)*Complex.I
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    let L := χ.primitiveCharacter.completedLFunction
    if L s = 0 then ((analyticOrderAt L s).toNat:ℂ)*mellin W s*
      Complex.exp (((γ*Real.log X:ℝ):ℂ)*Complex.I) else 0

def Pprim (W : ℝ → ℂ) (X : ℝ) (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  ∑' m : ℕ, χ.primitiveCharacter (m:ZMod χ.conductor) * LiuVariance.wt W X m

-- The log-translation and trivial-zero estimates follow LiuSmoothBbridge,
-- using a real dilation parameter and compact support in the positive half-line.
namespace Spectral
open GoldbachR581 Complex Topology MeasureTheory DirichletCharacter ArithmeticFunction
open Conjectures.Goldbach.LiuSmoothBabs_aux
open scoped ContDiff

abbrev Nice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : ℝ → E) :=
  ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Set.Ioi 0
def emb (w : ℝ → ℝ) (t : ℝ) : ℂ := w t
def lw (w : ℝ → ℝ) (X : ℝ) (t : ℝ) := w (Real.exp t / X)
def ph (X : ℝ) (t : ℝ) := cexp (((t*Real.log X:ℝ):ℂ)*I)
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
def P (W : ℝ → ℂ) (X : ℝ) := ∑' m : ℕ, χ (m : ZMod q)*LiuVariance.wt W X m
def zt (W : ℝ → ℂ) (X : ℝ) (t : ℝ) :=
  dirichletCriticalZeroTerm χ (mellin W) (line t) * ph X t
def Z (W : ℝ → ℂ) (X : ℝ) := ∑' t, zt χ W X t

variable {w : ℝ → ℝ} {X : ℝ} {W : ℝ → ℂ}

lemma log_comp (hw : Nice w) : HasCompactSupport (fun t => w (Real.exp t)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hw.2.1.isCompact.image_of_continuousOn (Real.continuousOn_log.mono fun x hx =>
      show x ≠ 0 from (show 0 < x from hw.2.2 hx).ne')) ?_
  intro t ht
  exact ⟨Real.exp t,subset_tsupport w ht,Real.log_exp t⟩

lemma lw_shift (w : ℝ → ℝ) (hX : 0 < X) (t : ℝ) :
    lw w X (t + Real.log X) = w (Real.exp t) := by
  rw [lw, Real.exp_add, Real.exp_log hX, mul_div_cancel_right₀ _ hX.ne']

omit [NeZero q] in
lemma tsum_eq (w : ℝ → ℝ) (X : ℝ) :
    mangoldtSum χ (lw w X) = P χ (emb w) X := by
  unfold mangoldtSum P
  apply tsum_congr
  intro m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [LiuVariance.wt, LiuVariance.V]
  have hm' : 0 < (m : ℝ) := by positivity
  simp only [lw, Real.exp_log hm', LiuVariance.wt, LiuVariance.V, emb, mul_assoc]

lemma lap (w : ℝ → ℝ) (hX : 0 < X) (z : ℂ) :
    laplaceTransform (lw w X) z = cexp (z*(Real.log X:ℂ))*mellin (emb w) z := by
  rw [laplaceTransform, ← integral_add_right_eq_self (fun t : ℝ => (lw w X t:ℂ)*cexp (z*t))
    (Real.log X), mellin, ← integral_comp_exp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have ht : (Real.exp t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [lw_shift w hX, emb, Complex.real_smul, smul_eq_mul, cpow_def_of_ne_zero ht,
    ← ofReal_log (Real.exp_pos t).le, Real.log_exp, ofReal_add]
  rw [ofReal_exp, mul_add, Complex.exp_add, ← mul_assoc (cexp (t:ℂ)),
    ← Complex.exp_add (t:ℂ), show (t:ℂ) + t*(z-1) = z*t by ring]
  ring

lemma phase (hX : 0 < X) (t : ℝ) :
    cexp (line t*(Real.log X:ℂ)) = (Real.sqrt X:ℂ)*ph X t := by
  rw [line,ph,add_mul,Complex.exp_add,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hX,ofReal_exp]
  push_cast
  congr 2 <;> ring

lemma spec (hg : LiuVariance.GRH) (hp : χ.IsPrimitive) (w : ℝ → ℝ) (hX : 0 < X) :
    (∑' z, dirichletCriticalZeroTerm χ (laplaceTransform (lw w X)) z) =
      (Real.sqrt X:ℂ)*Z χ (emb w) X := by
  rw [← line_inj.tsum_eq (Conjectures.Goldbach.LiuSmoothBbridge_aux.supported χ hg hp _), Z, ← tsum_mul_left]
  apply tsum_congr
  intro t
  have ht : (line t).re ∈ Set.Ioo (0:ℝ) 1 := by norm_num [line,Set.mem_Ioo]
  rw [zt,dirichletCriticalZeroTerm,dirichletCriticalZeroTerm,ite_eq_left ht,ite_eq_left ht,
    lap w hX,phase hX]
  ring

lemma explicit_real (hg : LiuVariance.GRH) (hw : Nice w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q),
      ψ.IsPrimitive → q ≠ 1 → ‖P ψ (emb w) X + (Real.sqrt X:ℂ)*Z ψ (emb w) X‖ ≤ C := by
  classical
  let F := fun t => w (Real.exp t)
  let C := ∫ t, ‖F t‖
  have hc : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  obtain ⟨a,ha⟩ := (log_comp hw).isCompact.bddBelow
  obtain ⟨b,hb⟩ := (log_comp hw).isCompact.bddAbove
  refine ⟨C*2,by positivity,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (Real.log 2-a)),eventually_gt_atTop 0] with X hX hX0
  intro q _ ψ hp hq
  have hX' : 0 < X := by positivity
  change Real.log 2-a ≤ Real.log X at hX
  have hsub : tsupport (lw w X) ⊆ Set.Icc (a+Real.log X) (b+Real.log X) := by
    refine isClosed_Icc.closure_subset_iff.mpr ?_
    intro x hx
    have ht : x-Real.log X ∈ tsupport F := by
      refine subset_tsupport F ?_
      change w (Real.exp (x-Real.log X)) ≠ 0
      rw [← lw_shift w hX',sub_add_cancel]
      exact hx
    exact ⟨by linarith [show a ≤ x-Real.log X from ha ht],
      by linarith [show x-Real.log X ≤ b from hb ht]⟩
  have hsm : ContDiff ℝ ∞ (lw w X) := hw.1.comp (Real.contDiff_exp.div_const _)
  have eq := mangoldtSum_eq_full_zero_sums hp hsm hsub (by linarith [Real.log_two_gt_d9])
  rw [tsum_eq ψ w X, ite_eq_right hq, spec ψ hg hp w hX'] at eq
  rw [eq,sub_add_cancel,zero_sub,norm_neg]
  have hint := hsm.continuous.integrable_of_hasCompactSupport (μ := volume)
    (isCompact_Icc.of_isClosed_subset isClosed_closure hsub)
  have hlow : Function.support (lw w X) ⊆ Set.Ici (Real.log 2) :=
    fun x hx => le_trans (by linarith : Real.log 2 ≤ a+Real.log X) (hsub (subset_tsupport _ hx)).1
  have hm : (∫ t, ‖lw w X t‖) = C := by
    rw [← integral_add_right_eq_self (fun t => ‖lw w X t‖) (Real.log X)]
    simp only [lw_shift w hX']
    rfl
  have bd (k : ℕ) : ‖laplaceTransform (lw w X) (dirichletTrivialZero ψ k)‖ ≤ C*(1/2:ℝ)^k := by
    have hre : (dirichletTrivialZero ψ k).re ≤ -(k:ℝ) := by
      unfold dirichletTrivialZero
      split_ifs <;> simp [Complex.mul_re] <;> linarith
    refine (norm_laplaceTransform_le_of_re_nonpos hint hlow (dirichletTrivialZero_re_nonpos ψ k)).trans ?_
    rw [hm,show (1/2 : ℝ)^k = Real.exp ((k : ℝ)*(-Real.log 2)) by
      rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right hre (Real.log_nonneg (by norm_num))).trans_eq (by ring))) hc
  have hgeo := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) < 1)).mul_left C
  have hsum := hgeo.of_nonneg_of_le (fun k => norm_nonneg _) bd
  refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum bd hgeo).trans ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma nice_of {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F}
    (h : Nice f) (hg : ContDiff ℝ ∞ g) (hz : ∀ x, f x = 0 → g x = 0) : Nice g := by
  have hs : Function.support g ⊆ Function.support f :=
    fun x hx he => hx (hz x he)
  exact ⟨hg,h.2.1.mono hs,(closure_mono hs).trans h.2.2⟩

lemma emb_nice (h : Nice w) : Nice (emb w) :=
  nice_of h (Complex.ofRealCLM.contDiff.comp h.1) (fun x hx => by simp [emb,hx])

lemma sumzt (h : Nice W) (X : ℝ) : Summable (zt χ W X) := by
  have hs := (summable_mellin χ h.1 h.2.1 h.2.2).comp_injective line_inj
  exact Summable.of_norm (hs.congr fun t => by
    simp only [Function.comp_apply,zt,ph,norm_mul,norm_exp_ofReal_mul_I,mul_one])

lemma zsplit (h : Nice W) (X : ℝ) :
    Z χ W X = Z χ (emb (re ∘ W)) X + Z χ (emb (im ∘ W)) X * I := by
  have hr : Nice (re ∘ W) := nice_of h (reCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  have hi : Nice (im ∘ W) := nice_of h (imCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  have aux (w : ℝ → ℝ) (hw : Nice w) (z : ℂ) :
      mellin (emb w) z = laplaceTransform (fun t => w (Real.exp t)) z := by
    have he := emb_nice hw
    rw [split_mellin he.1.continuous he.2.1 he.2.2]
    simp [emb,laplaceTransform]
  unfold Z
  rw [← tsum_mul_right, ← (sumzt χ (emb_nice hr) X).tsum_add ((sumzt χ (emb_nice hi) X).mul_right I)]
  apply tsum_congr
  intro t
  unfold zt dirichletCriticalZeroTerm
  rw [aux _ hr,aux _ hi,split_mellin h.1.continuous h.2.1 h.2.2]
  simp only [Function.comp_apply]
  split_ifs <;> ring

omit [NeZero q] in
lemma sumP (h : Nice W) (hX : 1 ≤ X) :
    Summable (fun m : ℕ => χ (m : ZMod q) * LiuVariance.wt W X m) := by
  obtain ⟨A,B,_,r⟩ := LiuVariance.bounds h 1
  apply summable_of_ne_finset_zero (s := LiuVariance.seg ⌊B*X⌋₊)
  intro m hm
  rw [LiuVariance.Bounds.cut r hX m (lt_of_not_ge (fun e => hm (LiuVariance.mem_seg.mpr e))), mul_zero]

omit [NeZero q] in
lemma psplit (h : Nice W) (hX : 1 ≤ X) :
    P χ W X = P χ (emb (re ∘ W)) X + P χ (emb (im ∘ W)) X * I := by
  have hr : Nice (re ∘ W) := nice_of h (reCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  have hi : Nice (im ∘ W) := nice_of h (imCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  unfold P
  rw [← tsum_mul_right, ← (sumP χ (emb_nice hr) hX).tsum_add ((sumP χ (emb_nice hi) hX).mul_right I)]
  refine tsum_congr fun m => ?_
  simp only [LiuVariance.wt,LiuVariance.V,emb,Function.comp_apply]
  linear_combination χ (m:ZMod q) * (vonMangoldt m:ℂ) * (re_add_im (W (m/X))).symm

lemma explicit_complex (hg : LiuVariance.GRH) (h : Nice W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q),
      ψ.IsPrimitive → q ≠ 1 → ‖P ψ W X + (Real.sqrt X:ℂ)*Z ψ W X‖ ≤ C := by
  have hr : Nice (re ∘ W) := nice_of h (reCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  have hi : Nice (im ∘ W) := nice_of h (imCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  obtain ⟨A,ha,hA⟩ := explicit_real hg hr
  obtain ⟨B,hb,hB⟩ := explicit_real hg hi
  refine ⟨A+B+1,by positivity,?_⟩
  filter_upwards [hA,hB,eventually_ge_atTop 1] with X h₁ h₂ hX
  intro q _ ψ hp hq
  have a := h₁ q ψ hp hq
  have b := h₂ q ψ hp hq
  rw [psplit ψ h hX,zsplit ψ h,show ∀ a b c d e : ℂ,
    a+b*I+e*(c+d*I) = (a+e*c)+(b+e*d)*I from fun _ _ _ _ _ => by ring]
  exact (norm_add_le _ _).trans ((add_le_add a (by rw [norm_mul,norm_I,mul_one];exact b)).trans
    (le_add_of_nonneg_right zero_le_one))

lemma term_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (X : ℝ) (t : ℝ) :
    zt ψ W X t =
      if ψ.completedLFunction (line t) = 0 then
        ((analyticOrderAt ψ.completedLFunction (line t)).toNat:ℂ)*mellin W (line t)*ph X t else 0 := by
  have ht : (line t).re ∈ Set.Ioo (0:ℝ) 1 := by norm_num [line,Set.mem_Ioo]
  rw [zt,dirichletCriticalZeroTerm,ite_eq_left ht]
  split
  · rw [order ψ ht]
  next hn =>
    have hne : line t ≠ 1 := by intro he;have := ht.2; norm_num [he] at this
    have hn0 : line t ≠ 0 := by intro he;have := ht.1; norm_num [he] at this
    have hc : ψ.LFunction (line t) ≠ 0 := by
      rw [ψ.LFunction_eq_completed_div_gammaFactor _ (.inl hn0)]
      exact div_ne_zero hn (gammaFactor_ne_zero_of_re_pos ψ ht.1)
    have ha := analyticAt_dirichletL_of_regular_parameter (χ := ψ) (z := line t) (.inl hne)
    simp [dirichletOrder,order_eq_zero_of_analytic_nonzero ha hc]

end Spectral

theorem spec_est {W : ℝ → ℂ} (grh : LiuVariance.GRH) (hw : LiuVariance.Good W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n),
        χ (-1:ZMod n) = -1 → ‖Pprim W X n χ + (Real.sqrt X : ℂ)*specSum W X n χ‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := Spectral.explicit_complex grh hw
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hX
  intro n _ χ ho
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hne : χ.conductor ≠ 1 := by
    intro hc
    have he := χ.eq_one_iff_conductor_eq_one.mpr hc
    have h1 : χ (-1:ZMod n) = 1 := he.symm ▸ DirichletCharacter.even_one
    rw [h1] at ho
    norm_num at ho
  have heq : specSum W X n χ = Spectral.Z χ.primitiveCharacter W X := by
    unfold specSum Spectral.Z
    apply tsum_congr
    intro t
    exact (Spectral.term_eq (W := W) χ.primitiveCharacter X t).symm
  rw [heq]
  exact hX _ _ χ.primitiveCharacter_isPrimitive hne

end
end LiuRev

namespace LiuRev
noncomputable section
open LiuVariance Finset
open Conjectures.Goldbach.LiuSmoothBbridge_aux (avg odds sq_error sparse)
open scoped Classical

-- The sparse prime-power and mean-square arguments extend LiuSmoothBbridge
-- to a cutoff independent of the modulus.
private lemma primePowerCount {n : ℕ} (hn : 0 < n) {Y : ℝ} (hy : (n:ℝ) ≤ Y) :
    (((seg ⌊Y⌋₊).filter (fun m => IsPrimePow m ∧ ¬m.Coprime n)).card:ℝ) ≤ 4 * L Y ^ 2 := by
  have hy1 : 1 ≤ Y := (show (1:ℝ) ≤ n by exact_mod_cast hn).trans hy
  have hk : 0 < ⌊Y⌋₊ := Nat.floor_pos.mpr hy1
  have hsum : ∑ p ∈ n.primeFactors, Real.log p ≤ Real.log n := by
    rw [← Real.log_prod]
    · apply Real.log_le_log
      · exact prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      · rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    · intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hb : (n.primeFactors.card:ℝ) ≤ 2*L Y := by
    have h := sum_le_sum (s := n.primeFactors) (f := fun _ => (1/2:ℝ))
      (g := fun p : ℕ => Real.log p) fun p hp =>
      le_trans (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2)
        (Real.log_le_log (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le))
    rw [sum_const,nsmul_eq_mul] at h
    unfold L
    linarith [Real.log_le_log (by positivity : (0:ℝ) < n) hy]
  refine (sparse (t := n.primeFactors) hk ?_).trans ?_
  · intro m hm
    obtain ⟨hix,hp,hc⟩ := mem_filter.mp hm
    have hpr := Nat.minFac_prime hp.ne_one
    refine ⟨mem_seg.mp hix,hp,Nat.mem_primeFactors.mpr ⟨hpr,?_,hn.ne'⟩⟩
    by_contra hd
    apply hc
    rw [← hp.minFac_pow_factorization_eq]
    exact Nat.Coprime.pow_left _ (hpr.coprime_iff_not_dvd.mpr hd)
  · have hlog : Real.log ⌊Y⌋₊ ≤ L Y := by
      unfold L
      linarith [Real.log_le_log (by positivity : (0:ℝ) < ⌊Y⌋₊) (Nat.floor_le (by linarith : 0 ≤ Y))]
    have hl := lpos hy1
    calc
      _ ≤ (n.primeFactors.card:ℝ) * (2*L Y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity)
      _ ≤ (2*L Y) * (2*L Y) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ring

private lemma primitiveLoss {W : ℝ → ℂ} {A B X : ℝ} (r : Bounds W A B)
    {n : ℕ} [NeZero n] (hnx : (n:ℝ) ≤ X) (χ : DirichletCharacter ℂ n) :
    ‖tr n ⌊B*X⌋₊ (wt W X) χ - Pprim W X n χ‖ ≤ 8*A*L (B*X)^3 := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hn := NeZero.pos n
  have hx : 1 ≤ X := (show (1:ℝ) ≤ n by exact_mod_cast hn).trans hnx
  have hxy : X ≤ B*X := le_mul_of_one_le_left (by linarith) r.hb
  have ha := r.ha
  have hy := hx.trans hxy
  have hl := lpos hy
  have hprim : Pprim W X n χ =
      ∑ m ∈ seg ⌊B*X⌋₊, χ.primitiveCharacter (m:ZMod χ.conductor) * wt W X m := by
    exact tsum_eq_sum (fun m hm => by rw [r.cut hx m (lt_of_not_ge (mt mem_seg.mpr hm)), mul_zero])
  rw [hprim,tr,← sum_sub_distrib]
  let s := (seg ⌊B*X⌋₊).filter (fun m => IsPrimePow m ∧ ¬m.Coprime n)
  rw [← sum_subset (show s ⊆ seg ⌊B*X⌋₊ from filter_subset ..) (by
    intro m hm hms
    by_cases hp : IsPrimePow m
    · have hc : m.Coprime n := by_contra fun h' => hms (mem_filter.mpr ⟨hm,hp,h'⟩)
      have he := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter
        χ.conductor_dvd_level (Nat.isCoprime_iff_coprime.mpr hc)
      rw [χ.changeLevel_primitiveCharacter] at he
      rw [show χ (m:ZMod n) = χ.primitiveCharacter (m:ZMod χ.conductor) by exact_mod_cast he,
        mul_comm, sub_self]
    · simp [wt,V,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp])]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ s, 2*(L (B*X)*A) := by
      refine sum_le_sum fun m hm => ?_
      have hw := (wt_le r.hW X m).trans
        (mul_le_mul_of_nonneg_right (v_le hy (mem_filter.mp hm).1) (by linarith : 0 ≤ A))
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, two_mul]
      exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans hw)
        ((mul_le_of_le_one_left (norm_nonneg _) (χ.primitiveCharacter.norm_le_one _)).trans hw)
    _ = s.card * (2*(L (B*X)*A)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (4*L (B*X)^2) * (2*(L (B*X)*A)) :=
      mul_le_mul_of_nonneg_right (primePowerCount hn (hnx.trans hxy)) (by positivity)
    _ = _ := by ring

private lemma energyBound {W : ℝ → ℂ} {A B X : ℝ} (r : Bounds W A B)
    {n : ℕ} [NeZero n] (hnx : (n:ℝ) ≤ X) :
    avg n (tr n ⌊B*X⌋₊ (wt W X)) ≤ 12*(B*X/n)*(B*X)*(L (B*X)*A)^2 := by
  have hn := NeZero.pos n
  have hx : 1 ≤ X := (show (1:ℝ) ≤ n by exact_mod_cast hn).trans hnx
  let Y := B*X
  let K := ⌊Y⌋₊
  let a := clean n (wt W X)
  have ha := r.ha
  have hxy : X ≤ Y := le_mul_of_one_le_left (by linarith) r.hb
  have hy := hx.trans hxy
  have hy0 : 0 < Y := by linarith
  have hl := lpos hy
  have hu : 1 ≤ Y/n := (one_le_div (by positivity : (0:ℝ) < n)).mpr (hnx.trans hxy)
  have hs (m : ℕ) (hm : K < m) : a m = 0 := by simp [a, clean, r.cut hx m hm]
  have hab (m : ℕ) : ‖a m‖ ≤ L Y * A := by
    by_cases hm : m ≤ K
    · unfold a clean
      split
      · exact (wt_le r.hW X m).trans (mul_le_mul_of_nonneg_right
          (v_le hy (mem_seg.mpr hm)) (by linarith))
      · rw [norm_zero]; positivity
    · rw [hs _ (lt_of_not_ge hm),norm_zero]; positivity
  have hseg : ((seg K).card:ℝ) ≤ 2*Y := by
    simp only [seg, Nat.card_Icc, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
    have hk : (K:ℝ) ≤ Y := Nat.floor_le hy0.le
    linarith
  have hbound (f : ℕ → ℝ) (hf : ∀ m, f m ≤ (L Y * A)^2) :
      ∑ m ∈ seg K, f m ≤ 2*Y*(L Y * A)^2 := by
    refine (sum_le_sum (fun m _ => hf m) (s := seg K)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hseg (sq_nonneg _)
  have hd : diag K a ≤ 2*Y*(L Y * A)^2 :=
    hbound _ (fun m => pow_le_pow_left₀ (norm_nonneg _) (hab m) _)
  have hlag (h : ℕ) : lag K a h ≤ 2*Y*(L Y * A)^2 := by
    refine hbound (fun m => dot a m (m+h)) ?_
    intro m
    unfold dot
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_star,sq]
    exact mul_le_mul (hab _) (hab _) (norm_nonneg _) (by positivity)
  have ho : ∑ k ∈ steps n K, lag K a (k*n) ≤ (Y/n)*(2*Y*(L Y * A)^2) := by
    refine (sum_le_sum (fun k _ => hlag (k*n)) (s := steps n K)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (step_card n hy0.le) (by positivity)
  have ht : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hdiag := hd.trans (le_mul_of_one_le_left (by positivity) hu)
  unfold avg
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ (odds n)) (fun _ _ _ => sq_nonneg _))
    (by positivity : 0 ≤ 2/(n.totient:ℝ))).trans ?_
  rw [full_norm,split_square n K hn a hs,← mul_assoc,div_mul_cancel₀ _ ht.ne']
  change 2 * (diag K a + 2 * ∑ k ∈ steps n K, lag K a (k*n)) ≤
    12*(Y/n)*Y*(L Y*A)^2
  linarith only [hdiag,ho]

private lemma meanLoss {n : ℕ} [NeZero n] (f g : DirichletCharacter ℂ n → ℂ)
    {A X : ℝ} (hx : 1 ≤ X)
    (hd : ∀ χ ∈ odds n, ‖f χ + (Real.sqrt X:ℂ)*g χ‖ ≤ A) :
    Real.sqrt X * |X*avg n g - avg n f| ≤ avg n f + 4*X*A^2 := by
  have ht : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
  have hr := Real.one_le_sqrt.mpr hx
  have hx0 : 0 ≤ X := by linarith
  have hc : ((odds n).card:ℝ) ≤ n.totient := by
    have hall := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n
    rw [Nat.card_eq_fintype_card] at hall
    exact_mod_cast ((card_le_univ (odds n)).trans_eq hall)
  let e := fun χ => X*‖g χ‖^2 - ‖f χ‖^2
  have he : X*avg n g - avg n f = 2/(n.totient:ℝ)*∑ χ ∈ odds n, e χ := by
    unfold avg e
    rw [sum_sub_distrib,← mul_sum]; ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2/(n.totient:ℝ)),mul_left_comm]
  have hh : Real.sqrt X * |∑ χ ∈ odds n, e χ| ≤
      ∑ χ ∈ odds n, (‖f χ‖^2 + 2*X*A^2) := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ Real.sqrt X)).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro χ hχ
    simpa only [Real.sq_sqrt hx0] using sq_error hr (hd χ hχ)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2/(n.totient:ℝ))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_add]
  apply add_le_add le_rfl
  calc
    _ ≤ 2/(n.totient:ℝ)*(n.totient*(2*X*A^2)) := by gcongr
    _ = _ := by field_simp; ring

theorem transfer {W : ℝ → ℂ} {A B C : ℝ} (r : LiuVariance.Bounds W A B) (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) [NeZero n] (X : ℝ), (n:ℝ) ≤ X →
      ∀ f : DirichletCharacter ℂ n → ℂ,
      (∀ χ, χ (-1:ZMod n) = -1 → ‖Pprim W X n χ + (Real.sqrt X:ℂ)*f χ‖ ≤ C) →
      |X * avg n f - avg n (LiuVariance.tr n ⌊B*X⌋₊ (LiuVariance.wt W X))| ≤
        (B*X/n) * (D * Real.sqrt (B*X) * LiuVariance.L (B*X)^6) := by
  have ha := r.ha
  have hb := r.hb
  let E := 8*A+C
  have hE : 0 < E := by unfold E; positivity
  let D := 12*B*A^2 + 4*E^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D, hD, ?_⟩
  intro n inst X hnx f hf
  have hn := NeZero.pos n
  have hx : 1 ≤ X := (show (1:ℝ) ≤ n by exact_mod_cast hn).trans hnx
  have hx0 : 0 < X := by linarith
  have hxy : X ≤ B*X := le_mul_of_one_le_left hx0.le hb
  have hl := lone (hx.trans hxy)
  have hs : 1 ≤ B*X/n := (one_le_div (by positivity : (0:ℝ) < n)).mpr (hnx.trans hxy)
  let g := tr n ⌊B*X⌋₊ (wt W X)
  have hh (χ : DirichletCharacter ℂ n) (hχ : χ ∈ odds n) :
      ‖g χ + (Real.sqrt X:ℂ)*f χ‖ ≤ E*L (B*X)^3 := by
    have h := norm_add_le (g χ - Pprim W X n χ) (Pprim W X n χ + (Real.sqrt X:ℂ)*f χ)
    rw [← add_assoc,sub_add_cancel] at h
    refine h.trans ((add_le_add (primitiveLoss r hnx χ) (hf χ (mem_filter.mp hχ).2)).trans ?_)
    unfold E
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right hc.le (one_le_pow₀ hl))
  have h₂ := energyBound r hnx
  have h₃ : avg n g ≤ 12*(B*X/n)*(B*X)*A^2*L (B*X)^6 := by
    refine h₂.trans ?_
    rw [mul_pow, mul_comm (L (B*X)^2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 2 ≤ 6)) (by positivity)
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hx0)
  refine (meanLoss g f hx hh).trans ?_
  calc
    _ ≤ 12*(B*X/n)*(B*X)*A^2*L (B*X)^6 +
        (B*X/n) * (4*X*(E*L (B*X)^3)^2) := add_le_add h₃ (le_mul_of_one_le_left (by positivity) hs)
    _ = Real.sqrt X * (B*X/n * (D * Real.sqrt X * L (B*X)^6)) := by
      unfold D
      rw [show ∀ s q a b : ℝ, s * (q * (a * s * b)) = q*a*s^2*b by intros; ring,
        Real.sq_sqrt hx0.le]
      ring
    _ ≤ _ := by gcongr

end
end LiuRev

noncomputable section
namespace LiuRev
open LiuVariance

def refl (n K : ℕ) (a : ℕ → ℂ) :=
  ∑ m ∈ seg K, ∑ j ∈ seg K, if m.Coprime n ∧ n ∣ m+j then a j * star (a m) else 0

def R (W : ℝ → ℂ) (X : ℝ) (h : ℕ) :=
  ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))

def addSum (W : ℝ → ℂ) (X : ℝ) (n : ℕ) :=
  ∑' k : ℕ, if k=0 then (0:ℂ) else R W X (k*n)

-- For fixed m, the reflected index j is determined by the multiple m+j.
private theorem refl_row {n K m : ℕ} (hn : 0 < n) (hm : m ≤ K)
    {a : ℕ → ℂ} (hz : a 0 = 0) (hs : ∀ i, K < i → a i = 0) :
    (∑ j ∈ seg K, if m.Coprime n ∧ n ∣ m+j then a j * star (a m) else 0) =
    ∑ k ∈ steps n (2*K), if m.Coprime n then a (k*n-m) * star (a m) else 0 := by
  have hkpos (k : ℕ)
      (hk : (if m.Coprime n then a (k*n-m) * star (a m) else 0) ≠ 0) :
      m.Coprime n ∧ m < k*n ∧ k*n-m ≤ K := by
    have hc : m.Coprime n := by
      by_contra h
      exact hk (ite_eq_right h)
    rw [ite_eq_left hc] at hk
    refine ⟨hc, ?_, le_of_not_gt fun h => hk (by rw [hs _ h, zero_mul])⟩
    by_contra! h
    exact hk (by rw [Nat.sub_eq_zero_of_le h, hz, zero_mul])
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => k*n-m) ?_ ?_ ?_ ?_
  · intro k _ hk
    exact mem_seg.mpr (hkpos k hk).2.2
  · intro k _ hk l _ hl he
    have hk' := (hkpos k hk).2.1
    have hl' := (hkpos l hl).2.1
    apply Nat.eq_of_mul_eq_mul_right hn
    omega
  · intro j hj hne
    have hd : m.Coprime n ∧ n ∣ m+j := by
      by_contra h
      exact hne (ite_eq_right h)
    rw [ite_eq_left hd] at hne
    have hj' := mem_seg.mp hj
    have hjp : j ≠ 0 := fun e => hne (by rw [e, hz, zero_mul])
    obtain ⟨k, hk⟩ := hd.2
    rw [mul_comm n k] at hk
    have he : k*n-m = j := by omega
    have hk1 : 1 ≤ k := by
      by_contra! h
      have hk0 : k = 0 := by omega
      rw [hk0, zero_mul] at hk
      omega
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, (Nat.le_div_iff_mul_le hn).mpr (by omega)⟩, ?_, he⟩
    rw [ite_eq_left hd.1, he]
    exact hne
  · intro k _ hk
    have hc := (hkpos k hk).1
    have he : m + (k*n-m) = k*n := Nat.add_sub_of_le (hkpos k hk).2.1.le
    have hd : n ∣ m + (k*n-m) := by rw [he]; exact dvd_mul_left n k
    rw [ite_eq_left hc, ite_eq_left (And.intro hc hd)]

private theorem refl_group {n K : ℕ} (hn : 0 < n) {a : ℕ → ℂ}
    (hz : a 0 = 0) (hs : ∀ i, K < i → a i = 0) :
    refl n K a = ∑ k ∈ steps n (2*K), ∑ m ∈ seg K,
      if m.Coprime n then a (k*n-m) * star (a m) else 0 := by
  unfold refl
  rw [Finset.sum_comm (s := steps n (2*K))]
  exact Finset.sum_congr rfl fun _ hm => refl_row hn (mem_seg.mp hm) hz hs

private theorem rev_R {W : ℝ → ℂ} {X : ℝ} {K : ℕ} (hz : wt W X 0 = 0)
    (hs : ∀ i, K < i → wt W X i = 0) (h : ℕ) :
    R W X h = ∑ m ∈ seg K, wt W X (h-m) * star (wt W X m) := by
  have he (m : ℕ) : (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X)) =
      wt W X m * star (wt W X (h-m)) := by
    simp only [wt, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  unfold R
  simp only [he]
  refine Finset.sum_bij_ne_zero (fun m _ _ => h-m) ?_ ?_ ?_ ?_
  · intro m _ hm
    exact mem_seg.mpr (le_of_not_gt fun e => hm (by rw [hs _ e, star_zero, mul_zero]))
  · intro m hm _ j hj _ e
    obtain ⟨_, hm'⟩ := Finset.mem_Icc.mp hm
    obtain ⟨_, hj'⟩ := Finset.mem_Icc.mp hj
    omega
  · intro j _ hj
    have hj0 : j ≠ 0 := fun e => hj (by rw [e, hz, star_zero, mul_zero])
    have hjh : j < h := by
      by_contra! e
      exact hj (by rw [Nat.sub_eq_zero_of_le e, hz, zero_mul])
    have e : h-(h-j) = j := by omega
    refine ⟨h-j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, e⟩
    rw [e]
    exact hj
  · intro m hm _
    obtain ⟨_, hm'⟩ := Finset.mem_Icc.mp hm
    rw [show h-(h-m) = m by omega]

private theorem add_group {W : ℝ → ℂ} {X : ℝ} {K n : ℕ} (hn : 0 < n) (hz : wt W X 0 = 0)
    (hs : ∀ i, K < i → wt W X i = 0) :
    addSum W X n = ∑ k ∈ steps n (2*K), ∑ m ∈ seg K,
      wt W X (k*n-m) * star (wt W X m) := by
  unfold addSum
  rw [tsum_eq_sum (s := steps n (2*K))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    rw [ite_eq_right (show k ≠ 0 by omega), rev_R hz hs]
  intro k hk
  by_cases he : k = 0
  · exact ite_eq_left he
  have h : 2*K < k*n := lt_of_not_ge fun e =>
    hk (Finset.mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le hn).mpr e⟩)
  rw [ite_eq_right he, rev_R hz hs]
  apply Finset.sum_eq_zero
  intro m hm
  have := mem_seg.mp hm
  rw [hs _ (by omega), zero_mul]

private theorem refl_loss {n : ℕ} (hn : 0 < n) {Y : ℝ} (hy : (n : ℝ) ≤ Y)
    {W : ℝ → ℂ} {A : ℝ} (ha : 0 ≤ A) (hW : ∀ u, ‖W u‖ ≤ A) (X : ℝ)
    (hs : ∀ m, ⌊Y⌋₊ < m → wt W X m = 0) (h : ℕ) :
    ‖(∑ m ∈ seg ⌊Y⌋₊, if m.Coprime n then wt W X (h-m) * star (wt W X m) else 0) -
      (∑ m ∈ seg ⌊Y⌋₊, wt W X (h-m) * star (wt W X m))‖ ≤
      3 * Real.sqrt Y * L Y * (L Y * A^2) := by
  have h1 : 1 ≤ Y := (show (1 : ℝ) ≤ n by exact_mod_cast hn).trans hy
  have hl := lpos h1
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (bad_le hn hy) (by positivity : 0 ≤ L Y * A^2))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases hc : m.Coprime n
  · rw [ite_eq_left hc, sub_self, norm_zero]
    exact mul_nonneg (bad_nn _ _) (by positivity)
  rw [ite_eq_right hc, zero_sub, norm_neg, bad, ite_eq_right (fun hh => hc hh.2), norm_mul, norm_star]
  have hshift : ‖wt W X (h-m)‖ ≤ L Y * A := by
    by_cases hk : h-m ≤ ⌊Y⌋₊
    · exact (wt_le hW _ _).trans (mul_le_mul_of_nonneg_right (v_le h1 (mem_seg.mpr hk)) ha)
    rw [hs _ (not_le.mp hk), norm_zero]
    positivity
  exact (mul_le_mul hshift (wt_le hW X m) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem refl_est {W : ℝ → ℂ} {A B X : ℝ} {n : ℕ} (r : Bounds W A B) (hn : 0 < n)
    (hnx : (n:ℝ) ≤ X) :
    ‖refl n ⌊B*X⌋₊ (wt W X) - addSum W X n‖ ≤
      (B*X/n) * (6*A^2 * Real.sqrt (B*X) * L (B*X)^2) := by
  have hx : 1 ≤ X := (show (1 : ℝ) ≤ n by exact_mod_cast hn).trans hnx
  have hb := r.hb
  have hy : (n:ℝ) ≤ B*X := hnx.trans (le_mul_of_one_le_left (by positivity) hb)
  have hl := lpos (one_le_mul_of_one_le_of_one_le hb hx)
  have hz : wt W X 0 = 0 := by simp [wt, V]
  have hs := r.cut hx
  have hcard : ((steps n (2*⌊B*X⌋₊)).card:ℝ) ≤ (2*(B*X))/n := by
    simp only [steps, Nat.card_Icc, Nat.add_sub_cancel]
    apply Nat.cast_div_le.trans
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity))
      (by norm_num)) (Nat.cast_nonneg _)
  rw [refl_group hn hz hs, add_group hn hz hs, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have he := mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ 3 * Real.sqrt (B*X) * L (B*X) * (L (B*X) * A^2) by positivity)
  apply le_trans _ (he.trans_eq (by ring))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun k _ => refl_loss hn hy (zero_le_one.trans r.ha) r.hW X hs (k*n)

end LiuRev
end

namespace LiuRev
open LiuVariance
open Conjectures.Goldbach.LiuSmoothBbridge_aux (avg odds ortho)
noncomputable section

theorem twist (n K : ℕ) [NeZero n] (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ n, χ (-1:ZMod n) * (‖tr n K a χ‖:ℂ)^2) =
      (n.totient:ℂ) * refl n K a := by
  have he (χ : DirichletCharacter ℂ n) :
      χ (-1:ZMod n) * (‖tr n K a χ‖:ℂ)^2 =
        ∑ m ∈ seg K, ∑ j ∈ seg K,
          (χ (-(j:ZMod n)) * star (χ (m:ZMod n))) * (a j * star (a m)) := by
    rw [show (‖tr n K a χ‖:ℂ)^2 = tr n K a χ * star (tr n K a χ) by
      rw [Complex.star_def, Complex.mul_conj']]
    simp only [tr, star_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul, show χ (-(j:ZMod n)) = χ (-1) * χ (j:ZMod n) by rw [← map_mul, neg_one_mul]]
    ring
  simp_rw [he]
  unfold refl
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  simp only [Complex.star_def, ortho, ZMod.isUnit_iff_coprime, eq_neg_iff_add_eq_zero,
    ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  split <;> simp

theorem avg_eq (n K : ℕ) [NeZero n] (a : ℕ → ℂ) (hs : ∀ m, K < m → a m = 0) :
    (avg n (tr n K a) : ℂ) =
      ((diag K (clean n a) + 2 * (∑ k ∈ steps n K, lag K (clean n a) (k*n)) : ℝ):ℂ) -
        refl n K a := by
  have hn := NeZero.pos n
  have hφ : (n.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  have hc : ∀ m, K < m → clean n a m = 0 := by
    intro m hm
    simp [clean, hs _ hm]
  have hh := full_norm n K a
  rw [split_square n K hn _ hc] at hh
  have he (χ : DirichletCharacter ℂ n) :
      (2:ℂ) * (if χ (-1:ZMod n) = -1 then (‖tr n K a χ‖:ℂ)^2 else 0) =
        (‖tr n K a χ‖:ℂ)^2 - χ (-1:ZMod n) * (‖tr n K a χ‖:ℂ)^2 := by
    rcases χ.even_or_odd with h|h
    · rw [show χ (-1:ZMod n) = 1 from h]
      norm_num
    · rw [show χ (-1:ZMod n) = -1 from h, ite_eq_left rfl]
      ring
  have hcast := congrArg Complex.ofReal hh
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] at hcast
  unfold avg odds
  rw [Finset.sum_filter, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Complex.ofReal_natCast, div_mul_eq_mul_div, div_eq_iff hφ, Finset.mul_sum]
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_pow, he]
  rw [Finset.sum_sub_distrib, twist, hcast]
  ring

end
end LiuRev

namespace LiuRev
open LiuVariance
noncomputable section

def cost (B ε D C : ℝ) := B * (D * Real.sqrt B * (lC B (ε/2))^2 + 2*C)

theorem growth6 {B X N ε D C : ℝ}
    (hb : 1 ≤ B) (he : 0 < ε) (hn : 1 ≤ N) (hx : 1 ≤ X) (hx' : X ≤ N^2)
    (hd : 0 ≤ D) (hc : 0 < C) :
    (B*X/N) * (D * Real.sqrt (B*X) * L (B*X)^6 + 2*(C*X^((1:ℝ)/2+ε/2))) ≤
      cost B ε D C * X^((3:ℝ)/2) * N^(-1+ε) := by
  have hx0 : 0 < X := by linarith
  have hn0 : 0 < N := by linarith
  have hb0 : 0 < B := by linarith
  have h₁ := Real.rpow_le_rpow hx0.le hx' (show 0 ≤ ε/2 by positivity)
  rw [← Real.rpow_natCast_mul hn0.le, show (↑(2:ℕ):ℝ)*(ε/2) = ε by push_cast; ring] at h₁
  have h₂ : L (B*X)^6 ≤ (lC B (ε/2))^2 * N^ε := by
    have h := log_pow_le hb (show 0 < ε/2 by positivity) hn hx hx'
    have hl := lpos (one_le_mul_of_one_le_of_one_le hb hx)
    have hs := pow_le_pow_left₀ (by positivity) h 2
    rw [← pow_mul, mul_pow, ← Real.rpow_mul_natCast hn0.le,
      show ε/2*(↑(2:ℕ):ℝ) = ε by push_cast; ring] at hs
    exact hs
  rw [Real.sqrt_mul hb0.le, Real.sqrt_eq_rpow X, Real.rpow_add hx0]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ D * (Real.sqrt B * X^((1:ℝ)/2)) by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ X^((1:ℝ)/2) by positivity)) hc.le) (by norm_num : (0:ℝ) ≤ 2)))
      (show 0 ≤ B*X/N by positivity)).trans_eq ?_
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
    Real.rpow_add hn0, Real.rpow_neg_one]
  unfold cost
  ring

lemma combine {u v w m t s : ℝ} {z r b a : ℂ} {T D O R P : ℝ}
    (hid : (v:ℂ) = ((w + 2*m : ℝ):ℂ) - z)
    (ht : |u - v| ≤ T) (hd : |w - t| ≤ D) (ho : |m - s| ≤ O)
    (hr : ‖z - r‖ ≤ R) (hp : ‖r - b‖ ≤ P)
    (ha : a = (u:ℂ) - ((t + 2*s : ℝ):ℂ) + b) :
    ‖a‖ ≤ T + D + 2*O + R + P := by
  have h : |u - v + (w-t) + 2*(m-s)| ≤ T + D + 2*O := by
    rw [abs_le] at ht hd ho ⊢
    constructor <;> linarith
  rw [show a = ((u - v + (w-t) + 2*(m-s) : ℝ):ℂ) - (z-r) - (r-b) by
        rw [ha]; push_cast at hid ⊢; rw [hid]; ring]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ hr)) hp)
  rwa [Complex.norm_real, Real.norm_eq_abs]

lemma budget {A B D Y N E : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B) (_hd : 0 < D)
    (hn : 1 ≤ N) (hy : N ≤ Y) :
    (Y/N) * (D * Real.sqrt Y * L Y^6) + dC A B * Real.sqrt Y * L Y^3 +
      2 * ((Y/N) * (oC A * Real.sqrt Y * L Y^3 + E)) +
      (Y/N) * (6*A^2 * Real.sqrt Y * L Y^2) ≤
    (Y/N) * ((D + dC A B + 2*oC A + 6*A^2) * Real.sqrt Y * L Y^6 + 2*E) := by
  have hy1 := hn.trans hy
  have hl := lone hy1
  have hq := (one_le_div (by linarith : 0 < N)).mpr hy
  have hl3 : L Y^3 ≤ L Y^6 := pow_le_pow_right₀ hl (by decide)
  have hl2 : L Y^2 ≤ L Y^6 := pow_le_pow_right₀ hl (by decide)
  have d : dC A B * Real.sqrt Y * L Y^3 ≤ Y/N * (dC A B * Real.sqrt Y * L Y^6) := by
    unfold dC
    exact (mul_le_mul_of_nonneg_left hl3 (by positivity)).trans (le_mul_of_one_le_left (by positivity) hq)
  have h1 := mul_le_mul_of_nonneg_left hl3
    (show 0 ≤ Y/N * (oC A * Real.sqrt Y) by unfold oC; positivity)
  have h2 := mul_le_mul_of_nonneg_left hl2
    (show 0 ≤ Y/N * (6*A^2 * Real.sqrt Y) by positivity)
  linarith only [d,h1,h2]

end
end LiuRev

open LiuRev LiuVariance
open Conjectures.Goldbach.LiuSmoothBbridge_aux (avg odds)

set_option maxHeartbeats 2400000 in
theorem Conjectures.Goldbach.LiuSmoothBreverse : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ s : ℂ,
      0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let H := fun (W : ℝ → ℂ) (X : ℝ) (N : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else
      (S (k*N):ℂ)*(2*((J W (k*N/X)).re:ℂ)-D W (k*N/X))
    let f := fun (W : ℝ → ℂ) (t : ℝ) => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)
    let term := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (γ : ℝ) =>
      let s := (1/2:ℂ)+(γ:ℂ)*Complex.I
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      let L := χ.primitiveCharacter.completedLFunction
      if L s=0 then ((analyticOrderAt L s).toNat:ℂ)*f W γ*Complex.exp (((a*γ*Real.log N:ℝ):ℂ)*Complex.I) else 0
    let K := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] =>
      (2/(N.totient:ℝ))*∑ χ : DirichletCharacter ℂ N, if χ (-1:ZMod N) = -1 then ‖∑' γ : ℝ, term W a N χ γ‖^2 else 0
    let main := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) =>
      a*Real.log N*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2) + (∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)
    let Minus := ∀ W, Good W → ∀ ε : ℝ, 0<ε → ∃ C X₀ : ℝ, 0<C ∧ ∀ X : ℝ, X₀≤X → ∀ h : ℕ, 0<h →
      let T := ∑' m : ℕ, (V (m+h):ℂ)*V m*W ((m+h:ℕ)/X)*star (W (m/X))
      ‖T - (X:ℂ)*S h*J W (h/X)‖ ≤ C*X^((1:ℝ)/2+ε)
    let Plus := ∀ W, Good W → ∀ ε : ℝ, 0<ε → ∃ C X₀ : ℝ, 0<C ∧ ∀ X : ℝ, X₀≤X → ∀ h : ℕ, 0<h →
      ‖R W X h - (X:ℂ)*S h*D W (h/X)‖ ≤ C*X^((1:ℝ)/2+ε)
    let FF := ∀ W, Good W → ∀ b ε : ℝ, 1≤b → b<2 → 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n → ∀ a : ℝ, 1≤a → a≤b →
      let X := (n:ℝ)^a
      ‖(K W a n:ℂ)-main W a n-H W X n‖ ≤ C*(n:ℝ)^(a/2-1+ε)
    GRH → Minus → Plus → FF) := by
  classical
  intro GRH twin S V R Good Small D J H f term K main Minus Plus FF grh hm hp W hw b ε hb hb' he
  obtain ⟨A,B,_,r⟩ := LiuVariance.bounds hw 1
  have ha := r.ha
  have hB := r.hb
  obtain ⟨C,hC,hCX⟩ := spec_est grh hw
  obtain ⟨X₁,hX₁⟩ := Filter.eventually_atTop.1 hCX
  obtain ⟨d,hd,ht⟩ := transfer r hC
  have hm' : LiuVariance.Minus S := hm
  obtain ⟨c,X₀,hc,hcorr⟩ := hm' W hw (ε/2) (by positivity)
  obtain ⟨p,hp₀,M,hagg⟩ := Conjectures.Goldbach.LiuSmoothCaggregate hp W hw ε he
  let Q := d + dC A B + 2*oC A + 6*A^2
  have hQ : 0 < Q := by unfold Q dC oC; positivity
  obtain ⟨M₀,hM₀⟩ := exists_nat_gt (max X₀ X₁)
  refine ⟨cost B ε Q c + p, ?_, max M M₀, ?_⟩
  · unfold cost
    positivity
  intro n inst hn a ha₁ ha₂
  let X := (n:ℝ)^a
  have hn0 : 0 < n := NeZero.pos n
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn0
  have hnR : 0 < (n:ℝ) := by positivity
  have hnx : (n:ℝ) ≤ X := Real.self_le_rpow_of_one_le hn1 ha₁
  have hx : 1 ≤ X := hn1.trans hnx
  have hx0 : 0 < X := by linarith
  have hx2 : X ≤ (n:ℝ)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (ha₂.trans hb'.le)
  have hY := hnx.trans (le_mul_of_one_le_left hx0.le hB)
  have hcut : max X₀ X₁ ≤ X :=
    hM₀.le.trans ((Nat.cast_le.mpr (le_of_max_le_right hn)).trans hnx)
  have hks : K W a n = avg n (specSum W X n) := by
    dsimp only [K, avg, odds]
    rw [Finset.sum_filter]
    refine congrArg (fun x : ℝ => 2/(n.totient:ℝ)*x) (Finset.sum_congr rfl fun χ _ => ?_)
    have hs : (∑' γ : ℝ, term W a n χ γ) = specSum W X n χ := by
      unfold specSum
      apply tsum_congr
      intro γ
      simp only [term, f, X, Real.log_rpow hnR, show a*γ*Real.log n = γ*(a*Real.log n) by ring]
    rw [hs]
  have ht' := ht n X hnx (specSum W X n) (hX₁ X (le_of_max_le_right hcut) n)
  rw [← hks] at ht'
  have hdiag := diag_est grh r hx hn0 hY
  have hoff := offdiag r hx hn0 hY (by positivity) (hcorr X (le_of_max_le_left hcut))
  have hr := refl_est r hn0 hnx
  have hp' := hagg n (le_of_max_le_left hn) X hx hx2
  let U := ∑' k : ℕ, if k=0 then (0:ℂ) else (S (k*n):ℂ)*D W (k*n/X)
  change ‖addSum W X n - (X:ℂ)*U‖ ≤ p*X^((3:ℝ)/2)*(n:ℝ)^(-1+ε) at hp'
  have hh : H W X n = 2*(series S W X n:ℂ)-U :=
    Conjectures.Goldbach.LiuSmoothCsplit W hw X hx0 n hn0
  have hmain : mainD W X = X * main W a n := by
    unfold mainD F G main
    rw [show Real.log X = a * Real.log n from Real.log_rpow hnR a]
    unfold F
    ring
  have hid := avg_eq n _ _ (r.cut hx)
  have heq : (X:ℂ)*((K W a n:ℂ)-main W a n-H W X n) =
      ((X*K W a n:ℝ):ℂ) - ((mainD W X + 2*(X*series S W X n):ℝ):ℂ) + (X:ℂ)*U := by
    rw [hh,hmain]
    push_cast
    ring
  have hsum := combine hid ht' hdiag hoff hr hp' heq
  have hd₁ := budget (E := c*X^((1:ℝ)/2+ε/2)) ha hB hd hn1 hY
  have hd₂ := growth6 hB he hn1 hx hx2 hQ.le hc
  have htot := hsum.trans (add_le_add (hd₁.trans hd₂) (le_refl _))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] at htot
  dsimp only
  apply le_of_mul_le_mul_left _ hx0
  refine htot.trans_eq ?_
  rw [← add_mul, ← add_mul, show X = (n:ℝ)^a from rfl, ← Real.rpow_mul hnR.le,
    mul_assoc (cost B ε Q c + p), ← Real.rpow_add hnR, mul_left_comm ((n:ℝ)^a),
    ← Real.rpow_add hnR]
  congr 2
  ring
