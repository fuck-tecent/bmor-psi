import Mathlib
import Main
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.RhSchoenfeldPsi

-- The Mellin identities and finite projection below are adapted from
-- LiuSmoothBabs and LiuSmoothBbridge. The quantitative estimates use
-- the support argument of AlpogeLiLiuFixedSmoothPrimeZeroTransfer
-- and Abel summation as in LiuSmoothCvariance.
namespace EffectiveLiu
noncomputable section
open Complex MeasureTheory GoldbachR581 DirichletCharacter Filter Topology ArithmeticFunction
open scoped ContDiff
section
open Set
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma order {z : ℂ} (hz : z.re ∈ Ioo (0:ℝ) 1) :
    (dirichletOrder χ z : ℂ) = ((analyticOrderAt χ.completedLFunction z).toNat : ℂ) := by
  have ha : AnalyticAt ℂ χ.LFunction z :=
    analyticAt_dirichletL_of_regular_parameter (.inl (by
      intro h; have := hz.2; norm_num [h] at this))
  have hg : Differentiable ℂ (fun w => (χ.gammaFactor w)⁻¹) := by
    rcases χ.even_or_odd with he | ho
    · simp_rw [he.gammaFactor_def]
      exact differentiable_Gammaℝ_inv
    · simp_rw [ho.gammaFactor_def]
      exact differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  have hn := gammaFactor_ne_zero_of_re_pos χ hz.1
  have hag : AnalyticAt ℂ χ.gammaFactor z := by
    have hgi : AnalyticAt ℂ χ.gammaFactor⁻¹ z := hg.analyticAt z
    simpa using hgi.inv (inv_ne_zero hn)
  have he : χ.completedLFunction =ᶠ[𝓝 z] χ.LFunction * χ.gammaFactor := by
    filter_upwards [isOpen_lt (continuous_const (y := (0:ℝ))) Complex.continuous_re |>.mem_nhds hz.1] with w hw
    have hw' : 0 < w.re := hw
    exact (div_eq_iff (gammaFactor_ne_zero_of_re_pos χ hw')).mp
      (χ.LFunction_eq_completed_div_gammaFactor w (.inl (by intro e; simp [e] at hw'))).symm
  rw [analyticOrderAt_congr he, analyticOrderAt_mul ha hag, hag.analyticOrderAt_eq_zero.mpr hn, add_zero]
  have hn' := meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hn'
  have hfin : analyticOrderAt χ.LFunction z ≠ ⊤ := fun ht => hn' (by simp [ht])
  have hi : dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
    apply WithTop.coe_injective
    rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hfin]
    simp
  rw [hi, Int.cast_natCast]
  rfl

def line (t : ℝ) : ℂ := 1/2 + (t:ℂ)*I

lemma line_inj : Function.Injective line := by
  intro x y h
  simpa [line] using congrArg im h

end
section
def RH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ s : ℂ,
      0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2
abbrev Nice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : ℝ → E) :=
  ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Set.Ioo 0 1
def emb (w : ℝ → ℝ) (t : ℝ) : ℂ := w t
def lw (w : ℝ → ℝ) (n : ℕ) (t : ℝ) := w (Real.exp t / n)
def r (n : ℕ) := Real.sqrt n
def L (n : ℕ) := Real.log n
def ph (n : ℕ) (t : ℝ) := cexp (((t*Real.log n:ℝ):ℂ)*I)
def ix (n : ℕ) := Finset.Icc 1 (n-1)
def wt (W : ℝ → ℂ) (n m : ℕ) := (vonMangoldt m:ℂ)*W (m/n)
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
def P (W : ℝ → ℂ) (n : ℕ) := ∑ m ∈ ix n, χ (m : ZMod q)*wt W n m
def zt (W : ℝ → ℂ) (n : ℕ) (t : ℝ) :=
  dirichletCriticalZeroTerm χ (mellin W) (line t) * ph n t
def Z (W : ℝ → ℂ) (n : ℕ) := ∑' t, zt χ W n t
def mass (w : ℝ → ℝ) := ∫ t in Set.Ioi (0:ℝ), w t

variable {w : ℝ → ℝ} {n : ℕ}

lemma lw_shift (w : ℝ → ℝ) (hn : 0 < (n:ℝ)) (t : ℝ) :
    lw w n (t + Real.log n) = w (Real.exp t) := by
  rw [lw, Real.exp_add, Real.exp_log hn, mul_div_cancel_right₀ _ hn.ne']

lemma finite_eq (hw : Nice w) (hn : 0 < (n:ℝ)) :
    mangoldtSum χ (lw w n) = P χ (emb w) n := by
  unfold mangoldtSum P
  rw [tsum_eq_sum (s := ix n)]
  · apply Finset.sum_congr rfl
    intro m hm
    have hm' : 0 < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    rw [lw, Real.exp_log hm',wt,emb,mul_assoc]
  · intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    have hm' : 0 < (m : ℝ) := by positivity
    have hz : w ((m:ℝ)/n) = 0 := by
      by_contra h
      have hm'' : (m:ℝ) < n := by
        simpa using (div_lt_iff₀ hn).mp (hw.2.2 (subset_tsupport w h)).2
      have hmn : m < n := by exact_mod_cast hm''
      exact hm (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    simp [lw, Real.exp_log hm',hz]

lemma lap (w : ℝ → ℝ) (hn : 0 < (n:ℝ)) (z : ℂ) :
    laplaceTransform (lw w n) z = cexp (z*(Real.log n:ℂ))*mellin (emb w) z := by
  rw [laplaceTransform, ← integral_add_right_eq_self (fun t : ℝ => (lw w n t:ℂ)*cexp (z*t))
    (Real.log n), mellin, ← integral_comp_exp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have ht : (Real.exp t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [lw_shift w hn, emb, Complex.real_smul, smul_eq_mul, cpow_def_of_ne_zero ht,
    ← ofReal_log (Real.exp_pos t).le, Real.log_exp, ofReal_add]
  rw [ofReal_exp, mul_add, Complex.exp_add, ← mul_assoc (cexp (t:ℂ)),
    ← Complex.exp_add (t:ℂ), show (t:ℂ) + t*(z-1) = z*t by ring]
  ring

lemma lap_one (w : ℝ → ℝ) (hn : 0 < (n:ℝ)) :
    laplaceTransform (lw w n) 1 = (n:ℂ)*mass w := by
  rw [lap w hn,one_mul,← ofReal_exp,Real.exp_log hn,ofReal_natCast,mellin]
  simp [emb,mass,integral_complex_ofReal]

lemma phase (hn : 0 < (n:ℝ)) (t : ℝ) :
    cexp (line t*(Real.log n:ℂ)) = (r n:ℂ)*ph n t := by
  rw [line,ph,add_mul,Complex.exp_add, r,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn,ofReal_exp]
  push_cast
  congr 2 <;> ring

lemma supported (hg : RH) (hp : χ.IsPrimitive) (f : ℂ → ℂ) :
    Function.support (dirichletCriticalZeroTerm χ f) ⊆ Set.range line := by
  intro z hz
  change dirichletCriticalZeroTerm χ f z ≠ 0 at hz
  unfold dirichletCriticalZeroTerm at hz
  split at hz
  next h =>
    have hl : χ.LFunction z = 0 := by
      by_contra hc
      have hne : z ≠ 1 := by intro he; have := h.2; norm_num [he] at this
      have ha := analyticAt_dirichletL_of_regular_parameter (χ := χ) (z := z) (.inl hne)
      exact hz (by simp [dirichletOrder,order_eq_zero_of_analytic_nonzero ha hc])
    have he := hg q χ hp z h.1 h.2 hl
    exact ⟨z.im,by apply Complex.ext <;> simp [line,he]⟩
  next => contradiction

lemma spec (hg : RH) (hp : χ.IsPrimitive) (w : ℝ → ℝ) (hn : 0 < (n:ℝ)) :
    (∑' z, dirichletCriticalZeroTerm χ (laplaceTransform (lw w n)) z) =
      (r n:ℂ)*Z χ (emb w) n := by
  rw [← line_inj.tsum_eq (supported χ hg hp _), Z, ← tsum_mul_left]
  apply tsum_congr
  intro t
  have ht : (line t).re ∈ Set.Ioo (0:ℝ) 1 := by norm_num [line,Set.mem_Ioo]
  rw [zt,dirichletCriticalZeroTerm,dirichletCriticalZeroTerm,ite_eq_left ht,ite_eq_left ht,
    lap w hn,phase hn]
  ring

lemma nice_of {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F}
    (h : Nice f) (hg : ContDiff ℝ ∞ g) (hz : ∀ x, f x = 0 → g x = 0) : Nice g := by
  have hs : Function.support g ⊆ Function.support f :=
    fun x hx he => hx (hz x he)
  exact ⟨hg,h.2.1.mono hs,(closure_mono hs).trans h.2.2⟩

lemma emb_nice (h : Nice w) : Nice (emb w) :=
  nice_of h (Complex.ofRealCLM.contDiff.comp h.1) (fun x hx => by simp [emb,hx])

end
open Finset
section
variable {W : ℝ → ℂ} {n m : ℕ} {B : ℝ}
lemma rsq (n : ℕ) : r n ^ 2 = (n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
lemma memix (h : m ∈ ix n) : 1 ≤ m ∧ m ≤ n :=
  ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans (Nat.sub_le ..)⟩
lemma vlog (hm : m ∈ ix n) : ‖(vonMangoldt m:ℂ)‖ ≤ L n := by
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
  have h := memix hm
  exact (vonMangoldt_le_log).trans (Real.log_le_log (by exact_mod_cast h.1) (by exact_mod_cast h.2))
theorem conj_char {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {a : ZMod N} (ha : IsUnit a) :
    (starRingEnd ℂ) (χ a) = χ a⁻¹ := by
  have h1 : ‖χ a‖ = 1 := by
    obtain ⟨u, rfl⟩ := ha
    exact χ.unit_norm_eq_one u
  have h2 : χ a * χ a⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit a ha, map_one]
  rw [← Complex.inv_eq_conj h1]
  exact (eq_inv_of_mul_eq_one_right h2).symm

theorem ortho {N : ℕ} [NeZero N] (x m : ZMod N) :
    ∑ χ : DirichletCharacter ℂ N, χ x * (starRingEnd ℂ) (χ m) =
      if IsUnit m ∧ m = x then (N.totient : ℂ) else 0 := by
  by_cases hm : IsUnit m
  · have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hm x
    have e : ∑ χ : DirichletCharacter ℂ N, χ x * (starRingEnd ℂ) (χ m) =
        ∑ χ : DirichletCharacter ℂ N, χ m⁻¹ * χ x :=
      Finset.sum_congr rfl (fun χ _ => by rw [conj_char χ hm, mul_comm])
    rw [e, h]
    by_cases hx : m = x
    · rw [ite_eq_left hx, ite_eq_left ⟨hm, hx⟩]
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.2)]
  · have e : ∀ χ : DirichletCharacter ℂ N, χ x * (starRingEnd ℂ) (χ m) = 0 := by
      intro χ
      simp [MulChar.map_nonunit χ hm]
    rw [Finset.sum_congr rfl (fun χ _ => e χ), Finset.sum_const_zero, ite_eq_right (fun h => hm h.1)]

open scoped Classical
variable {n m : ℕ} [NeZero n] {W : ℝ → ℂ} {B : ℝ}

def odds (n : ℕ) : Finset (DirichletCharacter ℂ n) :=
  univ.filter fun χ => χ (-1:ZMod n) = -1
def avg (n : ℕ) (f : DirichletCharacter ℂ n → ℂ) : ℝ :=
  2/(n.totient:ℝ)*∑ χ ∈ odds n, ‖f χ‖^2
def row (W : ℝ → ℂ) (n m : ℕ) :=
  wt W n m * star (wt W n m) - wt W n m * star (wt W n (n-m))
def proj (W : ℝ → ℂ) (n : ℕ) (m : ℕ) :=
  if Nat.Coprime m n then row W n m else (0:ℂ)

lemma refl_ix (hm : m ∈ ix n) : n-m ∈ ix n := by
  have := Finset.mem_Icc.mp hm
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

lemma fourier (W : ℝ → ℂ) (hm : m ∈ ix n) :
    ∑ χ : DirichletCharacter ℂ n, χ (m:ZMod n)*star (P χ W n) =
      if Nat.Coprime m n then (n.totient:ℂ)*star (wt W n m) else 0 := by
  simp only [P,Complex.star_def,map_sum,map_mul,Finset.mul_sum]
  rw [sum_comm, sum_eq_single_of_mem m hm]
  · simp_rw [← mul_assoc,← sum_mul,ortho]
    simp [ZMod.isUnit_iff_coprime,ite_mul]
  intro k hk hne
  have hcast : (k:ZMod n) ≠ (m:ZMod n) := by
    intro e
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at e
    have ha := mem_Icc.mp hk
    have hb := mem_Icc.mp hm
    rw [Nat.mod_eq_of_lt (by omega : k < n),Nat.mod_eq_of_lt (by omega : m < n)] at e
    exact hne e
  simp_rw [← mul_assoc,← sum_mul,ortho]
  simp [hcast]

lemma projection (W : ℝ → ℂ) (n : ℕ) [NeZero n] :
    (avg n (fun χ => P χ W n) : ℂ) = ∑ m ∈ ix n, proj W n m := by
  have hφ : (n.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  have iden (χ : DirichletCharacter ℂ n) :
      (2:ℂ)*(if χ (-1:ZMod n) = -1 then ((‖P χ W n‖^2 : ℝ):ℂ) else 0) =
      ∑ m ∈ ix n, wt W n m * (χ (m:ZMod n)*star (P χ W n) -
        χ (- (m:ZMod n))*star (P χ W n)) := by
    have he : (1-χ (-1:ZMod n))*P χ W n * star (P χ W n) =
        ∑ m ∈ ix n, wt W n m * (χ (m:ZMod n)*star (P χ W n) -
        χ (- (m:ZMod n))*star (P χ W n)) := by
      conv_lhs => arg 1; arg 2; unfold P
      rw [Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show χ (-(m:ZMod n)) = χ (-1)*χ (m:ZMod n) by rw [← map_mul,neg_one_mul]]
      ring
    rw [← he,mul_assoc,Complex.star_def,Complex.mul_conj']
    rcases χ.even_or_odd with h|h
    · rw [show χ (-1:ZMod n) = 1 from h]; norm_num
    · rw [show χ (-1:ZMod n) = -1 from h]; rw [ite_eq_left rfl]; push_cast; ring
  unfold avg odds
  rw [sum_filter]
  push_cast
  simp only [apply_ite Complex.ofReal,ofReal_zero]
  rw [div_mul_eq_mul_div,div_eq_iff hφ,mul_sum,sum_congr rfl (fun χ _ => iden χ),
    sum_comm,sum_mul]
  refine sum_congr rfl fun m hm => ?_
  rw [← Finset.mul_sum,sum_sub_distrib,← show ((n-m:ℕ):ZMod n) = -(m:ZMod n) by
    rw [Nat.cast_sub (memix hm).2,ZMod.natCast_self,zero_sub],
    fourier W hm,fourier W (refl_ix hm)]
  simp only [Nat.coprime_self_sub_left (memix hm).2]
  unfold proj row
  split_ifs <;> ring

def Y (W : ℝ → ℂ) (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) : ℂ :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  Z χ.primitiveCharacter W n

def R (W : ℝ → ℂ) (n : ℕ) :=
  ∑ m ∈ ix n, (vonMangoldt m:ℂ)*vonMangoldt (n-m)*W (m/n)*star (W ((n-m:ℕ)/n))
def sqw (W : ℝ → ℂ) (x : ℝ) := ‖W x‖^2
def lw2 (W : ℝ → ℂ) (x : ℝ) := sqw W x * Real.log x
def mt (W : ℝ → ℂ) (n : ℕ) := L n * mass (sqw W) + mass (lw2 W)
def diag (W : ℝ → ℂ) (n m : ℕ) :=
  (vonMangoldt m:ℂ)*(Real.log m:ℂ)*(sqw W (m/n):ℂ)
def diag2 (W : ℝ → ℂ) (n m : ℕ) := wt W n m * star (wt W n m)

lemma dsq (W : ℝ → ℂ) (n m : ℕ) :
    diag2 W n m = (vonMangoldt m:ℂ)*(vonMangoldt m:ℂ)*(sqw W (m/n):ℂ) := by
  simp only [diag2,wt,sqw,Complex.star_def,map_mul,conj_ofReal]
  rw [show ∀ a z : ℂ, a*z*(a*(starRingEnd ℂ) z) = a*a*(z*(starRingEnd ℂ) z) by intros;ring,Complex.mul_conj']
  push_cast
  rfl

lemma nice_sq (h : Nice W) : Nice (sqw W) :=
  nice_of h (h.1.norm_sq ℝ) (fun x hx => by simp [sqw,hx])

lemma nice_lw (h : Nice W) : Nice (lw2 W) := by
  apply nice_of (nice_sq h) _ (fun x hx => by simp [lw2,hx])
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · have hn : x ∉ tsupport W := fun hm => (h.2.2 hm).1.ne hx.symm
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport W).isOpen_compl.mem_nhds hn] with t ht
    have hz : W t = 0 := by_contra fun hu => ht (subset_tsupport W hu)
    simp [lw2,sqw,hz]
  · exact (nice_sq h).1.contDiffAt.mul (Real.contDiffAt_log.mpr hx)

lemma combine {a b c d e f : ℂ} {A B C D : ℝ} (h : ‖a-b‖ ≤ A)
    (i : ‖b+c-d‖ ≤ B) (j : ‖d-e‖ ≤ C) (k : ‖e-f‖ ≤ D) :
    ‖a-f+c‖ ≤ A+B+C+D := by
  rw [show a-f+c = ((a-b)+(b+c-d))+(d-e)+(e-f) by ring]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h i)) j)) k)

lemma term_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (n : ℕ) (t : ℝ) :
    zt ψ W n t =
      if ψ.completedLFunction (line t) = 0 then
        ((analyticOrderAt ψ.completedLFunction (line t)).toNat:ℂ)*mellin W (line t)*ph n t else 0 := by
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
end
open scoped Classical
def bump (u : ℝ) := Real.smoothTransition (6*u-1)*Real.smoothTransition (5-6*u)
def win := emb bump

lemma bounds (u : ℝ) : 0 ≤ bump u ∧ bump u ≤ 1 := by
  unfold bump
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

lemma support {u : ℝ} (h : bump u ≠ 0) : 1/6 < u ∧ u < 5/6 := by
  constructor
  · by_contra! he
    exact h (by rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith : 6*u-1 ≤ 0),zero_mul])
  · by_contra! he
    exact h (by rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith : 5-6*u ≤ 0),mul_zero])

lemma nice : Nice bump := by
  have hs : tsupport bump ⊆ Set.Icc (1/6:ℝ) (5/6) :=
    isClosed_Icc.closure_subset_iff.mpr fun _ h => ⟨(support h).1.le,(support h).2.le⟩
  refine ⟨?_, isCompact_Icc.of_isClosed_subset isClosed_closure hs, fun x hx => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (f := fun x : ℝ => 6*x-1) (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (f := fun x : ℝ => 5-6*x) (by fun_prop))
  · have := hs hx
    exact ⟨by linarith [this.1],by linarith [this.2]⟩

lemma norm_win (x : ℝ) : ‖win x‖ ≤ 1 := by
  rw [win,emb,norm_real,Real.norm_eq_abs,abs_of_nonneg (bounds x).1]
  exact (bounds x).2

lemma norm_wt (n m : ℕ) : ‖wt win n m‖ ≤ vonMangoldt m := by
  rw [wt,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (norm_win _)

lemma lwt {n m : ℕ} (h : m ∈ ix n) : ‖wt win n m‖ ≤ L n := by
  have hh := vlog h
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg] at hh
  exact (norm_wt _ _).trans hh

end
end EffectiveLiu

namespace EffectiveLiu
noncomputable section
open Complex MeasureTheory GoldbachR581 DirichletCharacter Filter Topology ArithmeticFunction Finset
open scoped ContDiff Classical
variable {n : ℕ}
lemma root_min (hn : 100000000 ≤ n) : 10000 ≤ r n := by
  rw [r, Real.le_sqrt (by norm_num) (by positivity)]
  norm_num
  exact_mod_cast hn

lemma log_min (hn : 100000000 ≤ n) : 18 ≤ L n := by
  have h : (2:ℝ)^26 ≤ n := by norm_num; exact_mod_cast (by omega : 67108864 ≤ n)
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h'
  norm_num at h'
  unfold L
  linarith [Real.log_two_gt_d9]

lemma budget (hn : 100000000 ≤ n) :
    L n ≤ 0.00185*r n ∧ L n^2 ≤ 0.0343*r n ∧ L n^3 ≤ 0.634*r n := by
  have hr := root_min hn
  have hlg : Real.log 100000000 ≤ 18.5 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100000000 / 2^27)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow] at ht
    norm_num at ht
    linarith [Real.log_two_lt_d9]
  let t := (r n/10000)^((1:ℝ)/3)
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith) (by norm_num)
  have ht0 : 0 < t := by linarith
  have he : t^3 = r n/10000 := by
    unfold t
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ r n/10000)]
    norm_num
  have hL : L n ≤ 18.5*t := by
    have hn' : (n:ℝ) = 100000000*t^6 := by
      rw [← rsq,show t^6 = (t^3)^2 by ring,he]; ring
    rw [L,hn',Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos ht0]
  have hl : 0 ≤ L n := by linarith [log_min hn]
  have ht2 := pow_le_pow_right₀ ht (by decide : 2 ≤ 3)
  have ht1 : t ≤ t^3 := by simpa using pow_le_pow_right₀ ht (by decide : 1 ≤ 3)
  refine ⟨by linarith,?_,?_⟩
  · linarith [pow_le_pow_left₀ hl hL 2]
  · linarith [pow_le_pow_left₀ hl hL 3]

lemma cube_bd (hn : 100000000 ≤ n) : (n:ℝ)^((1:ℝ)/3) ≤ r n/20 := by
  have hr := root_min hn
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by linarith : 0 ≤ r n / 20)
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
  norm_num
  rw [← rsq]
  linarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (r n)),sq_nonneg (r n)]

lemma psi_eq (x : ℝ) :
    Chebyshev.psi x = ∑ k ∈ Icc 1 ⌊x⌋₊, vonMangoldt k := by
  have e : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by ext k; simp [Nat.succ_le_iff]
  rw [Chebyshev.psi,e]

lemma pnt (hn : 100000000 ≤ n) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ n) :
    |Chebyshev.psi x - x| ≤ r n * L n ^ 2 / 24 := by
  have hr := root_min hn
  have hl := log_min hn
  by_cases h : 73.2 ≤ x
  · have rh : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
      intro s hs hs1
      rw [← DirichletCharacter.LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1))]
      exact LFunction_ne_zero_of_half_lt_re 1 1 s hs (.inr hs1)
    rw [psi_eq]
    refine (Conjectures.Goldbach.RhSchoenfeldPsi rh x h).trans ?_
    have hlx := Real.log_nonneg (by linarith : 1 ≤ x)
    unfold r L
    gcongr
    · linarith [Real.pi_gt_three]
  · have ht := Chebyshev.psi_le_const_mul_self hx
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    have hh : 1000 ≤ r n * L n ^ 2 / 24 := by
      have h2 : 100 ≤ L n^2 := by nlinarith
      linarith [mul_le_mul hr h2 (by norm_num) (by linarith)]
    apply le_trans _ hh
    rw [abs_le]
    constructor <;> nlinarith [Chebyshev.psi_nonneg x]

lemma psi_upper (hn : 100000000 ≤ n) : Chebyshev.psi n ≤ 1.01*n := by
  have hr := root_min hn
  have h := (abs_le.mp (pnt hn (Nat.cast_nonneg n) le_rfl)).2
  linarith [mul_le_mul_of_nonneg_left (budget hn).2.1 (by linarith : 0 ≤ r n),rsq n,
    Nat.cast_nonneg (α := ℝ) n]
end
end EffectiveLiu

namespace EffectiveLiu
noncomputable section
open Complex MeasureTheory GoldbachR581 DirichletCharacter Filter Topology ArithmeticFunction Finset
open scoped ContDiff Classical
variable {n : ℕ}
lemma explicit_bd (hn : 100000000 ≤ n) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hne : q ≠ 1) :
    ‖P χ win n + (r n:ℂ)*Z χ win n‖ ≤ 4 := by
  let a := Real.log ((n:ℝ)/6)
  let b := Real.log (5*(n:ℝ)/6)
  have hN : (100000000:ℝ) ≤ n := by exact_mod_cast hn
  have hR : 0 < (n:ℝ) := by linarith
  have hab : a ≤ b := Real.log_le_log (by positivity) (by linarith)
  have ha : Real.log 2 ≤ a := Real.log_le_log (by norm_num) (by linarith)
  have hwidth : b-a ≤ 2 := by
    dsimp [a,b]
    rw [← Real.log_div (by positivity) (by positivity),
      show 5 * (n:ℝ) / 6 / (n/6) = 5 by field_simp]
    apply (Real.log_le_log (by norm_num) (by norm_num : (5:ℝ) ≤ 2*3)).trans
    rw [Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hsub : tsupport (lw bump n) ⊆ Set.Icc a b := by
    refine isClosed_Icc.closure_subset_iff.mpr ?_
    intro t ht
    have hw := support (show bump (Real.exp t / n) ≠ 0 from ht)
    constructor
    · unfold a
      rw [Real.log_le_iff_le_exp (by positivity)]
      linarith [(lt_div_iff₀ hR).mp hw.1]
    · unfold b
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith [(div_lt_iff₀ hR).mp hw.2]
  have hsm : ContDiff ℝ ∞ (lw bump n) := nice.1.comp (Real.contDiff_exp.div_const _)
  have eq := mangoldtSum_eq_full_zero_sums hp hsm hsub (by linarith [Real.log_two_gt_d9])
  rw [finite_eq χ nice hR,spec χ LFunction_eq_zero_re_of_isPrimitive hp bump hR,
    ite_eq_right hne,zero_sub] at eq
  rw [win,eq,sub_add_cancel,norm_neg]
  have hint := hsm.continuous.integrable_of_hasCompactSupport (μ := volume)
    (isCompact_Icc.of_isClosed_subset isClosed_closure hsub)
  have hlow : Function.support (lw bump n) ⊆ Set.Ici (Real.log 2) :=
    fun x hx => ha.trans (hsub (subset_tsupport _ hx)).1
  let C := ∫ t, ‖lw bump n t‖
  have hc : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have hmass : C ≤ 2 := by
    unfold C
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b)
      (fun x hx => by
        have hz : lw bump n x = 0 := by_contra fun h => hx (hsub (subset_tsupport _ h))
        simp [hz]), integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab
      (hsm.continuous.norm.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b) (g := fun _ => (1:ℝ))
      (fun t _ => by rw [lw,Real.norm_eq_abs,abs_of_nonneg (bounds _).1]; exact (bounds _).2)
    exact (by simpa using hm : (∫ t in a..b, ‖lw bump n t‖) ≤ b-a).trans hwidth
  have bd (k : ℕ) : ‖laplaceTransform (lw bump n) (dirichletTrivialZero χ k)‖ ≤ C*(1/2:ℝ)^k := by
    have hre : (dirichletTrivialZero χ k).re ≤ -(k:ℝ) := by
      unfold dirichletTrivialZero
      split_ifs <;> simp [Complex.mul_re] <;> linarith
    refine (norm_laplaceTransform_le_of_re_nonpos hint hlow (dirichletTrivialZero_re_nonpos χ k)).trans ?_
    rw [show (1/2 : ℝ)^k = Real.exp ((k : ℝ)*(-Real.log 2)) by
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
  linarith
end
end EffectiveLiu

namespace EffectiveLiu
noncomputable section
open Complex MeasureTheory GoldbachR581 DirichletCharacter Filter Topology ArithmeticFunction Finset
open scoped ContDiff Classical
variable {n : ℕ}
def bad (n : ℕ) := (ix n).filter fun m : ℕ =>
  ¬m.Coprime n ∧ IsPrimePow m ∧ bump (m/n) ≠ 0

lemma fiber_card (hn : 0 < n) {p k : ℕ} (hp : p.Prime) (hk : 5 ≤ p^k) :
    ((bad n).filter fun m => m.minFac = p).card ≤ k := by
  let S := (bad n).filter fun m => m.minFac = p
  let e (m : ℕ) := m.factorization p
  have he {m : ℕ} (hm : m ∈ S) : p ^ e m = m ∧ n < 6*m ∧ 6*m < 5*n := by
    obtain ⟨hb,hm'⟩ := mem_filter.mp hm
    obtain ⟨_,_,hpow,hw⟩ := mem_filter.mp hb
    have hs := support hw
    have hn' : (0:ℝ) < n := by positivity
    refine ⟨by simpa only [e,hm'] using hpow.minFac_pow_factorization_eq,?_,?_⟩
    · exact_mod_cast (show (n:ℝ) < 6*m by linarith [(lt_div_iff₀ hn').mp hs.1])
    · exact_mod_cast (show 6*(m:ℝ) < 5*n by linarith [(div_lt_iff₀ hn').mp hs.2])
  by_cases h : S.Nonempty
  · obtain ⟨a,ha,hle⟩ := S.exists_min_image e h
    have hm : Set.MapsTo e S (↑(Ico (e a) (e a+k)) : Set ℕ) := by
      intro b hb
      refine mem_Ico.mpr ⟨hle b hb,?_⟩
      by_contra! hh
      have hba : a*5 ≤ b := calc
        _ ≤ a*p^k := Nat.mul_le_mul_left _ hk
        _ = p^(e a + k) := by rw [pow_add,(he ha).1]
        _ ≤ p^e b := Nat.pow_le_pow_right hp.pos hh
        _ = b := (he hb).1
      have := (he ha).2.1
      have := (he hb).2.2
      omega
    have hi : Set.InjOn e S := fun a ha b hb h =>
      (he ha).1.symm.trans ((congrArg (p^·) h).trans (he hb).1)
    simpa using card_le_card_of_injOn e hm hi
  · change S.card ≤ k
    simp [not_nonempty_iff_eq_empty.mp h]

lemma bad_sum (hn : 0 < n) : ∑ m ∈ bad n, vonMangoldt m ≤ L n + 4 := by
  have hsum : ∑ p ∈ n.primeFactors, Real.log p ≤ L n := by
    rw [← Real.log_prod]
    · apply Real.log_le_log
      · exact prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      · rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    · intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have maps (m : ℕ) (hm : m ∈ bad n) : m.minFac ∈ n.primeFactors := by
    obtain ⟨_,hc,hpow,_⟩ := mem_filter.mp hm
    have hp := Nat.minFac_prime hpow.ne_one
    refine Nat.mem_primeFactors.mpr ⟨hp,?_,hn.ne'⟩
    by_contra h
    apply hc
    rw [← hpow.minFac_pow_factorization_eq]
    exact Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr h)
  rw [← sum_fiberwise_of_maps_to (g := Nat.minFac) maps]
  let extra (p : ℕ) := (if p = 2 then (1.5:ℝ) else 0) + (if p = 3 then (2.5:ℝ) else 0)
  have ex : ∑ p ∈ n.primeFactors, extra p ≤ 4 := by
    unfold extra
    rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
    split_ifs <;> norm_num
  refine le_trans (b := ∑ p ∈ n.primeFactors, (Real.log p + extra p)) ?_
    (by rw [sum_add_distrib]; exact add_le_add hsum ex)
  refine sum_le_sum fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  let T := (bad n).filter fun m => m.minFac = p
  have he : ∑ m ∈ T, vonMangoldt m = T.card * Real.log p := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hb,hm'⟩ := mem_filter.mp hm
    rw [vonMangoldt_apply,ite_eq_left (mem_filter.mp hb).2.2.1,hm']
  rw [he]
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_le)
  by_cases h : 5 ≤ p
  · have hc : (T.card:ℝ) ≤ 1 := by
      exact_mod_cast fiber_card hn hpr (k := 1) (by simpa)
    have he' : 0 ≤ extra p := by unfold extra; split_ifs <;> norm_num
    nlinarith
  · have hc : (T.card:ℝ) ≤ 3 := by
      exact_mod_cast fiber_card hn hpr (k := 3)
        (le_trans (by norm_num : 5 ≤ 2^3) (Nat.pow_le_pow_left hpr.two_le _))
    have h2 := mul_le_mul_of_nonneg_right hc hlog
    rcases (show p = 2 ∨ p = 3 by have := hpr.two_le; have := hpr.eq_two_or_odd; omega)
      with rfl|rfl <;> norm_num [extra] at * <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]

lemma skip {m : ℕ} (hm : m ∈ ix n) (hc : ¬m.Coprime n) (hb : m ∉ bad n) :
    wt win n m = 0 := by
  by_cases hp : IsPrimePow m
  · have hz : bump (m/n) = 0 := by_contra fun h => hb (mem_filter.mpr ⟨hm,hc,hp,h⟩)
    simp [wt,win,emb,hz]
  · simp [wt,vonMangoldt_eq_zero_iff.mpr hp]

lemma level_bd [NeZero n] (ψ : DirichletCharacter ℂ n) :
    ‖P ψ win n - P ψ.primitiveCharacter win n‖ ≤ L n + 4 := by
  rw [P,P,← sum_sub_distrib]
  rw [← sum_subset (show bad n ⊆ ix n from filter_subset ..) (by
    intro m hm hb
    by_cases hc : m.Coprime n
    · have he := changeLevel_eq_cast_of_dvd' ψ.primitiveCharacter ψ.conductor_dvd_level
        (Nat.isCoprime_iff_coprime.mpr hc)
      rw [ψ.changeLevel_primitiveCharacter] at he
      rw [show ψ (m:ZMod n) = ψ.primitiveCharacter (m:ZMod ψ.conductor) by exact_mod_cast he,sub_self]
    · simp [skip hm hc hb])]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (bad_sum (NeZero.pos n)))
  intro m hm
  have h0 : ψ (m:ZMod n) = 0 := ψ.map_nonunit fun h =>
    (mem_filter.mp hm).2.1 ((ZMod.isUnit_iff_coprime _ _).mp h)
  rw [h0,zero_mul,zero_sub,norm_neg,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.primitiveCharacter.norm_le_one _)).trans (norm_wt _ _)

lemma removed [NeZero n] :
    ‖(avg n (fun χ => P χ win n):ℂ) + R win n - ∑ m ∈ ix n, diag2 win n m‖ ≤
      (L n+4)*(2*L n) := by
  have he : R win n = (∑ m ∈ ix n, diag2 win n m) - ∑ m ∈ ix n, row win n m := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun m hm => ?_
    simp [row,diag2,wt]
    <;> ring
  rw [he,projection,← add_sub_assoc,add_sub_right_comm,add_sub_cancel_right,← sum_sub_distrib]
  rw [← sum_subset (show bad n ⊆ ix n from filter_subset ..) (by
    intro m hm hb
    by_cases hc : m.Coprime n
    · rw [proj,ite_eq_left hc,sub_self]
    · simp [proj,row,skip hm hc hb])]
  have hl : 0 ≤ L n := Real.log_nonneg (by exact_mod_cast NeZero.pos n)
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (bad_sum (NeZero.pos n)) (by positivity : 0 ≤ 2*L n)))
  rw [sum_mul]
  refine sum_le_sum fun m hm => ?_
  have hi := (mem_filter.mp hm).1
  rw [proj,ite_eq_right (mem_filter.mp hm).2.1,zero_sub,norm_neg,row]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_star,norm_star,← mul_add,two_mul]
  exact mul_le_mul (norm_wt _ _) (add_le_add (lwt hi) (lwt (refl_ix hi)))
    (by positivity) vonMangoldt_nonneg
end
end EffectiveLiu

open GoldbachR581 MeasureTheory Finset DirichletCharacter ArithmeticFunction
open scoped ContDiff Classical
noncomputable section
namespace EffectiveLiu
variable {n : ℕ}
lemma big (hn : 100000000 ≤ n) : (100000000:ℝ) ≤ n := by exact_mod_cast hn
lemma Wnorm (x : ℝ) : ‖win x‖ = bump x := by rw [win,emb,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bounds x).1]

-- Apply summation by parts to each increasing component separately.
lemma abel (hn : 100000000 ≤ n) {F : ℝ → ℝ} (hf : ContDiff ℝ 1 F)
    (hF : Monotone F) (hz : F 0 = 0) (hy : F n = L n) :
    |(∑ m ∈ Icc 0 n, F m * vonMangoldt m) - (∫ t in (0:ℝ)..n, F t) -
      L n * (Chebyshev.psi n - n)| ≤ L n * (r n * L n^2 / 24) := by
  have hn' := Nat.cast_nonneg (α := ℝ) n
  have hd := hf.differentiable one_ne_zero
  have hc := hf.continuous_deriv le_rfl
  have hp : IntervalIntegrable Chebyshev.psi volume 0 n :=
    Chebyshev.psi_mono.intervalIntegrable
  have hs : (∑ m ∈ Icc 0 n, F m * vonMangoldt m) =
      L n * Chebyshev.psi n - ∫ t in (0:ℝ)..n, deriv F t * Chebyshev.psi t := by
    have h := sum_mul_eq_sub_integral_mul (fun m => vonMangoldt m) hn'
      (f := F) (fun x _ => hd x) hc.integrableOn_Icc
    rw [intervalIntegral.integral_of_le hn']
    simpa only [hy, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] using h
  have hi : (∫ t in (0:ℝ)..n, F t) =
      L n * n - ∫ t in (0:ℝ)..n, deriv F t * t := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := F) (u' := deriv F) (v := fun x : ℝ => x) (v' := fun _ => (1 : ℝ))
      (a := 0) (b := n) (fun t _ => (hd t).hasDerivAt)
      (fun t _ => hasDerivAt_id' t) (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    simpa [hy] using h
  let C := r n * L n^2 / 24
  have hdint := hc.intervalIntegrable (μ := volume) 0 n
  have ht : IntervalIntegrable (fun x => deriv F x * x - deriv F x * Chebyshev.psi x) volume 0 n :=
    ((hc.mul continuous_id').intervalIntegrable _ _).sub (hp.continuousOn_mul hc.continuousOn)
  rw [hs,hi, show ∀ a b : ℝ, L n * Chebyshev.psi n - a - (L n * n - b) -
    L n * (Chebyshev.psi n - n) = b - a by intros; ring,
    ← intervalIntegral.integral_sub (f := fun t => deriv F t * t)
      ((hc.mul continuous_id').intervalIntegrable _ _) (hp.continuousOn_mul hc.continuousOn)]
  refine (intervalIntegral.abs_integral_le_integral_abs hn').trans ?_
  calc
    _ ≤ ∫ t in (0:ℝ)..n, deriv F t * C := by
      apply intervalIntegral.integral_mono_on hn' ht.abs ((hc.mul continuous_const).intervalIntegrable _ _)
      intro x hx
      have h : 0 ≤ deriv F x := hF.deriv_nonneg
      rw [← mul_sub, abs_mul, abs_of_nonneg h, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (pnt hn hx.1 hx.2) h
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_deriv_eq_sub
        (fun x _ => hd x) hdint, hy, hz, sub_zero]

def leftW (n : ℕ) (t : ℝ) := Real.smoothTransition (6*(t/n)-1)^2 * Real.log t
def cutW (n : ℕ) (t : ℝ) := 1 - Real.smoothTransition (5-6*(t/n))^2

lemma left_zero (hn : 100000000 ≤ n) {t : ℝ} (ht : t ≤ 1) : leftW n t = 0 := by
  have h : t / n ≤ (1:ℝ)/6 := (div_le_iff₀ (by linarith [big hn] : (0:ℝ) < n)).mpr (by linarith [big hn])
  simp [leftW,Real.smoothTransition.zero_of_nonpos (by linarith : 6*(t/n)-1 ≤ 0)]

lemma left_diff (hn : 100000000 ≤ n) : ContDiff ℝ 1 (leftW n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    exact left_zero hn (le_of_lt ht)
  · have h : ContDiff ℝ 1 (fun t : ℝ => Real.smoothTransition (6*(t/n)-1)) :=
      Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 1 (fun t : ℝ => 6*(t/n)-1))
    exact (h.pow 2).contDiffAt.mul (Real.contDiffAt_log.mpr hx)

lemma left_nn (hn : 100000000 ≤ n) (t : ℝ) : 0 ≤ leftW n t := by
  rcases le_total t 1 with h|h
  · exact (left_zero hn h).ge
  exact mul_nonneg (sq_nonneg _) (Real.log_nonneg h)

lemma left_mono (hn : 100000000 ≤ n) : Monotone (leftW n) := by
  intro x y hxy
  rcases le_total x 1 with hx|hx
  · rw [left_zero hn hx]; exact left_nn hn y
  apply mul_le_mul _ (Real.log_le_log (by linarith) hxy) (Real.log_nonneg hx) (sq_nonneg _)
  exact pow_le_pow_left₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.monotone (by gcongr)) 2

lemma cut_mono (n : ℕ) : Monotone (cutW n) := by
  intro x y hxy
  exact sub_le_sub_left (pow_le_pow_left₀ (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.monotone (by gcongr)) 2) _

lemma cut_nn (n : ℕ) (t : ℝ) : 0 ≤ cutW n t :=
  sub_nonneg.mpr (pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))

lemma cut_diff (n : ℕ) : ContDiff ℝ 1 (cutW n) := by
  have h : ContDiff ℝ 1 (fun t : ℝ => Real.smoothTransition (5-6*(t/n))) :=
    Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 1 (fun t : ℝ => 5-6*(t/n)))
  exact contDiff_const.sub (h.pow 2)

def fullW (n : ℕ) (t : ℝ) := Real.log t * sqw win (t/n)

lemma weight_abel (hn : 100000000 ≤ n) :
    |(∑ m ∈ Icc 0 n, fullW n m * vonMangoldt m) - (∫ t in (0:ℝ)..n, fullW n t)| ≤
      2 * L n * (r n * L n^2 / 24) := by
  have hn' : (n : ℝ) ≠ 0 := by linarith [big hn]
  have hz := left_zero hn (show (0:ℝ) ≤ 1 by norm_num)
  have hy : leftW n n = L n := by norm_num [leftW,L,div_self hn',Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 5)]
  have hy' : cutW n n = 1 := by
    rw [cutW,div_self hn',Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  have h1 := abel hn (left_diff hn) (left_mono hn) hz hy
  have h2 := abel hn ((left_diff hn).mul (cut_diff n))
    ((left_mono hn).mul (cut_mono n) (left_nn hn) (cut_nn n))
    (by simp [hz]) (by simp [hy,hy'])
  have e : fullW n = fun t => leftW n t - leftW n t * cutW n t := by
    funext t
    rw [fullW,sqw,Wnorm,bump,leftW,cutW]; ring
  rw [e]
  simp only [sub_mul,sum_sub_distrib]
  rw [intervalIntegral.integral_sub ((left_diff hn).continuous.intervalIntegrable _ _)
    (((left_diff hn).mul (cut_diff n)).continuous.intervalIntegrable _ _)]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

end EffectiveLiu
end

open GoldbachR581 MeasureTheory Finset DirichletCharacter ArithmeticFunction
open scoped ContDiff Classical
noncomputable section
namespace EffectiveLiu
variable {n : ℕ}
open Complex

lemma rescale (hn : 100000000 ≤ n) :
    (∫ t in (0:ℝ)..n, fullW n t) = (n:ℝ) * mt win n := by
  have hn' : (n:ℝ) ≠ 0 := by linarith [big hn]
  let F := fun u => L n * sqw win u + lw2 win u
  have h : fullW n = fun t => F (t/n) := by
    funext t
    by_cases ht : t = 0
    · subst t
      simp [F,fullW,sqw,Wnorm,bump,Real.smoothTransition.zero_of_nonpos (by norm_num : (-1:ℝ) ≤ 0),lw2]
    dsimp only [fullW,F,lw2,L]
    rw [Real.log_div ht hn']; ring
  have hs : ∀ u, F u ≠ 0 → u ∈ Set.Ioo (0:ℝ) 1 := by
    intro u hu
    apply (emb_nice nice).2.2
    apply subset_tsupport
    intro hz
    change win u = 0 at hz
    simp [F,lw2,sqw,hz] at hu
  have hi {f : ℝ → ℝ} (hf : Nice f) : IntegrableOn f (Set.Ioi 0) volume :=
    (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1).integrableOn
  have hw : Nice win := emb_nice nice
  rw [h,intervalIntegral.integral_comp_div F hn',zero_div,div_self hn',smul_eq_mul,
    intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Ioc 0 1) (f := F) (fun x hx => by_contra fun e => hx ⟨(hs x e).1,(hs x e).2.le⟩),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Ioi 0) (f := F) (fun x hx => by_contra fun e => hx (hs x e).1)]
  unfold F
  rw [integral_add ((hi (nice_sq hw)).const_mul _) (hi (nice_lw hw)),integral_const_mul]
  rfl

lemma diag_bd (hn : 100000000 ≤ n) :
    ‖(∑ m ∈ ix n, diag win n m) - (n:ℂ)*mt win n‖ ≤ 0.053 * n := by
  have hn' : (n:ℝ) ≠ 0 := by linarith [big hn]
  have he : (∑ m ∈ ix n, diag win n m) =
      ((∑ m ∈ Icc 0 n, fullW n m * vonMangoldt m : ℝ) : ℂ) := by
    rw [ofReal_sum]
    refine sum_subset_zero_on_sdiff (fun i hi => mem_Icc.mpr ⟨Nat.zero_le _,(memix hi).2⟩) ?_ ?_
    · intro i hi
      simp only [ix,mem_sdiff,mem_Icc] at hi
      rcases show i = 0 ∨ i = n by omega with rfl|rfl
      · simp
      · norm_num [fullW,sqw,Wnorm,bump,div_self hn']
    · intro m hm
      rw [EffectiveLiu.diag,fullW,ofReal_mul,ofReal_mul]; ring
  rw [he,← ofReal_natCast,← ofReal_mul,← ofReal_sub,norm_real,Real.norm_eq_abs,← rescale hn]
  apply (weight_abel hn).trans
  have hh := mul_le_mul_of_nonneg_left (budget hn).2.2 (show 0 ≤ r n by linarith [root_min hn])
  linarith [rsq n]

end EffectiveLiu
end

open GoldbachR581 MeasureTheory Finset DirichletCharacter ArithmeticFunction
open scoped ContDiff Classical
noncomputable section
namespace EffectiveLiu
variable {n : ℕ}
open Complex

lemma high_psi (hn : 100000000 ≤ n) :
    Chebyshev.psi n - Chebyshev.theta n ≤ 6.6 * r n := by
  have hn' := big hn
  have hp : (0:ℝ) < n := by linarith
  have hr := root_min hn
  have h6 : 20 ≤ (n:ℝ)^((6:ℝ)⁻¹) := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 20^6)
      (show (20:ℝ)^6 ≤ n by linarith) (by norm_num : (0:ℝ) ≤ ((↑(6:ℕ):ℝ)⁻¹))
    rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at h
    norm_num at h
    simpa only [one_div] using h
  have he : (n:ℝ)^((2:ℝ)⁻¹) = r n := by rw [r,Real.sqrt_eq_rpow,one_div]
  have h3 : (n:ℝ)^((3:ℝ)⁻¹) * 20 ≤ r n := by
    apply (mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (n:ℝ)^((3:ℝ)⁻¹))).trans
    rw [← Real.rpow_add hp,show (3:ℝ)⁻¹ + 6⁻¹ = (2:ℝ)⁻¹ by norm_num,he]
  have h5 : (n:ℝ)^((5:ℝ)⁻¹) ≤ (n:ℝ)^((3:ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have aux (x : ℝ) (hx : 0 ≤ x) : Chebyshev.psi x ≤ 6*x := by
    refine (Chebyshev.psi_le_const_mul_self hx).trans (mul_le_mul_of_nonneg_right ?_ hx)
    have h := Real.log_pow 2 2
    norm_num at h
    linarith [Real.log_two_lt_d9]
  apply (Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi n).trans
  rw [he]
  linarith [aux (r n) (by linarith),aux ((n:ℝ)^((3:ℝ)⁻¹)) (by positivity),
    aux ((n:ℝ)^((5:ℝ)⁻¹)) (by positivity)]

lemma ppc (hn : 100000000 ≤ n) :
    ‖(∑ m ∈ ix n, diag2 win n m) - ∑ m ∈ ix n, diag win n m‖ ≤ 0.0123 * n := by
  have hl : 0 ≤ L n := by linarith [log_min hn]
  have hr : 0 ≤ r n := by linarith [root_min hn]
  let S := (Ioc 0 n).filter fun m : ℕ => ¬ m.Prime
  have he : ∑ m ∈ S, vonMangoldt m ≤ 6.6 * r n := by
    have h := high_psi hn
    rwa [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at h
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ ix n, if ¬ m.Prime then vonMangoldt m * L n else 0 := by
      apply sum_le_sum
      intro m hm
      rw [dsq,EffectiveLiu.diag]
      by_cases h : m.Prime
      · simp [vonMangoldt_apply_prime h,h]
      rw [ite_eq_left h,← sub_mul,← mul_sub,← ofReal_sub,norm_mul,norm_mul,
        norm_real,norm_real,norm_real,Real.norm_of_nonneg vonMangoldt_nonneg,
        Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr vonMangoldt_le_log),sqw,
        Real.norm_of_nonneg (sq_nonneg _)]
      have hlog : Real.log m ≤ L n := Real.log_le_log (by exact_mod_cast (memix hm).1)
        (by exact_mod_cast (memix hm).2)
      apply (mul_le_of_le_one_right (mul_nonneg vonMangoldt_nonneg
        (neg_nonneg.mpr (sub_nonpos.mpr vonMangoldt_le_log)))
        (pow_le_one₀ (norm_nonneg _) (norm_win _) (n := 2))).trans
      exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ vonMangoldt m from vonMangoldt_nonneg])
        vonMangoldt_nonneg
    _ ≤ (∑ m ∈ S, vonMangoldt m) * L n := by
      rw [← sum_filter,← sum_mul]
      apply mul_le_mul_of_nonneg_right _ hl
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨h,hp⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨mem_Ioc.mpr (memix h),hp⟩
      · exact fun _ _ _ => vonMangoldt_nonneg
    _ ≤ 0.0123 * n := by
      have h := mul_le_mul he (budget hn).1 hl (by positivity)
      linarith [rsq n,Nat.cast_nonneg (α := ℝ) n]

end EffectiveLiu
end

namespace EffectiveLiu
noncomputable section
open Complex MeasureTheory GoldbachR581 DirichletCharacter Filter Topology ArithmeticFunction Finset
open scoped ContDiff Classical
variable {n : ℕ}
variable [NeZero n]
lemma sq_error {a b : ℂ} {D s u : ℝ} (hu : 100 ≤ u) (hs : 1 ≤ s) (hd : ‖a + (s:ℂ)*b‖ ≤ D) :
    u * |s^2 * ‖b‖^2 - ‖a‖^2| ≤ ‖a‖^2 + 1.01*u^2*D^2 := by
  have hp : 0 < s := by linarith
  have h₁ := (norm_add_le (-(a)) (a + (s:ℂ)*b)).trans (add_le_add le_rfl hd)
  have h₂ := (norm_sub_le (a+(s:ℂ)*b) ((s:ℂ)*b)).trans (add_le_add hd le_rfl)
  rw [neg_add_cancel_left,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hp,norm_neg] at h₁
  rw [add_sub_cancel_right,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hp] at h₂
  have h₃ : |s*‖b‖ - ‖a‖| ≤ D := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← mul_pow, sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ s*‖b‖+‖a‖ by positivity)]
  have hD := (norm_nonneg _).trans hd
  calc
    _ ≤ u * ((‖a‖+D+‖a‖) * D) := by
      have : 0 ≤ u := by linarith
      gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (‖a‖-u*D),mul_nonneg (show 0 ≤ 0.01*u^2-u by nlinarith) (sq_nonneg D)]

lemma avg_error (f g : DirichletCharacter ℂ n → ℂ) {A u : ℝ} (hu : 100 ≤ u) (hr : 1 ≤ r n)
    (hd : ∀ χ ∈ odds n, ‖f χ + (r n:ℂ)*g χ‖ ≤ A) :
    u * |(n:ℝ)*avg n g - avg n f| ≤ avg n f + 2.02*u^2*A^2 := by
  have ht : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos n)
  have hc : ((odds n).card:ℝ) ≤ n.totient := by
    have hall := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ n
    rw [Nat.card_eq_fintype_card] at hall
    exact_mod_cast ((card_le_univ (odds n)).trans_eq hall)
  let e := fun χ => (n:ℝ)*‖g χ‖^2 - ‖f χ‖^2
  have he : (n:ℝ)*avg n g - avg n f = 2/(n.totient:ℝ)*∑ χ ∈ odds n, e χ := by
    unfold avg e
    rw [sum_sub_distrib,← mul_sum]; ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2/(n.totient:ℝ)),mul_left_comm]
  have hh : u * |∑ χ ∈ odds n, e χ| ≤
      ∑ χ ∈ odds n, (‖f χ‖^2 + 1.01*u^2*A^2) := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by linarith : 0 ≤ u)).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro χ hχ
    simpa only [rsq] using sq_error hu hr (hd χ hχ)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2/(n.totient:ℝ))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_add]
  apply add_le_add le_rfl
  calc
    _ ≤ 2/(n.totient:ℝ)*(n.totient*(1.01*u^2*A^2)) := by gcongr
    _ = _ := by field_simp; ring

end
end EffectiveLiu

namespace EffectiveLiu
noncomputable section
open Complex MeasureTheory GoldbachR581 DirichletCharacter Filter Topology ArithmeticFunction Finset
open scoped ContDiff Classical
variable {n : ℕ}
lemma nonneg_wt (n m : ℕ) : 0 ≤ (wt win n m).re ∧ (wt win n m).im = 0 := by
  simp only [wt, win, emb, ← ofReal_mul, ofReal_re, ofReal_im]
  exact ⟨mul_nonneg vonMangoldt_nonneg (bounds _).1,trivial⟩

lemma mean [NeZero n] (hn : 100000000 ≤ n) :
    avg n (fun χ => P χ win n) ≤ 1.01 * n * L n := by
  have hl : 0 ≤ L n := by linarith [log_min hn]
  rw [← Complex.ofReal_re (avg _ _),projection,Complex.re_sum]
  calc
    _ ≤ ∑ m ∈ ix n, vonMangoldt m * L n := by
      refine sum_le_sum fun m hm => ?_
      rw [proj]
      split
      · rw [row,sub_re]
        refine (sub_le_self _ ?_).trans ((re_le_norm _).trans ?_)
        · rw [Complex.star_def,mul_re,conj_re,(nonneg_wt n m).2,zero_mul,sub_zero]
          exact mul_nonneg (nonneg_wt _ _).1 (nonneg_wt _ _).1
        · rw [norm_mul,norm_star]
          exact mul_le_mul (norm_wt _ _) (lwt hm) (norm_nonneg _) vonMangoldt_nonneg
      · rw [zero_re]; exact mul_nonneg vonMangoldt_nonneg hl
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ hl
      apply le_trans _ (psi_upper hn)
      rw [psi_eq,Nat.floor_natCast]
      exact sum_le_sum_of_subset_of_nonneg (fun m hm => mem_Icc.mpr (memix hm))
        (fun _ _ _ => vonMangoldt_nonneg)
end
end EffectiveLiu

namespace EffectiveLiu
noncomputable section
open Complex MeasureTheory GoldbachR581 DirichletCharacter Filter Topology ArithmeticFunction Finset
open scoped ContDiff Classical
variable {n : ℕ}
lemma transfer [NeZero n] (hn : 100000000 ≤ n) :
    ‖(n:ℂ)*(avg n (Y win n):ℂ) - (avg n (fun χ => P χ win n):ℂ)‖ ≤ 0.034*n := by
  have hl := log_min hn
  have hr := root_min hn
  have hd (χ : DirichletCharacter ℂ n) (hχ : χ ∈ odds n) :
      ‖P χ win n + (r n:ℂ)*Y win n χ‖ ≤ 1.45*L n := by
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hne : χ.conductor ≠ 1 := by
      intro hc
      have he := χ.eq_one_iff_conductor_eq_one.mpr hc
      have ho : χ.Odd := (mem_filter.mp hχ).2
      exact (DirichletCharacter.not_even_and_odd χ) ⟨he.symm ▸ DirichletCharacter.even_one,ho⟩
    have he := explicit_bd hn χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hne
    have aux (u v w : ℂ) : ‖u+w‖ ≤ ‖u-v‖+‖v+w‖ := by
      simpa only [← add_assoc,sub_add_cancel] using norm_add_le (u-v) (v+w)
    refine (aux _ (P χ.primitiveCharacter win n) _).trans ((add_le_add (level_bd χ) he).trans ?_)
    linarith
  have hh := avg_error (fun χ => P χ win n) (Y win n) (u := 60 * L n)
    (by linarith) (by linarith) hd
  rw [← ofReal_natCast,← ofReal_mul,← ofReal_sub,norm_real,Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 60 * L n)
  refine hh.trans ((add_le_add (mean hn) le_rfl).trans ?_)
  have hl' : 0 ≤ L n := by linarith
  have h1 : L n^3 ≤ 0.0000634 * n := by
    linarith [(budget hn).2.2,rsq n,mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ r n)]
  linarith only [mul_le_mul_of_nonneg_right h1 hl',mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hl']
end
end EffectiveLiu

namespace EffectiveLiu
noncomputable section
open Complex MeasureTheory GoldbachR581 DirichletCharacter Filter Topology ArithmeticFunction Finset
open scoped ContDiff Classical
variable {n : ℕ}
lemma bridge [NeZero n] (hn : 100000000 ≤ n) :
    ‖(avg n (Y win n):ℂ) - mt win n + R win n/(n:ℂ)‖ ≤ 1/10 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp' : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  apply le_of_mul_le_mul_left _ hp
  rw [← show ‖(n:ℂ)‖ = (n:ℝ) from Complex.norm_natCast n,← norm_mul,mul_add,
    mul_div_cancel₀ _ hp',mul_sub,Complex.norm_natCast]
  refine (combine (transfer hn) removed (ppc hn) (diag_bd hn)).trans ?_
  have h : L n^2 ≤ 0.00000343 * n := by
    have hr := root_min hn
    linarith [(budget hn).2.1,rsq n,mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ r n)]
  nlinarith [log_min hn]
end
end EffectiveLiu

open EffectiveLiu

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.LiuLinkGbridge : (by
  classical
  exact
    let cutoff : ℕ := 100000000
    let w := fun u : ℝ => Real.smoothTransition (6*u-1)*Real.smoothTransition (5-6*u)
    let W := fun u : ℝ => (w u:ℂ)
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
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
    let Bridge := ∀ (n : ℕ) [NeZero n], cutoff ≤ n → Even n →
      ‖(K W 1 n:ℂ)-main W 1 n+R W n n/(n:ℂ)‖ ≤ (1:ℝ)/10
    Bridge) := by
  intro cutoff w W V R₀ f term K main Bridge n inst hn _
  have hk : K W 1 n = avg n (Y W n) := by
    dsimp only [K,avg,odds]
    rw [Finset.sum_filter]
    refine congrArg (fun x : ℝ => 2/(n.totient:ℝ)*x) (Finset.sum_congr rfl fun χ _ => ?_)
    have hy : (∑' γ : ℝ, term W 1 n χ γ) = Y W n χ := by
      have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      unfold Y Z
      refine tsum_congr fun t => ?_
      simp only [term,one_mul]
      exact (term_eq (W := W) χ.primitiveCharacter n t).symm
    rw [hy]
  have hm : main W 1 n = mt W n := by simp only [main,one_mul]; rfl
  rw [hk,hm]
  exact EffectiveLiu.bridge hn
