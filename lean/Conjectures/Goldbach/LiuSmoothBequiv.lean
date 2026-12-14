import Mathlib
import Conjectures.Goldbach.LiuSmoothArecover
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.LiuSmoothBabs
namespace Conjectures.Goldbach.LiuSmoothBequivBridgeAux
open GoldbachR581 Complex Filter Topology MeasureTheory DirichletCharacter ArithmeticFunction
open Conjectures.Goldbach.LiuSmoothBabs_aux
open scoped ContDiff
noncomputable section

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

lemma log_comp (hw : Nice w) : HasCompactSupport (fun t => w (Real.exp t)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hw.2.1.isCompact.image_of_continuousOn (Real.continuousOn_log.mono fun x hx =>
      show x ≠ 0 from (hw.2.2 hx).1.ne')) ?_
  intro t ht
  exact ⟨Real.exp t,subset_tsupport w ht,Real.log_exp t⟩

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

lemma explicit_real (hg : RH) (hw : Nice w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q),
      ψ.IsPrimitive → ‖P ψ (emb w) n + (r n:ℂ)*Z ψ (emb w) n -
        (if q = 1 then (n:ℂ)*mass w else 0)‖ ≤ C := by
  classical
  let F := fun t => w (Real.exp t)
  let C := ∫ t, ‖F t‖
  have hc : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  obtain ⟨a,ha⟩ := (log_comp hw).isCompact.bddBelow
  obtain ⟨b,hb⟩ := (log_comp hw).isCompact.bddAbove
  refine ⟨C*2,by positivity,?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (Real.log 2-a)),eventually_gt_atTop 0] with n hn hn0
  intro q _ ψ hp
  have hn' : 0 < (n:ℝ) := by positivity
  change Real.log 2-a ≤ Real.log n at hn
  have hsub : tsupport (lw w n) ⊆ Set.Icc (a+Real.log n) (b+Real.log n) := by
    refine isClosed_Icc.closure_subset_iff.mpr ?_
    intro x hx
    have ht : x-Real.log n ∈ tsupport F := by
      refine subset_tsupport F ?_
      change w (Real.exp (x-Real.log n)) ≠ 0
      rw [← lw_shift w hn',sub_add_cancel]
      exact hx
    exact ⟨by linarith [show a ≤ x-Real.log n from ha ht],
      by linarith [show x-Real.log n ≤ b from hb ht]⟩
  have hsm : ContDiff ℝ ∞ (lw w n) := hw.1.comp (Real.contDiff_exp.div_const _)
  have eq := mangoldtSum_eq_full_zero_sums hp hsm hsub (by linarith [Real.log_two_gt_d9])
  rw [finite_eq ψ hw hn',lap_one w hn',spec ψ hg hp w hn'] at eq
  rw [eq,sub_add_cancel,sub_right_comm,sub_self,zero_sub,norm_neg]
  have hint := hsm.continuous.integrable_of_hasCompactSupport (μ := volume)
    (isCompact_Icc.of_isClosed_subset isClosed_closure hsub)
  have hlow : Function.support (lw w n) ⊆ Set.Ici (Real.log 2) :=
    fun x hx => le_trans (by linarith : Real.log 2 ≤ a+Real.log n) (hsub (subset_tsupport _ hx)).1
  have hm : (∫ t, ‖lw w n t‖) = C := by
    rw [← integral_add_right_eq_self (fun t => ‖lw w n t‖) (Real.log n)]
    simp only [lw_shift w hn']
    rfl
  have bd (k : ℕ) : ‖laplaceTransform (lw w n) (dirichletTrivialZero ψ k)‖ ≤ C*(1/2:ℝ)^k := by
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

end
end Conjectures.Goldbach.LiuSmoothBequivBridgeAux

namespace Conjectures.Goldbach.LiuSmoothBequivBridgeAux
open GoldbachR581 Complex Filter Topology MeasureTheory DirichletCharacter ArithmeticFunction
open Conjectures.Goldbach.LiuSmoothBabs_aux
open scoped ContDiff
noncomputable section

variable {W : ℝ → ℂ} {w : ℝ → ℝ} {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma nice_of {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F}
    (h : Nice f) (hg : ContDiff ℝ ∞ g) (hz : ∀ x, f x = 0 → g x = 0) : Nice g := by
  have hs : Function.support g ⊆ Function.support f :=
    fun x hx he => hx (hz x he)
  exact ⟨hg,h.2.1.mono hs,(closure_mono hs).trans h.2.2⟩

lemma emb_nice (h : Nice w) : Nice (emb w) :=
  nice_of h (Complex.ofRealCLM.contDiff.comp h.1) (fun x hx => by simp [emb,hx])

lemma sumzt (h : Nice W) (n : ℕ) : Summable (zt χ W n) := by
  have hs := (summable_mellin χ h.1 h.2.1 (fun x hx => (h.2.2 hx).1)).comp_injective line_inj
  exact Summable.of_norm (hs.congr fun t => by
    simp only [Function.comp_apply,zt,ph,norm_mul,norm_exp_ofReal_mul_I,mul_one])

lemma znorm (h : Nice W) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Z χ W n‖ ≤ C := by
  have hs := (summable_mellin χ h.1 h.2.1 (fun x hx => (h.2.2 hx).1)).comp_injective line_inj
  refine ⟨∑' t, ‖dirichletCriticalZeroTerm χ (mellin W) (line t)‖,tsum_nonneg fun _ => norm_nonneg _,?_⟩
  intro n
  apply (norm_tsum_le_tsum_norm (sumzt χ h n).norm).trans
  exact le_of_eq (tsum_congr fun t => by simp only [Function.comp_apply,zt,ph,norm_mul,norm_exp_ofReal_mul_I,mul_one])

lemma zsplit (h : Nice W) (n : ℕ) :
    Z χ W n = Z χ (emb (re ∘ W)) n + Z χ (emb (im ∘ W)) n * I := by
  have hr : Nice (re ∘ W) := nice_of h (reCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  have hi : Nice (im ∘ W) := nice_of h (imCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  have aux (w : ℝ → ℝ) (hw : Nice w) (z : ℂ) :
      mellin (emb w) z = laplaceTransform (fun t => w (Real.exp t)) z := by
    have he := emb_nice hw
    rw [split_mellin he.1.continuous he.2.1 (fun _ hx => (he.2.2 hx).1)]
    simp [emb,laplaceTransform]
  unfold Z
  rw [← tsum_mul_right, ← (sumzt χ (emb_nice hr) n).tsum_add ((sumzt χ (emb_nice hi) n).mul_right I)]
  apply tsum_congr
  intro t
  unfold zt dirichletCriticalZeroTerm
  rw [aux _ hr,aux _ hi,split_mellin h.1.continuous h.2.1 (fun _ hx => (h.2.2 hx).1)]
  simp only [Function.comp_apply]
  split_ifs <;> ring

lemma psplit (W : ℝ → ℂ) (n : ℕ) :
    P χ W n = P χ (emb (re ∘ W)) n + P χ (emb (im ∘ W)) n * I := by
  unfold P
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [wt,emb,Function.comp_apply]
  linear_combination χ (m:ZMod q) * (vonMangoldt m:ℂ) * (re_add_im (W (m/n))).symm

lemma explicit_complex (hg : RH) (h : Nice W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q),
      ψ.IsPrimitive → q ≠ 1 → ‖P ψ W n + (r n:ℂ)*Z ψ W n‖ ≤ C := by
  have hr : Nice (re ∘ W) := nice_of h (reCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  have hi : Nice (im ∘ W) := nice_of h (imCLM.contDiff.comp h.1) (fun x hx => by simp [hx])
  obtain ⟨A,ha,hA⟩ := explicit_real hg hr
  obtain ⟨B,hb,hB⟩ := explicit_real hg hi
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hA,hB] with n hn hm
  intro q _ ψ hp hq
  have a := hn q ψ hp
  have b := hm q ψ hp
  rw [ite_eq_right hq,sub_zero] at a b
  rw [psplit ψ W,zsplit ψ h,show ∀ a b c d e : ℂ,
    a+b*I+e*(c+d*I) = (a+e*c)+(b+e*d)*I from fun _ _ _ _ _ => by ring]
  exact (norm_add_le _ _).trans (add_le_add a (by rw [norm_mul,norm_I,mul_one];exact b))

lemma mass_bd (hg : RH) (h : Nice w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ‖(∑ m ∈ ix n, (vonMangoldt m:ℂ)*(w (m/n):ℂ)) - (n:ℂ)*mass w‖ ≤ C*r n := by
  obtain ⟨A,ha,hA⟩ := explicit_real hg h
  obtain ⟨B,hb,hB⟩ := znorm (1 : DirichletCharacter ℂ 1) (emb_nice h)
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hA,eventually_ge_atTop 1] with n hn h1
  have a := hn 1 1 isPrimitive_one_level_one
  have hpr : P (1 : DirichletCharacter ℂ 1) (emb w) n =
      ∑ m ∈ ix n, (vonMangoldt m:ℂ)*(w (m/n):ℂ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Subsingleton.elim (m : ZMod 1) 1,map_one,one_mul]; rfl
  have hnr : 1 ≤ r n := Real.one_le_sqrt.mpr (by exact_mod_cast h1)
  rw [ite_eq_left rfl,add_sub_right_comm] at a
  rw [← hpr,add_mul]
  have hd (u v : ℂ) : ‖u‖ ≤ ‖u+v‖ + ‖v‖ := by simpa using norm_sub_le (u+v) v
  refine (hd _ ((r n:ℂ)*Z (1 : DirichletCharacter ℂ 1) (emb w) n)).trans
    (add_le_add (a.trans (le_mul_of_one_le_right ha hnr)) ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < r n),mul_comm]
  exact mul_le_mul_of_nonneg_right (hB n) (by linarith)

end
end Conjectures.Goldbach.LiuSmoothBequivBridgeAux

namespace Conjectures.Goldbach.LiuSmoothBequivBridgeAux
open GoldbachR581 Complex Filter Topology MeasureTheory DirichletCharacter ArithmeticFunction
open Conjectures.Goldbach.LiuSmoothBabs_aux
open scoped ContDiff
noncomputable section

open Finset
variable {W : ℝ → ℂ} {n m : ℕ} {B : ℝ}

lemma llarge : ∀ᶠ n : ℕ in atTop, 1 ≤ L n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
lemma rlarge (hn : 1 ≤ n) : 1 ≤ r n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
lemma rsq (n : ℕ) : r n ^ 2 = (n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
lemma memix (h : m ∈ ix n) : 1 ≤ m ∧ m ≤ n :=
  ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans (Nat.sub_le ..)⟩
lemma vlog (hm : m ∈ ix n) : ‖(vonMangoldt m:ℂ)‖ ≤ L n := by
  rw [norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
  have h := memix hm
  exact (vonMangoldt_le_log).trans (Real.log_le_log (by exact_mod_cast h.1) (by exact_mod_cast h.2))
lemma wbound (hb : ∀ t, ‖W t‖ ≤ B) (hm : m ∈ ix n) : ‖wt W n m‖ ≤ L n * B := by
  rw [wt,norm_mul]
  exact mul_le_mul (vlog hm) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (vlog hm))

-- Counting by the prime base and exponent, as in LiLiuPrimePowerRemoval.
lemma sparse {s t : Finset ℕ} (hn : 0 < n)
    (h : ∀ m ∈ s, m ≤ n ∧ IsPrimePow m ∧ m.minFac ∈ t) :
    (s.card:ℝ) ≤ t.card * (2*L n) := by
  have he (m : ℕ) (hm : m ∈ s) : (m.minFac,m.factorization m.minFac) ∈
      t ×ˢ Icc 1 (Nat.log 2 n) := by
    obtain ⟨hmn,hp,ht⟩ := h m hm
    refine mem_product.mpr ⟨ht,mem_Icc.mpr ⟨Nat.pos_of_ne_zero ?_,?_⟩⟩
    · intro hh
      have := hp.minFac_pow_factorization_eq
      change m.factorization m.minFac = 0 at hh
      rw [hh,pow_zero] at this
      exact hp.ne_one this.symm
    · apply Nat.le_log_of_pow_le (by decide)
      exact (Nat.pow_le_pow_left (Nat.minFac_prime hp.ne_one).two_le _).trans
        (hp.minFac_pow_factorization_eq.le.trans hmn)
  have hi : Set.InjOn (fun m : ℕ => (m.minFac,m.factorization m.minFac)) s := by
    intro x hx y hy e
    exact (h x hx).2.1.minFac_pow_factorization_eq.symm.trans
      ((congrArg (fun a : ℕ × ℕ => a.1 ^ a.2) e).trans (h y hy).2.1.minFac_pow_factorization_eq)
  have hc := card_le_card_of_injOn _ he hi
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hh : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hl := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at hl
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold L
  nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]

def bad (n : ℕ) := (ix n).filter fun m => IsPrimePow m ∧ ¬Nat.Coprime m n
def higher (n : ℕ) := (ix n).filter fun m => IsPrimePow m ∧ ¬m.Prime

lemma bad_card (hn : 0 < n) : ((bad n).card:ℝ) ≤ 4*L n^2 := by
  have hsum : ∑ p ∈ n.primeFactors, Real.log p ≤ Real.log n := by
    rw [← Real.log_prod]
    · apply Real.log_le_log
      · exact prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      · rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    · intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hb : (n.primeFactors.card:ℝ) ≤ 2*L n := by
    have h := sum_le_sum (s := n.primeFactors) (f := fun _ => (1/2:ℝ))
      (g := fun p : ℕ => Real.log p) fun p hp =>
      le_trans (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2)
        (Real.log_le_log (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le))
    rw [sum_const,nsmul_eq_mul] at h
    unfold L; linarith
  refine (sparse (t := n.primeFactors) hn ?_).trans ?_
  · intro m hm
    obtain ⟨hix,hp,hc⟩ := mem_filter.mp hm
    have hpr := Nat.minFac_prime hp.ne_one
    refine ⟨(memix hix).2,hp,Nat.mem_primeFactors.mpr ⟨hpr,?_,hn.ne'⟩⟩
    by_contra hd
    apply hc
    rw [← hp.minFac_pow_factorization_eq]
    exact Nat.Coprime.pow_left _ (hpr.coprime_iff_not_dvd.mpr hd)
  · nlinarith [Nat.cast_nonneg (α := ℝ) n.primeFactors.card]

lemma high_card (hn : 0 < n) : ((higher n).card:ℝ) ≤ r n * (2*L n) := by
  refine (sparse (t := Icc 1 (Nat.sqrt n)) hn ?_).trans ?_
  · intro m hm
    obtain ⟨hix,hp,hc⟩ := mem_filter.mp hm
    have hpr := Nat.minFac_prime hp.ne_one
    have hm' := (memix hix).2
    refine ⟨hm',hp,mem_Icc.mpr ⟨hpr.one_le,Nat.le_sqrt.mpr ?_⟩⟩
    have he := hp.minFac_pow_factorization_eq
    have hk : 2 ≤ m.factorization m.minFac := by
      by_contra! hh
      interval_cases m.factorization m.minFac
      · simp_all [hp.ne_one.symm]
      · rw [pow_one] at he; exact hc (he ▸ hpr)
    rw [← sq]
    exact (pow_le_pow_right₀ hpr.one_le hk).trans (he.le.trans hm')
  · rw [Nat.card_Icc,Nat.add_sub_cancel]
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    refine mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) (mul_nonneg (by norm_num) (Real.log_nonneg hn'))
    rw [sq]
    exact_mod_cast Nat.le_sqrt.mp (le_refl (Nat.sqrt n))

lemma sparse_bd {f : ℕ → ℂ} {s : Finset ℕ} {A : ℝ} (h : s ⊆ ix n)
    (he : ∀ m ∈ ix n, m ∉ s → f m = 0) (hb : ∀ m ∈ ix n, ‖f m‖ ≤ A) :
    ‖∑ m ∈ ix n, f m‖ ≤ s.card * A := by
  rw [← sum_subset h he]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun m hm => hb m (h hm)).trans_eq (by simp))

lemma level_bd (hb : ∀ t, ‖W t‖ ≤ B) (hn : 0 < n) [NeZero n] (ψ : DirichletCharacter ℂ n) :
    ‖P ψ W n - P ψ.primitiveCharacter W n‖ ≤ (4*L n^2)*(2*(L n*B)) := by
  have hB := (norm_nonneg _).trans (hb 0)
  have hl : 0 ≤ L n := Real.log_nonneg (by exact_mod_cast hn)
  rw [P,P,← sum_sub_distrib]
  refine le_trans (sparse_bd (s := bad n) (filter_subset ..) ?_ ?_)
    (mul_le_mul_of_nonneg_right (bad_card hn) (by positivity))
  · intro m hm h
    by_cases hp : IsPrimePow m
    · have hc : Nat.Coprime m n := by_contra fun h' => h (mem_filter.mpr ⟨hm,hp,h'⟩)
      have he := changeLevel_eq_cast_of_dvd' ψ.primitiveCharacter ψ.conductor_dvd_level
        (Nat.isCoprime_iff_coprime.mpr hc)
      rw [ψ.changeLevel_primitiveCharacter] at he
      rw [show ψ (m:ZMod n) = ψ.primitiveCharacter (m:ZMod ψ.conductor) by exact_mod_cast he,sub_self]
    · simp [wt,vonMangoldt_eq_zero_iff.mpr hp]
  · intro m hm
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,two_mul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans (wbound hb hm))
      ((mul_le_of_le_one_left (norm_nonneg _) (ψ.primitiveCharacter.norm_le_one _)).trans (wbound hb hm))

end
end Conjectures.Goldbach.LiuSmoothBequivBridgeAux

namespace Conjectures.Goldbach.LiuSmoothBequivBridgeAux
open GoldbachR581 Complex Filter Topology MeasureTheory DirichletCharacter ArithmeticFunction
open Conjectures.Goldbach.LiuSmoothBabs_aux
open scoped ContDiff
noncomputable section
open Finset
-- Orthogonality from LiLiuOddCharacterProjection, extended below to arbitrary complex weights.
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
    · rw [if_pos hx, if_pos ⟨hm, hx⟩]
    · rw [if_neg hx, if_neg (fun h => hx h.2)]
  · have e : ∀ χ : DirichletCharacter ℂ N, χ x * (starRingEnd ℂ) (χ m) = 0 := by
      intro χ
      simp [MulChar.map_nonunit χ hm]
    rw [Finset.sum_congr rfl (fun χ _ => e χ), Finset.sum_const_zero, if_neg (fun h => hm h.1)]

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

lemma row_le (hb : ∀ t, ‖W t‖ ≤ B) (hm : m ∈ ix n) :
    ‖row W n m‖ ≤ 2*(L n*B)^2 := by
  unfold row
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_star,norm_star,two_mul,sq]
  have h := wbound hb hm
  exact add_le_add (mul_self_le_mul_self (norm_nonneg _) h)
    (mul_le_mul h (wbound hb (refl_ix hm)) (norm_nonneg _) ((norm_nonneg _).trans h))

lemma avgP_le (hb : ∀ t, ‖W t‖ ≤ B) (n : ℕ) [NeZero n] :
    avg n (fun χ => P χ W n) ≤ (n:ℝ)*(2*(L n*B)^2) := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,projection]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 2*(L n*B)^2) ?_).trans ?_)
  · intro m hm
    unfold proj
    split
    · exact row_le hb hm
    · rw [norm_zero]; positivity
  · rw [sum_const,nsmul_eq_mul]
    have h : (ix n).card ≤ n := by unfold ix; rw [Nat.card_Icc];omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

end
end Conjectures.Goldbach.LiuSmoothBequivBridgeAux

namespace Conjectures.Goldbach.LiuSmoothBequivBridgeAux
open GoldbachR581 Complex Filter Topology MeasureTheory DirichletCharacter ArithmeticFunction
open Conjectures.Goldbach.LiuSmoothBabs_aux
open scoped ContDiff
noncomputable section
open Finset
open scoped Classical
variable {n : ℕ} [NeZero n] {W : ℝ → ℂ} {B : ℝ}

def Y (W : ℝ → ℂ) (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) : ℂ :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  Z χ.primitiveCharacter W n

lemma sq_error {a b : ℂ} {D s : ℝ} (hs : 1 ≤ s) (hd : ‖a + (s:ℂ)*b‖ ≤ D) :
    s * |s^2 * ‖b‖^2 - ‖a‖^2| ≤ ‖a‖^2 + 2*s^2*D^2 := by
  have hp : 0 < s := by linarith
  have h₁ := (norm_add_le (-(a)) (a + (s:ℂ)*b)).trans (add_le_add le_rfl hd)
  have h₂ := (norm_sub_le (a+(s:ℂ)*b) ((s:ℂ)*b)).trans (add_le_add hd le_rfl)
  rw [neg_add_cancel_left,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hp,norm_neg] at h₁
  rw [add_sub_cancel_right,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hp] at h₂
  have h₃ : |s*‖b‖ - ‖a‖| ≤ D := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← mul_pow, sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ s*‖b‖+‖a‖ by positivity)]
  have hD := (norm_nonneg _).trans hd
  calc
    _ ≤ s * ((‖a‖+D+‖a‖) * D) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (‖a‖-s*D),mul_nonneg (show 0 ≤ s^2-s by nlinarith) (sq_nonneg D)]

lemma avg_error (f g : DirichletCharacter ℂ n → ℂ) {A : ℝ} (hr : 1 ≤ r n)
    (hd : ∀ χ ∈ odds n, ‖f χ + (r n:ℂ)*g χ‖ ≤ A) :
    r n * |(n:ℝ)*avg n g - avg n f| ≤ avg n f + 4*n*A^2 := by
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
  have hh : r n * |∑ χ ∈ odds n, e χ| ≤
      ∑ χ ∈ odds n, (‖f χ‖^2 + 2*n*A^2) := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by linarith : 0 ≤ r n)).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro χ hχ
    simpa only [rsq] using sq_error hr (hd χ hχ)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2/(n.totient:ℝ))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_add]
  apply add_le_add le_rfl
  calc
    _ ≤ 2/(n.totient:ℝ)*(n.totient*(2*n*A^2)) := by gcongr
    _ = _ := by field_simp; ring

lemma transfer (hg : RH) (h : Nice W) (hb : ∀ t, ‖W t‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ‖(n:ℂ)*(avg n (Y W n):ℂ) - (avg n (fun χ => P χ W n):ℂ)‖ ≤ C*r n*L n^6 := by
  obtain ⟨A,ha,hA⟩ := explicit_complex hg h
  have hB := (norm_nonneg _).trans (hb 0)
  let D := A+8*B
  refine ⟨2*B^2+4*D^2,by positivity,?_⟩
  filter_upwards [hA,llarge,eventually_ge_atTop 1] with n hn hl hn1
  intro inst
  have hr := rlarge hn1
  have hd (χ : DirichletCharacter ℂ n) (hχ : χ ∈ odds n) :
      ‖P χ W n + (r n:ℂ)*Y W n χ‖ ≤ D*L n^3 := by
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hne : χ.conductor ≠ 1 := by
      intro hc
      have he := χ.eq_one_iff_conductor_eq_one.mpr hc
      have ho : χ.Odd := (mem_filter.mp hχ).2
      exact (DirichletCharacter.not_even_and_odd χ) ⟨he.symm ▸ DirichletCharacter.even_one,ho⟩
    have he := hn _ _ χ.primitiveCharacter_isPrimitive hne
    have hlev := level_bd hb hn1 χ
    have aux (u v w : ℂ) : ‖u+w‖ ≤ ‖u-v‖+‖v+w‖ := by
      simpa only [← add_assoc,sub_add_cancel] using norm_add_le (u-v) (v+w)
    refine (aux _ (P χ.primitiveCharacter W n) _).trans ((add_le_add hlev he).trans ?_)
    unfold D
    linarith [le_mul_of_one_le_right ha (one_le_pow₀ hl (n := 3))]
  have hh := avg_error (fun χ => P χ W n) (Y W n) hr hd
  rw [← ofReal_natCast,← ofReal_mul,← ofReal_sub,norm_real,Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < r n)
  refine hh.trans ((add_le_add (avgP_le hb n) le_rfl).trans ?_)
  have h₁ := pow_le_pow_right₀ hl (by decide : 2 ≤ 6)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (n:ℝ)*2*B^2)
  rw [show r n * ((2*B^2+4*D^2)*r n*L n^6) = (2*B^2+4*D^2)*r n^2*L n^6 by ring, rsq]
  linarith

end
end Conjectures.Goldbach.LiuSmoothBequivBridgeAux

namespace Conjectures.Goldbach.LiuSmoothBequivBridgeAux
open GoldbachR581 Complex Filter Topology MeasureTheory DirichletCharacter ArithmeticFunction
open Conjectures.Goldbach.LiuSmoothBabs_aux
open scoped ContDiff
noncomputable section
open Finset
open scoped Classical
variable {W : ℝ → ℂ} {B : ℝ} {n : ℕ}

def R (W : ℝ → ℂ) (n : ℕ) :=
  ∑ m ∈ ix n, (vonMangoldt m:ℂ)*vonMangoldt (n-m)*W (m/n)*star (W ((n-m:ℕ)/n))
def sqw (W : ℝ → ℂ) (x : ℝ) := ‖W x‖^2
def lw2 (W : ℝ → ℂ) (x : ℝ) := sqw W x * Real.log x
def mt (W : ℝ → ℂ) (n : ℕ) := L n * mass (sqw W) + mass (lw2 W)
def diag (W : ℝ → ℂ) (n m : ℕ) :=
  (vonMangoldt m:ℂ)*(Real.log m:ℂ)*(sqw W (m/n):ℂ)
def diag2 (W : ℝ → ℂ) (n m : ℕ) := wt W n m * star (wt W n m)

lemma removed (hb : ∀ t, ‖W t‖ ≤ B) (hn : 0 < n) [NeZero n] :
    ‖(avg n (fun χ => P χ W n):ℂ) + R W n - ∑ m ∈ ix n, diag2 W n m‖ ≤
      (4*L n^2)*(2*(L n*B)^2) := by
  have he : R W n = (∑ m ∈ ix n, diag2 W n m) - ∑ m ∈ ix n, row W n m := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun m hm => ?_
    simp [row,diag2,wt]
    <;> ring
  rw [he,projection,← add_sub_assoc,add_sub_right_comm,add_sub_cancel_right,← sum_sub_distrib]
  refine le_trans (sparse_bd (s := bad n) (filter_subset ..) ?_ ?_)
    (mul_le_mul_of_nonneg_right (bad_card hn) (by positivity))
  · intro m hm he
    by_cases hc : Nat.Coprime m n
    · rw [proj,ite_eq_left hc,sub_self]
    have hp : ¬IsPrimePow m := fun h => he (mem_filter.mpr ⟨hm,h,hc⟩)
    simp [proj,row,wt,vonMangoldt_eq_zero_iff.mpr hp]
  · intro m hm
    unfold proj
    split
    · simp; positivity
    · rw [zero_sub,norm_neg]; exact row_le hb hm

lemma dsq (W : ℝ → ℂ) (n m : ℕ) :
    diag2 W n m = (vonMangoldt m:ℂ)*(vonMangoldt m:ℂ)*(sqw W (m/n):ℂ) := by
  simp only [diag2,wt,sqw,Complex.star_def,map_mul,conj_ofReal]
  rw [show ∀ a z : ℂ, a*z*(a*(starRingEnd ℂ) z) = a*a*(z*(starRingEnd ℂ) z) by intros;ring,Complex.mul_conj']
  push_cast
  rfl

lemma pp_corr (hb : ∀ t, ‖W t‖ ≤ B) (hn : 0 < n) :
    ‖(∑ m ∈ ix n, diag2 W n m) - ∑ m ∈ ix n, diag W n m‖ ≤
      r n*(2*L n)*(2*(L n*B)^2) := by
  have hB := (norm_nonneg _).trans (hb 0)
  have hl : 0 ≤ L n := Real.log_nonneg (by exact_mod_cast hn)
  rw [← sum_sub_distrib]
  refine le_trans (sparse_bd (s := higher n) (filter_subset ..) ?_ ?_)
    (mul_le_mul_of_nonneg_right (high_card hn) (by positivity))
  · intro m hm he
    rw [dsq,diag]
    by_cases hp : m.Prime
    · simp [vonMangoldt_apply_prime hp]
    have h : ¬IsPrimePow m := fun h => he (mem_filter.mpr ⟨hm,h,hp⟩)
    simp [vonMangoldt_eq_zero_iff.mpr h]
  · intro m hm
    have hlm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (memix hm).1)
    have hlmn : Real.log m ≤ L n := Real.log_le_log (by exact_mod_cast (memix hm).1)
      (by exact_mod_cast (memix hm).2)
    apply (norm_sub_le _ _).trans
    rw [two_mul]
    apply add_le_add
    · rw [diag2,norm_mul,norm_star,sq]
      exact mul_self_le_mul_self (norm_nonneg _) (wbound hb hm)
    · rw [diag,norm_mul,norm_mul,norm_real (Real.log _),Real.norm_eq_abs,abs_of_nonneg hlm,
        norm_real (sqw _ _),Real.norm_eq_abs,sqw,abs_of_nonneg (sq_nonneg _),mul_pow,sq (L n)]
      exact mul_le_mul (mul_le_mul (vlog hm) hlmn hlm hl) (pow_le_pow_left₀ (norm_nonneg _) (hb _) _)
        (sq_nonneg _) (by positivity)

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

lemma diag_est (hg : RH) (h : Nice W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ‖(∑ m ∈ ix n, diag W n m) - (n:ℂ)*mt W n‖ ≤ C*r n*L n := by
  obtain ⟨A,ha,hA⟩ := mass_bd hg (nice_sq h)
  obtain ⟨B,hb,hB⟩ := mass_bd hg (nice_lw h)
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hA,hB,llarge,eventually_ge_atTop 1] with n hn hm hl hn1
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn1)
  have he : (∑ m ∈ ix n, diag W n m) - (n:ℂ)*mt W n =
      (L n:ℂ)*((∑ m ∈ ix n, (vonMangoldt m:ℂ)*(sqw W (m/n):ℂ)) - (n:ℂ)*mass (sqw W)) +
      ((∑ m ∈ ix n, (vonMangoldt m:ℂ)*(lw2 W (m/n):ℂ)) - (n:ℂ)*mass (lw2 W)) := by
    have he' : (∑ m ∈ ix n, diag W n m) =
        (L n:ℂ)*(∑ m ∈ ix n, (vonMangoldt m:ℂ)*(sqw W (m/n):ℂ)) +
          ∑ m ∈ ix n, (vonMangoldt m:ℂ)*(lw2 W (m/n):ℂ) := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun m hf => ?_
      have hmp : (m:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (memix hf).1
      rw [diag,lw2,L,Real.log_div hmp hn0, ofReal_mul,ofReal_sub]
      ring
    rw [he',mt,ofReal_add,ofReal_mul]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < L n)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ L n)) hm).trans ?_
  linarith [le_mul_of_one_le_right (mul_nonneg hb (show 0 ≤ r n from Real.sqrt_nonneg _)) hl]

end
end Conjectures.Goldbach.LiuSmoothBequivBridgeAux

namespace Conjectures.Goldbach.LiuSmoothBequivBridgeAux
open GoldbachR581 Complex Filter Topology MeasureTheory DirichletCharacter ArithmeticFunction
open Conjectures.Goldbach.LiuSmoothBabs_aux
open scoped ContDiff
noncomputable section
open Finset
open scoped Classical
variable {W : ℝ → ℂ}

lemma combine {a b c d e f : ℂ} {A B C D : ℝ} (h : ‖a-b‖ ≤ A)
    (i : ‖b+c-d‖ ≤ B) (j : ‖d-e‖ ≤ C) (k : ‖e-f‖ ≤ D) :
    ‖a-f+c‖ ≤ A+B+C+D := by
  rw [show a-f+c = ((a-b)+(b+c-d))+(d-e)+(e-f) by ring]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h i)) j)) k)

lemma prebridge (hg : RH) (h : Nice W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ‖(n:ℂ)*(avg n (Y W n):ℂ) - (n:ℂ)*mt W n + R W n‖ ≤ C*r n*L n^6 := by
  obtain ⟨B,hb⟩ := h.2.1.exists_bound_of_continuous h.1.continuous
  obtain ⟨A,ha,hA⟩ := transfer hg h hb
  obtain ⟨D,hd,hD⟩ := diag_est hg h
  refine ⟨A+8*B^2+4*B^2+D+1,by positivity,?_⟩
  filter_upwards [hA,hD,llarge,eventually_ge_atTop 1] with n hn hm hl hn1
  intro inst
  refine (combine hn (removed hb hn1) (pp_corr hb hn1) hm).trans ?_
  have hr := rlarge hn1
  have hr' : 0 ≤ r n := by linarith
  have hl' : 0 ≤ L n := by linarith
  have hu : L n^4 ≤ r n * L n^6 :=
    (pow_le_pow_right₀ hl (by decide : 4 ≤ 6)).trans (le_mul_of_one_le_left (by positivity) hr)
  have h₁ := mul_le_mul_of_nonneg_left hu (sq_nonneg B)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 3 ≤ 6))
    (show 0 ≤ r n*B^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide : 6 ≠ (0:ℕ)))
    (show 0 ≤ D*r n by positivity)
  linarith [show 0 ≤ r n*L n^6 by positivity]

lemma logs {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, r n * L n^6 ≤ n * (n:ℝ)^(-(1:ℝ)/2+ε) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (6:ℝ) he).def (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,llarge,eventually_gt_atTop 0]
    with n hn hl hn0
  have hp : 0 < (n:ℝ) := by positivity
  have hl' : 0 ≤ Real.log n := zero_le_one.trans hl
  have hh : L n ^ 6 ≤ (n:ℝ)^ε := by
    simpa only [L,show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hl' 6),abs_of_nonneg (Real.rpow_nonneg hp.le ε),one_mul] using hn
  refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ r n from Real.sqrt_nonneg _)).trans_eq ?_
  rw [r,Real.sqrt_eq_rpow,← Real.rpow_add hp,
    show (1:ℝ)/2+ε = 1+(-(1:ℝ)/2+ε) by ring,Real.rpow_add hp,Real.rpow_one]

lemma bridge (hg : RH) (h : Nice W) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M ≤ n →
      ‖(avg n (Y W n):ℂ) - mt W n + R W n/(n:ℂ)‖ ≤ C*(n:ℝ)^(-(1:ℝ)/2+ε) := by
  obtain ⟨C,hc,hC⟩ := prebridge hg h
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hC.and (logs he))
  refine ⟨C,hc,M,?_⟩
  intro n inst hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp' : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hh := @(hM n hn).1 inst
  apply le_of_mul_le_mul_left _ hp
  rw [← show ‖(n:ℂ)‖ = (n:ℝ) from Complex.norm_natCast n,← norm_mul,mul_add,
    mul_div_cancel₀ _ hp',mul_sub,Complex.norm_natCast]
  refine hh.trans ?_
  rw [mul_assoc,mul_left_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (hM n hn).2 hc.le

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
end Conjectures.Goldbach.LiuSmoothBequivBridgeAux

open Conjectures.Goldbach.LiuSmoothBequivBridgeAux

set_option maxHeartbeats 300000 in
theorem Conjectures.Goldbach.LiuSmoothBequivBridgeAux.proven : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ s : ℂ,
      0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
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
    let Bridge := ∀ W, Small W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n →
      ‖(K W 1 n:ℂ)-main W 1 n+R W n n/(n:ℂ)‖ ≤ C*(n:ℝ)^(-(1:ℝ)/2+ε)
    GRH → Bridge) := by
  intro GRH Good Small D J V R₀ f term K main Bridge hg W hw ε he
  have h : Nice W := ⟨hw.1.1,hw.1.2.1,hw.2⟩
  obtain ⟨C,hc,M,hM⟩ := bridge hg h he
  refine ⟨C,hc,M,?_⟩
  intro n inst hn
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
  exact hM n hn

namespace Conjectures.Goldbach.LiuSmoothBequiv_aux
open MeasureTheory Set

lemma vanish {W : ℝ → ℂ} (hs : tsupport W ⊆ Ioo 0 1) {x : ℝ} (hx : 1 ≤ x) :
    W x = 0 := by
  by_contra h
  exact (hs (subset_tsupport W h)).2.not_ge hx

lemma collapse (S : ℕ → ℝ) {W : ℝ → ℂ} (hs : tsupport W ⊆ Ioo 0 1) (n : ℕ) (hn : 0 < n) :
    (∑' k : ℕ, if k=0 then (0:ℂ) else
      (S (k*n):ℂ)*(2*(((∫ u in Ioi (0:ℝ), W (u+k*n/n)*star (W u))).re:ℂ)-
        (∫ u in (0:ℝ)..(k*n/n), W u*star (W (k*n/n-u))))) =
    -((S n:ℂ)*(∫ u in (0:ℝ)..1, W u*star (W (1-u)))) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hj (k : ℕ) (hk : 1 ≤ k) :
      (∫ u in Ioi (0:ℝ), W (u+k)*star (W u)) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    rw [vanish hs (by linarith [show 0 < u from hu,show (1:ℝ) ≤ k by exact_mod_cast hk]),zero_mul]
  simp only [mul_div_cancel_right₀ _ hn']
  rw [tsum_eq_single 1]
  · rw [hj 1 le_rfl]; simp
  intro k hk
  by_cases hz : k = 0
  · simp [hz]
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hd (u : ℝ) : W u*star (W (k-u)) = 0 := by
    rcases le_total 1 u with h|h
    · rw [vanish hs h,zero_mul]
    · rw [vanish hs (show 1 ≤ (k:ℝ)-u by linarith),star_zero,mul_zero]
  rw [hj k (by omega)]
  simp only [hd]
  simp

lemma scale (n : ℕ) (hn : 0 < n) (ε : ℝ) :
    (n:ℝ)*(n:ℝ)^(-(1:ℝ)/2+ε) = (n:ℝ)^((1:ℝ)/2+ε) := by
  rw [show (1:ℝ)/2+ε = 1+(-(1:ℝ)/2+ε) by ring,Real.rpow_add (by positivity : 0 < (n:ℝ)) 1,Real.rpow_one]

lemma equival (n : ℕ) (hn : 0 < n) (ε A B : ℝ) (u R S D : ℂ)
    (hb : ‖u+R/(n:ℂ)‖ ≤ B*(n:ℝ)^(-(1:ℝ)/2+ε)) :
    (‖u - -(S*D)‖ ≤ A*(n:ℝ)^(-(1:ℝ)/2+ε) →
      ‖R-(n:ℂ)*S*D‖ ≤ (B+A)*(n:ℝ)^((1:ℝ)/2+ε)) ∧
    (‖R-(n:ℂ)*S*D‖ ≤ A*(n:ℝ)^((1:ℝ)/2+ε) →
      ‖u - -(S*D)‖ ≤ (B+A)*(n:ℝ)^(-(1:ℝ)/2+ε)) := by
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (n:ℂ)*((u+R/(n:ℂ))-(u - -(S*D))) = R-(n:ℂ)*S*D := by
    field_simp; ring
  rw [← he,norm_mul,Complex.norm_natCast,← scale n hn ε]
  constructor
  · intro h
    rw [mul_left_comm,add_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hb h)) (by positivity)
  · intro h
    rw [mul_left_comm A] at h
    have hd := le_of_mul_le_mul_left h (by positivity : 0 < (n:ℝ))
    rw [add_mul]
    have h' := (norm_sub_le _ _).trans (add_le_add hb hd)
    rwa [sub_sub_cancel] at h'

end Conjectures.Goldbach.LiuSmoothBequiv_aux
open Conjectures.Goldbach.LiuSmoothBequiv_aux

set_option maxHeartbeats 700000 in
theorem Conjectures.Goldbach.LiuSmoothBequiv : (by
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
    let Edge := ∀ W, Small W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n →
      ‖(K W 1 n:ℂ)-main W 1 n-H W n n‖ ≤ C*(n:ℝ)^(-(1:ℝ)/2+ε)
    let Plus := ∀ W, Good W → ∀ ε : ℝ, 0<ε → ∃ C X₀ : ℝ, 0<C ∧ ∀ X : ℝ, X₀≤X → ∀ h : ℕ, 0<h →
      ‖R W X h - (X:ℂ)*S h*D W (h/X)‖ ≤ C*X^((1:ℝ)/2+ε)
    GRH → (Edge ↔ Plus)) := by
  intro GRH twin S V R Good Small D J H f term K main Edge Plus hg
  have hb : ∀ W, Small W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n →
      ‖(K W 1 n:ℂ)-main W 1 n+R W n n/(n:ℂ)‖ ≤ C*(n:ℝ)^(-(1:ℝ)/2+ε) :=
    Conjectures.Goldbach.LiuSmoothBequivBridgeAux.proven hg
  have ha : (∀ W, Small W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ n : ℕ, M≤n →
      ‖R W n n - (n:ℂ)*S n*D W 1‖ ≤ C*(n:ℝ)^((1:ℝ)/2+ε)) → Plus :=
    Conjectures.Goldbach.LiuSmoothArecover
  have hc (W) (hw : Small W) (n : ℕ) (hn : 0 < n) :
      H W n n = -((S n:ℂ)*D W 1) := collapse S hw.2 n hn
  constructor
  · intro edge
    apply ha
    intro W hw ε he
    obtain ⟨A,hA,M,hM⟩ := edge W hw ε he
    obtain ⟨B,hB,N,hN⟩ := hb W hw ε he
    refine ⟨B+A,by positivity,max (max M N) 1,?_⟩
    intro n hn
    have hn0 : 0 < n := by omega
    have : NeZero n := ⟨hn0.ne'⟩
    have h := hM n (by omega)
    rw [hc W hw n hn0] at h
    exact (equival n hn0 ε A B _ _ (S n) (D W 1) (hN n (by omega))).1 h
  · intro plus W hw ε he
    obtain ⟨A,X,hA,hX⟩ := plus W hw.1 ε he
    obtain ⟨B,hB,N,hN⟩ := hb W hw ε he
    obtain ⟨M,hM⟩ := exists_nat_gt X
    refine ⟨B+A,by positivity,max M N,?_⟩
    intro n inst hn
    have hn0 := NeZero.pos n
    have hx : X ≤ (n:ℝ) := hM.le.trans (by exact_mod_cast (show M ≤ n by omega))
    have h := hX n hx n hn0
    rw [div_self (by positivity : (n:ℝ) ≠ 0),Complex.ofReal_natCast] at h
    rw [hc W hw n hn0]
    exact (equival n hn0 ε A B _ _ (S n) (D W 1) (hN n (by omega))).2 h
