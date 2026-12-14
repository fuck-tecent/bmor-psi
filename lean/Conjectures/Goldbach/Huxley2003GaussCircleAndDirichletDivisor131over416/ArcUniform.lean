import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.GlobalRidge

/-!
Sub1, unconditional joint pointwise advance. T=N^(1/164), V=T^54=N^(27/82).
Retain the exact sector cutoffs for small frequencies but stop at floor(a/V).
On every remaining live block set R=n*N/(d*a^2), Q=max(1,sqrt(R*a)/V).
The B transform has its original pointwise error and both endpoints. The
admissible dual frequencies comprise a single interval inside [R/8-w,2R-w].
For Q>1, R*a=T^108*Q^2, Q<=T, T^59<=a<=T^82. Either a Q^14 <= R^3,
R Q^8 <= a, or a Q^30 <= R^4, R^2 Q^16 <= a. Thus two or three Weyl
shifts followed by the second derivative test give a uniform initial-sum bound
10^9 R/Q for the square-root phase. Abel summation of the genuine weights
and the uniform Fresnel bound yield O(V) per frequency, all five sectors.
The final simultaneous estimate is O(N^(27/82) (1+log N)^2) for every N>=2;
this gives the target exponent for epsilon > 245/17056, not for all epsilon.
-/

/- ShiftJet3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def deltaStep (f : ℝ → ℝ) (h x : ℝ) := f (x+h)-f x
def oscFront (f : ℝ → ℝ) (l r : ℕ) := ∑ p ∈ Icc l r, e (f p)

theorem descendOsc {l r : ℕ} {R Q : ℝ} {f : ℝ → ℝ}
    (hl : 1 ≤ l) (hlr : l ≤ r) (hr : (r:ℝ) ≤ 2*R) (hR : 16 ≤ R)
    (hQ : 1 ≤ Q) (hQ' : Q^2 ≤ R)
    (hshift : ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ Q^2 → l+d ≤ r →
      ‖oscFront (deltaStep f d) l (r-d)‖ ≤ 1000000000*R/Q^2) :
    ‖oscFront f l r‖ ≤ 1000000000*R/Q := by
  have hq := zero_lt_one.trans_le hQ
  have hr0 : 0 < R := by linarith
  let H := ⌈Q^2⌉₊
  have hh : 0 < H := Nat.ceil_pos.mpr (by positivity)
  have hh0 : (0:ℝ)<H := by positivity
  have hh1 : Q^2 ≤ (H:ℝ) := Nat.le_ceil _
  have hh2 : (H:ℝ) ≤ 2*R := (Nat.ceil_lt_add_one (sq_nonneg Q)).le.trans (by linarith)
  let z := fun k:ℕ => e (f k)
  have hw := weyl_differencing_Icc z (fun _ => (norm_e _).le) hlr hh
  have hs : (∑ d ∈ Icc 1 (H-1), ‖∑ k ∈ (Icc l r).filter (fun k => k+d ≤ r),
      z (k+d)*star (z k)‖) ≤ (H:ℝ)*(1000000000*R/Q^2) := by
    calc
      _ ≤ ∑ _d ∈ Icc 1 (H-1), (1000000000*R/Q^2) := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
        have hd' : (d:ℝ) ≤ Q^2 := (Nat.lt_ceil.mp (by omega : d<H)).le
        by_cases hld : l+d ≤ r
        · refine le_trans (le_of_eq (congrArg norm ?_)) (hshift d hd1 hd' hld)
          unfold oscFront
          refine sum_congr (by ext i;simp only [mem_filter,mem_Icc];omega) (fun k _ => ?_)
          unfold z deltaStep
          rw [e_neg,←e_add,Nat.cast_add,sub_eq_add_neg]
        rw [show (Icc l r).filter (fun k => k+d ≤ r) = ∅ by
          ext i;simp only [mem_filter,mem_Icc,notMem_empty,iff_false];omega]
        rw [sum_empty,norm_zero];positivity
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast
          (show (Icc 1 (H-1)).card ≤ H by rw [Nat.card_Icc];omega)) (by positivity)
  have h1 : ((r-l+H:ℕ):ℝ)/H ≤ 4*R/H := by
    apply div_le_div_of_nonneg_right _ hh0.le
    rw [Nat.cast_add]
    linarith only [hh2,hr,show ((r-l:ℕ):ℝ) ≤ r by exact_mod_cast Nat.sub_le r l]
  have h2 : ((r-l+1:ℕ):ℝ) ≤ 2*R := le_trans
    (by exact_mod_cast (show r-l+1 ≤ r by omega) : ((r-l+1:ℕ):ℝ) ≤ r) hr
  apply le_of_sq_le_sq _ (by positivity)
  refine (hw.trans (mul_le_mul h1 (add_le_add h2
    (mul_le_mul_of_nonneg_left hs (by norm_num))) (by positivity) (by positivity))).trans ?_
  field_simp
  linarith only [hh0,hh1]


def OscJet : ℕ → (ℝ → ℝ) → ℕ → ℕ → ℝ → Prop
  | 0, f, l, r, L => ContinuousOn f (Set.Icc (l:ℝ) (r:ℝ)) ∧
      ∀ t ∈ Set.Icc (l:ℝ) (r:ℝ), L ≤ |f t| ∧ |f t| ≤ 4194304*L
  | k+1, f, l, r, L => ∃ g : ℝ → ℝ,
      (∀ t ∈ Set.Icc (l:ℝ) (r:ℝ), HasDerivAt f (g t) t) ∧ OscJet k g l r L

theorem shift_jet {k l r d : ℕ} {f : ℝ → ℝ} {L : ℝ}
    (hd : 1 ≤ d) (hdr : l+d ≤ r) (hf : OscJet (k+1) f l r L) :
    OscJet k (deltaStep f d) l (r-d) (L*d) := by
  have hd0 : (0:ℝ) < d := by positivity
  have hsub (t : ℝ) (ht : t ∈ Set.Icc (l:ℝ) ((r-d:ℕ):ℝ)) :
      Set.Icc t (t+d) ⊆ Set.Icc (l:ℝ) (r:ℝ) := by
    obtain ⟨htl,htr⟩ := ht
    rw [Nat.cast_sub (by omega : d ≤ r)] at htr
    exact Set.Icc_subset_Icc htl (by linarith)
  induction k generalizing f with
  | zero =>
    obtain ⟨g,hf,hg⟩ := hf
    obtain ⟨_,hb⟩ := hg
    constructor
    · intro t ht
      have hm := hsub t ht
      have h1 := (hf _ (hm (Set.right_mem_Icc.mpr (by linarith)))).comp t
        ((hasDerivAt_id' t).add_const (d:ℝ))
      exact (h1.fun_sub (hf _ (hm (Set.left_mem_Icc.mpr (by linarith))))).continuousAt.continuousWithinAt
    intro t ht
    have hm := hsub t ht
    obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f g (show t<t+d by linarith)
      (fun x hx => (hf x (hm hx)).continuousAt.continuousWithinAt)
      (fun x hx => hf x (hm (Set.Ioo_subset_Icc_self hx)))
    rw [add_sub_cancel_left,eq_div_iff hd0.ne'] at he
    obtain ⟨h1,h2⟩ := hb _ (hm (Set.Ioo_subset_Icc_self hy))
    unfold deltaStep
    rw [←he,abs_mul,abs_of_pos hd0]
    exact ⟨mul_le_mul_of_nonneg_right h1 hd0.le,
      (mul_le_mul_of_nonneg_right h2 hd0.le).trans_eq (by ring)⟩
  | succ k ih =>
    obtain ⟨g,hf,hg⟩ := hf
    refine ⟨deltaStep g d,?_,ih hg⟩
    intro t ht
    have hm := hsub t ht
    have h1 := (hf _ (hm (Set.right_mem_Icc.mpr (by linarith)))).comp t
      ((hasDerivAt_id' t).add_const (d:ℝ))
    simpa only [deltaStep,Function.comp_def,mul_one] using!
      h1.fun_sub (hf _ (hm (Set.left_mem_Icc.mpr (by linarith))))


theorem osc_second {l r : ℕ} {f : ℝ → ℝ} {Q R L : ℝ}
    (hlr : l ≤ r) (hr : (r:ℝ) ≤ 2*R) (hQ : 1 ≤ Q) (hR : Q ≤ R)
    (hL : 0<L) (h1 : L*Q^2 ≤ 1) (h2 : Q^2 ≤ 32*R^2*L)
    (hf : OscJet 2 f l r L) :
    ‖oscFront f l r‖ ≤ 1000000000*R/Q := by
  have hq := zero_lt_one.trans_le hQ
  have hr0 := hq.trans_le hR
  have hrq : 1 ≤ R/Q := (one_le_div hq).mpr hR
  rw [show 1000000000*R/Q = 1000000000*(R/Q) by ring]
  have hbig : 1 ≤ 1000000000*(R/Q) := by linarith
  rcases hlr.eq_or_lt with he | he
  · subst r
    simpa only [oscFront,Icc_self,sum_singleton,norm_e] using hbig
  obtain ⟨g,hf,j,hg,hc,hb⟩ := hf
  have hv := vanDerCorput_second_deriv (a:=l) (b:=r) he hL
    (by norm_num : (1:ℝ) ≤ 4194304) hf hg hc hb
  rw [Real.rpow_neg hL.le,←Real.sqrt_eq_rpow] at hv
  have h3 : ((r:ℝ)-l)*Real.sqrt L ≤ 2*(R/Q) := by
    have hs : Real.sqrt L ≤ 1/Q := by
      rw [le_div_iff₀ hq]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hL.le,one_pow]
      exact h1
    have hh := mul_le_mul ((sub_le_self (r:ℝ) (by positivity : 0≤(l:ℝ))).trans hr)
      hs (Real.sqrt_nonneg L) (by positivity)
    exact hh.trans_eq (by ring)
  have h4 : (Real.sqrt L)⁻¹ ≤ 6*(R/Q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [inv_pow,Real.sq_sqrt hL.le,inv_le_iff_one_le_mul₀ hL]
    field_simp
    linarith only [h2,show 0 ≤ R^2*L by positivity]
  unfold oscFront
  rw [Icc_eq_cons_Ioc hlr,sum_cons]
  refine (norm_add_le _ _).trans ?_
  rw [norm_e]
  refine (add_le_add le_rfl hv).trans ?_
  linarith only [h3,h4,hrq]

def oscNeed : ℕ → ℕ
  | 0 => 2
  | k+1 => 2+2*oscNeed k

theorem osc_order {k l r : ℕ} {f : ℝ → ℝ} {Q R L : ℝ}
    (hl : 1 ≤ l) (hlr : l ≤ r) (hr : (r:ℝ) ≤ 2*R) (hR : 16 ≤ R)
    (hQ : 1 ≤ Q) (hQ' : Q^(2^k:ℕ) ≤ R)
    (hL : 0<L) (h1 : L*Q^(oscNeed k) ≤ 1) (h2 : (Q^(2^k:ℕ))^2 ≤ 32*R^2*L)
    (hf : OscJet (k+2) f l r L) :
    ‖oscFront f l r‖ ≤ 1000000000*R/Q := by
  induction k generalizing f Q L r with
  | zero =>
    rw [pow_zero,pow_one] at hQ' h2
    exact osc_second hlr hr hQ hQ' hL h1 h2 hf
  | succ k ih =>
    rw [pow_succ' (2:ℕ) k,pow_mul] at hQ' h2
    have hq : Q^2 ≤ R := (le_self_pow₀ (one_le_pow₀ hQ : 1 ≤ Q^2) (by positivity : (2:ℕ)^k ≠ 0)).trans hQ'
    refine descendOsc hl hlr hr hR hQ hq (fun d hd hd' hdr => ?_)
    have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
    have hq0 := zero_lt_one.trans_le hQ
    have hr' : ((r-d:ℕ):ℝ) ≤ 2*R :=
      le_trans (by exact_mod_cast Nat.sub_le r d : ((r-d:ℕ):ℝ) ≤ r) hr
    refine ih (by omega) hr' (one_le_pow₀ hQ) hQ' (by positivity) ?_ ?_ (shift_jet hd hdr hf)
    · rw [oscNeed,pow_add,pow_mul,←mul_assoc] at h1
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hL.le)
        (by positivity)).trans h1
    · rw [←mul_assoc]
      exact h2.trans (le_mul_of_one_le_right (by positivity) hd1)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- JetRoot -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def powJet (u w p t : ℝ) := u*(t+w)^p

theorem powJet_next {k l r : ℕ} {u w p L : ℝ} (hl : 1 ≤ l) (hw : 0 ≤ w)
    (h : OscJet k (powJet (u*p) w (p-1)) l r L) :
    OscJet (k+1) (powJet u w p) l r L := by
  refine ⟨_,?_,h⟩
  intro t ht
  have ht0 : 0<t+w := add_pos_of_pos_of_nonneg
    (lt_of_lt_of_le (by positivity : (0:ℝ)<l) ht.1) hw
  have hd := ((Real.hasDerivAt_rpow_const (p:=p) (Or.inl ht0.ne')).comp t
    ((hasDerivAt_id' t).add_const w)).const_mul u
  simpa only [powJet,Function.comp_def,mul_one,mul_assoc] using! hd

theorem powJet_terminal {m l r : ℕ} {u w R a : ℝ} (hm : m ≤ 4) (ha : 0 < a)
    (hR : 0 < R) (h1 : R/8 ≤ (l:ℝ)+w) (h2 : (r:ℝ)+w ≤ 2*R)
    (hu : a*Real.sqrt R ≤ |u|) (hu' : |u| ≤ 8*a*Real.sqrt R) :
    OscJet 0 (powJet u w (-(m+1/2:ℝ))) l r (a/(32*R^m)) := by
  have h0 (t : ℝ) (ht : t ∈ Set.Icc (l:ℝ) (r:ℝ)) : 0<t+w :=
    lt_of_lt_of_le (by positivity : 0<R/8) (h1.trans (add_le_add ht.1 le_rfl))
  constructor
  · intro t ht
    have hd := ((Real.hasDerivAt_rpow_const (p:=-(m+1/2:ℝ)) (Or.inl (h0 t ht).ne')).comp t
      ((hasDerivAt_id' t).add_const w)).const_mul u
    exact hd.continuousAt.continuousWithinAt
  intro t ht
  let x := t+w
  have hx : 0 < x := h0 t ht
  have h3 : R/8 ≤ x := h1.trans (add_le_add ht.1 le_rfl)
  have h4 : x ≤ 2*R := (add_le_add ht.2 le_rfl).trans h2
  have h5 : Real.sqrt R/4 ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,Real.sq_sqrt hR.le]
    linarith
  have h6 : Real.sqrt x ≤ 2*Real.sqrt R := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hR.le]
    linarith
  have h7 : x^m ≤ 16*R^m := by
    refine (pow_le_pow_left₀ hx.le h4 m).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm).trans_eq (by norm_num)) (by positivity)
  have h8 : R^m ≤ 4096*x^m := by
    refine (pow_le_pow_left₀ hR.le (by linarith : R ≤ 8*x) m).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hm).trans_eq (by norm_num)) (by positivity)
  change _ ≤ |u*x^(-(m+1/2:ℝ))| ∧ |u*x^(-(m+1/2:ℝ))| ≤ _
  rw [Real.rpow_neg hx.le,Real.rpow_add hx,Real.rpow_natCast,←Real.sqrt_eq_rpow,
    ←div_eq_mul_inv,abs_div,abs_of_pos (by positivity : 0 < x^m * Real.sqrt x)]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ a*(16*R^m*(2*Real.sqrt R)) := by gcongr
      _ = a*Real.sqrt R*(32*R^m) := by ring
      _ ≤ _ := by gcongr
  · rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ 8*a*Real.sqrt R*(32*(4096*x^m)) := by gcongr
      _ = 4194304*a*(x^m*(Real.sqrt R/4)) := by ring
      _ ≤ _ := by gcongr

theorem sqrt_jet4 {l r : ℕ} {w R a : ℝ} (hl : 1 ≤ l) (hw : 0 ≤ w) (ha : 0 < a)
    (hR : 0 < R) (h1 : R/8 ≤ (l:ℝ)+w) (h2 : (r:ℝ)+w ≤ 2*R) :
    OscJet 4 (fun t => 2*a*Real.sqrt R*Real.sqrt (t+w)) l r (a/(32*R^3)) := by
  rw [show (fun t => 2*a*Real.sqrt R*Real.sqrt (t+w)) = powJet (2*a*Real.sqrt R) w (1/2) by
    funext t; rw [powJet,←Real.sqrt_eq_rpow]]
  iterate 4 apply powJet_next hl hw
  norm_num
  have h := powJet_terminal (m:=3) (u:=-(15/8)*a*Real.sqrt R) (by decide) ha hR h1 h2
  have h3 : 0 < a * Real.sqrt R := by positivity
  have h4 : |-(15/8:ℝ)*a*Real.sqrt R| = 15/8*a*Real.sqrt R := by
    rw [neg_mul,neg_mul,abs_neg,abs_of_pos (by positivity)]
  specialize h (by rw [h4];linarith) (by rw [h4];linarith)
  norm_num at h
  convert h using 2 <;> ring

theorem sqrt_jet5 {l r : ℕ} {w R a : ℝ} (hl : 1 ≤ l) (hw : 0 ≤ w) (ha : 0 < a)
    (hR : 0 < R) (h1 : R/8 ≤ (l:ℝ)+w) (h2 : (r:ℝ)+w ≤ 2*R) :
    OscJet 5 (fun t => 2*a*Real.sqrt R*Real.sqrt (t+w)) l r (a/(32*R^4)) := by
  rw [show (fun t => 2*a*Real.sqrt R*Real.sqrt (t+w)) = powJet (2*a*Real.sqrt R) w (1/2) by
    funext t; rw [powJet,←Real.sqrt_eq_rpow]]
  iterate 5 apply powJet_next hl hw
  norm_num
  have h := powJet_terminal (m:=4) (u:=(105/16)*a*Real.sqrt R) (by decide) ha hR h1 h2
  have h3 : 0 < a * Real.sqrt R := by positivity
  specialize h (by rw [abs_of_pos (by positivity)];linarith)
    (by rw [abs_of_pos (by positivity)];linarith)
  norm_num at h
  convert h using 2 <;> ring

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- JetLimits2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


set_option maxRecDepth 2500 in
theorem jet_limits {a R Q T : ℝ}
    (ht : 1 ≤ T) (hq : 1 ≤ Q) (hqt : Q ≤ T)
    (ha : T^59 ≤ a) (ha' : a ≤ T^82) (har : R*a = T^108*Q^2) :
    Q^8 ≤ R ∧
    ((a*Q^14 ≤ R^3 ∧ R*Q^8 ≤ a) ∨
    (a*Q^30 ≤ R^4 ∧ R^2*Q^16 ≤ a)) := by
  have ht0 := zero_lt_one.trans_le ht
  have hq0 := zero_lt_one.trans_le hq
  have ha0 : 0<a := lt_of_lt_of_le (by positivity) ha
  have hr : T^26 ≤ R := by
    apply le_of_mul_le_mul_right _ ha0
    rw [har]
    exact (mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ T^26)).trans
      ((show T^26*T^82=T^108 by ring).le.trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq)))
  have hr0 : 0<R := lt_of_lt_of_le (by positivity) hr
  refine ⟨(pow_le_pow_left₀ hq0.le hqt 8).trans
    ((pow_le_pow_right₀ ht (by decide : 8 ≤ 26)).trans hr),?_⟩
  rcases le_total (a*Q^14) (R^3) with h|h
  · left
    refine ⟨h,?_⟩
    apply le_of_mul_le_mul_right _ ha0
    calc
      _ = R*a*Q^8 := by ring
      _ = T^108*Q^10 := by rw [har];ring
      _ ≤ T^108*T^10 := by gcongr
      _ = T^59*T^59 := by ring
      _ ≤ _ := by gcongr
  right
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < a^4)
    calc
      _ = a^5*Q^22*Q^8 := by ring
      _ ≤ (T^82)^5*T^22*Q^8 := by gcongr
      _ = (T^108*Q^2)^4 := by ring
      _ = _ := by rw [←har,mul_pow]
  have h76 : Q^76 ≤ a := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ (0:ℕ)) ha0.le
    apply le_of_mul_le_mul_right _ (by positivity : 0<Q^14)
    calc
      _ = Q^318 := by ring
      _ ≤ Q^330 := pow_le_pow_right₀ hq (by decide)
      _ = (Q^108*Q^2)^3 := by ring
      _ ≤ (T^108*Q^2)^3 := by gcongr
      _ = R^3*a^3 := by rw [←har,mul_pow]
      _ ≤ a*Q^14*a^3 := by gcongr
      _ = _ := by ring
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) ha0.le
  calc
    _ = (R^3)^2*Q^48 := by ring
    _ ≤ (a*Q^14)^2*Q^48 := by gcongr
    _ = a^2*Q^76 := by ring
    _ ≤ a^2*a := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 500000 in
theorem root_front {l r : ℕ} {w T R a Q : ℝ}
    (hl : 1 ≤ l) (hlr : l ≤ r) (hw : 0 ≤ w)
    (h1 : R/8 ≤ (l:ℝ)+w) (h2 : (r:ℝ)+w ≤ 2*R) (hR : 16 ≤ R)
    (ht : 1 ≤ T) (hq : 1 ≤ Q) (hqt : Q ≤ T)
    (ha : T^59 ≤ a) (ha' : a ≤ T^82) (har : R*a = T^108*Q^2) :
    ‖∑ p ∈ Icc l r, e (2*a*Real.sqrt R*Real.sqrt ((p:ℝ)+w))‖ ≤
      1000000000*R/Q := by
  have ht0 := zero_lt_one.trans_le ht
  have hq0 := zero_lt_one.trans_le hq
  have ha0 : 0<a := lt_of_lt_of_le (by positivity) ha
  have hr0 : 0<R := by linarith
  have hr : (r:ℝ) ≤ 2*R := by linarith
  obtain ⟨h8,hlim⟩ := jet_limits ht hq hqt ha ha' har
  change ‖oscFront (fun t => 2*a*Real.sqrt R*Real.sqrt (t+w)) l r‖ ≤ _
  rcases hlim with ⟨hu,hd⟩|⟨hu,hd⟩
  · have h4 := (pow_le_pow_right₀ hq (by decide : 4 ≤ 8)).trans h8
    refine osc_order (k:=2) (f:=fun t => 2*a*Real.sqrt R*Real.sqrt (t+w)) (Q:=Q) (R:=R) (L:=a/(32*R^3)) hl hlr hr hR hq h4 (by positivity) ?_ ?_
      (sqrt_jet4 hl hw ha0 hr0 h1 h2)
    · change a/(32*R^3)*Q^14 ≤ 1
      field_simp
      linarith only [hu,show 0 ≤ R^3 by positivity]
    · change (Q^4)^2 ≤ _
      field_simp
      linarith only [hd]
  · refine osc_order (k:=3) (f:=fun t => 2*a*Real.sqrt R*Real.sqrt (t+w)) (Q:=Q) (R:=R) (L:=a/(32*R^4)) hl hlr hr hR hq h8 (by positivity) ?_ ?_
      (sqrt_jet5 hl hw ha0 hr0 h1 h2)
    · change a/(32*R^4)*Q^30 ≤ 1
      field_simp
      linarith only [hu,show 0 ≤ R^4 by positivity]
    · change (Q^8)^2 ≤ _
      field_simp
      linarith only [hd]

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- JetArch2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def arch (a b : ℕ) (A w R : ℝ) :=
  (harmonics R w).filter fun p => (a:ℝ) ≤ turn A w p ∧ turn A w p ≤ b

theorem arch_mem {a b p : ℕ} {A w R : ℝ} :
    p ∈ arch a b A w R ↔
      ((1 ≤ p ∧ p ≤ ⌊2*R⌋₊) ∧ R/8 ≤ p+w ∧ p+w ≤ 2*R) ∧
      (a:ℝ) ≤ turn A w p ∧ turn A w p ≤ b := by
  simp only [arch,harmonics,mem_filter,mem_Icc]

theorem turn_anti {i j : ℕ} {A w : ℝ} (hA : 0<A) (hw : 0 ≤ w) (hi : 1 ≤ i) (hij : i ≤ j) :
    turn A w j ≤ turn A w i ∧ localWidth A w j ≤ localWidth A w i := by
  have h : (i:ℝ)+w ≤ j+w := add_le_add (Nat.cast_le.mpr hij) le_rfl
  have h0 : 0 < (i:ℝ)+w := by positivity
  have ht : turn A w j ≤ turn A w i :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hA.le h0 h)
  exact ⟨ht,Real.sqrt_le_sqrt (div_le_div₀ (Real.sqrt_nonneg _) ht h0 h)⟩

theorem arch_interval {a b i j k : ℕ} {A w R : ℝ}
    (hA : 0 < A) (hw : 0 ≤ w) (hi : i ∈ arch a b A w R) (hj : j ∈ arch a b A w R)
    (hik : i ≤ k) (hkj : k ≤ j) : k ∈ arch a b A w R := by
  obtain ⟨⟨⟨i1,_⟩,i2,_⟩,_,i3⟩ := arch_mem.mp hi
  obtain ⟨⟨⟨_,j1⟩,_,j2⟩,j3,_⟩ := arch_mem.mp hj
  have hk := i1.trans hik
  exact arch_mem.mpr ⟨⟨⟨hk,hkj.trans j1⟩,i2.trans (add_le_add (Nat.cast_le.mpr hik) le_rfl),
    (add_le_add (Nat.cast_le.mpr hkj) le_rfl).trans j2⟩,
    j3.trans (turn_anti hA hw hk hkj).1,(turn_anti hA hw i1 hik).1.trans i3⟩

theorem arch_prefix {a b : ℕ} {A w R T Q : ℝ} {S : Finset ℕ}
    (hw : 0 ≤ w) (hR : 16 ≤ R) (ht : 1 ≤ T) (hq : 1 ≤ Q) (hqt : Q ≤ T)
    (ha : T^59 ≤ (a:ℝ)) (ha' : (a:ℝ) ≤ T^82)
    (har : Q=1 ∨ R*a = T^108*Q^2)
    (hs : S ⊆ arch a b A w R) (hc : ∀ i ∈ S, ∀ j ∈ S, ∀ k, i ≤ k → k ≤ j → k ∈ S) :
    ‖∑ p ∈ S, e (2*(a:ℝ)*Real.sqrt R*Real.sqrt ((p:ℝ)+w))‖ ≤ 1000000000*R/Q := by
  have hr0 : 0<R := by linarith
  have hq0 := zero_lt_one.trans_le hq
  rcases S.eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty,norm_zero];positivity
  let l := S.min' hne
  let r := S.max' hne
  have hl : l ∈ S := S.min'_mem _
  have hr : r ∈ S := S.max'_mem _
  have h1 := (arch_mem.mp (hs hl)).1
  have h2 := (arch_mem.mp (hs hr)).1
  have hlr : l ≤ r := S.min'_le r hr
  have he : S = Icc l r := by
    ext k
    exact ⟨fun hk => mem_Icc.mpr ⟨S.min'_le k hk,S.le_max' k hk⟩,
      fun hk => hc l hl r hr k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2⟩
  rw [he]
  rcases har with h|h
  · rw [h,div_one]
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_e,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
    have h3 : r+1-l ≤ ⌊2*R⌋₊ := by
      have := h1.1.1
      have := h2.1.2
      omega
    exact ((Nat.cast_le.mpr h3).trans (Nat.floor_le (by positivity))).trans (by linarith)
  exact root_front h1.1.1 hlr hw h1.2.1 h2.2.2 hR ht hq hqt ha ha' h

theorem arch_weighted {a b : ℕ} {A w R T Q : ℝ}
    (hw : 0 ≤ w) (hR : 16 ≤ R) (ht : 1 ≤ T) (hq : 1 ≤ Q) (hqt : Q ≤ T)
    (ha : T^59 ≤ (a:ℝ)) (ha' : (a:ℝ) ≤ T^82) (hb : b ≤ 2*a) (hA : 0 < A)
    (har : Q=1 ∨ R*a = T^108*Q^2) :
    ‖∑ p ∈ arch a b A w R, ((localWidth A w p : ℝ):ℂ) *
      e (2*(a:ℝ)*Real.sqrt R*Real.sqrt ((p:ℝ)+w))‖ ≤
      (4*Real.sqrt (a/R))*(1000000000*R/Q) := by
  have hr0 : 0 < R := by linarith
  have hq0 := zero_lt_one.trans_le hq
  have ht0 := zero_lt_one.trans_le ht
  have ha0 : 0 < (a:ℝ) := lt_of_lt_of_le (by positivity) ha
  let S := arch a b A w R
  let f := fun p : ℕ => e (2*(a:ℝ)*Real.sqrt R*Real.sqrt ((p:ℝ)+w))
  have h0 : ‖∑ p ∈ S, f p‖ ≤ 1000000000*R/Q :=
    arch_prefix hw hR ht hq hqt ha ha' har (Subset.refl S)
      (fun _ hi _ hj _ => arch_interval hA hw hi hj)
  have h1 (v : ℕ) : ‖∑ p ∈ front S v, f p‖ ≤ 1000000000*R/Q := by
    refine arch_prefix hw hR ht hq hqt ha ha' har (filter_subset _ _) ?_
    intro i hi j hj k hik hkj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨arch_interval hA hw (mem_filter.mp hi).1 hj hik hkj,hkj.trans_lt hj'⟩
  refine weighted_front f (by positivity) S h0 h1 (localWidth A w)
    (4*Real.sqrt (a/R)) (by positivity) ?_ ?_
  · intro i hi
    obtain ⟨⟨_,hi1,_⟩,_,hi2⟩ := arch_mem.mp hi
    have hb' : (b:ℝ) ≤ 2*a := by exact_mod_cast hb
    refine ⟨Real.sqrt_nonneg _,?_⟩
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact (div_le_div₀ (by positivity) (hi2.trans hb') (by positivity) hi1).trans_eq (by field_simp;ring)
  intro i hi j _ hij
  exact (turn_anti hA hw (arch_mem.mp hi).1.1.1 hij).2


theorem arch_dual {a b : ℕ} {A w R T G : ℝ}
    (hw : 0 ≤ w) (hR : 16 ≤ R) (ht : 1 ≤ T) (hg : 0 ≤ G)
    (ha : T^59 ≤ (a:ℝ)) (ha' : (a:ℝ) ≤ T^82) (hb : b ≤ 2*a)
    (hA : A = R*(a:ℝ)^2) (har : R*a ≤ T^110) :
    ‖dualAction a b A w G R‖ ≤ 16000000000*T^54 := by
  have hr0 : 0 < R := by linarith
  have ht0 := zero_lt_one.trans_le ht
  have ha0 : 0 < (a:ℝ) := lt_of_lt_of_le (by positivity) ha
  have hA0 : 0 < A := by rw [hA];positivity
  let Q := max 1 (Real.sqrt (R*a)/T^54)
  have hq : 1 ≤ Q := le_max_left _ _
  have hq0 := zero_lt_one.trans_le hq
  have hqt : Q ≤ T := by
    refine max_le ht ?_
    rw [div_le_iff₀ (by positivity)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,har.trans_eq (by ring)⟩
  have he : Q=1 ∨ R*a = T^108*Q^2 := by
    rcases le_total (Real.sqrt (R*a)/T^54) 1 with h|h
    · exact Or.inl (max_eq_left h)
    right
    unfold Q
    rw [max_eq_right h,div_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have he' : Real.sqrt (a/R)*R ≤ Q*T^54 := by
    have hx : Real.sqrt (a/R)*R = Real.sqrt (R*a) := by
      calc
        _ = Real.sqrt (a/R)*Real.sqrt (R^2) := by rw [Real.sqrt_sq hr0.le]
        _ = _ := by rw [← Real.sqrt_mul (by positivity)];congr 1;field_simp
    rw [hx]
    exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have hs : dualAction a b A w G R =
      (∑ p ∈ arch a b A w R, ((localWidth A w p : ℝ):ℂ) *
        e (2*(a:ℝ)*Real.sqrt R*Real.sqrt ((p:ℝ)+w))) * fresnel G := by
    unfold dualAction rootTerm arch
    rw [←sum_filter,sum_mul]
    refine sum_congr rfl fun p hp => ?_
    have hx : Real.sqrt (A*(p+w)) = Real.sqrt R*(a:ℝ)*Real.sqrt (p+w) := by
      rw [Real.sqrt_mul hA0.le,hA,Real.sqrt_mul hr0.le,Real.sqrt_sq ha0.le]
    rw [stationaryWave,hx,show 2*(Real.sqrt R*a*Real.sqrt (p+w)) =
      2*(a:ℝ)*Real.sqrt R*Real.sqrt (p+w) by ring]
    ring
  rw [hs,norm_mul]
  refine (mul_le_mul (arch_weighted hw hR ht hq hqt ha ha' hb hA0 he)
    (fresnel_norm hg) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = 16000000000*(Real.sqrt (a/R)*R)/Q := by ring
    _ ≤ 16000000000*(Q*T^54)/Q := by gcongr
    _ = _ := by field_simp

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- JetFreq -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def arcUnit (N : ℕ) := (N:ℝ)^((1:ℝ)/164)
def arcRadius (N : ℕ) := (N:ℝ)^((27:ℝ)/82)

theorem arc_props {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ arcUnit N ∧ 1 ≤ U N ∧ U N ≤ arcRadius N ∧
    (arcUnit N)^54 = arcRadius N ∧ (arcUnit N)^164 = N ∧
    (arcUnit N)^82 = Real.sqrt N ∧ (arcUnit N)^59 ≤ (N:ℝ)^((167:ℝ)/416) := by
  have hx : (0:ℝ)<N := by positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  unfold arcUnit arcRadius U
  refine ⟨Real.one_le_rpow h1 (by norm_num),Real.one_le_rpow h1 (by norm_num),
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num),?_,?_,?_,?_⟩
  · rw [←Real.rpow_mul_natCast hx.le]
    norm_num
  · rw [←Real.rpow_mul_natCast hx.le]
    norm_num
  · rw [←Real.rpow_mul_natCast hx.le,Real.sqrt_eq_rpow]
    norm_num
  · rw [←Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem arc_rootAction (s : Sector) {N a b n : ℕ} {w : ℝ}
    (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : n ∈ live s N a (cut N a)) (hn' : (n:ℝ) ≤ a/arcRadius N) (hw : 0 ≤ w) :
    ‖rootAction s N a b n w‖ ≤ 16000000000*arcRadius N := by
  obtain ⟨ht,hu,hv,h54,h164,h82,h59⟩ := arc_props hN
  have hv0 : 0<arcRadius N := zero_lt_one.trans_le (hu.trans hv)
  obtain ⟨_,hA,hs,_,_,_,hl⟩ := raw_parameters s hN ha hab hcap hn
  have ha0 : (0:ℝ)<a := by positivity
  have hval : amper s N n = rate s N n a*(a:ℝ)^2 :=
    (div_mul_cancel₀ _ (sq_pos_of_pos ha0).ne').symm
  have he : (a:ℝ) ≤ (arcUnit N)^82 := h82.symm ▸ Real.le_sqrt_of_sq_le hs
  have hlim : rate s N n a * a ≤ (arcUnit N)^110 := by
    apply le_of_mul_le_mul_right _ ha0
    apply le_of_mul_le_mul_right _ hv0
    calc
      _ = amper s N n * arcRadius N := by rw [hval];ring
      _ ≤ n*(N:ℝ)*arcRadius N := mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) (den_bounds s).1) hv0.le
      _ = n*arcRadius N*N := by ring
      _ ≤ a*(N:ℝ) := mul_le_mul_of_nonneg_right ((le_div_iff₀ hv0).mp hn') (by positivity)
      _ = _ := by rw [←h54,←h164];ring
  unfold rootAction
  split
  next hr =>
    rw [←h54]
    exact arch_dual hw hr ht (Real.sqrt_nonneg _) (h59.trans hl.le) he hb hval hlim
  rw [norm_zero];positivity

theorem arc_freq (s : Sector) {N a b n : ℕ}
    (hN : 2 ≤ N) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ a/arcRadius N) :
    ‖freq (segment s a b) (arg s N) n‖ ≤ 65000000000*arcRadius N := by
  obtain ⟨_,hu,hv,_⟩ := arc_props hN
  have hu0 := zero_lt_one.trans_le hu
  have hv0 := hu0.trans_le hv
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hua : U N ≤ a := hv.trans ((one_le_div hv0).mp (hn1.trans hn'))
  by_cases h : inside s N a n
  swap
  · exact (safe_sector s hN ha hab hb hcap hn hua h).trans (by linarith only [hv,hu])
  have hk : n ≤ cut N a := Nat.le_floor (hn'.trans
    (div_le_div_of_nonneg_left (by positivity) hu0 hv))
  have hnL := mem_live.mpr ⟨⟨hn,hk⟩,h⟩
  have he := freq_root_error s hN (by omega) hab hb hcap hnL
  have hs : ‖rootFreq s N a b n‖ ≤ 4*(16000000000*arcRadius N) := by
    rw [rootFreq_eq]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range 4, 16000000000*arcRadius N := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (rootTwist_le s n j)).trans
          (arc_rootAction s hN (by omega) hab hb hcap hnL hn' (by unfold grid;positivity))
      _ = _ := by simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_ofNat]
  exact (norm_le_norm_sub_add _ (rootFreq s N a b n)).trans
    ((add_le_add he hs).trans (by linarith only [hv,hu]))

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- JetUniform -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


theorem arc_block (s : Sector) {N a b : ℕ}
    (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hc : b ≤ N.sqrt) :
    |∑ m ∈ segment s a b, saw (arg s N m)| ≤
      2400000000000*arcRadius N*(1+Real.log N) := by
  let K := ⌊(a:ℝ)/arcRadius N⌋₊
  have haN := hab.trans (hc.trans (Nat.sqrt_le_self _))
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨_,hu,huv,_⟩ := arc_props hN
  have hV := hu.trans huv
  have hv := zero_lt_one.trans_le hV
  have hlog := Real.log_nonneg hN1
  have hkle : (K:ℝ) ≤ (a:ℝ)/arcRadius N := Nat.floor_le (by positivity)
  have hka : K ≤ a := by exact_mod_cast hkle.trans (div_le_self (by positivity) hV)
  have hku : (a:ℝ) < ((K:ℝ)+1)*arcRadius N := (div_lt_iff₀ hv).mp (Nat.lt_floor_add_one _)
  by_cases hk : 2 ≤ K
  · have hk1 : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hk0 := zero_lt_one.trans_le hk1
    have hcard : ((segment s a b).card:ℝ) ≤ 2*(a:ℝ) := by
      exact_mod_cast ((card_filter_le (Icc a b) (fun m => owns s m = true)).trans
        (by rw [Nat.card_Icc]; omega : (Icc a b).card ≤ 2*a))
    have hdiv : ((segment s a b).card:ℝ) / K ≤ 4 * arcRadius N := by
      rw [div_le_iff₀ hk0]
      linarith only [hcard,hku,mul_le_mul_of_nonneg_right hk1 hv.le]
    have hp : Prefix (segment s a b) (arg s N) K (65000000000*arcRadius N) := by
      intro L _ hL
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _n ∈ Icc 1 L, 65000000000*arcRadius N := by
          refine sum_le_sum fun n hn => ?_
          obtain ⟨hn1,hnL⟩ := mem_Icc.mp hn
          exact arc_freq s hN (hk.trans hka) hab hb hc hn1
            ((Nat.cast_le.mpr (hnL.trans hL)).trans hkle)
        _ = (L:ℝ) * (65000000000 * arcRadius N) := by simp [Nat.card_Icc,nsmul_eq_mul]
    have hl := Real.log_nonneg hk1
    have hl' := Real.log_le_log hk0 (by exact_mod_cast hka.trans haN : (K:ℝ) ≤ N)
    refine (signed_saw _ _ hk (by positivity) hp).trans ?_
    exact mul_le_mul (by linarith only [hdiv,hv]) (add_le_add le_rfl hl')
      (by positivity) (by positivity)
  · have hh : (K:ℝ) ≤ 1 := by exact_mod_cast (show K ≤ 1 by omega)
    refine (short_segment_bound s N a b hb).trans ?_
    linarith only [hku,hV,mul_le_mul_of_nonneg_right hh hv.le,mul_nonneg hv.le hlog]

def arcC : ℝ := 2400000000000*(2/Real.log 2)
def arcD : ℝ := 20+16*arcC

theorem arc_sector (s : Sector) {N : ℕ} (hN : 2 ≤ N) :
    |oscillation s N| ≤ arcC*arcRadius N*(1+Real.log N)^2 := by
  let f : ℕ → ℝ := fun m => if owns s m then saw (arg s N m) else 0
  let B := 2400000000000*arcRadius N*(1+Real.log N)
  have hu : 0 < arcRadius N := by unfold arcRadius; positivity
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
  have hB : 0 ≤ B := by unfold B;positivity
  have hh : ∀ i b : ℕ, b = N.sqrt/2^i → 1 ≤ b → |∑ m ∈ Icc (b/2+1) b, f m| ≤ B := by
    intro i b hb h1
    have hcap : b ≤ N.sqrt := hb.le.trans (Nat.div_le_self _ _)
    simpa only [f,segment,sum_filter] using
      arc_block s hN (show 1 ≤ b/2+1 by omega) (by omega) (by omega) hcap
  have hh' := canonical_blocks f hB N.sqrt N.sqrt ⟨0,by simp⟩ hh
  have hosc : oscillation s N = ∑ m ∈ Icc 1 N.sqrt, f m := by
    simp only [oscillation,row,sum_filter,f]
  rw [hosc]
  have ht : (Nat.log 2 N.sqrt:ℝ)+1 ≤ 2/Real.log 2*(1+Real.log N) := by
    refine (natLog_add_one_le N N.sqrt hN (Nat.sqrt_le_self _)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by
      have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity)
  refine (hh'.trans (mul_le_mul_of_nonneg_left ht hB)).trans_eq ?_
  unfold B arcC;ring

/-- Unconditional simultaneous pointwise bound; no exceptional N. -/
theorem uniform_27over82 {N : ℕ} (hN : 2 ≤ N) :
    bothErrors N ≤ arcD*(N:ℝ)^((27:ℝ)/82)*(1+Real.log N)^2 := by
  change bothErrors N ≤ arcD*arcRadius N*(1+Real.log N)^2
  have h1 : 1 ≤ N := by omega
  have hx : (1:ℝ) ≤ N := by exact_mod_cast h1
  have hu : 1 ≤ arcRadius N := Real.one_le_rpow hx (by norm_num)
  have hl := Real.log_nonneg hx
  have hc0 : 1 ≤ arcRadius N*(1+Real.log N)^2 :=
    one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ (by linarith))
  have g := fun s => arc_sector s hN
  obtain ⟨h0,h0'⟩ := abs_le.mp (g 0)
  obtain ⟨h1a,h1'⟩ := abs_le.mp (g 1)
  obtain ⟨h2,h2'⟩ := abs_le.mp (g 2)
  obtain ⟨h3,h3'⟩ := abs_le.mp (g 3)
  obtain ⟨h4,h4'⟩ := abs_le.mp (g 4)
  have hc := circle_polar h1
  have hd := abs_divisorError_add_sawSum_le N h1
  rw [plain_eq] at hd
  rw [polar_eq] at hc
  obtain ⟨ha,hb⟩ := abs_le.mp hc
  obtain ⟨he,hf⟩ := abs_le.mp hd
  unfold bothErrors arcD
  apply max_le <;> rw [abs_le] <;> constructor <;> linarith

theorem uniform_of_arc_epsilon {ε : ℝ} (hε : 245/17056 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      bothErrors N ≤ C*(N:ℝ)^(((131:ℝ)/416)+ε) := by
  let δ := (ε-245/17056)/2
  have hd : 0 < δ := by unfold δ;linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < arcD := by unfold arcD arcC;positivity
  refine ⟨arcD*(1+1/δ)^2,by positivity,fun N hN => ?_⟩
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx : (0:ℝ) < N := by positivity
  have hl := Real.log_nonneg h1
  have hlg : 1+Real.log N ≤ (1+1/δ)*(N:ℝ)^δ := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add (Real.one_le_rpow h1 hd.le) (Real.log_le_rpow_div hx.le hd)
  refine (uniform_27over82 hN).trans ?_
  calc
    _ ≤ arcD*(N:ℝ)^((27:ℝ)/82)*((1+1/δ)*(N:ℝ)^δ)^2 := by gcongr
    _ = arcD*(1+1/δ)^2*((N:ℝ)^((27:ℝ)/82)*((N:ℝ)^δ)^2) := by ring
    _ = _ := by
      rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_add hx]
      congr 2
      unfold δ
      push_cast;ring

theorem frozen_on_arc_ranges :
    (letI := Classical.propDecidable;
∃ γ : ℝ,
  Filter.Tendsto
    (fun M : ℕ => (Finset.sum (Finset.Icc 1 M) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (M : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N → (245/17056 < ε ∨ N ∉ exceptions N) →
        |(Nat.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 ≤ (N : ℤ)} : ℝ) -
          Real.pi * (N : ℝ)| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε) ∧
        |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ((Nat.divisors n).card : ℝ))) -
          ((N : ℝ) * Real.log (N : ℝ) + (2 * γ - 1) * (N : ℝ))| ≤
          C * (N : ℝ) ^ (((131 : ℝ) / 416) + ε)) := by
  refine ⟨Real.eulerMascheroniConstant,harmonic_sub_log_tendsto,fun ε he => ?_⟩
  have hh : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (245/17056 < ε ∨ N ∉ exceptions N) →
      bothErrors N ≤ C*(N:ℝ)^(((131:ℝ)/416)+ε) := by
    by_cases hwide : 245/17056 < ε
    · obtain ⟨C,hC,hbed⟩ := uniform_of_arc_epsilon hwide
      exact ⟨C,hC,fun N hN _ => hbed N hN⟩
    · refine ⟨1,one_pos,fun N hN h => ?_⟩
      have hgood := h.resolve_left hwide
      have ha : bothErrors N ≤ U N := le_of_not_gt (fun hb =>
        hgood (mem_exceptions.mpr ⟨hN,le_rfl,hb⟩))
      rw [one_mul]
      exact ha.trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith))
  obtain ⟨C,hC,hbed⟩ := hh
  exact ⟨C,hC,fun N hN h => max_le_iff.mp (hbed N hN h)⟩


end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
