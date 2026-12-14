import Conjectures.Goldbach.Huxley2003GaussCircleAndDirichletDivisor131over416.FareyUniform

/-!
Averaging the last shift with its true square-root weight lowers the inverse
threshold in the quartic derivative test. This closes the small H flank with
cutoff N^(7/22), keeping every endpoint and all five twists.
-/

/- CubicDescent3 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


set_option maxRecDepth 5000 in
theorem shift_sqrt_sum {H : ℕ} (h : 1≤ H) :
    ∑ d ∈ Icc 1 (H-1), 1 / Real.sqrt d ≤ 2*Real.sqrt H := by
  let f := fun d : ℕ => Real.sqrt ((d:ℝ)-1)
  rw [show Icc 1 (H-1) = Ico 1 H by ext i;simp only [mem_Icc,mem_Ico];omega]
  calc
    _ ≤ ∑ d ∈ Ico 1 H, 2*(f (d+1)-f d) := by
      refine sum_le_sum fun d hd => ?_
      have hd1 : (1:ℝ)≤ d := by exact_mod_cast (mem_Ico.mp hd).1
      have hd0 : 0< Real.sqrt d := Real.sqrt_pos.2 (by linarith)
      have h1 : f d ≤ Real.sqrt d := Real.sqrt_le_sqrt (by linarith)
      have h2 : f (d+1)=Real.sqrt d := by unfold f;simp
      have h3 : f d ^ 2 = (d:ℝ)-1 := Real.sq_sqrt (by linarith)
      have h4 := Real.sq_sqrt (show 0≤(d:ℝ) by positivity)
      rw [h2,div_le_iff₀ hd0]
      nlinarith [sq_nonneg (Real.sqrt d - f d)]
    _ = 2 * f H := by rw [←mul_sum,sum_Ico_sub f h];simp [f]
    _ ≤ _ := by unfold f;gcongr;linarith

set_option maxRecDepth 5000 in
theorem smooth_descent {l r : ℕ} {R Q : ℝ} {f : ℝ → ℝ}
    (hl : 1 ≤ l) (hlr : l ≤ r) (hr : (r:ℝ) ≤ 2*R) (hR : 16 ≤ R)
    (hQ : 1 ≤ Q) (hQ' : Q^2 ≤ R)
    (hshift : ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ Q^2 → l+d ≤ r →
      ‖oscFront (deltaStep f d) l (r-d)‖ ≤ 1000000000*R/Q/Real.sqrt d) :
    ‖oscFront f l r‖ ≤ 1000000000*R/Q := by
  have hq := zero_lt_one.trans_le hQ
  have hr0 : 0 < R := by linarith
  let H := ⌈Q^2⌉₊
  have hh : 0 < H := Nat.ceil_pos.mpr (by positivity)
  have hh0 : (0:ℝ)< H := by positivity
  have hh1 : Q^2 ≤ (H:ℝ) := Nat.le_ceil _
  have hh2 : (H:ℝ) ≤ 2*R := (Nat.ceil_lt_add_one (sq_nonneg Q)).le.trans (by linarith)
  let z := fun k:ℕ => e (f k)
  have hw := weyl_differencing_Icc z (fun _ => (norm_e _).le) hlr hh
  have hs : (∑ d ∈ Icc 1 (H-1), ‖∑ k ∈ (Icc l r).filter (fun k => k+d ≤ r),
      z (k+d)*star (z k)‖) ≤ (H:ℝ)*(2000000000*R/Q^2) := by
    calc
      _ ≤ ∑ _d ∈ Icc 1 (H-1), (1000000000*R/Q/Real.sqrt _d) := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
        have hd' : (d:ℝ) ≤ Q^2 := (Nat.lt_ceil.mp (by omega : d< H)).le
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
        simp_rw [div_eq_mul_one_div (1000000000*R/Q),←mul_sum]
        have hsq : Real.sqrt H ≤ (H:ℝ)/Q := by
          rw [le_div_iff₀ hq]
          calc
            _ ≤ Real.sqrt H * Real.sqrt H := by
              exact mul_le_mul_of_nonneg_left ((Real.le_sqrt hq.le hh0.le).mpr hh1) (by positivity)
            _ = _ := Real.mul_self_sqrt hh0.le
        exact (mul_le_mul_of_nonneg_left ((shift_sqrt_sum hh).trans
          (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ)≤ 2)))
            (by positivity : 0 ≤ 1000000000*R/Q)).trans_eq (by ring)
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

set_option maxRecDepth 5000 in
theorem cubic_descent {l r : ℕ} {f : ℝ → ℝ} {Q R L : ℝ}
    (hl : 1≤ l) (hlr : l ≤ r) (hr : (r:ℝ) ≤ 2*R) (hR : 16≤ R)
    (hQ : 1≤ Q) (hQ' : Q^2 ≤ R)
    (hL : 0< L) (h1 : L*Q^6 ≤ 1) (h2 : Q^2 ≤ 32*R^2*L)
    (hf : OscJet 3 f l r L) :
    ‖oscFront f l r‖ ≤ 1000000000*R/Q := by
  refine smooth_descent hl hlr hr hR hQ hQ' (fun d hd hd' hdr => ?_)
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hq0 := zero_lt_one.trans_le hQ
  have hr' : ((r-d:ℕ):ℝ) ≤ 2*R :=
    le_trans (by exact_mod_cast Nat.sub_le r d : ((r-d:ℕ):ℝ) ≤ r) hr
  have hd2 : Q*Real.sqrt d ≤ R := by
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hq0.le,hd'⟩) hq0.le).trans
      ((sq Q).symm.le.trans hQ')
  rw [div_div]
  refine osc_second (by omega) hr' (one_le_mul_of_one_le_of_one_le hQ
    (Real.one_le_sqrt.mpr hd1)) hd2 (by positivity) ?_ ?_ (shift_jet hd hdr hf)
  · rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hd' hL.le)
      (mul_le_mul_of_nonneg_left hd' (sq_nonneg Q)) (by positivity)
      (by positivity)).trans ((by ring : L*Q^2*(Q^2*Q^2) = L*Q^6).le.trans h1)
  rw [mul_pow,Real.sq_sqrt (by positivity),←mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

set_option maxRecDepth 5000 in
theorem quartic_descent {l r : ℕ} {f : ℝ → ℝ} {Q R L : ℝ}
    (hl : 1≤ l) (hlr : l ≤ r) (hr : (r:ℝ) ≤ 2*R) (hR : 16≤ R)
    (hQ : 1≤ Q) (hQ' : Q^4 ≤ R)
    (hL : 0< L) (h1 : L*Q^14 ≤ 1) (h2 : Q^4 ≤ 32*R^2*L)
    (hf : OscJet 4 f l r L) :
    ‖oscFront f l r‖ ≤ 1000000000*R/Q := by
  have hq : Q^2 ≤ R := (pow_le_pow_right₀ hQ (by decide : 2≤(4:ℕ))).trans hQ'
  refine descendOsc hl hlr hr hR hQ hq (fun d hd hd' hdr => ?_)
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hq0 := zero_lt_one.trans_le hQ
  have hr' : ((r-d:ℕ):ℝ) ≤ 2*R :=
    le_trans (by exact_mod_cast Nat.sub_le r d : ((r-d:ℕ):ℝ) ≤ r) hr
  refine cubic_descent hl (by omega) hr' hR (one_le_pow₀ hQ)
    (by rw [←pow_mul];exact hQ') (by positivity) ?_ ?_ (shift_jet hd hdr hf)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hL.le)
      (by positivity)).trans ((by ring : L*Q^2*(Q^2)^6 = L*Q^14).le.trans h1)
  rw [←mul_assoc]
  rw [←pow_mul]
  exact h2.trans (le_mul_of_one_le_right (by positivity) hd1)

end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end

/- Flank2 -/
noncomputable section
open Finset Filter
open Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
open Sierpinski1906GaussCircleOneThirdBoundAux.ExponentialSums

namespace Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp


def slat (N : ℕ) := (N:ℝ)^((1:ℝ)/440)
def notch (N : ℕ) := (slat N)^140

set_option maxRecDepth 5000 in
theorem slat_props {N : ℕ} (hN : 2≤ N) :
    1≤ slat N ∧ 1≤ U N ∧ U N≤ notch N ∧
    (slat N)^440=N ∧ (slat N)^220=Real.sqrt N ∧
    (slat N)^176 ≤ (N:ℝ)^((167:ℝ)/416) ∧
    U N ≤ (slat N)^139 ∧ notch N=(N:ℝ)^((7:ℝ)/22) := by
  have hx : (0:ℝ)< N := by positivity
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  unfold notch slat U
  refine ⟨Real.one_le_rpow h1 (by norm_num),Real.one_le_rpow h1 (by norm_num),?_,?_,?_,?_,?_,?_⟩
  · rw [←Real.rpow_mul_natCast hx.le];exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  · rw [←Real.rpow_mul_natCast hx.le]; norm_num
  · rw [←Real.rpow_mul_natCast hx.le,Real.sqrt_eq_rpow];norm_num
  · rw [←Real.rpow_mul_natCast hx.le];exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  · rw [←Real.rpow_mul_natCast hx.le];exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  · rw [←Real.rpow_mul_natCast hx.le];norm_num


set_option maxRecDepth 5000 in
theorem flank_limits {a R T Q : ℝ} (ht : 1≤ T) (hq : 1≤ Q) (hqt : Q≤ T^10)
    (ha : T^176≤ a) (hcap : a≤ T^220) (ha' : a*Q^2≤ 2*T^210) (har : R*a=T^280*Q^2) :
    Q^4≤ R ∧ a*Q^14≤ 16*R^3 ∧ R*Q^4≤ a := by
  have ht0 := zero_lt_one.trans_le ht
  have hq0 := zero_lt_one.trans_le hq
  have ha0 : 0< a := lt_of_lt_of_le (by positivity) ha
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ ha0
    rw [har]
    calc
      _ = a*Q^2*Q^2 := by ring
      _ ≤ T^220*(T^10)^2*Q^2 := by gcongr
      _ = T^240*Q^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide : 240≤(280:ℕ))) (sq_nonneg Q)
  · apply le_of_mul_le_mul_right _ (by positivity : 0< a^3)
    calc
      _ = (a*Q^2)^4*Q^6 := by ring
      _ ≤ (2*T^210)^4*Q^6 := by gcongr
      _ = 16*(T^280*Q^2)^3 := by ring
      _ = _ := by rw [←har];ring
  · apply le_of_mul_le_mul_right _ ha0
    calc
      _ = R*a*Q^4 := by ring
      _ = T^280*Q^6 := by rw [har];ring
      _ ≤ T^280*(T^10)^6 := by gcongr
      _ = T^340 := by ring
      _ ≤ T^352 := pow_le_pow_right₀ ht (by decide)
      _ = T^176*T^176 := by ring
      _ ≤ _ := by gcongr

set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
theorem flank_root_front {l r : ℕ} {w T R a Q : ℝ}
    (hl : 1 ≤ l) (hlr : l ≤ r) (hw : 0 ≤ w)
    (h1 : R/8 ≤ (l:ℝ)+w) (h2 : (r:ℝ)+w ≤ 2*R) (hR : 16 ≤ R)
    (ht : 1 ≤ T) (hq : 1 ≤ Q) (hqt : Q ≤ T^10)
    (ha : T^176 ≤ a) (hcap : a≤ T^220) (ha' : a*Q^2 ≤ 2*T^210) (har : R*a = T^280*Q^2) :
    ‖∑ p ∈ Icc l r, e (2*a*Real.sqrt R*Real.sqrt ((p:ℝ)+w))‖ ≤
      1000000000*R/Q := by
  have ht0 := zero_lt_one.trans_le ht
  have hq0 := zero_lt_one.trans_le hq
  have ha0 : 0< a := lt_of_lt_of_le (by positivity) ha
  have hr0 : 0< R := by linarith
  have hr : (r:ℝ) ≤ 2*R := by linarith
  obtain ⟨h4,hu,hd⟩ := flank_limits ht hq hqt ha hcap ha' har
  change ‖oscFront (fun t => 2*a*Real.sqrt R*Real.sqrt (t+w)) l r‖ ≤ _
  refine quartic_descent (f:=fun t => 2*a*Real.sqrt R*Real.sqrt (t+w)) (Q:=Q) (R:=R) (L:=a/(32*R^3)) hl hlr hr hR hq h4 (by positivity) ?_ ?_
    (sqrt_jet4 hl hw ha0 hr0 h1 h2)
  · field_simp
    linarith only [hu,show 0 ≤ R^3 by positivity]
  · field_simp
    linarith only [hd]
set_option maxRecDepth 5000 in
theorem flank_prefix {a b : ℕ} {A w R T Q : ℝ} {S : Finset ℕ}
    (hw : 0 ≤ w) (hR : 16 ≤ R) (ht : 1 ≤ T) (hq : 1 ≤ Q) (hqt : Q ≤ T^10)
    (ha : T^176 ≤ (a:ℝ)) (hcap : (a:ℝ)≤ T^220)
    (har : Q=1 ∨ ((a:ℝ)*Q^2≤ 2*T^210 ∧ R*a = T^280*Q^2))
    (hs : S ⊆ arch a b A w R) (hc : ∀ i ∈ S, ∀ j ∈ S, ∀ k, i ≤ k → k ≤ j → k ∈ S) :
    ‖∑ p ∈ S, e (2*(a:ℝ)*Real.sqrt R*Real.sqrt ((p:ℝ)+w))‖ ≤ 1000000000*R/Q := by
  have hr0 : 0< R := by linarith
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
  exact flank_root_front h1.1.1 hlr hw h1.2.1 h2.2.2 hR ht hq hqt ha hcap h.1 h.2

set_option maxRecDepth 5000 in
theorem flank_weighted {a b : ℕ} {A w R T Q : ℝ}
    (hw : 0 ≤ w) (hR : 16 ≤ R) (ht : 1 ≤ T) (hq : 1 ≤ Q) (hqt : Q ≤ T^10)
    (ha : T^176 ≤ (a:ℝ)) (hcap : (a:ℝ)≤ T^220) (hb : b ≤ 2*a) (hA : 0 < A)
    (har : Q=1 ∨ ((a:ℝ)*Q^2≤ 2*T^210 ∧ R*a = T^280*Q^2)) :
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
    flank_prefix hw hR ht hq hqt ha hcap har (Subset.refl S)
      (fun _ hi _ hj _ => arch_interval hA hw hi hj)
  have h1 (v : ℕ) : ‖∑ p ∈ front S v, f p‖ ≤ 1000000000*R/Q := by
    refine flank_prefix hw hR ht hq hqt ha hcap har (filter_subset _ _) ?_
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


set_option maxRecDepth 3000 in
theorem flank_dual {a b : ℕ} {A w R T G : ℝ}
    (hw : 0 ≤ w) (hR : 16 ≤ R) (ht : 1 ≤ T) (hg : 0 ≤ G)
    (ha : T^176 ≤ (a:ℝ)) (hcap : (a:ℝ)≤ T^220) (hb : b ≤ 2*a)
    (hA : A = R*(a:ℝ)^2) (har : R*a ≤ T^300) (hsmall : R*(a:ℝ)^2≤ 2*T^490 ∨ R*a≤ T^280) :
    ‖dualAction a b A w G R‖ ≤ 16000000000*T^140 := by
  have hr0 : 0 < R := by linarith
  have ht0 := zero_lt_one.trans_le ht
  have ha0 : 0 < (a:ℝ) := lt_of_lt_of_le (by positivity) ha
  have hA0 : 0 < A := by rw [hA];positivity
  let Q := max 1 (Real.sqrt (R*a)/T^140)
  have hq : 1 ≤ Q := le_max_left _ _
  have hq0 := zero_lt_one.trans_le hq
  have hqt : Q ≤ T^10 := by
    refine max_le (one_le_pow₀ ht) ?_
    rw [div_le_iff₀ (by positivity)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,har.trans_eq (by ring)⟩
  have he : Q=1 ∨ ((a:ℝ)*Q^2≤ 2*T^210 ∧ R*a = T^280*Q^2) := by
    rcases le_total (Real.sqrt (R*a)/T^140) 1 with h|h
    · exact Or.inl (max_eq_left h)
    rcases hsmall with hsmall|hsmall
    swap
    · left
      exact max_eq_left ((div_le_one (by positivity : 0< T^140)).mpr
        (Real.sqrt_le_iff.mpr ⟨by positivity,hsmall.trans_eq (by ring)⟩))
    right
    have hq2 : R*a=T^280*Q^2 := by
      unfold Q
      rw [max_eq_right h,div_pow,Real.sq_sqrt (by positivity)]
      field_simp
    refine ⟨?_,hq2⟩
    apply le_of_mul_le_mul_left _ (by positivity : 0< T^280)
    calc
      _ = R*(a:ℝ)^2 := by rw [mul_comm (a:ℝ),←mul_assoc,←hq2];ring
      _ ≤ _ := hsmall.trans_eq (by ring)
  have he' : Real.sqrt (a/R)*R ≤ Q*T^140 := by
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
  refine (mul_le_mul (flank_weighted hw hR ht hq hqt ha hcap hb hA0 he)
    (fresnel_norm hg) (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = 16000000000*(Real.sqrt (a/R)*R)/Q := by ring
    _ ≤ 16000000000*(Q*T^140)/Q := by gcongr
    _ = _ := by field_simp


set_option maxRecDepth 3000 in
theorem flank_rootAction (s : Sector) {N a b n : ℕ} {w : ℝ}
    (hN : 2 ≤ N) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : n ∈ live s N a (cut N a)) (hn' : (n:ℝ) ≤ a/notch N)
    (hsmall : (n:ℝ)*N≤ 2*(slat N)^490 ∨ (n:ℝ)*N≤ a*(slat N)^280) (hw : 0 ≤ w) :
    ‖rootAction s N a b n w‖ ≤ 16000000000*notch N := by
  obtain ⟨ht,hu,hv,h440,h220,h176,_⟩ := slat_props hN
  have hv0 : 0< notch N := zero_lt_one.trans_le (hu.trans hv)
  obtain ⟨_,_,_,_,_,_,hl⟩ := raw_parameters s hN ha hab hcap hn
  have ha0 : (0:ℝ)< a := by positivity
  have hval : amper s N n = rate s N n a*(a:ℝ)^2 :=
    (div_mul_cancel₀ _ (sq_pos_of_pos ha0).ne').symm
  have hlim : rate s N n a * a ≤ (slat N)^300 := by
    apply le_of_mul_le_mul_right _ ha0
    apply le_of_mul_le_mul_right _ hv0
    calc
      _ = amper s N n * notch N := by rw [hval];ring
      _ ≤ n*(N:ℝ)*notch N := mul_le_mul_of_nonneg_right
        (div_le_self (by positivity) (den_bounds s).1) hv0.le
      _ = n*notch N*N := by ring
      _ ≤ a*(N:ℝ) := mul_le_mul_of_nonneg_right ((le_div_iff₀ hv0).mp hn') (by positivity)
      _ = _ := by unfold notch;rw [←h440];ring
  unfold rootAction
  split
  next hr =>
    refine flank_dual hw hr ht (Real.sqrt_nonneg _) (h176.trans hl.le)
      ((by exact_mod_cast hab.trans hcap : (a:ℝ)≤ N.sqrt).trans
       ((Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N : (N.sqrt:ℝ)^2≤ N)).trans h220.ge)) hb hval hlim ?_
    rcases hsmall with h|h
    · exact Or.inl (hval.ge.trans ((div_le_self (by positivity) (den_bounds s).1).trans h))
    right
    apply le_of_mul_le_mul_right _ ha0
    calc
      _ = amper s N n := by rw [hval];ring
      _ ≤ n*(N:ℝ) := div_le_self (by positivity) (den_bounds s).1
      _ ≤ _ := h.trans_eq (by ring)
  rw [norm_zero];positivity

set_option maxRecDepth 3000 in
theorem flank_freq (s : Sector) {N a b n : ℕ}
    (hN : 2 ≤ N) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) (hcap : b ≤ N.sqrt)
    (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ a/notch N)
    (hsmall : (n:ℝ)*N≤ 2*(slat N)^490 ∨ (n:ℝ)*N≤ a*(slat N)^280) :
    ‖freq (segment s a b) (arg s N) n‖ ≤ 65000000000*notch N := by
  obtain ⟨_,hu,hv,_⟩ := slat_props hN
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
  have hs : ‖rootFreq s N a b n‖ ≤ 4*(16000000000*notch N) := by
    rw [rootFreq_eq]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range 4, 16000000000*notch N := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (rootTwist_le s n j)).trans
          (flank_rootAction s hN (by omega) hab hb hcap hnL hn' hsmall (by unfold grid;positivity))
      _ = _ := by simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_ofNat]
  exact (norm_le_norm_sub_add _ (rootFreq s N a b n)).trans
    ((add_le_add he hs).trans (by linarith only [hv,hu]))
end Huxley2003GaussCircleAndDirichletDivisor131over416.Sharp
end
