import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.CubicShift
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.ReciprocalMean

namespace RivatSargos2001
noncomputable section
open Finset Real

def curveLinear (γ q q' : ℝ) := (q/q')^(1/(γ-1))

def curveReciprocal (γ q q' : ℝ) :=
  ((γ-2)/6)*(curveLinear γ q q'*q^2-q'^2/curveLinear γ q q')

def curveLinearBound (γ : ℝ) := (1/2:ℝ)^(1/(γ-1))

private theorem curveLinear_bounds {γ q q' Q : ℝ} (hg1 : γ < 1) (hQ : 0 < Q)
    (hq₁ : Q ≤ q) (hq₂ : q ≤ 2*Q) (hq₁' : Q ≤ q') (hq₂' : q' ≤ 2*Q) :
    0 < curveLinear γ q q' ∧ curveLinear γ q q' ≤ curveLinearBound γ ∧
    1 ≤ curveLinear γ q q'*curveLinearBound γ := by
  let r := 1/(γ-1)
  have hr : r < 0 := by dsimp [r]; exact div_neg_of_pos_of_neg (by norm_num) (by linarith)
  have hq := hQ.trans_le hq₁
  have hq' := hQ.trans_le hq₁'
  have h₁ : 1/2 ≤ q/q' := by rw [le_div_iff₀ hq']; linarith
  have h₂ : q/q' ≤ 2 := by rw [div_le_iff₀ hq']; linarith
  refine ⟨Real.rpow_pos_of_pos (div_pos hq hq') _,Real.rpow_le_rpow_of_nonpos (by norm_num) h₁ hr.le,?_⟩
  have he : (2:ℝ)^r*(1/2:ℝ)^r = 1 := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  rw [← he]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (div_pos hq hq') h₂ hr.le) (by positivity)

theorem curveReciprocal_bound {γ q q' Q : ℝ} (hg1 : γ < 1) (hQ : 0 < Q)
    (hq₁ : Q ≤ q) (hq₂ : q ≤ 2*Q) (hq₁' : Q ≤ q') (hq₂' : q' ≤ 2*Q) :
    |curveReciprocal γ q q'| ≤ 8*|(γ-2)/6| * curveLinearBound γ*Q^2 := by
  obtain ⟨hA,hAu,hAl⟩ := curveLinear_bounds hg1 hQ hq₁ hq₂ hq₁' hq₂'
  have hK : 0 ≤ curveLinearBound γ := hA.le.trans hAu
  have h₁ : (curveLinear γ q q')*q^2 ≤ curveLinearBound γ*(2*Q)^2 :=
    mul_le_mul hAu (pow_le_pow_left₀ (hQ.trans_le hq₁).le hq₂ 2) (sq_nonneg _) hK
  have hi : 1/(curveLinear γ q q') ≤ curveLinearBound γ := (div_le_iff₀ hA).mpr (by rwa [mul_comm])
  have h₂ : q'^2/curveLinear γ q q' ≤ (2*Q)^2*curveLinearBound γ := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (pow_le_pow_left₀ (hQ.trans_le hq₁').le hq₂' 2) hi (by positivity) (by positivity)
  rw [curveReciprocal,abs_mul]
  have ha : 0 ≤ curveLinear γ q q'*q^2 := by positivity
  have hb : 0 ≤ q'^2/curveLinear γ q q' := by positivity
  have hdiff : |curveLinear γ q q'*q^2-q'^2/curveLinear γ q q'| ≤ 8*curveLinearBound γ*Q^2 :=
    abs_le.mpr ⟨by linarith only [ha,h₂,mul_nonneg hK (sq_nonneg Q)],
      by linarith only [hb,h₁,mul_nonneg hK (sq_nonneg Q)]⟩
  exact (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans_eq (by ring)

def curveErrorBound (γ : ℝ) :=
  let r := 1/(γ-1)
  let k := (γ-1)*(γ-2)/6
  let C := (-r)*(1-r)*k^2
  let a := curveLinearBound γ
  let b := |(γ-2)/6|
  let P := ((-r)*(1/4:ℝ)^(r-1))/(2*γ)
  let E := 4*b*a
  (1+E)*(P+16*C*(1+a)) + E*(4*b*(1+a))

/-- Uniform distance to the reciprocal curve for the entire dyadic box. -/
theorem cubicShift_dist_curve {γ q q' m n Q M Δ : ℝ} (hg : 0 < γ) (hg1 : γ < 1)
    (hQ : 0 < Q) (hQM : Q ≤ M) (hΔ : 0 ≤ Δ)
    (hq₁ : Q ≤ q) (hq₂ : q ≤ 2*Q) (hq₁' : Q ≤ q') (hq₂' : q' ≤ 2*Q)
    (hm₁ : M ≤ m) (hm₂ : m ≤ 2*M) (hn₁ : M ≤ n) (hn₂ : n ≤ 2*M)
    (hclose : |cubicShift γ q m-cubicShift γ q' n| ≤ Δ*Q*M^(γ-1)) :
    |n-(curveLinear γ q q'*m+curveReciprocal γ q q'/m)| ≤
      curveErrorBound γ*(Δ*M+Q^4/M^3) := by
  let r := 1/(γ-1)
  let b := |(γ-2)/6|
  let k := (γ-1)*(γ-2)/6
  let C := (-r)*(1-r)*k^2
  let A := curveLinear γ q q'
  let K := curveLinearBound γ
  let P := ((-r)*(1/4:ℝ)^(r-1))/(2*γ)
  let E := 4*b*K
  let F := 4*b*(1+K)
  let Y := Q^4/M^3
  let X := Δ*M
  let W := 16*C*(1+K)
  let u := M*((-r)*(1/4:ℝ)^(r-1))*(Δ/(2*γ))+C*q'^4/n^3+A*(C*q^4/m^3)
  have hM := hQ.trans_le hQM
  have hm := hM.trans_le hm₁
  have hn := hM.trans_le hn₁
  have hq := hQ.trans_le hq₁
  have hq' := hQ.trans_le hq₁'
  obtain ⟨hA,hAu,hAl⟩ := curveLinear_bounds hg1 hQ hq₁ hq₂ hq₁' hq₂'
  change 0 < A at hA
  change A ≤ K at hAu
  change 1 ≤ A*K at hAl
  have hK := hA.trans_le hAu
  have hr : r < 0 := by dsimp [r]; exact div_neg_of_pos_of_neg (by norm_num) (by linarith)
  have hr₁ : 0 < 1-r := by linarith
  have hr₀ := neg_pos.mpr hr
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : 0 ≤ b := abs_nonneg _
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hX : 0 ≤ X := mul_nonneg hΔ hM.le
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have qu {a t : ℝ} (ha : 0 < a) (ha' : a ≤ 2*Q) (ht : M ≤ t) :
      a^4/t^3 ≤ 16*Y ∧ a^2/t ≤ 4*Q^2/M := by
    constructor
    · apply (div_le_div₀ (by positivity) (pow_le_pow_left₀ ha.le ha' 4)
        (by positivity) (pow_le_pow_left₀ hM.le ht 3)).trans_eq
      dsimp [Y]; ring
    · apply (div_le_div₀ (by positivity) (pow_le_pow_left₀ ha.le ha' 2) hM ht).trans_eq
      ring
  obtain ⟨hqu,hqu₂⟩ := qu hq hq₂ hm₁
  obtain ⟨hrv,hrv₂⟩ := qu hq' hq₂' hn₁
  have hu : u ≤ P*X+W*Y := by
    have h₁ : C*q'^4/n^3 ≤ C*(16*Y) := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrv hC
    have h₂ : A*(C*q^4/m^3) ≤ K*(C*(16*Y)) := by
      rw [mul_div_assoc]
      exact mul_le_mul hAu (mul_le_mul_of_nonneg_left hqu hC) (by positivity) hK.le
    dsimp [u]
    have he : M*((-r)*(1/4:ℝ)^(r-1))*(Δ/(2*γ)) = P*X := by dsimp [P,X]; ring
    rw [he]
    dsimp [W]
    linarith only [h₁,h₂]
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have hprod : M^2 ≤ n*A*m*K := by
    calc
      M^2 ≤ n*m := by rw [pow_two]; exact mul_le_mul hn₁ hm₁ hM.le hn.le
      _ ≤ n*m*(A*K) := le_mul_of_one_le_right (by positivity) hAl
      _ = _ := by ring
  have hR : b*q'^2/(n*A*m) ≤ E*(Q^2/M^2) := by
    have h₁ : 1/(n*A*m) ≤ K/M^2 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [hprod])
    have h₂ := mul_le_mul (pow_le_pow_left₀ hq'.le hq₂' 2) h₁ (by positivity) (sq_nonneg _)
    apply le_trans _ ((mul_le_mul_of_nonneg_left h₂ hb).trans_eq (by dsimp [E]; ring))
    ring_nf
    exact le_rfl
  have hR₀ : 0 ≤ b*q'^2/(n*A*m) := by positivity
  have hR' : b*q'^2/(n*A*m) ≤ E := hR.trans (mul_le_of_le_one_right hE
    ((div_le_one (by positivity)).mpr (pow_le_pow_left₀ hQ.le hQM 2)))
  have hinner : b*(A*q^2/m+q'^2/n) ≤ F*(Q^2/M) := by
    have h₁ : A*q^2/m ≤ K*(4*Q^2/M) := by rw [mul_div_assoc]; exact mul_le_mul hAu hqu₂ (by positivity) hK.le
    exact (mul_le_mul_of_nonneg_left (add_le_add h₁ hrv₂) hb).trans_eq (by dsimp [F]; ring)
  have huR := mul_le_mul hR' hu hu₀ hE
  have hRi := mul_le_mul hR hinner (by positivity) (by positivity)
  have hQe : E*(Q^2/M^2)*(F*(Q^2/M)) = E*F*Y := by dsimp [Y]; ring
  rw [hQe] at hRi
  apply (cubicShift_pair_to_curve hg hg1 hQ hM hq₁ hq₁' hq₂' hm₁ hm₂ hn₁ hn₂ hclose).trans
  change u+b*q'^2/(n*A*m)*(u+b*(A*q^2/m+q'^2/n)) ≤ ((1+E)*(P+W)+E*F)*(X+Y)
  nlinarith only [hu,huR,hRi,mul_nonneg hP hY,mul_nonneg hW hX,
    mul_nonneg hE (mul_nonneg hP hY),mul_nonneg hE (mul_nonneg hW hX),mul_nonneg (mul_nonneg hE hF) hX]

theorem curveErrorBound_nonneg {γ : ℝ} (hg : 0 < γ) (hg1 : γ < 1) : 0 ≤ curveErrorBound γ := by
  have hr : 1/(γ-1) < 0 := div_neg_of_pos_of_neg (by norm_num) (by linarith)
  have h₁ := neg_pos.mpr hr
  have h₂ : 0 < 1-1/(γ-1) := by linarith
  have hA : 0 < curveLinearBound γ := by dsimp [curveLinearBound]; positivity
  dsimp [curveErrorBound]
  positivity

private theorem integer_window_count (I : Finset ℕ) {x W : ℝ} (hW : 0 ≤ W) :
    ((I.filter (fun n : ℕ => |(n:ℝ)-x| ≤ W)).card:ℝ) ≤
      (1+2*W)*(if nearestDistance x ≤ W then 1 else 0) := by
  classical
  let t := I.filter (fun n : ℕ => |(n:ℝ)-x| ≤ W)
  by_cases hh : nearestDistance x ≤ W
  · rw [ite_eq_left hh,mul_one]
    apply (PSScratch.HBSpacing.card_le_of_separated t (fun n : ℕ => (n:ℝ))
      (y := x) (d := 1) hW (by norm_num) (fun i hi => (mem_filter.mp hi).2) _).trans_eq
    · ring
    · intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with hl | hr
      · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hl.le) : (i:ℝ)-j ≤ 0)]
        have h : (i:ℝ)+1 ≤ j := by exact_mod_cast hl
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hr.le) : 0 ≤ (i:ℝ)-j)]
        have h : (j:ℝ)+1 ≤ i := by exact_mod_cast hr
        linarith
  · rw [ite_eq_right hh,mul_zero]
    change (t.card:ℝ) ≤ 0
    have he : t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      apply hh
      apply nearestDistance_le_iff.mpr
      refine ⟨(n:ℤ),?_⟩
      simpa only [Int.cast_natCast,abs_sub_comm x] using (mem_filter.mp hn).2
    simp [he]

/-- Projection of the four-variable spacing count to the actual family
    of reciprocal curves. The multiplicity counts all integer endpoints. -/
theorem cubicShiftNear_le_curveHits {γ Δ : ℝ} {M Q : ℕ}
    (hg : 0 < γ) (hg1 : γ < 1) (hQ : 0 < Q) (hQM : Q ≤ M) (hΔ : 0 ≤ Δ) :
    let W := curveErrorBound γ*(Δ*M+(Q:ℝ)^4/(M:ℝ)^3)
    ((cubicShiftNear M Q γ Δ).card:ℝ) ≤ (1+2*W)*
      curveHitCount M Q (1/(γ-1)) W (fun p => curveReciprocal γ p.1 p.2) := by
  classical
  intro W
  let pset := Icc Q (2*Q) ×ˢ Icc Q (2*Q)
  let I := Ioc M (2*M)
  let x := fun (p : ℕ × ℕ) (m : ℕ) => curveLinear γ p.1 p.2*m+curveReciprocal γ p.1 p.2/m
  let F := (pset ×ˢ (I ×ˢ I)).filter (fun z : (ℕ × ℕ) × (ℕ × ℕ) => |(z.2.2:ℝ)-x z.1 z.2.1| ≤ W)
  have hqr : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hqmr : (Q:ℝ) ≤ M := by exact_mod_cast hQM
  have hW : 0 ≤ W := by dsimp [W]; exact mul_nonneg (curveErrorBound_nonneg hg hg1) (by positivity)
  have hsub : cubicShiftNear M Q γ Δ ⊆ F := by
    intro z hz
    obtain ⟨hz,hnear⟩ := mem_filter.mp hz
    obtain ⟨hq,hm⟩ := mem_product.mp hz
    obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
    obtain ⟨hm₁,hm₂⟩ := mem_product.mp hm
    have q₁ := mem_Ico.mp hq₁
    have q₂ := mem_Ico.mp hq₂
    have m₁ := mem_Ioc.mp hm₁
    have m₂ := mem_Ioc.mp hm₂
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨q₁.1,q₁.2.le⟩,
      mem_Icc.mpr ⟨q₂.1,q₂.2.le⟩⟩,hm⟩,?_⟩
    exact cubicShift_dist_curve hg hg1 hqr hqmr hΔ (by exact_mod_cast q₁.1) (by exact_mod_cast q₁.2.le)
      (by exact_mod_cast q₂.1) (by exact_mod_cast q₂.2.le) (by exact_mod_cast m₁.1.le)
      (by exact_mod_cast m₁.2) (by exact_mod_cast m₂.1.le) (by exact_mod_cast m₂.2) hnear
  have hcard : (F.card:ℝ) = ∑ p ∈ pset, ∑ m ∈ I, ((I.filter (fun n : ℕ => |(n:ℝ)-x p m| ≤ W)).card:ℝ) := by
    change (((pset ×ˢ (I ×ˢ I)).filter _).card:ℝ) = _
    simp_rw [← sum_boole]
    rw [sum_product]
    apply sum_congr rfl
    intro p _
    rw [sum_product]
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  rw [hcard]
  apply (sum_le_sum (fun p (_ : p ∈ pset) => sum_le_sum (fun m (_ : m ∈ I) => integer_window_count I (x := x p m) hW))).trans_eq
  rw [curveHitCount,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← mul_sum]
  congr 1
  exact sum_boole _ _ 

def shiftCurvature (γ : ℝ) := 8*|(γ-2)/6| * curveLinearBound γ

def curveSpacingConstant (r t : ℝ) (L : ℕ) :=
  12+3*((9*Real.pi^2/2)*(24+6*curveFrequencyConstant r t L))

private theorem curveHitCount_trivial {M Q : ℕ} {r V : ℝ} {β : ℕ × ℕ → ℝ} (hQ : 0 < Q) :
    curveHitCount M Q r V β ≤ 4*(M:ℝ)*(Q:ℝ)^2 := by
  let s := Icc Q (2*Q) ×ˢ Icc Q (2*Q)
  have h (p : ℕ × ℕ) : (((Ioc M (2*M)).filter (fun m : ℕ => nearestDistance (((p.1:ℝ)/p.2)^r*m+β p/m) ≤ V)).card:ℝ) ≤ M := by
    apply (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans_eq
    simp [two_mul]
  apply (sum_le_sum (g := fun _ => (M:ℝ)) (s := s) (fun p _ => h p)).trans
  simp only [s,sum_const,card_product,Nat.card_Icc,nsmul_eq_mul]
  rw [show 2*Q+1-Q=Q+1 by omega]
  push_cast
  have hq : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ (Q:ℝ)+1)
    (by linarith : (Q:ℝ)+1 ≤ 2*Q) 2) (Nat.cast_nonneg (α := ℝ) M)
  linarith only [hh]

private theorem curveHitCount_with_multiplicity {r t V : ℝ} {Q M L J : ℕ} (β : ℕ × ℕ → ℝ)
    (hr : r < 0) (ht : 0 ≤ t) (hV : 0 ≤ V) (hQ : 0 < Q) (hQM : Q ≤ M)
    (hL : 1+(1/2:ℝ)^r ≤ L) (hJ : (M:ℝ) ≤ (2:ℝ)^J)
    (hpow : (Q:ℝ)^5 ≤ (M:ℝ)^3) (hsize : 2*t*(Q:ℝ)^3 ≤ (M:ℝ)^2)
    (hb : ∀ p ∈ Icc Q (2*Q) ×ˢ Icc Q (2*Q), |β p| ≤ t*(Q:ℝ)^2) :
    (1+2*V)*curveHitCount M Q r V β ≤
      curveSpacingConstant r t L*((J:ℝ)+1)^2*curveLog L Q*((M:ℝ)*Q+V*M*(Q:ℝ)^2) := by
  have hL' : 0 < L := by exact_mod_cast (show 0 < (L:ℝ) by linarith only [hL,Real.rpow_pos_of_pos (by norm_num : 0 < (1/2:ℝ)) r])
  let N := (M:ℝ)*Q+V*M*(Q:ℝ)^2
  let B := ((J:ℝ)+1)^2*curveLog L Q
  let C := (9*Real.pi^2/2)*(24+6*curveFrequencyConstant r t L)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hC : 0 ≤ C := by have h := curveFrequencyConstant_nonneg (t := t) (L := L) hr; dsimp [C]; positivity
  have hB : 1 ≤ B := by
    apply one_le_mul_of_one_le_of_one_le _ (curveLog_one_le hL' hQ)
    apply one_le_pow₀; linarith only [Nat.cast_nonneg (α := ℝ) J]
  have hN' : N ≤ B*N := le_mul_of_one_le_left hN hB
  have hBN : 0 ≤ B*N := mul_nonneg (zero_le_one.trans hB) hN
  have hrhs : curveSpacingConstant r t L*((J:ℝ)+1)^2*curveLog L Q*((M:ℝ)*Q+V*M*(Q:ℝ)^2) = (12+3*C)*(B*N) := by
    dsimp [curveSpacingConstant,C,B,N]; ring
  rw [hrhs]
  by_cases hV₁ : V ≤ 1
  · have h := (curveHitCount_spacing β hr ht hV hV₁ hQ hQM hL hJ hpow hsize hb).trans
      (curveCountBound_diagonal_volume hr hV hQ hL')
    have hh : curveHitCount M Q r V β ≤ C*(B*N) := h.trans_eq (by dsimp [C,B,N]; ring)
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+2*V)).trans
    have hcBN := mul_nonneg hC hBN
    linarith only [mul_le_mul_of_nonneg_right hV₁ hcBN,hBN]
  · have h := mul_le_mul_of_nonneg_left (curveHitCount_trivial (M := M) (r := r) (V := V) (β := β) hQ)
      (by positivity : 0 ≤ 1+2*V)
    apply h.trans
    have hh := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hV₁)) (by positivity : 0 ≤ (M:ℝ)*(Q:ℝ)^2)
    have hN₁ : V*M*(Q:ℝ)^2 ≤ N := le_add_of_nonneg_left (by positivity)
    nlinarith only [hh,hN₁,hN',mul_nonneg hC hBN]

private theorem shiftNear_trivial {M Q : ℕ} {γ V : ℝ} :
    ((shiftNear M Q γ V).card:ℝ) ≤ ((M:ℝ)*Q)^2 := by
  apply (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans_eq
  simp only [shiftPairs,card_product,Nat.card_Ico,Nat.card_Ioc]
  rw [show 2*M-M=M by omega,show 2*Q-Q=Q by omega]
  push_cast
  ring

/-- Unconditional Fouvry--Iwaniec spacing for all shifts Q⁵ ≤ M³.
    The constants depend only on γ and the displayed integral bound L. -/
theorem fouvryIwaniec_shift_spacing {γ Δ : ℝ} {M Q L J : ℕ}
    (hg : 0 < γ) (hg1 : γ < 1) (hΔ : 0 ≤ Δ) (hQ : 0 < Q) (hQM : 4*Q ≤ M)
    (hpow : (Q:ℝ)^5 ≤ (M:ℝ)^3) (hL : 1+(1/2:ℝ)^(1/(γ-1)) ≤ L) (hJ : (M:ℝ) ≤ (2:ℝ)^J) :
    let r := 1/(γ-1)
    let t := shiftCurvature γ
    let C := curveErrorBound γ
    let E := cubicSpacingConstant γ
    ((shiftNear M Q γ (Δ*Q*(M:ℝ)^(γ-1))).card:ℝ) ≤
      ((2*t)^10+curveSpacingConstant r t L*(1+C*(1+E)))*
        ((J:ℝ)+1)^2*curveLog L Q*((M:ℝ)*Q+Δ*(M:ℝ)^2*(Q:ℝ)^2) := by
  intro r t C E
  have hM : 0 < M := by omega
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hqmr : (Q:ℝ) ≤ M := by exact_mod_cast (show Q ≤ M by omega)
  have hr : r < 0 := by dsimp [r]; exact div_neg_of_pos_of_neg (by norm_num) (by linarith)
  have hL' : 0 < L := by exact_mod_cast (show 0 < (L:ℝ) by linarith only [hL,Real.rpow_pos_of_pos (by norm_num : 0 < (1/2:ℝ)) r])
  have hC : 0 ≤ C := curveErrorBound_nonneg hg hg1
  have hK : 0 < curveLinearBound γ := by dsimp [curveLinearBound]; positivity
  have ht : 0 ≤ t := by dsimp [t,shiftCurvature]; positivity
  have h₁ : 0 < 1-γ := by linarith
  have h₂ : 0 < 2-γ := by linarith
  have h₃ : 0 < 3-γ := by linarith
  have h₄ : 0 < 4-γ := by linarith
  have hE : 0 ≤ E := by dsimp [E,cubicSpacingConstant]; positivity
  let P := curveSpacingConstant r t L
  let B := ((J:ℝ)+1)^2*curveLog L Q
  let N := (M:ℝ)*Q+Δ*(M:ℝ)^2*(Q:ℝ)^2
  have hP : 0 ≤ P := by
    have h := curveFrequencyConstant_nonneg (t := t) (L := L) hr
    dsimp [P,curveSpacingConstant]; positivity
  have hB : 1 ≤ B := by
    apply one_le_mul_of_one_le_of_one_le _ (curveLog_one_le hL' hQ)
    apply one_le_pow₀; linarith only [Nat.cast_nonneg (α := ℝ) J]
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hNB := mul_nonneg (zero_le_one.trans hB) hN
  have hN' := le_mul_of_one_le_left hN hB
  have hR : ((2*t)^10+P*(1+C*(1+E)))*((J:ℝ)+1)^2*curveLog L Q*N =
      ((2*t)^10+P*(1+C*(1+E)))*(B*N) := by dsimp [B]; ring
  rw [hR]
  by_cases hbig : (2*t)^5 ≤ M
  · have hsize : 2*t*(Q:ℝ)^3 ≤ (M:ℝ)^2 := by
      have h := mul_le_mul hbig (pow_le_pow_left₀ (by positivity) hpow 3) (by positivity) hm.le
      apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (by positivity : 0 ≤ (M:ℝ)^2)
      nlinarith only [h]
    let U := Δ+E*(Q:ℝ)^4/(M:ℝ)^4
    let W := C*(U*M+(Q:ℝ)^4/(M:ℝ)^3)
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have hW : 0 ≤ W := by dsimp [W]; positivity
    let β := fun p : ℕ × ℕ => curveReciprocal γ p.1 p.2
    have hb (p : ℕ × ℕ) (hp : p ∈ Icc Q (2*Q) ×ˢ Icc Q (2*Q)) : |β p| ≤ t*(Q:ℝ)^2 := by
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      exact curveReciprocal_bound hg1 hq (by exact_mod_cast (mem_Icc.mp ha).1) (by exact_mod_cast (mem_Icc.mp ha).2)
        (by exact_mod_cast (mem_Icc.mp hb).1) (by exact_mod_cast (mem_Icc.mp hb).2)
    have hshift : ((shiftNear M Q γ (Δ*Q*(M:ℝ)^(γ-1))).card:ℝ) ≤ (cubicShiftNear M Q γ U).card :=
      Nat.cast_le.mpr (card_le_card (shiftNear_subset_cubic (Δ := Δ) hg hg1 hQ hQM))
    apply hshift.trans ((cubicShiftNear_le_curveHits hg hg1 hQ (by omega : Q ≤ M) hU).trans _)
    apply (curveHitCount_with_multiplicity β hr ht hW hQ (by omega : Q ≤ M) hL hJ hpow hsize hb).trans
    have he : W*(M:ℝ)*(Q:ℝ)^2 = C*(Δ*(M:ℝ)^2*(Q:ℝ)^2+(E+1)*(Q:ℝ)^6/(M:ℝ)^2) := by
      dsimp [W,U]
      field_simp [hm.ne']
      ring
    have hratio : (Q:ℝ)^6/(M:ℝ)^2 ≤ (M:ℝ)*Q := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hpow hq.le]
    have hvol : (M:ℝ)*Q + W*M*(Q:ℝ)^2 ≤ (1+C*(1+E))*N := by
      rw [he,mul_div_assoc (E+1)]
      dsimp [N]
      have hTerm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ E+1)) hC
      nlinarith only [hTerm,mul_nonneg (mul_nonneg hC hE) (show 0 ≤ Δ*(M:ℝ)^2*(Q:ℝ)^2 by positivity),
        show 0 ≤ Δ*(M:ℝ)^2*(Q:ℝ)^2 by positivity]
    have hbound := mul_le_mul_of_nonneg_left hvol (mul_nonneg hP (zero_le_one.trans hB))
    change P*((J:ℝ)+1)^2*curveLog L Q*((M:ℝ)*Q+W*M*(Q:ℝ)^2) ≤ _
    rw [show P*((J:ℝ)+1)^2*curveLog L Q=P*B by dsimp [B]; ring]
    linarith only [hbound,mul_nonneg (show 0 ≤ (2*t)^10 by positivity) hNB]
  · have hsmall := (lt_of_not_ge hbig).le
    have hM₂ : (M:ℝ)^2 ≤ (2*t)^10 := by
      convert pow_le_pow_left₀ hm.le hsmall 2 using 1
      ring
    have hMQ : (M:ℝ)*Q ≤ (2*t)^10 := by
      apply le_trans _ hM₂; rw [pow_two]; exact mul_le_mul_of_nonneg_left hqmr hm.le
    have hMQ' : (M:ℝ)*Q ≤ B*N := (le_add_of_nonneg_right (by positivity) : (M:ℝ)*Q ≤ N).trans hN'
    apply shiftNear_trivial.trans
    have h := mul_le_mul hMQ hMQ' (mul_nonneg hm.le hq.le) (by positivity)
    nlinarith only [h,mul_nonneg (mul_nonneg hP (by positivity : 0 ≤ 1+C*(1+E))) hNB]

/-- The cross-shift spacing estimate at the shift length used in the
    four-term three-variable exponential-sum bound. All logarithmic
    factors and the constant are uniform in M, Q and Δ. -/
theorem fouvryIwaniec_spacing_three_fifths {γ : ℝ} (hg : 0 < γ) (hg1 : γ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {M Q : ℕ} {Δ : ℝ}, 0 < Q → Q ≤ M →
      (Q:ℝ)^5 ≤ (M:ℝ)^3 → 0 ≤ Δ →
      ((shiftNear M Q γ (Δ*Q*(M:ℝ)^(γ-1))).card:ℝ) ≤
        K*(1+Real.log (2*(M:ℝ)))^3*((M:ℝ)*Q+Δ*((M:ℝ)*Q)^2) := by
  let r := 1/(γ-1)
  let L := ⌈1+(1/2:ℝ)^r⌉₊
  let t := shiftCurvature γ
  let C := curveErrorBound γ
  let E := cubicSpacingConstant γ
  let D := (2*t)^10+curveSpacingConstant r t L*(1+C*(1+E))
  have hL : 1+(1/2:ℝ)^r ≤ L := Nat.le_ceil _
  have hLr : 1 ≤ (L:ℝ) := by linarith only [hL,Real.rpow_pos_of_pos (by norm_num : 0 < (1/2:ℝ)) r]
  have hLlog := Real.log_nonneg hLr
  have hr : r < 0 := by dsimp [r]; exact div_neg_of_pos_of_neg (by norm_num) (by linarith)
  have hC : 0 ≤ C := curveErrorBound_nonneg hg hg1
  have h₁ : 0 < 1-γ := by linarith
  have h₂ : 0 < 2-γ := by linarith
  have h₃ : 0 < 3-γ := by linarith
  have h₄ : 0 < 4-γ := by linarith
  have hE : 0 ≤ E := by dsimp [E,cubicSpacingConstant]; positivity
  have hF : 0 ≤ curveFrequencyConstant r t L := curveFrequencyConstant_nonneg hr
  have hD : 0 ≤ D := by dsimp [D,curveSpacingConstant]; positivity
  let R := 2+1/Real.log 2
  let T := 2+Real.log L
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR : 0 < R := by dsimp [R]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  let K := 1024+D*R^2*T
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro M Q Δ hQ hQM hpow hΔ
  have hM := hQ.trans_le hQM
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm₁ : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hqmr : (Q:ℝ) ≤ M := by exact_mod_cast hQM
  let X := 1+Real.log (2*(M:ℝ))
  let N := (M:ℝ)*Q+Δ*((M:ℝ)*Q)^2
  have hX : 1 ≤ X := by
    have h := Real.log_nonneg (show 1 ≤ 2*(M:ℝ) by linarith)
    dsimp [X]; linarith
  have hX₃ : 1 ≤ X^3 := one_le_pow₀ hX
  have hN : 0 ≤ N := by dsimp [N]; positivity
  change _ ≤ K*X^3*N
  by_cases hfour : 4*Q ≤ M
  · let j := Nat.log 2 M
    let J := j+1
    have hJ : (M:ℝ) ≤ (2:ℝ)^J := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) M).le
    have hp : (2:ℝ)^j ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 hM.ne'
    have hj : (j:ℝ)*Real.log 2 ≤ Real.log M := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hp
    have hlm : Real.log M ≤ Real.log (2*(M:ℝ)) := Real.log_le_log hm (by linarith)
    have hjp : (j:ℝ) ≤ X/Real.log 2 := (le_div_iff₀ hlog).mpr (by dsimp [X]; linarith only [hj,hlm])
    have hjR : (J:ℝ)+1 ≤ R*X := by
      dsimp [J,R]; push_cast; simp only [div_eq_mul_inv] at hjp ⊢; linarith only [hjp,hX]
    have hlogQ : Real.log (2*(Q:ℝ)) ≤ Real.log (2*(M:ℝ)) := Real.log_le_log (by positivity) (by linarith)
    have hlogLQ : Real.log (2*(L*Q:ℕ)) = Real.log L + Real.log (2*(Q:ℝ)) := by
      rw [← Real.log_mul (by linarith : (L:ℝ) ≠ 0) (by positivity)]
      push_cast
      ring_nf
    have hlT : curveLog L Q ≤ T*X := by
      dsimp [curveLog,T]
      rw [hlogLQ]
      have h := le_mul_of_one_le_right hLlog hX
      dsimp [X] at h ⊢
      linarith only [h,hlogQ]
    have hs := fouvryIwaniec_shift_spacing hg hg1 hΔ hQ hfour hpow hL hJ
    change _ ≤ D*((J:ℝ)+1)^2*curveLog L Q*((M:ℝ)*Q+Δ*(M:ℝ)^2*(Q:ℝ)^2) at hs
    rw [show Δ*(M:ℝ)^2*(Q:ℝ)^2=Δ*((M:ℝ)*Q)^2 by ring] at hs
    apply hs.trans
    apply mul_le_mul_of_nonneg_right _ hN
    have hlogs := mul_le_mul (pow_le_pow_left₀ (by positivity : 0 ≤ (J:ℝ)+1) hjR 2) hlT
      (zero_le_one.trans (curveLog_one_le (by exact_mod_cast hLr) hQ)) (sq_nonneg (R*X))
    have hh := mul_le_mul_of_nonneg_left hlogs hD
    dsimp [K]
    nlinarith only [hh,show 0 ≤ X^3 by positivity]
  · have hlt : (M:ℝ) < 4*Q := by exact_mod_cast (lt_of_not_ge hfour)
    have h := pow_lt_pow_left₀ hlt hm.le (by decide : 5 ≠ 0)
    have hM₂ : (M:ℝ)^2 ≤ 1024 := by
      apply le_of_mul_le_mul_right (a := (M:ℝ)^3) _ (by positivity)
      nlinarith only [h,hpow]
    have hMQ : (M:ℝ)*Q ≤ 1024 := (mul_le_mul_of_nonneg_left hqmr hm.le).trans (by linarith only [hM₂])
    have hN₁ : (M:ℝ)*Q ≤ N := le_add_of_nonneg_right (by positivity)
    have hK₁ : 1024 ≤ K := by dsimp [K]; exact le_add_of_nonneg_right (by positivity)
    have hK₂ : 1024 ≤ K*X^3 := hK₁.trans (le_mul_of_one_le_right hK.le hX₃)
    apply shiftNear_trivial.trans
    rw [pow_two]
    exact mul_le_mul (hMQ.trans hK₂) hN₁ (mul_nonneg hm.le hq.le) (by positivity)

end
end RivatSargos2001
