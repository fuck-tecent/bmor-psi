import Conjectures.Cuts.Task31e1f893f221331ee19710f3

namespace RivatSargos2001
noncomputable section
open Finset Real

/-- The Weyl shift of the power function from Fouvry-Iwaniec Proposition 2. -/
def symmetricShift (γ q m : ℝ) := (m+q)^γ - (m-q)^γ

theorem symmetricShift_separation {γ q M u v : ℝ}
    (hg : 0 < γ) (hg1 : γ < 1) (hq : 0 < q) (hqM : q < M)
    (hu : M ≤ u) (hv : v ≤ 2*M) (huv : u < v) :
    (γ*(1-γ)*(2*q)*(3*M)^(γ-2))*(v-u) ≤ symmetricShift γ q u - symmetricShift γ q v := by
  have hM : 0 < M := hq.trans hqM
  let D := fun x : ℝ => γ*(x+q)^(γ-1) - γ*(x-q)^(γ-1)
  have hD {x : ℝ} (hx : M ≤ x) : HasDerivAt (symmetricShift γ q) (D x) x := by
    have hp := (Real.hasDerivAt_rpow_const (p := γ) (x := x+q) (Or.inl (by linarith))).comp x ((hasDerivAt_id x).add_const q)
    have hm := (Real.hasDerivAt_rpow_const (p := γ) (x := x-q) (Or.inl (by linarith))).comp x ((hasDerivAt_id x).sub_const q)
    change HasDerivAt (fun t : ℝ => (t+q)^γ - (t-q)^γ) (γ*(x+q)^(γ-1) - γ*(x-q)^(γ-1)) x
    simpa [Function.comp_def,Pi.sub_def] using hp.sub hm
  obtain ⟨x,hx,hxD⟩ := exists_hasDerivAt_eq_slope (symmetricShift γ q) D huv
    (fun x hx => (hD (hu.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hD (hu.trans hx.1.le))
  have hx₁ : 0 < x-q := by linarith [hx.1]
  have hdiff : x-q < x+q := by linarith
  let D₂ := fun t : ℝ => (γ-1)*t^(γ-2)
  have hD₂ {t : ℝ} (ht : 0 < t) : HasDerivAt (fun r : ℝ => r^(γ-1)) (D₂ t) t := by
    simpa only [D₂,show γ-1-1=γ-2 by ring] using
      (Real.hasDerivAt_rpow_const (p := γ-1) (x := t) (Or.inl ht.ne'))
  obtain ⟨t,ht,htD⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => r^(γ-1)) D₂ hdiff
    (fun t ht => (hD₂ (hx₁.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hD₂ (hx₁.trans ht.1))
  have h_t : t^(γ-2) ≥ (3*M)^(γ-2) :=
    Real.rpow_le_rpow_of_nonpos (hx₁.trans ht.1) (by linarith only [ht.2,hx.2,hv,hqM]) (by linarith)
  have eq₂ := (div_eq_iff (sub_pos.mpr hdiff).ne').mp htD.symm
  have eq₁ := (div_eq_iff (sub_pos.mpr huv).ne').mp hxD.symm
  change (x+q)^(γ-1) - (x-q)^(γ-1) = (γ-1)*t^(γ-2)*(x+q-(x-q)) at eq₂
  change symmetricShift γ q v - symmetricShift γ q u = (γ*(x+q)^(γ-1)-γ*(x-q)^(γ-1))*(v-u) at eq₁
  rw [← mul_sub,eq₂] at eq₁
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h_t (by positivity : 0 ≤ γ*(1-γ)*(2*q))) (sub_pos.mpr huv).le).trans_eq
  linarith only [eq₁]

/-- For a fixed q, the spacing in m gives the diagonal term and a
    uniform count of hits on every interval centered at y. -/
theorem fixed_shift_cell_card {γ q : ℝ} {M : ℕ}
    (hg : 0 < γ) (hg1 : γ < 1) (hq : 0 < q) (hqM : q < M) {y V : ℝ} (hV : 0 ≤ V) :
    (((Ioc M (2*M)).filter (fun n : ℕ => |symmetricShift γ q n - y| ≤ V)).card : ℝ) ≤
      1 + 2*V/(γ*(1-γ)*(2*q)*(3*M)^(γ-2)) := by
  let s := (Ioc M (2*M)).filter (fun n : ℕ => |symmetricShift γ q n - y| ≤ V)
  let D := γ*(1-γ)*(2*q)*(3*(M:ℝ))^(γ-2)
  have hMr : 0 < (M:ℝ) := hq.trans hqM
  have hD : 0 < D := by dsimp [D]; positivity
  have hsep {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) :
      D ≤ |symmetricShift γ q i - symmetricShift γ q j| := by
    have hi' := (mem_Ioc.mp (mem_filter.mp hi).1).1
    have hj' := (mem_Ioc.mp (mem_filter.mp hj).1).2
    have hr := symmetricShift_separation hg hg1 hq hqM
      (by exact_mod_cast hi'.le : (M:ℝ) ≤ i) (by exact_mod_cast hj' : (j:ℝ) ≤ 2*M)
      (by exact_mod_cast hij : (i:ℝ) < j)
    have step : (1:ℝ) ≤ (j:ℝ)-i := by
      have h := (show (i:ℝ)+1 ≤ j by exact_mod_cast hij); linarith
    exact (le_mul_of_one_le_right hD.le step).trans (hr.trans (le_abs_self _))
  apply PSScratch.HBSpacing.card_le_of_separated s (fun n : ℕ => symmetricShift γ q n) (y := y) hV hD
    (fun i hi => (mem_filter.mp hi).2)
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with hl | hr
  · exact hsep hi hj hl
  · rw [abs_sub_comm]; exact hsep hj hi hr

/-- Mean value bounds, in a form which can be iterated from zero. -/
private theorem error_of_derivative {f f' : ℝ → ℝ} {q C : ℝ} (hq : 0 < q)
    (h₀ : f 0 = 0) (hd : ∀ t ∈ Set.Icc 0 q, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Set.Ioo 0 q, |f' t| ≤ C) :
    |f q| ≤ C*q := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f f' hq
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t ⟨ht.1.le,ht.2.le⟩)
  rw [h₀,sub_zero,sub_zero] at he
  have h := (div_eq_iff hq.ne').mp he.symm
  rw [h,abs_mul,abs_of_pos hq]
  exact mul_le_mul_of_nonneg_right (hb t ht) hq.le

set_option maxHeartbeats 800000 in
/-- Taylor cancellation of the quadratic terms for a symmetric shift. -/
theorem symmetricShift_linear_error {γ q m : ℝ} (hg : 0 < γ) (hg1 : γ < 1)
    (hq : 0 < q) (hqm : 2*q ≤ m) :
    |symmetricShift γ q m - 2*γ*q*m^(γ-1)| ≤
      (2*γ*(1-γ)*(2-γ)*(m/2)^(γ-3))*q^3 := by
  let f := fun s : ℝ => (m+s)^γ-(m-s)^γ-2*γ*s*m^(γ-1)
  let f₁ := fun s : ℝ => γ*((m+s)^(γ-1)+(m-s)^(γ-1))-2*γ*m^(γ-1)
  let f₂ := fun s : ℝ => γ*(γ-1)*((m+s)^(γ-2)-(m-s)^(γ-2))
  let f₃ := fun s : ℝ => γ*(γ-1)*(γ-2)*((m+s)^(γ-3)+(m-s)^(γ-3))
  let C := 2*γ*(1-γ)*(2-γ)*(m/2)^(γ-3)
  have hm : 0 < m/2 := by linarith
  have hg₂ : 0 < 2-γ := by linarith
  have hg₁ : 0 < 1-γ := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have dplus (a s : ℝ) (hs : s ∈ Set.Icc 0 q) :
      HasDerivAt (fun t : ℝ => (m+t)^a) (a*(m+s)^(a-1)) s := by
    have ht := (Real.hasDerivAt_rpow_const (p := a) (x := m+s) (Or.inl (by linarith [hs.1]))).comp s
      ((hasDerivAt_id s).const_add m)
    simpa [Function.comp_def] using ht
  have dminus (a s : ℝ) (hs : s ∈ Set.Icc 0 q) :
      HasDerivAt (fun t : ℝ => (m-t)^a) (-(a*(m-s)^(a-1))) s := by
    have ht := (Real.hasDerivAt_rpow_const (p := a) (x := m-s) (Or.inl (by linarith [hs.2]))).comp s
      ((hasDerivAt_const s m).sub (hasDerivAt_id s))
    simpa [Function.comp_def] using ht
  have hD (s : ℝ) (hs : s ∈ Set.Icc 0 q) : HasDerivAt f (f₁ s) s := by
    have H := ((dplus γ s hs).sub (dminus γ s hs)).sub
      (((hasDerivAt_id s).const_mul (2*γ)).mul_const (m^(γ-1)))
    convert H using 1 <;> dsimp [f,f₁,Pi.sub_def]
    ring
  have hD₁ (s : ℝ) (hs : s ∈ Set.Icc 0 q) : HasDerivAt f₁ (f₂ s) s := by
    have H := (((dplus (γ-1) s hs).add (dminus (γ-1) s hs)).const_mul γ).sub_const (2*γ*m^(γ-1))
    convert H using 1
    dsimp [f₁,f₂]
    ring_nf
  have hD₂ (s : ℝ) (hs : s ∈ Set.Icc 0 q) : HasDerivAt f₂ (f₃ s) s := by
    have H := ((dplus (γ-2) s hs).sub (dminus (γ-2) s hs)).const_mul (γ*(γ-1))
    convert H using 1
    dsimp [f₂,f₃]
    ring_nf
  have hB (s : ℝ) (hs : s ∈ Set.Icc 0 q) : |f₃ s| ≤ C := by
    have e₁ := Real.rpow_le_rpow_of_nonpos hm (by linarith [hs.1] : m/2 ≤ m+s) (by linarith : γ-3 ≤ 0)
    have e₂ := Real.rpow_le_rpow_of_nonpos hm (by linarith [hs.2] : m/2 ≤ m-s) (by linarith : γ-3 ≤ 0)
    have hsum : 0 ≤ (m+s)^(γ-3)+(m-s)^(γ-3) := by
      exact add_nonneg (Real.rpow_nonneg (by linarith [hs.1]) _) (Real.rpow_nonneg (by linarith [hs.2]) _)
    have hf : f₃ s = (γ*(1-γ)*(2-γ))*((m+s)^(γ-3)+(m-s)^(γ-3)) := by dsimp [f₃]; ring
    rw [hf,abs_of_nonneg (mul_nonneg (by positivity) hsum)]
    dsimp [C]
    linear_combination γ*(1-γ)*(2-γ)*(e₁+e₂)
  have hsub {t s : ℝ} (ht : t ∈ Set.Icc 0 q) (hs : s ∈ Set.Icc 0 t) :
      s ∈ Set.Icc 0 q := ⟨hs.1,hs.2.trans ht.2⟩
  have h₂ (t : ℝ) (ht : t ∈ Set.Ioo 0 q) : |f₂ t| ≤ C*q := by
    apply (error_of_derivative ht.1 (by simp [f₂]) (fun s hs => hD₂ s (hsub ⟨ht.1.le,ht.2.le⟩ hs))
      (fun s hs => hB s ⟨hs.1.le,hs.2.le.trans ht.2.le⟩)).trans
    exact mul_le_mul_of_nonneg_left ht.2.le hC
  have h₁ (t : ℝ) (ht : t ∈ Set.Ioo 0 q) : |f₁ t| ≤ (C*q)*q := by
    apply (error_of_derivative ht.1 (by dsimp [f₁]; simp; ring) (fun s hs => hD₁ s (hsub ⟨ht.1.le,ht.2.le⟩ hs))
      (fun s hs => h₂ s ⟨hs.1,hs.2.trans ht.2⟩)).trans
    exact mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg hC hq.le)
  have H := error_of_derivative hq (by simp [f]) hD h₁
  exact H.trans_eq (by change C*q*q*q = C*q^3; ring)

/-- The four-variable counting problem after a first Taylor approximation.
    This records the cubic error for distinct shifts as well as equal shifts. -/
def shiftPairs (M Q : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Ico Q (2*Q) ×ˢ Ico Q (2*Q)) ×ˢ (Ioc M (2*M) ×ˢ Ioc M (2*M))

def shiftNear (M Q : ℕ) (γ V : ℝ) :=
  (shiftPairs M Q).filter (fun z =>
    |symmetricShift γ z.1.1 z.2.1 - symmetricShift γ z.1.2 z.2.2| ≤ V)

theorem shiftNear_first_order {γ V : ℝ} {M Q : ℕ}
    (hg : 0 < γ) (hg1 : γ < 1) (hQ : 0 < Q) (hsize : 4*Q ≤ M) (hV : 0 ≤ V) :
    let E := 2*γ*(1-γ)*(2-γ)*((M:ℝ)/2)^(γ-3)*(2*(Q:ℝ))^3
    let B := 2*γ*(Q:ℝ)*(2*(M:ℝ))^(γ-1)
    ((shiftNear M Q γ V).card : ℝ) ≤
      (256/(1-γ))*((V+2*E)/B)*(Q:ℝ)^2*(M:ℝ)^2 +
        16*(Q:ℝ)*(M:ℝ)*(2+Real.log (2*(Q:ℝ))+Real.log (2*(M:ℝ))) := by
  classical
  intro E B
  have hM : 0 < M := by omega
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  have hQr : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hg₂ : 0 < 2-γ := by linarith
  have hg₁ : 0 < 1-γ := by linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hU : 0 ≤ (V+2*E)/B := by positivity
  let base := fun q m : ℕ => 2*γ*(q:ℝ)*(m:ℝ)^(γ-1)
  have herr {q m : ℕ} (hq : q ∈ Ico Q (2*Q)) (hm : m ∈ Ioc M (2*M)) :
      |symmetricShift γ q m - base q m| ≤ E := by
    have hqr : 0 < (q:ℝ) := by exact_mod_cast hQ.trans_le (mem_Ico.mp hq).1
    have hmq : (2:ℝ)*q ≤ m := by
      have hq' := (mem_Ico.mp hq).2; have hm' := (mem_Ioc.mp hm).1
      exact_mod_cast (show 2*q ≤ m by omega)
    apply (symmetricShift_linear_error hg hg1 hqr hmq).trans
    have hm' : (M:ℝ) ≤ m := by exact_mod_cast (mem_Ioc.mp hm).1.le
    have hq' : (q:ℝ) ≤ 2*Q := by exact_mod_cast (mem_Ico.mp hq).2.le
    apply mul_le_mul _ (pow_le_pow_left₀ hqr.le hq' 3) (by positivity) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  let S := (shiftPairs M Q).filter (fun z =>
    |(z.1.1:ℝ)/z.1.2-((z.2.1:ℝ)/z.2.2)^(1-γ)| ≤ (V+2*E)/B)
  have hsub : shiftNear M Q γ V ⊆ S := by
    intro z hz
    obtain ⟨hz,hh⟩ := mem_filter.mp hz
    obtain ⟨hq,hm⟩ := mem_product.mp hz
    obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
    obtain ⟨hm₁,hm₂⟩ := mem_product.mp hm
    have e₁ := herr hq₁ hm₁
    have e₂ := herr hq₂ hm₂
    have ha := abs_le.mp e₁
    have hb := abs_le.mp e₂
    have hc := abs_le.mp hh
    have hbase : |base z.1.1 z.2.1-base z.1.2 z.2.2| ≤ V+2*E := by
      exact abs_le.mpr ⟨by linarith only [ha.2,hb.1,hc.1],by linarith only [ha.1,hb.2,hc.2]⟩
    have hm₁' : 0 < (z.2.1:ℝ) := by exact_mod_cast hM.trans (mem_Ioc.mp hm₁).1
    have hm₂' : 0 < (z.2.2:ℝ) := by exact_mod_cast hM.trans (mem_Ioc.mp hm₂).1
    have hq₂' : 0 < (z.1.2:ℝ) := by exact_mod_cast hQ.trans_le (mem_Ico.mp hq₂).1
    let b := 2*γ*(z.1.2:ℝ)*(z.2.1:ℝ)^(γ-1)
    have hbpos : 0 < b := by dsimp [b]; positivity
    have hbmin : B ≤ b := by
      have hQ₂ : (Q:ℝ) ≤ z.1.2 := by exact_mod_cast (mem_Ico.mp hq₂).1
      have hM₁ : (z.2.1:ℝ) ≤ 2*M := by exact_mod_cast (mem_Ioc.mp hm₁).2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hQ₂ (by positivity))
        (Real.rpow_le_rpow_of_nonpos hm₁' hM₁ (by linarith)) (by positivity) (by positivity)
    have hrpow : ((z.2.1:ℝ)/z.2.2)^(1-γ) = (z.2.2:ℝ)^(γ-1)/(z.2.1:ℝ)^(γ-1) := by
      rw [show 1-γ=-(γ-1) by ring, Real.rpow_neg (by positivity),Real.div_rpow hm₁'.le hm₂'.le,inv_div]
    have heq : ((z.1.1:ℝ)/z.1.2-((z.2.1:ℝ)/z.2.2)^(1-γ))*b = base z.1.1 z.2.1 - base z.1.2 z.2.2 := by
      rw [hrpow]
      dsimp [b,base]
      field_simp [hq₂'.ne',(Real.rpow_pos_of_pos hm₁' (γ-1)).ne']
    refine mem_filter.mpr ⟨hz,?_⟩
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity) hB hbmin)
    apply (le_div_iff₀ hbpos).mpr
    calc
      _ = |((z.1.1:ℝ)/z.1.2-((z.2.1:ℝ)/z.2.2)^(1-γ))*b| := by rw [abs_mul,abs_of_pos hbpos]
      _ ≤ _ := heq ▸ hbase
  exact (show ((shiftNear M Q γ V).card:ℝ) ≤ S.card by exact_mod_cast card_le_card hsub).trans
    (PSScratch.HBSpacing.hb_spacing_lemma (g := 1-γ) (by linarith) (by linarith) hU Q M hQ hM)

/-- The first-order shift approximation costs a term of order Q⁴. -/
theorem shiftNear_normalized {γ Δ : ℝ} {M Q : ℕ}
    (hg : 0 < γ) (hg1 : γ < 1) (hQ : 0 < Q) (hsize : 4*Q ≤ M) (hΔ : 0 ≤ Δ) :
    let A := (2:ℝ)^(γ-3)
    let D := (2:ℝ)^(γ-1)
    ((shiftNear M Q γ (Δ*Q*(M:ℝ)^(γ-1))).card : ℝ) ≤
      (256/(1-γ))*(Δ/(2*γ*D)*(Q:ℝ)^2*(M:ℝ)^2 +
        (16*(1-γ)*(2-γ)/(A*D))*(Q:ℝ)^4) +
        16*(Q:ℝ)*(M:ℝ)*(2+Real.log (2*(Q:ℝ))+Real.log (2*(M:ℝ))) := by
  intro A D
  have hM : 0 < M := by omega
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hpow : 0 < (M:ℝ)^(γ-1) := Real.rpow_pos_of_pos hm _
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hsmall : ((M:ℝ)/2)^(γ-3) = ((M:ℝ)^(γ-1)/(M:ℝ)^2)/A := by
    rw [Real.div_rpow hm.le (by norm_num)]
    congr 1
    rw [show γ-3=(γ-1)-2 by ring,Real.rpow_sub hm,Real.rpow_two]
  have hlarge : (2*(M:ℝ))^(γ-1) = D*(M:ℝ)^(γ-1) := Real.mul_rpow (by norm_num) hm.le
  apply (shiftNear_first_order hg hg1 hQ hsize
    (show 0 ≤ Δ*Q*(M:ℝ)^(γ-1) by positivity)).trans_eq
  rw [hsmall,hlarge]
  congr 1
  field_simp [hD.ne',hA.ne',hpow.ne',hm.ne',hq.ne',hg.ne',(sub_pos.mpr hg1).ne']
  ring

/-- On shifts Q³ ≤ M the fourth-power term is absorbed into the diagonal MQ. -/
theorem shiftNear_small_shift {γ Δ : ℝ} {M Q : ℕ}
    (hg : 0 < γ) (hg1 : γ < 1) (hQ : 0 < Q) (hsize : 4*Q ≤ M) (hΔ : 0 ≤ Δ)
    (hshift : Q^3 ≤ M) :
    let A := (2:ℝ)^(γ-3)
    let D := (2:ℝ)^(γ-1)
    ((shiftNear M Q γ (Δ*Q*(M:ℝ)^(γ-1))).card : ℝ) ≤
      (256/(1-γ))*(Δ/(2*γ*D)*(Q:ℝ)^2*(M:ℝ)^2 +
        (16*(1-γ)*(2-γ)/(A*D))*((Q:ℝ)*M)) +
        16*(Q:ℝ)*(M:ℝ)*(2+Real.log (2*(Q:ℝ))+Real.log (2*(M:ℝ))) := by
  intro A D
  have h₁ : 0 < 1-γ := sub_pos.mpr hg1
  have h₂ : 0 < 2-γ := by linarith
  have h3 : (Q:ℝ)^3 ≤ M := by exact_mod_cast hshift
  have h4 : (Q:ℝ)^4 ≤ (Q:ℝ)*M := by
    calc
      _ = (Q:ℝ)*(Q:ℝ)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  apply (shiftNear_normalized hg hg1 hQ hsize hΔ).trans
  dsimp [A,D]
  gcongr

end
end RivatSargos2001

namespace RivatSargos2001
noncomputable section
open Finset Real

private theorem shift_plus_deriv (m a s : ℝ) (h : 0 < m+s) :
    HasDerivAt (fun t : ℝ => (m+t)^a) (a*(m+s)^(a-1)) s := by
  simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (p := a)
    (x := m+s) (Or.inl h.ne')).comp s ((hasDerivAt_id s).const_add m)

private theorem shift_minus_deriv (m a s : ℝ) (h : 0 < m-s) :
    HasDerivAt (fun t : ℝ => (m-t)^a) (-(a*(m-s)^(a-1))) s := by
  simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (p := a)
    (x := m-s) (Or.inl h.ne')).comp s ((hasDerivAt_const s m).sub (hasDerivAt_id s))

private theorem integrate_uniform {f g : ℝ → ℝ} {q C : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C)
    (h₀ : f 0 = 0) (hd : ∀ t ∈ Set.Icc 0 q, HasDerivAt f (g t) t)
    (hb : ∀ t ∈ Set.Icc 0 q, |g t| ≤ C) :
    ∀ t ∈ Set.Icc 0 q, |f t| ≤ C*q := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hz | hp
  · rw [← hz,h₀,abs_zero]; exact mul_nonneg hC hq
  have hsub {s : ℝ} (hs : s ∈ Set.Icc 0 t) : s ∈ Set.Icc 0 q := ⟨hs.1,hs.2.trans ht.2⟩
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g hp
    (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => hd s (hsub ⟨hs.1.le,hs.2.le⟩))
  simp only [h₀,sub_zero] at he
  rw [(div_eq_iff hp.ne').mp he.symm,abs_mul,abs_of_pos hp]
  exact mul_le_mul (hb s (hsub ⟨hs.1.le,hs.2.le⟩)) ht.2 hp.le hC

private theorem even_power_error {a m q : ℝ} (ha : a < 0) (hq : 0 ≤ q) (hm : 0 < m)
    (hqm : 2*q ≤ m) :
    ∀ s ∈ Set.Icc 0 q, |(m+s)^a+(m-s)^a-2*m^a| ≤
      (2*(-a)*(1-a)*(m/2)^(a-2))*q^2 := by
  let f := fun s : ℝ => (m+s)^a+(m-s)^a-2*m^a
  let f₁ := fun s : ℝ => a*((m+s)^(a-1)-(m-s)^(a-1))
  let f₂ := fun s : ℝ => a*(a-1)*((m+s)^(a-2)+(m-s)^(a-2))
  let C := 2*(-a)*(1-a)*(m/2)^(a-2)
  have ha₁ : 0 < 1-a := by linarith
  have ha₀ : 0 < -a := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd (s : ℝ) (hs : s ∈ Set.Icc 0 q) : HasDerivAt f (f₁ s) s := by
    have H := ((shift_plus_deriv m a s (by linarith [hs.1])).add
      (shift_minus_deriv m a s (by linarith [hs.2]))).sub_const (2*m^a)
    convert H using 1
    dsimp [f₁]
    ring
  have hd₁ (s : ℝ) (hs : s ∈ Set.Icc 0 q) : HasDerivAt f₁ (f₂ s) s := by
    have H := ((shift_plus_deriv m (a-1) s (by linarith [hs.1])).sub
      (shift_minus_deriv m (a-1) s (by linarith [hs.2]))).const_mul a
    convert H using 1
    dsimp [f₂]
    ring_nf
  have hB (s : ℝ) (hs : s ∈ Set.Icc 0 q) : |f₂ s| ≤ C := by
    have h₁ := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < m/2)
      (by linarith [hs.1] : m/2 ≤ m+s) (by linarith : a-2 ≤ 0)
    have h₂ := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < m/2)
      (by linarith [hs.2] : m/2 ≤ m-s) (by linarith : a-2 ≤ 0)
    have hs₀ : 0 ≤ (m+s)^(a-2)+(m-s)^(a-2) := by
      exact add_nonneg (Real.rpow_nonneg (by linarith [hs.1]) _) (Real.rpow_nonneg (by linarith [hs.2]) _)
    have he : f₂ s = (-a)*(1-a)*((m+s)^(a-2)+(m-s)^(a-2)) := by dsimp [f₂]; ring
    rw [he,abs_of_nonneg (mul_nonneg (by positivity) hs₀)]
    dsimp [C]
    linear_combination (-a)*(1-a)*(h₁+h₂)
  have hB₁ := integrate_uniform hq hC (by simp [f₁]) hd₁ hB
  have hB₀ := integrate_uniform hq (mul_nonneg hC hq) (by dsimp [f]; simp; ring) hd hB₁
  intro s hs
  exact (hB₀ s hs).trans_eq (by change C*q*q = C*q^2; ring)

/-- The cubic approximation of the symmetric Weyl shift. -/
def cubicShift (γ q m : ℝ) :=
  2*γ*q*m^(γ-1) + (γ*(γ-1)*(γ-2)/3)*q^3*m^(γ-3)

/-- Uniform fifth-order remainder on every dyadic interval where 2q ≤ m. -/
theorem cubicShift_error {γ m q : ℝ} (hg : 0 < γ) (hg1 : γ < 1)
    (hq : 0 < q) (hqm : 2*q ≤ m) :
    |symmetricShift γ q m - cubicShift γ q m| ≤
      (2*γ*(1-γ)*(2-γ)*(3-γ)*(4-γ)*(m/2)^(γ-5))*q^5 := by
  let K := γ*(γ-1)*(γ-2)
  let f := fun s : ℝ => symmetricShift γ s m - cubicShift γ s m
  let f₁ := fun s : ℝ => γ*((m+s)^(γ-1)+(m-s)^(γ-1))-2*γ*m^(γ-1)-K*s^2*m^(γ-3)
  let f₂ := fun s : ℝ => γ*(γ-1)*((m+s)^(γ-2)-(m-s)^(γ-2))-2*K*s*m^(γ-3)
  let f₃ := fun s : ℝ => K*((m+s)^(γ-3)+(m-s)^(γ-3)-2*m^(γ-3))
  let C := 2*γ*(1-γ)*(2-γ)*(3-γ)*(4-γ)*(m/2)^(γ-5)
  have hg₂ : 0 < 2-γ := by linarith
  have hg₃ : 0 < 3-γ := by linarith
  have hg₄ : 0 < 4-γ := by linarith
  have hg₁ : 0 < 1-γ := by linarith
  have hm : 0 < m := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : 0 ≤ K := by
    rw [show K=γ*(1-γ)*(2-γ) by dsimp [K]; ring]
    positivity
  have hd (s : ℝ) (hs : s ∈ Set.Icc 0 q) : HasDerivAt f (f₁ s) s := by
    have H := ((shift_plus_deriv m γ s (by linarith [hs.1])).sub
      (shift_minus_deriv m γ s (by linarith [hs.2]))).sub
      ((((hasDerivAt_id s).const_mul (2*γ)).mul_const (m^(γ-1))).add
      ((((hasDerivAt_id s).pow 3).const_mul (K/3)).mul_const (m^(γ-3))))
    convert H using 1 <;> dsimp [f,f₁,cubicShift,symmetricShift,K,Pi.sub_def,Pi.add_def]
    ring
  have hd₁ (s : ℝ) (hs : s ∈ Set.Icc 0 q) : HasDerivAt f₁ (f₂ s) s := by
    have H := ((((shift_plus_deriv m (γ-1) s (by linarith [hs.1])).add
      (shift_minus_deriv m (γ-1) s (by linarith [hs.2]))).const_mul γ).sub_const (2*γ*m^(γ-1))).sub
      ((((hasDerivAt_id s).pow 2).const_mul K).mul_const (m^(γ-3)))
    convert H using 1 <;> dsimp [f₁,f₂,K,Pi.sub_def,Pi.add_def]
    ring_nf
  have hd₂ (s : ℝ) (hs : s ∈ Set.Icc 0 q) : HasDerivAt f₂ (f₃ s) s := by
    have H := (((shift_plus_deriv m (γ-2) s (by linarith [hs.1])).sub
      (shift_minus_deriv m (γ-2) s (by linarith [hs.2]))).const_mul (γ*(γ-1))).sub
      (((hasDerivAt_id s).const_mul (2*K)).mul_const (m^(γ-3)))
    convert H using 1 <;> dsimp [f₂,f₃,K,Pi.sub_def]
    ring_nf
  have hb₃ (s : ℝ) (hs : s ∈ Set.Icc 0 q) : |f₃ s| ≤ C*q^2 := by
    have h := even_power_error (show γ-3 < 0 by linarith) hq.le hm hqm s hs
    rw [show γ-3-2=γ-5 by ring] at h
    dsimp [f₃]
    rw [abs_mul,abs_of_nonneg hK]
    apply (mul_le_mul_of_nonneg_left h hK).trans_eq
    dsimp [K,C]
    ring
  have hb₂ := integrate_uniform hq.le (by positivity : 0 ≤ C*q^2) (by simp [f₂]) hd₂ hb₃
  have hb₁ := integrate_uniform hq.le (by positivity : 0 ≤ C*q^2*q)
    (by dsimp [f₁]; simp; ring) hd₁ hb₂
  have hb := integrate_uniform hq.le (by positivity : 0 ≤ C*q^2*q*q)
    (by simp [f,symmetricShift,cubicShift]) hd hb₁ q ⟨hq.le,le_rfl⟩
  exact hb.trans_eq (by change C*q^2*q*q*q=C*q^5; ring)

/-- Correcting the symmetric shift through degree three leaves a relative
    error of order (Q/M)⁴ on the whole dyadic box. -/
def cubicShiftNear (M Q : ℕ) (γ Δ : ℝ) :=
  (shiftPairs M Q).filter (fun z =>
    |cubicShift γ z.1.1 z.2.1 - cubicShift γ z.1.2 z.2.2| ≤ Δ*Q*(M:ℝ)^(γ-1))

def cubicSpacingConstant (γ : ℝ) :=
  128*γ*(1-γ)*(2-γ)*(3-γ)*(4-γ)/(2:ℝ)^(γ-5)

theorem shiftNear_subset_cubic {γ Δ : ℝ} {M Q : ℕ}
    (hg : 0 < γ) (hg1 : γ < 1) (hQ : 0 < Q) (hsize : 4*Q ≤ M) :
    shiftNear M Q γ (Δ*Q*(M:ℝ)^(γ-1)) ⊆
      cubicShiftNear M Q γ (Δ+cubicSpacingConstant γ*(Q:ℝ)^4/(M:ℝ)^4) := by
  have hM : 0 < M := by omega
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hg₁ : 0 < 1-γ := by linarith
  have hg₂ : 0 < 2-γ := by linarith
  have hg₃ : 0 < 3-γ := by linarith
  have hg₄ : 0 < 4-γ := by linarith
  let E := 2*γ*(1-γ)*(2-γ)*(3-γ)*(4-γ)*((M:ℝ)/2)^(γ-5)*(2*(Q:ℝ))^5
  have herr {i j : ℕ} (hi : i ∈ Ico Q (2*Q)) (hj : j ∈ Ioc M (2*M)) :
      |symmetricShift γ i j - cubicShift γ i j| ≤ E := by
    have hi' : 0 < (i:ℝ) := by exact_mod_cast hQ.trans_le (mem_Ico.mp hi).1
    have hji : (2:ℝ)*i ≤ j := by
      have hh := (mem_Ico.mp hi).2; have hk := (mem_Ioc.mp hj).1
      exact_mod_cast (show 2*i ≤ j by omega)
    have hu : (i:ℝ) ≤ 2*Q := by exact_mod_cast (mem_Ico.mp hi).2.le
    have hl : (M:ℝ) ≤ j := by exact_mod_cast (mem_Ioc.mp hj).1.le
    apply (cubicShift_error hg hg1 hi' hji).trans
    apply mul_le_mul _ (pow_le_pow_left₀ hi'.le hu 5) (by positivity) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hpow : ((M:ℝ)/2)^(γ-5) = ((M:ℝ)^(γ-1)/(M:ℝ)^4)/(2:ℝ)^(γ-5) := by
    rw [Real.div_rpow hm.le (by norm_num)]
    congr 1
    rw [show γ-5=(γ-1)-4 by ring,Real.rpow_sub hm]
    norm_num
  have heq : Δ*(Q:ℝ)*(M:ℝ)^(γ-1)+2*E =
      (Δ+cubicSpacingConstant γ*(Q:ℝ)^4/(M:ℝ)^4)*(Q:ℝ)*(M:ℝ)^(γ-1) := by
    dsimp [E,cubicSpacingConstant]
    rw [hpow]
    ring
  intro z hz
  obtain ⟨hz,hzV⟩ := mem_filter.mp hz
  obtain ⟨hqz,hmz⟩ := mem_product.mp hz
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hqz
  obtain ⟨hm₁,hm₂⟩ := mem_product.mp hmz
  have ha := abs_le.mp (herr hq₁ hm₁)
  have hb := abs_le.mp (herr hq₂ hm₂)
  have hc := abs_le.mp hzV
  refine mem_filter.mpr ⟨hz,?_⟩
  rw [← heq]
  exact abs_le.mpr ⟨by linarith only [ha.2,hb.1,hc.1],by linarith only [ha.1,hb.2,hc.2]⟩

/-- The cubic-family count with natural random-spacing scale implies a
    dyadic Weyl-shift count with the Q⁶/M² error from Proposition 2. -/
theorem shiftNear_of_cubic_count {γ Δ C L : ℝ} {M Q : ℕ}
    (hg : 0 < γ) (hg1 : γ < 1) (hQ : 0 < Q) (hsize : 4*Q ≤ M) (hΔ : 0 ≤ Δ)
    (hcurve : ∀ u : ℝ, 0 ≤ u → ((cubicShiftNear M Q γ u).card : ℝ) ≤
      C*(L*(M:ℝ)*Q + u*(M:ℝ)^2*(Q:ℝ)^2)) :
    ((shiftNear M Q γ (Δ*Q*(M:ℝ)^(γ-1))).card : ℝ) ≤ C*(L*(M:ℝ)*Q +
      Δ*(M:ℝ)^2*(Q:ℝ)^2+cubicSpacingConstant γ*(Q:ℝ)^6/(M:ℝ)^2) := by
  have hM : 0 < M := by omega
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hg₁ : 0 < 1-γ := by linarith
  have hg₂ : 0 < 2-γ := by linarith
  have hg₃ : 0 < 3-γ := by linarith
  have hg₄ : 0 < 4-γ := by linarith
  have hK : 0 ≤ cubicSpacingConstant γ := by dsimp [cubicSpacingConstant]; positivity
  have hs := Finset.card_le_card (shiftNear_subset_cubic (Δ := Δ) hg hg1 hQ hsize)
  apply (Nat.cast_le.mpr hs).trans
  apply (hcurve _ (by positivity)).trans_eq
  congr 1
  field_simp [hm]
  ring

/-- Linearizing a negative power at one, uniformly for all positive increments. -/
private theorem one_add_neg_power_error {r u : ℝ} (hr : r < 0) (hu : 0 ≤ u) :
    |(1+u)^r - 1 - r*u| ≤ ((-r)*(1-r))*u^2 := by
  let f := fun s : ℝ => (1+s)^r-1-r*s
  let f₁ := fun s : ℝ => r*(1+s)^(r-1)-r
  let f₂ := fun s : ℝ => r*(r-1)*(1+s)^(r-2)
  let C := (-r)*(1-r)
  have hr₀ : 0 < -r := by linarith
  have hr₁ : 0 < 1-r := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd (s : ℝ) (hs : s ∈ Set.Icc 0 u) : HasDerivAt f (f₁ s) s := by
    have H := ((shift_plus_deriv 1 r s (by linarith [hs.1])).sub_const 1).sub ((hasDerivAt_id s).const_mul r)
    simpa [f,f₁,Pi.sub_def] using H
  have hd₁ (s : ℝ) (hs : s ∈ Set.Icc 0 u) : HasDerivAt f₁ (f₂ s) s := by
    have H := ((shift_plus_deriv 1 (r-1) s (by linarith [hs.1])).const_mul r).sub_const r
    convert H using 1
    dsimp [f₂]
    ring_nf
  have hb₂ (s : ℝ) (hs : s ∈ Set.Icc 0 u) : |f₂ s| ≤ C := by
    have hw : (1+s)^(r-2) ≤ (1:ℝ)^(r-2) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hs.1]) (by linarith)
    rw [Real.one_rpow] at hw
    have he : f₂ s = C*(1+s)^(r-2) := by dsimp [C,f₂]; ring
    rw [he,abs_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (by linarith [hs.1]) _))]
    exact mul_le_of_le_one_right hC hw
  have hb₁ := integrate_uniform hu hC (by simp [f₁]) hd₁ hb₂
  have h := integrate_uniform hu (mul_nonneg hC hu) (by simp [f]) hd hb₁ u ⟨hu,le_rfl⟩
  exact h.trans_eq (by change C*u*u=C*u^2; ring)

/-- Taking the (γ−1)-th root of the cubic phase leaves an affine term,
    a reciprocal term, and a fourth-order remainder. -/
theorem cubicShift_root_error {γ q m : ℝ} (hg : 0 < γ) (hg1 : γ < 1)
    (hq : 0 < q) (hm : 0 < m) :
    let r := 1/(γ-1)
    let k := (γ-1)*(γ-2)/6
    |(cubicShift γ q m/(2*γ*q))^r - (m+((γ-2)/6)*q^2/m)| ≤
      ((-r)*(1-r)*k^2)*q^4/m^3 := by
  intro r k
  have hgm : γ-1 ≠ 0 := (sub_neg.mpr hg1).ne
  have hr : r < 0 := by dsimp [r]; exact div_neg_of_pos_of_neg (by norm_num) (by linarith)
  have hk : 0 ≤ k := by
    rw [show k=(1-γ)*(2-γ)/6 by dsimp [k]; ring]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  let u := k*(q/m)^2
  have hu : 0 ≤ u := mul_nonneg hk (sq_nonneg _)
  have hphase : cubicShift γ q m/(2*γ*q) = m^(γ-1)*(1+u) := by
    dsimp [cubicShift,u,k]
    rw [show m^(γ-3)=m^(γ-1)/m^2 by rw [show γ-3=(γ-1)-2 by ring,Real.rpow_sub hm,Real.rpow_two]]
    field_simp [hg.ne',hq.ne',hm.ne']
    ring
  have hroot : (cubicShift γ q m/(2*γ*q))^r = m*(1+u)^r := by
    rw [hphase,Real.mul_rpow (Real.rpow_nonneg hm.le _) (by linarith),← Real.rpow_mul hm.le]
    rw [show (γ-1)*r=1 by dsimp [r]; field_simp,Real.rpow_one]
  have he : (cubicShift γ q m/(2*γ*q))^r - (m+((γ-2)/6)*q^2/m) =
      m*((1+u)^r-1-r*u) := by
    rw [hroot]
    dsimp [u,k,r]
    field_simp [hgm,hm.ne']
    ring
  rw [he,abs_mul,abs_of_pos hm]
  apply (mul_le_mul_of_nonneg_left (one_add_neg_power_error hr hu) hm.le).trans_eq
  dsimp [u]
  field_simp [hm.ne']

/-- An approximate equality between the two transformed phases implies
    proximity to an affine plus reciprocal curve in the integer variable n. -/
theorem eliminate_reciprocal {m n A b q r u : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hA : 0 < A) (hclose : |n+b*r^2/n-A*(m+b*q^2/m)| ≤ u) :
    |n-(A*m+b*(A*q^2-r^2/A)/m)| ≤
      u+|b| * r^2/(n*A*m)*(u+|b| * (A*q^2/m+r^2/n)) := by
  let d := n+b*r^2/n-A*(m+b*q^2/m)
  have hq : 0 ≤ A*q^2/m := by positivity
  have hr : 0 ≤ r^2/n := by positivity
  have he₁ : n-A*m = d+b*(A*q^2/m-r^2/n) := by dsimp [d]; ring
  have he₂ : n-(A*m+b*(A*q^2-r^2/A)/m) = d+(b*r^2/(n*A*m))*(n-A*m) := by
    dsimp [d]
    field_simp [hn.ne',hm.ne',hA.ne']
    ring
  have hd : |n-A*m| ≤ u+|b| * (A*q^2/m+r^2/n) := by
    rw [he₁]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add hclose (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _))
  rw [he₂]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_div,abs_mul,abs_of_nonneg (sq_nonneg r),abs_of_pos (by positivity : 0 < n*A*m)]
  exact add_le_add hclose (mul_le_mul_of_nonneg_left hd (by positivity))

private theorem neg_power_lipschitz {r l x y : ℝ} (hr : r < 0) (hl : 0 < l)
    (hx : l ≤ x) (hy : l ≤ y) :
    |x^r-y^r| ≤ ((-r)*l^(r-1))*|x-y| := by
  have step {a b : ℝ} (ha : l ≤ a) (hab : a < b) :
      |b^r-a^r| ≤ ((-r)*l^(r-1))*|b-a| := by
    have hd {t : ℝ} (ht : a ≤ t) : HasDerivAt (fun z : ℝ => z^r) (r*t^(r-1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl (by linarith))
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z^r) (fun t => r*t^(r-1)) hab
      (fun t ht => (hd ht.1).continuousAt.continuousWithinAt) (fun t ht => hd ht.1.le)
    have h := (div_eq_iff (sub_pos.mpr hab).ne').mp he.symm
    rw [h,abs_mul,abs_mul,abs_of_nonpos hr.le,abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hl (ha.trans ht.1.le) (by linarith)) (neg_nonneg.mpr hr.le)) (abs_nonneg _)
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_sub_comm,abs_sub_comm x y]; exact step hx h
  · simp [h]
  · exact step hy h

private theorem cubicShift_factor {γ q m : ℝ} (hm : 0 < m) :
    cubicShift γ q m = (2*γ*q*m^(γ-1))*(1+(((γ-1)*(γ-2)/6)*(q/m)^2)) := by
  dsimp [cubicShift]
  rw [show m^(γ-3)=m^(γ-1)/m^2 by rw [show γ-3=(γ-1)-2 by ring,Real.rpow_sub hm,Real.rpow_two]]
  field_simp [hm.ne']
  ring

/-- From two close cubic phases at positive scales, obtain proximity of
    the transformed arguments. Divisions use the second shift and a
    common dyadic base M. -/
theorem cubicShift_pair_to_curve {γ q q' m n Q M Δ : ℝ} (hg : 0 < γ) (hg1 : γ < 1)
    (hQ : 0 < Q) (hM : 0 < M)
    (hq₁ : Q ≤ q) (hq₁' : Q ≤ q') (hq₂' : q' ≤ 2*Q)
    (hm₁ : M ≤ m) (hm₂ : m ≤ 2*M) (hn₁ : M ≤ n) (hn₂ : n ≤ 2*M)
    (hclose : |cubicShift γ q m-cubicShift γ q' n| ≤ Δ*Q*M^(γ-1)) :
    let r := 1/(γ-1)
    let k := (γ-1)*(γ-2)/6
    let A := (q/q')^r
    let b := (γ-2)/6
    let C := (-r)*(1-r)*k^2
    let u := M*((-r)*(1/4:ℝ)^(r-1))*(Δ/(2*γ)) + C*q'^4/n^3+A*(C*q^4/m^3)
    |n-(A*m+b*(A*q^2-q'^2/A)/m)| ≤
      u+|b| * q'^2/(n*A*m)*(u+|b| * (A*q^2/m+q'^2/n)) := by
  intro r k A b C u
  have hq := hQ.trans_le hq₁
  have hq' := hQ.trans_le hq₁'
  have hm := hM.trans_le hm₁
  have hn := hM.trans_le hn₁
  have hr : r < 0 := by dsimp [r]; exact div_neg_of_pos_of_neg (by norm_num) (by linarith)
  have hA : 0 < A := by dsimp [A]; positivity
  have hk : 0 ≤ k := by
    rw [show k=(1-γ)*(2-γ)/6 by dsimp [k]; ring]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  let den := 2*γ*q'*M^(γ-1)
  let unit := fun a t : ℝ => cubicShift γ a t/den
  have hden : 0 < den := by dsimp [den]; positivity
  have hlower {a t : ℝ} (ha : Q ≤ a) (ht₁ : M ≤ t) (ht₂ : t ≤ 2*M) : 1/4 ≤ unit a t := by
    have ht := hM.trans_le ht₁
    have ha' := hQ.trans_le ha
    have he : unit a t = (a/q')*(t/M)^(γ-1)*(1+k*(a/t)^2) := by
      dsimp [unit,den,k]
      rw [cubicShift_factor ht,Real.div_rpow ht.le hM.le]
      field_simp [hg.ne',hq'.ne',hM.ne',(Real.rpow_pos_of_pos hM (γ-1)).ne']
    have hab : 1/2 ≤ a/q' := by rw [le_div_iff₀ hq']; linarith
    have hbase : (1:ℝ)/2 ≤ (t/M)^(γ-1) := by
      calc
        _ = (2:ℝ)^(-1:ℝ) := by norm_num
        _ ≤ (2:ℝ)^(γ-1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (div_pos ht hM) ((div_le_iff₀ hM).mpr ht₂) (by linarith)
    rw [he]
    apply (show (1:ℝ)/4 ≤ (a/q')*(t/M)^(γ-1) from (by
      convert mul_le_mul hab hbase (by norm_num) (by positivity) using 1; norm_num)).trans
    exact le_mul_of_one_le_right (by positivity) (by linarith only [mul_nonneg hk (sq_nonneg (a/t))])
  have hu₁ := hlower hq₁ hm₁ hm₂
  have hu₂ := hlower hq₁' hn₁ hn₂
  have hΔ : 0 ≤ Δ := by
    by_contra! hneg
    have hh := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hQ) (Real.rpow_pos_of_pos hM (γ-1))
    linarith only [hh,hclose,abs_nonneg (cubicShift γ q m-cubicShift γ q' n)]
  have hu : |unit q m-unit q' n| ≤ Δ/(2*γ) := by
    dsimp [unit]
    rw [← sub_div,abs_div,abs_of_pos hden,div_le_div_iff₀ hden (by positivity)]
    apply (mul_le_mul_of_nonneg_right hclose (by positivity : 0 ≤ 2*γ)).trans
    dsimp [den]
    nlinarith only [mul_le_mul_of_nonneg_left hq₁' (mul_nonneg (mul_nonneg hΔ hg.le) (Real.rpow_nonneg hM.le (γ-1)))]
  let root := fun a t : ℝ => (cubicShift γ a t/(2*γ*a))^r
  have root_eq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
      (unit a t)^r = (a/q')^r*root a t/M := by
    have hc : 0 < cubicShift γ a t := by
      rw [cubicShift_factor ht]
      change 0 < 2*γ*a*t^(γ-1)*(1+k*(a/t)^2)
      positivity
    have he : unit a t = (a/q')*(cubicShift γ a t/(2*γ*a))/M^(γ-1) := by
      dsimp [unit,den]
      field_simp [hg.ne',ha.ne',hq'.ne',(Real.rpow_pos_of_pos hM (γ-1)).ne']
    rw [he,Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hM.le]
    rw [show (γ-1)*r=1 by dsimp [r]; field_simp [(sub_neg.mpr hg1).ne],Real.rpow_one]
  have hroots : |A*root q m-root q' n| ≤ M*((-r)*(1/4:ℝ)^(r-1))*(Δ/(2*γ)) := by
    have h := (neg_power_lipschitz hr (by norm_num) hu₁ hu₂).trans
      (mul_le_mul_of_nonneg_left hu (by exact mul_nonneg (neg_nonneg.mpr hr.le) (by positivity)))
    rw [root_eq hq hm,root_eq hq' hn,div_self hq'.ne',Real.one_rpow,one_mul,← sub_div,
      abs_div,abs_of_pos hM,div_le_iff₀ hM] at h
    exact h.trans_eq (by ring)
  apply eliminate_reciprocal hm hn hA
  have h₁ : |root q m-(m+b*q^2/m)| ≤ C*q^4/m^3 := cubicShift_root_error hg hg1 hq hm
  have h₂ : |root q' n-(n+b*q'^2/n)| ≤ C*q'^4/n^3 := cubicShift_root_error hg hg1 hq' hn
  have hA₁ := mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 hA.le
  have hA₂ := mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 hA.le
  dsimp only [u]
  exact abs_le.mpr ⟨by linarith only [hA₁,(abs_le.mp h₂).2,(abs_le.mp hroots).2],
    by linarith only [hA₂,(abs_le.mp h₂).1,(abs_le.mp hroots).1]⟩

end
end RivatSargos2001
