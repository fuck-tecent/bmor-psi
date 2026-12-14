import Conjectures.Legendre.RichertWeightFloor.GridIndex
import Conjectures.Legendre.RichertWeightFloor.ProfileCenter
import Conjectures.Legendre.RichertWeightFloor.GridFinalCore

section ErrorAffinePart

open Set MeasureTheory

namespace LegendreFloor.Sieve

noncomputable section

variable {ι : Type} [Fintype ι] {P : ι → ℝ} {a b σ A B C : ℝ}

private theorem affine_integral (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => center * (-σ / t + A + C * (Real.log t - Real.log a)) / t)
      volume a b ∧
    (∫ t in a..b, center * (-σ / t + A + C * (Real.log t - Real.log a)) / t) =
      center * (σ / b + (Real.log b - Real.log a) *
        (A + (Real.log b - Real.log a) / 2 * C)) - center * (σ / a) := by
  let h (x : ℝ) := Real.log x - Real.log a
  let F (x : ℝ) := center * (σ / x + A * h x + C / 2 * (h x)^2)
  let G (x : ℝ) := center * (-σ / x + A + C * h x) / x
  have hn (x : ℝ) (hx : x ∈ Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
  have hc : ContinuousOn h (Icc a b) :=
    (continuousOn_id.log hn).sub continuousOn_const
  have hG : ContinuousOn G (Icc a b) :=
    (continuousOn_const.mul (((continuousOn_const.div continuousOn_id hn).add
      continuousOn_const).add (continuousOn_const.mul hc))).div continuousOn_id hn
  have hi := hG.intervalIntegrable_of_Icc hab (μ := volume)
  refine ⟨hi, ?_⟩
  have hF (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt F (G x) x := by
    rw [uIcc_of_le hab] at hx
    have hx₀ := hn x hx
    have hd : HasDerivAt h x⁻¹ x := (Real.hasDerivAt_log hx₀).sub_const _
    refine ((((hasDerivAt_const x σ).fun_div (hasDerivAt_id' x) hx₀).add
      (hd.const_mul A)).add ((hd.pow 2).const_mul (C / 2))).const_mul center |>.congr_deriv ?_
    unfold G
    field_simp [hx₀]
    ring
  change (∫ x in a..b, G x) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi]
  unfold F h
  ring

/-- Integrating an affine error bound in the logarithmic sieve parameter. -/
theorem error_affine_shift (hs : σ = 1 ∨ σ = -1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (h0 : ErrorBound P a σ B)
    (ht : ∀ t ∈ Icc a b,
      ErrorBound (addPrime P t) t (-σ) (A + C * (Real.log t - Real.log a)))
    (_hA : 0 ≤ A) (_hC : 0 ≤ C) :
    ErrorBound P b σ (B + (Real.log b - Real.log a) *
      (A + (Real.log b - Real.log a) / 2 * C)) := by
  obtain ⟨hi, he⟩ := affine_integral (σ := σ) (A := A) (C := C) ha hab
  have hf := bound_shift (C := fun t => center * (-σ / t + A + C * (Real.log t - Real.log a)))
    hs ha hab hb h0 (fun t h => by simpa [ErrorBound, add_assoc] using ht t h) hi
  rw [he] at hf
  exact hf.mono (le_of_eq (by ring))

/-- A constant slope bounds the error throughout the logarithmic band. -/
theorem error_affine_extend (hs : σ = 1 ∨ σ = -1)
    (ha : 0 < a) (hb : b < 1) (h0 : ErrorBound P a σ B)
    (ht : ∀ t ∈ Icc a b,
      ErrorBound (addPrime P t) t (-σ) (A + C * (Real.log t - Real.log a)))
    (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∀ x ∈ Icc a b, ErrorBound P x σ (B + (Real.log x - Real.log a) *
      (A + (Real.log b - Real.log a) / 2 * C)) := by
  intro x hx
  have H := error_affine_shift hs ha hx.1 (hx.2.trans_lt hb) h0
    (fun t ht' => ht t ⟨ht'.1,ht'.2.trans hx.2⟩) hA hC
  have hax : 0 ≤ Real.log x - Real.log a := sub_nonneg.mpr (Real.log_le_log ha hx.1)
  have hxb : Real.log x ≤ Real.log b := Real.log_le_log (ha.trans_le hx.1) hx.2
  have hsl : A + (Real.log x - Real.log a) / 2 * C ≤
      A + (Real.log b - Real.log a) / 2 * C := by
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_right (by linarith) hC
  exact H.mono (add_le_add_right (mul_le_mul_of_nonneg_left hsl hax) B)

/-- The integral of the trivial lower-sieve error can be taken exactly. -/
theorem error_upper_trivial_shift (hab : a ≤ b) (h : ErrorBound P a 1 B) :
    ErrorBound P b 1 (B + (1/a - 1/b)) := by
  have h' := Bound.raise h hab
  exact h'.mono (le_of_eq (by ring))

theorem error_upper_trivial_extend (ha : 0 < a) (hb : b < 1) (h : ErrorBound P a 1 B) :
    ∀ x ∈ Icc a b, ErrorBound P x 1 (B + (Real.log x - Real.log a) / a) := by
  intro x hx
  rw [div_eq_mul_one_div]
  refine error_shift (Or.inl rfl) ha hx.1 (hx.2.trans_lt hb) h ?_
  intro t ht
  have hta : a ≤ t := ht.1
  exact (error_trivial (addPrime P t) t).mono (one_div_le_one_div_of_le ha hta)

/-- Round the logarithmic step and its induced slope upward. -/
theorem error_affine_extend_round (hs : σ = 1 ∨ σ = -1)
    (ha : 0 < a) (hb : b < 1) (h0 : ErrorBound P a σ B)
    (ht : ∀ t ∈ Icc a b,
      ErrorBound (addPrime P t) t (-σ) (A + C * (Real.log t - Real.log a)))
    (hA : 0 ≤ A) (hC : 0 ≤ C) {δ S : ℝ}
    (hδ : Real.log b - Real.log a ≤ δ) (hS : A + δ / 2 * C ≤ S) :
    ∀ x ∈ Icc a b, ErrorBound P x σ (B + (Real.log x - Real.log a) * S) := by
  intro x hx
  have hax : 0 ≤ Real.log x - Real.log a := sub_nonneg.mpr (Real.log_le_log ha hx.1)
  have hSl : A + (Real.log b - Real.log a) / 2 * C ≤ S :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) hC) A).trans hS
  exact (error_affine_extend hs ha hb h0 ht hA hC x hx).mono
    (add_le_add_right (mul_le_mul_of_nonneg_left hSl hax) B)

end
end LegendreFloor.Sieve

end ErrorAffinePart

section GridSlopePart

open Set

namespace LegendreFloor.Grid

open Sieve

noncomputable section

variable {ι : Type} [Fintype ι] {P : ι → ℝ}

def E (P : ι → ℝ) (a σ : ℝ) (x : ℕ) : Prop :=
  ErrorBound P a σ ((x : ℝ)/S)

def Line (P : ι → ℝ) (a b σ : ℝ) (x p : ℕ) : Prop :=
  ∀ t ∈ Icc a b, ErrorBound P t σ ((x : ℝ)/S + (p : ℝ)/S*(Real.log t-Real.log a))

omit [Fintype ι] in
private theorem round_div {n d : ℕ} (hd : 0 < d) :
    (n : ℝ)/d ≤ ((n/d+1 : ℕ) : ℝ) := by
  have hnat : n < (n/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  have hreal : (n : ℝ) < ((n/d+1 : ℕ) : ℝ)*d := by exact_mod_cast hnat
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact (div_le_iff₀ hd').mpr hreal.le

omit [Fintype ι] in
theorem round_scale (p x : ℕ) :
    ((p : ℝ)/Q)*((x : ℝ)/S) ≤ ((scale p x : ℕ) : ℝ)/S := by
  have hS : (0 : ℝ) < S := by norm_num [S]
  have h := round_div (n := p*x) (d := Q) (by norm_num [Q])
  unfold scale
  rw [Nat.cast_mul] at h
  rw [div_mul_div_comm, ← div_div]
  exact div_le_div_of_nonneg_right h hS.le

omit [Fintype ι] in
theorem round_halfStep (k : ℕ) : ((step k : ℝ)/Q)/2 ≤ (halfStep k : ℝ)/Q := by
  have h := round_div (n := step k) (d := 2) (by decide)
  have hQ : (0 : ℝ) < Q := by norm_num [Q]
  unfold halfStep
  norm_num only [Nat.cast_ofNat] at h
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right h hQ.le

omit [Fintype ι] in
theorem round_cap {K k : ℕ} (hk : 0 < k) : (K : ℝ)/k ≤ (cap K k : ℝ)/S := by
  have hS : (0 : ℝ) < S := by norm_num [S]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have H := round_div (n := S*K) hk
  unfold cap
  rw [Nat.cast_mul] at H
  apply (le_div_iff₀ hS).mpr
  rw [div_mul_eq_mul_div, mul_comm]
  simpa [mul_comm] using H

omit [Fintype ι] in
theorem round_jump {K k : ℕ} (hk : 1 < k) :
    (K : ℝ)/(k-1 : ℝ) - (K : ℝ)/k ≤ (jump K k : ℝ)/S := by
  have hi : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hj : 0 < k-1 := by omega
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have hS : (0 : ℝ) < S := by norm_num [S]
  have H := round_div (n := S*K) (mul_pos (show 0 < k by omega) hj)
  unfold jump
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at H
  apply (le_div_iff₀ hS).mpr
  convert H using 1
  field_simp
  ring

theorem E.mono {a σ : ℝ} {x y : ℕ} (h : E P a σ x) (hxy : x ≤ y) : E P a σ y :=
  ErrorBound.mono h (div_le_div_of_nonneg_right (by exact_mod_cast hxy) (by positivity))

theorem line_mono {a b σ : ℝ} {x p y q : ℕ} (ha : 0 < a)
    (h : Line P a b σ x p) (hx : x ≤ y) (hp : p ≤ q) : Line P a b σ y q := by
  intro t ht
  have hS : (0 : ℝ) ≤ S := by positivity
  have hu := div_le_div_of_nonneg_right (show (x : ℝ) ≤ y by exact_mod_cast hx) hS
  have hv := div_le_div_of_nonneg_right (show (p : ℝ) ≤ q by exact_mod_cast hp) hS
  exact (h t ht).mono (add_le_add hu (mul_le_mul_of_nonneg_right hv
    (sub_nonneg.mpr (Real.log_le_log ha ht.1))))

variable {K k : ℕ} {a b σ : ℝ}

omit [Fintype ι] in
private theorem grid_endpoints (ha : a = ((k-1:ℕ):ℝ)/K) (hb : b = (k:ℝ)/K)
    (hK : 0 < K) (hk : 3 ≤ k) (hk' : k < K) : 0 < a ∧ a ≤ b ∧ b < 1 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [ha,hb]
  refine ⟨div_pos (by exact_mod_cast (show 0 < k-1 by omega)) hK', ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast (show k-1 ≤ k by omega)) hK'.le
  · exact (div_lt_one hK').mpr (by exact_mod_cast hk')

omit [Fintype ι] in
theorem log_le_step (ha : a = ((k-1:ℕ):ℝ)/K) (hb : b = (k:ℝ)/K)
    (hK : 0 < K) (hk : 3 ≤ k) : Real.log b - Real.log a ≤ (step k : ℝ)/Q := by
  let i := k-1
  have hi : 0 < i := by dsimp [i]; omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he : i+1 = k := by dsimp [i]; omega
  have he' : (i : ℝ)+1 = k := by exact_mod_cast he
  have hd : 0 < gridRatDen i := by unfold gridRatDen; positivity
  have hQ : (0 : ℝ) < Q := by norm_num [Q]
  have H := round_div (n := Q*gridRatNum i) hd
  have hround : (gridRatNum i : ℝ)/gridRatDen i ≤ (step k : ℝ)/Q := by
    refine (le_div_iff₀ hQ).mpr ?_
    rw [Nat.cast_mul] at H
    rw [div_mul_eq_mul_div]
    simpa [gridRatNum,gridRatDen,step,i,mul_comm] using H
  rw [ha,hb,Real.log_div hk'.ne' hK'.ne', Real.log_div hi'.ne' hK'.ne']
  calc
    _ = Real.log (((i : ℝ)+1)/(i : ℝ)) := by
      rw [Real.log_div (by positivity) hi'.ne',he']
      ring
    _ ≤ _ := (grid_ratio_upper hi).trans hround

set_option maxHeartbeats 1200000 in
theorem line_step (ha : a = ((k-1:ℕ):ℝ)/K) (hb : b = (k:ℝ)/K)
    (hK : 0 < K) (hk : 3 ≤ k) (hk' : k < K) (hs : σ = 1 ∨ σ = -1)
    {x y z p q : ℕ} (h0 : E P a σ x)
    (h : ∀ t ∈ Icc a b, Line (addPrime P t) a b (-σ) (max y z) (max p q)) :
    Line P a b σ x (avg k y z p q) := by
  obtain ⟨ha₀,_,hb₁⟩ := grid_endpoints ha hb hK hk hk'
  have hstep := log_le_step ha hb hK hk
  have hbase : 0 ≤ ((max y z : ℕ):ℝ)/S := by positivity
  have hslope : 0 ≤ ((max p q : ℕ):ℝ)/S := by positivity
  have hround : ((max y z : ℕ):ℝ)/S + (step k:ℝ)/Q/2*((max p q : ℕ):ℝ)/S ≤
      (avg k y z p q:ℝ)/S := by
    have H := mul_le_mul_of_nonneg_right (round_halfStep k) hslope
    have G := H.trans (round_scale (halfStep k) (max p q))
    unfold avg
    simp only [Nat.cast_add]
    rw [add_div, mul_div_assoc]
    exact add_le_add_right G _
  intro t ht
  rw [mul_comm ((avg k y z p q:ℝ)/S)]
  apply error_affine_extend_round hs ha₀ hb₁ h0 (fun t' ht' => h t' ht' t' ht')
    hbase hslope hstep _ t ht
  rwa [← mul_div_assoc]

theorem line_upper_cap (ha : a = ((k-1:ℕ):ℝ)/K) (hb : b = (k:ℝ)/K)
    (hK : 0 < K) (hk : 3 ≤ k) (hk' : k < K) {x : ℕ}
    (h : E P a 1 x) : Line P a b 1 x (cap K (k-1)) := by
  obtain ⟨ha₀,_,hb₁⟩ := grid_endpoints ha hb hK hk hk'
  intro t ht
  have hlog : 0 ≤ Real.log t - Real.log a := sub_nonneg.mpr (Real.log_le_log ha₀ ht.1)
  have hcap : 1/a ≤ (cap K (k-1) : ℝ)/S := by
    rw [ha,one_div_div]
    exact round_cap (by omega)
  have hu := error_upper_trivial_extend ha₀ hb₁ h t ht
  apply hu.mono
  have H := mul_le_mul_of_nonneg_left hcap hlog
  rw [← div_eq_mul_one_div,mul_comm (Real.log t - Real.log a)] at H
  exact add_le_add_right H _

theorem line_at_left {x p : ℕ} (hab : a ≤ b) (h : Line P a b σ x p) : E P a σ x := by
  simpa only [E,sub_self,mul_zero,add_zero] using h a ⟨le_rfl,hab⟩

theorem line_endpoint {x p : ℕ} (ha : a = ((k-1:ℕ):ℝ)/K) (hb : b = (k:ℝ)/K)
    (hK : 0 < K) (hk : 3 ≤ k) (hk' : k < K) (h : Line P a b σ x p) :
    E P b σ (x + scale (step k) p) := by
  obtain ⟨_,hab,_⟩ := grid_endpoints ha hb hK hk hk'
  have hstep := log_le_step ha hb hK hk
  have hslope : (0 : ℝ) ≤ (p : ℝ)/S := by positivity
  apply (h b ⟨hab,le_rfl⟩).mono
  push_cast
  rw [add_div]
  have hu := mul_le_mul_of_nonneg_left hstep hslope
  have hr : (p:ℝ)/S * ((step k:ℝ)/Q) ≤ (scale (step k) p:ℝ)/S :=
    by simpa only [mul_comm] using round_scale (step k) p
  exact add_le_add_right (hu.trans hr) _

theorem upper_endpoint {x p : ℕ} (ha : a = ((k-1:ℕ):ℝ)/K) (hb : b = (k:ℝ)/K)
    (hK : 0 < K) (hk : 3 ≤ k) (hk' : k < K) (h : Line P a b 1 x p)
    (htop : upEnd K k x p < top K) : E P b 1 (upEnd K k x p) := by
  obtain ⟨_,hab,_⟩ := grid_endpoints ha hb hK hk hk'
  have h0 := line_at_left hab h
  have hu := error_upper_trivial_shift hab h0
  have hJ : 1/a - 1/b ≤ (jump K k : ℝ)/S := by
    rw [ha,hb,one_div_div,one_div_div,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    exact round_jump (by omega)
  have hcap : E P b 1 (x+jump K k) := by
    apply hu.mono
    push_cast
    rw [add_div]
    exact add_le_add_right hJ _
  have hstep := line_endpoint ha hb hK hk hk' h
  have he : upEnd K k x p = x+min (jump K k) (scale (step k) p) := by
    unfold upEnd at htop ⊢
    by_cases hh : top K ≤ x+min (jump K k) (scale (step k) p)
    · simp only [min_eq_left hh,lt_self_iff_false] at htop
    · exact min_eq_right (le_of_not_ge hh)
  rw [he]
  rcases le_total (jump K k) (scale (step k) p) with hl | hr
  · simpa only [min_eq_left hl] using hcap
  · simpa only [min_eq_right hr] using hstep

theorem lower_endpoint {x p : ℕ} (ha : a = ((k-1:ℕ):ℝ)/K) (hb : b = (k:ℝ)/K)
    (hK : 0 < K) (hk : 3 ≤ k) (hk' : k < K)
    (h : Line P a b (-1) x p) : E P b (-1) (loEnd K k x p) := by
  have hk₀ : 0 < k := by omega
  have hcap : E P b (-1) (cap K k) := (error_trivial P b).mono (by
    rw [hb,one_div_div]
    exact round_cap hk₀)
  unfold loEnd
  rcases le_total (cap K k) (x+scale (step k) p) with hl | hr
  · simpa only [min_eq_left hl] using hcap
  · simpa only [min_eq_right hr] using line_endpoint ha hb hK hk hk' h

theorem lower_endpoint_if {x p : ℕ} (ha : a = ((k-1:ℕ):ℝ)/K) (hb : b = (k:ℝ)/K)
    (hK : 0 < K) (hk : 3 ≤ k) (hk' : k < K)
    (h : p < top K → Line P a b (-1) x p) : E P b (-1) (loEnd K k x p) := by
  by_cases hp : p < top K
  · exact lower_endpoint ha hb hK hk hk' (h hp)
  have hQ : 0 < Q := by norm_num [Q]
  have hstep : Q ≤ 4*k*step k :=
    (step_mul_lower (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
  have hs : S*K/k ≤ step k*p/Q := by
    apply (Nat.le_div_iff_mul_le hQ).2
    calc
      S*K/k*Q ≤ S*K/k*(4*k*step k) := Nat.mul_le_mul_left _ hstep
      _ = (S*K/k*k)*(4*step k) := by ring
      _ ≤ (S*K)*(4*step k) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = step k*top K := by unfold top; ring
      _ ≤ step k*p := Nat.mul_le_mul_left _ (by omega)
  have he : loEnd K k x p = cap K k := by
    unfold loEnd cap scale
    exact min_eq_left (by omega)
  rw [he]
  apply (error_trivial P b).mono
  rw [hb,one_div_div]
  exact round_cap (by omega)

end
end LegendreFloor.Grid

end GridSlopePart
