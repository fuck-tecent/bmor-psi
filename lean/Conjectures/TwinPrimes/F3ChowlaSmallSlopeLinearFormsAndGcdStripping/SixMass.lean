import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SixExtension

namespace Chowla06.Dual
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical
noncomputable section

variable {n d e r k l w q u δ a v b : ℕ} {R : R3}

/-- We bound the total absolute mass on all columns before summing
over the removed common divisor. A contribution for a fixed divisor
does not need to be invariant under changing the Wronskian basis. -/
theorem mass_long (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : q ≤ 6*k) (hs : 200*n ≤ r*r)
    (hw : l+w = wideA n d e r+1) (hl : l ≤ w) (hu : u ≤ wideV d e r)
    (hy : 0 < coeffLen n d e r k w u)
    (G : R3 × R3 → ℂ)
    (hR : R ≠ 0) (hc : δ+R.natDegree = boundCost n d e r k q)
    (hrep : ∀ (X : V3 (l+1)) (Y : V3 (w+1)),
      CrtSeriesOn r (wideV d e r-u) (coeffLen n d e r k l u) (coeffLen n d e r k w u)
        l w δ R X.val Y.val G) :
    (∑ t ∈ columnBox l w, ‖G t‖) * 3^(2*r) ≤
      (3:ℝ)^(wideA n d e r+(wideV d e r-u)+(w-l+2)/3) := by
  let b := (w-l+2)/3
  let v := wideV d e r-u
  have hsq : (∑ t ∈ columnBox l w, ‖G t‖^2) ≤
      (3:ℝ)^(l+w+2)*(3^(2*v+2*b)/3^(5*r)) := by
    apply varColumns_energy hR δ
    intro X Y
    obtain ⟨T,F,he',hf⟩ := crtSeriesOn_expand hR (hrep X Y)
    rw [he']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (le_div_iff₀ (by positivity)).mpr
    apply varLocal_total H he hr hk hq hs hw hl hu hy T F
    intro z hz _
    obtain ⟨g,h,I,J,ξ,ζ,f,h'⟩ := hf z hz
    refine ⟨g,h,I,J,R,ξ,ζ,f,?_⟩
    simp only [wideFreq, ← hc, ← Nat.sub_sub]
    exact h'
  rw [add_assoc (wideA n d e r)]
  apply varLift_square (b := 0) (by omega) hw
  rw [mul_zero, pow_zero, one_mul, add_zero, mul_add 2 v b, two_mul (l+w+2),
    pow_add _ (l+w+2),mul_assoc]
  have h := sq_sum_le_card_mul_sum_sq (s := columnBox l w) (f := fun t => ‖G t‖)
  rw [columnBox_card,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left hsq (by positivity))

/-- A pointwise estimate on the exact-height columns suffices when
the second coefficient length vanishes. -/
theorem mass_short (hr : 3 ≤ r) (hw : l+w = a+1)
    (G : R3 × R3 → ℂ)
    (h : ∀ t ∈ columnBox l w, ‖G t‖ * 3^(3*r) ≤ (3:ℝ)^(v+b)) :
    (∑ t ∈ columnBox l w, ‖G t‖) * 3^(2*r) ≤ (3:ℝ)^(a+v+b) := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 3^r)
  rw [mul_assoc, ← pow_add, show 2*r+r = 3*r by omega,sum_mul]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,columnBox_card,Nat.cast_pow,Nat.cast_ofNat,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem mass_degrees {U : Finset R3} (hu : ∀ P ∈ U, P.natDegree ≤ v)
    (g : R3 → ℝ) (hg : ∀ P ∈ U, g P ≤ (3:ℝ)^(a+(v-P.natDegree)+b)) :
    (∑ P ∈ U, g P) ≤ ((v+1:ℕ):ℝ) * (3:ℝ)^(a+v+b+1) := by
  have he : ∑ P ∈ U, g P =
      ∑ i ∈ range (v+1), ∑ P ∈ U.filter (fun P => P.natDegree = i), g P := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun P hp => ?_
    simp [Nat.lt_succ_of_le (hu P hp)]
  rw [he]
  have ht (i : ℕ) (hi : i ∈ range (v+1)) :
      ∑ P ∈ U.filter (fun P => P.natDegree = i), g P ≤ (3:ℝ)^(a+v+b+1) := by
    let S := U.filter (fun P => P.natDegree = i)
    have hc : S.card ≤ 3^(i+1) := by
      rw [← basisBox_card]
      apply card_le_card
      exact fun P hp => (basisBox_mem _ _).mpr (degree_le_natDegree.trans_lt
        (by rw [(mem_filter.mp hp).2, Nat.cast_lt]; omega))
    have h' (P : R3) (hp : P ∈ S) : g P ≤ (3:ℝ)^(a+(v-i)+b) := by
      obtain ⟨hP,hpi⟩ := mem_filter.mp hp
      exact (hg _ hP).trans_eq (by rw [hpi])
    refine (sum_le_sum h').trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans_eq ?_
    have := mem_range.mp hi
    rw [Nat.cast_pow,Nat.cast_ofNat, ← pow_add, show i+1+(a+(v-i)+b) = a+v+b+1 by omega]
  exact (sum_le_sum ht).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

theorem mass_lift {U S : Finset R3} (hb : 3*b ≤ w-l+2)
    (hu : ∀ P ∈ U, P.natDegree ≤ v)
    (hS : ∀ Z ∈ S, Z ≠ 0 ∧ ∃ E F : R3, W E F = Z ∧ E.natDegree = l ∧ F.natDegree = w)
    (f : R3 → ℂ) (G : R3 → R3 × R3 → ℂ)
    (hrep : ∀ Z ∈ S, ∀ t : R3 × R3, W t.1 t.2 = Z → t.1.natDegree = l →
      t.2.natDegree = w → f Z = ∑ P ∈ U, G P t)
    (h : ∀ P ∈ U, (∑ t ∈ columnBox l w, ‖G P t‖)*3^(2*r) ≤
      (3:ℝ)^(a+(v-P.natDegree)+b)) :
    (∑ Z ∈ S, ‖f Z‖)*3^(2*r) ≤ ((v+1:ℕ):ℝ) * (3:ℝ)^(a+v+1) := by
  have hm := basisCopies_sum hb hS (fun Z => ‖f Z‖)
    (fun t => ∑ P ∈ U, ‖G P t‖) (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
    (fun Z hz t ht he hf => by rw [hrep Z hz t ht he hf]; exact norm_sum_le _ _)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 3^b)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
  rw [sum_comm, sum_mul, mul_left_comm ((3:ℝ)^b) _ ((3:ℝ)^(a+v+1)),← pow_add,
    show b+(a+v+1) = a+v+b+1 by omega]
  exact mass_degrees hu _ h

end
end Chowla06.Dual
