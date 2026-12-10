import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P037
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P009
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P011
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P040
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P038

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Expand.
Source SHA256 8b2b6fad8eac7d68e7d5a2a5b8d43341149c67ce14052989e1d311f99e6eec52; Git blob 6218c9b152c973acf1d310e03b015f120d363cda.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Block H-B, Steps 1 to 4 of Section 4 (paper p. 27 to 28): the major-arc sum as an integral
over the arcs; on the arc of `j/q`, the arithmetic factor `1_{N | t} e(j (t/N)/q)` is a function
of the residues of `x₁ = b m n` and `y₁ = a r s` modulo `Q = |N| q`, hence a combination of
products of characters `χ(b m) χ'(a r)` with coefficients depending on `n` and `s` only; the
archimedean factor is the Fourier integral of Lemma 4.1; so the sum over the six variables is a
combination of at most `Q⁴` double integrals `∫∫ F(τ₁, τ₂) P(τ₁) P'(τ₂)`. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

/-! ## The kernel as an integral over the arcs -/

/-- The integrand of `H^maj_N` at the point `θ`. -/
def kerθ (N : ℤ) (ψ : ℝ → ℝ) (Y : ℕ) (θ : ℝ) (t : ℤ) (a b : ℕ) : ℂ :=
  (if N ∣ t then (1 : ℂ) else 0) * ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ))

lemma continuous_kerθ (N : ℤ) (ψ : ℝ → ℝ) (Y : ℕ) (t : ℤ) (a b : ℕ) :
    Continuous fun θ => kerθ N ψ Y θ t a b := by
  unfold kerθ
  fun_prop

lemma Hmaj_eq (x : ℝ) (N : ℤ) (ψ : ℝ → ℝ) (A₀ : ℝ) (Y : ℕ) (t : ℤ) (a b : ℕ) :
    Hmaj x N ψ A₀ Y t a b = ∫ θ in majorArcs (Real.log x) A₀ Y, kerθ N ψ Y θ t a b := by
  unfold Hmaj kerθ
  by_cases h : N ∣ t
  · simp only [h, if_true, one_mul]
    rw [integral_const_mul]
  · simp [h]

/-- The sum over the six variables at the point `θ`. -/
def Gθ (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) (θ : ℝ) : ℂ :=
  ∑ a ∈ AY x N k lam Y, ∑ b ∈ AY x N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
      α m * star (α r) * β n * star (β s) *
      kerθ N ψ Y θ ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

lemma integrable_of_cont {M : Set ℝ} (hM : M ⊆ Set.Icc 0 1) {f : ℝ → ℂ} (hf : Continuous f) :
    Integrable f (volume.restrict M) :=
  (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set hM

theorem Qmaj_eq_int (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) :
    QmajY x N k lam η ψ A₀ h I₁ I₂ α β Y =
      ∫ θ in majorArcs (Real.log x) A₀ Y, Gθ x N k lam η ψ h I₁ I₂ α β Y θ := by
  have hM : majorArcs (Real.log x) A₀ Y ⊆ Set.Icc 0 1 := fun θ hθ => ⟨hθ.1, hθ.2.1⟩
  have hc := continuous_kerθ N ψ Y
  symm
  unfold Gθ QmajY
  rw [integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    repeat (first | exact continuous_const.mul (hc _ _ _) |
      refine continuous_finsetSum _ fun _ _ => ?_)))]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum _ (fun i _ => integrable_of_cont hM (by
    exact continuous_const.mul (hc _ _ _)))]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_const_mul, Hmaj_eq]

/-! ## The arithmetic factor -/

/-- `1_{N | t} e(j (t/N) / q)`. -/
def Phi (N : ℤ) (q : ℕ) (j : ℤ) (t : ℤ) : ℂ :=
  if N ∣ t then ee ((j : ℝ) * ((t / N : ℤ) : ℝ) / q) else 0

lemma Phi_periodic {N : ℤ} (hN : N ≠ 0) {q : ℕ} (hq : 0 < q) (j : ℤ) {t t' : ℤ}
    (h : ((N.natAbs * q : ℕ) : ℤ) ∣ t - t') : Phi N q j t = Phi N q j t' := by
  obtain ⟨z, hz⟩ := h
  have hNQ : N ∣ ((N.natAbs * q : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact Dvd.dvd.mul_right (Int.dvd_natAbs.mpr dvd_rfl) _
  have hdiff : N ∣ t - t' := by rw [hz]; exact Dvd.dvd.mul_right hNQ _
  unfold Phi
  by_cases ht : N ∣ t
  · have ht' : N ∣ t' := by
      have := dvd_sub ht hdiff
      simpa using this
    rw [if_pos ht, if_pos ht']
    obtain ⟨u, rfl⟩ := ht
    obtain ⟨u', rfl⟩ := ht'
    rw [Int.mul_ediv_cancel_left _ hN, Int.mul_ediv_cancel_left _ hN]
    have hz' : N * (u - u') = |N| * (q * z) := by
      have : N * u - N * u' = ((N.natAbs * q : ℕ) : ℤ) * z := hz
      rw [Nat.cast_mul, Int.natCast_natAbs] at this
      linear_combination this
    obtain ⟨w, hw⟩ : ∃ w : ℤ, u - u' = q * w := by
      rcases abs_choice N with hA | hA
      · refine ⟨z, mul_left_cancel₀ hN ?_⟩
        rw [hz', hA]
      · refine ⟨-z, mul_left_cancel₀ hN ?_⟩
        rw [hz', hA]; ring
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hsplit : (j : ℝ) * (u : ℝ) / q = (j : ℝ) * (u' : ℝ) / q + ((j * w : ℤ) : ℝ) := by
      have hu' : (u : ℝ) = u' + (q : ℝ) * w := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hw
        push_cast at this
        linarith
      rw [hu']
      push_cast
      field_simp
    rw [hsplit, ee_add, ee_int, mul_one]
  · have ht' : ¬ N ∣ t' := by
      intro ht'
      exact ht (by have := dvd_add hdiff ht'; simpa using this)
    rw [if_neg ht, if_neg ht']

lemma norm_Phi_le (N : ℤ) (q : ℕ) (j : ℤ) (t : ℤ) : ‖Phi N q j t‖ ≤ 1 := by
  unfold Phi
  split_ifs
  · rw [norm_ee]
  · simp

lemma Phi_decomp {N : ℤ} (hN : N ≠ 0) {q : ℕ} (hq : 0 < q) (j : ℤ) (Q : ℕ) [NeZero Q]
    (hQ : Q = N.natAbs * q) (x₁ y₁ : ℕ) :
    Phi N q j ((x₁ : ℤ) - (y₁ : ℤ)) =
      ∑ c : ZMod Q, ∑ d : ZMod Q, Phi N q j ((c.val : ℤ) - (d.val : ℤ)) *
        (if ((x₁ : ZMod Q)) = c then (1 : ℂ) else 0) *
        (if ((y₁ : ZMod Q)) = d then (1 : ℂ) else 0) := by
  have hsum : ∑ c : ZMod Q, ∑ d : ZMod Q, Phi N q j ((c.val : ℤ) - (d.val : ℤ)) *
      (if ((x₁ : ZMod Q)) = c then (1 : ℂ) else 0) *
      (if ((y₁ : ZMod Q)) = d then (1 : ℂ) else 0) =
      Phi N q j (((x₁ : ZMod Q).val : ℤ) - ((y₁ : ZMod Q).val : ℤ)) := by
    rw [Finset.sum_eq_single (x₁ : ZMod Q)]
    · rw [Finset.sum_eq_single (y₁ : ZMod Q)]
      · simp
      · intro d _ hd
        rw [if_neg (Ne.symm hd)]; simp
      · intro h; exact absurd (mem_univ _) h
    · intro c _ hc
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [if_neg (Ne.symm hc)]; simp
    · intro h; exact absurd (mem_univ _) h
  rw [hsum]
  symm
  apply Phi_periodic hN hq j
  rw [← hQ]
  rw [ZMod.val_natCast, ZMod.val_natCast]
  have h1 : (Q : ℤ) ∣ ((x₁ % Q : ℕ) : ℤ) - (x₁ : ℤ) := by
    rw [Int.natCast_mod]
    exact (Int.mod_modEq _ _).symm.dvd
  have h2 : (Q : ℤ) ∣ ((y₁ % Q : ℕ) : ℤ) - (y₁ : ℤ) := by
    rw [Int.natCast_mod]
    exact (Int.mod_modEq _ _).symm.dvd
  have := dvd_sub h1 h2
  convert this using 1
  ring

/-! ## The kernel on one arc -/

/-- The archimedean factor `ψ₁(Ξ (w - w')) e(λ Ξ (w - w'))`. -/
def Kf (ψ : ℝ → ℝ) (Ξ lamv w w' : ℝ) : ℂ :=
  ((ψ (Ξ * (w - w')) : ℝ) : ℂ) * ee (lamv * Ξ * (w - w'))

lemma exp_eq_ee (θ : ℝ) (z : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * ((z : ℤ) : ℂ)) = ee (θ * z) := by
  unfold ee
  congr 1
  push_cast
  ring

lemma ker_split {N : ℤ} (hN : N ≠ 0) (ψ : ℝ → ℝ) {Y : ℕ} (θ : ℝ) {q : ℕ} (j : ℤ)
    (Ξ w w' : ℝ) (t : ℤ) (a b : ℕ)
    (hw : Ξ * (w - w') = (t : ℝ) / ((N : ℝ) * (Y : ℝ))) (hY : (Y : ℝ) ≠ 0) :
    kerθ N ψ Y θ t a b =
      Phi N q j t * Kf ψ Ξ ((θ - (j : ℝ) / q) * Y) w w' * ee (-(θ * b)) * ee (θ * a) := by
  unfold kerθ Phi Kf
  by_cases ht : N ∣ t
  · obtain ⟨u, rfl⟩ := ht
    rw [if_pos ⟨u, rfl⟩, if_pos ⟨u, rfl⟩, one_mul, Int.mul_ediv_cancel_left _ hN, exp_eq_ee]
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have hΞ : Ξ * (w - w') = (u : ℝ) / Y := by rw [hw]; push_cast; field_simp
    have e1 : (θ - (j : ℝ) / q) * Y * Ξ * (w - w') = (θ - (j : ℝ) / q) * u := by
      rw [mul_assoc _ Ξ, hΞ]; field_simp
    rw [e1, hw]
    have e2 : ee (θ * ((u - (b : ℤ) + (a : ℤ) : ℤ) : ℝ)) =
        ee ((j : ℝ) * (u : ℝ) / q) * ee ((θ - (j : ℝ) / q) * u) * ee (-(θ * b)) * ee (θ * a) := by
      rw [← ee_add, ← ee_add, ← ee_add]
      congr 1
      push_cast
      ring
    rw [e2]
    ring
  · rw [if_neg ht, if_neg ht]
    simp

/-! ## The bilinear form as a double integral -/

theorem bilinear_integral {ι κ : Type*} (s₁ : Finset ι) (s₂ : Finset κ) (X : ι → ℂ) (Z : κ → ℂ)
    (w : ι → ℝ) (w' : κ → ℝ) (hw : ∀ i ∈ s₁, 0 < w i) (hw' : ∀ j ∈ s₂, 0 < w' j)
    (F : ℝ × ℝ → ℂ) (hF : Integrable F) :
    ∑ i ∈ s₁, ∑ j ∈ s₂, X i * Z j *
        ∫ p : ℝ × ℝ, F p * ((w i : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
          ((w' j : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)) =
      ∫ p : ℝ × ℝ, F p *
        (∑ i ∈ s₁, X i * ((w i : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ))) *
        (∑ j ∈ s₂, Z j * ((w' j : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ))) := by
  have hint : ∀ i ∈ s₁, ∀ j ∈ s₂, Integrable (fun p : ℝ × ℝ => X i * Z j * (F p *
      ((w i : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) * ((w' j : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)))) := by
    intro i hi j hj
    refine Integrable.const_mul ?_ _
    have hc : Continuous fun p : ℝ × ℝ => ((w i : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
        ((w' j : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ)) :=
      ((continuous_cpowI (hw i hi)).comp continuous_fst).mul
        ((continuous_cpowI (hw' j hj)).comp continuous_snd)
    have hb : ∀ p : ℝ × ℝ, ‖((w i : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) *
        ((w' j : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ))‖ ≤ 1 := by
      intro p
      rw [norm_mul, norm_cpowI (hw i hi), norm_cpowI (hw' j hj), one_mul]
    have := hF.mul_bdd (c := 1) hc.aestronglyMeasurable (Filter.Eventually.of_forall hb)
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.mul_apply]
    ring
  have hexp : ∀ p : ℝ × ℝ, F p *
      (∑ i ∈ s₁, X i * ((w i : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ))) *
      (∑ j ∈ s₂, Z j * ((w' j : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ))) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, X i * Z j * (F p *
        ((w i : ℝ) : ℂ) ^ (Complex.I * (p.1 : ℂ)) * ((w' j : ℝ) : ℂ) ^ (Complex.I * (p.2 : ℂ))) := by
    intro p
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ fun j hj => hint i hi j hj)]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ (fun j hj => hint i hi j hj)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]

/-! ## Reordering the six sums -/

lemma reorder6 (A I J : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, F a b m r n s =
      ∑ p ∈ A ×ˢ (I ×ˢ J), ∑ p' ∈ A ×ˢ (I ×ˢ J), F p'.1 p.1 p.2.1 p'.2.1 p.2.2 p'.2.2 := by
  simp only [Finset.sum_product]
  refine Finset.sum_comm.trans (sum_congr rfl fun b _ => ?_)
  refine Finset.sum_comm.trans (sum_congr rfl fun m _ => ?_)
  exact (sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

lemma sum6_pull {ι : Type*} (T : Finset ι) (A I J : Finset ℕ)
    (F : ι → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, ∑ i ∈ T, F i a b m r n s =
      ∑ i ∈ T, ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, F i a b m r n s := by
  have h1 : ∀ G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ,
      ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, G a b m r n s =
      ∑ p ∈ A ×ˢ (A ×ˢ (I ×ˢ (I ×ˢ (J ×ˢ J)))), G p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    intro G
    simp only [Finset.sum_product]
  rw [h1 (fun a b m r n s => ∑ i ∈ T, F i a b m r n s), Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [h1]

end KcShiftTII.HB

end
end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Fourier.
Source SHA256 f2ef35cfe3e4b337dbc79614e4c5f25abe779f96746d9b0b7f44d268669324d6; Git blob ea925e2f33e3cd3d7a7e6a50c8082077d0596e10.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-! Block H-B, Step 5 of Section 4 (paper p. 28): the double integral of the frequency density
against two Dirichlet polynomials.  With `σ = τ₁ + τ₂` and the bound of Lemma 4.1, the inequality
`|ab| ≤ (|a|² + |b|²)/2` and Tonelli reduce it to the weighted mean values
`I(σ) = ∫ (1 + |2τ - σ|/T₂)^(-4) |P(τ)|² dτ`, used with one bound for `|σ| ≤ x` and a weaker one
for all `σ`. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

lemma wt_two_mul {T : ℝ} (hT : 0 < T) (s τ : ℝ) :
    wt T 0 (2 * τ - s) = wt (T / 2) (s / 2) τ := by
  unfold wt
  congr 2
  rw [sub_zero, show 2 * τ - s = 2 * (τ - s / 2) by ring, abs_mul, abs_two]
  field_simp

lemma wt_le_inv_sq {Λ : ℝ} (hΛ : 0 < Λ) (s : ℝ) :
    wt Λ 0 s ≤ (1 + (s / Λ) ^ 2)⁻¹ := by
  unfold wt
  set u := |s| / Λ with hu
  have hu0 : 0 ≤ u := by positivity
  have hsq : (s / Λ) ^ 2 = u ^ 2 := by rw [hu, div_pow, div_pow, sq_abs]
  rw [sub_zero, ← hu, hsq, Real.rpow_neg (by positivity),
    show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  apply inv_anti₀ (by positivity)
  nlinarith [sq_nonneg u, mul_nonneg hu0 (sq_nonneg u), sq_nonneg (u ^ 2)]

lemma wt_tail {Λ x : ℝ} (hΛ : 0 < Λ) (hx : Λ ≤ x) (s : ℝ) (hs : x < |s|) :
    wt Λ 0 s ≤ 2 * (Λ / x) ^ 2 * (1 + (s / Λ) ^ 2)⁻¹ := by
  unfold wt
  have hx0 : 0 < x := lt_of_lt_of_le hΛ hx
  set u := |s| / Λ with hu
  have hu1 : x / Λ < u := div_lt_div_of_pos_right hs hΛ
  have hxΛ : 1 ≤ x / Λ := (one_le_div hΛ).mpr hx
  have hu0 : 1 < u := lt_of_le_of_lt hxΛ hu1
  have hsq : (s / Λ) ^ 2 = u ^ 2 := by rw [hu, div_pow, div_pow, sq_abs]
  rw [sub_zero, ← hu, hsq, Real.rpow_neg (by positivity),
    show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hΛx : Λ / x = (x / Λ)⁻¹ := by rw [inv_div]
  rw [hΛx]
  set y := x / Λ with hy
  have hy0 : 0 < y := by positivity
  -- (1+u)^4 ≥ u^4 ≥ u^2 y^2 and 1 + u^2 ≤ 2 u^2
  rw [inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv]
  rw [div_div, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ (by positivity)]
  have h1 : 1 + u ^ 2 ≤ 2 * u ^ 2 := by nlinarith
  have h2 : y ^ 2 ≤ u ^ 2 := by nlinarith
  have h3 : u ^ 4 ≤ (1 + u) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h4 : y ^ 2 * (1 + u ^ 2) ≤ 2 * u ^ 4 := by nlinarith
  nlinarith [h3, h4]

lemma integral_inv_one_add_sq_div {Λ : ℝ} (hΛ : 0 < Λ) :
    ∫ s : ℝ, (1 + (s / Λ) ^ 2)⁻¹ = Λ * Real.pi := by
  have := MeasureTheory.Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) Λ
  rw [this, integral_univ_inv_one_add_sq, abs_of_pos hΛ, smul_eq_mul]

lemma integrable_inv_one_add_sq_div {Λ : ℝ} (hΛ : 0 < Λ) :
    Integrable (fun s : ℝ => (1 + (s / Λ) ^ 2)⁻¹) :=
  (integrable_inv_one_add_sq).comp_div hΛ.ne'

/-- The bound for one Dirichlet polynomial: `∫ A(s) I(s) ds`. -/
lemma half_bound {Λ T₂ x Ks Kb : ℝ} (hΛ : 0 < Λ) (hT₂ : 0 < T₂) (hx : Λ ≤ x)
    (hKs : 0 ≤ Ks) (hKb : 0 ≤ Kb) (P : ℝ → ℂ) (hP : Continuous P) (CP : ℝ)
    (hPb : ∀ τ, ‖P τ‖ ≤ CP)
    (hIb : ∀ s, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P τ‖ ^ 2 ≤ Kb)
    (hIs : ∀ s, |s| ≤ x → ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P τ‖ ^ 2 ≤ Ks) :
    ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P τ‖ ^ 2) ≤
      ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
  have hT : 0 < T₂ / 2 := by positivity
  have inner : ∀ s, ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P τ‖ ^ 2) =
      ENNReal.ofReal (wt Λ 0 s) * ENNReal.ofReal (∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P τ‖ ^ 2) := by
    intro s
    have hint := integrable_wt_mul hT (s / 2) P hP CP hPb
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun τ => mul_nonneg (wt_nonneg hT _ _) (by positivity))]
    rw [← lintegral_const_mul _ (by
      apply Measurable.ennreal_ofReal
      apply Continuous.measurable
      have := continuous_wt hT (s / 2)
      fun_prop)]
    refine lintegral_congr fun τ => ?_
    rw [← ENNReal.ofReal_mul (wt_nonneg hΛ _ _), wt_two_mul hT₂, mul_assoc]
  have hpt : ∀ s, ENNReal.ofReal (wt Λ 0 s) *
      ENNReal.ofReal (∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P τ‖ ^ 2) ≤
      ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹) := by
    intro s
    rw [← ENNReal.ofReal_mul (wt_nonneg hΛ _ _)]
    apply ENNReal.ofReal_le_ofReal
    have hw0 := wt_nonneg hΛ 0 s
    have hinv : 0 ≤ (1 + (s / Λ) ^ 2)⁻¹ := by positivity
    by_cases hs : |s| ≤ x
    · have h1 := hIs s hs
      have h2 := wt_le_inv_sq hΛ s
      calc wt Λ 0 s * ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P τ‖ ^ 2 ≤ wt Λ 0 s * Ks :=
            mul_le_mul_of_nonneg_left h1 hw0
        _ ≤ (1 + (s / Λ) ^ 2)⁻¹ * Ks := mul_le_mul_of_nonneg_right h2 hKs
        _ ≤ (Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Λ / x)]) hinv
    · push Not at hs
      have h1 := hIb s
      have h2 := wt_tail hΛ hx s hs
      calc wt Λ 0 s * ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P τ‖ ^ 2 ≤ wt Λ 0 s * Kb :=
            mul_le_mul_of_nonneg_left h1 hw0
        _ ≤ (2 * (Λ / x) ^ 2 * (1 + (s / Λ) ^ 2)⁻¹) * Kb := mul_le_mul_of_nonneg_right h2 hKb
        _ ≤ (Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹ := by
            have : (2 * (Λ / x) ^ 2 * (1 + (s / Λ) ^ 2)⁻¹) * Kb =
                (2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹ := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (by linarith) hinv
  calc ∫⁻ s, ∫⁻ τ, ENNReal.ofReal (wt Λ 0 s * wt T₂ 0 (2 * τ - s) * ‖P τ‖ ^ 2)
      = ∫⁻ s, ENNReal.ofReal (wt Λ 0 s) *
          ENNReal.ofReal (∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P τ‖ ^ 2) := lintegral_congr inner
    _ ≤ ∫⁻ s, ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (∫ s, (Ks + 2 * (Λ / x) ^ 2 * Kb) * (1 + (s / Λ) ^ 2)⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal
          ((integrable_inv_one_add_sq_div hΛ).const_mul _)
          (Filter.Eventually.of_forall fun s => by
            have : 0 ≤ (1 + (s / Λ) ^ 2)⁻¹ := by positivity
            have : 0 ≤ Ks + 2 * (Λ / x) ^ 2 * Kb := by positivity
            positivity)]
    _ = ENNReal.ofReal ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
        rw [integral_const_mul, integral_inv_one_add_sq_div hΛ]

/-- Step 5 of Section 4: `|∫∫ F P₁ P₂| ≤ K₀ (K_s + 2 (Λ/x)² K_b) π Λ` when
`|F(τ₁, τ₂)| ≤ K₀ A(τ₁ + τ₂) B(τ₁ - τ₂)` and both weighted mean values are bounded. -/
theorem fourier_bound (F : ℝ × ℝ → ℂ) (hFc : Continuous F)
    {K₀ Λ T₂ x Ks Kb : ℝ} (hK₀ : 0 ≤ K₀) (hΛ : 0 < Λ) (hT₂ : 0 < T₂) (hx : Λ ≤ x)
    (hKs : 0 ≤ Ks) (hKb : 0 ≤ Kb)
    (hF : ∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤ K₀ * wt Λ 0 (τ₁ + τ₂) * wt T₂ 0 (τ₁ - τ₂))
    (P₁ P₂ : ℝ → ℂ) (hP₁ : Continuous P₁) (hP₂ : Continuous P₂) (CP : ℝ)
    (hb₁ : ∀ τ, ‖P₁ τ‖ ≤ CP) (hb₂ : ∀ τ, ‖P₂ τ‖ ≤ CP)
    (hI₁b : ∀ s, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₁ τ‖ ^ 2 ≤ Kb)
    (hI₁s : ∀ s, |s| ≤ x → ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₁ τ‖ ^ 2 ≤ Ks)
    (hI₂b : ∀ s, ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₂ τ‖ ^ 2 ≤ Kb)
    (hI₂s : ∀ s, |s| ≤ x → ∫ τ, wt (T₂ / 2) (s / 2) τ * ‖P₂ τ‖ ^ 2 ≤ Ks) :
    ‖∫ p : ℝ × ℝ, F p * P₁ p.1 * P₂ p.2‖ ≤
      K₀ * ((Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi)) := by
  set R := (Ks + 2 * (Λ / x) ^ 2 * Kb) * (Λ * Real.pi) with hR
  have hR0 : 0 ≤ R := by positivity
  set A : ℝ → ℝ := wt Λ 0 with hA
  set B : ℝ → ℝ := wt T₂ 0 with hB
  have hAc : Continuous A := continuous_wt hΛ 0
  have hBc : Continuous B := continuous_wt hT₂ 0
  have hA0 : ∀ s, 0 ≤ A s := wt_nonneg hΛ 0
  have hB0 : ∀ s, 0 ≤ B s := wt_nonneg hT₂ 0
  -- the two majorants
  set g₁ : ℝ × ℝ → ℝ := fun p => A (p.1 + p.2) * B (p.1 - p.2) * ‖P₁ p.1‖ ^ 2 with hg₁
  set g₂ : ℝ × ℝ → ℝ := fun p => A (p.1 + p.2) * B (p.1 - p.2) * ‖P₂ p.2‖ ^ 2 with hg₂
  have hg₁c : Continuous g₁ := by
    simp only [hg₁]; fun_prop
  have hg₂c : Continuous g₂ := by
    simp only [hg₂]; fun_prop
  have hpt : ∀ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ p.1 * P₂ p.2‖ ≤
      ENNReal.ofReal (K₀ / 2) * (ENNReal.ofReal (g₁ p) + ENNReal.ofReal (g₂ p)) := by
    intro p
    obtain ⟨τ₁, τ₂⟩ := p
    have hg10 : 0 ≤ g₁ (τ₁, τ₂) := by simp only [hg₁]; have := hA0 (τ₁ + τ₂); have := hB0 (τ₁ - τ₂); positivity
    have hg20 : 0 ≤ g₂ (τ₁, τ₂) := by simp only [hg₂]; have := hA0 (τ₁ + τ₂); have := hB0 (τ₁ - τ₂); positivity
    rw [← ENNReal.ofReal_add hg10 hg20, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul, norm_mul]
    have h1 := hF τ₁ τ₂
    have hAB : 0 ≤ A (τ₁ + τ₂) * B (τ₁ - τ₂) := mul_nonneg (hA0 _) (hB0 _)
    have hamgm : ‖P₁ τ₁‖ * ‖P₂ τ₂‖ ≤ (‖P₁ τ₁‖ ^ 2 + ‖P₂ τ₂‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖P₁ τ₁‖ - ‖P₂ τ₂‖)]
    simp only [hg₁, hg₂]
    calc ‖F (τ₁, τ₂)‖ * ‖P₁ τ₁‖ * ‖P₂ τ₂‖ = ‖F (τ₁, τ₂)‖ * (‖P₁ τ₁‖ * ‖P₂ τ₂‖) := by ring
      _ ≤ (K₀ * A (τ₁ + τ₂) * B (τ₁ - τ₂)) * ((‖P₁ τ₁‖ ^ 2 + ‖P₂ τ₂‖ ^ 2) / 2) :=
          mul_le_mul h1 hamgm (by positivity) (by
            have := hA0 (τ₁ + τ₂); have := hB0 (τ₁ - τ₂); positivity)
      _ = K₀ / 2 * (A (τ₁ + τ₂) * B (τ₁ - τ₂) * ‖P₁ τ₁‖ ^ 2 +
            A (τ₁ + τ₂) * B (τ₁ - τ₂) * ‖P₂ τ₂‖ ^ 2) := by ring
  -- the integral of g₁
  have hI1 : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₁ p) ≤ ENNReal.ofReal R := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hg₁c.measurable.ennreal_ofReal.aemeasurable)]
    have hsub : ∀ τ₁, ∫⁻ τ₂, ENNReal.ofReal (g₁ (τ₁, τ₂)) =
        ∫⁻ s, ENNReal.ofReal (A s * B (2 * τ₁ - s) * ‖P₁ τ₁‖ ^ 2) := by
      intro τ₁
      rw [← lintegral_add_left_eq_self
        (fun s => ENNReal.ofReal (A s * B (2 * τ₁ - s) * ‖P₁ τ₁‖ ^ 2)) τ₁]
      refine lintegral_congr fun τ₂ => ?_
      simp only [hg₁]
      congr 3
      ring
    simp_rw [hsub]
    rw [lintegral_lintegral_swap (by
      apply Measurable.aemeasurable
      apply Measurable.ennreal_ofReal
      apply Continuous.measurable
      fun_prop)]
    exact half_bound hΛ hT₂ hx hKs hKb P₁ hP₁ CP hb₁ hI₁b hI₁s
  have hI2 : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ p) ≤ ENNReal.ofReal R := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ (hg₂c.measurable.ennreal_ofReal.aemeasurable)]
    have hsub : ∀ τ₂, ∫⁻ τ₁, ENNReal.ofReal (g₂ (τ₁, τ₂)) =
        ∫⁻ s, ENNReal.ofReal (A s * B (2 * τ₂ - s) * ‖P₂ τ₂‖ ^ 2) := by
      intro τ₂
      rw [← lintegral_add_left_eq_self
        (fun s => ENNReal.ofReal (A s * B (2 * τ₂ - s) * ‖P₂ τ₂‖ ^ 2)) τ₂]
      refine lintegral_congr fun τ₁ => ?_
      simp only [hg₂, hB, wt]
      congr 4
      · ring
      · rw [show τ₁ - τ₂ - 0 = -(2 * τ₂ - (τ₂ + τ₁) - 0) by ring, abs_neg]
    simp_rw [hsub]
    rw [lintegral_lintegral_swap (by
      apply Measurable.aemeasurable
      apply Measurable.ennreal_ofReal
      apply Continuous.measurable
      fun_prop)]
    exact half_bound hΛ hT₂ hx hKs hKb P₂ hP₂ CP hb₂ hI₂b hI₂s
  have htot : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ p.1 * P₂ p.2‖ ≤
      ENNReal.ofReal (K₀ * R) := by
    calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ p.1 * P₂ p.2‖
        ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (K₀ / 2) *
            (ENNReal.ofReal (g₁ p) + ENNReal.ofReal (g₂ p)) := lintegral_mono hpt
      _ = ENNReal.ofReal (K₀ / 2) * ((∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₁ p)) +
            ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (g₂ p)) := by
          rw [lintegral_const_mul _ (by
            exact (hg₁c.measurable.ennreal_ofReal).add (hg₂c.measurable.ennreal_ofReal)),
            lintegral_add_left (hg₁c.measurable.ennreal_ofReal)]
      _ ≤ ENNReal.ofReal (K₀ / 2) * (ENNReal.ofReal R + ENNReal.ofReal R) := by
          gcongr
      _ = ENNReal.ofReal (K₀ * R) := by
          rw [← ENNReal.ofReal_add hR0 hR0, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  calc ‖∫ p : ℝ × ℝ, F p * P₁ p.1 * P₂ p.2‖
      ≤ ENNReal.toReal (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ‖F p * P₁ p.1 * P₂ p.2‖) :=
        norm_integral_le_lintegral_norm _
    _ ≤ K₀ * R := ENNReal.toReal_le_of_le_ofReal (by positivity) htot

end KcShiftTII.HB

end
end SourcePart002

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Inputs.
Source SHA256 805b0994738169402ebb7632716cba899a26d6b8d80674f38406b1d92689afdb; Git blob 6af12aba3d55ecd1416523449f77aeb779f21950.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart003

/-! Block H-B, the analytic inputs in the form used in Section 4:
the weighted mean value theorem of Lemma 4.2 (from KcShiftLem113 with `q = 1`), the second
divisor moment (from KcShiftLem31 with modulus 1), and the product of two Dirichlet polynomials
as one Dirichlet polynomial with coefficients bounded by the divisor function. -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

lemma dirichlet_one_apply (ψ : DirichletCharacter ℂ 1) (u : ℕ) : ψ (u : ZMod 1) = 1 := by
  have h : (u : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h, map_one]

/-- Lemma 4.2 with the weight, and its tail (KcShiftLem113 with `q = 1`). -/
theorem mv_weighted (U : ℝ) (hU : 1 ≤ U) (c : ℕ → ℂ) (T σ₀ : ℝ) (hT : 0 < T) :
    (∫ τ, wt T σ₀ τ * ‖∑ u ∈ Icc 1 ⌊U⌋₊, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤
      80 * (T + U) * ∑ u ∈ Icc 1 ⌊U⌋₊, ‖c u‖ ^ 2) ∧
    ∀ D : ℝ, T ≤ D →
      ∫ τ in {τ : ℝ | D < |τ - σ₀|},
          wt T σ₀ τ * ‖∑ u ∈ Icc 1 ⌊U⌋₊, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 ≤
        304 * (T / D) ^ 3 * (T + U) * ∑ u ∈ Icc 1 ⌊U⌋₊, ‖c u‖ ^ 2 := by
  have h := (Conjectures.Goldbach.KcShiftLem113HybridMeanValue 1 0 0 U le_rfl hU c).2 T σ₀ hT
  simp only [Nat.totient_one, Nat.cast_one, div_one, mul_one] at h
  have hP : ∀ (ψ : DirichletCharacter ℂ 1) (τ : ℝ),
      ∑ u ∈ Icc 1 ⌊U⌋₊, c u * ψ (u : ZMod 1) * (u : ℂ) ^ (Complex.I * (τ : ℂ)) =
        ∑ u ∈ Icc 1 ⌊U⌋₊, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ)) := by
    intro ψ τ
    refine sum_congr rfl fun u _ => ?_
    rw [dirichlet_one_apply, mul_one]
  simp only [hP] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · refine le_trans ?_ h1
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun ψ : DirichletCharacter ℂ 1 =>
      ∫ τ : ℝ, (1 + |τ - σ₀| / T) ^ (-(4 : ℝ)) *
        ‖∑ u ∈ Icc 1 ⌊U⌋₊, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2)
      (fun ψ _ => integral_nonneg fun τ => mul_nonneg (wt_nonneg hT σ₀ τ) (by positivity))
      (mem_univ 1))
    rfl
  · intro D hD
    refine le_trans ?_ (h2 D hD)
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun ψ : DirichletCharacter ℂ 1 =>
      ∫ τ in {τ : ℝ | D < |τ - σ₀|}, (1 + |τ - σ₀| / T) ^ (-(4 : ℝ)) *
        ‖∑ u ∈ Icc 1 ⌊U⌋₊, c u * (u : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2)
      (fun ψ _ => setIntegral_nonneg
        (measurableSet_lt measurable_const ((measurable_id.sub_const _).abs))
        fun τ _ => mul_nonneg (wt_nonneg hT σ₀ τ) (by positivity))
      (mem_univ 1))
    rfl

/-- The second divisor moment: `Σ_{u ≤ y} τ(u)² ≤ C y (log y)³` (KcShiftLem31 with `ℓ = 1`). -/
theorem divisor_moment : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 3 ≤ y →
    ∑ u ∈ Icc 1 ⌊y⌋₊, ((u.divisors.card : ℝ) ^ 2) ≤ C * y * Real.log y ^ 3 := by
  obtain ⟨C, hC, h⟩ := Conjectures.Goldbach.KcShiftLem31DivisorProgression
  refine ⟨C, hC, fun y hy => ?_⟩
  have h1 := h y hy 1 le_rfl (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by linarith) (by norm_num)) 0
  have hf : (Icc 1 ⌊y⌋₊).filter (fun u : ℕ => (u : ℤ) % ((1 : ℕ) : ℤ) = (0 : ℤ) % ((1 : ℕ) : ℤ)) =
      Icc 1 ⌊y⌋₊ := by
    apply filter_true_of_mem
    intro u _
    simp
  rw [hf] at h1
  have hd : (∑ d₁ ∈ (1 : ℕ).divisors, ∑ d₂ ∈ ((1 : ℕ) / d₁).divisors,
      ((((1 : ℕ) / (d₁ * d₂)).divisors).card : ℝ)) = 1 := by
    simp
  rw [hd] at h1
  simpa using h1

/-- The product of two Dirichlet polynomials. -/
def conv (I₁ I₂ : Finset ℕ) (f g : ℕ → ℂ) (u : ℕ) : ℂ :=
  ∑ m ∈ I₁, ∑ n ∈ I₂, if m * n = u then f m * g n else 0

theorem conv_eq (I₁ I₂ : Finset ℕ) (f g : ℕ → ℂ) (U : ℕ)
    (hI : ∀ m ∈ I₁, ∀ n ∈ I₂, 1 ≤ m * n ∧ m * n ≤ U) (τ : ℝ) :
    (∑ m ∈ I₁, f m * (m : ℂ) ^ (Complex.I * (τ : ℂ))) *
        (∑ n ∈ I₂, g n * (n : ℂ) ^ (Complex.I * (τ : ℂ))) =
      ∑ u ∈ Icc 1 U, conv I₁ I₂ f g u * (u : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  symm
  calc ∑ u ∈ Icc 1 U, conv I₁ I₂ f g u * (u : ℂ) ^ (Complex.I * (τ : ℂ))
      = ∑ u ∈ Icc 1 U, ∑ m ∈ I₁, ∑ n ∈ I₂,
          (if m * n = u then f m * g n * (u : ℂ) ^ (Complex.I * (τ : ℂ)) else 0) := by
        refine sum_congr rfl fun u _ => ?_
        simp only [conv, Finset.sum_mul, ite_mul, zero_mul]
    _ = ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ u ∈ Icc 1 U,
          (if m * n = u then f m * g n * (u : ℂ) ^ (Complex.I * (τ : ℂ)) else 0) := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ m ∈ I₁, ∑ n ∈ I₂, f m * g n * ((m * n : ℕ) : ℂ) ^ (Complex.I * (τ : ℂ)) := by
        refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
        rw [Finset.sum_ite_eq (Icc 1 U) (m * n), if_pos (mem_Icc.mpr (hI m hm n hn))]
    _ = _ := by
        rw [Finset.sum_mul]
        refine sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun n _ => ?_
        push_cast
        rw [Complex.natCast_mul_natCast_cpow]
        ring

theorem norm_conv_le (I₁ I₂ : Finset ℕ) (f g : ℕ → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ m, ‖f m‖ ≤ K) (hg : ∀ n, ‖g n‖ ≤ K) (u : ℕ) (hu : 1 ≤ u) :
    ‖conv I₁ I₂ f g u‖ ≤ K ^ 2 * u.divisors.card := by
  unfold conv
  have h1 : ∀ m ∈ I₁, ‖∑ n ∈ I₂, (if m * n = u then f m * g n else 0)‖ ≤
      K ^ 2 * (if m ∣ u then 1 else 0) := by
    intro m _
    by_cases hm : m ∣ u
    · obtain ⟨n₀, hn₀⟩ := hm
      have hm0 : m ≠ 0 := by rintro rfl; simp at hn₀; omega
      rw [if_pos ⟨n₀, hn₀⟩, mul_one]
      calc ‖∑ n ∈ I₂, (if m * n = u then f m * g n else 0)‖
          ≤ ∑ n ∈ I₂, ‖(if m * n = u then f m * g n else 0)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ I₂, (if n = n₀ then K ^ 2 else 0) := by
            refine sum_le_sum fun n _ => ?_
            by_cases h : m * n = u
            · have hn : n = n₀ := by
                have : m * n = m * n₀ := by rw [h, hn₀]
                exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) this
              rw [if_pos h, if_pos hn, norm_mul, sq]
              exact mul_le_mul (hf m) (hg n) (norm_nonneg _) hK
            · rw [if_neg h, norm_zero]
              split_ifs <;> positivity
        _ ≤ K ^ 2 := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_rfl
            · positivity
    · rw [if_neg hm, mul_zero, Finset.sum_eq_zero]
      · simp
      · intro n _
        rw [if_neg]
        rintro rfl
        exact hm ⟨n, rfl⟩
  calc ‖∑ m ∈ I₁, ∑ n ∈ I₂, (if m * n = u then f m * g n else 0)‖
      ≤ ∑ m ∈ I₁, ‖∑ n ∈ I₂, (if m * n = u then f m * g n else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ I₁, K ^ 2 * (if m ∣ u then 1 else 0) := sum_le_sum h1
    _ = K ^ 2 * ((I₁.filter (· ∣ u)).card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_ite, sum_const_zero, add_zero, sum_const,
          nsmul_eq_mul, mul_one]
    _ ≤ K ^ 2 * u.divisors.card := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast card_le_card (fun m hm => by
          rw [mem_filter] at hm
          exact Nat.mem_divisors.mpr ⟨hm.2, by omega⟩)

end KcShiftTII.HB

end
end SourcePart003

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Side.
Source SHA256 0e6dd0a241f39423a747e03eccfb98f19271b536f6809624627dd4703de5c0f8; Git blob f117d6117e9c4aa41ad739db67d164721e496575.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart004

/-! Block H-B, Steps 6 and 7 of Section 4 (paper p. 28 to 29), in abstract form: the weighted
mean value `I(σ)` of a product `B · M · N` of three Dirichlet polynomials, where `|B| ≤ C_B`,
the product `M N` satisfies the weighted mean value theorem (Lemma 4.2), `M` is small on the
frequencies `|τ| ≤ x³` (condition (d*)), the frequencies where `B` is large have small measure
in every window of length `2x²` (Lemma 4.3), and `N` satisfies the large sieve inequality on
sets of small measure (Lemma 4.5). -/

noncomputable section

open Finset MeasureTheory

namespace KcShiftTII.HB

open KcShiftTII

/-- The exceptional set of Step 7 in the window around `σ/2`. -/
def excSet (x s ρ : ℝ) (Bs : ℝ → ℂ) : Set ℝ :=
  Set.Icc (s / 2 - x ^ 2) (s / 2 + x ^ 2) ∩ {τ | ρ < ‖Bs τ‖}

lemma measurableSet_excSet (x s ρ : ℝ) (Bs : ℝ → ℂ) (hB : Continuous Bs) :
    MeasurableSet (excSet x s ρ Bs) :=
  measurableSet_Icc.inter (measurableSet_lt measurable_const hB.measurable.norm)

/-- Bound for all `σ`. -/
theorem side_big {T U S₂ CB : ℝ} (hT : 0 < T) (hCB : 0 ≤ CB) (s : ℝ)
    (Bs Ms Ns P : ℝ → ℂ) (hBc : Continuous Bs) (hMc : Continuous Ms) (hNc : Continuous Ns)
    (hP : ∀ τ, ‖P τ‖ = ‖Bs τ‖ * ‖Ms τ * Ns τ‖)
    (hB : ∀ τ, ‖Bs τ‖ ≤ CB) (CMN : ℝ) (hMNb : ∀ τ, ‖Ms τ * Ns τ‖ ≤ CMN)
    (hMV : ∫ τ, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 ≤ 80 * (T + U) * S₂) :
    ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤ CB ^ 2 * (80 * (T + U) * S₂) := by
  have hint := integrable_wt_mul hT (s / 2) (fun τ => Ms τ * Ns τ) (by fun_prop) CMN hMNb
  have hint2 : Integrable (fun τ => CB ^ 2 * (wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2)) :=
    hint.const_mul _
  calc ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2
      ≤ ∫ τ, CB ^ 2 * (wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun τ =>
          mul_nonneg (wt_nonneg hT _ _) (by positivity)) hint2
          (Filter.Eventually.of_forall fun τ => ?_)
        simp only
        rw [hP τ, mul_pow]
        have h1 : ‖Bs τ‖ ^ 2 ≤ CB ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB τ) 2
        have h2 := wt_nonneg hT (s / 2) τ
        have h3 : 0 ≤ ‖Ms τ * Ns τ‖ ^ 2 := by positivity
        nlinarith [mul_nonneg h2 h3]
    _ = CB ^ 2 * ∫ τ, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 := integral_const_mul _ _
    _ ≤ CB ^ 2 * (80 * (T + U) * S₂) := mul_le_mul_of_nonneg_left hMV (by positivity)

/-- Bound for `|σ| ≤ x`: the three parts of Step 7. -/
theorem side_small {T U S₂ CB KM ρ mT x : ℝ} (hT : 0 < T) (hCB : 0 ≤ CB) (hKM : 0 ≤ KM)
    (hρ : 0 ≤ ρ) (hx : 2 ≤ x) (hTx : T ≤ x ^ 2) (s : ℝ) (hs : |s| ≤ x)
    (Bs Ms Ns P : ℝ → ℂ) (hBc : Continuous Bs) (hMc : Continuous Ms) (hNc : Continuous Ns)
    (hP : ∀ τ, ‖P τ‖ = ‖Bs τ‖ * ‖Ms τ * Ns τ‖)
    (hB : ∀ τ, ‖Bs τ‖ ≤ CB) (CMN : ℝ) (hMNb : ∀ τ, ‖Ms τ * Ns τ‖ ≤ CMN)
    (hMV : ∫ τ, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 ≤ 80 * (T + U) * S₂)
    (hTail : ∫ τ in {τ | x ^ 2 < |τ - s / 2|}, wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 ≤
      304 * (T / x ^ 2) ^ 3 * (T + U) * S₂)
    (hM : ∀ τ, |τ| ≤ x ^ 3 → ‖Ms τ‖ ≤ KM)
    (hExc : volume.real (excSet x s ρ Bs) ≤ mT)
    (KN : ℝ)
    (hLS : ∀ T₀ : ℝ, ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Icc T₀ (T₀ + 5 * x ^ 2) →
      volume.real E ≤ mT → ∫ τ in E, ‖Ns τ‖ ^ 2 ≤ KN) :
    ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤
      CB ^ 2 * (304 * (T / x ^ 2) ^ 3 * (T + U) * S₂) + ρ ^ 2 * (80 * (T + U) * S₂) +
        CB ^ 2 * KM ^ 2 * KN := by
  set Jc : Set ℝ := {τ | x ^ 2 < |τ - s / 2|} with hJc
  set E := excSet x s ρ Bs with hE
  have hJcm : MeasurableSet Jc :=
    measurableSet_lt measurable_const ((measurable_id.sub_const _).abs)
  have hEm : MeasurableSet E := measurableSet_excSet x s ρ Bs hBc
  have hint := integrable_wt_mul hT (s / 2) (fun τ => Ms τ * Ns τ) (by fun_prop) CMN hMNb
  set g : ℝ → ℝ := fun τ => wt T (s / 2) τ * ‖Ms τ * Ns τ‖ ^ 2 with hg
  set f₁ : ℝ → ℝ := Jc.indicator (fun τ => CB ^ 2 * g τ) with hf₁
  set f₂ : ℝ → ℝ := fun τ => ρ ^ 2 * g τ with hf₂
  set f₃ : ℝ → ℝ := E.indicator (fun τ => CB ^ 2 * KM ^ 2 * ‖Ns τ‖ ^ 2) with hf₃
  have hi₁ : Integrable f₁ := (hint.const_mul _).indicator hJcm
  have hi₂ : Integrable f₂ := hint.const_mul _
  have hEsub : E ⊆ Set.Icc (s / 2 - x ^ 2) (s / 2 + x ^ 2) := Set.inter_subset_left
  have hi₃ : Integrable f₃ := by
    rw [hf₃, integrable_indicator_iff hEm]
    exact ((Continuous.integrableOn_Icc (by fun_prop)).mono_set hEsub)
  have hg0 : ∀ τ, 0 ≤ g τ := fun τ => mul_nonneg (wt_nonneg hT _ _) (by positivity)
  have hpt : ∀ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤ f₁ τ + f₂ τ + f₃ τ := by
    intro τ
    have hw0 := wt_nonneg hT (s / 2) τ
    have hw1 := wt_le_one hT (s / 2) τ
    have hf₁0 : 0 ≤ f₁ τ := Set.indicator_nonneg (fun τ _ => mul_nonneg (by positivity) (hg0 τ)) τ
    have hf₂0 : 0 ≤ f₂ τ := mul_nonneg (by positivity) (hg0 τ)
    have hf₃0 : 0 ≤ f₃ τ := Set.indicator_nonneg (fun τ _ => by positivity) τ
    rw [hP τ, mul_pow]
    have hB2 : ‖Bs τ‖ ^ 2 ≤ CB ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB τ) 2
    by_cases h1 : τ ∈ Jc
    · have : f₁ τ = CB ^ 2 * g τ := Set.indicator_of_mem h1 _
      have h3 : 0 ≤ ‖Ms τ * Ns τ‖ ^ 2 := by positivity
      have : wt T (s / 2) τ * (‖Bs τ‖ ^ 2 * ‖Ms τ * Ns τ‖ ^ 2) ≤ f₁ τ := by
        rw [this, hg]
        nlinarith [mul_nonneg hw0 h3]
      linarith
    · have hJ : τ ∈ Set.Icc (s / 2 - x ^ 2) (s / 2 + x ^ 2) := by
        simp only [hJc, Set.mem_setOf_eq, not_lt] at h1
        rw [Set.mem_Icc]
        constructor <;> linarith [abs_le.mp h1]
      by_cases h2 : ‖Bs τ‖ ≤ ρ
      · have hρ2 : ‖Bs τ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        have h3 : 0 ≤ ‖Ms τ * Ns τ‖ ^ 2 := by positivity
        have : wt T (s / 2) τ * (‖Bs τ‖ ^ 2 * ‖Ms τ * Ns τ‖ ^ 2) ≤ f₂ τ := by
          rw [hf₂, hg]
          nlinarith [mul_nonneg hw0 h3]
        linarith
      · push Not at h2
        have hτE : τ ∈ E := ⟨hJ, h2⟩
        have : f₃ τ = CB ^ 2 * KM ^ 2 * ‖Ns τ‖ ^ 2 := Set.indicator_of_mem hτE _
        have hτ : |τ| ≤ x ^ 3 := by
          rw [Set.mem_Icc] at hJ
          have hs' := abs_le.mp hs
          have hx3 : x / 2 + x ^ 2 ≤ x ^ 3 := by nlinarith
          rw [abs_le]
          constructor <;> nlinarith
        have hMτ := hM τ hτ
        have hM2 : ‖Ms τ‖ ^ 2 ≤ KM ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hMτ 2
        have hN2 : 0 ≤ ‖Ns τ‖ ^ 2 := by positivity
        have : wt T (s / 2) τ * (‖Bs τ‖ ^ 2 * ‖Ms τ * Ns τ‖ ^ 2) ≤ f₃ τ := by
          rw [this, norm_mul, mul_pow]
          have e1 : ‖Bs τ‖ ^ 2 * (‖Ms τ‖ ^ 2 * ‖Ns τ‖ ^ 2) ≤ CB ^ 2 * (KM ^ 2 * ‖Ns τ‖ ^ 2) :=
            mul_le_mul hB2 (mul_le_mul_of_nonneg_right hM2 hN2) (by positivity) (by positivity)
          have e2 : 0 ≤ ‖Bs τ‖ ^ 2 * (‖Ms τ‖ ^ 2 * ‖Ns τ‖ ^ 2) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hw1 e2]
        linarith
  have hlhs : Integrable (fun τ => wt T (s / 2) τ * ‖P τ‖ ^ 2) := by
    refine Integrable.mono' ((hi₁.add hi₂).add hi₃) ?_ (Filter.Eventually.of_forall fun τ => ?_)
    · have hPm : AEStronglyMeasurable (fun τ => ‖P τ‖ ^ 2) volume := by
        have : (fun τ => ‖P τ‖ ^ 2) = fun τ => (‖Bs τ‖ * ‖Ms τ * Ns τ‖) ^ 2 := by
          funext τ; rw [hP τ]
        rw [this]
        exact (Continuous.aestronglyMeasurable (by fun_prop))
      exact (continuous_wt hT (s / 2)).aestronglyMeasurable.mul hPm
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_nonneg hT _ _) (by positivity))]
      exact hpt τ
  have h1 : ∫ τ, f₁ τ ≤ CB ^ 2 * (304 * (T / x ^ 2) ^ 3 * (T + U) * S₂) := by
    rw [hf₁, integral_indicator hJcm, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hTail (by positivity)
  have h2 : ∫ τ, f₂ τ ≤ ρ ^ 2 * (80 * (T + U) * S₂) := by
    rw [hf₂, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hMV (by positivity)
  have h3 : ∫ τ, f₃ τ ≤ CB ^ 2 * KM ^ 2 * KN := by
    rw [hf₃, integral_indicator hEm, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine hLS (s / 2 - x ^ 2) E hEm (hEsub.trans (Set.Icc_subset_Icc le_rfl (by nlinarith))) hExc
  calc ∫ τ, wt T (s / 2) τ * ‖P τ‖ ^ 2 ≤ ∫ τ, (f₁ τ + f₂ τ + f₃ τ) :=
        integral_mono hlhs ((hi₁.add hi₂).add hi₃) hpt
    _ = (∫ τ, f₁ τ) + (∫ τ, f₂ τ) + ∫ τ, f₃ τ := by
        have e1 : Integrable (fun τ => f₁ τ + f₂ τ) := hi₁.add hi₂
        rw [integral_add e1 hi₃, integral_add hi₁ hi₂]
    _ ≤ _ := by linarith

end KcShiftTII.HB

end
end SourcePart004

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Interface93.
Source SHA256 85201320958af580e6b79d92e1ecd611db30873fc0ae531974f197df1acdb052; Git blob 51b4ffa750e53b30e8846f3e731d1d7fc2e8a33b.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart005

/-! Block 2 of the minor-arc reduction, split in two (KSH, 2026-12-09):

* `Lem93ShiftAbsStmt` (owner KSC2B): Lemma 9.3 at the shift with the weight `h`, in the form of
  `lemma93_dyadic_sum_bound` of KcTargetThm26BilinearV2/Minor/Red/Lemma93.lean: the error of the
  dyadic decomposition is `30 k (J² + J (8L + 6)) e^(-λ₁)` times the absolute primitive sum.
* `SabsPrimStmt` (owner H1): the absolute primitive sum is `O(V² M₁ M₂ Y L^(4C + 3A₀ + 8))`.

Together they give `Lem93ShiftStmt` of Interface.lean, since `e^(-λ₁) ≤ L^(-B0par)`. -/

namespace KcShiftTII
namespace C2Red

open Classical

/-- The absolute primitive sum (the terms of `SminPrim` with absolute values). -/
noncomputable def SabsPrim (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ : ℝ)
    (h : ℕ → ℂ) (a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) : ℝ :=
  ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
    ∑ m ∈ (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)),
    ∑ r ∈ (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)),
    ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
      if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
          Nat.Coprime r n then
        ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
          α m * star (α r) * β n * star (β s) *
          Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
      else 0

/-- Block 2a: Lemma 9.3 at the shift with the weight `h`, error in terms of `SabsPrim`. -/
def Lem93ShiftAbsStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖SminPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ DyadicR x ι lam Y,
          ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTD x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      30 * (k : ℝ) * ((Jpar x ι : ℝ) ^ 2 + (Jpar x ι : ℝ) * (8 * Real.log x + 6)) *
        Real.exp (-(lam 1)) *
        SabsPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β

/-- Block 2b: the absolute primitive sum. -/
def SabsPrimStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    SabsPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        Real.log x ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8)

end C2Red
end KcShiftTII

end SourcePart005

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Transfer.Walk.
Source SHA256 bcceda7386dcb361d959dddc6d82486b9c55ed60c79411bf264bc7fde4006cca; Git blob 7b1d137dbf2bc8f5987d9ed691c1c40f9ed4023a.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart006

/-!
Block H-C2 (Proposition 5.4 at a fixed shift): the walk expansion of T_R, the lattice basis of
a fibre and avgM as a sum of volumes.  Forked from KcTargetThm26BilinearV2/Minor/Transfer/Walk
(itself copied from the verified module Conjectures.Goldbach.ChowlaHadicMomentTransfer,
sections G1 to G9).  New: the fibres run over `range (natAbs N)` with `N` of either sign, the
basis of a fibre has determinant `-N`, and the bound `|w| ≤ 2^18 R D Y` for the relative
vectors of a walk with a non-zero weight comes from Lemma 5.1 (TypeII/C2/Lem51), applied to the
two halves of the closed walk, instead of the position box.
-/

namespace KcShiftMTS

open scoped BigOperators
open Classical
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox mixedCells 
  mixed1D testAgree depPts natRec_path G1_merge G4_real distInt_add_int G4_distInt_shift 
  G6_prime_dvd_finset_prod G6_squarefree_prod_distinct_primes G6_mem_Pset G6_repIdx_spec 
  G6_not_dvd_both dvd_iff_line Sg_props ap_bp_not_both kappa_bounds G7_toNat2_natCast G9b_le 
  G9b_lt G9b_distInt_measurable G9b_r_rel_measurable G9b_boxSet_measurable G9b_sumfilter 
  G9b_bigBox_eq G9b_iter iter_integral_indicator G10_idx_bounds cellBox_subset G10_exists_idx 
  exists_cell G10_vol_box volume_cellBox G10_cellBox_finite G10_bigBox_finite G10_bigBox_vol 
  grid_transfer G11_coord_iff G12_cellBox_subset mixed_eq_of_inter_eq mixed_inter_le 
  mixed_iInter_le mixed_rOnly mixed1D_le_breakpoints G13_count1D G13_card_image_filter 
  G13_card_biUnion G13_card_filter_sq G13_U1 G13_U2 G13_U1_card G13_U2_card G13_cell_bounds 
  G13_F1_close G13_F2_close G13_l0_ge G13_mem mixed_boxSet_le G14_continuous_distInt 
  G14_r_rel_sub G14_r_rel_bound G14_injOn G14_level_finset G14_ell_iff G14_ell_between 
  G14_testAgree breakpoints_goodSet G15_sum_filter_congr G17_one_lt_log_of_four_le 
  G17_rpow_le_const_mul_exp G17_prod_le_prod_nonneg G17_sum_inv_primes_dyadic_le 
  G17_sum_biUnion_le_nonneg G17_sum_inv_primes_exp_interval_le G17_sum_inv_primes_quad_ge 
  G17_sum_inv_primes_exp_interval_ge G17_primeFactors_card_le_two_log G17_prod_le G18a_c G18a_add 
  G18a_mul G18a_pow G18a_powR G18a_final G18a_alg_NminB G18a_alg_base G18a_alg_SB G18a_alg_XB 
  G18b_H_of_L G18b_wt_core G18b_final_core combine_bound)

variable (P : Prm)

theorem G1_S_fiber_snd {α : ℕ} {p : (ℕ × ℕ) × ℕ} (hp : p ∈ S_fiber P α) {v : ℕ × ℕ}
    (hv : p.1 = v) :
    p.2 ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c) := by
  unfold S_fiber at hp
  obtain ⟨v', -, hp'⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp'
  subst hv
  exact hc

theorem G1_S_fiber_mem {α : ℕ} {v : ℕ × ℕ} (hv : v ∈ (B_D P).filter (inFiber P α)) {c : ℕ}
    (hc : c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c)) :
    (v, c) ∈ S_fiber P α := by
  unfold S_fiber
  exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩

theorem G1_inner {α : ℕ} {v : ℕ × ℕ} (hv : v ∈ (B_D P).filter (inFiber P α)) :
    ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
        A_pow P α (2 * RR P) (v, c) (v, c') = ∑ γ' ∈ FW P (α, v), walkWt P (α, v) γ' := by
  calc _ = ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
        ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => S_fiber P α)).filter
          (fun γ => γ 0 = (v, c) ∧ γ (Fin.last (2 * RR P)) = (v, c')),
          ∏ j : Fin (2 * RR P), K_A P α (γ j.castSucc) (γ j.succ) := by
        refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun c' hc' => ?_
        unfold A_pow
        exact natRec_path (S_fiber P α) (K_A P α) (2 * RR P)
          (G1_S_fiber_mem P hv hc) (G1_S_fiber_mem P hv hc')
    _ = _ := by
        rw [G1_merge (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => S_fiber P α))
          (fun γ => γ 0) (fun γ => γ (Fin.last (2 * RR P))) v _
          (fun γ hγ => ⟨fun h => G1_S_fiber_snd P (Fintype.mem_piFinset.mp hγ _) h,
            fun h => G1_S_fiber_snd P (Fintype.mem_piFinset.mp hγ _) h⟩)]
        rfl

theorem TR_walks : T_R P = ∑ t ∈ Base P, (κ_J P : ℂ) * ∑ γ' ∈ FW P t, walkWt P t γ' := by
  calc T_R P = ∑ α ∈ Finset.range P.N.natAbs, ∑ v ∈ (B_D P).filter (inFiber P α),
        (κ_J P : ℂ) * ∑ γ' ∈ FW P (α, v), walkWt P (α, v) γ' := by
        unfold T_R
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun v hv => ?_
        rw [G1_inner P hv]
    _ = _ := by
        rw [Base, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_filter]

/-! ## G2. The lattice basis of a fiber -/

theorem G2_x_pos (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) : 1 ≤ t.2.1 := by
  obtain ⟨hmem, -⟩ := Finset.mem_filter.mp ht
  obtain ⟨-, hB⟩ := Finset.mem_product.mp hmem
  obtain ⟨hx, -⟩ := Finset.mem_product.mp hB
  have hx1 := (Finset.mem_Icc.mp hx).1
  have hH : (3 : ℝ) ≤ P.x := hP.hx
  have h1 : (0 : ℝ) < P.x ^ P.δ := Real.rpow_pos_of_pos (by linarith) _
  have hM : (0 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hM' : 1 ≤ P.M := by exact_mod_cast hM
  have hD := hP.hD1
  have hY := hP.hY1
  have : 1 ≤ P.D * P.Y * P.M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem zOf_spec (_hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    (t.2.2 : ℤ) = (t.1 : ℤ) * (t.2.1 : ℤ) + P.N * zOf P t ∧
      Int.gcd (t.2.1 : ℤ) (zOf P t) = 1 := by
  obtain ⟨-, hfib⟩ := Finset.mem_filter.mp ht
  refine ⟨?_, hfib.2⟩
  have h := Int.mul_ediv_cancel' hfib.1
  unfold zOf
  linarith

theorem x0Of_spec (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    x0Of P t < t.2.1 ∧ (t.2.1 : ℤ) ∣ zOf P t * (x0Of P t : ℤ) - 1 := by
  have hx := G2_x_pos P hP ht
  obtain ⟨-, hg⟩ := zOf_spec P hP ht
  set x := t.2.1 with hxdef
  have : NeZero x := ⟨by omega⟩
  have hab := Int.gcd_eq_gcd_ab (x : ℤ) (zOf P t)
  rw [hg] at hab
  have hunit : (zOf P t : ZMod x) * ((Int.gcdB (x : ℤ) (zOf P t) : ℤ) : ZMod x) = 1 := by
    have := congrArg (fun n : ℤ => (n : ZMod x)) hab
    simp only [Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, zero_add, Int.cast_one] at this
    exact this.symm
  have hU : IsUnit (zOf P t : ZMod x) := IsUnit.of_mul_eq_one _ hunit
  have hinv := ZMod.mul_inv_of_unit _ hU
  refine ⟨ZMod.val_lt _, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold x0Of
  rw [← hxdef]
  push_cast
  rw [ZMod.natCast_zmod_val, hinv, sub_self]

theorem kOf_spec (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    zOf P t * (x0Of P t : ℤ) - kOf P t * (t.2.1 : ℤ) = 1 := by
  have h := Int.mul_ediv_cancel' (x0Of_spec P hP ht).2
  unfold kOf
  linarith

theorem vtx_one_zero (t : ℕ × ℕ × ℕ) : vtx P t (1, 0) = ((t.2.1 : ℤ), (t.2.2 : ℤ)) := by
  simp [vtx]

theorem vtx_fiber_z (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    (vtx P t w).2 - (t.1 : ℤ) * (vtx P t w).1 = P.N * (w.1 * zOf P t + w.2 * kOf P t) := by
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  simp only [vtx]
  rw [hy]
  ring

theorem G2_inv1 (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    w.1 = -kOf P t * (vtx P t w).1 + (x0Of P t : ℤ) * (w.1 * zOf P t + w.2 * kOf P t) := by
  have hk := kOf_spec P hP ht
  simp only [vtx]
  linear_combination (-w.1) * hk

theorem G2_inv2 (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    w.2 = zOf P t * (vtx P t w).1 - (t.2.1 : ℤ) * (w.1 * zOf P t + w.2 * kOf P t) := by
  have hk := kOf_spec P hP ht
  simp only [vtx]
  linear_combination (-w.2) * hk

theorem vtx_gcd (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    Int.gcd (vtx P t w).1 (w.1 * zOf P t + w.2 * kOf P t) = Int.gcd w.1 w.2 := by
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd
    · have hd := dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (-kOf P t))
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (x0Of P t : ℤ))
      rwa [← G2_inv1 P hP ht w] at hd
    · have hd := dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (zOf P t))
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (t.2.1 : ℤ))
      rwa [← G2_inv2 P hP ht w] at hd
  · apply Int.dvd_gcd
    · simp only [vtx]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
    · exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)

theorem vtx_det (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) :
    (vtx P t w).1 * (vtx P t w').2 - (vtx P t w).2 * (vtx P t w').1 =
      -P.N * (w.1 * w'.2 - w.2 * w'.1) := by
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  have hk := kOf_spec P hP ht
  simp only [vtx]
  rw [hy]
  linear_combination (-P.N * (w.1 * w'.2 - w.2 * w'.1)) * hk

theorem vtx_inFiber (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : Int.gcd w.1 w.2 = 1) (h1 : 0 ≤ (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2) :
    inFiber P t.1 (toNat2 (vtx P t w)) := by
  have hH0 : P.N ≠ 0 := hP.hN0
  have hz := vtx_fiber_z P hP ht w
  have e1 : (((vtx P t w).1.toNat : ℕ) : ℤ) = (vtx P t w).1 := Int.toNat_of_nonneg h1
  have e2 : (((vtx P t w).2.toNat : ℕ) : ℤ) = (vtx P t w).2 := Int.toNat_of_nonneg h2
  simp only [inFiber, toNat2]
  rw [e1, e2, hz, Int.mul_ediv_cancel_left _ hH0, vtx_gcd P hP ht w]
  exact ⟨dvd_mul_right _ _, hw⟩

theorem vtx_injective (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    Function.Injective (vtx P t) := by
  intro w w' h
  have hH0 : P.N ≠ 0 := hP.hN0
  have hz := vtx_fiber_z P hP ht w
  have hz' := vtx_fiber_z P hP ht w'
  rw [h] at hz
  have hZ : w.1 * zOf P t + w.2 * kOf P t = w'.1 * zOf P t + w'.2 * kOf P t :=
    mul_left_cancel₀ hH0 (hz.symm.trans hz')
  have a1 := G2_inv1 P hP ht w
  have a1' := G2_inv1 P hP ht w'
  have a2 := G2_inv2 P hP ht w
  have a2' := G2_inv2 P hP ht w'
  rw [h, hZ] at a1 a2
  exact Prod.ext (a1.trans a1'.symm) (a2.trans a2'.symm)

theorem vtx_surj (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {v : ℕ × ℕ}
    (hv : inFiber P t.1 v) :
    ∃ w : ℤ × ℤ, Int.gcd w.1 w.2 = 1 ∧ vtx P t w = ((v.1 : ℤ), (v.2 : ℤ)) := by
  obtain ⟨hdv, hg⟩ := hv
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  have hk := kOf_spec P hP ht
  set zv : ℤ := ((v.2 : ℤ) - (t.1 : ℤ) * (v.1 : ℤ)) / P.N with hzv
  have hzv' : (v.2 : ℤ) = (t.1 : ℤ) * (v.1 : ℤ) + P.N * zv := by
    have := Int.mul_ediv_cancel' hdv
    rw [← hzv] at this
    linarith
  set w : ℤ × ℤ := (-kOf P t * (v.1 : ℤ) + (x0Of P t : ℤ) * zv,
    zOf P t * (v.1 : ℤ) - (t.2.1 : ℤ) * zv) with hw
  have hv1 : (vtx P t w).1 = (v.1 : ℤ) := by
    simp only [vtx, hw]
    linear_combination (v.1 : ℤ) * hk
  have hZ : w.1 * zOf P t + w.2 * kOf P t = zv := by
    simp only [hw]
    linear_combination zv * hk
  have hv2 : (vtx P t w).2 = (v.2 : ℤ) := by
    have := vtx_fiber_z P hP ht w
    rw [hZ, hv1] at this
    linarith
  refine ⟨w, ?_, Prod.ext hv1 hv2⟩
  rw [← vtx_gcd P hP ht w, hv1, hZ]
  exact hg

/-! ## G3. Box translation and size of relative vectors -/

theorem r_fib_eq (t : ℕ × ℕ × ℕ) : r_fib P t.1 t.2 = (x0Of P t : ℝ) / (t.2.1 : ℝ) := by
  rfl

theorem Areal_N₀_pos (hP : Hyp P) : 0 < Areal P * (P.N₀ : ℝ) := by
  have hH : (3 : ℝ) ≤ P.x := hP.hx
  have h1 : (0 : ℝ) < P.x ^ P.δ := Real.rpow_pos_of_pos (by linarith) _
  have hM : (0 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := h1.trans_le hP.hN
  have hD : (0 : ℝ) < (P.D : ℝ) := by exact_mod_cast hP.hD1
  have hY : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast hP.hY1
  unfold Areal
  positivity

theorem G3_pos (hP : Hyp P) : 0 < P.M ∧ 0 < P.N₀ ∧ 0 < P.D ∧ 0 < P.Y := by
  have hH : (3 : ℝ) ≤ P.x := hP.hx
  have h1 : (0 : ℝ) < P.x ^ P.δ := Real.rpow_pos_of_pos (by linarith) _
  have hM : (0 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := h1.trans_le hP.hN
  exact ⟨by exact_mod_cast hM, by exact_mod_cast hN, hP.hD1, hP.hY1⟩

theorem G3_base_mem {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    t.1 < P.N.natAbs ∧ (P.D * P.Y * P.M ≤ t.2.1 ∧ t.2.1 ≤ 16 * P.D * P.Y * P.M) ∧
      (P.N₀ ≤ t.2.2 ∧ t.2.2 ≤ 2 * P.N₀) := by
  obtain ⟨h1, -⟩ := Finset.mem_filter.mp ht
  simp only [Finset.mem_product, Finset.mem_range, B_D, Finset.mem_Icc] at h1
  exact h1

theorem G3_box_iff_real (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    phi P t ∈ boxSet (P.N : ℝ) (bden P) w ↔
      (Areal P ≤ ((vtx P t w).1 : ℝ) ∧ ((vtx P t w).1 : ℝ) ≤ 16 * Areal P ∧
        (P.N₀ : ℝ) ≤ ((vtx P t w).2 : ℝ) ∧ ((vtx P t w).2 : ℝ) ≤ 2 * (P.N₀ : ℝ)) := by
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  obtain ⟨-, ⟨hx1, -⟩, -⟩ := G3_base_mem P ht
  have hAeq : ((P.D * P.Y * P.M : ℕ) : ℝ) = Areal P := by unfold Areal; push_cast; ring
  have hA : 0 < Areal P := by
    rw [← hAeq]; exact_mod_cast Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := by exact_mod_cast hNp
  have hx : (0 : ℝ) < (t.2.1 : ℝ) := by
    have : ((P.D * P.Y * P.M : ℕ) : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hx1
    linarith
  have hdet := vtx_det P hP ht w (1, 0)
  rw [vtx_one_zero] at hdet
  have hdetZ : (vtx P t w).1 * (t.2.2 : ℤ) - (vtx P t w).2 * (t.2.1 : ℤ) = P.N * w.2 := by
    linear_combination hdet
  have hR : ((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - ((vtx P t w).2 : ℝ) * (t.2.1 : ℝ) =
      (P.N : ℝ) * (w.2 : ℝ) := by
    exact_mod_cast hdetZ
  have hx'R : ((vtx P t w).1 : ℝ) = (w.1 : ℝ) * (t.2.1 : ℝ) + (w.2 : ℝ) * (x0Of P t : ℝ) := by
    simp only [vtx]; push_cast; ring
  have hphi : phi P t = ((t.2.1 : ℝ) / Areal P, (t.2.2 : ℝ) / (P.N₀ : ℝ),
      (x0Of P t : ℝ) / (t.2.1 : ℝ)) := by
    simp only [phi, r_fib_eq]
  have e1 : (w.1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * (w.2 : ℝ) =
      ((vtx P t w).1 : ℝ) / (t.2.1 : ℝ) := by
    rw [hx'R]; field_simp
  have key1 : (t.2.1 : ℝ) / Areal P * ((w.1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * (w.2 : ℝ)) =
      ((vtx P t w).1 : ℝ) / Areal P := by
    rw [e1]; field_simp
  have key2 : (t.2.2 : ℝ) / (P.N₀ : ℝ) * ((w.1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * (w.2 : ℝ)) -
      (P.N : ℝ) / (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) * ((t.2.1 : ℝ) / Areal P)) *
        (w.2 : ℝ) = ((vtx P t w).2 : ℝ) / (P.N₀ : ℝ) := by
    rw [hAeq, e1]
    have e2 : Areal P * (P.N₀ : ℝ) * ((t.2.1 : ℝ) / Areal P) = (P.N₀ : ℝ) * (t.2.1 : ℝ) := by
      field_simp
    rw [e2]
    have e3 : (t.2.2 : ℝ) / (P.N₀ : ℝ) * (((vtx P t w).1 : ℝ) / (t.2.1 : ℝ)) -
        (P.N : ℝ) / ((P.N₀ : ℝ) * (t.2.1 : ℝ)) * (w.2 : ℝ) =
        (((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - (P.N : ℝ) * (w.2 : ℝ)) /
          ((P.N₀ : ℝ) * (t.2.1 : ℝ)) := by
      ring
    rw [e3]
    have e4 : ((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - (P.N : ℝ) * (w.2 : ℝ) =
        ((vtx P t w).2 : ℝ) * (t.2.1 : ℝ) := by linarith
    rw [e4, mul_div_mul_right _ _ hx.ne']
  rw [hphi]
  simp only [boxSet, bden, Set.mem_ofPred_eq]
  rw [key1, key2, le_div_iff₀ hA, div_le_iff₀ hA, le_div_iff₀ hN, div_le_iff₀ hN, one_mul,
    one_mul]

theorem G3_box_iff_int (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    phi P t ∈ boxSet (P.N : ℝ) (bden P) w ↔
      (((P.D * P.Y * P.M : ℕ) : ℤ) ≤ (vtx P t w).1 ∧
        (vtx P t w).1 ≤ ((16 * P.D * P.Y * P.M : ℕ) : ℤ) ∧
        ((P.N₀ : ℕ) : ℤ) ≤ (vtx P t w).2 ∧ (vtx P t w).2 ≤ ((2 * P.N₀ : ℕ) : ℤ)) := by
  rw [G3_box_iff_real P hP ht w]
  have hAeq : Areal P = (((P.D * P.Y * P.M : ℕ) : ℤ) : ℝ) := by unfold Areal; push_cast; ring
  have h16 : 16 * Areal P = (((16 * P.D * P.Y * P.M : ℕ) : ℤ) : ℝ) := by
    unfold Areal; push_cast; ring
  have h2 : 2 * (P.N₀ : ℝ) = (((2 * P.N₀ : ℕ) : ℤ) : ℝ) := by push_cast; ring
  have hN : (P.N₀ : ℝ) = (((P.N₀ : ℕ) : ℤ) : ℝ) := by push_cast; rfl
  rw [h16, hAeq, h2, hN]
  simp only [Int.cast_le]

theorem phi_mem_bigBox (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) : phi P t ∈ bigBox := by
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  obtain ⟨-, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := G3_base_mem P ht
  have hAeq : ((P.D * P.Y * P.M : ℕ) : ℝ) = Areal P := by unfold Areal; push_cast; ring
  have h16 : ((16 * P.D * P.Y * P.M : ℕ) : ℝ) = 16 * Areal P := by unfold Areal; push_cast; ring
  have hA : 0 < Areal P := by
    rw [← hAeq]; exact_mod_cast Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := by exact_mod_cast hNp
  have hx1R : Areal P ≤ (t.2.1 : ℝ) := by rw [← hAeq]; exact_mod_cast hx1
  have hx2R : (t.2.1 : ℝ) ≤ 16 * Areal P := by rw [← h16]; exact_mod_cast hx2
  have hy1R : (P.N₀ : ℝ) ≤ (t.2.2 : ℝ) := by exact_mod_cast hy1
  have hy2R : (t.2.2 : ℝ) ≤ 2 * (P.N₀ : ℝ) := by exact_mod_cast hy2
  have hx : (0 : ℝ) < (t.2.1 : ℝ) := hA.trans_le hx1R
  have hx0 : (x0Of P t : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast (x0Of_spec P hP ht).1
  simp only [bigBox, phi, r_fib_eq, Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ hA]; linarith
  · rw [div_le_iff₀ hA]; linarith
  · rw [le_div_iff₀ hN]; linarith
  · rw [div_le_iff₀ hN]; linarith
  · positivity
  · rw [div_le_iff₀ hx]; linarith

theorem vtx_mem_BD_iff (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    (0 ≤ (vtx P t w).1 ∧ 0 ≤ (vtx P t w).2 ∧ toNat2 (vtx P t w) ∈ B_D P) ↔
      phi P t ∈ boxSet (P.N : ℝ) (bden P) w := by
  rw [G3_box_iff_int P hP ht w]
  have e16 : 16 * P.D * P.Y * P.M = 16 * (P.D * P.Y * P.M) := by ring
  simp only [toNat2, B_D, Finset.mem_product, Finset.mem_Icc, e16]
  generalize P.D * P.Y * P.M = a
  generalize (vtx P t w).1 = X
  generalize (vtx P t w).2 = Yv
  omega

theorem vtx_pos_of_boxSet (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : phi P t ∈ boxSet (P.N : ℝ) (bden P) w) :
    0 < (vtx P t w).1 ∧ 0 < (vtx P t w).2 := by
  rw [G3_box_iff_int P hP ht w] at hw
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  have ha : 0 < P.D * P.Y * P.M := Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
  obtain ⟨h1, -, h3, -⟩ := hw
  generalize P.D * P.Y * P.M = a at ha h1
  constructor <;> omega

/-! ## G4. Integer shifts: r_fib versus r_rel, invariance of goodState -/

theorem G4_x_pos (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) : 0 < t.2.1 :=
  lt_of_le_of_lt (Nat.zero_le _) (x0Of_spec P hP ht).1

theorem r_fib_vtx (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : Int.gcd w.1 w.2 = 1) (h1 : 0 < (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2) :
    ∃ m : ℤ, r_fib P t.1 (toNat2 (vtx P t w)) = r_rel w (r_fib P t.1 t.2) + m := by
  have hx : 0 < t.2.1 := G4_x_pos P hP ht
  have hk := kOf_spec P hP ht
  have hz := vtx_fiber_z P hP ht w
  have hg : (1 : ℤ) = w.1 * Int.gcdA w.1 w.2 + w.2 * Int.gcdB w.1 w.2 := by
    have := Int.gcd_eq_gcd_ab w.1 w.2
    rw [hw] at this
    exact_mod_cast this
  have hX : ((vtx P t w).1.toNat : ℤ) = (vtx P t w).1 := Int.toNat_of_nonneg h1.le
  have hXpos : 0 < (vtx P t w).1.toNat := by omega
  have : NeZero (vtx P t w).1.toNat := ⟨hXpos.ne'⟩
  have hvx : (vtx P t w).1 = w.1 * (t.2.1 : ℤ) + w.2 * (x0Of P t : ℤ) := rfl
  have hiden : (Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ)) *
      (w.1 * zOf P t + w.2 * kOf P t) - 1 =
      (Int.gcdA w.1 w.2 * kOf P t - Int.gcdB w.1 w.2 * zOf P t) * ((vtx P t w).1.toNat : ℤ) := by
    rw [hX, hvx]
    linear_combination (w.1 * Int.gcdA w.1 w.2 + w.2 * Int.gcdB w.1 w.2) * hk - hg
  have hHne : P.N ≠ 0 := hP.hN0
  have hinv : (((w.1 * zOf P t + w.2 * kOf P t : ℤ) : ZMod (vtx P t w).1.toNat))⁻¹ =
      ((Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ) : ℤ) :
        ZMod (vtx P t w).1.toNat) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have h3 : (((Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ)) *
        (w.1 * zOf P t + w.2 * kOf P t) : ℤ) : ZMod (vtx P t w).1.toNat) =
        ((1 : ℤ) : ZMod (vtx P t w).1.toNat) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨-(Int.gcdA w.1 w.2 * kOf P t - Int.gcdB w.1 w.2 * zOf P t), by linear_combination -hiden⟩
    rw [Int.cast_mul, Int.cast_one] at h3
    rw [mul_comm]
    exact h3
  have hv := ZMod.val_intCast (n := (vtx P t w).1.toNat)
    (Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ))
  have hL : r_fib P t.1 (toNat2 (vtx P t w)) =
      ((((w.1 * zOf P t + w.2 * kOf P t : ℤ) : ZMod (vtx P t w).1.toNat)⁻¹).val : ℝ) /
        ((vtx P t w).1.toNat : ℝ) := by
    show ((((((vtx P t w).2.toNat : ℤ) - (t.1 : ℤ) * ((vtx P t w).1.toNat : ℤ)) / P.N :
        ZMod (vtx P t w).1.toNat)⁻¹).val : ℝ) / ((vtx P t w).1.toNat : ℝ) = _
    rw [Int.toNat_of_nonneg h2, hX, hz, Int.mul_ediv_cancel_left _ hHne]
  refine ⟨-((Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ)) /
    ((vtx P t w).1.toNat : ℤ)), ?_⟩
  rw [hL, hinv, ← Int.cast_natCast, hv, Int.emod_def, r_fib_eq]
  have hXr : (((vtx P t w).1.toNat : ℕ) : ℝ) = (w.1 : ℝ) * (t.2.1 : ℝ) + (w.2 : ℝ) * (x0Of P t : ℝ) := by
    rw [← Int.cast_natCast, hX, hvx]; push_cast; ring
  unfold r_rel
  push_cast
  exact G4_real _ _ _ _ _ _ _ _ (by exact_mod_cast hx.ne') (by exact_mod_cast hXpos.ne') hXr

theorem goodState_add_int (c : ℕ) (r : ℝ) (m : ℤ) :
    goodState P c (r + m) ↔ goodState P c r := by
  have h1 : ∀ l b : ℕ, distInt ((l : ℝ) * (b : ℝ) * (r + m)) = distInt ((l : ℝ) * (b : ℝ) * r) :=
    fun l b => G4_distInt_shift _ ((l : ℤ) * (b : ℤ)) (by push_cast; ring) r m
  have h3 : ∀ (a a' : ℤ) (b : ℕ),
      distInt (((a : ℝ) - (a' : ℝ)) * (b : ℝ) * (r + m)) =
        distInt (((a : ℝ) - (a' : ℝ)) * (b : ℝ) * r) :=
    fun a a' b => G4_distInt_shift _ ((a - a') * (b : ℤ)) (by push_cast; ring) r m
  simp only [goodState, h1, h3]

/-! ## G5. Edge weights in relative coordinates -/

theorem G4_H_min_mul (hH : P.N ≠ 0) (u : ℤ) (a b : ℕ) :
    H_min P (P.N * u) a b = H_min_rel P u a b := by
  have hHr : (P.N : ℝ) ≠ 0 := by exact_mod_cast hH
  have harg : (((P.N * u : ℤ) : ℝ) / ((P.N : ℝ) * (P.Y : ℝ))) = (u : ℝ) / (P.Y : ℝ) := by
    rw [Int.cast_mul, mul_div_mul_left _ _ hHr]
  unfold H_min H_min_rel KcShiftTII.Hmin KcShiftTII.HminRel
  rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hH, harg]

theorem K_T_vtx (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) (c c' : ℕ)
    (h1 : 0 ≤ (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2)
    (h1' : 0 ≤ (vtx P t w').1) (h2' : 0 ≤ (vtx P t w').2) (hc : Nat.Coprime c P.N.natAbs) :
    K_T P (toNat2 (vtx P t w), c) (toNat2 (vtx P t w'), c') =
      if stepCond P (w, c) (w', c') then relEdge P (w, c) (w', c') else 0 := by
  have hdet := vtx_det P hP ht w w'
  have hd : Nat.Coprime (Nat.gcd c c') P.N.natAbs :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left c c') hc
  have hdz : IsCoprime ((Nat.gcd c c' : ℕ) : ℤ) P.N := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact hd
  have hiff : ((Nat.gcd c c' : ℕ) : ℤ) ∣ -P.N * (w.1 * w'.2 - w.2 * w'.1) ↔
      ((Nat.gcd c c' : ℕ) : ℤ) ∣ (w.1 * w'.2 - w.2 * w'.1) := by
    constructor
    · intro h
      rw [neg_mul, dvd_neg] at h
      exact hdz.dvd_of_dvd_mul_left h
    · intro h
      exact Dvd.dvd.mul_left h _
  have hHne : P.N ≠ 0 := hP.hN0
  unfold K_T
  simp only [toNat2, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h1',
    Int.toNat_of_nonneg h2', hdet]
  split_ifs with hA hB hB
  · obtain ⟨q, hq⟩ := hiff.mp hA.2.2.2.2
    have hdpos : 0 < Nat.gcd c c' := lt_of_lt_of_le hP.hD1 hA.2.2.1
    have hd0 : ((Nat.gcd c c' : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have e1 : -P.N * (w.1 * w'.2 - w.2 * w'.1) / ((Nat.gcd c c' : ℕ) : ℤ) =
        P.N * (-q) := by
      rw [hq, show -P.N * (((Nat.gcd c c' : ℕ) : ℤ) * q) =
        (P.N * (-q)) * ((Nat.gcd c c' : ℕ) : ℤ) by ring, Int.mul_ediv_cancel _ hd0]
    have e2 : (-(w.1 * w'.2 - w.2 * w'.1)) / ((Nat.gcd c c' : ℕ) : ℤ) = -q := by
      rw [hq, show -(((Nat.gcd c c' : ℕ) : ℤ) * q) = (-q) * ((Nat.gcd c c' : ℕ) : ℤ) by ring,
        Int.mul_ediv_cancel _ hd0]
    dsimp only [relEdge]
    rw [e1, e2, G4_H_min_mul P hHne]
  · exact absurd ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hiff.mp hA.2.2.2.2⟩ hB
  · exact absurd ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hiff.mpr hB.2.2.2.2⟩ hA
  · rfl

theorem K_A_vtx (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) (c c' : ℕ)
    (hw : Int.gcd w.1 w.2 = 1) (hw' : Int.gcd w'.1 w'.2 = 1)
    (h1 : 0 < (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2)
    (h1' : 0 < (vtx P t w').1) (h2' : 0 ≤ (vtx P t w').2) :
    K_A P t.1 (toNat2 (vtx P t w), c) (toNat2 (vtx P t w'), c') =
      if goodState P c (r_rel w (r_fib P t.1 t.2)) ∧ goodState P c' (r_rel w' (r_fib P t.1 t.2))
      then K_T P (toNat2 (vtx P t w), c) (toNat2 (vtx P t w'), c') else 0 := by
  obtain ⟨m, hm⟩ := r_fib_vtx P hP ht hw h1 h2
  obtain ⟨m', hm'⟩ := r_fib_vtx P hP ht hw' h1' h2'
  have e : (goodState P c (r_fib P t.1 (toNat2 (vtx P t w))) ∧
      goodState P c' (r_fib P t.1 (toNat2 (vtx P t w')))) ↔
      (goodState P c (r_rel w (r_fib P t.1 t.2)) ∧
        goodState P c' (r_rel w' (r_fib P t.1 t.2))) := by
    rw [hm, hm', goodState_add_int, goodState_add_int]
  unfold K_A
  exact if_congr e rfl rfl


/-! ## G6 helpers -/

theorem lam_nonneg (hP : Hyp P) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ P.k) : 0 ≤ P.lam i := by
  have hH : (3 : ℝ) ≤ P.x := hP.hx
  have hL : 1 ≤ Real.log P.x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h0 : 0 ≤ P.lam 1 := le_trans (by linarith [Real.log_nonneg hL]) hP.hlam1
  induction i, hi1 using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    have := hP.hlam7 n hn (by omega)
    have := ih (by omega)
    linarith

theorem lam_double (hP : Hyp P) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ P.k) :
    2 * P.lam a ≤ P.lam b := by
  induction b, hab using Nat.le_induction with
  | base =>
    have h1 := hP.hlam7 a ha (by omega)
    have h2 := lam_nonneg P hP ha (by omega)
    linarith
  | succ n hn ih =>
    have h1 := hP.hlam7 n (by omega) (by omega)
    have h2 := lam_nonneg P hP (by omega : 1 ≤ n) (by omega)
    have := ih (by omega)
    linarith

theorem lam_mono (hP : Hyp P) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ P.k) :
    P.lam a ≤ P.lam b := by
  rcases Nat.eq_or_lt_of_le hab with h | h
  · rw [h]
  · have := lam_double P hP ha h hb
    have := lam_nonneg P hP ha (by omega)
    linarith

theorem mem_P_i {i : Fin P.k} {p : ℕ} :
    p ∈ P_i P i ↔ (1 ≤ p ∧ p ≤ Nat.floor (5 * P.x) + P.N.natAbs) ∧ p.Prime ∧
      Real.exp (P.lam ((i : ℕ) + 1)) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * P.lam ((i : ℕ) + 1)) := by
  unfold P_i KcShiftTII.markSet
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem G6_mark_lt (hP : Hyp P) {i₁ i₂ : Fin P.k} (hlt : i₁ < i₂) {p : ℕ}
    (h1 : p ∈ P_i P i₁) (h2 : p ∈ P_i P i₂) : False := by
  have hlt' : (i₁ : ℕ) < (i₂ : ℕ) := hlt
  have hd := lam_double P hP (a := (i₁ : ℕ) + 1) (b := (i₂ : ℕ) + 1) (by omega) (by omega)
    (by omega)
  have e1 := ((mem_P_i P).mp h1).2.2.2
  have e2 := ((mem_P_i P).mp h2).2.2.1
  have : Real.exp (2 * P.lam ((i₁ : ℕ) + 1)) ≤ Real.exp (P.lam ((i₂ : ℕ) + 1)) :=
    Real.exp_le_exp.mpr hd
  linarith

theorem G6_mark_disjoint (hP : Hyp P) {i₁ i₂ : Fin P.k} (hne : i₁ ≠ i₂) {p : ℕ}
    (h1 : p ∈ P_i P i₁) (h2 : p ∈ P_i P i₂) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact G6_mark_lt P hP hlt h1 h2
  · exact G6_mark_lt P hP hgt h2 h1

/-! ## G6. Line congruences and the modulus of a loop -/

theorem C_set_props (hP : Hyp P) {c : ℕ} (hc : c ∈ C_set P) :
    1 ≤ c ∧ c ≤ 8 * P.D * P.Y ∧ Squarefree c ∧ Nat.Coprime c P.N.natAbs := by
  obtain ⟨hIcc, S, hS, hc_eq⟩ := Finset.mem_filter.mp hc
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
  refine ⟨h1, h2, ?_⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin P.k)) : Set (Fin P.k)) S := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hp1' := (Finset.mem_powersetCard.mp (hS j₁)).1 hp1
    have hp2' := (Finset.mem_powersetCard.mp (hS j₂)).1 hp2
    exact G6_mark_disjoint P hP hne hp1' hp2'
  have hc_U : c = ∏ p ∈ Finset.univ.biUnion S, p := by
    rw [hc_eq, Finset.prod_biUnion hdisj]
  have hU : ∀ p ∈ Finset.univ.biUnion S, p.Prime ∧ ¬ p ∣ P.N.natAbs := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, -, hpS⟩
    have := (mem_P_i P).mp ((Finset.mem_powersetCard.mp (hS j)).1 hpS)
    refine ⟨this.2.1, fun hdvd => ?_⟩
    have hN1 : 0 < P.N.natAbs := Int.natAbs_pos.mpr hP.hN0
    have hle : (p : ℝ) ≤ (P.N.natAbs : ℝ) := by exact_mod_cast Nat.le_of_dvd hN1 hdvd
    have hj := j.isLt
    have hmono : P.lam 1 ≤ P.lam ((j : ℕ) + 1) := lam_mono P hP le_rfl (by omega) (by omega)
    have h3 : Real.exp (P.lam 1) ≤ Real.exp (P.lam ((j : ℕ) + 1)) := Real.exp_le_exp.mpr hmono
    have h4 := hP.hNmark
    linarith [this.2.2.1]
  obtain ⟨hsq, -⟩ := G6_squarefree_prod_distinct_primes (Finset.univ.biUnion S) id
    (fun p hp => (hU p hp).1) (fun _ _ _ _ h => h)
  refine ⟨?_, ?_⟩
  · rw [hc_U]; simpa using hsq
  · rw [hc_U]
    refine Nat.Coprime.prod_left fun p hp => ?_
    exact (hU p hp).1.coprime_iff_not_dvd.mpr (hU p hp).2

/-! ## G7. The walk bijection at a fixed base triple -/

theorem G7_mem_S_fiber_iff {α : ℕ} {x : (ℕ × ℕ) × ℕ} :
    x ∈ S_fiber P α ↔ (x.1 ∈ B_D P ∧ inFiber P α x.1) ∧ x.2 ∈ x.1.1.divisors ∧
      x.2 ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) x.2 := by
  obtain ⟨v, c⟩ := x
  simp only [S_fiber, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨v', ⟨hv', hf⟩, c', ⟨hc', hle, hpc⟩, rfl, rfl⟩
    exact ⟨⟨hv', hf⟩, hc', hle, hpc⟩
  · rintro ⟨⟨hv, hf⟩, hc, hle, hpc⟩
    exact ⟨v, ⟨hv, hf⟩, c, ⟨hc, hle, hpc⟩, rfl, rfl⟩

theorem G7_mem_Gam_iff {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} :
    γ ∈ Gam P ↔ (∀ j, γ j ∈ WC P) ∧ validLoop P γ := by
  unfold Gam
  rw [Finset.mem_filter, Fintype.mem_piFinset]

theorem G7_mem_WC_iff {u : (ℤ × ℤ) × ℕ} :
    u ∈ WC P ↔ ((-(W_bound P) ≤ u.1.1 ∧ u.1.1 ≤ W_bound P) ∧
      (-(W_bound P) ≤ u.1.2 ∧ u.1.2 ≤ W_bound P) ∧ Int.gcd u.1.1 u.1.2 = 1) ∧
      ((1 ≤ u.2 ∧ u.2 ≤ 8 * P.D * P.Y) ∧ isProdCard P (JJ P + 1) u.2) := by
  unfold WC primW C_set
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem G7_zero_eq : (0 : Fin (2 * RR P + 1)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by simp)

theorem G7_RR_pos : 0 < RR P := by
  unfold RR
  exact Nat.two_pow_pos _

theorem liftWalk_mem_FW (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) (hc : condT P t γ) :
    liftWalk P t γ ∈ FW P t := by
  obtain ⟨hpi, hvl⟩ := (G7_mem_Gam_iff P).mp hγ
  obtain ⟨hreg, hdvd⟩ := hc
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_, ?_⟩
  · have hbox := (hreg j).1
    obtain ⟨⟨-, -, hgcd⟩, ⟨⟨-, hle⟩, hpc⟩⟩ := (G7_mem_WC_iff P).mp (hpi j)
    obtain ⟨h1, h2, hB⟩ := (vtx_mem_BD_iff P hP ht (γ j).1).mpr hbox
    have hpos := vtx_pos_of_boxSet P hP ht hbox
    have hfib := vtx_inFiber P hP ht hgcd h1 h2
    refine (G7_mem_S_fiber_iff P).mpr ⟨⟨hB, hfib⟩, ?_, hle, hpc⟩
    show (γ j).2 ∈ (vtx P t (γ j).1).1.toNat.divisors
    refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
    have h3 : (((vtx P t (γ j).1).1.toNat : ℕ) : ℤ) = (vtx P t (γ j).1).1 := Int.toNat_of_nonneg h1
    have h4 := hdvd j
    rw [← h3] at h4
    exact Int.natCast_dvd_natCast.mp h4
  · show toNat2 (vtx P t (γ 0).1) = t.2
    rw [G7_zero_eq P, hvl.1, vtx_one_zero, G7_toNat2_natCast]
  · show toNat2 (vtx P t (γ (Fin.last (2 * RR P))).1) = t.2
    have h := hvl.2.1
    rw [show (Fin.last (2 * RR P)) = ⟨2 * RR P, Nat.lt_succ_self _⟩ from rfl, h, vtx_one_zero,
      G7_toNat2_natCast]

theorem walkWt_liftWalk (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) (hc : condT P t γ) :
    walkWt P t (liftWalk P t γ) = ∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ) := by
  obtain ⟨hpi, hvl⟩ := (G7_mem_Gam_iff P).mp hγ
  obtain ⟨hreg, -⟩ := hc
  have key : ∀ i, Int.gcd (γ i).1.1 (γ i).1.2 = 1 ∧ 0 < (vtx P t (γ i).1).1 ∧
      0 < (vtx P t (γ i).1).2 ∧ goodState P (γ i).2 (r_rel (γ i).1 (r_fib P t.1 t.2)) ∧
      Nat.Coprime (γ i).2 P.N.natAbs := by
    intro i
    obtain ⟨⟨-, -, hgcd⟩, hC⟩ := (G7_mem_WC_iff P).mp (hpi i)
    have hCs : (γ i).2 ∈ C_set P := by
      unfold C_set
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hC.1, hC.2⟩
    have hpos := vtx_pos_of_boxSet P hP ht (hreg i).1
    exact ⟨hgcd, hpos.1, hpos.2, (hreg i).2, (C_set_props P hP hCs).2.2.2⟩
  unfold walkWt
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨hw, h1, h2, hg, hcop⟩ := key j.castSucc
  obtain ⟨hw', h1', h2', hg', -⟩ := key j.succ
  have hstep : stepCond P ((γ j.castSucc).1, (γ j.castSucc).2) ((γ j.succ).1, (γ j.succ).2) :=
    hvl.2.2.1 j
  show K_A P t.1 (toNat2 (vtx P t (γ j.castSucc).1), (γ j.castSucc).2)
      (toNat2 (vtx P t (γ j.succ).1), (γ j.succ).2) = _
  rw [K_A_vtx P hP ht _ _ _ _ hw hw' h1 h2.le h1' h2'.le, ite_eq_left ⟨hg, hg'⟩,
    K_T_vtx P hP ht _ _ _ _ h1.le h2.le h1'.le h2'.le hcop, ite_eq_left hstep]

theorem liftWalk_injOn (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    Set.InjOn (liftWalk P t) {γ | condT P t γ} := by
  intro γ₁ h₁ γ₂ h₂ heq
  funext j
  have hj := congrFun heq j
  simp only [liftWalk, toNat2, Prod.mk.injEq] at hj
  obtain ⟨⟨hx, hy⟩, hc⟩ := hj
  have p1 := vtx_pos_of_boxSet P hP ht (h₁.1 j).1
  have p2 := vtx_pos_of_boxSet P hP ht (h₂.1 j).1
  have hvv : vtx P t (γ₁ j).1 = vtx P t (γ₂ j).1 := by
    have e1 := Int.toNat_of_nonneg p1.1.le
    have e2 := Int.toNat_of_nonneg p1.2.le
    have e3 := Int.toNat_of_nonneg p2.1.le
    have e4 := Int.toNat_of_nonneg p2.2.le
    refine Prod.ext ?_ ?_
    · rw [← e1, ← e3, hx]
    · rw [← e2, ← e4, hy]
  exact Prod.ext (vtx_injective P hP ht hvv) hc

/-! ## G7b. The length of the relative vectors along a walk (Lemma 5.1) -/

/-- the integer `det(w, w') / d` of a step -/
noncomputable def tStep (u u' : (ℤ × ℤ) × ℕ) : ℤ :=
  (u.1.1 * u'.1.2 - u.1.2 * u'.1.1) / (Nat.gcd u.2 u'.2 : ℤ)

theorem relEdge_ne_zero_t (hP : Hyp P) {u u' : (ℤ × ℤ) × ℕ} (hst : stepCond P u u')
    (h : relEdge P u u' ≠ 0) :
    -(5 * (P.Y : ℤ)) ≤ tStep u u' ∧ tStep u u' ≤ 5 * (P.Y : ℤ) := by
  unfold relEdge at h
  have h1 := right_ne_zero_of_mul h
  unfold H_min_rel KcShiftTII.HminRel at h1
  have h2 := left_ne_zero_of_mul h1
  have hψ : P.ψ ((((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (Nat.gcd u.2 u'.2 : ℤ) : ℤ) : ℝ) /
      (P.Y : ℝ)) ≠ 0 := by
    intro h0
    apply h2
    simp only [h0, Complex.ofReal_zero]
  have hneg : (-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (Nat.gcd u.2 u'.2 : ℤ) = -tStep u u' :=
    Int.neg_ediv_of_dvd hst.2.2.2.2
  rw [hneg] at hψ
  have hY : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast hP.hY1
  have hlt : |(((-tStep u u' : ℤ)) : ℝ) / (P.Y : ℝ)| < 5 := by
    by_contra hc
    exact hψ (hP.hψ5 _ (not_lt.mp hc))
  rw [abs_div, abs_of_pos hY, div_lt_iff₀ hY, abs_lt] at hlt
  push_cast at hlt
  obtain ⟨hl1, hl2⟩ := hlt
  constructor
  · have : (-(5 * (P.Y : ℝ))) ≤ (tStep u u' : ℝ) := by linarith
    exact_mod_cast this
  · have : (tStep u u' : ℝ) ≤ 5 * (P.Y : ℝ) := by linarith
    exact_mod_cast this

/-- Lemma 5.1 applied to the two halves of a closed walk of length `2R`. -/
theorem loop_bound (H R : ℕ) (r : ℝ) (hH : 1 ≤ H) (hR : 1 ≤ R) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w : Fin (2 * R + 1) → ℤ × ℤ) (h0 : w ⟨0, by omega⟩ = (1, 0))
    (hL : w ⟨2 * R, by omega⟩ = (1, 0))
    (hτ : ∀ i, 1 / 16 ≤ ((w i).1 : ℝ) + r * ((w i).2 : ℝ) ∧
      ((w i).1 : ℝ) + r * ((w i).2 : ℝ) ≤ 16)
    (hdet : ∀ j : Fin (2 * R), |(w j.castSucc).1 * (w j.succ).2 -
      (w j.castSucc).2 * (w j.succ).1| < 10 * (H : ℤ)) :
    ∀ i, |(w i).1| ≤ 2 ^ 18 * (R : ℤ) * (H : ℤ) ∧ |(w i).2| ≤ 2 ^ 18 * (R : ℤ) * (H : ℤ) := by
  have L := KcShiftTII.lem51.1 H r hH hr0 hr1
  set f : ℕ → ℤ × ℤ := fun i => if h : i < 2 * R + 1 then w ⟨i, h⟩ else (1, 0) with hf
  have hfi : ∀ i (h : i < 2 * R + 1), f i = w ⟨i, h⟩ := fun i h => by simp only [hf, dif_pos h]
  have hfτ : ∀ i, i ≤ 2 * R → 1 / 16 ≤ ((f i).1 : ℝ) + r * ((f i).2 : ℝ) ∧
      ((f i).1 : ℝ) + r * ((f i).2 : ℝ) ≤ 16 := fun i hi => by
    rw [hfi i (by omega)]; exact hτ _
  have hfdet : ∀ i, i < 2 * R → |(f i).1 * (f (i + 1)).2 - (f i).2 * (f (i + 1)).1| <
      10 * (H : ℤ) := fun i hi => by
    rw [hfi i (by omega), hfi (i + 1) (by omega)]
    exact hdet ⟨i, hi⟩
  have hRH : (1 : ℤ) ≤ (R : ℤ) * (H : ℤ) := by
    have : 1 ≤ R * H := Nat.mul_pos hR hH
    exact_mod_cast this
  have fin : ∀ v : ℤ × ℤ, ∀ m : ℕ, m ≤ R → |v.2| ≤ 2 ^ 16 * (m : ℤ) * (H : ℤ) →
      |v.1| ≤ 16 + |v.2| →
      |v.1| ≤ 2 ^ 18 * (R : ℤ) * (H : ℤ) ∧ |v.2| ≤ 2 ^ 18 * (R : ℤ) * (H : ℤ) := by
    intro v m hm h2 h1
    have hmR : (m : ℤ) * (H : ℤ) ≤ (R : ℤ) * (H : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    have : |v.2| ≤ 2 ^ 16 * ((R : ℤ) * (H : ℤ)) := by nlinarith
    constructor <;> nlinarith
  intro ⟨i, hi⟩
  by_cases hiR : i ≤ R
  · have hb := L R f (by rw [hfi 0 (by omega)]; exact h0)
      (fun i' hi' => hfτ i' (by omega)) (fun i' hi' => hfdet i' (by omega)) i hiR
    rw [hfi i hi] at hb
    exact fin _ i hiR hb.1 hb.2
  · set g : ℕ → ℤ × ℤ := fun m => f (2 * R - m) with hg
    have hb := L R g (by simp only [hg, Nat.sub_zero]; rw [hfi _ (by omega)]; exact hL)
      (fun i' hi' => hfτ _ (by omega))
      (fun i' hi' => by
        have h := hfdet (2 * R - i' - 1) (by omega)
        have e1 : 2 * R - i' - 1 + 1 = 2 * R - i' := by omega
        have e2 : 2 * R - (i' + 1) = 2 * R - i' - 1 := by omega
        simp only [hg, e2]
        rw [e1] at h
        rw [show (f (2 * R - i')).1 * (f (2 * R - i' - 1)).2 -
            (f (2 * R - i')).2 * (f (2 * R - i' - 1)).1 =
            -((f (2 * R - i' - 1)).1 * (f (2 * R - i')).2 -
              (f (2 * R - i' - 1)).2 * (f (2 * R - i')).1) by ring, abs_neg]
        exact h)
      (2 * R - i) (by omega)
    have e : 2 * R - (2 * R - i) = i := by omega
    simp only [hg, e] at hb
    rw [hfi i hi] at hb
    exact fin _ (2 * R - i) (by omega) hb.1 hb.2

theorem exists_of_walkWt_ne_zero (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ' : Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ} (hγ' : γ' ∈ FW P t) (hne : walkWt P t γ' ≠ 0) :
    ∃ γ ∈ Gam P, condT P t γ ∧ liftWalk P t γ = γ' := by
  obtain ⟨hpi, h0, hlast⟩ := Finset.mem_filter.mp hγ'
  rw [Fintype.mem_piFinset] at hpi
  have hS := fun j => (G7_mem_S_fiber_iff P).mp (hpi j)
  have hex : ∀ j, ∃ w : ℤ × ℤ, Int.gcd w.1 w.2 = 1 ∧
      vtx P t w = (((γ' j).1.1 : ℤ), ((γ' j).1.2 : ℤ)) :=
    fun j => vtx_surj P hP ht (hS j).1.2
  choose w hw using hex
  have hne0 : ∀ j, (γ' j).1.1 ≠ 0 := fun j => (Nat.mem_divisors.mp (hS j).2.1).2
  have hcdvd : ∀ j, (γ' j).2 ∣ (γ' j).1.1 := fun j => (Nat.mem_divisors.mp (hS j).2.1).1
  have hv1 : ∀ j, (vtx P t (w j)).1 = ((γ' j).1.1 : ℤ) := fun j => by rw [(hw j).2]
  have hv2 : ∀ j, (vtx P t (w j)).2 = ((γ' j).1.2 : ℤ) := fun j => by rw [(hw j).2]
  have hvtx1 : ∀ j, 0 < (vtx P t (w j)).1 := fun j => by
    rw [hv1 j]; exact_mod_cast Nat.pos_of_ne_zero (hne0 j)
  have hvtx2 : ∀ j, 0 ≤ (vtx P t (w j)).2 := fun j => by
    rw [hv2 j]; exact Int.natCast_nonneg _
  have htoNat : ∀ j, toNat2 (vtx P t (w j)) = (γ' j).1 := fun j => by
    rw [(hw j).2, G7_toNat2_natCast]
  have hbox : ∀ j, phi P t ∈ boxSet (P.N : ℝ) (bden P) (w j) :=
    fun j => (vtx_mem_BD_iff P hP ht (w j)).mp
      ⟨(hvtx1 j).le, hvtx2 j, by rw [htoNat j]; exact (hS j).1.1⟩
  have hC : ∀ j, (γ' j).2 ∈ C_set P := fun j => by
    unfold C_set
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, (hS j).2.2.1⟩, (hS j).2.2.2⟩
    exact Nat.pos_of_mem_divisors (hS j).2.1
  have hcop : ∀ j, Nat.Coprime (γ' j).2 P.N.natAbs := fun j => (C_set_props P hP (hC j)).2.2.2
  have hγ'eq : ∀ j, γ' j = (toNat2 (vtx P t (w j)), (γ' j).2) := fun j => by
    rw [htoNat j]
  have hedge : ∀ j : Fin (2 * RR P),
      goodState P (γ' j.castSucc).2 (r_rel (w j.castSucc) (r_fib P t.1 t.2)) ∧
      goodState P (γ' j.succ).2 (r_rel (w j.succ) (r_fib P t.1 t.2)) ∧
      stepCond P (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2) ∧
      relEdge P (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2) ≠ 0 := by
    intro j
    have h : K_A P t.1 (γ' j.castSucc) (γ' j.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ _)
    rw [hγ'eq j.castSucc, hγ'eq j.succ,
      K_A_vtx P hP ht _ _ _ _ (hw _).1 (hw _).1 (hvtx1 _) (hvtx2 _) (hvtx1 _) (hvtx2 _)] at h
    by_cases hg : goodState P (γ' j.castSucc).2 (r_rel (w j.castSucc) (r_fib P t.1 t.2)) ∧
        goodState P (γ' j.succ).2 (r_rel (w j.succ) (r_fib P t.1 t.2))
    · rw [ite_eq_left hg, K_T_vtx P hP ht _ _ _ _ (hvtx1 _).le (hvtx2 _) (hvtx1 _).le (hvtx2 _)
        (hcop _)] at h
      by_cases hs : stepCond P (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2)
      · rw [ite_eq_left hs] at h
        exact ⟨hg.1, hg.2, hs, h⟩
      · rw [ite_eq_right hs] at h
        exact absurd rfl h
    · rw [ite_eq_right hg] at h
      exact absurd rfl h
  have hgood : ∀ i, goodState P (γ' i).2 (r_rel (w i) (r_fib P t.1 t.2)) := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact (hedge j).1
    · have hR := G7_RR_pos P
      have hj : (⟨2 * RR P - 1, by omega⟩ : Fin (2 * RR P)).succ = Fin.last (2 * RR P) :=
        Fin.ext (by simp; omega)
      have := (hedge ⟨2 * RR P - 1, by omega⟩).2.1
      rwa [hj] at this
  have hw0 : ∀ i, (γ' i).1 = t.2 → w i = (1, 0) := by
    intro i hi
    apply vtx_injective P hP ht
    rw [vtx_one_zero, (hw i).2, hi]
  have hwb : ∀ j, |(w j).1| ≤ W_bound P ∧ |(w j).2| ≤ W_bound P := by
    have hx := G4_x_pos P hP ht
    have hxR : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hx
    obtain ⟨-, ⟨hx1, hx2⟩, -⟩ := G3_base_mem P ht
    have hr0 : 0 ≤ (x0Of P t : ℝ) / (t.2.1 : ℝ) := by positivity
    have hr1 : (x0Of P t : ℝ) / (t.2.1 : ℝ) < 1 := by
      rw [div_lt_one hxR]; exact_mod_cast (x0Of_spec P hP ht).1
    have hτ : ∀ i, 1 / 16 ≤ ((w i).1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * ((w i).2 : ℝ) ∧
        ((w i).1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * ((w i).2 : ℝ) ≤ 16 := by
      intro i
      have hX := (hS i).1.1
      simp only [B_D, Finset.mem_product, Finset.mem_Icc] at hX
      obtain ⟨⟨hX1, hX2⟩, -⟩ := hX
      have hXR : ((w i).1 : ℝ) * (t.2.1 : ℝ) + ((w i).2 : ℝ) * (x0Of P t : ℝ) =
          ((γ' i).1.1 : ℝ) := by
        have := hv1 i
        simp only [vtx] at this
        exact_mod_cast this
      have e : ((w i).1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * ((w i).2 : ℝ) =
          ((γ' i).1.1 : ℝ) / (t.2.1 : ℝ) := by
        rw [← hXR]; field_simp
      have a1 : ((P.D * P.Y * P.M : ℕ) : ℝ) ≤ ((γ' i).1.1 : ℝ) := by exact_mod_cast hX1
      have a2 : ((γ' i).1.1 : ℝ) ≤ ((16 * P.D * P.Y * P.M : ℕ) : ℝ) := by exact_mod_cast hX2
      have b1 : ((P.D * P.Y * P.M : ℕ) : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hx1
      have b2 : (t.2.1 : ℝ) ≤ ((16 * P.D * P.Y * P.M : ℕ) : ℝ) := by exact_mod_cast hx2
      have e16 : ((16 * P.D * P.Y * P.M : ℕ) : ℝ) = 16 * ((P.D * P.Y * P.M : ℕ) : ℝ) := by
        push_cast; ring
      rw [e16] at a2 b2
      rw [e]
      constructor
      · rw [le_div_iff₀ hxR]; linarith
      · rw [div_le_iff₀ hxR]; linarith
    have hdet : ∀ j : Fin (2 * RR P), |(w j.castSucc).1 * (w j.succ).2 -
        (w j.castSucc).2 * (w j.succ).1| < 10 * ((P.D * P.Y : ℕ) : ℤ) := by
      intro j
      obtain ⟨-, -, hs, hre⟩ := hedge j
      obtain ⟨ht1, ht2⟩ := relEdge_ne_zero_t P hP hs hre
      have hd2 := hs.2.2.2.1
      have hdet' := Int.mul_ediv_cancel' hs.2.2.2.2
      set d := Nat.gcd (γ' j.castSucc).2 (γ' j.succ).2
      set tt := tStep (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2)
      have htt : |tt| ≤ 5 * (P.Y : ℤ) := abs_le.mpr ⟨ht1, ht2⟩
      have hdl : (d : ℤ) + 1 ≤ 2 * (P.D : ℤ) := by exact_mod_cast hd2
      have hY1 : (1 : ℤ) ≤ (P.Y : ℤ) := by exact_mod_cast hP.hY1
      have e : (w j.castSucc).1 * (w j.succ).2 - (w j.castSucc).2 * (w j.succ).1 = (d : ℤ) * tt :=
        hdet'.symm
      rw [e, abs_mul, Nat.abs_cast]
      push_cast
      have hd0 : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg _
      nlinarith [abs_nonneg tt]
    have hDY : 1 ≤ P.D * P.Y := Nat.mul_pos hP.hD1 hP.hY1
    have h0' : w ⟨0, by omega⟩ = (1, 0) := hw0 _ (by rw [← G7_zero_eq P]; exact h0)
    have hL' : w ⟨2 * RR P, by omega⟩ = (1, 0) := hw0 _ hlast
    intro j
    have hb := loop_bound (P.D * P.Y) (RR P) _ hDY (G7_RR_pos P) hr0 hr1 w h0' hL' hτ hdet j
    have eW : W_bound P = 2 ^ 18 * (RR P : ℤ) * ((P.D * P.Y : ℕ) : ℤ) := by
      unfold W_bound KcShiftTII.Wpar; push_cast; ring
    rw [eW]
    exact hb
  refine ⟨fun j => (w j, (γ' j).2), ?_, ⟨fun j => ⟨hbox j, hgood j⟩, fun j => ?_⟩, ?_⟩
  · refine (G7_mem_Gam_iff P).mpr ⟨fun j => ?_, ?_, ?_, fun j => (hedge j).2.2.1, ?_⟩
    · obtain ⟨hb1, hb2⟩ := hwb j
      obtain ⟨hC1, hC2⟩ := Finset.mem_filter.mp (hC j)
      refine (G7_mem_WC_iff P).mpr ⟨⟨abs_le.mp hb1, abs_le.mp hb2, (hw j).1⟩,
        Finset.mem_Icc.mp hC1, hC2⟩
    · show w ⟨0, Nat.succ_pos _⟩ = (1, 0)
      apply hw0
      rw [← G7_zero_eq P]
      exact h0
    · show w ⟨2 * RR P, Nat.lt_succ_self _⟩ = (1, 0)
      exact hw0 _ hlast
    · intro p hp j₁ j₂ hd1 hd2
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hi
      have hx1 : (p : ℤ) ∣ (vtx P t (w j₁)).1 := by
        rw [hv1 j₁]; exact Int.natCast_dvd_natCast.mpr (dvd_trans hd1 (hcdvd j₁))
      have hx2 : (p : ℤ) ∣ (vtx P t (w j₂)).1 := by
        rw [hv1 j₂]; exact Int.natCast_dvd_natCast.mpr (dvd_trans hd2 (hcdvd j₂))
      have hdet := vtx_det P hP ht (w j₁) (w j₂)
      have hmul : (p : ℤ) ∣ -P.N * ((w j₁).1 * (w j₂).2 - (w j₁).2 * (w j₂).1) := by
        rw [← hdet]
        exact dvd_sub (dvd_mul_of_dvd_left hx1 _) (dvd_mul_of_dvd_right hx2 _)
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
      rcases hpZ.dvd_or_dvd hmul with h | h
      · exfalso
        rw [dvd_neg] at h
        have hpH : p ∣ P.N.natAbs := Int.natCast_dvd.mp h
        have hcp : Nat.Coprime p P.N.natAbs := Nat.Coprime.coprime_dvd_left hd1 (hcop j₁)
        exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcp hpH)
      · exact h
  · show ((γ' j).2 : ℤ) ∣ (vtx P t (w j)).1
    rw [hv1 j]
    exact Int.natCast_dvd_natCast.mpr (hcdvd j)
  · funext j
    show (toNat2 (vtx P t (w j)), (γ' j).2) = γ' j
    rw [htoNat j]

/-! ## G8. T_R as a sum over relative loops -/

theorem walk_sum_eq (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    ∑ γ' ∈ FW P t, walkWt P t γ' =
      ∑ γ ∈ Gam P, if condT P t γ then
        ∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ) else 0 := by
  have hcond : ∀ γ ∈ Gam P,
      (if condT P t γ then ∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ) else 0) ≠ 0 →
        condT P t γ := by
    intro γ _ hne
    by_contra hc
    exact hne (ite_eq_right hc)
  symm
  refine Finset.sum_bij_ne_zero (fun γ _ _ => liftWalk P t γ) ?_ ?_ ?_ ?_
  · intro γ hγ hne
    exact liftWalk_mem_FW P hP ht hγ (hcond γ hγ hne)
  · intro γ₁ h₁ h₁' γ₂ h₂ h₂' heq
    exact liftWalk_injOn P hP ht (hcond γ₁ h₁ h₁') (hcond γ₂ h₂ h₂') heq
  · intro γ' hγ' hne
    obtain ⟨γ, hγ, hc, rfl⟩ := exists_of_walkWt_ne_zero P hP ht hγ' hne
    refine ⟨γ, hγ, ?_, rfl⟩
    rw [ite_eq_left hc, ← walkWt_liftWalk P hP ht hγ hc]
    exact hne
  · intro γ hγ hne
    have hc := hcond γ hγ hne
    rw [ite_eq_left hc, walkWt_liftWalk P hP ht hγ hc]

theorem condT_iff (hP : Hyp P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    condT P t γ ↔ (t ∈ Xg P γ ∧ phi P t ∈ Region P (P.N : ℝ) γ) := by
  obtain ⟨hpi, hv⟩ := Finset.mem_filter.mp hγ
  have hWC : ∀ j, γ j ∈ WC P := fun j => Fintype.mem_piFinset.mp hpi j
  have hprim : ∀ j, Int.gcd (γ j).1.1 (γ j).1.2 = 1 := fun j =>
    (Finset.mem_filter.mp (Finset.mem_product.mp (hWC j)).1).2
  have hsq : ∀ j, Squarefree (γ j).2 := fun j =>
    (C_set_props P hP (Finset.mem_product.mp (hWC j)).2).2.2.1
  have hline := dvd_iff_line γ hprim hsq hv.2.2.2 (t.2.1 : ℤ) (x0Of P t : ℤ)
  have hXg : t ∈ Xg P γ ↔ ∀ p ∈ Pset γ,
      (p : ℤ) ∣ apOf γ p * (t.2.1 : ℤ) + bpOf γ p * (x0Of P t : ℤ) := by
    unfold Xg
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
  have hvtx : ∀ j, (vtx P t (γ j).1).1 = (γ j).1.1 * (t.2.1 : ℤ) + (γ j).1.2 * (x0Of P t : ℤ) :=
    fun j => rfl
  constructor
  · rintro ⟨hR, hd⟩
    refine ⟨hXg.mpr (hline.mp fun j => ?_), hR⟩
    rw [← hvtx j]
    exact hd j
  · rintro ⟨hX, hR⟩
    refine ⟨hR, fun j => ?_⟩
    rw [hvtx j]
    exact hline.mpr (hXg.mp hX) j

theorem TR_eq (hP : Hyp P) : T_R P = ∑ γ ∈ Gam P, wt P γ * ((cnt P (P.N : ℝ) γ : ℕ) : ℂ) := by
  rw [TR_walks P]
  have step1 : ∀ t ∈ Base P, (κ_J P : ℂ) * ∑ γ' ∈ FW P t, walkWt P t γ' =
      ∑ γ ∈ Gam P, if t ∈ (Xg P γ).filter (fun t => phi P t ∈ Region P (P.N : ℝ) γ) then wt P γ else 0 := by
    intro t ht
    rw [walk_sum_eq P hP ht, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ hγ => ?_)
    have hiff : condT P t γ ↔ t ∈ (Xg P γ).filter (fun t => phi P t ∈ Region P (P.N : ℝ) γ) := by
      rw [condT_iff P hP ht hγ, Finset.mem_filter]
    by_cases h : condT P t γ
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h')), mul_zero]
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  have hsub : (Xg P γ).filter (fun t => phi P t ∈ Region P (P.N : ℝ) γ) ⊆ Base P := fun t ht =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul,
    mul_comm]
  rfl

theorem cnt_eq_inter (hP : Hyp P) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    cnt P (P.N : ℝ) γ = ((Xg P γ).filter (fun t => phi P t ∈ Region P (P.N : ℝ) γ ∩ bigBox)).card := by
  unfold cnt
  congr 1
  refine Finset.filter_congr (fun t ht => ?_)
  have hB : t ∈ Base P := (Finset.mem_filter.mp ht).1
  exact ⟨fun h => ⟨h, phi_mem_bigBox P hP hB⟩, fun h => h.1⟩


/-! ## G9. avgM as a sum of volumes -/

theorem rRel_eq (w : ℤ × ℤ) (r : ℝ) : KcShiftTII.rRel w r = r_rel w r := rfl

theorem goodState_eq (c : ℕ) (r : ℝ) :
    KcShiftTII.goodState P.x P.N P.k P.lam P.D P.Y c r ↔ goodState P c r := Iff.rfl

theorem isProdCard_eq (m c : ℕ) :
    KcShiftTII.isProdCard P.x P.N P.k P.lam m c ↔ isProdCard P m c := Iff.rfl

theorem validLoop_eq (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    KcShiftTII.validLoop P.x P.N P.k P.lam (RR P) P.D P.Y γ ↔ validLoop P γ := Iff.rfl

theorem M_R_eq (s t r : ℝ) :
    M_R P s t r = ∑ γ ∈ Gam P, if (s, t, r) ∈ Region P (P.N : ℝ) γ then
      (ChowlaMT.rho γ : ℂ) * wt P γ else 0 := by
  rw [← Finset.sum_filter]
  unfold M_R KcShiftTII.MR
  apply Finset.sum_congr
  · ext γ
    simp only [Finset.mem_filter, Gam, Fintype.mem_piFinset, KcShiftTII.relStates, WC, primW,
      C_set, Finset.mem_product, Region, boxSet, bden, Set.mem_setOf_eq,
      rRel_eq, goodState_eq, isProdCard_eq, validLoop_eq, forall_and]
    tauto
  · intro γ _
    simp only [ChowlaMT.rho, wt, Pset, relEdge, κ_J, KcShiftTII.kappaJ, H_min_rel, Vp]
    push_cast
    ring

theorem G9b_goodState_measurable (c : ℕ) : Measurable (fun r : ℝ => goodState P c r) := by
  have hd := G9b_distInt_measurable
  unfold goodState
  refine Measurable.and ?_ ?_
  · refine Measurable.forall fun b => Measurable.imp measurable_const ?_
    refine Measurable.forall fun l => Measurable.imp measurable_const ?_
    exact G9b_lt measurable_const (hd.comp (measurable_const.mul measurable_id'))
  · refine Measurable.forall fun I => ?_
    refine Measurable.forall fun hI => ?_
    dsimp only
    refine G9b_le ?_ measurable_const
    refine G9b_sumfilter _ _ _ (fun Tf => ?_)
    refine Measurable.exists fun d₁ => Measurable.and measurable_const ?_
    refine Measurable.exists fun d₂ => Measurable.and measurable_const ?_
    refine Measurable.exists fun Z₁ => Measurable.and measurable_const ?_
    refine Measurable.exists fun Z₂ => Measurable.and measurable_const ?_
    refine Measurable.and measurable_const ?_
    exact G9b_lt (hd.comp (measurable_const.mul measurable_id')) measurable_const

theorem Region_measurable (a : ℝ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    MeasurableSet (Region P a γ) := by
  unfold Region
  refine measurableSet_setOfPred.mpr (Measurable.forall fun j => Measurable.and ?_ ?_)
  · exact measurable_mem.mpr (G9b_boxSet_measurable _ _ _)
  · exact (G9b_goodState_measurable P _).comp
      ((G9b_r_rel_measurable _).comp (measurable_snd.snd))

theorem avgM_eq :
    avgM P = ∑ γ ∈ Gam P, wt P γ *
      (((6 / Real.pi ^ 2 * ChowlaMT.rho γ *
        (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal : ℝ)) : ℂ) := by
  have h := iter_integral_indicator (Gam P) (Region P (P.N : ℝ))
    (fun γ _ => Region_measurable P _ γ) (fun γ => (ChowlaMT.rho γ : ℂ) * wt P γ)
  unfold avgM
  simp only [M_R_eq P]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  push_cast
  ring

theorem error_decomp (hP : Hyp P) :
    ‖T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) - avgM P‖ ≤
      ∑ γ ∈ Gam P, ‖wt P γ‖ * |((cnt P (P.N : ℝ) γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ * (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal| := by
  have hZ : (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) =
      ((Areal P * (P.N₀ : ℝ) : ℝ) : ℂ) := by
    unfold Areal
    push_cast
    ring
  rw [TR_eq P hP, avgM_eq P, hZ, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
  have e : wt P γ * ((cnt P (P.N : ℝ) γ : ℕ) : ℂ) / ((Areal P * (P.N₀ : ℝ) : ℝ) : ℂ) -
      wt P γ * (((6 / Real.pi ^ 2 * ChowlaMT.rho γ *
        (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal : ℝ)) : ℂ) =
      wt P γ * ((((cnt P (P.N : ℝ) γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ * (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]

end KcShiftMTS

end SourcePart006

