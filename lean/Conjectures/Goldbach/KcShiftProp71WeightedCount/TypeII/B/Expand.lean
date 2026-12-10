import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Basic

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
