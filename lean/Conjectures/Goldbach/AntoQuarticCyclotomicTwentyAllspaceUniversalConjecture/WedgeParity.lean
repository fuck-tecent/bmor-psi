import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Wedge

/- The odd centered trace. The correction term is controlled by the preceding
even trace, since a centered Gram matrix is bounded below by the negative
of the norm of the correction. -/
section
open scoped Matrix.Norms.L2Operator ComplexOrder Classical BigOperators
open Matrix Finset
namespace Twenty
noncomputable section
namespace WedgeWalk
variable {V U T A : Type*} [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
  [Fintype A] [DecidableEq A] [Nonempty V] [Nonempty A] {s : ℕ}

omit [DecidableEq V] in
lemma centered_odd {l : Slot (2*s+1) → A}
    (hl : Function.Surjective l) (ht : paired l) (hu : linked l)
    {I J : WalkKernel V} (h : J.r ≤ I.r) :
    ∑ f : A → V, weight I J (f ∘ l) ≤ Fintype.card V * J.r * I.r * (I.r * J.r) ^ s := by
  have hc := slot_connected hl
  have hr := paired_card hl ht
  have hs := key_card hl hu
  have hg := key_grows l (l ∘ next) (color I J) (red (2*s+1)) hc
    (a := I.r) (by intro e he; simp [color,(mem_filter.mp he).2])
  refine (weighted_bound l (l ∘ next) (color I J) J.pos h I.small
    (color_min h) _ hg hr (s := s+1) (Nat.le_of_mul_le_mul_left
      (hs.trans (show 2*s+1 ≤ 2*(s+1) by omega)) (by decide : 0 < 2))).trans_eq ?_
  simp only [color_prod, div_pow, inv_pow, two_mul, pow_add, mul_pow, pow_one]
  have ha := I.pos
  have hb := J.pos
  field_simp

omit [DecidableEq V] in
theorem linked_sum_odd {I J : WalkKernel V} (h : J.r ≤ I.r) :
    ∑ f ∈ univ.filter (regular (n := 2*s+1) true), weight I J f ≤
      costFactor (2*s+1) * (Fintype.card V * J.r * I.r * (I.r * J.r) ^ s) := by
  have hi := I.pos
  have hj := J.pos
  refine pattern_sum I J (by positivity) fun c hc => ?_
  let : Nonempty (Colors c) := ⟨labels c (Classical.arbitrary _)⟩
  exact centered_odd (labels_surj c) hc.1 (hc.2 rfl) h

omit [Nonempty V] in
lemma diag_entry_le (Q : Matrix V V ℂ) (i : V) : (Q i i).re ≤ ‖Q‖ := by
  let e : EuclideanSpace ℂ V := EuclideanSpace.single i 1
  have hc := (PiLp.norm_apply_le ((EuclideanSpace.equiv V ℂ).symm (Q *ᵥ e)) i).trans
    (Q.l2_opNorm_mulVec e)
  refine (Complex.re_le_norm _).trans ?_
  simpa [e, Matrix.mulVec_single] using hc

omit [Nonempty V] in
lemma eigenvalue_lower {P Q : Matrix V V ℂ} {r : ℝ} (hP : (P+Q).PosSemidef)
    (h : P.IsHermitian) (hQ : ‖Q‖ ≤ r) (i : V) : -r ≤ h.eigenvalues i := by
  let W : ↥(unitaryGroup V ℂ) := h.eigenvectorUnitary
  let M := W.valᴴ * Q * W.val
  have he : W.valᴴ * P * W.val = diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    have he' := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at he'
    exact he'
  have hh := (hP.conjTranspose_mul_mul_same W.val).diag_nonneg (i := i)
  rw [Matrix.mul_add, Matrix.add_mul, he, Matrix.add_apply, diagonal_apply_eq] at hh
  have hm : ‖M‖ ≤ r := by
    change ‖star W.val * Q * W.val‖ ≤ r
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    exact hQ
  have hr := (Complex.nonneg_iff.mp hh).1
  change 0 ≤ ((↑(h.eigenvalues i) : ℂ) + M i i).re at hr
  rw [Complex.add_re,Complex.ofReal_re] at hr
  linarith only [hr, (diag_entry_le M i).trans hm]

lemma trace_odd {P Q : Matrix V V ℂ} {r : ℝ} (hP : (P+Q).PosSemidef)
    (h : P.IsHermitian) (hQ : ‖Q‖ ≤ r) (s : ℕ) :
    ‖P‖ ^ (2*s+1) ≤ (Matrix.trace (P^(2*s+1))).re + 2*r*(Matrix.trace (P^(2*s))).re := by
  let u : V → ℂ := fun i => h.eigenvalues i
  have he : ‖P‖ = ‖u‖ := by
    conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    rfl
  have ht (n : ℕ) : (Matrix.trace (P^n)).re = ∑ i, h.eigenvalues i ^ n := by
    conv_lhs =>
      rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
        Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp
    exact sum_congr rfl fun i _ => by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun i => ‖u i‖) univ_nonempty
  have hm : ‖u‖ ≤ ‖u i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun j => hi j (mem_univ _)
  rw [he, ht, ht, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (pow_le_pow_left₀ (norm_nonneg _) hm _).trans ?_
  refine (single_le_sum (s := univ) (f := fun j => ‖u j‖^(2*s+1))
    (fun j _ => by positivity) (mem_univ i)).trans ?_
  refine sum_le_sum fun j _ => ?_
  have hp : 0 ≤ h.eigenvalues j ^ (2*s) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  rw [show ‖u j‖ = |h.eigenvalues j| by simp [u], pow_succ, ← abs_pow, abs_of_nonneg hp,
    pow_succ, mul_comm (2*r), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hp
  exact abs_le.mpr ⟨by linarith [eigenvalue_lower hP h hQ j],
    by linarith [(norm_nonneg Q).trans hQ]⟩

variable [Nonempty T] {I J : WalkKernel V} {E : Matrix V U ℂ} {F : Matrix V T ℂ}
  {Ω : Type*} [NeZero s] {C ε δ B : ℝ}

omit [Nonempty V] [DecidableEq U] in
lemma odd_norm (hE : E * Eᴴ = km I) (hF : F * Fᴴ = km J) (hf : ‖F‖ ≤ 1)
    (X Y : V → ℝ) (hB : 0 ≤ B) (hY : ∀ v, |Y v| ≤ B) :
    ‖patchCenter I F X Y‖ ^ (2*s+1) ≤
      (∑ f : Slot (2*s+1) → V, weight I J f * model true X Y f) +
      2*(I.r * B)*(∑ f : Slot (2*s) → V, weight I J f * model true X Y f) := by
  have hp : (patchCenter I F X Y + correction I F Y).PosSemidef := by
    rw [patchCenter_eq hE, sub_add_cancel]
    exact posSemidef_conjTranspose_mul_self _
  have h := trace_odd hp (isHermitian_conjTranspose_mul_mul F (core_hermitian I true X Y))
    (correction_bound I hf Y hB hY) s
  rw [patchCenter, trace_on_patch hF, trace_on_patch hF] at h
  exact h

omit [DecidableEq U] in
set_option maxHeartbeats 800000 in
theorem odd_tail (h : J.r ≤ I.r)
    (hE : E * Eᴴ = km I) (hF : F * Fᴴ = km J) (hf : ‖F‖ ≤ 1)
    (S : Finset Ω) (β : Ω → ℝ) (X Y : Ω → V → ℝ)
    (hb : ∀ x ∈ S, 0 ≤ β x)
    (hC : 0 ≤ C) (he : 0 ≤ ε) (hB : 0 ≤ B) (hY : ∀ x ∈ S, ∀ v, |Y x v| ≤ B)
    (hm : ∀ f : Slot (2*s) → V, regular true f → models true S β X Y f ≤ C)
    (he' : ∀ f : Slot (2*s) → V, ¬regular true f → models true S β X Y f ≤ ε)
    (hm₁ : ∀ f : Slot (2*s+1) → V, regular true f → models true S β X Y f ≤ C)
    (he₁ : ∀ f : Slot (2*s+1) → V, ¬regular true f → models true S β X Y f ≤ ε)
    (hd : 0 ≤ δ) (hd' : I.r * B ≤ δ^2) :
    (∑ x ∈ S.filter (fun x => δ ≤ ‖patchOp E F (X x)‖), β x) *
      (δ^2 - I.r * B)^(2*s+1) ≤
      C * ((costFactor (2*s+1) + 2*B*costFactor (2*s)) *
        (Fintype.card V * J.r * I.r * (I.r * J.r)^s)) +
      (1+2*B) * ε * (Fintype.card V * J.r) := by
  let R (n : ℕ) (x : Ω) : ℝ :=
    ∑ f : Slot n → V, weight I J f * model true (X x) (Y x) f
  have ht : (∑ x ∈ S.filter (fun x => δ ≤ ‖patchOp E F (X x)‖), β x) *
      (δ^2 - I.r * B)^(2*s+1) ≤ ∑ x ∈ S, β x * ‖patchCenter I F (X x) (Y x)‖^(2*s+1) := by
    rw [sum_mul]
    refine (sum_le_sum (s := S.filter _) (g := fun x =>
      β x * ‖patchCenter I F (X x) (Y x)‖^(2*s+1)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
    · intro x hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hd') ?_ _) (hb x hx)
      exact (sub_le_sub (pow_le_pow_left₀ hd hp 2) (le_refl _)).trans
        (center_ineq hE hf (X x) (Y x) hB (hY x hx))
    · intro x hx _
      exact mul_nonneg (hb x hx) (by positivity)
  have hr (n : ℕ) : ∑ x ∈ S, β x * R n x ≤ ∑ f : Slot n → V,
      weight I J f * models true S β X Y f :=
    model_transfer true I J S β X Y _ hb (fun _ _ => le_rfl)
  have h₁ := (hr (2*s+1)).trans (score h hC he _ hm₁ he₁ (linked_sum_odd h))
  have h₂ := (hr (2*s)).trans (score_square h hC he _ hm he')
  refine ht.trans ((sum_le_sum (g := fun x => β x * (R (2*s+1) x +
    2*(I.r * B)*R (2*s) x)) (fun x hx => mul_le_mul_of_nonneg_left
      (odd_norm hE hF hf (X x) (Y x) hB (hY x hx)) (hb x hx))).trans ?_)
  simp only [mul_add, sum_add_distrib, mul_left_comm (β _) (2*(I.r * B)), ← mul_sum]
  have hi := I.pos
  have hj := J.pos
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*(I.r*B)),
    mul_nonneg (sub_nonneg.mpr I.small) (show 0 ≤ B*ε*(Fintype.card V * J.r) by positivity)]

end WedgeWalk
end
end Twenty
end
