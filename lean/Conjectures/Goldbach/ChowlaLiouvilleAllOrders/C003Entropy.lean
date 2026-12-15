import Mathlib

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Entropy.Pinsker
/-! # Pinsker's inequality for finite distributions

We prove the sharp constant by a scalar quadratic lower bound on the
Kullback–Leibler integrand, followed by a single Cauchy–Schwarz inequality.
The convention at zero mass is literal multiplication by zero.
-/

noncomputable section
noncomputable section
open Finset Real

namespace Chowla.Entropy

/-- Relative entropy for finite distributions, used under absolute continuity. -/
def kl {M : Type*} [Fintype M] (u v : M → ℝ) : ℝ :=
  ∑ m, u m * (log (u m) - log (v m))

/-- Corrected summand. Its sum agrees with relative entropy for equal total masses. -/
def klTerm (x y : ℝ) : ℝ := x * (log x - log y) - x + y

private lemma mul_log_lower {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) ≤ (x + 1) * log x := by
  have h := Real.le_log_one_add_of_nonneg (sub_nonneg.mpr hx)
  rw [show 1 + (x - 1) = x by ring, show x - 1 + 2 = x + 1 by ring,
    div_le_iff₀ (by linarith), mul_comm (log x)] at h
  exact h

private lemma mul_log_upper {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    (x + 1) * log x ≤ 2 * (x - 1) := by
  have h := mul_log_lower (one_le_inv₀ hx |>.mpr hx')
  rw [log_inv] at h
  field_simp at h
  linarith

private def rem (x : ℝ) : ℝ :=
  2 * (x + 2) * (x * log x - x + 1) - 3 * (x - 1) ^ 2

private def slope (x : ℝ) : ℝ :=
  4 * ((x + 1) * log x - 2 * (x - 1))

private lemma hasDerivAt_rem {x : ℝ} (hx : 0 < x) : HasDerivAt rem (slope x) x := by
  have h1 := ((hasDerivAt_id' x).add_const 2).const_mul 2
  have h2 := ((Real.hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id' x)).add_const 1
  have h3 := (((hasDerivAt_id' x).sub_const 1).pow 2).const_mul 3
  unfold rem slope
  convert (h1.mul h2).sub h3 using 1
  simp only [Pi.sub_apply]
  ring

private lemma rem_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ rem x := by
  have hone : rem 1 = 0 := by norm_num [rem]
  rw [← hone]
  rcases le_total x 1 with h | h
  · have hD : ∀ t ∈ Set.Icc x 1, 0 < t := fun t ht => hx.trans_le ht.1
    have hm : AntitoneOn rem (Set.Icc x 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := slope) (convex_Icc x 1)
        (fun t ht => (hasDerivAt_rem (hD t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hasDerivAt_rem (hD t (interior_subset ht))).hasDerivWithinAt) ?_
      intro t ht
      have ht' : t ∈ Set.Icc x 1 := interior_subset ht
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr
        (mul_log_upper (hD t ht') ht'.2))
    exact hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
  · have hD : ∀ t ∈ Set.Icc 1 x, 0 < t := fun t ht => zero_lt_one.trans_le ht.1
    have hm : MonotoneOn rem (Set.Icc 1 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope) (convex_Icc 1 x)
        (fun t ht => (hasDerivAt_rem (hD t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hasDerivAt_rem (hD t (interior_subset ht))).hasDerivWithinAt) ?_
      intro t ht
      have ht' : t ∈ Set.Icc 1 x := interior_subset ht
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (mul_log_lower ht'.1))
    exact hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h

/-- The scalar inequality giving the constant two in Pinsker's inequality. -/
lemma sq_sub_le_klTerm {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) :
    (x - y)^2 ≤ (2 / 3 * (x + 2*y)) * klTerm x y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [klTerm, zero_mul, sub_zero, zero_add]
    nlinarith [sq_nonneg y]
  have hy' := hs hx
  have h := rem_nonneg (div_pos hx hy')
  unfold rem at h
  rw [log_div hx.ne' hy'.ne'] at h
  field_simp at h
  unfold klTerm
  linarith

lemma klTerm_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) : 0 ≤ klTerm x y := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa [klTerm] using hy
  exact nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans (sq_sub_le_klTerm hx.le hy hs)) (by positivity)

variable {M : Type*} [Fintype M] {u v f : M → ℝ}

lemma sum_klTerm_eq_kl (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1) :
    ∑ i, klTerm (u i) (v i) = kl u v := by
  simp only [klTerm, kl, sum_add_distrib, sum_sub_distrib, hu, hv, sub_add_cancel]

lemma kl_nonneg (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1)
    (hs : ∀ i, 0 < u i → 0 < v i) : 0 ≤ kl u v := by
  rw [← sum_klTerm_eq_kl hu1 hv1]
  exact sum_nonneg fun i _ => klTerm_nonneg (hu i) (hv i) (hs i)

/-- Pinsker's inequality with the unhalved sum of absolute differences. -/
lemma pinsker (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1)
    (hs : ∀ i, 0 < u i → 0 < v i) :
    (∑ i, |u i - v i|)^2 ≤ 2 * kl u v := by
  have he : (∑ i, 2 / 3 * (u i + 2 * v i)) = 2 := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum, hu1, hv1]
    norm_num
  rw [← sum_klTerm_eq_kl hu1 hv1]
  calc
    _ ≤ (∑ i, 2 / 3 * (u i + 2 * v i)) * ∑ i, klTerm (u i) (v i) := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun i _ => mul_nonneg (by norm_num) (add_nonneg (hu i)
          (mul_nonneg (by norm_num) (hv i))))
        (fun i _ => klTerm_nonneg (hu i) (hv i) (hs i)) ?_
      intro i _
      rw [sq_abs]
      exact sq_sub_le_klTerm (hu i) (hv i) (hs i)
    _ = _ := by rw [he]

/-- Pinsker's inequality applied to a bounded real observable. -/
lemma pinsker_test (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1)
    (hs : ∀ i, 0 < u i → 0 < v i) (hf : ∀ i, |f i| ≤ 1) :
    ((∑ i, u i * f i) - ∑ i, v i * f i)^2 ≤ 2 * kl u v := by
  refine le_trans ?_ (pinsker hu hv hu1 hv1 hs)
  rw [← sum_sub_distrib, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans ?_) 2
  exact sum_le_sum fun i _ => by
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf i)

end Chowla.Entropy
end
end

-- Chowla.Entropy.Finite
/-! # Conditional expectation and entropy on a finite weighted space

The weights need not sum to one. Conditional means on a null fibre are zero.
Entropies use natural logarithms and are integrated against the original weights.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy

variable {Ω R R' M : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq R']
  [Fintype M] [DecidableEq M]

/-- The fibre of an observation through a given point. -/
def fiber (G : Ω → R) (x : Ω) : Finset Ω := univ.filter (fun i => G i = G x)

/-- Mass of the fibre through a point. -/
def mass (p : Ω → ℝ) (G : Ω → R) (x : Ω) : ℝ := ∑ i ∈ fiber G x, p i

/-- Mean given an observation, with default value zero. -/
def cond (p : Ω → ℝ) (G : Ω → R) (a : Ω → ℝ) (x : Ω) : ℝ :=
  (∑ i ∈ fiber G x, p i * a i) / mass p G x

/-- Conditional probability of a single letter. -/
def prob (p : Ω → ℝ) (G : Ω → R) (A : Ω → M) (x : Ω) (m : M) : ℝ :=
  cond p G (fun i => if A i = m then 1 else 0) x

/-- Conditional Shannon entropy in nats, multiplied by the total mass. -/
def ent (p : Ω → ℝ) (G : Ω → R) (A : Ω → M) : ℝ :=
  ∑ i, p i * (-Real.log (prob p G A i (A i)))

variable {p a z : Ω → ℝ} {G : Ω → R} {G' : Ω → R'} {A : Ω → M} {x y : Ω}

@[simp]
lemma mem_fiber : x ∈ fiber G y ↔ G x = G y := by simp [fiber]

lemma mass_nonneg (hp : ∀ i, 0 ≤ p i) (x : Ω) : 0 ≤ mass p G x :=
  sum_nonneg fun i _ => hp i

lemma mass_pos (hp : ∀ i, 0 ≤ p i) (hx : 0 < p x) : 0 < mass p G x :=
  sum_pos' (fun i _ => hp i) ⟨x, by simp, hx⟩

lemma mass_eq_of_eq (h : G x = G y) : mass p G x = mass p G y := by
  simp [mass, fiber, h]

lemma cond_eq_of_eq (h : G x = G y) : cond p G a x = cond p G a y := by
  simp [cond, mass, fiber, h]

omit [Fintype M] in
lemma prob_eq_of_eq (h : G x = G y) : prob p G A x = prob p G A y := by
  funext m
  exact cond_eq_of_eq h

lemma cond_abs_le_one (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, |a i| ≤ 1) (x : Ω) :
    |cond p G a x| ≤ 1 := by
  unfold cond
  rw [abs_div, abs_of_nonneg (mass_nonneg hp x)]
  rcases (mass_nonneg (G := G) hp x).eq_or_lt with h | h
  · simp [← h]
  rw [div_le_iff₀ h, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hp i)]
  exact mul_le_of_le_one_right (hp i) (ha i)

/-- Conditional expectation preserves pairings with functions of the observation. -/
lemma sum_mul_cond (hp : ∀ i, 0 ≤ p i) (hz : ∀ i j, G i = G j → z i = z j) :
    (∑ i, p i * a i * z i) = ∑ i, p i * cond p G a i * z i := by
  classical
  calc
    _ = ∑ i, ∑ j ∈ fiber G i, p j * (p i * a i * z i / mass p G i) := by
      apply sum_congr rfl
      intro i _
      rw [← sum_mul, ← show mass p G i = ∑ j ∈ fiber G i, p j from rfl]
      rcases (hp i).eq_or_lt with hi | hi
      · simp [← hi]
      exact (mul_div_cancel₀ _ (mass_pos (G := G) hp hi).ne').symm
    _ = ∑ j, ∑ i ∈ fiber G j, p j * (p i * a i * z j / mass p G j) := by
      simp only [fiber, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      by_cases h : G i = G j
      · simp [h, hz i j h, mass_eq_of_eq (p := p) h]
      · simp [h, Ne.symm h]
    _ = _ := by
      apply sum_congr rfl
      intro j _
      simp only [cond, ← mul_sum, div_eq_mul_inv, ← sum_mul]
      ring

omit [Fintype M] in
lemma prob_nonneg (hp : ∀ i, 0 ≤ p i) (x : Ω) (m : M) :
    0 ≤ prob p G A x m := by
  apply div_nonneg _ (mass_nonneg hp x)
  exact sum_nonneg fun i _ => mul_nonneg (hp i) (by by_cases h : A i = m <;> simp [h])

omit [Fintype M] in
lemma prob_le_one (hp : ∀ i, 0 ≤ p i) (x : Ω) (m : M) :
    prob p G A x m ≤ 1 := by
  refine (le_abs_self _).trans (cond_abs_le_one hp ?_ x)
  intro i
  split <;> norm_num

/-- Expectation of a function of a letter under its conditional distribution. -/
lemma cond_comp_eq_sum_prob (f : M → ℝ) (x : Ω) :
    cond p G (f ∘ A) x = ∑ m, prob p G A x m * f m := by
  simp only [prob, cond, div_eq_mul_inv, sum_mul]
  rw [sum_comm (s := (univ : Finset M))]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_ite, ite_mul]
  ring

lemma sum_prob_eq_one (hp : ∀ i, 0 ≤ p i) (hx : 0 < p x) :
    ∑ m, prob p G A x m = 1 := by
  have h := cond_comp_eq_sum_prob (G := G) (p := p) (A := A) (fun _ => 1) x
  simp only [cond, Function.comp_apply, mul_one] at h
  rw [← h]
  exact div_self (mass_pos (G := G) hp hx).ne'

omit [Fintype M] in
lemma prob_pos_of_refines (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) (hx : 0 < p x)
    (m : M) (hm : 0 < prob p G' A x m) : 0 < prob p G A x m := by
  unfold prob cond at *
  rw [lt_div_iff₀ (mass_pos hp hx), zero_mul] at hm
  refine div_pos (lt_of_lt_of_le hm ?_) (mass_pos hp hx)
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro i hi
    exact mem_fiber.mpr (href i x (mem_fiber.mp hi))
  · intro i _ _
    exact mul_nonneg (hp i) (by by_cases h : A i = m <;> simp [h])

/-- The rule of total expectation for a function of the letter and the label. -/
lemma sum_mul_prob {F : Ω → M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hF : ∀ i j, G i = G j → F i = F j) :
    (∑ i, p i * F i (A i)) = ∑ i, p i * ∑ m, prob p G A i m * F i m := by
  calc
    _ = ∑ i, ∑ m, p i * (if A i = m then 1 else 0) * F i m := by
      refine sum_congr rfl fun i _ => ?_
      simp [mul_ite, ite_mul]
    _ = ∑ i, ∑ m, p i * prob p G A i m * F i m := by
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      exact sum_mul_cond hp (z := fun i => F i m) (fun i j h => congrFun (hF i j h) m)
    _ = _ := by simp only [mul_sum, mul_assoc]

omit [Fintype M] in
lemma ent_nonneg (hp : ∀ i, 0 ≤ p i) : 0 ≤ ent p G A := by
  refine sum_nonneg fun i _ => mul_nonneg (hp i) (neg_nonneg.mpr ?_)
  exact Real.log_nonpos (prob_nonneg hp _ _) (prob_le_one hp _ _)

lemma ent_eq_sum_prob (hp : ∀ i, 0 ≤ p i) :
    ent p G A = ∑ i, p i * ∑ m, prob p G A i m * (-Real.log (prob p G A i m)) := by
  apply sum_mul_prob (F := fun i m => -Real.log (prob p G A i m)) hp
  intro i j h
  rw [prob_eq_of_eq (p := p) (A := A) h]

lemma ent_le_card (hp : ∀ i, 0 ≤ p i) :
    ent p G A ≤ (∑ i, p i) * Real.log (Fintype.card M) := by
  rw [ent_eq_sum_prob hp, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  refine mul_le_mul_of_nonneg_left ?_ hi.le
  have hc : 0 < (Fintype.card M : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨A i⟩
  have h1 : (∑ _ : M, (Fintype.card M : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have h2 := sum_prob_eq_one (G := G) (A := A) hp hi
  have h := kl_nonneg (prob_nonneg hp i) (fun _ : M => (inv_pos.mpr hc).le)
    h2 h1 (fun _ _ => inv_pos.mpr hc)
  simp only [kl, Real.log_inv, mul_sub, sum_sub_distrib, ← sum_mul, h2, one_mul] at h
  simp only [mul_neg, sum_neg_distrib]
  linarith

/-- The loss of conditional entropy under a refinement is the integrated
relative entropy of the refined law against the former law. -/
lemma ent_sub_eq_sum_kl (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) :
    ent p G A - ent p G' A = ∑ i, p i * kl (prob p G' A i) (prob p G A i) := by
  let F := fun i m => Real.log (prob p G' A i m) - Real.log (prob p G A i m)
  have hF : ∀ i j, G' i = G' j → F i = F j := by
    intro i j h
    unfold F
    rw [prob_eq_of_eq (p := p) (A := A) h,
      prob_eq_of_eq (p := p) (A := A) (href i j h)]
  refine Eq.trans ?_ (sum_mul_prob (A := A) hp hF)
  unfold ent
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma ent_le_of_refines (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) : ent p G' A ≤ ent p G A := by
  rw [← sub_nonneg, ent_sub_eq_sum_kl hp href]
  refine sum_nonneg fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  exact mul_nonneg hi.le (kl_nonneg (prob_nonneg hp i) (prob_nonneg hp i)
    (sum_prob_eq_one hp hi) (sum_prob_eq_one hp hi) (prob_pos_of_refines hp href hi))

/-- Conditional Pinsker bound for a bounded function of a finite message.
The partition may be refined by arbitrary additional information. -/
lemma cond_sq_le_ent_sub {f : M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) (hf : ∀ m, |f m| ≤ 1) :
    (∑ i, p i * (cond p G' (f ∘ A) i - cond p G (f ∘ A) i)^2) ≤
      2 * (ent p G A - ent p G' A) := by
  rw [ent_sub_eq_sum_kl hp href, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  rw [mul_left_comm 2, cond_comp_eq_sum_prob, cond_comp_eq_sum_prob]
  exact mul_le_mul_of_nonneg_left
    (pinsker_test (prob_nonneg hp i) (prob_nonneg hp i) (sum_prob_eq_one hp hi)
      (sum_prob_eq_one hp hi) (prob_pos_of_refines hp href hi) hf) hi.le

end Chowla.Entropy
end
end

-- Chowla.Entropy.Information
/-! # Finite conditional mutual information

Observations need only have decidable equality for the entropy identities.
For bounds involving a sum over the full alphabet we additionally use
a finite alphabet. The sampling weights may have arbitrary total mass.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy

variable {Ω R S M N : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq S]
    [DecidableEq M] [DecidableEq N]

/-- Joint observation of two variables. -/
def joint (A : Ω → M) (B : Ω → N) : Ω → M × N := fun x => (A x, B x)

/-- Unconditional entropy in nats, multiplied by the total mass. -/
def entropy (p : Ω → ℝ) (A : Ω → M) : ℝ := ent p (fun _ => ()) A

/-- Conditional mutual information as the entropy drop after observation. -/
def cmi (p : Ω → ℝ) (G : Ω → R) (A : Ω → M) (B : Ω → N) : ℝ :=
  ent p G A - ent p (joint G B) A

variable {p : Ω → ℝ} {G : Ω → R} {G' : Ω → S} {A : Ω → M} {B : Ω → N}
  {x : Ω}

omit [Fintype Ω] [DecidableEq M] [DecidableEq N] in
@[simp]
lemma joint_eq_iff {i j : Ω} :
    joint A B i = joint A B j ↔ A i = A j ∧ B i = B j := Prod.mk.injEq .. |>.to_iff

lemma mass_congr (h : ∀ i j, G i = G j ↔ G' i = G' j) (x : Ω) :
    mass p G x = mass p G' x := by
  unfold mass
  have he : fiber G x = fiber G' x := by
    ext i
    simp [h i x]
  rw [he]

lemma prob_hit (p : Ω → ℝ) (G : Ω → R) (A : Ω → M) (x : Ω) :
    prob p G A x (A x) = mass p (joint G A) x / mass p G x := by
  unfold prob cond
  congr 1
  simp only [mass, fiber, sum_filter, joint_eq_iff]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : G i = G x <;> simp [h]

lemma prob_hit_pos (hp : ∀ i, 0 ≤ p i) (hx : 0 < p x) :
    0 < prob p G A x (A x) := by
  rw [prob_hit]
  exact div_pos (mass_pos hp hx) (mass_pos hp hx)

lemma ent_congr_partition (h : ∀ i j, G i = G j ↔ G' i = G' j) :
    ent p G A = ent p G' A := by
  apply sum_congr rfl
  intro i _
  have h' : ∀ i j, joint G A i = joint G A j ↔ joint G' A i = joint G' A j :=
    fun i j => by simp only [joint_eq_iff, h i j]
  rw [prob_hit, prob_hit, mass_congr h' i, mass_congr h i]

lemma ent_congr_letter (h : ∀ i j, A i = A j ↔ B i = B j) :
    ent p G A = ent p G B := by
  apply sum_congr rfl
  intro i _
  have h' : ∀ i j, joint G A i = joint G A j ↔ joint G B i = joint G B j :=
    fun i j => by simp only [joint_eq_iff, h i j]
  rw [prob_hit, prob_hit, mass_congr h' i]

lemma entropy_congr (h : ∀ i j, A i = A j ↔ B i = B j) :
    entropy p A = entropy p B := ent_congr_letter h

lemma ent_eq_sum_log_mass (hp : ∀ i, 0 ≤ p i) :
    ent p G A =
      ∑ i, p i * (Real.log (mass p G i) - Real.log (mass p (joint G A) i)) := by
  apply sum_congr rfl
  intro i _
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  rw [prob_hit, Real.log_div (mass_pos hp hi).ne' (mass_pos hp hi).ne', neg_sub]

@[simp]
lemma ent_const (hp : ∀ i, 0 ≤ p i) (m : M) : ent p G (fun _ => m) = 0 := by
  rw [ent_eq_sum_log_mass hp]
  exact sum_eq_zero fun i _ => by
    rw [mass_congr (G := joint G (fun _ => m)) (G' := G) (fun i j => by simp) i]
    simp

/-- Chain rule for an arbitrary conditioning partition. -/
lemma ent_joint (hp : ∀ i, 0 ≤ p i) :
    ent p G (joint A B) = ent p G A + ent p (joint G A) B := by
  rw [ent_eq_sum_log_mass hp, ent_eq_sum_log_mass hp, ent_eq_sum_log_mass hp,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mass_congr (G := joint G (joint A B)) (G' := joint (joint G A) B)
    (fun i j => by simp [and_assoc]) i]
  ring

lemma entropy_joint (hp : ∀ i, 0 ≤ p i) :
    entropy p (joint A B) = entropy p A + ent p A B := by
  unfold entropy
  rw [ent_joint hp, ent_congr_partition (G := joint (fun _ => ()) A) (G' := A)
    (fun i j => by simp)]

lemma cmi_eq_ent_add_sub (hp : ∀ i, 0 ≤ p i) :
    cmi p G A B = ent p G A + ent p G B - ent p G (joint A B) := by
  rw [ent_congr_letter (A := joint A B) (B := joint B A) (fun i j => by simp [and_comm]),
    ent_joint hp]
  unfold cmi
  ring

lemma cmi_comm (hp : ∀ i, 0 ≤ p i) :
    cmi p G A B = cmi p G B A := by
  rw [cmi_eq_ent_add_sub hp, ent_joint hp]
  unfold cmi
  ring

lemma entropy_nonneg (hp : ∀ i, 0 ≤ p i) : 0 ≤ entropy p A := ent_nonneg hp

lemma cmi_le_ent (hp : ∀ i, 0 ≤ p i) : cmi p G A B ≤ ent p G A :=
  sub_le_self _ (ent_nonneg hp)

lemma prob_mono {m : M} {n : N} (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, A i = m → B i = n) :
    prob p G A x m ≤ prob p G B x n := by
  unfold prob cond
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (mass_nonneg hp x)
  refine mul_le_mul_of_nonneg_left ?_ (hp i)
  by_cases hi : A i = m
  · simp [hi, h i hi]
  by_cases hj : B i = n <;> simp [hi, hj]

/-- The product of two finite laws. -/
def productLaw (u : M → ℝ) (v : N → ℝ) (mn : M × N) : ℝ := u mn.1 * v mn.2

lemma prob_joint_support (hp : ∀ i, 0 ≤ p i) (mn : M × N)
    (h : 0 < prob p G (joint A B) x mn) :
    0 < productLaw (prob p G A x) (prob p G B x) mn := by
  refine mul_pos (h.trans_le (prob_mono hp ?_)) (h.trans_le (prob_mono hp ?_))
  · exact fun i hi => congrArg Prod.fst hi
  · exact fun i hi => congrArg Prod.snd hi

section Finite

variable [Fintype M]

lemma ent_le_entropy (hp : ∀ i, 0 ≤ p i) : ent p G A ≤ entropy p A :=
  ent_le_of_refines hp fun _ _ _ => rfl

lemma cmi_nonneg (hp : ∀ i, 0 ≤ p i) : 0 ≤ cmi p G A B :=
  sub_nonneg.mpr (ent_le_of_refines hp fun _ _ h => (joint_eq_iff.mp h).1)

variable [Fintype N]

omit [Fintype M] in
lemma ent_joint_le (hp : ∀ i, 0 ≤ p i) :
    ent p G (joint A B) ≤ ent p G A + ent p G B := by
  rw [ent_joint hp]
  exact add_le_add le_rfl (ent_le_of_refines hp fun _ _ h => (joint_eq_iff.mp h).1)

omit [DecidableEq M] [DecidableEq N] in
lemma sum_productLaw {u : M → ℝ} {v : N → ℝ} (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1) :
    ∑ mn, productLaw u v mn = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [productLaw, ← mul_sum, hv, mul_one, hu]

/-- The conditional relative entropy of the joint law against the product law. -/
lemma cmi_eq_sum_kl (hp : ∀ i, 0 ≤ p i) :
    cmi p G A B = ∑ i, p i * kl (prob p G (joint A B) i)
      (productLaw (prob p G A i) (prob p G B i)) := by
  let F := fun i mn => Real.log (prob p G (joint A B) i mn) -
    Real.log (productLaw (prob p G A i) (prob p G B i) mn)
  have hF : ∀ i j, G i = G j → F i = F j := by
    intro i j h
    unfold F
    rw [prob_eq_of_eq (p := p) (A := joint A B) h,
      prob_eq_of_eq (p := p) (A := A) h, prob_eq_of_eq (p := p) (A := B) h]
  refine Eq.trans ?_ (sum_mul_prob (A := joint A B) hp hF)
  rw [cmi_eq_ent_add_sub hp]
  unfold ent
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  simp only [productLaw, joint]
  rw [Real.log_mul (prob_hit_pos hp hi).ne' (prob_hit_pos hp hi).ne']
  ring

/-- The expected squared distance to conditional independence is controlled by
twice the conditional mutual information, using the unhalved ℓ¹ distance. -/
lemma conditional_pinsker (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * (∑ mn, |prob p G (joint A B) i mn -
      productLaw (prob p G A i) (prob p G B i) mn|)^2) ≤ 2 * cmi p G A B := by
  rw [cmi_eq_sum_kl hp, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left
    (pinsker (prob_nonneg hp i)
      (fun mn => mul_nonneg (prob_nonneg hp i mn.1) (prob_nonneg hp i mn.2))
      (sum_prob_eq_one hp hi)
      (sum_productLaw (sum_prob_eq_one hp hi) (sum_prob_eq_one hp hi))
      (prob_joint_support hp)) hi.le

end Finite
end Chowla.Entropy
end
end

-- Chowla.Entropy.Label
/-! # A common label chosen before the test word

This is the variational information estimate in Appendix A.4. We minimize over
a fixed finite alphabet which can encode every partition of the sample space
by its fibres. Consequently the same minimizer works for every later test.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy

variable {Ω R S I : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq S]
  [Fintype I] {M : I → Type*} [∀ i, DecidableEq (M i)]

/-- A finite alphabet large enough to encode every partition of Ω. -/
abbrev Label (Ω : Type*) := Ω → Bool

/-- Encode a partition by the indicator functions of its fibres. -/
def encode (G : Ω → R) (x : Ω) : Label Ω := fun y => decide (G y = G x)

omit [Fintype Ω] in
@[simp]
lemma encode_eq_iff {G : Ω → R} {x y : Ω} : encode G x = encode G y ↔ G x = G y := by
  constructor
  · intro h
    have hx := congrFun h x
    simpa [encode] using hx
  · intro h
    unfold encode
    simp [h]

/-- Residual uncertainty in the labels, penalized by the entropy revealed. -/
def labelPotential (p : Ω → ℝ) (Y : ∀ i, Ω → M i) (w : I → ℝ) (θ : ℝ) (G : Ω → R) : ℝ :=
  (∑ i, w i * ent p G (Y i)) + θ * entropy p G

/-- Global minimality among encodings. The next lemma removes the restriction
on the alphabet of the comparison label. -/
def IsMinLabel (p : Ω → ℝ) (Y : ∀ i, Ω → M i) (w : I → ℝ) (θ : ℝ) (G : Ω → R) : Prop :=
  ∀ H : Ω → Label Ω, labelPotential p Y w θ G ≤ labelPotential p Y w θ H

variable {p : Ω → ℝ} {Y : ∀ i, Ω → M i} {w : I → ℝ} {θ D : ℝ} {G : Ω → R}

/-- Existence does not require a bound on the number of possible test words. -/
theorem exists_minLabel (p : Ω → ℝ) (Y : ∀ i, Ω → M i) (w : I → ℝ) (θ : ℝ) :
    ∃ G : Ω → Label Ω, IsMinLabel p Y w θ G := by
  classical
  obtain ⟨G, _, hG⟩ := Finset.exists_min_image (univ : Finset (Ω → Label Ω))
    (labelPotential p Y w θ) univ_nonempty
  exact ⟨G, fun H => hG H (mem_univ _)⟩

lemma IsMinLabel.le (hG : IsMinLabel p Y w θ G) (H : Ω → S) :
    labelPotential p Y w θ G ≤ labelPotential p Y w θ H := by
  refine (hG (encode H)).trans_eq ?_
  unfold labelPotential
  rw [entropy_congr (A := encode H) (B := H) (fun _ _ => encode_eq_iff)]
  congr 1
  exact sum_congr rfl fun i _ => congrArg (w i * ·)
    (ent_congr_partition (G := encode H) (G' := H) (fun _ _ => encode_eq_iff))

lemma IsMinLabel.entropy_bound (hG : IsMinLabel p Y w θ G) (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hY : ∀ i, entropy p (Y i) ≤ D) :
    θ * entropy p G ≤ D := by
  have h := hG.le (fun _ => ())
  have h0 : entropy p (fun _ => ()) = 0 := ent_const hp ()
  unfold labelPotential at h
  rw [h0, mul_zero, add_zero] at h
  refine (le_add_of_nonneg_left (sum_nonneg fun i _ =>
    mul_nonneg (hw i) (ent_nonneg hp))).trans (h.trans ?_)
  calc
    _ ≤ ∑ i, w i * D := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hY i) (hw i)
    _ = D := by rw [← sum_mul, hw1, one_mul]

/-- The same label controls the information gained by every extra test. -/
lemma IsMinLabel.cmi_bound (hG : IsMinLabel p Y w θ G) (hp : ∀ x, 0 ≤ p x)
    (Z : Ω → S) :
    ∑ i, w i * cmi p G (Y i) Z ≤ θ * ent p G Z := by
  have h := hG.le (joint G Z)
  unfold labelPotential at h
  rw [entropy_joint hp, mul_add] at h
  simp only [cmi, mul_sub, sum_sub_distrib]
  linarith

/-- Off-diagonal terms may subsequently be dropped by nonnegativity. -/
lemma IsMinLabel.pair_bound [∀ i, Fintype (M i)]
    (hG : IsMinLabel p Y w θ G) (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hθ : 0 ≤ θ)
    (hY : ∀ i, entropy p (Y i) ≤ D) :
    (∑ j, w j * ∑ i, w i * cmi p G (Y i) (Y j)) ≤ θ * D := by
  calc
    _ ≤ ∑ j, w j * (θ * D) := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
      exact (hG.cmi_bound hp (Y j)).trans (mul_le_mul_of_nonneg_left
        ((ent_le_entropy hp).trans (hY j)) hθ)
    _ = _ := by rw [← sum_mul, hw1, one_mul]

/-- Squared ℓ¹ cost of replacing each actual pair of messages by conditional
independent samples. The statement is uniform over later test alphabets. -/
lemma IsMinLabel.pinsker_bound [∀ i, Fintype (M i)] [Fintype S]
    (hG : IsMinLabel p Y w θ G) (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ i, 0 ≤ w i) (hθ : 0 ≤ θ)
    {Z : Ω → S} (hZ : ent p G Z ≤ D) :
    (∑ i, w i * ∑ x, p x * (∑ mz, |prob p G (joint (Y i) Z) x mz -
      productLaw (prob p G (Y i) x) (prob p G Z x) mz|)^2) ≤ 2 * (θ * D) := by
  calc
    _ ≤ ∑ i, w i * (2 * cmi p G (Y i) Z) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (conditional_pinsker hp) (hw i)
    _ = 2 * ∑ i, w i * cmi p G (Y i) Z := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((hG.cmi_bound hp Z).trans (mul_le_mul_of_nonneg_left hZ hθ)) (by norm_num)

end Chowla.Entropy
end
end

-- Chowla.Entropy.Deficit
/-! # Entropy deficits for many residue coordinates

The sum of the individual conditional deficits from uniformity is at most
the deficit of the initial joint law plus the entropy of the revealed label.
This applies to dependent residue alphabets of different sizes.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy

variable {Ω R S : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq S]
  {p : Ω → ℝ} {G : Ω → R} {A : Ω → S}

/-- Mass of an atom under a possibly unnormalized distribution. -/
def atom (p : Ω → ℝ) (A : Ω → S) (s : S) : ℝ :=
  ∑ x, if A x = s then p x else 0

lemma prob_unit_eq_atom (hp1 : ∑ x, p x = 1) (x : Ω) (s : S) :
    prob p (fun _ => ()) A x s = atom p A s := by
  simp [prob, cond, mass, fiber, hp1, atom, mul_ite]

section Single
variable [Fintype S]

/-- Deficit of conditional entropy from the uniform upper bound. -/
def deficit (p : Ω → ℝ) (G : Ω → R) (A : Ω → S) : ℝ :=
  (∑ i, p i) * Real.log (Fintype.card S) - ent p G A

/-- The uniform mass function. -/
def uniformLaw (S : Type*) [Fintype S] (_ : S) : ℝ := (Fintype.card S : ℝ)⁻¹

lemma deficit_nonneg (hp : ∀ i, 0 ≤ p i) : 0 ≤ deficit p G A :=
  sub_nonneg.mpr (ent_le_card hp)

lemma deficit_eq_sum_kl (hp : ∀ i, 0 ≤ p i) :
    deficit p G A = ∑ i, p i * kl (prob p G A i) (uniformLaw S) := by
  unfold deficit
  rw [ent_eq_sum_prob hp, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  have h := sum_prob_eq_one (A := A) (G := G) hp hi
  simp only [kl, uniformLaw, Real.log_inv, mul_sub, sum_sub_distrib, mul_neg, sum_neg_distrib,
    ← sum_mul, h, one_mul]
  ring

lemma uniform_pinsker (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * (∑ s, |prob p G A i s - uniformLaw S s|)^2) ≤ 2 * deficit p G A := by
  rw [deficit_eq_sum_kl hp, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  have hc : 0 < (Fintype.card S : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨A i⟩
  have hu : (∑ s, uniformLaw S s) = 1 := by
    simp only [uniformLaw, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left
    (pinsker (prob_nonneg hp i) (fun _ => (inv_pos.mpr hc).le)
      (sum_prob_eq_one hp hi) hu (fun _ _ => inv_pos.mpr hc)) hi.le

lemma deficit_le_log (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {c : ℝ}
    (hc : ∀ s, atom p A s ≤ c / Fintype.card S) :
    deficit p (fun _ => ()) A ≤ Real.log c := by
  unfold deficit ent
  rw [sum_mul, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i, p i * Real.log c := by
      refine sum_le_sum fun i _ => ?_
      rcases (hp i).eq_or_lt with hi | hi
      · simp [← hi]
      have hcard : 0 < (Fintype.card S : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨A i⟩
      have hpos := prob_hit_pos (G := fun _ => ()) (A := A) hp hi
      rw [← mul_sub, sub_neg_eq_add, ← Real.log_mul hcard.ne' hpos.ne']
      apply mul_le_mul_of_nonneg_left _ hi.le
      apply Real.log_le_log (mul_pos hcard hpos)
      rw [prob_unit_eq_atom hp1, mul_comm]
      exact (le_div_iff₀ hcard).mp (hc (A i))
    _ = _ := by rw [← sum_mul, hp1, one_mul]

omit [Fintype S] in
lemma entropy_sub_ent_le (hp : ∀ i, 0 ≤ p i) :
    entropy p A - ent p G A ≤ entropy p G := by
  have he := entropy_congr (p := p) (A := joint A G) (B := joint G A)
    (fun i j => by simp [and_comm])
  rw [entropy_joint hp, entropy_joint hp] at he
  linarith [ent_nonneg (G := A) (A := G) hp]

lemma deficit_le_add_entropy (hp : ∀ i, 0 ≤ p i) :
    deficit p G A ≤ deficit p (fun _ => ()) A + entropy p G := by
  unfold deficit
  have h := entropy_sub_ent_le (G := G) (A := A) hp
  unfold entropy at *
  linarith

end Single

section Tuple

variable {I : Type*} [Fintype I] [DecidableEq I] {B : I → Type*}
  [∀ i, DecidableEq (B i)] {X : ∀ i, Ω → B i}

/-- Retain a subset of a family of observations. -/
def restrictLabel (X : ∀ i, Ω → B i) (s : Finset I) (x : Ω) : ∀ i, Option (B i) :=
  fun i => if i ∈ s then some (X i x) else none

omit [Fintype Ω] [Fintype I] [∀ i, DecidableEq (B i)] in
lemma restrictLabel_eq_iff {s : Finset I} {x y : Ω} :
    restrictLabel X s x = restrictLabel X s y ↔ ∀ i ∈ s, X i x = X i y := by
  constructor
  · intro h i hi
    simpa [restrictLabel, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ s
    · simp [restrictLabel, hi, h i hi]
    · simp [restrictLabel, hi]

variable [∀ i, Fintype (B i)]

lemma ent_restrictLabel_le (hp : ∀ i, 0 ≤ p i) (s : Finset I) :
    ent p G (restrictLabel X s) ≤ ∑ i ∈ s, ent p G (X i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, ent_congr_letter (A := restrictLabel X ∅) (B := fun _ => ())
      (fun i j => by simp [restrictLabel_eq_iff]), ent_const hp]
  | @insert i s hi ih =>
    have he : ∀ x y, restrictLabel X (insert i s) x = restrictLabel X (insert i s) y ↔
        joint (X i) (restrictLabel X s) x = joint (X i) (restrictLabel X s) y := by
      intro x y
      simp [restrictLabel_eq_iff]
    rw [sum_insert hi, ent_congr_letter he]
    exact (ent_joint_le hp).trans (add_le_add le_rfl ih)

/-- Conditional subadditivity for a family with varying alphabets. -/
lemma ent_tuple_le (hp : ∀ i, 0 ≤ p i) :
    ent p G (fun x i => X i x) ≤ ∑ i, ent p G (X i) := by
  rw [ent_congr_letter (A := fun x i => X i x) (B := restrictLabel X univ)
    (fun x y => by simp [restrictLabel, funext_iff])]
  exact ent_restrictLabel_le hp univ

lemma sum_deficit_le (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    (∑ i, deficit p G (X i)) ≤ deficit p G (fun x i => X i x) := by
  have hex : Nonempty Ω := by
    by_contra! h
    simp [sum_of_isEmpty] at hp1
  obtain ⟨x⟩ := hex
  have hc : ∀ i ∈ (univ : Finset I), (Fintype.card (B i) : ℝ) ≠ 0 := by
    intro i _
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨X i x⟩).ne'
  unfold deficit
  rw [sum_sub_distrib, ← mul_sum, Fintype.card_pi, Nat.cast_prod, Real.log_prod hc]
  exact sub_le_sub_left (ent_tuple_le hp) _

/-- Sum of the marginal entropy deficits after revealing a label.
Only an upper bound on the density of the original joint law is needed. -/
lemma sum_deficit_le_log_add (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {c : ℝ}
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ c / Fintype.card (∀ i, B i)) :
    (∑ i, deficit p G (X i)) ≤ Real.log c + entropy p G :=
  (sum_deficit_le hp hp1).trans ((deficit_le_add_entropy hp).trans
    (add_le_add (deficit_le_log hp hp1 hc) le_rfl))

variable {M : I → Type*} [∀ i, DecidableEq (M i)]
  {Y : ∀ i, Ω → M i} {w : I → ℝ} {θ D C c : ℝ}

/-- The weighted residue estimate for the partition minimizer. -/
lemma IsMinLabel.deficit_bound (hG : IsMinLabel p Y w θ G)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwC : ∀ i, w i ≤ C)
    (hC : 0 ≤ C) (hθ : 0 < θ) (hY : ∀ i, entropy p (Y i) ≤ D)
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ c / Fintype.card (∀ i, B i)) :
    (∑ i, w i * deficit p G (X i)) ≤ C * (Real.log c + D / θ) := by
  have he : entropy p G ≤ D / θ := by
    rw [le_div_iff₀ hθ, mul_comm]
    exact hG.entropy_bound hp hw hw1 hY
  calc
    _ ≤ ∑ i, C * deficit p G (X i) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hwC i) (deficit_nonneg hp)
    _ = C * ∑ i, deficit p G (X i) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_deficit_le_log_add hp hp1 hc).trans (add_le_add le_rfl he)) hC

lemma IsMinLabel.uniform_bound (hG : IsMinLabel p Y w θ G)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwC : ∀ i, w i ≤ C)
    (hC : 0 ≤ C) (hθ : 0 < θ) (hY : ∀ i, entropy p (Y i) ≤ D)
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ c / Fintype.card (∀ i, B i)) :
    (∑ i, w i * ∑ x, p x * (∑ b, |prob p G (X i) x b - uniformLaw (B i) b|)^2) ≤
      2 * (C * (Real.log c + D / θ)) := by
  calc
    _ ≤ ∑ i, w i * (2 * deficit p G (X i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (uniform_pinsker hp) (hw i)
    _ = 2 * ∑ i, w i * deficit p G (X i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hG.deficit_bound hp hp1 hw hw1 hwC hC hθ hY hc) (by norm_num)

end Tuple
end Chowla.Entropy
end
end

-- Chowla.Entropy.Overlap
/-! # Information bounds with large overlap weights

For short intervals the normalized intersection of two prime rows can be
large. Keeping its first moment in Cauchy–Schwarz saves a square root of
the pointwise cap. The scalar estimate used for Pinsker already gives this
weighted comparison, so no separate Hellinger integral is needed.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy

section Cauchy

variable {I : Type*} [Fintype I] {w a b c : I → ℝ}

/-- Weighted Cauchy–Schwarz with no condition on terms of zero weight. -/
lemma weighted_sq_le (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 < w i → 0 ≤ a i)
    (hb : ∀ i, 0 < w i → 0 ≤ b i)
    (hc : ∀ i, 0 < w i → (c i)^2 ≤ a i * b i) :
    (∑ i, w i * c i)^2 ≤ (∑ i, w i * a i) * ∑ i, w i * b i := by
  have h {f : I → ℝ} (hf : ∀ i, 0 < w i → 0 ≤ f i) (i : I) : 0 ≤ w i * f i := by
    rcases (hw i).eq_or_lt with hi | hi
    · simp [← hi]
    exact mul_nonneg hi.le (hf i hi)
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => h ha i) (fun i _ => h hb i) ?_
  intro i _
  rcases (hw i).eq_or_lt with hi | hi
  · simp [← hi]
  rw [mul_pow, mul_mul_mul_comm (w i) (a i), ← sq]
  exact mul_le_mul_of_nonneg_left (hc i hi) (sq_nonneg _)

lemma sq_mean_le_mean_sq (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (c : I → ℝ) :
    (∑ i, w i * c i)^2 ≤ ∑ i, w i * (c i)^2 := by
  simpa only [mul_one, hw1, one_mul] using
    (weighted_sq_le (a := fun _ => 1) (b := fun i => (c i)^2) (c := c)
      hw (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp))

/-- Unhalved ℓ¹ discrepancy of two laws tested with nonnegative weights. -/
def weightedDiff (K u v : I → ℝ) : ℝ := ∑ i, K i * |u i - v i|

/-- First moment of the same weights under the sum of the two laws. -/
def weightedMass (K u v : I → ℝ) : ℝ := ∑ i, K i * (u i + v i)

lemma weightedMass_nonneg {K u v : I → ℝ} (hK : ∀ i, 0 ≤ K i)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) : 0 ≤ weightedMass K u v :=
  sum_nonneg fun i _ => mul_nonneg (hK i) (add_nonneg (hu i) (hv i))

/-- The weighted overlap comparison of Appendix A.4, with arbitrary support
restriction encoded by setting the weight equal to zero off that support. -/
lemma weighted_pinsker {K u v : I → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hK : ∀ i, 0 ≤ K i) (hKL : ∀ i, K i ≤ L)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1)
    (hs : ∀ i, 0 < u i → 0 < v i) :
    (weightedDiff K u v)^2 ≤ weightedMass K u v * (2 * L * kl u v) := by
  rw [← sum_klTerm_eq_kl hu1 hv1, mul_sum]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (hK i) (add_nonneg (hu i) (hv i)))
    (fun i _ => mul_nonneg (mul_nonneg (by norm_num) hL)
      (klTerm_nonneg (hu i) (hv i) (hs i))) ?_
  intro i _
  have h1 : 2 / 3 * (u i + 2*v i) ≤ 2 * (u i + v i) := by
    linarith [hu i, hv i]
  have h2 := (sq_sub_le_klTerm (hu i) (hv i) (hs i)).trans
    (mul_le_mul_of_nonneg_right h1 (klTerm_nonneg (hu i) (hv i) (hs i)))
  rw [mul_pow, sq_abs]
  calc
    _ ≤ (K i * L) * (2 * (u i + v i) * klTerm (u i) (v i)) :=
      mul_le_mul (by rw [sq]; exact mul_le_mul_of_nonneg_left (hKL i) (hK i))
        h2 (sq_nonneg _) (mul_nonneg (hK i) hL)
    _ = _ := by ring

end Cauchy

section Conditional

variable {Ω R M N : Type*} [Fintype Ω] [DecidableEq R]
  [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
  {p : Ω → ℝ} {G : Ω → R} {A : Ω → M} {B : Ω → N}
  {K : Ω → M × N → ℝ} {L : ℝ}

/-- Average discrepancy between a conditional joint law and the product of
its two conditional marginals, allowing the test to depend on the sample. -/
def pairDiff (p : Ω → ℝ) (G : Ω → R) (A : Ω → M) (B : Ω → N) (K : Ω → M × N → ℝ) : ℝ :=
  ∑ x, p x * weightedDiff (K x) (prob p G (joint A B) x)
    (productLaw (prob p G A x) (prob p G B x))

/-- First-moment term accompanying the conditional discrepancy. -/
def pairMass (p : Ω → ℝ) (G : Ω → R) (A : Ω → M) (B : Ω → N) (K : Ω → M × N → ℝ) : ℝ :=
  ∑ x, p x * weightedMass (K x) (prob p G (joint A B) x)
    (productLaw (prob p G A x) (prob p G B x))

lemma pairMass_nonneg (hp : ∀ x, 0 ≤ p x) (hK : ∀ x m, 0 ≤ K x m) :
    0 ≤ pairMass p G A B K := by
  exact sum_nonneg fun x _ => mul_nonneg (hp x)
    (weightedMass_nonneg (hK x) (prob_nonneg hp x)
      (fun m => mul_nonneg (prob_nonneg hp x m.1) (prob_nonneg hp x m.2)))

lemma pairDiff_sq_le (hp : ∀ x, 0 ≤ p x) (hL : 0 ≤ L)
    (hK : ∀ x m, 0 ≤ K x m) (hKL : ∀ x m, K x m ≤ L) :
    (pairDiff p G A B K)^2 ≤ pairMass p G A B K * (2 * L * cmi p G A B) := by
  unfold pairDiff pairMass
  rw [cmi_eq_sum_kl hp, mul_sum (a := 2 * L)]
  simp_rw [mul_left_comm (2 * L) (p _)]
  refine weighted_sq_le hp (fun x _ => weightedMass_nonneg (hK x) (prob_nonneg hp x)
    (fun m => mul_nonneg (prob_nonneg hp x m.1) (prob_nonneg hp x m.2))) ?_ ?_
  · intro x hx
    exact mul_nonneg (mul_nonneg (by norm_num) hL)
      (kl_nonneg (prob_nonneg hp x)
        (fun m => mul_nonneg (prob_nonneg hp x m.1) (prob_nonneg hp x m.2))
        (sum_prob_eq_one hp hx) (sum_productLaw (sum_prob_eq_one hp hx) (sum_prob_eq_one hp hx))
        (prob_joint_support hp))
  · intro x hx
    exact weighted_pinsker hL (hK x) (hKL x) (prob_nonneg hp x)
      (fun m => mul_nonneg (prob_nonneg hp x m.1) (prob_nonneg hp x m.2))
      (sum_prob_eq_one hp hx) (sum_productLaw (sum_prob_eq_one hp hx) (sum_prob_eq_one hp hx))
      (prob_joint_support hp)

end Conditional

section Rows

variable {Ω R I : Type*} [Fintype Ω] [DecidableEq R] [Fintype I]
  {M : I → Type*} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
  {p : Ω → ℝ} {G : Ω → R} {Y : ∀ i, Ω → M i} {w : I → ℝ} {θ D L : ℝ}
  {K : ∀ i j, Ω → M i × M j → ℝ}

/-- Simultaneous weighted comparison of all pairs for one minimizing label.
In applications take the diagonal weights to be zero. -/
lemma IsMinLabel.overlap_bound (hG : IsMinLabel p Y w θ G)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hθ : 0 ≤ θ) (hY : ∀ i, entropy p (Y i) ≤ D) (hL : 0 ≤ L)
    (hK : ∀ i j x m, 0 ≤ K i j x m) (hKL : ∀ i j x m, K i j x m ≤ L) :
    (∑ j, w j * ∑ i, w i * pairDiff p G (Y i) (Y j) (K i j))^2 ≤
      (∑ j, w j * ∑ i, w i * pairMass p G (Y i) (Y j) (K i j)) * (2 * L * (θ * D)) := by
  have hm (j : I) : 0 ≤ ∑ i, w i * pairMass p G (Y i) (Y j) (K i j) :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (pairMass_nonneg hp (hK i j))
  have hc (i j : I) : 0 ≤ 2 * L * cmi p G (Y i) (Y j) :=
    mul_nonneg (mul_nonneg (by norm_num) hL) (cmi_nonneg hp)
  refine le_trans (b := (∑ j, w j * ∑ i, w i * pairMass p G (Y i) (Y j) (K i j)) *
    ∑ j, w j * ∑ i, w i * (2 * L * cmi p G (Y i) (Y j))) ?_ ?_
  · refine weighted_sq_le hw (fun j _ => hm j) (fun j _ => sum_nonneg fun i _ => mul_nonneg (hw i) (hc i j)) ?_
    intro j _
    exact weighted_sq_le hw (fun i _ => pairMass_nonneg hp (hK i j)) (fun i _ => hc i j)
      fun i _ => pairDiff_sq_le hp hL (hK i j) (hKL i j)
  · refine mul_le_mul_of_nonneg_left ?_
      (sum_nonneg fun j _ => mul_nonneg (hw j) (hm j))
    have h := mul_le_mul_of_nonneg_left (hG.pair_bound hp hw hw1 hθ hY)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL)
    simp_rw [mul_sum, mul_left_comm (2 * L) (w _)] at h
    simpa only [mul_sum] using h

end Rows
end Chowla.Entropy
end
end

-- Chowla.Entropy.RowLabel
/-! # Information estimates at the prime-row scale

Here `m` counts the rows, `A` caps the normalized overlap of two distinct
rows, `D` bounds individual message entropies, and `1 + χ` bounds the
density of the initial joint residue law. No lower density bound is needed.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy

/-- The entropy penalty in Appendix A.4. -/
def rowPenalty (m A : ℝ) : ℝ := (Real.sqrt (m * A))⁻¹

/-- The common error parameter in the row estimates. -/
def rowError (m A D χ : ℝ) : ℝ := D * Real.sqrt (A / m) + χ

section Constants

variable {m A D χ C : ℝ}

lemma rowPenalty_pos (hm : 1 ≤ m) (hA : 1 ≤ A) : 0 < rowPenalty m A := by
  unfold rowPenalty
  positivity

lemma sqrt_overlap_eq (hm : 1 ≤ m) (hA : 1 ≤ A) :
    Real.sqrt (m * A) / m = Real.sqrt (A / m) := by
  have hm' : 0 < m := by linarith
  have hA' : 0 < A := by linarith
  rw [Real.sqrt_mul hm'.le, Real.sqrt_div hA'.le, div_eq_div_iff hm'.ne' (by positivity)]
  rw [mul_right_comm, Real.mul_self_sqrt hm'.le, mul_comm]

lemma scaled_rowPenalty_eq (hm : 1 ≤ m) (hA : 1 ≤ A) :
    A * rowPenalty m A = Real.sqrt (A / m) := by
  rw [← sqrt_overlap_eq hm hA, rowPenalty, ← div_eq_mul_inv,
    div_eq_div_iff (by positivity) (by positivity), Real.mul_self_sqrt (by positivity), mul_comm]

lemma scaled_rowPenalty_le (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) :
    A * (rowPenalty m A * D) ≤ rowError m A D χ := by
  rw [← mul_assoc, scaled_rowPenalty_eq hm hA, mul_comm]
  exact le_add_of_nonneg_right hχ

lemma rowPenalty_le (hm : 1 ≤ m) (hA : 1 ≤ A) (hD : 0 ≤ D) (hχ : 0 ≤ χ) :
    rowPenalty m A * D ≤ rowError m A D χ :=
  (le_mul_of_one_le_left (mul_nonneg (rowPenalty_pos hm hA).le hD) hA).trans
    (scaled_rowPenalty_le hm hA hχ)

lemma inv_le_rowError (hm : 1 ≤ m) (hA : 1 ≤ A) (hD : 1 ≤ D) (hχ : 0 ≤ χ) :
    m⁻¹ ≤ rowError m A D χ := by
  have hs : 1 ≤ Real.sqrt (m * A) := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hm hA)
  calc
    _ ≤ Real.sqrt (m * A) / m := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right hs (by linarith)
    _ = Real.sqrt (A / m) := sqrt_overlap_eq hm hA
    _ ≤ D * Real.sqrt (A / m) := le_mul_of_one_le_left (Real.sqrt_nonneg _) hD
    _ ≤ _ := le_add_of_nonneg_right hχ

lemma row_deficit_constant (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hC : 0 ≤ C) :
    C / m * (Real.log (1 + χ) + D / rowPenalty m A) ≤ C * rowError m A D χ := by
  have hm' : 0 < m := by linarith
  have hlog : Real.log (1 + χ) ≤ χ := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + χ by linarith)]
  have hlog' : Real.log (1 + χ) / m ≤ χ :=
    (div_le_iff₀ hm').mpr (hlog.trans (le_mul_of_one_le_right hχ hm))
  rw [rowPenalty, div_inv_eq_mul, rowError, ← sqrt_overlap_eq hm hA]
  calc
    _ = C * (D * (Real.sqrt (m * A) / m) + Real.log (1 + χ) / m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog') hC

end Constants

section Rows

variable {Ω I R : Type*} [Fintype Ω] [Fintype I] [DecidableEq R]
  {M : I → Type*} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
  {p : Ω → ℝ} {G : Ω → R} {Y : ∀ i, Ω → M i} {w : I → ℝ} {m A D χ C : ℝ}

/-- A single partition works for all tests of bounded conditional entropy,
including tests chosen as a function of that partition. -/
lemma IsMinLabel.row_test_bound {S : Type*} [DecidableEq S] [Fintype S]
    (hG : IsMinLabel p Y w (rowPenalty m A) G)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ i, 0 ≤ w i)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hD : 0 ≤ D) (hχ : 0 ≤ χ)
    {Z : Ω → S} (hZ : ent p G Z ≤ D) :
    (∑ i, w i * ∑ x, p x * (∑ mz, |prob p G (joint (Y i) Z) x mz -
      productLaw (prob p G (Y i) x) (prob p G Z x) mz|)^2) ≤ 2 * rowError m A D χ :=
  (hG.pinsker_bound hp hw (rowPenalty_pos hm hA).le hZ).trans
    (mul_le_mul_of_nonneg_left (rowPenalty_le hm hA hD hχ) (by norm_num))

/-- The overlap factor multiplies the information cost only once. -/
lemma IsMinLabel.row_overlap_bound
    (hG : IsMinLabel p Y w (rowPenalty m A) G)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hY : ∀ i, entropy p (Y i) ≤ D)
    {K : ∀ i j, Ω → M i × M j → ℝ}
    (hK : ∀ i j x z, 0 ≤ K i j x z) (hKA : ∀ i j x z, K i j x z ≤ A) :
    (∑ j, w j * ∑ i, w i * pairDiff p G (Y i) (Y j) (K i j))^2 ≤
      (∑ j, w j * ∑ i, w i * pairMass p G (Y i) (Y j) (K i j)) *
        (2 * rowError m A D χ) := by
  refine (hG.overlap_bound hp hw hw1 (rowPenalty_pos hm hA).le hY (by linarith) hK hKA).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun j _ => mul_nonneg (hw j)
    (sum_nonneg fun i _ => mul_nonneg (hw i) (pairMass_nonneg hp (hK i j))))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (scaled_rowPenalty_le hm hA hχ) (by norm_num)

variable [DecidableEq I] {B : I → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {X : ∀ i, Ω → B i}

omit [∀ i, Fintype (M i)] in
lemma IsMinLabel.row_deficit_bound (hG : IsMinLabel p Y w (rowPenalty m A) G)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwC : ∀ i, w i ≤ C / m)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hC : 0 ≤ C)
    (hY : ∀ i, entropy p (Y i) ≤ D)
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ (1 + χ) / Fintype.card (∀ i, B i)) :
    (∑ i, w i * deficit p G (X i)) ≤ C * rowError m A D χ :=
  (hG.deficit_bound hp hp1 hw hw1 hwC (by positivity) (rowPenalty_pos hm hA) hY hc).trans
    (row_deficit_constant hm hA hχ hC)

omit [∀ i, Fintype (M i)] in
lemma IsMinLabel.row_uniform_bound (hG : IsMinLabel p Y w (rowPenalty m A) G)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwC : ∀ i, w i ≤ C / m)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hC : 0 ≤ C)
    (hY : ∀ i, entropy p (Y i) ≤ D)
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ (1 + χ) / Fintype.card (∀ i, B i)) :
    (∑ i, w i * ∑ x, p x * (∑ b, |prob p G (X i) x b - uniformLaw (B i) b|)^2) ≤
      2 * (C * rowError m A D χ) :=
  (hG.uniform_bound hp hp1 hw hw1 hwC (by positivity) (rowPenalty_pos hm hA) hY hc).trans
    (mul_le_mul_of_nonneg_left (row_deficit_constant hm hA hχ hC) (by norm_num))

/-- The finite entropy part of Appendix A.4, with explicit constants. -/
theorem exists_row_label
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwC : ∀ i, w i ≤ C / m)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hC : 0 ≤ C)
    (hY : ∀ i, entropy p (Y i) ≤ D)
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ (1 + χ) / Fintype.card (∀ i, B i)) :
    ∃ G : Ω → Label Ω, IsMinLabel p Y w (rowPenalty m A) G ∧
      entropy p G ≤ D / rowPenalty m A ∧
      (∑ i, w i * ∑ x, p x * kl (prob p G (X i) x) (uniformLaw (B i))) ≤ C * rowError m A D χ ∧
      A * (∑ j, w j * ∑ i, w i * cmi p G (Y i) (Y j)) ≤ rowError m A D χ := by
  obtain ⟨G, hG⟩ := exists_minLabel p Y w (rowPenalty m A)
  have hθ := rowPenalty_pos hm hA
  refine ⟨G, hG, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hθ, mul_comm]
    exact hG.entropy_bound hp hw hw1 hY
  · simp_rw [← deficit_eq_sum_kl hp]
    exact hG.row_deficit_bound hp hp1 hw hw1 hwC hm hA hχ hC hY hc
  · exact (mul_le_mul_of_nonneg_left (hG.pair_bound hp hw hw1 hθ.le hY)
      (by linarith : 0 ≤ A)).trans (scaled_rowPenalty_le hm hA hχ)

end Rows
end Chowla.Entropy
end
end

-- Chowla.Entropy.Loss
/-! # Loss of mass under a change of marginals

For masses `a,b`, the loss is the fraction of `a` removed when retaining
their common part. Its second moment under the initial distribution is
controlled by relative entropy. This allows direct Cauchy–Schwarz against
an overlap bound without a decomposition into good and bad residues.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy

/-- Fractional loss of mass, zero when the initial mass vanishes. -/
def loss (a b : ℝ) : ℝ := max (a - b) 0 / a

section Real

variable {a b c d μ r s t u : ℝ}

lemma loss_nonneg (ha : 0 ≤ a) (b : ℝ) : 0 ≤ loss a b :=
  div_nonneg (le_max_right ..) ha

lemma loss_le_one (ha : 0 ≤ a) (hb : 0 ≤ b) : loss a b ≤ 1 := by
  rcases ha.eq_or_lt with h | h
  · simp [loss, ← h]
  exact (div_le_one h).mpr (max_le (sub_le_self _ hb) ha)

lemma mul_loss (ha : 0 ≤ a) (hb : 0 ≤ b) : a * loss a b = max (a - b) 0 := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, max_eq_right (neg_nonpos.mpr hb)]
  exact mul_div_cancel₀ _ h.ne'

lemma mul_loss_le_abs (ha : 0 ≤ a) (hb : 0 ≤ b) : a * loss a b ≤ |a - b| := by
  rw [mul_loss ha hb]
  exact max_le (le_abs_self _) (abs_nonneg _)

lemma retain_le (ha : 0 ≤ a) (hb : 0 ≤ b) : a * (1 - loss a b) ≤ b := by
  rw [mul_sub, mul_one, mul_loss ha hb]
  linarith [le_max_left (a - b) 0]

lemma mul_loss_sq_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a → 0 < b) :
    a * loss a b ^ 2 ≤ 2 * klTerm a b := by
  have hk := klTerm_nonneg ha hb hs
  rcases le_or_gt a b with h | h
  · simp [loss, max_eq_right (sub_nonpos.mpr h), hk]
  have ha' : 0 < a := hb.trans_lt h
  have h' : 2 / 3 * (a + 2 * b) ≤ a * 2 := by linarith
  apply le_of_mul_le_mul_left _ ha'
  rw [← mul_assoc, ← sq, ← mul_pow, mul_loss ha hb, max_eq_left (sub_nonneg.mpr h.le),
    ← mul_assoc]
  exact (sq_sub_le_klTerm ha hb hs).trans (mul_le_mul_of_nonneg_right h' hk)

/-- A bound in terms of two one-sided losses of the marginals. -/
lemma product_loss_le (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hc : a * (1 - r) ≤ c) (hd : b * (1 - s) ≤ d) :
    a * b - c * d ≤ a * b * (r + s) := by
  have ha' := mul_nonneg ha (sub_nonneg.mpr hr1)
  have hb' := mul_nonneg hb (sub_nonneg.mpr hs1)
  have h := mul_le_mul hc hd hb' (ha'.trans hc)
  linarith [mul_nonneg (mul_nonneg ha hb) (mul_nonneg hr hs)]

/-- The product of the actual conditional marginals is only an intermediate
law. The final estimate integrates the loss against the actual joint law
and the auxiliary product law. -/
lemma abs_sub_product_le_loss (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hac : a * (1 - r) ≤ c) (hbd : b * (1 - s) ≤ d)
    (hca : c * (1 - t) ≤ a) (hdb : d * (1 - u) ≤ b) :
    |μ - c * d| ≤ |μ - a * b| + μ * (r + s) + c * d * (t + u) := by
  have h := product_loss_le ha hb hr hr1 hs hs1 hac hbd
  have h' := product_loss_le hc hd ht ht1 hu hu1 hca hdb
  have h₁ : |1 - (r + s)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : (μ - a * b) * (1 - (r + s)) ≤ |μ - a * b| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h₁
  apply abs_le.mpr
  constructor
  · linarith [le_abs_self (μ - a*b), neg_le_abs (μ - a*b), mul_nonneg hμ (add_nonneg hr hs)]
  · linarith [mul_nonneg (mul_nonneg hc hd) (add_nonneg ht hu)]

/-- A weighted Pinsker estimate with a first moment for just the initial law. -/
lemma discrepancy_le {δ M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (h : δ ^ 2 ≤ (2 * M + δ) * (2 * ε)) :
    δ ≤ 2 * ε + 2 * Real.sqrt (M * ε) := by
  rcases le_or_gt δ (2 * ε) with hd | hd
  · exact hd.trans (le_add_of_nonneg_right (by positivity))
  have h' : (δ - 2 * ε)^2 ≤ (2 * Real.sqrt (M * ε))^2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hM hε)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd.le) hε]
  have h'' := (Real.le_sqrt_of_sq_le h')
  rw [Real.sqrt_sq (by positivity)] at h''
  linarith

end Real

section Laws

variable {I : Type*} [Fintype I] {u v : I → ℝ}

lemma loss_sq_le_kl (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1) (hs : ∀ i, 0 < u i → 0 < v i) :
    (∑ i, u i * loss (u i) (v i)^2) ≤ 2 * kl u v := by
  rw [← sum_klTerm_eq_kl hu1 hv1, mul_sum]
  exact sum_le_sum fun i _ => mul_loss_sq_le (hu i) (hv i) (hs i)

lemma law_mass_le {K : I → ℝ} (hK : ∀ i, 0 ≤ K i) :
    weightedMass K u v ≤ 2 * (∑ i, u i * K i) + weightedDiff K u v := by
  unfold weightedMass weightedDiff
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (neg_le_abs (u i - v i)) (hK i)
  linarith

end Laws

end Chowla.Entropy
end
end

-- Chowla.Entropy.Uniformize
/-! # Replacing the residue marginal while retaining the conditional word law

The map `b` reads the residue from a message and `d` supplies a default
message over each residue. This makes the replacement a probability law
even over residues of zero conditional probability.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy

section Atom

variable {M B : Type*} [Fintype M] [DecidableEq B] {u : M → ℝ} {b : M → B}

lemma atom_nonneg (hu : ∀ i, 0 ≤ u i) (t : B) : 0 ≤ atom u b t :=
  sum_nonneg fun i _ => ite_nonneg (hu i) le_rfl

lemma le_atom (hu : ∀ i, 0 ≤ u i) (i : M) : u i ≤ atom u b (b i) := by
  have h := single_le_sum (f := fun j => if b j = b i then u j else 0)
    (fun j _ => ite_nonneg (hu j) le_rfl) (mem_univ i)
  simpa only [atom, ite_true] using h

lemma sum_atom_mul [Fintype B] (u : M → ℝ) (b : M → B) (f : B → ℝ) :
    (∑ t, atom u b t * f t) = ∑ i, u i * f (b i) := by
  simp only [atom, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [ite_mul]

lemma sum_atom [Fintype B] (u : M → ℝ) (b : M → B) : (∑ t, atom u b t) = ∑ i, u i := by
  simpa only [mul_one] using sum_atom_mul u b (fun _ => 1)

lemma atom_prob {Ω R : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq M]
    (p : Ω → ℝ) (G : Ω → R) (Y : Ω → M) (x : Ω) (b : M → B) :
    atom (prob p G Y x) b = prob p G (b ∘ Y) x := by
  funext t
  have h := cond_comp_eq_sum_prob (G := G) (p := p) (A := Y)
    (fun i => if b i = t then 1 else 0) x
  simpa only [atom, prob, Function.comp_def, mul_ite, mul_one, mul_zero] using h.symm

end Atom

section Kernel

variable {M B : Type*} [Fintype M] [DecidableEq B] [DecidableEq M]
  {u : M → ℝ} {b : M → B} {d : B → M} {v : B → ℝ}

/-- The conditional mass of a message given its own residue, using `d` on
a null residue. Summing along any fibre gives one when `b ∘ d = id`. -/
def fiberDensity (u : M → ℝ) (b : M → B) (d : B → M) (i : M) : ℝ :=
  if atom u b (b i) = 0 then (if i = d (b i) then 1 else 0) else u i / atom u b (b i)

/-- Change the residue marginal to `v`, preserving the conditional kernel. -/
def replaceLaw (u : M → ℝ) (b : M → B) (d : B → M) (v : B → ℝ) (i : M) : ℝ :=
  fiberDensity u b d i * v (b i)

lemma fiberDensity_nonneg (hu : ∀ i, 0 ≤ u i) (i : M) : 0 ≤ fiberDensity u b d i := by
  unfold fiberDensity
  split
  · split <;> norm_num
  exact div_nonneg (hu i) (atom_nonneg hu _)

lemma replaceLaw_nonneg (hu : ∀ i, 0 ≤ u i) (hv : ∀ t, 0 ≤ v t) (i : M) :
    0 ≤ replaceLaw u b d v i := mul_nonneg (fiberDensity_nonneg hu i) (hv _)

lemma atom_fiberDensity (hd : ∀ t, b (d t) = t) (u : M → ℝ) (t : B) :
    atom (fiberDensity u b d) b t = 1 := by
  by_cases ht : atom u b t = 0
  · calc
      _ = ∑ i, if i = d t then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : b i = t
        · simp [fiberDensity, hi, ht]
        have h : i ≠ d t := fun h => hi (h ▸ hd t)
        simp [hi, h]
      _ = 1 := by simp
  · calc
      _ = (∑ i, if b i = t then u i else 0) / atom u b t := by
        rw [div_eq_mul_inv, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : b i = t <;> simp [hi, fiberDensity, ht, div_eq_mul_inv]
      _ = 1 := div_self ht

lemma atom_replaceLaw (hd : ∀ t, b (d t) = t) (u : M → ℝ) (v : B → ℝ) :
    atom (replaceLaw u b d v) b = v := by
  funext t
  calc
    _ = atom (fiberDensity u b d) b t * v t := by
      unfold atom
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : b i = t <;> simp [hi, replaceLaw]
    _ = _ := by rw [atom_fiberDensity hd, one_mul]

lemma sum_replaceLaw [Fintype B] (hd : ∀ t, b (d t) = t) (u : M → ℝ) (v : B → ℝ) :
    (∑ i, replaceLaw u b d v i) = ∑ t, v t := by
  rw [← sum_atom _ b, atom_replaceLaw hd]

lemma fiberDensity_mul_atom (hu : ∀ i, 0 ≤ u i) (i : M) :
    fiberDensity u b d i * atom u b (b i) = u i := by
  by_cases hi : atom u b (b i) = 0
  · rw [hi, mul_zero]
    exact (hu i).antisymm ((le_atom hu i).trans_eq hi)
  simp only [fiberDensity, ite_eq_right hi, div_mul_cancel₀ _ hi]

lemma retain_replaceLaw (hu : ∀ i, 0 ≤ u i) (hv : ∀ t, 0 ≤ v t) (i : M) :
    u i * (1 - loss (atom u b (b i)) (v (b i))) ≤ replaceLaw u b d v i := by
  have h := mul_le_mul_of_nonneg_left (retain_le (atom_nonneg (b := b) hu (b i)) (hv (b i)))
    (fiberDensity_nonneg (b := b) (d := d) hu i)
  rwa [← mul_assoc, fiberDensity_mul_atom hu] at h

lemma retain_replaceLaw_rev (hu : ∀ i, 0 ≤ u i) (hv : ∀ t, 0 ≤ v t) (i : M) :
    replaceLaw u b d v i * (1 - loss (v (b i)) (atom u b (b i))) ≤ u i := by
  have h := mul_le_mul_of_nonneg_left (retain_le (hv (b i)) (atom_nonneg (b := b) hu (b i)))
    (fiberDensity_nonneg (b := b) (d := d) hu i)
  rwa [← mul_assoc, fiberDensity_mul_atom hu] at h

/-- The total variation cost is precisely that of the change of residues. -/
lemma replaceLaw_cost [Fintype B] (hu : ∀ i, 0 ≤ u i) (hd : ∀ t, b (d t) = t) (v : B → ℝ) :
    (∑ i, |u i - replaceLaw u b d v i|) = ∑ t, |atom u b t - v t| := by
  calc
    _ = ∑ i, fiberDensity u b d i * |atom u b (b i) - v (b i)| := by
      refine sum_congr rfl fun i _ => ?_
      rw [← abs_of_nonneg (fiberDensity_nonneg (b := b) (d := d) hu i), ← abs_mul,
        mul_sub, fiberDensity_mul_atom hu]
      rfl
    _ = ∑ t, atom (fiberDensity u b d) b t * |atom u b t - v t| :=
      (sum_atom_mul _ b (fun t => |atom u b t - v t|)).symm
    _ = _ := by simp [atom_fiberDensity hd]

end Kernel

lemma uniformLaw_nonneg {B : Type*} [Fintype B] (t : B) : 0 ≤ uniformLaw B t := by
  unfold uniformLaw
  positivity

lemma uniformLaw_pos {B : Type*} [Fintype B] (t : B) : 0 < uniformLaw B t := by
  have h : 0 < (Fintype.card B : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨t⟩
  exact inv_pos.mpr h

lemma sum_uniformLaw (B : Type*) [Fintype B] [Nonempty B] : (∑ t, uniformLaw B t) = 1 := by
  have h : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [uniformLaw, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h.ne']

end Chowla.Entropy
end
end

-- Chowla.Entropy.RowMean
/-! # Weighted finite expectations for the row estimates -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy.Row

variable {I J : Type*} [Fintype I] [Fintype J]
  {w : I → ℝ} {p : J → ℝ} {f g : I → ℝ}

/-- A finite integral. Its weights need not be normalized. -/
def avg (w f : I → ℝ) : ℝ := ∑ i, w i * f i

lemma avg_mono (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) : avg w f ≤ avg w g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

lemma avg_nonneg (hw : ∀ i, 0 ≤ w i) (h : ∀ i, 0 ≤ f i) : 0 ≤ avg w f :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (h i)

lemma avg_congr (h : ∀ i, f i = g i) : avg w f = avg w g := congrArg (avg w) (funext h)

lemma avg_const (hw : ∑ i, w i = 1) (c : ℝ) : avg w (fun _ => c) = c := by
  rw [avg, ← sum_mul, hw, one_mul]

lemma avg_le (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) {c : ℝ} (h : ∀ i, f i ≤ c) :
    avg w f ≤ c := (avg_mono hw (g := fun _ => c) h).trans_eq (avg_const hw1 _)

lemma avg_add (w f g : I → ℝ) : avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_mul (w f : I → ℝ) (c : ℝ) : avg w (fun i => f i * c) = avg w f * c := by
  simp only [avg, sum_mul, mul_assoc]

lemma mul_avg (w f : I → ℝ) (c : ℝ) : avg w (fun i => c * f i) = c * avg w f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma avg_swap (w : I → ℝ) (p : J → ℝ) (F : I → J → ℝ) :
    avg w (fun i => avg p (F i)) = avg p (fun j => avg w (fun i => F i j)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_swap_weight (w : I → ℝ) (p f : J → ℝ) (F : I → J → ℝ) :
    avg w (fun i => avg p (fun j => F i j * f j)) =
      avg p (fun j => avg w (fun i => F i j) * f j) := by
  rw [avg_swap]
  simp only [avg_mul]

lemma avg_productLaw (w : I → ℝ) (p : J → ℝ) (F : I × J → ℝ) :
    avg (productLaw w p) F = avg w (fun i => avg p (fun j => F (i,j))) := by
  unfold avg
  rw [Fintype.sum_prod_type]
  simp only [productLaw, mul_assoc, mul_sum]

lemma avg_atom [DecidableEq J] (w : I → ℝ) (b : I → J) (f : J → ℝ) :
    avg (atom w b) f = avg w (fun i => f (b i)) := sum_atom_mul w b f

lemma avg_replaceLaw [DecidableEq I] [DecidableEq J] {b : I → J} {d : J → I}
    (hd : ∀ t, b (d t) = t) (w : I → ℝ) (p f : J → ℝ) :
    avg (replaceLaw w b d p) (fun i => f (b i)) = avg p f := by
  rw [← avg_atom, atom_replaceLaw hd]

lemma avg_prob [DecidableEq J] {R : Type*} [DecidableEq R] {G : I → R} {A : I → J}
    {F : I → J → ℝ} (hw : ∀ i, 0 ≤ w i) (hF : ∀ i j, G i = G j → F i = F j) :
    avg w (fun i => avg (prob w G A i) (F i)) = avg w (fun i => F i (A i)) :=
  (sum_mul_prob hw hF).symm

lemma avg_avg_sq_le (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (F : I → J → ℝ) :
    (avg w (fun i => avg p (F i)))^2 ≤ avg w (fun i => avg p (fun j => F i j ^ 2)) :=
  (sq_mean_le_mean_sq hw hw1 _).trans (avg_mono hw fun _ => sq_mean_le_mean_sq hp hp1 _)

lemma avg_avg_mul_le (hw : ∀ i, 0 ≤ w i) (hp : ∀ j, 0 ≤ p j)
    (F H : I → J → ℝ) :
    (avg w (fun i => avg p (fun j => F i j * H i j)))^2 ≤
      avg w (fun i => avg p (fun j => F i j ^ 2)) *
      avg w (fun i => avg p (fun j => H i j ^ 2)) := by
  refine weighted_sq_le hw (fun i _ => avg_nonneg hp fun _ => sq_nonneg _)
    (fun i _ => avg_nonneg hp fun _ => sq_nonneg _) ?_
  exact fun i _ => weighted_sq_le hp (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun _ _ => (mul_pow ..).le)

end Chowla.Entropy.Row
end
end

-- Chowla.Entropy.RowMoment
/-! # Second moment of the total overlap incident to a fixed row

Under the independent uniform law, one coordinate can be resampled without
changing the expectation. This proves the pair and triple estimates for
different residue moduli by a finite permutation.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy.Row

section Means

variable {I J : Type*} [Fintype I] [Fintype J]

lemma avg_square_expand (w : I → ℝ) (p : J → ℝ) (F : I → J → ℝ) :
    avg w (fun i => (avg p (F i)) ^ 2) =
      avg p (fun j => avg p (fun k => avg w (fun i => F i j * F i k))) := by
  simp_rw [avg_swap p w]
  apply avg_congr
  intro i
  simp only [mul_avg, avg_mul, sq]

lemma avg_density_le [DecidableEq J] {p : I → ℝ} {X : I → J} {c : ℝ}
    (hc : ∀ t, atom p X t ≤ c / Fintype.card J) {f : J → ℝ} (hf : ∀ t, 0 ≤ f t) :
    avg p (fun i => f (X i)) ≤ c * avg (uniformLaw J) f := by
  rw [← avg_atom]
  unfold avg
  rw [mul_sum]
  exact sum_le_sum fun t _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa only [uniformLaw, div_eq_mul_inv] using hc t) (hf t)

end Means

section Overlap

variable {I : Type*} [Fintype I] {B : I → Type*} {w : I → ℝ}
  {L : ∀ i j, B i → B j → ℝ} {R A W : ℝ}

/-- Total normalized overlap of row `i` with all others. The diagonal is
encoded as zero. -/
def degree (w : I → ℝ) (L : ∀ i j, B i → B j → ℝ) (i : I) (x : ∀ j, B j) : ℝ :=
  avg w fun j => L i j (x i) (x j)

variable [DecidableEq I] [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]

lemma resample_coord (j : I) (f : (∀ i, B i) → ℝ) :
    avg (uniformLaw _) f =
      avg (uniformLaw _) (fun x => avg (uniformLaw (B j)) (fun t => f (Function.update x j t))) := by
  let σ : ((∀ i, B i) × B j) → ((∀ i, B i) × B j) := fun z =>
    (Function.update z.1 j z.2, z.1 j)
  have hσ : Function.Involutive σ := by
    intro z
    simp [σ, Function.update_idem]
  let e : ((∀ i, B i) × B j) ≃ ((∀ i, B i) × B j) := ⟨σ, σ, hσ, hσ⟩
  let u := uniformLaw (∀ i, B i)
  let v := uniformLaw (B j)
  calc
    _ = avg (productLaw u v) (fun z => f z.1) := by
      rw [avg_productLaw]
      exact avg_congr fun x => (avg_const (sum_uniformLaw (B j)) _).symm
    _ = avg (productLaw u v) (fun z => f (e z).1) :=
      (Equiv.sum_comp e (fun z => productLaw u v z * f z.1)).symm
    _ = _ := avg_productLaw _ _ _

lemma uniform_edge (hdiag : ∀ i a b, L i i a b = 0)
    (hR : 0 ≤ R) (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R) (i j : I) :
    avg (uniformLaw (∀ k, B k)) (fun x => L i j (x i) (x j)) ≤ R := by
  by_cases hij : i = j
  · subst j
    simp only [hdiag, avg_const (sum_uniformLaw _), hR]
  rw [resample_coord j]
  apply avg_le uniformLaw_nonneg (sum_uniformLaw _)
  intro x
  simp only [Function.update_of_ne hij, Function.update_self]
  exact hmean i j _

lemma uniform_cross (hdiag : ∀ i a b, L i i a b = 0)
    (hL : ∀ i j a b, 0 ≤ L i j a b) (hR : 0 ≤ R)
    (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R)
    (i j k : I) (hjk : j ≠ k) :
    avg (uniformLaw (∀ l, B l)) (fun x => L i j (x i) (x j) * L i k (x i) (x k)) ≤ R ^ 2 := by
  by_cases hij : i = j
  · subst j
    simp only [hdiag, zero_mul, avg_const (sum_uniformLaw _)]
    exact sq_nonneg _
  rw [resample_coord j]
  calc
    _ ≤ avg (uniformLaw (∀ l, B l)) (fun x => R * L i k (x i) (x k)) := by
      refine avg_mono uniformLaw_nonneg fun x => ?_
      simp only [Function.update_of_ne hij, Function.update_of_ne hjk.symm, Function.update_self,
        avg_mul]
      exact mul_le_mul_of_nonneg_right (hmean i j _) (hL i k _ _)
    _ ≤ R ^ 2 := by
      rw [mul_avg, sq]
      exact mul_le_mul_of_nonneg_left (uniform_edge hdiag hR hmean i k) hR

lemma uniform_second (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hwW : ∀ i, w i ≤ W) (hdiag : ∀ i a b, L i i a b = 0)
    (hL : ∀ i j a b, 0 ≤ L i j a b) (hA : 0 ≤ A) (hLA : ∀ i j a b, L i j a b ≤ A)
    (hR : 0 ≤ R) (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R) (i : I) :
    avg (uniformLaw (∀ k, B k)) (fun x => degree w L i x ^ 2) ≤ R ^ 2 + W * (A * R) := by
  unfold degree
  rw [avg_square_expand]
  refine avg_le hw hw1 fun j => ?_
  calc
    _ ≤ avg w (fun k => R ^ 2 + if k = j then A * R else 0) := by
      refine avg_mono hw fun k => ?_
      by_cases hjk : j = k
      · subst k
        rw [ite_eq_left rfl]
        refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
        calc
          _ ≤ avg (uniformLaw (∀ l, B l)) (fun x => A * L i j (x i) (x j)) :=
            avg_mono uniformLaw_nonneg fun x =>
              mul_le_mul_of_nonneg_right (hLA i j _ _) (hL i j _ _)
          _ ≤ A * R := by
            rw [mul_avg]
            exact mul_le_mul_of_nonneg_left (uniform_edge hdiag hR hmean i j) hA
      · rw [ite_eq_right (Ne.symm hjk), add_zero]
        exact uniform_cross hdiag hL hR hmean i j k hjk
    _ ≤ _ := by
      rw [avg_add, avg_const hw1]
      apply add_le_add le_rfl
      simpa [avg, mul_ite] using mul_le_mul_of_nonneg_right (hwW j) (mul_nonneg hA hR)

variable {Ω : Type*} [Fintype Ω] [∀ i, DecidableEq (B i)]
  {p : Ω → ℝ} {X : ∀ i, Ω → B i} {c : ℝ}

/-- Transfer the second moment from the independent model to the given law. -/
theorem degree_second (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hwW : ∀ i, w i ≤ W) (hdiag : ∀ i a b, L i i a b = 0)
    (hL : ∀ i j a b, 0 ≤ L i j a b) (hA : 0 ≤ A) (hLA : ∀ i j a b, L i j a b ≤ A)
    (hR : 0 ≤ R) (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R)
    (hc : 0 ≤ c) (hd : ∀ b, atom p (fun x i => X i x) b ≤ c / Fintype.card (∀ i, B i)) :
    avg w (fun i => avg p (fun x => degree w L i (fun j => X j x) ^ 2)) ≤
      c * (R ^ 2 + W * (A * R)) := by
  refine avg_le hw hw1 fun i => ?_
  refine (avg_density_le hd (f := fun t => degree w L i t ^ 2) (fun _ => sq_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (uniform_second hw hw1 hwW hdiag hL hA hLA hR hmean i) hc

end Overlap

/-- A constant independent of the overlap cap when the row error is small. -/
lemma second_constant {m A D χ C : ℝ} (hm : 1 ≤ m) (hA : 1 ≤ A) (hD : 1 ≤ D)
    (hχ : 0 ≤ χ) (hC : 0 ≤ C) (he : rowError m A D χ ≤ 1) :
    (1 + χ) * (3 ^ 2 + (C / m) * (A * 3)) ≤ 2 * (9 + C * 3) := by
  unfold rowError at he
  have h0 := Real.sqrt_nonneg (A / m)
  have h1 := le_mul_of_one_le_left h0 hD
  have h2 : A / m ≤ 1 := by
    have h : Real.sqrt (A / m) ≤ 1 := by linarith
    simpa using (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).mp h
  have h3 : 1 + χ ≤ 2 := by linarith
  refine mul_le_mul h3 ?_ (by positivity) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left h2 hC
  rw [show C / m * (A * 3) = C * (A / m) * 3 by ring]
  linarith

end Chowla.Entropy.Row
end
end
