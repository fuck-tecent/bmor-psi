import Mathlib
import Conjectures.BenGreen.U4Agreement.Common
import Conjectures.BenGreen.U4Agreement.Forward
import Conjectures.BenGreen.U4Agreement.Reverse1A

namespace Conjectures.BenGreen.U4AgreementAux

open scoped BigOperators Classical
open Finset

/-! ## Section 5B: Padded subprobability completion and Chernoff union bound (`reverse_weighted_agreement`) -/

section ReversePart1B

variable {p : ℕ} [Fact p.Prime]

abbrev PadX (p n k : ℕ) := Fin ((n + n) + k) → ZMod p
abbrev PadY (p n ℓ : ℕ) := Fin ((n + 1) + ℓ) → ZMod p
abbrev PairG (p n : ℕ) := (Fin n → ZMod p) × (Fin n → ZMod p)

/-- Canonical equivalence `PadX p n k ≃ PairG p n × (Fin k → ZMod p)`. -/
def padEquivX (p n k : ℕ) :
    PadX p n k ≃ PairG p n × (Fin k → ZMod p) :=
  (splitVec (n + n) k).trans (Equiv.prodCongr (splitVec n n) (Equiv.refl _))

/-- Canonical equivalence `PadY p n ℓ ≃ ((Fin n → ZMod p) × ZMod p) × (Fin ℓ → ZMod p)`. -/
def padEquivY (p n ℓ : ℕ) :
    PadY p n ℓ ≃ ((Fin n → ZMod p) × ZMod p) × (Fin ℓ → ZMod p) :=
  let e1 : (Fin 1 → ZMod p) ≃ ZMod p :=
    { toFun := fun v => v 0
      invFun := fun c _ => c
      left_inv := fun v => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  (splitVec (n + 1) ℓ).trans
    (Equiv.prodCongr ((splitVec n 1).trans (Equiv.prodCongr (Equiv.refl _) e1)) (Equiv.refl _))

lemma padEquivX_symm_add (n k : ℕ)
    (a b : PairG p n × (Fin k → ZMod p)) :
    (padEquivX p n k).symm (a + b) = (padEquivX p n k).symm a + (padEquivX p n k).symm b := by
  rcases a with ⟨⟨h1a, h2a⟩, za⟩
  rcases b with ⟨⟨h1b, h2b⟩, zb⟩
  change Fin.append (Fin.append (h1a + h1b) (h2a + h2b)) (za + zb) =
    Fin.append (Fin.append h1a h2a) za + Fin.append (Fin.append h1b h2b) zb
  rw [fin_append_add, fin_append_add]

lemma padEquivX_add (n k : ℕ) (x₁ x₂ : PadX p n k) :
    padEquivX p n k (x₁ + x₂) = padEquivX p n k x₁ + padEquivX p n k x₂ := by
  apply (padEquivX p n k).symm.injective
  rw [padEquivX_symm_add, (padEquivX p n k).symm_apply_apply,
    (padEquivX p n k).symm_apply_apply, (padEquivX p n k).symm_apply_apply]

lemma padEquivY_symm_add (n ℓ : ℕ)
    (a b : ((Fin n → ZMod p) × ZMod p) × (Fin ℓ → ZMod p)) :
    (padEquivY p n ℓ).symm (a + b) = (padEquivY p n ℓ).symm a + (padEquivY p n ℓ).symm b := by
  rcases a with ⟨⟨ga, ca⟩, va⟩
  rcases b with ⟨⟨gb, cb⟩, vb⟩
  change Fin.append (Fin.append (ga + gb) (fun _ => ca + cb)) (va + vb) =
    Fin.append (Fin.append ga (fun _ => ca)) va + Fin.append (Fin.append gb (fun _ => cb)) vb
  rw [fin_append_add, fin_append_add]; rfl

lemma padEquivY_zero (n ℓ : ℕ) :
    padEquivY p n ℓ 0 = ((0, 0), 0) := by
  apply (padEquivY p n ℓ).symm.injective
  rw [(padEquivY p n ℓ).symm_apply_apply]
  ext i
  change (0 : ZMod p) =
    Fin.append (Fin.append (0 : Fin n → ZMod p) (fun _ => (0 : ZMod p))) (0 : Fin ℓ → ZMod p) i
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
  · rw [Fin.append_left]
    refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) i1
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]
  · rw [Fin.append_right]; rfl

/-- Subprobability completion weight `μY(u, (ξ, c, v))` on the padded output space. -/
noncomputable def padWeightY (n ℓ : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (u : PairG p n)
    (y : ((Fin n → ZMod p) × ZMod p) × (Fin ℓ → ZMod p)) : ℝ :=
  if y.1.2 = 0 ∧ y.2 = 0 then wWeight n f u y.1.1
  else if y.1.1 = 0 ∧ y.1.2 = 1 then
    (1 - ∑ ξ : Fin n → ZMod p, wWeight n f u ξ) * ((p : ℝ) ^ ℓ)⁻¹
  else 0

noncomputable def padWeight (n k ℓ : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (x : PadX p n k) (y : PadY p n ℓ) : ℝ :=
  padWeightY n ℓ f (padEquivX p n k x).1 (padEquivY p n ℓ y)

lemma padWeightY_nonneg (n ℓ : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (u : PairG p n)
    (y : ((Fin n → ZMod p) × ZMod p) × (Fin ℓ → ZMod p)) :
    0 ≤ padWeightY n ℓ f u y := by
  unfold padWeightY
  split_ifs
  · exact wWeight_nonneg n f u _
  · exact mul_nonneg (sub_nonneg.mpr (sum_wWeight_le_one n f hf u))
      (inv_nonneg.mpr (le_of_lt (p_pow_pos ℓ)))
  · exact le_refl 0

lemma padWeightY_sum (n ℓ : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (u : PairG p n) :
    ∑ y : ((Fin n → ZMod p) × ZMod p) × (Fin ℓ → ZMod p), padWeightY n ℓ f u y = 1 := by
  let G := Fin n → ZMod p
  let Vl := Fin ℓ → ZMod p
  let rem : ℝ := 1 - ∑ ξ : G, wWeight n f u ξ
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h1 : ∀ ξ : G, ∑ c : ZMod p, ∑ v : Vl, padWeightY n ℓ f u ((ξ, c), v) =
      wWeight n f u ξ + (if ξ = 0 then rem else 0) := by
    intro ξ
    have hne10 : (1 : ZMod p) ≠ 0 := one_ne_zero
    have hc0 : ∑ v : Vl, padWeightY n ℓ f u ((ξ, 0), v) = wWeight n f u ξ := by
      rw [Finset.sum_eq_single (0 : Vl)]
      · simp [padWeightY]
      · intro v _ hv; simp [padWeightY, hv, Ne.symm hne10]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc1 : ∑ v : Vl, padWeightY n ℓ f u ((ξ, 1), v) = if ξ = 0 then rem else 0 := by
      by_cases hξ : ξ = 0
      · subst hξ
        have ht : ∀ v : Vl, padWeightY n ℓ f u ((0, 1), v) = rem * ((p : ℝ) ^ ℓ)⁻¹ := by
          intro v
          simp only [padWeightY, rem, hne10, false_and, ite_false, true_and, ite_true]
          rfl
        simp_rw [ht]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Vl, card_vec, Nat.cast_pow]
        rw [mul_comm, mul_assoc, inv_mul_cancel₀ (ne_of_gt (p_pow_pos ℓ)), mul_one]
        simp only [ite_true]
      · simp only [hξ, ite_false]
        exact Finset.sum_eq_zero (fun v _ => by simp only [padWeightY, hne10, hξ, false_and, ite_false])
    have hc_other : ∀ c : ZMod p, c ≠ 0 → c ≠ 1 → ∑ v : Vl, padWeightY n ℓ f u ((ξ, c), v) = 0 := by
      intro c hc0' hc1'
      exact Finset.sum_eq_zero (fun v _ => by simp only [padWeightY, hc0', hc1', false_and, and_false, ite_false])
    have hpair : ∑ c : ZMod p, ∑ v : Vl, padWeightY n ℓ f u ((ξ, c), v) =
        (∑ v : Vl, padWeightY n ℓ f u ((ξ, 0), v)) + (∑ v : Vl, padWeightY n ℓ f u ((ξ, 1), v)) := by
      have hsub : ({(0 : ZMod p), (1 : ZMod p)} : Finset (ZMod p)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun c _ hc => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact hc_other c hc.1 hc.2)]
      rw [Finset.sum_pair (Ne.symm hne10)]
    rw [hpair, hc0, hc1]
  rw [Finset.sum_congr rfl (fun ξ _ => h1 ξ)]
  rw [Finset.sum_add_distrib]
  have hzero : ∑ ξ : G, (if ξ = 0 then rem else 0) = rem := by
    rw [Finset.sum_eq_single (0 : G)]
    · simp only [ite_true]
    · intro ξ _ hne; simp only [hne, ite_false]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hzero]
  simp only [rem]; ring

lemma padWeight_nonneg (n k ℓ : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (x : PadX p n k) (y : PadY p n ℓ) :
    0 ≤ padWeight n k ℓ f x y := padWeightY_nonneg n ℓ f hf _ _

lemma padWeight_sum (n k ℓ : ℕ) (f : (Fin n → ZMod p) → ℂ)
    (x : PadX p n k) :
    ∑ y : PadY p n ℓ, padWeight n k ℓ f x y = 1 :=
  (Fintype.sum_equiv (padEquivY p n ℓ) (fun y => padWeight n k ℓ f x y)
    (fun y' => padWeightY n ℓ f (padEquivX p n k x).1 y') (fun _ => rfl)).trans
    (padWeightY_sum n ℓ f _)

/-- Cube marginal inequality for a single non-colliding cube on the padded space. -/
private lemma padded_cube_marginal (n k ℓ : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (u d₁ d₂ d₃ : PairG p n)
    (z t₁ t₂ t₃ : Fin k → ZMod p)
    (hinj_z : Function.Injective (cubeVert z t₁ t₂ t₃)) :
    (((p : ℂ) ^ n)⁻¹ * ∑ r : Fin n → ZMod p, g3 d₁ d₂ d₃ (phiR n f r) u).re ≤
      ∑ a : PadX p n k → PadY p n ℓ,
        (∏ x : PadX p n k, padWeight n k ℓ f x (a x)) *
          (if d3 ((padEquivX p n k).symm (d₁, t₁)) ((padEquivX p n k).symm (d₂, t₂))
                ((padEquivX p n k).symm (d₃, t₃)) a ((padEquivX p n k).symm (u, z)) = 0
           then (1 : ℝ) else 0) := by
  let x0 : PadX p n k := (padEquivX p n k).symm (u, z)
  let h1 : PadX p n k := (padEquivX p n k).symm (d₁, t₁)
  let h2 : PadX p n k := (padEquivX p n k).symm (d₂, t₂)
  let h3 : PadX p n k := (padEquivX p n k).symm (d₃, t₃)
  let vert : Cube3 → PadX p n k := cubeVert x0 h1 h2 h3
  have hvert_eq : ∀ ω : Cube3,
      padEquivX p n k (vert ω) = (cubeVert u d₁ d₂ d₃ ω, cubeVert z t₁ t₂ t₃ ω) := by
    rintro ⟨b1, b2, b3⟩
    cases b1 <;> cases b2 <;> cases b3 <;>
      · dsimp only [vert, cubeVert, x0, h1, h2, h3]
        simp only [Bool.false_eq_true, ite_true, ite_false, add_zero,
          padEquivX_add, (padEquivX p n k).apply_symm_apply, Prod.mk_add_mk]
  have hinj : Function.Injective vert := by
    intro ω₁ ω₂ h
    have := congr_arg (fun x => (padEquivX p n k x).2) h
    rw [hvert_eq, hvert_eq] at this
    exact hinj_z this
  have hF_eq : ∀ a : PadX p n k → PadY p n ℓ,
      (if d3 h1 h2 h3 a x0 = 0 then (1 : ℝ) else 0) =
      (if (∑ ω : Cube3, cubeSign p ω • a (vert ω)) = 0 then (1 : ℝ) else 0) := by
    intro a
    have hd := d3_eq_neg_cubeSum a x0 h1 h2 h3
    rw [hd]
    simp only [neg_eq_zero]; rfl
  change _ ≤ ∑ a : PadX p n k → PadY p n ℓ,
    (∏ x : PadX p n k, padWeight n k ℓ f x (a x)) * (if d3 h1 h2 h3 a x0 = 0 then (1 : ℝ) else 0)
  simp_rw [hF_eq]
  rw [prod_weight_marginal (padWeight n k ℓ f) (padWeight_sum n k ℓ f) vert hinj
    (fun y : Cube3 → PadY p n ℓ => if (∑ ω : Cube3, cubeSign p ω • y ω) = 0 then (1 : ℝ) else 0)]
  rw [avg_g3_phiR_eq_cube_wWeight]
  let emb : (Cube3 → Fin n → ZMod p) → (Cube3 → PadY p n ℓ) :=
    fun ξ ω => (padEquivY p n ℓ).symm ((ξ ω, 0), 0)
  have hemb_inj : Function.Injective emb := by
    intro ξ₁ ξ₂ h
    funext ω
    have h1' := congr_arg (padEquivY p n ℓ) (congr_fun h ω)
    simp only [emb, (padEquivY p n ℓ).apply_symm_apply, Prod.mk.injEq] at h1'
    exact h1'.1.1
  have hle_emb : ∑ ξ : Cube3 → Fin n → ZMod p,
        (∏ ω : Cube3, padWeight n k ℓ f (vert ω) (emb ξ ω)) *
          (if (∑ ω : Cube3, cubeSign p ω • emb ξ ω) = 0 then (1 : ℝ) else 0) ≤
      ∑ y : Cube3 → PadY p n ℓ,
        (∏ ω : Cube3, padWeight n k ℓ f (vert ω) (y ω)) *
          (if (∑ ω : Cube3, cubeSign p ω • y ω) = 0 then (1 : ℝ) else 0) := by
    have himg := Finset.sum_image (f := fun y : Cube3 → PadY p n ℓ =>
      (∏ ω : Cube3, padWeight n k ℓ f (vert ω) (y ω)) *
        (if (∑ ω : Cube3, cubeSign p ω • y ω) = 0 then (1 : ℝ) else 0))
      (s := Finset.univ) (g := emb) (fun a _ b _ h => hemb_inj h)
    rw [← himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => ?_)
    exact mul_nonneg (Finset.prod_nonneg (fun ω _ => padWeight_nonneg n k ℓ f hf _ _))
      (by split_ifs <;> norm_num)
  refine le_trans ?_ hle_emb
  refine le_of_eq (Finset.sum_congr rfl (fun ξ _ => ?_))
  have hμ_val : ∀ ω : Cube3,
      padWeight n k ℓ f (vert ω) (emb ξ ω) = wWeight n f (cubeVert u d₁ d₂ d₃ ω) (ξ ω) := by
    intro ω
    simp only [padWeight, emb, hvert_eq, (padEquivY p n ℓ).apply_symm_apply, padWeightY,
      and_self, ite_true]
  simp_rw [hμ_val]
  have heY_lin : ∀ (c : ZMod p) (g : Fin n → ZMod p),
      (padEquivY p n ℓ).symm ((c • g, 0), 0) = c • (padEquivY p n ℓ).symm ((g, 0), 0) := by
    intro c g
    ext i
    change Fin.append (Fin.append (c • g) (fun _ => (0 : ZMod p))) (0 : Fin ℓ → ZMod p) i =
      c * Fin.append (Fin.append g (fun _ => (0 : ZMod p))) (0 : Fin ℓ → ZMod p) i
    refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) i1
      · rw [Fin.append_left, Fin.append_left]; rfl
      · rw [Fin.append_right, Fin.append_right]; simp
    · rw [Fin.append_right, Fin.append_right]; simp
  have hsum_iff : (∑ ω : Cube3, cubeSign p ω • emb ξ ω) = 0 ↔
      (∑ ω : Cube3, cubeSign p ω • ξ ω) = 0 := by
    have htot : ∑ ω : Cube3, cubeSign p ω • emb ξ ω =
        (padEquivY p n ℓ).symm ((∑ ω : Cube3, cubeSign p ω • ξ ω, 0), 0) := by
      simp_rw [emb, ← heY_lin]
      have hadd : ∀ s : Finset Cube3,
          ∑ ω ∈ s, (padEquivY p n ℓ).symm ((cubeSign p ω • ξ ω, 0), 0) =
          (padEquivY p n ℓ).symm ((∑ ω ∈ s, cubeSign p ω • ξ ω, 0), 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          apply (padEquivY p n ℓ).injective
          rw [padEquivY_zero, (padEquivY p n ℓ).apply_symm_apply]
        | insert ω s' hω ih =>
          rw [Finset.sum_insert hω, ih, Finset.sum_insert hω, ← padEquivY_symm_add]
          simp
      exact hadd Finset.univ
    rw [htot]
    constructor
    · intro h0
      have := congr_arg (padEquivY p n ℓ) h0
      rw [(padEquivY p n ℓ).apply_symm_apply, padEquivY_zero] at this
      exact (Prod.mk.inj (Prod.mk.inj this).1).1
    · intro h0
      rw [h0]
      apply (padEquivY p n ℓ).injective
      rw [(padEquivY p n ℓ).apply_symm_apply, padEquivY_zero]
  by_cases h0 : (∑ ω : Cube3, cubeSign p ω • ξ ω) = 0
  · simp only [h0, hsum_iff.mpr h0, ite_true, mul_one]
  · have h0' : (∑ ω : Cube3, cubeSign p ω • emb ξ ω) ≠ 0 := fun h => h0 (hsum_iff.mp h)
    simp only [h0, h0', ite_false, mul_zero]

/-- Expected `success` under the padded product measure is at least `δ^256 - 56 * p^(-k)`. -/
private lemma padded_expected_success (n k ℓ : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hU3_avg : δ ^ 256 ≤
      ((p : ℝ) ^ (9 * n))⁻¹ * ∑ r : Fin n → ZMod p, (u3Sum (phiR n f r)).re) :
    δ ^ 256 - 56 * ((p : ℝ) ^ k)⁻¹ ≤
      ∑ a : PadX p n k → PadY p n ℓ, (∏ x : PadX p n k, padWeight n k ℓ f x (a x)) *
        (((Finset.univ.filter (fun z : PadX p n k × (Fin 3 → PadX p n k) =>
          (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) a z.1 = 0)).card : ℝ) /
          (p : ℝ) ^ (4 * ((n + n) + k))) := by
  let P : (PadX p n k → PadY p n ℓ) → ℝ := fun a => ∏ x : PadX p n k, padWeight n k ℓ f x (a x)
  have hP_nonneg : ∀ a : PadX p n k → PadY p n ℓ, 0 ≤ P a :=
    fun a => Finset.prod_nonneg (fun x _ => padWeight_nonneg n k ℓ f hf x (a x))
  have hsucc_eq : ∀ a : PadX p n k → PadY p n ℓ,
      (((Finset.univ.filter (fun z : PadX p n k × (Fin 3 → PadX p n k) =>
        (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) a z.1 = 0)).card : ℝ) /
        (p : ℝ) ^ (4 * ((n + n) + k))) =
      ((p : ℝ) ^ (4 * ((n + n) + k)))⁻¹ *
        ∑ x : PadX p n k, ∑ h₁ : PadX p n k, ∑ h₂ : PadX p n k, ∑ h₃ : PadX p n k,
          if d3 h₁ h₂ h₃ a x = 0 then (1 : ℝ) else 0 := by
    intro a
    rw [div_eq_inv_mul]
    apply congrArg (HMul.hMul _)
    let e3 : (Fin 3 → PadX p n k) ≃ PadX p n k × PadX p n k × PadX p n k :=
      { toFun := fun h => (h 0, h 1, h 2)
        invFun := fun t => ![t.1, t.2.1, t.2.2]
        left_inv := fun h => by ext i; fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    refine (Fintype.sum_equiv e3 _ (fun t : PadX p n k × PadX p n k × PadX p n k =>
        if d3 t.1 t.2.1 t.2.2 a x = 0 then (1 : ℝ) else 0) (fun h => ?_)).trans ?_
    · change (if (List.ofFn h).foldr (fun u g y => g (y + u) - g y) a x = 0 then (1 : ℝ) else 0) =
        if d3 (h 0) (h 1) (h 2) a x = 0 then (1 : ℝ) else 0
      rw [foldr_d3_eq]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _)
  simp_rw [hsucc_eq]
  have hswap_a : ∑ a : PadX p n k → PadY p n ℓ, P a * (((p : ℝ) ^ (4 * ((n + n) + k)))⁻¹ *
        ∑ x : PadX p n k, ∑ h₁ : PadX p n k, ∑ h₂ : PadX p n k, ∑ h₃ : PadX p n k,
          if d3 h₁ h₂ h₃ a x = 0 then (1 : ℝ) else 0) =
      ((p : ℝ) ^ (4 * ((n + n) + k)))⁻¹ *
        ∑ x : PadX p n k, ∑ h₁ : PadX p n k, ∑ h₂ : PadX p n k, ∑ h₃ : PadX p n k,
          ∑ a : PadX p n k → PadY p n ℓ, P a * (if d3 h₁ h₂ h₃ a x = 0 then (1 : ℝ) else 0) := by
    have hp : ∀ a : PadX p n k → PadY p n ℓ, P a * (((p : ℝ) ^ (4 * ((n + n) + k)))⁻¹ *
        ∑ x : PadX p n k, ∑ h₁ : PadX p n k, ∑ h₂ : PadX p n k, ∑ h₃ : PadX p n k,
          if d3 h₁ h₂ h₃ a x = 0 then (1 : ℝ) else 0) =
        ((p : ℝ) ^ (4 * ((n + n) + k)))⁻¹ *
          ∑ x : PadX p n k, ∑ h₁ : PadX p n k, ∑ h₂ : PadX p n k, ∑ h₃ : PadX p n k,
            P a * (if d3 h₁ h₂ h₃ a x = 0 then (1 : ℝ) else 0) := by
      intro a
      rw [← mul_assoc, mul_comm (P a), mul_assoc]
      apply congrArg (HMul.hMul _)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => ?_)
      rw [Finset.mul_sum]
    simp_rw [hp]
    rw [← Finset.mul_sum]
    apply congrArg (HMul.hMul _)
    calc ∑ a : PadX p n k → PadY p n ℓ,
          ∑ x : PadX p n k, ∑ h₁ : PadX p n k, ∑ h₂ : PadX p n k, ∑ h₃ : PadX p n k,
            P a * (if d3 h₁ h₂ h₃ a x = 0 then (1 : ℝ) else 0)
        = ∑ x : PadX p n k, ∑ a : PadX p n k → PadY p n ℓ,
            ∑ h₁ : PadX p n k, ∑ h₂ : PadX p n k, ∑ h₃ : PadX p n k, _ := Finset.sum_comm
      _ = ∑ x : PadX p n k, ∑ h₁ : PadX p n k, ∑ a : PadX p n k → PadY p n ℓ,
            ∑ h₂ : PadX p n k, ∑ h₃ : PadX p n k, _ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ x : PadX p n k, ∑ h₁ : PadX p n k, ∑ h₂ : PadX p n k,
            ∑ a : PadX p n k → PadY p n ℓ, ∑ h₃ : PadX p n k, _ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ x : PadX p n k, ∑ h₁ : PadX p n k, ∑ h₂ : PadX p n k, ∑ h₃ : PadX p n k,
            ∑ a : PadX p n k → PadY p n ℓ, _ :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)))
  change _ ≤ ∑ a : PadX p n k → PadY p n ℓ, P a * (((p : ℝ) ^ (4 * ((n + n) + k)))⁻¹ *
      ∑ x : PadX p n k, ∑ h₁ : PadX p n k, ∑ h₂ : PadX p n k, ∑ h₃ : PadX p n k,
        if d3 h₁ h₂ h₃ a x = 0 then (1 : ℝ) else 0)
  rw [hswap_a]
  let G4 : (Fin 4 → PairG p n) →
      ((Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p)) → ℝ :=
    fun hu hz =>
      ∑ a : PadX p n k → PadY p n ℓ, P a *
        (if d3 ((padEquivX p n k).symm (hu 1, hz.2.1))
              ((padEquivX p n k).symm (hu 2, hz.2.2.1))
              ((padEquivX p n k).symm (hu 3, hz.2.2.2))
              a ((padEquivX p n k).symm (hu 0, hz.1)) = 0
         then (1 : ℝ) else 0)
  have hreidx : ∑ x : PadX p n k, ∑ h₁ : PadX p n k, ∑ h₂ : PadX p n k, ∑ h₃ : PadX p n k,
        ∑ a : PadX p n k → PadY p n ℓ, P a * (if d3 h₁ h₂ h₃ a x = 0 then (1 : ℝ) else 0) =
      ∑ hz : (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p),
        ∑ hu : Fin 4 → PairG p n, G4 hu hz := by
    let eq4 : (PadX p n k × PadX p n k × PadX p n k × PadX p n k) ≃
        (Fin 4 → PairG p n) ×
        ((Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p)) :=
      { toFun := fun t => (![(padEquivX p n k t.1).1, (padEquivX p n k t.2.1).1,
                             (padEquivX p n k t.2.2.1).1, (padEquivX p n k t.2.2.2).1],
                           ((padEquivX p n k t.1).2, (padEquivX p n k t.2.1).2,
                            (padEquivX p n k t.2.2.1).2, (padEquivX p n k t.2.2.2).2))
        invFun := fun q => ((padEquivX p n k).symm (q.1 0, q.2.1),
                            (padEquivX p n k).symm (q.1 1, q.2.2.1),
                            (padEquivX p n k).symm (q.1 2, q.2.2.2.1),
                            (padEquivX p n k).symm (q.1 3, q.2.2.2.2))
        left_inv := fun ⟨x, h1, h2, h3⟩ => by simp
        right_inv := fun ⟨hu, ⟨z, t1, t2, t3⟩⟩ => by
          refine Prod.ext ?_ (by simp)
          funext i; fin_cases i <;> simp }
    have hL : ∑ x : PadX p n k, ∑ h₁ : PadX p n k, ∑ h₂ : PadX p n k, ∑ h₃ : PadX p n k,
          ∑ a : PadX p n k → PadY p n ℓ, P a * (if d3 h₁ h₂ h₃ a x = 0 then (1 : ℝ) else 0) =
        ∑ t : PadX p n k × PadX p n k × PadX p n k × PadX p n k,
          ∑ a : PadX p n k → PadY p n ℓ, P a * (if d3 t.2.1 t.2.2.1 t.2.2.2 a t.1 = 0 then (1 : ℝ) else 0) := by
      simp only [Fintype.sum_prod_type]
    rw [hL]
    have hη : ∀ w : PadX p n k,
        (padEquivX p n k).symm ((padEquivX p n k w).1, (padEquivX p n k w).2) = w := fun w => by
      rw [Prod.mk.eta]; exact (padEquivX p n k).symm_apply_apply w
    rw [Fintype.sum_equiv eq4 _ (fun q => G4 q.1 q.2) (fun ⟨x, h1, h2, h3⟩ => by
      dsimp only [eq4, G4, Equiv.coe_fn_mk]
      have h0 : ![(padEquivX p n k x).1, (padEquivX p n k h1).1,
                  (padEquivX p n k h2).1, (padEquivX p n k h3).1] 0 = (padEquivX p n k x).1 := rfl
      have h1' : ![(padEquivX p n k x).1, (padEquivX p n k h1).1,
                   (padEquivX p n k h2).1, (padEquivX p n k h3).1] 1 = (padEquivX p n k h1).1 := rfl
      have h2' : ![(padEquivX p n k x).1, (padEquivX p n k h1).1,
                   (padEquivX p n k h2).1, (padEquivX p n k h3).1] 2 = (padEquivX p n k h2).1 := rfl
      have h3' : ![(padEquivX p n k x).1, (padEquivX p n k h1).1,
                   (padEquivX p n k h2).1, (padEquivX p n k h3).1] 3 = (padEquivX p n k h3).1 := rfl
      rw [h0, h1', h2', h3', hη x, hη h1, hη h2, hη h3])]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hreidx]
  let goodVk : Finset ((Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p)) :=
    Finset.univ.filter (fun hz => Function.Injective (cubeVert hz.1 hz.2.1 hz.2.2.1 hz.2.2.2))
  have hgood_sum : ∑ hz ∈ goodVk, ∑ hu : Fin 4 → PairG p n, G4 hu hz ≤
      ∑ hz : (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p),
        ∑ hu : Fin 4 → PairG p n, G4 hu hz :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun a _ =>
        mul_nonneg (hP_nonneg a) (by split_ifs <;> norm_num))))
  have hinner_ge : ∀ hz ∈ goodVk,
      (p : ℝ) ^ (8 * n) * δ ^ 256 ≤
        ∑ hu : Fin 4 → PairG p n, G4 hu hz := by
    intro hz hhz
    have hinj_z : Function.Injective (cubeVert hz.1 hz.2.1 hz.2.2.1 hz.2.2.2) :=
      (Finset.mem_filter.mp hhz).2
    have hsum_u3 : ∑ hu : Fin 4 → PairG p n,
          (((p : ℂ) ^ n)⁻¹ * ∑ r : Fin n → ZMod p, g3 (hu 1) (hu 2) (hu 3) (phiR n f r) (hu 0)).re =
        ((p : ℝ) ^ n)⁻¹ * ∑ r : Fin n → ZMod p, (u3Sum (phiR n f r)).re := by
      have h1 : ∀ hu : Fin 4 → PairG p n,
          (((p : ℂ) ^ n)⁻¹ * ∑ r : Fin n → ZMod p, g3 (hu 1) (hu 2) (hu 3) (phiR n f r) (hu 0)).re =
          ((p : ℝ) ^ n)⁻¹ * ∑ r : Fin n → ZMod p, (g3 (hu 1) (hu 2) (hu 3) (phiR n f r) (hu 0)).re := by
        intro hu
        have hc : ((p : ℂ) ^ n)⁻¹ = ↑(((p : ℝ) ^ n)⁻¹) := by push_cast; rfl
        rw [hc, Complex.re_ofReal_mul, Complex.re_sum]
      simp_rw [h1, ← Finset.mul_sum]
      apply congrArg (HMul.hMul _)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      unfold u3Sum
      have hsum4 : ∀ (F : PairG p n → PairG p n → PairG p n → PairG p n → ℝ),
          ∑ hu : Fin 4 → PairG p n, F (hu 0) (hu 1) (hu 2) (hu 3) =
            ∑ u : PairG p n, ∑ d₁ : PairG p n, ∑ d₂ : PairG p n, ∑ d₃ : PairG p n, F u d₁ d₂ d₃ := by
        intro F
        rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 4 => PairG p n))
          (fun p => F p.1 (p.2 0) (p.2 1) (p.2 2)) (fun hu => F (hu 0) (hu 1) (hu 2) (hu 3))
          (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 3 => PairG p n))
          (fun p => F u p.1 (p.2 0) (p.2 1)) (fun hu => F u (hu 0) (hu 1) (hu 2))
          (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun d₁ _ => ?_)
        rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 2 => PairG p n))
          (fun p => F u d₁ p.1 (p.2 0)) (fun hu => F u d₁ (hu 0) (hu 1))
          (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun d₂ _ => ?_)
        let e1 : PairG p n ≃ (Fin 1 → PairG p n) :=
          { toFun := fun d₃ _ => d₃
            invFun := fun g => g 0
            left_inv := fun _ => rfl
            right_inv := fun g => by funext i; fin_cases i; rfl }
        exact (Fintype.sum_equiv e1 (fun d₃ => F u d₁ d₂ d₃) (fun g => F u d₁ d₂ (g 0)) (fun _ => rfl)).symm
      rw [hsum4 (fun u d₁ d₂ d₃ => (g3 d₁ d₂ d₃ (phiR n f r) u).re)]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun d₁ _ => ?_)
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun d₂ _ => ?_)
      rw [Complex.re_sum]
    have hle1 : (p : ℝ) ^ (8 * n) * δ ^ 256 ≤
        ((p : ℝ) ^ n)⁻¹ * ∑ r : Fin n → ZMod p, (u3Sum (phiR n f r)).re := by
      have hmul := mul_le_mul_of_nonneg_left hU3_avg (le_of_lt (p_pow_pos (p := p) (8 * n)))
      refine le_trans hmul (le_of_eq ?_)
      have h9 : (p : ℝ) ^ (9 * n) = (p : ℝ) ^ (8 * n) * (p : ℝ) ^ n := by
        rw [← pow_add]; congr 1; omega
      rw [h9]
      field_simp [ne_of_gt (p_pow_pos (8 * n) (p := p)), ne_of_gt (p_pow_pos n (p := p))]
    rw [← hsum_u3] at hle1
    exact le_trans hle1 (Finset.sum_le_sum (fun hu _ =>
      padded_cube_marginal n k ℓ f hf (hu 0) (hu 1) (hu 2) (hu 3)
        hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hinj_z))
  have hgood_card : (p : ℝ) ^ (4 * k) - 56 * (p : ℝ) ^ (3 * k) ≤ (goodVk.card : ℝ) := by
    have hcompl : goodVkᶜ =
        Finset.univ.filter (fun hz : (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) =>
          ¬ Function.Injective (cubeVert hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)) := by
      ext hz; simp only [goodVk, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    have htot : goodVk.card +
        (Finset.univ.filter (fun hz : (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) =>
          ¬ Function.Injective (cubeVert hz.1 hz.2.1 hz.2.2.1 hz.2.2.2))).card =
        Fintype.card ((Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p)) := by
      rw [← hcompl]; exact Finset.card_add_card_compl goodVk
    have hc4 : Fintype.card ((Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p)) =
        p ^ (4 * k) := by
      simp [Fintype.card_prod, ← pow_add]; congr 1; omega
    have hcast : (goodVk.card : ℝ) +
        ((Finset.univ.filter (fun hz : (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) =>
          ¬ Function.Injective (cubeVert hz.1 hz.2.1 hz.2.2.1 hz.2.2.2))).card : ℝ) =
        (p : ℝ) ^ (4 * k) := by exact_mod_cast (hc4 ▸ htot)
    linarith [cube_collision_bound (p := p) k]
  have hmain : ((p : ℝ) ^ (4 * ((n + n) + k)))⁻¹ *
        ((goodVk.card : ℝ) * ((p : ℝ) ^ (8 * n) * δ ^ 256)) ≤
      ((p : ℝ) ^ (4 * ((n + n) + k)))⁻¹ *
        ∑ hz : (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p),
          ∑ hu : Fin 4 → PairG p n, G4 hu hz := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt (p_pow_pos (4 * ((n + n) + k)))))
    calc (goodVk.card : ℝ) * ((p : ℝ) ^ (8 * n) * δ ^ 256)
        = ∑ _hz ∈ goodVk, (p : ℝ) ^ (8 * n) * δ ^ 256 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ hz ∈ goodVk, ∑ hu : Fin 4 → PairG p n, G4 hu hz :=
          Finset.sum_le_sum hinner_ge
      _ ≤ ∑ hz : (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p) × (Fin k → ZMod p),
            ∑ hu : Fin 4 → PairG p n, G4 hu hz := hgood_sum
  refine le_trans ?_ hmain
  set gc : ℝ := (goodVk.card : ℝ)
  have hpow4 : (p : ℝ) ^ (4 * ((n + n) + k)) = (p : ℝ) ^ (8 * n) * (p : ℝ) ^ (4 * k) := by
    rw [← pow_add]; congr 1; omega
  have hpowk : (p : ℝ) ^ (4 * k) = (p : ℝ) ^ (3 * k) * (p : ℝ) ^ k := by
    rw [← pow_add]; congr 1; omega
  have hfrac : 1 - 56 * ((p : ℝ) ^ k)⁻¹ ≤ gc * ((p : ℝ) ^ (4 * k))⁻¹ := by
    have := mul_le_mul_of_nonneg_right hgood_card (inv_nonneg.mpr (le_of_lt (p_pow_pos (p := p) (4 * k))))
    refine le_trans (le_of_eq ?_) this
    rw [hpowk]
    field_simp [ne_of_gt (p_pow_pos (3 * k) (p := p)), ne_of_gt (p_pow_pos k (p := p))]
  have hsimp : ((p : ℝ) ^ (4 * ((n + n) + k)))⁻¹ * (gc * ((p : ℝ) ^ (8 * n) * δ ^ 256)) =
      (gc * ((p : ℝ) ^ (4 * k))⁻¹) * δ ^ 256 := by
    rw [hpow4]
    field_simp [ne_of_gt (p_pow_pos (8 * n) (p := p)), ne_of_gt (p_pow_pos (4 * k) (p := p))]
  rw [hsimp]
  have hδ256_le1 : δ ^ 256 ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
  have hδ256_pos : 0 ≤ δ ^ 256 := by positivity
  calc δ ^ 256 - 56 * ((p : ℝ) ^ k)⁻¹
      ≤ δ ^ 256 - 56 * ((p : ℝ) ^ k)⁻¹ * δ ^ 256 := by
          have : 56 * ((p : ℝ) ^ k)⁻¹ * δ ^ 256 ≤ 56 * ((p : ℝ) ^ k)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hδ256_le1 (by positivity)
          linarith
    _ = (1 - 56 * ((p : ℝ) ^ k)⁻¹) * δ ^ 256 := by ring
    _ ≤ (gc * ((p : ℝ) ^ (4 * k))⁻¹) * δ ^ 256 :=
        mul_le_mul_of_nonneg_right hfrac hδ256_pos

/-- Chernoff tail bound for a single degree-≤ 2 evaluation map `g` on the padded space. -/
private lemma padded_chernoff_single (n k ℓ : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (Γ η : ℝ) (hη0 : 0 < η) (hη_half : η < 1 / 2)
    (hℓ : ((p : ℝ) ^ ℓ)⁻¹ ≤ η / 4)
    (hΓ_bound : ∀ Q : Fin n → MvPolynomial (Fin (n + n)) (ZMod p), (∀ i, (Q i).totalDegree ≤ 2) →
      ((p : ℝ) ^ (2 * n))⁻¹ * ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
        wWeight n f (h₁, h₂) (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Q i)) ≤ Γ)
    (g : PadX p n k → PadY p n ℓ)
    (hg : g ∈ quadEvalSet (p := p) ((n + n) + k) ((n + 1) + ℓ)) :
    ∑ a : PadX p n k → PadY p n ℓ,
      (if Γ + 2 * η < ((Finset.univ.filter (fun x : PadX p n k => a x = g x)).card : ℝ) /
          (p : ℝ) ^ ((n + n) + k)
       then (∏ x : PadX p n k, padWeight n k ℓ f x (a x)) else 0) ≤
      Real.exp (-(η ^ 2 / 2) * (p : ℝ) ^ (2 * n + k)) := by
  let P : (PadX p n k → PadY p n ℓ) → ℝ := fun a => ∏ x : PadX p n k, padWeight n k ℓ f x (a x)
  have hP_nonneg : ∀ a : PadX p n k → PadY p n ℓ, 0 ≤ P a :=
    fun a => Finset.prod_nonneg (fun x _ => padWeight_nonneg n k ℓ f hf x (a x))
  obtain ⟨Qg, hQg_deg, hQg_eval⟩ := poly_of_mem_quadEvalSet hg
  let qx : PadX p n k → ℝ := fun x => padWeight n k ℓ f x (g x)
  have hqx_nonneg : ∀ x : PadX p n k, 0 ≤ qx x := fun x => padWeight_nonneg n k ℓ f hf x (g x)
  have hqx_le1 : ∀ x : PadX p n k, qx x ≤ 1 := fun x => by
    calc padWeight n k ℓ f x (g x) ≤ ∑ y : PadY p n ℓ, padWeight n k ℓ f x y :=
          Finset.single_le_sum (fun y _ => padWeight_nonneg n k ℓ f hf x y) (Finset.mem_univ (g x))
      _ = 1 := padWeight_sum n k ℓ f x
  have havg_qx : ((p : ℝ) ^ ((n + n) + k))⁻¹ * ∑ x : PadX p n k, qx x ≤ Γ + η / 4 := by
    have hslice : ∀ z : Fin k → ZMod p,
        ((p : ℝ) ^ (2 * n))⁻¹ * ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
          qx ((padEquivX p n k).symm ((h₁, h₂), z)) ≤ Γ + ((p : ℝ) ^ ℓ)⁻¹ := by
      intro z
      have hex : ∀ i : Fin n, ∃ Qi : MvPolynomial (Fin (n + n)) (ZMod p),
          Qi.totalDegree ≤ 2 ∧
          ∀ u : Fin (n + n) → ZMod p,
            MvPolynomial.eval u Qi =
              MvPolynomial.eval (Fin.append u z) (Qg (Fin.castAdd ℓ (Fin.castAdd 1 i))) :=
        fun i => restrict_quad_slice (Qg (Fin.castAdd ℓ (Fin.castAdd 1 i))) (hQg_deg _) z
      choose Qz hQz_deg hQz_eval using hex
      have hpt : ∀ h₁ h₂ : Fin n → ZMod p,
          qx ((padEquivX p n k).symm ((h₁, h₂), z)) ≤
            wWeight n f (h₁, h₂) (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Qz i)) +
              ((p : ℝ) ^ ℓ)⁻¹ := by
        intro h₁ h₂
        let x : PadX p n k := (padEquivX p n k).symm ((h₁, h₂), z)
        have hx_eq : x = Fin.append (Fin.append h₁ h₂) z := rfl
        have hg1 : (padEquivY p n ℓ (g x)).1.1 =
            (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Qz i)) := by
          funext i
          rw [hQz_eval i (Fin.append h₁ h₂), ← hx_eq, hQg_eval x]
          rfl
        simp only [qx, padWeight, (padEquivX p n k).apply_symm_apply, padWeightY]
        split_ifs
        · rw [hg1]; linarith [inv_nonneg.mpr (le_of_lt (p_pow_pos (p := p) ℓ))]
        · have hrem_le1 : 1 - ∑ ξ : Fin n → ZMod p, wWeight n f (h₁, h₂) ξ ≤ 1 := by
            linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n → ZMod p)))
              (fun ξ _ => wWeight_nonneg n f (h₁, h₂) ξ)]
          have hr : (1 - ∑ ξ : Fin n → ZMod p, wWeight n f (h₁, h₂) ξ) * ((p : ℝ) ^ ℓ)⁻¹ ≤
              1 * ((p : ℝ) ^ ℓ)⁻¹ :=
            mul_le_mul_of_nonneg_right hrem_le1 (inv_nonneg.mpr (le_of_lt (p_pow_pos ℓ)))
          linarith [wWeight_nonneg n f (h₁, h₂) (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Qz i))]
        · linarith [wWeight_nonneg n f (h₁, h₂) (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Qz i)),
            inv_nonneg.mpr (le_of_lt (p_pow_pos (p := p) ℓ))]
      calc ((p : ℝ) ^ (2 * n))⁻¹ * ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
            qx ((padEquivX p n k).symm ((h₁, h₂), z))
          ≤ ((p : ℝ) ^ (2 * n))⁻¹ * ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
              (wWeight n f (h₁, h₂) (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Qz i)) +
                ((p : ℝ) ^ ℓ)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun h₁ _ => Finset.sum_le_sum (fun h₂ _ => hpt h₁ h₂)))
              (inv_nonneg.mpr (le_of_lt (p_pow_pos (2 * n))))
        _ = (((p : ℝ) ^ (2 * n))⁻¹ * ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
              wWeight n f (h₁, h₂) (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Qz i))) +
            ((p : ℝ) ^ ℓ)⁻¹ := by
            simp_rw [Finset.sum_add_distrib]
            rw [mul_add]
            congr 1
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_vec, Nat.cast_pow,
              ← mul_assoc]
            have h2n : (p : ℝ) ^ (2 * n) = (p : ℝ) ^ n * (p : ℝ) ^ n := by
              rw [← pow_add]; congr 1; omega
            rw [h2n]
            field_simp [ne_of_gt (p_pow_pos n (p := p))]
        _ ≤ Γ + ((p : ℝ) ^ ℓ)⁻¹ := by linarith [hΓ_bound Qz hQz_deg]
    have hsum_split : ∑ x : PadX p n k, qx x =
        ∑ z : Fin k → ZMod p, ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
          qx ((padEquivX p n k).symm ((h₁, h₂), z)) := by
      rw [← Fintype.sum_equiv (padEquivX p n k).symm (fun q => qx ((padEquivX p n k).symm q)) qx (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun z _ => Fintype.sum_prod_type _)
    rw [hsum_split]
    have hpowN : (p : ℝ) ^ ((n + n) + k) = (p : ℝ) ^ k * (p : ℝ) ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    calc ((p : ℝ) ^ ((n + n) + k))⁻¹ * ∑ z : Fin k → ZMod p, ∑ h₁ : Fin n → ZMod p,
          ∑ h₂ : Fin n → ZMod p, qx ((padEquivX p n k).symm ((h₁, h₂), z))
        = ((p : ℝ) ^ k)⁻¹ * ∑ z : Fin k → ZMod p, (((p : ℝ) ^ (2 * n))⁻¹ *
            ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
              qx ((padEquivX p n k).symm ((h₁, h₂), z))) := by
          rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, hpowN]
      _ ≤ ((p : ℝ) ^ k)⁻¹ * ∑ _z : Fin k → ZMod p, (Γ + ((p : ℝ) ^ ℓ)⁻¹) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun z _ => hslice z))
            (inv_nonneg.mpr (le_of_lt (p_pow_pos k)))
      _ = Γ + ((p : ℝ) ^ ℓ)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_vec, Nat.cast_pow,
            ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (p_pow_pos k)), one_mul]
      _ ≤ Γ + η / 4 := by linarith
  -- Chernoff with t = η / 2
  set t : ℝ := η / 2
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by simp only [t]; linarith
  let ind : PadX p n k → PadY p n ℓ → ℝ := fun x y => if y = g x then t else 0
  let hitFn : (PadX p n k → PadY p n ℓ) → ℝ := fun a =>
    ((Finset.univ.filter (fun x : PadX p n k => a x = g x)).card : ℝ) / (p : ℝ) ^ ((n + n) + k)
  have hmgf : ∑ a : PadX p n k → PadY p n ℓ, P a * Real.exp (t * (p : ℝ) ^ ((n + n) + k) * hitFn a) ≤
      Real.exp ((p : ℝ) ^ ((n + n) + k) * (t * (Γ + η / 4) + t ^ 2)) := by
    have hhit_exp : ∀ a : PadX p n k → PadY p n ℓ,
        t * (p : ℝ) ^ ((n + n) + k) * hitFn a = ∑ x : PadX p n k, ind x (a x) := by
      intro a
      simp only [hitFn, ind]
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have hne : (p : ℝ) ^ ((n + n) + k) ≠ 0 := ne_of_gt (p_pow_pos _)
      rw [mul_assoc, mul_div_cancel₀ _ hne, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => by split_ifs <;> ring)
    simp_rw [hhit_exp]
    have hexp_eq : ∑ a : PadX p n k → PadY p n ℓ, P a * Real.exp (∑ x : PadX p n k, ind x (a x)) =
        ∏ x : PadX p n k, ∑ y : PadY p n ℓ, padWeight n k ℓ f x y * Real.exp (ind x y) :=
      prod_weight_exp (padWeight n k ℓ f) ind
    rw [hexp_eq]
    have hfac : ∀ x : PadX p n k, ∑ y : PadY p n ℓ, padWeight n k ℓ f x y * Real.exp (ind x y) ≤
        Real.exp (qx x * t + t ^ 2) := by
      intro x
      have hsplit : ∑ y : PadY p n ℓ, padWeight n k ℓ f x y * Real.exp (ind x y) =
          qx x * Real.exp t + (1 - qx x) := by
        have h1 : ∀ y : PadY p n ℓ, padWeight n k ℓ f x y * Real.exp (ind x y) =
            padWeight n k ℓ f x y + (if y = g x then padWeight n k ℓ f x y * (Real.exp t - 1) else 0) := by
          intro y; simp only [ind]; split_ifs
          · ring
          · rw [Real.exp_zero, mul_one, add_zero]
        simp_rw [h1]
        rw [Finset.sum_add_distrib, padWeight_sum n k ℓ f x]
        have hgx : ∑ y : PadY p n ℓ, (if y = g x then padWeight n k ℓ f x y * (Real.exp t - 1) else 0) =
            qx x * (Real.exp t - 1) := by
          rw [Finset.sum_eq_single (g x)]
          · simp only [ite_true, qx]
          · intro y _ hne; simp only [hne, ite_false]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hgx]; ring
      rw [hsplit]
      exact chernoff_factor_bound ht0 ht1 (hqx_nonneg x) (hqx_le1 x)
    calc ∏ x : PadX p n k, ∑ y : PadY p n ℓ, padWeight n k ℓ f x y * Real.exp (ind x y)
        ≤ ∏ x : PadX p n k, Real.exp (qx x * t + t ^ 2) :=
          Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg (fun y _ =>
            mul_nonneg (padWeight_nonneg n k ℓ f hf x y) (le_of_lt (Real.exp_pos _))))
            (fun x _ => hfac x)
      _ = Real.exp (∑ x : PadX p n k, (qx x * t + t ^ 2)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp ((p : ℝ) ^ ((n + n) + k) * (t * (Γ + η / 4) + t ^ 2)) := by
          rw [Real.exp_le_exp]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            card_vec, Nat.cast_pow, ← Finset.sum_mul]
          have hqx_sum : ∑ x : PadX p n k, qx x ≤ (p : ℝ) ^ ((n + n) + k) * (Γ + η / 4) := by
            have := mul_le_mul_of_nonneg_left havg_qx (le_of_lt (p_pow_pos (p := p) ((n + n) + k)))
            rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (p_pow_pos (p := p) ((n + n) + k))), one_mul] at this
          nlinarith
  have hmarkov : Real.exp (t * (p : ℝ) ^ ((n + n) + k) * (Γ + 2 * η)) *
        ∑ a : PadX p n k → PadY p n ℓ, (if Γ + 2 * η < hitFn a then P a else 0) ≤
      ∑ a : PadX p n k → PadY p n ℓ, P a * Real.exp (t * (p : ℝ) ^ ((n + n) + k) * hitFn a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun a _ => ?_)
    split_ifs with hgt
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hP_nonneg a)
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (by positivity)
    · rw [mul_zero]
      exact mul_nonneg (hP_nonneg a) (le_of_lt (Real.exp_pos _))
  have hdiv : ∑ a : PadX p n k → PadY p n ℓ, (if Γ + 2 * η < hitFn a then P a else 0) ≤
      Real.exp ((p : ℝ) ^ ((n + n) + k) * (t * (Γ + η / 4) + t ^ 2) -
        t * (p : ℝ) ^ ((n + n) + k) * (Γ + 2 * η)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact le_trans hmarkov hmgf
  refine le_trans hdiv ?_
  rw [Real.exp_le_exp]
  rw [show (n + n) + k = 2 * n + k by omega]
  have hp_pos : 0 < (p : ℝ) ^ (2 * n + k) := p_pow_pos (p := p) (2 * n + k)
  have hcoef : (t * (Γ + η / 4) + t ^ 2) - t * (Γ + 2 * η) ≤ -(η ^ 2 / 2) := by
    simp only [t]; nlinarith
  nlinarith

private lemma choose_pad_params (n : ℕ) (η : ℝ) (hη0 : 0 < η) :
    ∃ ℓ k : ℕ,
      ((p : ℝ) ^ ℓ)⁻¹ ≤ η / 4 ∧
      56 * ((p : ℝ) ^ k)⁻¹ ≤ η / 3 ∧
      (p : ℝ) ^ ((n + 1 + ℓ) * (2 * n + k + 1) ^ 2) *
        Real.exp (-(η ^ 2 / 2) * (p : ℝ) ^ (2 * n + k)) ≤ η / 3 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ((p : ℝ) ^ ℓ)⁻¹ ≤ η / 4 := by
    refine ⟨Nat.ceil (4 / η), ?_⟩
    have h1 : 4 / η ≤ (Nat.ceil (4 / η) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / η) : ℝ) ≤ (p : ℝ) ^ Nat.ceil (4 / η) := by
      have hm : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := by
        intro m; induction m with
        | zero => norm_num
        | succ m ih =>
          have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          push_cast; rw [pow_succ]; linarith
      exact le_trans (hm _) (pow_le_pow_left₀ (by norm_num) hp2 _)
    rw [inv_le_comm₀ (p_pow_pos _) (by positivity)]
    exact le_trans (le_of_eq (by field_simp [ne_of_gt hη0])) (le_trans h1 h2)
  let Aconst : ℝ := ((n + 1 + ℓ : ℕ) : ℝ) * Real.log (p : ℝ)
  have hA_nonneg : 0 ≤ Aconst :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  let cconst : ℝ := η ^ 2 / 2
  have hc_pos : 0 < cconst := by positivity
  let B : ℝ := max (Aconst * (2 * (n : ℝ) + 2) ^ 2 + |Real.log (3 / η)| + 1) (168 / η)
  let k : ℕ := max 10 (Nat.ceil (B / cconst) + Nat.ceil (168 / η) + 1)
  have hk10 : 10 ≤ k := le_max_left _ _
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 10) hk10
  have hk_pow2 : ((k : ℝ) ^ 3) ≤ (p : ℝ) ^ (2 * n + k) := by
    have h1 : (k : ℝ) ^ 3 ≤ (2 : ℝ) ^ k := by exact_mod_cast cube_lt_two_pow k hk10
    have h2 : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hp2 k
    have h3 : (p : ℝ) ^ k ≤ (p : ℝ) ^ (2 * n + k) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_add_left k (2 * n))
    exact le_trans h1 (le_trans h2 h3)
  refine ⟨ℓ, k, hℓ, ?_, ?_⟩
  · have hk_big : 168 / η ≤ (k : ℝ) := by
      have : Nat.ceil (168 / η) ≤ k := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    have hpk : (k : ℝ) ≤ (p : ℝ) ^ k := by
      have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have h1 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
      have h2 : (k : ℝ) ^ 3 ≤ (2 : ℝ) ^ k := by exact_mod_cast cube_lt_two_pow k hk10
      have h3 : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hp2 k
      exact le_trans h1 (le_trans h2 h3)
    have h168 : 168 / η ≤ (p : ℝ) ^ k := le_trans hk_big hpk
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := p_pow_pos k
    rw [mul_comm, ← div_eq_inv_mul, div_le_div_iff₀ hpk_pos (by norm_num)]
    have : 168 ≤ (p : ℝ) ^ k * η := (div_le_iff₀ hη0).mp h168
    linarith
  · have hlog_eq : (p : ℝ) ^ ((n + 1 + ℓ) * (2 * n + k + 1) ^ 2) =
        Real.exp (Aconst * ((2 * n + k + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos p_pos]
      congr 1; simp only [Aconst]; push_cast; ring
    rw [hlog_eq, ← Real.exp_add]
    have htarget : Real.exp (-Real.log (3 / η)) = η / 3 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [← htarget, Real.exp_le_exp]
    have hquad : ((2 * n + k + 1 : ℕ) : ℝ) ≤ (2 * (n : ℝ) + 2) * (k : ℝ) := by
      push_cast; nlinarith
    have hquad2 : ((2 * n + k + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (n : ℝ) + 2) ^ 2 * (k : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hquad 2
      simpa only [mul_pow] using this
    have hA_le : Aconst * ((2 * n + k + 1 : ℕ) : ℝ) ^ 2 ≤
        Aconst * (2 * (n : ℝ) + 2) ^ 2 * (k : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hquad2 hA_nonneg
      linarith
    have hk_B : B / cconst ≤ (k : ℝ) := by
      have : Nat.ceil (B / cconst) ≤ k := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    have hBk : B ≤ cconst * (k : ℝ) := by
      rw [mul_comm]; exact (div_le_iff₀ hc_pos).mp hk_B
    have hB1 : Aconst * (2 * (n : ℝ) + 2) ^ 2 + |Real.log (3 / η)| + 1 ≤ B := le_max_left _ _
    have hlog_le : Real.log (3 / η) ≤ |Real.log (3 / η)| := le_abs_self _
    have hk2_ge : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hc_mul : B * (k : ℝ) ^ 2 ≤ cconst * (k : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right hBk (sq_nonneg (k : ℝ))
      linarith
    have hmain : Aconst * (2 * (n : ℝ) + 2) ^ 2 * (k : ℝ) ^ 2 + Real.log (3 / η) ≤
        cconst * (p : ℝ) ^ (2 * n + k) := by
      have h1 : Aconst * (2 * (n : ℝ) + 2) ^ 2 * (k : ℝ) ^ 2 + Real.log (3 / η) ≤
          B * (k : ℝ) ^ 2 := by
        have : (|Real.log (3 / η)| + 1) * (1 : ℝ) ≤ (|Real.log (3 / η)| + 1) * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hk2_ge (by positivity)
        nlinarith
      exact le_trans h1 (le_trans hc_mul (mul_le_mul_of_nonneg_left hk_pow2 (le_of_lt hc_pos)))
    simp only [cconst] at hmain
    linarith

/-- Single-`η` step of `reverse_weighted_agreement`: for any `0 < η < min(c0, 1/2)` with `c0 = δ^256`,
    the padded random-sampling + Chernoff union bound yields `d * (c0 - η)^E ≤ Γ + 2η`. -/
private lemma reverse_weighted_agreement_step
    (d E : ℝ) (hd0 : 0 < d) (hE0 : 0 < E)
    (hagr : ∀ (n' m' : ℕ) (a : (Fin n' → ZMod p) → Fin m' → ZMod p),
      let V := Fin n' → ZMod p
      let ok := fun z : V × (Fin 3 → V) =>
        (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) a z.1 = 0
      ∃ Q : Fin m' → MvPolynomial (Fin n') (ZMod p), (∀ i, (Q i).totalDegree ≤ 2) ∧
        d * (((Finset.univ.filter ok).card : ℝ) / (p : ℝ) ^ (4 * n')) ^ E ≤
          ((Finset.univ.filter (fun x => ∀ i, a x i = MvPolynomial.eval x (Q i))).card : ℝ) /
            (p : ℝ) ^ n')
    (n : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (δ c0 : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc0_eq : c0 = δ ^ 256)
    (hU3_avg : δ ^ 256 ≤
      ((p : ℝ) ^ (9 * n))⁻¹ * ∑ r : Fin n → ZMod p, (u3Sum (phiR n f r)).re)
    (Γ : ℝ)
    (hΓ_bound : ∀ Q : Fin n → MvPolynomial (Fin (n + n)) (ZMod p),
      (∀ i, (Q i).totalDegree ≤ 2) →
      ((p : ℝ) ^ (2 * n))⁻¹ * ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
        wWeight n f (h₁, h₂) (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Q i)) ≤ Γ)
    (η : ℝ) (hη0 : 0 < η) (hη_d : η < c0) (hη_half : η < 1 / 2) :
    d * (c0 - η) ^ E ≤ Γ + 2 * η := by
  obtain ⟨ℓ, k, hℓ, hk_coll, hk_union⟩ := choose_pad_params (p := p) n η hη0
  let P : (PadX p n k → PadY p n ℓ) → ℝ := fun a => ∏ x : PadX p n k, padWeight n k ℓ f x (a x)
  have hP_nonneg : ∀ a : PadX p n k → PadY p n ℓ, 0 ≤ P a :=
    fun a => Finset.prod_nonneg (fun x _ => padWeight_nonneg n k ℓ f hf x (a x))
  have hP_sum : ∑ a : PadX p n k → PadY p n ℓ, P a = 1 := by
    have h := prod_weight_exp (padWeight n k ℓ f) (fun _ _ => (0 : ℝ))
    simp only [Finset.sum_const_zero, Real.exp_zero, mul_one] at h
    rw [show (∑ a : PadX p n k → PadY p n ℓ, P a) =
        ∏ x : PadX p n k, ∑ y : PadY p n ℓ, padWeight n k ℓ f x y from h]
    exact Finset.prod_eq_one (fun x _ => padWeight_sum n k ℓ f x)
  let succFn : (PadX p n k → PadY p n ℓ) → ℝ := fun a =>
    ((Finset.univ.filter (fun z : PadX p n k × (Fin 3 → PadX p n k) =>
      (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) a z.1 = 0)).card : ℝ) /
      (p : ℝ) ^ (4 * ((n + n) + k))
  have hsucc_le1 : ∀ a : PadX p n k → PadY p n ℓ, succFn a ≤ 1 := by
    intro a
    refine (div_le_one (p_pow_pos (4 * ((n + n) + k)))).mpr ?_
    have hle : (Finset.univ.filter (fun z : PadX p n k × (Fin 3 → PadX p n k) =>
        (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) a z.1 = 0)).card ≤
        Fintype.card (PadX p n k × (Fin 3 → PadX p n k)) := by
      rw [← Finset.card_univ]
      exact Finset.card_filter_le _ _
    have hc : Fintype.card (PadX p n k × (Fin 3 → PadX p n k)) = p ^ (4 * ((n + n) + k)) := by
      simp only [PadX, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, ZMod.card,
        Finset.prod_const, Finset.card_univ, ← pow_mul, ← pow_add]
      exact congrArg (HPow.hPow p) (by omega)
    rw [hc] at hle
    exact_mod_cast hle
  have hE_succ : c0 - η / 3 ≤ ∑ a : PadX p n k → PadY p n ℓ, P a * succFn a := by
    have hps := padded_expected_success n k ℓ f hf δ hδ0 hδ1 hU3_avg
    rw [← hc0_eq] at hps
    dsimp only [P, succFn]
    exact le_trans (by linarith) hps
  let hitFn : (PadX p n k → PadY p n ℓ) → (PadX p n k → PadY p n ℓ) → ℝ := fun a g =>
    ((Finset.univ.filter (fun x : PadX p n k => a x = g x)).card : ℝ) / (p : ℝ) ^ ((n + n) + k)
  let isBad : (PadX p n k → PadY p n ℓ) → Prop := fun a =>
    ∃ g ∈ quadEvalSet (p := p) ((n + n) + k) ((n + 1) + ℓ), Γ + 2 * η < hitFn a g
  have hBad_mass : ∑ a : PadX p n k → PadY p n ℓ, (if isBad a then P a else 0) ≤ η / 3 := by
    let S := quadEvalSet (p := p) ((n + n) + k) ((n + 1) + ℓ)
    have hpt_bad : ∀ a : PadX p n k → PadY p n ℓ,
        (if isBad a then P a else 0) ≤
          ∑ g ∈ S, if Γ + 2 * η < hitFn a g then P a else 0 := by
      intro a
      by_cases ha : isBad a
      · simp only [ha, ite_true]
        rcases ha with ⟨g₀, hg₀, hgt⟩
        have hle := Finset.single_le_sum (s := S)
          (f := fun g => if Γ + 2 * η < hitFn a g then P a else 0)
          (fun g _ => by split_ifs; exact hP_nonneg a; exact le_refl 0) hg₀
        simpa only [hgt, ite_true] using hle
      · simp only [ha, ite_false]
        exact Finset.sum_nonneg (fun g _ => by split_ifs; exact hP_nonneg a; exact le_refl 0)
    calc ∑ a : PadX p n k → PadY p n ℓ, (if isBad a then P a else 0)
        ≤ ∑ a : PadX p n k → PadY p n ℓ, ∑ g ∈ S, if Γ + 2 * η < hitFn a g then P a else 0 :=
          Finset.sum_le_sum (fun a _ => hpt_bad a)
      _ = ∑ g ∈ S, ∑ a : PadX p n k → PadY p n ℓ, if Γ + 2 * η < hitFn a g then P a else 0 :=
          Finset.sum_comm
      _ ≤ ∑ _g ∈ S, Real.exp (-(η ^ 2 / 2) * (p : ℝ) ^ (2 * n + k)) :=
          Finset.sum_le_sum (fun g hg => by
            dsimp only [hitFn, P]
            exact padded_chernoff_single n k ℓ f hf Γ η hη0 hη_half hℓ hΓ_bound g hg)
      _ = (S.card : ℝ) * Real.exp (-(η ^ 2 / 2) * (p : ℝ) ^ (2 * n + k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) ^ ((n + 1 + ℓ) * (2 * n + k + 1) ^ 2) *
            Real.exp (-(η ^ 2 / 2) * (p : ℝ) ^ (2 * n + k)) := by
          have hcard := quadEvalSet_card_le (p := p) ((n + n) + k) ((n + 1) + ℓ)
          have hNM : ((n + 1) + ℓ) * (((n + n) + k) + 1) ^ 2 =
              (n + 1 + ℓ) * (2 * n + k + 1) ^ 2 := by ring
          rw [hNM] at hcard
          exact mul_le_mul_of_nonneg_right hcard (le_of_lt (Real.exp_pos _))
      _ ≤ η / 3 := hk_union
  have hex_a0 : ∃ a₀ : PadX p n k → PadY p n ℓ, ¬ isBad a₀ ∧ c0 - η ≤ succFn a₀ := by
    by_contra hall
    push Not at hall
    have hpt_all : ∀ a : PadX p n k → PadY p n ℓ,
        P a * succFn a ≤ (if isBad a then P a else 0) + (c0 - η) * P a := by
      intro a
      by_cases ha : isBad a
      · simp only [ha, ite_true]
        have h1 : P a * succFn a ≤ P a * 1 :=
          mul_le_mul_of_nonneg_left (hsucc_le1 a) (hP_nonneg a)
        have h2 : 0 ≤ (c0 - η) * P a := mul_nonneg (by linarith) (hP_nonneg a)
        linarith
      · simp only [ha, ite_false, zero_add]
        rw [mul_comm (c0 - η)]
        exact mul_le_mul_of_nonneg_left (le_of_lt (hall a ha)) (hP_nonneg a)
    have htot : ∑ a : PadX p n k → PadY p n ℓ, P a * succFn a ≤
        (∑ a : PadX p n k → PadY p n ℓ, if isBad a then P a else 0) +
        (c0 - η) * ∑ a : PadX p n k → PadY p n ℓ, P a := by
      calc ∑ a : PadX p n k → PadY p n ℓ, P a * succFn a
          ≤ ∑ a : PadX p n k → PadY p n ℓ, ((if isBad a then P a else 0) + (c0 - η) * P a) :=
            Finset.sum_le_sum (fun a _ => hpt_all a)
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hP_sum, mul_one] at htot
    linarith
  obtain ⟨a₀, ha₀_good, ha₀_succ⟩ := hex_a0
  obtain ⟨Qt, hQt_deg, hQt_hit⟩ := hagr ((n + n) + k) ((n + 1) + ℓ) a₀
  let gt : PadX p n k → PadY p n ℓ := fun x j => MvPolynomial.eval x (Qt j)
  have hgt_mem : gt ∈ quadEvalSet (p := p) ((n + n) + k) ((n + 1) + ℓ) :=
    mem_quadEvalSet_of_deg_le_two Qt hQt_deg
  have hhit_le : hitFn a₀ gt ≤ Γ + 2 * η := by
    by_contra hgt
    push Not at hgt
    exact ha₀_good ⟨gt, hgt_mem, hgt⟩
  have hhit_eq : ((Finset.univ.filter (fun x : PadX p n k =>
        ∀ i, a₀ x i = MvPolynomial.eval x (Qt i))).card : ℝ) /
      (p : ℝ) ^ ((n + n) + k) = hitFn a₀ gt := by
    dsimp only [hitFn, gt]
    apply congrArg (fun m : ℕ => (m : ℝ) / (p : ℝ) ^ ((n + n) + k))
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
  rw [hhit_eq] at hQt_hit
  have hrpow_mono : (c0 - η) ^ E ≤ (succFn a₀) ^ E :=
    Real.rpow_le_rpow (le_of_lt (sub_pos.mpr hη_d)) ha₀_succ (le_of_lt hE0)
  have hmul := mul_le_mul_of_nonneg_left hrpow_mono (le_of_lt hd0)
  exact le_trans hmul (le_trans hQt_hit hhit_le)

/-- Reverse Part 1 main theorem: `U^4` lower bound + `agr d E` yields weighted quadratic agreement
    `d * δ ^ (256 * E) ≤ 𝔼_{h₁, h₂} w(h₁, h₂, Q(h₁, h₂))`. -/
lemma reverse_weighted_agreement
    (d E : ℝ) (hd0 : 0 < d) (_hd1 : d ≤ 1) (hE0 : 0 < E)
    (hagr : ∀ (n' m' : ℕ) (a : (Fin n' → ZMod p) → Fin m' → ZMod p),
      let V := Fin n' → ZMod p
      let ok := fun z : V × (Fin 3 → V) =>
        (List.ofFn z.2).foldr (fun u g x => g (x + u) - g x) a z.1 = 0
      ∃ Q : Fin m' → MvPolynomial (Fin n') (ZMod p), (∀ i, (Q i).totalDegree ≤ 2) ∧
        d * (((Finset.univ.filter ok).card : ℝ) / (p : ℝ) ^ (4 * n')) ^ E ≤
          ((Finset.univ.filter (fun x => ∀ i, a x i = MvPolynomial.eval x (Q i))).card : ℝ) /
            (p : ℝ) ^ n')
    (n : ℕ) (f : (Fin n → ZMod p) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hU4 : δ ^ (2 ^ (3 + 1) : ℕ) ≤
      ((((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ *
        ∑ x : Fin n → ZMod p, ∑ h : Fin (3 + 1) → Fin n → ZMod p,
          (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f x).re) :
    ∃ Q : Fin n → MvPolynomial (Fin (n + n)) (ZMod p),
      (∀ i, (Q i).totalDegree ≤ 2) ∧
      d * δ ^ (256 * E) ≤
        ((p : ℝ) ^ (2 * n))⁻¹ *
          ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
            wWeight n f (h₁, h₂) (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Q i)) := by
  let avgW : ((Fin (n + n) → ZMod p) → (Fin n → ZMod p)) → ℝ := fun g =>
    ((p : ℝ) ^ (2 * n))⁻¹ * ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
      wWeight n f (h₁, h₂) (g (Fin.append h₁ h₂))
  have hQne : (quadEvalSet (p := p) (n + n) n).Nonempty :=
    ⟨evalQuadParams (fun _ => (0, 0, fun _ _ => 0)),
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨gMax, hgMax_mem, hgMax_ge⟩ :=
    Finset.exists_max_image (quadEvalSet (p := p) (n + n) n) avgW hQne
  let Γ : ℝ := avgW gMax
  have hΓ_bound : ∀ Q : Fin n → MvPolynomial (Fin (n + n)) (ZMod p),
      (∀ i, (Q i).totalDegree ≤ 2) →
      ((p : ℝ) ^ (2 * n))⁻¹ * ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
        wWeight n f (h₁, h₂) (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Q i)) ≤ Γ :=
    fun Q hQ => hgMax_ge (fun x i => MvPolynomial.eval x (Q i)) (mem_quadEvalSet_of_deg_le_two Q hQ)
  have hU3_avg : δ ^ 256 ≤
      ((p : ℝ) ^ (9 * n))⁻¹ * ∑ r : Fin n → ZMod p, (u3Sum (phiR n f r)).re :=
    avg_U3_phiR_ge n f hf δ hδ0 hU4
  -- Take η → 0⁺ via an abstracted `c0 = δ ^ 256` to avoid deep `npowRec 256` unfolding
  obtain ⟨c0, hc0_eq⟩ : ∃ c0 : ℝ, c0 = δ ^ 256 := ⟨δ ^ 256, rfl⟩
  have hΓ_ge : d * δ ^ (256 * E) ≤ Γ := by
    have hc0_pos : 0 < c0 := by
      have h16 : (δ ^ 16) ^ 16 = δ ^ 256 := by ring
      rw [hc0_eq, ← h16]
      exact pow_pos (pow_pos hδ0 16) 16
    obtain ⟨M0, hM0_pos, hM0_d, hM0_half⟩ :
        ∃ M0 : ℝ, 0 < M0 ∧ M0 ≤ c0 ∧ M0 ≤ 1 / 2 := by
      by_cases h : c0 ≤ 1 / 2
      · exact ⟨c0, hc0_pos, le_refl _, h⟩
      · exact ⟨1 / 2, by norm_num, le_of_not_ge h, le_refl _⟩
    let ηseq : ℕ → ℝ := fun m => M0 / ((m : ℝ) + 2)
    have hη_tend : Filter.Tendsto ηseq Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have hL_cont : ContinuousAt (fun η : ℝ => d * (c0 - η) ^ E) 0 := by
      have hsub : ContinuousAt (fun η : ℝ => c0 - η) 0 :=
        continuousAt_const.sub continuousAt_id
      have hrp : ContinuousAt (fun t : ℝ => t ^ E) (c0 - 0) :=
        Real.continuousAt_rpow_const (c0 - 0) E
          (Or.inl (by simp [ne_of_gt hc0_pos]))
      exact continuousAt_const.mul (hrp.comp hsub)
    have hR_cont : ContinuousAt (fun η : ℝ => Γ + 2 * η) 0 :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have hle_lim : d * (c0 - 0) ^ E ≤ Γ + 2 * 0 :=
      le_of_tendsto_of_tendsto (hL_cont.tendsto.comp hη_tend) (hR_cont.tendsto.comp hη_tend)
        (Filter.Eventually.of_forall fun m => by
          have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
          have hgt1 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          have hltM : ηseq m < M0 := (div_lt_iff₀ hm_pos).mpr (by nlinarith)
          exact reverse_weighted_agreement_step d E hd0 hE0 hagr n f hf δ c0 hδ0 hδ1 hc0_eq
            hU3_avg Γ hΓ_bound (ηseq m) (div_pos hM0_pos hm_pos)
            (lt_of_lt_of_le hltM hM0_d) (lt_of_lt_of_le hltM hM0_half))
    have heq : d * (c0 - 0) ^ E = d * δ ^ (256 * E) := by
      rw [sub_zero, hc0_eq, ← Real.rpow_natCast δ 256, ← Real.rpow_mul (le_of_lt hδ0)]
      norm_cast
    linarith
  obtain ⟨Q, hQ_deg, hQ_eval⟩ := poly_of_mem_quadEvalSet hgMax_mem
  refine ⟨Q, hQ_deg, ?_⟩
  have hEq : ((p : ℝ) ^ (2 * n))⁻¹ * ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
        wWeight n f (h₁, h₂) (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Q i)) = Γ := by
    change ((p : ℝ) ^ (2 * n))⁻¹ * ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
        wWeight n f (h₁, h₂) (fun i => MvPolynomial.eval (Fin.append h₁ h₂) (Q i)) =
      ((p : ℝ) ^ (2 * n))⁻¹ * ∑ h₁ : Fin n → ZMod p, ∑ h₂ : Fin n → ZMod p,
        wWeight n f (h₁, h₂) (gMax (Fin.append h₁ h₂))
    apply congrArg (HMul.hMul _)
    refine Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₂ _ => ?_))
    apply congrArg (wWeight n f (h₁, h₂))
    funext i
    exact hQ_eval (Fin.append h₁ h₂) i
  rw [hEq]
  exact hΓ_ge

end ReversePart1B

end Conjectures.BenGreen.U4AgreementAux
