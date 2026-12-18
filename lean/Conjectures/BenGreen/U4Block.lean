import Mathlib

open Finset
open scoped ComplexConjugate Classical

namespace U4BlockAux

noncomputable section

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (mem_insert_self a t)
    have hag : f a ≤ g a := hfg a (mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := prod_nonneg fun i hi => hf0 i (mem_insert_of_mem hi)
    have htg : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => hf0 i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi))
    exact mul_le_mul hag htg ht0 (ha0.trans hag)

/-! ### Part 1: Fourier Parseval & Line-Energy Averaging on `Fin k → ZMod p` -/

private def chi {p k : ℕ} [Fact p.Prime] (z y : Fin k → ZMod p) : ℂ :=
  ZMod.stdAddChar (∑ i, z i * y i)

private lemma chi_norm {p k : ℕ} [Fact p.Prime] (z y : Fin k → ZMod p) :
    ‖chi z y‖ = 1 := by
  simp [chi, ZMod.stdAddChar_apply]

private lemma chi_neg {p k : ℕ} [Fact p.Prime] (z y : Fin k → ZMod p) :
    ZMod.stdAddChar (-(∑ i, z i * y i)) = conj (chi z y) := by
  rw [← Complex.inv_eq_conj (chi_norm z y)]
  simp [chi, AddChar.map_neg_eq_inv]

private lemma chi_sub {p k : ℕ} [Fact p.Prime] (z y₁ y₂ : Fin k → ZMod p) :
    chi z (y₁ - y₂) = chi z y₁ * conj (chi z y₂) := by
  rw [← Complex.inv_eq_conj (chi_norm z y₂)]
  simp only [chi, Pi.sub_apply, mul_sub, sum_sub_distrib]
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]

private lemma orth_chi {p k : ℕ} [Fact p.Prime] (y : Fin k → ZMod p) :
    (∑ z : Fin k → ZMod p, chi z y) = if y = 0 then (p : ℂ) ^ k else 0 := by
  split
  · subst y
    simp [chi, AddChar.map_zero_eq_one, ZMod.card]
  · rename_i hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    let u : Fin k → ZMod p := Pi.single i 1
    have hu : chi u y ≠ 1 := by
      unfold chi
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
      apply ZMod.injective_stdAddChar.ne
      simpa [u, Pi.single_apply, ite_mul] using hi
    have he : (∑ z : Fin k → ZMod p, chi z y) * chi u y = ∑ z : Fin k → ZMod p, chi z y := by
      rw [sum_mul, ← Equiv.sum_comp (Equiv.addRight u) (fun z => chi z y)]
      refine sum_congr rfl fun z _ => ?_
      change chi z y * chi u y = chi (z + u) y
      simp only [chi, Pi.add_apply, add_mul, sum_add_distrib, AddChar.map_add_eq_mul]
    have h0 : (∑ z : Fin k → ZMod p, chi z y) * (chi u y - 1) = 0 := by
      rw [mul_sub, mul_one, he, sub_self]
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hu)

private lemma parseval_Y {p k : ℕ} [Fact p.Prime] (μ : (Fin k → ZMod p) → ℝ) :
    let F := fun z : Fin k → ZMod p =>
      ∑ y : Fin k → ZMod p, (μ y : ℂ) * ZMod.stdAddChar (-(∑ i, z i * y i))
    (∑ z : Fin k → ZMod p, ‖F z‖ ^ 2) = (p : ℝ) ^ k * ∑ y : Fin k → ZMod p, (μ y) ^ 2 := by
  intro F
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hnorm : ∀ z : Fin k → ZMod p,
      ((‖F z‖ : ℂ) ^ 2) =
        ∑ y₁ : Fin k → ZMod p, ∑ y₂ : Fin k → ZMod p,
          (μ y₁ : ℂ) * (μ y₂ : ℂ) * chi z (y₂ - y₁) := by
    intro z
    rw [← Complex.mul_conj', map_sum]
    simp only [F, map_mul, Complex.conj_ofReal, chi_neg, starRingEnd_self_apply]
    rw [sum_mul]
    refine sum_congr rfl fun y₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y₂ _ => ?_
    rw [chi_sub]
    ring
  calc
    (∑ z : Fin k → ZMod p, (‖F z‖ : ℂ) ^ 2)
        = ∑ z : Fin k → ZMod p, ∑ y₁ : Fin k → ZMod p, ∑ y₂ : Fin k → ZMod p,
            (μ y₁ : ℂ) * (μ y₂ : ℂ) * chi z (y₂ - y₁) := sum_congr rfl fun z _ => hnorm z
    _ = ∑ y₁ : Fin k → ZMod p, ∑ z : Fin k → ZMod p, ∑ y₂ : Fin k → ZMod p,
            (μ y₁ : ℂ) * (μ y₂ : ℂ) * chi z (y₂ - y₁) := sum_comm
    _ = ∑ y₁ : Fin k → ZMod p, ∑ y₂ : Fin k → ZMod p, ∑ z : Fin k → ZMod p,
            (μ y₁ : ℂ) * (μ y₂ : ℂ) * chi z (y₂ - y₁) :=
          sum_congr rfl fun _ _ => sum_comm
    _ = ∑ y₁ : Fin k → ZMod p, ∑ y₂ : Fin k → ZMod p,
            (μ y₁ : ℂ) * (μ y₂ : ℂ) * (if y₂ = y₁ then (p : ℂ) ^ k else 0) := by
          refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
          rw [← mul_sum, orth_chi]
          simp only [sub_eq_zero]
    _ = ∑ y₁ : Fin k → ZMod p, (p : ℂ) ^ k * (μ y₁ : ℂ) ^ 2 := by
          refine sum_congr rfl fun y₁ _ => ?_
          rw [sum_eq_single y₁]
          · simp; ring
          · intro y₂ _ hne; simp [hne]
          · intro habs; exact absurd (mem_univ y₁) habs
    _ = (p : ℂ) ^ k * ∑ y₁ : Fin k → ZMod p, (μ y₁ : ℂ) ^ 2 := by rw [← mul_sum]

private lemma line_energy_sum_eq {p k : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (μ : (Fin k → ZMod p) → ℝ) (hsum : (∑ y, μ y) = 1) :
    let F := fun z : Fin k → ZMod p =>
      ∑ y : Fin k → ZMod p, (μ y : ℂ) * ZMod.stdAddChar (-(∑ i, z i * y i))
    (∑ z ∈ (Finset.univ : Finset (Fin k → ZMod p)).erase 0,
      ((∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖F (t • z)‖ ^ 2) / ((p : ℝ) - 1))) =
      (p : ℝ) ^ k * (∑ y, (μ y) ^ 2) - 1 := by
  intro F
  let S := (Finset.univ : Finset (Fin k → ZMod p)).erase 0
  let T := (Finset.univ : Finset (ZMod p)).erase 0
  have hp1 : ((p : ℝ) - 1) ≠ 0 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hTcard : (T.card : ℝ) = (p : ℝ) - 1 := by
    have h1 : T.card = p - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    rw [h1, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hperm : ∀ t ∈ T, (∑ z ∈ S, ‖F (t • z)‖ ^ 2) = ∑ z ∈ S, ‖F z‖ ^ 2 := by
    intro t ht
    have ht0 : t ≠ 0 := (mem_erase.mp ht).1
    refine Finset.sum_bij (fun z _ => t • z) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      exact mem_erase.mpr ⟨smul_ne_zero ht0 (mem_erase.mp hz).1, mem_univ _⟩
    · intro z₁ _ z₂ _ h
      have h' := congrArg (fun v => t⁻¹ • v) h
      simpa [smul_smul, inv_mul_cancel₀ ht0] using h'
    · intro z hz
      refine ⟨t⁻¹ • z, mem_erase.mpr ⟨smul_ne_zero (inv_ne_zero ht0) (mem_erase.mp hz).1, mem_univ _⟩, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
  have hdouble :
      (∑ z ∈ S, ((∑ t ∈ T, ‖F (t • z)‖ ^ 2) / ((p : ℝ) - 1))) = ∑ z ∈ S, ‖F z‖ ^ 2 := by
    rw [← sum_div, sum_comm]
    have hnum : (∑ t ∈ T, ∑ z ∈ S, ‖F (t • z)‖ ^ 2) = (T.card : ℝ) * ∑ z ∈ S, ‖F z‖ ^ 2 := by
      rw [sum_congr rfl (fun t ht => hperm t ht), sum_const, nsmul_eq_mul]
    rw [hnum, hTcard, mul_div_cancel_left₀ _ hp1]
  rw [hdouble]
  have hF0 : ‖F 0‖ ^ 2 = 1 := by
    have h0 : F 0 = 1 := by
      have hterm : ∀ y : Fin k → ZMod p,
          (μ y : ℂ) * ZMod.stdAddChar (-(∑ i, (0 : Fin k → ZMod p) i * y i)) = (μ y : ℂ) := by
        intro y
        simp [AddChar.map_zero_eq_one]
      calc
        F 0 = ∑ y : Fin k → ZMod p, (μ y : ℂ) := sum_congr rfl fun y _ => hterm y
        _ = ((∑ y : Fin k → ZMod p, μ y : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
        _ = 1 := by rw [hsum, Complex.ofReal_one]
    rw [h0, norm_one, one_pow]
  have hpar := parseval_Y μ
  dsimp only at hpar
  have hsplit : (∑ z : Fin k → ZMod p, ‖F z‖ ^ 2) = ‖F 0‖ ^ 2 + ∑ z ∈ S, ‖F z‖ ^ 2 :=
    (add_sum_erase univ (fun z => ‖F z‖ ^ 2) (mem_univ 0)).symm
  linarith

/-! ### Part 2: Gibbs Entropy Deficit Bound -/

private lemma entropy_deficit_ge_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : (∑ x, w x) = 1)
    (U : Finset ι) (hU : U.Nonempty) :
    let N : ℝ := Fintype.card ι
    let q : ℝ := ∑ x ∈ U, w x
    q * Real.log (N / U.card) - Real.log 2 ≤ Real.log N + ∑ x, w x * Real.log (w x) := by
  intro N q
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hNge : (U.card : ℝ) ≤ N := by
    change (U.card : ℝ) ≤ (Fintype.card ι : ℝ)
    exact_mod_cast card_le_univ U
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hUpos hNge
  let p0 : ι → ℝ := fun x => if x ∈ U then (2 * (U.card : ℝ))⁻¹ else (2 * N)⁻¹
  have hp0_pos : ∀ x, 0 < p0 x := by
    intro x
    by_cases hx : x ∈ U <;> simp only [p0, hx, ↓reduceIte] <;> positivity
  have hp0_sum : (∑ x : ι, p0 x) ≤ 1 := by
    rw [← sum_add_sum_compl U p0]
    have h1 : (∑ x ∈ U, p0 x) = 1 / 2 := by
      have : ∀ x ∈ U, p0 x = (2 * (U.card : ℝ))⁻¹ := fun x hx => by simp [p0, hx]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
      field_simp
    have h2 : (∑ x ∈ Uᶜ, p0 x) ≤ 1 / 2 := by
      have : ∀ x ∈ Uᶜ, p0 x = (2 * N)⁻¹ := fun x hx => by simp [p0, mem_compl.mp hx]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
      have hc : (Uᶜ.card : ℝ) ≤ N := by
        change (Uᶜ.card : ℝ) ≤ (Fintype.card ι : ℝ)
        exact_mod_cast card_le_univ Uᶜ
      calc
        (Uᶜ.card : ℝ) * (2 * N)⁻¹ ≤ N * (2 * N)⁻¹ :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 1 / 2 := by field_simp
    linarith
  have hpt : ∀ x : ι, w x * Real.log (p0 x) + w x - p0 x ≤ w x * Real.log (w x) := by
    intro x
    rcases eq_or_lt_of_le (hw0 x) with hx0 | hxpos
    · rw [← hx0]
      have := (hp0_pos x).le
      simp only [zero_mul, add_zero, zero_sub]
      linarith
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (hp0_pos x) hxpos)
      rw [Real.log_div (hp0_pos x).ne' hxpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hxpos.le
      have hsimp : w x * (p0 x / w x - 1) = p0 x - w x := by field_simp [hxpos.ne']
      rw [hsimp] at hmul
      linarith
  have hsum_ineq : (∑ x, w x * Real.log (p0 x)) ≤ ∑ x, w x * Real.log (w x) := by
    have h1 := sum_le_sum (s := univ) (fun x _ => hpt x)
    simp only [sum_sub_distrib, sum_add_distrib, hw1] at h1
    linarith
  have heval : (∑ x, w x * Real.log (p0 x)) =
      -Real.log 2 - q * Real.log (U.card : ℝ) - (1 - q) * Real.log N := by
    rw [← sum_add_sum_compl U (fun x => w x * Real.log (p0 x))]
    have hlogU : Real.log ((2 * (U.card : ℝ))⁻¹) = -Real.log 2 - Real.log (U.card : ℝ) := by
      rw [Real.log_inv, Real.log_mul (by norm_num) hUpos.ne']
      ring
    have hlogN : Real.log ((2 * N)⁻¹) = -Real.log 2 - Real.log N := by
      rw [Real.log_inv, Real.log_mul (by norm_num) hNpos.ne']
      ring
    have h1 : (∑ x ∈ U, w x * Real.log (p0 x)) = q * (-Real.log 2 - Real.log (U.card : ℝ)) := by
      calc
        (∑ x ∈ U, w x * Real.log (p0 x))
            = ∑ x ∈ U, w x * (-Real.log 2 - Real.log (U.card : ℝ)) := by
              refine sum_congr rfl fun x hx => ?_
              simp only [p0, hx, ↓reduceIte, hlogU]
        _ = (∑ x ∈ U, w x) * (-Real.log 2 - Real.log (U.card : ℝ)) := by rw [← sum_mul]
        _ = q * (-Real.log 2 - Real.log (U.card : ℝ)) := rfl
    have hqcompl : (∑ x ∈ Uᶜ, w x) = 1 - q := by
      have := sum_add_sum_compl U w
      linarith
    have h2 : (∑ x ∈ Uᶜ, w x * Real.log (p0 x)) = (1 - q) * (-Real.log 2 - Real.log N) := by
      calc
        (∑ x ∈ Uᶜ, w x * Real.log (p0 x))
            = ∑ x ∈ Uᶜ, w x * (-Real.log 2 - Real.log N) := by
              refine sum_congr rfl fun x hx => ?_
              simp only [p0, mem_compl.mp hx, ↓reduceIte, hlogN]
        _ = (∑ x ∈ Uᶜ, w x) * (-Real.log 2 - Real.log N) := by rw [← sum_mul]
        _ = (1 - q) * (-Real.log 2 - Real.log N) := by rw [hqcompl]
    rw [h1, h2]
    ring
  rw [Real.log_div hNpos.ne' hUpos.ne']
  linarith

/-! ### Part 3: Elementary Finite Bernoulli Probability on `Finset ι` -/

private def bernSum {ι : Type*} [DecidableEq ι] (α : ℝ) (U : Finset ι) (F : Finset ι → ℝ) : ℝ :=
  ∑ S ∈ U.powerset, α ^ S.card * (1 - α) ^ (U.card - S.card) * F S

private lemma bernSum_nonneg {ι : Type*} [DecidableEq ι] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (U : Finset ι) {F : Finset ι → ℝ} (hF : ∀ S ⊆ U, 0 ≤ F S) :
    0 ≤ bernSum α U F := by
  refine sum_nonneg fun S hS => ?_
  have h1 : 0 ≤ 1 - α := by linarith
  exact mul_nonneg (mul_nonneg (pow_nonneg hα0 _) (pow_nonneg h1 _)) (hF S (mem_powerset.mp hS))

private lemma bernSum_mono {ι : Type*} [DecidableEq ι] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (U : Finset ι) {F G : Finset ι → ℝ} (hFG : ∀ S ⊆ U, F S ≤ G S) :
    bernSum α U F ≤ bernSum α U G := by
  refine sum_le_sum fun S hS => ?_
  have h1 : 0 ≤ 1 - α := by linarith
  exact mul_le_mul_of_nonneg_left (hFG S (mem_powerset.mp hS))
    (mul_nonneg (pow_nonneg hα0 _) (pow_nonneg h1 _))

private lemma bernSum_add {ι : Type*} [DecidableEq ι] (α : ℝ) (U : Finset ι)
    (F G : Finset ι → ℝ) :
    bernSum α U (fun S => F S + G S) = bernSum α U F + bernSum α U G := by
  simp only [bernSum, mul_add, sum_add_distrib]

private lemma bernSum_const_mul {ι : Type*} [DecidableEq ι] (α c : ℝ) (U : Finset ι)
    (F : Finset ι → ℝ) :
    bernSum α U (fun S => c * F S) = c * bernSum α U F := by
  simp only [bernSum, mul_sum]
  refine sum_congr rfl fun S _ => by ring

private lemma bernSum_sum {ι κ : Type*} [DecidableEq ι] (α : ℝ) (U : Finset ι)
    (J : Finset κ) (F : κ → Finset ι → ℝ) :
    bernSum α U (fun S => ∑ j ∈ J, F j S) = ∑ j ∈ J, bernSum α U (F j) := by
  simp only [bernSum, mul_sum]
  rw [sum_comm]

private lemma bernSum_union_mul {ι : Type*} [DecidableEq ι] (α : ℝ)
    {U₁ U₂ : Finset ι} (hd : Disjoint U₁ U₂)
    (F F₁ F₂ : Finset ι → ℝ)
    (hF : ∀ S₁ ⊆ U₁, ∀ S₂ ⊆ U₂, F (S₁ ∪ S₂) = F₁ S₁ * F₂ S₂) :
    bernSum α (U₁ ∪ U₂) F = bernSum α U₁ F₁ * bernSum α U₂ F₂ := by
  unfold bernSum
  rw [sum_mul_sum, ← sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨S₁, S₂⟩ hp
    rw [mem_product, mem_powerset, mem_powerset] at hp
    exact mem_powerset.mpr (union_subset_union hp.1 hp.2)
  · rintro ⟨S₁, S₂⟩ hp₁ ⟨T₁, T₂⟩ hp₂ heq
    rw [mem_product, mem_powerset, mem_powerset] at hp₁ hp₂
    have hdisj1 : S₂ ∩ U₁ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hp₁.2 hd.symm)
    have hdisj2 : T₂ ∩ U₁ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hp₂.2 hd.symm)
    have hdisj3 : S₁ ∩ U₂ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hp₁.1 hd)
    have hdisj4 : T₁ ∩ U₂ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hp₂.1 hd)
    have h1 : S₁ = T₁ := by
      have := congrArg (fun X => X ∩ U₁) heq
      simp only [union_inter_distrib_right, inter_eq_left.mpr hp₁.1, inter_eq_left.mpr hp₂.1,
        hdisj1, hdisj2, union_empty] at this
      exact this
    have h2 : S₂ = T₂ := by
      have := congrArg (fun X => X ∩ U₂) heq
      simp only [union_inter_distrib_right, inter_eq_left.mpr hp₁.2, inter_eq_left.mpr hp₂.2,
        hdisj3, hdisj4, empty_union] at this
      exact this
    exact Prod.ext h1 h2
  · intro S hS
    rw [mem_powerset] at hS
    refine ⟨(S ∩ U₁, S ∩ U₂), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
    · rw [← inter_union_distrib_left, inter_eq_left.mpr hS]
  · rintro ⟨S₁, S₂⟩ hp
    rw [mem_product, mem_powerset, mem_powerset] at hp
    have hdS : Disjoint S₁ S₂ := Disjoint.mono hp.1 hp.2 hd
    have hcardS : (S₁ ∪ S₂).card = S₁.card + S₂.card := card_union_of_disjoint hdS
    have hcardU : (U₁ ∪ U₂).card = U₁.card + U₂.card := card_union_of_disjoint hd
    have hle1 : S₁.card ≤ U₁.card := card_le_card hp.1
    have hle2 : S₂.card ≤ U₂.card := card_le_card hp.2
    have hsub : U₁.card + U₂.card - (S₁.card + S₂.card) =
        (U₁.card - S₁.card) + (U₂.card - S₂.card) := by omega
    rw [hcardS, hcardU, hsub, pow_add, pow_add, hF S₁ hp.1 S₂ hp.2]
    ring

private lemma bernSum_singleton {ι : Type*} [DecidableEq ι] (α : ℝ) (x : ι) (F : Finset ι → ℝ) :
    bernSum α {x} F = (1 - α) * F ∅ + α * F {x} := by
  unfold bernSum
  have hp : ({x} : Finset ι).powerset = {∅, {x}} := by
    ext S
    simp [Finset.subset_singleton_iff]
  rw [hp, sum_pair (Finset.empty_ne_singleton x)]
  simp

private lemma bernSum_const_one {ι : Type*} [DecidableEq ι] (α : ℝ) (U : Finset ι) :
    bernSum α U (fun _ => 1) = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [bernSum]
  | @insert x s hx ih =>
    have hd : Disjoint {x} s := disjoint_singleton_left.mpr hx
    have hu : insert x s = {x} ∪ s := by ext y; simp
    rw [hu, bernSum_union_mul α hd (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ _ _ _ => by ring),
      bernSum_singleton, ih]
    ring

private lemma bernSum_restrict {ι : Type*} [DecidableEq ι] (α : ℝ)
    {A U : Finset ι} (hAU : A ⊆ U) (F : Finset ι → ℝ) :
    bernSum α U (fun S => F (S ∩ A)) = bernSum α A F := by
  have hU : A ∪ (U \ A) = U := union_sdiff_of_subset hAU
  have hd : Disjoint A (U \ A) := disjoint_sdiff
  rw [← hU]
  have hsp := bernSum_union_mul α hd (fun S => F (S ∩ A)) F (fun _ => 1) (by
    intro S₁ hS₁ S₂ hS₂
    have hd2 : S₂ ∩ A = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hS₂ hd.symm)
    rw [union_inter_distrib_right, inter_eq_left.mpr hS₁, hd2, union_empty, mul_one])
  rw [hsp, bernSum_const_one, mul_one]

private lemma bernSum_prod_disjoint {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (α : ℝ)
    (U : Finset ι) (J : Finset κ) (B : κ → Finset ι)
    (hBU : ∀ j ∈ J, B j ⊆ U)
    (hdisj : (J : Set κ).PairwiseDisjoint B)
    (φ : κ → Finset ι → ℝ) :
    bernSum α U (fun S => ∏ j ∈ J, φ j (S ∩ B j)) = ∏ j ∈ J, bernSum α (B j) (φ j) := by
  induction J using Finset.induction_on generalizing U with
  | empty =>
    simp [bernSum_const_one]
  | @insert j₀ J' hj₀ ih =>
    have hBU' : ∀ j ∈ J', B j ⊆ U := fun j hj => hBU j (mem_insert_of_mem hj)
    have hdisj' : (J' : Set κ).PairwiseDisjoint B :=
      hdisj.subset (by intro x hx; exact mem_insert_of_mem hx)
    have hBJ' : ∀ j ∈ J', B j ⊆ U \ B j₀ := by
      intro j hj
      refine subset_sdiff.mpr ⟨hBU' j hj, ?_⟩
      exact hdisj (mem_insert_of_mem hj) (mem_insert_self j₀ J') (ne_of_mem_of_not_mem hj hj₀)
    have hU : B j₀ ∪ (U \ B j₀) = U := union_sdiff_of_subset (hBU j₀ (mem_insert_self j₀ J'))
    have hd : Disjoint (B j₀) (U \ B j₀) := disjoint_sdiff
    rw [prod_insert hj₀, ← hU]
    have hsp := bernSum_union_mul α hd
      (fun S => ∏ j ∈ insert j₀ J', φ j (S ∩ B j))
      (φ j₀)
      (fun S => ∏ j ∈ J', φ j (S ∩ B j))
      (by
        intro S₁ hS₁ S₂ hS₂
        rw [prod_insert hj₀]
        congr 1
        · have hd2 : S₂ ∩ B j₀ = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hS₂ hd.symm)
          rw [union_inter_distrib_right, inter_eq_left.mpr hS₁, hd2, union_empty]
        · refine prod_congr rfl fun j hj => ?_
          have hd1 : S₁ ∩ B j = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono hS₁ (hBJ' j hj) hd)
          rw [union_inter_distrib_right, hd1, empty_union])
    rw [hsp]
    congr 1
    exact ih (U \ B j₀) hBJ' hdisj'

private lemma bernSum_exp_card {ι : Type*} [DecidableEq ι] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (U A : Finset ι) (hAU : A ⊆ U) (t : ℝ) :
    bernSum α U (fun S => Real.exp (t * ((S ∩ A).card : ℝ))) ≤
      Real.exp ((A.card : ℝ) * α * (Real.exp t - 1)) := by
  have heq : bernSum α U (fun S => Real.exp (t * ((S ∩ A).card : ℝ))) =
      (1 - α + α * Real.exp t) ^ A.card := by
    have h1 : ∀ S : Finset ι,
        Real.exp (t * ((S ∩ A).card : ℝ)) = ∏ x ∈ A, Real.exp (t * ((S ∩ {x}).card : ℝ)) := by
      intro S
      rw [← Real.exp_sum]
      congr 1
      rw [← mul_sum]
      congr 1
      have hcard : (S ∩ A).card = ∑ x ∈ A, (S ∩ {x}).card := by
        rw [← card_biUnion]
        · congr 1
          ext y
          simp [and_comm]
        · intro x _ y _ hxy
          exact Disjoint.mono inter_subset_right inter_subset_right (disjoint_singleton.mpr hxy)
      rw [hcard, Nat.cast_sum]
    simp_rw [h1]
    rw [bernSum_prod_disjoint α U A (fun x => {x})
      (fun x hx => singleton_subset_iff.mpr (hAU hx))
      (fun x _ y _ hxy => disjoint_singleton.mpr hxy)
      (fun _ S => Real.exp (t * (S.card : ℝ)))]
    calc
      (∏ x ∈ A, bernSum α {x} (fun S => Real.exp (t * (S.card : ℝ))))
          = ∏ _x ∈ A, (1 - α + α * Real.exp t) := by
            refine prod_congr rfl fun x _ => ?_
            rw [bernSum_singleton]
            simp
      _ = (1 - α + α * Real.exp t) ^ A.card := by rw [prod_const]
  rw [heq]
  have hbase_nn : 0 ≤ 1 - α + α * Real.exp t := by
    have : 0 ≤ 1 - α := by linarith
    positivity
  have hbase_le : 1 - α + α * Real.exp t ≤ Real.exp (α * (Real.exp t - 1)) := by
    have := Real.add_one_le_exp (α * (Real.exp t - 1))
    linarith
  calc
    (1 - α + α * Real.exp t) ^ A.card
        ≤ (Real.exp (α * (Real.exp t - 1))) ^ A.card := pow_le_pow_left₀ hbase_nn hbase_le _
    _ = Real.exp ((A.card : ℝ) * α * (Real.exp t - 1)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

private lemma bernSum_markov {ι : Type*} [DecidableEq ι] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (U : Finset ι) (P : Finset ι → Prop) [DecidablePred P]
    (X : Finset ι → ℝ) (hX0 : ∀ S ⊆ U, 0 ≤ X S) {c : ℝ} (hc : 0 < c)
    (hP : ∀ S ⊆ U, P S → c ≤ X S) :
    bernSum α U (fun S => if P S then 1 else 0) ≤ bernSum α U X / c := by
  rw [le_div_iff₀ hc, mul_comm, ← bernSum_const_mul]
  rw [show (fun S => c * (if P S then (1 : ℝ) else 0)) = (fun S => if P S then c else 0) by
    ext S; split_ifs <;> ring]
  refine bernSum_mono hα0 hα1 U fun S hS => ?_
  split_ifs with h
  · exact hP S hS h
  · exact hX0 S hS

private lemma bernSum_card_ge_le {ι : Type*} [DecidableEq ι] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (A : Finset ι) (r : ℕ) :
    bernSum α A (fun S => if r ≤ S.card then 1 else 0) ≤ ((A.card : ℝ) * α) ^ r := by
  have hpt : ∀ S ⊆ A, (if r ≤ S.card then (1 : ℝ) else 0) ≤
      ∑ T ∈ A.powersetCard r, if T ⊆ S then (1 : ℝ) else 0 := by
    intro S hS
    split_ifs with hr
    · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hr
      have hTA : T ∈ A.powersetCard r := mem_powersetCard.mpr ⟨subset_trans hTS hS, hTcard⟩
      calc
        (1 : ℝ) = if T ⊆ S then (1 : ℝ) else 0 := by simp [hTS]
        _ ≤ ∑ T' ∈ A.powersetCard r, if T' ⊆ S then (1 : ℝ) else 0 :=
          single_le_sum (f := fun T' => if T' ⊆ S then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hTA
    · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hsub : ∀ T ∈ A.powersetCard r,
      bernSum α A (fun S => if T ⊆ S then (1 : ℝ) else 0) = α ^ r := by
    intro T hT
    rcases mem_powersetCard.mp hT with ⟨hTA, hTr⟩
    have hrew : ∀ S : Finset ι, (if T ⊆ S then (1 : ℝ) else 0) =
        if S ∩ T = T then (1 : ℝ) else 0 := by
      intro S
      by_cases h : T ⊆ S
      · simp [h]
      · simp [h, show S ∩ T ≠ T from fun heq => h (heq ▸ inter_subset_left)]
    simp_rw [hrew]
    rw [bernSum_restrict α hTA (fun S => if S = T then (1 : ℝ) else 0)]
    unfold bernSum
    rw [sum_eq_single T]
    · simp [hTr]
    · intro S _ hne
      simp [hne]
    · intro habs
      exact absurd (mem_powerset.mpr Subset.rfl) habs
  calc
    bernSum α A (fun S => if r ≤ S.card then 1 else 0)
        ≤ bernSum α A (fun S => ∑ T ∈ A.powersetCard r, if T ⊆ S then (1 : ℝ) else 0) :=
          bernSum_mono hα0 hα1 A hpt
    _ = ∑ T ∈ A.powersetCard r, bernSum α A (fun S => if T ⊆ S then (1 : ℝ) else 0) :=
          bernSum_sum α A _ _
    _ = ∑ _T ∈ A.powersetCard r, α ^ r := sum_congr rfl hsub
    _ = ((A.card.choose r : ℕ) : ℝ) * α ^ r := by
          rw [sum_const, nsmul_eq_mul, card_powersetCard]
    _ ≤ ((A.card : ℝ) ^ r) * α ^ r := by
          have hch : ((A.card.choose r : ℕ) : ℝ) ≤ (A.card : ℝ) ^ r := by
            have h1 : ((A.card.choose r : ℕ) : ℝ) ≤ (A.card : ℝ) ^ r / (Nat.factorial r : ℝ) :=
              Nat.choose_le_pow_div r A.card
            have h2 : (1 : ℝ) ≤ (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
            exact h1.trans (div_le_self (by positivity) h2)
          exact mul_le_mul_of_nonneg_right hch (pow_nonneg hα0 r)
    _ = ((A.card : ℝ) * α) ^ r := by rw [mul_pow]

private lemma bernSum_pair_exp {ι : Type*} [DecidableEq ι] {α : ℝ}
    {x y : ι} (hxy : x ≠ y) :
    bernSum α ({x, y} : Finset ι) (fun S => Real.exp (-(if S = {x, y} then (1 : ℝ) else 0))) ≤
      Real.exp (-(α ^ 2 * (1 - Real.exp (-1)))) := by
  let B : Finset ι := {x, y}
  have hBcard : B.card = 2 := card_pair hxy
  have h1 : ∀ S : Finset ι,
      Real.exp (-(if S = B then (1 : ℝ) else 0)) =
        1 - (1 - Real.exp (-1)) * (if S = B then (1 : ℝ) else 0) := by
    intro S
    split_ifs <;> simp
  have heq : bernSum α B (fun S => Real.exp (-(if S = B then (1 : ℝ) else 0))) =
      1 - α ^ 2 * (1 - Real.exp (-1)) := by
    have hsplit : bernSum α B (fun S => 1 - (1 - Real.exp (-1)) * (if S = B then (1 : ℝ) else 0)) =
        bernSum α B (fun _ => 1) +
          (-(1 - Real.exp (-1))) * bernSum α B (fun S => if S = B then (1 : ℝ) else 0) := by
      rw [← bernSum_const_mul, ← bernSum_add]
      congr 1; ext S; ring
    have hsingle : bernSum α B (fun S => if S = B then (1 : ℝ) else 0) = α ^ 2 := by
      unfold bernSum
      rw [sum_eq_single B]
      · simp [hBcard]
      · intro S _ hne; simp [hne]
      · intro habs; exact absurd (mem_powerset.mpr Subset.rfl) habs
    simp_rw [h1]
    rw [hsplit, bernSum_const_one, hsingle]
    ring
  rw [heq]
  have := Real.add_one_le_exp (-(α ^ 2 * (1 - Real.exp (-1))))
  linarith

/-! ### Part 4: Disjoint Pairs for Differences & Affine Subspace Cosets -/

private lemma exists_disjoint_pairs_for_diff {p n : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (v : Fin n → ZMod p) (hv : v ≠ 0) :
    ∃ S : Finset (Fin n → ZMod p),
      (2 / 5 : ℝ) * (p : ℝ) ^ n ≤ S.card ∧
      (∀ x ∈ S, x ≠ x - v) ∧
      (S : Set (Fin n → ZMod p)).PairwiseDisjoint (fun x => ({x, x - v} : Finset (Fin n → ZMod p))) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  let c : ZMod p := (v i₀)⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero hi₀
  have hcv : c * v i₀ = 1 := inv_mul_cancel₀ hi₀
  let S : Finset (Fin n → ZMod p) := Finset.univ.filter fun x => (c * x i₀).val % 2 = 1
  have hsub_val : ∀ x ∈ S, (c * (x - v) i₀).val % 2 = 0 := by
    intro x hx
    have hodd : (c * x i₀).val % 2 = 1 := (mem_filter.mp hx).2
    have hge1 : 1 ≤ (c * x i₀).val := by omega
    have hlt : (c * x i₀).val < p := ZMod.val_lt _
    have hcalc : c * (x - v) i₀ = (((c * x i₀).val - 1 : ℕ) : ZMod p) := by
      have hnat : (((c * x i₀).val - 1 : ℕ) : ZMod p) + 1 = c * x i₀ := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hge1, ZMod.natCast_zmod_val]
      simp only [Pi.sub_apply, mul_sub, hcv]
      linear_combination -hnat
    rw [hcalc, ZMod.val_natCast_of_lt (by omega)]
    omega
  have hne : ∀ x ∈ S, x ≠ x - v := by
    intro x hx heq
    have h1 : (c * x i₀).val % 2 = 1 := (mem_filter.mp hx).2
    have h2 : (c * (x - v) i₀).val % 2 = 0 := hsub_val x hx
    rw [← heq] at h2
    omega
  have hdisj : (S : Set (Fin n → ZMod p)).PairwiseDisjoint (fun x => ({x, x - v} : Finset _)) := by
    intro x hx y hy hxy
    change Disjoint ({x, x - v} : Finset _) ({y, y - v} : Finset _)
    rw [Finset.disjoint_left]
    intro z hzx hzy
    simp only [mem_insert, mem_singleton] at hzx hzy
    rcases hzx with rfl | rfl <;> rcases hzy with h | h
    · exact hxy h
    · have h1 := (mem_filter.mp hx).2
      have h2 := hsub_val y hy
      rw [← h] at h2; omega
    · have h1 := (mem_filter.mp hy).2
      have h2 := hsub_val x hx
      rw [h] at h2; omega
    · exact hxy (sub_left_inj.mp h)
  have hodd_p : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  let oddZ : Finset (ZMod p) := Finset.univ.filter fun a : ZMod p => (c * a).val % 2 = 1
  have hodd_card : (p - 1) / 2 ≤ oddZ.card := by
    let g : Fin ((p - 1) / 2) → ZMod p := fun k => c⁻¹ * ((2 * k.val + 1 : ℕ) : ZMod p)
    have hcg : ∀ k : Fin ((p - 1) / 2), c * g k = ((2 * k.val + 1 : ℕ) : ZMod p) := by
      intro k
      change c * (c⁻¹ * ((2 * k.val + 1 : ℕ) : ZMod p)) = _
      rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    have hg_mem : ∀ k : Fin ((p - 1) / 2), g k ∈ oddZ := by
      intro k
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hcg k, ZMod.val_natCast_of_lt (by have := k.isLt; omega)]
      omega
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ h
      have h1 : c * g k₁ = c * g k₂ := congrArg (c * ·) h
      rw [hcg k₁, hcg k₂] at h1
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by have := k₁.isLt; omega),
        ZMod.val_natCast_of_lt (by have := k₂.isLt; omega)] at h2
      exact Fin.ext (by omega)
    have hcard_im := Finset.card_image_of_injective Finset.univ hg_inj
    have hsub_im : Finset.univ.image g ⊆ oddZ := by
      intro a ha
      obtain ⟨k, _, rfl⟩ := mem_image.mp ha
      exact hg_mem k
    calc
      (p - 1) / 2 = (Finset.univ : Finset (Fin ((p - 1) / 2))).card := by simp
      _ = (Finset.univ.image g).card := hcard_im.symm
      _ ≤ oddZ.card := card_le_card hsub_im
  have hScard : S.card = oddZ.card * p ^ (n - 1) := by
    let e := Equiv.piSplitAt i₀ (fun _ : Fin n => ZMod p)
    let T : Finset (ZMod p × ({j : Fin n // j ≠ i₀} → ZMod p)) := oddZ ×ˢ Finset.univ
    have hbij : S.card = T.card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        refine mem_product.mpr ⟨?_, mem_univ _⟩
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ h
        exact e.injective h
      · intro y hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        have hy1 : y.1 ∈ oddZ := (mem_product.mp hy).1
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have heval : e.symm y i₀ = y.1 := congrArg Prod.fst (e.apply_symm_apply y)
        rw [heval]
        exact (mem_filter.mp hy1).2
    rw [hbij, card_product, card_univ, Fintype.card_fun, ZMod.card]
    congr 2
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hn1 : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact Fin.elim0 i₀
  have hcard_real : (2 / 5 : ℝ) * (p : ℝ) ^ n ≤ S.card := by
    have hhalf_nat : ((p - 1) / 2) * 2 + 1 = p := by omega
    have hhalf_r : (((p - 1) / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by
      have h' : (((p - 1) / 2 : ℕ) : ℝ) * 2 + 1 = (p : ℝ) := by exact_mod_cast hhalf_nat
      linarith
    have hScard_r : (((p - 1) / 2 : ℕ) : ℝ) * (p : ℝ) ^ (n - 1) ≤ (S.card : ℝ) := by
      rw [hScard, Nat.cast_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hodd_card) (by positivity)
    have hpow : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
    have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    calc
      (2 / 5 : ℝ) * (p : ℝ) ^ n = ((2 / 5 : ℝ) * (p : ℝ)) * (p : ℝ) ^ (n - 1) := by
        rw [hpow]; ring
      _ ≤ (((p : ℝ) - 1) / 2) * (p : ℝ) ^ (n - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (((p - 1) / 2 : ℕ) : ℝ) * (p : ℝ) ^ (n - 1) := by rw [hhalf_r]
      _ ≤ (S.card : ℝ) := hScard_r
  exact ⟨S, hcard_real, hne, hdisj⟩

/-! ### Part 4b: Linear Subspaces and Coset Partitions via `f : Fin k → V` -/

private def linImage {p n k : ℕ} (f : Fin k → (Fin n → ZMod p)) :
    (Fin k → ZMod p) → (Fin n → ZMod p) :=
  fun y => ∑ i, y i • f i

private def spanFinset {p n k : ℕ} [Fact p.Prime] (f : Fin k → (Fin n → ZMod p)) :
    Finset (Fin n → ZMod p) :=
  Finset.univ.image (linImage f)

private def cosetOf {p n k : ℕ} [Fact p.Prime] (f : Fin k → (Fin n → ZMod p))
    (a : Fin n → ZMod p) : Finset (Fin n → ZMod p) :=
  (spanFinset f).image (fun w => a + w)

private def cosetsOf {p n k : ℕ} [Fact p.Prime] (f : Fin k → (Fin n → ZMod p)) :
    Finset (Finset (Fin n → ZMod p)) :=
  Finset.univ.image (cosetOf f)

private lemma spanFinset_add_mem {p n k : ℕ} [Fact p.Prime] (f : Fin k → (Fin n → ZMod p))
    {w₁ w₂ : Fin n → ZMod p} (h₁ : w₁ ∈ spanFinset f) (h₂ : w₂ ∈ spanFinset f) :
    w₁ + w₂ ∈ spanFinset f := by
  obtain ⟨y₁, _, rfl⟩ := mem_image.mp h₁
  obtain ⟨y₂, _, rfl⟩ := mem_image.mp h₂
  refine mem_image.mpr ⟨y₁ + y₂, mem_univ _, ?_⟩
  simp only [linImage, Pi.add_apply, add_smul, sum_add_distrib]

private lemma spanFinset_sub_mem {p n k : ℕ} [Fact p.Prime] (f : Fin k → (Fin n → ZMod p))
    {w₁ w₂ : Fin n → ZMod p} (h₁ : w₁ ∈ spanFinset f) (h₂ : w₂ ∈ spanFinset f) :
    w₁ - w₂ ∈ spanFinset f := by
  obtain ⟨y₁, _, rfl⟩ := mem_image.mp h₁
  obtain ⟨y₂, _, rfl⟩ := mem_image.mp h₂
  refine mem_image.mpr ⟨y₁ - y₂, mem_univ _, ?_⟩
  simp only [linImage, Pi.sub_apply, sub_smul, sum_sub_distrib]

private lemma cosetOf_card {p n k : ℕ} [Fact p.Prime] (f : Fin k → (Fin n → ZMod p))
    (hf : Function.Injective (linImage f)) (a : Fin n → ZMod p) :
    (cosetOf f a).card = p ^ k := by
  unfold cosetOf spanFinset
  rw [card_image_of_injective _ (add_right_injective a), card_image_of_injective _ hf,
    card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma cosetOf_eq_of_inter {p n k : ℕ} [Fact p.Prime] (f : Fin k → (Fin n → ZMod p))
    {a₁ a₂ z : Fin n → ZMod p} (h₁ : z ∈ cosetOf f a₁) (h₂ : z ∈ cosetOf f a₂) :
    cosetOf f a₁ = cosetOf f a₂ := by
  obtain ⟨w₁, hw₁, rfl⟩ := mem_image.mp h₁
  obtain ⟨w₂, hw₂, heq⟩ := mem_image.mp h₂
  have hdiff1 : a₁ - a₂ ∈ spanFinset f := by
    have : a₁ - a₂ = w₂ - w₁ := by
      have := congrArg (· - (a₂ + w₁)) heq
      abel_nf at this ⊢
      exact this.symm
    rw [this]
    exact spanFinset_sub_mem f hw₂ hw₁
  have hdiff2 : a₂ - a₁ ∈ spanFinset f := by
    have : a₂ - a₁ = w₁ - w₂ := by
      have := congrArg (· - (a₁ + w₂)) heq
      abel_nf at this ⊢
      exact this
    rw [this]
    exact spanFinset_sub_mem f hw₁ hw₂
  ext u
  constructor
  · intro hu
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨(a₁ - a₂) + w, spanFinset_add_mem f hdiff1 hw, ?_⟩
    abel
  · intro hu
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨(a₂ - a₁) + w, spanFinset_add_mem f hdiff2 hw, ?_⟩
    abel

private lemma cosetsOf_pairwiseDisjoint {p n k : ℕ} [Fact p.Prime] (f : Fin k → (Fin n → ZMod p)) :
    (cosetsOf f : Set (Finset (Fin n → ZMod p))).PairwiseDisjoint id := by
  intro A₁ hA₁ A₂ hA₂ hne
  obtain ⟨a₁, _, rfl⟩ := mem_image.mp hA₁
  obtain ⟨a₂, _, rfl⟩ := mem_image.mp hA₂
  change Disjoint (cosetOf f a₁) (cosetOf f a₂)
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  exact hne (cosetOf_eq_of_inter f hz₁ hz₂)

private lemma cosetsOf_biUnion {p n k : ℕ} [Fact p.Prime] (f : Fin k → (Fin n → ZMod p)) :
    (cosetsOf f).biUnion id = Finset.univ := by
  ext v
  simp only [mem_biUnion, id_eq, mem_univ, iff_true]
  refine ⟨cosetOf f v, mem_image.mpr ⟨v, mem_univ _, rfl⟩, ?_⟩
  refine mem_image.mpr ⟨0, mem_image.mpr ⟨0, mem_univ _, by simp [linImage]⟩, by simp⟩

private lemma cosetsOf_card {p n k : ℕ} [hp : Fact p.Prime] (f : Fin k → (Fin n → ZMod p))
    (hf : Function.Injective (linImage f)) (hkn : k ≤ n) :
    (cosetsOf f).card = p ^ (n - k) := by
  have h1 : ((cosetsOf f).biUnion id).card = ∑ A ∈ cosetsOf f, A.card :=
    card_biUnion (cosetsOf_pairwiseDisjoint f)
  rw [cosetsOf_biUnion, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
  have h2 : (∑ A ∈ cosetsOf f, A.card) = (cosetsOf f).card * p ^ k := by
    calc
      (∑ A ∈ cosetsOf f, A.card) = ∑ _A ∈ cosetsOf f, p ^ k := by
        refine sum_congr rfl fun A hA => ?_
        obtain ⟨a, _, rfl⟩ := mem_image.mp hA
        exact cosetOf_card f hf a
      _ = (cosetsOf f).card * p ^ k := by rw [sum_const, smul_eq_mul]
  rw [h2] at h1
  have hpow : p ^ n = p ^ (n - k) * p ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [hpow] at h1
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos k) h1.symm

/-! ### Part 5: Numerical / Asymptotic Bounds for `p₀` and `a₀` -/

private lemma exists_p0 (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p →
      5 ≤ p ∧ 32 * B * Real.log (p : ℝ) + 16 ≤ (p : ℝ) ^ ε := by
  have hhalf : 0 < ε / 2 := half_pos hε
  let M : ℝ := 64 * B / ε + 16
  have hlim : Filter.Tendsto (fun x : ℝ => x ^ (ε / 2)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hhalf
  have hev : ∀ᶠ x : ℝ in Filter.atTop, M ≤ x ^ (ε / 2) :=
    hlim.eventually_ge_atTop M
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X, hX⟩ := hev
  refine ⟨max 5 (Nat.ceil X + 1), fun p hp => ?_⟩
  have hp5 : 5 ≤ p := le_trans (le_max_left _ _) hp
  have hpX : X ≤ (p : ℝ) := by
    have h1 : Nat.ceil X + 1 ≤ p := le_trans (le_max_right _ _) hp
    have h2 : X ≤ (Nat.ceil X : ℝ) := Nat.le_ceil X
    have h3 : (Nat.ceil X : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : Nat.ceil X ≤ p)
    linarith
  have hppos : (0 : ℝ) < (p : ℝ) := by positivity
  have hpM : M ≤ (p : ℝ) ^ (ε / 2) := hX (p : ℝ) hpX
  have hlog : Real.log (p : ℝ) ≤ (2 / ε) * (p : ℝ) ^ (ε / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hppos (ε / 2))
    rw [Real.log_rpow hppos] at h1
    have h2 : (ε / 2) * Real.log (p : ℝ) ≤ (p : ℝ) ^ (ε / 2) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / ε by positivity)
    have hcancel : (2 / ε) * ((ε / 2) * Real.log (p : ℝ)) = Real.log (p : ℝ) := by
      field_simp [hε.ne']
    linarith
  have hrpow_sq : (p : ℝ) ^ (ε / 2) * (p : ℝ) ^ (ε / 2) = (p : ℝ) ^ ε := by
    rw [← Real.rpow_add hppos]
    congr 1; ring
  have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ (ε / 2) := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    exact Real.one_le_rpow this hhalf.le
  refine ⟨hp5, ?_⟩
  calc
    32 * B * Real.log (p : ℝ) + 16
        ≤ 32 * B * ((2 / ε) * (p : ℝ) ^ (ε / 2)) + 16 * (p : ℝ) ^ (ε / 2) := by
          have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 32 * B by positivity)
          linarith
    _ = M * (p : ℝ) ^ (ε / 2) := by simp only [M]; ring
    _ ≤ (p : ℝ) ^ (ε / 2) * (p : ℝ) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_right hpM (by positivity)
    _ = (p : ℝ) ^ ε := hrpow_sq

private lemma exists_a0_large_k (C : ℝ) {p : ℕ} (hp5 : 5 ≤ p) :
    ∃ a₁ : ℕ, ∀ a : ℕ, a₁ ≤ a →
      let l := Real.log (2 / ((p : ℝ) ^ a)⁻¹)
      14 * ((p : ℝ) ^ C * l + 1) < (p : ℝ) ^ a ∧
      2 * ((p : ℝ) ^ C * l + 1) * (((a : ℝ) ^ 2 * ((a : ℝ) ^ 2 + 1)) * Real.log p + 1) <
        (p : ℝ) ^ (a / 2) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A_c : ℝ := (p : ℝ) ^ C * (Real.log 2 + Real.log p) + 1
  let B_c : ℝ := 2 * Real.log p + 1
  have hAc : 0 < A_c := by positivity
  have hBc : 0 < B_c := by positivity
  let K : ℝ := 2 * A_c * B_c + 14 * A_c + 1
  have hK : 0 < K := by positivity
  have htend : Filter.Tendsto (fun m : ℕ => ((3 * m : ℝ) ^ 5) / (p : ℝ) ^ m) Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 5 hp_gt1
    have h1 := h0.const_mul ((3 : ℝ) ^ 5)
    simp only [mul_zero] at h1
    refine h1.congr fun m => ?_
    rw [mul_pow, mul_div_assoc]
  have hev := htend.eventually (gt_mem_nhds (inv_pos.mpr hK))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨max 4 (2 * (M + 1)), fun a ha => ?_⟩
  have ha4 : 4 ≤ a := le_trans (le_max_left _ _) ha
  have hmM : M ≤ a / 2 := by
    have : 2 * (M + 1) ≤ a := le_trans (le_max_right _ _) ha
    omega
  have ha_le : (a : ℝ) ≤ 3 * ((a / 2 : ℕ) : ℝ) := by
    have : a ≤ 3 * (a / 2) := by omega
    exact_mod_cast this
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ (a / 2) := pow_pos hp_pos _
  have hlt_inv : ((3 * ((a / 2 : ℕ) : ℝ)) ^ 5) / (p : ℝ) ^ (a / 2) < K⁻¹ := hM (a / 2) hmM
  have hKpow : K * (a : ℝ) ^ 5 < (p : ℝ) ^ (a / 2) := by
    have h1 : (a : ℝ) ^ 5 ≤ (3 * ((a / 2 : ℕ) : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by positivity) ha_le 5
    have h2 : (a : ℝ) ^ 5 / (p : ℝ) ^ (a / 2) < K⁻¹ :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right h1 hpm_pos.le) hlt_inv
    rw [div_lt_iff₀ hpm_pos] at h2
    calc
      K * (a : ℝ) ^ 5 < K * (K⁻¹ * (p : ℝ) ^ (a / 2)) := mul_lt_mul_of_pos_left h2 hK
      _ = (p : ℝ) ^ (a / 2) := by field_simp [hK.ne']
  have ha_ge1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hl_eq : Real.log (2 / ((p : ℝ) ^ a)⁻¹) = Real.log 2 + (a : ℝ) * Real.log p := by
    rw [div_inv_eq_mul, Real.log_mul (by norm_num) (pow_pos hp_pos a).ne', Real.log_pow]
  have hl_le : Real.log (2 / ((p : ℝ) ^ a)⁻¹) ≤ (a : ℝ) * (Real.log 2 + Real.log p) := by
    rw [hl_eq]
    nlinarith
  have hterm1 : (p : ℝ) ^ C * Real.log (2 / ((p : ℝ) ^ a)⁻¹) + 1 ≤ (a : ℝ) * A_c := by
    have hpc : 0 ≤ (p : ℝ) ^ C := by positivity
    simp only [A_c]
    nlinarith
  have hterm2 : ((a : ℝ) ^ 2 * ((a : ℝ) ^ 2 + 1)) * Real.log p + 1 ≤ (a : ℝ) ^ 4 * B_c := by
    have ha2 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith
    have ha2_le_4 : (a : ℝ) ^ 2 ≤ (a : ℝ) ^ 4 := by nlinarith
    have ha4' : (1 : ℝ) ≤ (a : ℝ) ^ 4 := by nlinarith
    simp only [B_c]
    nlinarith
  have hpow_mono : (p : ℝ) ^ (a / 2) ≤ (p : ℝ) ^ a :=
    pow_le_pow_right₀ hp_gt1.le (Nat.div_le_self a 2)
  have hK1 : 14 * A_c ≤ K := by simp only [K]; nlinarith
  have hK2 : 2 * A_c * B_c ≤ K := by simp only [K]; nlinarith
  constructor
  · calc
      14 * ((p : ℝ) ^ C * Real.log (2 / ((p : ℝ) ^ a)⁻¹) + 1)
          ≤ 14 * ((a : ℝ) * A_c) := by linarith
      _ ≤ (14 * A_c) * (a : ℝ) ^ 5 := by
          have ha5 : (a : ℝ) ≤ (a : ℝ) ^ 5 := by
            calc (a : ℝ) = (a : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (a : ℝ) ^ 5 := pow_le_pow_right₀ ha_ge1 (by omega)
          nlinarith
      _ ≤ K * (a : ℝ) ^ 5 := mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ < (p : ℝ) ^ (a / 2) := hKpow
      _ ≤ (p : ℝ) ^ a := hpow_mono
  · calc
      2 * ((p : ℝ) ^ C * Real.log (2 / ((p : ℝ) ^ a)⁻¹) + 1) *
          (((a : ℝ) ^ 2 * ((a : ℝ) ^ 2 + 1)) * Real.log p + 1)
          ≤ 2 * ((a : ℝ) * A_c) * ((a : ℝ) ^ 4 * B_c) := by
            have h1 : 0 ≤ 2 * ((p : ℝ) ^ C * Real.log (2 / ((p : ℝ) ^ a)⁻¹) + 1) := by
              rw [hl_eq]; positivity
            have h3 : 0 ≤ ((a : ℝ) ^ 2 * ((a : ℝ) ^ 2 + 1)) * Real.log p + 1 := by positivity
            exact mul_le_mul (by linarith) hterm2 h3 (by positivity)
      _ = (2 * A_c * B_c) * (a : ℝ) ^ 5 := by ring
      _ ≤ K * (a : ℝ) ^ 5 := mul_le_mul_of_nonneg_right hK2 (by positivity)
      _ < (p : ℝ) ^ (a / 2) := hKpow

/-! ### Part 6: Probabilistic Existence of `D : Finset V` (4 Modular Bounds) -/

private lemma exp_one_bounds :
    (27 / 10 : ℝ) < Real.exp 1 ∧ Real.exp 1 < (11 / 4 : ℝ) ∧ Real.exp 2 < 8 := by
  have hgt := Real.exp_one_gt_d9
  have hlt := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  refine ⟨by linarith, by linarith, ?_⟩
  rw [h2]
  nlinarith

private lemma bad1_bound {p a : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (ha8 : 8 ≤ a) :
    let V := Fin (a ^ 2) → ZMod p
    let N : ℝ := (p : ℝ) ^ (a ^ 2)
    let α : ℝ := ((p : ℝ) ^ a)⁻¹
    bernSum α (Finset.univ : Finset V)
      (fun D => if (D.card : ℝ) < α * N / 2 ∨ 2 * α * N < (D.card : ℝ) then 1 else 0) < 1 / 4 := by
  intro V N α
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hα_pos : 0 < α := inv_pos.mpr (pow_pos hp_pos a)
  have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hN_card : (Fintype.card V : ℝ) = N := by
    simp [V, N, ZMod.card]
  have han : a ≤ a ^ 2 := by nlinarith
  have hαN_eq : α * N = (p : ℝ) ^ (a ^ 2 - a) := by
    calc
      α * N = ((p : ℝ) ^ a)⁻¹ * ((p : ℝ) ^ a * (p : ℝ) ^ (a ^ 2 - a)) := by
        simp only [α, N, ← pow_add, Nat.add_sub_cancel' han]
      _ = (p : ℝ) ^ (a ^ 2 - a) := inv_mul_cancel_left₀ (pow_pos hp_pos a).ne' _
  have ⟨hexp_gt, hexp_lt, _⟩ := exp_one_bounds
  have hsplit : ∀ D : Finset V,
      (if (D.card : ℝ) < α * N / 2 ∨ 2 * α * N < (D.card : ℝ) then (1 : ℝ) else 0) ≤
      (if (D.card : ℝ) < α * N / 2 then (1 : ℝ) else 0) +
      (if 2 * α * N < (D.card : ℝ) then (1 : ℝ) else 0) := by
    intro D
    by_cases h1 : (D.card : ℝ) < α * N / 2 <;> by_cases h2 : 2 * α * N < (D.card : ℝ) <;>
      simp [h1, h2]
  have hlow : bernSum α Finset.univ (fun D : Finset V => if (D.card : ℝ) < α * N / 2 then 1 else 0) ≤
      Real.exp (-(α * N / 10)) := by
    have hm := bernSum_markov hα_pos.le hα_le1 (Finset.univ : Finset V)
      (fun D => (D.card : ℝ) < α * N / 2)
      (fun D => Real.exp (-(D.card : ℝ)))
      (fun _ _ => (Real.exp_pos _).le)
      (Real.exp_pos (-(α * N / 2)))
      (fun D _ hD => Real.exp_le_exp.mpr (by linarith))
    have he := bernSum_exp_card hα_pos.le hα_le1 (Finset.univ : Finset V) Finset.univ Subset.rfl (-1)
    simp only [inter_univ, neg_one_mul, card_univ, hN_card] at he
    have hexp_neg1 : Real.exp (-1) < 2 / 5 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    calc
      bernSum α Finset.univ (fun D => if (D.card : ℝ) < α * N / 2 then 1 else 0)
          ≤ bernSum α Finset.univ (fun D => Real.exp (-(D.card : ℝ))) / Real.exp (-(α * N / 2)) := hm
      _ ≤ Real.exp (N * α * (Real.exp (-1) - 1)) / Real.exp (-(α * N / 2)) :=
          div_le_div_of_nonneg_right he (Real.exp_pos _).le
      _ = Real.exp (N * α * (Real.exp (-1) - 1) + α * N / 2) := by
          rw [← Real.exp_sub]; congr 1; ring
      _ ≤ Real.exp (-(α * N / 10)) := by
          refine Real.exp_le_exp.mpr ?_
          have hαN_nn : 0 ≤ α * N := by positivity
          nlinarith
  have hhigh : bernSum α Finset.univ (fun D : Finset V => if 2 * α * N < (D.card : ℝ) then 1 else 0) ≤
      Real.exp (-(α * N / 10)) := by
    have hm := bernSum_markov hα_pos.le hα_le1 (Finset.univ : Finset V)
      (fun D => 2 * α * N < (D.card : ℝ))
      (fun D => Real.exp (D.card : ℝ))
      (fun _ _ => (Real.exp_pos _).le)
      (Real.exp_pos (2 * α * N))
      (fun D _ hD => Real.exp_le_exp.mpr hD.le)
    have he := bernSum_exp_card hα_pos.le hα_le1 (Finset.univ : Finset V) Finset.univ Subset.rfl 1
    simp only [inter_univ, one_mul, card_univ, hN_card] at he
    calc
      bernSum α Finset.univ (fun D => if 2 * α * N < (D.card : ℝ) then 1 else 0)
          ≤ bernSum α Finset.univ (fun D => Real.exp (D.card : ℝ)) / Real.exp (2 * α * N) := hm
      _ ≤ Real.exp (N * α * (Real.exp 1 - 1)) / Real.exp (2 * α * N) :=
          div_le_div_of_nonneg_right he (Real.exp_pos _).le
      _ = Real.exp (N * α * (Real.exp 1 - 1) - 2 * α * N) := by rw [← Real.exp_sub]
      _ ≤ Real.exp (-(α * N / 10)) := by
          refine Real.exp_le_exp.mpr ?_
          have hαN_nn : 0 ≤ α * N := by positivity
          nlinarith
  have hαN_big : 80 < α * N := by
    rw [hαN_eq]
    have h3 : 3 ≤ a ^ 2 - a := by
      have : a + 3 ≤ a ^ 2 := by nlinarith
      omega
    have h5 : (5 : ℝ) ^ 3 ≤ (p : ℝ) ^ (a ^ 2 - a) :=
      (pow_le_pow_right₀ (by norm_num) h3).trans (pow_le_pow_left₀ (by norm_num) hp5r _)
    norm_num at h5
    linarith
  have hexp_lt_8 : Real.exp (-(α * N / 10)) < 1 / 8 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (α * N / 10)]
  calc
    bernSum α Finset.univ (fun D : Finset V => if (D.card : ℝ) < α * N / 2 ∨ 2 * α * N < (D.card : ℝ) then 1 else 0)
        ≤ bernSum α Finset.univ (fun D => if (D.card : ℝ) < α * N / 2 then 1 else 0) +
          bernSum α Finset.univ (fun D => if 2 * α * N < (D.card : ℝ) then 1 else 0) := by
          rw [← bernSum_add]
          exact bernSum_mono hα_pos.le hα_le1 Finset.univ (fun D _ => hsplit D)
    _ ≤ Real.exp (-(α * N / 10)) + Real.exp (-(α * N / 10)) := add_le_add hlow hhigh
    _ < 1 / 4 := by linarith

private lemma bad2_bound {p a : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (ha8 : 8 ≤ a) :
    let V := Fin (a ^ 2) → ZMod p
    let N : ℝ := (p : ℝ) ^ (a ^ 2)
    let α : ℝ := ((p : ℝ) ^ a)⁻¹
    bernSum α (Finset.univ : Finset V)
      (fun D => if ∃ v : V, v ≠ 0 ∧ ((D.filter (fun x => x - v ∈ D)).card : ℝ) < α ^ 2 * N / 5
        then 1 else 0) < 1 / 4 := by
  intro V N α
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hα_pos : 0 < α := inv_pos.mpr (pow_pos hp_pos a)
  have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hN_card : (Fintype.card V : ℝ) = N := by
    simp [V, N, ZMod.card]
  have h2an : 2 * a ≤ a ^ 2 := by nlinarith
  have hα2N_eq : α ^ 2 * N = (p : ℝ) ^ (a ^ 2 - 2 * a) := by
    calc
      α ^ 2 * N = ((p : ℝ) ^ (2 * a))⁻¹ * ((p : ℝ) ^ (2 * a) * (p : ℝ) ^ (a ^ 2 - 2 * a)) := by
        simp only [α, N, inv_pow, ← pow_mul, mul_comm a 2, ← pow_add, Nat.add_sub_cancel' h2an]
      _ = (p : ℝ) ^ (a ^ 2 - 2 * a) := inv_mul_cancel_left₀ (pow_pos hp_pos (2 * a)).ne' _
  have ⟨hexp_gt, _, _⟩ := exp_one_bounds
  have hpt : ∀ D : Finset V,
      (if ∃ v : V, v ≠ 0 ∧ ((D.filter (fun x => x - v ∈ D)).card : ℝ) < α ^ 2 * N / 5
        then (1 : ℝ) else 0) ≤
      ∑ v ∈ (Finset.univ : Finset V).erase 0,
        if ((D.filter (fun x => x - v ∈ D)).card : ℝ) < α ^ 2 * N / 5 then (1 : ℝ) else 0 := by
    intro D
    split_ifs with h
    · obtain ⟨v, hv0, hv⟩ := h
      have hmem : v ∈ (Finset.univ : Finset V).erase 0 := mem_erase.mpr ⟨hv0, mem_univ _⟩
      calc
        (1 : ℝ) = if ((D.filter (fun x => x - v ∈ D)).card : ℝ) < α ^ 2 * N / 5 then (1 : ℝ) else 0 := by
          simp [hv]
        _ ≤ _ := single_le_sum (f := fun v' : V =>
            if ((D.filter (fun x => x - v' ∈ D)).card : ℝ) < α ^ 2 * N / 5 then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hmem
    · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hv_bound : ∀ v ∈ (Finset.univ : Finset V).erase 0,
      bernSum α Finset.univ
        (fun D => if ((D.filter (fun x => x - v ∈ D)).card : ℝ) < α ^ 2 * N / 5 then 1 else 0) ≤
        Real.exp (-(α ^ 2 * N / 25)) := by
    intro v hv
    have hv0 : v ≠ 0 := (mem_erase.mp hv).1
    obtain ⟨S, hScard, hSne, hSdisj⟩ := exists_disjoint_pairs_for_diff hp5 v hv0
    let X : Finset V → ℝ := fun D =>
      ∏ x ∈ S, Real.exp (-(if D ∩ ({x, x - v} : Finset V) = {x, x - v} then (1 : ℝ) else 0))
    have hX_le : ∀ D : Finset V,
        ((D.filter (fun x => x - v ∈ D)).card : ℝ) < α ^ 2 * N / 5 →
          Real.exp (-(α ^ 2 * N / 5)) ≤ X D := by
      intro D hD
      have hsub : (S.filter fun x => D ∩ {x, x - v} = {x, x - v}) ⊆
          D.filter (fun x => x - v ∈ D) := by
        intro x hx
        have hpair : ({x, x - v} : Finset V) ⊆ D :=
          (mem_filter.mp hx).2 ▸ inter_subset_left
        exact mem_filter.mpr ⟨hpair (mem_insert_self x _),
          hpair (mem_insert_of_mem (mem_singleton_self _))⟩
      have hsum_le : (∑ x ∈ S, if D ∩ ({x, x - v} : Finset V) = {x, x - v} then (1 : ℝ) else 0) ≤
          ((D.filter (fun x => x - v ∈ D)).card : ℝ) := by
        rw [sum_boole]
        exact_mod_cast card_le_card hsub
      simp only [X, ← Real.exp_sum, sum_neg_distrib]
      exact Real.exp_le_exp.mpr (by linarith)
    have hm := bernSum_markov hα_pos.le hα_le1 (Finset.univ : Finset V)
      (fun D => ((D.filter (fun x => x - v ∈ D)).card : ℝ) < α ^ 2 * N / 5)
      X (fun _ _ => prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (Real.exp_pos (-(α ^ 2 * N / 5)))
      (fun D _ hD => hX_le D hD)
    have hEX : bernSum α Finset.univ X ≤ Real.exp (-(S.card : ℝ) * (α ^ 2 * (1 - Real.exp (-1)))) := by
      have hprod := bernSum_prod_disjoint α (Finset.univ : Finset V) S (fun x => ({x, x - v} : Finset V))
        (fun _ _ => subset_univ _) hSdisj
        (fun x T => Real.exp (-(if T = ({x, x - v} : Finset V) then (1 : ℝ) else 0)))
      change bernSum α Finset.univ X = _ at hprod
      rw [hprod]
      calc
        (∏ x ∈ S, bernSum α ({x, x - v} : Finset V)
            (fun T => Real.exp (-(if T = {x, x - v} then (1 : ℝ) else 0))))
            ≤ ∏ _x ∈ S, Real.exp (-(α ^ 2 * (1 - Real.exp (-1)))) :=
              prod_le_prod_nonneg
                (fun x _ => bernSum_nonneg hα_pos.le hα_le1 _ (fun _ _ => (Real.exp_pos _).le))
                (fun x hx => bernSum_pair_exp (hSne x hx))
        _ = (Real.exp (-(α ^ 2 * (1 - Real.exp (-1))))) ^ S.card := by rw [prod_const]
        _ = Real.exp (-(S.card : ℝ) * (α ^ 2 * (1 - Real.exp (-1)))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_neg1 : Real.exp (-1) < 2 / 5 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    calc
      bernSum α Finset.univ
          (fun D => if ((D.filter (fun x => x - v ∈ D)).card : ℝ) < α ^ 2 * N / 5 then 1 else 0)
          ≤ bernSum α Finset.univ X / Real.exp (-(α ^ 2 * N / 5)) := hm
      _ ≤ Real.exp (-(S.card : ℝ) * (α ^ 2 * (1 - Real.exp (-1)))) /
          Real.exp (-(α ^ 2 * N / 5)) := div_le_div_of_nonneg_right hEX (Real.exp_pos _).le
      _ = Real.exp (α ^ 2 * N / 5 - (S.card : ℝ) * (α ^ 2 * (1 - Real.exp (-1)))) := by
          rw [← Real.exp_sub]; congr 1; ring
      _ ≤ Real.exp (-(α ^ 2 * N / 25)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (3 / 5 : ℝ) ≤ 1 - Real.exp (-1) := by linarith
          have h2 : (2 / 5 : ℝ) * N * (α ^ 2 * (3 / 5)) ≤
              (S.card : ℝ) * (α ^ 2 * (1 - Real.exp (-1))) :=
            mul_le_mul hScard (mul_le_mul_of_nonneg_left h1 (by positivity))
              (by positivity) (by positivity)
          linarith
  have hNexp : N * Real.exp (-(α ^ 2 * N / 25)) < 1 / 4 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have hx_nn : 0 ≤ α ^ 2 * N / 25 := by positivity
    have hquad : (α ^ 2 * N / 25) ^ 2 / 2 ≤ Real.exp (α ^ 2 * N / 25) := by
      have hsum := Real.sum_le_exp_of_nonneg hx_nn 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      nlinarith
    have hpow_cmp : 5000 * N < (α ^ 2 * N) ^ 2 := by
      rw [hα2N_eq, ← pow_mul]
      have hexp_ge : a ^ 2 + 6 ≤ (a ^ 2 - 2 * a) * 2 := by
        have : 4 * a + 6 ≤ a ^ 2 := by nlinarith
        omega
      have h56 : (5000 : ℝ) < (p : ℝ) ^ 6 := by
        have : (5 : ℝ) ^ 6 ≤ (p : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hp5r 6
        norm_num at this
        linarith
      calc
        5000 * N = 5000 * (p : ℝ) ^ (a ^ 2) := rfl
        _ < (p : ℝ) ^ 6 * (p : ℝ) ^ (a ^ 2) := mul_lt_mul_of_pos_right h56 (pow_pos hp_pos _)
        _ = (p : ℝ) ^ (a ^ 2 + 6) := by rw [← pow_add, add_comm]
        _ ≤ (p : ℝ) ^ ((a ^ 2 - 2 * a) * 2) := pow_le_pow_right₀ (by linarith) hexp_ge
    nlinarith
  calc
    bernSum α Finset.univ (fun D : Finset V =>
        if ∃ v : V, v ≠ 0 ∧ ((D.filter (fun x => x - v ∈ D)).card : ℝ) < α ^ 2 * N / 5 then 1 else 0)
        ≤ bernSum α Finset.univ (fun D => ∑ v ∈ (Finset.univ : Finset V).erase 0,
            if ((D.filter (fun x => x - v ∈ D)).card : ℝ) < α ^ 2 * N / 5 then 1 else 0) :=
          bernSum_mono hα_pos.le hα_le1 Finset.univ (fun D _ => hpt D)
    _ = ∑ v ∈ (Finset.univ : Finset V).erase 0, bernSum α Finset.univ
          (fun D => if ((D.filter (fun x => x - v ∈ D)).card : ℝ) < α ^ 2 * N / 5 then 1 else 0) :=
          bernSum_sum α Finset.univ _ _
    _ ≤ ∑ _v ∈ (Finset.univ : Finset V).erase 0, Real.exp (-(α ^ 2 * N / 25)) :=
          sum_le_sum hv_bound
    _ = (((Finset.univ : Finset V).erase 0).card : ℝ) * Real.exp (-(α ^ 2 * N / 25)) := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ N * Real.exp (-(α ^ 2 * N / 25)) := by
          have hc : (((Finset.univ : Finset V).erase 0).card : ℝ) ≤ N := by
            rw [← hN_card]
            exact_mod_cast card_le_univ _
          exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ < 1 / 4 := hNexp

private lemma bad3_bound {p a : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (ha8 : 8 ≤ a) :
    let n := a ^ 2
    let V := Fin n → ZMod p
    let α : ℝ := ((p : ℝ) ^ a)⁻¹
    let T_fn : ℕ → ℝ := fun k => 7 * α * (p : ℝ) ^ k + ((n * (k + 1) : ℕ) : ℝ) * Real.log p + 1
    bernSum α (Finset.univ : Finset V)
      (fun D => if ∃ k ∈ Icc 1 n, a < 2 * k ∧
          ∃ (a₀ : V) (f : Fin k → V), Function.Injective (linImage f) ∧
            T_fn k ≤ ((D ∩ cosetOf f a₀).card : ℝ)
        then 1 else 0) < 1 / 4 := by
  intro n V α T_fn
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hα_pos : 0 < α := inv_pos.mpr (pow_pos hp_pos a)
  have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have ⟨_, _, hexp2_lt⟩ := exp_one_bounds
  have hcardV : Fintype.card V = p ^ n := by
    simp [V, ZMod.card]
  have hpt : ∀ D : Finset V,
      (if ∃ k ∈ Icc 1 n, a < 2 * k ∧
          ∃ (a₀ : V) (f : Fin k → V), Function.Injective (linImage f) ∧
            T_fn k ≤ ((D ∩ cosetOf f a₀).card : ℝ)
        then (1 : ℝ) else 0) ≤
      ∑ k ∈ Icc 1 n, ∑ a₀ : V, ∑ f : Fin k → V,
        if Function.Injective (linImage f) ∧ T_fn k ≤ ((D ∩ cosetOf f a₀).card : ℝ)
          then (1 : ℝ) else 0 := by
    intro D
    split_ifs with h
    · obtain ⟨k, hk, _, a₀, f, hf, hT⟩ := h
      have h1 : (1 : ℝ) ≤ ∑ f' : Fin k → V,
          if Function.Injective (linImage f') ∧ T_fn k ≤ ((D ∩ cosetOf f' a₀).card : ℝ)
            then (1 : ℝ) else 0 := by
        calc
          (1 : ℝ) = if Function.Injective (linImage f) ∧ T_fn k ≤ ((D ∩ cosetOf f a₀).card : ℝ)
              then (1 : ℝ) else 0 := by simp [hf, hT]
          _ ≤ _ := single_le_sum
            (f := fun f' : Fin k → V =>
              if Function.Injective (linImage f') ∧ T_fn k ≤ ((D ∩ cosetOf f' a₀).card : ℝ)
                then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (mem_univ f)
      have h2 : (1 : ℝ) ≤ ∑ a₀' : V, ∑ f' : Fin k → V,
          if Function.Injective (linImage f') ∧ T_fn k ≤ ((D ∩ cosetOf f' a₀').card : ℝ)
            then (1 : ℝ) else 0 :=
        h1.trans (single_le_sum
          (f := fun a₀' : V => ∑ f' : Fin k → V,
            if Function.Injective (linImage f') ∧ T_fn k ≤ ((D ∩ cosetOf f' a₀').card : ℝ)
              then (1 : ℝ) else 0)
          (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) (mem_univ a₀))
      exact h2.trans (single_le_sum
        (f := fun k' : ℕ => ∑ a₀' : V, ∑ f' : Fin k' → V,
          if Function.Injective (linImage f') ∧ T_fn k' ≤ ((D ∩ cosetOf f' a₀').card : ℝ)
            then (1 : ℝ) else 0)
        (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) hk)
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hterm : ∀ k ∈ Icc 1 n, ∀ (a₀ : V) (f : Fin k → V),
      bernSum α Finset.univ
        (fun D => if Function.Injective (linImage f) ∧ T_fn k ≤ ((D ∩ cosetOf f a₀).card : ℝ)
          then 1 else 0) ≤ Real.exp (-2 * ((n * (k + 1) : ℕ) : ℝ) * Real.log p) := by
    intro k _ a₀ f
    by_cases hf : Function.Injective (linImage f)
    · simp only [hf, true_and]
      have hm := bernSum_markov hα_pos.le hα_le1 (Finset.univ : Finset V)
        (fun D => T_fn k ≤ ((D ∩ cosetOf f a₀).card : ℝ))
        (fun D => Real.exp (2 * ((D ∩ cosetOf f a₀).card : ℝ)))
        (fun _ _ => (Real.exp_pos _).le)
        (Real.exp_pos (2 * T_fn k))
        (fun D _ hD => Real.exp_le_exp.mpr (by linarith))
      have he := bernSum_exp_card hα_pos.le hα_le1 (Finset.univ : Finset V) (cosetOf f a₀) (subset_univ _) 2
      rw [cosetOf_card f hf a₀, Nat.cast_pow] at he
      calc
        bernSum α Finset.univ (fun D => if T_fn k ≤ ((D ∩ cosetOf f a₀).card : ℝ) then 1 else 0)
            ≤ bernSum α Finset.univ (fun D => Real.exp (2 * ((D ∩ cosetOf f a₀).card : ℝ))) /
                Real.exp (2 * T_fn k) := hm
        _ ≤ Real.exp ((p : ℝ) ^ k * α * (Real.exp 2 - 1)) / Real.exp (2 * T_fn k) :=
            div_le_div_of_nonneg_right he (Real.exp_pos _).le
        _ = Real.exp ((p : ℝ) ^ k * α * (Real.exp 2 - 1) - 2 * T_fn k) := by rw [← Real.exp_sub]
        _ ≤ Real.exp (-2 * ((n * (k + 1) : ℕ) : ℝ) * Real.log p) := by
            refine Real.exp_le_exp.mpr ?_
            simp only [T_fn]
            have hnn : 0 ≤ (p : ℝ) ^ k * α := by positivity
            nlinarith
    · simp only [hf, false_and, ↓reduceIte]
      have h0 : bernSum α (Finset.univ : Finset V) (fun _ => (0 : ℝ)) = 0 := by simp [bernSum]
      rw [h0]
      exact (Real.exp_pos _).le
  have hsum_k : ∀ k ∈ Icc 1 n,
      (∑ _a₀ : V, ∑ _f : Fin k → V, Real.exp (-2 * ((n * (k + 1) : ℕ) : ℝ) * Real.log p)) ≤
        ((p : ℝ) ^ (2 * n))⁻¹ := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hcard_fk : Fintype.card (Fin k → V) = (p ^ n) ^ k := by
      rw [Fintype.card_fun, Fintype.card_fin, hcardV]
    rw [sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul, card_univ, card_univ,
      hcardV, hcard_fk, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    have hprod : (p : ℝ) ^ n * (p : ℝ) ^ (n * k) = (p : ℝ) ^ (n * (k + 1)) := by
      rw [← pow_add]; congr 1; ring
    have hexp_eq : Real.exp (-2 * ((n * (k + 1) : ℕ) : ℝ) * Real.log p) =
        (((p : ℝ) ^ (n * (k + 1))) ^ 2)⁻¹ := by
      rw [show -2 * ((n * (k + 1) : ℕ) : ℝ) * Real.log p =
          -(((2 * (n * (k + 1)) : ℕ) : ℝ) * Real.log p) by push_cast; ring,
        Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hp_pos _), mul_comm 2, pow_mul]
    rw [← mul_assoc, hprod, hexp_eq, sq, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos hp_pos _).ne', one_mul]
    refine inv_anti₀ (pow_pos hp_pos _) (pow_le_pow_right₀ (by linarith) ?_)
    nlinarith
  have hfinal : (n : ℝ) * ((p : ℝ) ^ (2 * n))⁻¹ < 1 / 4 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (pow_pos hp_pos _)]
    have hn1 : 1 ≤ n := by show 1 ≤ a ^ 2; nlinarith
    have h1 : 4 * n < 5 ^ (2 * n) := by
      have hlt : 2 * n < 2 ^ (2 * n) := Nat.lt_two_pow_self
      have h25 : 2 ^ (2 * n) * 2 ^ (2 * n) ≤ 5 ^ (2 * n) := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) _
      have h2ge2 : 2 ≤ 2 ^ (2 * n) :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 2 * n))
      nlinarith
    have h2 : (5 : ℝ) ^ (2 * n) ≤ (p : ℝ) ^ (2 * n) := pow_le_pow_left₀ (by norm_num) hp5r _
    have h1r : ((4 * n : ℕ) : ℝ) < (5 : ℝ) ^ (2 * n) := by exact_mod_cast h1
    push_cast at h1r
    linarith
  calc
    bernSum α Finset.univ (fun D : Finset V =>
        if ∃ k ∈ Icc 1 n, a < 2 * k ∧
            ∃ (a₀ : V) (f : Fin k → V), Function.Injective (linImage f) ∧
              T_fn k ≤ ((D ∩ cosetOf f a₀).card : ℝ)
          then 1 else 0)
        ≤ bernSum α Finset.univ (fun D => ∑ k ∈ Icc 1 n, ∑ a₀ : V, ∑ f : Fin k → V,
            if Function.Injective (linImage f) ∧ T_fn k ≤ ((D ∩ cosetOf f a₀).card : ℝ)
              then 1 else 0) := bernSum_mono hα_pos.le hα_le1 Finset.univ (fun D _ => hpt D)
    _ = ∑ k ∈ Icc 1 n, ∑ a₀ : V, ∑ f : Fin k → V,
          bernSum α Finset.univ
            (fun D => if Function.Injective (linImage f) ∧ T_fn k ≤ ((D ∩ cosetOf f a₀).card : ℝ)
              then 1 else 0) := by
          rw [bernSum_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [bernSum_sum]
          refine sum_congr rfl fun a₀ _ => ?_
          rw [bernSum_sum]
    _ ≤ ∑ k ∈ Icc 1 n, ∑ a₀ : V, ∑ f : Fin k → V,
          Real.exp (-2 * ((n * (k + 1) : ℕ) : ℝ) * Real.log p) :=
          sum_le_sum fun k hk => sum_le_sum fun a₀ _ => sum_le_sum fun f _ => hterm k hk a₀ f
    _ ≤ ∑ _k ∈ Icc 1 n, ((p : ℝ) ^ (2 * n))⁻¹ := sum_le_sum hsum_k
    _ = (n : ℝ) * ((p : ℝ) ^ (2 * n))⁻¹ := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
    _ < 1 / 4 := hfinal

private lemma bad4_single_bound {p a r k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (har : 2 * (r + 1) ≤ a) (hk : k ∈ Icc 1 (a / 2)) (f : Fin k → (Fin (a ^ 2) → ZMod p)) :
    let n := a ^ 2
    let V := Fin n → ZMod p
    let α : ℝ := ((p : ℝ) ^ a)⁻¹
    let q0 : ℝ := ((p : ℝ) ^ (r * (a / 2)))⁻¹
    bernSum α (Finset.univ : Finset V)
      (fun D => if Function.Injective (linImage f) ∧
          8 * (p : ℝ) ^ (n - k) * q0 ≤
            (((cosetsOf f).filter (fun A => r ≤ (D ∩ A).card)).card : ℝ)
        then 1 else 0) ≤ Real.exp (-9 * (p : ℝ) ^ (n / 2)) := by
  intro n V α q0
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hα_pos : 0 < α := inv_pos.mpr (pow_pos hp_pos a)
  have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have ⟨_, _, hexp2_lt⟩ := exp_one_bounds
  have hk_le : k ≤ a / 2 := (mem_Icc.mp hk).2
  have hka : k ≤ a := le_trans hk_le (Nat.div_le_self a 2)
  have hkn : k ≤ n := by
    have : a ≤ a ^ 2 := by nlinarith
    exact le_trans hka this
  by_cases hf : Function.Injective (linImage f)
  · simp only [hf, true_and]
    let U : ℝ := 8 * (p : ℝ) ^ (n - k) * q0
    let X : Finset V → ℝ := fun D =>
      ∏ A ∈ cosetsOf f, Real.exp (2 * (if r ≤ (D ∩ A).card then (1 : ℝ) else 0))
    have hX_ge : ∀ D : Finset V,
        U ≤ (((cosetsOf f).filter (fun A => r ≤ (D ∩ A).card)).card : ℝ) →
          Real.exp (2 * U) ≤ X D := by
      intro D hD
      simp only [X, ← Real.exp_sum, ← mul_sum, sum_boole]
      exact Real.exp_le_exp.mpr (by linarith)
    have hm := bernSum_markov hα_pos.le hα_le1 (Finset.univ : Finset V)
      (fun D => U ≤ (((cosetsOf f).filter (fun A => r ≤ (D ∩ A).card)).card : ℝ))
      X (fun _ _ => prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (Real.exp_pos (2 * U)) (fun D _ hD => hX_ge D hD)
    have hcoset_le : ∀ A ∈ cosetsOf f,
        bernSum α A (fun T => Real.exp (2 * (if r ≤ T.card then (1 : ℝ) else 0))) ≤
          Real.exp (7 * q0) := by
      intro A hA
      obtain ⟨a₀, _, rfl⟩ := mem_image.mp hA
      have hAcard : (cosetOf f a₀).card = p ^ k := cosetOf_card f hf a₀
      have hqA : bernSum α (cosetOf f a₀) (fun T => if r ≤ T.card then 1 else 0) ≤ q0 := by
        have h1 := bernSum_card_ge_le hα_pos.le hα_le1 (cosetOf f a₀) r
        rw [hAcard, Nat.cast_pow] at h1
        refine h1.trans ?_
        have hratio : (p : ℝ) ^ k * α = ((p : ℝ) ^ (a - k))⁻¹ := by
          calc
            (p : ℝ) ^ k * α = (p : ℝ) ^ k * (((p : ℝ) ^ k * (p : ℝ) ^ (a - k))⁻¹) := by
              simp only [α, ← pow_add, Nat.add_sub_cancel' hka]
            _ = ((p : ℝ) ^ (a - k))⁻¹ := by
              rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos hp_pos k).ne', one_mul]
        rw [hratio, inv_pow, ← pow_mul]
        refine inv_anti₀ (pow_pos hp_pos _) (pow_le_pow_right₀ (by linarith) ?_)
        have hdiv : a / 2 ≤ a - k := by omega
        calc
          r * (a / 2) = (a / 2) * r := mul_comm _ _
          _ ≤ (a - k) * r := Nat.mul_le_mul_right r hdiv
      have hrew : ∀ T : Finset V,
          Real.exp (2 * (if r ≤ T.card then (1 : ℝ) else 0)) =
            1 + (Real.exp 2 - 1) * (if r ≤ T.card then (1 : ℝ) else 0) := by
        intro T; split_ifs <;> simp
      simp_rw [hrew]
      rw [bernSum_add, bernSum_const_one, bernSum_const_mul]
      have hnn : 0 ≤ bernSum α (cosetOf f a₀) (fun T => if r ≤ T.card then 1 else 0) :=
        bernSum_nonneg hα_pos.le hα_le1 _ (fun _ _ => by split_ifs <;> norm_num)
      have hpos : 0 ≤ Real.exp 2 - 1 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h7 : 1 + (Real.exp 2 - 1) *
          bernSum α (cosetOf f a₀) (fun T => if r ≤ T.card then 1 else 0) ≤ 1 + 7 * q0 := by
        nlinarith
      exact h7.trans (by linarith [Real.add_one_le_exp (7 * q0)])
    have hEX : bernSum α Finset.univ X ≤ Real.exp (7 * (p : ℝ) ^ (n - k) * q0) := by
      have hprod := bernSum_prod_disjoint α (Finset.univ : Finset V) (cosetsOf f) id
        (fun _ _ => subset_univ _) (cosetsOf_pairwiseDisjoint f)
        (fun _ T => Real.exp (2 * (if r ≤ T.card then (1 : ℝ) else 0)))
      change bernSum α Finset.univ X = _ at hprod
      rw [hprod]
      calc
        (∏ A ∈ cosetsOf f, bernSum α A (fun T => Real.exp (2 * (if r ≤ T.card then (1 : ℝ) else 0))))
            ≤ ∏ _A ∈ cosetsOf f, Real.exp (7 * q0) :=
              prod_le_prod_nonneg
                (fun A _ => bernSum_nonneg hα_pos.le hα_le1 _ (fun _ _ => (Real.exp_pos _).le))
                hcoset_le
        _ = (Real.exp (7 * q0)) ^ (cosetsOf f).card := by rw [prod_const]
        _ = Real.exp (((cosetsOf f).card : ℝ) * (7 * q0)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (7 * (p : ℝ) ^ (n - k) * q0) := by
              rw [cosetsOf_card f hf hkn, Nat.cast_pow]; congr 1; ring
    have hMq0 : (p : ℝ) ^ (n / 2) ≤ (p : ℝ) ^ (n - k) * q0 := by
      have hexp_ok : n / 2 + r * (a / 2) ≤ n - k := by
        have h1 : k + r * (a / 2) ≤ (r + 1) * a := by
          have : r * (a / 2) ≤ r * a := Nat.mul_le_mul_left r (Nat.div_le_self a 2)
          nlinarith
        have h2 : 2 * ((r + 1) * a) ≤ a ^ 2 := by nlinarith
        change a ^ 2 / 2 + r * (a / 2) ≤ a ^ 2 - k
        omega
      simp only [q0]
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hp_pos _), ← pow_add]
      exact pow_le_pow_right₀ (by linarith) hexp_ok
    calc
      bernSum α Finset.univ
          (fun D => if U ≤ (((cosetsOf f).filter (fun A => r ≤ (D ∩ A).card)).card : ℝ) then 1 else 0)
          ≤ bernSum α Finset.univ X / Real.exp (2 * U) := hm
      _ ≤ Real.exp (7 * (p : ℝ) ^ (n - k) * q0) / Real.exp (2 * U) :=
          div_le_div_of_nonneg_right hEX (Real.exp_pos _).le
      _ = Real.exp (-(9 * ((p : ℝ) ^ (n - k) * q0))) := by
          rw [← Real.exp_sub]; simp only [U]; congr 1; ring
      _ ≤ Real.exp (-9 * (p : ℝ) ^ (n / 2)) := by
          refine Real.exp_le_exp.mpr ?_; linarith
  · simp only [hf, false_and, ↓reduceIte]
    have h0 : bernSum α (Finset.univ : Finset V) (fun _ => (0 : ℝ)) = 0 := by simp [bernSum]
    rw [h0]
    exact (Real.exp_pos _).le

private lemma bad4_bound {p a r : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (ha8 : 8 ≤ a) (har : 2 * (r + 1) ≤ a) :
    let n := a ^ 2
    let V := Fin n → ZMod p
    let α : ℝ := ((p : ℝ) ^ a)⁻¹
    let q0 : ℝ := ((p : ℝ) ^ (r * (a / 2)))⁻¹
    bernSum α (Finset.univ : Finset V)
      (fun D => if ∃ k ∈ Icc 1 (a / 2),
          ∃ f : Fin k → V, Function.Injective (linImage f) ∧
            8 * (p : ℝ) ^ (n - k) * q0 ≤
              (((cosetsOf f).filter (fun A => r ≤ (D ∩ A).card)).card : ℝ)
        then 1 else 0) < 1 / 4 := by
  intro n V α q0
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hα_pos : 0 < α := inv_pos.mpr (pow_pos hp_pos a)
  have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hcardV : Fintype.card V = p ^ n := by
    simp [V, ZMod.card]
  have hpt : ∀ D : Finset V,
      (if ∃ k ∈ Icc 1 (a / 2),
          ∃ f : Fin k → V, Function.Injective (linImage f) ∧
            8 * (p : ℝ) ^ (n - k) * q0 ≤
              (((cosetsOf f).filter (fun A => r ≤ (D ∩ A).card)).card : ℝ)
        then (1 : ℝ) else 0) ≤
      ∑ k ∈ Icc 1 (a / 2), ∑ f : Fin k → V,
        if Function.Injective (linImage f) ∧
            8 * (p : ℝ) ^ (n - k) * q0 ≤
              (((cosetsOf f).filter (fun A => r ≤ (D ∩ A).card)).card : ℝ)
          then (1 : ℝ) else 0 := by
    intro D
    split_ifs with h
    · obtain ⟨k, hk, f, hf, hK⟩ := h
      have h1 : (1 : ℝ) ≤ ∑ f' : Fin k → V,
          if Function.Injective (linImage f') ∧
              8 * (p : ℝ) ^ (n - k) * q0 ≤
                (((cosetsOf f').filter (fun A => r ≤ (D ∩ A).card)).card : ℝ)
            then (1 : ℝ) else 0 := by
        calc
          (1 : ℝ) = if Function.Injective (linImage f) ∧
              8 * (p : ℝ) ^ (n - k) * q0 ≤
                (((cosetsOf f).filter (fun A => r ≤ (D ∩ A).card)).card : ℝ)
              then (1 : ℝ) else 0 := by simp [hf, hK]
          _ ≤ _ := single_le_sum
            (f := fun f' : Fin k → V =>
              if Function.Injective (linImage f') ∧
                  8 * (p : ℝ) ^ (n - k) * q0 ≤
                    (((cosetsOf f').filter (fun A => r ≤ (D ∩ A).card)).card : ℝ)
                then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (mem_univ f)
      exact h1.trans (single_le_sum
        (f := fun k' : ℕ => ∑ f' : Fin k' → V,
          if Function.Injective (linImage f') ∧
              8 * (p : ℝ) ^ (n - k') * q0 ≤
                (((cosetsOf f').filter (fun A => r ≤ (D ∩ A).card)).card : ℝ)
            then (1 : ℝ) else 0)
        (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) hk)
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hfinal : ((a / 2 : ℕ) : ℝ) * (p : ℝ) ^ (n * (a / 2)) * Real.exp (-9 * (p : ℝ) ^ (n / 2)) < 1 / 4 := by
    have hlog_lhs : Real.log (4 * ((a / 2 : ℕ) : ℝ) * (p : ℝ) ^ (n * (a / 2))) <
        9 * (p : ℝ) ^ (n / 2) := by
      have ha2_pos : (0 : ℝ) < ((a / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a / 2)
      have hlogp_le : Real.log (p : ℝ) ≤ (p : ℝ) := by linarith [Real.log_le_sub_one_of_pos hp_pos]
      have hlog4a : Real.log (4 * ((a / 2 : ℕ) : ℝ)) ≤ 4 * (a : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * ((a / 2 : ℕ) : ℝ) by positivity)
        have h2 : ((a / 2 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.div_le_self a 2
        linarith
      have hpow_ge : (p : ℝ) * (a : ℝ) ^ 3 ≤ (p : ℝ) ^ (n / 2) := by
        have hlt : a < p ^ a := by
          have h1 : a < 2 ^ a := Nat.lt_two_pow_self
          have h2 : 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left (by omega) a
          omega
        have h3 : (a : ℝ) ^ 3 ≤ ((p : ℝ) ^ a) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlt.le) 3
        have h3' : (a : ℝ) ^ 3 ≤ (p : ℝ) ^ (3 * a) := by
          rw [mul_comm, pow_mul]; exact h3
        have hexp : 3 * a + 1 ≤ n / 2 := by
          have hsq : 2 * (3 * a + 1) ≤ a ^ 2 := by nlinarith
          exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by rw [mul_comm]; exact hsq)
        calc
          (p : ℝ) * (a : ℝ) ^ 3 ≤ (p : ℝ) * (p : ℝ) ^ (3 * a) :=
            mul_le_mul_of_nonneg_left h3' hp_pos.le
          _ = (p : ℝ) ^ (3 * a + 1) := by rw [pow_succ']
          _ ≤ (p : ℝ) ^ (n / 2) := pow_le_pow_right₀ (by linarith) hexp
      have hna : ((n * (a / 2) : ℕ) : ℝ) ≤ (a : ℝ) ^ 3 := by
        have : n * (a / 2) ≤ a ^ 3 := by
          have : a / 2 ≤ a := Nat.div_le_self a 2
          calc n * (a / 2) ≤ n * a := Nat.mul_le_mul_left n this
            _ = a ^ 3 := by simp only [n]; ring
        exact_mod_cast this
      rw [Real.log_mul (by positivity) (pow_pos hp_pos _).ne', Real.log_pow]
      have ha8r : (8 : ℝ) ≤ a := by exact_mod_cast ha8
      have hterm1 : ((n * (a / 2) : ℕ) : ℝ) * Real.log p ≤ (a : ℝ) ^ 3 * p :=
        mul_le_mul hna hlogp_le hlogp_pos.le (by positivity)
      have ha3_ge : (64 : ℝ) * (a : ℝ) ≤ (a : ℝ) ^ 3 := by
        have hsq : (64 : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith
        nlinarith
      have h4a : 4 * (a : ℝ) < (a : ℝ) ^ 3 * p := by nlinarith
      nlinarith
    have hexp_lt := Real.exp_lt_exp.mpr hlog_lhs
    have hpos_lhs : 0 < 4 * ((a / 2 : ℕ) : ℝ) * (p : ℝ) ^ (n * (a / 2)) := by
      have : (0 : ℝ) < ((a / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a / 2)
      positivity
    rw [Real.exp_log hpos_lhs] at hexp_lt
    rw [show (-9 : ℝ) * (p : ℝ) ^ (n / 2) = -(9 * (p : ℝ) ^ (n / 2)) by ring,
      Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith
  calc
    bernSum α Finset.univ (fun D : Finset V =>
        if ∃ k ∈ Icc 1 (a / 2),
            ∃ f : Fin k → V, Function.Injective (linImage f) ∧
              8 * (p : ℝ) ^ (n - k) * q0 ≤
                (((cosetsOf f).filter (fun A => r ≤ (D ∩ A).card)).card : ℝ)
          then 1 else 0)
        ≤ bernSum α Finset.univ (fun D => ∑ k ∈ Icc 1 (a / 2), ∑ f : Fin k → V,
            if Function.Injective (linImage f) ∧
                8 * (p : ℝ) ^ (n - k) * q0 ≤
                  (((cosetsOf f).filter (fun A => r ≤ (D ∩ A).card)).card : ℝ)
              then 1 else 0) := bernSum_mono hα_pos.le hα_le1 Finset.univ (fun D _ => hpt D)
    _ = ∑ k ∈ Icc 1 (a / 2), ∑ f : Fin k → V,
          bernSum α Finset.univ
            (fun D => if Function.Injective (linImage f) ∧
                8 * (p : ℝ) ^ (n - k) * q0 ≤
                  (((cosetsOf f).filter (fun A => r ≤ (D ∩ A).card)).card : ℝ)
              then 1 else 0) := by
          rw [bernSum_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [bernSum_sum]
    _ ≤ ∑ k ∈ Icc 1 (a / 2), ∑ _f : Fin k → V, Real.exp (-9 * (p : ℝ) ^ (n / 2)) :=
          sum_le_sum fun k hk => sum_le_sum fun f _ => bad4_single_bound hp5 har hk f
    _ ≤ ∑ _k ∈ Icc 1 (a / 2), (p : ℝ) ^ (n * (a / 2)) * Real.exp (-9 * (p : ℝ) ^ (n / 2)) := by
          refine sum_le_sum fun k hk => ?_
          have hcard_fk : Fintype.card (Fin k → V) = (p ^ n) ^ k := by
            rw [Fintype.card_fun, Fintype.card_fin, hcardV]
          rw [sum_const, nsmul_eq_mul, card_univ, hcard_fk,
            Nat.cast_pow, Nat.cast_pow, ← pow_mul]
          refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) ?_) (Real.exp_pos _).le
          exact Nat.mul_le_mul_left n (mem_Icc.mp hk).2
    _ = ((a / 2 : ℕ) : ℝ) * (p : ℝ) ^ (n * (a / 2)) * Real.exp (-9 * (p : ℝ) ^ (n / 2)) := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; ring
    _ < 1 / 4 := hfinal

private lemma exists_avoid_four {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P₁ P₂ P₃ P₄ : Finset ι → Prop}
    {d₁ : DecidablePred P₁} {d₂ : DecidablePred P₂}
    {d₃ : DecidablePred P₃} {d₄ : DecidablePred P₄}
    (h₁ : bernSum α (Finset.univ : Finset ι) (fun D => @ite ℝ (P₁ D) (d₁ D) 1 0) < 1 / 4)
    (h₂ : bernSum α (Finset.univ : Finset ι) (fun D => @ite ℝ (P₂ D) (d₂ D) 1 0) < 1 / 4)
    (h₃ : bernSum α (Finset.univ : Finset ι) (fun D => @ite ℝ (P₃ D) (d₃ D) 1 0) < 1 / 4)
    (h₄ : bernSum α (Finset.univ : Finset ι) (fun D => @ite ℝ (P₄ D) (d₄ D) 1 0) < 1 / 4) :
    ∃ D : Finset ι, ¬ P₁ D ∧ ¬ P₂ D ∧ ¬ P₃ D ∧ ¬ P₄ D := by
  have hsum_lt : bernSum α (Finset.univ : Finset ι)
      (fun D => (@ite ℝ (P₁ D) (d₁ D) 1 0) + (@ite ℝ (P₂ D) (d₂ D) 1 0) +
        (@ite ℝ (P₃ D) (d₃ D) 1 0) + (@ite ℝ (P₄ D) (d₄ D) 1 0)) <
      bernSum α (Finset.univ : Finset ι) (fun _ => 1) := by
    rw [bernSum_add, bernSum_add, bernSum_add, bernSum_const_one]
    linarith
  by_contra hall
  push Not at hall
  have hnn : ∀ (Q : Prop) (d : Decidable Q), (0 : ℝ) ≤ @ite ℝ Q d 1 0 := fun Q d => by
    by_cases h : Q
    · rw [ite_eq_left h]; norm_num
    · rw [ite_eq_right h]
  have hge : bernSum α (Finset.univ : Finset ι) (fun _ => 1) ≤ bernSum α (Finset.univ : Finset ι)
      (fun D => (@ite ℝ (P₁ D) (d₁ D) 1 0) + (@ite ℝ (P₂ D) (d₂ D) 1 0) +
        (@ite ℝ (P₃ D) (d₃ D) 1 0) + (@ite ℝ (P₄ D) (d₄ D) 1 0)) := by
    refine bernSum_mono hα0 hα1 (Finset.univ : Finset ι) fun D _ => ?_
    have n1 := hnn (P₁ D) (d₁ D)
    have n2 := hnn (P₂ D) (d₂ D)
    have n3 := hnn (P₃ D) (d₃ D)
    have n4 := hnn (P₄ D) (d₄ D)
    by_cases hp1 : P₁ D
    · have : @ite ℝ (P₁ D) (d₁ D) 1 0 = 1 := ite_eq_left hp1
      linarith
    by_cases hp2 : P₂ D
    · have : @ite ℝ (P₂ D) (d₂ D) 1 0 = 1 := ite_eq_left hp2
      linarith
    by_cases hp3 : P₃ D
    · have : @ite ℝ (P₃ D) (d₃ D) 1 0 = 1 := ite_eq_left hp3
      linarith
    have hp4 : P₄ D := hall D hp1 hp2 hp3
    have : @ite ℝ (P₄ D) (d₄ D) 1 0 = 1 := ite_eq_left hp4
    linarith
  linarith

private lemma exists_good_D {p a r : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (ha8 : 8 ≤ a) (har : 2 * (r + 1) ≤ a) :
    let n := a ^ 2
    let V := Fin n → ZMod p
    let N : ℝ := (p : ℝ) ^ n
    let α : ℝ := ((p : ℝ) ^ a)⁻¹
    ∃ D : Finset V,
      α * N / 2 ≤ D.card ∧
      (D.card : ℝ) ≤ 2 * α * N ∧
      (∀ v : V, α ^ 2 * N / 5 ≤ ((D.filter (fun x => x - v ∈ D)).card : ℝ)) ∧
      (∀ k : ℕ, a < 2 * k → k ≤ n →
        ∀ (a₀ : V) (f : Fin k → V), Function.Injective (linImage f) →
          ((D ∩ cosetOf f a₀).card : ℝ) <
            7 * α * (p : ℝ) ^ k + ((n * (k + 1) : ℕ) : ℝ) * Real.log p + 1) ∧
      (∀ k : ℕ, 1 ≤ k → 2 * k ≤ a →
        ∀ f : Fin k → V, Function.Injective (linImage f) →
          (((cosetsOf f).filter (fun A => r ≤ (D ∩ A).card)).card : ℝ) <
            8 * (p : ℝ) ^ (n - k) * ((p : ℝ) ^ (r * (a / 2)))⁻¹) := by
  intro n V N α
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hα_pos : 0 < α := inv_pos.mpr (pow_pos hp_pos a)
  have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hb1 := bad1_bound (p := p) (a := a) hp5 ha8
  have hb2 := bad2_bound (p := p) (a := a) hp5 ha8
  have hb3 := bad3_bound (p := p) (a := a) hp5 ha8
  have hb4 := bad4_bound (p := p) (a := a) (r := r) hp5 ha8 har
  dsimp only at hb1 hb2 hb3 hb4
  obtain ⟨D, h1, h2, h3, h4⟩ := exists_avoid_four (ι := V) hα_pos.le hα_le1 hb1 hb2 hb3 hb4
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · push Not at h1; exact h1.1
  · push Not at h1; exact h1.2
  · intro v
    by_cases hv : v = 0
    · subst hv
      have hpop0 : (D.filter (fun x => x - 0 ∈ D)).card = D.card := by
        congr 1; ext x; simp
      rw [hpop0]
      push Not at h1
      have hαN_nn : 0 ≤ α * N := by positivity
      have hα2 : α ^ 2 * N ≤ α * N := by
        rw [sq, mul_assoc]
        exact (mul_le_mul_of_nonneg_right hα_le1 hαN_nn).trans_eq (one_mul _)
      linarith [h1.1]
    · by_contra hlt
      push Not at hlt
      exact h2 ⟨v, hv, hlt⟩
  · intro k hk2 hkn a₀ f hf
    by_contra hge
    push Not at hge
    exact h3 ⟨k, mem_Icc.mpr ⟨by omega, hkn⟩, hk2, a₀, f, hf, hge⟩
  · intro k hk1 hk2 f hf
    by_contra hge
    push Not at hge
    exact h4 ⟨k, mem_Icc.mpr ⟨hk1, by omega⟩, f, hf, hge⟩

private lemma small_k_entropy_arith {B lp l2 r_r a_r a2_r : ℝ}
    (hB : 0 < B) (hlp : 0 < lp) (hl2 : 0 < l2) (hl2_lt : l2 < lp)
    (ha8 : 8 ≤ a_r) (hr_ge : 8 * B * lp + 4 ≤ r_r)
    (ha_div2 : (a_r - 1) / 2 ≤ a2_r)
    (ha_big : 2 * B * lp + B * l2 + 6 ≤ a_r) :
    B * (l2 + a_r * lp) * lp < (1 / 2 : ℝ) * (r_r * a2_r * lp - 3 * l2) - l2 := by
  have hr_nn : 0 ≤ r_r := by linarith [show 0 ≤ 8 * B * lp + 4 by positivity]
  have hmul1 : (8 * B * lp + 4) * ((a_r - 1) / 2) ≤ r_r * a2_r :=
    mul_le_mul hr_ge ha_div2 (by linarith) hr_nn
  have hmul2 : (8 * B * lp + 4) * ((a_r - 1) / 2) * lp ≤ r_r * a2_r * lp :=
    mul_le_mul_of_nonneg_right hmul1 hlp.le
  have h1 : B * a_r * lp ^ 2 + (a_r - (2 * B * lp + B * l2 + 1)) * lp > (5 / 2 : ℝ) * l2 := by
    have hba : 0 < B * a_r * lp ^ 2 := by positivity
    have h5 : 5 * lp ≤ (a_r - (2 * B * lp + B * l2 + 1)) * lp := by nlinarith
    linarith
  have halg : (1 / 2 : ℝ) * ((8 * B * lp + 4) * ((a_r - 1) / 2) * lp - 3 * l2) - l2 -
      B * (l2 + a_r * lp) * lp =
      B * a_r * lp ^ 2 + (a_r - (2 * B * lp + B * l2 + 1)) * lp - (5 / 2 : ℝ) * l2 := by
    ring
  linarith

end

end U4BlockAux

theorem Conjectures.BenGreen.U4Block : (
by
  classical
  exact
    ∀ B C ε : ℝ, 0 < B → 0 < C → 0 < ε → ε ≤ 1 →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
    let n := a^2
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    let α := ((p : ℝ)^a)⁻¹
    let l := Real.log (2 / α)
    let pop := fun (D : Finset V) (v : V) => ((D.filter (fun x => x - v ∈ D)).card : ℝ)
    ∃ D : Finset V, α*N/2 ≤ D.card ∧ (D.card : ℝ) ≤ 2*α*N ∧
    (∀ v, α^2*N/5 ≤ pop D v) ∧
    ∀ w : V → ℝ, (∀ x, 0 ≤ w x) → (∀ x, x ∉ D → w x = 0) → (∑ x, w x) = 1 →
    Real.log N + (∑ x, w x * Real.log (w x)) ≤ B * l * Real.log p →
    ∀ j k : ℕ, 0 < k →
    let X := Fin j → ZMod p
    let Y := Fin k → ZMod p
    ∀ (b : V) (L : (X × Y) ≃ₗ[ZMod p] V),
    let m := fun x => ∑ y, w (b + L (x,y))
    let μ := fun x y => w (b + L (x,y)) / m x
    let F := fun (x : X) (z : Y) => ∑ y : Y, (μ x y : ℂ) * ZMod.stdAddChar (-(∑ i, z i * y i))
    (p : ℝ)^C * l < (∑ x, m x * ((p : ℝ)^k * (∑ y, (μ x y)^2) - 1)) ∨
    (∃ z : Y, z ≠ 0 ∧ (p : ℝ)^(-ε) <
     ∑ x, m x * ((∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖F x (t • z)‖^2) / ((p : ℝ) - 1)))) := by
  intro B C ε hB hC hε hε1
  obtain ⟨p₀, hp₀⟩ := U4BlockAux.exists_p0 B ε hB hε
  refine ⟨p₀, fun p hp_inst hp_ge => ?_⟩
  obtain ⟨hp5, hp_eps⟩ := hp₀ p hp_ge
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < Real.log (p : ℝ) := Real.log_lt_log (by norm_num) (by linarith)
  let r : ℕ := Nat.ceil (8 * B * Real.log (p : ℝ)) + 4
  let t : ℕ := r - 1
  have hr_eq : r = t + 1 := by simp [r, t]
  have ht_pos : (0 : ℝ) < t := by
    have : 1 ≤ t := by simp [t, r]
    exact_mod_cast this
  have hr_ge : 8 * B * Real.log (p : ℝ) + 4 ≤ (r : ℝ) := by
    have h1 := Nat.le_ceil (8 * B * Real.log (p : ℝ))
    simp only [r, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have h4t_le : 4 * (t : ℝ) ≤ (p : ℝ) ^ ε := by
    have ht_le : (t : ℝ) ≤ 8 * B * Real.log (p : ℝ) + 4 := by
      have hceil : (Nat.ceil (8 * B * Real.log (p : ℝ)) : ℝ) < 8 * B * Real.log (p : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hteq : (t : ℝ) = (Nat.ceil (8 * B * Real.log (p : ℝ)) : ℝ) + 3 := by
        have ht_nat : t = Nat.ceil (8 * B * Real.log (p : ℝ)) + 3 := by simp [t, r]
        rw [ht_nat]; push_cast; ring
      linarith
    linarith
  obtain ⟨a₁, ha₁⟩ := U4BlockAux.exists_a0_large_k C hp5
  let a₂ : ℕ := Nat.ceil (2 * B * Real.log (p : ℝ) + B * Real.log 2) + 6
  refine ⟨max (max 8 (2 * (r + 1))) (max a₁ a₂), fun a ha => ?_⟩
  have ha8 : 8 ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have har : 2 * (r + 1) ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have ha_a1 : a₁ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha
  have ha_a2 : a₂ ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha
  intro n V N α l pop
  obtain ⟨hbig1, hbig2⟩ := ha₁ a ha_a1
  obtain ⟨D, hD_low, hD_high, hD_pop, hD_large, hD_small⟩ :=
    U4BlockAux.exists_good_D (p := p) (a := a) (r := r) hp5 ha8 har
  refine ⟨D, hD_low, hD_high, hD_pop, ?_⟩
  intro w hw0 hwD hw1 hent j k hk X Y b L m μ F
  have hjk : j + k = n := by
    have hc := Fintype.card_congr L.toEquiv
    simp only [X, Y, V, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← pow_add] at hc
    exact Nat.pow_right_injective (by omega : 2 ≤ p) hc
  have hkn : k ≤ n := by omega
  let f : Fin k → V := fun i => L (0, Pi.single i 1)
  have hlin_eq : ∀ y : Y, U4BlockAux.linImage f y = L (0, y) := by
    intro y
    have hy : y = ∑ i : Fin k, y i • Pi.single i (1 : ZMod p) := by
      ext i₀
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      U4BlockAux.linImage f y = ∑ i, y i • L (0, Pi.single i 1) := rfl
      _ = L (∑ i, y i • ((0 : X), Pi.single i (1 : ZMod p))) := by
        rw [map_sum]; refine sum_congr rfl fun i _ => (map_smul L (y i) _).symm
      _ = L (0, y) := by
        congr 1
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum]
        · simp only [Prod.snd_sum, Prod.smul_snd]
          exact hy.symm
  have hf_inj : Function.Injective (U4BlockAux.linImage f) := by
    intro y₁ y₂ h
    rw [hlin_eq, hlin_eq] at h
    exact congrArg Prod.snd (L.injective h)
  let eV : (X × Y) ≃ V := L.toEquiv.trans (Equiv.addLeft b)
  have hm0 : ∀ x : X, 0 ≤ m x := fun x => sum_nonneg fun y _ => hw0 _
  have hm_sum : (∑ x : X, m x) = 1 := by
    calc
      (∑ x : X, m x) = ∑ pxy : X × Y, w (eV pxy) := by
        rw [Fintype.sum_prod_type]; rfl
      _ = ∑ v : V, w v := Equiv.sum_comp eV w
      _ = 1 := hw1
  have hμ_sum : ∀ x : X, 0 < m x → (∑ y : Y, μ x y) = 1 := by
    intro x hmx
    simp only [μ, ← sum_div]
    exact div_self hmx.ne'
  let S_fib : X → Finset Y := fun x => Finset.univ.filter fun y => b + L (x, y) ∈ D
  have hS_card : ∀ x : X, (S_fib x).card = (D ∩ U4BlockAux.cosetOf f (b + L (x, 0))).card := by
    intro x
    refine Finset.card_bij (fun y _ => b + L (x, y)) ?_ ?_ ?_
    · intro y hy
      refine mem_inter.mpr ⟨(mem_filter.mp hy).2, ?_⟩
      refine mem_image.mpr ⟨U4BlockAux.linImage f y, mem_image.mpr ⟨y, mem_univ _, rfl⟩, ?_⟩
      rw [hlin_eq]
      have hLsplit : L (x, y) = L (x, 0) + L (0, y) := by
        rw [← map_add]; simp
      rw [hLsplit, add_assoc]
    · intro y₁ _ y₂ _ h
      have h1 : L (x, y₁) = L (x, y₂) := add_left_cancel h
      exact congrArg Prod.snd (L.injective h1)
    · intro v hv
      rcases mem_inter.mp hv with ⟨hvD, hvc⟩
      obtain ⟨w₀, hw₀, rfl⟩ := mem_image.mp hvc
      obtain ⟨y, _, rfl⟩ := mem_image.mp hw₀
      have hLsplit : L (x, y) = L (x, 0) + L (0, y) := by
        rw [← map_add]; simp
      have hv_eq : b + L (x, 0) + U4BlockAux.linImage f y = b + L (x, y) := by
        rw [hlin_eq, hLsplit, add_assoc]
      refine ⟨y, mem_filter.mpr ⟨mem_univ _, hv_eq ▸ hvD⟩, hv_eq.symm⟩
  have hCS_fib : ∀ x : X, 0 < m x →
      0 < ((S_fib x).card : ℝ) ∧ ((S_fib x).card : ℝ)⁻¹ ≤ ∑ y : Y, (μ x y) ^ 2 := by
    intro x hmx
    have hsum_S : (∑ y ∈ S_fib x, μ x y) = 1 := by
      rw [← hμ_sum x hmx]
      refine sum_subset (subset_univ (S_fib x)) fun y _ hy => ?_
      have hnotD : b + L (x, y) ∉ D := by simpa [S_fib] using hy
      simp [μ, hwD _ hnotD]
    have hSne : (S_fib x).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, sum_empty] at hsum_S
      norm_num at hsum_S
    have hSpos : (0 : ℝ) < (S_fib x).card := by exact_mod_cast hSne.card_pos
    have hcs := sq_sum_le_card_mul_sum_sq (s := S_fib x) (f := fun y => μ x y)
    rw [hsum_S, one_pow] at hcs
    have hsub_sq : (∑ y ∈ S_fib x, (μ x y) ^ 2) ≤ ∑ y : Y, (μ x y) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    refine ⟨hSpos, ?_⟩
    rw [inv_le_iff_one_le_mul₀' hSpos]
    exact hcs.trans (mul_le_mul_of_nonneg_left hsub_sq hSpos.le)
  have hterm_nonneg : ∀ x : X, 0 ≤ m x * ((p : ℝ) ^ k * (∑ y : Y, (μ x y) ^ 2) - 1) := by
    intro x
    rcases eq_or_lt_of_le (hm0 x) with h0 | hpos
    · rw [← h0, zero_mul]
    · refine mul_nonneg hpos.le ?_
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Y)) (f := fun y => μ x y)
      rw [hμ_sum x hpos, one_pow, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        Nat.cast_pow] at hcs
      linarith
  by_cases hklarge : a < 2 * k
  · left
    have hl_pos : 0 < l := by
      simp only [l, α, div_inv_eq_mul]
      exact Real.log_pos (by
        have : (1 : ℝ) ≤ (p : ℝ) ^ a := one_le_pow₀ (by linarith)
        linarith)
    have hT_lt : 7 * α * (p : ℝ) ^ k + ((n * (k + 1) : ℕ) : ℝ) * Real.log p + 1 <
        (p : ℝ) ^ k / ((p : ℝ) ^ C * l + 1) := by
      have hdenom : 0 < (p : ℝ) ^ C * l + 1 := by positivity
      rw [lt_div_iff₀ hdenom]
      have hpart1 : 7 * α * (p : ℝ) ^ k * ((p : ℝ) ^ C * l + 1) < (p : ℝ) ^ k / 2 := by
        have h1 : 14 * ((p : ℝ) ^ C * l + 1) < (p : ℝ) ^ a := hbig1
        have hpa : 0 < (p : ℝ) ^ a := pow_pos hp_pos a
        have hpk : 0 < (p : ℝ) ^ k := pow_pos hp_pos k
        have h2 := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hpa)
        rw [mul_inv_cancel₀ hpa.ne'] at h2
        have h3 := mul_lt_mul_of_pos_right h2 hpk
        simp only [α]
        linarith
      have hpart2 : (((n * (k + 1) : ℕ) : ℝ) * Real.log p + 1) * ((p : ℝ) ^ C * l + 1) <
          (p : ℝ) ^ k / 2 := by
        have hnk : ((n * (k + 1) : ℕ) : ℝ) ≤ (a : ℝ) ^ 2 * ((a : ℝ) ^ 2 + 1) := by
          have : n * (k + 1) ≤ a ^ 2 * (a ^ 2 + 1) := Nat.mul_le_mul_left n (Nat.add_le_add_right hkn 1)
          exact_mod_cast this
        have hpk_ge : (p : ℝ) ^ (a / 2) ≤ (p : ℝ) ^ k :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have hle : (((n * (k + 1) : ℕ) : ℝ) * Real.log p + 1) * ((p : ℝ) ^ C * l + 1) ≤
            ((p : ℝ) ^ C * l + 1) * (((a : ℝ) ^ 2 * ((a : ℝ) ^ 2 + 1)) * Real.log p + 1) := by
          have := mul_le_mul_of_nonneg_right hnk hlogp_pos.le
          nlinarith
        linarith
      linarith
    have hpt_gt : ∀ x : X, 0 < m x →
        (p : ℝ) ^ C * l < (p : ℝ) ^ k * (∑ y : Y, (μ x y) ^ 2) - 1 := by
      intro x hmx
      obtain ⟨hSpos, hSinv⟩ := hCS_fib x hmx
      have hSlt := hD_large k hklarge hkn (b + L (x, 0)) f hf_inj
      rw [← hS_card x] at hSlt
      have hSlt' : ((S_fib x).card : ℝ) < (p : ℝ) ^ k / ((p : ℝ) ^ C * l + 1) := hSlt.trans hT_lt
      have hdenom : 0 < (p : ℝ) ^ C * l + 1 := by positivity
      rw [lt_div_iff₀ hdenom] at hSlt'
      have hdiv : (p : ℝ) ^ C * l + 1 < (p : ℝ) ^ k * ((S_fib x).card : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ hSpos]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hSinv (pow_pos hp_pos k).le
      linarith
    have hsum_gt : (∑ x : X, m x * ((p : ℝ) ^ C * l)) <
        ∑ x : X, m x * ((p : ℝ) ^ k * (∑ y : Y, (μ x y) ^ 2) - 1) := by
      have hex_pos : ∃ x : X, 0 < m x := by
        by_contra hall
        push Not at hall
        have h0 : (∑ x : X, m x) ≤ 0 := sum_nonpos fun x _ => hall x
        linarith
      obtain ⟨x₀, hx₀⟩ := hex_pos
      refine sum_lt_sum (fun x _ => ?_) ⟨x₀, mem_univ _, mul_lt_mul_of_pos_left (hpt_gt x₀ hx₀) hx₀⟩
      rcases eq_or_lt_of_le (hm0 x) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · exact (mul_lt_mul_of_pos_left (hpt_gt x hpos) hpos).le
    rw [← sum_mul, hm_sum, one_mul] at hsum_gt
    exact hsum_gt
  · right
    push Not at hklarge
    by_contra hno_z
    push Not at hno_z
    let S_Y := (Finset.univ : Finset Y).erase 0
    have hSY_card : (S_Y.card : ℝ) = (p : ℝ) ^ k - 1 := by
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp_inst.out.pos
      have hcard : S_Y.card = p ^ k - 1 := by
        simp [S_Y, Y, card_erase_of_mem, ZMod.card]
      rw [hcard, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
    have hSY_pos : (0 : ℝ) < (p : ℝ) ^ k - 1 := by
      have : (5 : ℝ) ≤ (p : ℝ) ^ k := by
        have h1 : (5 : ℝ) ≤ (5 : ℝ) ^ k := by
          calc (5 : ℝ) = (5 : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (5 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
        have h2 : (5 : ℝ) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hp5r k
        linarith
      linarith
    have havg_eq :
        (∑ z ∈ S_Y, ∑ x : X, m x *
          ((∑ t' ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖F x (t' • z)‖ ^ 2) / ((p : ℝ) - 1))) =
        ∑ x : X, m x * ((p : ℝ) ^ k * (∑ y : Y, (μ x y) ^ 2) - 1) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum]
      rcases eq_or_lt_of_le (hm0 x) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · congr 1
        exact U4BlockAux.line_energy_sum_eq hp5 (μ x) (hμ_sum x hpos)
    have hE_upper : (∑ x : X, m x * ((p : ℝ) ^ k * (∑ y : Y, (μ x y) ^ 2) - 1)) ≤
        ((p : ℝ) ^ k - 1) * (p : ℝ) ^ (-ε) := by
      rw [← havg_eq]
      calc
        (∑ z ∈ S_Y, ∑ x : X, m x *
            ((∑ t' ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖F x (t' • z)‖ ^ 2) / ((p : ℝ) - 1)))
            ≤ ∑ _z ∈ S_Y, (p : ℝ) ^ (-ε) := sum_le_sum fun z hz => hno_z z (mem_erase.mp hz).1
        _ = (S_Y.card : ℝ) * (p : ℝ) ^ (-ε) := by rw [sum_const, nsmul_eq_mul]
        _ = ((p : ℝ) ^ k - 1) * (p : ℝ) ^ (-ε) := by rw [hSY_card]
    let smallX : Finset X := Finset.univ.filter fun x => (S_fib x).card ≤ t
    have h2t_le_pk : 2 * (t : ℝ) ≤ (p : ℝ) ^ k := by
      have hpe : (p : ℝ) ^ ε ≤ (p : ℝ) := by
        calc (p : ℝ) ^ ε ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hε1
          _ = (p : ℝ) := Real.rpow_one _
      have hpk : (p : ℝ) ≤ (p : ℝ) ^ k := by
        calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
      linarith
    have hsmall_term : ∀ x ∈ smallX,
        m x * (((p : ℝ) ^ k - 1) / (2 * (t : ℝ))) ≤
          m x * ((p : ℝ) ^ k * (∑ y : Y, (μ x y) ^ 2) - 1) := by
      intro x hx
      rcases eq_or_lt_of_le (hm0 x) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ hpos.le
        obtain ⟨hSpos, hSinv⟩ := hCS_fib x hpos
        have hSt : ((S_fib x).card : ℝ) ≤ (t : ℝ) := by exact_mod_cast (mem_filter.mp hx).2
        have htinv : (t : ℝ)⁻¹ ≤ ((S_fib x).card : ℝ)⁻¹ := inv_anti₀ hSpos hSt
        have h1 : (p : ℝ) ^ k * (t : ℝ)⁻¹ - 1 ≤ (p : ℝ) ^ k * (∑ y : Y, (μ x y) ^ 2) - 1 := by
          have := mul_le_mul_of_nonneg_left (htinv.trans hSinv) (pow_pos hp_pos k).le
          linarith
        have h2 : ((p : ℝ) ^ k - 1) / (2 * (t : ℝ)) ≤ (p : ℝ) ^ k * (t : ℝ)⁻¹ - 1 := by
          rw [div_le_iff₀ (by positivity)]
          have : ((p : ℝ) ^ k * (t : ℝ)⁻¹ - 1) * (2 * (t : ℝ)) = 2 * (p : ℝ) ^ k - 2 * (t : ℝ) := by
            field_simp [ht_pos.ne']
          rw [this]
          linarith
        exact h2.trans h1
    have hE_lower : (∑ x ∈ smallX, m x) * (((p : ℝ) ^ k - 1) / (2 * (t : ℝ))) ≤
        ∑ x : X, m x * ((p : ℝ) ^ k * (∑ y : Y, (μ x y) ^ 2) - 1) := by
      calc
        (∑ x ∈ smallX, m x) * (((p : ℝ) ^ k - 1) / (2 * (t : ℝ)))
            = ∑ x ∈ smallX, m x * (((p : ℝ) ^ k - 1) / (2 * (t : ℝ))) := by rw [sum_mul]
        _ ≤ ∑ x ∈ smallX, m x * ((p : ℝ) ^ k * (∑ y : Y, (μ x y) ^ 2) - 1) :=
            sum_le_sum hsmall_term
        _ ≤ ∑ x : X, m x * ((p : ℝ) ^ k * (∑ y : Y, (μ x y) ^ 2) - 1) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hterm_nonneg x)
    have hsmall_mass : (∑ x ∈ smallX, m x) ≤ 1 / 2 := by
      have h1 := hE_lower.trans hE_upper
      have h2 : (∑ x ∈ smallX, m x) / (2 * (t : ℝ)) ≤ (p : ℝ) ^ (-ε) := by
        refine le_of_mul_le_mul_left ?_ hSY_pos
        have heq : ((p : ℝ) ^ k - 1) * ((∑ x ∈ smallX, m x) / (2 * (t : ℝ))) =
            (∑ x ∈ smallX, m x) * (((p : ℝ) ^ k - 1) / (2 * (t : ℝ))) := by ring
        rw [heq]
        exact h1
      rw [div_le_iff₀ (by positivity)] at h2
      have hprod : 2 * (t : ℝ) * (p : ℝ) ^ (-ε) ≤ 1 / 2 := by
        rw [Real.rpow_neg hp_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hp_pos ε)]
        linarith
      linarith
    let E_cosets := (U4BlockAux.cosetsOf f).filter (fun A => r ≤ (D ∩ A).card)
    let U_V : Finset V := E_cosets.biUnion id
    have hmass_UV : (1 / 2 : ℝ) ≤ ∑ v ∈ U_V, w v := by
      have hcompl_mass : (1 / 2 : ℝ) ≤ ∑ x ∈ smallXᶜ, m x := by
        have := sum_add_sum_compl smallX m
        linarith
      refine hcompl_mass.trans ?_
      have hsub_sum : (∑ x ∈ smallXᶜ, m x) =
          ∑ pxy ∈ smallXᶜ ×ˢ (Finset.univ : Finset Y), w (eV pxy) := by
        rw [sum_product]; rfl
      rw [hsub_sum]
      have him_sub : (smallXᶜ ×ˢ (Finset.univ : Finset Y)).image eV ⊆ U_V := by
        intro v hv
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hv
        have hx : x ∈ smallXᶜ := (mem_product.mp hxy).1
        have hxr : r ≤ (S_fib x).card := by
          have hnot : ¬ (S_fib x).card ≤ t := by simpa [smallX] using hx
          omega
        rw [hS_card x] at hxr
        refine mem_biUnion.mpr ⟨U4BlockAux.cosetOf f (b + L (x, 0)), ?_, ?_⟩
        · exact mem_filter.mpr ⟨mem_image.mpr ⟨b + L (x, 0), mem_univ _, rfl⟩, hxr⟩
        · refine mem_image.mpr ⟨U4BlockAux.linImage f y, mem_image.mpr ⟨y, mem_univ _, rfl⟩, ?_⟩
          rw [hlin_eq]
          have hLsplit : L (x, y) = L (x, 0) + L (0, y) := by rw [← map_add]; simp
          simp [eV, hLsplit, add_assoc]
      have heq_im : (∑ pxy ∈ smallXᶜ ×ˢ (Finset.univ : Finset Y), w (eV pxy)) =
          ∑ v ∈ (smallXᶜ ×ˢ (Finset.univ : Finset Y)).image eV, w v := by
        symm
        exact sum_image (fun _ _ _ _ h => eV.injective h)
      rw [heq_im]
      exact sum_le_sum_of_subset_of_nonneg him_sub (fun v _ _ => hw0 v)
    have hUV_ne : U_V.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, sum_empty] at hmass_UV
      norm_num at hmass_UV
    have hUV_card_le : (U_V.card : ℝ) < 8 * N * ((p : ℝ) ^ (r * (a / 2)))⁻¹ := by
      have hcard_biU : U_V.card = ∑ A ∈ E_cosets, A.card :=
        card_biUnion ((U4BlockAux.cosetsOf_pairwiseDisjoint f).subset (filter_subset _ _))
      have hcard_eq : U_V.card = E_cosets.card * p ^ k := by
        rw [hcard_biU]
        calc
          (∑ A ∈ E_cosets, A.card) = ∑ _A ∈ E_cosets, p ^ k := by
            refine sum_congr rfl fun A hA => ?_
            obtain ⟨a₀, _, rfl⟩ := mem_image.mp (mem_filter.mp hA).1
            exact U4BlockAux.cosetOf_card f hf_inj a₀
          _ = E_cosets.card * p ^ k := by rw [sum_const, smul_eq_mul]
      have hE_lt := hD_small k hk hklarge f hf_inj
      rw [hcard_eq, Nat.cast_mul, Nat.cast_pow]
      have hmul := mul_lt_mul_of_pos_right hE_lt (pow_pos hp_pos k)
      calc
        (E_cosets.card : ℝ) * (p : ℝ) ^ k
            < 8 * (p : ℝ) ^ (n - k) * ((p : ℝ) ^ (r * (a / 2)))⁻¹ * (p : ℝ) ^ k := hmul
        _ = 8 * ((p : ℝ) ^ (n - k) * (p : ℝ) ^ k) * ((p : ℝ) ^ (r * (a / 2)))⁻¹ := by ring
        _ = 8 * N * ((p : ℝ) ^ (r * (a / 2)))⁻¹ := by
              rw [← pow_add, Nat.sub_add_cancel hkn]
    have hgibbs := U4BlockAux.entropy_deficit_ge_of_subset w hw0 hw1 U_V hUV_ne
    have hN_card : (Fintype.card V : ℝ) = N := by
      simp [V, N, ZMod.card]
    dsimp only at hgibbs
    rw [hN_card] at hgibbs
    have hUV_pos : (0 : ℝ) < U_V.card := by exact_mod_cast hUV_ne.card_pos
    have hratio_gt : (p : ℝ) ^ (r * (a / 2)) / 8 < N / U_V.card := by
      rw [div_lt_div_iff₀ (by norm_num) hUV_pos]
      have h1 := mul_lt_mul_of_pos_right hUV_card_le (pow_pos hp_pos (r * (a / 2)))
      have hsimp : 8 * N * ((p : ℝ) ^ (r * (a / 2)))⁻¹ * (p : ℝ) ^ (r * (a / 2)) = 8 * N := by
        field_simp [(pow_pos hp_pos _).ne']
      linarith
    have hlog_ratio : ((r * (a / 2) : ℕ) : ℝ) * Real.log p - 3 * Real.log 2 <
        Real.log (N / U_V.card) := by
      have h1 := Real.log_lt_log (by positivity) hratio_gt
      rw [Real.log_div (pow_pos hp_pos _).ne' (by norm_num), Real.log_pow,
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow] at h1
      push_cast at h1 ⊢
      linarith
    have hlog_pos : 0 < Real.log (N / U_V.card) := by
      have h1 : (1 : ℝ) < (p : ℝ) ^ (r * (a / 2)) / 8 := by
        have hr4 : 4 ≤ r := by simp [r]
        have ha4 : 4 ≤ a / 2 := by omega
        have h2le : 2 ≤ r * (a / 2) := le_trans (by norm_num) (Nat.mul_le_mul hr4 ha4)
        have h5 : (5 : ℝ) ^ 2 ≤ (p : ℝ) ^ (r * (a / 2)) :=
          (pow_le_pow_left₀ (by norm_num) hp5r 2).trans (pow_le_pow_right₀ (by linarith only [hp5r]) h2le)
        norm_num at h5
        linarith only [h5]
      exact Real.log_pos (h1.trans hratio_gt)
    have hlow_ent : (1 / 2 : ℝ) * (((r * (a / 2) : ℕ) : ℝ) * Real.log p - 3 * Real.log 2) - Real.log 2 <
        Real.log N + ∑ x, w x * Real.log (w x) := by
      have h1 : (1 / 2 : ℝ) * Real.log (N / U_V.card) ≤
          (∑ x ∈ U_V, w x) * Real.log (N / U_V.card) :=
        mul_le_mul_of_nonneg_right hmass_UV hlog_pos.le
      linarith only [h1, hlog_ratio, hgibbs]
    have ha_div2 : ((a : ℝ) - 1) / 2 ≤ ((a / 2 : ℕ) : ℝ) := by
      have h1 : a - 1 ≤ 2 * (a / 2) := by omega
      have h2 : (a : ℝ) - 1 ≤ 2 * ((a / 2 : ℕ) : ℝ) := by
        have h3 := (Nat.cast_le (α := ℝ)).mpr h1
        rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_mul] at h3
        push_cast at h3
        linarith only [h3]
      linarith only [h2]
    have hl_eq : l = Real.log 2 + (a : ℝ) * Real.log p := by
      simp only [l, α, div_inv_eq_mul]
      rw [Real.log_mul (by norm_num) (pow_pos hp_pos a).ne', Real.log_pow]
    have ha_a2_r : 2 * B * Real.log p + B * Real.log 2 + 6 ≤ (a : ℝ) := by
      have h1 : (a₂ : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_a2
      have h2 := Nat.le_ceil (2 * B * Real.log (p : ℝ) + B * Real.log 2)
      simp only [a₂, Nat.cast_add, Nat.cast_ofNat] at h1
      linarith only [h1, h2]
    have hcontra : B * l * Real.log p <
        (1 / 2 : ℝ) * (((r * (a / 2) : ℕ) : ℝ) * Real.log p - 3 * Real.log 2) - Real.log 2 := by
      rw [hl_eq, Nat.cast_mul]
      exact U4BlockAux.small_k_entropy_arith hB hlogp_pos hlog2_pos hlog2_lt
        (by exact_mod_cast ha8) hr_ge ha_div2 ha_a2_r
    linarith only [hent, hlow_ent, hcontra]
