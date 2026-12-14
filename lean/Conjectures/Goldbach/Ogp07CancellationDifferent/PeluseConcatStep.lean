import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseGCS

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.Peluse

/-!
# Quantitative Box-Norm Concatenation Core (KKL §6: `concat_step`, `concat_all_dep`, `concat_fourfold`)

Implements the general-group concatenation engine in pure finite sums with ZERO `MeasureTheory`:
- `boxInner_eq_fejer`, `boxPow_cons_fejer_gen`, `DirWeight.sum_fejer_sub_fejer`;
- `concat_step` (KKL Lemma 6.1, direct `fejer.sub fejer = (sub).fejer` without extra CS!);
- `concat_all_dep` (KKL Proposition 6.2, clean induction on `s` with passive `K` directions);
- `concat_fourfold` (two rounds of `concat_all_dep`, yielding 4-fold differences with 4 pairwise distinct indices).
-/

/-! ## Section 1: Triple-Sumset Support Predicate and Box-Norm Helpers -/

/-- Triple sumset `B + B - B` of a finite set `B ⊆ ℤ`. -/
def tripleSumset (B : Finset ℤ) : Finset ℤ :=
  ((B ×ˢ B) ×ˢ B).image (fun p => p.1.1 + p.1.2 - p.2)

/-- `f : ℤ → ℂ` is 1-bounded and supported on a finite `B` with `|B| ≤ N` and `|B + B - B| ≤ A * N`. -/
def SuppTriple (N : ℕ) (A : ℝ) (f : ℤ → ℂ) : Prop :=
  (∀ x : ℤ, ‖f x‖ ≤ 1) ∧
    ∃ B : Finset ℤ, B.card ≤ N ∧ ((tripleSumset B).card : ℝ) ≤ A * (N : ℝ) ∧ SupportedOn B f

lemma suppTriple_of_Icc {N : ℕ} (hN : 1 ≤ N) (a : ℤ) {f : ℤ → ℂ}
    (hbdd : ∀ x, ‖f x‖ ≤ 1) (hsupp : SupportedOn (Finset.Icc a (a + N - 1)) f) :
    SuppTriple N 3 f := by
  refine ⟨hbdd, Finset.Icc a (a + N - 1), ?_, ?_, hsupp⟩
  · rw [Int.card_Icc]; omega
  · have hsub : tripleSumset (Finset.Icc a (a + N - 1)) ⊆
        Finset.Icc (a - N + 1) (a + 2 * N - 2) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨⟨x, y⟩, w⟩, hmem, rfl⟩
      simp only [Finset.mem_product, Finset.mem_Icc] at hmem ⊢
      omega
    have hc : (tripleSumset (Finset.Icc a (a + N - 1))).card ≤ 3 * N := by
      have h1 : (Finset.Icc (a - N + 1) (a + 2 * N - 2)).card ≤ 3 * N := by
        rw [Int.card_Icc]; omega
      exact (Finset.card_le_card hsub).trans h1
    have hcr : ((tripleSumset (Finset.Icc a (a + N - 1))).card : ℝ) ≤ ((3 * N : ℕ) : ℝ) := by
      exact_mod_cast hc
    push_cast at hcr
    linarith

private lemma prod_le_one_of_le_one {α : Type*} (S : Finset α) (g : α → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ g i) (h1 : ∀ i ∈ S, g i ≤ 1) : ∏ i ∈ S, g i ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    calc g a * ∏ i ∈ s, g i ≤ 1 * 1 := mul_le_mul ha1 hs1 hs0 zero_le_one
      _ = 1 := one_mul 1

private lemma sum_piFinset_prod_eq_one : ∀ {s : ℕ} (μ : Fin s → DirWeight),
    ∑ d ∈ Fintype.piFinset (fun i : Fin s => (μ i).fejer.supp),
      ∏ i : Fin s, (μ i).fejer.w (d i) = 1
  | 0, _ => by
    have hpi0' : ∀ (S : Fin 0 → Finset ℤ), Fintype.piFinset S = {Fin.elim0} := fun S => by
      ext v; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => Fin.elim0 i⟩
    rw [hpi0', Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
  | s + 1, μ => by
    let E : (Fin (s + 1) → ℤ) ≃ ℤ × (Fin s → ℤ) :=
      { toFun := fun v => (v 0, Fin.tail v)
        invFun := fun p => Fin.cons (α := fun _ => ℤ) p.1 p.2
        left_inv := fun v => Fin.cons_self_tail v
        right_inv := fun ⟨a, w⟩ => by ext <;> simp [Fin.tail_cons] }
    have hpi : Fintype.piFinset (fun i : Fin (s + 1) => (μ i).fejer.supp) =
        ((μ 0).fejer.supp ×ˢ Fintype.piFinset (fun i : Fin s => (μ i.succ).fejer.supp)).map
          E.symm.toEmbedding := by
      ext v
      simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
      constructor
      · intro hv; exact ⟨(v 0, Fin.tail v), ⟨hv 0, fun i => hv i.succ⟩, Fin.cons_self_tail v⟩
      · rintro ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩ i
        dsimp only [E, Equiv.coe_fn_symm_mk]
        cases i using Fin.cases with
        | zero => simpa using ha
        | succ j => simpa using hw j
    rw [hpi, Finset.sum_map, Finset.sum_product]
    have hsplit : ∀ a ∈ (μ 0).fejer.supp,
        ∑ w ∈ Fintype.piFinset (fun i : Fin s => (μ i.succ).fejer.supp),
          ∏ i : Fin (s + 1), (μ i).fejer.w (E.symm.toEmbedding (a, w) i) =
        (μ 0).fejer.w a := by
      intro a _
      have hterm : ∀ w ∈ Fintype.piFinset (fun i : Fin s => (μ i.succ).fejer.supp),
          ∏ i : Fin (s + 1), (μ i).fejer.w (E.symm.toEmbedding (a, w) i) =
          (μ 0).fejer.w a * ∏ i : Fin s, (μ i.succ).fejer.w (w i) := fun w _ => by
        dsimp only [Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk]
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        sum_piFinset_prod_eq_one (fun i => μ i.succ), mul_one]
    rw [Finset.sum_congr rfl hsplit, (μ 0).fejer.sum_eq_one]

lemma suppTriple_deltaPrimeVec {s N : ℕ} {A : ℝ} {f : ℤ → ℂ}
    (hf : SuppTriple N A f) (h h' : Fin s → ℤ) :
    SuppTriple N A (deltaPrimeVec h h' f) := by
  rcases hf with ⟨hbdd, B, hcard, hB3, hsupp⟩
  let c : ℤ := ∑ i : Fin s, h i
  let B' : Finset ℤ := B.image (fun y => y - c)
  have hB'card : B'.card ≤ N := Finset.card_image_le.trans hcard
  have hB'3 : (tripleSumset B').card ≤ (tripleSumset B).card := by
    have hsub : tripleSumset B' ⊆ (tripleSumset B).image (fun y => y - c) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨⟨⟨x₁, x₂⟩, x₃⟩, hmem, rfl⟩
      simp only [Finset.mem_product, B', Finset.mem_image] at hmem
      rcases hmem with ⟨⟨⟨b₁, hb₁, rfl⟩, ⟨b₂, hb₂, rfl⟩⟩, ⟨b₃, hb₃, rfl⟩⟩
      refine Finset.mem_image.mpr ⟨b₁ + b₂ - b₃, ?_, by ring⟩
      exact Finset.mem_image.mpr ⟨((b₁, b₂), b₃),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hb₁, hb₂⟩, hb₃⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hB'bdd : ∀ x : ℤ, ‖deltaPrimeVec h h' f x‖ ≤ 1 := by
    intro x
    rw [deltaPrimeVec_eq_prod, norm_prod]
    refine prod_le_one_of_le_one _ _ (fun _ _ => norm_nonneg _) fun ω _ => ?_
    rw [norm_conjPow]
    exact hbdd _
  refine ⟨hB'bdd, B', hB'card, (by exact_mod_cast hB'3 : ((tripleSumset B').card : ℝ) ≤ _).trans hB3,
    supportedOn_deltaPrimeVec hsupp h h'⟩

lemma conjPow_star_comm (n : ℕ) (z : ℂ) : star (conjPow n z) = conjPow n (star z) := by
  unfold conjPow
  split_ifs <;> rfl

lemma deltaVec_star_eq {s : ℕ} (v : Fin s → ℤ) (f : ℤ → ℂ) (x : ℤ) :
    deltaVec v (fun y => star (f y)) x = star (deltaVec v f x) := by
  induction s generalizing f x with
  | zero => rfl
  | succ s ih =>
    simp only [deltaVec, delta1, star_mul', star_star, ih]

lemma boxPowR_star {s : ℕ} (ν : Fin s → DirWeight) (f : ℤ → ℂ) :
    boxPowR ν (fun y => star (f y)) = boxPowR ν f := by
  unfold boxPowR
  rw [boxPow_eq_fejer, boxPow_eq_fejer, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  congr 1
  simp_rw [deltaVec_star_eq]
  rw [← Complex.conj_re]
  congr 1
  rw [Complex.star_def, ← Complex.conj_tsum]
  simp only [starRingEnd_self_apply]

lemma deltaVec_shift_eq {s : ℕ} (v : Fin s → ℤ) (f : ℤ → ℂ) (c x : ℤ) :
    deltaVec v (fun y => f (y + c)) x = deltaVec v f (x + c) := by
  induction s generalizing f x with
  | zero => rfl
  | succ s ih =>
    simp only [deltaVec, delta1, ih]
    have hadd : x + v 0 + c = x + c + v 0 := by ring
    rw [hadd]

lemma boxPowR_shift_eq {s : ℕ} (ν : Fin s → DirWeight) (f : ℤ → ℂ) (c : ℤ) :
    boxPowR ν (fun y => f (y + c)) = boxPowR ν f := by
  unfold boxPowR
  rw [boxPow_eq_fejer, boxPow_eq_fejer]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  simp_rw [deltaVec_shift_eq]
  exact Equiv.tsum_eq (Equiv.addRight c) (deltaVec d f)

lemma boxPowR_le_card_supp {s : ℕ} {B : Finset ℤ} (ν : Fin s → DirWeight)
    {f : ℤ → ℂ} (hsupp : SupportedOn B f) (hbdd : ∀ x, ‖f x‖ ≤ 1) :
    boxPowR ν f ≤ (B.card : ℝ) := by
  unfold boxPowR
  rw [boxPow_eq_fejer, Complex.re_sum]
  have hterm : ∀ d ∈ Fintype.piFinset (fun i : Fin s => (ν i).fejer.supp),
      (((∏ i : Fin s, (ν i).fejer.w (d i) : ℝ) : ℂ) * ∑' x : ℤ, deltaVec d f x).re ≤
      (∏ i : Fin s, (ν i).fejer.w (d i)) * (B.card : ℝ) := by
    intro d _
    rw [Complex.re_ofReal_mul]
    have hprod_nn : 0 ≤ ∏ i : Fin s, (ν i).fejer.w (d i) :=
      Finset.prod_nonneg fun i _ => (ν i).fejer.nonneg _
    refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ?_) hprod_nn
    have hd_supp : SupportedOn B (deltaVec d f) := by
      intro x hx
      rw [deltaVec_eq_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) ?_
      have h0 : boolWeight (fun _ : Fin s => false) = 0 := by unfold boolWeight; simp
      simp only [h0, conjPow_zero, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero]
      exact hsupp x hx
    rw [tsum_eq_sum (s := B) hd_supp]
    calc ‖∑ x ∈ B, deltaVec d f x‖ ≤ ∑ x ∈ B, ‖deltaVec d f x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ B, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [deltaVec_eq_prod, norm_prod]
          refine prod_le_one_of_le_one _ _ (fun _ _ => norm_nonneg _) fun ω _ => ?_
          rw [norm_conjPow]; exact hbdd _
      _ = (B.card : ℝ) := by simp
  calc ∑ d ∈ Fintype.piFinset (fun i : Fin s => (ν i).fejer.supp), _
      ≤ ∑ d ∈ Fintype.piFinset (fun i : Fin s => (ν i).fejer.supp),
          (∏ i : Fin s, (ν i).fejer.w (d i)) * (B.card : ℝ) := Finset.sum_le_sum hterm
    _ = (∑ d ∈ Fintype.piFinset (fun i : Fin s => (ν i).fejer.supp),
          ∏ i : Fin s, (ν i).fejer.w (d i)) * (B.card : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (B.card : ℝ) := by rw [sum_piFinset_prod_eq_one ν, one_mul]

/-- Key Fejér subtraction identity: `(μ.fejer) - (ν.fejer)` has the exact same law as `(ν.sub μ).fejer`! -/
lemma DirWeight.sum_fejer_sub_fejer (μ ν : DirWeight) (g : ℤ → ℂ) :
    ∑ a ∈ μ.fejer.supp, ∑ b ∈ ν.fejer.supp, (μ.fejer.w a : ℂ) * (ν.fejer.w b : ℂ) * g (b - a) =
      ∑ d ∈ (ν.sub μ).fejer.supp, ((ν.sub μ).fejer.w d : ℂ) * g d := by
  have hlhs :
      ∑ a ∈ μ.fejer.supp, ∑ b ∈ ν.fejer.supp, (μ.fejer.w a : ℂ) * (ν.fejer.w b : ℂ) * g (b - a) =
      ∑ x₁ ∈ μ.supp, ∑ x₂ ∈ μ.supp, ∑ y₁ ∈ ν.supp, ∑ y₂ ∈ ν.supp,
        ((μ.w x₁ : ℂ) * (μ.w x₂ : ℂ) * (ν.w y₁ : ℂ) * (ν.w y₂ : ℂ)) * g ((y₁ - y₂) - (x₁ - x₂)) := by
    have h1 : ∀ a ∈ μ.fejer.supp,
        ∑ b ∈ ν.fejer.supp, (μ.fejer.w a : ℂ) * (ν.fejer.w b : ℂ) * g (b - a) =
        (μ.fejer.w a : ℂ) * ∑ y₁ ∈ ν.supp, ∑ y₂ ∈ ν.supp,
          (ν.w y₁ : ℂ) * (ν.w y₂ : ℂ) * g ((y₁ - y₂) - a) := by
      intro a _
      have hmul : ∀ b, (μ.fejer.w a : ℂ) * (ν.fejer.w b : ℂ) * g (b - a) =
          (μ.fejer.w a : ℂ) * ((ν.fejer.w b : ℂ) * g (b - a)) := fun _ => mul_assoc _ _ _
      rw [Finset.sum_congr rfl fun b _ => hmul b, ← Finset.mul_sum]
      congr 1
      unfold DirWeight.fejer
      exact DirWeight.sum_sub ν ν (fun b => g (b - a))
    rw [Finset.sum_congr rfl h1]
    have h2 := DirWeight.sum_sub μ μ (fun a => ∑ y₁ ∈ ν.supp, ∑ y₂ ∈ ν.supp,
      (ν.w y₁ : ℂ) * (ν.w y₂ : ℂ) * g ((y₁ - y₂) - a))
    change ∑ z ∈ (μ.sub μ).supp, ((μ.sub μ).w z : ℂ) *
      ∑ y₁ ∈ ν.supp, ∑ y₂ ∈ ν.supp, (ν.w y₁ : ℂ) * (ν.w y₂ : ℂ) * g ((y₁ - y₂) - z) = _
    rw [h2]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => by ring
  have hrhs :
      ∑ d ∈ (ν.sub μ).fejer.supp, ((ν.sub μ).fejer.w d : ℂ) * g d =
      ∑ y₁ ∈ ν.supp, ∑ x₁ ∈ μ.supp, ∑ y₂ ∈ ν.supp, ∑ x₂ ∈ μ.supp,
        ((μ.w x₁ : ℂ) * (μ.w x₂ : ℂ) * (ν.w y₁ : ℂ) * (ν.w y₂ : ℂ)) * g ((y₁ - x₁) - (y₂ - x₂)) := by
    have h0 := DirWeight.sum_sub (ν.sub μ) (ν.sub μ) g
    unfold DirWeight.fejer
    rw [h0]
    have h1 : ∀ z₁ ∈ (ν.sub μ).supp,
        ∑ z₂ ∈ (ν.sub μ).supp, ((ν.sub μ).w z₁ : ℂ) * ((ν.sub μ).w z₂ : ℂ) * g (z₁ - z₂) =
        ((ν.sub μ).w z₁ : ℂ) * ∑ y₂ ∈ ν.supp, ∑ x₂ ∈ μ.supp,
          (ν.w y₂ : ℂ) * (μ.w x₂ : ℂ) * g (z₁ - (y₂ - x₂)) := by
      intro z₁ _
      have hmul : ∀ z₂, ((ν.sub μ).w z₁ : ℂ) * ((ν.sub μ).w z₂ : ℂ) * g (z₁ - z₂) =
          ((ν.sub μ).w z₁ : ℂ) * (((ν.sub μ).w z₂ : ℂ) * g (z₁ - z₂)) := fun _ => mul_assoc _ _ _
      rw [Finset.sum_congr rfl fun z₂ _ => hmul z₂, ← Finset.mul_sum]
      congr 1
      exact DirWeight.sum_sub ν μ (fun z₂ => g (z₁ - z₂))
    rw [Finset.sum_congr rfl h1]
    have h2 := DirWeight.sum_sub ν μ (fun z₁ => ∑ y₂ ∈ ν.supp, ∑ x₂ ∈ μ.supp,
      (ν.w y₂ : ℂ) * (μ.w x₂ : ℂ) * g (z₁ - (y₂ - x₂)))
    rw [h2]
    refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => by ring
  rw [hlhs, hrhs]
  have harg : ∀ x₁ x₂ y₁ y₂ : ℤ, (y₁ - y₂) - (x₁ - x₂) = (y₁ - x₁) - (y₂ - x₂) := fun _ _ _ _ => by ring
  simp_rw [harg]
  calc ∑ x₁ ∈ μ.supp, ∑ x₂ ∈ μ.supp, ∑ y₁ ∈ ν.supp, ∑ y₂ ∈ ν.supp,
          ((μ.w x₁ : ℂ) * (μ.w x₂ : ℂ) * (ν.w y₁ : ℂ) * (ν.w y₂ : ℂ)) * g ((y₁ - x₁) - (y₂ - x₂))
      = ∑ x₁ ∈ μ.supp, ∑ y₁ ∈ ν.supp, ∑ x₂ ∈ μ.supp, ∑ y₂ ∈ ν.supp,
          ((μ.w x₁ : ℂ) * (μ.w x₂ : ℂ) * (ν.w y₁ : ℂ) * (ν.w y₂ : ℂ)) * g ((y₁ - x₁) - (y₂ - x₂)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y₁ ∈ ν.supp, ∑ x₁ ∈ μ.supp, ∑ x₂ ∈ μ.supp, ∑ y₂ ∈ ν.supp,
          ((μ.w x₁ : ℂ) * (μ.w x₂ : ℂ) * (ν.w y₁ : ℂ) * (ν.w y₂ : ℂ)) * g ((y₁ - x₁) - (y₂ - x₂)) :=
        Finset.sum_comm
    _ = ∑ y₁ ∈ ν.supp, ∑ x₁ ∈ μ.supp, ∑ y₂ ∈ ν.supp, ∑ x₂ ∈ μ.supp,
          ((μ.w x₁ : ℂ) * (μ.w x₂ : ℂ) * (ν.w y₁ : ℂ) * (ν.w y₂ : ℂ)) * g ((y₁ - x₁) - (y₂ - x₂)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- General `Fin.cons` Fejér decomposition for `boxPow`. -/
lemma boxPow_cons_fejer_gen {s : ℕ} (μ₀ : DirWeight) (ν : Fin s → DirWeight) (f : ℤ → ℂ) :
    boxPow (Fin.cons (α := fun _ => DirWeight) μ₀ ν) f =
      ∑ a ∈ μ₀.fejer.supp, (μ₀.fejer.w a : ℂ) * boxPow ν (delta1 a f) := by
  rw [boxPow_eq_fejer]
  let E : (Fin (s + 1) → ℤ) ≃ ℤ × (Fin s → ℤ) :=
    { toFun := fun v => (v 0, Fin.tail v)
      invFun := fun p => Fin.cons (α := fun _ => ℤ) p.1 p.2
      left_inv := fun v => Fin.cons_self_tail v
      right_inv := fun ⟨a, w⟩ => by ext <;> simp [Fin.tail_cons] }
  have hpi : Fintype.piFinset (fun i : Fin (s + 1) =>
        (Fin.cons (α := fun _ => DirWeight) μ₀ ν i).fejer.supp) =
      (μ₀.fejer.supp ×ˢ Fintype.piFinset (fun i : Fin s => (ν i).fejer.supp)).map E.symm.toEmbedding := by
    ext v
    simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
    constructor
    · intro hv; exact ⟨(v 0, Fin.tail v), ⟨hv 0, fun i => hv i.succ⟩, Fin.cons_self_tail v⟩
    · rintro ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩ i
      dsimp only [E, Equiv.coe_fn_symm_mk]
      cases i using Fin.cases with
      | zero => simpa using ha
      | succ j => simpa using hw j
  rw [hpi, Finset.sum_map, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [boxPow_eq_fejer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp only [Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Complex.ofReal_mul, mul_assoc]
  congr 2
  refine tsum_congr fun x => ?_
  simp only [deltaVec, Fin.cons_zero, Fin.tail_cons]
  -- `delta1 a (deltaVec w f) x = deltaVec w (delta1 a f) x`
  have hcomm : ∀ {t : ℕ} (u : Fin t → ℤ) (g : ℤ → ℂ) (y : ℤ),
      delta1 a (deltaVec u g) y = deltaVec u (delta1 a g) y := by
    intro t
    induction t with
    | zero => intro _ _ _; rfl
    | succ t ih =>
      intro u g y
      simp only [deltaVec]
      have hd1 : delta1 a (delta1 (u 0) (deltaVec (Fin.tail u) g)) y =
          delta1 (u 0) (delta1 a (deltaVec (Fin.tail u) g)) y := by
        simp only [delta1, star_mul', star_star]
        have hadd : y + a + u 0 = y + u 0 + a := by ring
        rw [hadd]; ring
      have hfun : delta1 a (deltaVec (Fin.tail u) g) = deltaVec (Fin.tail u) (delta1 a g) :=
        funext fun z => ih (Fin.tail u) g z
      rw [hd1, hfun]
  exact hcomm w f x

private lemma boxInner_fold_fejer : ∀ {t : ℕ} (μ : Fin t → DirWeight) (G : (Fin t → ℤ) → ℂ),
    ∑ h ∈ Fintype.piFinset (fun i => (μ i).supp),
    ∑ h' ∈ Fintype.piFinset (fun i => (μ i).supp),
      ((∏ i : Fin t, (μ i).w (h i) * (μ i).w (h' i) : ℝ) : ℂ) * G (fun i => h' i - h i) =
    ∑ d ∈ Fintype.piFinset (fun i => (μ i).fejer.supp),
      ((∏ i : Fin t, (μ i).fejer.w (d i) : ℝ) : ℂ) * G d
  | 0, _, G => by
    have hpi0 : ∀ (S : Fin 0 → Finset ℤ), Fintype.piFinset S = {Fin.elim0} := fun S => by
      ext v; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => Fin.elim0 i⟩
    rw [hpi0, hpi0, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one, one_mul]
    exact congrArg G (funext fun i => Fin.elim0 i)
  | t + 1, μ, G => by
    let E : (Fin (t + 1) → ℤ) ≃ ℤ × (Fin t → ℤ) :=
      { toFun := fun v => (v 0, Fin.tail v)
        invFun := fun p => Fin.cons (α := fun _ => ℤ) p.1 p.2
        left_inv := fun v => Fin.cons_self_tail v
        right_inv := fun ⟨a, w⟩ => by ext <;> simp [Fin.tail_cons] }
    have hpi_gen : ∀ (S : Fin (t + 1) → Finset ℤ),
        Fintype.piFinset S =
        (S 0 ×ˢ Fintype.piFinset (fun i : Fin t => S i.succ)).map E.symm.toEmbedding := fun S => by
      ext v
      simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
      constructor
      · intro hv; exact ⟨(v 0, Fin.tail v), ⟨hv 0, fun i => hv i.succ⟩, Fin.cons_self_tail v⟩
      · rintro ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩ i
        dsimp only [E, Equiv.coe_fn_symm_mk]
        cases i using Fin.cases with
        | zero => simpa using ha
        | succ j => simpa using hw j
    rw [hpi_gen (fun i => (μ i).supp), hpi_gen (fun i => (μ i).fejer.supp)]
    rw [Finset.sum_map, Finset.sum_product, Finset.sum_map, Finset.sum_product]
    simp_rw [Finset.sum_map, Finset.sum_product]
    have hcomm1 :
        ∑ h0 ∈ (μ 0).supp, ∑ hr ∈ Fintype.piFinset (fun i : Fin t => (μ i.succ).supp),
        ∑ h0' ∈ (μ 0).supp, ∑ hr' ∈ Fintype.piFinset (fun i : Fin t => (μ i.succ).supp),
          ((∏ i : Fin (t + 1), (μ i).w (E.symm.toEmbedding (h0, hr) i) *
            (μ i).w (E.symm.toEmbedding (h0', hr') i) : ℝ) : ℂ) *
            G (fun i => E.symm.toEmbedding (h0', hr') i - E.symm.toEmbedding (h0, hr) i) =
        ∑ h0' ∈ (μ 0).supp, ∑ h0 ∈ (μ 0).supp,
          ((μ 0).w h0' : ℂ) * ((μ 0).w h0 : ℂ) *
            ∑ hr ∈ Fintype.piFinset (fun i : Fin t => (μ i.succ).supp),
            ∑ hr' ∈ Fintype.piFinset (fun i : Fin t => (μ i.succ).supp),
              ((∏ i : Fin t, (μ i.succ).w (hr i) * (μ i.succ).w (hr' i) : ℝ) : ℂ) *
                G (Fin.cons (α := fun _ => ℤ) (h0' - h0) (fun i => hr' i - hr i)) := by
      calc ∑ h0 ∈ (μ 0).supp, ∑ hr ∈ Fintype.piFinset (fun i : Fin t => (μ i.succ).supp),
            ∑ h0' ∈ (μ 0).supp, ∑ hr' ∈ Fintype.piFinset (fun i : Fin t => (μ i.succ).supp), _
          = ∑ h0 ∈ (μ 0).supp, ∑ h0' ∈ (μ 0).supp,
            ∑ hr ∈ Fintype.piFinset (fun i : Fin t => (μ i.succ).supp),
            ∑ hr' ∈ Fintype.piFinset (fun i : Fin t => (μ i.succ).supp), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h0' ∈ (μ 0).supp, ∑ h0 ∈ (μ 0).supp,
            ∑ hr ∈ Fintype.piFinset (fun i : Fin t => (μ i.succ).supp),
            ∑ hr' ∈ Fintype.piFinset (fun i : Fin t => (μ i.succ).supp), _ := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun h0' _ => Finset.sum_congr rfl fun h0 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun hr _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun hr' _ => ?_
            dsimp only [Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk]
            rw [Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, Complex.ofReal_mul]
            have hcons : (fun i : Fin (t + 1) =>
                  Fin.cons (α := fun _ => ℤ) h0' hr' i - Fin.cons (α := fun _ => ℤ) h0 hr i) =
                Fin.cons (α := fun _ => ℤ) (h0' - h0) (fun i => hr' i - hr i) := by
              ext i; cases i using Fin.cases with
              | zero => simp
              | succ j => simp
            rw [hcons]; ring
    rw [hcomm1]
    have hinner : ∀ h0' h0 : ℤ,
        ∑ hr ∈ Fintype.piFinset (fun i : Fin t => (μ i.succ).supp),
        ∑ hr' ∈ Fintype.piFinset (fun i : Fin t => (μ i.succ).supp),
          ((∏ i : Fin t, (μ i.succ).w (hr i) * (μ i.succ).w (hr' i) : ℝ) : ℂ) *
            G (Fin.cons (α := fun _ => ℤ) (h0' - h0) (fun i => hr' i - hr i)) =
        ∑ dr ∈ Fintype.piFinset (fun i : Fin t => (μ i.succ).fejer.supp),
          ((∏ i : Fin t, (μ i.succ).fejer.w (dr i) : ℝ) : ℂ) *
            G (Fin.cons (α := fun _ => ℤ) (h0' - h0) dr) := fun h0' h0 =>
      boxInner_fold_fejer (fun i => μ i.succ) (fun dr => G (Fin.cons (α := fun _ => ℤ) (h0' - h0) dr))
    simp_rw [hinner]
    rw [← DirWeight.sum_sub (μ 0) (μ 0) (fun d0 =>
      ∑ dr ∈ Fintype.piFinset (fun i : Fin t => (μ i.succ).fejer.supp),
        ((∏ i : Fin t, (μ i.succ).fejer.w (dr i) : ℝ) : ℂ) *
          G (Fin.cons (α := fun _ => ℤ) d0 dr))]
    refine Finset.sum_congr rfl fun d0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun dr _ => ?_
    dsimp only [Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Complex.ofReal_mul, mul_assoc]
    rfl

/-- Fejér kernel expansion for `boxInner` (exact analogue of `boxPow_eq_fejer`). -/
lemma boxInner_eq_fejer {s : ℕ} (ν : Fin s → DirWeight) (f : (Fin s → Bool) → ℤ → ℂ) :
    boxInner ν f =
      ∑ d ∈ Fintype.piFinset (fun i : Fin s => (ν i).fejer.supp),
        ((∏ i : Fin s, (ν i).fejer.w (d i) : ℝ) : ℂ) *
          ∑' x : ℤ, ∏ ω : Fin s → Bool,
            conjPow (boolWeight ω) (f ω (x + ∑ i : Fin s, if ω i then d i else 0)) := by
  unfold boxInner
  have hshift : ∀ h h' : Fin s → ℤ,
      (∑' x : ℤ, ∏ ω : Fin s → Bool,
        conjPow (boolWeight ω) (f ω (x + ∑ i : Fin s, if ω i then h' i else h i))) =
      ∑' x : ℤ, ∏ ω : Fin s → Bool,
        conjPow (boolWeight ω) (f ω (x + ∑ i : Fin s, if ω i then h' i - h i else 0)) := by
    intro h h'
    have hpt : ∀ x : ℤ,
        (∏ ω : Fin s → Bool,
          conjPow (boolWeight ω) (f ω (x + ∑ i : Fin s, if ω i then h' i else h i))) =
        ∏ ω : Fin s → Bool,
          conjPow (boolWeight ω)
            (f ω ((x + ∑ i : Fin s, h i) + ∑ i : Fin s, if ω i then h' i - h i else 0)) := by
      intro x
      refine Finset.prod_congr rfl fun ω _ => ?_
      congr 2
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    simp_rw [hpt]
    exact Equiv.tsum_eq (Equiv.addRight (∑ i : Fin s, h i))
      (fun y => ∏ ω : Fin s → Bool,
        conjPow (boolWeight ω) (f ω (y + ∑ i : Fin s, if ω i then h' i - h i else 0)))
  rw [Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => congrArg _ (hshift h h')]
  exact boxInner_fold_fejer ν (fun d => ∑' x : ℤ, ∏ ω : Fin s → Bool,
    conjPow (boolWeight ω) (f ω (x + ∑ i : Fin s, if ω i then d i else 0)))

/-! ## Section 2: 1-Step Concatenation Lemma (`concat_step`, KKL Lemma 6.1) -/

/-- Truncated multiplicative derivative `Δ*_k g(x) = ∏_{ω ≠ 0} conjPow |ω| (g (x + ω·k))`. -/
noncomputable def deltaVecStar {s : ℕ} (k : Fin s → ℤ) (g : ℤ → ℂ) (x : ℤ) : ℂ :=
  ∏ ω ∈ (Finset.univ : Finset (Fin s → Bool)).erase (fun _ => false),
    conjPow (boolWeight ω) (g (x + ∑ i : Fin s, if ω i then k i else 0))

lemma deltaVec_eq_mul_deltaVecStar {s : ℕ} (k : Fin s → ℤ) (g : ℤ → ℂ) (x : ℤ) :
    deltaVec k g x = g x * deltaVecStar k g x := by
  rw [deltaVec_eq_prod]
  unfold deltaVecStar
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin s => false))]
  have h0 : boolWeight (fun _ : Fin s => false) = 0 := by unfold boolWeight; simp
  simp only [h0, conjPow_zero, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero]

private noncomputable def concatStepF {s : ℕ} (B : Finset ℤ) (f : ℤ → ℂ) (h₀ h₁ : ℤ)
    (ω : Fin (s + s) → Bool) (y : ℤ) : ℂ :=
  let ω₀ : Fin s → Bool := fun j => ω (Fin.castAdd s j)
  let ω₁ : Fin s → Bool := fun j => ω (Fin.natAdd s j)
  if ω₀ = (fun _ => false) ∧ ω₁ = (fun _ => false) then f (y + h₁) * star (f (y + h₀))
  else if ω₁ = (fun _ => false) then delta1 h₀ f y
  else if ω₀ = (fun _ => false) then star (delta1 h₁ f y)
  else if y ∈ (tripleSumset B).image (fun z => z - h₀) then 1 else 0

private lemma concat_step_pt_inner {s : ℕ} (B : Finset ℤ) {f : ℤ → ℂ} (hsupp : SupportedOn B f)
    (h₀ h₁ : ℤ) (k₀ k₁ : Fin s → ℤ) (x : ℤ) :
    (star (f (x + h₀)) * deltaVecStar k₀ (delta1 h₀ f) x) *
      star (star (f (x + h₁)) * deltaVecStar k₁ (delta1 h₁ f) x) =
    ∏ ω : Fin (s + s) → Bool,
      conjPow (boolWeight ω)
        (concatStepF B f h₀ h₁ ω (x + ∑ j : Fin (s + s), if ω j then Fin.append k₀ k₁ j else 0)) := by
  let E : (Fin (s + s) → Bool) ≃ (Fin s → Bool) × (Fin s → Bool) :=
    { toFun := fun ω => (fun j => ω (Fin.castAdd s j), fun j => ω (Fin.natAdd s j))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun ω => by
        ext j; cases j using Fin.addCases with
        | left a => exact Fin.append_left _ _ a
        | right b => exact Fin.append_right _ _ b
      right_inv := fun ⟨a, b⟩ => by
        ext j
        · exact Fin.append_left a b j
        · exact Fin.append_right a b j }
  rw [← Equiv.prod_comp E.symm, Fintype.prod_prod_type]
  have hbw : ∀ ω₀ ω₁ : Fin s → Bool,
      boolWeight (Fin.append ω₀ ω₁) = boolWeight ω₀ + boolWeight ω₁ := by
    intro ω₀ ω₁
    unfold boolWeight
    have hdisj : Disjoint
        ((Finset.univ.filter (fun j : Fin s => ω₀ j = true)).map (Fin.castAddEmb s))
        ((Finset.univ.filter (fun j : Fin s => ω₁ j = true)).map (Fin.natAddEmb s)) := by
      rw [Finset.disjoint_left]; intro a ha hb
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castAddEmb_apply, Fin.natAddEmb_apply] at ha hb
      rcases ha with ⟨j, _, rfl⟩; rcases hb with ⟨l, _, hl⟩
      have hval := congrArg Fin.val hl
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      have := j.isLt; omega
    have hunion : Finset.univ.filter (fun j : Fin (s + s) => Fin.append ω₀ ω₁ j = true) =
        ((Finset.univ.filter (fun j : Fin s => ω₀ j = true)).map (Fin.castAddEmb s)) ∪
        ((Finset.univ.filter (fun j : Fin s => ω₁ j = true)).map (Fin.natAddEmb s)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      cases a using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        constructor
        · intro hj; exact Or.inl ⟨j, hj, rfl⟩
        · rintro (⟨j', hj', heq⟩ | ⟨l, _, heq⟩)
          · have : j' = j := Fin.ext (by simpa using congrArg Fin.val heq); rwa [← this]
          · exfalso; have hval := congrArg Fin.val heq
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
            have := j.isLt; omega
      | right l =>
        simp only [Fin.append_right]
        constructor
        · intro hl; exact Or.inr ⟨l, hl, rfl⟩
        · rintro (⟨j, _, heq⟩ | ⟨l', hl', heq⟩)
          · exfalso; have hval := congrArg Fin.val heq
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
            have := j.isLt; omega
          · have : l' = l := Fin.ext (by
              have hval := congrArg Fin.val heq
              simp only [Fin.val_natAdd] at hval; omega)
            rwa [← this]
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hsum_app : ∀ ω₀ ω₁ : Fin s → Bool,
      (∑ j : Fin (s + s), if Fin.append ω₀ ω₁ j then Fin.append k₀ k₁ j else 0) =
      (∑ j : Fin s, if ω₀ j then k₀ j else 0) + (∑ j : Fin s, if ω₁ j then k₁ j else 0) := by
    intro ω₀ ω₁
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  let z0 : Fin s → Bool := fun _ => false
  have hbw0 : boolWeight z0 = 0 := by unfold boolWeight z0; simp
  have hF_app : ∀ (ω₀ ω₁ : Fin s → Bool) (y : ℤ),
      concatStepF B f h₀ h₁ (Fin.append ω₀ ω₁) y =
      if ω₀ = z0 ∧ ω₁ = z0 then f (y + h₁) * star (f (y + h₀))
      else if ω₁ = z0 then delta1 h₀ f y
      else if ω₀ = z0 then star (delta1 h₁ f y)
      else if y ∈ (tripleSumset B).image (fun z => z - h₀) then 1 else 0 := by
    intro ω₀ ω₁ y
    dsimp only [concatStepF, z0]
    simp only [Fin.append_left, Fin.append_right]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0)]
  have hprod_rest :
      ∏ ω₀ ∈ Finset.univ.erase z0, ∏ ω₁ : Fin s → Bool,
        conjPow (boolWeight (E.symm (ω₀, ω₁)))
          (concatStepF B f h₀ h₁ (E.symm (ω₀, ω₁)) (x + ∑ j : Fin (s + s), if E.symm (ω₀, ω₁) j then Fin.append k₀ k₁ j else 0)) =
      (∏ ω₀ ∈ Finset.univ.erase z0, conjPow (boolWeight ω₀) (delta1 h₀ f (x + ∑ j : Fin s, if ω₀ j then k₀ j else 0))) *
      (∏ ω₀ ∈ Finset.univ.erase z0, ∏ ω₁ ∈ Finset.univ.erase z0,
        if x + (∑ j : Fin s, if ω₀ j then k₀ j else 0) + (∑ j : Fin s, if ω₁ j then k₁ j else 0) ∈
          (tripleSumset B).image (fun z => z - h₀) then (1 : ℂ) else 0) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ω₀ hω₀ => ?_
    have hω₀_ne : ω₀ ≠ z0 := (Finset.mem_erase.mp hω₀).1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0)]
    congr 1
    · dsimp only [E, Equiv.coe_fn_symm_mk]
      rw [hbw, hbw0, add_zero, hsum_app, hF_app]
      have hzsum : ∑ j : Fin s, (if z0 j then k₁ j else 0) = 0 := by simp [z0]
      rw [hzsum, add_zero]
      simp only [eq_false hω₀_ne, false_and, ↓reduceIte]
    · refine Finset.prod_congr rfl fun ω₁ hω₁ => ?_
      have hω₁_ne : ω₁ ≠ z0 := (Finset.mem_erase.mp hω₁).1
      dsimp only [E, Equiv.coe_fn_symm_mk]
      rw [hsum_app, ← add_assoc, hF_app]
      simp only [eq_false hω₀_ne, eq_false hω₁_ne, and_self, ↓reduceIte]
      split_ifs <;> simp [conjPow]
  rw [hprod_rest]
  have h00 :
      conjPow (boolWeight (E.symm (z0, z0)))
        (concatStepF B f h₀ h₁ (E.symm (z0, z0)) (x + ∑ j : Fin (s + s), if E.symm (z0, z0) j then Fin.append k₀ k₁ j else 0)) =
      f (x + h₁) * star (f (x + h₀)) := by
    dsimp only [E, Equiv.coe_fn_symm_mk]
    rw [hbw, hbw0, add_zero, hsum_app, hF_app]
    have hzsum : ∀ k : Fin s → ℤ, ∑ j : Fin s, (if z0 j then k j else 0) = 0 := fun _ => by simp [z0]
    rw [hzsum, hzsum, add_zero, add_zero, conjPow_zero]
    simp only [and_self, ↓reduceIte]
  have h01 :
      ∏ ω₁ ∈ Finset.univ.erase z0,
        conjPow (boolWeight (E.symm (z0, ω₁)))
          (concatStepF B f h₀ h₁ (E.symm (z0, ω₁)) (x + ∑ j : Fin (s + s), if E.symm (z0, ω₁) j then Fin.append k₀ k₁ j else 0)) =
      star (deltaVecStar k₁ (delta1 h₁ f) x) := by
    unfold deltaVecStar
    rw [star_prod]
    refine Finset.prod_congr rfl fun ω₁ hω₁ => ?_
    have hω₁_ne : ω₁ ≠ z0 := (Finset.mem_erase.mp hω₁).1
    dsimp only [E, Equiv.coe_fn_symm_mk]
    rw [hbw, hbw0, zero_add, hsum_app, hF_app]
    have hzsum : ∑ j : Fin s, (if z0 j then k₀ j else 0) = 0 := by simp [z0]
    rw [hzsum, zero_add]
    simp only [eq_false hω₁_ne, and_false, ↓reduceIte]
    exact (conjPow_star_comm _ _).symm
  rw [h00, h01]
  have hlhs_rew :
      (star (f (x + h₀)) * deltaVecStar k₀ (delta1 h₀ f) x) *
        star (star (f (x + h₁)) * deltaVecStar k₁ (delta1 h₁ f) x) =
      (f (x + h₁) * star (f (x + h₀))) * star (deltaVecStar k₁ (delta1 h₁ f) x) *
        deltaVecStar k₀ (delta1 h₀ f) x := by
    rw [star_mul', star_star]; ring
  rw [hlhs_rew]
  change (f (x + h₁) * star (f (x + h₀))) * star (deltaVecStar k₁ (delta1 h₁ f) x) *
      deltaVecStar k₀ (delta1 h₀ f) x =
    (f (x + h₁) * star (f (x + h₀))) * star (deltaVecStar k₁ (delta1 h₁ f) x) *
      (deltaVecStar k₀ (delta1 h₀ f) x *
        ∏ ω₀ ∈ Finset.univ.erase z0, ∏ ω₁ ∈ Finset.univ.erase z0,
          if x + (∑ j : Fin s, if ω₀ j then k₀ j else 0) + (∑ j : Fin s, if ω₁ j then k₁ j else 0) ∈
            (tripleSumset B).image (fun z => z - h₀) then (1 : ℂ) else 0)
  by_cases hzero : (f (x + h₁) * star (f (x + h₀))) * star (deltaVecStar k₁ (delta1 h₁ f) x) *
      deltaVecStar k₀ (delta1 h₀ f) x = 0
  · rw [hzero, ← mul_assoc, hzero, zero_mul]
  · have h1_ne : f (x + h₁) ≠ 0 := fun h => hzero (by simp [h])
    have hxh1 : x + h₁ ∈ B := by by_contra hm; exact h1_ne (hsupp _ hm)
    have hprod_one :
        ∏ ω₀ ∈ Finset.univ.erase z0, ∏ ω₁ ∈ Finset.univ.erase z0,
          (if x + (∑ j : Fin s, if ω₀ j then k₀ j else 0) + (∑ j : Fin s, if ω₁ j then k₁ j else 0) ∈
            (tripleSumset B).image (fun z => z - h₀) then (1 : ℂ) else 0) = 1 := by
      refine Finset.prod_eq_one fun ω₀ hω₀ => Finset.prod_eq_one fun ω₁ hω₁ => ?_
      have hd0_ne : deltaVecStar k₀ (delta1 h₀ f) x ≠ 0 := fun h => hzero (by simp [h])
      have hd1_ne : deltaVecStar k₁ (delta1 h₁ f) x ≠ 0 := fun h => hzero (by simp [h])
      have h0_ne : delta1 h₀ f (x + ∑ j : Fin s, if ω₀ j then k₀ j else 0) ≠ 0 := by
        intro h
        apply hd0_ne
        exact Finset.prod_eq_zero hω₀ (by rw [h]; unfold conjPow; split_ifs <;> simp)
      have h1'_ne : delta1 h₁ f (x + ∑ j : Fin s, if ω₁ j then k₁ j else 0) ≠ 0 := by
        intro h
        apply hd1_ne
        exact Finset.prod_eq_zero hω₁ (by rw [h]; unfold conjPow; split_ifs <;> simp)
      have hb0 : x + (∑ j : Fin s, if ω₀ j then k₀ j else 0) + h₀ ∈ B := by
        by_contra hm; apply h0_ne; simp [delta1, hsupp _ hm]
      have hb1 : x + (∑ j : Fin s, if ω₁ j then k₁ j else 0) + h₁ ∈ B := by
        by_contra hm; apply h1'_ne; simp [delta1, hsupp _ hm]
      have hmem3 : x + (∑ j : Fin s, if ω₀ j then k₀ j else 0) + (∑ j : Fin s, if ω₁ j then k₁ j else 0) ∈
          (tripleSumset B).image (fun z => z - h₀) := by
        refine Finset.mem_image.mpr ⟨(x + (∑ j : Fin s, if ω₀ j then k₀ j else 0) + h₀) +
          (x + (∑ j : Fin s, if ω₁ j then k₁ j else 0) + h₁) - (x + h₁), ?_, by ring⟩
        exact Finset.mem_image.mpr ⟨((x + (∑ j : Fin s, if ω₀ j then k₀ j else 0) + h₀,
          x + (∑ j : Fin s, if ω₁ j then k₁ j else 0) + h₁), x + h₁),
          Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hb0, hb1⟩, hxh1⟩, rfl⟩
      simp only [eq_true hmem3, ↓reduceIte]
    rw [hprod_one, mul_one]

private noncomputable def concatStepG {α : Type*} {s : ℕ} (I : Finset α)
    (H : α → DirWeight) (K : α → Fin s → DirWeight) (f : ℤ → ℂ) (x : ℤ) : ℂ :=
  ((I.card : ℂ)⁻¹) * ∑ i ∈ I,
    ∑ h ∈ (H i).fejer.supp, ((H i).fejer.w h : ℂ) *
      ∑ k ∈ Fintype.piFinset (fun j : Fin s => (K i j).fejer.supp),
        ((∏ j : Fin s, (K i j).fejer.w (k j) : ℝ) : ℂ) *
          (star (f (x + h)) * deltaVecStar k (delta1 h f) x)

private lemma concat_step_inner_exp {α : Type*} {s : ℕ} (I : Finset α)
    (H : α → DirWeight) (K : α → Fin s → DirWeight)
    (B Ball : Finset ℤ) {f : ℤ → ℂ} (hsupp : SupportedOn B f)
    (hBh_sub : ∀ i ∈ I, ∀ h ∈ (H i).fejer.supp, B.image (fun y => y - h) ⊆ Ball) :
    ∑ x ∈ Ball, ‖concatStepG I H K f x‖ ^ 2 =
    ((I.card : ℝ) ^ 2)⁻¹ * ∑ i₀ ∈ I, ∑ i₁ ∈ I,
      ∑ h₀ ∈ (H i₀).fejer.supp, ∑ h₁ ∈ (H i₁).fejer.supp,
        ((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁) *
          (boxInner (Fin.append (K i₀) (K i₁)) (concatStepF B f h₀ h₁)).re := by
  have hC :
      ((∑ x ∈ Ball, ‖concatStepG I H K f x‖ ^ 2 : ℝ) : ℂ) =
      ((I.card : ℂ) ^ 2)⁻¹ * ∑ i₀ ∈ I, ∑ i₁ ∈ I,
        ∑ h₀ ∈ (H i₀).fejer.supp, ∑ h₁ ∈ (H i₁).fejer.supp,
          (((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁ : ℝ) : ℂ) *
            boxInner (Fin.append (K i₀) (K i₁)) (concatStepF B f h₀ h₁) := by
    rw [Complex.ofReal_sum]
    have hsq_x : ∀ x ∈ Ball,
        ((‖concatStepG I H K f x‖ ^ 2 : ℝ) : ℂ) =
        ((I.card : ℂ) ^ 2)⁻¹ * ∑ i₀ ∈ I, ∑ i₁ ∈ I,
          ∑ h₀ ∈ (H i₀).fejer.supp, ∑ h₁ ∈ (H i₁).fejer.supp,
            (((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁ : ℝ) : ℂ) *
              ∑ k₀ ∈ Fintype.piFinset (fun j : Fin s => (K i₀ j).fejer.supp),
              ∑ k₁ ∈ Fintype.piFinset (fun j : Fin s => (K i₁ j).fejer.supp),
                ((∏ j : Fin s, (K i₀ j).fejer.w (k₀ j) * (K i₁ j).fejer.w (k₁ j) : ℝ) : ℂ) *
                  ∏ ω : Fin (s + s) → Bool,
                    conjPow (boolWeight ω)
                      (concatStepF B f h₀ h₁ ω (x + ∑ j : Fin (s + s), if ω j then Fin.append k₀ k₁ j else 0)) := by
      intro x _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold concatStepG
      rw [map_mul, map_inv₀, map_natCast, map_sum (starRingEnd ℂ)]
      rw [mul_mul_mul_comm]
      have hinv_sq : ((I.card : ℂ)⁻¹ * (I.card : ℂ)⁻¹) = ((I.card : ℂ) ^ 2)⁻¹ := by rw [sq, mul_inv]
      rw [hinv_sq]
      refine congrArg (((I.card : ℂ) ^ 2)⁻¹ * ·) ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun i₁ _ => ?_
      rw [map_sum (starRingEnd ℂ), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun h₀ _ => Finset.sum_congr rfl fun h₁ _ => ?_
      rw [map_mul, Complex.conj_ofReal, map_sum (starRingEnd ℂ), mul_mul_mul_comm,
        ← Complex.ofReal_mul, Finset.sum_mul_sum]
      refine congrArg ((((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁ : ℝ) : ℂ) * ·) ?_
      refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun k₁ _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, mul_mul_mul_comm,
        ← Complex.ofReal_mul, ← Finset.prod_mul_distrib, concat_step_pt_inner B hsupp h₀ h₁ k₀ k₁ x]
    rw [Finset.sum_congr rfl hsq_x, ← Finset.mul_sum]
    refine congrArg (((I.card : ℂ) ^ 2)⁻¹ * ·) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₀ hi₀ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ hi₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₀ hh₀ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
    rw [← Finset.mul_sum]
    refine congrArg ((((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁ : ℝ) : ℂ) * ·) ?_
    rw [boxInner_eq_fejer]
    let E2 : (Fin (s + s) → ℤ) ≃ (Fin s → ℤ) × (Fin s → ℤ) :=
      { toFun := fun v => (fun j => v (Fin.castAdd s j), fun j => v (Fin.natAdd s j))
        invFun := fun p => Fin.append p.1 p.2
        left_inv := fun v => by
          ext j; cases j using Fin.addCases with
          | left a => exact Fin.append_left _ _ a
          | right b => exact Fin.append_right _ _ b
        right_inv := fun ⟨a, b⟩ => by
          ext j
          · exact Fin.append_left a b j
          · exact Fin.append_right a b j }
    have hpi2 : Fintype.piFinset (fun j : Fin (s + s) => (Fin.append (K i₀) (K i₁) j).fejer.supp) =
        (Fintype.piFinset (fun j : Fin s => (K i₀ j).fejer.supp) ×ˢ
         Fintype.piFinset (fun j : Fin s => (K i₁ j).fejer.supp)).map E2.symm.toEmbedding := by
      ext v
      simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
      constructor
      · intro hv
        refine ⟨E2 v, ⟨fun j => ?_, fun j => ?_⟩, E2.symm_apply_apply v⟩
        · have hj := hv (Fin.castAdd s j); rwa [Fin.append_left] at hj
        · have hj := hv (Fin.natAdd s j); rwa [Fin.append_right] at hj
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ j
        dsimp only [E2, Equiv.coe_fn_symm_mk]
        cases j using Fin.addCases with
        | left l => rw [Fin.append_left, Fin.append_left]; exact ha l
        | right l => rw [Fin.append_right, Fin.append_right]; exact hb l
    rw [hpi2, Finset.sum_map, Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₀ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.mul_sum]
    dsimp only [Equiv.toEmbedding_apply, E2, Equiv.coe_fn_symm_mk]
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← Finset.prod_mul_distrib]
    refine congrArg (((∏ j : Fin s, (K i₀ j).fejer.w (k₀ j) * (K i₁ j).fejer.w (k₁ j) : ℝ) : ℂ) * ·) ?_
    symm
    refine tsum_eq_sum fun x hx => ?_
    have hx_not : x + h₀ ∉ B := fun hb => hx (hBh_sub i₀ hi₀ h₀ hh₀ (Finset.mem_image.mpr ⟨x + h₀, hb, by ring⟩))
    rw [← concat_step_pt_inner B hsupp h₀ h₁ k₀ k₁ x, hsupp _ hx_not, star_zero, zero_mul, zero_mul]
  have hre := congrArg Complex.re hC
  have hIcast : ((I.card : ℂ) ^ 2)⁻¹ = ((((I.card : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hIcast, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] at hre
  rw [hre]
  refine congrArg ((((I.card : ℝ) ^ 2)⁻¹) * ·) ?_
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun h₀ _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Complex.re_ofReal_mul]

/-- **KKL Lemma 6.1 (`concat_step`)**: Single-direction box-norm concatenation on `ℤ`. -/
lemma concat_step {α : Type*} {s N : ℕ} (hN : 1 ≤ N) {A : ℝ} (hA : 1 ≤ A)
    (I : Finset α) (hI : I.Nonempty) (H : α → DirWeight) (K : α → Fin s → DirWeight)
    {f : ℤ → ℂ} (hf : SuppTriple N A f) :
    ((I.card : ℝ)⁻¹ * ∑ i ∈ I, (N : ℝ)⁻¹ * boxPowR (Fin.cons (α := fun _ => DirWeight) (H i) (K i)) f) ^
        (2 ^ (2 * s + 1)) ≤
      A ^ (2 ^ (2 * s) - 1) *
        (((I.card : ℝ) ^ 2)⁻¹ * ∑ i₀ ∈ I, ∑ i₁ ∈ I,
          (N : ℝ)⁻¹ * boxPowR
            (Fin.cons (α := fun _ => DirWeight) ((H i₁).sub (H i₀)) (Fin.append (K i₀) (K i₁))) f) := by
  rcases hf with ⟨hbdd, B, hBcard, hB3, hsupp⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  let G : ℤ → ℂ := concatStepG I H K f
  have hlhs_eq :
      (I.card : ℝ)⁻¹ * ∑ i ∈ I, (N : ℝ)⁻¹ * boxPowR (Fin.cons (α := fun _ => DirWeight) (H i) (K i)) f =
      (N : ℝ)⁻¹ * (∑ x ∈ B, f x * G x).re := by
    have hC :
        (((I.card : ℝ)⁻¹ * ∑ i ∈ I, (N : ℝ)⁻¹ * boxPowR (Fin.cons (α := fun _ => DirWeight) (H i) (K i)) f : ℝ) : ℂ) =
        ((N : ℂ)⁻¹) * ∑ x ∈ B, f x * G x := by
      have hbox_real : ∀ i ∈ I,
          ((boxPowR (Fin.cons (α := fun _ => DirWeight) (H i) (K i)) f : ℝ) : ℂ) =
          boxPow (Fin.cons (α := fun _ => DirWeight) (H i) (K i)) f := fun i _ =>
        (boxPow_real_nonneg (Nat.succ_pos s) _ hsupp).1.symm
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
      simp_rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum]
      rw [mul_left_comm ((I.card : ℂ)⁻¹)]
      congr 1
      have hi_eq : ∀ i ∈ I,
          boxPow (Fin.cons (α := fun _ => DirWeight) (H i) (K i)) f =
          ∑ x ∈ B, f x *
            ∑ h ∈ (H i).fejer.supp, ((H i).fejer.w h : ℂ) *
              ∑ k ∈ Fintype.piFinset (fun j : Fin s => (K i j).fejer.supp),
                ((∏ j : Fin s, (K i j).fejer.w (k j) : ℝ) : ℂ) *
                  (star (f (x + h)) * deltaVecStar k (delta1 h f) x) := by
        intro i _
        rw [boxPow_cons_fejer_gen]
        have hstep_h : ∀ h ∈ (H i).fejer.supp,
            ((H i).fejer.w h : ℂ) * boxPow (K i) (delta1 h f) =
            ∑ x ∈ B, f x * (((H i).fejer.w h : ℂ) *
              ∑ k ∈ Fintype.piFinset (fun j : Fin s => (K i j).fejer.supp),
                ((∏ j : Fin s, (K i j).fejer.w (k j) : ℝ) : ℂ) *
                  (star (f (x + h)) * deltaVecStar k (delta1 h f) x)) := by
          intro h _
          rw [boxPow_eq_fejer, Finset.mul_sum]
          have hts : ∀ k ∈ Fintype.piFinset (fun j : Fin s => (K i j).fejer.supp),
              (∑' x : ℤ, deltaVec k (delta1 h f) x) =
              ∑ x ∈ B, f x * (star (f (x + h)) * deltaVecStar k (delta1 h f) x) := by
            intro k _
            have hpt : ∀ x : ℤ, deltaVec k (delta1 h f) x =
                f x * (star (f (x + h)) * deltaVecStar k (delta1 h f) x) := fun x => by
              rw [deltaVec_eq_mul_deltaVecStar, delta1, mul_assoc]
            simp_rw [hpt]
            exact tsum_eq_sum fun x hx => by rw [hsupp x hx, zero_mul]
          rw [Finset.sum_congr rfl fun k hk => by rw [hts k hk]]
          have hpull : ∀ k ∈ Fintype.piFinset (fun j : Fin s => (K i j).fejer.supp),
              ((H i).fejer.w h : ℂ) * (((∏ j : Fin s, (K i j).fejer.w (k j) : ℝ) : ℂ) *
                ∑ x ∈ B, f x * (star (f (x + h)) * deltaVecStar k (delta1 h f) x)) =
              ∑ x ∈ B, ((H i).fejer.w h : ℂ) * (((∏ j : Fin s, (K i j).fejer.w (k j) : ℝ) : ℂ) *
                (f x * (star (f (x + h)) * deltaVecStar k (delta1 h f) x))) := fun k _ => by
            rw [Finset.mul_sum, Finset.mul_sum]
          rw [Finset.sum_congr rfl hpull, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [Finset.sum_congr rfl hstep_h, Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl fun i hi => (hbox_real i hi).trans (hi_eq i hi), Finset.sum_comm,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [G, concatStepG]
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hre := congrArg Complex.re hC
    have hNcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hNcast, Complex.ofReal_re, Complex.re_ofReal_mul] at hre
    exact hre
  let Ball : Finset ℤ := B ∪ I.biUnion (fun i => (H i).fejer.supp.biUnion (fun h => B.image (fun y => y - h)))
  have hB_sub : B ⊆ Ball := Finset.subset_union_left
  have hBh_sub : ∀ i ∈ I, ∀ h ∈ (H i).fejer.supp, B.image (fun y => y - h) ⊆ Ball := fun i hi h hh =>
    ((Finset.subset_biUnion_of_mem (fun h' : ℤ => B.image (fun y => y - h')) hh).trans
      (Finset.subset_biUnion_of_mem (fun i' : α => (H i').fejer.supp.biUnion (fun h' => B.image (fun y => y - h'))) hi)).trans
        Finset.subset_union_right
  have hcs_sq :
      ((I.card : ℝ)⁻¹ * ∑ i ∈ I, (N : ℝ)⁻¹ * boxPowR (Fin.cons (α := fun _ => DirWeight) (H i) (K i)) f) ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ x ∈ Ball, ‖G x‖ ^ 2 := by
    rw [hlhs_eq, mul_pow]
    have hcs := norm_sum_mul_sq_le B (fun _ => 1) (fun _ _ => zero_le_one)
      G (fun x => star (f x))
    have hrew : ∑ x ∈ B, ((1 : ℝ) : ℂ) * (G x * star (star (f x))) = ∑ x ∈ B, f x * G x :=
      Finset.sum_congr rfl fun x _ => by rw [Complex.ofReal_one, one_mul, star_star, mul_comm]
    rw [hrew] at hcs
    have hre_le : ((∑ x ∈ B, f x * G x).re) ^ 2 ≤ ‖∑ x ∈ B, f x * G x‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have hBsum : ∑ x ∈ B, (1 : ℝ) * ‖star (f x)‖ ^ 2 ≤ (N : ℝ) := by
      calc ∑ x ∈ B, (1 : ℝ) * ‖star (f x)‖ ^ 2
          ≤ ∑ _x ∈ B, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            rw [one_mul, norm_star]; nlinarith [hbdd x, norm_nonneg (f x)]
        _ = (B.card : ℝ) := by simp
        _ ≤ (N : ℝ) := by exact_mod_cast hBcard
    have hGsum : ∑ x ∈ B, (1 : ℝ) * ‖G x‖ ^ 2 ≤ ∑ x ∈ Ball, ‖G x‖ ^ 2 := by
      simp_rw [one_mul]
      exact Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun _ _ _ => sq_nonneg _
    have hcomb : ((∑ x ∈ B, f x * G x).re) ^ 2 ≤ (N : ℝ) * ∑ x ∈ Ball, ‖G x‖ ^ 2 := by
      calc ((∑ x ∈ B, f x * G x).re) ^ 2
          ≤ ‖∑ x ∈ B, f x * G x‖ ^ 2 := hre_le
        _ ≤ (∑ x ∈ B, (1 : ℝ) * ‖G x‖ ^ 2) * (∑ x ∈ B, (1 : ℝ) * ‖star (f x)‖ ^ 2) := hcs
        _ ≤ (∑ x ∈ Ball, ‖G x‖ ^ 2) * (N : ℝ) :=
            mul_le_mul hGsum hBsum (Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = (N : ℝ) * ∑ x ∈ Ball, ‖G x‖ ^ 2 := mul_comm _ _
    have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg ((N : ℝ)⁻¹))
    refine hmul.trans (le_of_eq ?_)
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    field_simp
  let F : ℤ → ℤ → (Fin (s + s) → Bool) → ℤ → ℂ := concatStepF B f
  have hinner_exp :
      ∑ x ∈ Ball, ‖G x‖ ^ 2 =
      ((I.card : ℝ) ^ 2)⁻¹ * ∑ i₀ ∈ I, ∑ i₁ ∈ I,
        ∑ h₀ ∈ (H i₀).fejer.supp, ∑ h₁ ∈ (H i₁).fejer.supp,
          ((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁) *
            (boxInner (Fin.append (K i₀) (K i₁)) (F h₀ h₁)).re :=
    concat_step_inner_exp I H K B Ball hsupp hBh_sub
  -- Step 4: Handle `s = 0` vs `s ≥ 1`!
  by_cases hs0 : s = 0
  · subst hs0
    simp only [mul_zero, zero_add, pow_one, pow_zero, Nat.sub_self, one_mul]
    refine hcs_sq.trans ?_
    rw [hinner_exp]
    refine le_of_eq ?_
    rw [mul_left_comm (N : ℝ)⁻¹]
    refine congrArg (((I.card : ℝ) ^ 2)⁻¹ * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    -- For `s = 0`, `boxInner` on `Fin 0` is `∑' x, f (x + h₁) * star (f (x + h₀)) = ∑' x, star (delta1 (h₁ - h₀) f x)`!
    have hbox0 : ∀ h₀ h₁ : ℤ,
        (boxInner (Fin.append (K i₀) (K i₁)) (F h₀ h₁)).re = (∑' x : ℤ, delta1 (h₁ - h₀) f x).re := by
      intro h₀ h₁
      rw [boxInner_eq_fejer]
      have hpi0 : Fintype.piFinset (fun j : Fin 0 => (Fin.append (K i₀) (K i₁) j).fejer.supp) = {Fin.elim0} := by
        ext v; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => Subsingleton.elim _ _, fun _ j => Fin.elim0 j⟩
      rw [hpi0, Finset.sum_singleton]
      have hprod1 : (∏ j : Fin (0 + 0), (Fin.append (K i₀) (K i₁) j).fejer.w (Fin.elim0 j)) = 1 :=
        Finset.prod_eq_one fun j _ => Fin.elim0 j
      rw [hprod1, Complex.ofReal_one, one_mul]
      have hprod0 : ∀ x : ℤ,
          (∏ ω : Fin 0 → Bool, conjPow (boolWeight ω) (F h₀ h₁ ω (x + 0))) =
          f (x + h₁) * star (f (x + h₀)) := by
        intro x
        have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {fun _ => false} := by
          ext ω; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext j; exact Fin.elim0 j
        rw [hu, Finset.prod_singleton]
        have hbw0 : boolWeight (fun _ : Fin 0 => false) = 0 := by unfold boolWeight; simp
        rw [hbw0, conjPow_zero, add_zero]
        simp [F, concatStepF]
      have hsum0 : ∀ ω : Fin (0 + 0) → Bool,
          (∑ j : Fin (0 + 0), if ω j then (Fin.elim0 j : ℤ) else 0) = 0 := fun _ =>
        Finset.sum_eq_zero fun j _ => Fin.elim0 j
      simp_rw [hsum0, hprod0]
      have hshift : (∑' x : ℤ, f (x + h₁) * star (f (x + h₀))) = ∑' x : ℤ, star (delta1 (h₁ - h₀) f x) := by
        have hpt : ∀ x : ℤ, f (x + h₁) * star (f (x + h₀)) = star (delta1 (h₁ - h₀) f (x + h₀)) := by
          intro x; simp only [delta1, star_mul', star_star]
          rw [mul_comm, show x + h₀ + (h₁ - h₀) = x + h₁ by ring]
        simp_rw [hpt]
        exact Equiv.tsum_eq (Equiv.addRight h₀) (fun y => star (delta1 (h₁ - h₀) f y))
      rw [hshift, ← Complex.conj_re, Complex.star_def, ← Complex.conj_tsum, starRingEnd_self_apply]
    simp_rw [hbox0]
    have hcons0 :
        boxPowR (Fin.cons (α := fun _ => DirWeight) ((H i₁).sub (H i₀)) (Fin.append (K i₀) (K i₁))) f =
        ∑ h₀ ∈ (H i₀).fejer.supp, ∑ h₁ ∈ (H i₁).fejer.supp,
          ((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁) * (∑' x : ℤ, delta1 (h₁ - h₀) f x).re := by
      unfold boxPowR
      rw [boxPow_cons_fejer_gen]
      have hbox_empty : ∀ d : ℤ, boxPow (Fin.append (K i₀) (K i₁)) (delta1 d f) = ∑' x : ℤ, delta1 d f x := by
        intro d
        rw [boxPow_eq_fejer]
        have hpi0 : Fintype.piFinset (fun j : Fin 0 => (Fin.append (K i₀) (K i₁) j).fejer.supp) = {Fin.elim0} := by
          ext v; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
          exact ⟨fun _ => Subsingleton.elim _ _, fun _ j => Fin.elim0 j⟩
        rw [hpi0, Finset.sum_singleton]
        simp [deltaVec]
      simp_rw [hbox_empty]
      rw [← DirWeight.sum_fejer_sub_fejer (H i₀) (H i₁) (fun d => ∑' x : ℤ, delta1 d f x),
        Complex.re_sum]
      refine Finset.sum_congr rfl fun h₀ _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rw [hcons0]
  · -- `1 ≤ s`: raise `hcs_sq` to power `2 ^ (2 * s)`, apply Jensen + `boxInner_le_gcs`!
    have hs1 : 1 ≤ s := by omega
    have h2s1 : 1 ≤ s + s := by omega
    let p : ℕ := 2 ^ (2 * s)
    have hp_pos : 1 ≤ p := Nat.one_le_pow _ _ (by norm_num)
    have hpow_eq : 2 ^ (2 * s + 1) = 2 * p := by dsimp only [p]; ring
    rw [hpow_eq, pow_mul]
    -- Apply `boxInner_le_gcs` for each `(i₀, i₁, h₀, h₁)`!
    have hgcs_pt : ∀ (i₀ i₁ : α) (h₀ h₁ : ℤ),
        ((N : ℝ)⁻¹ * ‖boxInner (Fin.append (K i₀) (K i₁)) (F h₀ h₁)‖) ^ p ≤
        A ^ (p - 1) * ((N : ℝ)⁻¹ * boxPowR (Fin.append (K i₀) (K i₁)) (delta1 (h₁ - h₀) f)) := by
      intro i₀ i₁ h₀ h₁
      let B_all := B ∪ B.image (fun y => y - h₀) ∪ (tripleSumset B).image (fun z => z - h₀)
      have hF_supp_all : ∀ ω : Fin (s + s) → Bool, SupportedOn B_all (F h₀ h₁ ω) := by
        intro ω y hy
        have hnot1 : y ∉ B := fun hm => hy (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
        have hnot2 : y ∉ B.image (fun z => z - h₀) := fun hm => hy (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
        have hnot3 : y ∉ (tripleSumset B).image (fun z => z - h₀) := fun hm => hy (Finset.mem_union_right _ hm)
        dsimp only [F, concatStepF]
        split_ifs with c1 c2 c3
        · have hyh0 : y + h₀ ∉ B := fun hb => hnot2 (Finset.mem_image.mpr ⟨y + h₀, hb, by ring⟩)
          rw [hsupp _ hyh0, star_zero, mul_zero]
        · rw [delta1, hsupp y hnot1, zero_mul]
        · rw [delta1, hsupp y hnot1, zero_mul, star_zero]
        · rfl
      have hgcs := boxInner_le_gcs h2s1 (Fin.append (K i₀) (K i₁)) (F h₀ h₁) hF_supp_all
      have h2s_eq : s + s = 2 * s := by ring
      have hp_eq : 2 ^ (s + s) = p := by rw [h2s_eq]
      rw [hp_eq] at hgcs
      let ω0 : Fin (s + s) → Bool := fun _ => false
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω0)] at hgcs
      -- Identify `boxPowR ... (F h₀ h₁ ω0)` with `boxPowR ... (delta1 (h₁ - h₀) f)`!
      have h0_eq : boxPowR (Fin.append (K i₀) (K i₁)) (F h₀ h₁ ω0) =
          boxPowR (Fin.append (K i₀) (K i₁)) (delta1 (h₁ - h₀) f) := by
        have hF0 : F h₀ h₁ ω0 = fun y => star (delta1 (h₁ - h₀) f (y + h₀)) := by
          ext y
          simp only [F, concatStepF, ω0, and_self, ↓reduceIte, delta1, star_mul', star_star]
          rw [mul_comm, show y + h₀ + (h₁ - h₀) = y + h₁ by ring]
        rw [hF0, boxPowR_star, boxPowR_shift_eq]
      -- Bound every `ω ≠ ω0` factor by `A * N`!
      have hrest_le :
          ∏ ω ∈ (Finset.univ : Finset (Fin (s + s) → Bool)).erase ω0,
            boxPowR (Fin.append (K i₀) (K i₁)) (F h₀ h₁ ω) ≤
          (A * (N : ℝ)) ^ (p - 1) := by
        have hterm : ∀ ω ∈ (Finset.univ : Finset (Fin (s + s) → Bool)).erase ω0,
            boxPowR (Fin.append (K i₀) (K i₁)) (F h₀ h₁ ω) ≤ A * (N : ℝ) := by
          intro ω hω
          have hω_ne : ω ≠ ω0 := (Finset.mem_erase.mp hω).1
          let ω₀ : Fin s → Bool := fun j => ω (Fin.castAdd s j)
          let ω₁ : Fin s → Bool := fun j => ω (Fin.natAdd s j)
          have hnot00 : ¬ (ω₀ = (fun _ => false) ∧ ω₁ = (fun _ => false)) := by
            rintro ⟨h0, h1⟩
            apply hω_ne
            ext j
            cases j using Fin.addCases with
            | left a => exact congrFun h0 a
            | right b => exact congrFun h1 b
          by_cases h1 : ω₁ = (fun _ => false)
          · have hF_eq : F h₀ h₁ ω = delta1 h₀ f := by
              have h0' : ω₀ ≠ (fun _ => false) := fun h => hnot00 ⟨h, h1⟩
              ext y; dsimp only [ω₀, ω₁] at h0' h1
              simp only [F, concatStepF, eq_false h0', eq_true h1, false_and, ↓reduceIte]
            rw [hF_eq]
            have hsup : SupportedOn B (delta1 h₀ f) := fun y hy => by simp [delta1, hsupp y hy]
            have hbd : ∀ y, ‖delta1 h₀ f y‖ ≤ 1 := fun y => by
              rw [delta1, norm_mul, norm_star]
              calc ‖f y‖ * ‖f (y + h₀)‖ ≤ 1 * 1 := mul_le_mul (hbdd _) (hbdd _) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            exact (boxPowR_le_card_supp _ hsup hbd).trans
              ((by exact_mod_cast hBcard : (B.card : ℝ) ≤ (N : ℝ)).trans (by nlinarith))
          · by_cases h0 : ω₀ = (fun _ => false)
            · have hF_eq : F h₀ h₁ ω = fun y => star (delta1 h₁ f y) := by
                ext y; dsimp only [ω₀, ω₁] at h1 h0
                simp only [F, concatStepF, eq_false h1, eq_true h0, and_false, ↓reduceIte]
              rw [hF_eq]
              have hsup : SupportedOn B (fun y => star (delta1 h₁ f y)) := fun y hy => by
                simp [delta1, hsupp y hy]
              have hbd : ∀ y, ‖star (delta1 h₁ f y)‖ ≤ 1 := fun y => by
                rw [norm_star, delta1, norm_mul, norm_star]
                calc ‖f y‖ * ‖f (y + h₁)‖ ≤ 1 * 1 := mul_le_mul (hbdd _) (hbdd _) (norm_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
              exact (boxPowR_le_card_supp _ hsup hbd).trans
                ((by exact_mod_cast hBcard : (B.card : ℝ) ≤ (N : ℝ)).trans (by nlinarith))
            · have hF_eq : F h₀ h₁ ω = fun y => if y ∈ (tripleSumset B).image (fun z => z - h₀) then 1 else 0 := by
                ext y; dsimp only [ω₀, ω₁] at h1 h0
                simp only [F, concatStepF, eq_false h1, eq_false h0, and_false, ↓reduceIte]
              rw [hF_eq]
              have hsup : SupportedOn ((tripleSumset B).image (fun z => z - h₀))
                  (fun y => if y ∈ (tripleSumset B).image (fun z => z - h₀) then (1 : ℂ) else 0) :=
                fun y hy => by simp only [eq_false hy, ↓reduceIte]
              have hbd : ∀ y, ‖if y ∈ (tripleSumset B).image (fun z => z - h₀) then (1 : ℂ) else 0‖ ≤ 1 :=
                fun y => by split_ifs <;> simp
              refine (boxPowR_le_card_supp _ hsup hbd).trans ?_
              exact (by exact_mod_cast Finset.card_image_le :
                (((tripleSumset B).image (fun z => z - h₀)).card : ℝ) ≤ ((tripleSumset B).card : ℝ)).trans hB3
        have hnn : ∀ ω ∈ (Finset.univ : Finset (Fin (s + s) → Bool)).erase ω0,
            0 ≤ boxPowR (Fin.append (K i₀) (K i₁)) (F h₀ h₁ ω) := fun ω _ =>
          (boxPow_real_nonneg h2s1 _ (hF_supp_all ω)).2
        have hprod_bound : ∀ S : Finset (Fin (s + s) → Bool),
            (∀ ω ∈ S, 0 ≤ boxPowR (Fin.append (K i₀) (K i₁)) (F h₀ h₁ ω)) →
            (∀ ω ∈ S, boxPowR (Fin.append (K i₀) (K i₁)) (F h₀ h₁ ω) ≤ A * (N : ℝ)) →
            ∏ ω ∈ S, boxPowR (Fin.append (K i₀) (K i₁)) (F h₀ h₁ ω) ≤ (A * (N : ℝ)) ^ S.card := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _ _; simp
          | insert a S ha ih =>
            intro hSnn hSle
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
            exact mul_le_mul (hSle a (Finset.mem_insert_self a S))
              (ih (fun ω hω => hSnn ω (Finset.mem_insert_of_mem hω))
                (fun ω hω => hSle ω (Finset.mem_insert_of_mem hω)))
              (Finset.prod_nonneg fun ω hω => hSnn ω (Finset.mem_insert_of_mem hω)) (by positivity)
        calc ∏ ω ∈ Finset.univ.erase ω0, boxPowR (Fin.append (K i₀) (K i₁)) (F h₀ h₁ ω)
            ≤ (A * (N : ℝ)) ^ ((Finset.univ : Finset (Fin (s + s) → Bool)).erase ω0).card :=
              hprod_bound _ hnn hterm
          _ = (A * (N : ℝ)) ^ (p - 1) := by
              congr 1
              rw [Finset.card_erase_of_mem (Finset.mem_univ ω0), Finset.card_univ, Fintype.card_fun,
                Fintype.card_bool, Fintype.card_fin, h2s_eq]
      rw [mul_pow]
      have h0_nn : 0 ≤ boxPowR (Fin.append (K i₀) (K i₁)) (delta1 (h₁ - h₀) f) :=
        (boxPow_real_nonneg (B := B) h2s1 _ (fun y hy => by simp [delta1, hsupp y hy])).2
      have hprod_le :
          ‖boxInner (Fin.append (K i₀) (K i₁)) (F h₀ h₁)‖ ^ p ≤
          boxPowR (Fin.append (K i₀) (K i₁)) (delta1 (h₁ - h₀) f) * (A * (N : ℝ)) ^ (p - 1) := by
        rw [h0_eq] at hgcs
        exact hgcs.trans (mul_le_mul_of_nonneg_left hrest_le h0_nn)
      have hmul := mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (inv_nonneg.mpr hNpos.le) p)
      refine hmul.trans (le_of_eq ?_)
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      have hp_sub : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
      have hNpow : ((N : ℝ)⁻¹) ^ p * (N : ℝ) ^ (p - 1) = (N : ℝ)⁻¹ := by
        rw [hp_sub, Nat.add_sub_cancel, pow_succ, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hNne, one_pow, one_mul]
      rw [mul_pow]
      calc ((N : ℝ)⁻¹) ^ p * (boxPowR (Fin.append (K i₀) (K i₁)) (delta1 (h₁ - h₀) f) * (A ^ (p - 1) * (N : ℝ) ^ (p - 1)))
          = A ^ (p - 1) * ((((N : ℝ)⁻¹) ^ p * (N : ℝ) ^ (p - 1)) * boxPowR (Fin.append (K i₀) (K i₁)) (delta1 (h₁ - h₀) f)) := by ring
        _ = A ^ (p - 1) * ((N : ℝ)⁻¹ * boxPowR (Fin.append (K i₀) (K i₁)) (delta1 (h₁ - h₀) f)) := by rw [hNpow]
    -- Now apply Jensen over `(i₀, i₁, h₀, h₁)` to `hcs_sq` + `hinner_exp`!
    have hstep_norm :
        ((I.card : ℝ)⁻¹ * ∑ i ∈ I, (N : ℝ)⁻¹ * boxPowR (Fin.cons (α := fun _ => DirWeight) (H i) (K i)) f) ^ 2 ≤
        ((I.card : ℝ) ^ 2)⁻¹ * ∑ i₀ ∈ I, ∑ i₁ ∈ I,
          ∑ h₀ ∈ (H i₀).fejer.supp, ∑ h₁ ∈ (H i₁).fejer.supp,
            ((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁) *
              ((N : ℝ)⁻¹ * ‖boxInner (Fin.append (K i₀) (K i₁)) (F h₀ h₁)‖) := by
      refine hcs_sq.trans ?_
      rw [hinner_exp, mul_left_comm (N : ℝ)⁻¹, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i₀ _ => ?_) (by positivity)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h₁ _ => ?_
      rw [← mul_assoc, mul_comm (N : ℝ)⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (inv_nonneg.mpr hNpos.le))
        (mul_nonneg ((H i₀).fejer.nonneg h₀) ((H i₁).fejer.nonneg h₁))
    -- Apply Jensen (`sum_mul_pow_le_of_prob`) in 2 steps: outer `(i₀, i₁)` and inner `(h₀, h₁)`!
    have hj_outer :
        (((I.card : ℝ) ^ 2)⁻¹ * ∑ i₀ ∈ I, ∑ i₁ ∈ I,
          ∑ h₀ ∈ (H i₀).fejer.supp, ∑ h₁ ∈ (H i₁).fejer.supp,
            ((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁) *
              ((N : ℝ)⁻¹ * ‖boxInner (Fin.append (K i₀) (K i₁)) (F h₀ h₁)‖)) ^ p ≤
        ((I.card : ℝ) ^ 2)⁻¹ * ∑ i₀ ∈ I, ∑ i₁ ∈ I,
          (∑ h₀ ∈ (H i₀).fejer.supp, ∑ h₁ ∈ (H i₁).fejer.supp,
            ((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁) *
              ((N : ℝ)⁻¹ * ‖boxInner (Fin.append (K i₀) (K i₁)) (F h₀ h₁)‖)) ^ p := by
      let S := I ×ˢ I
      have hprob : ∑ _q ∈ S, ((I.card : ℝ) ^ 2)⁻¹ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcs' : (S.card : ℝ) = (I.card : ℝ) ^ 2 := by
          simp [S, Finset.card_product, sq]
        rw [hcs', mul_inv_cancel₀ (by positivity)]
      have hj := sum_mul_pow_le_of_prob S (fun _ => ((I.card : ℝ) ^ 2)⁻¹) (fun _ _ => by positivity)
        hprob (fun q => ∑ h₀ ∈ (H q.1).fejer.supp, ∑ h₁ ∈ (H q.2).fejer.supp,
          ((H q.1).fejer.w h₀ * (H q.2).fejer.w h₁) *
            ((N : ℝ)⁻¹ * ‖boxInner (Fin.append (K q.1) (K q.2)) (F h₀ h₁)‖))
        (fun q _ => Finset.sum_nonneg fun h₀ _ => Finset.sum_nonneg fun h₁ _ =>
          mul_nonneg (mul_nonneg ((H q.1).fejer.nonneg _) ((H q.2).fejer.nonneg _)) (by positivity))
        p
      simpa [S, Finset.sum_product, ← Finset.mul_sum] using hj
    have hj_inner : ∀ i₀ ∈ I, ∀ i₁ ∈ I,
        (∑ h₀ ∈ (H i₀).fejer.supp, ∑ h₁ ∈ (H i₁).fejer.supp,
          ((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁) *
            ((N : ℝ)⁻¹ * ‖boxInner (Fin.append (K i₀) (K i₁)) (F h₀ h₁)‖)) ^ p ≤
        A ^ (p - 1) * ((N : ℝ)⁻¹ * boxPowR
          (Fin.cons (α := fun _ => DirWeight) ((H i₁).sub (H i₀)) (Fin.append (K i₀) (K i₁))) f) := by
      intro i₀ _ i₁ _
      let T := (H i₀).fejer.supp ×ˢ (H i₁).fejer.supp
      have hprob : ∑ q ∈ T, (H i₀).fejer.w q.1 * (H i₁).fejer.w q.2 = 1 := by
        rw [Finset.sum_product, ← Finset.sum_mul_sum, (H i₀).fejer.sum_eq_one, (H i₁).fejer.sum_eq_one, mul_one]
      have hj := sum_mul_pow_le_of_prob T (fun q => (H i₀).fejer.w q.1 * (H i₁).fejer.w q.2)
        (fun q _ => mul_nonneg ((H i₀).fejer.nonneg _) ((H i₁).fejer.nonneg _)) hprob
        (fun q => (N : ℝ)⁻¹ * ‖boxInner (Fin.append (K i₀) (K i₁)) (F q.1 q.2)‖)
        (fun _ _ => by positivity) p
      rw [Finset.sum_product, Finset.sum_product] at hj
      refine hj.trans ?_
      have hle_sum :
          ∑ h₀ ∈ (H i₀).fejer.supp, ∑ h₁ ∈ (H i₁).fejer.supp,
            ((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁) *
              ((N : ℝ)⁻¹ * ‖boxInner (Fin.append (K i₀) (K i₁)) (F h₀ h₁)‖) ^ p ≤
          A ^ (p - 1) * ((N : ℝ)⁻¹ *
            ∑ h₀ ∈ (H i₀).fejer.supp, ∑ h₁ ∈ (H i₁).fejer.supp,
              ((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁) *
                boxPowR (Fin.append (K i₀) (K i₁)) (delta1 (h₁ - h₀) f)) := by
        calc ∑ h₀ ∈ (H i₀).fejer.supp, ∑ h₁ ∈ (H i₁).fejer.supp, _
            ≤ ∑ h₀ ∈ (H i₀).fejer.supp, ∑ h₁ ∈ (H i₁).fejer.supp,
                ((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁) *
                  (A ^ (p - 1) * ((N : ℝ)⁻¹ * boxPowR (Fin.append (K i₀) (K i₁)) (delta1 (h₁ - h₀) f))) :=
              Finset.sum_le_sum fun h₀ _ => Finset.sum_le_sum fun h₁ _ =>
                mul_le_mul_of_nonneg_left (hgcs_pt i₀ i₁ h₀ h₁)
                  (mul_nonneg ((H i₀).fejer.nonneg _) ((H i₁).fejer.nonneg _))
          _ = A ^ (p - 1) * ((N : ℝ)⁻¹ *
                ∑ h₀ ∈ (H i₀).fejer.supp, ∑ h₁ ∈ (H i₁).fejer.supp,
                  ((H i₀).fejer.w h₀ * (H i₁).fejer.w h₁) *
                    boxPowR (Fin.append (K i₀) (K i₁)) (delta1 (h₁ - h₀) f)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun h₀ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun h₁ _ => by ring
      refine hle_sum.trans (le_of_eq ?_)
      congr 2
      unfold boxPowR
      rw [boxPow_cons_fejer_gen,
        ← DirWeight.sum_fejer_sub_fejer (H i₀) (H i₁) (fun d => boxPow (Fin.append (K i₀) (K i₁)) (delta1 d f)),
        Complex.re_sum]
      refine Finset.sum_congr rfl fun h₀ _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
    have hfin := (pow_le_pow_left₀ (sq_nonneg _) hstep_norm p).trans (hj_outer.trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i₀ hi₀ => Finset.sum_le_sum fun i₁ hi₁ =>
        hj_inner i₀ hi₀ i₁ hi₁) (by positivity)))
    refine hfin.trans (le_of_eq ?_)
    simp_rw [← Finset.mul_sum]; ring


end Conjectures.Goldbach.Ogp07.Peluse
