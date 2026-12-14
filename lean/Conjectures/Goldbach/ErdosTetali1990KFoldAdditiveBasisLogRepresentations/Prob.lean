import Mathlib

namespace ErdosTetali1990Prob

open scoped BigOperators

/-!
Finite independent Bernoulli product space on `Fin n → Bool`, Harris/FKG inequality,
extended Janson lower-tail inequality, Erdős–Tetali disjoint-subfamily upper-tail lemma,
and König compactness on `ℕ → Bool`.
-/

/-- Weight of a single Bernoulli outcome `b : Bool` with parameter `p : ℝ`. -/
def bernWt (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

lemma bernWt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernWt p b := by
  cases b <;> simp [bernWt] <;> linarith

lemma bernWt_sum (p : ℝ) : ∑ b : Bool, bernWt p b = 1 := by
  simp [bernWt]

/-- Product weight on `Fin n → Bool`. -/
def prodWt (p : ℕ → ℝ) (n : ℕ) (ω : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, bernWt (p i.val) (ω i)

lemma prodWt_nonneg {p : ℕ → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (n : ℕ) (ω : Fin n → Bool) :
    0 ≤ prodWt p n ω :=
  Finset.prod_nonneg fun i _ => bernWt_nonneg (hp i.val).1 (hp i.val).2 (ω i)

lemma sum_prodWt (p : ℕ → ℝ) (n : ℕ) :
    ∑ ω : Fin n → Bool, prodWt p n ω = 1 := by
  unfold prodWt
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => bernWt (p i.val) b)]
  simp [bernWt]

/-- Expectation of `f : (Fin n → Bool) → ℝ`. -/
def expect (p : ℕ → ℝ) (n : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ ω : Fin n → Bool, prodWt p n ω * f ω

/-- Probability of a predicate `E : (Fin n → Bool) → Prop`. -/
noncomputable def prob (p : ℕ → ℝ) (n : ℕ) (E : (Fin n → Bool) → Prop) : ℝ := by
  classical
  exact ∑ ω : Fin n → Bool, if E ω then prodWt p n ω else 0

lemma prob_nonneg {p : ℕ → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (n : ℕ)
    (E : (Fin n → Bool) → Prop) : 0 ≤ prob p n E := by
  classical
  unfold prob
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact prodWt_nonneg hp n ω
  · exact le_rfl

lemma prob_mono {p : ℕ → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (n : ℕ)
    {E F : (Fin n → Bool) → Prop} (hEF : ∀ ω, E ω → F ω) :
    prob p n E ≤ prob p n F := by
  classical
  unfold prob
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hEF ω h1) h2
  · exact prodWt_nonneg hp n ω
  · exact le_rfl

lemma prob_union_le {p : ℕ → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (n : ℕ)
    {ι : Type*} (s : Finset ι) (E : ι → (Fin n → Bool) → Prop) :
    prob p n (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, prob p n (E i) := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h
  · obtain ⟨i, hi, hEi⟩ := h
    calc
      prodWt p n ω = (if E i ω then prodWt p n ω else 0) := by simp [hEi]
      _ ≤ ∑ j ∈ s, if E j ω then prodWt p n ω else 0 :=
        Finset.single_le_sum (f := fun j => if E j ω then prodWt p n ω else 0)
          (fun j _ => by split_ifs; exact prodWt_nonneg hp n ω; exact le_rfl) hi
  · exact Finset.sum_nonneg fun j _ => by split_ifs; exact prodWt_nonneg hp n ω; exact le_rfl

lemma exists_not_of_prob_lt_one {p : ℕ → ℝ} (n : ℕ)
    {E : (Fin n → Bool) → Prop} (hlt : prob p n E < 1) :
    ∃ ω : Fin n → Bool, ¬ E ω := by
  classical
  by_contra hall
  push Not at hall
  have h1 : prob p n E = 1 := by
    unfold prob
    simp [hall, sum_prodWt]
  linarith

/-- Cylinder invariance: if `f` depends only on the first `m ≤ n` coordinates, its expectation is unchanged. -/
lemma expect_castLE {p : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n) (f : (Fin m → Bool) → ℝ) :
    expect p n (fun ω => f (fun i => ω (Fin.castLE hmn i))) = expect p m f := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp hmn
    subst hm
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
      unfold expect prodWt
      let e : (Fin (k + 1) → Bool) ≃ ((Fin k → Bool) × Bool) :=
        { toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last k))
          invFun := fun pair i =>
            if hi : i.val < k then pair.1 ⟨i.val, hi⟩ else pair.2
          left_inv := fun ω => by
            ext i
            by_cases hi : i.val < k
            · simp [hi, Fin.castSucc]
            · have hlast : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
              simp [hlast]
          right_inv := fun ⟨ω, b⟩ => by
            ext i
            · simp [Fin.castSucc, i.isLt]
            · simp [Fin.last] }
      rw [Fintype.sum_equiv e _
        (fun pair => (∏ i : Fin k, bernWt (p i.val) (pair.1 i)) *
          bernWt (p k) pair.2 * f (fun i => pair.1 (Fin.castLE hmk i))) (by
        intro ω
        dsimp only [e]
        rw [Fin.prod_univ_castSucc]
        have hcast : ∀ i : Fin m, ω (Fin.castLE hmn i) = ω (Fin.castLE hmk i).castSucc := by
          intro i; rfl
        simp_rw [hcast]
        simp [Fin.last, mul_assoc])]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ ω : Fin k → Bool,
          (∑ b : Bool, (∏ i : Fin k, bernWt (p i.val) (ω i)) * bernWt (p k) b *
            f (fun i => ω (Fin.castLE hmk i))) =
          (∏ i : Fin k, bernWt (p i.val) (ω i)) * f (fun i => ω (Fin.castLE hmk i)) := by
        intro ω
        have hpull : (∑ b : Bool, (∏ i : Fin k, bernWt (p i.val) (ω i)) * bernWt (p k) b *
            f (fun i => ω (Fin.castLE hmk i))) =
            (∏ i : Fin k, bernWt (p i.val) (ω i)) * f (fun i => ω (Fin.castLE hmk i)) *
              ∑ b : Bool, bernWt (p k) b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hpull, bernWt_sum, mul_one]
      simp_rw [hinner]
      exact ih hmk

lemma prob_castLE {p : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n) (E : (Fin m → Bool) → Prop) :
    prob p n (fun ω => E (fun i => ω (Fin.castLE hmn i))) = prob p m E := by
  classical
  have h1 : ∀ (k : ℕ) (P : (Fin k → Bool) → Prop),
      prob p k P = expect p k (fun ω => if P ω then 1 else 0) := by
    intro k P; unfold prob expect; refine Finset.sum_congr rfl fun ω _ => by
      by_cases h : P ω <;> simp [h]
  rw [h1, h1]
  exact expect_castLE hmn (fun ω => if E ω then 1 else 0)

/-- Probability that all indices in a finite set `S : Finset (Fin n)` are `true`. -/
lemma prob_subset_eq {p : ℕ → ℝ} (n : ℕ) (S : Finset (Fin n)) :
    prob p n (fun ω => ∀ i ∈ S, ω i = true) = ∏ i ∈ S, p i.val := by
  classical
  unfold prob prodWt
  have hterm : ∀ ω : Fin n → Bool,
      (if ∀ i ∈ S, ω i = true then ∏ i : Fin n, bernWt (p i.val) (ω i) else 0) =
      ∏ i : Fin n, (if i ∈ S then (if ω i = true then p i.val else 0) else bernWt (p i.val) (ω i)) := by
    intro ω
    by_cases h : ∀ i ∈ S, ω i = true
    · rw [if_pos h]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp [hi, h i hi, bernWt]
      · simp [hi]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i, hi, hne⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_pos hi, if_neg hne])
  trans (∑ ω : Fin n → Bool, ∏ i : Fin n,
      (if i ∈ S then (if ω i = true then p i.val else 0) else bernWt (p i.val) (ω i)))
  · refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only
    convert hterm ω
  · rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
      if i ∈ S then (if b = true then p i.val else 0) else bernWt (p i.val) b)]
    have hfac : ∀ i : Fin n,
        (∑ b : Bool, if i ∈ S then (if b = true then p i.val else 0) else bernWt (p i.val) b) =
        if i ∈ S then p i.val else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, bernWt]
    simp_rw [hfac]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext i; simp

/-! ### Harris / FKG inequality for antitone functions on `Fin n → Bool` -/

lemma harris_antitone {p : ℕ → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    ∀ (n : ℕ) (f g : (Fin n → Bool) → ℝ),
      (∀ ω₁ ω₂, (∀ i, ω₁ i ≤ ω₂ i) → f ω₂ ≤ f ω₁) →
      (∀ ω₁ ω₂, (∀ i, ω₁ i ≤ ω₂ i) → g ω₂ ≤ g ω₁) →
      expect p n f * expect p n g ≤ expect p n (fun ω => f ω * g ω) := by
  intro n
  induction n with
  | zero =>
    intro f g _ _
    have huniq : ∀ ω : Fin 0 → Bool, ω = Fin.elim0 := fun ω => funext fun i => Fin.elim0 i
    unfold expect prodWt
    simp [Finset.univ_unique]
  | succ k ih =>
    intro f g hf hg
    let e : (Fin (k + 1) → Bool) ≃ ((Fin k → Bool) × Bool) :=
      { toFun := fun ω => (fun i => ω i.castSucc, ω (Fin.last k))
        invFun := fun pair i => if hi : i.val < k then pair.1 ⟨i.val, hi⟩ else pair.2
        left_inv := fun ω => by
          ext i; by_cases hi : i.val < k
          · simp [hi, Fin.castSucc]
          · have hlast : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            simp [hlast]
        right_inv := fun ⟨ω, b⟩ => by
          ext i
          · simp [Fin.castSucc, i.isLt]
          · simp [Fin.last] }
    let f0 : (Fin k → Bool) → ℝ := fun ω => f (e.symm (ω, false))
    let f1 : (Fin k → Bool) → ℝ := fun ω => f (e.symm (ω, true))
    let g0 : (Fin k → Bool) → ℝ := fun ω => g (e.symm (ω, false))
    let g1 : (Fin k → Bool) → ℝ := fun ω => g (e.symm (ω, true))
    have hsplit : ∀ h : (Fin (k + 1) → Bool) → ℝ,
        expect p (k + 1) h =
          (1 - p k) * expect p k (fun ω => h (e.symm (ω, false))) +
          p k * expect p k (fun ω => h (e.symm (ω, true))) := by
      intro h
      unfold expect prodWt
      rw [Fintype.sum_equiv e _ (fun pair =>
        (∏ i : Fin k, bernWt (p i.val) (pair.1 i)) * bernWt (p k) pair.2 * h (e.symm pair)) (by
        intro ω
        have heq : e.symm (e ω) = ω := e.symm_apply_apply ω
        rw [heq]
        dsimp only [e]
        rw [Fin.prod_univ_castSucc]
        simp [Fin.last, mul_assoc])]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Finset.sum_add_distrib]
      have h1 : (∑ ω : Fin k → Bool, (∏ i : Fin k, bernWt (p i.val) (ω i)) * bernWt (p k) true * h (e.symm (ω, true))) =
          p k * ∑ ω : Fin k → Bool, (∏ i : Fin k, bernWt (p i.val) (ω i)) * h (e.symm (ω, true)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by simp [bernWt]; ring
      have h0 : (∑ ω : Fin k → Bool, (∏ i : Fin k, bernWt (p i.val) (ω i)) * bernWt (p k) false * h (e.symm (ω, false))) =
          (1 - p k) * ∑ ω : Fin k → Bool, (∏ i : Fin k, bernWt (p i.val) (ω i)) * h (e.symm (ω, false)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by simp [bernWt]; ring
      linarith
    have hanti : ∀ (h : (Fin (k + 1) → Bool) → ℝ)
        (hh : ∀ ω₁ ω₂, (∀ i, ω₁ i ≤ ω₂ i) → h ω₂ ≤ h ω₁) (b : Bool),
        ∀ ω₁ ω₂ : Fin k → Bool, (∀ i, ω₁ i ≤ ω₂ i) →
          h (e.symm (ω₂, b)) ≤ h (e.symm (ω₁, b)) := by
      intro h hh b ω₁ ω₂ hle
      refine hh _ _ fun i => ?_
      dsimp only [e, Equiv.coe_fn_symm_mk]
      split_ifs with hi
      · exact hle ⟨i.val, hi⟩
      · exact le_rfl
    have hmono_b : ∀ (h : (Fin (k + 1) → Bool) → ℝ)
        (hh : ∀ ω₁ ω₂, (∀ i, ω₁ i ≤ ω₂ i) → h ω₂ ≤ h ω₁) (ω : Fin k → Bool),
        h (e.symm (ω, true)) ≤ h (e.symm (ω, false)) := by
      intro h hh ω
      refine hh _ _ fun i => ?_
      dsimp only [e, Equiv.coe_fn_symm_mk]
      split_ifs <;> simp
    have hE0 : expect p k f0 * expect p k g0 ≤ expect p k (fun ω => f0 ω * g0 ω) :=
      ih f0 g0 (hanti f hf false) (hanti g hg false)
    have hE1 : expect p k f1 * expect p k g1 ≤ expect p k (fun ω => f1 ω * g1 ω) :=
      ih f1 g1 (hanti f hf true) (hanti g hg true)
    have hf_le : expect p k f1 ≤ expect p k f0 := by
      unfold expect
      refine Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hmono_b f hf ω) (prodWt_nonneg hp k ω)
    have hg_le : expect p k g1 ≤ expect p k g0 := by
      unfold expect
      refine Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hmono_b g hg ω) (prodWt_nonneg hp k ω)
    rw [hsplit (fun ω => f ω * g ω), hsplit f, hsplit g]
    have hp0 : 0 ≤ p k := (hp k).1
    have hp1 : 0 ≤ 1 - p k := by linarith [(hp k).2]
    have hcheb : 0 ≤ p k * (1 - p k) * ((expect p k f0 - expect p k f1) *
        (expect p k g0 - expect p k g1)) := by
      have hprod : 0 ≤ (expect p k f0 - expect p k f1) * (expect p k g0 - expect p k g1) :=
        mul_nonneg (by linarith) (by linarith)
      exact mul_nonneg (mul_nonneg hp0 hp1) hprod
    have hcomb : (1 - p k) * (expect p k f0 * expect p k g0) +
        p k * (expect p k f1 * expect p k g1) ≤
        (1 - p k) * expect p k (fun ω => f0 ω * g0 ω) +
        p k * expect p k (fun ω => f1 ω * g1 ω) := by
      linarith [mul_le_mul_of_nonneg_left hE0 hp1, mul_le_mul_of_nonneg_left hE1 hp0]
    have halg : ((1 - p k) * expect p k f0 + p k * expect p k f1) *
        ((1 - p k) * expect p k g0 + p k * expect p k g1) +
        p k * (1 - p k) * ((expect p k f0 - expect p k f1) * (expect p k g0 - expect p k g1)) =
        (1 - p k) * (expect p k f0 * expect p k g0) + p k * (expect p k f1 * expect p k g1) := by
      ring
    linarith

/-! ### Extended Janson lower-tail inequality -/

set_option maxHeartbeats 800000 in
/-- Extended Janson lower-tail bound: if `Δ ≤ μ / 4`, then `P(X ≤ μ / 4) ≤ exp(-(3/32) * μ)`. -/
lemma janson_lower_tail {p : ℕ → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (n : ℕ)
    (𝒮 : Finset (Finset (Fin n)))
    (hΔ : (∑ S ∈ 𝒮, ∑ T ∈ 𝒮.filter (fun T => T ≠ S ∧ ¬ Disjoint S T),
            ∏ i ∈ S ∪ T, p i.val) ≤
          (∑ S ∈ 𝒮, ∏ i ∈ S, p i.val) / 4) :
    let μ : ℝ := ∑ S ∈ 𝒮, ∏ i ∈ S, p i.val
    let X : (Fin n → Bool) → ℝ := fun ω =>
      ∑ S ∈ 𝒮, if ∀ i ∈ S, ω i = true then (1 : ℝ) else 0
    prob p n (fun ω => X ω ≤ μ / 4) ≤ Real.exp (-(3 : ℝ) / 32 * μ) := by
  classical
  intro μ X
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun i _ => (hp i.val).1
  -- Define M(t) = E[exp(-t * X)] and g(t) = log M(t)
  let M : ℝ → ℝ := fun t => expect p n (fun ω => Real.exp (-t * X ω))
  have hM_pos : ∀ t : ℝ, 0 < M t := by
    intro t
    have hex : ∃ ω : Fin n → Bool, 0 < prodWt p n ω := by
      by_contra hall
      push Not at hall
      have h0 : ∑ ω : Fin n → Bool, prodWt p n ω ≤ 0 := Finset.sum_nonpos fun ω _ => hall ω
      linarith [sum_prodWt p n]
    obtain ⟨ω₀, hω₀⟩ := hex
    unfold M expect
    have hle : prodWt p n ω₀ * Real.exp (-t * X ω₀) ≤
        ∑ ω : Fin n → Bool, prodWt p n ω * Real.exp (-t * X ω) :=
      Finset.single_le_sum (f := fun ω => prodWt p n ω * Real.exp (-t * X ω))
        (fun ω _ => mul_nonneg (prodWt_nonneg hp n ω) (Real.exp_nonneg _)) (Finset.mem_univ ω₀)
    exact lt_of_lt_of_le (mul_pos hω₀ (Real.exp_pos _)) hle
  have hM0 : M 0 = 1 := by
    unfold M expect; simp [sum_prodWt]
  have hM_deriv : ∀ t : ℝ, HasDerivAt M (-expect p n (fun ω => X ω * Real.exp (-t * X ω))) t := by
    intro t
    unfold M expect
    have hterm : ∀ ω ∈ (Finset.univ : Finset (Fin n → Bool)),
        HasDerivAt (fun s : ℝ => prodWt p n ω * Real.exp (-s * X ω))
          (prodWt p n ω * (-(X ω * Real.exp (-t * X ω)))) t := by
      intro ω _
      have h1 : HasDerivAt (fun s : ℝ => -s * X ω) (-X ω) t := by
        simpa using ((hasDerivAt_id t).neg).mul_const (X ω)
      have h2 := h1.exp.const_mul (prodWt p n ω)
      convert h2 using 1; ring
    have hsum := HasDerivAt.fun_sum hterm
    convert hsum using 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω _ => by ring
  -- Key per-set inequality for t ≥ 0:
  -- E[Y_S * exp(-t * X)] ≥ P(S ⊆ A) * exp(-t) * (1 - t * E[X_dep | S ⊆ A]) * M(t)
  -- Equivalently: P(S) * exp(-t) * M(t) - t * exp(-t) * (∑_{T ~ S} P(S ∪ T)) * M(t) ≤ E[Y_S * exp(-t * X)]
  have hper_set : ∀ (t : ℝ), 0 ≤ t → ∀ S ∈ 𝒮,
      ((∏ i ∈ S, p i.val) - t * ∑ T ∈ 𝒮.filter (fun T => T ≠ S ∧ ¬ Disjoint S T),
          ∏ i ∈ S ∪ T, p i.val) * Real.exp (-t) * M t ≤
        expect p n (fun ω => (if ∀ i ∈ S, ω i = true then (1 : ℝ) else 0) * Real.exp (-t * X ω)) := by
    intro t ht S hS
    -- Fix coordinates in S to true: define modified probability p' with p'(i) = 1 for i ∈ S
    let p' : ℕ → ℝ := fun x => if hx : x < n then (if (⟨x, hx⟩ : Fin n) ∈ S then 1 else p x) else p x
    have hp' : ∀ x, 0 ≤ p' x ∧ p' x ≤ 1 := by
      intro x; dsimp only [p']; split_ifs <;> [exact ⟨by norm_num, le_rfl⟩; exact hp x; exact hp x]
    -- Product weight relation: for ω with S ⊆ ω, prodWt p n ω = (∏ i ∈ S, p i) * prodWt p' n ω;
    -- for ω with ¬(S ⊆ ω), prodWt p' n ω = 0!
    have hwt_rel : ∀ ω : Fin n → Bool,
        (if ∀ i ∈ S, ω i = true then prodWt p n ω else 0) =
          (∏ i ∈ S, p i.val) * prodWt p' n ω := by
      intro ω
      unfold prodWt
      by_cases hω : ∀ i ∈ S, ω i = true
      · rw [if_pos hω]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
        have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ S), bernWt (p i.val) (ω i)) =
            ∏ i ∈ S, p i.val := by
          have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
          rw [hfilt]
          refine Finset.prod_congr rfl fun i hi => by simp [bernWt, hω i hi]
        have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S), bernWt (p i.val) (ω i)) =
            ∏ i : Fin n, bernWt (p' i.val) (ω i) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
          have hS1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∈ S), bernWt (p' i.val) (ω i)) = 1 := by
            refine Finset.prod_eq_one fun i hi => ?_
            have hiS : i ∈ S := (Finset.mem_filter.mp hi).2
            simp [p', i.isLt, hiS, hω i hiS, bernWt]
          rw [hS1, one_mul]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hiS : i ∉ S := (Finset.mem_filter.mp hi).2
          simp [p', i.isLt, hiS]
        rw [h1, h2]
      · rw [if_neg hω]
        push Not at hω
        obtain ⟨i, hiS, hne⟩ := hω
        have h0 : (∏ j : Fin n, bernWt (p' j.val) (ω j)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          have hfalse : ω i = false := Bool.eq_false_iff.mpr hne
          simp [p', i.isLt, hiS, hfalse, bernWt]
        rw [h0, mul_zero]
    -- Split X = Y_S + Xdep + Xind
    let 𝒮dep := 𝒮.filter (fun T => T ≠ S ∧ ¬ Disjoint S T)
    let 𝒮ind := 𝒮.filter (fun T => T ≠ S ∧ Disjoint S T)
    let Xdep : (Fin n → Bool) → ℝ := fun ω =>
      ∑ T ∈ 𝒮dep, if ∀ i ∈ T, ω i = true then (1 : ℝ) else 0
    let Xind : (Fin n → Bool) → ℝ := fun ω =>
      ∑ T ∈ 𝒮ind, if ∀ i ∈ T, ω i = true then (1 : ℝ) else 0
    have hX_split : ∀ ω : Fin n → Bool, (∀ i ∈ S, ω i = true) →
        X ω = 1 + Xdep ω + Xind ω := by
      intro ω hω
      dsimp only [X, Xdep, Xind, 𝒮dep, 𝒮ind]
      have hdisj1 : Disjoint 𝒮dep 𝒮ind := by
        rw [Finset.disjoint_left]
        intro T h1 h2
        exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
      have hpart : 𝒮 = insert S (𝒮dep ∪ 𝒮ind) := by
        ext T
        simp only [Finset.mem_insert, Finset.mem_union, 𝒮dep, 𝒮ind, Finset.mem_filter]
        by_cases hTS : T = S
        · subst hTS; simp [hS]
        · by_cases hD : Disjoint S T <;> simp [hTS, hD]
      have hSnot : S ∉ 𝒮dep ∪ 𝒮ind := by
        simp [𝒮dep, 𝒮ind]
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert hSnot, Finset.sum_union hdisj1, if_pos hω]
      ring
    -- Rewrite expectation of Y_S * exp(-t * X) in terms of expect p' n
    have hE_eq : expect p n (fun ω =>
        (if ∀ i ∈ S, ω i = true then (1 : ℝ) else 0) * Real.exp (-t * X ω)) =
        (∏ i ∈ S, p i.val) * Real.exp (-t) *
          expect p' n (fun ω => Real.exp (-t * Xdep ω) * Real.exp (-t * Xind ω)) := by
      unfold expect
      have hterm : ∀ ω : Fin n → Bool,
          prodWt p n ω * ((if ∀ i ∈ S, ω i = true then (1 : ℝ) else 0) * Real.exp (-t * X ω)) =
          (∏ i ∈ S, p i.val) * Real.exp (-t) *
            (prodWt p' n ω * (Real.exp (-t * Xdep ω) * Real.exp (-t * Xind ω))) := by
        intro ω
        by_cases hω : ∀ i ∈ S, ω i = true
        · have hwr := hwt_rel ω
          rw [if_pos hω] at hwr ⊢
          rw [hX_split ω hω, hwr]
          have hexp : Real.exp (-t * (1 + Xdep ω + Xind ω)) =
              Real.exp (-t) * (Real.exp (-t * Xdep ω) * Real.exp (-t * Xind ω)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
        · have hwr := hwt_rel ω
          rw [if_neg hω] at hwr ⊢
          have h0 : (∏ i ∈ S, p i.val) * prodWt p' n ω = 0 := hwr.symm
          calc
            prodWt p n ω * (0 * Real.exp (-t * X ω)) = 0 := by ring
            _ = (∏ i ∈ S, p i.val) * prodWt p' n ω *
                  (Real.exp (-t) * (Real.exp (-t * Xdep ω) * Real.exp (-t * Xind ω))) := by
                rw [h0, zero_mul]
            _ = _ := by ring
      simp_rw [hterm, ← Finset.mul_sum]
    -- Apply Harris/FKG inequality under p' to antitone functions exp(-t * Xdep) and exp(-t * Xind)
    have hanti_dep : ∀ ω₁ ω₂ : Fin n → Bool, (∀ i, ω₁ i ≤ ω₂ i) →
        Real.exp (-t * Xdep ω₂) ≤ Real.exp (-t * Xdep ω₁) := by
      intro ω₁ ω₂ hle
      refine Real.exp_le_exp.mpr ?_
      have hXle : Xdep ω₁ ≤ Xdep ω₂ := by
        refine Finset.sum_le_sum fun T _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (fun i hi => by
            have := hle i; rw [h1 i hi] at this; exact Bool.eq_true_of_true_le this) h2
        · norm_num
        · exact le_rfl
      nlinarith
    have hanti_ind : ∀ ω₁ ω₂ : Fin n → Bool, (∀ i, ω₁ i ≤ ω₂ i) →
        Real.exp (-t * Xind ω₂) ≤ Real.exp (-t * Xind ω₁) := by
      intro ω₁ ω₂ hle
      refine Real.exp_le_exp.mpr ?_
      have hXle : Xind ω₁ ≤ Xind ω₂ := by
        refine Finset.sum_le_sum fun T _ => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (fun i hi => by
            have := hle i; rw [h1 i hi] at this; exact Bool.eq_true_of_true_le this) h2
        · norm_num
        · exact le_rfl
      nlinarith
    have hfkg := harris_antitone hp' n _ _ hanti_dep hanti_ind
    -- Show expect p' n (exp(-t * Xind)) = expect p n (exp(-t * Xind)) ≥ M t
    have hind_eq : expect p' n (fun ω => Real.exp (-t * Xind ω)) =
        expect p n (fun ω => Real.exp (-t * Xind ω)) := by
      -- Since Xind only depends on coordinates outside S, both expectations equal the marginal on Sᶜ
      let Sc := (Finset.univ : Finset (Fin n)).filter (fun i => i ∉ S)
      have hXind_dep : ∀ ω₁ ω₂ : Fin n → Bool, (∀ i, i ∉ S → ω₁ i = ω₂ i) →
          Xind ω₁ = Xind ω₂ := by
        intro ω₁ ω₂ heq
        refine Finset.sum_congr rfl fun T hT => ?_
        have hdis : Disjoint S T := (Finset.mem_filter.mp hT).2.2
        have hiff : (∀ i ∈ T, ω₁ i = true) ↔ (∀ i ∈ T, ω₂ i = true) := by
          refine forall₂_congr fun i hi => ?_
          have hiS : i ∉ S := Finset.disjoint_right.mp hdis hi
          rw [heq i hiS]
        simp [hiff]
      let splitE : (Fin n → Bool) ≃ (({i : Fin n // i ∈ S} → Bool) × ({i : Fin n // i ∉ S} → Bool)) :=
        { toFun := fun ω => (fun i => ω i.1, fun i => ω i.1)
          invFun := fun pair i => if hi : i ∈ S then pair.1 ⟨i, hi⟩ else pair.2 ⟨i, hi⟩
          left_inv := fun ω => by ext i; dsimp only; split_ifs <;> rfl
          right_inv := fun ⟨a, b⟩ => by ext ⟨i, hi⟩ <;> simp [hi] }
      have hcalc : ∀ q : ℕ → ℝ, (∀ i : Fin n, i ∉ S → q i.val = p i.val) →
          expect q n (fun ω => Real.exp (-t * Xind ω)) =
            ∑ b : {i : Fin n // i ∉ S} → Bool,
              (∏ i : {i : Fin n // i ∉ S}, bernWt (p i.1.val) (b i)) *
                Real.exp (-t * Xind (splitE.symm (fun _ => false, b))) := by
        intro q hq
        unfold expect prodWt
        rw [Fintype.sum_equiv splitE _
          (fun pair =>
            (∏ i : {i : Fin n // i ∈ S}, bernWt (q i.1.val) (pair.1 i)) *
            (∏ i : {i : Fin n // i ∉ S}, bernWt (p i.1.val) (pair.2 i)) *
              Real.exp (-t * Xind (splitE.symm (fun _ => false, pair.2)))) (by
          intro ω
          dsimp only [splitE]
          have hXeq : Xind ω = Xind (splitE.symm (fun _ => false, fun i => ω i.1)) := by
            refine hXind_dep _ _ fun i hi => ?_
            simp [splitE, hi]
          rw [hXeq, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
          congr 1
          congr 1
          · exact Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              (fun _ _ => rfl)
          · exact Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              (fun i hi => congrArg (fun x => bernWt x (ω i)) (hq i (Finset.mem_filter.mp hi).2)))]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hpull : (∑ a : {i : Fin n // i ∈ S} → Bool,
            (∏ i : {i : Fin n // i ∈ S}, bernWt (q i.1.val) (a i)) *
            (∏ i : {i : Fin n // i ∉ S}, bernWt (p i.1.val) (b i)) *
              Real.exp (-t * Xind (splitE.symm (fun _ => false, b)))) =
            (∑ a : {i : Fin n // i ∈ S} → Bool,
              ∏ i : {i : Fin n // i ∈ S}, bernWt (q i.1.val) (a i)) *
            ((∏ i : {i : Fin n // i ∉ S}, bernWt (p i.1.val) (b i)) *
              Real.exp (-t * Xind (splitE.symm (fun _ => false, b)))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hpull]
        have hsum1 : (∑ a : {i : Fin n // i ∈ S} → Bool,
            ∏ i : {i : Fin n // i ∈ S}, bernWt (q i.1.val) (a i)) = 1 := by
          rw [← Fintype.prod_sum (fun (i : {i : Fin n // i ∈ S}) (x : Bool) => bernWt (q i.1.val) x)]
          simp [bernWt]
        rw [hsum1, one_mul]
      rw [hcalc p' (fun i hi => by simp [p', i.isLt, hi]), hcalc p (fun _ _ => rfl)]
    have hind_ge_M : M t ≤ expect p' n (fun ω => Real.exp (-t * Xind ω)) := by
      rw [hind_eq]
      unfold M expect
      refine Finset.sum_le_sum fun ω _ => ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (prodWt_nonneg hp n ω)
      have hXle : Xind ω ≤ X ω := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro T _ _; split_ifs <;> norm_num
      nlinarith
    -- Lower bound expect p' n (exp(-t * Xdep)) ≥ 1 - t * expect p' n Xdep
    have hdep_ge : 1 - t * expect p' n Xdep ≤ expect p' n (fun ω => Real.exp (-t * Xdep ω)) := by
      have h1 : expect p' n (fun ω => 1 - t * Xdep ω) ≤ expect p' n (fun ω => Real.exp (-t * Xdep ω)) := by
        unfold expect
        refine Finset.sum_le_sum fun ω _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (prodWt_nonneg hp' n ω)
        have h := Real.add_one_le_exp (-t * Xdep ω)
        linarith
      have hlin : expect p' n (fun ω => 1 - t * Xdep ω) = 1 - t * expect p' n Xdep := by
        unfold expect
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_prodWt]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => by ring
      linarith
    -- Compute (∏ i ∈ S, p i) * expect p' n Xdep = ∑ T ∈ 𝒮dep, ∏ i ∈ S ∪ T, p i
    have hdep_prod : (∏ i ∈ S, p i.val) * expect p' n Xdep =
        ∑ T ∈ 𝒮dep, ∏ i ∈ S ∪ T, p i.val := by
      unfold expect Xdep
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hprob_ST : (∏ i ∈ S, p i.val) *
          (∑ ω : Fin n → Bool, prodWt p' n ω * if ∀ i ∈ T, ω i = true then (1 : ℝ) else 0) =
          prob p n (fun ω => ∀ i ∈ S ∪ T, ω i = true) := by
        rw [Finset.mul_sum]
        unfold prob
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hwr := hwt_rel ω
        by_cases hSω : ∀ i ∈ S, ω i = true
        · rw [if_pos hSω] at hwr
          by_cases hTω : ∀ i ∈ T, ω i = true
          · have hST : ∀ i ∈ S ∪ T, ω i = true := by
              intro i hi; rcases Finset.mem_union.mp hi with h1 | h2
              · exact hSω i h1
              · exact hTω i h2
            rw [if_pos hTω, if_pos hST, mul_one, ← hwr]
          · have hST : ¬ ∀ i ∈ S ∪ T, ω i = true := fun h =>
              hTω fun i hi => h i (Finset.mem_union_right S hi)
            rw [if_neg hTω, if_neg hST, mul_zero, mul_zero]
        · rw [if_neg hSω] at hwr
          have hST : ¬ ∀ i ∈ S ∪ T, ω i = true := fun h =>
            hSω fun i hi => h i (Finset.mem_union_left T hi)
          rw [if_neg hST]
          have h0 : (∏ i ∈ S, p i.val) * prodWt p' n ω = 0 := hwr.symm
          calc
            (∏ i ∈ S, p i.val) * (prodWt p' n ω * if ∀ i ∈ T, ω i = true then (1 : ℝ) else 0)
                = ((∏ i ∈ S, p i.val) * prodWt p' n ω) *
                    (if ∀ i ∈ T, ω i = true then (1 : ℝ) else 0) := by ring
            _ = 0 := by rw [h0, zero_mul]
      rw [← Finset.mul_sum, hprob_ST, prob_subset_eq]
    -- Combine hE_eq, hfkg, hind_ge_M, hdep_ge, hdep_prod
    rw [hE_eq]
    have hP_nn : 0 ≤ ∏ i ∈ S, p i.val := Finset.prod_nonneg fun i _ => (hp i.val).1
    have hEdep_nn : 0 ≤ expect p' n (fun ω => Real.exp (-t * Xdep ω)) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (prodWt_nonneg hp' n ω) (Real.exp_nonneg _)
    have hstep1 : (1 - t * expect p' n Xdep) * M t ≤
        expect p' n (fun ω => Real.exp (-t * Xdep ω)) *
          expect p' n (fun ω => Real.exp (-t * Xind ω)) := by
      have h1 : (1 - t * expect p' n Xdep) * M t ≤
          expect p' n (fun ω => Real.exp (-t * Xdep ω)) * M t :=
        mul_le_mul_of_nonneg_right hdep_ge (hM_pos t).le
      have h2 : expect p' n (fun ω => Real.exp (-t * Xdep ω)) * M t ≤
          expect p' n (fun ω => Real.exp (-t * Xdep ω)) *
            expect p' n (fun ω => Real.exp (-t * Xind ω)) :=
        mul_le_mul_of_nonneg_left hind_ge_M hEdep_nn
      exact h1.trans h2
    have hstep2 : (∏ i ∈ S, p i.val) * Real.exp (-t) * ((1 - t * expect p' n Xdep) * M t) ≤
        (∏ i ∈ S, p i.val) * Real.exp (-t) *
          expect p' n (fun ω => Real.exp (-t * Xdep ω) * Real.exp (-t * Xind ω)) :=
      mul_le_mul_of_nonneg_left (hstep1.trans hfkg) (mul_nonneg hP_nn (Real.exp_nonneg _))
    have hrewrite : ((∏ i ∈ S, p i.val) - t * ∑ T ∈ 𝒮dep, ∏ i ∈ S ∪ T, p i.val) *
        Real.exp (-t) * M t =
        (∏ i ∈ S, p i.val) * Real.exp (-t) * ((1 - t * expect p' n Xdep) * M t) := by
      rw [← hdep_prod]; ring
    linarith
  -- Sum hper_set over S ∈ 𝒮 to get derivative bound on g(t) = log (M t) for t ∈ [0, 1/2]
  have hg_deriv_bound : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      deriv (fun s => Real.log (M s)) t ≤ -(7 : ℝ) / 16 * μ := by
    intro t ht
    have hdg : HasDerivAt (fun s => Real.log (M s))
        ((-expect p n (fun ω => X ω * Real.exp (-t * X ω))) / M t) t :=
      (hM_deriv t).log (hM_pos t).ne'
    rw [hdg.deriv]
    have hsum_per : (μ - t * (∑ S ∈ 𝒮, ∑ T ∈ 𝒮.filter (fun T => T ≠ S ∧ ¬ Disjoint S T),
        ∏ i ∈ S ∪ T, p i.val)) * Real.exp (-t) * M t ≤
        expect p n (fun ω => X ω * Real.exp (-t * X ω)) := by
      have h1 := Finset.sum_le_sum fun S hS => hper_set t ht.1 S hS
      have hlhs : (∑ S ∈ 𝒮, ((∏ i ∈ S, p i.val) -
            t * ∑ T ∈ 𝒮.filter (fun T => T ≠ S ∧ ¬ Disjoint S T), ∏ i ∈ S ∪ T, p i.val) *
            Real.exp (-t) * M t) =
          (μ - t * (∑ S ∈ 𝒮, ∑ T ∈ 𝒮.filter (fun T => T ≠ S ∧ ¬ Disjoint S T),
            ∏ i ∈ S ∪ T, p i.val)) * Real.exp (-t) * M t := by
        dsimp only [μ]
        simp_rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hrhs : (∑ S ∈ 𝒮, expect p n (fun ω =>
            (if ∀ i ∈ S, ω i = true then (1 : ℝ) else 0) * Real.exp (-t * X ω))) =
          expect p n (fun ω => X ω * Real.exp (-t * X ω)) := by
        unfold expect X
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul]
      linarith
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-t) := by
      have h1 : Real.exp (-t) ≥ 1 - t := by linarith [Real.add_one_le_exp (-t)]
      linarith [ht.2]
    have hΔ_part : (7 : ℝ) / 8 * μ ≤
        μ - t * (∑ S ∈ 𝒮, ∑ T ∈ 𝒮.filter (fun T => T ≠ S ∧ ¬ Disjoint S T),
          ∏ i ∈ S ∪ T, p i.val) := by
      have hΔ_nn : 0 ≤ ∑ S ∈ 𝒮, ∑ T ∈ 𝒮.filter (fun T => T ≠ S ∧ ¬ Disjoint S T),
          ∏ i ∈ S ∪ T, p i.val :=
        Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun T _ =>
          Finset.prod_nonneg fun i _ => (hp i.val).1
      have htΔ : t * (∑ S ∈ 𝒮, ∑ T ∈ 𝒮.filter (fun T => T ≠ S ∧ ¬ Disjoint S T),
          ∏ i ∈ S ∪ T, p i.val) ≤ (1 / 2) * (μ / 4) :=
        mul_le_mul ht.2 hΔ hΔ_nn (by norm_num)
      linarith
    have hprod_ge : ((7 : ℝ) / 16 * μ) * M t ≤
        expect p n (fun ω => X ω * Real.exp (-t * X ω)) := by
      have h1 : (7 : ℝ) / 16 * μ ≤
          (μ - t * (∑ S ∈ 𝒮, ∑ T ∈ 𝒮.filter (fun T => T ≠ S ∧ ¬ Disjoint S T),
            ∏ i ∈ S ∪ T, p i.val)) * Real.exp (-t) := by
        calc
          (7 : ℝ) / 16 * μ = ((7 : ℝ) / 8 * μ) * (1 / 2) := by ring
          _ ≤ (μ - t * (∑ S ∈ 𝒮, ∑ T ∈ 𝒮.filter (fun T => T ≠ S ∧ ¬ Disjoint S T),
                ∏ i ∈ S ∪ T, p i.val)) * Real.exp (-t) :=
            mul_le_mul hΔ_part hexp_ge (by norm_num) (by linarith)
      exact (mul_le_mul_of_nonneg_right h1 (hM_pos t).le).trans hsum_per
    rw [div_le_iff₀ (hM_pos t)]
    linarith
  -- Apply MVT to g(t) = log (M t) on [0, 1/2]
  have hM_half : M (1 / 2) ≤ Real.exp (-(7 : ℝ) / 32 * μ) := by
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), DifferentiableAt ℝ (fun s => Real.log (M s)) t :=
      fun t _ => ((hM_deriv t).log (hM_pos t).ne').differentiableAt
    have hcont : ContinuousOn (fun s => Real.log (M s)) (Set.Icc 0 (1 / 2)) :=
      fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
    have hdiff_open : DifferentiableOn ℝ (fun s => Real.log (M s)) (Set.Ioo 0 (1 / 2)) :=
      fun t ht => (hdiff t (Set.Ioo_subset_Icc_self ht)).differentiableWithinAt
    obtain ⟨c, hc, hderiv_eq⟩ := exists_deriv_eq_slope (fun s => Real.log (M s))
      (by norm_num : (0 : ℝ) < 1 / 2) hcont hdiff_open
    have hbd := hg_deriv_bound c (Set.Ioo_subset_Icc_self hc)
    rw [hderiv_eq, hM0, Real.log_one, sub_zero, sub_zero] at hbd
    have hlog_le : Real.log (M (1 / 2)) ≤ -(7 : ℝ) / 32 * μ := by
      have : Real.log (M (1 / 2)) / (1 / 2) = 2 * Real.log (M (1 / 2)) := by ring
      linarith
    calc
      M (1 / 2) = Real.exp (Real.log (M (1 / 2))) := (Real.exp_log (hM_pos _)).symm
      _ ≤ Real.exp (-(7 : ℝ) / 32 * μ) := Real.exp_le_exp.mpr hlog_le
  -- Markov inequality on {X ≤ μ / 4}
  have hmarkov : prob p n (fun ω => X ω ≤ μ / 4) * Real.exp (-(1 : ℝ) / 8 * μ) ≤ M (1 / 2) := by
    unfold prob M expect
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with hle
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (prodWt_nonneg hp n ω)
      linarith
    · rw [zero_mul]
      exact mul_nonneg (prodWt_nonneg hp n ω) (Real.exp_nonneg _)
  have h1 : prob p n (fun ω => X ω ≤ μ / 4) * Real.exp (-(1 : ℝ) / 8 * μ) ≤
      Real.exp (-(7 : ℝ) / 32 * μ) := hmarkov.trans hM_half
  rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h1
  convert h1 using 2
  ring

/-! ### Erdős–Tetali Disjoint-Subfamily Upper-Tail Lemma -/

/-- `hasDisjointSets 𝒮 t ω` means there exist `t` pairwise disjoint sets in `𝒮` all contained in `ω`. -/
def hasDisjointSets {n : ℕ} (𝒮 : Finset (Finset (Fin n))) (t : ℕ) (ω : Fin n → Bool) : Prop :=
  ∃ F : Fin t → Finset (Fin n),
    (∀ a, F a ∈ 𝒮) ∧
    (∀ a, ∀ i ∈ F a, ω i = true) ∧
    (∀ a b, a ≠ b → Disjoint (F a) (F b))

/-- Disjointness upper-tail inequality: `P(hasDisjointSets 𝒮 t) ≤ (∑ S ∈ 𝒮, P(S ⊆ ω))^t / t!`. -/
lemma prob_hasDisjointSets_le {p : ℕ → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (n : ℕ)
    (𝒮 : Finset (Finset (Fin n))) (t : ℕ) (hnonempty : ∀ S ∈ 𝒮, S.Nonempty) :
    prob p n (hasDisjointSets 𝒮 t) ≤
      (∑ S ∈ 𝒮, ∏ i ∈ S, p i.val) ^ t / (Nat.factorial t : ℝ) := by
  classical
  let 𝒟 : Finset (Fin t → Finset (Fin n)) :=
    Finset.univ.filter (fun F : Fin t → Finset (Fin n) =>
      (∀ a, F a ∈ 𝒮) ∧ (∀ a b, a ≠ b → Disjoint (F a) (F b)))
  -- If ω satisfies hasDisjointSets 𝒮 t, there are at least t! ordered tuples F ∈ 𝒟 present in ω
  have hcount : ∀ ω : Fin n → Bool, hasDisjointSets 𝒮 t ω →
      (Nat.factorial t : ℝ) ≤
        ∑ F ∈ 𝒟, if ∀ a, ∀ i ∈ F a, ω i = true then (1 : ℝ) else 0 := by
    intro ω ⟨F0, hF0_mem, hF0_true, hF0_disj⟩
    have hF0_inj : Function.Injective F0 := by
      intro a b hab
      by_contra hne
      have hd := hF0_disj a b hne
      rw [hab] at hd
      obtain ⟨x, hx⟩ := hnonempty (F0 b) (hF0_mem b)
      exact Finset.disjoint_left.mp hd hx hx
    let imgs : Finset (Fin t → Finset (Fin n)) :=
      Finset.univ.image (fun σ : Equiv.Perm (Fin t) => F0 ∘ σ)
    have himgs_sub : imgs ⊆ 𝒟.filter (fun F => ∀ a, ∀ i ∈ F a, ω i = true) := by
      intro F hF
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hF
      simp only [𝒟, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨fun a => hF0_mem (σ a), fun a b hab => hF0_disj (σ a) (σ b) (σ.injective.ne hab)⟩,
        fun a i hi => hF0_true (σ a) i hi⟩
    have himgs_card : imgs.card = Nat.factorial t := by
      rw [Finset.card_image_of_injective _ (fun σ₁ σ₂ h => by
        ext a
        exact congrArg Fin.val (hF0_inj (congrFun h a)))]
      simp [Fintype.card_perm]
    have hle : imgs.card ≤ (𝒟.filter (fun F => ∀ a, ∀ i ∈ F a, ω i = true)).card :=
      Finset.card_le_card himgs_sub
    rw [himgs_card] at hle
    have hsum_eq : (∑ F ∈ 𝒟, if ∀ a, ∀ i ∈ F a, ω i = true then (1 : ℝ) else 0) =
        ((𝒟.filter (fun F => ∀ a, ∀ i ∈ F a, ω i = true)).card : ℝ) := by
      rw [Finset.sum_boole]
    rw [hsum_eq]
    exact_mod_cast hle
  -- Multiply by prodWt and sum over ω
  have hmul_le : (Nat.factorial t : ℝ) * prob p n (hasDisjointSets 𝒮 t) ≤
      ∑ F ∈ 𝒟, ∏ a : Fin t, ∏ i ∈ F a, p i.val := by
    calc
      (Nat.factorial t : ℝ) * prob p n (hasDisjointSets 𝒮 t)
          = ∑ ω : Fin n → Bool, if hasDisjointSets 𝒮 t ω then
              prodWt p n ω * (Nat.factorial t : ℝ) else 0 := by
            unfold prob
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      _ ≤ ∑ ω : Fin n → Bool, prodWt p n ω *
            ∑ F ∈ 𝒟, if ∀ a, ∀ i ∈ F a, ω i = true then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun ω _ => ?_
            split_ifs with h
            · exact mul_le_mul_of_nonneg_left (hcount ω h) (prodWt_nonneg hp n ω)
            · exact mul_nonneg (prodWt_nonneg hp n ω)
                (Finset.sum_nonneg fun F _ => by split_ifs <;> norm_num)
      _ = ∑ F ∈ 𝒟, prob p n (fun ω => ∀ a, ∀ i ∈ F a, ω i = true) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun F _ => ?_
            unfold prob
            refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
      _ = ∑ F ∈ 𝒟, ∏ a : Fin t, ∏ i ∈ F a, p i.val := by
            refine Finset.sum_congr rfl fun F hF => ?_
            have hdisj := (Finset.mem_filter.mp hF).2.2
            have hev : (fun ω : Fin n → Bool => ∀ a, ∀ i ∈ F a, ω i = true) =
                (fun ω : Fin n → Bool => ∀ i ∈ Finset.univ.biUnion F, ω i = true) := by
              ext ω
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, forall_exists_index]
              exact ⟨fun h i a hi => h a i hi, fun h a i hi => h i a hi⟩
            rw [hev, prob_subset_eq, Finset.prod_biUnion (fun a _ b _ hab => hdisj a b hab)]
  have hD_le : (∑ F ∈ 𝒟, ∏ a : Fin t, ∏ i ∈ F a, p i.val) ≤
      (∑ S ∈ 𝒮, ∏ i ∈ S, p i.val) ^ t := by
    let 𝒜 : Finset (Fin t → Finset (Fin n)) :=
      Finset.univ.filter (fun F : Fin t → Finset (Fin n) => ∀ a, F a ∈ 𝒮)
    have hsub : 𝒟 ⊆ 𝒜 := fun F hF =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩
    calc
      ∑ F ∈ 𝒟, ∏ a : Fin t, ∏ i ∈ F a, p i.val
          ≤ ∑ F ∈ 𝒜, ∏ a : Fin t, ∏ i ∈ F a, p i.val :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun F _ _ =>
          Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun i _ => (hp i.val).1
      _ = ∑ F : Fin t → 𝒮, ∏ a : Fin t, ∏ i ∈ (F a).1, p i.val := by
        refine Finset.sum_bij (fun F hF => fun a => ⟨F a, (Finset.mem_filter.mp hF).2 a⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun F₁ _ F₂ _ h => by funext a; exact congrArg Subtype.val (congrFun h a))
          (fun G _ => ⟨fun a => (G a).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => (G a).2⟩, rfl⟩)
          (fun _ _ => rfl)
      _ = ∏ _a : Fin t, ∑ S : 𝒮, ∏ i ∈ S.1, p i.val :=
        (Fintype.prod_sum (fun (_a : Fin t) (S : 𝒮) => ∏ i ∈ S.1, p i.val)).symm
      _ = (∑ S ∈ 𝒮, ∏ i ∈ S, p i.val) ^ t := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        exact Finset.sum_coe_sort 𝒮 (fun S => ∏ i ∈ S, p i.val)
  have hfac_pos : (0 : ℝ) < (Nat.factorial t : ℝ) := by exact_mod_cast Nat.factorial_pos t
  rw [le_div_iff₀ hfac_pos, mul_comm]
  exact hmul_le.trans hD_le

/-! ### König compactness lemma on `ℕ → Bool` -/

/-- If for every `M ≥ N₀` there exists a finite assignment `ω : Fin (M + 1) → Bool` satisfying
    all local conditions `Good n` for `N₀ ≤ n ≤ M`, then there exists an infinite `A : Set ℕ`
    satisfying `Good n` for all `n ≥ N₀`. -/
lemma konig_compactness (N₀ : ℕ) (Good : ∀ n : ℕ, (Fin (n + 1) → Bool) → Prop)
    (hfin : ∀ M : ℕ, N₀ ≤ M → ∃ ω : Fin (M + 1) → Bool,
      ∀ n : ℕ, N₀ ≤ n → (hn : n ≤ M) →
        Good n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i))) :
    ∃ A : Set ℕ, ∀ n : ℕ, N₀ ≤ n →
      Good n (fun i => by classical exact decide (i.val ∈ A)) := by
  classical
  -- A finite assignment `v : Fin m → Bool` is `Extensible` if for every `K`, there exists `M ≥ max N₀ (max K m)`
  -- and a good `ω : Fin (M + 1) → Bool` extending `v`.
  let Extensible : ∀ m : ℕ, (Fin m → Bool) → Prop := fun m v =>
    ∀ K : ℕ, ∃ M : ℕ, K ≤ M ∧ N₀ ≤ M ∧ ∃ (hm : m ≤ M + 1) (ω : Fin (M + 1) → Bool),
      (∀ i : Fin m, ω (Fin.castLE hm i) = v i) ∧
      (∀ n : ℕ, N₀ ≤ n → (hn : n ≤ M) →
        Good n (fun i => ω (Fin.castLE (Nat.succ_le_succ hn) i)))
  have hExt0 : Extensible 0 Fin.elim0 := by
    intro K
    let M := max K N₀
    obtain ⟨ω, hω⟩ := hfin M (le_max_right K N₀)
    exact ⟨M, le_max_left K N₀, le_max_right K N₀, Nat.zero_le _, ω,
      fun i => Fin.elim0 i, hω⟩
  have hExt_step : ∀ (m : ℕ) (v : Fin m → Bool), Extensible m v →
      ∃ b : Bool, Extensible (m + 1) (Fin.snoc v b) := by
    intro m v hv
    by_contra hneither
    push Not at hneither
    have h0 := hneither false
    have h1 := hneither true
    dsimp only [Extensible] at h0 h1
    push Not at h0 h1
    obtain ⟨K0, hK0⟩ := h0
    obtain ⟨K1, hK1⟩ := h1
    obtain ⟨M, hM_ge, hM_N0, hm, ω, hω_ext, hω_good⟩ := hv (max (max K0 K1) m)
    have hm1 : m + 1 ≤ M + 1 := Nat.succ_le_succ (le_trans (le_max_right _ _) hM_ge)
    have hb_eq : ∀ i : Fin (m + 1), ω (Fin.castLE hm1 i) =
        Fin.snoc (α := fun _ => Bool) v (ω ⟨m, hm1⟩) i := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc]
        rfl
      · intro j
        simp only [Fin.snoc_castSucc]
        exact hω_ext j
    cases hval : ω ⟨m, hm1⟩
    · obtain ⟨n, hn1, hn2, hbad⟩ :=
        hK0 M (le_trans (le_trans (le_max_left K0 K1) (le_max_left _ _)) hM_ge)
          hM_N0 hm1 ω (by simpa [hval] using hb_eq)
      exact hbad (hω_good n hn1 hn2)
    · obtain ⟨n, hn1, hn2, hbad⟩ :=
        hK1 M (le_trans (le_trans (le_max_right K0 K1) (le_max_left _ _)) hM_ge)
          hM_N0 hm1 ω (by simpa [hval] using hb_eq)
      exact hbad (hω_good n hn1 hn2)
  -- Recursively construct compatible extensible assignments `build m : Fin m → Bool`
  have hex_build : ∃ build : ∀ m : ℕ, { v : Fin m → Bool // Extensible m v },
      ∀ m : ℕ, ∀ j : Fin m, (build (m + 1)).1 j.castSucc = (build m).1 j := by
    let step : ∀ m : ℕ, { v : Fin m → Bool // Extensible m v } →
        { v : Fin (m + 1) → Bool // Extensible (m + 1) v } := fun m prev =>
      ⟨Fin.snoc (α := fun _ => Bool) prev.1 (Classical.choose (hExt_step m prev.1 prev.2)),
        Classical.choose_spec (hExt_step m prev.1 prev.2)⟩
    refine ⟨fun m => Nat.rec ⟨Fin.elim0, hExt0⟩ step m, fun m j => ?_⟩
    dsimp only [step]
    exact Fin.snoc_castSucc _ _ j
  obtain ⟨build, hbuild_step⟩ := hex_build
  have hcompat : ∀ m k : ℕ, (hmk : m ≤ k) → ∀ i : Fin m,
      (build k).1 (Fin.castLE hmk i) = (build m).1 i := by
    intro m k
    induction k with
    | zero =>
      intro hmk i
      have hm0 : m = 0 := Nat.le_zero.mp hmk
      subst hm0; exact Fin.elim0 i
    | succ k ih =>
      intro hmk i
      rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
      · rfl
      · have hmk' : m ≤ k := Nat.lt_succ_iff.mp hlt
        have hcast : Fin.castLE hmk i = (Fin.castLE hmk' i).castSucc := rfl
        rw [hcast, hbuild_step k (Fin.castLE hmk' i)]
        exact ih hmk' i
  let A : Set ℕ := { x : ℕ | (build (x + 1)).1 (Fin.last x) = true }
  refine ⟨A, fun n hn => ?_⟩
  obtain ⟨M, _, _, hm, ω, hω_ext, hω_good⟩ := (build (n + 1)).2 n
  have hnM : n ≤ M := Nat.succ_le_succ_iff.mp hm
  have hgood_n := hω_good n hn hnM
  convert hgood_n using 1
  ext i
  have h1 : ω (Fin.castLE (Nat.succ_le_succ hnM) i) = (build (n + 1)).1 i := hω_ext i
  have h2 : (build (n + 1)).1 i = (build (i.val + 1)).1 (Fin.last i.val) := by
    have hi_le : i.val + 1 ≤ n + 1 := Nat.succ_le_of_lt i.isLt
    have hc := hcompat (i.val + 1) (n + 1) hi_le (Fin.last i.val)
    have hcast : Fin.castLE hi_le (Fin.last i.val) = i := Fin.ext rfl
    rwa [hcast] at hc
  rw [h1, h2]
  dsimp only [A]
  by_cases hmem : (build (i.val + 1)).1 (Fin.last i.val) = true <;> simp [hmem]

end ErdosTetali1990Prob

