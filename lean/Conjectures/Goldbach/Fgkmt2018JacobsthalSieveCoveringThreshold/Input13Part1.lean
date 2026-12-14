import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Reduce1

/- Adapted for Goldbach Proofs from the Open Math Agents proof of Erdos 687, FGKMT variant. Apache-2.0. See provenance in the entry module. -/

namespace FgkmtInput13

namespace Erdos687FgkmtH3

open Finset Filter Real
open scoped BigOperators Classical

set_option maxRecDepth 8192 in
lemma exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have hb := Real.exp_bound hu (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.succ_eq_add_one, Nat.reduceAdd,
    Nat.factorial_two, Nat.cast_ofNat, sq_abs] at hb
  have h1 : Real.exp u - (1 + u) ≤ u ^ 2 * (3 / (2 * 2)) := (abs_le.mp hb).2
  have h2 : 0 ≤ u ^ 2 := sq_nonneg u
  nlinarith

set_option maxRecDepth 8192 in
lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have habs : |u| ≤ 1 := by rw [abs_of_nonneg hu0]; linarith
  have h := exp_le_one_add_add_sq habs
  nlinarith

set_option maxRecDepth 8192 in
lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

set_option maxRecDepth 8192 in
lemma exp_neg_sub_two_sq_le {x : ℝ} (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - 2 * x ^ 2) ≤ 1 - x := by
  rw [show -x - 2 * x ^ 2 = -(x + 2 * x ^ 2) by ring, Real.exp_neg]
  have hpos : 0 < Real.exp (x + 2 * x ^ 2) := Real.exp_pos _
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  have he : x + 2 * x ^ 2 + 1 ≤ Real.exp (x + 2 * x ^ 2) := Real.add_one_le_exp _
  have hmul : (1 - x) * (x + 2 * x ^ 2 + 1) ≤ (1 - x) * Real.exp (x + 2 * x ^ 2) :=
    mul_le_mul_of_nonneg_left he (by linarith)
  have hpoly : 1 ≤ (1 - x) * (x + 2 * x ^ 2 + 1) := by
    have : (1 - x) * (x + 2 * x ^ 2 + 1) - 1 = x ^ 2 * (1 - 2 * x) := by ring
    nlinarith [sq_nonneg x]
  linarith

set_option maxRecDepth 8192 in
lemma sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
  have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac3] at h
  have hpoly : 0 ≤ x * (x - 3 / 2) ^ 2 := mul_nonneg hx (sq_nonneg _)
  nlinarith

set_option maxRecDepth 8192 in
lemma ratio_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    1 - 2 * x ≤ (1 - x) / (1 + x) ∧ (1 + x) / (1 - x) ≤ 1 + 4 * x := by
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

set_option maxRecDepth 8192 in
lemma log_five_bounds : 1 < Real.log 5 ∧ Real.log 5 < 5 / 3 := by
  constructor
  · have h1 : Real.exp 1 < 5 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
  · have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (5 : ℝ) ^ 3 < Real.exp 5 := by
      have h1 : (5 : ℝ) ^ 3 < (2.7 : ℝ) ^ 5 := by norm_num
      have h2 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, mul_one] at h2
      linarith
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    linarith

noncomputable def fprob {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  ∑ ω : Ω, if P ω then μ ω else 0

noncomputable def fexp {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ ω * X ω

set_option maxRecDepth 8192 in
lemma fprob_nonneg {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω) (P : Ω → Prop) :
    0 ≤ fprob μ P :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact hμ0 ω; exact le_rfl]

set_option maxRecDepth 8192 in
lemma fprob_mono {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    {P Q : Ω → Prop} (hPQ : ∀ ω, P ω → Q ω) : fprob μ P ≤ fprob μ Q :=
  Finset.sum_le_sum fun ω _ => by
    by_cases hp : P ω
    · simp [hp, hPQ ω hp]
    · simp only [hp, ↓reduceIte]
      split_ifs <;> [exact hμ0 ω; exact le_rfl]

set_option maxRecDepth 8192 in
lemma fprob_or_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    (P Q : Ω → Prop) : fprob μ (fun ω => P ω ∨ Q ω) ≤ fprob μ P + fprob μ Q := by
  rw [fprob, fprob, fprob, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hp : P ω <;> by_cases hq : Q ω <;> simp [hp, hq, hμ0 ω]

set_option maxRecDepth 8192 in
lemma fprob_exists_finset_le {Ω α : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    (s : Finset α) (P : α → Ω → Prop) :
    fprob μ (fun ω => ∃ a ∈ s, P a ω) ≤ ∑ a ∈ s, fprob μ (P a) := by
  induction s using Finset.induction_on with
  | empty => simp [fprob]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsub : fprob μ (fun ω => ∃ b ∈ insert a s, P b ω) ≤
        fprob μ (fun ω => P a ω ∨ ∃ b ∈ s, P b ω) :=
      fprob_mono hμ0 fun ω ⟨b, hb, hPb⟩ => by
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact Or.inl hPb
        · exact Or.inr ⟨b, hbs, hPb⟩
    exact hsub.trans ((fprob_or_le hμ0 _ _).trans (add_le_add_right ih _))

set_option maxRecDepth 8192 in
lemma fprob_markov_gt {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    {X : Ω → ℝ} (hX0 : ∀ ω, 0 ≤ X ω) {t : ℝ} (ht : 0 < t) :
    fprob μ (fun ω => t < X ω) ≤ fexp μ X / t := by
  rw [le_div_iff₀ ht, fprob, fexp, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h.le (hμ0 ω)
  · rw [zero_mul]; exact mul_nonneg (hμ0 ω) (hX0 ω)

set_option maxRecDepth 8192 in
lemma fprob_markov_ge {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    {X : Ω → ℝ} (hX0 : ∀ ω, 0 ≤ X ω) {t : ℝ} (ht : 0 < t) :
    fprob μ (fun ω => t ≤ X ω) ≤ fexp μ X / t := by
  rw [le_div_iff₀ ht, fprob, fexp, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h (hμ0 ω)
  · rw [zero_mul]; exact mul_nonneg (hμ0 ω) (hX0 ω)

noncomputable def fexpOn {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (E : Ω → Prop) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, if E ω then μ ω * X ω else 0

set_option maxRecDepth 8192 in
lemma fprob_markov_on_gt {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    (E : Ω → Prop) {X : Ω → ℝ} (hX0 : ∀ ω, E ω → 0 ≤ X ω) {t : ℝ} (ht : 0 < t) :
    fprob μ (fun ω => E ω ∧ t < X ω) ≤ fexpOn μ E X / t := by
  rw [le_div_iff₀ ht, fprob, fexpOn, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hE : E ω
  · simp only [hE, true_and, ↓reduceIte]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left h.le (hμ0 ω)
    · rw [zero_mul]; exact mul_nonneg (hμ0 ω) (hX0 ω hE)
  · simp [hE]

set_option maxRecDepth 8192 in
lemma exists_not_of_fprob_lt_one {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ1 : ∑ ω, μ ω = 1) {P : Ω → Prop} (hlt : fprob μ P < 1) : ∃ ω, ¬ P ω := by
  by_contra hall
  push Not at hall
  have heq : fprob μ P = 1 := by
    rw [fprob, ← hμ1]
    exact Finset.sum_congr rfl fun ω _ => ite_eq_left (hall ω)
  linarith

set_option maxRecDepth 8192 in
lemma exists_le_fexp {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    (hμ1 : ∑ ω, μ ω = 1) (X : Ω → ℝ) : ∃ ω, X ω ≤ fexp μ X := by
  by_contra hall
  push Not at hall
  have hlt : fexp μ X < fexp μ X := by
    calc fexp μ X = ∑ ω : Ω, μ ω * fexp μ X := by rw [← Finset.sum_mul, hμ1, one_mul]
      _ < ∑ ω : Ω, μ ω * X ω := by
        have hne : ∃ ω : Ω, 0 < μ ω := by
          by_contra h0
          push Not at h0
          have : ∑ ω : Ω, μ ω = 0 := Finset.sum_eq_zero fun ω _ => le_antisymm (h0 ω) (hμ0 ω)
          linarith
        obtain ⟨ω₀, hω₀⟩ := hne
        exact Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hall ω).le (hμ0 ω))
          ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hall ω₀) hω₀⟩
  exact lt_irrefl _ hlt

noncomputable def degI (I : Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ)
    (v : ℕ) : ℝ :=
  ∑ i ∈ I, ∑ e ∈ (E i).filter (v ∈ ·), w i e

noncomputable def survP (I : ℕ → Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ) :
    ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, v => survP I E w k v * Real.exp (-(degI (I k) E w v / survP I E w k v))

noncomputable def survPE (I : ℕ → Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ)
    (k : ℕ) (e : Finset ℕ) : ℝ :=
  ∏ v ∈ e, survP I E w k v

set_option maxRecDepth 8192 in
lemma degI_nonneg {I : Finset ℕ} {E : ℕ → Finset (Finset ℕ)} {w : ℕ → Finset ℕ → ℝ}
    (hw : ∀ i ∈ I, ∀ e ∈ E i, 0 ≤ w i e) (v : ℕ) : 0 ≤ degI I E w v :=
  Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun e he => hw i hi e (Finset.mem_filter.mp he).1

set_option maxRecDepth 8192 in
lemma survP_pos_and_le_one {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)}
    {w : ℕ → Finset ℕ → ℝ} {m : ℕ}
    (hw : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, 0 ≤ w i e) :
    ∀ k ≤ m, ∀ v, 0 < survP I E w k v ∧ survP I E w k v ≤ 1
  | 0, _, _ => ⟨zero_lt_one, le_rfl⟩
  | k + 1, hkm, v => by
    obtain ⟨hp, hle⟩ := survP_pos_and_le_one hw k (Nat.le_of_succ_le hkm) v
    have hd : 0 ≤ degI (I k) E w v := degI_nonneg (hw k hkm) v
    have hexp_pos : 0 < Real.exp (-(degI (I k) E w v / survP I E w k v)) := Real.exp_pos _
    have hexp_le : Real.exp (-(degI (I k) E w v / survP I E w k v)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (div_nonneg hd hp.le)
    refine ⟨mul_pos hp hexp_pos, ?_⟩
    calc survP I E w k v * Real.exp (-(degI (I k) E w v / survP I E w k v))
        ≤ 1 * 1 := mul_le_mul hle hexp_le hexp_pos.le zero_le_one
      _ = 1 := one_mul 1

set_option maxRecDepth 8192 in
lemma survPE_pos {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)}
    {w : ℕ → Finset ℕ → ℝ} {m k : ℕ} (hk : k ≤ m)
    (hw : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, 0 ≤ w i e) (e : Finset ℕ) :
    0 < survPE I E w k e :=
  Finset.prod_pos fun v _ => (survP_pos_and_le_one hw k hk v).1

set_option maxRecDepth 8192 in
lemma survPE_le_one {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)}
    {w : ℕ → Finset ℕ → ℝ} {m k : ℕ} (hk : k ≤ m)
    (hw : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, 0 ≤ w i e) (e : Finset ℕ) :
    survPE I E w k e ≤ 1 :=
  Finset.prod_le_one₀ (fun v _ => (survP_pos_and_le_one hw k hk v).1.le)
    (fun v _ => (survP_pos_and_le_one hw k hk v).2)

set_option maxRecDepth 8192 in
lemma survPE_ge_pow {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)}
    {w : ℕ → Finset ℕ → ℝ} {V : Finset ℕ} {κ : ℝ} (hκ0 : 0 ≤ κ) {k : ℕ}
    (hkap : ∀ v ∈ V, κ ≤ survP I E w k v) {e : Finset ℕ} (heV : e ⊆ V) :
    κ ^ e.card ≤ survPE I E w k e := by
  calc κ ^ e.card = ∏ _v ∈ e, κ := by rw [Finset.prod_const]
    _ ≤ ∏ v ∈ e, survP I E w k v := Finset.prod_le_prod₀ (fun _ _ => hκ0) (fun v hv => hkap v (heV hv))

set_option maxRecDepth 8192 in
lemma survPE_succ {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)}
    {w : ℕ → Finset ℕ → ℝ} (k : ℕ) (e : Finset ℕ) :
    survPE I E w (k + 1) e =
      survPE I E w k e * Real.exp (-(∑ v ∈ e, degI (I k) E w v / survP I E w k v)) := by
  simp only [survPE, survP, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]

set_option maxRecDepth 8192 in
lemma single_indicator_le {s t : Finset ℕ} {v₀ : ℕ} (hv₀s : v₀ ∈ s) (hv₀t : v₀ ∈ t) :
    (1 : ℝ) ≤ ∑ v ∈ s, (if v ∈ t then (1 : ℝ) else 0) := by
  calc (1 : ℝ) = (if v₀ ∈ t then (1 : ℝ) else 0) := by simp [hv₀t]
    _ ≤ ∑ v ∈ s, (if v ∈ t then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun v => if v ∈ t then (1 : ℝ) else 0)
          (fun v _ => by split_ifs <;> norm_num) hv₀s

set_option maxRecDepth 8192 in
lemma inv_survPE_le_indicator {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)}
    {w : ℕ → Finset ℕ → ℝ} {V : Finset ℕ} {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    {m k r : ℕ} (hk : k ≤ m) (hw : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, 0 ≤ w i e)
    (hkap : ∀ v ∈ V, κ ≤ survP I E w k v)
    {s t : Finset ℕ} (hsV : s ⊆ V) (hsr : s.card ≤ r) :
    1 / survPE I E w k (s ∩ t) ≤ 1 + κ⁻¹ ^ r * ∑ v ∈ s, (if v ∈ t then (1 : ℝ) else 0) := by
  by_cases hne : (s ∩ t).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hsum1 := single_indicator_le (Finset.mem_inter.mp hv₀).1 (Finset.mem_inter.mp hv₀).2
    have hcard : (s ∩ t).card ≤ r := (Finset.card_le_card Finset.inter_subset_left).trans hsr
    have hPge : κ ^ r ≤ survPE I E w k (s ∩ t) :=
      (pow_le_pow_of_le_one hκ0.le hκ1 hcard).trans
        (survPE_ge_pow hκ0.le hkap (Finset.inter_subset_left.trans hsV))
    have hinv : 1 / survPE I E w k (s ∩ t) ≤ κ⁻¹ ^ r := by
      rw [inv_pow, one_div, inv_le_inv₀ (survPE_pos hk hw _) (pow_pos hκ0 r)]
      exact hPge
    have hpos : 0 ≤ κ⁻¹ ^ r := pow_nonneg (inv_nonneg.mpr hκ0.le) r
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp only [survPE, Finset.prod_empty, div_one]
    have h0 : 0 ≤ κ⁻¹ ^ r * ∑ v ∈ s, (if v ∈ t then (1 : ℝ) else 0) :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr hκ0.le) r)
        (Finset.sum_nonneg fun v _ => by split_ifs <;> norm_num)
    linarith

set_option maxRecDepth 8192 in
lemma inv_survPE_triple_le {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)}
    {w : ℕ → Finset ℕ → ℝ} {V : Finset ℕ} {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    {m k r : ℕ} (hk : k ≤ m) (hw : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, 0 ≤ w i e)
    (hkap : ∀ v ∈ V, κ ≤ survP I E w k v)
    {f f₁ f₂ : Finset ℕ} (hf₁V : f₁ ⊆ V) (hf₂V : f₂ ⊆ V)
    (hcard : f₁.card + f₂.card ≤ 2 * (r - 1)) :
    1 / (survPE I E w k (f₁ ∩ f₂) * survPE I E w k (f ∩ (f₁ ∪ f₂))) ≤
      1 + κ⁻¹ ^ (2 * (r - 1)) *
        ((∑ u ∈ f, if u ∈ f₁ then (1 : ℝ) else 0) +
         (∑ u ∈ f, if u ∈ f₂ then (1 : ℝ) else 0) +
         (∑ u ∈ f₁, if u ∈ f₂ then (1 : ℝ) else 0)) := by
  set S : ℝ := (∑ u ∈ f, if u ∈ f₁ then (1 : ℝ) else 0) +
      (∑ u ∈ f, if u ∈ f₂ then (1 : ℝ) else 0) +
      (∑ u ∈ f₁, if u ∈ f₂ then (1 : ℝ) else 0)
  have hS0 : 0 ≤ S := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;>
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases hem : f₁ ∩ f₂ = ∅ ∧ f ∩ (f₁ ∪ f₂) = ∅
  · rw [hem.1, hem.2]
    simp only [survPE, Finset.prod_empty, mul_one, div_one]
    have : 0 ≤ κ⁻¹ ^ (2 * (r - 1)) * S := mul_nonneg (pow_nonneg (inv_nonneg.mpr hκ0.le) _) hS0
    linarith
  · have hS1 : 1 ≤ S := by
      have h0a : 0 ≤ ∑ u ∈ f, if u ∈ f₁ then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have h0b : 0 ≤ ∑ u ∈ f, if u ∈ f₂ then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have h0c : 0 ≤ ∑ u ∈ f₁, if u ∈ f₂ then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      rw [not_and_or] at hem
      rcases hem with h1 | h2
      · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr h1
        have hle := single_indicator_le (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2
        linarith
      · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr h2
        have huf := (Finset.mem_inter.mp hu).1
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hu).2 with hu1 | hu2
        · have hle := single_indicator_le huf hu1; linarith
        · have hle := single_indicator_le huf hu2; linarith
    have hcard_sum : (f₁ ∩ f₂).card + (f ∩ (f₁ ∪ f₂)).card ≤ 2 * (r - 1) := by
      have h1 : (f ∩ (f₁ ∪ f₂)).card ≤ (f₁ ∪ f₂).card :=
        Finset.card_le_card Finset.inter_subset_right
      have h2 := Finset.card_union_add_card_inter f₁ f₂
      omega
    have hPge : κ ^ (2 * (r - 1)) ≤ survPE I E w k (f₁ ∩ f₂) * survPE I E w k (f ∩ (f₁ ∪ f₂)) := by
      calc κ ^ (2 * (r - 1))
          ≤ κ ^ ((f₁ ∩ f₂).card + (f ∩ (f₁ ∪ f₂)).card) :=
            pow_le_pow_of_le_one hκ0.le hκ1 hcard_sum
        _ = κ ^ (f₁ ∩ f₂).card * κ ^ (f ∩ (f₁ ∪ f₂)).card := pow_add _ _ _
        _ ≤ survPE I E w k (f₁ ∩ f₂) * survPE I E w k (f ∩ (f₁ ∪ f₂)) :=
            mul_le_mul (survPE_ge_pow hκ0.le hkap (Finset.inter_subset_left.trans hf₁V))
              (survPE_ge_pow hκ0.le hkap (Finset.inter_subset_right.trans (Finset.union_subset hf₁V hf₂V)))
              (pow_nonneg hκ0.le _) (survPE_pos hk hw _).le
    have hinv : 1 / (survPE I E w k (f₁ ∩ f₂) * survPE I E w k (f ∩ (f₁ ∪ f₂))) ≤
        κ⁻¹ ^ (2 * (r - 1)) := by
      rw [inv_pow, one_div, inv_le_inv₀ (mul_pos (survPE_pos hk hw _) (survPE_pos hk hw _))
        (pow_pos hκ0 _)]
      exact hPge
    have hpos : 0 ≤ κ⁻¹ ^ (2 * (r - 1)) := pow_nonneg (inv_nonneg.mpr hκ0.le) _
    nlinarith

set_option maxRecDepth 8192 in
lemma survPE_triple_ratio {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)}
    {w : ℕ → Finset ℕ → ℝ} {m k : ℕ} (hk : k ≤ m)
    (hw : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, 0 ≤ w i e)
    {e e₁ e₂ : Finset ℕ} {v : ℕ} (hv : v ∈ e) (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) :
    survPE I E w k (e ∪ e₁ ∪ e₂) / (survPE I E w k e * survPE I E w k e₁ * survPE I E w k e₂) =
      1 / (survP I E w k v ^ 2 *
        (survPE I E w k ((e₁.erase v) ∩ (e₂.erase v)) *
          survPE I E w k ((e.erase v) ∩ ((e₁.erase v) ∪ (e₂.erase v))))) := by
  set f := e.erase v
  set f₁ := e₁.erase v
  set f₂ := e₂.erase v
  have hpv : survP I E w k v ≠ 0 := (survP_pos_and_le_one hw k hk v).1.ne'
  have hpe : survPE I E w k e = survP I E w k v * survPE I E w k f :=
    (Finset.mul_prod_erase e (survP I E w k) hv).symm
  have hpe1 : survPE I E w k e₁ = survP I E w k v * survPE I E w k f₁ :=
    (Finset.mul_prod_erase e₁ (survP I E w k) hv₁).symm
  have hpe2 : survPE I E w k e₂ = survP I E w k v * survPE I E w k f₂ :=
    (Finset.mul_prod_erase e₂ (survP I E w k) hv₂).symm
  have hvU : v ∈ e ∪ e₁ ∪ e₂ := Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  have heraseU : (e ∪ e₁ ∪ e₂).erase v = f ∪ (f₁ ∪ f₂) := by
    ext u; simp only [f, f₁, f₂, Finset.mem_erase, Finset.mem_union]; tauto
  have hpeU : survPE I E w k (e ∪ e₁ ∪ e₂) = survP I E w k v * survPE I E w k (f ∪ (f₁ ∪ f₂)) := by
    rw [← heraseU]
    exact (Finset.mul_prod_erase (e ∪ e₁ ∪ e₂) (survP I E w k) hvU).symm
  have h12 : survPE I E w k (f₁ ∪ f₂) * survPE I E w k (f₁ ∩ f₂) =
      survPE I E w k f₁ * survPE I E w k f₂ := Finset.prod_union_inter
  have h012 : survPE I E w k (f ∪ (f₁ ∪ f₂)) * survPE I E w k (f ∩ (f₁ ∪ f₂)) =
      survPE I E w k f * survPE I E w k (f₁ ∪ f₂) := Finset.prod_union_inter
  have hpf12 : survPE I E w k (f₁ ∪ f₂) ≠ 0 := (survPE_pos hk hw _).ne'
  have hprod : survPE I E w k f * survPE I E w k f₁ * survPE I E w k f₂ =
      survPE I E w k (f ∪ (f₁ ∪ f₂)) *
        (survPE I E w k (f₁ ∩ f₂) * survPE I E w k (f ∩ (f₁ ∪ f₂))) := by
    have hmul : (survPE I E w k f * survPE I E w k f₁ * survPE I E w k f₂) *
        survPE I E w k (f₁ ∪ f₂) =
        (survPE I E w k (f ∪ (f₁ ∪ f₂)) *
          (survPE I E w k (f₁ ∩ f₂) * survPE I E w k (f ∩ (f₁ ∪ f₂)))) *
        survPE I E w k (f₁ ∪ f₂) := by
      calc (survPE I E w k f * survPE I E w k f₁ * survPE I E w k f₂) *
              survPE I E w k (f₁ ∪ f₂)
          = (survPE I E w k f * survPE I E w k (f₁ ∪ f₂)) *
              (survPE I E w k f₁ * survPE I E w k f₂) := by ring
        _ = (survPE I E w k (f ∪ (f₁ ∪ f₂)) * survPE I E w k (f ∩ (f₁ ∪ f₂))) *
              (survPE I E w k (f₁ ∪ f₂) * survPE I E w k (f₁ ∩ f₂)) := by rw [← h012, ← h12]
        _ = _ := by ring
    exact mul_right_cancel₀ hpf12 hmul
  have hpos1 : 0 < survPE I E w k e * survPE I E w k e₁ * survPE I E w k e₂ :=
    mul_pos (mul_pos (survPE_pos hk hw e) (survPE_pos hk hw e₁)) (survPE_pos hk hw e₂)
  have hpos2 : 0 < survP I E w k v ^ 2 *
      (survPE I E w k (f₁ ∩ f₂) * survPE I E w k (f ∩ (f₁ ∪ f₂))) :=
    mul_pos (sq_pos_of_ne_zero hpv) (mul_pos (survPE_pos hk hw _) (survPE_pos hk hw _))
  rw [div_eq_div_iff hpos1.ne' hpos2.ne', hpe, hpe1, hpe2, hpeU]
  calc survP I E w k v * survPE I E w k (f ∪ (f₁ ∪ f₂)) *
        (survP I E w k v ^ 2 * (survPE I E w k (f₁ ∩ f₂) * survPE I E w k (f ∩ (f₁ ∪ f₂))))
      = survP I E w k v ^ 3 * (survPE I E w k (f ∪ (f₁ ∪ f₂)) *
          (survPE I E w k (f₁ ∩ f₂) * survPE I E w k (f ∩ (f₁ ∪ f₂)))) := by ring
    _ = survP I E w k v ^ 3 * (survPE I E w k f * survPE I E w k f₁ * survPE I E w k f₂) := by
        rw [← hprod]
    _ = 1 * (survP I E w k v * survPE I E w k f * (survP I E w k v * survPE I E w k f₁) *
          (survP I E w k v * survPE I E w k f₂)) := by ring

set_option maxRecDepth 8192 in
lemma indicator_not_disjoint_bounds (e e' : Finset ℕ) :
    (∑ v ∈ e, if v ∈ e' then (1 : ℝ) else 0) -
      (∑ v ∈ e, ∑ u ∈ e.erase v, if v ∈ e' ∧ u ∈ e' then (1 : ℝ) else 0) ≤
      (if ¬ Disjoint e e' then (1 : ℝ) else 0) ∧
    (if ¬ Disjoint e e' then (1 : ℝ) else 0) ≤
      ∑ v ∈ e, if v ∈ e' then (1 : ℝ) else 0 := by
  have hsum1 : (∑ v ∈ e, if v ∈ e' then (1 : ℝ) else 0) = ((e ∩ e').card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
  have hsum2 : (∑ v ∈ e, ∑ u ∈ e.erase v, if v ∈ e' ∧ u ∈ e' then (1 : ℝ) else 0) =
      ((e ∩ e').card : ℝ) * (((e ∩ e').card : ℝ) - 1) := by
    have hinner : ∀ v ∈ e, (∑ u ∈ e.erase v, if v ∈ e' ∧ u ∈ e' then (1 : ℝ) else 0) =
        if v ∈ e' then (((e ∩ e').card : ℝ) - 1) else 0 := by
      intro v hv
      by_cases hve : v ∈ e'
      · simp only [hve, true_and, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have heq : (e.erase v).filter (· ∈ e') = (e ∩ e').erase v := by
          ext u; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]; tauto
        rw [heq, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hv, hve⟩)]
        have hpos : 1 ≤ (e ∩ e').card := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv, hve⟩⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
      · simp [hve]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have heq : e.filter (· ∈ e') = e ∩ e' := by ext v; simp [Finset.mem_inter]
    rw [heq]
  rw [hsum1, hsum2]
  by_cases hdisj : Disjoint e e'
  · have h0 : (e ∩ e').card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj)
    simp [hdisj, h0]
  · simp only [hdisj, not_false_eq_true, ↓reduceIte]
    have hpos : 1 ≤ (e ∩ e').card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (by
        intro h; exact hdisj (Finset.disjoint_iff_inter_eq_empty.mpr h)))
    have hc1 : (1 : ℝ) ≤ (e ∩ e').card := by exact_mod_cast hpos
    rcases eq_or_lt_of_le hpos with h1 | h2
    · rw [← h1]; norm_num
    · have hc2 : (2 : ℝ) ≤ (e ∩ e').card := by exact_mod_cast h2
      constructor <;> nlinarith

set_option maxRecDepth 8192 in
lemma eta_basic_bounds {D κ η : ℝ} {A : ℕ} (hD : 1 ≤ D) (hA : 1 ≤ A)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hη0 : 0 < η)
    (hη : η ≤ κ ^ A / (1000 * Real.exp ((A : ℝ) * D))) :
    η ≤ 1 / 1000 ∧
    κ⁻¹ ^ A * Real.exp ((A : ℝ) * D) ≤ 1 / (1000 * η) ∧
    (A : ℝ) ^ 2 * D * κ⁻¹ ^ A ≤ 1 / (1000 * η) ∧
    (A : ℝ) ^ 2 * D ^ 2 ≤ 1 / (1000 * η) ∧
    1000 * η ≤ Real.exp (-((A : ℝ) * D)) := by
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hAD0 : 0 ≤ (A : ℝ) * D := by positivity
  have hexp_ge1 : 1 ≤ Real.exp ((A : ℝ) * D) := Real.one_le_exp hAD0
  have hκA_le1 : κ ^ A ≤ 1 := pow_le_one₀ hκ0.le (by linarith)
  have hκA_pos : 0 < κ ^ A := pow_pos hκ0 A
  have hη_le : η ≤ 1 / 1000 := by
    calc η ≤ κ ^ A / (1000 * Real.exp ((A : ℝ) * D)) := hη
      _ ≤ 1 / (1000 * 1) := div_le_div₀ zero_le_one hκA_le1 (by positivity) (by linarith)
      _ = 1 / 1000 := by norm_num
  have hinv_exp : κ⁻¹ ^ A * Real.exp ((A : ℝ) * D) ≤ 1 / (1000 * η) := by
    rw [inv_pow, le_div_iff₀ (by positivity)]
    have h1 := (le_div_iff₀ (by positivity : 0 < 1000 * Real.exp ((A : ℝ) * D))).mp hη
    have h2 : (κ ^ A)⁻¹ * Real.exp ((A : ℝ) * D) * (1000 * η) =
        (κ ^ A)⁻¹ * (η * (1000 * Real.exp ((A : ℝ) * D))) := by ring
    rw [h2]
    calc (κ ^ A)⁻¹ * (η * (1000 * Real.exp ((A : ℝ) * D)))
        ≤ (κ ^ A)⁻¹ * κ ^ A := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hκA_pos.le)
      _ = 1 := inv_mul_cancel₀ hκA_pos.ne'
  have hADsq : (A : ℝ) ^ 2 * D ^ 2 ≤ Real.exp ((A : ℝ) * D) := by
    rw [← mul_pow]; exact sq_le_exp hAD0
  have hκinv_ge1 : 1 ≤ κ⁻¹ ^ A := one_le_pow₀ (by rw [one_le_inv₀ hκ0]; linarith)
  have hA2D : (A : ℝ) ^ 2 * D * κ⁻¹ ^ A ≤ 1 / (1000 * η) := by
    have h1 : (A : ℝ) ^ 2 * D ≤ (A : ℝ) ^ 2 * D ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    calc (A : ℝ) ^ 2 * D * κ⁻¹ ^ A
        ≤ Real.exp ((A : ℝ) * D) * κ⁻¹ ^ A :=
          mul_le_mul_of_nonneg_right (h1.trans hADsq) (by positivity)
      _ = κ⁻¹ ^ A * Real.exp ((A : ℝ) * D) := mul_comm _ _
      _ ≤ 1 / (1000 * η) := hinv_exp
  have hA2D2 : (A : ℝ) ^ 2 * D ^ 2 ≤ 1 / (1000 * η) := by
    calc (A : ℝ) ^ 2 * D ^ 2 ≤ Real.exp ((A : ℝ) * D) := hADsq
      _ = 1 * Real.exp ((A : ℝ) * D) := (one_mul _).symm
      _ ≤ κ⁻¹ ^ A * Real.exp ((A : ℝ) * D) :=
          mul_le_mul_of_nonneg_right hκinv_ge1 (Real.exp_pos _).le
      _ ≤ 1 / (1000 * η) := hinv_exp
  have hexp_neg : 1000 * η ≤ Real.exp (-((A : ℝ) * D)) := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    have h1 := (le_div_iff₀ (by positivity : 0 < 1000 * Real.exp ((A : ℝ) * D))).mp hη
    linarith
  exact ⟨hη_le, hinv_exp, hA2D, hA2D2, hexp_neg⟩

noncomputable def xNorm (I : ℕ → Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ)
    (k i : ℕ) (W₀ : Finset ℕ) : ℝ :=
  ∑ e' ∈ (E i).filter (· ⊆ W₀), w i e' / survPE I E w k e'

def goodEvt (I : ℕ → Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ)
    (k : ℕ) (η : ℝ) (i : ℕ) (W₀ : Finset ℕ) : Prop :=
  |xNorm I E w k i W₀ - 1| ≤ η ^ 33

noncomputable def qHit (I : ℕ → Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ)
    (k : ℕ) (e : Finset ℕ) (i : ℕ) (W₀ : Finset ℕ) : ℝ :=
  ∑ e' ∈ (E i).filter (fun e' => e' ⊆ W₀ ∧ ¬ Disjoint e e'),
    (w i e' / survPE I E w k e') / xNorm I E w k i W₀

noncomputable def ySurv (I : ℕ → Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ)
    (k : ℕ) (η : ℝ) (e : Finset ℕ) (W₀ : Finset ℕ) : ℝ :=
  ∏ i ∈ I k, (1 - if goodEvt I E w k η i W₀ then qHit I E w k e i W₀ else 0)

noncomputable def sHit (I : ℕ → Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ)
    (k i v : ℕ) (W₀ : Finset ℕ) : ℝ :=
  ∑ e' ∈ (E i).filter (fun e' => e' ⊆ W₀ ∧ v ∈ e'),
    (w i e' / survPE I E w k e') / xNorm I E w k i W₀

noncomputable def sSum (I : ℕ → Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ)
    (k : ℕ) (η : ℝ) (e : Finset ℕ) (W₀ : Finset ℕ) : ℝ :=
  ∑ v ∈ e, ∑ i ∈ I k, if goodEvt I E w k η i W₀ then sHit I E w k i v W₀ else 0

noncomputable def mTerm (I : ℕ → Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ)
    (k v : ℕ) (W₀ : Finset ℕ) : ℝ :=
  ∑ i ∈ I k, ∑ e' ∈ (E i).filter (fun e' => e' ⊆ W₀ ∧ v ∈ e'),
    w i e' / survPE I E w k e'

noncomputable def eTerm (I : ℕ → Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ)
    (k r : ℕ) (κ η : ℝ) (v : ℕ) (W₀ : Finset ℕ) : ℝ :=
  κ⁻¹ ^ r * ∑ i ∈ I k, ((if goodEvt I E w k η i W₀ then (0 : ℝ) else 1) + 2 * η ^ 33) *
    ∑ e' ∈ (E i).filter (v ∈ ·), w i e'

set_option maxRecDepth 8192 in
lemma step_X_notF
    {V : Finset ℕ} {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)} {w : ℕ → Finset ℕ → ℝ}
    {D κ δ η : ℝ} {r A m k : ℕ}
    (hk : k < m) (hD : 1 ≤ D) (hA : 1 ≤ A) (h2rk : 2 * r * (k + 1) ≤ A)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hδ0 : 0 < δ) (hη0 : 0 < η)
    (hη_1000 : η ≤ 1 / 1000) (hA2D : (A : ℝ) ^ 2 * D * κ⁻¹ ^ A ≤ 1 / (1000 * η))
    (hδ_η : δ ≤ η ^ 1000)
    (hedge : ∀ i ∈ I k, ∀ e ∈ E i, e ⊆ V ∧ e.card ≤ r)
    (hprob : ∀ i ∈ I k, (∑ e ∈ E i, w i e) = 1 ∧ ∀ e ∈ E i, 0 ≤ w i e)
    (hw_nn : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, 0 ≤ w i e)
    (hsparse : ∀ i ∈ I k, ∀ v ∈ V, (∑ e ∈ (E i).filter (v ∈ ·), w i e) ≤ δ / Real.sqrt (I k).card)
    (hkap : ∀ v ∈ V, κ ≤ survP I E w k v)
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {W : Ω → Finset ℕ}
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (hIH : ∀ e ⊆ V, e.card + 2 * r * k ≤ A →
      |fprob μ (fun ω => e ⊆ W ω) - survPE I E w k e| ≤ η ^ 100 * survPE I E w k e) :
    ∀ i ∈ I k, fprob μ (fun ω => ¬ goodEvt I E w k η i (W ω)) ≤ 5 * η ^ 34 := by
  intro i hi
  have hη_le1 : η ≤ 1 := by linarith
  have h2rk_eq : 2 * r * (k + 1) = 2 * r * k + 2 * r := by ring
  have hκinv_ge1 : 1 ≤ κ⁻¹ := by rw [one_le_inv₀ hκ0]; linarith
  have hr_le_A : r ≤ A := by
    have : 2 * r * 1 ≤ 2 * r * (k + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos k)
    omega
  have hκinv_r : κ⁻¹ ^ r ≤ κ⁻¹ ^ A := pow_le_pow_right₀ hκinv_ge1 hr_le_A
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hrR : (r : ℝ) ≤ A := by exact_mod_cast hr_le_A
  have hIpos : (1 : ℝ) ≤ Real.sqrt (I k).card := by
    have h1 : 1 ≤ (I k).card := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast h1
  have hsp_le : ∀ v ∈ V, (∑ e' ∈ (E i).filter (v ∈ ·), w i e') ≤ δ := fun v hv =>
    (hsparse i hi v hv).trans (div_le_self hδ0.le hIpos)
  
  have hEX_eq : fexp μ (fun ω => xNorm I E w k i (W ω)) =
      ∑ e' ∈ E i, (w i e' / survPE I E w k e') * fprob μ (fun ω => e' ⊆ W ω) := by
    have hrew : ∀ ω : Ω, μ ω * xNorm I E w k i (W ω) =
        ∑ e' ∈ E i, if e' ⊆ W ω then μ ω * (w i e' / survPE I E w k e') else 0 := by
      intro ω
      rw [xNorm, Finset.mul_sum, Finset.sum_filter]
    simp only [fexp, hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ => ?_
    simp only [fprob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  have hEX_abs : |fexp μ (fun ω => xNorm I E w k i (W ω)) - 1| ≤ η ^ 100 := by
    rw [hEX_eq, ← (hprob i hi).1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e' ∈ E i, |(w i e' / survPE I E w k e') * fprob μ (fun ω => e' ⊆ W ω) - w i e'|
        ≤ ∑ e' ∈ E i, w i e' * η ^ 100 := by
          refine Finset.sum_le_sum fun e' he' => ?_
          obtain ⟨he'V, he'r⟩ := hedge i hi e' he'
          have hPpos := survPE_pos hk.le hw_nn e'
          have hih := hIH e' he'V (by omega)
          have heq : (w i e' / survPE I E w k e') * fprob μ (fun ω => e' ⊆ W ω) - w i e' =
              (w i e' / survPE I E w k e') * (fprob μ (fun ω => e' ⊆ W ω) - survPE I E w k e') := by
            field_simp [hPpos.ne']
          rw [heq, abs_mul, abs_of_nonneg (div_nonneg ((hprob i hi).2 e' he') hPpos.le)]
          calc (w i e' / survPE I E w k e') * |fprob μ (fun ω => e' ⊆ W ω) - survPE I E w k e'|
              ≤ (w i e' / survPE I E w k e') * (η ^ 100 * survPE I E w k e') :=
                mul_le_mul_of_nonneg_left hih (div_nonneg ((hprob i hi).2 e' he') hPpos.le)
            _ = w i e' * η ^ 100 := by field_simp [hPpos.ne']
      _ = (∑ e' ∈ E i, w i e') * η ^ 100 := (Finset.sum_mul _ _ _).symm
      _ = η ^ 100 := by rw [(hprob i hi).1, one_mul]
  
  have hEX2_eq : fexp μ (fun ω => (xNorm I E w k i (W ω)) ^ 2) =
      ∑ e₁ ∈ E i, ∑ e₂ ∈ E i,
        (w i e₁ * w i e₂ / (survPE I E w k e₁ * survPE I E w k e₂)) *
          fprob μ (fun ω => e₁ ∪ e₂ ⊆ W ω) := by
    have hsq : ∀ ω : Ω, (xNorm I E w k i (W ω)) ^ 2 =
        ∑ e₁ ∈ E i, ∑ e₂ ∈ E i,
          if e₁ ∪ e₂ ⊆ W ω then w i e₁ * w i e₂ / (survPE I E w k e₁ * survPE I E w k e₂) else 0 := by
      intro ω
      rw [sq, xNorm, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      by_cases h1 : e₁ ⊆ W ω <;> by_cases h2 : e₂ ⊆ W ω <;>
        (simp [h1, h2, Finset.union_subset_iff]; try ring)
    simp only [fexp, hsq, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e₂ _ => ?_
    simp only [fprob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  have hEX2_le : fexp μ (fun ω => (xNorm I E w k i (W ω)) ^ 2) ≤ 1 + 3 * η ^ 100 := by
    rw [hEX2_eq]
    have hterm : (∑ e₁ ∈ E i, ∑ e₂ ∈ E i,
        (w i e₁ * w i e₂ / (survPE I E w k e₁ * survPE I E w k e₂)) *
          fprob μ (fun ω => e₁ ∪ e₂ ⊆ W ω)) ≤
        (1 + η ^ 100) * ∑ e₁ ∈ E i, ∑ e₂ ∈ E i,
          w i e₁ * w i e₂ * (1 / survPE I E w k (e₁ ∩ e₂)) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e₁ he₁ => Finset.sum_le_sum fun e₂ he₂ => ?_
      obtain ⟨he₁V, he₁r⟩ := hedge i hi e₁ he₁
      obtain ⟨he₂V, he₂r⟩ := hedge i hi e₂ he₂
      have hU_card : (e₁ ∪ e₂).card + 2 * r * k ≤ A := by
        have := Finset.card_union_le e₁ e₂; omega
      have hPr_le : fprob μ (fun ω => e₁ ∪ e₂ ⊆ W ω) ≤ (1 + η ^ 100) * survPE I E w k (e₁ ∪ e₂) := by
        linarith [(abs_le.mp (hIH (e₁ ∪ e₂) (Finset.union_subset he₁V he₂V) hU_card)).2]
      have hprod_id : survPE I E w k (e₁ ∪ e₂) * survPE I E w k (e₁ ∩ e₂) =
          survPE I E w k e₁ * survPE I E w k e₂ := Finset.prod_union_inter
      have hrat : survPE I E w k (e₁ ∪ e₂) / (survPE I E w k e₁ * survPE I E w k e₂) =
          1 / survPE I E w k (e₁ ∩ e₂) := by
        rw [← hprod_id]
        have h1 := (survPE_pos hk.le hw_nn (e₁ ∪ e₂)).ne'
        have h2 := (survPE_pos hk.le hw_nn (e₁ ∩ e₂)).ne'
        field_simp
      have hfac_nn : 0 ≤ w i e₁ * w i e₂ / (survPE I E w k e₁ * survPE I E w k e₂) :=
        div_nonneg (mul_nonneg ((hprob i hi).2 e₁ he₁) ((hprob i hi).2 e₂ he₂))
          (mul_pos (survPE_pos hk.le hw_nn e₁) (survPE_pos hk.le hw_nn e₂)).le
      calc (w i e₁ * w i e₂ / (survPE I E w k e₁ * survPE I E w k e₂)) *
            fprob μ (fun ω => e₁ ∪ e₂ ⊆ W ω)
          ≤ (w i e₁ * w i e₂ / (survPE I E w k e₁ * survPE I E w k e₂)) *
              ((1 + η ^ 100) * survPE I E w k (e₁ ∪ e₂)) := mul_le_mul_of_nonneg_left hPr_le hfac_nn
        _ = (1 + η ^ 100) * (w i e₁ * w i e₂ *
              (survPE I E w k (e₁ ∪ e₂) / (survPE I E w k e₁ * survPE I E w k e₂))) := by ring
        _ = (1 + η ^ 100) * (w i e₁ * w i e₂ * (1 / survPE I E w k (e₁ ∩ e₂))) := by rw [hrat]
    have hdouble : (∑ e₁ ∈ E i, ∑ e₂ ∈ E i, w i e₁ * w i e₂ * (1 / survPE I E w k (e₁ ∩ e₂))) ≤
        1 + κ⁻¹ ^ r * (r : ℝ) * δ := by
      have hstep1 : (∑ e₁ ∈ E i, ∑ e₂ ∈ E i, w i e₁ * w i e₂ * (1 / survPE I E w k (e₁ ∩ e₂))) ≤
          ∑ e₁ ∈ E i, ∑ e₂ ∈ E i, w i e₁ * w i e₂ *
            (1 + κ⁻¹ ^ r * ∑ v ∈ e₁, if v ∈ e₂ then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun e₁ he₁ => Finset.sum_le_sum fun e₂ he₂ => ?_
        obtain ⟨he₁V, he₁r⟩ := hedge i hi e₁ he₁
        exact mul_le_mul_of_nonneg_left
          (inv_survPE_le_indicator hκ0 (by linarith) hk.le hw_nn hkap he₁V he₁r)
          (mul_nonneg ((hprob i hi).2 e₁ he₁) ((hprob i hi).2 e₂ he₂))
      have hexp : (∑ e₁ ∈ E i, ∑ e₂ ∈ E i, w i e₁ * w i e₂ *
            (1 + κ⁻¹ ^ r * ∑ v ∈ e₁, if v ∈ e₂ then (1 : ℝ) else 0)) =
          1 + κ⁻¹ ^ r * ∑ e₁ ∈ E i, w i e₁ * ∑ v ∈ e₁, ∑ e₂ ∈ (E i).filter (v ∈ ·), w i e₂ := by
        have h1 : ∀ e₁ ∈ E i, (∑ e₂ ∈ E i, w i e₁ * w i e₂ *
            (1 + κ⁻¹ ^ r * ∑ v ∈ e₁, if v ∈ e₂ then (1 : ℝ) else 0)) =
            w i e₁ * (∑ e₂ ∈ E i, w i e₂) +
            κ⁻¹ ^ r * (w i e₁ * ∑ v ∈ e₁, ∑ e₂ ∈ (E i).filter (v ∈ ·), w i e₂) := by
          intro e₁ _
          have hsplit : ∀ e₂ ∈ E i, w i e₁ * w i e₂ *
              (1 + κ⁻¹ ^ r * ∑ v ∈ e₁, if v ∈ e₂ then (1 : ℝ) else 0) =
              w i e₁ * w i e₂ + κ⁻¹ ^ r * (w i e₁ * ∑ v ∈ e₁, if v ∈ e₂ then w i e₂ else 0) := by
            intro e₂ _
            have : w i e₂ * ∑ v ∈ e₁, (if v ∈ e₂ then (1 : ℝ) else 0) =
                ∑ v ∈ e₁, if v ∈ e₂ then w i e₂ else 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
            calc w i e₁ * w i e₂ * (1 + κ⁻¹ ^ r * ∑ v ∈ e₁, if v ∈ e₂ then (1 : ℝ) else 0)
                = w i e₁ * w i e₂ + κ⁻¹ ^ r * (w i e₁ * (w i e₂ * ∑ v ∈ e₁, if v ∈ e₂ then (1 : ℝ) else 0)) := by ring
              _ = _ := by rw [this]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
          congr 3; refine Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, (hprob i hi).1]
        simp only [mul_one, (hprob i hi).1, ← Finset.mul_sum]
      have hbound_inner : ∑ e₁ ∈ E i, w i e₁ * ∑ v ∈ e₁, ∑ e₂ ∈ (E i).filter (v ∈ ·), w i e₂ ≤
          (r : ℝ) * δ := by
        calc _ ≤ ∑ e₁ ∈ E i, w i e₁ * ((r : ℝ) * δ) := by
              refine Finset.sum_le_sum fun e₁ he₁ => mul_le_mul_of_nonneg_left ?_ ((hprob i hi).2 e₁ he₁)
              obtain ⟨he₁V, he₁r⟩ := hedge i hi e₁ he₁
              calc ∑ v ∈ e₁, ∑ e₂ ∈ (E i).filter (v ∈ ·), w i e₂
                  ≤ ∑ _v ∈ e₁, δ := Finset.sum_le_sum fun v hv => hsp_le v (he₁V hv)
                _ = (e₁.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (r : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast he₁r) hδ0.le
          _ = (∑ e₁ ∈ E i, w i e₁) * ((r : ℝ) * δ) := (Finset.sum_mul _ _ _).symm
          _ = (r : ℝ) * δ := by rw [(hprob i hi).1, one_mul]
      have hpos : 0 ≤ κ⁻¹ ^ r := pow_nonneg (inv_nonneg.mpr hκ0.le) r
      nlinarith
    have hsmall_err : κ⁻¹ ^ r * (r : ℝ) * δ ≤ η ^ 100 := by
      have h1 : κ⁻¹ ^ r * (r : ℝ) ≤ (A : ℝ) ^ 2 * D * κ⁻¹ ^ A := by
        have hrA : (r : ℝ) ≤ (A : ℝ) ^ 2 * D := by nlinarith
        calc κ⁻¹ ^ r * (r : ℝ) ≤ κ⁻¹ ^ A * ((A : ℝ) ^ 2 * D) :=
              mul_le_mul hκinv_r hrA (by positivity) (by positivity)
          _ = (A : ℝ) ^ 2 * D * κ⁻¹ ^ A := mul_comm _ _
      have h3 : η ^ 999 ≤ η ^ 100 := pow_le_pow_of_le_one hη0.le hη_le1 (by norm_num)
      calc κ⁻¹ ^ r * (r : ℝ) * δ ≤ (1 / (1000 * η)) * η ^ 1000 :=
            mul_le_mul (h1.trans hA2D) hδ_η hδ0.le (by positivity)
        _ = η ^ 999 / 1000 := by field_simp [hη0.ne']
        _ ≤ η ^ 100 := by linarith [pow_pos hη0 999]
    have hη100_le1 : η ^ 100 ≤ 1 := pow_le_one₀ hη0.le hη_le1
    have hη100_sq : (η ^ 100) ^ 2 ≤ η ^ 100 := by nlinarith [pow_pos hη0 100]
    calc ∑ e₁ ∈ E i, ∑ e₂ ∈ E i,
          (w i e₁ * w i e₂ / (survPE I E w k e₁ * survPE I E w k e₂)) *
            fprob μ (fun ω => e₁ ∪ e₂ ⊆ W ω)
        ≤ (1 + η ^ 100) * (1 + κ⁻¹ ^ r * (r : ℝ) * δ) :=
          hterm.trans (mul_le_mul_of_nonneg_left hdouble (by positivity))
      _ ≤ (1 + η ^ 100) * (1 + η ^ 100) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 1 + 3 * η ^ 100 := by nlinarith
  
  have hvar : fexp μ (fun ω => (xNorm I E w k i (W ω) - 1) ^ 2) ≤ 5 * η ^ 100 := by
    have hexp_eq : fexp μ (fun ω => (xNorm I E w k i (W ω) - 1) ^ 2) =
        fexp μ (fun ω => (xNorm I E w k i (W ω)) ^ 2) - 2 * fexp μ (fun ω => xNorm I E w k i (W ω)) + 1 := by
      simp only [fexp]
      have h1 : ∀ ω, μ ω * (xNorm I E w k i (W ω) - 1) ^ 2 =
          μ ω * (xNorm I E w k i (W ω)) ^ 2 - 2 * (μ ω * xNorm I E w k i (W ω)) + μ ω := fun ω => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ1]
    rw [hexp_eq]
    linarith [(abs_le.mp hEX_abs).1]
  have hmarkov : fprob μ (fun ω => ¬ goodEvt I E w k η i (W ω)) ≤
      fexp μ (fun ω => (xNorm I E w k i (W ω) - 1) ^ 2) / (η ^ 33) ^ 2 := by
    have hmono : fprob μ (fun ω => ¬ goodEvt I E w k η i (W ω)) ≤
        fprob μ (fun ω => (η ^ 33) ^ 2 < (xNorm I E w k i (W ω) - 1) ^ 2) := by
      refine fprob_mono hμ0 fun ω hω => ?_
      simp only [goodEvt, not_le] at hω
      have hsq := pow_lt_pow_left₀ hω (pow_nonneg hη0.le 33) (by norm_num : 2 ≠ 0)
      rwa [sq_abs] at hsq
    exact hmono.trans (fprob_markov_gt hμ0 (fun ω => sq_nonneg _) (pow_pos (pow_pos hη0 33) 2))
  calc fprob μ (fun ω => ¬ goodEvt I E w k η i (W ω))
      ≤ 5 * η ^ 100 / (η ^ 33) ^ 2 := hmarkov.trans (div_le_div_of_nonneg_right hvar (by positivity))
    _ = 5 * η ^ 34 := by field_simp [hη0.ne']

set_option maxRecDepth 8192 in
lemma step_Y_bounds_and_exp
    {V : Finset ℕ} {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)} {w : ℕ → Finset ℕ → ℝ}
    {D κ δ η : ℝ} {r A m k : ℕ}
    (hk : k < m) (hD : 1 ≤ D) (hA : 1 ≤ A) (h2r : 2 * r ≤ A)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hδ0 : 0 < δ) (hη0 : 0 < η)
    (hη_1000 : η ≤ 1 / 1000) (hA2D : (A : ℝ) ^ 2 * D * κ⁻¹ ^ A ≤ 1 / (1000 * η))
    (hδ_η : δ ≤ η ^ 1000)
    (hedge : ∀ i ∈ I k, ∀ e ∈ E i, e ⊆ V ∧ e.card ≤ r)
    (hw_nn : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, 0 ≤ w i e)
    (hsparse : ∀ i ∈ I k, ∀ v ∈ V, (∑ e ∈ (E i).filter (v ∈ ·), w i e) ≤ δ / Real.sqrt (I k).card)
    (hcodeg : ∀ v ∈ V, ∀ u ∈ V, v ≠ u →
      (∑ i ∈ I k, ∑ e ∈ (E i).filter (fun e => v ∈ e ∧ u ∈ e), w i e) ≤ δ)
    (hkap : ∀ v ∈ V, κ ≤ survP I E w k v)
    {e : Finset ℕ} (heV : e ⊆ V) (heA : e.card ≤ A) (W₀ : Finset ℕ) :
    0 ≤ ySurv I E w k η e W₀ ∧ ySurv I E w k η e W₀ ≤ 1 ∧
    Real.exp (-sSum I E w k η e W₀ - η ^ 100) ≤ ySurv I E w k η e W₀ ∧
    ySurv I E w k η e W₀ ≤ Real.exp (-sSum I E w k η e W₀ + η ^ 100) := by
  have hη_le1 : η ≤ 1 := by linarith
  have hη33_half : η ^ 33 ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hη0.le hη_le1 (show 1 ≤ 33 by norm_num)).trans (by linarith)
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have he_card_le : (e.card : ℝ) ≤ A := by exact_mod_cast heA
  have hκinv_ge1 : 1 ≤ κ⁻¹ := by rw [one_le_inv₀ hκ0]; linarith
  have hκinv_r : κ⁻¹ ^ r ≤ κ⁻¹ ^ A := pow_le_pow_right₀ hκinv_ge1 (by omega)
  have hκinv_2r : κ⁻¹ ^ (2 * r) ≤ κ⁻¹ ^ A := pow_le_pow_right₀ hκinv_ge1 h2r
  have hXhalf : ∀ i, goodEvt I E w k η i W₀ → 1 / 2 ≤ xNorm I E w k i W₀ := fun i hF => by
    linarith [(abs_le.mp hF).1]
  have hq_01 : ∀ i ∈ I k, goodEvt I E w k η i W₀ → 0 ≤ qHit I E w k e i W₀ ∧ qHit I E w k e i W₀ ≤ 1 := by
    intro i hi hF
    have hXpos : 0 < xNorm I E w k i W₀ := by linarith [hXhalf i hF]
    refine ⟨Finset.sum_nonneg fun e' he' => div_nonneg (div_nonneg
        (hw_nn k hk i hi e' (Finset.mem_filter.mp he').1) (survPE_pos hk.le hw_nn e').le) hXpos.le, ?_⟩
    rw [qHit, ← Finset.sum_div, div_le_one hXpos]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun e' he' => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2.1⟩)
      (fun e' he' _ => div_nonneg (hw_nn k hk i hi e' (Finset.mem_filter.mp he').1)
        (survPE_pos hk.le hw_nn e').le)
  have hY0 : 0 ≤ ySurv I E w k η e W₀ := Finset.prod_nonneg fun i hi => by
    split_ifs with hF
    · linarith [(hq_01 i hi hF).2]
    · norm_num
  have hY1 : ySurv I E w k η e W₀ ≤ 1 := Finset.prod_le_one₀
    (fun i hi => by
      split_ifs with hF
      · linarith [(hq_01 i hi hF).2]
      · norm_num)
    (fun i hi => by
      split_ifs with hF
      · linarith [(hq_01 i hi hF).1]
      · norm_num)
  
  have hw_coeff : ∀ i ∈ I k, goodEvt I E w k η i W₀ → ∀ e' ∈ E i,
      (w i e' / survPE I E w k e') / xNorm I E w k i W₀ ≤ 2 * κ⁻¹ ^ r * w i e' := by
    intro i hi hF e' he'E
    obtain ⟨he'V, he'r⟩ := hedge i hi e' he'E
    have hPge : κ ^ r ≤ survPE I E w k e' :=
      (pow_le_pow_of_le_one hκ0.le (by linarith) he'r).trans (survPE_ge_pow hκ0.le hkap he'V)
    have hinv : 1 / survPE I E w k e' ≤ κ⁻¹ ^ r := by
      rw [inv_pow, one_div, inv_le_inv₀ (survPE_pos hk.le hw_nn e') (pow_pos hκ0 r)]; exact hPge
    have hXinv : 1 / xNorm I E w k i W₀ ≤ 2 := by
      rw [div_le_iff₀ (by linarith [hXhalf i hF])]; linarith [hXhalf i hF]
    rw [show (w i e' / survPE I E w k e') / xNorm I E w k i W₀ =
        (1 / xNorm I E w k i W₀) * (1 / survPE I E w k e') * w i e' by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hXinv hinv (div_nonneg zero_le_one (survPE_pos hk.le hw_nn e').le) (by norm_num))
      (hw_nn k hk i hi e' he'E)
  have hq_rew : ∀ i, qHit I E w k e i W₀ = ∑ e' ∈ (E i).filter (· ⊆ W₀),
      ((w i e' / survPE I E w k e') / xNorm I E w k i W₀) * (if ¬ Disjoint e e' then (1 : ℝ) else 0) := by
    intro i
    have : (E i).filter (fun e' => e' ⊆ W₀ ∧ ¬ Disjoint e e') =
        ((E i).filter (· ⊆ W₀)).filter (fun e' => ¬ Disjoint e e') := by
      ext e'; simp only [Finset.mem_filter]; tauto
    rw [qHit, this, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e' _ => by split_ifs <;> ring
  have hs_rew : ∀ i, ∑ v ∈ e, sHit I E w k i v W₀ = ∑ e' ∈ (E i).filter (· ⊆ W₀),
      ((w i e' / survPE I E w k e') / xNorm I E w k i W₀) * (∑ v ∈ e, if v ∈ e' then (1 : ℝ) else 0) := by
    intro i
    have h1 : ∀ v ∈ e, sHit I E w k i v W₀ = ∑ e' ∈ (E i).filter (· ⊆ W₀),
        ((w i e' / survPE I E w k e') / xNorm I E w k i W₀) * (if v ∈ e' then (1 : ℝ) else 0) := by
      intro v _
      have : (E i).filter (fun e' => e' ⊆ W₀ ∧ v ∈ e') =
          ((E i).filter (· ⊆ W₀)).filter (fun e' => v ∈ e') := by
        ext e'; simp only [Finset.mem_filter]; tauto
      rw [sHit, this, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e' _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ => (Finset.mul_sum _ _ _).symm
  have hq_small : ∀ i ∈ I k, goodEvt I E w k η i W₀ →
      qHit I E w k e i W₀ ≤ 2 * (A : ℝ) * κ⁻¹ ^ r * (δ / Real.sqrt (I k).card) ∧
      qHit I E w k e i W₀ ≤ 1 / 2 := by
    intro i hi hF
    have hXpos : 0 < xNorm I E w k i W₀ := by linarith [hXhalf i hF]
    have hq_le_s : qHit I E w k e i W₀ ≤ ∑ v ∈ e, sHit I E w k i v W₀ := by
      rw [hq_rew i, hs_rew i]
      refine Finset.sum_le_sum fun e' he' => mul_le_mul_of_nonneg_left
        (indicator_not_disjoint_bounds e e').2
        (div_nonneg (div_nonneg (hw_nn k hk i hi e' (Finset.mem_filter.mp he').1)
          (survPE_pos hk.le hw_nn e').le) hXpos.le)
    have hq_ub : qHit I E w k e i W₀ ≤ 2 * (A : ℝ) * κ⁻¹ ^ r * (δ / Real.sqrt (I k).card) := by
      calc qHit I E w k e i W₀ ≤ ∑ v ∈ e, sHit I E w k i v W₀ := hq_le_s
        _ ≤ ∑ v ∈ e, 2 * κ⁻¹ ^ r * (δ / Real.sqrt (I k).card) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hsub : (E i).filter (fun e' => e' ⊆ W₀ ∧ v ∈ e') ⊆ (E i).filter (v ∈ ·) :=
              fun e' he' => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2.2⟩
            calc sHit I E w k i v W₀
                ≤ ∑ e' ∈ (E i).filter (fun e' => e' ⊆ W₀ ∧ v ∈ e'), 2 * κ⁻¹ ^ r * w i e' :=
                  Finset.sum_le_sum fun e' he' => hw_coeff i hi hF e' (Finset.mem_filter.mp he').1
              _ ≤ ∑ e' ∈ (E i).filter (v ∈ ·), 2 * κ⁻¹ ^ r * w i e' :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun e' he' _ =>
                    mul_nonneg (by positivity) (hw_nn k hk i hi e' (Finset.mem_filter.mp he').1)
              _ = 2 * κ⁻¹ ^ r * ∑ e' ∈ (E i).filter (v ∈ ·), w i e' := (Finset.mul_sum _ _ _).symm
              _ ≤ 2 * κ⁻¹ ^ r * (δ / Real.sqrt (I k).card) :=
                  mul_le_mul_of_nonneg_left (hsparse i hi v (heV hv)) (by positivity)
        _ = (e.card : ℝ) * (2 * κ⁻¹ ^ r * (δ / Real.sqrt (I k).card)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A : ℝ) * (2 * κ⁻¹ ^ r * (δ / Real.sqrt (I k).card)) :=
            mul_le_mul_of_nonneg_right he_card_le (by positivity)
        _ = 2 * (A : ℝ) * κ⁻¹ ^ r * (δ / Real.sqrt (I k).card) := by ring
    have hq_half : qHit I E w k e i W₀ ≤ 1 / 2 := by
      have hI1 : (1 : ℝ) ≤ Real.sqrt (I k).card := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩)
      have hAκ : (A : ℝ) * κ⁻¹ ^ r ≤ 1 / (1000 * η) :=
        (mul_le_mul (by nlinarith) hκinv_r (by positivity) (by positivity)).trans hA2D
      have hdiv : δ / Real.sqrt (I k).card ≤ η ^ 1000 := (div_le_self hδ0.le hI1).trans hδ_η
      have h1 : 2 * (A : ℝ) * κ⁻¹ ^ r * (δ / Real.sqrt (I k).card) ≤ 2 * η ^ 999 / 1000 := by
        calc 2 * (A : ℝ) * κ⁻¹ ^ r * (δ / Real.sqrt (I k).card)
            = 2 * ((A : ℝ) * κ⁻¹ ^ r) * (δ / Real.sqrt (I k).card) := by ring
          _ ≤ 2 * (1 / (1000 * η)) * η ^ 1000 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hAκ (by norm_num)) hdiv (by positivity) (by positivity)
          _ = 2 * η ^ 999 / 1000 := by field_simp [hη0.ne']
      have : η ^ 999 ≤ 1 := pow_le_one₀ hη0.le hη_le1
      linarith
    exact ⟨hq_ub, hq_half⟩
  have hsum_q2 : ∑ i ∈ I k, 2 * (if goodEvt I E w k η i W₀ then qHit I E w k e i W₀ else 0) ^ 2 ≤ η ^ 100 := by
    by_cases hIem : (I k).card = 0
    · rw [Finset.card_eq_zero.mp hIem]; simp [pow_nonneg hη0.le]
    · have hIpos : (0 : ℝ) < (I k).card := by exact_mod_cast Nat.pos_of_ne_zero hIem
      have hA2κ : (A : ℝ) ^ 2 * κ⁻¹ ^ (2 * r) ≤ 1 / (1000 * η) :=
        (mul_le_mul (by nlinarith) hκinv_2r (by positivity) (by positivity)).trans hA2D
      calc ∑ i ∈ I k, 2 * (if goodEvt I E w k η i W₀ then qHit I E w k e i W₀ else 0) ^ 2
          ≤ ∑ _i ∈ I k, 2 * (2 * (A : ℝ) * κ⁻¹ ^ r * (δ / Real.sqrt (I k).card)) ^ 2 := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by norm_num)
            split_ifs with hF
            · exact pow_le_pow_left₀ (hq_01 i hi hF).1 (hq_small i hi hF).1 2
            · rw [zero_pow (by norm_num)]; positivity
        _ = ((I k).card : ℝ) * (2 * (2 * (A : ℝ) * κ⁻¹ ^ r * (δ / Real.sqrt (I k).card)) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 8 * ((A : ℝ) ^ 2 * κ⁻¹ ^ (2 * r)) * δ ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt hIpos.le]
            have hpow : (κ⁻¹ ^ r) ^ 2 = κ⁻¹ ^ (2 * r) := by rw [← pow_mul, mul_comm]
            rw [hpow]
            have hne : ((I k).card : ℝ) ≠ 0 := hIpos.ne'
            field_simp [hne]; ring
        _ ≤ 8 * (1 / (1000 * η)) * (η ^ 1000) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA2κ (by norm_num))
              (pow_le_pow_left₀ hδ0.le hδ_η 2) (by positivity) (by positivity)
        _ = 8 * η ^ 1999 / 1000 := by field_simp [hη0.ne']
        _ ≤ η ^ 100 := by
            have : η ^ 1999 ≤ η ^ 100 := pow_le_pow_of_le_one hη0.le hη_le1 (by norm_num)
            apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1000)).2
            calc 8 * η ^ 1999 ≤ 1000 * η ^ 1999 :=
                   mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hη0.le _)
                 _ ≤ 1000 * η ^ 100 := mul_le_mul_of_nonneg_left this (by norm_num)
                 _ = _ := mul_comm _ _
  have hq_vs_S : sSum I E w k η e W₀ - η ^ 100 ≤
        ∑ i ∈ I k, (if goodEvt I E w k η i W₀ then qHit I E w k e i W₀ else 0) ∧
      ∑ i ∈ I k, (if goodEvt I E w k η i W₀ then qHit I E w k e i W₀ else 0) ≤ sSum I E w k η e W₀ := by
    have hS_comm : sSum I E w k η e W₀ =
        ∑ i ∈ I k, if goodEvt I E w k η i W₀ then ∑ v ∈ e, sHit I E w k i v W₀ else 0 := by
      rw [sSum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by by_cases hF : goodEvt I E w k η i W₀ <;> simp [hF]
    rw [hS_comm]
    have hdiff_i : ∀ i ∈ I k,
        (if goodEvt I E w k η i W₀ then ∑ v ∈ e, sHit I E w k i v W₀ else 0) -
          (if goodEvt I E w k η i W₀ then qHit I E w k e i W₀ else 0) ≤
          2 * κ⁻¹ ^ r * ∑ v ∈ e, ∑ u ∈ e.erase v,
            ∑ e' ∈ (E i).filter (fun e' => v ∈ e' ∧ u ∈ e'), w i e' ∧
        (if goodEvt I E w k η i W₀ then qHit I E w k e i W₀ else 0) ≤
          (if goodEvt I E w k η i W₀ then ∑ v ∈ e, sHit I E w k i v W₀ else 0) := by
      intro i hi
      by_cases hF : goodEvt I E w k η i W₀
      · simp only [hF, ↓reduceIte]
        have hXpos : 0 < xNorm I E w k i W₀ := by linarith [hXhalf i hF]
        constructor
        · rw [hq_rew i, hs_rew i, ← Finset.sum_sub_distrib]
          calc ∑ e' ∈ (E i).filter (· ⊆ W₀), _
              ≤ ∑ e' ∈ (E i).filter (· ⊆ W₀),
                ((w i e' / survPE I E w k e') / xNorm I E w k i W₀) *
                  (∑ v ∈ e, ∑ u ∈ e.erase v, if v ∈ e' ∧ u ∈ e' then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun e' he' => ?_
                rw [← mul_sub]
                exact mul_le_mul_of_nonneg_left (by linarith [(indicator_not_disjoint_bounds e e').1])
                  (div_nonneg (div_nonneg (hw_nn k hk i hi e' (Finset.mem_filter.mp he').1)
                    (survPE_pos hk.le hw_nn e').le) hXpos.le)
            _ ≤ ∑ e' ∈ (E i).filter (· ⊆ W₀), (2 * κ⁻¹ ^ r * w i e') *
                  (∑ v ∈ e, ∑ u ∈ e.erase v, if v ∈ e' ∧ u ∈ e' then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun e' he' => mul_le_mul_of_nonneg_right
                  (hw_coeff i hi hF e' (Finset.mem_filter.mp he').1)
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
            _ ≤ ∑ e' ∈ E i, (2 * κ⁻¹ ^ r * w i e') *
                  (∑ v ∈ e, ∑ u ∈ e.erase v, if v ∈ e' ∧ u ∈ e' then (1 : ℝ) else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e' he' _ =>
                  mul_nonneg (mul_nonneg (by positivity) (hw_nn k hk i hi e' he'))
                    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
            _ = 2 * κ⁻¹ ^ r * ∑ v ∈ e, ∑ u ∈ e.erase v,
                  ∑ e' ∈ (E i).filter (fun e' => v ∈ e' ∧ u ∈ e'), w i e' := by
                simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun e' _ => by split_ifs <;> ring
        · rw [hq_rew i, hs_rew i]
          refine Finset.sum_le_sum fun e' he' => mul_le_mul_of_nonneg_left
            (indicator_not_disjoint_bounds e e').2
            (div_nonneg (div_nonneg (hw_nn k hk i hi e' (Finset.mem_filter.mp he').1)
              (survPE_pos hk.le hw_nn e').le) hXpos.le)
      · simp only [hF, ↓reduceIte, sub_self]
        exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun e' he' =>
            hw_nn k hk i hi e' (Finset.mem_filter.mp he').1), le_rfl⟩
    refine ⟨?_, Finset.sum_le_sum fun i hi => (hdiff_i i hi).2⟩
    have hsum_diff : (∑ i ∈ I k, if goodEvt I E w k η i W₀ then ∑ v ∈ e, sHit I E w k i v W₀ else 0) -
        (∑ i ∈ I k, if goodEvt I E w k η i W₀ then qHit I E w k e i W₀ else 0) ≤ η ^ 100 := by
      rw [← Finset.sum_sub_distrib]
      have h1 : κ⁻¹ ^ r * (A : ℝ) ^ 2 ≤ 1 / (1000 * η) := by
        calc κ⁻¹ ^ r * (A : ℝ) ^ 2 ≤ κ⁻¹ ^ A * ((A : ℝ) ^ 2 * D) :=
              mul_le_mul hκinv_r (by nlinarith) (by positivity) (by positivity)
          _ = (A : ℝ) ^ 2 * D * κ⁻¹ ^ A := mul_comm _ _
          _ ≤ 1 / (1000 * η) := hA2D
      calc ∑ i ∈ I k, _
          ≤ ∑ i ∈ I k, 2 * κ⁻¹ ^ r * ∑ v ∈ e, ∑ u ∈ e.erase v,
              ∑ e' ∈ (E i).filter (fun e' => v ∈ e' ∧ u ∈ e'), w i e' :=
            Finset.sum_le_sum fun i hi => (hdiff_i i hi).1
        _ = 2 * κ⁻¹ ^ r * ∑ v ∈ e, ∑ u ∈ e.erase v,
              ∑ i ∈ I k, ∑ e' ∈ (E i).filter (fun e' => v ∈ e' ∧ u ∈ e'), w i e' := by
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ ≤ 2 * κ⁻¹ ^ r * ((A : ℝ) ^ 2 * δ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ∑ v ∈ e, ∑ _u ∈ e.erase v, δ :=
                  Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun u hu =>
                    hcodeg v (heV hv) u (heV (Finset.mem_of_mem_erase hu))
                      (Finset.ne_of_mem_erase hu).symm
              _ ≤ ∑ _v ∈ e, (e.card : ℝ) * δ := by
                  refine Finset.sum_le_sum fun v _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hδ0.le
              _ = (e.card : ℝ) ^ 2 * δ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ (A : ℝ) ^ 2 * δ :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) he_card_le 2) hδ0.le
        _ = 2 * (κ⁻¹ ^ r * (A : ℝ) ^ 2) * δ := by ring
        _ ≤ 2 * (1 / (1000 * η)) * η ^ 1000 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hδ_η hδ0.le (by positivity)
        _ = 2 * η ^ 999 / 1000 := by field_simp [hη0.ne']
        _ ≤ η ^ 100 := by
            have : η ^ 999 ≤ η ^ 100 := pow_le_pow_of_le_one hη0.le hη_le1 (by norm_num)
            linarith [pow_pos hη0 999]
    linarith
  refine ⟨hY0, hY1, ?_, ?_⟩
  · calc Real.exp (-sSum I E w k η e W₀ - η ^ 100)
        ≤ Real.exp (-(∑ i ∈ I k, if goodEvt I E w k η i W₀ then qHit I E w k e i W₀ else 0) -
            ∑ i ∈ I k, 2 * (if goodEvt I E w k η i W₀ then qHit I E w k e i W₀ else 0) ^ 2) :=
          Real.exp_le_exp.mpr (by linarith [hq_vs_S.2])
      _ = ∏ i ∈ I k, Real.exp (-(if goodEvt I E w k η i W₀ then qHit I E w k e i W₀ else 0) -
            2 * (if goodEvt I E w k η i W₀ then qHit I E w k e i W₀ else 0) ^ 2) := by
          rw [← Real.exp_sum]; congr 1; rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      _ ≤ ySurv I E w k η e W₀ :=
          Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i hi =>
            exp_neg_sub_two_sq_le (by
              split_ifs with hF
              · exact (hq_small i hi hF).2
              · norm_num)
  · calc ySurv I E w k η e W₀
        ≤ ∏ i ∈ I k, Real.exp (-(if goodEvt I E w k η i W₀ then qHit I E w k e i W₀ else 0)) :=
          Finset.prod_le_prod₀ (fun i hi => by
            split_ifs with hF
            · linarith [(hq_01 i hi hF).2]
            · norm_num)
            (fun _ _ => one_sub_le_exp_neg _)
      _ = Real.exp (-(∑ i ∈ I k, if goodEvt I E w k η i W₀ then qHit I E w k e i W₀ else 0)) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ Real.exp (-sSum I E w k η e W₀ + η ^ 100) := Real.exp_le_exp.mpr (by linarith [hq_vs_S.1])

set_option maxRecDepth 8192 in
lemma step_err_markov
    {V : Finset ℕ} {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)} {w : ℕ → Finset ℕ → ℝ}
    {D κ η : ℝ} {r A m k : ℕ}
    (hk : k < m) (hD : 1 ≤ D) (hA : 1 ≤ A) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2)
    (hη0 : 0 < η) (hη_1000 : η ≤ 1 / 1000)
    (hA2D : (A : ℝ) ^ 2 * D * κ⁻¹ ^ A ≤ 1 / (1000 * η))
    (hedge : ∀ i ∈ I k, ∀ e ∈ E i, e ⊆ V ∧ e.card ≤ r)
    (hw_nn : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, 0 ≤ w i e)
    (hdeg : ∀ v ∈ V, degI (I k) E w v ≤ D * survP I E w k v)
    (hkap : ∀ v ∈ V, κ ≤ survP I E w k v)
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {W : Ω → Finset ℕ}
    (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (hPr_notF : ∀ i ∈ I k, fprob μ (fun ω => ¬ goodEvt I E w k η i (W ω)) ≤ 5 * η ^ 34)
    {e : Finset ℕ} (heV : e ⊆ V) (herA : e.card + r ≤ A)
    (hPr_e_lb : (1 - η ^ 100) * survPE I E w k e ≤ fprob μ (fun ω => e ⊆ W ω)) :
    (∀ W₀, |sSum I E w k η e W₀ - ∑ v ∈ e, mTerm I E w k v W₀| ≤ ∑ v ∈ e, eTerm I E w k r κ η v W₀) ∧
    fprob μ (fun ω => e ⊆ W ω ∧ η ^ 16 < ∑ v ∈ e, eTerm I E w k r κ η v (W ω)) ≤
      (6 / 1000) * η ^ 16 * fprob μ (fun ω => e ⊆ W ω) := by
  have hη_le1 : η ≤ 1 := by linarith
  have hη33_half : η ^ 33 ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hη0.le hη_le1 (show 1 ≤ 33 by norm_num)).trans (by linarith)
  have hη100_half : η ^ 100 ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hη0.le hη_le1 (show 1 ≤ 100 by norm_num)).trans (by linarith)
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hκinv_ge1 : 1 ≤ κ⁻¹ := by rw [one_le_inv₀ hκ0]; linarith
  have hS_M : ∀ W₀, |sSum I E w k η e W₀ - ∑ v ∈ e, mTerm I E w k v W₀| ≤
      ∑ v ∈ e, eTerm I E w k r κ η v W₀ := by
    intro W₀
    rw [sSum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [mTerm, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [eTerm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hrew : (if goodEvt I E w k η i W₀ then sHit I E w k i v W₀ else 0) -
        ∑ e' ∈ (E i).filter (fun e' => e' ⊆ W₀ ∧ v ∈ e'), w i e' / survPE I E w k e' =
        ((if goodEvt I E w k η i W₀ then 1 / xNorm I E w k i W₀ else 0) - 1) *
          ∑ e' ∈ (E i).filter (fun e' => e' ⊆ W₀ ∧ v ∈ e'), w i e' / survPE I E w k e' := by
      by_cases hF : goodEvt I E w k η i W₀
      · simp only [hF, ↓reduceIte, sHit, ← Finset.sum_div]; ring
      · simp [hF]
    rw [hrew, abs_mul]
    have hfac : |(if goodEvt I E w k η i W₀ then 1 / xNorm I E w k i W₀ else 0) - 1| ≤
        (if goodEvt I E w k η i W₀ then (0 : ℝ) else 1) + 2 * η ^ 33 := by
      by_cases hF : goodEvt I E w k η i W₀
      · simp only [hF, ↓reduceIte, zero_add]
        have hXhalf : 1 / 2 ≤ xNorm I E w k i W₀ := by linarith [(abs_le.mp hF).1]
        have hXpos : 0 < xNorm I E w k i W₀ := by linarith
        rw [show 1 / xNorm I E w k i W₀ - 1 = (1 - xNorm I E w k i W₀) / xNorm I E w k i W₀ by
            field_simp [hXpos.ne'], abs_div, abs_of_pos hXpos, abs_sub_comm, div_le_iff₀ hXpos]
        have hle : |xNorm I E w k i W₀ - 1| ≤ η ^ 33 := hF
        nlinarith [pow_pos hη0 33]
      · simp only [hF, ↓reduceIte]
        rw [show (0 : ℝ) - 1 = -1 by ring, abs_neg, abs_one]; linarith [pow_pos hη0 33]
    have hinner_nn : 0 ≤ ∑ e' ∈ (E i).filter (fun e' => e' ⊆ W₀ ∧ v ∈ e'), w i e' / survPE I E w k e' :=
      Finset.sum_nonneg fun e' he' => div_nonneg (hw_nn k hk i hi e' (Finset.mem_filter.mp he').1)
        (survPE_pos hk.le hw_nn e').le
    have hinner_le : ∑ e' ∈ (E i).filter (fun e' => e' ⊆ W₀ ∧ v ∈ e'), w i e' / survPE I E w k e' ≤
        κ⁻¹ ^ r * ∑ e' ∈ (E i).filter (v ∈ ·), w i e' := by
      have hsub : (E i).filter (fun e' => e' ⊆ W₀ ∧ v ∈ e') ⊆ (E i).filter (v ∈ ·) :=
        fun e' he' => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2.2⟩
      calc _ ≤ ∑ e' ∈ (E i).filter (fun e' => e' ⊆ W₀ ∧ v ∈ e'), κ⁻¹ ^ r * w i e' := by
            refine Finset.sum_le_sum fun e' he' => ?_
            have he'E := (Finset.mem_filter.mp he').1
            obtain ⟨he'V, he'r⟩ := hedge i hi e' he'E
            have hPge : κ ^ r ≤ survPE I E w k e' :=
              (pow_le_pow_of_le_one hκ0.le (by linarith) he'r).trans (survPE_ge_pow hκ0.le hkap he'V)
            have hinv : 1 / survPE I E w k e' ≤ κ⁻¹ ^ r := by
              rw [inv_pow, one_div, inv_le_inv₀ (survPE_pos hk.le hw_nn e') (pow_pos hκ0 r)]; exact hPge
            rw [div_eq_mul_one_div, mul_comm]
            exact mul_le_mul_of_nonneg_right hinv (hw_nn k hk i hi e' he'E)
        _ ≤ ∑ e' ∈ (E i).filter (v ∈ ·), κ⁻¹ ^ r * w i e' :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e' he' _ =>
              mul_nonneg (by positivity) (hw_nn k hk i hi e' (Finset.mem_filter.mp he').1)
        _ = κ⁻¹ ^ r * ∑ e' ∈ (E i).filter (v ∈ ·), w i e' := (Finset.mul_sum _ _ _).symm
    rw [abs_of_nonneg hinner_nn]
    calc _ ≤ ((if goodEvt I E w k η i W₀ then (0 : ℝ) else 1) + 2 * η ^ 33) *
            (κ⁻¹ ^ r * ∑ e' ∈ (E i).filter (v ∈ ·), w i e') :=
          mul_le_mul hfac hinner_le hinner_nn (by positivity)
      _ = _ := by ring
  refine ⟨hS_M, ?_⟩
  have hE_nn : ∀ ω, 0 ≤ ∑ v ∈ e, eTerm I E w k r κ η v (W ω) := fun ω =>
    Finset.sum_nonneg fun v _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i hi => mul_nonneg (by split_ifs <;> positivity)
        (Finset.sum_nonneg fun e' he' => hw_nn k hk i hi e' (Finset.mem_filter.mp he').1))
  have hmark := fprob_markov_on_gt hμ0 (fun ω => e ⊆ W ω) (fun ω _ => hE_nn ω) (pow_pos hη0 16)
  have hsum_le : fexpOn μ (fun ω => e ⊆ W ω) (fun ω => ∑ v ∈ e, eTerm I E w k r κ η v (W ω)) ≤
      fexp μ (fun ω => ∑ v ∈ e, eTerm I E w k r κ η v (W ω)) :=
    Finset.sum_le_sum fun ω _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hμ0 ω) (hE_nn ω)
  have hfexp_E : fexp μ (fun ω => ∑ v ∈ e, eTerm I E w k r κ η v (W ω)) ≤
      3 * (A : ℝ) * D * κ⁻¹ ^ r * η ^ 33 := by
    have hcomm : fexp μ (fun ω => ∑ v ∈ e, eTerm I E w k r κ η v (W ω)) =
        ∑ v ∈ e, fexp μ (fun ω => eTerm I E w k r κ η v (W ω)) := by
      simp only [fexp, Finset.mul_sum]; exact Finset.sum_comm
    rw [hcomm]
    have hEv : ∀ v ∈ e, fexp μ (fun ω => eTerm I E w k r κ η v (W ω)) ≤ 3 * D * κ⁻¹ ^ r * η ^ 33 := by
      intro v hv
      have hexp_eq : fexp μ (fun ω => eTerm I E w k r κ η v (W ω)) =
          κ⁻¹ ^ r * ∑ i ∈ I k, (fprob μ (fun ω => ¬ goodEvt I E w k η i (W ω)) + 2 * η ^ 33) *
            ∑ e' ∈ (E i).filter (v ∈ ·), w i e' := by
        simp only [fexp, eTerm]
        simp_rw [mul_left_comm (μ _) (κ⁻¹ ^ r), ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hrew : ∀ ω : Ω, μ ω * (((if goodEvt I E w k η i (W ω) then (0 : ℝ) else 1) + 2 * η ^ 33) *
            ∑ e' ∈ (E i).filter (v ∈ ·), w i e') =
            ((if ¬ goodEvt I E w k η i (W ω) then μ ω else 0) + μ ω * (2 * η ^ 33)) *
              ∑ e' ∈ (E i).filter (v ∈ ·), w i e' := by
          intro ω; by_cases hF : goodEvt I E w k η i (W ω) <;> simp [hF] <;> ring
        have hsum_i : ∑ ω : Ω, ∑ e' ∈ (E i).filter (v ∈ ·),
            μ ω * (((if goodEvt I E w k η i (W ω) then (0 : ℝ) else 1) + 2 * η ^ 33) * w i e') =
            ∑ ω : Ω, μ ω * (((if goodEvt I E w k η i (W ω) then (0 : ℝ) else 1) + 2 * η ^ 33) *
              ∑ e' ∈ (E i).filter (v ∈ ·), w i e') := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        rw [hsum_i]
        simp_rw [hrew, ← Finset.sum_mul, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, hμ1, one_mul, fprob, Finset.mul_sum]
        convert rfl
      rw [hexp_eq]
      have hsum_d : ∑ i ∈ I k, (fprob μ (fun ω => ¬ goodEvt I E w k η i (W ω)) + 2 * η ^ 33) *
          ∑ e' ∈ (E i).filter (v ∈ ·), w i e' ≤ 3 * η ^ 33 * degI (I k) E w v := by
        rw [degI, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun e' he' => hw_nn k hk i hi e' (Finset.mem_filter.mp he').1)
        have h1 := hPr_notF i hi
        have h2 : 5 * η ^ 34 ≤ η ^ 33 := by rw [pow_succ]; nlinarith [pow_pos hη0 33]
        linarith
      have hd_le : degI (I k) E w v ≤ D := by
        have h1 := hdeg v (heV hv)
        have h2 := (survP_pos_and_le_one hw_nn k hk.le v).2
        nlinarith
      calc κ⁻¹ ^ r * _ ≤ κ⁻¹ ^ r * (3 * η ^ 33 * D) :=
            mul_le_mul_of_nonneg_left (hsum_d.trans (mul_le_mul_of_nonneg_left hd_le (by positivity)))
              (by positivity)
        _ = 3 * D * κ⁻¹ ^ r * η ^ 33 := by ring
    calc ∑ v ∈ e, fexp μ (fun ω => eTerm I E w k r κ η v (W ω))
        ≤ ∑ _v ∈ e, 3 * D * κ⁻¹ ^ r * η ^ 33 := Finset.sum_le_sum hEv
      _ = (e.card : ℝ) * (3 * D * κ⁻¹ ^ r * η ^ 33) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A : ℝ) * (3 * D * κ⁻¹ ^ r * η ^ 33) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show e.card ≤ A by omega)) (by positivity)
      _ = 3 * (A : ℝ) * D * κ⁻¹ ^ r * η ^ 33 := by ring
  have hPe_lb : 1 / 2 * κ ^ e.card ≤ fprob μ (fun ω => e ⊆ W ω) := by
    have h1 := survPE_ge_pow hκ0.le hkap heV
    nlinarith [pow_nonneg hκ0.le e.card]
  have hκ_comb : κ⁻¹ ^ r * κ⁻¹ ^ e.card ≤ κ⁻¹ ^ A := by
    rw [← pow_add]; exact pow_le_pow_right₀ hκinv_ge1 (by omega)
  have hADκ : (A : ℝ) * D * κ⁻¹ ^ r * κ⁻¹ ^ e.card ≤ 1 / (1000 * η) := by
    have hA_sq : (A : ℝ) * D ≤ (A : ℝ) ^ 2 * D :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    calc (A : ℝ) * D * κ⁻¹ ^ r * κ⁻¹ ^ e.card
        = (A : ℝ) * D * (κ⁻¹ ^ r * κ⁻¹ ^ e.card) := by ring
      _ ≤ (A : ℝ) ^ 2 * D * κ⁻¹ ^ A :=
          mul_le_mul hA_sq hκ_comb (by positivity) (by positivity)
      _ ≤ 1 / (1000 * η) := hA2D
  have hκe_pos : 0 < κ ^ e.card := pow_pos hκ0 e.card
  have h3_le : 3 * (A : ℝ) * D * κ⁻¹ ^ r * η ^ 33 ≤
      (6 / 1000) * η ^ 32 * fprob μ (fun ω => e ⊆ W ω) := by
    have hmul := mul_le_mul_of_nonneg_right hADκ (by positivity : 0 ≤ 6 * η ^ 33 * κ ^ e.card)
    have hL : (A : ℝ) * D * κ⁻¹ ^ r * κ⁻¹ ^ e.card * (6 * η ^ 33 * κ ^ e.card) =
        6 * ((A : ℝ) * D * κ⁻¹ ^ r) * η ^ 33 := by
      have hc : κ⁻¹ ^ e.card * κ ^ e.card = 1 := by rw [← mul_pow, inv_mul_cancel₀ hκ0.ne', one_pow]
      calc (A : ℝ) * D * κ⁻¹ ^ r * κ⁻¹ ^ e.card * (6 * η ^ 33 * κ ^ e.card)
          = 6 * ((A : ℝ) * D * κ⁻¹ ^ r) * η ^ 33 * (κ⁻¹ ^ e.card * κ ^ e.card) := by ring
        _ = 6 * ((A : ℝ) * D * κ⁻¹ ^ r) * η ^ 33 := by rw [hc, mul_one]
    have hR : 1 / (1000 * η) * (6 * η ^ 33 * κ ^ e.card) = (6 / 1000) * η ^ 32 * κ ^ e.card := by
      field_simp [hη0.ne']
    nlinarith [hPe_lb, pow_pos hη0 32]
  calc fprob μ (fun ω => e ⊆ W ω ∧ η ^ 16 < ∑ v ∈ e, eTerm I E w k r κ η v (W ω))
      ≤ (3 * (A : ℝ) * D * κ⁻¹ ^ r * η ^ 33) / η ^ 16 :=
        hmark.trans (div_le_div_of_nonneg_right (hsum_le.trans hfexp_E) (by positivity))
    _ ≤ ((6 / 1000) * η ^ 32 * fprob μ (fun ω => e ⊆ W ω)) / η ^ 16 :=
        div_le_div_of_nonneg_right h3_le (by positivity)
    _ = (6 / 1000) * η ^ 16 * fprob μ (fun ω => e ⊆ W ω) := by field_simp [hη0.ne']

set_option maxRecDepth 8192 in
lemma step_M_first_moment
    {V : Finset ℕ} {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)} {w : ℕ → Finset ℕ → ℝ}
    {D η : ℝ} {r A m k : ℕ}
    (hk : k < m) (hD : 1 ≤ D) (hA : 1 ≤ A) (hη0 : 0 < η) (hη_1000 : η ≤ 1 / 1000)
    (hA2D2 : (A : ℝ) ^ 2 * D ^ 2 ≤ 1 / (1000 * η))
    (hedge : ∀ i ∈ I k, ∀ e ∈ E i, e ⊆ V ∧ e.card ≤ r)
    (hw_nn : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, 0 ≤ w i e)
    (hdeg : ∀ v ∈ V, degI (I k) E w v ≤ D * survP I E w k v)
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {W : Ω → Finset ℕ}
    (hIH : ∀ e ⊆ V, e.card + 2 * r * k ≤ A →
      |fprob μ (fun ω => e ⊆ W ω) - survPE I E w k e| ≤ η ^ 100 * survPE I E w k e)
    {e : Finset ℕ} (heV : e ⊆ V) (hecard : e.card + 2 * r * (k + 1) ≤ A)
    {v : ℕ} (hv : v ∈ e) :
    (degI (I k) E w v / survP I E w k v - η ^ 98) * fprob μ (fun ω => e ⊆ W ω) ≤
      fexpOn μ (fun ω => e ⊆ W ω) (fun ω => mTerm I E w k v (W ω)) := by
  have h2rk_eq : 2 * r * (k + 1) = 2 * r * k + 2 * r := by ring
  have hη_le1 : η ≤ 1 := by linarith
  have hη100_half : η ^ 100 ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hη0.le hη_le1 (show 1 ≤ 100 by norm_num)).trans (by linarith)
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  set μ_v : ℝ := degI (I k) E w v / survP I E w k v
  have hPv_pos : 0 < survP I E w k v := (survP_pos_and_le_one hw_nn k hk.le v).1
  have hμv_le : μ_v ≤ D := by rw [div_le_iff₀ hPv_pos]; exact hdeg v (heV hv)
  have hPr_e_bounds : (1 - η ^ 100) * survPE I E w k e ≤ fprob μ (fun ω => e ⊆ W ω) ∧
      fprob μ (fun ω => e ⊆ W ω) ≤ (1 + η ^ 100) * survPE I E w k e := by
    have hih := abs_le.mp (hIH e heV (by omega)); constructor <;> linarith
  have hPr_e_pos : 0 < fprob μ (fun ω => e ⊆ W ω) := by
    have := survPE_pos hk.le hw_nn e; nlinarith [hPr_e_bounds.1]
  have hrat_bounds := ratio_bounds (pow_nonneg hη0.le 100) hη100_half
  have hM1_eq : fexpOn μ (fun ω => e ⊆ W ω) (fun ω => mTerm I E w k v (W ω)) =
      ∑ i ∈ I k, ∑ e' ∈ (E i).filter (v ∈ ·),
        (w i e' / survPE I E w k e') * fprob μ (fun ω => e ∪ e' ⊆ W ω) := by
    have hrew : ∀ ω : Ω, (if e ⊆ W ω then μ ω * mTerm I E w k v (W ω) else 0) =
        ∑ i ∈ I k, ∑ e' ∈ (E i).filter (v ∈ ·),
          if e ∪ e' ⊆ W ω then μ ω * (w i e' / survPE I E w k e') else 0 := by
      intro ω
      by_cases hW : e ⊆ W ω
      · simp only [hW, ↓reduceIte, mTerm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfilt : (E i).filter (fun e' => e' ⊆ W ω ∧ v ∈ e') =
            ((E i).filter (v ∈ ·)).filter (fun e' => e' ⊆ W ω) := by
          ext e'; simp only [Finset.mem_filter]; tauto
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e' _ => by simp [Finset.union_subset_iff, hW]
      · simp only [hW, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun e' _ => ?_
        rw [ite_eq_right]; intro hu; exact hW (Finset.subset_union_left.trans hu)
    simp only [fexpOn]; simp_rw [hrew]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e' _ => ?_
    simp only [fprob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  rw [hM1_eq]
  have hlb1 : (1 - 2 * η ^ 100) * μ_v * fprob μ (fun ω => e ⊆ W ω) ≤
      ∑ i ∈ I k, ∑ e' ∈ (E i).filter (v ∈ ·),
        (w i e' / survPE I E w k e') * fprob μ (fun ω => e ∪ e' ⊆ W ω) := by
    have hlhs : (1 - 2 * η ^ 100) * μ_v * fprob μ (fun ω => e ⊆ W ω) =
        ∑ i ∈ I k, ∑ e' ∈ (E i).filter (v ∈ ·),
          ((1 - 2 * η ^ 100) * w i e' * fprob μ (fun ω => e ⊆ W ω)) * (1 / survP I E w k v) := by
      simp only [μ_v, degI]
      rw [div_eq_mul_one_div]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e' _ => by ring
    rw [hlhs]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun e' he' => ?_
    have he'E := (Finset.mem_filter.mp he').1
    have hve' := (Finset.mem_filter.mp he').2
    obtain ⟨he'V, he'r⟩ := hedge i hi e' he'E
    have hU_card : (e ∪ e').card + 2 * r * k ≤ A := by
      have := Finset.card_union_le e e'; omega
    have hPrU : (1 - η ^ 100) * survPE I E w k (e ∪ e') ≤ fprob μ (fun ω => e ∪ e' ⊆ W ω) := by
      linarith [(abs_le.mp (hIH (e ∪ e') (Finset.union_subset heV he'V) hU_card)).1]
    have hrat_Pr : (1 - 2 * η ^ 100) * (survPE I E w k (e ∪ e') / survPE I E w k e) *
        fprob μ (fun ω => e ⊆ W ω) ≤ fprob μ (fun ω => e ∪ e' ⊆ W ω) := by
      calc _ ≤ ((1 - η ^ 100) / (1 + η ^ 100)) * (survPE I E w k (e ∪ e') / survPE I E w k e) *
              ((1 + η ^ 100) * survPE I E w k e) := by
            have h2 : 0 ≤ survPE I E w k (e ∪ e') / survPE I E w k e :=
              div_nonneg (survPE_pos hk.le hw_nn _).le (survPE_pos hk.le hw_nn _).le
            have h1 : 0 ≤ (1 - η ^ 100) / (1 + η ^ 100) := div_nonneg (by linarith) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hrat_bounds.1 h2)
              hPr_e_bounds.2 hPr_e_pos.le (mul_nonneg h1 h2)
        _ = (1 - η ^ 100) * survPE I E w k (e ∪ e') := by
            have h1 : 1 + η ^ 100 ≠ 0 := by positivity
            have h2 : survPE I E w k e ≠ 0 := (survPE_pos hk.le hw_nn e).ne'
            field_simp [h1, h2]
        _ ≤ fprob μ (fun ω => e ∪ e' ⊆ W ω) := hPrU
    have hPprod : survPE I E w k (e ∪ e') * survPE I E w k (e ∩ e') =
        survPE I E w k e * survPE I E w k e' := Finset.prod_union_inter
    have hPinter : survPE I E w k (e ∩ e') =
        survP I E w k v * survPE I E w k ((e ∩ e').erase v) :=
      (Finset.mul_prod_erase (e ∩ e') (survP I E w k) (Finset.mem_inter.mpr ⟨hv, hve'⟩)).symm
    have hPge1 : 1 / survP I E w k v ≤
        survPE I E w k (e ∪ e') / (survPE I E w k e * survPE I E w k e') := by
      rw [← hPprod, hPinter]
      have h1 : survPE I E w k ((e ∩ e').erase v) ≤ 1 := survPE_le_one hk.le hw_nn _
      have h2 := survPE_pos hk.le hw_nn (e ∪ e')
      have h3 := survPE_pos hk.le hw_nn ((e ∩ e').erase v)
      rw [div_le_div_iff₀ hPv_pos (by positivity)]
      have h4 := mul_le_mul_of_nonneg_left h1 (mul_pos h2 hPv_pos).le
      linarith
    have hfac : 0 ≤ (1 - 2 * η ^ 100) * w i e' * fprob μ (fun ω => e ⊆ W ω) :=
      mul_nonneg (mul_nonneg (by linarith) (hw_nn k hk i hi e' he'E)) hPr_e_pos.le
    calc ((1 - 2 * η ^ 100) * w i e' * fprob μ (fun ω => e ⊆ W ω)) * (1 / survP I E w k v)
        ≤ ((1 - 2 * η ^ 100) * w i e' * fprob μ (fun ω => e ⊆ W ω)) *
            (survPE I E w k (e ∪ e') / (survPE I E w k e * survPE I E w k e')) :=
          mul_le_mul_of_nonneg_left hPge1 hfac
      _ = (w i e' / survPE I E w k e') *
            ((1 - 2 * η ^ 100) * (survPE I E w k (e ∪ e') / survPE I E w k e) *
              fprob μ (fun ω => e ⊆ W ω)) := by ring
      _ ≤ (w i e' / survPE I E w k e') * fprob μ (fun ω => e ∪ e' ⊆ W ω) :=
          mul_le_mul_of_nonneg_left hrat_Pr (div_nonneg (hw_nn k hk i hi e' he'E)
            (survPE_pos hk.le hw_nn e').le)
  have h2D : 2 * μ_v * η ^ 100 ≤ η ^ 98 := by
    have hD_le : D ≤ 1 / (1000 * η) := by
      have hA1 : 1 ≤ (A : ℝ) ^ 2 := by nlinarith
      have hD1 : D ≤ D ^ 2 := by nlinarith
      exact (show D ≤ (A : ℝ) ^ 2 * D ^ 2 by nlinarith).trans hA2D2
    calc 2 * μ_v * η ^ 100 ≤ 2 * (1 / (1000 * η)) * η ^ 100 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hμv_le.trans hD_le) (by norm_num))
            (by positivity)
      _ = 2 * η ^ 99 / 1000 := by field_simp [hη0.ne']
      _ ≤ η ^ 98 := by
          have : η ^ 99 ≤ η ^ 98 := pow_le_pow_of_le_one hη0.le hη_le1 (by norm_num)
          linarith [pow_pos hη0 99]
  nlinarith [hPr_e_pos]

set_option maxRecDepth 8192 in
lemma step_M_second_moment
    {V : Finset ℕ} {I : ℕ → Finset ℕ} {E : ℕ → Finset (Finset ℕ)} {w : ℕ → Finset ℕ → ℝ}
    {D κ δ η : ℝ} {r A m k : ℕ}
    (hk : k < m) (hD : 1 ≤ D) (hr : 1 ≤ r) (hA : 1 ≤ A)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hδ0 : 0 < δ) (hη0 : 0 < η)
    (hη_1000 : η ≤ 1 / 1000) (hA2D : (A : ℝ) ^ 2 * D * κ⁻¹ ^ A ≤ 1 / (1000 * η))
    (hA2D2 : (A : ℝ) ^ 2 * D ^ 2 ≤ 1 / (1000 * η)) (hδ_η : δ ≤ η ^ 1000)
    (hedge : ∀ i ∈ I k, ∀ e ∈ E i, e ⊆ V ∧ e.card ≤ r)
    (hw_nn : ∀ j < m, ∀ i ∈ I j, ∀ e ∈ E i, 0 ≤ w i e)
    (hcodeg : ∀ v ∈ V, ∀ u ∈ V, v ≠ u →
      (∑ i ∈ I k, ∑ e ∈ (E i).filter (fun e => v ∈ e ∧ u ∈ e), w i e) ≤ δ)
    (hdeg : ∀ v ∈ V, degI (I k) E w v ≤ D * survP I E w k v)
    (hkap : ∀ v ∈ V, κ ≤ survP I E w k v)
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {W : Ω → Finset ℕ}
    (hIH : ∀ e ⊆ V, e.card + 2 * r * k ≤ A →
      |fprob μ (fun ω => e ⊆ W ω) - survPE I E w k e| ≤ η ^ 100 * survPE I E w k e)
    {e : Finset ℕ} (heV : e ⊆ V) (hecard : e.card + 2 * r * (k + 1) ≤ A)
    {v : ℕ} (hv : v ∈ e) :
    fexpOn μ (fun ω => e ⊆ W ω) (fun ω => (mTerm I E w k v (W ω)) ^ 2) ≤
      ((degI (I k) E w v / survP I E w k v) ^ 2 + η ^ 98) * fprob μ (fun ω => e ⊆ W ω) := by
  have h2rk_eq : 2 * r * (k + 1) = 2 * r * k + 2 * r := by ring
  have hη_le1 : η ≤ 1 := by linarith
  have hη100_half : η ^ 100 ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hη0.le hη_le1 (show 1 ≤ 100 by norm_num)).trans (by linarith)
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hκinv_ge1 : 1 ≤ κ⁻¹ := by rw [one_le_inv₀ hκ0]; linarith
  have h2r_le_A : 2 * r ≤ A := by omega
  have hrR : (r : ℝ) ≤ A := by exact_mod_cast (show r ≤ A by omega)
  have hκinv_2r : κ⁻¹ ^ (2 * r) ≤ κ⁻¹ ^ A := pow_le_pow_right₀ hκinv_ge1 h2r_le_A
  set μ_v : ℝ := degI (I k) E w v / survP I E w k v
  have hPv_pos : 0 < survP I E w k v := (survP_pos_and_le_one hw_nn k hk.le v).1
  have hμv_nn : 0 ≤ μ_v := div_nonneg (degI_nonneg (hw_nn k hk) v) hPv_pos.le
  have hμv_le : μ_v ≤ D := by rw [div_le_iff₀ hPv_pos]; exact hdeg v (heV hv)
  have hPr_e_bounds : (1 - η ^ 100) * survPE I E w k e ≤ fprob μ (fun ω => e ⊆ W ω) ∧
      fprob μ (fun ω => e ⊆ W ω) ≤ (1 + η ^ 100) * survPE I E w k e := by
    have hih := abs_le.mp (hIH e heV (by omega)); constructor <;> linarith
  have hPr_e_pos : 0 < fprob μ (fun ω => e ⊆ W ω) := by
    have := survPE_pos hk.le hw_nn e; nlinarith [hPr_e_bounds.1]
  have hrat_bounds := ratio_bounds (pow_nonneg hη0.le 100) hη100_half
  have hM2_eq : fexpOn μ (fun ω => e ⊆ W ω) (fun ω => (mTerm I E w k v (W ω)) ^ 2) =
      ∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
        ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
          (w i₁ e₁ * w i₂ e₂ / (survPE I E w k e₁ * survPE I E w k e₂)) *
            fprob μ (fun ω => e ∪ e₁ ∪ e₂ ⊆ W ω) := by
    have hrew : ∀ ω : Ω, (if e ⊆ W ω then μ ω * (mTerm I E w k v (W ω)) ^ 2 else 0) =
        ∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
          ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
            if e ∪ e₁ ∪ e₂ ⊆ W ω then
              μ ω * (w i₁ e₁ * w i₂ e₂ / (survPE I E w k e₁ * survPE I E w k e₂))
            else 0 := by
      intro ω
      by_cases hW : e ⊆ W ω
      · simp only [hW, ↓reduceIte, sq, mTerm]
        have hMrew : ∀ i, ∑ e' ∈ (E i).filter (fun e' => e' ⊆ W ω ∧ v ∈ e'),
            w i e' / survPE I E w k e' =
            ∑ e' ∈ (E i).filter (v ∈ ·), if e' ⊆ W ω then w i e' / survPE I E w k e' else 0 := by
          intro i
          have : (E i).filter (fun e' => e' ⊆ W ω ∧ v ∈ e') =
              ((E i).filter (v ∈ ·)).filter (fun e' => e' ⊆ W ω) := by
            ext e'; simp only [Finset.mem_filter]; tauto
          rw [this, Finset.sum_filter]
        simp_rw [hMrew, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun e₁ _ =>
          Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun e₂ _ => ?_
        by_cases h1 : e₁ ⊆ W ω
        · by_cases h2 : e₂ ⊆ W ω
          · simp only [h1, h2, hW, Finset.union_subset_iff, and_self, ↓reduceIte]; ring
          · simp only [h1, h2, hW, Finset.union_subset_iff, and_false, ↓reduceIte, mul_zero]
        · simp only [h1, hW, Finset.union_subset_iff, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
      · simp only [hW, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        rw [ite_eq_right]; intro hu
        exact hW (Finset.subset_union_left.trans (Finset.subset_union_left.trans hu))
    simp only [fexpOn]; simp_rw [hrew]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e₂ _ => ?_
    simp only [fprob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  rw [hM2_eq]
  have hterm : (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
      ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
        (w i₁ e₁ * w i₂ e₂ / (survPE I E w k e₁ * survPE I E w k e₂)) *
          fprob μ (fun ω => e ∪ e₁ ∪ e₂ ⊆ W ω)) ≤
      (1 + 4 * η ^ 100) * fprob μ (fun ω => e ⊆ W ω) * (1 / survP I E w k v ^ 2) *
      (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
        ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
          w i₁ e₁ * w i₂ e₂ *
            (1 + κ⁻¹ ^ (2 * (r - 1)) *
              ((∑ u ∈ e.erase v, if u ∈ e₁.erase v then (1 : ℝ) else 0) +
               (∑ u ∈ e.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0) +
               (∑ u ∈ e₁.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0)))) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i₁ hi₁ => Finset.sum_le_sum fun e₁ he₁ =>
      Finset.sum_le_sum fun i₂ hi₂ => Finset.sum_le_sum fun e₂ he₂ => ?_
    have he₁E := (Finset.mem_filter.mp he₁).1
    have hve₁ := (Finset.mem_filter.mp he₁).2
    have he₂E := (Finset.mem_filter.mp he₂).1
    have hve₂ := (Finset.mem_filter.mp he₂).2
    obtain ⟨he₁V, he₁r⟩ := hedge i₁ hi₁ e₁ he₁E
    obtain ⟨he₂V, he₂r⟩ := hedge i₂ hi₂ e₂ he₂E
    have hU_card : (e ∪ e₁ ∪ e₂).card + 2 * r * k ≤ A := by
      have h1 := Finset.card_union_le (e ∪ e₁) e₂
      have h2 := Finset.card_union_le e e₁
      omega
    have hPr_le : fprob μ (fun ω => e ∪ e₁ ∪ e₂ ⊆ W ω) ≤
        (1 + 4 * η ^ 100) * fprob μ (fun ω => e ⊆ W ω) *
          (survPE I E w k (e ∪ e₁ ∪ e₂) / survPE I E w k e) := by
      have hih := (abs_le.mp (hIH (e ∪ e₁ ∪ e₂) (Finset.union_subset (Finset.union_subset heV he₁V) he₂V) hU_card)).2
      calc fprob μ (fun ω => e ∪ e₁ ∪ e₂ ⊆ W ω)
          ≤ (1 + η ^ 100) * survPE I E w k (e ∪ e₁ ∪ e₂) := by linarith
        _ = ((1 + η ^ 100) / (1 - η ^ 100)) * ((1 - η ^ 100) * survPE I E w k e) *
              (survPE I E w k (e ∪ e₁ ∪ e₂) / survPE I E w k e) := by
            have h1 : 1 - η ^ 100 ≠ 0 := by linarith
            have h2 : survPE I E w k e ≠ 0 := (survPE_pos hk.le hw_nn e).ne'
            field_simp [h1, h2]
        _ ≤ (1 + 4 * η ^ 100) * fprob μ (fun ω => e ⊆ W ω) *
              (survPE I E w k (e ∪ e₁ ∪ e₂) / survPE I E w k e) := by
            refine mul_le_mul_of_nonneg_right ?_
              (div_nonneg (survPE_pos hk.le hw_nn _).le (survPE_pos hk.le hw_nn _).le)
            exact mul_le_mul hrat_bounds.2 hPr_e_bounds.1
              (mul_nonneg (by linarith) (survPE_pos hk.le hw_nn _).le) (by positivity)
    have htr := survPE_triple_ratio hk.le hw_nn hv hve₁ hve₂
    have hc12 : (e₁.erase v).card + (e₂.erase v).card ≤ 2 * (r - 1) := by
      rw [Finset.card_erase_of_mem hve₁, Finset.card_erase_of_mem hve₂]; omega
    have htri_ub := inv_survPE_triple_le (f := e.erase v) hκ0 (by linarith) hk.le hw_nn hkap
      (Finset.erase_subset v e₁ |>.trans he₁V) (Finset.erase_subset v e₂ |>.trans he₂V) hc12
    have hww_nn : 0 ≤ w i₁ e₁ * w i₂ e₂ :=
      mul_nonneg (hw_nn k hk i₁ hi₁ e₁ he₁E) (hw_nn k hk i₂ hi₂ e₂ he₂E)
    calc (w i₁ e₁ * w i₂ e₂ / (survPE I E w k e₁ * survPE I E w k e₂)) *
          fprob μ (fun ω => e ∪ e₁ ∪ e₂ ⊆ W ω)
        ≤ (w i₁ e₁ * w i₂ e₂ / (survPE I E w k e₁ * survPE I E w k e₂)) *
            ((1 + 4 * η ^ 100) * fprob μ (fun ω => e ⊆ W ω) *
              (survPE I E w k (e ∪ e₁ ∪ e₂) / survPE I E w k e)) :=
          mul_le_mul_of_nonneg_left hPr_le
            (div_nonneg hww_nn (mul_pos (survPE_pos hk.le hw_nn e₁) (survPE_pos hk.le hw_nn e₂)).le)
      _ = (1 + 4 * η ^ 100) * fprob μ (fun ω => e ⊆ W ω) * (w i₁ e₁ * w i₂ e₂) *
            (survPE I E w k (e ∪ e₁ ∪ e₂) /
              (survPE I E w k e * survPE I E w k e₁ * survPE I E w k e₂)) := by ring
      _ = (1 + 4 * η ^ 100) * fprob μ (fun ω => e ⊆ W ω) * (1 / survP I E w k v ^ 2) *
            (w i₁ e₁ * w i₂ e₂ *
              (1 / (survPE I E w k ((e₁.erase v) ∩ (e₂.erase v)) *
                survPE I E w k ((e.erase v) ∩ ((e₁.erase v) ∪ (e₂.erase v)))))) := by
          rw [htr]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri_ub hww_nn) (by positivity)
  have hquad : (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
      ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
        w i₁ e₁ * w i₂ e₂ *
          (1 + κ⁻¹ ^ (2 * (r - 1)) *
            ((∑ u ∈ e.erase v, if u ∈ e₁.erase v then (1 : ℝ) else 0) +
             (∑ u ∈ e.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0) +
             (∑ u ∈ e₁.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0)))) ≤
      degI (I k) E w v ^ 2 + κ⁻¹ ^ (2 * (r - 1)) * (3 * D * (A : ℝ) * δ) := by
    have hsplit : ∀ i₁ e₁ i₂ e₂,
        w i₁ e₁ * w i₂ e₂ *
          (1 + κ⁻¹ ^ (2 * (r - 1)) *
            ((∑ u ∈ e.erase v, if u ∈ e₁.erase v then (1 : ℝ) else 0) +
             (∑ u ∈ e.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0) +
             (∑ u ∈ e₁.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0))) =
        w i₁ e₁ * w i₂ e₂ +
        κ⁻¹ ^ (2 * (r - 1)) *
          ((w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e.erase v, if u ∈ e₁.erase v then (1 : ℝ) else 0) +
           (w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0) +
           (w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e₁.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0)) := by
      intros; ring
    simp_rw [hsplit]
    have hadd_all : (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
        ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
          (w i₁ e₁ * w i₂ e₂ +
            κ⁻¹ ^ (2 * (r - 1)) *
              ((w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e.erase v, if u ∈ e₁.erase v then (1 : ℝ) else 0) +
               (w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0) +
               (w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e₁.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0)))) =
        (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·), ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·), w i₁ e₁ * w i₂ e₂) +
        κ⁻¹ ^ (2 * (r - 1)) *
          ((∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·), ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
              w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e.erase v, if u ∈ e₁.erase v then (1 : ℝ) else 0) +
           (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·), ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
              w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0) +
           (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·), ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
              w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e₁.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0)) := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      have hpull : ∀ (f : ℕ → Finset ℕ → ℕ → Finset ℕ → ℝ),
          (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·), ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
            κ⁻¹ ^ (2 * (r - 1)) * f i₁ e₁ i₂ e₂) =
          κ⁻¹ ^ (2 * (r - 1)) *
            ∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·), ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
              f i₁ e₁ i₂ e₂ := by
        intro f
        simp_rw [← Finset.mul_sum]
      rw [hpull]
      congr 1
      simp_rw [Finset.sum_add_distrib]
    rw [hadd_all]
    have hmain_sq : (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
        ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·), w i₁ e₁ * w i₂ e₂) =
        degI (I k) E w v ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq, degI]
    have hd_le_D : degI (I k) E w v ≤ D := by
      have := hdeg v (heV hv); have := (survP_pos_and_le_one hw_nn k hk.le v).2; nlinarith
    have hcodeg_u : ∀ u, u ∈ V → v ≠ u →
        ∑ i ∈ I k, ∑ e' ∈ (E i).filter (v ∈ ·), w i e' * (if u ∈ e'.erase v then (1 : ℝ) else 0) ≤ δ := by
      intro u huV huv
      calc ∑ i ∈ I k, ∑ e' ∈ (E i).filter (v ∈ ·), w i e' * (if u ∈ e'.erase v then (1 : ℝ) else 0)
          = ∑ i ∈ I k, ∑ e' ∈ (E i).filter (fun e' => v ∈ e' ∧ u ∈ e'), w i e' := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hrew : ∀ e' ∈ (E i).filter (v ∈ ·),
                w i e' * (if u ∈ e'.erase v then (1 : ℝ) else 0) = if u ∈ e' then w i e' else 0 :=
              fun e' _ => by simp [Finset.mem_erase, huv.symm]
            rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
            congr 1; ext e'; simp only [Finset.mem_filter]; tauto
        _ ≤ δ := hcodeg v (heV hv) u huV huv
    have hsum_u_e : ∑ u ∈ e.erase v, ∑ i ∈ I k, ∑ e' ∈ (E i).filter (v ∈ ·),
        w i e' * (if u ∈ e'.erase v then (1 : ℝ) else 0) ≤ (A : ℝ) * δ := by
      calc _ ≤ ∑ _u ∈ e.erase v, δ := Finset.sum_le_sum fun u hu =>
            hcodeg_u u (heV (Finset.mem_of_mem_erase hu)) (Finset.ne_of_mem_erase hu).symm
        _ = ((e.erase v).card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A : ℝ) * δ := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_erase_le.trans (show e.card ≤ A by omega))) hδ0.le
    have hsum_u_nn : 0 ≤ ∑ u ∈ e.erase v, ∑ i ∈ I k, ∑ e' ∈ (E i).filter (v ∈ ·),
        w i e' * (if u ∈ e'.erase v then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun i hi =>
        Finset.sum_nonneg fun e' he' => mul_nonneg (hw_nn k hk i hi e' (Finset.mem_filter.mp he').1)
          (by split_ifs <;> norm_num)
    have hT1 : (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
        ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
          w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e.erase v, if u ∈ e₁.erase v then (1 : ℝ) else 0) ≤
        D * (A : ℝ) * δ := by
      have hrew : (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
          ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
            w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e.erase v, if u ∈ e₁.erase v then (1 : ℝ) else 0) =
          degI (I k) E w v * ∑ u ∈ e.erase v, ∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
            w i₁ e₁ * (if u ∈ e₁.erase v then (1 : ℝ) else 0) := by
        have h1 : ∀ i₁ e₁, (∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
            w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e.erase v, if u ∈ e₁.erase v then (1 : ℝ) else 0) =
            degI (I k) E w v * (∑ u ∈ e.erase v, w i₁ e₁ * (if u ∈ e₁.erase v then (1 : ℝ) else 0)) := by
          intro i₁ e₁
          rw [← Finset.mul_sum]
          have : ∀ i₂ e₂, w i₁ e₁ * w i₂ e₂ * (∑ u ∈ e.erase v, if u ∈ e₁.erase v then (1 : ℝ) else 0) =
              w i₂ e₂ * (w i₁ e₁ * ∑ u ∈ e.erase v, if u ∈ e₁.erase v then (1 : ℝ) else 0) := by intros; ring
          simp_rw [this, ← Finset.sum_mul, degI]
        simp_rw [h1]
        have hpull : (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
            degI (I k) E w v * ∑ u ∈ e.erase v, w i₁ e₁ * (if u ∈ e₁.erase v then (1 : ℝ) else 0)) =
            degI (I k) E w v * ∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
              ∑ u ∈ e.erase v, w i₁ e₁ * (if u ∈ e₁.erase v then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₁ _ => (Finset.mul_sum _ _ _).symm
        rw [hpull]
        congr 1
        have hswap : ∀ i₁ ∈ I k, (∑ e₁ ∈ (E i₁).filter (v ∈ ·), ∑ u ∈ e.erase v,
            w i₁ e₁ * (if u ∈ e₁.erase v then (1 : ℝ) else 0)) =
            ∑ u ∈ e.erase v, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
            w i₁ e₁ * (if u ∈ e₁.erase v then (1 : ℝ) else 0) := fun i₁ _ => Finset.sum_comm
        rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      rw [hrew]; calc _ ≤ D * ((A : ℝ) * δ) := mul_le_mul hd_le_D hsum_u_e hsum_u_nn (by positivity)
        _ = D * (A : ℝ) * δ := by ring
    have hT2 : (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
        ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
          w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0) ≤
        D * (A : ℝ) * δ := by
      have hrew : (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
          ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
            w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0) =
          degI (I k) E w v * ∑ u ∈ e.erase v, ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
            w i₂ e₂ * (if u ∈ e₂.erase v then (1 : ℝ) else 0) := by
        have h1 : ∀ i₁ e₁, (∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
            w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0) =
            w i₁ e₁ * ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
              ∑ u ∈ e.erase v, w i₂ e₂ * (if u ∈ e₂.erase v then (1 : ℝ) else 0) := by
          intro i₁ e₁
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₂ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
        simp_rw [h1, ← Finset.sum_mul, degI]; congr 1
        have hswap : ∀ i₂ ∈ I k, (∑ e₂ ∈ (E i₂).filter (v ∈ ·), ∑ u ∈ e.erase v,
            w i₂ e₂ * (if u ∈ e₂.erase v then (1 : ℝ) else 0)) =
            ∑ u ∈ e.erase v, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
            w i₂ e₂ * (if u ∈ e₂.erase v then (1 : ℝ) else 0) := fun i₂ _ => Finset.sum_comm
        rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      rw [hrew]; calc _ ≤ D * ((A : ℝ) * δ) := mul_le_mul hd_le_D hsum_u_e hsum_u_nn (by positivity)
        _ = D * (A : ℝ) * δ := by ring
    have hT3 : (∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·),
        ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
          w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e₁.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0) ≤
        D * (A : ℝ) * δ := by
      calc _ ≤ ∑ i₁ ∈ I k, ∑ e₁ ∈ (E i₁).filter (v ∈ ·), w i₁ e₁ * ((r : ℝ) * δ) := by
            refine Finset.sum_le_sum fun i₁ hi₁ => Finset.sum_le_sum fun e₁ he₁ => ?_
            have he₁E := (Finset.mem_filter.mp he₁).1
            obtain ⟨he₁V, he₁r⟩ := hedge i₁ hi₁ e₁ he₁E
            have hinner : (∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
                w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e₁.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0) =
                w i₁ e₁ * ∑ u ∈ e₁.erase v, ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
                  w i₂ e₂ * (if u ∈ e₂.erase v then (1 : ℝ) else 0) := by
              have h1 : (∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
                  w i₁ e₁ * w i₂ e₂ * ∑ u ∈ e₁.erase v, if u ∈ e₂.erase v then (1 : ℝ) else 0) =
                  w i₁ e₁ * ∑ i₂ ∈ I k, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
                    ∑ u ∈ e₁.erase v, w i₂ e₂ * (if u ∈ e₂.erase v then (1 : ℝ) else 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i₂ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun e₂ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => by ring
              rw [h1]; congr 1
              have hswap : ∀ i₂ ∈ I k, (∑ e₂ ∈ (E i₂).filter (v ∈ ·), ∑ u ∈ e₁.erase v,
                  w i₂ e₂ * (if u ∈ e₂.erase v then (1 : ℝ) else 0)) =
                  ∑ u ∈ e₁.erase v, ∑ e₂ ∈ (E i₂).filter (v ∈ ·),
                  w i₂ e₂ * (if u ∈ e₂.erase v then (1 : ℝ) else 0) := fun i₂ _ => Finset.sum_comm
              rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
            rw [hinner]
            refine mul_le_mul_of_nonneg_left ?_ (hw_nn k hk i₁ hi₁ e₁ he₁E)
            calc _ ≤ ∑ _u ∈ e₁.erase v, δ := Finset.sum_le_sum fun u hu =>
                  hcodeg_u u (he₁V (Finset.mem_of_mem_erase hu)) (Finset.ne_of_mem_erase hu).symm
              _ = ((e₁.erase v).card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (r : ℝ) * δ := mul_le_mul_of_nonneg_right
                  (by exact_mod_cast (Finset.card_erase_le.trans he₁r)) hδ0.le
        _ = degI (I k) E w v * ((r : ℝ) * δ) := by simp_rw [← Finset.sum_mul, degI]
        _ ≤ D * ((A : ℝ) * δ) :=
            mul_le_mul hd_le_D (mul_le_mul_of_nonneg_right hrR hδ0.le) (by positivity) (by positivity)
        _ = D * (A : ℝ) * δ := by ring
    rw [hmain_sq]
    have hpos : 0 ≤ κ⁻¹ ^ (2 * (r - 1)) := by positivity
    exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith [hT1, hT2, hT3]) hpos) _
  have hinv_Pv2 : 1 / survP I E w k v ^ 2 ≤ κ⁻¹ ^ 2 := by
    rw [inv_pow, one_div, inv_le_inv₀ (sq_pos_of_pos hPv_pos) (sq_pos_of_pos hκ0)]
    exact pow_le_pow_left₀ hκ0.le (hkap v (heV hv)) 2
  have hquad_err : (1 / survP I E w k v ^ 2) * (κ⁻¹ ^ (2 * (r - 1)) * (3 * D * (A : ℝ) * δ)) ≤ η ^ 100 := by
    have h2r_eq : 2 + 2 * (r - 1) = 2 * r := by omega
    have h1 : (1 / survP I E w k v ^ 2) * κ⁻¹ ^ (2 * (r - 1)) ≤ κ⁻¹ ^ (2 * r) := by
      calc _ ≤ κ⁻¹ ^ 2 * κ⁻¹ ^ (2 * (r - 1)) := mul_le_mul_of_nonneg_right hinv_Pv2 (by positivity)
        _ = κ⁻¹ ^ (2 * r) := by rw [← pow_add, h2r_eq]
    have hAD_sq : (A : ℝ) * D ≤ (A : ℝ) ^ 2 * D :=
      mul_le_mul_of_nonneg_right (by rw [sq]; exact le_mul_of_one_le_left (by positivity) hAR) (by linarith)
    have h2 : κ⁻¹ ^ (2 * r) * (3 * D * (A : ℝ)) ≤ 3 * (1 / (1000 * η)) := by
      calc κ⁻¹ ^ (2 * r) * (3 * D * (A : ℝ)) = 3 * ((A : ℝ) * D * κ⁻¹ ^ (2 * r)) := by ring
        _ ≤ 3 * ((A : ℝ) ^ 2 * D * κ⁻¹ ^ A) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hAD_sq hκinv_2r (by positivity) (by positivity)) (by norm_num)
        _ ≤ 3 * (1 / (1000 * η)) := mul_le_mul_of_nonneg_left hA2D (by norm_num)
    calc (1 / survP I E w k v ^ 2) * (κ⁻¹ ^ (2 * (r - 1)) * (3 * D * (A : ℝ) * δ))
        = ((1 / survP I E w k v ^ 2) * κ⁻¹ ^ (2 * (r - 1))) * (3 * D * (A : ℝ)) * δ := by ring
      _ ≤ κ⁻¹ ^ (2 * r) * (3 * D * (A : ℝ)) * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hδ0.le
      _ ≤ 3 * (1 / (1000 * η)) * η ^ 1000 := mul_le_mul h2 hδ_η hδ0.le (by positivity)
      _ = 3 * η ^ 999 / 1000 := by field_simp [hη0.ne']
      _ ≤ η ^ 100 := by
          have : η ^ 999 ≤ η ^ 100 := pow_le_pow_of_le_one hη0.le hη_le1 (by norm_num)
          linarith [pow_pos hη0 999]
  have hdiv_sq : (1 / survP I E w k v ^ 2) * degI (I k) E w v ^ 2 = μ_v ^ 2 := by
    simp only [μ_v, div_pow]; ring
  have hD2_err : (4 * μ_v ^ 2 + 2) * η ^ 100 ≤ η ^ 98 := by
    have h1 : 4 * μ_v ^ 2 + 2 ≤ 6 * ((A : ℝ) ^ 2 * D ^ 2) := by
      have hμ2 : μ_v ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hμv_nn hμv_le 2
      have hA2 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := one_le_pow₀ hAR
      have hD2 : (1 : ℝ) ≤ D ^ 2 := one_le_pow₀ hD
      have hAD2 : D ^ 2 ≤ (A : ℝ) ^ 2 * D ^ 2 := le_mul_of_one_le_left (sq_nonneg D) hA2
      have hAD2_1 : (1 : ℝ) ≤ (A : ℝ) ^ 2 * D ^ 2 := hD2.trans hAD2
      linarith
    calc (4 * μ_v ^ 2 + 2) * η ^ 100
        ≤ 6 * (1 / (1000 * η)) * η ^ 100 :=
          mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left hA2D2 (by norm_num))) (by positivity)
      _ = 6 * η ^ 99 / 1000 := by field_simp [hη0.ne']
      _ ≤ η ^ 98 := by
          have : η ^ 99 ≤ η ^ 98 := pow_le_pow_of_le_one hη0.le hη_le1 (by norm_num)
          linarith [pow_pos hη0 99]
  have hη100_sq : 4 * (η ^ 100) ^ 2 ≤ η ^ 100 := by
    have h100 : η ^ 100 ≤ 1 / 1000 :=
      (pow_le_pow_of_le_one hη0.le hη_le1 (show 1 ≤ 100 by norm_num)).trans (by simpa using hη_1000)
    have h4 : 4 * η ^ 100 ≤ 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right h4 (pow_nonneg hη0.le 100)
    linarith [show (4 * η ^ 100) * η ^ 100 = 4 * (η ^ 100) ^ 2 by ring]
  calc _ ≤ (1 + 4 * η ^ 100) * fprob μ (fun ω => e ⊆ W ω) * (1 / survP I E w k v ^ 2) *
          (degI (I k) E w v ^ 2 + κ⁻¹ ^ (2 * (r - 1)) * (3 * D * (A : ℝ) * δ)) :=
        hterm.trans (mul_le_mul_of_nonneg_left hquad (by positivity))
    _ = (1 + 4 * η ^ 100) * fprob μ (fun ω => e ⊆ W ω) *
          ((1 / survP I E w k v ^ 2) * degI (I k) E w v ^ 2 +
           (1 / survP I E w k v ^ 2) * (κ⁻¹ ^ (2 * (r - 1)) * (3 * D * (A : ℝ) * δ))) := by ring
    _ ≤ (1 + 4 * η ^ 100) * fprob μ (fun ω => e ⊆ W ω) * (μ_v ^ 2 + η ^ 100) := by
        rw [hdiv_sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((1 + 4 * η ^ 100) * (μ_v ^ 2 + η ^ 100)) * fprob μ (fun ω => e ⊆ W ω) := by ring
    _ ≤ (μ_v ^ 2 + η ^ 98) * fprob μ (fun ω => e ⊆ W ω) := by
        refine mul_le_mul_of_nonneg_right ?_ hPr_e_pos.le
        have hstep : (1 + 4 * η ^ 100) * (μ_v ^ 2 + η ^ 100) =
            μ_v ^ 2 + (4 * μ_v ^ 2 + 1) * η ^ 100 + 4 * (η ^ 100) ^ 2 := by ring
        linarith

end Erdos687FgkmtH3
end FgkmtInput13
