import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.Fn

/-!
Configuration sums, combinatorial part.

For a set `V` containing the top `y`, the sum `G(y, V) = Σ_{P ∈ cfgs g y} ∏_{x ∈ elems P \ V} p x`
is bounded by `Σ_{m ∈ (y, 2y]} r(m) (e(m) + D(m))^g`, where `r(m)` is the weight of the pair
through `y`, `e(m)` collects pairs meeting `V` and `D(m)` is the full pair sum.
-/

namespace PliegoCfg

open Finset PliegoProb PliegoDeletion PliegoFn

lemma sum_biUnion_le_of_nonneg {ι β : Type*} [DecidableEq β] (s : Finset ι) (t : ι → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
    linarith

/-- The two-element (or one-element) set of a pair. -/
def pset (q : ℕ × ℕ) : Finset ℕ := {q.1, q.2}

lemma mem_prs {m : ℕ} {q : ℕ × ℕ} : q ∈ prs m ↔ 1 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.1 + q.2 = m := by
  unfold prs
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

lemma prs_disj {m : ℕ} {q q' : ℕ × ℕ} (hq : q ∈ prs m) (hq' : q' ∈ prs m) (hne : q ≠ q') :
    Disjoint (pset q) (pset q') := by
  rw [mem_prs] at hq hq'
  unfold pset
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  apply hne
  obtain ⟨a, b⟩ := q
  obtain ⟨a', b'⟩ := q'
  simp only at hq hq' hx hx'
  rw [Prod.mk.injEq]
  omega

lemma elems_eq (P : Finset (ℕ × ℕ)) : elems P = P.biUnion pset := rfl

lemma prod_elems_sdiff (p : ℕ → ℝ) {m : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ⊆ prs m)
    (V : Finset ℕ) :
    ∏ x ∈ elems P \ V, p x = ∏ q ∈ P, ∏ x ∈ pset q \ V, p x := by
  classical
  have he : elems P \ V = P.biUnion (fun q => pset q \ V) := by
    ext x
    simp only [elems_eq, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨q, hq, hx⟩, hxV⟩; exact ⟨q, hq, hx, hxV⟩
    · rintro ⟨q, hq, hx, hxV⟩; exact ⟨⟨q, hq, hx⟩, hxV⟩
  rw [he, Finset.prod_biUnion]
  intro q hq q' hq' hne
  exact Finset.disjoint_of_subset_left Finset.sdiff_subset
    (Finset.disjoint_of_subset_right Finset.sdiff_subset (prs_disj (hP hq) (hP hq') hne))

/-- Sum over `(g+1)`-subsets containing `q0`. -/
lemma sum_contain_le {β : Type*} [DecidableEq β] (A : Finset β) (f : β → ℝ)
    (hf : ∀ x, 0 ≤ f x) (q0 : β) (g : ℕ) :
    ∑ P ∈ (A.powersetCard (g + 1)).filter (fun P => q0 ∈ P), ∏ q ∈ P, f q ≤
      f q0 * (∑ q ∈ A, f q) ^ g := by
  classical
  have h1 : ∀ P ∈ (A.powersetCard (g + 1)).filter (fun P => q0 ∈ P),
      ∏ q ∈ P, f q = f q0 * ∏ q ∈ P.erase q0, f q := by
    intro P hP
    exact (Finset.mul_prod_erase P f (Finset.mem_filter.mp hP).2).symm
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hf q0)
  have hinj : Set.InjOn (fun P => P.erase q0)
      ((A.powersetCard (g + 1)).filter (fun P => q0 ∈ P) : Set (Finset β)) := by
    intro P hP P' hP' h
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hP hP'
    have e1 := Finset.insert_erase hP.2
    have e2 := Finset.insert_erase hP'.2
    simp only at h
    rw [← e1, ← e2, h]
  rw [← Finset.sum_image (f := fun Q => ∏ q ∈ Q, f q) hinj]
  calc _ ≤ ∑ Q ∈ A.powersetCard g, ∏ q ∈ Q, f q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro Q hQ
          rw [Finset.mem_image] at hQ
          obtain ⟨P, hP, rfl⟩ := hQ
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hP
          rw [Finset.mem_powersetCard]
          refine ⟨(Finset.erase_subset _ _).trans hP.1.1, ?_⟩
          rw [Finset.card_erase_of_mem hP.2, hP.1.2]; rfl
        · intro Q _ _; exact Finset.prod_nonneg (fun q _ => hf q)
    _ ≤ (g.factorial : ℝ) * ∑ Q ∈ A.powersetCard g, ∏ q ∈ Q, f q := by
        have : (1 : ℝ) ≤ g.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h0 : 0 ≤ ∑ Q ∈ A.powersetCard g, ∏ q ∈ Q, f q :=
          Finset.sum_nonneg (fun Q _ => Finset.prod_nonneg (fun q _ => hf q))
        nlinarith
    _ ≤ _ := factorial_mul_esymm_le f hf A g

variable {p : ℕ → ℝ}

/-- Weight of the pair through `v` at sum `m` (relative to `V`). -/
noncomputable def rw' (p : ℕ → ℝ) (V : Finset ℕ) (m v : ℕ) : ℝ := by
  classical exact if m - v ∈ V then 1 else p (m - v)

/-- Pairs meeting `V`. -/
noncomputable def ev (p : ℕ → ℝ) (V : Finset ℕ) (m : ℕ) : ℝ := ∑ v ∈ V, rw' p V m v

/-- Full pair sum. -/
noncomputable def dsum (p : ℕ → ℝ) (m : ℕ) : ℝ := ∑ q ∈ prs m, ∏ x ∈ pset q, p x

lemma rw'_nonneg (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (V : Finset ℕ) (m v : ℕ) : 0 ≤ rw' p V m v := by
  unfold rw'; split_ifs <;> [norm_num; exact (hp _).1]

lemma rw'_le_one (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (V : Finset ℕ) (m v : ℕ) : rw' p V m v ≤ 1 := by
  unfold rw'; split_ifs <;> [norm_num; exact (hp _).2]

lemma prod_le_of_mem (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) :
    ∏ x ∈ A, p x ≤ p a := by
  classical
  rw [← Finset.mul_prod_erase A p ha]
  have h1 : ∏ x ∈ A.erase a, p x ≤ 1 :=
    Finset.prod_le_one₀ (fun x _ => (hp x).1) (fun x _ => (hp x).2)
  have h0 : 0 ≤ ∏ x ∈ A.erase a, p x := Finset.prod_nonneg (fun x _ => (hp x).1)
  nlinarith [(hp a).1, (hp a).2]

lemma prod_le_one' (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (A : Finset ℕ) : ∏ x ∈ A, p x ≤ 1 :=
  Finset.prod_le_one₀ (fun x _ => (hp x).1) (fun x _ => (hp x).2)

/-- A pair through `v ∈ V` has weight at most `rw' p V m v`. -/
lemma pair_wt_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (V : Finset ℕ) {m : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ prs m) {v : ℕ} (hv : v ∈ pset q) :
    ∏ x ∈ pset q \ V, p x ≤ rw' p V m v := by
  classical
  rw [mem_prs] at hq
  have hpart : m - v ∈ pset q := by
    unfold pset at hv ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    omega
  unfold rw'
  split_ifs with h
  · exact prod_le_one' hp _
  · exact prod_le_of_mem hp (Finset.mem_sdiff.mpr ⟨hpart, h⟩)

/-- The pair sum relative to `V`. -/
lemma sum_pairs_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (V : Finset ℕ) (m : ℕ) :
    ∑ q ∈ prs m, ∏ x ∈ pset q \ V, p x ≤ ev p V m + dsum p m := by
  classical
  have hq : ∀ q ∈ prs m, ∏ x ∈ pset q \ V, p x ≤
      (∑ v ∈ V.filter (fun v => v ∈ pset q), rw' p V m v) + ∏ x ∈ pset q, p x := by
    intro q hqm
    by_cases hd : (V.filter (fun v => v ∈ pset q)).Nonempty
    · obtain ⟨v, hv⟩ := hd
      have h1 := pair_wt_le hp V hqm (Finset.mem_filter.mp hv).2
      have h2 : rw' p V m v ≤ ∑ v ∈ V.filter (fun v => v ∈ pset q), rw' p V m v :=
        Finset.single_le_sum (f := fun v => rw' p V m v) (fun v _ => rw'_nonneg hp V m v) hv
      have h3 : 0 ≤ ∏ x ∈ pset q, p x := Finset.prod_nonneg (fun x _ => (hp x).1)
      linarith
    · have hdisj : pset q \ V = pset q := by
        rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
        intro v hvq hvV
        exact hd ⟨v, Finset.mem_filter.mpr ⟨hvV, hvq⟩⟩
      rw [hdisj]
      have : 0 ≤ ∑ v ∈ V.filter (fun v => v ∈ pset q), rw' p V m v :=
        Finset.sum_nonneg (fun v _ => rw'_nonneg hp V m v)
      linarith
  calc _ ≤ ∑ q ∈ prs m, ((∑ v ∈ V.filter (fun v => v ∈ pset q), rw' p V m v) +
        ∏ x ∈ pset q, p x) := Finset.sum_le_sum hq
    _ = (∑ q ∈ prs m, ∑ v ∈ V.filter (fun v => v ∈ pset q), rw' p V m v) + dsum p m := by
        rw [Finset.sum_add_distrib]; rfl
    _ ≤ _ := by
        apply add_le_add_left
        rw [Finset.sum_comm' (t' := V) (s' := fun v => (prs m).filter (fun q => v ∈ pset q))]
        · unfold ev
          apply Finset.sum_le_sum
          intro v _
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((prs m).filter (fun q => v ∈ pset q)).card ≤ 1 := by
            apply Finset.card_le_one.mpr
            intro a ha b hb
            rw [Finset.mem_filter] at ha hb
            by_contra hne
            exact Finset.disjoint_left.mp (prs_disj ha.1 hb.1 hne) ha.2 hb.2
          have h0 := rw'_nonneg hp V m v
          have : (((prs m).filter (fun q => v ∈ pset q)).card : ℝ) ≤ 1 := by exact_mod_cast hc
          nlinarith
        · intro q v
          simp only [Finset.mem_filter]
          tauto

/-- Combinatorial bound on configuration sums. -/
theorem cfg_sum_le (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (g y : ℕ) (V : Finset ℕ) :
    ∑ P ∈ cfgs g y, ∏ x ∈ elems P \ V, p x ≤
      ∑ m ∈ Ioc y (2 * y), rw' p V m y * (ev p V m + dsum p m) ^ g := by
  classical
  let fil : ℕ → Finset (Finset (ℕ × ℕ)) := fun m =>
    ((prs m).powersetCard (g + 1)).filter (fun P => (m - y, y) ∈ P)
  have hsub : cfgs g y ⊆ (Ioc y (2 * y)).biUnion fil := by
    intro P hP
    unfold cfgs at hP
    rw [Finset.mem_filter, Finset.mem_biUnion] at hP
    obtain ⟨⟨m, hm, hPm⟩, hyP, hle⟩ := hP
    rw [Finset.mem_powersetCard] at hPm
    rw [elems_eq, Finset.mem_biUnion] at hyP
    obtain ⟨q, hq, hyq⟩ := hyP
    have hqm := mem_prs.mp (hPm.1 hq)
    have hq2 : q.2 ≤ y := hle q.2 (by rw [elems_eq, Finset.mem_biUnion]; exact ⟨q, hq, by simp [pset]⟩)
    unfold pset at hyq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyq
    have hqy : q = (m - y, y) := by
      obtain ⟨a, b⟩ := q
      simp only at hqm hq2 hyq
      rw [Prod.mk.injEq]; omega
    rw [Finset.mem_biUnion]
    refine ⟨m, ?_, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr hPm, hqy ▸ hq⟩⟩
    rw [Finset.mem_Ioc]
    obtain ⟨a, b⟩ := q
    simp only [Prod.mk.injEq] at hqy hqm
    rw [Finset.mem_range] at hm
    omega
  have hnn : ∀ P : Finset (ℕ × ℕ), 0 ≤ ∏ x ∈ elems P \ V, p x :=
    fun P => Finset.prod_nonneg (fun x _ => (hp x).1)
  calc _ ≤ ∑ P ∈ (Ioc y (2 * y)).biUnion fil, ∏ x ∈ elems P \ V, p x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun P _ _ => hnn P)
    _ ≤ ∑ m ∈ Ioc y (2 * y), ∑ P ∈ fil m, ∏ x ∈ elems P \ V, p x :=
        sum_biUnion_le_of_nonneg _ _ _ hnn
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro m hm
        rw [Finset.mem_Ioc] at hm
        have hq0 : (m - y, y) ∈ prs m := mem_prs.mpr ⟨by omega, by omega, by omega⟩
        have e : ∀ P ∈ fil m, ∏ x ∈ elems P \ V, p x = ∏ q ∈ P, ∏ x ∈ pset q \ V, p x := by
          intro P hP
          exact prod_elems_sdiff p (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).1 V
        rw [Finset.sum_congr rfl e]
        have hf : ∀ q, 0 ≤ ∏ x ∈ pset q \ V, p x := fun q => Finset.prod_nonneg (fun x _ => (hp x).1)
        refine (sum_contain_le (prs m) _ hf (m - y, y) g).trans ?_
        have hy : y ∈ pset (m - y, y) := by simp [pset]
        apply mul_le_mul (pair_wt_le hp V hq0 hy) _ (pow_nonneg (Finset.sum_nonneg (fun q _ => hf q)) _)
          (rw'_nonneg hp V m y)
        exact pow_le_pow_left₀ (Finset.sum_nonneg (fun q _ => hf q)) (sum_pairs_le hp V m) g

end PliegoCfg
