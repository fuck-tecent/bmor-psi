import Conjectures.Erdos.SkolemMergedTail
import Conjectures.Erdos.SkolemCommonIndex

/-!
# Eventual periodicity of integer recurrence zeros

All four statements are copied from the Skolem desk. This is a conditional
reduction for the finite search approach, with no polynomial runtime claim.
-/

namespace SkolemPeriod

def Merged : Prop := (
∀ (k : ℕ), 1 ≤ k →
  let L := (Finset.Icc 1 (2 * (Nat.factorial k)^2)).lcm id
  ∀ (c : Fin k → ℤ) (u : ℕ → ℤ),
  (∀ n : ℕ, u (n+k) = ∑ i : Fin k, c i * u (n+i.val)) →
  ∀ r : ℕ, r < L → ∃ s : ℕ, s ≤ k ∧
  ∃ (α : Fin s → ℂ) (P : Fin s → Polynomial ℂ),
    (∀ i, α i ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → (α i)^q ≠ (α j)^q) ∧
    (∀ i, P i ≠ 0 ∧ (P i).natDegree < k) ∧
    ∀ n : ℕ, (u (k+r+L*n) : ℂ) = ∑ i : Fin s, (P i).eval (n : ℂ) * (α i)^n
)

def Common : Prop := (
∃ C : ℕ → ℕ, Computable C ∧
  ∀ (k : ℕ), 1 ≤ k →
  let L := (Finset.Icc 1 (2 * (Nat.factorial k)^2)).lcm id
  ∀ (c : Fin k → ℤ) (u : ℕ → ℤ),
  (∀ n : ℕ, u (n+k) = ∑ i : Fin k, c i * u (n+i.val)) →
  ∀ M : ℕ, 2 ≤ M → (∀ i, (c i).natAbs ≤ M) → (∀ i < k, (u i).natAbs ≤ M) →
  ∀ r : ℕ, r < L → ∀ s : ℕ, 1 ≤ s → s ≤ k →
  ∀ (α : Fin s → ℂ) (P : Fin s → Polynomial ℂ),
  (
    (∀ i, α i ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → (α i)^q ≠ (α j)^q) ∧
    (∀ i, P i ≠ 0 ∧ (P i).natDegree < k) ∧
    ∀ n : ℕ, (u (k+r+L*n) : ℂ) = ∑ i : Fin s, (P i).eval (n : ℂ) * (α i)^n) →
  ∀ n : ℕ, (∀ i, (P i).eval (n : ℂ) = 0) → k+r+L*n ≤ (M+1)^(C k)
)

def Active : Prop := (
∃ C : ℕ → ℕ, Computable C ∧
  ∀ (k : ℕ), 1 ≤ k →
  let L := (Finset.Icc 1 (2 * (Nat.factorial k)^2)).lcm id
  ∀ (c : Fin k → ℤ) (u : ℕ → ℤ),
  (∀ n : ℕ, u (n+k) = ∑ i : Fin k, c i * u (n+i.val)) →
  ∀ M : ℕ, 2 ≤ M → (∀ i, (c i).natAbs ≤ M) → (∀ i < k, (u i).natAbs ≤ M) →
  ∀ r : ℕ, r < L → ∀ s : ℕ, 1 ≤ s → s ≤ k →
  ∀ (α : Fin s → ℂ) (P : Fin s → Polynomial ℂ),
  (
    (∀ i, α i ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → (α i)^q ≠ (α j)^q) ∧
    (∀ i, P i ≠ 0 ∧ (P i).natDegree < k) ∧
    ∀ n : ℕ, (u (k+r+L*n) : ℂ) = ∑ i : Fin s, (P i).eval (n : ℂ) * (α i)^n) →
  ∀ n : ℕ, u (k+r+L*n) = 0 → (∃ i, (P i).eval (n : ℂ) ≠ 0) →
    ((k+r+L*n : ℕ) : ℝ) ≤ (C k : ℝ) * (1 + Real.log (M : ℝ))
)

def Period : Prop := (
∃ C : ℕ → ℕ, Computable C ∧
  ∀ (k : ℕ), 1 ≤ k →
  let L := (Finset.Icc 1 (2 * (Nat.factorial k)^2)).lcm id
  ∀ (c : Fin k → ℤ) (u : ℕ → ℤ),
  (∀ n : ℕ, u (n+k) = ∑ i : Fin k, c i * u (n+i.val)) →
  ∀ M : ℕ, 2 ≤ M → (∀ i, (c i).natAbs ≤ M) → (∀ i < k, (u i).natAbs ≤ M) →
  ∀ j : ℕ, (M+1)^(C k) < j → (u j = 0 ↔ u (j+L) = 0)
)

private lemma dominates (t M : ℕ) (h : 2 ≤ M) : t ≤ (M+1)^t :=
  (Nat.lt_two_pow_self (n := t)).le.trans (Nat.pow_le_pow_left (by omega) t)

private lemma absorb (j a M : ℕ) (hM : 2 ≤ M)
    (h : (j : ℝ) ≤ (a : ℝ) * (1 + Real.log (M : ℝ))) :
    j ≤ (M+1)^(a+1) := by
  have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < M by positivity)
  have bound : (j : ℝ) ≤ a * (M : ℝ) :=
    h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hb : j ≤ a*M := by exact_mod_cast bound
  rw [pow_succ]
  exact hb.trans (Nat.mul_le_mul (dominates a M hM) (by omega))

theorem period_of_bounds (hm : Merged) (hc : Common) (ha : Active) : Period := by
  classical
  obtain ⟨A,ca,hA⟩ := ha
  obtain ⟨B,cb,hB⟩ := hc
  refine ⟨fun k => k + A k + B k + 1, ?_, ?_⟩
  · exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp Computable.id ca) cb)
      (Computable.const 1)
  intro k hk L c u hu M hM hcm hum j hj
  let T := (M+1)^(k+A k+B k+1)
  have lp : 0 < L := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro i hi
    exact Nat.ne_of_gt (Finset.mem_Icc.mp hi).1
  have cover (a : ℕ) (h : a ≤ k+A k+B k+1) : (M+1)^a ≤ T :=
    Nat.pow_le_pow_right (by omega) h
  have hjk : k ≤ j := (dominates k M hM).trans ((cover k (by omega)).trans hj.le)
  let r := (j-k)%L
  let v := (j-k)/L
  have hr : r < L := Nat.mod_lt _ lp
  have eq : k+r+L*v=j := by
    have hz : r+L*v=j-k := Nat.mod_add_div _ _
    omega
  have eq' : k+r+L*(v+1)=j+L := by rw [Nat.mul_succ]; omega
  obtain ⟨s,hs,α,P,rep⟩ := hm k hk c u hu r hr
  have dichotomy (w : ℕ) (hw : T < k+r+L*w) : u (k+r+L*w) = 0 ↔ s = 0 := by
    constructor
    · intro hz
      by_contra hn
      have pos := Nat.pos_of_ne_zero hn
      apply hw.not_ge
      by_cases active : ∃ i, (P i).eval (w : ℂ) ≠ 0
      · exact (absorb _ _ M hM (hA k hk c u hu M hM hcm hum r hr s pos hs α P rep w hz active)).trans
          (cover (A k+1) (by omega))
      · push Not at active
        exact (hB k hk c u hu M hM hcm hum r hr s pos hs α P rep w active).trans
          (cover (B k) (by omega))
    · intro h
      subst s
      have he := rep.2.2.2 w
      simpa using he
  have h₁ := dichotomy v (by rw [eq]; exact hj)
  have h₂ := dichotomy (v+1) (by rw [eq']; exact lt_of_lt_of_le hj (Nat.le_add_right _ _))
  rw [eq] at h₁
  rw [eq'] at h₂
  exact h₁.trans h₂.symm

#print axioms period_of_bounds
end SkolemPeriod

namespace SkolemPeriod

def encode (u : ℕ → ℤ) (T L : ℕ) : List ℕ × List (ℕ × ℕ) :=
  ((List.range (T+1)).filter (fun i => u i == 0),
   ((List.range L).filter (fun r => u (T+1+r) == 0)).map (fun r => (T+1+r,L)))

theorem encode_spec (u : ℕ → ℤ) (T L : ℕ) (hl : 0 < L)
    (hp : ∀ j, T < j → (u j = 0 ↔ u (j+L) = 0)) :
    let out := encode u T L
    (∀ p ∈ out.2, 0 < p.2) ∧ ∀ n, (u n = 0 ↔ n ∈ out.1 ∨
      ∃ p ∈ out.2, ∃ j : ℕ, n = p.1 + p.2*j) := by
  have cycle (r j : ℕ) : u (T+1+r) = 0 ↔ u (T+1+r+L*j) = 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ih.trans (hp _ (by omega))
  dsimp only [encode]
  constructor
  · intro p h
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    exact hl
  intro n
  constructor
  · intro hz
    by_cases h : n < T+1
    · left
      simp [h, hz]
    right
    let r := (n-(T+1))%L
    let j := (n-(T+1))/L
    have he : r+L*j=n-(T+1) := Nat.mod_add_div _ _
    have hn : n=T+1+r+L*j := by omega
    have hr : r < L := Nat.mod_lt _ hl
    have hv := (cycle r j).mpr (hn ▸ hz : u (T+1+r+L*j) = 0)
    exact ⟨(T+1+r,L), List.mem_map.mpr ⟨r, by simp [hr,hv], rfl⟩, j, hn⟩
  · rintro (h | ⟨p,h,j,hn⟩)
    · exact beq_iff_eq.mp (List.mem_filter.mp h).2
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    rw [hn]
    exact (cycle r j).mp (beq_iff_eq.mp (List.mem_filter.mp hr).2)

#print axioms encode_spec
end SkolemPeriod

open SkolemPeriod

theorem SkolemPeriod.from_active (ha : Active) : Period :=
  period_of_bounds Conjectures.Erdos.SkolemMergedTail Conjectures.Erdos.SkolemCommonIndex ha

#print axioms SkolemPeriod.from_active
