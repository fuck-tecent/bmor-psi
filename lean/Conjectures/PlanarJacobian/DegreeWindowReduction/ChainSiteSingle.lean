import Conjectures.PlanarJacobian.DegreeWindowReduction.ChainSiteTranslate

namespace DegreeWindow.Chain
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] {P : L k} {x ρ σ n : ℤ} {w m b : ℕ}
variable {a α : k} {f : k[X]}

theorem single_order [IsAlgClosed k] (nf : f ≠ 0) (deg : f.natDegree = b)
    (one : ¬∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y) :
    ∃ α : k, f.rootMultiplicity α = b := by
  classical
  have card := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm.trans deg
  by_cases h : b = 0
  · refine ⟨0,?_⟩
    have le := Multiset.count_le_card (0:k) f.roots
    rw [count_roots] at le
    omega
  obtain ⟨α,hα⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < f.roots.card by omega)
  have eq : f.roots = Multiset.replicate b α := by
    rw [← card]
    apply Multiset.eq_replicate_card.mpr
    intro y hy
    by_contra ne
    exact one ⟨y,α,(mem_roots nf).mp hy,(mem_roots nf).mp hα,ne⟩
  exact ⟨α,by rw [← count_roots,eq]; simp⟩

private theorem ramify_one (P : L k) : ramify 1 P = P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => exact ramify_zero _
  | add A B ha hb => rw [ramify_add,ha,hb]
  | single e c => rw [ramify_single]; simp [ramifyIndex]

/-- The translated row starts at its full degree. Thus it supplies
a strict starting bound for the next search, with no change of denominator. -/
theorem single_shift (hr : 0 < ρ) (hs : σ = ρ*n)
    (hw : ρ*(m*x)+σ*((m:ℤ)*b) = w) (hp : RowAt ρ σ P w (C a*f^m))
    (ha : a ≠ 0) (nf : f ≠ 0) (deg : f.natDegree = b) (ord : f.rootMultiplicity α = b) :
    capped 1 n (m*x+n*((m:ℤ)*b)) (shiftMap (-n) α P) ∧
      ∀ e ∈ (shiftMap (-n) α P).coeff.support,
        wt 1 n e = m*x+n*((m:ℤ)*b) → m*b ≤ e.2 := by
  let v := (m:ℤ)*x + n*((m:ℤ)*b)
  have eq : ρ*v = w := by unfold v; rw [hs] at hw; linear_combination hw
  have pos : 0 ≤ v := by
    by_contra! h
    exact (mul_neg_of_pos_of_neg hr h).not_ge (eq.symm ▸ Int.natCast_nonneg w)
  have changeRow := hp.center_power (τ := n) (u := v.toNat) (by decide : 0 < 1) hr
    (by simp [hs]) (by rw [Int.toNat_of_nonneg pos,eq]; simp) α
  rw [centerRow, ramify_one] at changeRow
  have cap := changeRow.cap
  have om : (C a * (f.comp (X+C α))^m).rootMultiplicity 0 = m*b := by
    rw [← deg] at ord ⊢
    exact centered_order ha nf ord m
  have bottom := (changeRow.low_endpoint (by decide) om (i := m*x)
    (by rw [Int.toNat_of_nonneg pos,one_mul,Nat.cast_mul])).2
  rw [Int.toNat_of_nonneg pos] at cap bottom
  exact ⟨cap,bottom⟩

end DegreeWindow.Chain
