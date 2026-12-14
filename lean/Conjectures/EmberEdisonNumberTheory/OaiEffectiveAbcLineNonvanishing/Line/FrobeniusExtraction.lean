import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLineNonvanishing.LogValuation.Basic
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part059Main
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLineNonvanishing.Line.Tangent
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Line/FrobeniusExtraction.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective.Line.Root
open ABC.Zero ABC.Witt OAI.RingTheory MvPolynomial

variable {σ K Γ : Type} [Field K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {p s : ℕ} [Fact p.Prime]


variable (p) in

 
inductive Reach : ℕ → (WP σ s K) → (WP σ s K) → Prop
  | refl (c f) : Reach c f f
  | trans {c d f g h} : Reach c f g → Reach d g h → Reach (c + d) f h
  | op (f) (i : σ) (j : Fin s) (n a : ℕ) (ha : a ≤ n) :
      Reach (n * p ^ j.val) f ((D p i j)^[n] (f * X (i, j) ^ a))

section
private lemma iter_degree {f : (WP σ s K)} {d : ℝ} (h : Deg (wt p) d f)
    (i : σ) (j : Fin s) (n : ℕ) :
    Deg (wt p) (d - n * (p : ℝ) ^ j.val) ((D p i j)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact D_degree p ih i j

theorem Reach.degree {c : ℕ} {f g : (WP σ s K)} (r : Reach p c f g)
    {d : ℝ} (h : Deg (wt p) d f) : Deg (wt p) d g := by
  induction r with
  | refl => exact h
  | trans _ _ u v => exact v (u h)
  | op f i j n a ha =>
    rw [← add_sub_cancel_right d (n * (p : ℝ) ^ j.val)]
    exact iter_degree (h.mul (((Deg.X le_rfl).pow a).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (wt_nonneg p _)))) i j n

variable (p) [CharP K p]

private lemma v_cast (v : LogValuation (WP σ s K) Γ) (m : ℕ) (hm : 0 < m) (h : m < p) :
    v (m : (WP σ s K)) = 0 := by
  have hp := (Fact.out (p := p.Prime)).one_lt
  have h0 : (m : (WP σ s K)) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact fun hd => h.not_ge (Nat.le_of_dvd hm hd)
  have he : (m : (WP σ s K)) ^ (p - 1) = 1 := by
    apply mul_right_cancel₀ h0
    rw [← pow_succ, Nat.sub_add_cancel hp.le, ← frobenius_def, map_natCast, one_mul]
  change v.toValuation (m : (WP σ s K)) = 1
  have he' : v.toValuation (m : (WP σ s K)) ^ (p - 1) = 1 := by rw [← map_pow, he, map_one]
  exact (pow_eq_one_iff.mp he').resolve_right (by omega)

private lemma choose_power (i : σ) (j : Fin s) (v : LogValuation (WP σ s K) Γ) {t : WithBot Γ}
    (ht : 0 ≤ t) (hx : v (X (i, j)) ≤ t) (f : (WP σ s K)) (n : ℕ) (hn : n < p) :
    ∃ a ≤ n, v f ≤ v ((D p i j)^[n] (f * X (i, j) ^ a)) + n • t := by
  let δ := D (R := K) p i j
  let x : (WP σ s K) := X (i, j)
  induction n with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := ih (by omega)
    let g := f * x ^ a
    have eq : ((n + 1 : ℕ) : (WP σ s K)) * δ^[n] g =
        δ^[n + 1] (g * x) - δ^[n + 1] g * x := by
      rw [eq_sub_iff_add_eq, add_comm, Nat.cast_add_one]
      exact (iterate_D_mul_X p i j g n).symm
    have h' := v.map_sub (δ^[n + 1] (g * x)) (δ^[n + 1] g * x)
    rw [← eq, v.map_mul, v_cast p v _ (by omega) hn, zero_add, v.map_mul] at h'
    rcases le_max_iff.mp h' with h' | h'
    · refine ⟨a + 1, Nat.succ_le_succ ha, ?_⟩
      rw [pow_succ, ← mul_assoc]
      exact h.trans (add_le_add h' (nsmul_le_nsmul_left ht (Nat.le_succ n)))
    · refine ⟨a, ha.trans (Nat.le_succ n), ?_⟩
      rw [succ_nsmul', ← add_assoc]
      exact h.trans (add_le_add_left (h'.trans (add_le_add_right hx _)) _)

end

private lemma chain {x y z t : WithBot Γ} {a b : ℕ}
    (hx : x ≤ y + a • t) (hy : y ≤ z + b • t) : x ≤ z + (a + b) • t := by
  rw [add_comm a b, add_smul, ← add_assoc]
  exact hx.trans (add_le_add_left hy _)

variable (p) in
private def Killed (k : ℕ) (f : (WP σ s K)) : Prop :=
  ∀ i (j : Fin s), j.val = k → D p i j f = 0

variable (p)

private lemma kept_mult {g : (WP σ s K)} (a : ℕ) {i i' : σ} {j j' : Fin s}
    (hle : j ≤ j') (hne : (i, j) ≠ (i', j')) (hz : D p i' j' g = 0) :
    D p i' j' (g * X (i, j) ^ a) = 0 := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, D_X_zero p _ _ _ _ hle hne, hz]
  simp only [smul_zero, add_zero]

private lemma kept {g : (WP σ s K)} (a n : ℕ) {i i' : σ} {j j' : Fin s}
    (hle : j ≤ j') (hne : (i, j) ≠ (i', j')) (hz : D p i' j' g = 0) :
    D p i' j' ((D p i j)^[n] (g * X (i, j) ^ a)) = 0 := by
  rw [(commute_D p _ _ _ _).iterate_right, kept_mult p _ hle hne hz, iterate_map_zero]

variable [CharP K p]

private lemma removed {g : (WP σ s K)} (a : ℕ) (i : σ) (j : Fin s) (h : Killed p (j.val + 1) g) :
    D p i j ((D p i j)^[p - 1] (g * X (i, j) ^ a)) = 0 := by
  rw [← Function.iterate_succ_apply' (D p i j) (p - 1),
    show (p - 1).succ = p from Nat.sub_add_cancel (Fact.out (p := p.Prime)).pos]
  by_cases hj : j.val + 1 < s
  · let k : Fin s := ⟨_, hj⟩
    have hlt : j < k := Nat.lt_succ_self _
    rw [iterate_D p i j k rfl]
    exact kept_mult p _ hlt.le (fun e => hlt.ne (Prod.ext_iff.mp e).2) (h i k rfl)
  · exact iterate_D_last p i j (by omega) _

variable (v : LogValuation (WP σ s K) Γ) {t : WithBot Γ}
variable (ht : 0 ≤ t) (hx : ∀ j : σ × Fin s, v (X j) ≤ p ^ j.2.val • t)
include ht hx

private lemma layer (f : (WP σ s K)) (j : Fin s) (hf : Killed p (j.val + 1) f) (I : Finset σ) :
    ∃ g,
      (Reach p (I.card * ((p - 1) * p ^ j.val)) f g) ∧
      v f ≤ v g + (I.card * ((p - 1) * p ^ j.val)) • t ∧
      Killed p (j.val + 1) g ∧
      ∀ i ∈ I, D p i j g = 0 := by
  induction I using Finset.cons_induction with
  | empty => exact ⟨f, .refl _ _, by simp, hf, by simp⟩
  | @cons i I hi ih =>
    obtain ⟨g, r, hfg, kg, hg⟩ := ih
    obtain ⟨a, ha, hv⟩ := choose_power p i j v (nsmul_nonneg ht _) (hx (i, j)) g
      (p - 1) (Nat.sub_lt (Fact.out (p := p.Prime)).pos (by decide))
    rw [Finset.card_cons, add_mul, one_mul]
    refine ⟨_, r.trans (.op g i j _ a ha), ?_, ?_, ?_⟩
    · apply chain hfg
      rw [mul_smul]
      exact hv
    · intro i' j' hj
      have hlt : j < j' := by omega
      exact kept p _ _ hlt.le (fun e => hlt.ne (Prod.ext_iff.mp e).2) (kg i' j' hj)
    · intro i' hi'
      rcases Finset.mem_cons.mp hi' with (rfl | h)
      · exact removed p _ _ _ kg
      · have hne : i ≠ i' := by rintro rfl; contradiction
        exact kept p _ _ le_rfl (fun e => hne (Prod.ext_iff.mp e).1) (hg i' h)

variable [Fintype σ] [PerfectRing K p] [NeZero s]

 
theorem greedy (k : ℕ) (hk : k ≤ s) (f : (WP σ s K))
    (hf : ∀ i (j : Fin s), j.val = k → D p i j f = 0) :
    ∃ g, Reach p (Fintype.card σ * p ^ k) f (g ^ p) ∧
      v f ≤ v (g ^ p) + (Fintype.card σ * p ^ k) • t := by
  induction k generalizing f with
  | zero =>
    obtain ⟨g, rfl⟩ := root_of_D p f (fun i => hf i 0 rfl)
    exact ⟨g, .refl _ _, le_add_of_nonneg_right (nsmul_nonneg ht _)⟩
  | succ k ih =>
    let j : Fin s := ⟨k, hk⟩
    obtain ⟨f', r, h, -, kd⟩ := layer p v ht hx f j hf Finset.univ
    obtain ⟨g, r', h'⟩ := ih (by omega) f' fun i j' hj => by
      rw [show j' = j from Fin.ext hj]
      exact kd i (Finset.mem_univ i)
    have eq : p ^ (k + 1) = (p - 1) * p ^ k + p ^ k := by
      nth_rw 2 [← one_mul (p ^ k)]
      rw [← add_mul, Nat.sub_add_cancel (show 1 ≤ p from (Fact.out (p := p.Prime)).pos), pow_succ']
    rw [eq, mul_add]
    exact ⟨g, r.trans r', chain h h'⟩

end OAI.NumberTheory.ABC.Effective.Line.Root
