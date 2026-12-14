import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M12

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.Deuring.Hurwitz.HeckeAux
section
section
namespace RamanujanPetersson
open Matrix Function
namespace QForm
theorem eval_pos {Q : QForm} (ha : 0 < Q.1) (hD : 0 < Q.disc) {x y : ℤ} (h : (x, y) ≠ (0, 0)) :
    0 < Q.eval x y := by
  obtain ⟨a, b, c⟩ := Q
  simp only [eval, disc] at *
  have h4 : 0 < 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) := by
    have e : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2)
        = (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 := by ring
    rw [e]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        rintro rfl; exact h (by simp [hy])
      subst hy
      have : 0 < (2 * a * x) ^ 2 := by positivity
      simpa using this
    · have : 0 < (4 * a * c - b ^ 2) * y ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * a * x + b * y)]
  have : 0 < 4 * a := by omega
  exact pos_of_mul_pos_right h4 this.le
theorem comp_pos {Q : QForm} (ha : 0 < Q.1) (hD : 0 < Q.disc) {g : M2} (hg : g.det ≠ 0) :
    0 < (Q.comp g).1 ∧ 0 < (Q.comp g).disc := by
  refine ⟨?_, ?_⟩
  · apply eval_pos ha hD
    intro h
    simp only [Prod.mk.injEq] at h
    apply hg
    rw [Matrix.det_fin_two]
    rw [h.1, h.2]; ring
  · rw [disc_comp]; positivity
theorem dvd_iff {m : ℤ} {Q : QForm} : Dvd m Q ↔ ∃ Q0 : QForm, Q = Q0.smul m := by
  obtain ⟨a, b, c⟩ := Q
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
    exact ⟨(x, y, z), by simp only [smul, Prod.mk.injEq] at *; refine ⟨?_, ?_, ?_⟩ <;> linarith⟩
  · rintro ⟨⟨x, y, z⟩, h⟩
    simp only [smul, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨⟨x, by simp only [h1]⟩, ⟨y, by simp only [h2]⟩, ⟨z, by simp only [h3]⟩⟩
theorem smul_def (m : ℤ) (Q : QForm) : Q.smul m = (m * Q.1, m * Q.2.1, m * Q.2.2) := rfl
theorem smul_injective {m : ℤ} (hm : m ≠ 0) : Function.Injective (smul m) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [smul, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Prod.mk.injEq]
  exact ⟨mul_left_cancel₀ hm h1, mul_left_cancel₀ hm h2, mul_left_cancel₀ hm h3⟩
theorem smul_disc (m : ℤ) (Q : QForm) : (Q.smul m).disc = m ^ 2 * Q.disc := by
  simp only [smul, disc]; ring
theorem dvd_comp {m : ℤ} {Q : QForm} (h : Dvd m Q) (g : M2) : Dvd m (Q.comp g) := by
  obtain ⟨Q0, rfl⟩ := dvd_iff.1 h
  rw [comp_smul]
  exact dvd_iff.2 ⟨_, rfl⟩
theorem dvd_comp_gam {m : ℤ} {Q : QForm} (γ : Gam) : Dvd m (Q.comp (γ : M2)) ↔ Dvd m Q := by
  refine ⟨fun h => ?_, fun h => dvd_comp h _⟩
  have := dvd_comp h ((γ⁻¹ : Gam) : M2)
  rwa [comp_comp, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, comp_one] at this
theorem div_smul {m : ℤ} (hm : m ≠ 0) (Q : QForm) : (Q.smul m).div m = Q := by
  obtain ⟨a, b, c⟩ := Q
  simp [smul, div, Int.mul_ediv_cancel_left _ hm]
theorem smul_div {m : ℤ} {Q : QForm} (h : Dvd m Q) : (Q.div m).smul m = Q := by
  obtain ⟨Q0, rfl⟩ := dvd_iff.1 h
  obtain ⟨a, b, c⟩ := Q0
  by_cases hm : m = 0
  · subst hm; simp [smul]
  · simp [smul, div, Int.mul_ediv_cancel_left _ hm]
theorem comp_div {m : ℤ} {Q : QForm} (hm : m ≠ 0) (h : Dvd m Q) (g : M2) :
    (Q.div m).comp g = (Q.comp g).div m := by
  obtain ⟨Q0, rfl⟩ := dvd_iff.1 h
  rw [div_smul hm, comp_smul, div_smul hm]
end QForm
theorem comp_adj_iff {p : ℤ} (hp : p ≠ 0) {X : M2} (hX : X.det = p) (Q Q' : QForm) :
    Q.comp X = Q'.smul (p ^ 2) ↔ Q = Q'.comp X.adjugate := by
  have h1 : X * X.adjugate = p • (1 : M2) := by rw [Matrix.mul_adjugate, hX]
  have h2 : X.adjugate * X = p • (1 : M2) := by rw [Matrix.adjugate_mul, hX]
  constructor
  · intro h
    have := congrArg (fun R => R.comp X.adjugate) h
    simp only [QForm.comp_comp, h1, QForm.comp_scalar, QForm.comp_smul] at this
    exact QForm.smul_injective (pow_ne_zero 2 hp) this
  · intro h
    rw [h, QForm.comp_comp, h2, QForm.comp_scalar]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Hurwitz.LocalAux
section
section
namespace RamanujanPetersson
open Finset
theorem comp_cosetRep_of_lt (Q : QForm) {p : ℕ} {j : Fin (p + 1)} (h : (j : ℕ) < p) :
    Q.comp (cosetRep p j) =
      (Q.1 * (p : ℤ) ^ 2, (p : ℤ) * (2 * Q.1 * (j : ℕ) + Q.2.1), Q.eval (j : ℕ) 1) := by
  rw [cosetRep_of_lt h]
  simp only [QForm.comp, QForm.eval, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> simp
  ring
theorem comp_cosetRep_last (Q : QForm) (p : ℕ) :
    Q.comp (cosetRep p (Fin.last p)) = (Q.1, (p : ℤ) * Q.2.1, Q.2.2 * (p : ℤ) ^ 2) := by
  rw [cosetRep_last]
  simp only [QForm.comp, QForm.eval, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> simp
  ring
theorem dvd_comp_cosetRep_of_lt_iff (Q : QForm) {p : ℕ} (hp : p ≠ 0) {j : Fin (p + 1)}
    (h : (j : ℕ) < p) :
    QForm.Dvd ((p : ℤ) ^ 2) (Q.comp (cosetRep p j)) ↔
      (p : ℤ) ∣ 2 * Q.1 * (j : ℕ) + Q.2.1 ∧ (p : ℤ) ^ 2 ∣ Q.eval (j : ℕ) 1 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  rw [comp_cosetRep_of_lt Q h, QForm.Dvd, pow_two, mul_dvd_mul_iff_left hp0]
  simp [← pow_two]
theorem dvd_comp_cosetRep_last_iff (Q : QForm) {p : ℕ} (hp : p ≠ 0) :
    QForm.Dvd ((p : ℤ) ^ 2) (Q.comp (cosetRep p (Fin.last p))) ↔
      (p : ℤ) ^ 2 ∣ Q.1 ∧ (p : ℤ) ∣ Q.2.1 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  rw [comp_cosetRep_last Q p, QForm.Dvd, pow_two, mul_dvd_mul_iff_left hp0]
  simp
theorem card_quad_roots {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (a b c : F) (ha : a ≠ 0) :
    (#{x : F | a * x ^ 2 + b * x + c = 0} : ℤ) = quadraticChar F (b ^ 2 - 4 * a * c) + 1 := by
  rw [← quadraticChar_card_sqrts hF]
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  have key : ∀ x : F, a * x ^ 2 + b * x + c = 0 ↔ (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by
    intro x
    have h4a : 4 * a ≠ 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) ha
    constructor
    · intro h; linear_combination (4 * a) * h
    · intro h
      have : (4 * a) * (a * x ^ 2 + b * x + c) = 0 := by linear_combination h
      exact (mul_eq_zero.1 this).resolve_left h4a
  congr 1
  refine Finset.card_nbij' (fun x => 2 * a * x + b) (fun y => (y - b) / (2 * a)) ?_ ?_ ?_ ?_
  · intro x hx; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      Set.coe_toFinset] at hx ⊢; exact (key x).1 hx
  · intro y hy; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      Set.coe_toFinset] at hy ⊢
    rw [key]; convert hy using 2; field_simp; ring
  · intro x _; simp only; field_simp; ring
  · intro y _; simp only; field_simp; ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Hurwitz.Local
section
section
namespace RamanujanPetersson
open Finset
def good (p : ℕ) (Q : QForm) (j : Fin (p + 1)) : Prop :=
  QForm.Dvd ((p : ℤ) ^ 2) (Q.comp (cosetRep p j))
theorem not_dvd_two_int {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ 2 := by
  intro h
  have : p ∣ 2 := by exact_mod_cast h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
theorem not_dvd_four_int {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ 4 := by
  intro h
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [show (4 : ℤ) = 2 * 2 by norm_num] at h
  exact (hpr.dvd_or_dvd h).elim (not_dvd_two_int hp hp2) (not_dvd_two_int hp hp2)
theorem good_unique (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (Q : QForm) (hQ : ¬ QForm.Dvd p Q)
    (hd : (p : ℤ) ^ 2 ∣ Q.disc) : ∃! j, good p Q j := by
  have := Fact.mk hp
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp4 := not_dvd_four_int hp hp2
  obtain ⟨a, b, c⟩ := Q
  simp only [QForm.Dvd, QForm.disc] at hQ hd
  have hpd : (p : ℤ) ∣ 4 * a * c - b ^ 2 := dvd_trans (dvd_pow_self _ two_ne_zero) hd
  by_cases ha : (p : ℤ) ∣ a
  · have hb : (p : ℤ) ∣ b := by
      refine hpr.dvd_of_dvd_pow (n := 2) ?_
      have := dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 4) c) hpd
      simpa using this
    have hc : ¬ (p : ℤ) ∣ c := fun hc => hQ ⟨ha, hb, hc⟩
    refine ⟨Fin.last p, (dvd_comp_cosetRep_last_iff _ hp0).2 ⟨?_, hb⟩, ?_⟩
    · have h4c : ¬ (p : ℤ) ∣ 4 * c := fun h => (hpr.dvd_or_dvd h).elim hp4 hc
      have h1 : (p : ℤ) ^ 2 ∣ a * (4 * c) := by
        have := dvd_add hd (pow_dvd_pow_of_dvd hb 2)
        rwa [show 4 * a * c - b ^ 2 + b ^ 2 = a * (4 * c) by ring] at this
      exact (IsCoprime.pow_left ((hpr.coprime_iff_not_dvd).2 h4c)).dvd_of_dvd_mul_right h1
    · intro j hj
      rcases fin_lt_or_last j with h | h
      · exfalso
        obtain ⟨-, h2⟩ := (dvd_comp_cosetRep_of_lt_iff _ hp0 h).1 hj
        apply hc
        have := dvd_sub (dvd_trans (dvd_pow_self _ two_ne_zero) h2)
          (dvd_add (dvd_mul_of_dvd_left ha (((j : ℕ) : ℤ) ^ 2)) (dvd_mul_of_dvd_left hb (j : ℕ)))
        simp only [QForm.eval] at this
        simpa using this
      · exact h
  · have h2a : ¬ (p : ℤ) ∣ 2 * a := fun h => (hpr.dvd_or_dvd h).elim (not_dvd_two_int hp hp2) ha
    have h4a : ¬ (p : ℤ) ∣ 4 * a := fun h => (hpr.dvd_or_dvd h).elim hp4 ha
    have h2a' : (2 * (a : ZMod p)) ≠ 0 := by
      intro h; apply h2a; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact h
    set t : ZMod p := -(b : ZMod p) / (2 * a) with ht
    have key : ∀ k : ℕ, (p : ℤ) ∣ 2 * a * k + b ↔ (k : ZMod p) = t := by
      intro k
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ht, eq_div_iff h2a']
      push_cast
      constructor <;> intro h <;> linear_combination h
    have hlt : t.val < p := ZMod.val_lt t
    refine ⟨⟨t.val, by omega⟩, ?_, ?_⟩
    · have hl : ((⟨t.val, by omega⟩ : Fin (p + 1)) : ℕ) < p := hlt
      change QForm.Dvd _ _
      rw [dvd_comp_cosetRep_of_lt_iff _ hp0 hl]
      have h1 : (p : ℤ) ∣ 2 * a * (t.val : ℕ) + b := (key _).2 (by simp)
      refine ⟨h1, ?_⟩
      simp only at h1 ⊢
      have h3 : (p : ℤ) ^ 2 ∣ QForm.eval (a, b, c) (t.val : ℕ) 1 * (4 * a) := by
        have := dvd_add (pow_dvd_pow_of_dvd h1 2) hd
        rw [show QForm.eval (a, b, c) (t.val : ℕ) 1 * (4 * a) =
          (2 * a * (t.val : ℕ) + b) ^ 2 + (4 * a * c - b ^ 2) by unfold QForm.eval; ring]
        exact this
      exact (IsCoprime.pow_left ((hpr.coprime_iff_not_dvd).2 h4a)).dvd_of_dvd_mul_right h3
    · intro j hj
      rcases fin_lt_or_last j with h | h
      · obtain ⟨h1, -⟩ := (dvd_comp_cosetRep_of_lt_iff _ hp0 h).1 hj
        have := (key _).1 h1
        ext
        simp only
        rw [← this, ZMod.val_natCast, Nat.mod_eq_of_lt h]
      · subst h
        obtain ⟨h1, -⟩ := (dvd_comp_cosetRep_last_iff _ hp0).1 hj
        exact absurd (dvd_trans (dvd_pow_self _ two_ne_zero) h1) ha
theorem good_smul_of_lt_iff {p : ℕ} (hp : p ≠ 0) (Q'' : QForm) {j : Fin (p + 1)}
    (h : (j : ℕ) < p) : good p (Q''.smul p) j ↔ (p : ℤ) ∣ Q''.eval (j : ℕ) 1 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  unfold good
  rw [QForm.comp_smul, comp_cosetRep_of_lt _ h]
  simp only [QForm.Dvd, QForm.smul, pow_two, mul_dvd_mul_iff_left hp0]
  constructor
  · exact fun h => h.2.2
  · exact fun h => ⟨⟨Q''.1 * p, by ring⟩, ⟨2 * Q''.1 * (j : ℕ) + Q''.2.1, by ring⟩, h⟩
theorem good_smul_last_iff {p : ℕ} (hp : p ≠ 0) (Q'' : QForm) :
    good p (Q''.smul p) (Fin.last p) ↔ (p : ℤ) ∣ Q''.1 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  unfold good
  rw [QForm.comp_smul, comp_cosetRep_last]
  simp only [QForm.Dvd, QForm.smul, pow_two, mul_dvd_mul_iff_left hp0]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, ⟨Q''.2.1, by ring⟩, ⟨Q''.2.2 * p, by ring⟩⟩
theorem card_good_smul_aux (p : ℕ) [Fact p.Prime] (Q'' : QForm)
    [DecidablePred (good p (Q''.smul p))] :
    (∑ i : Fin p, if good p (Q''.smul p) i.castSucc then 1 else 0) =
      #{x : ZMod p |
        (Q''.1 : ZMod p) * x ^ 2 + (Q''.2.1 : ZMod p) * x + (Q''.2.2 : ZMod p) = 0} := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hg : ∀ i : Fin p, good p (Q''.smul p) i.castSucc ↔
      (Q''.1 : ZMod p) * ((i : ℕ) : ZMod p) ^ 2 + (Q''.2.1 : ZMod p) * ((i : ℕ) : ZMod p)
        + (Q''.2.2 : ZMod p) = 0 := by
    intro i
    rw [good_smul_of_lt_iff hp0 _ (by simp), ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [QForm.eval]
  rw [← Finset.card_filter]
  refine Finset.card_nbij' (fun i => ((i : ℕ) : ZMod p)) (fun x => ⟨x.val, ZMod.val_lt x⟩)
    ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    exact (hg i).1 hi
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [hg]; simpa using hx
  · intro i _
    ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  · intro x _
    simp
theorem card_good_smul (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (Q'' : QForm) (hD : 0 < Q''.disc) :
    (Nat.card {j : Fin (p + 1) // good p (Q''.smul p) j} : ℤ) =
      if (p : ℤ) ∣ Q''.disc then (if QForm.Dvd p Q'' then (p : ℤ) + 1 else 1)
      else 1 + jacobiSym (-Q''.disc) p := by
  have := Fact.mk hp
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_castSucc,
    card_good_smul_aux, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
  simp only [good_smul_last_iff hp0]
  obtain ⟨a, b, c⟩ := Q''
  simp only [QForm.Dvd, QForm.disc, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set A : ZMod p := (a : ZMod p)
  set B : ZMod p := (b : ZMod p)
  set C : ZMod p := (c : ZMod p)
  have hneg : -(4 * A * C - B ^ 2) = B ^ 2 - 4 * A * C := by ring
  rw [hneg]
  by_cases hA : A = 0
  · simp only [hA, zero_mul, zero_add, ite_true, mul_zero, zero_sub]
    by_cases hB : B = 0
    · simp only [hB, zero_mul, zero_add, neg_zero, pow_two, mul_zero, ite_true, true_and]
      by_cases hC : C = 0
      · simp [hC, ZMod.card]
      · simp [hC]
    · have h1 : #{x : ZMod p | B * x + C = 0} = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨-C / B, ?_⟩
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; field_simp; linear_combination h
        · intro h; rw [h]; field_simp; ring
      have h2 : -B ^ 2 ≠ 0 := by simpa using hB
      simp [h1, h2, quadraticChar_sq_one' hB]
  · rw [card_quad_roots hF A B C hA]
    simp only [hA, ite_false, false_and, add_zero]
    split_ifs with hd
    · rw [show B ^ 2 - 4 * A * C = 0 by linear_combination -hd]; simp
    · ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Hurwitz.HeckeSum
section
section
namespace RamanujanPetersson
open Matrix Function Finset
def MDet (p : ℕ) := {X : M2 // X.det = p}
theorem det_cosetMul (p : ℕ) (j : Fin (p + 1)) (γ : Gam) :
    (cosetRep p j * (γ : M2)).det = p := by
  rw [Matrix.det_mul, det_cosetRep, γ.det_coe, mul_one]
noncomputable def cosetEquiv (p : ℕ) (hp : p.Prime) : Fin (p + 1) × Gam ≃ MDet p :=
  Equiv.ofBijective (fun x => ⟨cosetRep p x.1 * (x.2 : M2), det_cosetMul p x.1 x.2⟩) (by
    constructor
    · intro x y hxy
      have h : cosetRep p x.1 * (x.2 : M2) = cosetRep p y.1 * (y.2 : M2) := congrArg Subtype.val hxy
      obtain ⟨u, _, hu⟩ := coset_decomp p hp (cosetRep p x.1 * (x.2 : M2)) (det_cosetMul p x.1 x.2)
      rw [hu x rfl, hu y h]
    · rintro ⟨X, hX⟩
      obtain ⟨u, hu, -⟩ := coset_decomp p hp X hX
      exact ⟨u, Subtype.ext hu.symm⟩)
theorem cosetEquiv_apply (p : ℕ) (hp : p.Prime) (x : Fin (p + 1) × Gam) :
    (cosetEquiv p hp x).1 = cosetRep p x.1 * (x.2 : M2) := rfl
theorem hasFiniteSupport_comp_equiv {α β : Type*} (e : α ≃ β) (F : β → ℚ)
    (h : (support F).Finite) : (support (F ∘ e)).Finite := by
  have : support (F ∘ e) = e ⁻¹' support F := by
    ext x; simp [Function.mem_support]
  rw [this]
  exact h.preimage e.injective.injOn
theorem finite_support_of_equiv {α β : Type*} (e : α ≃ β) (F : β → ℚ)
    (h : (support (F ∘ e)).Finite) : (support F).Finite := by
  have := hasFiniteSupport_comp_equiv e.symm (F ∘ e) h
  have e' : (F ∘ e) ∘ e.symm = F := by ext; simp
  rwa [e'] at this
theorem finsum_fin_prod {n : ℕ} {β : Type*} (g : Fin n × β → ℚ)
    (h : ∀ a, (support fun b => g (a, b)).Finite) :
    ∑ᶠ x, g x = ∑ a, ∑ᶠ b, g (a, b) := by
  have hfin : (support g).Finite := by
    have : support g ⊆ ⋃ a : Fin n, (fun b => (a, b)) '' support (fun b => g (a, b)) := by
      rintro ⟨a, b⟩ hx
      simp only [Set.mem_iUnion, Set.mem_image, Function.mem_support]
      exact ⟨a, b, hx, rfl⟩
    exact (Set.finite_iUnion fun a => (h a).image _).subset this
  rw [finsum_curry g hfin, finsum_eq_sum_of_fintype]
theorem finsum_mdet (p : ℕ) (hp : p.Prime) (f : MDet p → ℚ)
    (h : ∀ j, (support fun γ : Gam => f (cosetEquiv p hp (j, γ))).Finite) :
    (support f).Finite ∧
      ∑ᶠ X, f X = ∑ j : Fin (p + 1), ∑ᶠ γ : Gam, f (cosetEquiv p hp (j, γ)) := by
  have hf : (support (f ∘ cosetEquiv p hp)).Finite := by
    have : support (f ∘ cosetEquiv p hp) ⊆
        ⋃ a : Fin (p + 1),
          (fun b => (a, b)) '' support (fun γ : Gam => f (cosetEquiv p hp (a, γ))) := by
      rintro ⟨a, b⟩ hx
      simp only [Set.mem_iUnion, Set.mem_image, Function.mem_support, Function.comp] at hx ⊢
      exact ⟨a, b, hx, rfl⟩
    exact (Set.finite_iUnion fun a => (h a).image _).subset this
  refine ⟨finite_support_of_equiv _ f hf, ?_⟩
  rw [← finsum_comp_equiv (cosetEquiv p hp) (f := f)]
  exact finsum_fin_prod (fun x => f (cosetEquiv p hp x)) h
theorem comp_cosetEquiv (p : ℕ) (hp : p.Prime) (Q : QForm) (j : Fin (p + 1)) (γ : Gam) :
    Q.comp (cosetEquiv p hp (j, γ)).1 = (Q.comp (cosetRep p j)).comp (γ : M2) := by
  rw [cosetEquiv_apply, QForm.comp_comp]
theorem det_cosetRep_ne (p : ℕ) (hp : p.Prime) (j : Fin (p + 1)) : (cosetRep p j).det ≠ 0 := by
  rw [det_cosetRep]; exact_mod_cast hp.ne_zero
theorem hecke_redW (p : ℕ) (hp : p.Prime) (Q' : QForm) (ha : 0 < Q'.1) (hD : 0 < Q'.disc) :
    (support fun X : MDet p => redW (Q'.comp X.1)).Finite ∧
      ∑ᶠ X : MDet p, redW (Q'.comp X.1) = 2 * ((p : ℚ) + 1) := by
  have hslice : ∀ j, (support fun γ : Gam => redW (Q'.comp (cosetEquiv p hp (j, γ)).1)).Finite ∧
      ∑ᶠ γ : Gam, redW (Q'.comp (cosetEquiv p hp (j, γ)).1) = 2 := by
    intro j
    simp only [comp_cosetEquiv]
    obtain ⟨h1, h2⟩ := QForm.comp_pos ha hD (det_cosetRep_ne p hp j)
    exact tiling _ h1 h2
  obtain ⟨hf, hs⟩ := finsum_mdet p hp (fun X => redW (Q'.comp X.1)) fun j => (hslice j).1
  refine ⟨hf, ?_⟩
  rw [hs]
  simp only [fun j => (hslice j).2]
  simp
  ring
noncomputable def Tdiv (p : ℕ) (Q : QForm) (X : M2) : ℚ :=
  if QForm.Dvd ((p : ℤ) ^ 2) (Q.comp X) then redW ((Q.comp X).div ((p : ℤ) ^ 2)) else 0
theorem hecke_Tdiv (p : ℕ) (hp : p.Prime) (Q : QForm) (ha : 0 < Q.1) (hD : 0 < Q.disc) :
    (support fun X : MDet p => Tdiv p Q X.1).Finite ∧
      ∑ᶠ X : MDet p, Tdiv p Q X.1 = 2 * (Nat.card {j : Fin (p + 1) // good p Q j} : ℚ) := by
  classical
  have hp0 : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  have hslice : ∀ j, (support fun γ : Gam => Tdiv p Q (cosetEquiv p hp (j, γ)).1).Finite ∧
      ∑ᶠ γ : Gam, Tdiv p Q (cosetEquiv p hp (j, γ)).1 = if good p Q j then 2 else 0 := by
    intro j
    by_cases hg : good p Q j
    · rw [ite_eq_left hg]
      obtain ⟨hR1, hR2⟩ := QForm.comp_pos ha hD (det_cosetRep_ne p hp j)
      set R := Q.comp (cosetRep p j) with hR
      set Q'j := R.div ((p : ℤ) ^ 2) with hQ'j
      have hRQ : Q'j.smul ((p : ℤ) ^ 2) = R := QForm.smul_div hg
      have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
      have h1 : 0 < Q'j.1 := by
        have : (Q'j.smul ((p : ℤ) ^ 2)).1 = (p : ℤ) ^ 2 * Q'j.1 := rfl
        rw [hRQ] at this
        rw [this] at hR1
        exact pos_of_mul_pos_right hR1 hp2.le
      have h2 : 0 < Q'j.disc := by
        have := QForm.smul_disc ((p : ℤ) ^ 2) Q'j
        rw [hRQ] at this
        rw [this] at hR2
        have h4 : 0 < ((p : ℤ) ^ 2) ^ 2 := by positivity
        exact pos_of_mul_pos_right hR2 h4.le
      have heq : ∀ γ : Gam, Tdiv p Q (cosetEquiv p hp (j, γ)).1 = redW (Q'j.comp (γ : M2)) := by
        intro γ
        rw [Tdiv, comp_cosetEquiv, ite_eq_left ((QForm.dvd_comp_gam γ).2 hg), hQ'j,
          QForm.comp_div hp0 hg]
      simp only [heq]
      exact tiling _ h1 h2
    · rw [ite_eq_right hg]
      have : ∀ γ : Gam, Tdiv p Q (cosetEquiv p hp (j, γ)).1 = 0 := by
        intro γ
        rw [Tdiv, comp_cosetEquiv, ite_eq_right]
        exact fun h => hg ((QForm.dvd_comp_gam γ).1 h)
      simp [this]
  obtain ⟨hf, hs⟩ := finsum_mdet p hp (fun X => Tdiv p Q X.1) fun j => (hslice j).1
  refine ⟨hf, ?_⟩
  rw [hs]
  simp only [fun j => (hslice j).2]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  simp only [nsmul_eq_mul]
  rw [mul_comm, Nat.card_eq_fintype_card, Fintype.card_subtype]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Hurwitz.Hecke
section
section
namespace RamanujanPetersson
open Matrix Function Finset
theorem det_adj2 (X : M2) : X.adjugate.det = X.det := by
  rw [Matrix.det_adjugate]; simp
theorem adj_adj2 (X : M2) : X.adjugate.adjugate = X := by
  rw [Matrix.adjugate_adjugate X (by simp)]; simp
def adjEquiv (p : ℕ) : MDet p ≃ MDet p where
  toFun X := ⟨X.1.adjugate, by rw [det_adj2]; exact X.2⟩
  invFun X := ⟨X.1.adjugate, by rw [det_adj2]; exact X.2⟩
  left_inv X := Subtype.ext (adj_adj2 X.1)
  right_inv X := Subtype.ext (adj_adj2 X.1)
theorem wt_nonneg (Q : QForm) : 0 ≤ wt Q := by
  unfold wt hurwitzWeight; split_ifs <;> norm_num
theorem redW_nonneg (Q : QForm) : 0 ≤ redW Q := by
  unfold redW; split_ifs
  · exact wt_nonneg Q
  · exact le_rfl
variable (p : ℕ) (N : ℤ)
theorem E1 (hp : p.Prime) (hN : 0 < N) {Q : QForm} (hQ : Q ∈ redForms_hz ((p : ℤ) ^ 2 * N))
    (X : MDet p) :
    wt Q * Tdiv p Q X.1 = ∑ Q' ∈ redForms_hz N,
      if Q.comp X.1 = Q'.smul ((p : ℤ) ^ 2) then wt Q * wt Q' else 0 := by
  have hp0 : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  have hpos : 0 < (p : ℤ) ^ 2 * N := by
    have : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos (by exact_mod_cast hp.pos) 2
    positivity
  have hQd : Q.disc = (p : ℤ) ^ 2 * N := ((mem_redForms_hz hpos).1 hQ).2
  by_cases hd : QForm.Dvd ((p : ℤ) ^ 2) (Q.comp X.1)
  · set Q0 := (Q.comp X.1).div ((p : ℤ) ^ 2) with hQ0
    have hs : Q0.smul ((p : ℤ) ^ 2) = Q.comp X.1 := QForm.smul_div hd
    have hiff : ∀ Q' : QForm, Q.comp X.1 = Q'.smul ((p : ℤ) ^ 2) ↔ Q0 = Q' := by
      intro Q'
      rw [← hs]
      exact ⟨fun h => QForm.smul_injective hp0 h, fun h => by rw [h]⟩
    simp_rw [hiff]
    rw [Finset.sum_ite_eq]
    have hdisc : Q0.disc = N := by
      have h1 := QForm.smul_disc ((p : ℤ) ^ 2) Q0
      rw [hs, QForm.disc_comp, X.2, hQd] at h1
      have h4 : ((p : ℤ) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hp0
      have : ((p : ℤ) ^ 2) ^ 2 * Q0.disc = ((p : ℤ) ^ 2) ^ 2 * N := by rw [← h1]; ring
      exact mul_left_cancel₀ h4 this
    rw [Tdiv, ite_eq_left hd, redW_eq, ← hQ0]
    by_cases hr : IsReducedForm Q0.1 Q0.2.1 Q0.2.2
    · rw [ite_eq_left hr, ite_eq_left ((mem_redForms_hz hN).2 ⟨hr, hdisc⟩)]
    · rw [ite_eq_right hr, ite_eq_right (fun h => hr ((mem_redForms_hz hN).1 h).1)]; simp
  · rw [Tdiv, ite_eq_right hd, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro Q' _
    rw [ite_eq_right]
    intro h
    exact hd (QForm.dvd_iff.2 ⟨Q', h⟩)
theorem E2 (hp : p.Prime) (hN : 0 < N) {Q' : QForm} (hQ' : Q' ∈ redForms_hz N) (Y : MDet p) :
    wt Q' * redW (Q'.comp Y.1) = ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N),
      if Q = Q'.comp Y.1 then wt Q * wt Q' else 0 := by
  have hpos : 0 < (p : ℤ) ^ 2 * N := by
    have : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos (by exact_mod_cast hp.pos) 2
    positivity
  have hQd : Q'.disc = N := ((mem_redForms_hz hN).1 hQ').2
  rw [Finset.sum_ite_eq', redW_eq]
  have hdisc : (Q'.comp Y.1).disc = (p : ℤ) ^ 2 * N := by
    rw [QForm.disc_comp, Y.2, hQd]
  by_cases hr : IsReducedForm (Q'.comp Y.1).1 (Q'.comp Y.1).2.1 (Q'.comp Y.1).2.2
  · rw [ite_eq_left hr, ite_eq_left ((mem_redForms_hz hpos).2 ⟨hr, hdisc⟩), mul_comm]
  · rw [ite_eq_right hr, ite_eq_right (fun h => hr ((mem_redForms_hz hpos).1 h).1)]; simp
theorem hecke_identity (hp : p.Prime) (hN : 0 < N) :
    ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), wt Q * (Nat.card {j : Fin (p + 1) // good p Q j} : ℚ) =
      ((p : ℚ) + 1) * ∑ Q' ∈ redForms_hz N, wt Q' := by
  classical
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpos : 0 < (p : ℤ) ^ 2 * N := by
    have : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos (by exact_mod_cast hp.pos) 2
    positivity
  have memRp : ∀ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), 0 < Q.1 ∧ 0 < Q.disc := fun Q hQ => by
    obtain ⟨hr, hd⟩ := (mem_redForms_hz hpos).1 hQ
    exact ⟨hr.1, by rw [hd]; exact hpos⟩
  have memRn : ∀ Q ∈ redForms_hz N, 0 < Q.1 ∧ 0 < Q.disc := fun Q hQ => by
    obtain ⟨hr, hd⟩ := (mem_redForms_hz hN).1 hQ
    exact ⟨hr.1, by rw [hd]; exact hN⟩
  have hA1 : ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∑ᶠ X : MDet p, wt Q * Tdiv p Q X.1 =
      2 * ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N),
        wt Q * (Nat.card {j : Fin (p + 1) // good p Q j} : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    obtain ⟨hfin, hsum⟩ := hecke_Tdiv p hp Q (memRp Q hQ).1 (memRp Q hQ).2
    rw [← mul_finsum _ _, hsum]; ring
  have hA2 : ∑ Q' ∈ redForms_hz N, ∑ᶠ Y : MDet p, wt Q' * redW (Q'.comp Y.1) =
      2 * (((p : ℚ) + 1) * ∑ Q' ∈ redForms_hz N, wt Q') := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q' hQ' => ?_
    obtain ⟨hfin, hsum⟩ := hecke_redW p hp Q' (memRn Q' hQ').1 (memRn Q' hQ').2
    rw [← mul_finsum _ _, hsum]; ring
  let c : QForm → QForm → MDet p → ℚ := fun Q Q' X =>
    if Q.comp X.1 = Q'.smul ((p : ℤ) ^ 2) then wt Q * wt Q' else 0
  let c' : QForm → QForm → MDet p → ℚ := fun Q' Q Y =>
    if Q = Q'.comp Y.1 then wt Q * wt Q' else 0
  have hcc : ∀ Q Q' X, c Q Q' X = c' Q' Q (adjEquiv p X) := by
    intro Q Q' X
    have h := comp_adj_iff hp0 X.2 Q Q'
    by_cases h1 : Q.comp X.1 = Q'.smul ((p : ℤ) ^ 2)
    · have h2 : Q = Q'.comp (adjEquiv p X).1 := h.1 h1
      simp only [c, c', ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬ Q = Q'.comp (adjEquiv p X).1 := fun h2 => h1 (h.2 h2)
      simp only [c, c', ite_eq_right h1, ite_eq_right h2]
  have hfin_c : ∀ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∀ Q' ∈ redForms_hz N,
      (support (c Q Q')).Finite := by
    intro Q hQ Q' hQ'
    obtain ⟨hfin, -⟩ := hecke_Tdiv p hp Q (memRp Q hQ).1 (memRp Q hQ).2
    refine hfin.subset ?_
    intro X hX
    simp only [Function.mem_support] at hX ⊢
    intro hT
    apply hX
    have h1 := E1 p N hp hN hQ X
    rw [hT, mul_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun Q'' _ => by
      split_ifs
      · exact mul_nonneg (wt_nonneg _) (wt_nonneg _)
      · exact le_rfl)).1 h1.symm Q' hQ'
    exact h2
  have hfin_c' : ∀ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∀ Q' ∈ redForms_hz N,
      (support (c' Q' Q)).Finite := by
    intro Q hQ Q' hQ'
    refine finite_support_of_equiv (adjEquiv p) _ ?_
    have : (c' Q' Q) ∘ (adjEquiv p) = c Q Q' := by
      ext X; exact (hcc Q Q' X).symm
    rw [this]; exact hfin_c Q hQ Q' hQ'
  have hA1' : ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∑ᶠ X : MDet p, wt Q * Tdiv p Q X.1 =
      ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∑ Q' ∈ redForms_hz N, ∑ᶠ X, c Q Q' X := by
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [← finsum_sum_comm]
    · exact finsum_congr fun X => E1 p N hp hN hQ X
    · exact fun Q' hQ' => hfin_c Q hQ Q' hQ'
  have hA2' : ∑ Q' ∈ redForms_hz N, ∑ᶠ Y : MDet p, wt Q' * redW (Q'.comp Y.1) =
      ∑ Q' ∈ redForms_hz N, ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∑ᶠ Y, c' Q' Q Y := by
    refine Finset.sum_congr rfl fun Q' hQ' => ?_
    rw [← finsum_sum_comm]
    · exact finsum_congr fun Y => E2 p N hp hN hQ' Y
    · exact fun Q hQ => hfin_c' Q hQ Q' hQ'
  have hswap : ∀ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∀ Q' ∈ redForms_hz N,
      ∑ᶠ X, c Q Q' X = ∑ᶠ Y, c' Q' Q Y := by
    intro Q _ Q' _
    rw [← finsum_comp_equiv (adjEquiv p) (f := c' Q' Q)]
    exact finsum_congr fun X => hcc Q Q' X
  have key : ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∑ Q' ∈ redForms_hz N, ∑ᶠ X, c Q Q' X =
      ∑ Q' ∈ redForms_hz N, ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), ∑ᶠ Y, c' Q' Q Y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q' hQ' => Finset.sum_congr rfl fun Q hQ => ?_
    exact hswap Q hQ Q' hQ'
  have := hA1.symm.trans (hA1'.trans (key.trans (hA2'.symm.trans hA2)))
  linarith
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Hurwitz.Scale
section
section
namespace RamanujanPetersson
open Finset
theorem isReduced_smul {m : ℤ} (hm : 0 < m) (Q : QForm) :
    IsReducedForm (Q.smul m).1 (Q.smul m).2.1 (Q.smul m).2.2 ↔ IsReducedForm Q.1 Q.2.1 Q.2.2 := by
  obtain ⟨a, b, c⟩ := Q
  simp only [QForm.smul, IsReducedForm]
  rw [abs_mul, abs_of_pos hm]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨pos_of_mul_pos_right h1 hm.le, le_of_mul_le_mul_left h2 hm,
      le_of_mul_le_mul_left h3 hm, fun h => ?_⟩
    have := h4 (by rcases h with h | h
                   · left; rw [h]
                   · right; rw [h])
    exact nonneg_of_mul_nonneg_right this hm
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨mul_pos hm h1, by nlinarith, by nlinarith, fun h => ?_⟩
    have : |b| = a ∨ a = c := by
      rcases h with h | h
      · left; exact mul_left_cancel₀ hm.ne' h
      · right; exact mul_left_cancel₀ hm.ne' h
    exact mul_nonneg hm.le (h4 this)
theorem wt_smul {m : ℤ} (hm : 0 < m) (Q : QForm) : wt (Q.smul m) = wt Q := by
  obtain ⟨a, b, c⟩ := Q
  simp only [wt, QForm.smul, hurwitzWeight]
  have e1 : m * a = m * b ↔ a = b := ⟨mul_left_cancel₀ hm.ne', fun h => by rw [h]⟩
  have e2 : m * b = m * c ↔ b = c := ⟨mul_left_cancel₀ hm.ne', fun h => by rw [h]⟩
  have e3 : m * b = 0 ↔ b = 0 :=
    ⟨fun h => (mul_eq_zero.1 h).resolve_left hm.ne', fun h => by rw [h]; ring⟩
  have e4 : m * a = m * c ↔ a = c := ⟨mul_left_cancel₀ hm.ne', fun h => by rw [h]⟩
  simp only [e1, e2, e3, e4]
theorem sum_dvd_smul {m : ℤ} (hm : 0 < m) {D : ℤ} (hD : 0 < D) (f : QForm → ℚ) :
    ∑ Q ∈ (redForms_hz (m ^ 2 * D)).filter (QForm.Dvd m), f Q =
      ∑ Q' ∈ redForms_hz D, f (Q'.smul m) := by
  have hmD : 0 < m ^ 2 * D := by positivity
  symm
  refine Finset.sum_nbij' (fun Q' => Q'.smul m) (fun Q => Q.div m) ?_ ?_ ?_ ?_ ?_
  · intro Q' hQ'
    obtain ⟨hr, hd⟩ := (mem_redForms_hz hD).1 hQ'
    simp only [Finset.mem_filter]
    refine ⟨(mem_redForms_hz hmD).2 ⟨(isReduced_smul hm Q').2 hr, ?_⟩, QForm.dvd_iff.2 ⟨Q', rfl⟩⟩
    rw [QForm.smul_disc, hd]
  · intro Q hQ
    simp only [Finset.mem_filter] at hQ
    obtain ⟨hQ, hdv⟩ := hQ
    obtain ⟨hr, hd⟩ := (mem_redForms_hz hmD).1 hQ
    have hs := QForm.smul_div hdv
    refine (mem_redForms_hz hD).2 ⟨?_, ?_⟩
    · rw [← isReduced_smul hm, hs]; exact hr
    · have := QForm.smul_disc m (Q.div m)
      rw [hs, hd] at this
      exact (mul_left_cancel₀ (pow_pos hm 2).ne' this).symm
  · intro Q' _; exact QForm.div_smul hm.ne' Q'
  · intro Q hQ
    simp only [Finset.mem_filter] at hQ
    exact QForm.smul_div hQ.2
  · intro Q' _
    rfl
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.HurwitzPrimeSq
section
section
namespace RamanujanPetersson
theorem hurwitz_prime_sq_mul (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (N : ℤ) (hN : 0 < N) :
    hurwitz ((p : ℤ) ^ 2 * N) =
      ((p : ℚ) + 1 - jacobiSym (-N) p) * hurwitz N -
        if (p : ℤ) ^ 2 ∣ N then (p : ℚ) * hurwitz (N / (p : ℤ) ^ 2) else 0 := by
  classical
  have hP : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hP2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  have hpos : 0 < (p : ℤ) ^ 2 * N := by positivity
  have hH : hurwitz ((p : ℤ) ^ 2 * N) = ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), wt Q :=
    hurwitz_eq_sum_hz _ hpos
  have hHN : hurwitz N = ∑ Q ∈ redForms_hz N, wt Q := hurwitz_eq_sum_hz _ hN
  have split : ∀ f : QForm → ℚ, ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), f Q =
      ∑ Q ∈ (redForms_hz ((p : ℤ) ^ 2 * N)).filter (fun Q => ¬ QForm.Dvd (p : ℤ) Q), f Q +
        ∑ Q' ∈ redForms_hz N, f (Q'.smul (p : ℤ)) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not (redForms_hz ((p : ℤ) ^ 2 * N)) (QForm.Dvd (p : ℤ)), add_comm, sum_dvd_smul hP hN]
  have hec := hecke_identity p N hp hN
  rw [split] at hec
  set A := ∑ Q ∈ (redForms_hz ((p : ℤ) ^ 2 * N)).filter (fun Q => ¬ QForm.Dvd (p : ℤ) Q),
    wt Q with hA
  have hcard1 : ∑ Q ∈ (redForms_hz ((p : ℤ) ^ 2 * N)).filter (fun Q => ¬ QForm.Dvd (p : ℤ) Q),
      wt Q * (Nat.card {j : Fin (p + 1) // good p Q j} : ℚ) = A := by
    rw [hA]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [Finset.mem_filter] at hQ
    obtain ⟨hQ, hnd⟩ := hQ
    obtain ⟨-, hd⟩ := (mem_redForms_hz hpos).1 hQ
    obtain ⟨j, hj, huniq⟩ := good_unique p hp hp2 Q hnd (by rw [hd]; exact ⟨N, rfl⟩)
    have : Unique {j : Fin (p + 1) // good p Q j} :=
      ⟨⟨⟨j, hj⟩⟩, fun x => Subtype.ext (huniq x.1 x.2)⟩
    rw [Nat.card_unique]; simp
  have hdiv : ∑ Q' ∈ redForms_hz N, wt (Q'.smul (p : ℤ)) *
      (Nat.card {j : Fin (p + 1) // good p (Q'.smul (p : ℤ)) j} : ℚ) =
      ∑ Q' ∈ redForms_hz N, wt Q' *
        (((if (p : ℤ) ∣ N then (if QForm.Dvd (p : ℤ) Q' then (p : ℤ) + 1 else 1)
          else 1 + jacobiSym (-N) p : ℤ)) : ℚ) := by
    refine Finset.sum_congr rfl fun Q' hQ' => ?_
    obtain ⟨-, hd⟩ := (mem_redForms_hz hN).1 hQ'
    obtain ⟨h1, -⟩ := (mem_redForms_hz hN).1 hQ'
    have := card_good_smul p hp hp2 Q' (by rw [hd]; exact hN)
    rw [wt_smul hP, ← hd]
    congr 1
    rw [← this]; simp
  rw [hcard1, hdiv] at hec
  have hS : ∑ Q' ∈ redForms_hz N, wt (Q'.smul (p : ℤ)) = hurwitz N := by
    rw [hHN]; exact Finset.sum_congr rfl fun Q' _ => wt_smul hP Q'
  have hHsplit : hurwitz ((p : ℤ) ^ 2 * N) = A + hurwitz N := by
    rw [hH, split, ← hS]
  rw [← hHN] at hec
  have hsumN : ∑ Q' ∈ redForms_hz N, wt Q' = hurwitz N := hHN.symm
  by_cases hpN : (p : ℤ) ∣ N
  · have hJ : jacobiSym (-N) p = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨hp.ne_zero, fun h1 => ?_⟩
      have h2 : (p : ℤ) ∣ ((-N).gcd (p : ℤ) : ℤ) :=
        Int.dvd_coe_gcd ((dvd_neg).2 hpN) dvd_rfl
      rw [h1] at h2
      have := Int.eq_one_of_dvd_one (by positivity) h2
      have := hp.one_lt
      omega
    have hdsum : ∑ Q' ∈ (redForms_hz N).filter (QForm.Dvd (p : ℤ)), wt Q' =
        if (p : ℤ) ^ 2 ∣ N then hurwitz (N / (p : ℤ) ^ 2) else 0 := by
      split_ifs with h2
      · obtain ⟨D, hD⟩ := h2
        have hD0 : 0 < D := by
          rw [hD] at hN; exact pos_of_mul_pos_right hN hP2.le
        have hND : N / (p : ℤ) ^ 2 = D := by rw [hD]; exact Int.mul_ediv_cancel_left _ hP2.ne'
        have := sum_dvd_smul hP hD0 wt
        rw [← hD] at this
        rw [hND, hurwitz_eq_sum_hz _ hD0, this]
        exact Finset.sum_congr rfl fun Q' _ => wt_smul hP Q'
      · apply Finset.sum_eq_zero
        intro Q' hQ'
        exfalso
        rw [Finset.mem_filter] at hQ'
        obtain ⟨hQ', hdv⟩ := hQ'
        obtain ⟨Q0, hQ0⟩ := QForm.dvd_iff.1 hdv
        obtain ⟨-, hd⟩ := (mem_redForms_hz hN).1 hQ'
        apply h2
        refine ⟨Q0.disc, ?_⟩
        rw [← hd, hQ0, QForm.smul_disc]
    have hexp : ∑ Q' ∈ redForms_hz N, wt Q' *
        (((if (p : ℤ) ∣ N then (if QForm.Dvd (p : ℤ) Q' then (p : ℤ) + 1 else 1)
          else 1 + jacobiSym (-N) p : ℤ)) : ℚ) =
        hurwitz N + (p : ℚ) * ∑ Q' ∈ (redForms_hz N).filter (QForm.Dvd (p : ℤ)), wt Q' := by
      rw [Finset.sum_filter, Finset.mul_sum, ← hsumN, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Q' _ => ?_
      rw [ite_eq_left hpN]
      by_cases hd : QForm.Dvd (p : ℤ) Q'
      · simp only [ite_eq_left hd]; push_cast; ring
      · simp only [ite_eq_right hd]; push_cast; ring
    rw [hexp, hdsum] at hec
    rw [hHsplit, hJ, mul_ite, mul_zero] at *
    push_cast
    linarith
  · have hp2N : ¬ (p : ℤ) ^ 2 ∣ N := fun h => hpN (dvd_trans (dvd_pow_self _ two_ne_zero) h)
    rw [ite_eq_right hp2N, hHsplit]
    have : ∑ Q' ∈ redForms_hz N, wt Q' *
        (((if (p : ℤ) ∣ N then (if QForm.Dvd (p : ℤ) Q' then (p : ℤ) + 1 else 1)
          else 1 + jacobiSym (-N) p : ℤ)) : ℚ) = (1 + (jacobiSym (-N) p : ℚ)) * hurwitz N := by
      rw [← hsumN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q' _ => ?_
      rw [ite_eq_right hpN]; push_cast; ring
    rw [this] at hec
    linarith
theorem hurwitzP_sq_mul (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (M : ℤ) (hM : 0 < M) :
    hurwitzP p ((p : ℤ) ^ 2 * M) = hurwitzP p M - jacobiSym (-M) p * hurwitz M := by
  have hP2 : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  have h := hurwitz_prime_sq_mul p hp hp2 M hM
  unfold hurwitzP
  rw [ite_eq_left ⟨M, rfl⟩, Int.mul_ediv_cancel_left _ hP2, h]
  ring
theorem hurwitzP_eq_zero_of_dvd (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) (hpt : (p : ℤ) ∣ t) (ht : t ^ 2 ≤ 4 * (p : ℤ) ^ n) (h0 : t ≠ 0)
    (h1 : t ^ 2 ≠ (p : ℤ) ^ n) (h2 : t ^ 2 ≠ 4 * (p : ℤ) ^ n) :
    hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hP : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hP5 : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    obtain ⟨u, rfl⟩ := hpt
    have hu0 : u ≠ 0 := fun h => h0 (by rw [h]; ring)
    have e : ((p : ℤ) * u) ^ 2 = (p : ℤ) ^ 2 * u ^ 2 := by ring
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · exfalso
      interval_cases n
      · have : (p : ℤ) * u ^ 2 ≤ 4 := by
          have h := ht
          simp only [pow_one] at h
          nlinarith
        have : 0 < u ^ 2 := by positivity
        nlinarith
      · have hu : u ^ 2 ≤ 4 := by
          have h := ht
          nlinarith
        have hu1 : u ^ 2 ≠ 1 := fun h => h1 (by nlinarith)
        have hu4 : u ^ 2 ≠ 4 := fun h => h2 (by nlinarith)
        have : |u| ≤ 2 := by nlinarith [abs_nonneg u, sq_abs u]
        have hu' := abs_le.1 this
        obtain ⟨hl, hr⟩ := hu'
        interval_cases u <;> simp_all
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm : 1 ≤ m := by omega
      set M : ℤ := 4 * (p : ℤ) ^ m - u ^ 2 with hMdef
      have hpm : (p : ℤ) ^ (m + 2) = (p : ℤ) ^ 2 * (p : ℤ) ^ m := by ring
      have hEq : 4 * (p : ℤ) ^ (m + 2) - ((p : ℤ) * u) ^ 2 = (p : ℤ) ^ 2 * M := by
        rw [hMdef, hpm, e]; ring
      have hP2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
      have hMpos : 0 < M := by
        have hle : u ^ 2 ≤ 4 * (p : ℤ) ^ m := by
          rw [hpm, e] at ht; nlinarith
        have hne : u ^ 2 ≠ 4 * (p : ℤ) ^ m := fun h => h2 (by rw [hpm, e, h]; ring)
        omega
      rw [hEq, hurwitzP_sq_mul p hp hp2 M hMpos]
      by_cases hpu : (p : ℤ) ∣ u
      · have hpM : (p : ℤ) ∣ M := by
          rw [hMdef]
          exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
            (dvd_pow hpu (by norm_num))
        have hJ : jacobiSym (-M) p = 0 := by
          rw [jacobiSym.eq_zero_iff]
          refine ⟨hp.ne_zero, fun h1 => ?_⟩
          have h2 : (p : ℤ) ∣ ((-M).gcd (p : ℤ) : ℤ) :=
            Int.dvd_coe_gcd ((dvd_neg).2 hpM) dvd_rfl
          rw [h1] at h2
          have := Int.eq_one_of_dvd_one (by positivity) h2
          omega
        have hih := ih m (by omega) hm u hpu (by
            rw [hpm, e] at ht; nlinarith) hu0
          (fun h => h1 (by rw [hpm, e, h]))
          (fun h => h2 (by rw [hpm, e, h]; ring))
        rw [hJ]; simp [hih, hMdef]
      · have hpM : ¬ (p : ℤ) ∣ M := by
          intro h
          apply hpu
          have : (p : ℤ) ∣ u ^ 2 := by
            have h3 : (p : ℤ) ∣ 4 * (p : ℤ) ^ m :=
              dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
            have := dvd_sub h3 h
            simpa [hMdef] using this
          exact Int.Prime.dvd_pow' hp this
        have hnd2 : ¬ (p : ℤ) ^ 2 ∣ M := fun h => hpM (dvd_trans (dvd_pow_self _ two_ne_zero) h)
        have hJ : jacobiSym (-M) p = 1 := by
          have hcop : u.gcd (p : ℤ) = 1 := by
            have := (Int.isCoprime_iff_gcd_eq_one (m := u) (n := (p : ℤ))).1 ?_
            · exact this
            · have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
              exact (Prime.coprime_iff_not_dvd hpp).2 hpu |>.symm
          have hmod : (-M) % (p : ℤ) = (u ^ 2) % (p : ℤ) := by
            apply (Int.modEq_iff_dvd.2 _)
            have : u ^ 2 - -M = 4 * (p : ℤ) ^ m := by rw [hMdef]; ring
            rw [this]
            exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
          rw [jacobiSym.mod_left' hmod]
          exact jacobiSym.sq_one' hcop
        have hP : hurwitzP p M = hurwitz M := by
          unfold hurwitzP; rw [ite_eq_right hnd2]; simp
        rw [hJ, hP]; simp
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.OddEndAlg
section
noncomputable section
namespace RamanujanPetersson
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Module.Finite ℤ R]
omit [IsDomain R] [CharZero R] [Module.Finite ℤ R] in
lemma disc_of_sq_eq {ω : R} (hb : Function.Bijective (coordMap ω)) {s m : ℤ}
    (hω : ω ^ 2 = s * ω - m) {a f : ℤ} {P : ℤ} (hf : f ≠ 0)
    (hφ : ((a : R) + f * ω) ^ 2 = -(P : R)) :
    2 * a = -(f * s) ∧ f ^ 2 * (4 * m - s ^ 2) = 4 * P := by
  have hcoord : coordMap ω (a ^ 2 - f ^ 2 * m, 2 * a * f + f ^ 2 * s) = coordMap ω (-P, 0) := by
    simp only [coordMap]
    push_cast
    linear_combination hφ - (f : R) ^ 2 * hω
  have hpair := hb.1 hcoord
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨e1, e2⟩ := hpair
  have h2 : 2 * a = -(f * s) := by
    have : f * (2 * a + f * s) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hf
    · linarith
  refine ⟨h2, ?_⟩
  have : 4 * a ^ 2 = f ^ 2 * s ^ 2 := by
    calc 4 * a ^ 2 = (2 * a) ^ 2 := by ring
      _ = f ^ 2 * s ^ 2 := by rw [h2]; ring
  linear_combination (-4) * e1 + this
theorem endBasis_dichotomy (hrank : Module.finrank ℤ R = 2) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (n : ℕ) (_hn : Odd n) (π φ : R) (hπ : π ^ 2 = -((p ^ n : ℕ) : R)) (hφ : φ ^ 2 = -(p : R)) :
    ∃ c : ℕ,
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ {π})).toAddSubgroup.index = c ∧
      ((( ∀ z : R, ∃! uv : ℤ × ℤ, z = ((uv.1 : ℤ) : R) + ((uv.2 : ℤ) : R) * φ) ∧
          (c : ℤ) ^ 2 * (4 * p) = 4 * (p : ℤ) ^ n) ∨
       (p % 4 = 3 ∧
        ∃ ω : R, (∀ z : R, ∃! uv : ℤ × ℤ, z = ((uv.1 : ℤ) : R) + ((uv.2 : ℤ) : R) * ω) ∧
          ω ^ 2 = ((1 : ℤ) : R) * ω - (((p + 1) / 4 : ℤ) : R) ∧
          (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 2 * ω = (ε : R) * φ + 1) ∧
          (c : ℤ) ^ 2 * p = 4 * (p : ℤ) ^ n)) := by
  have hp0 : 0 < p ^ n := pow_pos hp.pos n
  have hq0 : (0 : ℤ) < ((p ^ n : ℕ) : ℤ) := by exact_mod_cast hp0
  obtain ⟨a, c, s, m, ω₁, hb, hω, hπ', hc, hdq, hN, hidx⟩ :=
    quad_data (R := R) hrank π 0 ((p ^ n : ℕ) : ℤ)
      (by rw [hπ]; push_cast; ring) (by nlinarith)
  obtain ⟨⟨a', f⟩, hφ'⟩ := hb.2 φ
  have hφeq : φ = (a' : R) + (f : R) * ω₁ := by rw [← hφ']; rfl
  have hf : f ≠ 0 := by
    rintro rfl
    have h1 : φ = a' := by simpa using hφeq
    rw [h1] at hφ
    have : ((a' ^ 2 + p : ℤ) : R) = 0 := by push_cast; linear_combination hφ
    have h2 : a' ^ 2 + p = 0 := by exact_mod_cast this
    nlinarith [sq_nonneg a', hp.pos]
  obtain ⟨h2a, hfD⟩ := disc_of_sq_eq hb hω hf (P := p) (a := a') (by rw [← hφeq, hφ]; simp)
  have hcD : (c : ℤ) ^ 2 * (4 * m - s ^ 2) = 4 * (p : ℤ) ^ n := by
    have := hdq; push_cast at this; linarith
  have hcc : ((c.natAbs : ℕ) : ℤ) ^ 2 = c ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  refine ⟨c.natAbs, hidx, ?_⟩
  have hg : f.natAbs = 1 ∨ f.natAbs = 2 := by
    have hdvd : f.natAbs ^ 2 ∣ 4 * p := by
      have : ((f.natAbs ^ 2 : ℕ) : ℤ) ∣ ((4 * p : ℕ) : ℤ) := by
        refine ⟨4 * m - s ^ 2, ?_⟩
        push_cast
        rw [sq_abs]; linarith
      exact_mod_cast this
    have hpg : ¬ p ∣ f.natAbs := by
      rintro ⟨k, hk⟩
      rw [hk] at hdvd
      obtain ⟨t, ht⟩ := hdvd
      have h4 : 4 = p * (k ^ 2 * t) := by
        have : p * 4 = p * (p * (k ^ 2 * t)) := by rw [mul_comm p 4, ht]; ring
        have := Nat.eq_of_mul_eq_mul_left hp.pos this
        omega
      have hpd : p ∣ 4 := ⟨_, h4⟩
      have := Nat.le_of_dvd (by norm_num) hpd
      omega
    have hcop : Nat.Coprime (f.natAbs ^ 2) p :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpg).symm.pow_left 2
    have h4 : f.natAbs ^ 2 ∣ 4 := hcop.dvd_of_dvd_mul_right hdvd
    have hle := Nat.le_of_dvd (by norm_num) h4
    have hpos : 0 < f.natAbs := Int.natAbs_pos.2 hf
    have : f.natAbs ≤ 2 := by nlinarith
    interval_cases hh : f.natAbs
    · left; rfl
    · right; rfl
  rcases hg with hg | hg
  · have hf1 : f = 1 ∨ f = -1 := by omega
    have hf2 : f ^ 2 = 1 := by rcases hf1 with rfl | rfl <;> norm_num
    have hD : 4 * m - s ^ 2 = 4 * p := by nlinarith
    left
    refine ⟨?_, ?_⟩
    · intro z
      obtain ⟨⟨x, y⟩, rfl⟩ := hb.2 z
      have hf2R : (f : R) ^ 2 = 1 := by exact_mod_cast hf2
      refine ⟨(x - y * f * a', y * f), ?_, ?_⟩
      · rw [hφeq]; simp only [coordMap]; push_cast
        linear_combination (-(y : R) * ω₁) * hf2R
      · rintro ⟨u', v'⟩ h
        have h' : coordMap ω₁ (x, y) = coordMap ω₁ (u' + v' * a', v' * f) := by
          simp only [coordMap] at h ⊢
          rw [h, hφeq]; push_cast; ring
        have h'' := hb.1 h'
        simp only [Prod.mk.injEq] at h'' ⊢
        obtain ⟨e1, e2⟩ := h''
        have hv : v' = y * f := by
          calc v' = v' * f ^ 2 := by rw [hf2, mul_one]
            _ = y * f := by rw [e2]; ring
        refine ⟨?_, hv⟩
        rw [hv] at e1; nlinarith
    · rw [hcc]; nlinarith
  · have hf1 : f = 2 ∨ f = -2 := by omega
    have hf2 : f ^ 2 = 4 := by rcases hf1 with rfl | rfl <;> norm_num
    have hD : 4 * m - s ^ 2 = p := by nlinarith
    have hpodd : (p : ℤ) % 2 = 1 := by
      have := hp.eq_one_or_self_of_dvd 2
      have hodd : ¬ 2 ∣ p := fun h => by
        have := this h; omega
      omega
    obtain ⟨u, hu⟩ : Odd s := by
      rcases Int.even_or_odd s with ⟨w, hw⟩ | h
      · exfalso
        have : (p : ℤ) = 4 * (m - w ^ 2) := by rw [← hD, hw]; ring
        omega
      · exact h
    have hpN : (p : ℤ) = 4 * (m - u ^ 2 - u) - 1 := by rw [← hD, hu]; ring
    have hp4 : p % 4 = 3 := by omega
    have hdiv : ((p : ℤ) + 1) / 4 = m - u ^ 2 - u := by omega
    right
    refine ⟨hp4, ω₁ - u, ?_, ?_, ?_, ?_⟩
    · intro z
      obtain ⟨⟨x, y⟩, rfl⟩ := hb.2 z
      refine ⟨(x + y * u, y), ?_, ?_⟩
      · simp only [coordMap]; push_cast; ring
      · rintro ⟨u', v'⟩ h
        have h' : coordMap ω₁ (x, y) = coordMap ω₁ (u' - v' * u, v') := by
          simp only [coordMap] at h ⊢
          rw [h]; push_cast; ring
        have h'' := hb.1 h'
        simp only [Prod.mk.injEq] at h'' ⊢
        obtain ⟨e1, e2⟩ := h''
        refine ⟨?_, e2.symm⟩
        rw [e1, e2]; ring
    · rw [hdiv]
      subst hu
      push_cast
      push_cast at hω
      linear_combination hω
    · rcases hf1 with rfl | rfl
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [hφeq]
        have : a' = -s := by omega
        subst this
        subst hu
        push_cast
        ring
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [hφeq]
        have : a' = s := by omega
        subst this
        subst hu
        push_cast
        ring
    · rw [hcc]; nlinarith
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.SS.CMTransfer
section
noncomputable section
namespace RamanujanPetersson
open WeierstrassCurve WeierstrassCurve.Affine
variable {F F' : Type*} [Field F] [Field F']
noncomputable def pointEquivMapRingEquiv (W : WeierstrassCurve F) (e : F ≃+* F') :
    W.toAffine.Point ≃ (W.map (e : F →+* F')).toAffine.Point :=
  Equiv.ofBijective
    (fun P => match P with
      | .zero => .zero
      | .some x y h => .some (e x) (e y)
          ((W.toAffine.map_nonsingular (f := (e : F →+* F')) e.injective x y).mpr h))
    (by
      constructor
      · rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPP
        · rfl
        · cases hPP
        · cases hPP
        · have h1 := Point.some.inj hPP
          simp only [Point.some.injEq]
          exact ⟨e.injective h1.1, e.injective h1.2⟩
      · rintro (_ | ⟨x, y, h⟩)
        · exact ⟨.zero, rfl⟩
        · refine ⟨.some (e.symm x) (e.symm y) ?_, ?_⟩
          · rw [← W.toAffine.map_nonsingular (f := (e : F →+* F')) e.injective]
            simpa using h
          · simp)
theorem traceFrob_map_ringEquiv [Fintype F] [Fintype F'] (W : WeierstrassCurve F) (e : F ≃+* F') :
    traceFrob (W.map (e : F →+* F')) = traceFrob W := by
  unfold traceFrob
  rw [Nat.card_congr (pointEquivMapRingEquiv W e), Fintype.card_congr e.toEquiv]
end RamanujanPetersson
end
end
