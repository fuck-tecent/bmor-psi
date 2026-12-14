import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset
noncomputable section
namespace AffineRows

abbrev X (p : ℕ) := Fin 4 → Fin p
abbrev Y (p : ℕ) := Fin p × Fin p

def sample {p : ℕ} (x : X p) (q : ℕ) : Y p :=
  (⟨((x 0).val * q + (x 1).val) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt (x 0).isLt)⟩,
   ⟨((x 2).val * q + (x 3).val) % p, Nat.mod_lt _ (Nat.zero_lt_of_lt (x 2).isLt)⟩)

def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card α : ℝ)

private lemma affine_unique_lt {p q r : ℕ} (hp : p.Prime) (hr : r < p) (hqr : q < r)
    {a b c d : Fin p} (hq : a.val * q + b.val ≡ c.val * q + d.val [MOD p])
    (hs : a.val * r + b.val ≡ c.val * r + d.val [MOD p]) : a = c ∧ b = d := by
  have hcop : p.Coprime (r - q) :=
    hp.coprime_iff_not_dvd.mpr fun h =>
      (not_le_of_gt ((Nat.sub_le r q).trans_lt hr)) (Nat.le_of_dvd (Nat.sub_pos_of_lt hqr) h)
  have hdiff := Nat.ModEq.sub
    (Nat.add_le_add_right (Nat.mul_le_mul_left a.val hqr.le) b.val)
    (Nat.add_le_add_right (Nat.mul_le_mul_left c.val hqr.le) d.val) hs hq
  rw [Nat.add_sub_add_right, Nat.add_sub_add_right, ← Nat.mul_sub, ← Nat.mul_sub] at hdiff
  have ha : a = c := Fin.ext ((hdiff.cancel_right_of_coprime hcop).eq_of_lt_of_lt a.isLt c.isLt)
  subst c
  exact ⟨rfl, Fin.ext ((Nat.ModEq.add_left_cancel' _ hq).eq_of_lt_of_lt b.isLt d.isLt)⟩

private lemma affine_unique {p q r : ℕ} (hp : p.Prime) (hq : q < p) (hr : r < p)
    (hne : q ≠ r) {a b c d : Fin p}
    (h : a.val * q + b.val ≡ c.val * q + d.val [MOD p])
    (h' : a.val * r + b.val ≡ c.val * r + d.val [MOD p]) : a = c ∧ b = d := by
  rcases lt_or_gt_of_ne hne with hqr | hrq
  · exact affine_unique_lt hp hr hqr h h'
  · exact affine_unique_lt hp hq hrq h' h

lemma pair_bij {p q r : ℕ} (hp : p.Prime) (hq : q < p) (hr : r < p) (hne : q ≠ r) :
    Function.Bijective (fun x : X p => (sample x q, sample x r)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y he
    have h01 : x 0 = y 0 ∧ x 1 = y 1 := affine_unique hp hq hr hne
      (congrArg (fun z : Y p × Y p => z.1.1.val) he)
      (congrArg (fun z : Y p × Y p => z.2.1.val) he)
    have h23 : x 2 = y 2 ∧ x 3 = y 3 := affine_unique hp hq hr hne
      (congrArg (fun z : Y p × Y p => z.1.2.val) he)
      (congrArg (fun z : Y p × Y p => z.2.2.val) he)
    funext i
    fin_cases i
    · exact h01.1
    · exact h01.2
    · exact h23.1
    · exact h23.2
  · simp only [X, Y, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    ring

lemma row_size {Q p q : ℕ} {H L M c B b f g : ℝ}
    (hQ : 1 ≤ Q) (hlo : Q ≤ q) (hhi : q < 2 * Q)
    (hH : 0 < H) (hL : 0 < L) (hM : 0 ≤ M) (hc : 0 < c)
    (hp : (p : ℝ) < 4 * H / Q) (hB : c * H / L ≤ B)
    (hb : H / ((q : ℝ) * L ^ 2) ≤ b) (hf : |f| ≤ M) (hg : |g| ≤ M) :
    |(p : ℝ)^2 * (f * g / (B * b))| ≤ 32*M^2*L^3/(c*Q) := by
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q from hQ)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q from hQ.trans hlo)
  have hq : (q : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast hhi.le
  have hb' : H / (2 * (Q : ℝ) * L ^ 2) ≤ b := by
    refine le_trans ?_ hb
    gcongr
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_div, abs_mul, abs_of_pos (mul_pos hB0 hb0)]
  calc
    _ ≤ (4 * H / (Q : ℝ)) ^ 2 *
        (M * M / ((c * H / L) * (H / (2 * (Q : ℝ) * L ^ 2)))) := by
      gcongr
    _ = _ := by
      field_simp
      ring

private lemma var_sum {α : Type} [Fintype α] (S : Finset ℕ) (f : ℕ → α → ℝ) :
    avg (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, avg (f i) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

private lemma var_center {α : Type} [Fintype α] [Nonempty α] (f g : α → ℝ)
    (a b : ℝ) (hf : avg f = a) (hg : avg g = b) :
    avg (fun x => (f x - a) * (g x - b)) = avg (fun x => f x * g x) - a * b := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  have he (x : α) : (f x - a) * (g x - b) =
      f x * g x - f x * b - a * g x + a * b := by ring
  unfold avg at *
  simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul]
  have hf' := (div_eq_iff hc).mp hf
  have hg' := (div_eq_iff hc).mp hg
  rw [hf', hg']
  field_simp
  ring

lemma avg_variance {α : Type} [Fintype α] [Nonempty α] (S : Finset ℕ)
    (z : ℕ → α → ℝ) (m : ℕ → ℝ) (D : ℝ)
    (hm : ∀ q ∈ S, avg (z q) = m q)
    (hi : ∀ q ∈ S, ∀ r ∈ S, q ≠ r → avg (fun x => z q x * z r x) = m q * m r)
    (hb : ∀ q ∈ S, ∀ x, |z q x| ≤ D) :
    avg (fun x => ∑ q ∈ S, z q x) = ∑ q ∈ S, m q ∧
    avg (fun x => ((∑ q ∈ S, z q x) - ∑ q ∈ S, m q)^2) ≤ (S.card : ℝ) * D^2 := by
  refine ⟨(var_sum S z).trans (sum_congr rfl hm), ?_⟩
  let w := fun q x => z q x - m q
  have he (x : α) : ((∑ q ∈ S, z q x) - ∑ q ∈ S, m q)^2 =
      ∑ q ∈ S, ∑ r ∈ S, w q x * w r x := by
    dsimp only [w]
    rw [← sum_sub_distrib, pow_two, sum_mul]
    simp only [mul_sum]
  simp_rw [he]
  rw [var_sum S (fun q x => ∑ r ∈ S, w q x * w r x)]
  calc
    _ ≤ ∑ _q ∈ S, D ^ 2 := by
      refine sum_le_sum fun q hq => ?_
      rw [var_sum S (fun r x => w q x * w r x), sum_eq_single_of_mem q hq]
      · dsimp only [w]
        rw [var_center _ _ _ _ (hm q hq) (hm q hq)]
        refine (sub_le_self _ (mul_self_nonneg _)).trans ?_
        unfold avg
        have hc : (0 : ℝ) < Fintype.card α := by positivity
        rw [div_le_iff₀ hc]
        calc
          _ ≤ ∑ _x : α, D ^ 2 := by
            refine sum_le_sum fun x _ => ?_
            rw [← pow_two, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hb q hq x) 2
          _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
      · intro r hr hne
        dsimp only [w]
        rw [var_center _ _ _ _ (hm q hq) (hm r hr), hi q hq r hr hne.symm, sub_self]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

lemma avg_pair {p q r : ℕ} (hp : p.Prime) (hq : q < p) (hr : r < p) (hne : q ≠ r)
    (f g : Y p → ℝ) :
    avg (fun x : X p => f (sample x q) * g (sample x r)) = avg f * avg g := by
  let e := Equiv.ofBijective _ (pair_bij hp hq hr hne)
  have he : (∑ x : X p, f (sample x q) * g (sample x r)) =
      ∑ y : Y p × Y p, f y.1 * g y.2 :=
    e.sum_comp (fun y => f y.1 * g y.2)
  unfold avg
  rw [he, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    div_mul_div_comm, Finset.sum_mul_sum]

lemma avg_sample {p q : ℕ} (hp : p.Prime) (hq : q < p) (h0 : q ≠ 0) (f : Y p → ℝ) :
    avg (fun x : X p => f (sample x q)) = avg f := by
  have h : avg (fun _ : Y p => (1 : ℝ)) = 1 := by
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    simp only [avg, sum_const, card_univ, nsmul_eq_mul, mul_one, Y, Fintype.card_prod,
      Fintype.card_fin, Nat.cast_mul]
    exact div_self (by positivity)
  simpa only [mul_one, h] using avg_pair hp hq hp.pos h0 f (fun _ => 1)

lemma avg_table {p : ℕ} (hp : p.Prime) (v : ℕ → ℕ → ℝ) :
    avg (fun y : Y p => (p : ℝ)^2 * v y.1.val y.2.val) =
      ∑ i ∈ range p, ∑ j ∈ range p, v i j := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  unfold avg Y
  rw [← Finset.mul_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← pow_two,
    mul_div_cancel_left₀ _ (by positivity), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range p, v i j) p

end AffineRows
end
open AffineRows

theorem Conjectures.Goldbach.FixedEvenAffineOffdiagonalVariance : (by
  classical
  exact ∀ (Q p : ℕ) (S : Finset ℕ) (B : ℝ) (b : ℕ → ℝ)
    (F : ℕ → ℕ → ℝ), 1 ≤ Q → p.Prime → 2*Q ≤ p →
    (∀ q ∈ S, Q ≤ q ∧ q < 2*Q) →
    let X := Fin 4 → Fin p
    let k := fun (x : X) q => ((x 0).val*q + (x 1).val) % p
    let j := fun (x : X) q => ((x 2).val*q + (x 3).val) % p
    let V := fun q r s => if r = s then 0 else F q r * F q s / (B * b q)
    let J := ∑ q ∈ S, ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range p, V q r s
    let Z := fun x : X => ∑ q ∈ S, (p : ℝ)^2 * V q (k x q) (j x q)
    let E := fun (R : Finset X) (f : X → ℝ) => (∑ x ∈ R, f x) / (R.card : ℝ)
    ∀ H L M c : ℝ, 0 < H → 0 < L → 0 ≤ M → 0 < c →
    2*H/Q < p → (p : ℝ) < 4*H/Q → c*H/L ≤ B →
    (∀ q ∈ S, H/((q : ℝ)*L^2) ≤ b q ∧ ∀ r < p, |F q r| ≤ M) →
    E Finset.univ Z = J ∧
      E Finset.univ (fun x => (Z x-J)^2) ≤ 1024*M^4*L^6/(c^2*Q)) := by
  classical
  intro Q p S B b F hQ hp h2 hS X' k j V J Z E H L M c hH hL hM hc _ hu hB hb
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let w := fun (q : ℕ) (y : Y p) => (p : ℝ)^2 * V q y.1.val y.2.val
  let z := fun (q : ℕ) (x : X p) => w q (sample x q)
  let m := fun q => ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range p, V q r s
  let D := 32*M^2*L^3/(c*Q)
  have hq (q : ℕ) (h : q ∈ S) : q < p := (hS q h).2.trans_le h2
  have hw (q : ℕ) : avg (w q) = m q := avg_table hp (V q)
  have hm (q : ℕ) (h : q ∈ S) : avg (z q) = m q :=
    (avg_sample hp (hq q h) (Nat.ne_of_gt (hQ.trans (hS q h).1)) (w q)).trans (hw q)
  have hi (q : ℕ) (h : q ∈ S) (r : ℕ) (h' : r ∈ S) (hne : q ≠ r) :
      avg (fun x => z q x * z r x) = m q * m r := by
    exact (avg_pair hp (hq q h) (hq r h') hne (w q) (w r)).trans
      (congrArg₂ (· * ·) (hw q) (hw r))
  have hbnd (q : ℕ) (h : q ∈ S) (x : X p) : |z q x| ≤ D := by
    dsimp only [z, w, V]
    split
    · rw [mul_zero, abs_zero]
      dsimp only [D]
      positivity
    · exact row_size hQ (hS q h).1 (hS q h).2 hH hL hM hc hu hB (hb q h).1
        ((hb q h).2 _ (sample x q).1.isLt) ((hb q h).2 _ (sample x q).2.isLt)
  have hcard : S.card ≤ Q := by
    have hsub : S ⊆ Finset.Ico Q (2 * Q) := fun q h => Finset.mem_Ico.mpr (hS q h)
    have h := Finset.card_le_card hsub
    rw [Nat.card_Ico] at h
    omega
  have hD : (S.card : ℝ) * D^2 ≤ 1024*M^4*L^6/(c^2*Q) := by
    have hQ' : 0 < (Q : ℝ) := by exact_mod_cast (show 0 < Q from hQ)
    calc
      _ ≤ (Q : ℝ) * D^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
      _ = _ := by
        dsimp only [D]
        field_simp
        ring
  obtain ⟨hmean, hvar⟩ := avg_variance S z m D hm hi hbnd
  dsimp only [E]
  rw [Finset.card_univ]
  exact ⟨hmean, hvar.trans hD⟩
