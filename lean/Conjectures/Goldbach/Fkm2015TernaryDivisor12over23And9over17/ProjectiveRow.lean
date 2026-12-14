import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.CorrelationBasic
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.RowDefs

/-!
The substitution x=u r/(l−j r) turns a shifted product of rows into
a projective correlation, apart from at most three missing points.
-/

noncomputable section
namespace Dwork.FKM
open Finset
open scoped ComplexConjugate
variable {p : ℕ} [Fact p.Prime]

theorem norm_traceRow (u l j r : ZMod p) : ‖traceRow u l j r‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  unfold traceRow
  split
  · rw [norm_zero]
    positivity
  · exact norm_kl _

private lemma inverse_row {u l j r : ZMod p} (hu : u ≠ 0) (hl : l ≠ 0)
    (hr : r ≠ 0 ∧ l-j*r ≠ 0) :
    let x := u*r/(l-j*r)
    (x ≠ 0 ∧ u+j*x ≠ 0) ∧ l*x/(u+j*x) = r := by
  have hd := hr.2
  have he : u+j*(u*r/(l-j*r)) = u*l/(l-j*r) := by field_simp; ring
  dsimp only
  rw [he]
  refine ⟨⟨div_ne_zero (mul_ne_zero hu hr.1) hd, div_ne_zero (mul_ne_zero hu hl) hd⟩, ?_⟩
  rw [div_eq_iff (div_ne_zero (mul_ne_zero hu hl) hd)]
  field_simp

private lemma sum_row_mul {u l : ZMod p} (hu : u ≠ 0) (hl : l ≠ 0) (j : ZMod p)
    (f : ZMod p → ℂ) :
    (∑ r, traceRow u l j r * f r) =
      ∑ x, if x = 0 ∨ u+j*x = 0 then 0 else kl x * f (l*x/(u+j*x)) := by
  have hback (x : ZMod p) (hx : x ≠ 0 ∧ u+j*x ≠ 0) :
      let r := l*x/(u+j*x)
      (r ≠ 0 ∧ l-j*r ≠ 0) ∧ u*r/(l-j*r) = x := by
    simpa only [neg_mul, sub_eq_add_neg, neg_neg] using
      inverse_row (j := -j) hl hu (r := x)
        (by simpa only [neg_mul, sub_neg_eq_add] using hx)
  have hfront (r : ZMod p) (hr : r ≠ 0 ∧ l-j*r ≠ 0) := inverse_row hu hl hr
  calc
    _ = ∑ r ∈ univ.filter (fun r => r ≠ 0 ∧ l-j*r ≠ 0), kl (u*r/(l-j*r)) * f r := by
      rw [sum_filter]
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : r = 0 ∨ l-j*r = 0
      · rw [traceRow, ite_eq_left hr, zero_mul, ite_eq_right (by tauto)]
      · rw [traceRow, ite_eq_right hr, ite_eq_left (by tauto)]
    _ = ∑ x ∈ univ.filter (fun x => x ≠ 0 ∧ u+j*x ≠ 0), kl x * f (l*x/(u+j*x)) := by
      refine sum_bij' (fun r _ => u*r/(l-j*r)) (fun x _ => l*x/(u+j*x))
        (fun r hr => mem_filter.mpr ⟨mem_univ _, (hfront r (mem_filter.mp hr).2).1⟩)
        (fun x hx => mem_filter.mpr ⟨mem_univ _, (hback x (mem_filter.mp hx).2).1⟩)
        (fun r hr => (hfront r (mem_filter.mp hr).2).2)
        (fun x hx => (hback x (mem_filter.mp hx).2).2) ?_
      intro r hr
      rw [(hfront r (mem_filter.mp hr).2).2]
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x = 0 ∨ u+j*x = 0
      · rw [ite_eq_left hx, ite_eq_right (by tauto)]
      · rw [ite_eq_right hx, ite_eq_left (by tauto)]

private lemma norm_sum_omit (f : ZMod p → ℂ) (P : ZMod p → Prop) [DecidablePred P]
    (a b : ZMod p) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hp : ∀ x, P x → x = 0 ∨ x = a ∨ x = b) :
    ‖∑ x, if P x then 0 else f x‖ ≤ ‖∑ x, f x‖ + 3 * B := by
  let S : Finset (ZMod p) := {0,a,b}
  have hs : (S.card : ℝ) ≤ 3 := by
    have hc : S.card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
    exact_mod_cast hc
  have he : (∑ x, if P x then 0 else f x) =
      (∑ x, f x) - ∑ x ∈ S, if P x then f x else 0 := by
    rw [sum_subset (subset_univ S) (fun x _ hx => ite_eq_right (fun e => hx <| by
      simpa only [S, mem_insert, mem_singleton] using hp x e)), ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp
  rw [he]
  apply (norm_sub_le _ _).trans
  refine add_le_add le_rfl ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ _x ∈ S, B := sum_le_sum fun x _ => by split <;> simp [hf, hB]
    _ ≤ 3 * B := by rw [sum_const, nsmul_eq_mul]; gcongr

private lemma root_of_linear {a b x : ZMod p} (hab : b = 0 → a ≠ 0)
    (hx : a+b*x = 0) : x = -a/b := by
  have hb : b ≠ 0 := by
    intro e
    exact hab e (by simpa [e] using hx)
  rw [eq_div_iff hb, mul_comm]
  exact eq_neg_of_add_eq_zero_right hx

theorem norm_sum_traceRow {u l : ZMod p} (hu : u ≠ 0) (hl : l ≠ 0) (j : ZMod p) :
    ‖∑ r : ZMod p, traceRow u l j r‖ ≤ 8 * Real.sqrt (p : ℝ) := by
  have he := sum_row_mul hu hl j (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  have h := norm_sum_omit (fun x : ZMod p => kl x) (fun x => x = 0 ∨ u+j*x = 0)
    (-u/j) 0 (by positivity) norm_kl
    (fun x hx => hx.imp_right (fun e => Or.inl (root_of_linear (fun _ => hu) e)))
  rw [sum_kl, norm_zero] at h
  linarith [Real.sqrt_nonneg (p : ℝ)]

private lemma row_transform (u l v k j i t x : ZMod p) :
    (if x = 0 ∨ u+j*x = 0 then 0
      else kl x * conj (traceRow v k i (l*x/(u+j*x)+t))) =
    (if x = 0 ∨ u+j*x = 0 ∨ t*u+(l+t*j)*x = 0 then 0
      else if (k*j-i*(l+t*j))*x+(k-i*t)*u = 0 then 0
      else kl x * conj (kl ((v*(l+t*j)*x+v*t*u)/((k*j-i*(l+t*j))*x+(k-i*t)*u)))) := by
  by_cases hx : x = 0
  · simp only [hx, true_or, ite_true]
  by_cases hu : u+j*x = 0
  · simp only [hu, true_or, or_true, ite_true]
  let r := l*x/(u+j*x)+t
  have hr : r * (u+j*x) = t*u+(l+t*j)*x := by
    unfold r
    rw [add_mul, div_mul_cancel₀ _ hu]
    ring
  have hd : (k-i*r)*(u+j*x) = (k*j-i*(l+t*j))*x+(k-i*t)*u := by
    rw [sub_mul, mul_assoc i r, hr]
    ring
  have hn : v*r*(u+j*x) = v*(l+t*j)*x+v*t*u := by rw [mul_assoc, hr]; ring
  have h0 : t*u+(l+t*j)*x = 0 ↔ r = 0 := by
    rw [← hr, mul_eq_zero, or_iff_left hu]
  have h1 : (k*j-i*(l+t*j))*x+(k-i*t)*u = 0 ↔ k-i*r = 0 := by
    rw [← hd, mul_eq_zero, or_iff_left hu]
  rw [ite_eq_right (not_or.mpr ⟨hx,hu⟩)]
  change kl x * conj (traceRow v k i r) = _
  have he : v*r/(k-i*r) = (v*(l+t*j)*x+v*t*u)/((k*j-i*(l+t*j))*x+(k-i*t)*u) := by
    rw [← hn, ← hd, mul_div_mul_right _ _ hu]
  simp only [hx, hu, false_or, h0, h1, traceRow, he]
  split_ifs <;> simp_all only [or_self, or_true, true_or, map_zero, mul_zero, not_true_eq_false,
    not_false_eq_true]

private lemma non_identity {u l v k j i t : ZMod p} (hu : u ≠ 0) (hl : l ≠ 0)
    (hv : v ≠ 0) (h : t ≠ 0 ∨ u*k ≠ v*l ∨ u*i ≠ v*j) :
    k*j-i*(l+t*j) ≠ 0 ∨ v*t*u ≠ 0 ∨ v*(l+t*j) ≠ (k-i*t)*u := by
  by_contra! he
  obtain ⟨hc,hb,ha⟩ := he
  have ht := (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hu)).resolve_left hv
  subst t
  simp only [zero_mul, add_zero, mul_zero, sub_zero] at ha hc
  rcases h with h|h|h
  · exact h rfl
  · exact h (by rw [mul_comm u k, ha])
  · apply h
    apply mul_right_cancel₀ hl
    linear_combination -u * hc - j * ha

theorem row_corr (hc : CorrBound) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {p : ℕ} [Fact p.Prime] {u l v k : ZMod p} (j i t : ZMod p),
      u ≠ 0 → l ≠ 0 → v ≠ 0 → k ≠ 0 → (t ≠ 0 ∨ u*k ≠ v*l ∨ u*i ≠ v*j) →
      ‖∑ r : ZMod p, traceRow u l j r * conj (traceRow v k i (r+t))‖ ≤ C*p*Real.sqrt p := by
  obtain ⟨C,hC,hcorr⟩ := hc
  refine ⟨C+12,by linarith,?_⟩
  intro p _ u l v k j i t hu hl hv hk h
  have hdet : v*(l+t*j) * ((k-i*t)*u) - v*t*u*(k*j-i*(l+t*j)) ≠ 0 := by
    rw [show v*(l+t*j) * ((k-i*t)*u) - v*t*u*(k*j-i*(l+t*j)) = v*l*k*u by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hv hl) hk) hu
  let f (x : ZMod p) := if (k*j-i*(l+t*j))*x+(k-i*t)*u = 0 then (0:ℂ)
    else kl x * conj (kl ((v*(l+t*j)*x+v*t*u)/((k*j-i*(l+t*j))*x+(k-i*t)*u)))
  have hmain : ‖∑ x, f x‖ ≤ C * p * Real.sqrt p :=
    hcorr p _ _ _ _ hdet (non_identity hu hl hv h)
  have hf (x : ZMod p) : ‖f x‖ ≤ 4 * (p : ℝ) := by
    unfold f
    split
    · rw [norm_zero]
      positivity
    rw [norm_mul, RCLike.norm_conj]
    apply (mul_le_mul (norm_kl _) (norm_kl _) (norm_nonneg _) (by positivity)).trans_eq
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
    ring
  let P (x : ZMod p) := x = 0 ∨ u+j*x = 0 ∨ t*u+(l+t*j)*x = 0
  have hP (x : ZMod p) (hx : P x) : x = 0 ∨ x = -u/j ∨ x = -(t*u)/(l+t*j) := by
    rcases hx with e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl (root_of_linear (fun _ => hu) e))
    refine Or.inr (Or.inr (root_of_linear ?_ e))
    intro he
    exact mul_ne_zero (fun et => hl (by simpa [et] using he)) hu
  rw [sum_row_mul hu hl j (fun r => conj (traceRow v k i (r+t)))]
  simp_rw [row_transform]
  refine (norm_sum_omit f P _ _ (by positivity) hf hP).trans ?_
  have hsmall : (p : ℝ) ≤ p * Real.sqrt p :=
    le_mul_of_one_le_right (by positivity) (one_le_sqrt_prime p)
  linarith

end Dwork.FKM
