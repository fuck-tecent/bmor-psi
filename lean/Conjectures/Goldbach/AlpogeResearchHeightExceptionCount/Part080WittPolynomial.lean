import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part059Main
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part000Degree
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part012Lists
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part063HomogeneousEvaluation
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part077Extraction

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.ExceptionalPolynomial
section

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

lemma homogeneous_avoid {α K : Type} [Nonempty α] [Field K]
    {q : MvPolynomial α K} (hne : q ≠ 0) {d : ℕ}
    (hd : q.totalDegree ≤ d) (hcard : d < Cardinal.mk K) :
    ∃ g : MvPolynomial α K, g ≠ 0 ∧ g.IsHomogeneous d ∧
      ∀ x : α → K, eval x g ≠ 0 → ∃ c : K, eval (c • x) q ≠ 0 := by
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_homogeneousComponent q).trans_ne hne)
  have hid : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hd
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨homogeneousComponent i q * X a ^ (d - i),
    mul_ne_zero hn (pow_ne_zero _ (X_ne_zero _)), ?_, ?_⟩
  · simpa only [Nat.add_sub_of_le hid] using
      (homogeneousComponent_isHomogeneous i q).mul (isHomogeneous_X_pow a (d - i))
  intro x hx
  let p := ∑ n ∈ Finset.range (q.totalDegree + 1),
    Polynomial.monomial n (eval x (homogeneousComponent n q))
  have hp : p.coeff i ≠ 0 := by
    rw [map_mul] at hx
    unfold p
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
      exact left_ne_zero_of_mul hx
    · intro j _ hj
      rw [Polynomial.coeff_monomial]
      simp [hj, Ne.symm hj]
  have hpd : p.natDegree ≤ d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn =>
      (Polynomial.natDegree_monomial_le _).trans
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hd)
  obtain ⟨c, hc⟩ := p.exists_eval_ne_zero_of_natDegree_lt_card
    (fun h => hp (by rw [h, Polynomial.coeff_zero]))
    ((Nat.cast_le.mpr hpd).trans_lt hcard)
  refine ⟨c, ne_of_eq_of_ne ?_ hc⟩
  conv_lhs => rw [← sum_homogeneousComponent q, map_sum]
  unfold p
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_monomial,
    OAI.NumberTheory.ABC.Curve.eval_smul (homogeneousComponent_isHomogeneous j q), mul_comm]

open OAI.NumberTheory.ABC.Zero

/-- The initial polynomial suffices. -/
lemma IsTarget.project {α β : Type} [Nonempty α] [Fintype α] [DecidableEq α]
    {E T₀ p s : ℕ} [Fact p.Prime] [NeZero s]
    {M : β → (Matrix α α (W p s (ZMod p)))ˣ}
    (hT : 0 < T₀) (hp : (rise (Fintype.card α))^[s - 1] T₀ < p)
    {f : WP α s (ZMod p)} (hn : f ≠ 0)
    (hf : IsTarget E M (2 * (1 / T₀)) (T₀ * (p : ℝ) ^ (s - 1)) f) :
    ∃ g : MvPolynomial α (ZMod p), g ≠ 0 ∧
      g.IsHomogeneous ((rise (Fintype.card α))^[s - 1] T₀) ∧
      Avoids E T₀ M (1 / T₀) g := by
  let S := {z | Low (wt p) ((p : ℝ) ^ (s - 1)) (shift (p := p) z f)}
  obtain ⟨q, hq, hd, hz⟩ := OAI.NumberTheory.ABC.Zero.project (S := S) (s - 1) T₀
    (Nat.sub_lt (NeZero.pos s) zero_lt_one) hp ⟨hn, hf.deg, fun _ h => h⟩
  obtain ⟨g, hg, hgd, hv⟩ := homogeneous_avoid hq hd
    (by rw [Cardinal.mk_fintype, ZMod.card, Nat.cast_lt]; exact hp)
  refine ⟨g, hg, hgd, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := hv _ hx
  have hm : (fun i => W.teich c * x i) ∉ S := fun h => hc (by
    have eq : c • (W.base ∘ x) = fun i => (W.teich c * x i).slot 0 := by
      funext i; rw [← W.base_apply, map_mul]
      simp [W.base_apply]
    rw [eq]; exact hz _ h)
  obtain ⟨f', htarget, hne⟩ := hf.extract (x := x) (W.teich c) (by
    rw [one_div, inv_mul_cancel_left₀ (by positivity)]; exact hm)
  rintro _ ⟨k, rfl⟩
  rw [Nat.cast_mul, mul_comm (T₀ : ℝ), mul_assoc]
  exact ⟨f' ^ k, htarget.pow _, by rw [map_pow]; exact pow_ne_zero _ hne⟩

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount

end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.WittPolynomial
section

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

open OAI.NumberTheory.ABC.Zero Filter

lemma unit_ge {n : ℕ} (hn : 0 < n) (E m : ℕ) :
    10*E ≤ unitScale n E m := by
  unfold unitScale buffer
  exact ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ hn)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

lemma margin {n E A s P : ℝ} (hn : 1 ≤ n) (he : 0 < E)
    (ha : 0 < A) (hp : 0 < P) (hw : 2*(E+s) ≤ A) :
    let T := n * (10*E + 2) * A
    Margin n s E (2*(1/T)) (T*P) (10*E*(A*P)) (A*P) := by
  intro T t ht
  have : 0 < n := zero_lt_one.trans_le hn
  have h : 3 ≤ n * (10*E + 2) / E :=
    (le_div_iff₀ he).mpr (le_trans (by linarith : 3*E ≤ 10*E + 2)
      (le_mul_of_one_le_left (by positivity) hn))
  calc
    _ = (t-1)*(10*E + 2)*A*P - (n * (10*E + 2) / E)*t*A*P + 2*(E+s)*P := by
      dsimp only [T]; field_simp
    _ ≤ (t-1)*(10*E + 2)*A*P - 3*t*A*P + A*P := by gcongr
    _ = _ := by ring

lemma start {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β]
    {E m p : ℕ} [Fact p.Prime] (he : 0 < E) (hp : E < p)
    (hm : m = number (Fintype.card α) (Fintype.card β) E)
    (M : β → (Matrix α α (W p (m+1) (ZMod p)))ˣ) :
    let T := unitScale (Fintype.card α) E m
    ∃ f, f ≠ 0 ∧ IsTarget E M (2*(1/T)) (T * (p:ℝ)^m) f := by
  have : 0 < p := he.trans hp
  have : 0 < buffer E m := by unfold buffer; positivity
  dsimp only
  refine initial (k:=10*E) (L:=dilation (Fintype.card α) E)
    (B:=buffer E m * p ^ m) M hp (by positivity) hm (by positivity) ?_ ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · unfold unitScale
    push_cast
    exact (mul_assoc ..).ge
  · unfold dilation unitScale
    push_cast
    conv_rhs => rw [add_mul, one_mul]
    refine lt_of_eq_of_lt ?_ (lt_add_of_pos_right _ (by positivity))
    ring
  · unfold unitScale
    push_cast
    apply margin (by exact_mod_cast (Fintype.card_pos (α:=α))) (by positivity)
      (by positivity) (by positivity)
    unfold buffer
    push_cast
    exact le_add_of_nonneg_right (by positivity)

theorem wittPolynomialBound : WittPolynomialBound exceptionalDegree := by
  intro α β _ _ _ _
  let n := Fintype.card α
  let b := Fintype.card β
  have hn : 0 < n := Fintype.card_pos
  refine ⟨(primrec_exceptionalDegree (.const n) (.const b) .id).to_comp, fun E he => ?_⟩
  have he' : 0 < E := (Nat.mul_pos (by decide) hn).trans_le he
  let m := number n b E
  let T := unitScale n E m
  have hm : 10^6 ≤ m := slots_ge _ _ _
  have hu := unit_ge hn E m
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hu
  refine ⟨m+1, T, 1/T, Nat.le_succ_of_le hm, hT, by positivity,
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu), ?_⟩
  intro _
  filter_upwards [eventually_gt_atTop E, eventually_gt_atTop (exceptionalDegree n b E)] with p hp hp'
  intro _ M
  obtain ⟨f, hn, hf⟩ := start he' hp rfl M
  unfold exceptionalDegree at hp' ⊢
  exact IsTarget.project hT hp' hn hf

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount

end
end
