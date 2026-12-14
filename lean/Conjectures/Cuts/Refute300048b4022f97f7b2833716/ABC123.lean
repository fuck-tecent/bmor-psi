import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC108
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC122
import Mathlib.NumberTheory.Height.NumberField

namespace SquareGrid
open Finset Real MvPolynomial OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded LinearForms

lemma lower (x : A → ℚ) {a : E → ℚ} (hx : evalEdge x = a)
    (ha : ∀ e, a e ≠ 0) (hs : ∀ e, ∃ z, a e = z^2)
    (sel : Place ℚ → Bases) (hb : ∀ v, Best (lam a v) (sel v)) :
    113 * projectiveHeight a + 16 * radical a ≤
      16 * Gauge.mean (fun v => ∑ i, lam a v ((sel v).val i)) + 242 * log 2 := by
  have hm : Gauge.HasMean (localRad a) (radical a) :=
    ⟨localRad_fin ha, (radical_eq_mean a).symm⟩
  have all := (((hasMean_sum_lam a).const_mul 7).add (hasMean_lam a (0,none))).add
    (hm.const_mul 16)
  have selm := ((light_sum_lam a (fun v => (sel v).val)).hasMean.const_mul 16).add
    ((Gauge.hasMean_arch (log 2)).const_mul 242)
  have res := all.le selm (fun v => local_gap x hx ha hs v (hb v))
  rw [show Fintype.card E = 16 by decide] at res
  norm_num only [Nat.cast_ofNat] at res
  linarith only [res]

lemma height_bound :
    ∃ P : MvPolynomial A ℚ, P ≠ 0 ∧ ∃ H : ℝ,
      ∀ (x : A → ℚ) (a : E → ℚ), evalEdge x = a →
      (∀ e, a e ≠ 0) → (∀ e, ∃ z, a e = z^2) →
      eval (a ∘ basic.val) P ≠ 0 → projectiveHeight a ≤ H := by
  classical
  let _ : Nontrivial Bases := alt
  let _ : Fintype Bases := Fintype.ofFinite _
  choose M hM using rewrite_integral
  have prec : 10 * Fintype.card A ≤ 4000000 := by
    rw [show Fintype.card A = 7 by decide]
    norm_num
  obtain ⟨P,hP,_,cl⟩ := (uniformFormsBound A Bases).2 E Subtype.val basic M 4000000 prec
  obtain ⟨C,main⟩ := cl 1 zero_lt_one
  refine ⟨P,hP,2 * (16 * (C * cost 1 ℚ) + 242 * log 2),?_⟩
  intro x a hx ha hs hp
  choose sel hb using fun v : Place ℚ => get_best (lam a v)
  have lo := lower x hx ha hs sel hb
  have mat' (b : Bases) : ((M b).val.map (Int.castRingHom ℚ)).mulVec (a ∘ b.val) =
      a ∘ basic.val := by rw [← hx]; exact hM b x
  have up := main ℚ a (by rwa [aeval_eq_eval]) ha mat' sel
  have f : factor A E 4000000 = 7 + 49 / 2500 := by
    rw [factor,show Fintype.card A = 7 by decide,show Fintype.card E = 16 by decide]
    norm_num
  rw [f] at up
  linarith only [lo,up,projectiveHeight_nonneg a]

lemma finite_ratios (H : ℝ) :
    ∃ s : Finset ℚ, ∀ a : E → ℚ, (∀ e, a e ≠ 0) → projectiveHeight a ≤ H →
      a (1,none) / a (0,none) ∈ s := by
  refine ⟨(NumberField.finite_setOfPred_logHeight₁_le ℚ H).toFinset,?_⟩
  intro a ha hh
  have h := OAI.NumberTheory.ABC.hasMean_height_div (a (1,none)) (a (0,none))
  have ub := OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range a)
  have l := h.le ub fun v => log_le_log (lt_max_of_lt_left (v.abv.pos (ha _)))
    (max_le (v.le_abvMax (Set.finite_range a) _) (v.le_abvMax (Set.finite_range a) _))
  rw [Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  rw [height_eq,Module.finrank_self,Nat.cast_one,div_one] at l
  exact l.trans hh

lemma exceptional :
    ∃ Q : MvPolynomial A ℚ, Q ≠ 0 ∧ ∀ (x : A → ℚ) (a : E → ℚ), evalEdge x = a →
      (∀ e, a e ≠ 0) → (∀ e, ∃ z, a e = z^2) → eval (a ∘ basic.val) Q = 0 := by
  obtain ⟨P,hP,H,hH⟩ := height_bound
  obtain ⟨s,hs⟩ := finite_ratios H
  let R : ℚ → MvPolynomial A ℚ := fun r => X (.inl 1) - C r * X (.inl 0)
  have hR (r : ℚ) : R r ≠ 0 := by
    intro h
    have e := congrArg (eval (fun k : A => if k = .inl 1 then (1:ℚ) else 0)) h
    norm_num [R] at e
  refine ⟨P * ∏ r ∈ s, R r, mul_ne_zero hP (prod_ne_zero_iff.mpr fun i _ => hR i),?_⟩
  intro x a hx ha sq
  rw [map_mul,map_prod]
  by_cases h : eval (a ∘ basic.val) P = 0
  · rw [h,zero_mul]
  have mem := hs a ha (hH x a hx ha sq h)
  refine mul_eq_zero.mpr (.inr (prod_eq_zero mem ?_))
  simp only [R,map_sub,map_mul,eval_X,eval_C,Function.comp_apply]
  change a (1,none) - a (1,none) / a (0,none) * a (0,none) = 0
  rw [div_mul_cancel₀ _ (ha _),sub_self]
end SquareGrid

-- Grid arguments for the present problem, using OpenAI math (Apache-2.0), family 383.
