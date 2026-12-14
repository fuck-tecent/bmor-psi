import Mathlib
import Main
import Conjectures.Goldbach.Ge05BoxSieve
import Conjectures.Goldbach.Ge05SplitPrimeMass
import Conjectures.Goldbach.Ge05SplitResidues

/- Bound both local products by exponentials. The same reciprocal-square
   remainder controls the one-form and four-form counts uniformly. -/

namespace GaussianBoxBound
open Finset Real

private noncomputable def B := ∑' n : ℕ, 1 / (n:ℝ)^2

private lemma two (p : ℝ) (hp : 2 ≤ p) :
    (1:ℕ) * (2/p) - 28 * (1/p^2) ≤ 1 - (p-1)^2/p^2 ∧
    1 - (p-1)^2/p^2 ≤ 4 * (2/p) ∧ 0 ≤ (p-1)^2/p^2 := by
  have h : 0 < p := by linarith
  norm_num
  refine ⟨?_,?_,by positivity⟩ <;> field_simp <;> linarith

private lemma six (p : ℝ) (hp : 2 ≤ p) :
    (4:ℕ) * (2/p) - 28 * (1/p^2) ≤ 1 - ((p-1)*(p^2-3*p+3))^2/p^6 ∧
    1 - ((p-1)*(p^2-3*p+3))^2/p^6 ≤ 4 * (2/p) ∧
    0 ≤ ((p-1)*(p^2-3*p+3))^2/p^6 := by
  have h : 0 < p := by linarith
  push_cast
  refine ⟨?_,?_,by positivity⟩
  · field_simp
    linarith only [show 0 ≤ p^2*(p-2) by exact mul_nonneg (by positivity) (by linarith),
      sq_nonneg p,hp]
  · field_simp
    linarith only [show 0 ≤ p^3*(p-2) by exact mul_nonneg (by positivity) (by linarith),
      show 0 ≤ p*(p-2) by exact mul_nonneg (by positivity) (by linarith), sq_nonneg p, hp, show 0 ≤ p^3 by positivity]

private lemma estimate (P : Finset ℕ) (m : ℕ → ℝ) (k : ℕ) (L C : ℝ)
    (hk : k ≤ 4) (hC : 0 < C) (hL : 1 ≤ L) (hc : C ≤ log L)
    (hs : |(∑ p ∈ P, 2 / (p:ℝ)) - log L| ≤ C)
    (hm : ∀ p ∈ P, (k:ℝ) * (2/p) - 28 * (1/(p:ℝ)^2) ≤ m p ∧
        m p ≤ 4 * (2/(p:ℝ)) ∧ 0 ≤ 1 - m p) :
    (∑ p ∈ P, m p) ≤ 10 * log L ∧
    (∏ p ∈ P, (1-m p)) + 1/L^5 ≤ (exp (4*C + 28*B) + 1)/L^k := by
  have hp : 0 < L := by linarith
  have ht : (∑ p ∈ P, 1/(p:ℝ)^2) ≤ B :=
    (summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum P (fun _ _ => by positivity)
  have hi := sum_le_sum (s:=P) (fun p h => (hm p h).2.1)
  have lo := sum_le_sum (s:=P) (fun p h => (hm p h).1)
  rw [← mul_sum] at hi
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at lo
  obtain ⟨a,b⟩ := abs_le.mp hs
  refine ⟨by linarith only [hi,b,hc,hC], ?_⟩
  have hk' : (k:ℝ) ≤ 4 := by exact_mod_cast hk
  have hlow : -(∑ p ∈ P, m p) ≤ 4*C + 28*B - (k:ℝ)*log L := by
    linarith only [lo,ht,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_right hk' hC.le]
  rw [add_div]
  refine add_le_add ?_ (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hL (by omega)))
  calc
    _ ≤ ∏ p ∈ P, exp (-m p) := by
      exact Finset.prod_le_prod₀ (fun p h => (hm p h).2.2)
        (fun p _ => by linarith only [add_one_le_exp (-m p)])
    _ = exp (-(∑ p ∈ P, m p)) := by rw [← exp_sum, sum_neg_distrib]
    _ ≤ exp (4*C + 28*B - (k:ℝ)*log L) := exp_le_exp.mpr hlow
    _ = _ := by rw [exp_sub, exp_nat_mul, exp_log hp]

private noncomputable def bad {d : ℕ} (G : ∀ p, (Fin d → ZMod p) → Prop)
    (p : ℕ) : Finset (Fin d → ZMod p) := by
  classical
  exact if h : p.Prime then
    letI : NeZero p := ⟨h.ne_zero⟩
    univ.filter (fun t => ¬ G p t)
  else ∅

private lemma bad_spec {d p : ℕ} (G : ∀ p, (Fin d → ZMod p) → Prop)
    (hp : p.Prime) (t : Fin d → ZMod p) :
    t ∉ bad G p ↔ G p t := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  simp [bad, hp]

private lemma bad_size {d p : ℕ} (G : ∀ p, (Fin d → ZMod p) → Prop)
    (hp : p.Prime) [NeZero p] [DecidablePred (G p)] (v : ℝ)
    (hv : ((univ.filter (G p)).card : ℝ) = v) :
    ((bad G p).card:ℝ) / (p:ℝ)^d = 1 - v/(p:ℝ)^d := by
  classical
  have h := card_filter_add_card_filter_not (s:=univ) (G p)
  have e : (bad G p).card = (univ.filter (fun t => ¬ G p t)).card := by
    congr 1
    ext x
    simp [bad,hp]
  rw [← e, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  have ha : ((univ.filter (G p)).card : ℝ) + (bad G p).card = (p:ℝ)^d := by exact_mod_cast h
  rw [hv] at ha
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  field_simp
  linarith

set_option maxHeartbeats 1500000 in
private lemma assemble (sieve : (by
  classical
  exact
    let box := fun (d R : ℕ) (b : Fin d → ℤ) =>
      Fintype.piFinset (fun i => Finset.Ico (b i) (b i + R))
    let hit := fun (d : ℕ) (E : ∀ p : ℕ, Finset (Fin d → ZMod p)) (p : ℕ) (x : Fin d → ℤ) =>
      (fun i => (x i : ZMod p)) ∈ E p
    let μ := fun (d : ℕ) (E : ∀ p : ℕ, Finset (Fin d → ZMod p)) (p : ℕ) =>
      ((E p).card : ℝ) / (p : ℝ)^d
    ∀ d : ℕ, 1 ≤ d →
    ∃ W₀ : ℕ, 3 ≤ W₀ ∧ ∀ W R : ℕ, W₀ ≤ W →
      W ^ ⌈(Real.log (Real.log W))^2⌉₊ ≤ R →
      ∀ (P : Finset ℕ) (b : Fin d → ℤ) (E : ∀ p : ℕ, Finset (Fin d → ZMod p)),
      (∀ p ∈ P, p.Prime ∧ p ≤ W) →
      (∑ p ∈ P, μ d E p) ≤ 10 * Real.log (Real.log W) →
      (((box d R b).filter (fun x => ∀ p ∈ P, ¬ hit d E p x)).card : ℝ) ≤
        (R : ℝ)^d * ((∏ p ∈ P, (1 - μ d E p)) + 1 / (Real.log W)^5)))
    (mass : (by
  classical
  exact
    let P := fun W : ℕ => (Finset.Icc 2 W).filter (fun p => p.Prime ∧ p % 4 = 1)
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℕ, 3 ≤ W →
      |(∑ p ∈ P W, 2 / (p : ℝ)) - Real.log (Real.log W)| ≤ C))
    (res : (by
  classical
  exact
    let good := fun (p : ℕ) (x : Fin 6 → ZMod p) =>
      let nz := fun a b : ZMod p => a^2 + b^2 ≠ 0
      nz (x 0) (x 1) ∧ nz (x 2) (x 3) ∧ nz (x 4) (x 5) ∧
      nz (x 0+x 2-x 4) (x 1+x 3-x 5)
    ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ [NeZero p],
      let q : ℤ := p
      (((Finset.univ : Finset (Fin 6 → ZMod p)).filter (good p)).card : ℤ)
        = ((q-1)*(q^2-3*q+3))^2 ∧
      (((Finset.univ : Finset (Fin 2 → ZMod p)).filter
        (fun x => x 0 ^ 2 + x 1 ^ 2 ≠ 0)).card : ℤ) = (q-1)^2)) :
    (by
  classical
  exact
    let P := fun W : ℕ => (Finset.Icc 2 W).filter (fun p => p.Prime ∧ p % 4 = 1)
    let box := fun (d R : ℕ) (b : Fin d → ℤ) =>
      Fintype.piFinset (fun i => Finset.Ico (b i) (b i + R))
    let good := fun (p : ℕ) (x : Fin 6 → ZMod p) =>
      let nz := fun a b : ZMod p => a^2 + b^2 ≠ 0
      nz (x 0) (x 1) ∧ nz (x 2) (x 3) ∧ nz (x 4) (x 5) ∧
      nz (x 0+x 2-x 4) (x 1+x 3-x 5)
    ∃ C : ℝ, 0 < C ∧
    ∃ W₀ : ℕ, 3 ≤ W₀ ∧ ∀ W R : ℕ, W₀ ≤ W →
      W ^ ⌈(Real.log (Real.log W))^2⌉₊ ≤ R →
      (∀ b : Fin 6 → ℤ,
        (((box 6 R b).filter (fun x => ∀ p ∈ P W, good p (fun i => (x i : ZMod p)))).card : ℝ)
        ≤ C * (R : ℝ)^6 / (Real.log W)^4) ∧
      (∀ b : Fin 2 → ℤ,
        (((box 2 R b).filter (fun x => ∀ p ∈ P W,
          ((x 0 : ZMod p)^2 + (x 1 : ZMod p)^2) ≠ 0)).card : ℝ)
        ≤ C * (R : ℝ)^2 / Real.log W)) := by
  classical
  obtain ⟨C,hC,hmass⟩ := mass
  obtain ⟨W6,h6,s6⟩ := sieve 6 (by decide)
  obtain ⟨W2,h2,s2⟩ := sieve 2 (by decide)
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (exp C))
  let P := fun W : ℕ => (Icc 2 W).filter (fun p => p.Prime ∧ p % 4 = 1)
  let G := fun (p : ℕ) (x : Fin 6 → ZMod p) =>
    let nz := fun a b : ZMod p => a^2 + b^2 ≠ 0
    nz (x 0) (x 1) ∧ nz (x 2) (x 3) ∧ nz (x 4) (x 5) ∧
    nz (x 0+x 2-x 4) (x 1+x 3-x 5)
  let T := fun (p : ℕ) (x : Fin 2 → ZMod p) => x 0 ^ 2 + x 1 ^ 2 ≠ 0
  refine ⟨exp (4*C + 28*B) + 1, by positivity, max N (max W6 W2), by omega, ?_⟩
  intro W R hW hR
  have w : 3 ≤ W := by omega
  have hl : exp (exp C) ≤ (W:ℝ) := hN.le.trans (by exact_mod_cast (show N ≤ W by omega))
  have L : exp C ≤ log (W:ℝ) := by
    simpa using log_le_log (exp_pos _) hl
  have l1 : 1 ≤ log (W:ℝ) := (one_le_exp_iff.mpr hC.le).trans L
  have lc : C ≤ log (log (W:ℝ)) := by simpa using log_le_log (exp_pos _) L
  have hP : ∀ p ∈ P W, Nat.Prime p ∧ p ≤ W := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.1, (mem_Icc.mp (mem_filter.mp hp).1).2⟩
  have hQ : ∀ p ∈ P W, p % 4 = 1 := fun p h => (mem_filter.mp h).2.2
  have hs : |(∑ p ∈ P W, 2 / (p:ℝ)) - log (log (W:ℝ))| ≤ C := hmass W w
  constructor
  · intro b
    let m := fun p : ℕ => ((bad G p).card : ℝ) / (p:ℝ)^6
    have hm : ∀ p ∈ P W, ((4:ℕ):ℝ) * (2/p) - 28 * (1/(p:ℝ)^2) ≤ m p ∧
        m p ≤ 4 * (2/(p:ℝ)) ∧ 0 ≤ 1 - m p := by
      intro p hp
      have h := (hP p hp).1
      let _ : NeZero p := ⟨h.ne_zero⟩
      have a : ((univ.filter (G p)).card : ℤ) =
          (((p:ℤ)-1)*((p:ℤ)^2-3*p+3))^2 := (res p h (hQ p hp)).1
      have a' := congrArg (Int.cast : ℤ → ℝ) a
      push_cast at a'
      unfold m
      rw [bad_size G h _ a', sub_sub_cancel]
      exact six p (by exact_mod_cast h.two_le)
    obtain ⟨h1,hprod⟩ := estimate (P W) m 4 _ _ (by decide) hC l1 lc hs hm
    have bound := s6 W R (by omega) hR (P W) b (bad G) hP h1
    let box := Fintype.piFinset (fun i => Ico (b i) (b i + (R:ℤ)))
    have sub : (box.filter (fun x => ∀ p ∈ P W, G p (fun i => (x i : ZMod p)))) ⊆
        (box.filter (fun x => ∀ p ∈ P W, (fun i => (x i : ZMod p)) ∉ bad G p)) := by
      intro x hx
      simp only [mem_filter] at hx ⊢
      refine ⟨hx.1, fun p hp => ?_⟩
      exact (bad_spec G (hP p hp).1 _).mpr (hx.2 p hp)
    refine (Nat.cast_le.mpr (card_le_card sub)).trans (bound.trans ?_)
    exact (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (R:ℝ)^6)).trans_eq
      (by ring)
  · intro b
    let m := fun p : ℕ => ((bad T p).card : ℝ) / (p:ℝ)^2
    have hm : ∀ p ∈ P W, ((1:ℕ):ℝ) * (2/p) - 28 * (1/(p:ℝ)^2) ≤ m p ∧
        m p ≤ 4 * (2/(p:ℝ)) ∧ 0 ≤ 1 - m p := by
      intro p hp
      have h := (hP p hp).1
      let _ : NeZero p := ⟨h.ne_zero⟩
      have a : ((univ.filter (T p)).card : ℤ) =
          ((p:ℤ)-1)^2 := (res p h (hQ p hp)).2
      have a' := congrArg (Int.cast : ℤ → ℝ) a
      push_cast at a'
      unfold m
      rw [bad_size T h _ a', sub_sub_cancel]
      exact two p (by exact_mod_cast h.two_le)
    obtain ⟨h1,hprod⟩ := estimate (P W) m 1 _ _ (by decide) hC l1 lc hs hm
    have bound := s2 W R (by omega) hR (P W) b (bad T) hP h1
    let box := Fintype.piFinset (fun i => Ico (b i) (b i + (R:ℤ)))
    have sub : (box.filter (fun x => ∀ p ∈ P W, T p (fun i => (x i : ZMod p)))) ⊆
        (box.filter (fun x => ∀ p ∈ P W, (fun i => (x i : ZMod p)) ∉ bad T p)) := by
      intro x hx
      simp only [mem_filter] at hx ⊢
      refine ⟨hx.1, fun p hp => ?_⟩
      exact (bad_spec T (hP p hp).1 _).mpr (hx.2 p hp)
    refine (Nat.cast_le.mpr (card_le_card sub)).trans (bound.trans ?_)
    exact (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (R:ℝ)^2)).trans_eq
      (by rw [pow_one]; ring)

end GaussianBoxBound

theorem Conjectures.Goldbach.Ge05RoughForms : (by
  classical
  exact
    let P := fun W : ℕ => (Finset.Icc 2 W).filter (fun p => p.Prime ∧ p % 4 = 1)
    let box := fun (d R : ℕ) (b : Fin d → ℤ) =>
      Fintype.piFinset (fun i => Finset.Ico (b i) (b i + R))
    let good := fun (p : ℕ) (x : Fin 6 → ZMod p) =>
      let nz := fun a b : ZMod p => a^2 + b^2 ≠ 0
      nz (x 0) (x 1) ∧ nz (x 2) (x 3) ∧ nz (x 4) (x 5) ∧
      nz (x 0+x 2-x 4) (x 1+x 3-x 5)
    ∃ C : ℝ, 0 < C ∧
    ∃ W₀ : ℕ, 3 ≤ W₀ ∧ ∀ W R : ℕ, W₀ ≤ W →
      W ^ ⌈(Real.log (Real.log W))^2⌉₊ ≤ R →
      (∀ b : Fin 6 → ℤ,
        (((box 6 R b).filter (fun x => ∀ p ∈ P W, good p (fun i => (x i : ZMod p)))).card : ℝ)
        ≤ C * (R : ℝ)^6 / (Real.log W)^4) ∧
      (∀ b : Fin 2 → ℤ,
        (((box 2 R b).filter (fun x => ∀ p ∈ P W,
          ((x 0 : ZMod p)^2 + (x 1 : ZMod p)^2) ≠ 0)).card : ℝ)
        ≤ C * (R : ℝ)^2 / Real.log W)) := by
  exact GaussianBoxBound.assemble
    Conjectures.Goldbach.Ge05BoxSieve
    Conjectures.Goldbach.Ge05SplitPrimeMass
    Conjectures.Goldbach.Ge05SplitResidues
