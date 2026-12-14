import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior015
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior021
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior022

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.ABC.Cost.ProbeRank
section
section

namespace OAI.NumberTheory.ABC.Cost

open Matrix
open scoped Kronecker

variable {R A K I J U V : Type}

lemma leftInverse_detect [CommRing R] [CommRing A] [Nontrivial A] [Field K]
    [Fintype I] [Fintype J] [DecidableEq J]
    {q : R →+* A} (hq : Function.Surjective q)
    {i : R →+* K} (hi : Function.Injective i)
    {S : Matrix I J R} {B : Matrix J I A} (h : B * S.map q = 1) :
    ∃ C : Matrix J I K, C * S.map i = 1 := by

  obtain ⟨T, hT⟩ : ∃ T : Matrix J I R, T.map q = B :=
    ⟨B.map (fun a => (hq a).choose), Matrix.ext fun _ _ => (hq _).choose_spec⟩

  have hn : (T * S).det ≠ 0 := by
    intro hz
    have hd : ((T * S).map q).det = 0 :=
      (q.map_det _).symm.trans (by rw [hz, map_zero])
    rw [Matrix.map_mul, hT, h, Matrix.det_one] at hd
    exact one_ne_zero hd
  have hu : IsUnit ((T * S).map i).det := by
    rw [show ((T * S).map i).det = _ from (i.map_det _).symm, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff i hi).mpr hn
  refine ⟨((T * S).map i)⁻¹ * T.map i, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu]

lemma leftInverse_of_kronecker [Semiring R] [Fintype U] [Fintype I]
    [DecidableEq V] [DecidableEq J] [Nonempty V]
    {P : Matrix U V R} {S : Matrix I J R} {B : Matrix (V × J) (U × I) R}
    (h : B * (P ⊗ₖ S) = 1) :
    ∃ C : Matrix J I R, C * S = 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨Matrix.of (fun j i => ∑ u, B (v,j) (u,i) * P u v), ?_⟩
  ext j k
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e := congrArg (fun M => M (v,j) (v,k)) h
  simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, Prod.mk.injEq, true_and, ← mul_assoc] using e

lemma leftInverse_sub [Ring R] [Fintype I] [DecidableEq J]
    {S T : Matrix I J R} (hST : ∀ i, (∀ j, S i j = 0) ∨ (∀ j, T i j = 0))
    {B : Matrix J I R} (h : B * S = 1) :
    ∃ C : Matrix J I R, C * (S - T) = 1 := by
  classical
  refine ⟨Matrix.of (fun j i => if ∀ k, T i k = 0 then B j i else 0), ?_⟩
  rw [← h]
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.of_apply, Matrix.sub_apply]
  split
  · next ht => rw [ht, sub_zero]
  · next ht => rw [zero_mul, ((hST i).resolve_right ht), mul_zero]

end OAI.NumberTheory.ABC.Cost
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Cost.DataBasic
section
section

namespace OAI.NumberTheory.ABC.Cost.Data

open NumberField OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open scoped Kronecker

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

namespace Residue

variable {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p)

lemma card_B_le : card r.B ≤ card r.V := by
  obtain ⟨a⟩ := (inferInstance : Nonempty d.Minus)
  calc
    _ = (r.π * r.Fminus a).rank := by rw [r.proj_minus, Matrix.rank_one]
    _ ≤ r.π.rank := Matrix.rank_mul_le_left _ _
    _ ≤ card r.V := Matrix.rank_le_card_width _

lemma left_inv_first_red (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row (ZMod p), B * (d.probe i d.first).map r.red = 1 := by
  obtain ⟨m⟩ := (inferInstance : Nonempty (Fin σ.n → d.Plus))
  obtain ⟨D, hD⟩ := r.decode i m
  have hsmall : ((∅ : Finset (Fin σ.n)).card : ℝ) ≤ σ.beta * σ.n := by
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ σ.S := le_trans (by norm_num : (0 : ℝ) ≤ 10 ^ 10) σ.hS
    unfold Scale.beta
    positivity
  have h := (hD i (fun j => r.Fplus i j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
  simp only [r.proj_plus, piKronecker_one, Matrix.one_kronecker_one] at h
  exact leftInverse_of_kronecker h

end Residue

variable (d : Data K σ)

lemma left_inv_first (h : d.Decodable) (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨_, hf⟩ := h
  obtain ⟨p, hp, r, -⟩ := hf.exists
  obtain ⟨_, hB⟩ := r.left_inv_first_red i
  exact leftInverse_detect (i := algebraMap (𝓞 K) K)
    (ZMod.ringHom_surjective r.red) Subtype.val_injective hB

lemma left_inv_diff (h : d.Decodable) (i : Fin σ.N) (l : d.Alt) (hl : l ≠ d.first) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first - d.probe i l).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨B, hB⟩ := d.left_inv_first h i
  rw [Matrix.map_sub]
  case hf => exact map_sub _
  refine leftInverse_sub ?_ hB
  intro r
  simp only [Matrix.map_apply]
  by_cases hz : ∀ c, d.probe i d.first r c = 0
  · exact Or.inl (by simp only [hz, map_zero, implies_true])
  · obtain ⟨c, hc⟩ := not_forall.mp hz
    exact Or.inr (by simp only [d.disjoint i l hl r c hc, map_zero, implies_true])

end OAI.NumberTheory.ABC.Cost.Data
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Cost.FinalSelect
section
section

namespace OAI.NumberTheory.ABC.Cost.Data

open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open OAI.NumberTheory.Transcendence.Tensor Filter

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)

theorem select_residue (hd : d.Decodable)
    {H : ColdPrice K} (hH : Recovery H) (w : ℝ)
    {X : Type} [Finite X] (L : Layout Plane X) (F : X → 𝓞 K) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (r : d.Residue p)
      (R : UpperPrice (ZMod p)) (b : ℕ),
      R.Recovers w b H r.red L F ∧
      Nat.card X * Nat.card (Fin σ.n → r.B) ^ 2 ≤ b ∧
      Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ b := by
  obtain ⟨e, he⟩ := hd
  let c := σ.N * (Nat.card d.D ^ σ.n)^2
  obtain ⟨p, ⟨hp, r, hr⟩, recov, hx, hc⟩ :=
    (he.and_eventually ((hH L F w (1 + e * σ.n * 2)).and
      ((eventually_ge_atTop (Nat.card X)).and (eventually_ge_atTop c)))).exists
  obtain ⟨R, hR⟩ := recov r.red
  have hv : Nat.card r.V ≤ p ^ e := by rwa [Nat.card_eq_fintype_card]
  have hb : Nat.card r.B ≤ p ^ e := by
    rw [Nat.card_eq_fintype_card]
    exact r.card_B_le.trans hr
  refine ⟨p, hp, r, R, _, hR, ?_, ?_⟩
  · simpa only [Nat.card_fun, Nat.card_fin, pow_add, pow_one, pow_mul] using
      Nat.mul_le_mul hx (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb σ.n) 2)
  · calc
      _ = c * (Nat.card r.B ^ σ.n * Nat.card r.V ^ σ.n) := by
        simp only [TailIdx, Nat.card_prod, Nat.card_fun, Nat.card_fin, c, pow_two]
        ac_rfl
      _ ≤ p * ((p ^ e)^σ.n * (p ^ e)^σ.n) :=
        Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left hv _))
      _ = _ := by simp only [pow_add, pow_one, pow_mul, pow_two]

end OAI.NumberTheory.ABC.Cost.Data
end
end
