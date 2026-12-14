import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card

theorem Conjectures.Erdos.SkolemVandermondeCocharacterNondegeneracy : ((∀ (K : Type) [Field K] (m : ℕ) (y : Fin m → K),
  2 ≤ m → Finset.univ.sum y = 0 → (∀ i, y i ≠ 0) →
  (∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → I.sum y ≠ 0) →
  (∀ g : Fin m → K, (∀ j : ℕ, j < m →
    (Finset.univ.sum fun i => g i ^ j * y i) = 0) → ∃ c : K, ∀ i, g i = c) ∧
  (∀ [CharZero K] (a : Fin m → ℤ), (∀ j : ℕ, j < m →
    (Finset.univ.sum fun i => (a i : K) ^ j * y i) = 0) → ∃ c : ℤ, ∀ i, a i = c)) ∧
(∀ (K A : Type) [Field K] [CommRing A] [Algebra K A] (d a : ℕ) (f : Fin d → A),
  Function.Injective (MvPolynomial.aeval f : MvPolynomial (Fin d) K →ₐ[K] A) →
  let E := Finset.univ.filter fun e : Fin d → Fin (a + 1) =>
    (Finset.univ.sum fun i => (e i).val) ≤ a
  let mon := fun e : ↥E => Finset.univ.prod fun i => f i ^ (e.val i).val
  LinearIndependent K mon ∧ E.card = Nat.choose (a + d) d ∧
    Set.ncard (Set.range mon) = Nat.choose (a + d) d)) := by
  constructor
  · classical
    intro K _ m y hm _ _ hn
    let i₀ : Fin m := ⟨0, by omega⟩
    have main (g : Fin m → K) (hg : ∀ j : ℕ, j < m →
        (∑ i, g i ^ j * y i) = 0) : ∀ i, g i = g i₀ := by
      let k := Fintype.card (Set.range g)
      have hk : k ≤ m := by simpa only [Fintype.card_fin] using Fintype.card_range_le g
      let e : Fin k ≃ Set.range g := (Fintype.equivFin _).symm
      let t := fun r : Fin k => (e r).val
      have ht : Function.Injective t := Subtype.val_injective.comp e.injective
      let f : Fin m → Fin k := fun i => e.symm ⟨g i, i, rfl⟩
      have htf (i : Fin m) : t (f i) = g i := by simp [t, f]
      let I := fun r : Fin k => Finset.univ.filter (fun i => f i = r)
      let z := fun r : Fin k => (I r).sum y
      have hz : z = 0 := by
        apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ht
        intro j
        calc
          _ = ∑ r : Fin k, ∑ i ∈ I r, g i ^ j.val * y i := by
            apply Finset.sum_congr rfl
            intro r _
            rw [show z r = (I r).sum y from rfl, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i hi
            have h : g i = t r := (htf i).symm.trans (congrArg t (Finset.mem_filter.mp hi).2)
            rw [h, mul_comm]
          _ = ∑ i, g i ^ j.val * y i := Finset.sum_fiberwise Finset.univ f _
          _ = 0 := hg j.val (j.isLt.trans_le hk)
      have hi : (I (f i₀)).Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hall : I (f i₀) = Finset.univ := by
        by_contra contra
        exact hn _ hi contra (congrFun hz (f i₀))
      intro i
      have hi' : i ∈ I (f i₀) := hall.symm ▸ (Finset.mem_univ i)
      exact (htf i).symm.trans ((congrArg t (Finset.mem_filter.mp hi').2).trans (htf i₀))
    refine ⟨fun g hg => ⟨g i₀, main g hg⟩, ?_⟩
    intro _ a ha
    exact ⟨a i₀, fun i => Int.cast_injective (α := K) (main (fun r => (a r : K)) ha i)⟩
  · classical
    intro K A _ _ _ d a f hf E mon
    have hc : E.card = Nat.choose (a + d) d := by
      let B := {p : Fin (d + 1) → ℕ // ∑ i, p i = a}
      let t : ↥E → B := fun e =>
        ⟨Fin.cons (a - ∑ i, (e.val i).val) (fun i => (e.val i).val), by
          have h : (∑ i, (e.val i).val) ≤ a := (Finset.mem_filter.mp e.property).2
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact Nat.sub_add_cancel h⟩
      have ti : Function.Injective t := by
        intro e e' he
        apply Subtype.ext
        funext i
        apply Fin.ext
        simpa only [t, Fin.cons_succ] using congrFun (congrArg Subtype.val he) i.succ
      have ts : Function.Surjective t := by
        intro p
        have hp := p.property
        rw [Fin.sum_univ_succ] at hp
        have hs : (∑ i : Fin d, p.val i.succ) ≤ a := by omega
        let z : Fin d → Fin (a + 1) := fun i =>
          ⟨p.val i.succ, Nat.lt_succ_of_le (le_trans
            (Finset.single_le_sum (f := fun j : Fin d => p.val j.succ)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hs)⟩
        refine ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hs⟩⟩, ?_⟩
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [t, z, Fin.cons_zero]
          omega
        · simp only [t, z, Fin.cons_succ]
      let e : ↥E ≃ Sym (Fin (d + 1)) a := (Equiv.ofBijective t ⟨ti, ts⟩).trans
        (Sym.equivNatSumOfFintype (Fin (d + 1)) a).symm
      rw [← Fintype.card_coe, Fintype.card_congr e, Sym.card_sym_eq_choose,
        Fintype.card_fin, show d + 1 + a - 1 = a + d by omega, Nat.choose_symm_add]
    let u : ↥E → (Fin d →₀ ℕ) := fun e => Finsupp.equivFunOnFinite.symm (fun i => (e.val i).val)
    have hu : Function.Injective u := by
      intro e e' he
      apply Subtype.ext
      funext i
      apply Fin.ext
      exact congrFun (Finsupp.equivFunOnFinite.symm.injective he) i
    let L : MvPolynomial (Fin d) K →ₐ[K] A := MvPolynomial.aeval f
    have hL : LinearMap.ker L.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hf
    have hmon : LinearIndependent K mon := by
      have hv := ((MvPolynomial.basisMonomials (Fin d) K).linearIndependent.comp u hu).map' L.toLinearMap hL
      have heq : L.toLinearMap ∘ (⇑(MvPolynomial.basisMonomials (Fin d) K) ∘ u) = mon := by
        funext e
        simp only [Function.comp_apply, MvPolynomial.coe_basisMonomials, AlgHom.toLinearMap_apply,
          L, MvPolynomial.aeval_monomial, map_one, one_mul]
        rw [Finsupp.prod_fintype _ _ (by simp)]
        simp [u, mon]
      rwa [heq] at hv
    exact ⟨hmon, hc, by rw [Set.ncard_range_of_injective hmon.injective, Nat.card_eq_fintype_card,
      Fintype.card_coe, hc]⟩

