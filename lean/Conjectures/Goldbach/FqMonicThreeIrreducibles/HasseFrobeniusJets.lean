import Mathlib.RingTheory.PowerSeries.Expand

namespace GoldbachDesk.Hayes

open scoped BigOperators
open PowerSeries

variable {k : Type*} [Field k] [Fintype k]

theorem frobeniusJetZero (g : PowerSeries k) {j : ℕ} (hj : 0 < j)
    (hsmall : j < Fintype.card k) :
    coeff j (g ^ Fintype.card k) = 0 := by
  rw [← FiniteField.PowerSeries.expand_card]
  exact coeff_expand_of_not_dvd _ Fintype.card_ne_zero _ (Nat.not_dvd_of_pos_of_lt hj hsmall)

theorem frobeniusJetConstant (g : PowerSeries k) :
    coeff 0 (g ^ Fintype.card k) = coeff 0 g := by
  rw [← FiniteField.PowerSeries.expand_card, coeff_zero_eq_constantCoeff, constantCoeff_expand]

theorem coeffMulCardPowJet (f g : PowerSeries k) {j : ℕ} (hsmall : j < Fintype.card k) :
    coeff j (f * g ^ Fintype.card k) = coeff j f * coeff 0 g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun u v => coeff u f * coeff v (g ^ Fintype.card k)) j, Finset.sum_range_succ]
  have hv : (∑ u ∈ Finset.range j, coeff u f * coeff (j - u) (g ^ Fintype.card k)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have hu' := Finset.mem_range.mp hu
    rw [frobeniusJetZero g (by omega : 0 < j - u) ((Nat.sub_le j u).trans_lt hsmall), mul_zero]
  rw [hv, zero_add, Nat.sub_self, frobeniusJetConstant]

theorem orderAuxOfLinearJets {ι : Type*} (s : Finset ι) (f h : ι → PowerSeries k)
    {J : ℕ} (hJ : J ≤ Fintype.card k)
    (hv : ∀ j < J, (∑ i ∈ s, coeff j (f i) * coeff 0 (h i)) = 0) :
    (J : ℕ∞) ≤ (∑ i ∈ s, f i * (h i) ^ Fintype.card k).order := by
  apply nat_le_order
  intro j hj
  simp only [map_sum, coeffMulCardPowJet _ _ (hj.trans_le hJ)]
  exact hv j hj

theorem auxNonzeroOnSupport {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f h : ι → PowerSeries k) (u : ι → ℕ)
    (hu : ∀ i ∈ S, (f i).order = (u i : ℕ∞))
    (hb : ∀ i ∈ S, u i < Fintype.card k)
    (hinj : Set.InjOn u (S : Set ι))
    (hh : ∀ i ∈ S, h i ≠ 0) :
    (∑ i ∈ S, f i * (h i) ^ Fintype.card k) ≠ 0 := by
  classical
  let Q := Fintype.card k
  let v : ι → ℕ := fun i => u i + Q * (h i).order.toNat
  have ord (i : ι) (hi : i ∈ S) : (f i * (h i) ^ Q).order = (v i : ℕ∞) := by
    rw [order_mul, order_pow, hu i hi, ← coe_toNat_order (hh i hi)]
    simp [v, nsmul_eq_mul]
  have residue (i : ι) (hi : i ∈ S) : v i % Q = u i := by
    simp [v, Nat.add_mod, Nat.mod_eq_of_lt (hb i hi), Q]
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S v hS
  have hiNZ : f i * (h i) ^ Q ≠ 0 := by
    intro he
    have hterm := ord i hi
    rw [he, order_zero] at hterm
    exact ENat.top_ne_natCast _ hterm
  have hcoef : coeff (v i) (f i * (h i) ^ Q) ≠ 0 := by
    simpa only [ord i hi, ENat.toNat_natCast] using coeff_order hiNZ
  have hone : coeff (v i) (∑ a ∈ S, f a * (h a) ^ Q) =
      coeff (v i) (f i * (h i) ^ Q) := by
    rw [map_sum]
    apply Finset.sum_eq_single_of_mem i hi
    intro b hbs hbi
    apply coeff_of_lt_order
    rw [ord b hbs, ENat.natCast_lt_natCast]
    apply lt_of_le_of_ne (hmin b hbs)
    intro he
    have he' := congrArg (fun x => x % Q) he
    change v i % Q = v b % Q at he'
    rw [residue i hi, residue b hbs] at he'
    exact hbi (hinj hi hbs he').symm
  intro hzero
  change (∑ i ∈ S, f i * (h i) ^ Q) = 0 at hzero
  rw [hzero, map_zero] at hone
  exact hcoef hone.symm

theorem auxNonzeroOfDistinctJets {ι : Type*} (S : Finset ι)
    (f h : ι → PowerSeries k) (u : ι → ℕ)
    (hu : ∀ i ∈ S, (f i).order = (u i : ℕ∞))
    (hb : ∀ i ∈ S, u i < Fintype.card k)
    (hinj : Set.InjOn u (S : Set ι))
    (hn : ∃ i ∈ S, h i ≠ 0) :
    (∑ i ∈ S, f i * (h i) ^ Fintype.card k) ≠ 0 := by
  classical
  let A := S.filter (fun i => h i ≠ 0)
  have hsub : A ⊆ S := Finset.filter_subset _ _
  have hne : A.Nonempty := by
    obtain ⟨i, hi, hz⟩ := hn
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hz⟩⟩
  have hred : (∑ i ∈ A, f i * (h i) ^ Fintype.card k) =
      ∑ i ∈ S, f i * (h i) ^ Fintype.card k := by
    apply Finset.sum_subset hsub
    intro i hi ha
    have hz : h i = 0 := by
      by_contra hz
      exact ha (Finset.mem_filter.mpr ⟨hi, hz⟩)
    rw [hz, zero_pow Fintype.card_ne_zero, mul_zero]
  rw [← hred]
  exact auxNonzeroOnSupport A hne f h u (fun i hi => hu i (hsub hi))
    (fun i hi => hb i (hsub hi)) (hinj.mono (show (A : Set ι) ⊆ S from hsub))
    (fun _ hi => (Finset.mem_filter.mp hi).2)

end GoldbachDesk.Hayes
