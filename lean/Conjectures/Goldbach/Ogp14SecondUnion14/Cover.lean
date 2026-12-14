import Mathlib
import Conjectures.Erdos.EllipticArtinRank6IntersectionBound

open Finset Module AddSubgroup
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

abbrev Vector7 := Fin 7 → ℤ
abbrev Lattice := Submodule ℤ Vector7

def row (param : ℤ) : Vector7 := fun idx => param ^ idx.val

def lattice (params : Finset ℤ) : Lattice :=
  Submodule.span ℤ (Set.range fun param : params => row param.val)

lemma rank_rows (params : Finset ℤ) (bound : params.card ≤ 7) :
    finrank ℤ (lattice params) = params.card := by
  let enum := params.equivFin.symm
  let values := fun idx => ((enum idx).val : ℚ)
  have inj : Function.Injective values := fun _ _ eq =>
    enum.injective (Subtype.ext (Int.cast_injective eq))
  have lin := (Conjectures.Erdos.EllipticArtinRank6IntersectionBound.2.1
    ℚ 7 params.card values (by decide) bound inj).1
  let cast : Vector7 →ₗ[ℤ] (Fin 7 → ℚ) :=
    LinearMap.pi fun idx => (Int.castAddHom ℚ).toIntLinearMap.comp (LinearMap.proj idx)
  have li : LinearIndependent ℤ (fun idx => row (enum idx).val) := by
    apply LinearIndependent.of_comp cast
    have eq : cast ∘ (fun idx => row (enum idx).val) =
        fun idx (pos : Fin 7) => values idx ^ pos.val := by
      funext idx pos
      exact Int.cast_pow _ _
    rw [eq]
    exact lin.restrict_scalars' ℤ
  have hrange : Set.range (fun idx => row (enum idx).val) =
      Set.range (fun param : params => row param.val) :=
    enum.surjective.range_comp (fun param : params => row param.val)
  unfold lattice
  rw [← hrange, finrank_span_eq_card li, Fintype.card_fin]

lemma rank_pair (left right : Finset ℤ) (hl : left.card ≤ 7) (hr : right.card ≤ 7)
    (many : 10 ≤ left.card + right.card) : 3 ≤ finrank ℤ ↥(lattice left ⊓ lattice right) := by
  have eq := Submodule.rank_sup_add_rank_inf_eq (lattice left) (lattice right)
  repeat rw [← finrank_eq_rank] at eq
  rw [rank_rows left hl, rank_rows right hr] at eq
  have natEq : finrank ℤ ↥(lattice left ⊔ lattice right) +
      finrank ℤ ↥(lattice left ⊓ lattice right) = left.card + right.card := by
    exact_mod_cast eq
  have bound := (lattice left ⊔ lattice right : Lattice).finrank_le
  rw [finrank_pi, Fintype.card_fin] at bound
  omega

lemma survivor (params : Finset ℤ) (factors : Finset ℕ) (size : params.card = 14) (few : factors.card ≤ 3)
    (removed : ℕ → Finset ℤ) (sub : ∀ val ∈ factors, removed val ⊆ params)
    (single : ∀ val ∈ factors, (removed val).card ≤ 6)
    (pair : ∀ lhs ∈ factors, ∀ rhs ∈ factors, lhs ≠ rhs →
      (removed lhs).card + (removed rhs).card ≤ 9) :
    ∃ param ∈ params, ∀ val ∈ factors, param ∉ removed val := by
  have cover := Conjectures.Erdos.EllipticArtinRank6IntersectionBound.2.2.2.2 ℤ params
  have base : 13 + 1 ≤ params.card := by omega
  interval_cases count : factors.card
  · rw [card_eq_zero.mp count]
    obtain ⟨param, mem⟩ := card_pos.mp (show 0 < params.card by omega)
    exact ⟨param, mem, by simp⟩
  · obtain ⟨first, rfl⟩ := card_eq_one.mp count
    have hs := single first (by simp)
    obtain ⟨param, mem, good⟩ := cover (removed first) ∅ ∅ base (sub _ (by simp))
      (empty_subset _) (empty_subset _) (by simp; omega) (by simp; omega) (by simp)
    exact ⟨param, mem, by simpa using good⟩
  · obtain ⟨first, second, ne, rfl⟩ := card_eq_two.mp count
    have hf := single first (by simp)
    have hs := single second (by simp)
    obtain ⟨param, mem, good⟩ := cover (removed first) (removed second) ∅ base
      (sub _ (by simp)) (sub _ (by simp)) (empty_subset _) (pair _ (by simp) _ (by simp) ne)
      (by simp; omega) (by simp; omega)
    exact ⟨param, mem, by simpa using good⟩
  · obtain ⟨first, second, third, ne₁, ne₂, ne₃, rfl⟩ := card_eq_three.mp count
    obtain ⟨param, mem, good⟩ := cover (removed first) (removed second) (removed third) base
      (sub _ (by simp)) (sub _ (by simp)) (sub _ (by simp))
      (pair _ (by simp) _ (by simp) ne₁) (pair _ (by simp) _ (by simp) ne₂)
      (pair _ (by simp) _ (by simp) ne₃)
    exact ⟨param, mem, by simpa [and_assoc] using good⟩

section Cyclic

variable {group : Type} [AddCommGroup group] (reduction : Vector7 →ₗ[ℤ] group)

def imageGroup (space : Lattice) : AddSubgroup group := (space.map reduction).toAddSubgroup

def killed (params : Finset ℤ) (ell : ℕ) :=
  params.filter (fun param => ell ∣ (zmultiples (reduction (row param))).index)

lemma killed_index (cyclic : IsAddCyclic group) {params subset : Finset ℤ} {ell : ℕ}
    (divisor : ell ∣ Nat.card group) (hk : subset ⊆ killed reduction params ell) :
    ell ∣ (imageGroup reduction (lattice subset)).index := by
  obtain ⟨gen, hgen⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp cyclic
  have ord : addOrderOf gen = Nat.card group := by
    rw [← Nat.card_zmultiples, hgen, card_top]
  let subgroup := zmultiples ((ell : ℤ) • gen)
  have div : ell ∣ subgroup.index := by
    unfold subgroup
    rw [index_zmultiples_zsmul hgen, ord]
    exact Int.dvd_gcd (dvd_refl _) (Int.natCast_dvd_natCast.mpr divisor)
  apply dvd_trans div
  apply index_dvd_of_le
  change (lattice subset).map reduction ≤ AddSubgroup.toIntSubmodule subgroup
  rw [Submodule.map_le_iff_le_comap, lattice, Submodule.span_le]
  rintro _ ⟨param, rfl⟩
  change reduction (row param.val) ∈ subgroup
  have hm : reduction (row param.val) ∈ zmultiples gen := by rw [hgen]; trivial
  obtain ⟨mult, eq⟩ := mem_zmultiples_iff.mp hm
  have hd := (mem_filter.mp (hk param.property)).2
  rw [← eq, index_zmultiples_zsmul hgen] at hd
  obtain ⟨coeff, hc⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr hd)
    (Int.gcd_dvd_left mult (addOrderOf gen))
  refine mem_zmultiples_iff.mpr ⟨coeff, ?_⟩
  rw [← eq, hc, mul_comm, mul_smul]

def thin (cutoff : ℕ) (dim : ℕ) (space : Lattice) :=
  dim ≤ finrank ℤ space ∧ cutoff < (imageGroup reduction space).index

lemma single_bound (cyclic : IsAddCyclic group) {params : Finset ℤ} {ell cutoff : ℕ}
    (divisor : ell ∣ Nat.card group) (large : cutoff < ell) [Finite group]
    (noThin : ∀ subset ⊆ params, ¬ thin reduction cutoff 7 (lattice subset)) :
    (killed reduction params ell).card ≤ 6 := by
  by_contra! many
  obtain ⟨subset,hsub,count⟩ := exists_subset_card_eq (show 7 ≤ _ from many)
  apply noThin subset (hsub.trans (filter_subset _ _))
  refine ⟨by rw [rank_rows subset count.le, count], ?_⟩
  exact large.trans_le (Nat.le_of_dvd (by rw [index_eq_card]; exact Nat.card_pos)
    (killed_index reduction cyclic divisor hsub))

lemma double_bound {params : Finset ℤ} (cyclic : IsAddCyclic group) [Finite group]
    {cutoff left right : ℕ} (hl : left.Prime) (hr : right.Prime) (ne : left ≠ right)
    (dl : left ∣ Nat.card group) (dr : right ∣ Nat.card group)
    (bl : cutoff < left) (br : cutoff < right)
    (cl : (killed reduction params left).card ≤ 6) (cr : (killed reduction params right).card ≤ 6)
    (noThin : ∀ first ⊆ params, ∀ second ⊆ params,
      ¬ thin reduction (cutoff^2) 3 (lattice first ⊓ lattice second)) :
    (killed reduction params left).card + (killed reduction params right).card ≤ 9 := by
  by_contra! many
  let first := killed reduction params left
  let second := killed reduction params right
  apply noThin first (filter_subset _ _) second (filter_subset _ _)
  refine ⟨rank_pair _ _ (cl.trans (by decide)) (cr.trans (by decide)) many, ?_⟩
  have mono {small big : Lattice} (le : small ≤ big) :
      (imageGroup reduction big).index ∣ (imageGroup reduction small).index :=
    index_dvd_of_le (show small.map reduction ≤ big.map reduction from Submodule.map_mono le)
  have hl' := killed_index reduction cyclic dl (Subset.refl first)
  have hr' := killed_index reduction cyclic dr (Subset.refl second)
  rw [sq]
  refine (Nat.mul_lt_mul_of_lt_of_lt bl br).trans_le (Nat.le_of_dvd
    (by rw [index_eq_card]; exact Nat.card_pos) ?_)
  exact ((Nat.coprime_primes hl hr).mpr ne).mul_dvd_of_dvd_of_dvd
    (hl'.trans (mono inf_le_left)) (hr'.trans (mono inf_le_right))

end Cyclic

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
