import Conjectures.Goldbach.FqMonicThreeIrreducibles.TraceCorePart2
import Mathlib.Data.ZMod.Basic
/- SPDX-License-Identifier: Apache-2.0
Adapted from goldbach-proofs cbf0408825ad, TraceCorePart2.
Use complex arrays on binary coefficient vectors. -/
open Polynomial FqMonicThree.TracePolynomial
open scoped Classical BigOperators ComplexConjugate
namespace FfBinary
noncomputable section

abbrev K := ZMod 2
abbrev F := Polynomial K
abbrev V (n : ℕ) := Fin n → K
theorem cardK : Nat.card K = 2 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2
theorem sizeK : Fintype.card K = 2 := ZMod.card 2
theorem vc (n : ℕ) : Fintype.card (V n) = 2^n := by
  rw [Fintype.card_fun,Fintype.card_fin,sizeK]
def ps (l : ℕ) := (monicDegreePolys K l).filter Irreducible
theorem ps_iff (l : ℕ) (p : F) : p ∈ ps l ↔ p.natDegree = l ∧ Irreducible p := by
  rw [ps,Finset.mem_filter,mem_monicDegreePolys_iff]
  refine ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨?_,h.1⟩,h.2⟩⟩
  have hn := leadingCoeff_ne_zero.mpr h.2.ne_zero
  have one (x : ZMod 2) (h : x ≠ 0) : x = 1 := by fin_cases x; exact (h rfl).elim; rfl
  exact one _ hn

def B (ψ : AddChar K ℂ) (n l : ℕ) (a : V n) : ℂ :=
  rawCoeffFourier n (ps l) (fun _ => l) (frequencyChar ψ a)

theorem high {l : ℕ} {p : F} (hp : p ∈ ps l) {k : ℕ} (hk : l ≤ k) :
    p.coeff k = if k=l then 1 else 0 := by
  obtain ⟨hm,hd⟩ := (mem_monicDegreePolys_iff K l p).mp (Finset.mem_filter.mp hp).1
  split
  · subst k;rw [←hd,hm.coeff_natDegree]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

variable (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
include hψ in
theorem bEnergy (n l : ℕ) (hl : l ≤ n) :
    (∑ a, ‖B ψ n l a‖^2) ≤ (2:ℝ)^n * (l * (2:ℝ)^l) := by
  have hi : Set.InjOn (lowerCoeffs (K:=K) n) ↑(ps l) :=
    lowerCoeffs_injOn_of_high (fun _ h _ h' _ hk => (high h (hl.trans hk)).trans (high h' (hl.trans hk)).symm)
  have hp : PrimeList (ps l) := fun p h =>
    ⟨((mem_monicDegreePolys_iff K l p).mp (Finset.mem_filter.mp h).1).1, (ps_iff l p |>.mp h).2⟩
  have h := primeList_degree_mass _ hp l
  rw [Finset.filter_true_of_mem (fun p h => ((ps_iff l p).mp h).1),cardK] at h
  have h' : (l:ℝ)*(ps l).card ≤ (2:ℝ)^l := by exact_mod_cast h
  unfold B
  rw [sum_frequencyCoords n ψ hψ (fun χ => ‖rawCoeffFourier n (ps l) (fun _ => l) χ‖^2),
    rawCoeffFourier_plancherel n (ps l) _ hi,cardK]
  simp only [Nat.cast_ofNat,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) l)]) (by positivity)

def invT {n : ℕ} (u : V n → ℂ) (x : V n) :=
  ∑ a, u a * frequencyChar ψ a (-x)

include hψ in
theorem energy {n : ℕ} (u : V n → ℂ) :
    (∑ x, ‖invT ψ u x‖^2) = (2:ℝ)^n * ∑ a, ‖u a‖^2 := by
  let W := fun χ : AddChar (V n) ℂ => ∑ a, u a * χ a
  have e (x : V n) : invT ψ u x = W (frequencyChar ψ (-x)) := by
    apply Finset.sum_congr rfl;intro a _
    change u a * ψ (∑ i, a i * (-x) i) = u a * ψ (∑ i, (-x) i * a i)
    simp_rw [mul_comm (a _)]
  simp_rw [e]
  erw [Equiv.sum_comp (Equiv.neg (V n)) (fun x => ‖W (frequencyChar ψ x)‖^2),
    sum_frequencyCoords n ψ hψ (fun χ => ‖W χ‖^2)]
  have hraw : (∑ χ, W χ * conj (W χ)) = (2:ℂ)^n * ∑ a, u a * conj (u a) := by
    calc
      _ = ∑ χ : AddChar (V n) ℂ, ∑ a, ∑ b, (u a * conj (u b)) * χ (a-b) := by
        apply Finset.sum_congr rfl; intro χ _
        unfold W
        rw [map_sum,Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        simp only [map_mul,conjugate_addChar,sub_eq_add_neg,AddChar.map_add_eq_mul]
        ring
      _ = ∑ a, ∑ b, (u a * conj (u b)) * ∑ χ : AddChar (V n) ℂ, χ (a-b) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro a _
        rw [Finset.sum_comm];simp only [Finset.mul_sum]
      _ = _ := by
        simp_rw [AddChar.sum_apply_eq_ite,sub_eq_zero,vc]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl;intro a _
        simp [mul_ite];ring
  simp_rw [Complex.mul_conj'] at hraw
  exact_mod_cast hraw
end
end FfBinary
