import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowRawData
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.ImportedRoughExceptionCounts

open Finset Set
open scoped BigOperators
noncomputable section
namespace StepWindowActualRough

open StepWindowRawData StepWindowRawPrimeAssembly
open scoped Classical

set_option maxHeartbeats 2200000 in
theorem unit_iff (d : ℕ) (n : ℤ) : IsUnit (n : ZMod d) ↔ n.natAbs.Coprime d := by
  rw [ZMod.isUnit_intCast_iff_isCoprime,Int.isCoprime_iff_nat_coprime]
  simpa only [Int.natAbs_natCast] using (Nat.coprime_comm (n := d) (m := n.natAbs))

set_option maxHeartbeats 2200000 in
private def intEmbedding : ℕ ↪ ℤ := ⟨Int.ofNat,fun _ _ he => Int.ofNat.inj he⟩

set_option maxHeartbeats 2200000 in
def squares (X Z : ℕ) : Finset ℤ :=
  ((Finset.Icc 1 X).filter (fun n => ∃ p : ℕ, p.Prime ∧ Z ≤ p ∧ p^2 ∣ n)).map intEmbedding

set_option maxHeartbeats 2200000 in
def nonunits (X Z d : ℕ) : Finset ℤ :=
  ((Finset.Icc 1 X).filter
        (fun n => ¬ n.Coprime d ∧ ∀ p ∈ n.primeFactors, Z ≤ p)).map intEmbedding

set_option maxHeartbeats 2200000 in
private theorem prime_dvd_factor {ι : Type*} (p : ℕ) (hp : p.Prime) (S : Finset ι)
    (f : ι → ℕ) (h : p ∣ ∏ i ∈ S, f i) : ∃ i ∈ S, p ∣ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using h)).elim
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,hp.dvd_mul] at h
    rcases h with h | h
    · exact ⟨i,Finset.mem_insert_self ..,h⟩
    · obtain ⟨j,hj,h⟩ := ih h
      exact ⟨j,Finset.mem_insert_of_mem hj,h⟩

set_option maxHeartbeats 2200000 in
private theorem exists_tuple {k Z X : ℕ} {l u : Fin k → ℝ} {n : ℤ}
    (hn : count Z X l u n ≠ 0) :
    ∃ p : Fin k → ℕ, p ∈ rawNat Z X l u ∧ (∏ i, p i) = n.natAbs := by
  unfold count at hn
  split_ifs at hn with hp
  swap
  · exact (hn rfl).elim
  have hc : 0 < (atProduct (rawNat Z X l u) n.natAbs).card := by
    by_contra! h
    exact hn (by simpa only [Nat.eq_zero_of_le_zero h,Nat.cast_zero])
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hc
  exact ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩

set_option maxHeartbeats 2200000 in
private theorem prime_factor_min {k Z X : ℕ} {l u : Fin k → ℝ} {n : ℤ}
    (hn : count Z X l u n ≠ 0) (q : ℕ) (hq : q.Prime) (hqd : q ∣ n.natAbs) : Z ≤ q := by
  obtain ⟨p,hp,hnp⟩ := exists_tuple hn
  rw [← hnp] at hqd
  obtain ⟨i,_,hi⟩ := prime_dvd_factor q hq Finset.univ p hqd
  have hh := rawNat_mem.mp hp i
  rw [(Nat.prime_dvd_prime_iff_eq hq hh.1).mp hi]
  exact hh.2.1

set_option maxHeartbeats 2200000 in
theorem masks_data {k : ℕ} (Z X d : ℕ) (l u : Fin k → ℝ) (t : ℝ)
    (w : ℝ → ℝ) (hX : 2 ≤ X) (hZ : 2 ≤ Z) (hd : 0 < d) (hdX : d ≤ X)
    (ht : 0 < t) (hZt : (X : ℝ)^t ≤ Z) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hsup : Function.support w ⊆ Set.Icc ((X : ℝ)/4) X) :
    let v := castComplex (weightedReal k X hX w hsup (count Z X l u))
    (∀ n : ℤ, ‖v n‖ ≤ Real.log (X : ℝ)) ∧
    (∀ n : ℤ, ¬ Squarefree n.natAbs → v n ≠ 0 → n ∈ squares X Z) ∧
    (∀ n : ℤ, ¬ IsUnit (n : ZMod d) → v n ≠ 0 → n ∈ nonunits X Z d) ∧
    ((squares X Z).card : ℝ) ≤ (X : ℝ)/((Z : ℝ)-1) ∧
    ((nonunits X Z d).card : ℝ) ≤ (X : ℝ)/(t*(Z : ℝ)) := by
  intro v
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hl : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
  have hK : 0 ≤ normalizer k X := div_nonneg hl (Nat.cast_nonneg _)
  have he (n : ℤ) : v n = ((normalizer k X*w n*count Z X l u n : ℝ) : ℂ) := rfl
  have hdata (n : ℤ) (hv : v n ≠ 0) :
      n ∈ intSupport X ∧ count Z X l u n ≠ 0 := by
    have hw0 : w n≠0 := fun h => hv (by rw [he,h,mul_zero,zero_mul,Complex.ofReal_zero])
    have hc0 : count Z X l u n ≠ 0 := fun h => hv (by rw [he,h,mul_zero,Complex.ofReal_zero])
    exact ⟨intSupport_covers X hX w hsup n hw0,hc0⟩
  have hnat (n : ℤ) (hn : n ∈ intSupport X) : n.natAbs ∈ Finset.Icc 1 X := by
    have hh := Finset.mem_Icc.mp hn
    have he : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (by omega)
    refine Finset.mem_Icc.mpr ⟨?_,?_⟩
    · exact_mod_cast (show (1 : ℤ) ≤ (n.natAbs : ℤ) by rw [he]; exact hh.1)
    · exact_mod_cast (show (n.natAbs : ℤ) ≤ (X : ℤ) by rw [he]; exact hh.2)
  have hcast (n : ℤ) (hn : n ∈ intSupport X) : intEmbedding n.natAbs = n := by
    have hh := Finset.mem_Icc.mp hn
    exact Int.natAbs_of_nonneg (by omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n
    obtain ⟨hcn,hcb⟩ := count_bound Z X l u n
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (mul_nonneg hK (hw _).1) hcn)]
    calc
      _ ≤ (normalizer k X*1)*(k.factorial : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hw n).2 hK) hcb hcn (by positivity)
      _ = _ := by
        rw [mul_one,normalizer]
        exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  · intro n hsq hv
    obtain ⟨hn,hc⟩ := hdata n hv
    obtain ⟨p,hp⟩ := not_forall.mp (fun h => hsq (Nat.squarefree_iff_prime_squarefree.mpr h))
    obtain ⟨hp,hp2⟩ := Classical.not_imp.mp hp
    have hp2 := not_not.mp hp2
    have hzd := prime_factor_min hc p hp (dvd_trans (dvd_mul_right p p) hp2)
    exact Finset.mem_map.mpr ⟨n.natAbs,Finset.mem_filter.mpr ⟨hnat n hn,p,hp,hzd,by simpa [pow_two]⟩,
      hcast n hn⟩
  · intro n hnu hv
    obtain ⟨hn,hc⟩ := hdata n hv
    exact Finset.mem_map.mpr ⟨n.natAbs,Finset.mem_filter.mpr ⟨hnat n hn,
      fun he => hnu ((unit_iff d n).mpr he),
      fun p hp => prime_factor_min hc p (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)⟩, hcast n hn⟩
  · rw [squares,Finset.card_map]
    exact (Conjectures.Goldbach.StepWindowOwnedRoughExceptionCounts X Z d t hX hZ hd hdX ht hZt).1
  · rw [nonunits,Finset.card_map]
    exact (Conjectures.Goldbach.StepWindowOwnedRoughExceptionCounts X Z d t hX hZ hd hdX ht hZt).2

end StepWindowActualRough
end
