import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserBox

/-! The dyadic grouping is adapted from the Goldbach workbench's
`Conjectures.Cuts.Task24493166608cc9fd082eccfc`. -/

namespace Dyadic2k.RI
noncomputable section

open Finset

open scoped Classical in
noncomputable def boxProfiles (P : Finset ℕ) (N r D : ℕ) (t : Bool) :=
  (Fintype.piFinset (fun _ : Fin r => range (Nat.log 2 N+1))).filter
    (fun j => ∃ x∈Fintype.piFinset (fun i => primeBin P (j i)),tupleRosserCut D t x)
open scoped Classical in
open Finset in
theorem rosser_group_by_bins (P : Finset ℕ) (N r D d : ℕ) (t : Bool) (hp : ∀ p∈P,p≤N) :
    (∑ x∈Fintype.piFinset (fun _ : Fin r => P),if tupleRosserCut D t x ∧ (∏ i,x i)=d then (1:ℂ) else 0)=
      ∑ j∈boxProfiles P N r D t,rosserBoxCount P j D t d := by
  classical
  let S := Fintype.piFinset (fun _ : Fin r => P)
  let J := Fintype.piFinset (fun _ : Fin r => range (Nat.log 2 N+1))
  let tag := fun (x : Fin r → ℕ) i => Nat.log 2 (x i)
  let A := fun (x : Fin r → ℕ) => if tupleRosserCut D t x ∧ (∏ i,x i)=d then (1:ℂ) else 0
  have hm (x : Fin r → ℕ) (hx : x∈S) : tag x∈J := Fintype.mem_piFinset.mpr fun i => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right (hp _ (Fintype.mem_piFinset.mp hx i))))
  have hf (j : Fin r → ℕ) : S.filter (fun x => tag x=j)=Fintype.piFinset (fun i => primeBin P (j i)) := by
    ext x; constructor
    · intro hx; obtain ⟨hS,hj⟩ := mem_filter.mp hx
      exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨Fintype.mem_piFinset.mp hS i,congrFun hj i⟩
    · intro hx; have hh := Fintype.mem_piFinset.mp hx
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => (mem_filter.mp (hh i)).1,funext fun i => (mem_filter.mp (hh i)).2⟩
  change ∑ x∈S,A x=_
  rw [←sum_fiberwise_of_maps_to hm A]
  calc
    _ = ∑ j∈J,rosserBoxCount P j D t d := by apply sum_congr rfl; intro j _; rw [hf]; rfl
    _ = _ := by
      symm; apply sum_subset (filter_subset ..); intro j hj hnot
      apply sum_eq_zero; intro x hx
      exact ite_eq_right (fun h => hnot (mem_filter.mpr ⟨hj,x,hx,h.1⟩))

open scoped Classical in
def rosserDegreeCount (P : Finset ℕ) (r D : ℕ) (t : Bool) (d : ℕ) : ℂ :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin r => P),
    if tupleRosserCut D t x ∧ (∏ i, x i) = d then 1 else 0

/-- At fixed rank, all dyadic boxes together cost a fixed power of log N. -/
theorem rosser_degree_real_split {r N D A B u J : ℕ} (t : Bool) (P : Finset ℕ)
    (hD : 2 ≤ D) (hDN : D ≤ N) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ N)
    (hhead : t = false → ∀ p ∈ P, p ^ 2 ≤ D)
    (hlevel : u * (2 ^ (r + 2) * D) ≤ A * B)
    (seed : ArithmeticFunction ℂ) (S : Finset ℕ) (hu : u ≤ A) (hB : 1 ≤ B)
    (hseed : ∀ n, u < n → seed n = 0) (hseedBound : ∀ n, ‖seed n‖ ≤ (n.divisors.card : ℝ) ^ J) :
    RealBilinearExpansion S (fun n =>
      (∑ d ∈ n.divisors, seed d * rosserDegreeCount P r D t (n / d)).re)
      A B (J + r + 1)
      (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ r *
        (4 * (3 + 2 * Real.log (rosserGridModulus N r)) ^ Fintype.card (RosserRow r))) := by
  classical
  let F := boxProfiles P N r D t
  let C := 4 * (3 + 2 * Real.log (rosserGridModulus N r)) ^ Fintype.card (RosserRow r)
  let c (j : F) (n : ℕ) := (∑ d ∈ n.divisors, seed d * rosserBoxCount P j.val D t (n / d)).re
  have hbox (j : F) : ∃ x ∈ Fintype.piFinset (fun i => primeBin P (j.val i)), tupleRosserCut D t x :=
    (mem_filter.mp j.property).2
  have hfactor (j : F) : RealBilinearExpansion S (c j) A B (J + r + 1) C :=
    rosser_box_real_split t P j.val hD hDN hp hhead (hbox j) hlevel seed S hu hB hseed hseedBound
  have hsum := realBilinearExpansion_sum c (fun _ => C) hfactor
  have hcount : F.card ≤ (Nat.log 2 N + 1) ^ r := by
    dsimp only [F, boxProfiles]
    refine (card_le_card (filter_subset ..)).trans_eq ?_
    simp [Fintype.card_piFinset, prod_const]
  have hC : 0 ≤ C := by
    have hlog : 0 ≤ Real.log (rosserGridModulus N r : ℝ) :=
      Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus N r))
    dsimp [C]
    positivity
  have hcost : (∑ _ : F, C) ≤ (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ r) * C := by
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hC
  refine (hsum.cost_mono hcost).congr ?_
  intro n _
  simp only [rosserDegreeCount, rosser_group_by_bins P N r D _ t (fun p hp' => (hp p hp').2), mul_sum]
  rw [sum_comm, Complex.re_sum, ← sum_attach F]
  rfl

theorem rosser_tuple_rank_le {r N D : ℕ} {t : Bool} {b : ℝ} (hb : 0 < b)
    (hN : 1 < N) (hD : D ≤ N) {x : Fin r → ℕ} (hx : ∀ i, (N : ℝ) ^ b ≤ x i)
    (ht : tupleRosserCut D t x) : r ≤ ⌈1 / b⌉₊ := by
  have hn' : (1 : ℝ) < N := by exact_mod_cast hN
  have hbound : ((N : ℝ) ^ b) ^ r ≤ (N : ℝ) := by
    have hprod := prod_le_prod₀ (s := (univ : Finset (Fin r)))
      (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun i _ => hx i)
    rw [prod_const, card_univ, Fintype.card_fin, ← Nat.cast_prod] at hprod
    exact hprod.trans (by exact_mod_cast ht.2.1.le.trans hD)
  by_contra! hr
  have hr' := (Nat.le_ceil (1 / b)).trans_lt (by exact_mod_cast hr : (⌈1 / b⌉₊ : ℝ) < r)
  have hexp : 1 < b * r := by linarith only [(div_lt_iff₀ hb).mp hr']
  have h := Real.rpow_lt_rpow_of_exponent_lt hn' hexp
  rw [Real.rpow_one, Real.rpow_mul_natCast (zero_lt_one.trans hn').le] at h
  exact (not_lt_of_ge hbound) h

end
end Dyadic2k.RI
