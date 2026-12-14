import Conjectures.Goldbach.WeakChen17693SmallFactorTail.RI.BrunControls
import Conjectures.Goldbach.FareyInitialSieveLower

namespace Dyadic2k.RI
noncomputable section

open Filter Finset

def oddPrimesUpTo (z : ℕ) : Finset ℕ := (range (z + 1)).filter (fun p => p.Prime ∧ Odd p)

def oddCoprimePrimesUpTo (N z : ℕ) : Finset ℕ :=
  (oddPrimesUpTo z).filter (fun p => ¬ p ∣ N)

def primePresieveBlock (z : ℕ) (j : Fin (FareyBrun.blockCount z)) : Finset ℕ :=
  (oddPrimesUpTo z).filter (fun p =>
    FareyBrun.edge z (j.val + 1) < (p : ℝ) ∧ (p : ℝ) ≤ FareyBrun.edge z j.val)

def coprimePresieveBlock (N z : ℕ) (j : Fin (FareyBrun.blockCount z)) : Finset ℕ :=
  (oddCoprimePrimesUpTo N z).filter (fun p =>
    FareyBrun.edge z (j.val + 1) < (p : ℝ) ∧ (p : ℝ) ≤ FareyBrun.edge z j.val)

theorem primePresieveBlock_disjoint {z : ℕ} (hz : 1 ≤ z) :
    Pairwise (fun i j : Fin (FareyBrun.blockCount z) =>
      Disjoint (primePresieveBlock z i) (primePresieveBlock z j)) := by
  intro i j hne
  refine disjoint_left.mpr fun p hi hj => ?_
  have hi2 := (mem_filter.mp hi).2
  have hj2 := (mem_filter.mp hj).2
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with hlt | hlt
  · exact (not_lt_of_ge (hj2.2.trans (FareyBrun.edge_antitone hz (by omega : i.val + 1 ≤ j.val)))) hi2.1
  · exact (not_lt_of_ge (hi2.2.trans (FareyBrun.edge_antitone hz (by omega : j.val + 1 ≤ i.val)))) hj2.1

theorem coprimePresieveBlock_disjoint {N z : ℕ} (hz : 1 ≤ z) :
    Pairwise (fun i j : Fin (FareyBrun.blockCount z) =>
      Disjoint (coprimePresieveBlock N z i) (coprimePresieveBlock N z j)) := by
  intro i j hne
  refine disjoint_left.mpr fun p hi hj => ?_
  have hi' : p ∈ primePresieveBlock z i :=
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
  have hj' : p ∈ primePresieveBlock z j :=
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩
  exact disjoint_left.mp (primePresieveBlock_disjoint hz hne) hi' hj'

theorem primePresieveBlock_cover {z : ℕ} (hz : 2 ≤ z) :
    Finset.univ.biUnion (primePresieveBlock z) = oddPrimesUpTo z := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hj).1
  · intro hp
    have hpPrime := (mem_filter.mp hp).2.1
    have hpLez := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
    have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hpPrime.two_le
    let Q : ℕ → Prop := fun j => FareyBrun.edge (z : ℝ) (j + 1) < p
    let M := FareyBrun.blockCount z
    have hM : 0 < M := by dsimp [M, FareyBrun.blockCount]; omega
    have hlast : Q (M - 1) := by
      dsimp [Q]
      rw [Nat.sub_add_cancel hM]
      exact (FareyBrun.last_edge hz).trans_le h2p
    have hex : ∃ j, Q j := ⟨M - 1, hlast⟩
    let j := Nat.find hex
    have hlow : Q j := Nat.find_spec hex
    have hjle : j ≤ M - 1 := Nat.find_min' hex hlast
    have hupp : (p : ℝ) ≤ FareyBrun.edge z j := by
      by_cases hj0 : j = 0
      · rw [hj0, FareyBrun.edge]
        simp only [pow_zero, div_one, Real.exp_log (show (0 : ℝ) < z by exact_mod_cast (by omega : 0 < z))]
        exact_mod_cast hpLez
      · have hmin := Nat.find_min hex (show j - 1 < j by omega)
        change ¬ FareyBrun.edge z (j - 1 + 1) < (p : ℝ) at hmin
        rw [Nat.sub_add_cancel (by omega)] at hmin
        exact le_of_not_gt hmin
    exact mem_biUnion.mpr ⟨⟨j, by omega⟩, mem_univ _, mem_filter.mpr ⟨hp, hlow, hupp⟩⟩

theorem coprimePresieveBlock_cover {N z : ℕ} (hz : 2 ≤ z) :
    Finset.univ.biUnion (coprimePresieveBlock N z) = oddCoprimePrimesUpTo N z := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hj).1
  · intro hp
    obtain ⟨hodd, _⟩ := mem_filter.mp hp
    obtain ⟨j, hjU, hj⟩ := mem_biUnion.mp ((primePresieveBlock_cover hz).symm ▸ hodd)
    exact mem_biUnion.mpr ⟨j, hjU, mem_filter.mpr ⟨hp, (mem_filter.mp hj).2⟩⟩

private theorem primeDensity_bounds {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    0 ≤ 1 / ((p : ℝ) - 1) ∧ 1 / ((p : ℝ) - 1) ≤ 1 / 2 ∧
      1 / ((p : ℝ) - 1) ≤ 2 / p := by
  have hp3 : (3 : ℕ) ≤ p := by
    by_contra! hlt
    have heq : p = 2 := by have h := hp.two_le; omega
    exact (by decide : ¬ Odd (2 : ℕ)) (heq ▸ hodd)
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith), ?_⟩
  apply (div_le_div_iff₀ hpos (by linarith : (0 : ℝ) < p)).mpr
  linarith

private theorem primeSquareBlock_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ Odd p ∧ L < (p : ℝ) ∧ (p : ℝ) ≤ L ^ 2) →
      (∑ p ∈ P, 1 / ((p : ℝ) - 1)) ≤ C := by
  refine ⟨8, by norm_num, ?_⟩
  intro L hL P hp
  by_cases hL1 : L = 1
  · have hemp : P = ∅ := by
      ext p
      simp only [notMem_empty, iff_false]
      intro hp'
      have h1 := (hp p hp').2.2.1
      have h2 := (hp p hp').2.2.2
      rw [hL1] at h1
      rw [hL1, one_pow] at h2
      linarith
    rw [hemp, sum_empty]
    norm_num
  · have hL_gt : 1 < L := lt_of_le_of_ne hL (Ne.symm hL1)
    have hL2_gt : 1 < L ^ 2 := by nlinarith
    have hhalf := FareyBrun.half_log_block (L ^ 2) hL2_gt P (fun p hp' => by
      obtain ⟨hpr, _, hlo, hhi⟩ := hp p hp'
      refine ⟨hpr, hhi, ?_⟩
      have hlog_lo : Real.log L ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) hlo.le
      rw [Real.log_pow]
      push_cast
      linarith)
    calc (∑ p ∈ P, 1 / ((p : ℝ) - 1))
        ≤ ∑ p ∈ P, 2 / (p : ℝ) :=
          sum_le_sum (fun p hp' => (primeDensity_bounds (hp p hp').1 (hp p hp').2.1).2.2)
      _ ≤ 8 := hhalf

theorem coprimePresieveBlock_uniform_density :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N z : ℕ), 2 ≤ z → ∀ j : Fin (FareyBrun.blockCount z),
      (∑ p ∈ coprimePresieveBlock N z j, 1 / ((p : ℝ) - 1)) ≤ C := by
  obtain ⟨C, hC, h⟩ := primeSquareBlock_bound
  refine ⟨C, hC, fun N z _ j => ?_⟩
  let L := FareyBrun.edge z (j.val + 1)
  have hL : 1 ≤ L := Real.one_le_exp_iff.mpr
    (div_nonneg (Real.log_natCast_nonneg z) (by positivity))
  have he : FareyBrun.edge (z : ℝ) j.val = L ^ 2 := by
    unfold L FareyBrun.edge
    rw [← Real.exp_nat_mul]
    congr 1
    rw [pow_succ]
    ring
  apply h L hL
  intro p hp
  obtain ⟨hp', hlo, hhi⟩ := mem_filter.mp hp
  obtain ⟨hp_odd, _⟩ := mem_filter.mp hp'
  exact ⟨(mem_filter.mp hp_odd).2.1, (mem_filter.mp hp_odd).2.2, hlo, he ▸ hhi⟩

private theorem brunBlockWeight_squarefree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime)
    {n : ℕ} (hn : brunBlockWeight P k n ≠ 0) : Squarefree n := by
  classical
  have hn0 : n ≠ 0 := fun h => hn (by simp [h])
  have happ : brunBlockWeight P k n =
      ∑ f ∈ ErdosStraus.BrunHooley.choices P k,
        if ErdosStraus.BrunHooley.selectedProduct f = n then ErdosStraus.BrunHooley.sign f else 0 := by
    simp [brunBlockWeight, hn0]
  rw [happ] at hn
  obtain ⟨f, hf, hterm⟩ := exists_ne_zero_of_sum_ne_zero hn
  have he : ErdosStraus.BrunHooley.selectedProduct f = n := by
    by_contra! h
    exact hterm (ite_eq_right h)
  have hpr_sel : ∀ p ∈ ErdosStraus.BrunHooley.selected f, p.Prime :=
    ErdosStraus.BrunHooley.selected_primes hP hf
  have hpf : (∏ p ∈ ErdosStraus.BrunHooley.selected f, p).primeFactors =
      ErdosStraus.BrunHooley.selected f := Nat.primeFactors_prod hpr_sel
  have hsq : Squarefree (∏ p ∈ ErdosStraus.BrunHooley.selected f, p) := by
    have h := Nat.squarefree_prod_primeFactors (∏ p ∈ ErdosStraus.BrunHooley.selected f, p)
    rwa [hpf] at h
  exact he ▸ hsq

theorem exists_smallPrime_coprime_sieve_weights (e : ℝ) (he : 0 < e) :
    ∃ M : ℕ, 0 < M ∧ ∀ (N z U : ℕ), 2 ≤ z → z ^ M ≤ U →
      ∃ lower upper : ArithmeticFunction ℝ,
        (∀ n, ¬ (Odd n ∧ n ≤ U) → lower n = 0 ∧ upper n = 0) ∧
        (∀ n, |lower n| ≤ 1 ∧ |upper n| ≤ 1) ∧
        (∀ n p, p ∈ n.primeFactors → p ∉ oddCoprimePrimesUpTo N z → lower n = 0 ∧ upper n = 0) ∧
        (∀ n, upper n ≠ 0 → Squarefree n) ∧
        (∀ m, m ≠ 0 → divisorSum lower m ≤ sieveSetIndicator (oddCoprimePrimesUpTo N z) m ∧
          sieveSetIndicator (oddCoprimePrimesUpTo N z) m ≤ divisorSum upper m) ∧
        let V := ∏ p ∈ oddCoprimePrimesUpTo N z, (1 - 1 / ((p : ℝ) - 1))
        V * (1 - e * Real.exp e) ≤ oddTotientMass U lower ∧
          oddTotientMass U upper ≤ V * Real.exp e ∧ V ≤ oddTotientMass U upper ∧
          oddTotientMass U lower ≤ oddTotientMass U upper := by
  classical
  obtain ⟨C, hC, hDensity⟩ := coprimePresieveBlock_uniform_density
  obtain ⟨L, hL⟩ := brun_tail_arbitrarily_small C e hC he
  refine ⟨8 * (L + 1), by omega, ?_⟩
  intro N z U hz hzU
  let P := coprimePresieveBlock N z
  let r : Fin (FareyBrun.blockCount z) → ℕ := fun j => L + j.val
  let B : Fin (FareyBrun.blockCount z) → ℝ := fun j => FareyBrun.edge z j.val
  have hz1 : 1 ≤ z := by omega
  have hpr (j : Fin (FareyBrun.blockCount z)) (p : ℕ) (hp : p ∈ P j) : p.Prime ∧ Odd p :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have hd := coprimePresieveBlock_disjoint (N := N) hz1
  have hcover := coprimePresieveBlock_cover (N := N) hz
  have hB (j : Fin (FareyBrun.blockCount z)) : 1 ≤ B j := Real.one_le_exp_iff.mpr
    (div_nonneg (Real.log_natCast_nonneg z) (by positivity))
  have hBp (j : Fin (FareyBrun.blockCount z)) (p : ℕ) (hp : p ∈ P j) : (p : ℝ) ≤ B j :=
    (mem_filter.mp hp).2.2
  have hbudget : (∏ j, B j ^ (2 * r j + 1)) ≤ (U : ℝ) := by
    calc
      _ ≤ (z : ℝ) ^ (8 * ((L : ℝ) + 1)) :=
        brun_geometric_budget z (by exact_mod_cast hz1) L (FareyBrun.blockCount z)
      _ = ((z ^ (8 * (L + 1)) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        push_cast
        rfl
      _ ≤ _ := by exact_mod_cast hzU
  have hTail := hL _ P (fun p => 1 / ((p : ℝ) - 1))
    (fun j p hp => ⟨(primeDensity_bounds (hpr j p hp).1 (hpr j p hp).2).1,
      (primeDensity_bounds (hpr j p hp).1 (hpr j p hp).2).2.1⟩) (hDensity N z hz)
  refine ⟨brunLowerWeight P r, brunUpperWeight P r,
    brunWeights_supported P r hpr hd U B hB hBp hbudget, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨brunLowerWeight_abs_le_one P r (fun j p hp => (hpr j p hp).1) hd n,
      brunBlockWeight_abs_le_one P _ (fun j p hp => (hpr j p hp).1) hd n⟩
  · intro n p hp hnot
    exact brunWeights_primeSupport P r (fun j p hp => (hpr j p hp).1) hp (fun h => hnot (hcover ▸ h))
  · intro n hn
    exact brunBlockWeight_squarefree P _ (fun j p hp => (hpr j p hp).1) hn
  · intro m hm
    have h := brunWeights_pointwise P r (fun j p hp => (hpr j p hp).1) hm
    have hI : (∀ j p, p ∈ P j → ¬ p ∣ m) ↔ ∀ p ∈ oddCoprimePrimesUpTo N z, ¬ p ∣ m := by
      constructor
      · intro h p hp
        obtain ⟨j, _, hpj⟩ := mem_biUnion.mp (hcover.symm ▸ hp)
        exact h j p hpj
      · intro h j p hp
        exact h p (hcover ▸ mem_biUnion.mpr ⟨j, mem_univ _, hp⟩)
    unfold sieveSetIndicator
    split at h
    · rename_i hzero
      rw [ite_eq_left (hI.mp hzero)]
      exact h
    · rename_i hzero
      rw [ite_eq_right (fun x => hzero (hI.mpr x))]
      exact h
  · have h := brunWeights_totient_bounds P r hpr hd U B hB hBp hbudget e hTail
    have heq : (∏ j, ∏ p ∈ P j, (1 - 1 / ((p : ℝ) - 1))) =
        ∏ p ∈ oddCoprimePrimesUpTo N z, (1 - 1 / ((p : ℝ) - 1)) := by
      rw [← prod_biUnion (fun i _ j _ hne => hd hne), hcover]
    simpa only [heq] using h

end
end Dyadic2k.RI
