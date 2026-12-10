import Conjectures.Cuts.Refute381823bab84c203ff962aeb2
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordPrimeBlocks

namespace Conjectures.Goldbach.Ford

open Finset

def binEndpoint (j : ℕ) : ℕ := 2 ^ (2 ^ j)

def primeBin (j : ℕ) : Finset ℕ := (Ioc (binEndpoint j) (binEndpoint (j+1))).filter Nat.Prime

private theorem binEndpoint_two_le (j : ℕ) : 2 ≤ binEndpoint j := by
  exact Nat.le_self_pow (by positivity) 2

private theorem binEndpoint_mono : Monotone binEndpoint := by
  intro i j hij
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hij)

private theorem log_binEndpoint (j : ℕ) : Real.log (binEndpoint j) = (2:ℝ)^j * Real.log 2 := by
  simp [binEndpoint, Real.log_pow]

theorem primeBin_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (primeBin i) (primeBin j) := by
  apply disjoint_left.mpr
  intro p hi hj
  obtain ⟨hil, hiu⟩ := mem_Ioc.mp (mem_filter.mp hi).1
  obtain ⟨hjl, hju⟩ := mem_Ioc.mp (mem_filter.mp hj).1
  rcases lt_or_gt_of_ne h with hij | hji
  · exact hjl.not_ge (hiu.trans (binEndpoint_mono hij))
  · exact hil.not_ge (hju.trans (binEndpoint_mono hji))

private def primesThrough (n : ℕ) := (Ioc 0 n).filter Nat.Prime

private theorem bin_mass_error (j : ℕ) :
    let c := Real.log 4 + 6 + Mertens.E₁
    |(∑ p ∈ primeBin j, (p:ℝ)⁻¹) - Real.log 2| ≤
      2*c / ((2:ℝ)^j * Real.log 2) := by
  let lo := binEndpoint j
  let hi := binEndpoint (j+1)
  let c := Real.log 4 + 6 + Mertens.E₁
  have hc : 0 ≤ c := by dsimp [c]; linarith [Mertens.E₁.nonneg, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hl : (2:ℝ) ≤ lo := by exact_mod_cast binEndpoint_two_le j
  have hh : (2:ℝ) ≤ hi := by exact_mod_cast binEndpoint_two_le (j+1)
  have hle : lo ≤ hi := binEndpoint_mono (Nat.le_succ _)
  have heq : primeBin j = primesThrough hi \ primesThrough lo := by
    ext p
    by_cases hp : p.Prime
    · have := hp.pos
      simp [primeBin, primesThrough, hp, hi, lo, and_comm]
      omega
    · simp [primeBin, primesThrough, hp]
  have sub : primesThrough lo ⊆ primesThrough hi := by
    intro p hp
    obtain ⟨h, hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h).1, (mem_Ioc.mp h).2.trans hle⟩, hpr⟩
  have hlo' : 0 < Real.log (lo:ℝ) := Real.log_pos (by linarith)
  have hhi' : Real.log (hi:ℝ) = 2 * Real.log (lo:ℝ) := by
    dsimp only [lo, hi]
    rw [log_binEndpoint, log_binEndpoint, pow_succ]
    ring
  have diff : Real.log (Real.log (hi:ℝ)) - Real.log (Real.log (lo:ℝ)) = Real.log 2 := by
    rw [hhi', Real.log_mul (by norm_num) hlo'.ne']
    ring
  have err (n : ℕ) : Mertens.E₂p n =
      (∑ p ∈ primesThrough n, (p:ℝ)⁻¹) - Real.log (Real.log n) - Mertens.M := by
    simp only [Mertens.E₂p, primesThrough, Nat.floor_natCast, one_div]
  have iden : (∑ p ∈ primeBin j, (p:ℝ)⁻¹) - Real.log 2 = Mertens.E₂p hi - Mertens.E₂p lo := by
    rw [heq, sum_sdiff_eq_sub sub, err, err, ← diff]
    ring
  have eh := Mertens.E₂p.abs_le hh
  have el := Mertens.E₂p.abs_le hl
  have hs : c / Real.log (hi:ℝ) ≤ c / Real.log (lo:ℝ) :=
    div_le_div_of_nonneg_left hc hlo' (by rw [hhi']; linarith)
  change _ ≤ 2*c / ((2:ℝ)^j * Real.log 2)
  rw [iden, ← log_binEndpoint]
  change _ ≤ 2*c / Real.log (lo:ℝ)
  calc
    _ ≤ |Mertens.E₂p hi| + |Mertens.E₂p lo| := abs_sub _ _
    _ ≤ c / Real.log (hi:ℝ) + c / Real.log (lo:ℝ) := add_le_add eh el
    _ ≤ _ := by rw [mul_div_assoc]; linarith only [hs]

/-- Trim a finite positive measure to a target mass with loss at most one atom. -/
private theorem trim_mass {α : Type*} [DecidableEq α] (P : Finset α) (w : α → ℝ)
    (m v : ℝ) (hm : 0 ≤ m) (hv : ∀ x ∈ P, w x ≤ v) :
    ∃ S ⊆ P, (∑ x ∈ S, w x) ≤ m ∧
      min (∑ x ∈ P, w x) (m-v) ≤ ∑ x ∈ S, w x := by
  classical
  let F := P.powerset.filter (fun S => (∑ x ∈ S, w x) ≤ m)
  obtain ⟨S, hS, hmax⟩ := exists_max_image F Finset.card ⟨∅, by simp [F, hm]⟩
  obtain ⟨hsub, hsum⟩ := mem_filter.mp hS
  have hSP := mem_powerset.mp hsub
  refine ⟨S, hSP, hsum, ?_⟩
  by_cases he : S = P
  · subst S
    exact min_le_left _ _
  apply (min_le_right _ _).trans
  by_contra! h
  obtain ⟨p, hpP, hps⟩ := Set.not_subset.mp (show ¬(P:Set α) ⊆ S from
    fun hp => he (Subset.antisymm hSP hp))
  have hnew : insert p S ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hpP hSP), by rw [sum_insert hps]; linarith [hv p hpP]⟩
  have hh := hmax (insert p S) hnew
  simp [card_insert_of_notMem hps] at hh

/-- Disjoint prime blocks of harmonic mass log 2 up to a summable error.
Each block also satisfies the local concentration bound needed to count close divisors. -/
theorem exists_prime_blocks :
    ∃ K : ℝ, 0 < K ∧ ∃ D : ℕ → Finset ℕ,
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∀ j : ℕ, D j ⊆ primeBin j ∧
        Real.log 2 - K/(2:ℝ)^j ≤ ∑ p ∈ D j, (p:ℝ)⁻¹ ∧
        PrimeBlockBounds (D j) (Real.log 2) (8/(2:ℝ)^j) := by
  let c := Real.log 4 + 6 + Mertens.E₁
  let K := 2*c / Real.log 2 + 1
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc : 0 ≤ c := by dsimp [c]; linarith [Mertens.E₁.nonneg, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have hK : 1 ≤ K := by dsimp [K]; linarith [div_nonneg (by positivity : 0 ≤ 2*c) h₂.le]
  have htrim (j : ℕ) := trim_mass (primeBin j) (fun p : ℕ => (p:ℝ)⁻¹) (Real.log 2) ((2:ℝ)^j)⁻¹
    h₂.le (fun p hp => by
      have hl := (mem_Ioc.mp (mem_filter.mp hp).1).1
      have hj : 2^j ≤ binEndpoint j := Nat.lt_two_pow_self.le
      exact inv_anti₀ (by positivity) (by exact_mod_cast hj.trans hl.le))
  choose D hdSub hdHi hdLo using htrim
  refine ⟨K, by linarith, D, fun i j h => (primeBin_disjoint h).mono (hdSub i) (hdSub j), ?_⟩
  intro j
  refine ⟨hdSub j, ?_, ?_⟩
  · apply le_trans _ (hdLo j)
    apply le_min
    · have h := (abs_le.mp (bin_mass_error j)).1
      have heq : 2*c/((2:ℝ)^j * Real.log 2) = (2*c/Real.log 2)/(2:ℝ)^j := by ring
      change -(2*c/((2:ℝ)^j * Real.log 2)) ≤ _ at h
      rw [heq] at h
      have hdiv : (2*c/Real.log 2)/(2:ℝ)^j ≤ K/(2:ℝ)^j := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp [K]
        linarith
      linarith
    · have hdiv := div_le_div_of_nonneg_right hK (by positivity : 0 ≤ (2:ℝ)^j)
      rw [one_div] at hdiv
      linarith
  · have hZ : 1 < (binEndpoint j:ℝ) := by exact_mod_cast binEndpoint_two_le j
    have hb := primeBlockBounds_of_support hZ (P := D j) (m := Real.log 2)
      (fun p hp => ⟨(mem_filter.mp (hdSub j hp)).2, by
        exact_mod_cast (mem_Ioc.mp (mem_filter.mp (hdSub j hp)).1).1.le⟩) (hdHi j)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    rw [log_binEndpoint, h4] at hb
    convert hb using 1
    field_simp [h₂.ne']
    ring

private theorem finite_tail_small (g : ℕ → ℝ) (hg : Summable g) (hn : ∀ j, 0 ≤ g j) :
    ∃ J : ℕ, ∀ S : Finset ℕ, (∀ j ∈ S, J ≤ j) → ∑ j ∈ S, g j ≤ 1/2 := by
  obtain ⟨J, hJ⟩ := ((tendsto_order.mp hg.hasSum.tendsto_sum_nat).1
    ((∑' j, g j) - 1/2) (by linarith)).exists
  refine ⟨J, ?_⟩
  intro S hS
  have hd : Disjoint (range J) S := disjoint_left.mpr
    fun j hj h => (mem_range.mp hj).not_ge (hS j h)
  have hs := hg.sum_le_tsum (range J ∪ S) (fun j _ => hn j)
  rw [sum_union hd] at hs
  linarith

private theorem finite_product_loss (I : Finset ℕ) (g q : ℕ → ℝ)
    (hg : ∀ j ∈ I, 0 ≤ g j ∧ g j ≤ 1) (hq : ∀ j ∈ I, 1 - g j ≤ q j) :
    1 - ∑ j ∈ I, g j ≤ ∏ j ∈ I, q j := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hg' (j : ℕ) (hj : j ∈ I) := hg j (mem_insert_of_mem hj)
    have hq' (j : ℕ) (hj : j ∈ I) := hq j (mem_insert_of_mem hj)
    have hgi := hg i (mem_insert_self _ _)
    have hqi := hq i (mem_insert_self _ _)
    have hs := sum_nonneg fun j hj => (hg' j hj).1
    have hprod := prod_nonneg (fun j hj => (sub_nonneg.mpr (hg' j hj).2).trans (hq' j hj))
    rw [sum_insert hi, prod_insert hi]
    calc
      _ ≤ (1-g i)*(1-∑ j ∈ I, g j) := by nlinarith only [mul_nonneg hgi.1 hs]
      _ ≤ (1-g i)*∏ j ∈ I, q j := mul_le_mul_of_nonneg_left (ih hg' hq') (sub_nonneg.mpr hgi.2)
      _ ≤ _ := mul_le_mul_of_nonneg_right hqi hprod

private theorem bin_subset_mass_loss (D : Finset ℕ) (j b : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hD : D ⊆ primeBin j) (hlo : Real.log 2 - K/(2:ℝ)^j ≤ ∑ p ∈ D, (p:ℝ)⁻¹) :
    let m := Real.log 2
    let F := (b.factorial : ℝ) * ∑ S ∈ D.powersetCard b, ∏ p ∈ S, (p:ℝ)⁻¹
    1 - b*((K+b)/((2:ℝ)^j*m)) ≤ F/m^b := by
  let m := Real.log 2
  have hm : 0 < m := Real.log_pos (by norm_num)
  let e := (K+b)/((2:ℝ)^j*m)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hw (p : ℕ) (hp : p ∈ D) : 0 ≤ (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ ≤ ((2:ℝ)^j)⁻¹ := by
    have hj : 2^j ≤ binEndpoint j := Nat.lt_two_pow_self.le
    have hl := (mem_Ioc.mp (mem_filter.mp (hD hp)).1).1
    exact ⟨by positivity, inv_anti₀ (by positivity) (by exact_mod_cast hj.trans hl.le)⟩
  dsimp only
  change 1 - b*e ≤ _/m^b
  by_cases hb : b = 0
  · subst b
    simp
  by_cases hlarge : 1 ≤ e
  · have hb' : (1:ℝ) ≤ b := by exact_mod_cast Nat.pos_of_ne_zero hb
    have hbe : 1 ≤ (b:ℝ)*e := by nlinarith only [mul_le_mul hb' hlarge zero_le_one (Nat.cast_nonneg b)]
    exact (sub_nonpos.mpr hbe).trans (by positivity)
  have hbase : 0 ≤ m*(1-e) := mul_nonneg hm.le (by linarith)
  have hbudget : m*(1-e) + b*((2:ℝ)^j)⁻¹ ≤ ∑ p ∈ D, (p:ℝ)⁻¹ := by
    apply le_trans _ hlo
    change m*(1-e) + _ ≤ m - K/_
    dsimp only [e]
    field_simp [hm.ne']
    linarith
  have hbound := distinct_block_mass D (fun p : ℕ => (p:ℝ)⁻¹) b (by positivity) hbase hw hbudget
  apply (le_div_iff₀ (pow_pos hm b)).mpr
  apply le_trans _ hbound
  rw [mul_pow, mul_comm (m^b)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hm.le b)
  simpa only [mul_neg, ← sub_eq_add_neg] using one_add_mul_le_pow (a := -e) (by linarith) b

/-- The uniform block product in Ford's lower bound, including the factorials.
Block multiplicities may grow linearly with the block index. -/
theorem exists_profile_prime_blocks :
    ∃ D : ℕ → Finset ℕ, (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      (∀ j, D j ⊆ primeBin j ∧ PrimeBlockBounds (D j) (Real.log 2) (8/(2:ℝ)^j)) ∧
      ∀ M : ℕ, ∃ J : ℕ, ∀ (I : Finset ℕ) (b : ℕ → ℕ),
        (∀ j ∈ I, J ≤ j ∧ b j ≤ M*j) →
        (Real.log 2)^(∑ j ∈ I, b j) / 2 ≤
          ∏ j ∈ I, ((b j).factorial : ℝ) * ∑ S ∈ (D j).powersetCard (b j), ∏ p ∈ S, (p:ℝ)⁻¹ := by
  obtain ⟨K, hK, D, hdis, hD⟩ := exists_prime_blocks
  refine ⟨D, hdis, fun j => ⟨(hD j).1, (hD j).2.2⟩, ?_⟩
  intro M
  let m := Real.log 2
  have hm : 0 < m := Real.log_pos (by norm_num)
  let g (j : ℕ) : ℝ := (M*j:ℕ) * ((K + (M*j:ℕ))/((2:ℝ)^j*m))
  have hg (j : ℕ) : 0 ≤ g j := by dsimp [g]; positivity
  have hhalf : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 hhalf).mul_left ((M:ℝ)*K/m)
  have h₂ := (summable_pow_mul_geometric_of_norm_lt_one 2 hhalf).mul_left ((M:ℝ)^2/m)
  have hsum : Summable g := (h₁.add h₂).congr (fun j => by
    dsimp [g]
    push_cast
    rw [div_pow]
    ring)
  obtain ⟨J, hJ⟩ := finite_tail_small g hsum hg
  refine ⟨J, ?_⟩
  intro I b hb
  let F (j : ℕ) := ((b j).factorial : ℝ) * ∑ S ∈ (D j).powersetCard (b j), ∏ p ∈ S, (p:ℝ)⁻¹
  have htotal := hJ I (fun j hj => (hb j hj).1)
  have hlocal (j : ℕ) (hj : j ∈ I) : 1-g j ≤ F j / m^(b j) := by
    apply le_trans _ (bin_subset_mass_loss (D j) j (b j) K hK.le (hD j).1 (hD j).2.1)
    have hjb : (b j:ℝ) ≤ (M*j:ℕ) := by exact_mod_cast (hb j hj).2
    apply sub_le_sub_left
    dsimp only [g]
    exact mul_le_mul hjb (div_le_div_of_nonneg_right (add_le_add_right hjb K) (by positivity))
      (by positivity) (Nat.cast_nonneg _)
  have hprod := finite_product_loss I g (fun j => F j / m^(b j))
    (fun j hj => ⟨hg j, by linarith [single_le_sum (fun i _ => hg i) hj]⟩) hlocal
  rw [prod_div_distrib, prod_pow_eq_pow_sum] at hprod
  have hl : 1/2 ≤ (∏ j ∈ I, F j) / m^(∑ j ∈ I, b j) := by linarith
  have hh := (le_div_iff₀ (pow_pos hm _)).mp hl
  change m^(∑ j ∈ I, b j)/2 ≤ ∏ j ∈ I, F j
  linarith

end Conjectures.Goldbach.Ford
