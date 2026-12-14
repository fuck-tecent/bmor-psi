import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part1Base

open Filter Finset NumberField SieveBalance
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
namespace IdealCount

-- The exact statement of Conjectures.Erdos.Ea14DegreeOneCount.
def DegreeInput : Prop := (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] [NumberField K] (X : ℝ), 3 ≤ X →
    let d := (Module.finrank ℚ K : ℝ)
    let D := Real.log |(NumberField.discr K : ℝ)|
    let S : Finset (Ideal (NumberField.RingOfIntegers K)) :=
      (Ring.HasFiniteQuotients.finite_absNorm_le ⌊X⌋₊).toFinset
    let P := S.filter (fun I => I ≠ ⊥ ∧ I.IsPrime)
    let N := (P.filter (fun I => I.absNorm.Prime)).card
    |(N : ℝ) - ∫ t in (2 : ℝ)..X, (Real.log t)⁻¹| ≤
      C * Real.sqrt X * (D + d * Real.log (2*X)))

-- Split by norm and identify each fibre with the places of residue degree one.
-- The place correspondence also occurs in Conjectures.Erdos.Ea14IdealPsi.
theorem by_prime_norm (F : NF) (m : ℕ) :
    let S : Finset (Ideal (NumberField.RingOfIntegers F.K)) :=
      (Ring.HasFiniteQuotients.finite_absNorm_le m).toFinset
    let P := S.filter (fun I => I ≠ ⊥ ∧ I.IsPrime)
    let U := P.filter (fun I => I.absNorm.Prime)
    cnt (ones F) m = (U.card : ℝ) := by
  intro S P U
  have memU (I : Ideal (NumberField.RingOfIntegers F.K)) :
      I ∈ U ↔ I.absNorm ≤ m ∧ I ≠ ⊥ ∧ I.IsPrime ∧ I.absNorm.Prime := by
    simp only [U, P, S, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_assoc]
  let T := (Icc 2 m).filter Nat.Prime
  have hmaps : ∀ I ∈ U, I.absNorm ∈ T := by
    intro I hI
    obtain ⟨h, _, _, hp⟩ := (memU I).mp hI
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, h⟩, hp⟩
  have hcount : (U.card : ℝ) = ∑ _I ∈ U, (1 : ℝ) := by simp
  rw [hcount, ← sum_fiberwise_of_maps_to
    (g := fun I : Ideal (NumberField.RingOfIntegers F.K) => I.absNorm) hmaps]
  unfold cnt ones
  rw [← sum_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hle, hprime⟩ := mem_filter.mp hp
  have hcard : (((pPlaces F.K p).filter (fun v => v.f = 1)).card : ℝ) =
      ∑ _v ∈ (pPlaces F.K p).filter (fun v => v.f = 1), (1 : ℝ) := by simp
  rw [hcard]
  refine sum_nbij (fun v => v.asIdeal) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    obtain ⟨hv, hf⟩ := mem_filter.mp hv
    have hn : v.asIdeal.absNorm = p := by rw [v.absNorm_eq, mem_pPlaces.mp hv, hf, pow_one]
    refine mem_filter.mpr ⟨(memU _).mpr ⟨?_, v.ne_bot, v.isPrime, ?_⟩, hn⟩
    · rw [hn]
      exact (mem_Icc.mp hle).2
    · rwa [hn]
  · intro v _ w _ h
    exact IsDedekindDomain.HeightOneSpectrum.ext h
  · intro I hI
    obtain ⟨hi, hn⟩ := mem_filter.mp (mem_coe.mp hI)
    obtain ⟨_, hne, hpr, _⟩ := (memU I).mp hi
    let v : FinPlace F.K := ⟨I, hpr, hne⟩
    have hn' : v.resPrime.val ^ v.f = p := v.absNorm_eq.symm.trans hn
    have hd : v.resPrime.val ∣ p := hn' ▸ dvd_pow_self _ v.f_pos.ne'
    have hr := (Nat.prime_dvd_prime_iff_eq v.resPrime.property hprime).mp hd
    rw [hr] at hn'
    have hf : v.f = 1 := Nat.pow_right_injective hprime.two_le (hn'.trans (pow_one p).symm)
    exact ⟨v, mem_coe.mpr (mem_filter.mpr ⟨mem_pPlaces.mpr hr, hf⟩), rfl⟩

theorem count_degree_one (input : DegreeInput) (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ F : NF,
      |cnt (ones F) ⌊X⌋₊ - li X| ≤ C * X^e * X^((1:ℝ)/2) * wt F := by
  obtain ⟨C, hc, bound⟩ := input
  refine ⟨C * (1 + 1 / e), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ)] with X hX
  intro F
  have hp : 0 < X := by linarith
  have h1 := Real.one_le_rpow (show 1 ≤ X by linarith) he.le
  have hl : Real.log (2 * X) ≤ (1 + 1 / e) * X^e := by
    rw [Real.log_mul (by norm_num) hp.ne', add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    exact add_le_add ((Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans
      (by linarith)) (Real.log_le_rpow_div hp.le he)
  have ht : 1 ≤ (1 + 1 / e) * X^e :=
    one_le_mul_of_one_le_of_one_le (by simp [he.le]) h1
  have hw : height F + deg F * Real.log (2 * X) ≤ (1 + 1 / e) * X^e * wt F := by
    have hh := le_mul_of_one_le_right (hnn F) ht
    have hd := mul_le_mul_of_nonneg_left hl (dnn F)
    unfold wt
    linarith
  rw [by_prime_norm, li, ← Real.sqrt_eq_rpow]
  simp only [one_div]
  refine (bound F.K X hX).trans ?_
  change C * Real.sqrt X * (height F + deg F * Real.log (2 * X)) ≤ _
  exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C * Real.sqrt X)).trans_eq
    (by ring)

end IdealCount
end
