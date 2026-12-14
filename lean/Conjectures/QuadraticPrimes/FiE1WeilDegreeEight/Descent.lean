import Conjectures.QuadraticPrimes.FiE1WeilDegreeEight.Trace
import Conjectures.QuadraticPrimes.FiE1WeilDegreeEight.CRT
namespace FiWeil
noncomputable section
open Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
open Polynomial Finset
open scoped Classical IntermediateField

lemma descent {q : ℕ} [Fact q.Prime] (hq : q.Prime)
    (χ : DirichletCharacter ℂ q) (f : (ZMod q)[X])
    (hm : f.Monic) (hs : Squarefree f) (hd : 0 < f.natDegree)
    (ha : ∃ a, a ≠ 0 ∧ χ a ≠ 1)
    (D : ℕ) (hD : 0 < D)
    (hb : ∃ k₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ k₀,
      ‖traceSum (2*(D*k)) χ f‖ ≤ C * (q : ℝ) ^ (D*k)) :
    ‖∑ x : ZMod q, χ (f.eval x)‖ ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt q := by
  let L := qLpoly χ f
  let αs := L.roots.map (·⁻¹)
  let βs := αs.map (fun a => a ^ D)
  have hz := vanish_all χ hm hs hd ha
  have he (k : ℕ) (hk : 1 ≤ k) :
      traceSum k χ f = -(αs.map (fun a => a ^ k)).sum := by
    rw [traceSum_pow hq hk χ f hd hz]
    dsimp [αs]
    rw [Multiset.map_map]
    rfl
  obtain ⟨k₀,C,hC,hb⟩ := hb
  have hqR : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hr : ∀ b ∈ βs, ‖b‖ ≤ Real.sqrt ((q:ℝ)^D) := by
    apply ray_limit_norm_le_sqrt βs (by positivity : 0 < (q:ℝ)^D)
    refine ⟨max k₀ 1,C,hC,fun k hk => ?_⟩
    have hh := hb k (by omega)
    have hdk : 1 ≤ D*k := Nat.mul_pos hD (by omega)
    rw [he _ (by omega), norm_neg] at hh
    have heq : βs.map (fun b => b ^ (2*k)) = αs.map (fun a => a ^ (2*(D*k))) := by
      unfold βs
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro a _
      simp only [Function.comp_apply, ← pow_mul, mul_left_comm D 2 k]
    rw [heq, ← pow_mul]
    exact hh
  have hroot (a : ℂ) (h : a ∈ αs) : ‖a‖ ≤ Real.sqrt q := by
    have hh := hr (a^D) (Multiset.mem_map.mpr ⟨a,h,rfl⟩)
    have heq : Real.sqrt ((q:ℝ)^D) = (Real.sqrt q)^D := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      rw [← pow_mul, mul_comm D, pow_mul, Real.sq_sqrt hqR.le]
    rw [norm_pow, heq] at hh
    exact le_of_pow_le_pow_left₀ hD.ne' (Real.sqrt_nonneg _) hh
  rw [← sum_one hq, he 1 le_rfl, norm_neg]
  simp only [pow_one, Multiset.map_id']
  refine (multiset_norm_sum_le_card_mul αs (Real.sqrt_nonneg _) hroot).trans ?_
  have hcard : αs.card ≤ f.natDegree - 1 := by
    rw [Multiset.card_map]
    exact (Polynomial.card_roots' L).trans (natDegree_qLpoly_lt χ f hd)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hcast : (αs.card : ℝ) ≤ ((f.natDegree - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  rwa [Nat.cast_sub hd, Nat.cast_one] at hcast
end
end FiWeil
