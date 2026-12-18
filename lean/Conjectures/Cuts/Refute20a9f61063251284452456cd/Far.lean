import Conjectures.Cuts.Refute20a9f61063251284452456cd.FarPrefix
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Twist

open Filter Finset Real Shift18
noncomputable section
namespace Shift20

private lemma phaseRe (x y t : ℝ) (z : ℂ) :
    (e (x*t) * star (z * e (y*t))).re = (z * e ((y-x)*t)).re := by
  have he : e ((y-x)*t) = e (y*t) * star (e (x*t)) := by
    simp only [e,Complex.star_def,← Complex.exp_conj,← Complex.exp_add,
      map_mul,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    congr 1
    ring
  rw [← Complex.conj_re (e _ * _),← Complex.star_def,star_mul,star_star,he]
  rw [mul_assoc]

private lemma allPrimes : ∀ᶠ K : ℕ in atTop,
    3*log (log K)/4 ≤ ∑ p ∈ Icc 2 K, if p.Prime then 1/(p:ℝ) else 0 := by
  obtain ⟨M,_,C,hC,_,h⟩ := Shift20.MertensBounds
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 3,ht.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop (4*(C-M))] with K hK hl hh
  change 1 ≤ log K at hl
  change 4*(C-M) ≤ log (log K) at hh
  have h' := (abs_le.mp (h K hK).2.1).1
  rw [← sum_filter]
  refine le_trans (b := -(C / log K) + (log (log K) + M)) (by linarith [div_le_self hC.le hl]) ?_
  convert le_sub_iff_add_le.mp h' using 1
  congr 2

private lemma remove_bad {q K : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (d τ : ℝ) :
    (∑ p ∈ Icc 2 K, if p.Prime then 1/(p:ℝ) else 0) -
      ((∑ p ∈ Icc 2 K, if p.Prime then (χ (p:ZMod q) * e ((τ-d)*log p)).re/(p:ℝ) else 0)
        + ∑ p ∈ q.primeFactors, 1/(p:ℝ)) ≤
    ∑ p ∈ Icc 2 K, if p.Prime ∧ ¬p ∣ q then
      (1 - (e (d*log p) * star (χ (p:ZMod q) * e (τ*log p))).re)/(p:ℝ) else 0 := by
  have h : (∑ p ∈ Icc 2 K, if p ∈ q.primeFactors then 1/(p:ℝ) else 0)
      ≤ ∑ p ∈ q.primeFactors, 1/(p:ℝ) := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
      (fun p _ _ => by positivity)
  refine (sub_le_sub_left (add_le_add_right h _) _).trans ?_
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro p _
  rw [phaseRe]
  by_cases hp : p.Prime
  · by_cases hd : p ∣ q
    · have hz : χ (p:ZMod q) = 0 := by
        exact MulChar.map_nonunit _ (fun hu =>
          hp.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime p q).mp hu) hd)
      simp [hp,hd,NeZero.ne q,hz]
    simp [hp,hd,sub_div]
  simp [hp]

def Far (K : ℕ) (t : ℝ) (x : Fin (K+1) → ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ),
    q ≤ K → χ.IsPrimitive → |τ-t| ≤ 10*(K:ℝ) →
    log (log K)/2 ≤ ∑ p ∈ Icc 2 K, if p.Prime ∧ ¬p ∣ q then
      (1 - (e (if h : p < K+1 then 2*π*x ⟨p,h⟩ else 0) *
        star (χ (p:ZMod q) * e (τ*log p))).re)/(p:ℝ) else 0

theorem far_moved : ∀ᶠ K : ℕ in atTop,
    ∀ t d : ℝ, 11*(K:ℝ) ≤ d-t → d-t ≤ 12*(K:ℝ) → Far K t (translation K d) := by
  filter_upwards [prime_corr,allPrimes,eventually_ge_atTop 1] with K hb hm hk
  intro t d hd he q hq χ τ hqk hχ ht
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  have hp : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hh : |τ-d| = d-τ := by rw [abs_of_nonpos (by linarith : τ-d ≤ 0)]; ring
  have ha := hb q χ (τ-d) hqk hχ (by rw [hh]; linarith) (by rw [hh]; nlinarith)
  refine le_trans ?_ ((remove_bad (K:=K) χ d τ).trans ?_)
  · unfold e
    linarith only [ha,hm]
  refine le_of_eq (sum_congr rfl fun p hpk => ?_)
  have hi := Nat.lt_succ_of_le (mem_Icc.mp hpk).2
  have eq : 2*π*translation K d ⟨p,hi⟩ = d*log p := by
    unfold translation
    exact mul_div_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0)
  rw [dite_eq_left hi,eq]

end Shift20
