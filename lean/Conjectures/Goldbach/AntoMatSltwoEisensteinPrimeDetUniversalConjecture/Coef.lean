import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Local

/-!
# A fixed progression on the major arcs

Restricting the prime sums to a prescribed invertible residue class
amounts to translating by the characters of that quotient. At the
origin the translated sum of Ramanujan coefficients is positive.
-/
open NumberField CMGold Finset
open scoped Classical
noncomputable section
namespace SLEis
open Local

def coeff (m : ℕ) (A : O) (r : Fr K) :=
  ∑ s ∈ tors K m, ram (r+s) * wave s (-A)

def density (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, (p:ℝ)^2 / qTotient (p:O)

lemma density_pos (m : ℕ) : 0 < density m := by
  apply prod_pos
  intro p hp
  have h := (Nat.prime_of_mem_primeFactors hp).pos
  have h' := qTotient_pos (show (p:O) ≠ 0 by exact_mod_cast h.ne')
  positivity

lemma coeff_prime {p : ℕ} (hp : p.Prime) {A : O} (ha : IsUnit (qModMk (p:O) A)) :
    coeff p A 0 = ((p:ℂ)^2 / qTotient (p:O)) := by
  have h₀ : (p:O) ≠ 0 := by exact_mod_cast hp.ne_zero
  let _ := fintypeQMod h₀
  obtain ⟨u,hu⟩ := ha
  have he (r : Fr K) (hr : r ∈ tors K p) :
      ram (0+r) * wave r (-A) =
      (∑ v : (Res p)ˣ, liftWave r p v * star (liftWave r p u.val)) / qTotient (p:O) := by
    rw [zero_add,ram_at_p hp r hr,div_mul_eq_mul_div,card_qMod_units_eq_qTotient h₀,
      wave_neg,hu,liftWave_mk ((mem_tors hp.pos).mp hr),sum_mul]
  unfold coeff
  rw [sum_congr rfl he,← sum_div,sum_comm,sum_eq_single_of_mem u (mem_univ _)]
  · rw [ortho hp.pos,ite_eq_left rfl]
  · intro w _ hw
    rw [ortho hp.pos,ite_eq_right (show w.val ≠ u.val from fun h => hw (Units.ext h))]

lemma coeff_prod {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p)
    {A : O} (ha : ∀ p ∈ S, IsUnit (qModMk (p:O) A)) :
    coeff (∏ p ∈ S, p) A 0 = ∏ p ∈ S, ((p:ℂ)^2 / qTotient (p:O)) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : tors K 1 = {0} := by ext;rw [mem_tors one_pos,one_smul,mem_singleton]
    simp [coeff,h,ram_zero,wave_zero_left]
  | @insert p S h ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hpS : ∀ q ∈ S, Nat.Prime q := fun q hq => hp _ (mem_insert_of_mem hq)
    have hs : 0 < ∏ q ∈ S, q := prod_pos (fun q hq => (hpS q hq).pos)
    have hc : p.Coprime (∏ q ∈ S, q) :=
      Nat.coprime_prod_right_iff.mpr (fun q hq =>
        (Nat.coprime_primes hp' (hpS _ hq)).mpr (by rintro rfl;exact h hq))
    rw [prod_insert h,prod_insert h,← coeff_prime hp' (ha p (mem_insert_self _ _)),
      ← ih hpS (fun q hq => ha q (mem_insert_of_mem hq))]
    unfold coeff
    rw [tors_coprime hp'.pos hs hc,sum_mul_sum]
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro s hs'
    rw [zero_add,zero_add,zero_add,ram_mul_tors hp'.pos hs hc _ _ hr hs',wave_add_left]
    ring

lemma coeff_origin {m : ℕ} (hm : 0 < m) {A : O} (ha : IsUnit (qModMk (m:O) A)) :
    coeff m A 0 = (density m : ℂ) := by
  have hp (p : ℕ) (hp : p ∈ m.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have hc (p : ℕ) (h : p ∈ m.primeFactors) : IsUnit (qModMk (p:O) A) := by
    rw [isUnit_qModMk_iff] at *
    exact ha.of_isCoprime_of_dvd_right (map_dvd (Nat.castRingHom O) (Nat.dvd_of_mem_primeFactors h))
  have hd := Nat.prod_primeFactors_dvd m
  have hpos := Nat.pos_of_dvd_of_pos hd hm
  unfold density
  rw [Complex.ofReal_prod]
  simp only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [← coeff_prod hp hc]
  unfold coeff
  symm
  refine sum_subset (fun t ht => (mem_tors_iff_dvd hm).mpr
    (((mem_tors_iff_dvd hpos).mp ht).trans hd)) ?_
  intro t ht hn
  rw [zero_add]
  by_cases hb : ram t = 0
  · rw [hb,zero_mul]
  exfalso
  apply hn
  apply (mem_tors_iff_dvd hpos).mpr
  have h₁ := (mem_tors_iff_dvd hm).mp ht
  have h₂ := ram_sqfree (Nat.pos_of_dvd_of_pos h₁ hm) hb
  have h₃ : (addOrderOf t).primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono h₁ hm.ne'
  exact (Nat.prod_primeFactors_of_squarefree h₂) ▸
    prod_dvd_prod_of_subset _ _ id h₃

end SLEis
end
