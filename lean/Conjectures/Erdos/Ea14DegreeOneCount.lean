import Conjectures.Erdos.Ea14IdealPsi
import Conjectures.Erdos.Ea14HigherNorms
import Conjectures.Erdos.Ea14PrimePartialSum

open Finset NumberField Ideal Module
open scoped NumberField Classical

namespace EAOne
noncomputable section
variable {K : Type} [Field K] [NumberField K]

lemma disc_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K:ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)

lemma fibre_bound {p : ℕ} (hp : 2 ≤ p) (U : Finset (Ideal (𝓞 K)))
    (hU : ∀ P ∈ U, P ≠ ⊥ ∧ P.IsPrime ∧ (p : 𝓞 K) ∈ P ∧ p ≤ P.absNorm) :
    U.card ≤ finrank ℚ K := by
  have hdiv : (∏ P ∈ U, P) ∣ Ideal.span {(p:𝓞 K)} := by
    apply Finset.prod_primes_dvd
    · intro P hP
      exact (Ideal.prime_iff_isPrime (hU P hP).1).mpr (hU P hP).2.1
    · intro P hP
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact (hU P hP).2.2.1
  have hd := map_dvd Ideal.absNorm hdiv
  rw [map_prod,Ideal.absNorm_span_natCast,RingOfIntegers.rank] at hd
  have ht : p^U.card ≤ p^finrank ℚ K := by
    refine le_trans ?_ (Nat.le_of_dvd (pow_pos (by omega) _) hd)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun P hP => (hU P hP).2.2.2
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < p)).mp ht


def pool (K : Type) [Field K] [NumberField K] (m : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_le m).toFinset.filter (fun I => I ≠ ⊥ ∧ I.IsPrime)

def one (K : Type) [Field K] [NumberField K] (m : ℕ) :=
  (pool K m).filter (fun I => I.absNorm.Prime)

def bucket (K : Type) [Field K] [NumberField K] (m : ℕ) :=
  (one K m).filter (fun I => I.absNorm = m)

def a (K : Type) [Field K] [NumberField K] (m : ℕ) : ℝ := (bucket K m).card

lemma mem_one {P : Ideal (𝓞 K)} {m : ℕ} : P ∈ one K m ↔
    P.absNorm ≤ m ∧ P ≠ ⊥ ∧ P.IsPrime ∧ P.absNorm.Prime := by
  simp only [one,pool,mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,and_assoc]

lemma bucket_le (K : Type) [Field K] [NumberField K] (m : ℕ) :
    0 ≤ a K m ∧ a K m ≤ (finrank ℚ K:ℝ) := by
  unfold a
  refine ⟨by positivity,Nat.cast_le.mpr ?_⟩
  by_cases h : (bucket K m).Nonempty
  · obtain ⟨P,hP⟩ := h
    obtain ⟨h1,h2⟩ := mem_filter.mp hP
    have hp := (mem_one.mp h1).2.2.2
    rw [h2] at hp
    apply fibre_bound hp.two_le
    intro I hi
    obtain ⟨hI,hN⟩ := mem_filter.mp hi
    obtain ⟨_,hn,hpr,_⟩ := mem_one.mp hI
    exact ⟨hn,hpr,by rw [← hN]; exact I.absNorm_mem,hN.ge⟩
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

lemma by_norm (K : Type) [Field K] [NumberField K] (m : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 2 m, a K n * f n = ∑ P ∈ one K m, f P.absNorm := by
  have hm : ∀ P ∈ one K m, P.absNorm ∈ Icc 2 m := by
    intro P hP
    obtain ⟨h1,_,_,hp⟩ := mem_one.mp hP
    exact mem_Icc.mpr ⟨hp.two_le,h1⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g:=fun P : Ideal (𝓞 K) => P.absNorm) hm]
  apply sum_congr rfl
  intro n hn
  have hb : (one K m).filter (fun P => P.absNorm = n) = bucket K n := by
    ext I
    simp only [bucket,mem_filter,mem_one]
    have he := (mem_Icc.mp hn).2
    grind
  rw [hb]
  calc
    _ = ∑ _P ∈ bucket K n, f n := by rw [sum_const,nsmul_eq_mul,a]
    _ = _ := by
      apply sum_congr rfl
      intro P hp
      rw [(mem_filter.mp hp).2]

lemma sum_one (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∑ n ∈ Icc 2 m, a K n = ((one K m).card:ℝ) := by
  simpa using by_norm K m (fun _ => 1)

lemma sum_log (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∑ n ∈ Icc 2 m, a K n * Real.log (n:ℝ) =
      ∑ P ∈ pool K m, if P.absNorm.Prime then Real.log (P.absNorm:ℝ) else 0 := by
  rw [← sum_filter]
  exact by_norm K m (fun n => Real.log (n:ℝ))

lemma absorb {S L D d u v x c h : ℝ} (hs : 0 ≤ S) (hl : 1 ≤ L) (hd : 0 ≤ d)
    (hD : 0 ≤ D) (_hu : 0 < c) (hv : 0 < h)
    (h1 : |u-x| ≤ c*S*(L*D+d*L^2)) (h2 : 0 ≤ u-v ∧ u-v ≤ h*d*S*L) :
    |v-x| ≤ S*(L*((c+h+1)*D) + (c+h+1)*d*L^2) := by
  have hl0 : 0 ≤ L := by linarith
  have a1 : 0 ≤ S*L*D := by positivity
  have a2 : 0 ≤ S*h*L*D := by positivity
  have a3 : 0 ≤ S*d*L^2 := by positivity
  have a4 : 0 ≤ h*d*S*L := by positivity
  have a5 := mul_nonneg a4 (sub_nonneg.mpr hl)
  rw [abs_le] at h1 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,a1,a2,a3,a4,a5]

set_option maxHeartbeats 1400000 in
theorem from_psi (psi : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] [NumberField K] (X : ℝ), 3 ≤ X →
    let d := (Module.finrank ℚ K : ℝ)
    let D := Real.log |(NumberField.discr K : ℝ)|
    let S : Finset (Ideal (NumberField.RingOfIntegers K)) :=
      (Ring.HasFiniteQuotients.finite_absNorm_le ⌊X⌋₊).toFinset
    let P := S.filter (fun I => I ≠ ⊥ ∧ I.IsPrime)
    let ψ := ∑ I ∈ P, ∑ j ∈ Finset.Icc 1 ⌊X⌋₊,
      if I.absNorm ^ j ≤ ⌊X⌋₊ then Real.log (I.absNorm : ℝ) else 0
    |ψ - X| ≤ C * Real.sqrt X * (Real.log (2*X) * D + d * Real.log (2*X)^2))) :
    (by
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
      C * Real.sqrt X * (D + d * Real.log (2*X))) := by
  classical
  obtain ⟨c,hc,hpsi⟩ := psi
  obtain ⟨h,hh,high⟩ := Conjectures.Erdos.Ea14HigherNorms
  obtain ⟨C,hC,partialSum⟩ := Conjectures.Erdos.Ea14PrimePartialSum
  let B := c+h+1
  have hB : 1 ≤ B := by unfold B; linarith
  refine ⟨C*B,mul_pos hC (by linarith),?_⟩
  intro K _ _ X hx
  let D := Real.log |(discr K:ℝ)|
  let d := (finrank ℚ K:ℝ)
  have hd : 1 ≤ d := by
    change (1:ℝ) ≤ (finrank ℚ K:ℝ)
    exact_mod_cast (show 1 ≤ finrank ℚ K from finrank_pos)
  have hD : 0 ≤ D := disc_nonneg K
  have ha (n : ℕ) : 0 ≤ a K n ∧ a K n ≤ B*d :=
    ⟨(bucket_le K n).1,(bucket_le K n).2.trans (le_mul_of_one_le_left (by linarith : 0 ≤ d) hB)⟩
  have hw := partialSum (a K) (B*d) (B*D) (one_le_mul_of_one_le_of_one_le hB hd)
    (mul_nonneg (by linarith) hD) ha
  have err (x : ℝ) (hX : 3 ≤ x) :
      |(∑ n ∈ Icc 2 ⌊x⌋₊, a K n * Real.log (n:ℝ)) - x| ≤
        Real.sqrt x * (Real.log (2*x)*(B*D) + B*d*Real.log (2*x)^2) := by
    rw [sum_log]
    have hl : 1 ≤ Real.log (2*x) := (Real.le_log_iff_exp_le (by linarith)).mpr
      (by linarith [Real.exp_one_lt_d9])
    exact absorb (Real.sqrt_nonneg x) hl (show 0 ≤ d by linarith) hD hc hh (hpsi K x hX) (high K x hX)
  have hf := hw err X hx
  rw [sum_one] at hf
  refine le_trans hf ?_
  change C*Real.sqrt X*(B*D+B*d*Real.log (2*X)) ≤ C*B*Real.sqrt X*(D+d*Real.log (2*X))
  exact le_of_eq (by ring)

end
end EAOne

theorem Conjectures.Erdos.Ea14DegreeOneCount : (by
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
      C * Real.sqrt X * (D + d * Real.log (2*X))) := by
  exact EAOne.from_psi Conjectures.Erdos.Ea14IdealPsi
