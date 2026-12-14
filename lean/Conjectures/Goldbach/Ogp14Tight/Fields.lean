import Mathlib
import Conjectures.Goldbach.Ogp14Artin
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M02

open scoped Classical
open Filter Topology Finset FiniteLevel SieveBalance SieveIndex IdealCount Artin
open OAI.NumberTheory.Transcendence Arith Local
open Artin.DivisionAux
noncomputable section
namespace Tight

open Cutoff
-- General modulus version of the discriminant calculation in Ogp14Artin.Part9Fields.
theorem discBound (r : ℕ) (B : Finset ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ), 0 < m → ∀ (S : Space),
      Nat.card S.ρ.range ≤ m ^ (2*r+4) →
      (∀ p : Nat.Primes, p.val ∉ B ∪ m.primeFactors → UnramifiedAt p (fun σ => S.ρ σ = 1)) →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K], S.ρ.ker ≤ GK K →
        wt (nf K) ≤ C * (1 + Real.log (m)) * deg (nf K) := by
  let b := modN (B.filter Nat.Prime)
  have hb : 0 < b := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  let k := 2*r+4
  refine ⟨3 + Real.log b + k, ?_, ?_⟩
  · have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b from hb)
    linarith [Real.log_nonneg hb', Nat.cast_nonneg (α := ℝ) k]
  intro m hm S hsize hu K hK hsub
  obtain ⟨L,hL,hker⟩ := exists_GK_eq S.ρ.ker (S.lc {1})
  have : IsGalois ℚ L := (normal_GK_iff L).mp (by rw [hker]; infer_instance)
  have hn : Module.finrank ℚ L ≤ m ^ k := by
    rw [← index_GK, hker, Subgroup.index_ker]
    exact hsize
  have hs (q : ℕ) (hq : q.Prime) (hd : (q : ℤ) ∣ NumberField.discr L) :
      q ∣ b * m := by
    have : Fact q.Prime := ⟨hq⟩
    have hmem : q ∈ B ∪ m.primeFactors := by
      by_contra hbad
      apply (Local.not_dvd_discr_iff q L).mpr _ hd
      intro ι s hin
      rw [Local.mem_localGal, hker, MonoidHom.mem_ker]
      exact hu ⟨q,hq⟩ hbad ι s hin
    rcases Finset.mem_union.mp hmem with h|h
    · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => i)
        (Finset.mem_filter.mpr ⟨h,hq⟩)) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors h) _
  have hKL : K ≤ L := (GK_le_iff L K).mp (hker.le.trans hsub)
  let := incAlg hKL
  apply DiscProof.weight (nf K) b (m) k hb hm
  apply DiscProof.descend K L
  exact (DiscProof.upper L _ (Nat.mul_pos hb hm) hs).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hn) _)


def total (a : ℕ → ℝ) (X : ℝ) := ∑ p ∈ primesTo ⌊X⌋₊, a p

lemma prime_sum (F : NF) (X : ℝ) : total (ones F) X = cnt (ones F) ⌊X⌋₊ := by
  unfold total primesTo cnt
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : p.Prime <;> simp [ones,h]

lemma factors (n : ℕ) (hn : 0 < n) :
    (n.primeFactors.card : ℝ) ≤ 1 / Real.log 2 * Real.log (n:ℝ) := by
  have h := Artin.cardinal_log n.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)
  have h1 : 0 < (modN n.primeFactors : ℝ) := by
    exact_mod_cast (show 0 < modN n.primeFactors from
      prod_pos fun i hi => (Nat.prime_of_mem_primeFactors hi).pos)
  exact h.trans (mul_le_mul_of_nonneg_left (Real.log_le_log h1
    (Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)))) (by positivity))

lemma fieldSum {n r : ℕ} (hn : 0 < n) (S : Space) (o : OrbitFields S)
    (hs : S.size = (n:ℝ)^r * (n:ℝ)^2) (B : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ p : ℕ, p.Prime → |a p| ≤ 3*(n:ℝ)^2)
    (hf : ∀ p : Nat.Primes, p.val ∉ B ∪ n.primeFactors →
      (n:ℝ)^r * a p.val = ∑ i, ones (nf (o.K i)) p.val)
    (C : ℝ) (hc : 1 ≤ C)
    (hd : ∀ i, wt (nf (o.K i)) ≤ C * (1 + Real.log n) * deg (nf (o.K i)))
    (X A : ℝ) (hA : 1 ≤ A)
    (hu : ∀ F : NF, |cnt (ones F) ⌊X⌋₊ - li X| ≤ A * wt F) :
    |total a X - ((o.n:ℝ)/(n:ℝ)^r)*li X| ≤
      A * (4 * (B.card + 1 / Real.log 2) + C) * (1 + Real.log n) * (n:ℝ)^2 := by
  let b := fun p => ∑ i, ones (nf (o.K i)) p
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hA' : 0 < A := by linarith
  have m := o.size.trans hs
  have hbad : ((B ∪ n.primeFactors).card : ℝ) ≤
      (B.card + 1 / Real.log 2) * (1 + Real.log n) := by
    refine (Nat.cast_le.mpr (card_union_le ..)).trans ?_
    rw [Nat.cast_add]
    nlinarith [factors n hn,show 0 ≤ 1 / Real.log 2 by positivity,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) B.card) hlog]
  have diff : |(n:ℝ)^r * total a X - total b X| ≤
      (B.card + 1 / Real.log 2) * (1 + Real.log n) * (4 * S.size) := by
    unfold total
    rw [mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    let T := primesTo ⌊X⌋₊ ∩ (B ∪ n.primeFactors)
    rw [← sum_subset (show T ⊆ primesTo ⌊X⌋₊ from inter_subset_left) (by
      intro p hp ht
      rw [hf ⟨p,(mem_filter.mp hp).2⟩ (fun h => ht (mem_inter.mpr ⟨hp,h⟩))]
      exact abs_eq_zero.mpr (sub_self _))]
    have hsize : 0 ≤ S.size := by rw [hs]; positivity
    refine le_trans (b := ∑ _p ∈ T, 4 * S.size) (sum_le_sum ?_) ?_
    · intro p hp
      have hb : |b p| ≤ S.size := (abs_sum_le_sum_abs ..).trans
        ((sum_le_sum fun i _ => ones_le _ _).trans_eq o.size)
      have hh := mul_le_mul_of_nonneg_left (ha p (mem_filter.mp (mem_inter.mp hp).1).2)
        (by positivity : 0 ≤ (n:ℝ)^r)
      refine (abs_sub ..).trans ?_
      rw [abs_mul,abs_of_pos (pow_pos hpos _)]
      linarith only [hh,hb,hs,hsize]
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
        (card_le_card inter_subset_right)).trans hbad) (by positivity)
  have good : |total b X - o.n * li X| ≤ A * (C * (1 + Real.log n)) * S.size := by
    have e : total b X - o.n * li X =
        ∑ i, (cnt (ones (nf (o.K i))) ⌊X⌋₊ - li X) := by
      simp only [← prime_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold total b
      rw [sum_comm]
    rw [e,← o.size,mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => (hu _).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd i) hA'.le
  apply le_of_mul_le_mul_left _ (pow_pos hpos r)
  rw [← abs_of_pos (pow_pos hpos r),← abs_mul,abs_of_pos (pow_pos hpos r),mul_sub,
    ← mul_assoc _ (_ / _),mul_div_cancel₀ _ (pow_pos hpos r).ne']
  refine (abs_sub_le _ (total b X) _).trans ((add_le_add diff good).trans ?_)
  rw [hs]
  have h := le_mul_of_one_le_left (show 0 ≤ (B.card + 1 / Real.log 2) *
    (1 + Real.log n) * (4 * ((n:ℝ)^r * (n:ℝ)^2)) by positivity) hA
  linarith only [h]
