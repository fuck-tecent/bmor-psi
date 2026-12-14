import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftAverage
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SieveMoment
import Mathlib
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SievePair
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.HarmonicSquarefree

/- ShiftLocalSquare -/
section

/-! #2753, `selberg.md` §5, equation (6): the square expansion `PairExpand`.

Given `a p ^ 2 = α p + β p * a p` on `P`, the product of the subset sums
`∑_{T ⊆ P} U T ∏_{p ∈ T} a p` and `∑_{T ⊆ P} V T ∏_{p ∈ T} a p` equals
`∑_{Q ⊆ P} pairCoeff P Q α β U V ∏_{p ∈ Q} a p`.

Proof. For `T1, T2 ⊆ P` and `I = T1 ∩ T2`,
`∏_{T1} a * ∏_{T2} a = ∑_{E ⊆ I} ∏_{I \ E} α * ∏_E β * ∏_{(T1 ∪ T2) \ (I \ E)} a`
(`Finset.prod_add` applied to `∏_I a ^ 2 = ∏_I (β a + α)`). The triples `(T1, T2, E)` with
`E ⊆ T1 ∩ T2` correspond to the quadruples `(Q, t, E, A)` of `pairCoeff` by
`t = (T1 ∩ T2) \ E`, `Q = (T1 ∪ T2) \ t`, `A = T1 \ T2`, with inverse `T1 = t ∪ E ∪ A`,
`T2 = t ∪ (Q \ A)`. Both nested sums are flattened to sums over filtered products of
`P.powerset` (`Finset.sum_finset_product'`) and matched by `Finset.sum_nbij'`. -/

namespace GBLin.ShiftSel

/-- Flatten a sum over the subsets of `t c` into a sum over a filtered product. -/
private lemma shiftLocalSquare_flat {γ : Type*} (s : Finset γ) (P : Finset ℕ)
    (t : γ → Finset ℕ) (ht : ∀ c ∈ s, t c ⊆ P) (f : γ → Finset ℕ → ℝ) :
    ∑ c ∈ s, ∑ A ∈ (t c).powerset, f c A =
      ∑ x ∈ (s ×ˢ P.powerset).filter (fun x => x.2 ⊆ t x.1), f x.1 x.2 := by
  refine (Finset.sum_finset_product' _ s (fun c => (t c).powerset) ?_).symm
  intro x
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, h3.trans (ht _ h1)⟩, h3⟩

/-- The left triple sum, flattened. -/
private lemma shiftLocalSquare_flatL (P : Finset ℕ)
    (F : Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    ∑ T1 ∈ P.powerset, ∑ T2 ∈ P.powerset, ∑ E ∈ (T1 ∩ T2).powerset, F T1 T2 E =
      ∑ x ∈ ((P.powerset ×ˢ P.powerset) ×ˢ P.powerset).filter
          (fun x => x.2 ⊆ x.1.1 ∩ x.1.2),
        F x.1.1 x.1.2 x.2 := by
  rw [← Finset.sum_product' P.powerset P.powerset
    (fun T1 T2 => ∑ E ∈ (T1 ∩ T2).powerset, F T1 T2 E)]
  exact shiftLocalSquare_flat (P.powerset ×ˢ P.powerset) P (fun z => z.1 ∩ z.2)
    (fun z hz => Finset.inter_subset_left.trans
      (Finset.mem_powerset.mp (Finset.mem_product.mp hz).1)) (fun z E => F z.1 z.2 E)

/-- The right quadruple sum, flattened. -/
private lemma shiftLocalSquare_flatR (P : Finset ℕ)
    (G : Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    ∑ Q ∈ P.powerset, ∑ t ∈ (P \ Q).powerset, ∑ E ∈ Q.powerset, ∑ A ∈ (Q \ E).powerset,
        G Q t E A =
      ∑ y ∈ ((((((P.powerset ×ˢ P.powerset).filter (fun z => z.2 ⊆ P \ z.1)) ×ˢ
          P.powerset).filter (fun w => w.2 ⊆ w.1.1)) ×ˢ P.powerset).filter
          (fun y => y.2 ⊆ y.1.1.1 \ y.1.2)),
        G y.1.1.1 y.1.1.2 y.1.2 y.2 := by
  rw [shiftLocalSquare_flat P.powerset P (fun Q => P \ Q) (fun _ _ => Finset.sdiff_subset)]
  rw [shiftLocalSquare_flat ((P.powerset ×ˢ P.powerset).filter (fun z => z.2 ⊆ P \ z.1)) P
    (fun z => z.1) (fun z hz => Finset.mem_powerset.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1)]
  rw [shiftLocalSquare_flat ((((P.powerset ×ˢ P.powerset).filter (fun z => z.2 ⊆ P \ z.1)) ×ˢ
    P.powerset).filter (fun w => w.2 ⊆ w.1.1)) P (fun w => w.1.1 \ w.2)
    (fun w hw => Finset.sdiff_subset.trans (Finset.mem_powerset.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1).1).1))]

/-- `∏_{T1} a * ∏_{T2} a` expanded over the subsets `E` of `T1 ∩ T2`. -/
private lemma shiftLocalSquare_prodPair (P T1 T2 : Finset ℕ) (a α β : ℕ → ℝ)
    (ha : ∀ p ∈ P, a p ^ 2 = α p + β p * a p) (h1 : T1 ⊆ P) :
    (∏ p ∈ T1, a p) * ∏ p ∈ T2, a p =
      ∑ E ∈ (T1 ∩ T2).powerset, (∏ p ∈ (T1 ∩ T2) \ E, α p) * (∏ p ∈ E, β p) *
        ∏ p ∈ (T1 ∪ T2) \ ((T1 ∩ T2) \ E), a p := by
  have hsq : (∏ p ∈ T1 ∩ T2, a p) * ∏ p ∈ T1 ∩ T2, a p =
      ∏ p ∈ T1 ∩ T2, (β p * a p + α p) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [← pow_two, ha p (h1 (Finset.mem_inter.mp hp).1)]
    ring
  rw [← Finset.prod_union_inter,
    ← Finset.prod_sdiff (Finset.inter_subset_union : T1 ∩ T2 ⊆ T1 ∪ T2),
    mul_assoc, hsq, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun E hE => ?_)
  rw [Finset.mem_powerset] at hE
  have hset : (T1 ∪ T2) \ ((T1 ∩ T2) \ E) = ((T1 ∪ T2) \ (T1 ∩ T2)) ∪ E := by
    ext x
    have hx : x ∈ E → x ∈ T1 ∩ T2 := fun h => hE h
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
    tauto
  rw [hset, Finset.prod_union (Finset.disjoint_of_subset_right hE Finset.sdiff_disjoint),
    Finset.prod_mul_distrib]
  ring

/-- The product of the two subset sums as a triple sum. -/
private lemma shiftLocalSquare_lhs (P : Finset ℕ) (a α β : ℕ → ℝ)
    (ha : ∀ p ∈ P, a p ^ 2 = α p + β p * a p) (U V : Finset ℕ → ℝ) :
    (∑ T ∈ P.powerset, U T * ∏ p ∈ T, a p) * (∑ T ∈ P.powerset, V T * ∏ p ∈ T, a p) =
      ∑ T1 ∈ P.powerset, ∑ T2 ∈ P.powerset, ∑ E ∈ (T1 ∩ T2).powerset,
        U T1 * V T2 * (∏ p ∈ (T1 ∩ T2) \ E, α p) * (∏ p ∈ E, β p) *
          ∏ p ∈ (T1 ∪ T2) \ ((T1 ∩ T2) \ E), a p := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun T1 hT1 => Finset.sum_congr rfl (fun T2 _ => ?_))
  rw [mul_mul_mul_comm, shiftLocalSquare_prodPair P T1 T2 a α β ha (Finset.mem_powerset.mp hT1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun E _ => ?_)
  ring

/-- The right side as a quadruple sum. -/
private lemma shiftLocalSquare_rhs (P : Finset ℕ) (a α β : ℕ → ℝ) (U V : Finset ℕ → ℝ) :
    ∑ Q ∈ P.powerset, pairCoeff P Q α β U V * ∏ p ∈ Q, a p =
      ∑ Q ∈ P.powerset, ∑ t ∈ (P \ Q).powerset, ∑ E ∈ Q.powerset, ∑ A ∈ (Q \ E).powerset,
        (∏ p ∈ t, α p) * (∏ p ∈ E, β p) * U (t ∪ E ∪ A) * V (t ∪ (Q \ A)) *
          ∏ p ∈ Q, a p := by
  simp only [pairCoeff, Finset.sum_mul]

private lemma shiftLocalSquare_F6 {T1 T2 E : Finset ℕ} (h3 : E ⊆ T1 ∩ T2) :
    T1 \ T2 ⊆ ((T1 ∪ T2) \ ((T1 ∩ T2) \ E)) \ E := by
  intro x hx
  have e3 : x ∈ E → x ∈ T1 ∩ T2 := fun h => h3 h
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hx e3 ⊢
  tauto

private lemma shiftLocalSquare_B4 {Q E A : Finset ℕ} (t : Finset ℕ) (hE : E ⊆ Q)
    (hA : A ⊆ Q \ E) : E ⊆ (t ∪ E ∪ A) ∩ (t ∪ (Q \ A)) := by
  intro x hx
  have eE : x ∈ Q := hE hx
  have eA : x ∈ A → x ∈ Q \ E := fun h => hA h
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at eA ⊢
  tauto

private lemma shiftLocalSquare_L1 {T1 T2 E : Finset ℕ} (h3 : E ⊆ T1 ∩ T2) :
    (T1 ∩ T2) \ E ∪ E ∪ (T1 \ T2) = T1 := by
  ext x
  have e3 : x ∈ E → x ∈ T1 ∩ T2 := fun h => h3 h
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at e3 ⊢
  tauto

private lemma shiftLocalSquare_L2 {T1 T2 E : Finset ℕ} (h3 : E ⊆ T1 ∩ T2) :
    (T1 ∩ T2) \ E ∪ (((T1 ∪ T2) \ ((T1 ∩ T2) \ E)) \ (T1 \ T2)) = T2 := by
  ext x
  have e3 : x ∈ E → x ∈ T1 ∩ T2 := fun h => h3 h
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at e3 ⊢
  tauto

private lemma shiftLocalSquare_R1 {P Q t E A : Finset ℕ} (ht : t ⊆ P \ Q) (hE : E ⊆ Q)
    (hA : A ⊆ Q \ E) :
    (t ∪ E ∪ A ∪ (t ∪ (Q \ A))) \ (((t ∪ E ∪ A) ∩ (t ∪ (Q \ A))) \ E) = Q := by
  ext x
  have et : x ∈ t → x ∈ P \ Q := fun h => ht h
  have eE : x ∈ E → x ∈ Q := fun h => hE h
  have eA : x ∈ A → x ∈ Q \ E := fun h => hA h
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at et eA ⊢
  tauto

private lemma shiftLocalSquare_R2 {P Q t E A : Finset ℕ} (ht : t ⊆ P \ Q) (hE : E ⊆ Q)
    (hA : A ⊆ Q \ E) : ((t ∪ E ∪ A) ∩ (t ∪ (Q \ A))) \ E = t := by
  ext x
  have et : x ∈ t → x ∈ P \ Q := fun h => ht h
  have eE : x ∈ E → x ∈ Q := fun h => hE h
  have eA : x ∈ A → x ∈ Q \ E := fun h => hA h
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at et eA ⊢
  tauto

private lemma shiftLocalSquare_R3 {P Q t E A : Finset ℕ} (ht : t ⊆ P \ Q) (hE : E ⊆ Q)
    (hA : A ⊆ Q \ E) : (t ∪ E ∪ A) \ (t ∪ (Q \ A)) = A := by
  ext x
  have et : x ∈ t → x ∈ P \ Q := fun h => ht h
  have eE : x ∈ E → x ∈ Q := fun h => hE h
  have eA : x ∈ A → x ∈ Q \ E := fun h => hA h
  simp only [Finset.mem_union, Finset.mem_sdiff] at et eA ⊢
  tauto

/-- (S) Square expansion of a subset sum. -/
theorem pairExpand : PairExpand := by
  intro P a α β ha U V
  rw [shiftLocalSquare_lhs P a α β ha U V, shiftLocalSquare_rhs P a α β U V,
    shiftLocalSquare_flatL P, shiftLocalSquare_flatR P]
  refine Finset.sum_nbij'
    (fun x => ((((x.1.1 ∪ x.1.2) \ ((x.1.1 ∩ x.1.2) \ x.2), (x.1.1 ∩ x.1.2) \ x.2), x.2),
      x.1.1 \ x.1.2))
    (fun y => ((y.1.1.2 ∪ y.1.2 ∪ y.2, y.1.1.2 ∪ (y.1.1.1 \ y.2)), y.1.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨T1, T2⟩, E⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hx ⊢
    obtain ⟨⟨⟨h1, h2⟩, _⟩, h3⟩ := hx
    have hI : (T1 ∩ T2) \ E ⊆ P := Finset.sdiff_subset.trans (Finset.inter_subset_left.trans h1)
    exact ⟨⟨⟨⟨⟨⟨Finset.sdiff_subset.trans (Finset.union_subset h1 h2), hI⟩,
      Finset.subset_sdiff.mpr ⟨hI, Finset.disjoint_sdiff⟩⟩,
      h3.trans (Finset.inter_subset_left.trans h1)⟩,
      Finset.subset_sdiff.mpr ⟨h3.trans Finset.inter_subset_union, Finset.disjoint_sdiff⟩⟩,
      Finset.sdiff_subset.trans h1⟩, shiftLocalSquare_F6 h3⟩
  · rintro ⟨⟨⟨Q, t⟩, E⟩, A⟩ hy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hy ⊢
    obtain ⟨⟨⟨⟨⟨⟨hQ, _⟩, ht⟩, _⟩, hE⟩, _⟩, hA⟩ := hy
    have htP : t ⊆ P := ht.trans Finset.sdiff_subset
    exact ⟨⟨⟨Finset.union_subset (Finset.union_subset htP (hE.trans hQ))
      (hA.trans (Finset.sdiff_subset.trans hQ)),
      Finset.union_subset htP (Finset.sdiff_subset.trans hQ)⟩, hE.trans hQ⟩,
      shiftLocalSquare_B4 t hE hA⟩
  · rintro ⟨⟨T1, T2⟩, E⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hx
    exact Prod.ext (Prod.ext (shiftLocalSquare_L1 hx.2) (shiftLocalSquare_L2 hx.2)) rfl
  · rintro ⟨⟨⟨Q, t⟩, E⟩, A⟩ hy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hy
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, ht⟩, _⟩, hE⟩, _⟩, hA⟩ := hy
    exact Prod.ext (Prod.ext (Prod.ext (shiftLocalSquare_R1 ht hE hA)
      (shiftLocalSquare_R2 ht hE hA)) rfl) (shiftLocalSquare_R3 ht hE hA)
  · rintro ⟨⟨T1, T2⟩, E⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hx
    dsimp only
    rw [shiftLocalSquare_L1 hx.2, shiftLocalSquare_L2 hx.2]
    ring

end GBLin.ShiftSel

end

/- ShiftLocalForms -/
section

/-! #2753, `selberg.md` §5, equation (6), first half: pieces (R1) `RamAll` and
(R2) `SetForms` of the fixed-local Fourier coefficient of `GBLin.ShiftSel.F`.

(R1) For squarefree `q`, `μ(q) c_q(n) / φ(q) = ∏_{p ∣ q} aloc p n`, including `n = 0`.
For `n ≥ 1` this is `GBLin.ShiftDisp.pieceA`. For `n = 0`, `gcd(q, 0) = q`, so
`μ(q) c_q(0) = ∏_{p ∣ q} (1 - p)` and `φ(q) = ∏_{p ∣ q} (p - 1)`, and every factor
is `-1 = aloc p 0`. The `n = 0` case follows the proof of `pieceA` in
`Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ShiftDispRam.lean` and reuses
its public lemmas.

(R2) `Bsum` and `G` as subset sums over the primes `≤ R`: two applications of
`GBLin.ShiftDisp.pieceB`
(`Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ShiftDispReindex.lean`),
with `g T = ∏_{p ∈ T} aloc p n` and the weight `u`, and with `g T = ∏_{p ∈ T} alp p`
and the weight `u ^ 2`. Off the squarefree `q` both summands vanish, because `μ(q) = 0`. -/

noncomputable section
open Finset Real GBLin.ShiftDisp
namespace GBLin.ShiftSel

/-- (R1) Ramanujan factorisation for squarefree `q`, including `n = 0`. -/
theorem ramAll : RamAll := by
  intro q n hq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [shiftDispRam_moebius_mul_ramSum hq, Nat.gcd_zero_right,
      shiftDispRam_sum_moebius_mul_self hq.ne_zero, shiftDispRam_totient_of_squarefree hq,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hpne : (p : ℝ) - 1 ≠ 0 := by
      intro h
      linarith
    have ha : aloc p 0 = -1 := by
      simp [aloc]
    rw [ha, show (1 - (p : ℝ)) = -((p : ℝ) - 1) by ring, neg_div, div_self hpne]
  · exact pieceA q n hn hq

/-- The `Bsum` summand in the form used by `pieceB`. -/
private lemma shiftLocalForms_bsum_term (u : ℝ → ℝ) (R n q : ℕ) :
    (ArithmeticFunction.moebius q : ℝ) * (ramSum q n : ℝ) *
        u (Real.log q / Real.log R) / (Nat.totient q : ℝ) =
      if Squarefree q then (∏ p ∈ q.primeFactors, aloc p n) * u (Real.log q / Real.log R)
      else 0 := by
  split_ifs with hq
  · rw [← ramAll q n hq]
    ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
    simp

/-- The `G` summand in the form used by `pieceB`. -/
private lemma shiftLocalForms_g_term (u : ℝ → ℝ) (R q : ℕ) :
    (ArithmeticFunction.moebius q : ℝ) ^ 2 * u (Real.log q / Real.log R) ^ 2 /
        (q.totient : ℝ) =
      if Squarefree q then (∏ p ∈ q.primeFactors, alp p) * u (Real.log q / Real.log R) ^ 2
      else 0 := by
  split_ifs with hq
  · have hmu : (ArithmeticFunction.moebius q : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
    have hprod : (∏ p ∈ q.primeFactors, alp p) = 1 / (q.totient : ℝ) := by
      rw [shiftDispRam_totient_of_squarefree hq]
      unfold alp
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hmu, hprod]
    ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
    simp

/-- (R2) `Bsum` and `G` as subset sums over the primes `≤ R`. -/
theorem setForms : SetForms := by
  intro u R hR hu
  refine ⟨fun n => ?_, ?_⟩
  · have key : ∑ q ∈ Icc 1 R, (if Squarefree q then
          (∏ p ∈ q.primeFactors, aloc p n) * u (Real.log q / Real.log R) else 0) =
        ∑ T ∈ (Nat.primesLE R).powerset,
          (∏ p ∈ T, aloc p n) * u ((∑ p ∈ T, Real.log p) / Real.log R) :=
      pieceB R hR u hu (fun T => ∏ p ∈ T, aloc p n)
    unfold Bsum
    simp only [shiftLocalForms_bsum_term]
    rw [key]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    unfold setWt
    ring
  · have hu2 : ∀ x : ℝ, 1 ≤ x → (fun y => u y ^ 2) x = 0 := by
      intro x hx
      simp [hu x hx]
    have key : ∑ q ∈ Icc 1 R, (if Squarefree q then
          (∏ p ∈ q.primeFactors, alp p) * u (Real.log q / Real.log R) ^ 2 else 0) =
        ∑ T ∈ (Nat.primesLE R).powerset,
          (∏ p ∈ T, alp p) * u ((∑ p ∈ T, Real.log p) / Real.log R) ^ 2 :=
      pieceB R hR (fun y => u y ^ 2) hu2 (fun T => ∏ p ∈ T, alp p)
    unfold G setWt
    simp only [shiftLocalForms_g_term]
    rw [key]

end GBLin.ShiftSel

end

end

/- ShiftLocalReindex -/
section

/-! #2753, `selberg.md` §5, equation (6), first half, piece (R3): reindex the squarefree
moduli `q ≤ R ^ 2` by the sets of primes `≤ R` (`GBLin.ShiftSel.CoeffReindex`).

A nonzero `setCoeff u R Q` has a nonzero summand, so both set weights
`setWt u R (t ∪ E ∪ A)` and `setWt u R (t ∪ (Q \ A))` are nonzero. Since `u = 0` on
`[1, ∞)`, each of the two sets has product `< R`; the two sets cover `Q`, hence every prime of
`Q` is `< R` and `∏ p ∈ Q, p < R ^ 2`. The map `q ↦ q.primeFactors` (inverse `T ↦ ∏ p ∈ T, p`)
then matches the nonzero terms of the two sums (`Finset.sum_bij_ne_zero`).

Adapted from the proof of `GBLin.ShiftDisp.pieceB` in
`Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ShiftDispReindex.lean`, whose lemmas
`shiftDispReindex_squarefree_prod` and `shiftDispReindex_log_prod` are used here. -/

noncomputable section
open Finset Real GBLin.ShiftDisp
namespace GBLin.ShiftSel

/-- A set of primes with nonzero set weight has product `< R`. -/
lemma shiftLocalReindex_wt_lt {u : ℝ → ℝ} {R : ℕ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    (h : setWt u R T ≠ 0) : ∏ p ∈ T, p < R := by
  by_contra hge
  rw [not_lt] at hge
  apply h
  have hR1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 1 < R)
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos hR1
  have hle : Real.log (R : ℝ) ≤ ∑ p ∈ T, Real.log (p : ℝ) := by
    rw [← shiftDispReindex_log_prod hT]
    exact Real.log_le_log (by linarith) (by exact_mod_cast hge)
  unfold setWt
  exact hu _ ((one_le_div₀ hlogR).mpr hle)

/-- An element of a set of primes is at most the product of the set. -/
lemma shiftLocalReindex_le_prod {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {p : ℕ}
    (hp : p ∈ T) : p ≤ ∏ q ∈ T, q :=
  Nat.le_of_dvd (Finset.prod_pos fun q hq => (hT q hq).pos)
    (Finset.dvd_prod_of_mem (fun q => q) hp)

/-- Support of `setCoeff`: for a set `Q` of primes, `setCoeff u R Q ≠ 0` forces
`Q ⊆ primesLE R` and `∏ p ∈ Q, p ≤ R ^ 2`. -/
lemma shiftLocalReindex_support {u : ℝ → ℝ} {R : ℕ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (h : setCoeff u R Q ≠ 0) : Q ⊆ Nat.primesLE R ∧ ∏ p ∈ Q, p ≤ R ^ 2 := by
  unfold setCoeff pairCoeff at h
  obtain ⟨t, ht, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨E, hE, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨A, hA, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_powerset] at ht hE hA
  have h1 : setWt u R (t ∪ E ∪ A) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h2 : setWt u R (t ∪ (Q \ A)) ≠ 0 := right_ne_zero_of_mul h
  have htp : ∀ p ∈ t, p.Prime := fun p hp =>
    Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp (ht hp)).1
  have hT1p : ∀ p ∈ t ∪ E ∪ A, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact htp p hp
      · exact hQ p (hE hp)
    · exact hQ p (Finset.mem_sdiff.mp (hA hp)).1
  have hT2p : ∀ p ∈ t ∪ (Q \ A), p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact htp p hp
    · exact hQ p (Finset.mem_sdiff.mp hp).1
  have hlt1 := shiftLocalReindex_wt_lt hR hu hT1p h1
  have hlt2 := shiftLocalReindex_wt_lt hR hu hT2p h2
  have hcover : Q ⊆ (t ∪ E ∪ A) ∪ (t ∪ (Q \ A)) := by
    intro p hp
    by_cases hpA : p ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hpA)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hpA⟩))
  refine ⟨fun p hp => ?_, ?_⟩
  · refine Nat.mem_primesLE.mpr ⟨?_, hQ p hp⟩
    rcases Finset.mem_union.mp (hcover hp) with hp1 | hp2
    · exact (shiftLocalReindex_le_prod hT1p hp1).trans hlt1.le
    · exact (shiftLocalReindex_le_prod hT2p hp2).trans hlt2.le
  · have hpos : 0 < (∏ p ∈ t ∪ E ∪ A, p) * ∏ p ∈ t ∪ (Q \ A), p :=
      Nat.mul_pos (Finset.prod_pos fun q hq => (hT1p q hq).pos)
        (Finset.prod_pos fun q hq => (hT2p q hq).pos)
    have hdvd : ∏ p ∈ Q, p ∣ (∏ p ∈ t ∪ E ∪ A, p) * ∏ p ∈ t ∪ (Q \ A), p :=
      (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hcover).trans
        (Dvd.intro _ Finset.prod_union_inter)
    calc ∏ p ∈ Q, p ≤ (∏ p ∈ t ∪ E ∪ A, p) * ∏ p ∈ t ∪ (Q \ A), p := Nat.le_of_dvd hpos hdvd
      _ ≤ R * R := Nat.mul_le_mul hlt1.le hlt2.le
      _ = R ^ 2 := (sq R).symm

/-- (R3) Reindex the squarefree moduli `q ≤ R ^ 2` by sets of primes `≤ R`. -/
theorem coeffReindex : CoeffReindex := by
  intro u R hR hu f
  apply Finset.sum_bij_ne_zero (fun q _ _ => q.primeFactors)
  · intro q _ hne
    exact Finset.mem_powerset.mpr (shiftLocalReindex_support hR hu
      (fun p hp => Nat.prime_of_mem_primeFactors hp) (left_ne_zero_of_mul hne)).1
  · intro q1 hq1 _ q2 hq2 _ heq
    rw [Finset.mem_filter] at hq1 hq2
    calc q1 = ∏ p ∈ q1.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hq1.2).symm
      _ = ∏ p ∈ q2.primeFactors, p := by rw [heq]
      _ = q2 := Nat.prod_primeFactors_of_squarefree hq2.2
  · intro Q hQ hne
    rw [Finset.mem_powerset] at hQ
    have hQp : ∀ p ∈ Q, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hQ hp)
    have hfac : (∏ p ∈ Q, p).primeFactors = Q := Nat.primeFactors_prod hQp
    refine ⟨∏ p ∈ Q, p, ?_, ?_, hfac⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr
        (Finset.prod_ne_zero_iff.mpr fun p hp => (hQp p hp).ne_zero),
        (shiftLocalReindex_support hR hu hQp (left_ne_zero_of_mul hne)).2⟩,
        shiftDispReindex_squarefree_prod hQp⟩
    · rw [hfac]
      exact hne
  · intro q _ _
    rfl

end GBLin.ShiftSel

end

end

/- ShiftLocalLevel -/
section

/-! #2753, `selberg.md` §5, equation (6): the level bound `LevelLower` and the Lipschitz
bound `SetWtLip` of `ShiftLocalDefs`.

* `levelLower`: on the plateau `[0, 0.28568/0.2857]` of `u`, the weight `G u R 2` dominates
  the squarefree harmonic sum up to `R ^ (0.28568/0.2857)` (`sqfHarmonic_le_G`), which is
  `log R` times `0.28568/0.2857 ≈ 0.99993` up to a bounded error (`TZPS.sqfHarmonic_approx`).
* `setWtLip`: adjoining a disjoint set `S` of positive integers moves the argument of `u` by
  `(∑_{p∈S} log p)/log R ≥ 0`.

Adapted from `Conjectures/Goldbach/BlueLinnikSubpowerTripleVariance/ShiftSelLevel.lean`
(the private lemma `log_floor_lower` and the proof of `level_gain`), here with `R → ∞`
directly instead of `R = ⌊N ^ 0.2857⌋`. -/

noncomputable section
open Filter Finset Real
namespace GBLin.ShiftSel

/-- `log ⌊x⌋₊ ≥ log x - 1` for `x ≥ 1` (copy of `log_floor_lower` in `ShiftSelLevel`). -/
private theorem shiftLocalLevel_log_floor {x : ℝ} (hx : 1 ≤ x) :
    Real.log x - 1 ≤ Real.log (⌊x⌋₊ : ℝ) := by
  have hf : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.floor_pos.mpr hx)
  have hp : x ≤ 2*(⌊x⌋₊:ℝ) := by linarith only [hf, Nat.lt_floor_add_one x]
  have hl := Real.log_le_log (zero_lt_one.trans_le hx) hp
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  linarith only [hl, Real.log_two_lt_d9]

/-- (L) `G u R 2 ≥ 0.98 log R` for all large `R`. -/
theorem levelLower : LevelLower := by
  intro u _hu hp
  obtain ⟨C, hC, harm⟩ := TZPS.sqfHarmonic_approx (W := 1) le_rfl
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (100*(C+2))] with R hR hl
  change 100*(C+2) ≤ Real.log R at hl
  have hr : (1:ℝ) < R := by exact_mod_cast hR
  have hx := Real.one_le_rpow hr.le (by norm_num : (0:ℝ) ≤ (0.28568:ℝ)/0.2857)
  have h₂ := shiftLocalLevel_log_floor hx
  rw [Real.log_rpow (zero_lt_one.trans hr)] at h₂
  have h₃ := (abs_le.mp (harm _ (Nat.floor_pos.mpr hx))).1
  rw [Nat.totient_one, Nat.cast_one, div_one, one_mul] at h₃
  have h₄ := sqfHarmonic_le_G (by norm_num : (0.28568:ℝ)/0.2857 ≤ 1) hp hR
  linarith only [h₂, h₃, h₄, hC, hl]

/-- (W) Lipschitz control of the set weight. -/
theorem setWtLip : SetWtLip := by
  intro u L hL R hR t S hd hS
  have hr : (1:ℝ) < R := by exact_mod_cast hR
  have hy : 0 ≤ (∑ p ∈ S, Real.log (p:ℝ)) / Real.log R :=
    div_nonneg (sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast hS p hp))
      (Real.log_pos hr).le
  have h := hL ((∑ p ∈ t, Real.log (p:ℝ)) / Real.log R + (∑ p ∈ S, Real.log (p:ℝ)) / Real.log R)
    ((∑ p ∈ t, Real.log (p:ℝ)) / Real.log R)
  rw [add_sub_cancel_left, abs_of_nonneg hy] at h
  unfold setWt
  rw [sum_union hd, add_div, mul_div_assoc]
  exact h

end GBLin.ShiftSel

end

end

/- ShiftLocalNear -/
section

/-! #2753, `selberg.md` §5, equation (6), first half: the interface statement `PairNear`
of `ShiftLocalDefs` (c22 plan, piece (P2)).

Write `α(t) = ∏_{p∈t} α p`, `β(E) = ∏_{p∈E} β p`, `M = ∏_{p∈Q} (1 + α p)` and
`S' = ∑_{t ⊆ P \ Q} α(t) U(t)^2`. Then
* `|pairCoeff P Q α β U U - M S'| ≤ 3^|Q| (2ε) ∏_{P\Q} (1 + α)`, because
  `M = ∏_{p∈Q} (β p + 2) = ∑_{E ⊆ Q} ∑_{A ⊆ Q \ E} β(E)` and
  `|U(t ∪ S₁) U(t ∪ S₂) - U(t)^2| ≤ 2ε`;
* `|∑_{T ⊆ P} α(T) U(T)^2 - M S'| ≤ M (2ε) ∏_{P\Q} (1 + α)`, by splitting `T = t ∪ S`
  with `t ⊆ P \ Q`, `S ⊆ Q`;
* `∏_{P\Q} (1 + α) ≤ ∏_P (1 + α)`.

No upstream proof is adapted here; the proof uses only Mathlib
(`Finset.prod_add`, `Finset.prod_one_add`, `Finset.sum_nbij'`, `Finset.abs_sum_le_sum_abs`). -/

noncomputable section
open Finset

namespace GBLin.ShiftSel

private lemma shiftLocalNear_pt (a b c ε : ℝ) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hε : 0 ≤ ε)
    (h1 : |a - c| ≤ ε) (h2 : |b - c| ≤ ε) : |a * b - c ^ 2| ≤ 2 * ε := by
  have e : a * b - c ^ 2 = (a - c) * b + c * (b - c) := by ring
  rw [e]
  calc |(a - c) * b + c * (b - c)| ≤ |(a - c) * b| + |c * (b - c)| := abs_add_le _ _
    _ = |a - c| * |b| + |c| * |b - c| := by rw [abs_mul, abs_mul]
    _ ≤ ε * 1 + 1 * ε :=
      by exact add_le_add (mul_le_mul h1 hb (abs_nonneg _) hε) (mul_le_mul hc h2 (abs_nonneg _) zero_le_one)
    _ = 2 * ε := by ring

private lemma shiftLocalNear_split (P Q : Finset ℕ) (hQ : Q ⊆ P) (f : Finset ℕ → ℝ) :
    ∑ T ∈ P.powerset, f T = ∑ t ∈ (P \ Q).powerset, ∑ S ∈ Q.powerset, f (t ∪ S) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun T => (T \ Q, T ∩ Q)) (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_product, Finset.mem_powerset] at hT ⊢
    exact ⟨Finset.sdiff_subset_sdiff hT subset_rfl, Finset.inter_subset_right⟩
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_powerset] at hx ⊢
    exact Finset.union_subset (hx.1.trans Finset.sdiff_subset) (hx.2.trans hQ)
  · intro T _
    exact Finset.sdiff_union_inter T Q
  · rintro ⟨t, S⟩ hx
    simp only [Finset.mem_product, Finset.mem_powerset] at hx
    have h1 : ∀ p ∈ t, p ∉ Q := fun p hp => (Finset.mem_sdiff.1 (hx.1 hp)).2
    have h2 : ∀ p ∈ S, p ∈ Q := fun p hp => hx.2 hp
    show ((t ∪ S) \ Q, (t ∪ S) ∩ Q) = (t, S)
    refine Prod.ext (Finset.ext fun p => ?_) (Finset.ext fun p => ?_)
    · simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hp | hp, hq⟩
        · exact hp
        · exact absurd (h2 p hp) hq
      · intro hp
        exact ⟨Or.inl hp, h1 p hp⟩
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hp | hp, hq⟩
        · exact absurd hq (h1 p hp)
        · exact hp
      · intro hp
        exact ⟨Or.inr hp, h2 p hp⟩
  · intro T _
    show f T = f (T \ Q ∪ T ∩ Q)
    rw [Finset.sdiff_union_inter]

private lemma shiftLocalNear_prodTwo (Q : Finset ℕ) (b : ℕ → ℝ) :
    ∏ p ∈ Q, (b p + 2) = ∑ E ∈ Q.powerset, ∑ _A ∈ (Q \ E).powerset, ∏ p ∈ E, b p := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Finset.sum_const, Finset.card_powerset, Finset.prod_const, nsmul_eq_mul]
  push_cast
  ring

private lemma shiftLocalNear_three (Q : Finset ℕ) (c : ℝ) :
    ∑ E ∈ Q.powerset, ∑ _A ∈ (Q \ E).powerset, c = 3 ^ Q.card * c := by
  have h := shiftLocalNear_prodTwo Q fun _ => 1
  simp only [Finset.prod_const_one, Finset.prod_const] at h
  calc ∑ E ∈ Q.powerset, ∑ _A ∈ (Q \ E).powerset, c
      = (∑ E ∈ Q.powerset, ∑ _A ∈ (Q \ E).powerset, (1 : ℝ)) * c := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [Finset.sum_mul, one_mul]
    _ = 3 ^ Q.card * c := by rw [← h]; norm_num

private lemma shiftLocalNear_absSum {ι : Type*} (s : Finset ι) (f g h : ι → ℝ)
    (H : ∀ i ∈ s, |f i - g i| ≤ h i) : |∑ i ∈ s, f i - ∑ i ∈ s, g i| ≤ ∑ i ∈ s, h i := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum H)
private lemma shiftLocalNear_partA (P Q : Finset ℕ) (α β : ℕ → ℝ) (U : Finset ℕ → ℝ) (ε : ℝ)
    (hαt : ∀ t ∈ (P \ Q).powerset, 0 ≤ ∏ p ∈ t, α p)
    (hβE : ∀ E ∈ Q.powerset, |∏ p ∈ E, β p| ≤ 1)
    (hβα : ∀ p ∈ Q, 2 + β p = 1 + α p)
    (hUU : ∀ t ∈ (P \ Q).powerset, ∀ S1 ∈ Q.powerset, ∀ S2 ∈ Q.powerset,
      |U (t ∪ S1) * U (t ∪ S2) - U t ^ 2| ≤ 2 * ε) :
    |pairCoeff P Q α β U U -
        (∏ p ∈ Q, (1 + α p)) * ∑ t ∈ (P \ Q).powerset, (∏ p ∈ t, α p) * U t ^ 2| ≤
      3 ^ Q.card * (2 * ε) * ∏ p ∈ P \ Q, (1 + α p) := by
  have hM : ∏ p ∈ Q, (1 + α p) = ∑ E ∈ Q.powerset, ∑ _A ∈ (Q \ E).powerset, ∏ p ∈ E, β p := by
    rw [← shiftLocalNear_prodTwo]
    refine Finset.prod_congr rfl fun p hp => ?_
    linarith [hβα p hp]
  have hMS : (∏ p ∈ Q, (1 + α p)) * ∑ t ∈ (P \ Q).powerset, (∏ p ∈ t, α p) * U t ^ 2 =
      ∑ t ∈ (P \ Q).powerset, ∑ E ∈ Q.powerset, ∑ _A ∈ (Q \ E).powerset,
        (∏ p ∈ t, α p) * (∏ p ∈ E, β p) * U t ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hM, Finset.sum_mul]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [hMS, pairCoeff]
  refine (shiftLocalNear_absSum _ _ _
    (fun t => 3 ^ Q.card * ((∏ p ∈ t, α p) * (2 * ε))) fun t ht => ?_).trans_eq ?_
  · rw [← shiftLocalNear_three]
    refine shiftLocalNear_absSum _ _ _ _ fun E hE => ?_
    refine shiftLocalNear_absSum _ _ _ _ fun A hA => ?_
    rw [show ∀ x y z w v : ℝ, x * y * z * w - x * y * v = x * (y * (z * w - v)) from
      fun _ _ _ _ _ => by ring, abs_mul, abs_mul, abs_of_nonneg (hαt t ht), Finset.union_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hαt t ht)
    have hEA : E ∪ A ∈ Q.powerset := by
      rw [Finset.mem_powerset] at hE hA ⊢
      exact Finset.union_subset hE (hA.trans Finset.sdiff_subset)
    have hQA : Q \ A ∈ Q.powerset := Finset.mem_powerset.2 Finset.sdiff_subset
    calc |∏ p ∈ E, β p| * |U (t ∪ (E ∪ A)) * U (t ∪ (Q \ A)) - U t ^ 2| ≤ 1 * (2 * ε) :=
          mul_le_mul (hβE E hE) (hUU t ht _ hEA _ hQA) (abs_nonneg _) zero_le_one
      _ = 2 * ε := one_mul _
  · rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.prod_one_add]
    ring

private lemma shiftLocalNear_partB (P Q : Finset ℕ) (hQP : Q ⊆ P) (α : ℕ → ℝ)
    (U : Finset ℕ → ℝ) (ε : ℝ)
    (hαt : ∀ t ∈ (P \ Q).powerset, 0 ≤ ∏ p ∈ t, α p)
    (hαS : ∀ S ∈ Q.powerset, 0 ≤ ∏ p ∈ S, α p)
    (hUU : ∀ t ∈ (P \ Q).powerset, ∀ S1 ∈ Q.powerset, ∀ S2 ∈ Q.powerset,
      |U (t ∪ S1) * U (t ∪ S2) - U t ^ 2| ≤ 2 * ε) :
    |∑ T ∈ P.powerset, (∏ p ∈ T, α p) * U T ^ 2 -
        (∏ p ∈ Q, (1 + α p)) * ∑ t ∈ (P \ Q).powerset, (∏ p ∈ t, α p) * U t ^ 2| ≤
      (∏ p ∈ Q, (1 + α p)) * (2 * ε) * ∏ p ∈ P \ Q, (1 + α p) := by
  have hD : ∑ T ∈ P.powerset, (∏ p ∈ T, α p) * U T ^ 2 =
      ∑ t ∈ (P \ Q).powerset, ∑ S ∈ Q.powerset,
        (∏ p ∈ t, α p) * (∏ p ∈ S, α p) * U (t ∪ S) ^ 2 := by
    rw [shiftLocalNear_split P Q hQP]
    refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.prod_union (Finset.sdiff_disjoint.mono (Finset.mem_powerset.1 ht)
      (Finset.mem_powerset.1 hS))]
  have hMS : (∏ p ∈ Q, (1 + α p)) * ∑ t ∈ (P \ Q).powerset, (∏ p ∈ t, α p) * U t ^ 2 =
      ∑ t ∈ (P \ Q).powerset, ∑ S ∈ Q.powerset,
        (∏ p ∈ t, α p) * (∏ p ∈ S, α p) * U t ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_one_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  rw [hD, hMS]
  refine (shiftLocalNear_absSum _ _ _
    (fun t => (∏ p ∈ Q, (1 + α p)) * ((∏ p ∈ t, α p) * (2 * ε))) fun t ht => ?_).trans_eq ?_
  · rw [Finset.prod_one_add, Finset.sum_mul]
    refine shiftLocalNear_absSum _ _ _ _ fun S hS => ?_
    rw [show ∀ x y z w : ℝ, x * y * z ^ 2 - x * y * w = x * y * (z * z - w) from
      fun _ _ _ _ => by ring, abs_mul, abs_of_nonneg (mul_nonneg (hαt t ht) (hαS S hS))]
    calc (∏ p ∈ t, α p) * (∏ p ∈ S, α p) * |U (t ∪ S) * U (t ∪ S) - U t ^ 2|
        ≤ (∏ p ∈ t, α p) * (∏ p ∈ S, α p) * (2 * ε) :=
          mul_le_mul_of_nonneg_left (hUU t ht S hS S hS) (mul_nonneg (hαt t ht) (hαS S hS))
      _ = (∏ p ∈ S, α p) * ((∏ p ∈ t, α p) * (2 * ε)) := by ring
  · rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.prod_one_add]
    ring

/-- (P2) `PairNear`: comparison of the abstract coefficient with the diagonal sum. -/
theorem pairNear : PairNear := by
  intro P Q hQP α β hα hβ hβα U hU ε hε
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans
    (hε ∅ (Finset.empty_mem_powerset _) ∅ (Finset.empty_mem_powerset _))
  have hαt : ∀ t ∈ (P \ Q).powerset, 0 ≤ ∏ p ∈ t, α p := fun t ht =>
    Finset.prod_nonneg fun p hp => hα p (Finset.mem_sdiff.1 (Finset.mem_powerset.1 ht hp)).1
  have hαS : ∀ S ∈ Q.powerset, 0 ≤ ∏ p ∈ S, α p := fun S hS =>
    Finset.prod_nonneg fun p hp => hα p (hQP (Finset.mem_powerset.1 hS hp))
  have hβE : ∀ E ∈ Q.powerset, |∏ p ∈ E, β p| ≤ 1 := fun E hE => by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      fun p hp => hβ p (Finset.mem_powerset.1 hE hp)
  have hUU : ∀ t ∈ (P \ Q).powerset, ∀ S1 ∈ Q.powerset, ∀ S2 ∈ Q.powerset,
      |U (t ∪ S1) * U (t ∪ S2) - U t ^ 2| ≤ 2 * ε := fun t ht S1 hS1 S2 hS2 =>
    shiftLocalNear_pt _ _ _ _ (hU _) (hU _) hε0 (hε t ht S1 hS1) (hε t ht S2 hS2)
  have hA := shiftLocalNear_partA P Q α β U ε hαt hβE hβα hUU
  have hB := shiftLocalNear_partB P Q hQP α U ε hαt hαS hUU
  have hM0 : 0 ≤ ∏ p ∈ Q, (1 + α p) :=
    Finset.prod_nonneg fun p hp => by linarith [hα p (hQP hp)]
  have hC : ∏ p ∈ P \ Q, (1 + α p) ≤ ∏ p ∈ P, (1 + α p) := by
    rw [Finset.prod_one_add, Finset.prod_one_add]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.2 Finset.sdiff_subset)
      fun T hT _ => Finset.prod_nonneg fun p hp => hα p (Finset.mem_powerset.1 hT hp)
  have hfin : 3 ^ Q.card * (2 * ε) * ∏ p ∈ P \ Q, (1 + α p) +
      (∏ p ∈ Q, (1 + α p)) * (2 * ε) * ∏ p ∈ P \ Q, (1 + α p) ≤
      (3 ^ Q.card + ∏ p ∈ Q, (1 + α p)) * (2 * ε) * ∏ p ∈ P, (1 + α p) := by
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_left hC
      (mul_nonneg (add_nonneg (pow_nonneg (by norm_num) _) hM0) (mul_nonneg zero_le_two hε0))
  rw [abs_le] at hA hB ⊢
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]

end GBLin.ShiftSel

end

end

/- ShiftLocalBound -/
section

/-! #2753, `selberg.md` §5, equation (6), first half, piece (P1): the size bound
`|pairCoeff P Q α β U V| ≤ 3 ^ |Q| * ∏_{p ∈ P} (1 + α p)` of the abstract coefficient.

Each term is at most `∏_{p ∈ t} α p` in absolute value, because `|β p| ≤ 1`, `|U| ≤ 1`
and `|V| ≤ 1`. The sum over `A ⊆ Q \ E` gives the factor `2 ^ |Q \ E|`, the sum over
`E ⊆ Q` gives `∏_{p ∈ Q} (1 + 2) = 3 ^ |Q|`, and the sum over `t ⊆ P \ Q` gives
`∏_{p ∈ P \ Q} (1 + α p) ≤ ∏_{p ∈ P} (1 + α p)`. -/

open Finset
namespace GBLin.ShiftSel

/-- Termwise bound for the summand of `pairCoeff`. -/
private theorem shiftLocalBound_term (P Q : Finset ℕ) (α β : ℕ → ℝ)
    (hα : ∀ p ∈ P, 0 ≤ α p) (hβ : ∀ p ∈ Q, |β p| ≤ 1) (U V : Finset ℕ → ℝ)
    (hU : ∀ T, |U T| ≤ 1) (hV : ∀ T, |V T| ≤ 1) (t E A : Finset ℕ)
    (ht : t ∈ (P \ Q).powerset) (hE : E ∈ Q.powerset) :
    |(∏ p ∈ t, α p) * (∏ p ∈ E, β p) * U (t ∪ E ∪ A) * V (t ∪ (Q \ A))| ≤
      ∏ p ∈ t, α p := by
  have ht' : t ⊆ P := (Finset.mem_powerset.mp ht).trans Finset.sdiff_subset
  have hE' : E ⊆ Q := Finset.mem_powerset.mp hE
  have h0 : 0 ≤ ∏ p ∈ t, α p := Finset.prod_nonneg fun p hp => hα p (ht' hp)
  have h1 : |∏ p ∈ E, β p| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun p _ => abs_nonneg _) fun p hp => hβ p (hE' hp)
  have h2 : |∏ p ∈ E, β p| * |U (t ∪ E ∪ A)| ≤ 1 :=
    (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hU _)
  have h3 : |∏ p ∈ E, β p| * |U (t ∪ E ∪ A)| * |V (t ∪ (Q \ A))| ≤ 1 :=
    (mul_le_of_le_one_left (abs_nonneg _) h2).trans (hV _)
  calc |(∏ p ∈ t, α p) * (∏ p ∈ E, β p) * U (t ∪ E ∪ A) * V (t ∪ (Q \ A))|
      = (∏ p ∈ t, α p) * (|∏ p ∈ E, β p| * |U (t ∪ E ∪ A)| * |V (t ∪ (Q \ A))|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0]
        ring
    _ ≤ (∏ p ∈ t, α p) * 1 := mul_le_mul_of_nonneg_left h3 h0
    _ = ∏ p ∈ t, α p := mul_one _

/-- `∑_{E ⊆ Q} 2 ^ |Q \ E| = 3 ^ |Q|`, counted as the number of pairs `(E, A)`. -/
private theorem shiftLocalBound_count (Q : Finset ℕ) :
    ∑ E ∈ Q.powerset, ((Q \ E).powerset.card : ℝ) = 3 ^ Q.card := by
  calc ∑ E ∈ Q.powerset, ((Q \ E).powerset.card : ℝ)
      = ∑ E ∈ Q.powerset, (∏ _p ∈ E, (1 : ℝ)) * ∏ _p ∈ Q \ E, (2 : ℝ) := by
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [Finset.card_powerset, Finset.prod_const_one, one_mul, Finset.prod_const]
        norm_cast
    _ = ∏ _p ∈ Q, ((1 : ℝ) + 2) := (Finset.prod_add _ _ Q).symm
    _ = 3 ^ Q.card := by
        rw [Finset.prod_const]
        norm_num

/-- (P1) `|pairCoeff P Q α β U V| ≤ 3 ^ |Q| * ∏_{p ∈ P} (1 + α p)`. -/
theorem pairBound : PairBound := by
  intro P Q α β hα hβ U V hU hV
  have hsum : ∑ t ∈ (P \ Q).powerset, ∑ E ∈ Q.powerset, ∑ _A ∈ (Q \ E).powerset,
      ∏ p ∈ t, α p = 3 ^ Q.card * ∏ p ∈ P \ Q, (1 + α p) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul, shiftLocalBound_count]
  have hsub : ∏ p ∈ P \ Q, (1 + α p) ≤ ∏ p ∈ P, (1 + α p) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ Finset.sdiff_subset
      (fun p hp => by linarith [hα p (Finset.mem_sdiff.mp hp).1])
      (fun p hp _ => by linarith [hα p hp])
  calc |pairCoeff P Q α β U V|
      ≤ ∑ t ∈ (P \ Q).powerset, ∑ E ∈ Q.powerset, ∑ A ∈ (Q \ E).powerset,
          |(∏ p ∈ t, α p) * (∏ p ∈ E, β p) * U (t ∪ E ∪ A) * V (t ∪ (Q \ A))| := by
        unfold pairCoeff
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ (P \ Q).powerset, ∑ E ∈ Q.powerset, ∑ _A ∈ (Q \ E).powerset,
          ∏ p ∈ t, α p :=
        Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun E hE => Finset.sum_le_sum
          fun A _ => shiftLocalBound_term P Q α β hα hβ U V hU hV t E A ht hE
    _ = 3 ^ Q.card * ∏ p ∈ P \ Q, (1 + α p) := hsum
    _ ≤ 3 ^ Q.card * ∏ p ∈ P, (1 + α p) := mul_le_mul_of_nonneg_left hsub (by positivity)

end GBLin.ShiftSel

end

/- ShiftLocalA -/
section

/-! #2753, `selberg.md` §5, equation (6), first half: assembly of the fixed-local
Fourier expansion of `GBLin.ShiftSel.F`.

From the interface statements `PairExpand`, `RamAll`, `SetForms` and `CoeffReindex` of
`ShiftLocalDefs` (taken as hypotheses), for `R ≥ 2`, `u = 0` on `[1, ∞)` and `G u R 2 ≥ 1`:
`F u R n = ∑_{q ≤ R^2 squarefree} localCoeff u R q * c_q(|n|)` for every integer `n`,
and `localCoeff u R 1 = 1`.

Proof: `Bsum u R m = ∑_{T ⊆ P} setWt u R T * λ(T)` with `λ(T) = ∏_{p ∈ T} aloc p m`
(`SetForms`); its square is `∑_{Q ⊆ P} setCoeff u R Q * λ(Q)` (`PairExpand`, using
`aloc p m ^ 2 = alp p + bet p * aloc p m` for primes `p`); on the other side
`μ(q) c_q(m) / φ(q) = λ(q.primeFactors)` for squarefree `q` (`RamAll`) and the sum over
squarefree `q ≤ R^2` is reindexed by sets of primes `≤ R` (`CoeffReindex`).
For `q = 1` the coefficient `setCoeff u R ∅` is the diagonal sum `G u R 2` (`SetForms`). -/

noncomputable section
open Finset Real GBLin.ShiftDisp
namespace GBLin.ShiftSel

/-- `aloc p n ^ 2 = alp p + bet p * aloc p n` for `p ≥ 2`. -/
private theorem shiftLocalA_aloc_sq {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    aloc p n ^ 2 = alp p + bet p * aloc p n := by
  have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold aloc alp bet
  split_ifs
  · field_simp
    ring
  · field_simp
    ring

/-- The coefficient of the empty set is the diagonal sum `∑_T (∏_{p∈T} alp p) U(T)^2`. -/
private theorem shiftLocalA_setCoeff_empty (u : ℝ → ℝ) (R : ℕ) :
    setCoeff u R ∅ =
      ∑ T ∈ (Nat.primesLE R).powerset, (∏ p ∈ T, alp p) * setWt u R T ^ 2 := by
  unfold setCoeff pairCoeff
  simp only [Finset.sdiff_empty, Finset.powerset_empty, Finset.sum_singleton,
    Finset.empty_sdiff, Finset.prod_empty, Finset.union_empty, mul_one]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  ring

theorem F_expansion_of (hS : PairExpand) (hRam : RamAll) (hF : SetForms) (hC : CoeffReindex)
    {u : ℝ → ℝ} {R : ℕ} (hR : 2 ≤ R) (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hG : 1 ≤ G u R 2) :
    (∀ n : ℤ, F u R n = ∑ q ∈ (Icc 1 (R ^ 2)).filter Squarefree,
      localCoeff u R q * (ramSum q n.natAbs : ℝ)) ∧ localCoeff u R 1 = 1 := by
  obtain ⟨hB, hG2⟩ := hF u R hR hu
  have hGpos : 0 < G u R 2 := lt_of_lt_of_le one_pos hG
  constructor
  · intro n
    have hsq : ∀ p ∈ Nat.primesLE R,
        aloc p n.natAbs ^ 2 = alp p + bet p * aloc p n.natAbs := fun p hp =>
      shiftLocalA_aloc_sq (Nat.two_le_of_mem_primesLE hp) n.natAbs
    have hexp : (∑ T ∈ (Nat.primesLE R).powerset, setWt u R T * ∏ p ∈ T, aloc p n.natAbs) *
        (∑ T ∈ (Nat.primesLE R).powerset, setWt u R T * ∏ p ∈ T, aloc p n.natAbs) =
        ∑ Q ∈ (Nat.primesLE R).powerset, setCoeff u R Q * ∏ p ∈ Q, aloc p n.natAbs :=
      hS (Nat.primesLE R) (fun p => aloc p n.natAbs) alp bet hsq (setWt u R) (setWt u R)
    have hterm : ∀ q ∈ (Icc 1 (R ^ 2)).filter Squarefree,
        localCoeff u R q * (ramSum q n.natAbs : ℝ) =
          setCoeff u R q.primeFactors * (∏ p ∈ q.primeFactors, aloc p n.natAbs) /
            G u R 2 := by
      intro q hq
      rw [← hRam q n.natAbs (Finset.mem_filter.mp hq).2]
      unfold localCoeff
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
      hC u R hR hu (fun Q => ∏ p ∈ Q, aloc p n.natAbs)]
    unfold F
    rw [hB n.natAbs, sq, hexp]
  · unfold localCoeff
    rw [ArithmeticFunction.moebius_apply_one, Nat.totient_one, Nat.primeFactors_one,
      shiftLocalA_setCoeff_empty, ← hG2]
    simp only [Int.cast_one, Nat.cast_one, div_one, one_mul]
    exact div_self hGpos.ne'

end GBLin.ShiftSel

end

end

/- ShiftLocalB -/
section

/-! #2753, `selberg.md` §5, equation (6), first half, assembly (B): the size bound
`|localCoeff u R q| ≤ C * 3 ^ ω(q) / φ(q)` for squarefree `q ≥ 1` and all large `R`.

The interface statements `PairBound` and `LevelLower` enter as hypotheses. Mertens' product
`∏_{p ≤ R} p/(p-1) ≤ C_H log R` is `GBLin.ShiftDisp.pieceH`. With `P = primesLE R`,
`α = alp ≥ 0`, `β = bet` (`|bet p| ≤ 1` for primes `p`) and `U = V = setWt u R`
(`|setWt u R T| ≤ 1`), `PairBound` gives
`|setCoeff u R q.primeFactors| ≤ 3 ^ ω(q) * ∏_{p ≤ R} (1 + alp p)`, and
`1 + alp p = p/(p-1)`. Division by `G u R 2 ≥ 0.98 log R` gives `C = C_H / 0.98`. -/

open Finset Real GBLin.ShiftDisp
namespace GBLin.ShiftSel

/-- `alp p ≥ 0` for the primes `p ≤ R`. -/
private theorem shiftLocalB_alp_nonneg (R : ℕ) : ∀ p ∈ Nat.primesLE R, 0 ≤ alp p := by
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
  unfold alp
  exact div_nonneg zero_le_one (by linarith)

/-- `|bet p| ≤ 1` for the prime factors `p` of `q`. -/
private theorem shiftLocalB_bet_abs (q : ℕ) : ∀ p ∈ q.primeFactors, |bet p| ≤ 1 := by
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hnn : (0 : ℝ) ≤ (p : ℝ) - 2 := by linarith
  unfold bet
  rw [abs_div, abs_neg, abs_of_nonneg hnn, abs_of_pos hpos, div_le_one₀ hpos]
  linarith

/-- `|setWt u R T| ≤ 1` when `0 ≤ u ≤ 1`. -/
private theorem shiftLocalB_setWt_abs {u : ℝ → ℝ} (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (R : ℕ) :
    ∀ T, |setWt u R T| ≤ 1 := by
  intro T
  unfold setWt
  rw [abs_of_nonneg (h01 _).1]
  exact (h01 _).2

/-- `∏_{p ≤ R} (1 + alp p) = ∏_{p ≤ R} p/(p-1)`. -/
private theorem shiftLocalB_prod_eq (R : ℕ) :
    ∏ p ∈ Nat.primesLE R, (1 + alp p) = ∏ p ∈ Nat.primesLE R, ((p : ℝ) / ((p : ℝ) - 1)) := by
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold alp
  field_simp
  ring

/-- (B) `|localCoeff u R q| ≤ C * 3 ^ ω(q) / φ(q)` for all large `R` and all squarefree
`q ≥ 1`, from `PairBound`, `LevelLower` and Mertens' product. -/
theorem localCoeff_bound_of (hB : PairBound) (hL : LevelLower) {u : ℝ → ℝ}
    (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (h1 : ∀ x : ℝ, 0 ≤ x → x ≤ (0.28568 : ℝ) / 0.2857 → u x = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in Filter.atTop, ∀ q : ℕ, 1 ≤ q → Squarefree q →
      |localCoeff u R q| ≤ C * 3 ^ q.primeFactors.card / (q.totient : ℝ) := by
  obtain ⟨CH, hCH, hH⟩ := pieceH
  refine ⟨CH / 0.98, by positivity, ?_⟩
  filter_upwards [hL u h01 h1, Filter.eventually_ge_atTop 2] with R hG hR
  intro q hq _hsq
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hlog : 0 < Real.log R := Real.log_pos (by linarith)
  have hlogne : Real.log R ≠ 0 := hlog.ne'
  have hG0 : 0 < G u R 2 := lt_of_lt_of_le (by positivity) hG
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφne : (q.totient : ℝ) ≠ 0 := hφ.ne'
  have hμ : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hP : ∏ p ∈ Nat.primesLE R, (1 + alp p) ≤ CH * Real.log R := by
    rw [shiftLocalB_prod_eq]
    exact hH R hR
  have hS : |setCoeff u R q.primeFactors| ≤ 3 ^ q.primeFactors.card * (CH * Real.log R) :=
    (hB (Nat.primesLE R) q.primeFactors alp bet (shiftLocalB_alp_nonneg R)
      (shiftLocalB_bet_abs q) (setWt u R) (setWt u R) (shiftLocalB_setWt_abs h01 R)
      (shiftLocalB_setWt_abs h01 R)).trans (mul_le_mul_of_nonneg_left hP (by positivity))
  unfold localCoeff
  rw [abs_div, abs_mul, abs_div, abs_of_pos hG0, abs_of_pos hφ]
  calc |(ArithmeticFunction.moebius q : ℝ)| / (q.totient : ℝ) * |setCoeff u R q.primeFactors| /
        G u R 2
      ≤ 1 / (q.totient : ℝ) * (3 ^ q.primeFactors.card * (CH * Real.log R)) /
          (0.98 * Real.log R) := by
        gcongr
    _ = CH / 0.98 * 3 ^ q.primeFactors.card / (q.totient : ℝ) := by
        field_simp

end GBLin.ShiftSel

end

/- ShiftLocalC -/
section

/-! #2753, `selberg.md` §5, equation (6), first half: the fixed-local Fourier coefficient
`localCoeff u R q` of `GBLin.ShiftSel.F` tends to `μ(q)/φ(q)` for each fixed squarefree `q`.

The pieces `PairNear`, `SetWtLip`, `SetForms`, `LevelLower` of `ShiftLocalDefs` enter as
hypotheses; Mertens' product bound is `GBLin.ShiftDisp.pieceH` from `ShiftDispMertens`.
The Lipschitz constant of `u` comes from `ContDiff.lipschitzWith_of_hasCompactSupport`.

With `Q = q.primeFactors ⊆ primesLE R` (for `R ≥ q`), adjoining a subset of `Q` moves the
set weight by at most `ε = K (∑_{p∈Q} log p) / log R`, so `PairNear` and the diagonal form
of `G u R 2` give `|setCoeff u R Q - G u R 2| ≤ (3^|Q| + ∏_Q (1 + alp p)) 2 ε ∏_{p≤R} p/(p-1)`,
which is bounded independently of `R`. Since `G u R 2 ≥ 0.98 log R → ∞`, the ratio
`setCoeff u R Q / G u R 2` tends to `1`. The hypothesis `Squarefree q` is kept for the
interface only (the argument does not need it), hence its name `_hsq`. -/

noncomputable section
open Finset Real Filter GBLin.ShiftDisp
open scoped ContDiff Topology

namespace GBLin.ShiftSel

private lemma shiftLocalC_alp_nonneg {p : ℕ} (hp : (2 : ℝ) ≤ p) : 0 ≤ alp p := by
  unfold alp
  exact div_nonneg zero_le_one (by linarith)

private lemma shiftLocalC_bet_abs {p : ℕ} (hp : (2 : ℝ) ≤ p) : |bet p| ≤ 1 := by
  unfold bet
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ h1]
    linarith
  · rw [div_le_iff₀ h1]
    linarith

private lemma shiftLocalC_two_add_bet {p : ℕ} (hp : (2 : ℝ) ≤ p) : 2 + bet p = 1 + alp p := by
  unfold bet alp
  have h1 : (p : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact this.ne'
  field_simp
  ring

private lemma shiftLocalC_one_add_alp {p : ℕ} (hp : (2 : ℝ) ≤ p) :
    1 + alp p = (p : ℝ) / ((p : ℝ) - 1) := by
  unfold alp
  have h1 : (p : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact this.ne'
  field_simp
  ring

private lemma shiftLocalC_two_le_of_primesLE {R p : ℕ} (hp : p ∈ Nat.primesLE R) :
    (2 : ℝ) ≤ p := by
  exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le

private lemma shiftLocalC_two_le_of_primeFactors {q p : ℕ} (hp : p ∈ q.primeFactors) :
    (2 : ℝ) ≤ p := by
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le

/-- The fixed-local coefficient is within a constant of the level, uniformly in `R ≥ max 2 q`. -/
private lemma shiftLocalC_key (hN : PairNear) (hW : SetWtLip) (hF : SetForms)
    {u : ℝ → ℝ} (K : ℝ) (hLip : ∀ x y, |u x - u y| ≤ K * |x - y|) (hK : 0 ≤ K)
    (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (h0 : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (CH : ℝ) (hH : ∀ R : ℕ, 2 ≤ R →
      ∏ p ∈ Nat.primesLE R, ((p : ℝ) / ((p : ℝ) - 1)) ≤ CH * Real.log R)
    (q R : ℕ) (hR : max 2 q ≤ R) :
    |setCoeff u R q.primeFactors - G u R 2| ≤
      (3 ^ q.primeFactors.card + ∏ p ∈ q.primeFactors, (1 + alp p)) *
        (2 * (K * ∑ p ∈ q.primeFactors, Real.log (p : ℝ))) * CH := by
  have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR
  have hRq : q ≤ R := le_trans (le_max_right _ _) hR
  have hR1 : (1 : ℝ) < R := by exact_mod_cast hR2
  have hlogR : 0 < Real.log R := Real.log_pos hR1
  set Q := q.primeFactors with hQ
  set SQ := ∑ p ∈ Q, Real.log (p : ℝ) with hSQ
  have hlogp : ∀ p ∈ Q, 0 ≤ Real.log (p : ℝ) := fun p hp =>
    Real.log_nonneg (by linarith [shiftLocalC_two_le_of_primeFactors hp])
  have hSQ0 : 0 ≤ SQ := Finset.sum_nonneg hlogp
  have hQP : Q ⊆ Nat.primesLE R := by
    intro p hp
    rw [Nat.mem_primesLE]
    exact ⟨le_trans (Nat.le_of_mem_primeFactors hp) hRq, Nat.prime_of_mem_primeFactors hp⟩
  have hU : ∀ T, |setWt u R T| ≤ 1 := by
    intro T
    unfold setWt
    obtain ⟨ha, hb⟩ := h01 ((∑ p ∈ T, Real.log (p : ℝ)) / Real.log R)
    rw [abs_le]
    constructor <;> linarith
  have heps : ∀ t ∈ (Nat.primesLE R \ Q).powerset, ∀ S ∈ Q.powerset,
      |setWt u R (t ∪ S) - setWt u R t| ≤ K * SQ / Real.log R := by
    intro t ht S hS
    rw [Finset.mem_powerset] at ht hS
    have hdisj : Disjoint t S := Disjoint.mono ht hS Finset.sdiff_disjoint
    have h1S : ∀ p ∈ S, 1 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors (hS hp)).one_le
    have hw := hW u K hLip R hR2 t S hdisj h1S
    have hSle : ∑ p ∈ S, Real.log (p : ℝ) ≤ SQ :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun p hp _ => hlogp p hp)
    calc |setWt u R (t ∪ S) - setWt u R t| ≤ K * (∑ p ∈ S, Real.log (p : ℝ)) / Real.log R := hw
      _ ≤ K * SQ / Real.log R := by gcongr
  have hmain := hN (Nat.primesLE R) Q hQP alp bet
    (fun p hp => shiftLocalC_alp_nonneg (shiftLocalC_two_le_of_primesLE hp))
    (fun p hp => shiftLocalC_bet_abs (shiftLocalC_two_le_of_primeFactors hp))
    (fun p hp => shiftLocalC_two_add_bet (shiftLocalC_two_le_of_primeFactors hp))
    (setWt u R) hU (K * SQ / Real.log R) heps
  rw [← (hF u R hR2 h0).2] at hmain
  have hPi : ∏ p ∈ Nat.primesLE R, (1 + alp p) ≤ CH * Real.log R := by
    rw [Finset.prod_congr rfl (fun p hp => shiftLocalC_one_add_alp
      (shiftLocalC_two_le_of_primesLE hp))]
    exact hH R hR2
  have hM0 : 0 ≤ ∏ p ∈ Q, (1 + alp p) := Finset.prod_nonneg (fun p hp => by
    linarith [shiftLocalC_alp_nonneg (shiftLocalC_two_le_of_primeFactors hp)])
  have hfac : 0 ≤ (3 ^ Q.card + ∏ p ∈ Q, (1 + alp p)) * (2 * (K * SQ / Real.log R)) := by
    positivity
  calc |setCoeff u R Q - G u R 2|
      ≤ (3 ^ Q.card + ∏ p ∈ Q, (1 + alp p)) * (2 * (K * SQ / Real.log R)) *
          ∏ p ∈ Nat.primesLE R, (1 + alp p) := hmain
    _ ≤ (3 ^ Q.card + ∏ p ∈ Q, (1 + alp p)) * (2 * (K * SQ / Real.log R)) *
          (CH * Real.log R) := mul_le_mul_of_nonneg_left hPi hfac
    _ = (3 ^ Q.card + ∏ p ∈ Q, (1 + alp p)) * (2 * (K * SQ)) * CH := by
      field_simp

theorem localCoeff_tendsto_of (hN : PairNear) (hW : SetWtLip) (hF : SetForms) (hL : LevelLower)
    {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (h0 : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (h1 : ∀ x : ℝ, 0 ≤ x → x ≤ (0.28568 : ℝ) / 0.2857 → u x = 1)
    {q : ℕ} (_hsq : Squarefree q) :
    Filter.Tendsto (fun R : ℕ => localCoeff u R q) Filter.atTop
      (nhds ((ArithmeticFunction.moebius q : ℝ) / (q.totient : ℝ))) := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hu (by simp)
  have hLip : ∀ x y, |u x - u y| ≤ (K : ℝ) * |x - y| := by
    intro x y
    have := hK.dist_le_mul x y
    rwa [Real.dist_eq, Real.dist_eq] at this
  obtain ⟨CH, _hCH, hH⟩ := pieceH
  set B := (3 ^ q.primeFactors.card + ∏ p ∈ q.primeFactors, (1 + alp p)) *
    (2 * ((K : ℝ) * ∑ p ∈ q.primeFactors, Real.log (p : ℝ))) * CH with hB
  have key : ∀ R : ℕ, max 2 q ≤ R → |setCoeff u R q.primeFactors - G u R 2| ≤ B :=
    fun R hR => shiftLocalC_key hN hW hF (K : ℝ) hLip K.2 h01 h0 CH hH q R hR
  have hlog : Tendsto (fun R : ℕ => Real.log (R : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun R : ℕ => B / ((0.98 : ℝ) * Real.log R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hlog.const_mul_atTop (by norm_num))
  have hratio : Tendsto (fun R : ℕ => setCoeff u R q.primeFactors / G u R 2) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
    filter_upwards [hL u h01 h1, eventually_ge_atTop (max 2 q), hlog.eventually_gt_atTop 0]
      with R hG hR hlogpos
    have hden : 0 < (0.98 : ℝ) * Real.log R := by positivity
    have hGpos : 0 < G u R 2 := lt_of_lt_of_le hden hG
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (key R hR)
    rw [Real.norm_eq_abs, div_sub_one hGpos.ne', abs_div, abs_of_pos hGpos]
    calc |setCoeff u R q.primeFactors - G u R 2| / G u R 2 ≤ B / G u R 2 := by
          gcongr
          exact key R hR
      _ ≤ B / ((0.98 : ℝ) * Real.log R) := by gcongr
  have hlim := hratio.const_mul ((ArithmeticFunction.moebius q : ℝ) / (q.totient : ℝ))
  rw [mul_one] at hlim
  refine hlim.congr (fun R => ?_)
  unfold localCoeff
  ring

end GBLin.ShiftSel

end

end

/- ShiftLocalMain -/
section

/-! #2753, `selberg.md` §5, equation (6), first half, for the fixed-local Fourier
coefficient `localCoeff u R q` of `GBLin.ShiftSel.F` (defined in `ShiftLocalDefs`):

* (A) exact expansion `F u R n = ∑_{q ≤ R^2 squarefree} localCoeff u R q * c_q(|n|)` for all
  `n : ℤ`, with `localCoeff u R 1 = 1`;
* (B) `|localCoeff u R q| ≤ C 3^{ω(q)} / φ(q)` for all large `R`, uniformly in squarefree `q`;
* (C) `localCoeff u R q → μ(q)/φ(q)` as `R → ∞`, for fixed squarefree `q`.

The pieces are proved in `ShiftLocalSquare`, `ShiftLocalForms`, `ShiftLocalReindex`,
`ShiftLocalLevel`, `ShiftLocalNear`, `ShiftLocalBound` and assembled in `ShiftLocalA`,
`ShiftLocalB`, `ShiftLocalC`. -/

noncomputable section
open Finset Real Filter GBLin.ShiftDisp
open scoped ContDiff
namespace GBLin.ShiftSel

/-- (A) Fourier expansion of `F` in integer Ramanujan sums of squarefree moduli `q ≤ R^2`,
and normalisation of the constant coefficient. -/
theorem localCoeff_expansion {u : ℝ → ℝ} {R : ℕ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hG : 1 ≤ G u R 2) :
    (∀ n : ℤ, F u R n = ∑ q ∈ (Icc 1 (R ^ 2)).filter Squarefree,
      localCoeff u R q * (ramSum q n.natAbs : ℝ)) ∧ localCoeff u R 1 = 1 :=
  F_expansion_of pairExpand ramAll setForms coeffReindex hR hu hG

/-- (B) Uniform size bound `|localCoeff u R q| ≤ C 3^{ω(q)} / φ(q)` for all large `R`. -/
theorem localCoeff_bound {u : ℝ → ℝ} (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (h1 : ∀ x : ℝ, 0 ≤ x → x ≤ (0.28568 : ℝ) / 0.2857 → u x = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → Squarefree q →
      |localCoeff u R q| ≤ C * 3 ^ q.primeFactors.card / (q.totient : ℝ) :=
  localCoeff_bound_of pairBound levelLower h01 h1

/-- (C) For fixed squarefree `q`, `localCoeff u R q → μ(q)/φ(q)` as `R → ∞`. -/
theorem localCoeff_tendsto {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (h0 : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (h1 : ∀ x : ℝ, 0 ≤ x → x ≤ (0.28568 : ℝ) / 0.2857 → u x = 1)
    {q : ℕ} (hsq : Squarefree q) :
    Tendsto (fun R : ℕ => localCoeff u R q) atTop
      (nhds ((ArithmeticFunction.moebius q : ℝ) / (q.totient : ℝ))) :=
  localCoeff_tendsto_of pairNear setWtLip setForms levelLower hu hc h01 h0 h1 hsq

/-- (A), (B), (C) together for a fixed smooth cutoff `u`. -/
theorem localCoeff_full {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (h0 : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (h1 : ∀ x : ℝ, 0 ≤ x → x ≤ (0.28568 : ℝ) / 0.2857 → u x = 1) :
    (∀ R : ℕ, 2 ≤ R → 1 ≤ G u R 2 →
      (∀ n : ℤ, F u R n = ∑ q ∈ (Icc 1 (R ^ 2)).filter Squarefree,
        localCoeff u R q * (ramSum q n.natAbs : ℝ)) ∧ localCoeff u R 1 = 1) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → Squarefree q →
      |localCoeff u R q| ≤ C * 3 ^ q.primeFactors.card / (q.totient : ℝ)) ∧
    (∀ q : ℕ, Squarefree q → Tendsto (fun R : ℕ => localCoeff u R q) atTop
      (nhds ((ArithmeticFunction.moebius q : ℝ) / (q.totient : ℝ)))) :=
  ⟨fun _ hR hG => localCoeff_expansion hR h0 hG, localCoeff_bound h01 h1,
    fun _ hsq => localCoeff_tendsto hu hc h01 h0 h1 hsq⟩

end GBLin.ShiftSel

end

end

/- ShiftRamEnergy -/
section

/-! Complete-period control for distinct dyadic translates of the Selberg weight. -/

namespace GBLin.ShiftSel
open Finset Filter
open scoped ContDiff BigOperators

theorem ram_energy_off {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hz : ∀ x, 1 ≤ x → u x = 0)
    (hp : ∀ x, 0 ≤ x → x ≤ (0.28568:ℝ)/0.2857 → u x = 1) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ D : ℕ, Squarefree D → (∀ p : ℕ, p.Prime → p ≤ Y → p ∣ D) →
      ∀ᶠ N : ℕ in atTop, ∀ T : ℕ, 0 < T →
      (∀ q ∈ Icc 1 ((Fiber.cutoffR N)^2), q ∣ T) →
      ∀ m : ℕ, 0 < m → (Real.log N)^3 ≤ 8 * ((d*m:ℕ):ℝ)^4 →
      ∀ a b : ℕ, a ≤ d → b ≤ d → ∀ c : ℤ,
      (𝔼 i : Fin m × Fin m, 𝔼 k : Fin m × Fin m,
        if tupleShift d a b i = tupleShift d a b k then (0:ℝ) else
          ShiftWeight.crt T (F u (Fiber.cutoffR N) - series D (ShiftWeight.modelCoeff D))
            (F u (Fiber.cutoffR N) - series D (ShiftWeight.modelCoeff D))
            (c-tupleShift d a b i) (c-tupleShift d a b k)) ≤ ε := by
  obtain ⟨hA, hB, hC⟩ := localCoeff_full hs hc hu hz hp
  exact ram_energy_off_of hd hε u hu hp (fun R hR hG => (hA R hR hG).1) hB (fun q _ => hC q)

end GBLin.ShiftSel

end

/- ShiftWeightReal -/
section

/-! Interval control of the two-shift mean around the fixed coprimality model. -/

open GBLin.ShiftSel
open scoped ContDiff
namespace GBLin.ShiftWeight

theorem real_weight {d : ℕ} (hd : 0 < d)
    (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hz : ∀ x, 1 ≤ x → u x = 0)
    (hp : ∀ x, 0 ≤ x → x ≤ (0.28568:ℝ)/0.2857 → u x = 1) :
    Fiber.RealWeight u d :=
  real_weight_of hd u hs hc hu hz hp (fun _ hε => ram_energy_off hd hε u hs hc hu hz hp)

end GBLin.ShiftWeight

end
