import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights
import Mathlib

/- TupleSieveEngine -/
section

/-! Selberg expansion for short prime tuples. The algebraic kernel and the
finite CRT estimate are adapted from BeyondSquareRootDiagonalSummandResidues,
modules Core (nu only), CollisionDefs, Collision, RectFibers, RectCRT,
RectExpand and RectApprox. Original Green–Tao sources are credited below.
The estimates are used here only with the one-dimensional interval and a
single sieve modulus for the whole tuple. -/

namespace GBLin.Tuple
open GreenTao

noncomputable def nu (W Z : ℕ) (n : ℤ) : ℝ :=
  selbergG W Z * selbergSum W Z n.natAbs ^ 2

end GBLin.Tuple

/- Adapted from the GreenTao formalization,
   GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms,
   by bebr2, 3d66228a124229649a7c69a2420d669724ac1ba8. -/

namespace GBLin.Tuple
open Finset

/-- Indices whose modulus involves the prime under consideration. -/
def blk7_Sp {σ : Type*} [Fintype σ] (p : ℕ) (f : σ → ℕ × ℕ) : Finset σ :=
  univ.filter (fun s => p ∣ Nat.lcm (f s).1 (f s).2)

end GBLin.Tuple

/- Adapted from bebr2, GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms,
   3d66228a124229649a7c69a2420d669724ac1ba8. We use coordinate-dependent Selberg supports
   and allow a prime-dependent saving of order one or two at collisions. -/

namespace GBLin.Tuple
noncomputable section
open GreenTao Finset BigOperators

/-! ### blk7, part B: collision expansion of the local densities -/

/-- Mobius transform on the Boolean lattice. -/
private def blk7_mob {X : Type*} [DecidableEq X] (g : Finset X → ℝ) (P : Finset X) : ℝ :=
  (-1) ^ P.card * ∑ Q ∈ P.powerset, (-1) ^ Q.card * g Q

private theorem blk7_alt_real {X : Type*} [DecidableEq X] (x : Finset X) :
    ∑ m ∈ x.powerset, ((-1 : ℝ)) ^ m.card = if x = ∅ then 1 else 0 := by
  have h := Finset.sum_powerset_neg_one_pow_card (x := x)
  have h2 : ((∑ m ∈ x.powerset, (-1 : ℤ) ^ m.card : ℤ) : ℝ) =
      ((if x = ∅ then 1 else 0 : ℤ) : ℝ) := by rw [h]
  push_cast at h2
  exact h2

private theorem blk7_alt_sum {X : Type*} [DecidableEq X] {Q' P : Finset X} (h : Q' ⊆ P) :
    ∑ Q ∈ P.powerset.filter (fun Q => Q' ⊆ Q), ((-1 : ℝ)) ^ Q.card =
      (-1) ^ Q'.card * (if P \ Q' = ∅ then 1 else 0) := by
  rw [← blk7_alt_real, Finset.mul_sum]
  symm
  apply Finset.sum_nbij' (fun U => U ∪ Q') (fun Q => Q \ Q')
  · intro U hU
    rw [Finset.mem_powerset] at hU
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.union_subset (hU.trans Finset.sdiff_subset) h, Finset.subset_union_right⟩
  · intro Q hQ
    rw [Finset.mem_filter, Finset.mem_powerset] at hQ
    rw [Finset.mem_powerset]
    exact Finset.sdiff_subset_sdiff hQ.1 (le_refl _)
  · intro U hU
    rw [Finset.mem_powerset] at hU
    exact Finset.union_sdiff_cancel_right
      (Finset.disjoint_of_subset_left hU Finset.sdiff_disjoint)
  · intro Q hQ
    rw [Finset.mem_filter, Finset.mem_powerset] at hQ
    exact Finset.sdiff_union_of_subset hQ.2
  · intro U hU
    rw [Finset.mem_powerset] at hU
    have hdisj : Disjoint U Q' := Finset.disjoint_of_subset_left hU Finset.sdiff_disjoint
    rw [(Finset.card_union_eq_card_add_card).mpr hdisj, pow_add, mul_comm]

/-- Mobius inversion on the Boolean lattice. -/
private theorem blk7_mob_inv {X : Type*} [DecidableEq X] (g : Finset X → ℝ) (P : Finset X) :
    ∑ Q ∈ P.powerset, blk7_mob g Q = g P := by
  unfold blk7_mob
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := P.powerset)
    (s' := fun Q' => P.powerset.filter (fun Q => Q' ⊆ Q))]
  · rw [Finset.sum_eq_single P]
    · rw [← Finset.sum_mul, blk7_alt_sum (le_refl P), Finset.sdiff_self]
      simp only [↓reduceIte, mul_one]
      rw [← mul_assoc, ← mul_pow]
      norm_num
    · intro Q' hQ' hne
      rw [Finset.mem_powerset] at hQ'
      rw [← Finset.sum_mul, blk7_alt_sum hQ']
      have : P \ Q' ≠ ∅ := by
        intro h'
        exact hne (Finset.Subset.antisymm hQ' (Finset.sdiff_eq_empty_iff_subset.mp h'))
      simp only [this, ↓reduceIte, mul_zero, zero_mul]
    · intro h'
      exact absurd (Finset.mem_powerset_self P) h'
  · intro Q Q'
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨hQ, hQ'⟩
      exact ⟨⟨hQ, hQ'⟩, hQ'.trans hQ⟩
    · rintro ⟨⟨hQ, hQ'⟩, _⟩
      exact ⟨hQ, hQ'⟩

section Coll
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private def blk7_sel (ε : Bool) (q : ℕ × ℕ) : ℕ := cond ε q.2 q.1

/-- Divisibility pattern of the tuple `f` at `p`. -/
private def blk7_pat (p : ℕ) (f : σ → ℕ × ℕ) : Finset (σ × Bool) :=
  univ.filter (fun x => p ∣ blk7_sel x.2 (f x.1))

private theorem blk7_Sp_eq_image {p : ℕ} (hp : p.Prime) (f : σ → ℕ × ℕ) :
    blk7_Sp p f = (blk7_pat p f).image Prod.fst := by
  ext s
  simp only [blk7_Sp, blk7_pat, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  rw [Nat.Prime.dvd_lcm hp]
  constructor
  · rintro (h | h)
    · exact ⟨(s, false), h, rfl⟩
    · exact ⟨(s, true), h, rfl⟩
  · rintro ⟨⟨s', ε⟩, h, rfl⟩
    cases ε
    · exact Or.inl h
    · exact Or.inr h

/-- Local weight relative to the independent model. -/
private def blk7_beta (α : ℕ → Finset σ → ℝ) (p : ℕ) (A : Finset σ) : ℝ :=
  α p A * (p : ℝ) ^ A.card

/-- Mobius coefficients of the local weight on divisibility patterns. -/
private def blk7_hc (α : ℕ → Finset σ → ℝ) (p : ℕ) (Q : Finset (σ × Bool)) : ℝ :=
  blk7_mob (fun Q' => blk7_beta α p (Q'.image Prod.fst)) Q

omit [Fintype σ] [DecidableEq σ] in
private theorem blk7_beta_small {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (hα0 : α p ∅ = 1) (hα1 : ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    {A : Finset σ} (hA : A.card ≤ 1) :
    blk7_beta α p A = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold blk7_beta
  interval_cases h : A.card
  · rw [Finset.card_eq_zero.mp h, hα0]
    simp
  · rw [hα1 A h]
    field_simp

omit [Fintype σ] [DecidableEq σ] in
private theorem blk7_beta_big {α : ℕ → Finset σ → ℝ} {p e : ℕ} (hp : p.Prime)
    (hα2 : ∀ A : Finset σ, 2 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / p ^ e) {A : Finset σ}
    (hA : 2 ≤ A.card) :
    0 ≤ blk7_beta α p A ∧ blk7_beta α p A ≤ (p : ℝ) ^ A.card / p ^ e := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨h0, h1⟩ := hα2 A hA
  unfold blk7_beta
  refine ⟨mul_nonneg h0 (by positivity), ?_⟩
  calc α p A * (p : ℝ) ^ A.card ≤ 1 / p ^ e * (p : ℝ) ^ A.card :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (p : ℝ) ^ A.card / p ^ e := by ring

omit [Fintype σ] in
private theorem blk7_hc_empty (α : ℕ → Finset σ → ℝ) (p : ℕ) (hα0 : α p ∅ = 1) :
    blk7_hc α p ∅ = 1 := by
  simp [blk7_hc, blk7_mob, blk7_beta, hα0]

omit [Fintype σ] in
private theorem blk7_hc_zero {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (hα0 : α p ∅ = 1) (hα1 : ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    {Q : Finset (σ × Bool)}
    (hQ : Q ≠ ∅) (hQ2 : (Q.image Prod.fst).card ≤ 1) : blk7_hc α p Q = 0 := by
  unfold blk7_hc blk7_mob
  have h1 : ∀ Q' ∈ Q.powerset, ((-1 : ℝ)) ^ Q'.card * blk7_beta α p (Q'.image Prod.fst) =
      (-1) ^ Q'.card := by
    intro Q' hQ'
    rw [Finset.mem_powerset] at hQ'
    rw [blk7_beta_small hp hα0 hα1
      ((Finset.card_le_card (Finset.image_subset_image hQ')).trans hQ2), mul_one]
  rw [Finset.sum_congr rfl h1, blk7_alt_real]
  simp [hQ]

omit [Fintype σ] in
private theorem blk7_hc_abs {α : ℕ → Finset σ → ℝ} {p e : ℕ} (hp : p.Prime) (he : e ≤ 2)
    (hα0 : α p ∅ = 1) (hα1 : ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ A : Finset σ, 2 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / p ^ e)
    {Q : Finset (σ × Bool)} (hQ3 : 2 ≤ (Q.image Prod.fst).card) :
    |blk7_hc α p Q| ≤ 2 ^ Q.card * ((p : ℝ) ^ (Q.image Prod.fst).card / p ^ e) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  set B := (p : ℝ) ^ (Q.image Prod.fst).card / p ^ e with hB
  have hB1 : 1 ≤ B := by
    rw [hB, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ hp1 (by omega)
  have hbd : ∀ Q' ∈ Q.powerset, |((-1 : ℝ)) ^ Q'.card * blk7_beta α p (Q'.image Prod.fst)| ≤
      B := by
    intro Q' hQ'
    rw [Finset.mem_powerset] at hQ'
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hsub : (Q'.image Prod.fst).card ≤ (Q.image Prod.fst).card :=
      Finset.card_le_card (Finset.image_subset_image hQ')
    rcases le_or_gt (Q'.image Prod.fst).card 1 with h2 | h3
    · rw [blk7_beta_small hp hα0 hα1 h2, abs_one]
      exact hB1
    · obtain ⟨b0, b1⟩ := blk7_beta_big hp hα2 (A := Q'.image Prod.fst) h3
      rw [abs_of_nonneg b0]
      refine b1.trans ?_
      rw [hB]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ hp1 hsub
  unfold blk7_hc blk7_mob
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc |∑ Q' ∈ Q.powerset, ((-1 : ℝ)) ^ Q'.card * blk7_beta α p (Q'.image Prod.fst)|
      ≤ ∑ Q' ∈ Q.powerset, |((-1 : ℝ)) ^ Q'.card * blk7_beta α p (Q'.image Prod.fst)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _Q' ∈ Q.powerset, B := Finset.sum_le_sum hbd
    _ = 2 ^ Q.card * B := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
        push_cast
        ring

/-- The weighted Mobius coefficients have total mass at most `1 + 36^m / p^e`. -/
private theorem blk7_hc_sum {α : ℕ → Finset σ → ℝ} {p e : ℕ} (hp : p.Prime) (he : e ≤ 2)
    (hα0 : α p ∅ = 1) (hα1 : ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ A : Finset σ, 2 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / p ^ e) :
    ∑ Q : Finset (σ × Bool), |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card ≤
      1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hterm : ∀ Q : Finset (σ × Bool), Q ≠ ∅ →
      |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card ≤
        2 ^ Q.card * (4 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e := by
    intro Q hQ
    have hcard : (Q.image Prod.fst).card ≤ Fintype.card σ := Finset.card_le_univ _
    rcases le_or_gt (Q.image Prod.fst).card 1 with h2 | h3
    · rw [blk7_hc_zero hp hα0 hα1 hQ h2, abs_zero, zero_mul]
      positivity
    · have := blk7_hc_abs hp he hα0 hα1 hα2 (Q := Q) h3
      calc |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card
          ≤ 2 ^ Q.card * ((p : ℝ) ^ (Q.image Prod.fst).card / p ^ e) *
              (4 / (p : ℝ)) ^ (Q.image Prod.fst).card :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = 2 ^ Q.card * (4 : ℝ) ^ (Q.image Prod.fst).card / (p : ℝ) ^ e := by
            rw [div_pow]
            field_simp
        _ ≤ 2 ^ Q.card * (4 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_right₀ (by norm_num) hcard
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (σ × Bool)))]
  rw [blk7_hc_empty α p hα0, abs_one, Finset.image_empty, Finset.card_empty, pow_zero,
    mul_one]
  gcongr
  calc ∑ Q ∈ univ.erase (∅ : Finset (σ × Bool)),
        |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card
      ≤ ∑ Q ∈ univ.erase (∅ : Finset (σ × Bool)),
          2 ^ Q.card * (4 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e :=
        Finset.sum_le_sum (fun Q hQ => hterm Q (Finset.ne_of_mem_erase hQ))
    _ ≤ ∑ Q : Finset (σ × Bool), 2 ^ Q.card * (4 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => by positivity)
    _ = (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e := by
        rw [← Finset.sum_div, ← Finset.sum_mul]
        have h3 : ∑ Q : Finset (σ × Bool), (2 : ℝ) ^ Q.card = 3 ^ Fintype.card (σ × Bool) := by
          have := Finset.sum_pow_mul_eq_add_pow (2 : ℝ) 1 (univ : Finset (σ × Bool))
          simp only [one_pow, mul_one, Finset.powerset_univ] at this
          rw [this, Finset.card_univ]
          norm_num
        rw [h3, Fintype.card_prod, Fintype.card_bool, pow_mul, ← pow_mul,
          mul_comm (Fintype.card σ) 2, pow_mul, ← mul_pow]
        norm_num

/-- Expansion of the local weight along the divisibility pattern. -/
private theorem blk7_beta_expand {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (f : σ → ℕ × ℕ) :
    blk7_beta α p (blk7_Sp p f) =
      ∑ Q : Finset (σ × Bool), blk7_hc α p Q * (if Q ⊆ blk7_pat p f then 1 else 0) := by
  rw [blk7_Sp_eq_image hp f]
  rw [← blk7_mob_inv (fun Q' => blk7_beta α p (Q'.image Prod.fst)) (blk7_pat p f)]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext Q
  simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem blk7_sq_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  have ha0 := ha.ne_zero
  have hb0 := hb.ne_zero
  have hl0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  rw [Nat.squarefree_iff_factorization_le_one hl0, Nat.factorization_lcm ha0 hb0]
  intro p
  rw [Finsupp.sup_apply]
  exact max_le ((Nat.squarefree_iff_factorization_le_one ha0).mp ha p)
    ((Nat.squarefree_iff_factorization_le_one hb0).mp hb p)

private theorem blk7_supp_sq {W R d : ℕ} (hd : d ∈ selbergSupp W R) : Squarefree d := by
  simp only [selbergSupp, Finset.mem_filter] at hd
  exact hd.2.1

/-- `∏_p α_p = (∏_s 1 / lcm) * ∏_p β_p`. -/
private theorem blk7_alpha_prod (W : σ → ℕ) (R : ℕ) (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s, ∀ d ∈ selbergSupp (W s) R, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (α : ℕ → Finset σ → ℝ) (f : σ → ℕ × ℕ)
    (hf : f ∈ Fintype.piFinset (fun s : σ => selbergSupp (W s) R ×ˢ selbergSupp (W s) R)) :
    ∏ p ∈ Pr, α p (blk7_Sp p f) =
      (∏ s, (1 : ℝ) / (Nat.lcm (f s).1 (f s).2 : ℝ)) * ∏ p ∈ Pr, blk7_beta α p (blk7_Sp p f) := by
  have hfs : ∀ s, (f s).1 ∈ selbergSupp (W s) R ∧ (f s).2 ∈ selbergSupp (W s) R := by
    intro s
    have := Fintype.mem_piFinset.mp hf s
    exact Finset.mem_product.mp this
  have hlcm : ∀ s, ∏ p ∈ Pr.filter (fun p => p ∣ Nat.lcm (f s).1 (f s).2), p =
      Nat.lcm (f s).1 (f s).2 := by
    intro s
    have hsq := blk7_sq_lcm (blk7_supp_sq (hfs s).1) (blk7_supp_sq (hfs s).2)
    have : Pr.filter (fun p => p ∣ Nat.lcm (f s).1 (f s).2) =
        (Nat.lcm (f s).1 (f s).2).primeFactors := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpn⟩
        exact ⟨hPr p hp, hpn, hsq.ne_zero⟩
      · rintro ⟨hp, hpn, _⟩
        refine ⟨?_, hpn⟩
        rcases (Nat.Prime.dvd_lcm hp).mp hpn with h | h
        · exact hcov s _ (hfs s).1 p hp h
        · exact hcov s _ (hfs s).2 p hp h
    rw [this, Nat.prod_primeFactors_of_squarefree hsq]
  have h1 : ∀ p ∈ Pr, α p (blk7_Sp p f) =
      blk7_beta α p (blk7_Sp p f) * ((1 : ℝ) / p) ^ (blk7_Sp p f).card := by
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hPr p hp).ne_zero
    unfold blk7_beta
    rw [mul_assoc, ← mul_pow, mul_one_div_cancel hp0, one_pow, mul_one]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, mul_comm]
  congr 1
  have h2 : ∀ p ∈ Pr, ((1 : ℝ) / p) ^ (blk7_Sp p f).card = ∏ _s ∈ blk7_Sp p f, (1 : ℝ) / p :=
    fun p _ => (Finset.prod_const _).symm
  rw [Finset.prod_congr rfl h2]
  rw [Finset.prod_comm' (t' := (univ : Finset σ))
    (s' := fun s => Pr.filter (fun p => p ∣ Nat.lcm (f s).1 (f s).2))]
  · apply Finset.prod_congr rfl
    intro s _
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, hlcm s]
  · intro p s
    simp only [blk7_Sp, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto

section Fam
variable {Pr : Finset ℕ}

/-- The squarefree modulus attached to a family of patterns. -/
private def blk7_aQ (Fm : ↥Pr → Finset (σ × Bool)) (s : σ) (ε : Bool) : ℕ :=
  ∏ p ∈ univ.filter (fun p : ↥Pr => (s, ε) ∈ Fm p), (p : ℕ)

private theorem blk7_prod_sub_dvd (hPr : ∀ p ∈ Pr, p.Prime) (X : Finset ↥Pr) (n : ℕ) :
    (∏ p ∈ X, (p : ℕ)) ∣ n ↔ ∀ p ∈ X, (p : ℕ) ∣ n := by
  constructor
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem (fun q : ↥Pr => (q : ℕ)) hp) h
  · intro h
    have e : ∏ p ∈ X, (p : ℕ) = ∏ q ∈ X.map (Function.Embedding.subtype _), q := by
      rw [Finset.prod_map]
      rfl
    rw [e]
    apply Finset.prod_primes_dvd
    · intro a ha
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp ha
      exact (hPr p p.2).prime
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ha
      exact h p hp

private theorem blk7_prod_sub_ne (hPr : ∀ p ∈ Pr, p.Prime) (X : Finset ↥Pr) :
    (∏ p ∈ X, (p : ℕ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p _ => (hPr p p.2).ne_zero)

private theorem blk7_prime_dvd_sub (hPr : ∀ p ∈ Pr, p.Prime) (X : Finset ↥Pr) {q : ℕ}
    (hq : q.Prime) : q ∣ ∏ p ∈ X, (p : ℕ) ↔ ∃ p ∈ X, (p : ℕ) = q := by
  rw [Prime.dvd_finsetProd_iff hq.prime]
  constructor
  · rintro ⟨p, hp, hqp⟩
    exact ⟨p, hp, ((Nat.prime_dvd_prime_iff_eq hq (hPr p p.2)).mp hqp).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, dvd_refl _⟩

/-- All patterns are realised iff the attached moduli divide. -/
private theorem blk7_pat_iff (hPr : ∀ p ∈ Pr, p.Prime) (Fm : ↥Pr → Finset (σ × Bool))
    (f : σ → ℕ × ℕ) :
    (∀ p : ↥Pr, Fm p ⊆ blk7_pat (p : ℕ) f) ↔
      ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2 := by
  have key : ∀ s ε, blk7_aQ Fm s ε ∣ blk7_sel ε (f s) ↔
      ∀ p : ↥Pr, (s, ε) ∈ Fm p → (p : ℕ) ∣ blk7_sel ε (f s) := by
    intro s ε
    rw [blk7_aQ, blk7_prod_sub_dvd hPr]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h s
    have k0 := (key s false).mpr (fun p hp => by
      have := h p hp
      simp only [blk7_pat, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this)
    have k1 := (key s true).mpr (fun p hp => by
      have := h p hp
      simp only [blk7_pat, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this)
    exact ⟨k0, k1⟩
  · intro h p x hx
    simp only [blk7_pat, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨s, ε⟩ := x
    cases ε
    · exact (key s false).mp (h s).1 p hx
    · exact (key s true).mp (h s).2 p hx

omit [Fintype σ] in
/-- Restricted bilinear sums for the moduli attached to a family. -/
private theorem blk7_T_bound (W R : ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (Fm : ↥Pr → Finset (σ × Bool)) (s : σ) :
    |∑ d ∈ (selbergSupp W R).filter (fun d => blk7_aQ Fm s false ∣ d),
      ∑ d' ∈ (selbergSupp W R).filter (fun d' => blk7_aQ Fm s true ∣ d'),
        selbergLam W R d * selbergLam W R d' / (Nat.lcm d d' : ℝ)| ≤
      (1 / selbergG W R) * ∏ p : ↥Pr,
        (if (s, false) ∈ Fm p ∨ (s, true) ∈ Fm p then 4 / ((p : ℕ) : ℝ) else 1) := by
  refine (selberg_restricted_le W R _ _).trans (le_of_eq ?_)
  congr 1
  set a := blk7_aQ Fm s false
  set a' := blk7_aQ Fm s true
  have ha0 : a ≠ 0 := blk7_prod_sub_ne hPr _
  have ha'0 : a' ≠ 0 := blk7_prod_sub_ne hPr _
  have hpf : (Nat.lcm a a').primeFactors =
      (univ.filter (fun p : ↥Pr => (s, false) ∈ Fm p ∨ (s, true) ∈ Fm p)).map
        (Function.Embedding.subtype _) := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hq, hdvd, _⟩
      rcases (Nat.Prime.dvd_lcm hq).mp hdvd with h | h
      · obtain ⟨p, hp, rfl⟩ := (blk7_prime_dvd_sub hPr _ hq).mp h
        exact ⟨p, Or.inl (Finset.mem_filter.mp hp).2, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := (blk7_prime_dvd_sub hPr _ hq).mp h
        exact ⟨p, Or.inr (Finset.mem_filter.mp hp).2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨hPr p p.2, ?_, Nat.lcm_ne_zero ha0 ha'0⟩
      rw [Nat.Prime.dvd_lcm (hPr p p.2)]
      rcases hp with h | h
      · left
        exact (blk7_prime_dvd_sub hPr _ (hPr p p.2)).mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
      · right
        exact (blk7_prime_dvd_sub hPr _ (hPr p p.2)).mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  rw [hpf, Finset.prod_map, ← Finset.prod_filter]
  rfl

end Fam

/-- Expansion with the same local bounds for all patterns, including unused ones. -/
theorem mixedCollisionAll (W : σ → ℕ) (R : ℕ) (hR : 1 ≤ R) (Pr : Finset ℕ)
    (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s, ∀ d ∈ selbergSupp (W s) R, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (α : ℕ → Finset σ → ℝ) (e : ℕ → ℕ) (he : ∀ p ∈ Pr, e p ≤ 2)
    (hα0 : ∀ p ∈ Pr, α p ∅ = 1)
    (hα1 : ∀ p ∈ Pr, ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ p ∈ Pr, ∀ A : Finset σ, 2 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / (p : ℝ) ^ e p) :
    |(∏ s, selbergG (W s) R) *
        ∑ f ∈ Fintype.piFinset (fun s : σ => selbergSupp (W s) R ×ˢ selbergSupp (W s) R),
          (∏ s, selbergLam (W s) R (f s).1 * selbergLam (W s) R (f s).2) *
            ∏ p ∈ Pr, α p (blk7_Sp p f) - 1| ≤
      ∏ p ∈ Pr, (1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e p) - 1 := by
  set G := ∏ s, selbergG (W s) R with hG
  have hGpos : 0 < G := Finset.prod_pos (fun s _ => selbergG_pos (W s) R hR)
  have hGinv : (∏ s, (1 : ℝ) / selbergG (W s) R) = 1 / G := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, hG]
  set T : σ → ℕ → ℕ → ℝ := fun s a a' =>
    ∑ d ∈ (selbergSupp (W s) R).filter (fun d => a ∣ d), ∑ d' ∈ (selbergSupp (W s) R).filter (fun d' => a' ∣ d'),
      selbergLam (W s) R d * selbergLam (W s) R d' / (Nat.lcm d d' : ℝ) with hT
  -- the family term
  set τ : (↥Pr → Finset (σ × Bool)) → ℝ := fun Fm =>
    G * ((∏ p : ↥Pr, blk7_hc α (p : ℕ) (Fm p)) *
      ∏ s, T s (blk7_aQ Fm s false) (blk7_aQ Fm s true)) with hτ
  -- step 1: expansion of each summand
  have step1 : ∀ f ∈ Fintype.piFinset (fun s : σ => selbergSupp (W s) R ×ˢ selbergSupp (W s) R),
      (∏ s, selbergLam (W s) R (f s).1 * selbergLam (W s) R (f s).2) * ∏ p ∈ Pr, α p (blk7_Sp p f) =
        ∑ Fm : ↥Pr → Finset (σ × Bool), (∏ p : ↥Pr, blk7_hc α (p : ℕ) (Fm p)) *
          ∏ s, (selbergLam (W s) R (f s).1 * selbergLam (W s) R (f s).2 /
            (Nat.lcm (f s).1 (f s).2 : ℝ) *
              ((if blk7_aQ Fm s false ∣ (f s).1 then 1 else 0) *
                (if blk7_aQ Fm s true ∣ (f s).2 then 1 else 0))) := by
    intro f hf
    rw [blk7_alpha_prod W R Pr hPr hcov α f hf, ← Finset.prod_coe_sort Pr]
    have e1 : ∏ p : ↥Pr, blk7_beta α (p : ℕ) (blk7_Sp (p : ℕ) f) =
        ∑ Fm : ↥Pr → Finset (σ × Bool), (∏ p : ↥Pr, blk7_hc α (p : ℕ) (Fm p)) *
          (if ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2
            then 1 else 0) := by
      rw [Finset.prod_congr rfl (fun (p : ↥Pr) _ => blk7_beta_expand (hPr (p : ℕ) p.2) f),
        Finset.prod_univ_sum, Fintype.piFinset_univ]
      apply Finset.sum_congr rfl
      intro Fm _
      rw [Finset.prod_mul_distrib, Finset.prod_boole]
      congr 1
      have hiff : (∀ p ∈ (univ : Finset ↥Pr), Fm p ⊆ blk7_pat (p : ℕ) f) ↔
          ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2 := by
        rw [← blk7_pat_iff hPr Fm f]
        simp only [Finset.mem_univ, true_imp_iff]
      by_cases hc : ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
    rw [e1, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Fm _
    have e2 : ∏ s, (selbergLam (W s) R (f s).1 * selbergLam (W s) R (f s).2 /
          (Nat.lcm (f s).1 (f s).2 : ℝ) *
            ((if blk7_aQ Fm s false ∣ (f s).1 then 1 else 0) *
              (if blk7_aQ Fm s true ∣ (f s).2 then 1 else 0))) =
        (∏ s, selbergLam (W s) R (f s).1 * selbergLam (W s) R (f s).2) *
          (∏ s, (1 : ℝ) / (Nat.lcm (f s).1 (f s).2 : ℝ)) *
          (if ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2
            then 1 else 0) := by
      by_cases hc : ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2
      · rw [ite_eq_left hc, mul_one, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro s _
        rw [ite_eq_left (hc s).1, ite_eq_left (hc s).2]
        ring
      · rw [ite_eq_right hc, mul_zero]
        obtain ⟨s, hs⟩ := not_forall.mp hc
        apply Finset.prod_eq_zero (Finset.mem_univ s)
        by_cases h1 : blk7_aQ Fm s false ∣ (f s).1
        · have h2 : ¬ blk7_aQ Fm s true ∣ (f s).2 := fun h2 => hs ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
    rw [e2]
    ring
  -- step 2: exchange and factor the sum over tuples
  have step2 : G * ∑ f ∈ Fintype.piFinset (fun s : σ => selbergSupp (W s) R ×ˢ selbergSupp (W s) R),
      (∏ s, selbergLam (W s) R (f s).1 * selbergLam (W s) R (f s).2) * ∏ p ∈ Pr, α p (blk7_Sp p f) =
        ∑ Fm : ↥Pr → Finset (σ × Bool), τ Fm := by
    rw [Finset.sum_congr rfl step1, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Fm _
    rw [hτ]
    dsimp only
    rw [← Finset.mul_sum]
    congr 2
    have e3 : ∀ s, T s (blk7_aQ Fm s false) (blk7_aQ Fm s true) =
        ∑ q ∈ selbergSupp (W s) R ×ˢ selbergSupp (W s) R, selbergLam (W s) R q.1 * selbergLam (W s) R q.2 /
          (Nat.lcm q.1 q.2 : ℝ) * ((if blk7_aQ Fm s false ∣ q.1 then 1 else 0) *
            (if blk7_aQ Fm s true ∣ q.2 then 1 else 0)) := by
      intro s
      rw [hT]
      dsimp only
      rw [Finset.sum_product]
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h1 : blk7_aQ Fm s false ∣ d
      · simp only [h1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl
        intro d' _
        by_cases h2 : blk7_aQ Fm s true ∣ d' <;> simp [h2]
      · simp [h1]
    rw [Finset.prod_congr rfl (fun s _ => e3 s), Finset.prod_univ_sum]
  -- step 3: the empty family gives exactly 1
  have hT11 : ∀ s, T s 1 1 = 1 / selbergG (W s) R := by
    intro s
    rw [hT]
    dsimp only
    simp only [one_dvd, Finset.filter_true_of_mem, implies_true]
    exact selberg_quadform (W s) R hR
  have hempty : τ (fun _ => ∅) = 1 := by
    rw [hτ]
    dsimp only
    have ha : ∀ s ε, blk7_aQ (Pr := Pr) (fun _ => (∅ : Finset (σ × Bool))) s ε = 1 := by
      intro s ε
      simp [blk7_aQ]
    simp only [ha, hT11]
    rw [Finset.prod_congr rfl (fun (p : ↥Pr) _ => blk7_hc_empty α (p : ℕ) (hα0 (p : ℕ) p.2)),
      Finset.prod_const_one, one_mul, hGinv, mul_one_div_cancel hGpos.ne']
  -- step 4: each family term is bounded by the product of the local masses
  set cc : ℕ → Finset (σ × Bool) → ℝ := fun p Q =>
    |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card with hcc
  have hbound : ∀ Fm : ↥Pr → Finset (σ × Bool), |τ Fm| ≤ ∏ p : ↥Pr, cc (p : ℕ) (Fm p) := by
    intro Fm
    rw [hτ]
    dsimp only
    have hTs : ∀ s, |T s (blk7_aQ Fm s false) (blk7_aQ Fm s true)| ≤
        (1 / selbergG (W s) R) * ∏ p : ↥Pr,
          (if (s, false) ∈ Fm p ∨ (s, true) ∈ Fm p then 4 / ((p : ℕ) : ℝ) else 1) :=
      fun s => blk7_T_bound (W s) R hPr Fm s
    have hprodT : |∏ s, T s (blk7_aQ Fm s false) (blk7_aQ Fm s true)| ≤
        (1 / G) * ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card := by
      rw [Finset.abs_prod]
      calc ∏ s, |T s (blk7_aQ Fm s false) (blk7_aQ Fm s true)|
          ≤ ∏ s, ((1 / selbergG (W s) R) * ∏ p : ↥Pr,
              (if (s, false) ∈ Fm p ∨ (s, true) ∈ Fm p then 4 / ((p : ℕ) : ℝ) else 1)) :=
            Finset.prod_le_prod₀ (fun s _ => abs_nonneg _) (fun s _ => hTs s)
        _ = (1 / G) * ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card := by
            rw [Finset.prod_mul_distrib, hGinv, Finset.prod_comm]
            congr 1
            apply Finset.prod_congr rfl
            intro p _
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            congr 1
            congr 1
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro (h | h)
              · exact ⟨(s, false), h, rfl⟩
              · exact ⟨(s, true), h, rfl⟩
            · rintro ⟨⟨s', ε⟩, h, rfl⟩
              cases ε
              · exact Or.inl h
              · exact Or.inr h
    rw [abs_mul, abs_mul, abs_of_pos hGpos, Finset.abs_prod]
    calc G * ((∏ p : ↥Pr, |blk7_hc α (p : ℕ) (Fm p)|) *
          |∏ s, T s (blk7_aQ Fm s false) (blk7_aQ Fm s true)|)
        ≤ G * ((∏ p : ↥Pr, |blk7_hc α (p : ℕ) (Fm p)|) *
          ((1 / G) * ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card)) := by
          gcongr
      _ = ∏ p : ↥Pr, cc (p : ℕ) (Fm p) := by
          rw [hcc]
          dsimp only
          rw [Finset.prod_mul_distrib]
          have : G * (1 / G) = 1 := mul_one_div_cancel hGpos.ne'
          calc G * ((∏ p : ↥Pr, |blk7_hc α (p : ℕ) (Fm p)|) *
                ((1 / G) * ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card))
              = (G * (1 / G)) * ((∏ p : ↥Pr, |blk7_hc α (p : ℕ) (Fm p)|) *
                  ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card) := by ring
            _ = _ := by rw [this, one_mul]
  -- step 5: sum up
  have hsumc : ∑ Fm : ↥Pr → Finset (σ × Bool), ∏ p : ↥Pr, cc (p : ℕ) (Fm p) =
      ∏ p : ↥Pr, ∑ Q : Finset (σ × Bool), cc (p : ℕ) Q := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have hcc0 : ∏ p : ↥Pr, cc (p : ℕ) ∅ = 1 := by
    apply Finset.prod_eq_one
    intro p _
    rw [hcc]
    dsimp only
    rw [blk7_hc_empty α (p : ℕ) (hα0 p p.2), abs_one, Finset.image_empty, Finset.card_empty,
      pow_zero, mul_one]
  have hcc_le : ∏ p : ↥Pr, ∑ Q : Finset (σ × Bool), cc (p : ℕ) Q ≤
      ∏ p ∈ Pr, (1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e p) := by
    rw [← Finset.prod_coe_sort Pr]
    apply Finset.prod_le_prod₀
    · intro p _
      exact Finset.sum_nonneg (fun Q _ => by rw [hcc]; positivity)
    · intro p _
      exact blk7_hc_sum (hPr p p.2) (he p p.2) (hα0 p p.2) (hα1 p p.2) (hα2 p p.2)
  rw [step2, ← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => (∅ : Finset (σ × Bool)))),
    hempty, add_sub_cancel_left]
  calc |∑ Fm ∈ univ.erase (fun _ => (∅ : Finset (σ × Bool))), τ Fm|
      ≤ ∑ Fm ∈ univ.erase (fun _ => (∅ : Finset (σ × Bool))), |τ Fm| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ Fm ∈ univ.erase (fun _ => (∅ : Finset (σ × Bool))), ∏ p : ↥Pr, cc (p : ℕ) (Fm p) :=
        Finset.sum_le_sum (fun Fm _ => hbound Fm)
    _ = ∑ Fm : ↥Pr → Finset (σ × Bool), ∏ p : ↥Pr, cc (p : ℕ) (Fm p) - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => (∅ : Finset (σ × Bool)))),
          hcc0, add_sub_cancel_left]
    _ ≤ ∏ p ∈ Pr, (1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e p) - 1 := by
        rw [hsumc]
        linarith [hcc_le]

end Coll
end
end GBLin.Tuple

/- Adapted from Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms
   (lines 172-275), originally by bebr2. Generalized from `[0, L)^ι` to rectangular products of
   arbitrary integer intervals `Icc a b`. -/

namespace GBLin.Tuple

open Finset

/-- One-dimensional fibres of the reduction map on `[0, L)`. -/
private theorem fib1_range (D L : ℕ) [NeZero D] (r : ZMod D) :
    L / D ≤ ((range L).filter (fun n : ℕ => (n : ZMod D) = r)).card ∧
      ((range L).filter (fun n : ℕ => (n : ZMod D) = r)).card ≤ L / D + 1 := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hr := ZMod.val_lt r
  have key : ∀ n : ℕ, (n : ZMod D) = r ↔ n % D = r.val := by
    intro n
    constructor
    · intro h
      rw [← h, ZMod.val_natCast]
    · intro h
      rw [← ZMod.natCast_zmod_val r, ZMod.natCast_eq_natCast_iff', h,
        Nat.mod_eq_of_lt hr]
  constructor
  · have h := Finset.card_le_card_of_injOn (s := range (L / D))
      (t := (range L).filter (fun n : ℕ => (n : ZMod D) = r)) (fun u => r.val + D * u) ?_ ?_
    · simpa using h
    · intro u hu
      simp only [Finset.coe_range, Set.mem_Iio] at hu
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · have h1 : D * (u + 1) ≤ D * (L / D) := Nat.mul_le_mul_left D hu
        have h2 : D * (L / D) ≤ L := Nat.mul_div_le L D
        nlinarith
      · rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · intro u _ u' _ h
      simp only at h
      exact Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel h)
  · have h := Finset.card_le_card_of_injOn (t := range (L / D + 1))
      (s := (range L).filter (fun n : ℕ => (n : ZMod D) = r)) (fun n => n / D) ?_ ?_
    · simpa using h
    · intro n hn
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn
      simp only [Finset.coe_range, Set.mem_Iio]
      have := Nat.div_le_div_right (c := D) hn.1.le
      omega
    · intro n hn n' hn' h
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn hn'
      simp only at h
      have e1 := Nat.mod_add_div n D
      have e2 := Nat.mod_add_div n' D
      rw [(key n).mp hn.2] at e1
      rw [(key n').mp hn'.2] at e2
      rw [← e1, ← e2, h]

/-- One-dimensional fibres of the reduction map on an integer interval `Icc a b`. -/
private theorem fib1_Icc (D : ℕ) [NeZero D] (a b : ℤ) (r : ZMod D) :
    (Icc a b).card / D ≤ ((Icc a b).filter (fun z : ℤ => (z : ZMod D) = r)).card ∧
      ((Icc a b).filter (fun z : ℤ => (z : ZMod D) = r)).card ≤ (Icc a b).card / D + 1 := by
  have hcard : ((Icc a b).filter (fun z : ℤ => (z : ZMod D) = r)).card =
      ((range (Icc a b).card).filter
        (fun n : ℕ => (n : ZMod D) = r - (a : ZMod D))).card := by
    refine Finset.card_bij (fun z _ => (z - a).toNat) ?_ ?_ ?_
    · intro z hz
      simp only [mem_filter, mem_Icc, mem_range, Int.card_Icc] at hz ⊢
      refine ⟨?_, ?_⟩
      · omega
      · have hza : (((z - a).toNat : ℕ) : ℤ) = z - a := Int.toNat_of_nonneg (by omega)
        calc (((z - a).toNat : ℕ) : ZMod D)
            = (((((z - a).toNat : ℕ) : ℤ)) : ZMod D) := by norm_cast
          _ = ((z - a : ℤ) : ZMod D) := by rw [hza]
          _ = (z : ZMod D) - (a : ZMod D) := by push_cast; rfl
          _ = r - (a : ZMod D) := by rw [hz.2]
    · intro z₁ hz₁ z₂ hz₂ h
      simp only [mem_filter, mem_Icc] at hz₁ hz₂
      omega
    · intro n hn
      simp only [mem_filter, mem_range, Int.card_Icc] at hn
      refine ⟨a + (n : ℤ), ?_, by omega⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      push_cast
      rw [hn.2]
      ring
  rw [hcard]
  exact fib1_range D (Icc a b).card (r - (a : ZMod D))

/-- Sums over rectangular boxes of integer intervals of functions of residues mod `D`,
sandwiched by the full residue sum. -/
theorem rectFibers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ℕ) [NeZero D] (I : ι → Finset ℤ)
    (hI : ∀ i, ∃ a b : ℤ, I i = Icc a b)
    (F : (ι → ZMod D) → ℝ) (hF : ∀ r, 0 ≤ F r) :
    (∏ i, (((I i).card / D : ℕ) : ℝ)) * ∑ r, F r ≤
        ∑ y ∈ Fintype.piFinset I, F (fun i => (y i : ZMod D)) ∧
      ∑ y ∈ Fintype.piFinset I, F (fun i => (y i : ZMod D)) ≤
        (∏ i, ((((I i).card / D : ℕ) : ℝ) + 1)) * ∑ r, F r := by
  set c : (ι → ℤ) → (ι → ZMod D) := fun y i => (y i : ZMod D) with hc
  have hfib : ∀ r : ι → ZMod D,
      ((Fintype.piFinset I).filter (fun y => c y = r)).card =
        ∏ i, ((I i).filter (fun z : ℤ => (z : ZMod D) = r i)).card := by
    intro r
    rw [← Fintype.card_piFinset]
    congr 1
    ext y
    simp only [Finset.mem_filter, Fintype.mem_piFinset, hc, funext_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1 i, h2 i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  have hsum : ∑ y ∈ Fintype.piFinset I, F (c y) =
      ∑ r, F r * (((Fintype.piFinset I).filter (fun y => c y = r)).card : ℝ) := by
    rw [← Finset.sum_fiberwise (Fintype.piFinset I) c]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hlo : ∀ r, (∏ i, (((I i).card / D : ℕ) : ℝ)) ≤
      (((Fintype.piFinset I).filter (fun y => c y = r)).card : ℝ) := by
    intro r
    rw [hfib r, Nat.cast_prod]
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      obtain ⟨a, b, hab⟩ := hI i
      rw [hab]
      exact_mod_cast (fib1_Icc D a b (r i)).1
  have hhi : ∀ r, (((Fintype.piFinset I).filter (fun y => c y = r)).card : ℝ) ≤
      ∏ i, ((((I i).card / D : ℕ) : ℝ) + 1) := by
    intro r
    rw [hfib r, Nat.cast_prod]
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      obtain ⟨a, b, hab⟩ := hI i
      rw [hab]
      exact_mod_cast (fib1_Icc D a b (r i)).2
  rw [hsum]
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hlo r) (hF r)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [mul_comm (∏ i, ((((I i).card / D : ℕ) : ℝ) + 1))]
    exact mul_le_mul_of_nonneg_left (hhi r) (hF r)

end GBLin.Tuple

/- CRT and scalar estimates adapted from the contributors of
   GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms.
   Here the sides have independent lengths and arbitrary signed endpoints. -/
namespace GBLin.Tuple
open Finset
open scoped BigOperators
noncomputable section

/-- Chinese remainder theorem for sums of products of local factors. -/
private theorem blk7_crt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (p : ℕ) → (ι → ZMod p) → ℝ) (S : ℕ → ℝ) :
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, ∀ [NeZero p], ∑ z : ι → ZMod p, c p z = S p) →
      ∀ (D : ℕ) [NeZero D], D = ∏ p ∈ P, p →
        ∑ r : ι → ZMod D, ∏ p ∈ P, c p (fun i => (((r i).val : ℕ) : ZMod p)) =
          ∏ p ∈ P, S p := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _ _ D _ hD
    simp only [Finset.prod_empty] at hD ⊢
    subst hD
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, one_pow,
      one_smul]
  | insert p P hpP ih =>
    intro hP hS D _ hD
    rw [Finset.prod_insert hpP] at hD
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hS' : ∀ q ∈ P, ∀ [NeZero q], ∑ z : ι → ZMod q, c q z = S q :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have : NeZero p := ⟨hp.ne_zero⟩
    have hSp : ∑ z : ι → ZMod p, c p z = S p := hS p (Finset.mem_insert_self p P)
    set D' := ∏ q ∈ P, q with hD'
    have hD'0 : D' ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hP' q hq).ne_zero)
    have : NeZero D' := ⟨hD'0⟩
    have hcop : Nat.Coprime p D' := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp (hP' q hq)).mpr (fun h => hpP (h ▸ hq))
    subst hD
    have hcrt : ∀ x : ZMod (p * D'),
        ZMod.chineseRemainder hcop x = (((x.val : ℕ) : ZMod p), ((x.val : ℕ) : ZMod D')) := by
      intro x
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]
      exact Prod.ext (Prod.fst_natCast _) (Prod.snd_natCast _)
    let E : (ι → ZMod (p * D')) ≃ (ι → ZMod p) × (ι → ZMod D') :=
      (Equiv.piCongrRight (fun _ => (ZMod.chineseRemainder hcop).toEquiv)).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)
    have hE : ∀ r : ι → ZMod (p * D'), E r =
        ((fun i => (((r i).val : ℕ) : ZMod p)), (fun i => (((r i).val : ℕ) : ZMod D'))) := by
      intro r
      ext i
      · show (ZMod.chineseRemainder hcop (r i)).1 = _
        rw [hcrt]
      · show (ZMod.chineseRemainder hcop (r i)).2 = _
        rw [hcrt]
    rw [Fintype.sum_equiv E _
      (fun w => c p w.1 * ∏ q ∈ P, c q (fun i => (((w.2 i).val : ℕ) : ZMod q)))]
    · rw [Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum, hSp, ih hP' hS' D' rfl, Finset.prod_insert hpP]
    · intro r
      rw [hE r, Finset.prod_insert hpP]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      congr 1
      funext i
      rw [ZMod.val_natCast]
      apply (ZMod.natCast_eq_natCast_iff' _ _ q).mpr
      have hqD : q ∣ D' := Finset.dvd_prod_of_mem (fun q : ℕ => q) hq
      exact (Nat.mod_mod_of_dvd _ hqD).symm

/-- `(1 + a)^n ≤ 1 + (2^n - 1) a` on `[0, 1]`. -/
private theorem blk7_pow_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    (1 + a) ^ n ≤ 1 + (2 ^ n - 1) * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have ha2 : a * a ≤ a := by nlinarith
    calc (1 + a) ^ (n + 1) = (1 + a) ^ n * (1 + a) := pow_succ _ _
      _ ≤ (1 + (2 ^ n - 1) * a) * (1 + a) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + a + (2 ^ n - 1) * a + (2 ^ n - 1) * (a * a) := by ring
      _ ≤ 1 + a + (2 ^ n - 1) * a + (2 ^ n - 1) * a := by nlinarith
      _ = 1 + (2 ^ (n + 1) - 1) * a := by rw [pow_succ]; ring

private theorem sideError {D M L : ℕ} (hD : 0 < D) (hM : 1 ≤ M) (hL : M ≤ L) :
    1 - (D : ℝ) / M ≤ ((L / D : ℕ) : ℝ) * D / L ∧
    ((((L / D : ℕ) : ℝ) + 1) * D / L) ≤ 1 + (D : ℝ) / M := by
  have hmp : 0 < (M : ℝ) := by exact_mod_cast hM
  have hlp : 0 < (L : ℝ) := by exact_mod_cast le_trans hM hL
  have hq1 : ((L / D : ℕ) : ℝ) * D ≤ L := by exact_mod_cast Nat.div_mul_le_self L D
  have hq2 : (L : ℝ) < ((L / D : ℕ) : ℝ) * D + D := by
    exact_mod_cast Nat.lt_div_mul_add (a := L) hD
  have hdl : (D : ℝ) / L ≤ (D : ℝ) / M :=
    div_le_div_of_nonneg_left (by positivity) hmp (by exact_mod_cast hL)
  constructor
  · refine (sub_le_sub_left hdl 1).trans ?_
    rw [le_div_iff₀ hlp, sub_mul, div_mul_cancel₀ _ hlp.ne']
    linarith
  · refine le_trans ?_ (add_le_add_right hdl 1)
    rw [div_le_iff₀ hlp, add_mul, add_mul, div_mul_cancel₀ _ hlp.ne']
    linarith

private theorem ratioProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (I : ι → Finset ℤ) (x : ℝ) (D : ℕ) :
    (∏ i, u i * (D : ℝ) / (I i).card) * x =
      (∏ i, u i) * ((D : ℝ) ^ Fintype.card ι * x) / (Fintype.piFinset I).card := by
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_piFinset, Nat.cast_prod]
  ring

/-- CRT error for independent translated intervals. -/
theorem rectCRT {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) (hM : 1 ≤ M)
    (I : ι → Finset ℤ) (hI : ∀ i, ∃ a b : ℤ, I i = Icc a b)
    (hl : ∀ i, M ≤ (I i).card)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (c : (p : ℕ) → (ι → ZMod p) → ℝ)
    (hc : ∀ p z, 0 ≤ c p z ∧ c p z ≤ 1) (S : ℕ → ℝ)
    (hS : ∀ p ∈ P, ∀ [NeZero p], ∑ z : ι → ZMod p, c p z = S p) :
    |(𝔼 y ∈ Fintype.piFinset I, ∏ p ∈ P, c p (fun i => (y i : ZMod p))) -
        ∏ p ∈ P, (S p / (p : ℝ) ^ Fintype.card ι)| ≤
      2 ^ Fintype.card ι * (∏ p ∈ P, (p : ℝ)) / M := by
  rw [Finset.expect_eq_sum_div_card]
  set t := Fintype.card ι with ht
  set D := ∏ p ∈ P, p with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hP q hq).ne_zero)
  have : NeZero D := ⟨hD0⟩
  have hDR : (D : ℝ) = ∏ p ∈ P, (p : ℝ) := by rw [hD, Nat.cast_prod]
  rw [← hDR]
  set x := ∏ p ∈ P, (S p / (p : ℝ) ^ t) with hx
  have hpos : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ t := fun p hp => by
    have := (hP p hp).pos
    positivity
  have hsum_le : ∀ p ∈ P, 0 ≤ S p ∧ S p ≤ (p : ℝ) ^ t := by
    intro p hp
    have : NeZero p := ⟨(hP p hp).ne_zero⟩
    rw [← hS p hp]
    refine ⟨Finset.sum_nonneg (fun z _ => (hc p z).1), ?_⟩
    calc ∑ z : ι → ZMod p, c p z ≤ ∑ _z : ι → ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum (fun z _ => (hc p z).2)
      _ = (p : ℝ) ^ t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
            mul_one]
          push_cast
          rfl
  have hx0 : 0 ≤ x := Finset.prod_nonneg (fun p hp =>
    div_nonneg (hsum_le p hp).1 (hpos p hp).le)
  have hx1 : x ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro p hp
      exact div_nonneg (hsum_le p hp).1 (hpos p hp).le
    · intro p hp
      rw [div_le_one (hpos p hp)]
      exact (hsum_le p hp).2
  set F : (ι → ZMod D) → ℝ := fun r => ∏ p ∈ P, c p (fun i => (((r i).val : ℕ) : ZMod p))
    with hF
  have hF0 : ∀ r, 0 ≤ F r := fun r => Finset.prod_nonneg (fun p _ => (hc p _).1)
  have hFy : ∀ y : ι → ℤ, F (fun i => (y i : ZMod D)) =
      ∏ p ∈ P, c p (fun i => (y i : ZMod p)) := by
    intro y
    apply Finset.prod_congr rfl
    intro p hp
    congr 1
    funext i
    rw [ZMod.natCast_val, ZMod.cast_intCast (Finset.dvd_prod_of_mem _ hp)]
  have hFsum : ∑ r, F r = (D : ℝ) ^ t * x := by
    rw [hF, blk7_crt c S P hP hS D hD, hx, hDR, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    field_simp [(hpos p hp).ne']
  obtain ⟨hlo, hhi⟩ := rectFibers D I hI F hF0
  set B := ∑ y ∈ Fintype.piFinset I, ∏ p ∈ P, c p (fun i => (y i : ZMod p)) with hB
  have hB' : ∑ y ∈ Fintype.piFinset I, F (fun i => (y i : ZMod D)) = B :=
    Finset.sum_congr rfl (fun y _ => hFy y)
  rw [hB', hFsum] at hlo hhi
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun y _ => Finset.prod_nonneg (fun p _ => (hc p _).1))
  have hBL : B ≤ ((Fintype.piFinset I).card : ℝ) := by
    calc B ≤ ∑ _y ∈ Fintype.piFinset I, (1 : ℝ) :=
          Finset.sum_le_sum (fun _ _ =>
            Finset.prod_le_one₀ (fun p _ => (hc p _).1) (fun p _ => (hc p _).2))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hdp := Nat.pos_of_ne_zero hD0
  have hcard : 0 < ((Fintype.piFinset I).card : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    apply Finset.prod_pos
    intro i _
    exact_mod_cast hM.trans (hl i)
  rw [abs_le, mul_div_assoc]
  rcases le_or_gt D M with hDM | hDM
  · have hy : (D : ℝ) / M ≤ 1 := (div_le_one hMp).mpr (by exact_mod_cast hDM)
    have hy0 : 0 ≤ (D : ℝ) / M := by positivity
    have htle : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
    have hsid := fun i => sideError hdp hM (hl i)
    constructor
    · have hb : 1 - t * ((D : ℝ) / M) ≤ (1 - (D : ℝ) / M) ^ t := by
        have := one_add_mul_le_pow (a := -((D : ℝ) / M)) (by linarith) t
        simp only [mul_neg, ← sub_eq_add_neg] at this
        exact this
      have el : (1 - (D : ℝ) / M) ^ t ≤
          ∏ i, (((I i).card / D : ℕ) : ℝ) * D / (I i).card := by
        rw [ht, ← Finset.card_univ (α := ι), ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun i _ => (hsid i).1)
      have bl := mul_le_mul_of_nonneg_right (hb.trans el) hx0
      rw [ratioProd (fun i => (((I i).card / D : ℕ) : ℝ)) I x D] at bl
      have bl' := bl.trans (div_le_div_of_nonneg_right hlo hcard.le)
      have hyx := mul_le_mul_of_nonneg_left hx1
        (show (0:ℝ) ≤ t * ((D:ℝ)/M) by positivity)
      linarith [mul_le_mul_of_nonneg_right htle hy0]
    · have eu : (∏ i, ((((I i).card / D : ℕ) : ℝ) + 1) * D / (I i).card) ≤
          (1 + (D : ℝ) / M) ^ t := by
        rw [ht, ← Finset.card_univ (α := ι), ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => (hsid i).2)
      have bu := mul_le_mul_of_nonneg_right
        (eu.trans (blk7_pow_le ((D:ℝ)/M) hy0 hy t)) hx0
      rw [ratioProd (fun i => (((I i).card / D : ℕ) : ℝ) + 1) I x D] at bu
      have bu' := (div_le_div_of_nonneg_right hhi hcard.le).trans bu
      have hyx := mul_le_mul_of_nonneg_left hx1 (mul_nonneg (sub_nonneg.mpr h2t) hy0)
      linarith
  · have h1 : 1 ≤ (D : ℝ) / M := by
      rw [le_div_iff₀ hMp, one_mul]
      exact_mod_cast hDM.le
    have hb' := (div_le_one hcard).mpr hBL
    have hb0 := div_nonneg hB0 hcard.le
    have h2 := one_le_mul_of_one_le_of_one_le h2t h1
    constructor <;> linarith

end
end GBLin.Tuple

/- The Selberg expansion, squarefree and modulus bounds are adapted from the
   contributors of GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms.
   The supports vary with the index, and the arguments are signed. -/
namespace GBLin.Tuple
noncomputable section
open Finset GreenTao
open scoped BigOperators

variable {ι σ : Type*}

theorem primeCover (W : σ → ℕ) (Z : ℕ) (Pr : Finset ℕ)
    (hPr : ∀ s, ∀ p, p.Prime → p ≤ Z → ¬ p ∣ W s → p ∈ Pr) :
    ∀ s, ∀ d ∈ selbergSupp (W s) Z, ∀ p, p.Prime → p ∣ d → p ∈ Pr := by
  intro s d hd p hp hpd
  simp only [selbergSupp, Finset.mem_filter, Finset.mem_Icc] at hd
  apply hPr s p hp ((Nat.le_of_dvd hd.1.1 hpd).trans hd.1.2)
  intro h
  have hdiv := Nat.dvd_gcd hpd h
  rw [Nat.Coprime.gcd_eq_one hd.2.2] at hdiv
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one hdiv)

namespace Rect

theorem supp_mem {W Z d : ℕ} :
    d ∈ selbergSupp W Z ↔ (1 ≤ d ∧ d ≤ Z) ∧ Squarefree d ∧ Nat.Coprime d W := by
  simp only [selbergSupp, Finset.mem_filter, Finset.mem_Icc]

theorem supp_card (W Z : ℕ) : (selbergSupp W Z).card ≤ Z := by
  calc (selbergSupp W Z).card ≤ (Finset.Icc 1 Z).card := Finset.card_filter_le _ _
    _ = Z := by rw [Nat.card_Icc]; omega

theorem G_le (W Z : ℕ) : selbergG W Z ≤ Z := by
  have h : selbergG W Z = ∑ d ∈ selbergSupp W Z, (1 : ℝ) / (d.totient : ℝ) := rfl
  rw [h]
  calc ∑ d ∈ selbergSupp W Z, 1 / (d.totient : ℝ) ≤ ∑ _d ∈ selbergSupp W Z, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd0 : 0 < d := (supp_mem.mp hd).1.1
        have : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
        rw [div_le_one (by linarith)]
        exact this
    _ = ((selbergSupp W Z).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ Z := by exact_mod_cast supp_card W Z

private theorem sqf_dvd {d M : ℕ} (hd : Squarefree d)
    (h : ∀ q, q.Prime → q ∣ d → q ∣ M) : d ∣ M := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  apply Finset.prod_primes_dvd
  · intro q hq
    exact (Nat.prime_of_mem_primeFactors hq).prime
  · intro q hq
    exact h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

private theorem square (W Z n : ℕ) :
    selbergSum W Z n ^ 2 =
      ∑ q ∈ selbergSupp W Z ×ˢ selbergSupp W Z,
        selbergLam W Z q.1 * selbergLam W Z q.2 * (if q.1 ∣ n ∧ q.2 ∣ n then 1 else 0) := by
  rw [selbergSum, sq, Finset.sum_mul_sum, Finset.sum_product, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h1 : d ∣ n
  · simp only [h1, ↓reduceIte, true_and]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d' _
    by_cases h2 : d' ∣ n <;> simp [h2]
  · simp [h1]

variable [Fintype σ]

def active (Pr : Finset ℕ) (f : σ → ℕ × ℕ) : Finset ℕ :=
  Pr.filter (fun p => (blk7_Sp p f).Nonempty)

def wt (W : σ → ℕ) (Z : ℕ) (f : σ → ℕ × ℕ) : ℝ :=
  ∏ s, selbergLam (W s) Z (f s).1 * selbergLam (W s) Z (f s).2

def scale (W : σ → ℕ) (Z : ℕ) : ℝ :=
  ∏ s, selbergG (W s) Z

def test (Lp : (p : ℕ) → σ → (ι → ZMod p) → ZMod p)
    (f : σ → ℕ × ℕ) (p : ℕ) (z : ι → ZMod p) : ℝ :=
  if ∀ s ∈ blk7_Sp p f, Lp p s z = 0 then 1 else 0

variable [DecidableEq σ]

def choices (W : σ → ℕ) (Z : ℕ) : Finset (σ → ℕ × ℕ) :=
  Fintype.piFinset (fun s => selbergSupp (W s) Z ×ˢ selbergSupp (W s) Z)

variable {W : σ → ℕ} {Z : ℕ} {f : σ → ℕ × ℕ}

theorem mem (hf : f ∈ choices W Z) (s : σ) :
    (f s).1 ∈ selbergSupp (W s) Z ∧ (f s).2 ∈ selbergSupp (W s) Z :=
  Finset.mem_product.mp (Fintype.mem_piFinset.mp hf s)

theorem allowed (hf : f ∈ choices W Z) {p : ℕ} (hp : p.Prime) :
    ∀ s ∈ blk7_Sp p f, ¬ p ∣ W s := by
  intro s hs h
  have hcop := fun {n : ℕ} (hn : n ∈ selbergSupp (W s) Z) (hd : p ∣ n) => by
    have hdiv := Nat.dvd_gcd hd h
    rw [Nat.Coprime.gcd_eq_one (supp_mem.mp hn).2.2] at hdiv
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one hdiv)
  rcases (Nat.Prime.dvd_lcm hp).mp (Finset.mem_filter.mp hs).2 with h1 | h2
  · exact hcop (mem hf s).1 h1
  · exact hcop (mem hf s).2 h2

private theorem ind_conv (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s, ∀ d ∈ selbergSupp (W s) Z, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (L : σ → (ι → ℤ) → ℤ) (Lp : (p : ℕ) → σ → (ι → ZMod p) → ZMod p)
    (hcast : ∀ p ∈ Pr, ∀ s y, (L s y : ZMod p) = Lp p s (fun i => (y i : ZMod p)))
    (y : ι → ℤ) (hf : f ∈ choices W Z) :
    (if ∀ s, (f s).1 ∣ (L s y).natAbs ∧ (f s).2 ∣ (L s y).natAbs then (1 : ℝ) else 0) =
      ∏ p ∈ active Pr f, test Lp f p (fun i => (y i : ZMod p)) := by
  have hloc : ∀ p ∈ Pr, ∀ s, Lp p s (fun i => (y i : ZMod p)) = 0 ↔ p ∣ (L s y).natAbs := by
    intro p hp s
    rw [← hcast p hp s y, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  have hiff : (∀ s, (f s).1 ∣ (L s y).natAbs ∧ (f s).2 ∣ (L s y).natAbs) ↔
      ∀ p ∈ active Pr f, ∀ s ∈ blk7_Sp p f,
        Lp p s (fun i => (y i : ZMod p)) = 0 := by
    constructor
    · intro h p hp s hs
      have hpP := (Finset.mem_filter.mp hp).1
      rw [hloc p hpP]
      rcases (Nat.Prime.dvd_lcm (hPr p hpP)).mp (Finset.mem_filter.mp hs).2 with h1 | h1
      · exact dvd_trans h1 (h s).1
      · exact dvd_trans h1 (h s).2
    · intro h s
      have key : ∀ q, q.Prime → q ∣ Nat.lcm (f s).1 (f s).2 → q ∣ (L s y).natAbs := by
        intro q hq hql
        have hqP : q ∈ Pr := by
          rcases (Nat.Prime.dvd_lcm hq).mp hql with h1 | h1
          · exact hcov s _ (mem hf s).1 q hq h1
          · exact hcov s _ (mem hf s).2 q hq h1
        have hsq : s ∈ blk7_Sp q f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hql⟩
        have hq' : q ∈ active Pr f := Finset.mem_filter.mpr ⟨hqP, ⟨s, hsq⟩⟩
        exact (hloc q hqP s).mp (h q hq' s hsq)
      constructor
      · exact sqf_dvd (supp_mem.mp (mem hf s).1).2.1
          (fun q hq hqd => key q hq (dvd_trans hqd (Nat.dvd_lcm_left _ _)))
      · exact sqf_dvd (supp_mem.mp (mem hf s).2).2.1
          (fun q hq hqd => key q hq (dvd_trans hqd (Nat.dvd_lcm_right _ _)))
  by_cases h : ∀ s, (f s).1 ∣ (L s y).natAbs ∧ (f s).2 ∣ (L s y).natAbs
  · rw [ite_eq_left h]
    symm
    exact Finset.prod_eq_one (fun p hp => ite_eq_left (hiff.mp h p hp))
  · rw [ite_eq_right h]
    have hn := mt hiff.mpr h
    rw [not_forall] at hn
    obtain ⟨p, hp⟩ := hn
    obtain ⟨hp, hn⟩ := not_forall.mp hp
    symm
    exact Finset.prod_eq_zero hp (ite_eq_right hn)

theorem expand (W : σ → ℕ) (Z : ℕ)
    (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s, ∀ d ∈ selbergSupp (W s) Z, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (L : σ → (ι → ℤ) → ℤ) (Lp : (p : ℕ) → σ → (ι → ZMod p) → ZMod p)
    (hcast : ∀ p ∈ Pr, ∀ s y, (L s y : ZMod p) = Lp p s (fun i => (y i : ZMod p)))
    (y : ι → ℤ) :
    (∏ s, nu (W s) Z (L s y)) = scale W Z *
      ∑ f ∈ choices W Z, wt W Z f *
        ∏ p ∈ active Pr f, test Lp f p (fun i => (y i : ZMod p)) := by
  unfold nu
  simp_rw [square]
  rw [Finset.prod_mul_distrib, Finset.prod_univ_sum]
  unfold scale choices
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  rw [Finset.prod_mul_distrib, Finset.prod_boole, ← ind_conv Pr hPr hcov L Lp hcast y hf]
  simp only [Finset.mem_univ, true_imp_iff, wt]

theorem modulus (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime) (hf : f ∈ choices W Z) :
    ∏ p ∈ active Pr f, (p : ℝ) ≤ (Z : ℝ) ^ (2 * Fintype.card σ) := by
  have hdvd : ∏ p ∈ active Pr f, p ∣ ∏ s, Nat.lcm (f s).1 (f s).2 := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (hPr p (Finset.mem_filter.mp hp).1).prime
    · intro p hp
      obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hp).2
      exact dvd_trans (Finset.mem_filter.mp hs).2
        (Finset.dvd_prod_of_mem (fun s => Nat.lcm (f s).1 (f s).2) (Finset.mem_univ s))
  have hne : ∏ s, Nat.lcm (f s).1 (f s).2 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro s _
    apply Nat.lcm_ne_zero
    · exact Nat.ne_of_gt (supp_mem.mp (mem hf s).1).1.1
    · exact Nat.ne_of_gt (supp_mem.mp (mem hf s).2).1.1
  have hle : ∏ s, Nat.lcm (f s).1 (f s).2 ≤ ∏ _s : σ, Z * Z := by
    apply Finset.prod_le_prod
    intro s _
    calc Nat.lcm (f s).1 (f s).2 ≤ (f s).1 * (f s).2 := by
          apply Nat.le_of_dvd _ (Nat.lcm_dvd_mul _ _)
          exact Nat.mul_pos (supp_mem.mp (mem hf s).1).1.1 (supp_mem.mp (mem hf s).2).1.1
      _ ≤ Z * Z := Nat.mul_le_mul (supp_mem.mp (mem hf s).1).1.2
          (supp_mem.mp (mem hf s).2).1.2
  rw [Finset.prod_const, Finset.card_univ, ← sq, ← pow_mul] at hle
  rw [← Nat.cast_prod]
  exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd).trans hle

theorem card (W : σ → ℕ) (Z : ℕ) :
    ((choices W Z).card : ℝ) ≤ (Z : ℝ) ^ (2 * Fintype.card σ) := by
  have h : (choices W Z).card ≤ ∏ _s : σ, Z ^ 2 := by
    rw [choices, Fintype.card_piFinset]
    apply Finset.prod_le_prod
    intro s _
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul (supp_card _ _) (supp_card _ _)
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul] at h
  exact_mod_cast h

end Rect

def rectMain [Fintype σ] [DecidableEq σ] (W : σ → ℕ) (Z : ℕ) (Pr : Finset ℕ)
    (α : ℕ → Finset σ → ℝ) : ℝ :=
    (∏ s, selbergG (W s) Z) *
        ∑ f ∈ Fintype.piFinset (fun s : σ => selbergSupp (W s) Z ×ˢ selbergSupp (W s) Z),
          (∏ s, selbergLam (W s) Z (f s).1 * selbergLam (W s) Z (f s).2) *
            ∏ p ∈ Pr, α p (blk7_Sp p f)

end
end GBLin.Tuple

/- Rectangular averaging of the expansion from RectExpand. The error bookkeeping
   follows the contributors of GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms. -/
namespace GBLin.Tuple
noncomputable section
open Finset GreenTao
open scoped BigOperators

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
namespace Rect

omit [DecidableEq σ] in
private theorem wt_le (W : σ → ℕ) (Z : ℕ) (f : σ → ℕ × ℕ) : |wt W Z f| ≤ 1 := by
  rw [wt, Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro s _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_selbergLam_le_one _ _ _)).trans
    (abs_selbergLam_le_one _ _ _)

omit [DecidableEq σ] in
private theorem scale_le (W : σ → ℕ) (Z : ℕ) : scale W Z ≤ (Z : ℝ)^Fintype.card σ := by
  rw [scale, ← Finset.card_univ (α := σ), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => selbergG_nonneg _ _) (fun _ _ => G_le _ _)

private theorem avg_term {W : σ → ℕ} {Z : ℕ}
    (M : ℕ) (hM : 1 ≤ M) (I : ι → Finset ℤ)
    (hI : ∀ i, ∃ a b : ℤ, I i = Icc a b) (hl : ∀ i, M ≤ (I i).card)
    (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (Lp : (p : ℕ) → σ → (ι → ZMod p) → ZMod p) (α : ℕ → Finset σ → ℝ)
    (hα : ∀ p ∈ Pr, ∀ [NeZero p], ∀ A : Finset σ, (∀ s ∈ A, ¬ p ∣ W s) →
      ((univ.filter (fun z => ∀ s ∈ A, Lp p s z = 0)).card : ℝ) /
        (p:ℝ)^Fintype.card ι = α p A)
    {f : σ → ℕ × ℕ} (hf : f ∈ choices W Z) :
    |(𝔼 y ∈ Fintype.piFinset I, ∏ p ∈ active Pr f, test Lp f p (fun i => (y i : ZMod p))) -
      ∏ p ∈ Pr, α p (blk7_Sp p f)| ≤ 2^Fintype.card ι * (Z:ℝ)^(2 * Fintype.card σ) / M := by
  let S := fun p => α p (blk7_Sp p f) * (p:ℝ)^Fintype.card ι
  have hp' : ∀ p ∈ active Pr f, p.Prime := fun p h => hPr p (Finset.mem_filter.mp h).1
  have hc : ∀ p z, 0 ≤ test Lp f p z ∧ test Lp f p z ≤ 1 := by
    intro p z
    unfold test
    split <;> norm_num
  have hS : ∀ p ∈ active Pr f, ∀ [NeZero p], ∑ z, test Lp f p z = S p := by
    intro p hp _
    have h := hα p (Finset.mem_filter.mp hp).1 (blk7_Sp p f) (allowed hf (hp' p hp))
    have hp0 : (p:ℝ)^Fintype.card ι ≠ 0 := pow_ne_zero _ (by exact_mod_cast (hp' p hp).ne_zero)
    rw [div_eq_iff hp0] at h
    unfold S
    rw [← h]
    let A := fun z => ∀ s ∈ blk7_Sp p f, Lp p s z = 0
    trans ∑ z ∈ univ.filter A, (1:ℝ)
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases ha : A z
      · exact (ite_eq_left ha).trans (ite_eq_left ha).symm
      · exact (ite_eq_right ha).trans (ite_eq_right ha).symm
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h := rectCRT M hM I hI hl (active Pr f) hp' (test Lp f) hc S hS
  have hprod : (∏ p ∈ active Pr f, S p / (p:ℝ)^Fintype.card ι) =
      ∏ p ∈ Pr, α p (blk7_Sp p f) := by
    trans ∏ p ∈ active Pr f, α p (blk7_Sp p f)
    · apply Finset.prod_congr rfl
      intro p hp
      have hp0 := (hp' p hp).pos
      exact mul_div_cancel_right₀ _ (by positivity)
    · apply Finset.prod_subset (Finset.filter_subset _ _)
      intro p hp hnot
      have hemp : blk7_Sp p f = ∅ := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hp, Finset.nonempty_iff_ne_empty.mpr hne⟩)
      have hp0 := (hPr p hp).pos
      have : NeZero p := ⟨hp0.ne'⟩
      rw [hemp, ← hα p hp ∅ (by simp)]
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
        Finset.card_univ, Fintype.card_fun, ZMod.card, Nat.cast_pow]
      exact div_self (by positivity)
  rw [hprod] at h
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (modulus Pr hPr hf) (by positivity)) (by positivity))

end Rect
open Rect

theorem rectApprox (W : σ → ℕ) (Z M : ℕ) (hZ : 1 ≤ Z) (hM : 1 ≤ M)
    (I : ι → Finset ℤ) (hI : ∀ i, ∃ a b : ℤ, I i = Icc a b)
    (hl : ∀ i, M ≤ (I i).card)
    (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s, ∀ d ∈ selbergSupp (W s) Z, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (L : σ → (ι → ℤ) → ℤ) (Lp : (p : ℕ) → σ → (ι → ZMod p) → ZMod p)
    (hcast : ∀ p ∈ Pr, ∀ s y, (L s y : ZMod p) = Lp p s (fun i => (y i : ZMod p)))
    (α : ℕ → Finset σ → ℝ)
    (hα : ∀ p ∈ Pr, ∀ [NeZero p], ∀ A : Finset σ, (∀ s ∈ A, ¬ p ∣ W s) →
      ((univ.filter (fun z => ∀ s ∈ A, Lp p s z = 0)).card : ℝ) /
        (p:ℝ)^Fintype.card ι = α p A) :
    |(𝔼 y ∈ Fintype.piFinset I, ∏ s, nu (W s) Z (L s y)) - rectMain W Z Pr α| ≤
        2^Fintype.card ι * (Z:ℝ)^(5 * Fintype.card σ) / M := by
  let B := fun f : σ → ℕ × ℕ => 𝔼 y ∈ Fintype.piFinset I,
    ∏ p ∈ active Pr f, test Lp f p (fun i => (y i : ZMod p))
  let μ := fun f : σ → ℕ × ℕ => ∏ p ∈ Pr, α p (blk7_Sp p f)
  let E := 2^Fintype.card ι * (Z:ℝ)^(2 * Fintype.card σ) / M
  have hsum : (𝔼 y ∈ Fintype.piFinset I, ∏ s, nu (W s) Z (L s y)) =
      scale W Z * ∑ f ∈ choices W Z, wt W Z f * B f := by
    simp only [B, Finset.expect_eq_sum_div_card, expand W Z Pr hPr hcov L Lp hcast]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.mul_sum, mul_div_assoc]
  have hb : ∀ f ∈ choices W Z, |B f - μ f| ≤ E :=
    fun _ hf => avg_term M hM I hI hl Pr hPr Lp α hα hf
  have hmain : rectMain W Z Pr α = scale W Z * ∑ f ∈ choices W Z, wt W Z f * μ f := rfl
  have hg : 0 ≤ scale W Z :=
    Finset.prod_nonneg (fun s _ => (selbergG_pos (W s) Z hZ).le)
  rw [hsum, hmain, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hg]
  have he : 0 ≤ E := by unfold E; positivity
  calc scale W Z * |∑ f ∈ choices W Z, (wt W Z f * B f - wt W Z f * μ f)|
      ≤ scale W Z * ∑ f ∈ choices W Z, |wt W Z f * B f - wt W Z f * μ f| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hg
    _ ≤ scale W Z * ∑ _f ∈ choices W Z, E := by
        apply mul_le_mul_of_nonneg_left _ hg
        apply Finset.sum_le_sum
        intro f hf
        rw [← mul_sub, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (wt_le W Z f)).trans (hb f hf)
    _ = scale W Z * (choices W Z).card * E := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (Z : ℝ)^Fintype.card σ * (Z:ℝ)^(2 * Fintype.card σ) * E :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (scale_le W Z) (Rect.card W Z) (by positivity) (by positivity)) he
    _ = _ := by
        unfold E
        rw [show 5 * Fintype.card σ =
          Fintype.card σ + 2 * Fintype.card σ + 2 * Fintype.card σ by ring, pow_add, pow_add]
        ring

end
end GBLin.Tuple

end

/- TupleSieveLocal -/
section

/-! The sieve loss and interval comparison below adapt SelbergExtra,
CollisionEuler, FourLocal and FourProgress from BeyondSquareRootDiagonalSummandResidues.
We take arbitrary distinct integral offsets and omit the primes dividing their
differences. No pre-sieving hypothesis on the common step is needed. -/

namespace GBLin.Tuple

open GreenTao Finset
open scoped BigOperators

private theorem selbergSupp_mul_of_dvd {W k Z : ℕ} (hk : k ∣ W) :
    selbergSupp (W * k) Z = selbergSupp W Z := by
  ext d
  simp only [selbergSupp, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hI, hsq, hcop⟩
    exact ⟨hI, hsq, hcop.coprime_mul_right_right⟩
  · rintro ⟨hI, hsq, hcop⟩
    exact ⟨hI, hsq, hcop.mul_right (hcop.coprime_dvd_right hk)⟩

/-- Multiplying the sieve modulus by a divisor of `W` leaves `selbergG` unchanged. -/
theorem selbergG_mul_of_dvd {W k Z : ℕ} (hk : k ∣ W) :
    selbergG (W * k) Z = selbergG W Z := by
  show ∑ d ∈ selbergSupp (W * k) Z, (1 : ℝ) / (d.totient : ℝ) =
    ∑ d ∈ selbergSupp W Z, (1 : ℝ) / (d.totient : ℝ)
  rw [selbergSupp_mul_of_dvd hk]

/-- Adding a prime factor `p` to the modulus reduces `selbergG` by at most `1 + 1 / (p - 1)`. -/
theorem selbergG_le_mul_prime {W Z p : ℕ} (hp : p.Prime) :
    selbergG W Z ≤ (1 + 1 / ((p : ℝ) - 1)) * selbergG (W * p) Z := by
  set S := (selbergSupp W Z).filter (fun d => p ∣ d) with hS
  have hsplit : selbergG W Z =
      (∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ)) +
        ∑ d ∈ (selbergSupp W Z).filter (fun d => ¬ p ∣ d), (1 : ℝ) / (d.totient : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not (selbergSupp W Z) (fun d => p ∣ d)
      (fun d => (1 : ℝ) / (d.totient : ℝ))).symm
  have hnot : (selbergSupp W Z).filter (fun d => ¬ p ∣ d) = selbergSupp (W * p) Z := by
    ext d
    simp only [selbergSupp, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hI, hsq, hcop⟩, hndvd⟩
      exact ⟨hI, hsq, hcop.mul_right (hp.coprime_iff_not_dvd.mpr hndvd).symm⟩
    · rintro ⟨hI, hsq, hcop⟩
      refine ⟨⟨hI, hsq, hcop.coprime_mul_right_right⟩, ?_⟩
      exact hp.coprime_iff_not_dvd.mp hcop.coprime_mul_left_right.symm
  have hdvd_term : ∀ d ∈ S,
      (1 : ℝ) / (d.totient : ℝ) = (1 / ((p : ℝ) - 1)) * ((1 : ℝ) / ((d / p).totient : ℝ)) := by
    intro d hd
    simp only [hS, selbergSupp, Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨_, hdsq, _⟩, hpd⟩ := hd
    have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpd
    have hcop : Nat.Coprime p (d / p) :=
      (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hdsq)).1
    have htot : d.totient = (p - 1) * (d / p).totient := by
      calc d.totient = (p * (d / p)).totient := by rw [hmul]
        _ = p.totient * (d / p).totient := Nat.totient_mul hcop
        _ = (p - 1) * (d / p).totient := by rw [Nat.totient_prime hp]
    rw [htot, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one, one_div_mul_one_div]
  have hinj : Set.InjOn (fun d => d / p) (S : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    dsimp only at heq
    have h1 : p ∣ d₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₁)).2
    have h2 : p ∣ d₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₂)).2
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
  have hsub : S.image (fun d => d / p) ⊆ selbergSupp (W * p) Z := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
    simp only [hS, selbergSupp, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    obtain ⟨⟨⟨hd1, hdZ⟩, hdsq, hdcop⟩, hpd⟩ := hd
    have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpd
    have hq_ne : d / p ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    have hsq_parts := Nat.squarefree_mul_iff.mp (hmul.symm ▸ hdsq)
    have hq_dvd : d / p ∣ d := ⟨p, by rw [mul_comm]; exact hmul.symm⟩
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hq_ne, le_trans (Nat.div_le_self d p) hdZ⟩,
      hsq_parts.2.2, ?_⟩
    exact (hdcop.coprime_dvd_left hq_dvd).mul_right hsq_parts.1.symm
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hfac_nonneg : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hdvd_le : ∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ) ≤
      (1 / ((p : ℝ) - 1)) * selbergG (W * p) Z := by
    rw [Finset.sum_congr rfl hdvd_term, ← Finset.mul_sum,
      ← Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m.totient : ℝ)) hinj]
    refine mul_le_mul_of_nonneg_left ?_ hfac_nonneg
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
  calc selbergG W Z
      = (∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ)) +
          ∑ d ∈ (selbergSupp W Z).filter (fun d => ¬ p ∣ d), (1 : ℝ) / (d.totient : ℝ) := hsplit
    _ = (∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ)) + selbergG (W * p) Z := by
          rw [hnot]; rfl
    _ ≤ (1 / ((p : ℝ) - 1)) * selbergG (W * p) Z + selbergG (W * p) Z := by
          linarith
    _ = (1 + 1 / ((p : ℝ) - 1)) * selbergG (W * p) Z := by ring

/-- Weakened single-prime loss factor using `1 / (p - 1) ≤ 2 / p`. -/
theorem selbergG_le_mul_prime_two {W Z p : ℕ} (hp : p.Prime) :
    selbergG W Z ≤ (1 + 2 / (p : ℝ)) * selbergG (W * p) Z := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hfrac : (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  calc selbergG W Z
      ≤ (1 + 1 / ((p : ℝ) - 1)) * selbergG (W * p) Z := selbergG_le_mul_prime hp
    _ ≤ (1 + 2 / (p : ℝ)) * selbergG (W * p) Z :=
          mul_le_mul_of_nonneg_right (by linarith) (selbergG_nonneg (W * p) Z)

/-- Comparing `selbergG W Z` with `selbergG (W * N) Z` via prime factors of `N` not dividing `W`. -/
theorem selbergG_mul_bad_le {W N Z : ℕ} (hW : 0 < W) (hN : 0 < N) :
    selbergG W Z ≤
      (∏ p ∈ N.primeFactors.filter (fun p => ¬ p ∣ W), (1 + 2 / (p : ℝ))) * selbergG (W * N) Z := by
  induction N using Nat.strong_induction_on generalizing W with
  | _ N ih =>
    by_cases hN1 : N = 1
    · subst hN1
      simp
    · set p := N.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpN : p ∣ N := Nat.minFac_dvd N
      set M := N / p
      have hmul : p * M = N := Nat.mul_div_cancel' hpN
      have hM_pos : 0 < M := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
      have hM_lt : M < N := Nat.div_lt_self hN hp.one_lt
      have hWp_pos : 0 < W * p := mul_pos hW hp.pos
      have hIH := ih M hM_lt hWp_pos hM_pos
      have hassoc : W * p * M = W * N := by rw [mul_assoc, hmul]
      rw [hassoc] at hIH
      have hfilt : M.primeFactors.filter (fun q => ¬ q ∣ W * p) =
          (N.primeFactors.filter (fun q => ¬ q ∣ W)).erase p := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, ne_eq]
        constructor
        · rintro ⟨⟨hq, hqM, _⟩, hndvd⟩
          have hqp : q ≠ p := fun h => hndvd (h ▸ dvd_mul_left p W)
          have hqW : ¬ q ∣ W := fun h => hndvd (dvd_mul_of_dvd_left h p)
          exact ⟨hqp, ⟨hq, dvd_trans hqM ⟨p, by rw [mul_comm]; exact hmul.symm⟩, hN.ne'⟩, hqW⟩
        · rintro ⟨hqp, ⟨hq, hqN, _⟩, hqW⟩
          have hqM : q ∣ M := by
            rw [← hmul] at hqN
            rcases hq.dvd_mul.mp hqN with h | h
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp h) hqp
            · exact h
          have hndvd : ¬ q ∣ W * p := by
            intro h
            rcases hq.dvd_mul.mp h with h1 | h2
            · exact hqW h1
            · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h2)
          exact ⟨⟨hq, hqM, hM_pos.ne'⟩, hndvd⟩
      rw [hfilt] at hIH
      by_cases hpW : p ∣ W
      · have hp_not : p ∉ N.primeFactors.filter (fun q => ¬ q ∣ W) := by
          simp [hpW]
        rw [Finset.erase_eq_of_notMem hp_not] at hIH
        rw [← selbergG_mul_of_dvd hpW]
        exact hIH
      · have hp_mem : p ∈ N.primeFactors.filter (fun q => ¬ q ∣ W) := by
          simp only [Finset.mem_filter, Nat.mem_primeFactors]
          exact ⟨⟨hp, hpN, hN.ne'⟩, hpW⟩
        have hfac_nn : 0 ≤ (1 : ℝ) + 2 / (p : ℝ) := by positivity
        calc selbergG W Z
            ≤ (1 + 2 / (p : ℝ)) * selbergG (W * p) Z := selbergG_le_mul_prime_two hp
          _ ≤ (1 + 2 / (p : ℝ)) *
                ((∏ q ∈ (N.primeFactors.filter (fun q => ¬ q ∣ W)).erase p, (1 + 2 / (q : ℝ))) *
                  selbergG (W * N) Z) := mul_le_mul_of_nonneg_left hIH hfac_nn
          _ = ((1 + 2 / (p : ℝ)) *
                ∏ q ∈ (N.primeFactors.filter (fun q => ¬ q ∣ W)).erase p, (1 + 2 / (q : ℝ))) *
                selbergG (W * N) Z := by ring
          _ = (∏ q ∈ N.primeFactors.filter (fun q => ¬ q ∣ W), (1 + 2 / (q : ℝ))) *
                selbergG (W * N) Z := by
                rw [Finset.mul_prod_erase _ (fun q : ℕ => (1 : ℝ) + 2 / (q : ℝ)) hp_mem]

end GBLin.Tuple

namespace GBLin.Tuple
noncomputable section
open Finset GreenTao
open scoped BigOperators

/- This reciprocal-square estimate is adapted from bebr2,
   GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms,
   3d66228a124229649a7c69a2420d669724ac1ba8 (blk7_euler). -/

private theorem inv_sq_tail (w : ℕ) (hw : 0 < w)
    (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, w < p) :
    ∑ p ∈ Pr, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / w := by
  let n := w + Pr.sup id
  let F (p : ℕ) : ℝ := -1 / ((p : ℝ) - 1)
  have hsub : Pr ⊆ Finset.Ico (w + 1) (n + 1) := by
    intro p hp
    have h : p ≤ Pr.sup id := Finset.le_sup (f := id) hp
    exact Finset.mem_Ico.mpr ⟨hPr p hp, Nat.lt_succ_of_le (by unfold n; omega)⟩
  have hwn : w + 1 ≤ n + 1 := by unfold n; omega
  calc
    _ ≤ ∑ p ∈ Finset.Ico (w + 1) (n + 1), (1 : ℝ) / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Finset.Ico (w + 1) (n + 1), (F (p + 1) - F p) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp1 : (1 : ℝ) < p := by
        exact_mod_cast lt_of_le_of_lt hw (Finset.mem_Ico.mp hp).1
      have hp0 : (0 : ℝ) < p := by linarith
      have hp' : 0 < (p : ℝ) - 1 := by linarith
      simp only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      linarith
    _ = F (n + 1) - F (w + 1) := Finset.sum_Ico_sub F hwn
    _ ≤ 1 / w := by
      simp only [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, neg_div]
      linarith [show 0 ≤ (1 : ℝ) / n by positivity]

/-- A one-dimensional integer box has the same average as the natural range. -/
def axis (n : ℕ) (_ : Unit) : Finset ℤ := Icc 0 ((n : ℤ) - 1)

theorem axis_card (n : ℕ) (i : Unit) : (axis n i).card = n := by
  simp [axis]

theorem axis_expect (n : ℕ) (g : ℤ → ℝ) :
    (𝔼 y ∈ Fintype.piFinset (axis n), g (y ())) = 𝔼 r ∈ range n, g r := by
  symm
  refine expect_bij (fun r _ (_ : Unit) => (r : ℤ)) ?_ (by intros; rfl) ?_ ?_
  · intro r hr
    rw [mem_range] at hr
    exact Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (by omega)
  · intro r _ t _ he
    exact Nat.cast_injective (congrFun he ())
  · intro y hy
    have h := mem_Icc.mp (Fintype.mem_piFinset.mp hy ())
    refine ⟨(y ()).toNat, mem_range.mpr (by omega), ?_⟩
    funext i
    cases i
    exact Int.toNat_of_nonneg h.1

theorem axis_error {n : ℕ} (hn : 1 ≤ n) (g : ℤ → ℝ) (μ E : ℝ)
    (he : |(𝔼 y ∈ Fintype.piFinset (axis n), g (y ())) - μ| ≤ E / n) :
    |∑ r ∈ range n, (g r - μ)| ≤ E := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [axis_expect, expect_eq_sum_div_card, card_range, div_sub' hn'.ne',
    abs_div, abs_of_pos hn', div_le_div_iff_of_pos_right hn'] at he
  simpa [sum_sub_distrib, nsmul_eq_mul] using he

/-- The shift roots are pairwise different modulo the surviving primes. -/
def density {σ : Type*} (p : ℕ) (A : Finset σ) : ℝ :=
  if A.card = 0 then 1 else if A.card = 1 then 1 / p else 0

def form (M : ℕ) (z i : ℤ) (y : Unit → ℤ) : ℤ :=
  z + y () * M + i

def residue (M : ℕ) (z : ℤ) (p : ℕ) (i : ℤ) (y : Unit → ZMod p) : ZMod p :=
  z + y () * M + i

theorem form_cast (M : ℕ) (z : ℤ) (p : ℕ) (i : ℤ) (y : Unit → ℤ) :
    (form M z i y : ZMod p) = residue M z p i (fun j => (y j : ZMod p)) := by
  simp [form, residue]

private theorem singleton_count {M p : ℕ} [Fact p.Prime] (z i : ℤ)
    (hM : (M : ZMod p) ≠ 0) :
    (univ.filter (fun y => residue M z p i y = 0)).card = 1 := by
  let y₀ : Unit → ZMod p := fun _ => (-(i : ZMod p) - z) / M
  have h₀ : residue M z p i y₀ = 0 := by
    unfold residue y₀
    rw [div_mul_cancel₀ _ hM]
    ring
  refine card_eq_one.mpr ⟨y₀, ?_⟩
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun hy => ?_, fun hy => hy.symm ▸ h₀⟩
  have h := hy.trans h₀.symm
  unfold residue at h
  have he := mul_right_cancel₀ hM (add_left_cancel (add_right_cancel h))
  funext j
  cases j
  exact he

theorem density_eq {M Δ p : ℕ} (z : ℤ) (H : Finset ℤ)
    (hdisc : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → (i-j).natAbs ∣ Δ)
    (hp : p.Prime) [NeZero p] (hD : ¬ p ∣ M * Δ) (A : Finset H) :
    ((univ.filter (fun y => ∀ s ∈ A, residue M z p s.val y = 0)).card : ℝ) /
      (p : ℝ)^Fintype.card Unit = density p A := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hM : (M : ZMod p) ≠ 0 :=
    fun he => hD (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff _ _).mp he) Δ)
  by_cases h₀ : A.card = 0
  · have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [card_eq_zero.mp h₀]
    simp [density, ZMod.card, hpr]
  by_cases h₁ : A.card = 1
  · obtain ⟨s, rfl⟩ := card_eq_one.mp h₁
    simp [density, singleton_count z _ hM]
  have he : univ.filter (fun y => ∀ s ∈ A, residue M z p s.val y = 0) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro y _ hy
    obtain ⟨s, hs, t, ht, hst⟩ := one_lt_card.mp (show 1 < A.card by omega)
    have h := (hy s hs).trans (hy t ht).symm
    unfold residue at h
    have hcast : ((s.val - t.val : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]
      exact add_left_cancel h
    have hd : p ∣ (s.val - t.val).natAbs := by
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at hcast
    exact hD (dvd_mul_of_dvd_right (hd.trans
      (hdisc _ s.property _ t.property (fun e => hst (Subtype.ext e)))) M)
  rw [he]
  simp [density, h₀, h₁]

private def primes (D Z : ℕ) : Finset ℕ :=
  (range (Z + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ D)

private theorem prime {D Z p : ℕ} (hp : p ∈ primes D Z) : p.Prime ∧ ¬ p ∣ D :=
  (mem_filter.mp hp).2

private theorem cover (H : Finset ℤ) (D Z : ℕ) :
    ∀ _i : H, ∀ d ∈ selbergSupp D Z, ∀ p, p.Prime → p ∣ d → p ∈ primes D Z :=
  primeCover (fun _ : H => D) Z (primes D Z) (fun _ _ hp hl hd =>
    mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hd⟩)

private def mean (D Z : ℕ) (H : Finset ℤ) : ℝ :=
  rectMain (fun _ : H => D) Z (primes D Z) density

theorem weighted_euler (σ : Type*) [Fintype σ] (hσ : Fintype.card σ ≤ 4)
    (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime) :
    ∏ p ∈ Pr, (1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2) ≤ Real.exp (36^4) := by
  have htail := inv_sq_tail 1 (by norm_num) Pr (fun p hp => (hPr _ hp).one_lt)
  simp only [Nat.cast_one, div_one] at htail
  have hsum : (∑ p ∈ Pr, (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2) ≤ 36^4 := by
    calc
      _ = (36 : ℝ) ^ Fintype.card σ * ∑ p ∈ Pr, 1 / (p : ℝ)^2 := by
        rw [Finset.mul_sum]
        simp only [mul_one_div]
      _ ≤ (36 : ℝ) ^ Fintype.card σ := mul_le_of_le_one_right (by positivity) htail
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hσ
  refine le_trans ?_ (Real.exp_le_exp.mpr hsum)
  rw [Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p _
  rw [add_comm]
  exact Real.add_one_le_exp _

private theorem mean_bound {D Z : ℕ} {H : Finset ℤ} (hH : H.card ≤ 4)
    (hZ : 1 ≤ Z) : mean D Z H ≤ Real.exp (36^4) := by
  have h := mixedCollisionAll (fun _ : H => D) Z hZ (primes D Z)
    (fun _ hp => (prime hp).1) (cover H D Z) density (fun _ => 2) (fun _ _ => le_rfl)
    (fun _ _ => by simp [density]) (fun _ _ _ h => by simp [density, h])
    (by
      intro p _ A hA
      have h₀ : A.card ≠ 0 := by omega
      have h₁ : A.card ≠ 1 := by omega
      simp [density, h₀, h₁])
  have he : Fintype.card H ≤ 4 := by simpa using hH
  refine le_trans ?_ (weighted_euler H he (primes D Z) fun _ hp => (prime hp).1)
  exact (sub_le_sub_iff_right (1:ℝ)).mp (le_trans (le_abs_self _) h)

theorem progress {M Δ Z : ℕ} {H : Finset ℤ}
    (hZ : 1 ≤ Z) (hH : H.card ≤ 4)
    (hdisc : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → (i-j).natAbs ∣ Δ)
    (z : ℤ) (n : ℕ) :
    ∑ t ∈ range n, ∏ i ∈ H, nu (M*Δ) Z (z + (t:ℤ) * M + i) ≤
      n * Real.exp (36^4) + 2 * (Z:ℝ)^20 := by
  rcases n with _|n
  · rw [range_zero, sum_empty]
    positivity
  let D := M*Δ
  let g := fun t : ℤ => ∏ i ∈ H, nu D Z (z + t*M + i)
  have he := rectApprox (fun _ : H => D) Z (n+1) hZ (by omega) (axis (n+1))
    (fun _ => ⟨0, (n+1:ℕ) - 1, rfl⟩) (fun i => (axis_card _ i).ge)
    (primes D Z) (fun _ hp => (prime hp).1) (cover H D Z)
    (fun i => form M z i.val) (fun p i => residue M z p i.val)
    (fun _ _ _ _ => form_cast ..) density
    (by
      intro p hp _ A _
      convert density_eq z H hdisc (prime hp).1 (prime hp).2 A using 1)
  have heq (y : Unit → ℤ) :
      (∏ i : H, nu D Z (form M z i.val y)) = g (y ()) :=
    prod_coe_sort H (fun i => nu D Z (z + y () * M + i))
  simp only [heq, Fintype.card_unit, pow_one] at he
  have hσ : Fintype.card H ≤ 4 := by simpa using hH
  have hle : |∑ t ∈ range (n+1), (g t - mean D Z H)| ≤ 2 * (Z:ℝ)^20 := by
    apply axis_error (by omega)
    exact he.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
        (by exact_mod_cast hZ : (1:ℝ) ≤ Z) (by omega : 5 * Fintype.card H ≤ 20))
        (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_range] at hle
  refine le_trans (sub_le_iff_le_add'.mp ((abs_le.mp hle).2)) ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left (mean_bound hH hZ)
    (Nat.cast_nonneg _)) _

end
end GBLin.Tuple

end

/- TupleSieve -/
section

/-!
A uniform upper bound for up to four distinct shifted primes in an arithmetic
progression. The comparison with the prime weight uses the squarefree harmonic
sum at level N^(1/40), adapting the argument of the modules OctScale and
FourMajor of BeyondSquareRootDiagonalSummandResidues. The threshold for N
may depend on the step M but is independent of the shifts.
-/

namespace GBLin.Tuple
noncomputable section
open GreenTao Finset Filter

private def level (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (1 / 40 : ℝ)⌋₊

private theorem scale {M : ℕ} (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ 1 ≤ level N ∧
      (level N : ℝ) ≤ (N : ℝ)^(1/10:ℝ) ∧ (M : ℝ) * (level N : ℝ)^20 ≤ N ∧
      (M.totient : ℝ) / M * Real.log N ≤ 80 * selbergG M (level N) := by
  obtain ⟨C, _, hC⟩ := TZPS.sqfHarmonic_approx hM
  let d := (M.totient : ℝ) / M
  have hd : 0 < d := div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)) (Nat.cast_pos.mpr hM)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow : Tendsto (fun N : ℕ => (N:ℝ) ^ (1/2:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hpow.eventually_ge_atTop M,
    hlog.eventually_ge_atTop (80 * (C + d * Real.log 2) / d)] with N hN hbig hLg
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans_le hN'
  have hZ : 1 ≤ level N := Nat.floor_pos.mpr (Real.one_le_rpow hN' (by norm_num))
  have hZ' : (1:ℝ) ≤ level N := by exact_mod_cast hZ
  have hz : (level N:ℝ) ≤ (N : ℝ) ^ (1 / 40 : ℝ) := Nat.floor_le (by positivity)
  refine ⟨hN, hZ, hz.trans (Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)), ?_, ?_⟩
  · refine (mul_le_mul hbig (pow_le_pow_left₀ (by positivity) hz 20)
      (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul_natCast hNp.le, ← Real.rpow_add hNp]
    norm_num
  have hmass : -C ≤ selbergG M (level N) - d * Real.log (level N) :=
    (abs_le.mp (hC _ hZ)).1
  have hmax : 80 * (C + d * Real.log 2) ≤ Real.log N * d := (div_le_iff₀ hd).mp hLg
  have hlt : (N:ℝ) ^ (1/40:ℝ) < (level N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle : (N:ℝ) ^ (1/40:ℝ) ≤ 2 * level N := by linarith only [hlt, hZ']
  have hl := Real.log_le_log (by positivity) hle
  rw [Real.log_rpow hNp, Real.log_mul (by norm_num) (by positivity)] at hl
  have hl' := mul_le_mul_of_nonneg_left hl hd.le
  change d * _ ≤ _
  linarith only [hmass, hmax, hl']

private def loss (M Δ : ℕ) : ℝ :=
  ∏ p ∈ Δ.primeFactors.filter (fun p => ¬ p ∣ M), (1 + 2 / (p:ℝ))

private theorem one_le_loss (M Δ : ℕ) : 1 ≤ loss M Δ := by
  apply one_le_prod₀
  intro p _
  exact le_add_of_nonneg_right (by positivity)

private theorem major {M N Δ Z : ℕ} (hM : 0 < M) (hΔ : 0 < Δ)
    (hz : (Z:ℝ) ≤ (N:ℝ)^(1/10:ℝ))
    (hlog : (M.totient:ℝ) / M * Real.log N ≤ 80 * selbergG M Z)
    {s : ℤ → ℝ} (hs : ∀ z, s z ≠ 0 → z.toNat.Prime ∧ (N:ℝ)^(1/10:ℝ) < z.toNat ∧
      s z ≤ ((M.totient:ℝ) / M) * Real.log N) (z : ℤ) :
    s z ≤ 80 * loss M Δ * nu (M*Δ) Z z := by
  have hd := zero_le_one.trans (one_le_loss M Δ)
  by_cases he : s z = 0
  · rw [he]
    exact mul_nonneg (by positivity) (mul_nonneg (selbergG_nonneg _ _) (sq_nonneg _))
  obtain ⟨hp, ht, hs'⟩ := hs z he
  have ht' : Z < z.toNat := by exact_mod_cast hz.trans_lt ht
  have hv : nu (M*Δ) Z z = selbergG (M*Δ) Z := by
    have habs : z.natAbs = z.toNat := by omega
    simpa [nu, selbergNu, habs] using
      (selbergNu_of_prime (M*Δ) Z z.toNat 0 (by simpa using hp) (by simpa using ht'))
  rw [hv, mul_assoc]
  exact (hs'.trans hlog).trans
    (mul_le_mul_of_nonneg_left (selbergG_mul_bad_le hM hΔ) (by norm_num))

private theorem normalize {M N Z n : ℕ} (hN : 0 < N) (hn : M*n ≤ 4*N)
    (hz : (M:ℝ) * (Z:ℝ)^20 ≤ N) :
    (M:ℝ) / N * (n * Real.exp (36^4) + 2 * (Z:ℝ)^20) ≤ 4 * Real.exp (36^4) + 2 := by
  have hn' : (M:ℝ)*n ≤ 4*N := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hN)]
  linarith only [mul_le_mul_of_nonneg_right hn' (Real.exp_pos (36^4)).le, hz]

end
end GBLin.Tuple

namespace GBLin
open GBLin.Tuple Finset Filter

/-- A normalized Selberg upper bound for up to four distinct shifted primes.
The same constant works for every positive step M. The interval need not
start in a prescribed reduced residue class. -/
theorem tuple_sieve :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ), 0 < M →
      ∀ᶠ N : ℕ in atTop, ∀ (s : ℤ → ℝ),
      (∀ z, 0 ≤ s z) →
      (∀ z, s z ≠ 0 → z.toNat.Prime ∧ (N:ℝ)^(1/10:ℝ) < z.toNat ∧
        s z ≤ ((M.totient:ℝ) / M) * Real.log N) →
      ∀ (H : Finset ℤ), H.card ≤ 4 → ∀ (Δ : ℕ), 0 < Δ →
      (∀ i ∈ H, ∀ j ∈ H, i ≠ j → (i-j).natAbs ∣ Δ) →
      ∀ (z : ℤ) (n : ℕ), M*n ≤ 4*N →
      (M:ℝ) / N * (∑ t ∈ range n, ∏ h ∈ H, s (z + (t:ℤ)*M + h)) ≤
        C * (∏ p ∈ Δ.primeFactors.filter (fun p => ¬ p ∣ M), (1 + 2 / (p:ℝ))) ^ 4 := by
  refine ⟨80^4 * (4 * Real.exp (36^4) + 2), ?_, ?_⟩
  · apply one_le_mul_of_one_le_of_one_le (by norm_num)
    exact le_add_of_nonneg_of_le (by positivity) (by norm_num)
  intro M hM
  filter_upwards [scale hM] with N hscale
  obtain ⟨hN, hZ, hz, hsize, hlog⟩ := hscale
  intro s hnn hs H hH Δ hΔ hdisc z n hn
  let B := 80 * loss M Δ
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_loss M Δ)
  have hB' := zero_le_one.trans hB
  have hp (t : ℕ) :
      ∏ i ∈ H, s (z + (t:ℤ)*M+i) ≤
        B^4 * ∏ i ∈ H, nu (M*Δ) (level N) (z + (t:ℤ)*M+i) := by
    calc
      _ ≤ ∏ i ∈ H, B * nu (M*Δ) (level N) (z + (t:ℤ)*M+i) := by
        apply prod_le_prod₀ (fun _ _ => hnn _)
        exact fun _ _ => major hM hΔ hz hlog hs _
      _ ≤ _ := by
        rw [prod_mul_distrib, prod_const]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hH)
          (prod_nonneg fun _ _ => mul_nonneg (GreenTao.selbergG_nonneg _ _) (sq_nonneg _))
  have hu := sum_le_sum (s := range n) (fun t _ => hp t)
  rw [← Finset.mul_sum] at hu
  refine (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left
    (progress hZ hH hdisc z n) (by positivity))) (by positivity : 0 ≤ (M:ℝ) / N)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (normalize hN hn hsize)
    (by positivity : 0 ≤ B^4)).trans_eq ?_
  change (80 * loss M Δ)^4 * _ = _ * loss M Δ ^ 4
  ring

end GBLin

end

/- TupleFourthDefs -/
section

/-! The loss in the shifted-tuple sieve. The submultiplicative estimate is
adapted from BadPrimes in BeyondSquareRootDiagonalSummandResidues, with
the excluded set now given by the prime divisors of the common step. -/

namespace GBLin
open Finset
noncomputable section

def tupleLoss (M : ℕ) (v : ℤ) : ℝ :=
  ∏ q ∈ v.natAbs.primeFactors.filter (fun q => ¬ q ∣ M), (1 + 2 / (q:ℝ))

theorem one_le_tupleLoss (M : ℕ) (v : ℤ) : 1 ≤ tupleLoss M v :=
  one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity)

theorem tupleLoss_nonneg (M : ℕ) (v : ℤ) : 0 ≤ tupleLoss M v :=
  zero_le_one.trans (one_le_tupleLoss M v)

@[simp] theorem tupleLoss_zero (M : ℕ) : tupleLoss M 0 = 1 := by
  simp [tupleLoss]

@[simp] theorem tupleLoss_one (M : ℕ) : tupleLoss M 1 = 1 := by
  simp [tupleLoss]

@[simp] theorem tupleLoss_neg (M : ℕ) (v : ℤ) : tupleLoss M (-v) = tupleLoss M v := by
  simp [tupleLoss]

theorem tupleLoss_mul_le (M : ℕ) (v w : ℤ) :
    tupleLoss M (v*w) ≤ tupleLoss M v * tupleLoss M w := by
  by_cases hv : v = 0
  · simpa [hv] using one_le_tupleLoss M w
  by_cases hw : w = 0
  · simpa [hw] using one_le_tupleLoss M v
  unfold tupleLoss
  rw [Int.natAbs_mul, Nat.primeFactors_mul (by simpa) (by simpa), filter_union,
    ← prod_union_inter]
  exact le_mul_of_one_le_right (prod_nonneg fun _ _ => by positivity)
    (one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity))

end
end GBLin

end

/- TupleFourth -/
section

/-!
A fourth moment for averages of translated prime weights.

We expose one of the four shifts at a time. When it repeats a previous shift,
one factor costs at most log N. A new shift x adds the differences x-y to the
sieve discriminant. Their product is bounded in terms of the largest loss
at an individual difference. Consequently the hypotheses on a single random
shift suffice uniformly in the shifts already exposed.
-/

namespace GBLin
open Finset Filter
open scoped BigOperators

namespace Tuple
noncomputable section

private def separated (H : Finset ℤ) (Δ : ℤ) : Prop :=
  Δ ≠ 0 ∧ ∀ i ∈ H, ∀ j ∈ H, i ≠ j → i-j ∣ Δ

private def cross (H : Finset ℤ) (x : ℤ) : ℤ := ∏ y ∈ H, (x-y)

private theorem separated_insert {H : Finset ℤ} {Δ x : ℤ}
    (hd : separated H Δ) (hx : x ∉ H) :
    separated (insert x H) (Δ * cross H x) := by
  refine ⟨mul_ne_zero hd.1 (prod_ne_zero_iff.mpr ?_), ?_⟩
  · intro y hy
    exact sub_ne_zero.mpr (fun he => hx (he.symm ▸ hy))
  intro i hi j hj hij
  rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with hj|hj
  · exact (hij hj.symm).elim
  · exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun y => i-y) hj) _
  · subst j
    rw [← neg_sub x i, neg_dvd]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun y => x-y) hi) _
  · exact dvd_mul_of_dvd_left (hd.2 i hi j hj hij) _

private theorem cross_le (M : ℕ) (H : Finset ℤ) (x : ℤ) :
    tupleLoss M (cross H x) ≤ ∏ y ∈ H, tupleLoss M (x-y) := by
  induction H using Finset.induction_on with
  | empty => simp [cross]
  | @insert y H hy ih =>
    rw [cross, prod_insert hy, prod_insert hy]
    exact (tupleLoss_mul_le _ _ _).trans
      (mul_le_mul_of_nonneg_left ih (tupleLoss_nonneg _ _))

private def weight (M : ℕ) (L : ℝ) (x y : ℤ) : ℝ :=
  L * (if x = y then (1:ℝ) else 0) +
    (if x = y then (0:ℝ) else tupleLoss M (x-y)^24)

private def cost (M : ℕ) (L : ℝ) (H : Finset ℤ) (x : ℤ) : ℝ :=
  1 + ∑ y ∈ H, weight M L x y

private theorem cost_le_at {M : ℕ} {L : ℝ} {H : Finset ℤ} {x y : ℤ}
    (hL : 0 ≤ L) (hy : y ∈ H) : weight M L x y ≤ cost M L H x := by
  apply le_add_of_nonneg_of_le zero_le_one
  refine single_le_sum (fun z _ => ?_) hy
  unfold weight
  split <;> positivity

private theorem repeat_cost (M : ℕ) {L : ℝ} {H : Finset ℤ} {x : ℤ}
    (hL : 0 ≤ L) (hx : x ∈ H) : L ≤ cost M L H x := by
  simpa [weight] using (cost_le_at (M := M) (x := x) hL hx)

private theorem fresh_cost (M : ℕ) {L : ℝ} {H : Finset ℤ} {x : ℤ}
    (hL : 0 ≤ L) (hH : H.card ≤ 3) (hx : x ∉ H) :
    tupleLoss M (cross H x)^4 ≤ cost M L H x := by
  rcases H.eq_empty_or_nonempty with rfl|hne
  · simp [cross, cost]
  obtain ⟨y, hy, hmax⟩ := H.exists_max_image (fun z => tupleLoss M (x-z)) hne
  have hle : tupleLoss M (cross H x) ≤ tupleLoss M (x-y)^H.card := by
    refine (cross_le M H x).trans ?_
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => tupleLoss_nonneg ..) hmax
  have hxy : x ≠ y := fun he => hx (he.symm ▸ hy)
  calc
    _ ≤ (tupleLoss M (x-y)^H.card)^4 := pow_le_pow_left₀ (tupleLoss_nonneg ..) hle _
    _ ≤ tupleLoss M (x-y)^24 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (one_le_tupleLoss ..) (by omega)
    _ ≤ cost M L H x := by
      simpa [weight, hxy] using (cost_le_at (M := M) (x := x) hL hy)

variable {ι : Type} [Fintype ι] [Nonempty ι]

private theorem mean_cost {M : ℕ} {L p A : ℝ} {h : ι → ℤ}
    (hL : 0 ≤ L) (hA : 1 ≤ A) (hp : L * p ≤ 1)
    (hm : ∀ i, (𝔼 j, if h j = h i then (1:ℝ) else 0) ≤ p)
    (hw : ∀ i, (𝔼 j, if h j = h i then (0:ℝ) else tupleLoss M (h j - h i)^24) ≤ A)
    {H : Finset ℤ} (hH : H.card ≤ 3) (hr : ∀ y ∈ H, ∃ i, h i = y) :
    (𝔼 j, cost M L H (h j)) ≤ 4 + 3*A := by
  have hav (y : ℤ) (hy : y ∈ H) : (𝔼 j, weight M L (h j) y) ≤ 1 + A := by
    obtain ⟨i, rfl⟩ := hr y hy
    unfold weight
    rw [expect_add_distrib, ← mul_expect]
    exact add_le_add ((mul_le_mul_of_nonneg_left (hm i) hL).trans hp) (hw i)
  unfold cost
  rw [expect_add_distrib, Fintype.expect_const, expect_sum_comm]
  refine (add_le_add_right (sum_le_sum hav) 1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hH' : (H.card : ℝ) ≤ 3 := by exact_mod_cast hH
  linarith only [mul_le_mul_of_nonneg_right hH' (by linarith : 0 ≤ 1 + A)]

private theorem iterate {M n : ℕ} {L p A c C : ℝ} {h : ι → ℤ}
    (hL : 0 ≤ L) (hA : 1 ≤ A) (hp : L * p ≤ 1)
    (hm : ∀ i, (𝔼 j, if h j = h i then (1:ℝ) else 0) ≤ p)
    (hw : ∀ i, (𝔼 j, if h j = h i then (0:ℝ) else tupleLoss M (h j - h i)^24) ≤ A)
    (hc : 0 ≤ c) (hC : 1 ≤ C) (r : ℕ → ℤ → ℝ)
    (hr : ∀ t x, 0 ≤ r t x) (hu : ∀ t x, r t x ≤ L)
    (hb : ∀ (H : Finset ℤ) (Δ : ℤ), H.card ≤ 4 → separated H Δ →
      c * (∑ t ∈ range n, ∏ x ∈ H, r t x) ≤ C * tupleLoss M Δ ^ 4)
    (k : ℕ) (H : Finset ℤ) (Δ : ℤ)
    (hH : H.card + k ≤ 4) (hi : ∀ x ∈ H, ∃ i, h i = x) (hd : separated H Δ) :
    c * (∑ t ∈ range n, (∏ x ∈ H, r t x) * (𝔼 i, r t (h i))^k) ≤
      C * tupleLoss M Δ ^ 4 * (4 + 3*A)^k := by
  induction k generalizing H Δ with
  | zero =>
    simp only [pow_zero, mul_one]
    exact hb H Δ (by omega) hd
  | succ k ih =>
    let S := fun t => (∏ x ∈ H, r t x) * (𝔼 i, r t (h i))^k
    let B := C * tupleLoss M Δ ^ 4 * (4 + 3*A)^k
    have hS (t : ℕ) : 0 ≤ S t := mul_nonneg (prod_nonneg fun _ _ => hr _ _)
      (pow_nonneg (expect_nonneg fun _ _ => hr ..) _)
    have hA' : 0 ≤ A := zero_le_one.trans hA
    have hC' : 0 ≤ C := zero_le_one.trans hC
    have hB : 0 ≤ B := by unfold B; positivity
    have hH' : H.card ≤ 3 := by omega
    have hstep (i : ι) :
        c * (∑ t ∈ range n, r t (h i) * S t) ≤ B * cost M L H (h i) := by
      by_cases hx : h i ∈ H
      · calc
          _ ≤ c * (∑ t ∈ range n, L * S t) := mul_le_mul_of_nonneg_left
            (sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hu _ _) (hS t)) hc
          _ = c * (∑ t ∈ range n, S t) * L := by rw [← Finset.mul_sum]; ring
          _ ≤ B * L := mul_le_mul_of_nonneg_right (ih H Δ (by omega) hi hd) hL
          _ ≤ _ := mul_le_mul_of_nonneg_left (repeat_cost M hL hx) hB
      have hi' : ∀ x ∈ insert (h i) H, ∃ i, h i = x := by
        intro x hx'
        rcases mem_insert.mp hx' with rfl|hx'
        · exact ⟨i, rfl⟩
        · exact hi _ hx'
      have hk : (insert (h i) H).card + k ≤ 4 := by rw [card_insert_of_notMem hx]; omega
      have hn := ih _ _ hk hi' (separated_insert hd hx)
      simp only [prod_insert hx, mul_assoc] at hn
      refine hn.trans ?_
      calc
        _ ≤ C * (tupleLoss M Δ * tupleLoss M (cross H (h i)))^4 * (4 + 3*A)^k := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (tupleLoss_nonneg ..) (tupleLoss_mul_le ..) 4) hC')
            (by positivity)
        _ = B * tupleLoss M (cross H (h i))^4 := by unfold B; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (fresh_cost M hL hH' hx) hB
    calc
      _ = 𝔼 i, c * (∑ t ∈ range n, r t (h i) * S t) := by
        rw [← mul_expect, expect_sum_comm]
        apply congrArg (c * ·)
        refine sum_congr rfl fun t _ => ?_
        rw [← expect_mul, pow_succ]
        unfold S
        ring
      _ ≤ 𝔼 i, B * cost M L H (h i) := expect_le_expect fun i _ => hstep i
      _ ≤ B * (4 + 3*A) := by
        rw [← mul_expect]
        exact mul_le_mul_of_nonneg_left (mean_cost hL hA hp hm hw hH' hi) hB
      _ = _ := by rw [pow_succ _ k, ← mul_assoc]

end
end Tuple

/-- Bounded fourth moment under the one-point atom and difference bounds.
The step M and all sample spaces have a common outer constant. -/
theorem tuple_fourth :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ), 0 < M →
      ∀ᶠ N : ℕ in atTop, ∀ (s : ℤ → ℝ),
      (∀ z, 0 ≤ s z) →
      (∀ z, s z ≠ 0 → z.toNat.Prime ∧ (N:ℝ)^(1/10:ℝ) < z.toNat ∧
        s z ≤ ((M.totient:ℝ) / M) * Real.log N) →
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (h : ι → ℤ) (p A : ℝ),
      0 ≤ p → 1 ≤ A → Real.log N * p ≤ 1 →
      (∀ i, (𝔼 j, if h j = h i then (1:ℝ) else 0) ≤ p) →
      (∀ i, (𝔼 j, if h j = h i then (0:ℝ) else tupleLoss M (h j - h i)^24) ≤ A) →
      ∀ (z : ℤ) (n : ℕ), M*n ≤ 4*N →
      (M:ℝ) / N * (∑ t ∈ range n, (𝔼 i, s (z + (t:ℤ)*M + h i))^4) ≤
        C * (4 + 3*A)^4 := by
  obtain ⟨C, hC, hsieve⟩ := tuple_sieve
  refine ⟨C, hC, fun M hM => ?_⟩
  filter_upwards [eventually_ge_atTop 1, hsieve M hM] with N hN hSN
  intro s hnn hs ι _ _ h p A _ hA hp hm hw z n hn
  have hL := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  have hu (v : ℤ) : s v ≤ Real.log N := by
    by_cases hv : s v = 0
    · exact hv.trans_le hL
    refine (hs _ hv).2.2.trans (mul_le_of_le_one_left hL ?_)
    exact (div_le_one (Nat.cast_pos.mpr hM)).mpr (by exact_mod_cast Nat.totient_le M)
  let r (t : ℕ) (x : ℤ) := s (z + (t:ℤ)*M + x)
  have hb (H : Finset ℤ) (Δ : ℤ) (hH : H.card ≤ 4) (hd : Tuple.separated H Δ) :
      (M:ℝ) / N * (∑ t ∈ range n, ∏ x ∈ H, r t x) ≤ C * tupleLoss M Δ ^ 4 :=
    hSN s hnn hs H hH Δ.natAbs (Int.natAbs_pos.mpr hd.1)
      (fun i hi j hj hij => Int.natAbs_dvd_natAbs.mpr (hd.2 i hi j hj hij)) z n hn
  have h₄ := Tuple.iterate hL hA hp hm hw (by positivity : 0 ≤ (M:ℝ) / N) hC r
    (fun _ _ => hnn _) (fun _ _ => hu _) hb 4 ∅ 1
    (by simp) (by simp) (by simp [Tuple.separated])
  simpa [r] using h₄

end GBLin

end
