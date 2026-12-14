import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.CollisionDefs

/- Adapted from bebr2, GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms,
   3d66228a124229649a7c69a2420d669724ac1ba8. We use coordinate-dependent Selberg supports
   and allow a prime-dependent saving of order one or two at collisions. -/

namespace GBDiag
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
private theorem mixedCollisionAll (W : σ → ℕ) (R : ℕ) (hR : 1 ≤ R) (Pr : Finset ℕ)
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

/-- Mixed Selberg collision estimate. Only primes coprime to a coordinate's
    pre-sieving modulus can occur on that coordinate. For patterns with
    inactive coordinates we may use the independent local model. -/
theorem mixedCollision (W : σ → ℕ) (R : ℕ) (hR : 1 ≤ R) (Pr : Finset ℕ)
    (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ s, ∀ d ∈ selbergSupp (W s) R, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (α : ℕ → Finset σ → ℝ) (e : ℕ → ℕ) (he : ∀ p ∈ Pr, e p ≤ 2)
    (hα0 : ∀ p ∈ Pr, α p ∅ = 1)
    (hα1 : ∀ p ∈ Pr, ∀ A : Finset σ, (∀ s ∈ A, ¬ p ∣ W s) →
      A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ p ∈ Pr, ∀ A : Finset σ, (∀ s ∈ A, ¬ p ∣ W s) →
      2 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / (p : ℝ) ^ e p) :
    |(∏ s, selbergG (W s) R) *
        ∑ f ∈ Fintype.piFinset (fun s : σ => selbergSupp (W s) R ×ˢ selbergSupp (W s) R),
          (∏ s, selbergLam (W s) R (f s).1 * selbergLam (W s) R (f s).2) *
            ∏ p ∈ Pr, α p (blk7_Sp p f) - 1| ≤
      ∏ p ∈ Pr, (1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ e p) - 1 := by
  let β : ℕ → Finset σ → ℝ := fun p A =>
    if ∀ s ∈ A, ¬ p ∣ W s then α p A else 1 / (p : ℝ) ^ A.card
  have hβ0 : ∀ p ∈ Pr, β p ∅ = 1 := by
    intro p hp
    simp [β, hα0 p hp]
  have hβ1 : ∀ p ∈ Pr, ∀ A : Finset σ, A.card = 1 → β p A = 1 / p := by
    intro p hp A hA
    unfold β
    split
    · exact hα1 p hp A (by assumption) hA
    · rw [hA, pow_one]
  have hβ2 : ∀ p ∈ Pr, ∀ A : Finset σ, 2 ≤ A.card →
      0 ≤ β p A ∧ β p A ≤ 1 / (p : ℝ) ^ e p := by
    intro p hp A hA
    unfold β
    split
    · exact hα2 p hp A (by assumption) hA
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hPr p hp).one_lt.le
      have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp1
      exact ⟨by positivity, one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hp1 ((he p hp).trans hA))⟩
  have hβ : ∀ f ∈ Fintype.piFinset (fun s : σ => selbergSupp (W s) R ×ˢ selbergSupp (W s) R),
      (∏ p ∈ Pr, α p (blk7_Sp p f)) = ∏ p ∈ Pr, β p (blk7_Sp p f) := by
    intro f hf
    apply Finset.prod_congr rfl
    intro p hp
    symm
    apply ite_eq_left
    intro s hs hd
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp (Fintype.mem_piFinset.mp hf s)
    simp only [selbergSupp, Finset.mem_filter] at hd₁ hd₂
    rcases (Nat.Prime.dvd_lcm (hPr p hp)).mp (Finset.mem_filter.mp hs).2 with h | h
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hPr p hp, h, hd⟩) hd₁.2.2
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hPr p hp, h, hd⟩) hd₂.2.2
  refine le_trans (le_of_eq ?_) (mixedCollisionAll W R hR Pr hPr hcov β e he hβ0 hβ1 hβ2)
  congr 3
  apply Finset.sum_congr rfl
  intro f hf
  rw [hβ f hf]

end Coll
end
end GBDiag
