import Conjectures.OddPerfect.RedASoleHubAndWindow.RedABlockCut

/-! A large location must be lifted. The reciprocal mass of fresh
primes gives an independent obstruction to one-point changes. -/
namespace RedAMulti
open Finset RedAOneStep
open scoped Classical
noncomputable section
variable {j n r s m p q P C : ℕ} {K : Finset ℕ}

theorem small_or_many (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (a : Completion n m) (hj : 24 ≤ j) (hP : 0 < P) :
    (∃ p ∈ freshSet s m, p < P) ∨ P < 48*j*(freshSet s m).card := by
  by_cases h : ∃ p ∈ freshSet s m, p < P
  · exact Or.inl h
  right
  push Not at h
  have hm := mass_large d hd room a hj
  have hj0 : (0 : ℚ) < j := by exact_mod_cast (show 0 < j by omega)
  have hp0 : (0 : ℚ) < P := by exact_mod_cast hP
  have hu : mass (freshSet s m) ≤ ((freshSet s m).card : ℚ) * (1/P) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => one_div_le_one_div_of_le hp0 ?_
    exact_mod_cast h p hp
  have hh := hm.trans_le hu
  field_simp at hh
  exact_mod_cast hh

theorem two_scales (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (a : Completion n m) (b : LargeBlock P s K) (hk : 1 + (oddSet s).card < K.card)
    (hj : 24 ≤ j) (hcard : 48*j*(freshSet s m).card ≤ P) :
    ∃ p ∈ freshSet s m, ∃ q ∈ m.primeFactors, p < P ∧ P ≤ q ∧
      (sqCover s).factorization q < m.factorization q := by
  obtain ⟨p,hp,hlt⟩ := (small_or_many d hd room a hj b.prime.pos).resolve_right hcard.not_gt
  obtain ⟨q,hq,hle,hup⟩ := large_raised d a b hk
  exact ⟨p,hp,q,hq,hlt,hle,hup⟩

def liftSupport (s m : ℕ) :=
  m.primeFactors.filter (fun q => (sqCover s).factorization q < m.factorization q)

theorem fresh_lift (s m : ℕ) : freshSet s m ⊆ liftSupport s m := by
  intro p hp
  obtain ⟨hm,hs⟩ := mem_sdiff.mp hp
  refine mem_filter.mpr ⟨hm,?_⟩
  rw [absent_val (show p ∉ (sqCover s).primeFactors by rwa [cover_support])]
  exact (Nat.prime_of_mem_primeFactors hm).factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp hm).2.2 (Nat.dvd_of_mem_primeFactors hm)

/-- Every completion must change the least square multiple at at least
two distinct primes, regardless of how high their exponents may be. -/
theorem two_lifts (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (a : Completion n m) (b : LargeBlock P s K) (hk : 1 + (oddSet s).card < K.card)
    (hj : 24 ≤ j) (hP : 48*j ≤ P) :
    2 ≤ (liftSupport s m).card := by
  by_contra! h
  have hf := (card_le_card (fresh_lift s m)).trans_lt h
  have hcard := Nat.mul_le_mul_left (48*j) (show (freshSet s m).card ≤ 1 by omega)
  obtain ⟨p,hp,q,hq,hlt,hle,hup⟩ := two_scales d hd room a b hk hj
    (by rw [mul_one] at hcard; exact hcard.trans hP)
  have hne : p ≠ q := by omega
  have hsub : ({p,q} : Finset ℕ) ⊆ liftSupport s m := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨fresh_lift s m hp,mem_filter.mpr ⟨hq,hup⟩⟩
  have h2 := card_le_card hsub
  rw [card_pair hne] at h2
  omega

theorem no_single_lift (d : Seed j n r s) (hd : CloseSeed j n) (room : Room j r s)
    (b : LargeBlock P s K) (hk : 1 + (oddSet s).card < K.card)
    (hj : 24 ≤ j) (hP : 48*j ≤ P) (hp : p.Prime) (e : ℕ) :
    ¬Completion n (sqCover s * p^e) := by
  intro a
  have hsub : liftSupport s (sqCover s * p^e) ⊆ {p} := by
    intro q hq
    have h := (mem_filter.mp hq).2
    rw [Nat.factorization_mul (cover_pos s).ne' (pow_ne_zero _ hp.ne_zero),
      Finsupp.add_apply,hp.factorization_pow] at h
    apply mem_singleton.mpr
    by_contra hne
    rw [Finsupp.single_eq_of_ne hne] at h
    omega
  have h := (two_lifts d hd room a b hk hj hP).trans (card_le_card hsub)
  rw [card_singleton] at h
  omega

/-- Concentration forces a large increment, with no assumptions on
short-order capture or on the congruence class of P. -/
theorem concentrated_gain {D : ℕ}
    (h : ∀ q ∈ m.primeFactors, P ≤ q → raisedAt s m q ≤ D) :
    largeGain P s m ≤ D * (liftSupport s m).card := by
  let L := largeSet P m ∩ liftSupport s m
  have he : (∑ q ∈ L, raisedAt s m q) = largeGain P s m := by
    refine sum_subset (show L ⊆ largeSet P m from inter_subset_left) ?_
    intro q hq hnot
    have hle : m.factorization q ≤ (sqCover s).factorization q := by
      by_contra! bad
      exact hnot (mem_inter.mpr ⟨hq, mem_filter.mpr ⟨(mem_filter.mp hq).1,bad⟩⟩)
    exact Nat.sub_eq_zero_of_le hle
  calc
    largeGain P s m = ∑ q ∈ L, raisedAt s m q := he.symm
    _ ≤ ∑ _ ∈ L, D := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hm,hP⟩ := mem_filter.mp (mem_inter.mp hq).1
      exact h q hm hP
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left D (card_le_card inter_subset_right)

theorem many_or_linear (d : Seed j n r s) (a : Completion n m)
    (b : LargeBlock P s K) (hk : (2*j+5)*C ≤ K.card)
    (ho : 2*(oddSet s).card ≤ C) (hC : 0 < C) :
    C < (liftSupport s m).card ∨
      ∃ q ∈ m.primeFactors, P ≤ q ∧ 4*j+6 < 3*raisedAt s m q := by
  by_cases h : C < (liftSupport s m).card
  · exact Or.inl h
  right
  by_contra! bad
  have hu := concentrated_gain (s := s) (m := m) (P := P) (D := (4*j+6)/3)
    (fun q hq hP => by have := bad q hq hP; omega)
  have h1 := hu.trans (Nat.mul_le_mul_left _ (le_of_not_gt h))
  have h2 := Nat.mul_le_mul_right C (show 3*((4*j+6)/3) ≤ 4*j+6 by omega)
  linarith only [block_size d a b hk ho,hC,h1,h2]

theorem block_from_family {A T : Finset ℕ} {D : ℕ}
    (hD : 1 < D) (hdis : Disjoint A T)
    (hA : A.card = (2*j+4)*C) (hT : T.card = C)
    (hp : ∀ p ∈ A ∪ T, p.Prime)
    (sep : ∀ p ∈ A ∪ T, ∀ q ∈ A ∪ T, p ≠ q →
      (cycleSum D p).Coprime (cycleSum D q))
    (he : K = (∏ p ∈ A ∪ T, cycleSum D p).primeFactors)
    (hP : P.Prime) (hmin : 2 < P) (hs : K ⊆ s.primeFactors)
    (hbig : ∀ p ∈ K, P ≤ p) (hV : ∀ p ∈ K, s.factorization p = P-1) :
    LargeBlock P s K ∧ (2*j+5)*C ≤ K.card := by
  refine ⟨⟨hP,hmin,hs,hbig,hV⟩,?_⟩
  have h := separate_support hD hp sep
  rw [card_union_of_disjoint hdis,hA,hT,← he] at h
  rwa [show (2*j+5)*C = (2*j+4)*C + C by ring]

theorem odd_count {F U : Finset ℕ}
    (hs : s.primeFactors ⊆ F ∪ U)
    (hF : ∀ q ∈ F, Even (s.factorization q)) (hU : 2*U.card ≤ C) :
    2*(oddSet s).card ≤ C := by
  refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) hU
  intro p hp
  obtain ⟨hmem,ho⟩ := mem_filter.mp hp
  exact (mem_union.mp (hs hmem)).resolve_left (fun h => Nat.not_odd_iff_even.mpr (hF p h) ho)

end
end RedAMulti

