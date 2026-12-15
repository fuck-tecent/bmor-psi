import Conjectures.OddPerfect.RedASoleHubAndWindow.RedAWide

/-! The old rows of length P emit into a restricted set of large columns.
No congruence tuning, analytic input or short-order budget is used. -/
namespace RedAMulti
open Finset RedAOneStep
open scoped Classical
noncomputable section
variable {j n r s m p q P C : ℕ} {K : Finset ℕ}

/-- The distinguished subset may be chosen from the upstream sigAT. -/
structure LargeBlock (P s : ℕ) (K : Finset ℕ) : Prop where
  prime : P.Prime
  lower : 2 < P
  sub : K ⊆ s.primeFactors
  big : ∀ p ∈ K, P ≤ p
  old : ∀ p ∈ K, s.factorization p = P-1

def largeSet (P m : ℕ) := m.primeFactors.filter fun q => P ≤ q

def raisedAt (s m p : ℕ) := m.factorization p - (sqCover s).factorization p

def largeGain (P s m : ℕ) := ∑ p ∈ largeSet P m, raisedAt s m p

theorem prime_length_output (hP : P.Prime) (hq : q.Prime) (hp : p.Prime)
    (hd : q ∣ cycleSum P p) : q = P ∨ P ∣ q-1 := by
  have he : cycleSum P p * (p-1) + 1 = p^P := by
    simpa only [Nat.sub_add_cancel hp.one_lt.le,cycleSum] using geom_sum_mul_add (p-1) P
  let : Fact q.Prime := ⟨hq⟩
  have hpow : (p : ZMod q)^P = 1 := by
    rw [← Nat.cast_pow,← he,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul,zero_add]
  rcases hP.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h|h
  · left
    have hm : p ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
      (by simpa using orderOf_eq_one_iff.mp h)
    have hc : cycleSum P p ≡ ∑ _ ∈ range P, (1 : ℕ) [MOD q] :=
      Nat.ModEq.sum fun i _ => by simpa only [one_pow] using hm.pow i
    have hh : q ∣ P := by simpa using (hc.dvd_iff (dvd_refl q)).mp hd
    exact (Nat.prime_dvd_prime_iff_eq hq hP).mp hh
  · right
    have hx : (p : ZMod q) ≠ 0 := by
      intro hz
      rw [hz,zero_pow hP.ne_zero] at hpow
      exact zero_ne_one hpow
    rw [← h]
    exact ZMod.orderOf_dvd_card_sub_one hx

theorem block_charge (d : Seed j n r s) (a : Completion n m)
    (b : LargeBlock P s K) :
    (K.filter fun p => m.factorization p = P-1).card ≤
      1 + ∑ q ∈ largeSet P m, (m/s).factorization q := by
  have hsub := b.sub.trans (Nat.primeFactors_mono (s_dvd d a) a.pos.ne')
  refine ticket_bound d a ((filter_subset _ K).trans hsub)
    (show largeSet P m ⊆ m.primeFactors from filter_subset _ _) ?_
  intro p hp q hq hd
  obtain ⟨hpk,hval⟩ := mem_filter.mp hp
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hp' := Nat.prime_of_mem_primeFactors (hsub hpk)
  unfold outRow at hd
  rw [hval,Nat.sub_add_cancel b.prime.pos] at hd
  refine mem_filter.mpr ⟨hq,?_⟩
  rcases prime_length_output b.prime hqp hp' hd with hh|hh
  · omega
  · have := Nat.le_of_dvd (show 0 < q-1 by have := hqp.one_lt; omega) hh
    omega

theorem absent_val {x p : ℕ} (h : p ∉ x.primeFactors) : x.factorization p = 0 := by
  by_contra hn
  exact h (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hn)

theorem gain_compare_val (hs : s ∣ m) (p : ℕ) :
    (m/s).factorization p ≤ raisedAt s m p + if p ∈ oddSet s then 1 else 0 := by
  rw [residual_val hs]
  unfold raisedAt
  by_cases hp : p ∈ s.primeFactors
  · rw [cover_val hp]
    by_cases ho : Odd (s.factorization p)
    · rw [ite_eq_left (show p ∈ oddSet s from mem_filter.mpr ⟨hp,ho⟩)]
      omega
    · obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp ho
      omega
  · have ha : p ∉ (sqCover s).primeFactors := by rwa [cover_support]
    rw [absent_val ha]
    omega

theorem large_capacity (hs : s ∣ m) (P : ℕ) :
    (∑ p ∈ largeSet P m, (m/s).factorization p) ≤ largeGain P s m + (oddSet s).card := by
  have he := sum_le_sum (s := largeSet P m) fun p _ => gain_compare_val hs p
  rw [sum_add_distrib,← card_filter,filter_mem_eq_inter] at he
  exact he.trans (Nat.add_le_add_left (card_le_card inter_subset_right) _)

theorem raised_block (d : Seed j n r s) (a : Completion n m)
    (b : LargeBlock P s K) :
    2 * (K.filter fun p => ¬ m.factorization p = P-1).card ≤ largeGain P s m := by
  have hsub : K ⊆ largeSet P m := by
    intro p hp
    exact mem_filter.mpr ⟨Nat.primeFactors_mono (s_dvd d a) a.pos.ne' (b.sub hp), b.big p hp⟩
  have hsm := (Nat.factorization_le_iff_dvd d.hs.ne' a.pos.ne').mpr (s_dvd d a)
  rw [card_filter,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset (f := raisedAt s m) hsub)
  refine sum_le_sum fun p hp => ?_
  split
  · rename_i hne
    have he := b.old p hp
    have hle : s.factorization p ≤ m.factorization p := hsm p
    obtain ⟨k,hk⟩ := a.even p
    obtain ⟨t,ht⟩ := b.prime.even_sub_one (ne_of_gt b.lower)
    unfold raisedAt
    rw [cover_val (b.sub hp)]
    omega
  · simp

/-- Unchanged rows each cost one unit, changed rows cost at least two.
The same lifted column can count on both sides, hence the factor three. -/
theorem block_cut (d : Seed j n r s) (a : Completion n m)
    (b : LargeBlock P s K) :
    2*K.card ≤ 2 + 2*(oddSet s).card + 3*largeGain P s m := by
  have h1 := block_charge d a b
  have h2 := large_capacity (s_dvd d a) P
  have h3 := raised_block d a b
  have h4 := card_filter_add_card_filter_not (s := K) (fun p => m.factorization p = P-1)
  omega

theorem block_size (d : Seed j n r s) (a : Completion n m)
    (b : LargeBlock P s K) (hk : (2*j+5)*C ≤ K.card) (ho : 2*(oddSet s).card ≤ C) :
    (4*j+9)*C ≤ 2 + 3*largeGain P s m := by
  linarith only [block_cut d a b,hk,ho]

theorem large_raised (d : Seed j n r s) (a : Completion n m)
    (b : LargeBlock P s K) (hk : 1 + (oddSet s).card < K.card) :
    ∃ q ∈ m.primeFactors, P ≤ q ∧ (sqCover s).factorization q < m.factorization q := by
  have h := block_cut d a b
  have hn : largeGain P s m ≠ 0 := by omega
  obtain ⟨q,hq,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hq,hle⟩ := mem_filter.mp hq
  refine ⟨q,hq,hle,?_⟩
  unfold raisedAt at hne
  omega

end
end RedAMulti

