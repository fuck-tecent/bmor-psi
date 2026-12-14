import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkDefs
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Packet

/-! Adapted from PortWangSieveSbbSameBandPairLowerPremise.MarkReady (MarkCap)
by the Goldbach-Proofs contributors (Apache-2.0). Coefficient bounds for the
two marked layers, using the signed indicator of
PortWangSieveS1BaseCountLowerPremise/SieveLayers.lean
(Goldbach-Proofs 535756d182695a46dcc52db63def774131db933d, Apache-2.0). -/

open BB.Mark (tags large)
open Finset WangSieve Dyadic2k.RI
open WangS1.Split (Bounded Length liftSeed)
open Wang2.Pack (Small Capped Weight mul_item)
open scoped Classical
noncomputable section
namespace PM.Mark

variable {c : Cell} {k D N n : ℕ} {s t : ℝ} {A B P : Finset ℕ}
  {seed : ArithmeticFunction ℝ} {u : Bool}

private lemma outer_data (h : Wang2.Sort.outer c.pass false k D P n ≠ 0) :
    rosserPermitted P D false n := by
  change Wang2.Cut.weight (Wang2.Sort.allow k c.pass) P D n ≠ 0 at h
  have h' := (Wang2.Cut.weight_ne h).2
  change mainRosser P D false n ≠ 0 at h'
  by_contra hh
  exact h' (by rw [rosser_signed_indicator, ite_eq_right hh])

private lemma sift_data (h : sift c u k D s t P n ≠ 0) :
    (large k s t n ↔ u = true) ∧ rosserPermitted P D false n := by
  change (if large k s t n ↔ u = true then
    Wang2.Sort.outer c.pass false k D P n else 0) ≠ 0 at h
  split at h
  · exact ⟨by assumption, outer_data h⟩
  · exact (h rfl).elim

private lemma sup_of_permitted {g : Weight} (hp : ∀ p ∈ P, Nat.Prime p)
    (hg : ∀ n, g n ≠ 0 → rosserPermitted P D false n) :
    HasPrimeSupport P g := by
  intro n hn
  obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp (hg n hn).1
  have h := Nat.primeFactors_mono hd hne
  rwa [Nat.primeFactors_prod hp] at h

private lemma outer_sup (hp : ∀ p ∈ P, Nat.Prime p) :
    HasPrimeSupport P (Wang2.Sort.outer c.pass false k D P) :=
  sup_of_permitted hp (fun _ => outer_data)

private lemma sift_sup (hp : ∀ p ∈ P, Nat.Prime p) :
    HasPrimeSupport P (sift c u k D s t P) :=
  sup_of_permitted hp (fun _ h => (sift_data h).2)

private lemma outer_size : Small 0 (Wang2.Sort.outer c.pass false k D P) := by
  intro n
  rw [pow_zero]
  exact Wang2.Cut.weight_abs_le_one (Wang2.Sort.allow k c.pass) P D n

private lemma sift_size : Small 0 (sift c u k D s t P) := by
  intro n
  rw [pow_zero]
  change |if large k s t n ↔ u = true then
    Wang2.Sort.outer c.pass false k D P n else 0| ≤ 1
  split
  · exact Wang2.Cut.weight_abs_le_one (Wang2.Sort.allow k c.pass) P D n
  · simp

private lemma tag_mem_one (hn : tags A n ≠ 0) : n ∈ A ∧ tags A n = 1 := by
  rw [tags, arith_sum_apply] at hn ⊢
  obtain ⟨p,hp,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [WangSieve.mark_apply] at h
  split at h
  · obtain ⟨rfl,hne⟩ : n = p ∧ n ≠ 0 := by assumption
    refine ⟨hp, ?_⟩
    rw [sum_eq_single_of_mem n hp]
    · simp [WangSieve.mark_apply, hne]
    · intro q _ hq
      simp [WangSieve.mark_apply, Ne.symm hq]
  · exact (h rfl).elim

/-- Dividing off a prime from a disjoint set has at most one nonzero contribution. -/
private lemma single_tag {g : Weight} (hp : ∀ p ∈ A, Nat.Prime p)
    (avoid : ∀ p ∈ A, ∀ d, g d ≠ 0 → ¬p ∣ d) (hg : Small 0 g) :
    Small 0 (tags A * g) := by
  intro m
  by_cases hn : (tags A * g) m = 0
  · simp [hn]
  have hpos := Wang2.Pack.pos hn
  obtain ⟨p,d,rfl,hp',hd⟩ := mul_item hn
  have hmem := tag_mem_one hp'
  have hprime := hp p hmem.1
  rw [ArithmeticFunction.mul_apply, sum_eq_single_of_mem (p,d)
    (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hpos.ne'⟩)]
  · change |tags A p * g d| ≤ _
    simpa only [hmem.2,one_mul,pow_zero] using hg d
  · rintro ⟨q,e⟩ hqe hne
    change tags A q * g e = 0
    by_contra h
    have he := right_ne_zero_of_mul h
    have hq := (tag_mem_one (left_ne_zero_of_mul h)).1
    have hmul : q*e = p*d := (Nat.mem_divisorsAntidiagonal.mp hqe).1
    have hdvd : p ∣ q*e := hmul.symm ▸ dvd_mul_right _ _
    have hpq := (hprime.dvd_mul.mp hdvd).resolve_right (avoid p hmem.1 e he)
    have heq := (Nat.prime_dvd_prime_iff_eq hprime (hp q hq)).mp hpq
    subst q
    exact hne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hprime.pos hmul))

private lemma marked_small {g : Weight} (f : Data c k D s t A B P)
    (hsup : HasPrimeSupport P g) (hsize : Small 0 g)
    (hs : Bounded 0 (liftSeed seed)) :
    Small 1 (seed * ((tags A * tags B) * g)) := by
  have hseed : Small 0 seed := by
    intro n
    have hi := hs n
    change ‖(seed n : ℂ)‖ ≤ _ at hi
    simpa using hi
  have avoids : ∀ {p : ℕ}, p.Prime → p ∉ P → ∀ d, g d ≠ 0 → ¬p ∣ d :=
    fun hp' h d hd hpd => h (hsup d hd (Nat.mem_primeFactors.mpr
      ⟨hp',hpd,(Wang2.Pack.pos hd).ne'⟩))
  rw [mul_assoc (tags A)]
  apply hseed.times (J := 0)
  refine single_tag (fun p h => (f.left p h).1) ?_
    (single_tag (fun q h => (f.right q h).1) ?_ hsize)
  · intro p hp n hn hpd
    have hprime := (f.left p hp).1
    obtain ⟨q,d,rfl,hq,hd⟩ := mul_item hn
    have hq' := (tag_mem_one hq).1
    rcases hprime.dvd_mul.mp hpd with he|he
    · have hpq := (Nat.prime_dvd_prime_iff_eq hprime (f.right q hq').1).mp he
      exact disjoint_left.mp f.ab hp (hpq.symm ▸ hq')
    · exact avoids hprime (disjoint_left.mp f.ap hp) d hd he
  · intro q hq n hn
    exact avoids (f.right q hq).1 (disjoint_left.mp f.bp hq) n hn

private lemma marked_unit {g : Weight} (f : Data c k D s t A B P)
    (hsup : HasPrimeSupport P g) (hs : Wang2.Pack.Unit N seed)
    (hc : ∀ p ∈ A ∪ B ∪ P, ¬p ∣ N) :
    Wang2.Pack.Unit N (seed * ((tags A * tags B) * g)) := by
  refine hs.times (Wang2.Pack.Unit.times (Wang2.Pack.Unit.times ?_ ?_) ?_)
  · intro p hp
    have h := (tag_mem_one hp).1
    exact ((f.left p h).1.coprime_iff_not_dvd.mpr
      (hc p (mem_union_left _ (mem_union_left _ h)))).symm
  · intro p hp
    have h := (tag_mem_one hp).1
    exact ((f.right p h).1.coprime_iff_not_dvd.mpr
      (hc p (mem_union_left _ (mem_union_right _ h)))).symm
  · intro n hn
    exact prime_support_coprime (fun p h => hc p (mem_union_right _ h)) hsup hn

theorem line_small (f : Data c k D s t A B P) (u : Bool)
    (hs : Bounded 0 (liftSeed seed)) :
    Wang2.Pack.Small 1 (line c u k D s t A B P seed) :=
  marked_small f (sift_sup f.f.prime) sift_size hs

theorem line_unit (f : Data c k D s t A B P) (u : Bool)
    (hs : Wang2.Pack.Unit N seed)
    (hc : ∀ p ∈ A ∪ B ∪ P, ¬p ∣ N) :
    Wang2.Pack.Unit N (line c u k D s t A B P seed) :=
  marked_unit f (sift_sup f.f.prime) hs hc

theorem line_eq (c : Cell) (k D : ℕ) (s t : ℝ) (A B P : Finset ℕ)
    (seed : ArithmeticFunction ℝ) :
    line c true k D s t A B P seed + line c false k D s t A B P seed =
      whole c k D A B P seed := by
  rw [line,line,whole,← mul_add,← mul_add]
  congr 2
  ext d
  rw [add_apply]
  by_cases hd : large k s t d <;> simp [sift, hd]

private lemma raw_upper (hk : 0 < k) (p : ℕ) : (p:ℝ) ≤ (2^k:ℝ)^(raw k p) := by
  unfold raw
  rw [← Real.rpow_natCast_mul (by norm_num), mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
    Real.rpow_natCast]
  exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2:ℕ)) p).le

private lemma cap_tags (hk : 0 < k) {a : ℝ}
    (hA : ∀ p ∈ A, p.Prime ∧ up k p = a)
    (hn : tags A n ≠ 0) : (n:ℝ) ≤ (2^k:ℝ)^a := by
  obtain ⟨_,rfl⟩ := hA n (tag_mem_one hn).1
  unfold up
  exact (raw_upper hk n).trans
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
      (le_add_of_nonneg_right (by positivity)))

private lemma marked_cap_of {g : Weight} (f : Data c k D s t A B P) (hk : 0 < k)
    (hl : Length k (1/100000) (liftSeed seed)) {a b : ℝ}
    (hcap : ∀ d, g d ≠ 0 → (d:ℝ) ≤ (2^k:ℝ)^a)
    (hab : 1/100000 + (s+t+a) ≤ b) :
    Capped (2^k) b (seed * ((tags A * tags B) * g)) := by
  intro n hn
  obtain ⟨z,m,rfl,hz,hm⟩ := mul_item hn
  obtain ⟨y,d,rfl,hy,hd⟩ := mul_item hm
  obtain ⟨p,q,rfl,hp,hq⟩ := mul_item hy
  have hz' := hl z (by simpa [liftSeed] using hz)
  refine ⟨by positivity, ?_⟩
  push_cast
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hab)
  have hpos : (0:ℝ) < 2^k := by positivity
  rw [Real.rpow_add hpos,Real.rpow_add hpos,Real.rpow_add hpos]
  gcongr
  · exact cap_tags hk f.left hp
  · exact cap_tags hk f.right hq
  · exact hcap d hd

theorem line_capped (f : Data c k D s t A B P) (u : Bool) (hk : 0 < k)
    (hl : Length k (1/100000) (liftSeed seed)) :
    Wang2.Pack.Capped (2^k) 0.595 (line c u k D s t A B P seed) := by
  apply marked_cap_of f hk hl (a := c.R - 1/100000)
  · intro d hd
    have hd' : (d : ℝ) < D := Nat.cast_lt.mpr (sift_data hd).2.2.1
    exact hd'.le.trans f.f.cost
  · unfold Cell.R
    linarith [f.valid.hhi, f.shi, f.hi]

theorem line_low_capped (f : Data c k D s t A B P) (hk : 0 < k)
    (hl : Length k (1/100000) (liftSeed seed)) :
    Wang2.Pack.Capped (2^k) 0.49501 (line c false k D s t A B P seed) := by
  apply marked_cap_of f hk hl (a := 0.495 - s - t)
  · intro d hd
    have he := sift_data hd
    have hs : ¬large k s t d := fun h => Bool.false_ne_true (he.1.mp h)
    have hsum : ∑ p ∈ d.primeFactors, Wang2.Sort.bin k p ≤ 0.495 - s - t := by
      change ¬0.495 ≤ s + t + ∑ p ∈ d.primeFactors, Wang2.Sort.bin k p at hs
      linarith
    have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rw [Nat.primeFactors_prod f.f.prime] at hsq
    have hprod := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd
      (Nat.mem_divisors.mp he.2.1).1)
    have hpos : (0:ℝ) < 2^k := by positivity
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hsum)
    rw [Real.rpow_sum_of_pos hpos]
    nth_rw 1 [← hprod]
    push_cast
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
    intro p hp
    exact JointTenth.Sort.bin_covers hk ((f.f.cap p (sift_sup f.f.prime d hd hp)).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)))
  · linarith

theorem whole_small (f : Data c k D s t A B P)
    (hs : Bounded 0 (liftSeed seed)) :
    Wang2.Pack.Small 1 (whole c k D A B P seed) :=
  marked_small f (outer_sup f.f.prime) outer_size hs

theorem whole_unit (f : Data c k D s t A B P)
    (hs : Wang2.Pack.Unit N seed)
    (hc : ∀ p ∈ A ∪ B ∪ P, ¬p ∣ N) :
    Wang2.Pack.Unit N (whole c k D A B P seed) :=
  marked_unit f (outer_sup f.f.prime) hs hc

theorem whole_capped (f : Data c k D s t A B P) (hc : c.Single) (hk : 0 < k)
    (hl : Length k (1/100000) (liftSeed seed)) :
    Wang2.Pack.Capped (2^k) 0.58205 (whole c k D A B P seed) := by
  apply marked_cap_of f hk hl (a := c.R - 1/100000)
  · intro d hd
    have hd' : (d : ℝ) < D := Nat.cast_lt.mpr (outer_data hd).2.1
    exact hd'.le.trans f.f.cost
  · unfold Cell.R
    linarith [hc.cap, f.shi, f.hi]

end PM.Mark
end
