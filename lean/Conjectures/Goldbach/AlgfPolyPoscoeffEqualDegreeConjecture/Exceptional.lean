import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Progressions
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Trace

/-! A reciprocal lift is determined by the first half of its interior coefficients. -/

namespace PosSplit
open Polynomial Finset
open scoped Classical

private lemma lift_bit (f : Polynomial ℤ) {n i : ℕ} (G : R) (hi : 0 < i) (hin : i < n) :
    ((liftH f n G).coeff i : F) = (f.coeff i : F) - G.coeff i := by
  rw [coeff_liftH f n G hin.le, liftAt, ite_eq_right hi.ne', ite_eq_right hin.ne]
  rcases binary_cases (f.coeff i : F) with h|h <;>
    rcases binary_cases (G.coeff i) with e|e <;> rw [h,e] <;> decide

private lemma symm_card (f : Polynomial ℤ) {n : ℕ} (hn : 2 ≤ n) (a b : R) :
    ((pairBase n a b).filter (fun G => (liftH f n G).reverse = liftH f n G)).card ≤
      2^(n/2) := by
  let code : R → Fin (n/2) → F := fun G i => ((liftH f n G).coeff (i.val+1) : F)
  have hcard : (univ : Finset (Fin (n/2) → F)).card = 2^(n/2) := by
    simp [F, ZMod.card]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn code (fun _ _ => mem_univ _) ?_
  intro G hG H hH hcode
  obtain ⟨hg, hrevG⟩ := mem_filter.mp hG
  obtain ⟨hh, hrevH⟩ := mem_filter.mp hH
  have hg' := (mem_pairBase.mp hg).1
  have hh' := (mem_pairBase.mp hh).1
  obtain ⟨gm, gd⟩ := mem_monics.mp (mem_primes.mp hg').1
  obtain ⟨hm, hd⟩ := mem_monics.mp (mem_primes.mp hh').1
  have hlow : ∀ j, 0 < j → j ≤ n/2 →
      ((liftH f n G).coeff j : F) = ((liftH f n H).coeff j : F) := by
    rintro (_|j) hj hj'
    · omega
    exact congrFun hcode ⟨j, by omega⟩
  ext i
  rcases lt_trichotomy i n with hi | rfl | hi
  · by_cases h0 : i = 0
    · rw [h0, prime_zero hn hg', prime_zero hn hh']
    have he : ((liftH f n G).coeff i : F) = ((liftH f n H).coeff i : F) := by
      rcases le_or_gt i (n/2) with h | h
      · exact hlow i (by omega) h
      · rw [← hrevG, ← hrevH, coeff_reverse, coeff_reverse, natDegree_liftH,
          natDegree_liftH, revAt_le hi.le]
        exact hlow (n-i) (by omega) (by omega)
    rw [lift_bit f G (by omega) hi, lift_bit f H (by omega) hi] at he
    exact sub_right_inj.mp he
  · have heG : G.coeff i = 1 := by rwa [← gd]
    have heH : H.coeff i = 1 := by rwa [← hd]
    exact heG.trans heH.symm
  · rw [coeff_eq_zero_of_natDegree_lt (gd.trans_lt hi),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]

private lemma half_growth (m : ℕ) (hm : 64 ≤ m) : 2000*m ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

theorem symm_bound (f : Polynomial ℤ) {n : ℕ} (hn : 128 ≤ n) (a b : R) :
    (((pairBase n a b).filter (fun G => (liftH f n G).reverse = liftH f n G)).card : ℝ) ≤
      (1/1000 : ℝ) * 2^n / n := by
  have hg := half_growth (n - n/2) (by omega)
  have ht : 1000*n ≤ 2^(n - n/2) := by omega
  have hcard := symm_card f (by omega : 2 ≤ n) a b
  have hl : 1000*n*((pairBase n a b).filter
      (fun G => (liftH f n G).reverse = liftH f n G)).card ≤ 2^n := by
    refine (Nat.mul_le_mul ht hcard).trans ?_
    rw [← pow_add, Nat.sub_add_cancel (by omega : n/2 ≤ n)]
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [le_div_iff₀ hnr, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by norm_num : 0 < (1000 : ℝ))]
  rw [mul_comm _ (1000 : ℝ), mul_comm _ (n : ℝ), ← mul_assoc]
  exact_mod_cast hl

end PosSplit

/-!
Local bounds for the sieve by reciprocal divisors.
In degree r ≥ 2 there are at most 2^(r−2) monic irreducible binary
polynomials, by imposing the values at zero and one. The trace substitution
produces polynomials A of degree 2r whose prime factors have degree at least r.
This gives an explicit totient estimate also when A is not irreducible.
-/

noncomputable section
namespace PosSplit.Recip
open Polynomial Finset
open scoped Classical

lemma monic_of_ne {P : R} (h : P ≠ 0) : P.Monic :=
  (binary_cases P.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr h)

private lemma prime_eq {P Q : R} (hp : Irreducible P) (hq : Irreducible Q)
    (hd : P ∣ Q) : P = Q :=
  eq_of_monic_of_associated (monic_of_ne hp.ne_zero) (monic_of_ne hq.ne_zero)
    (hp.associated_of_dvd hq hd)

private lemma xp_irr : Irreducible (X + 1 : R) := by
  simpa only [CharTwo.sub_eq_add, C_1] using irreducible_X_sub_C (1 : F)

lemma degree_one {P : R} (hp : Irreducible P) (hd : P.natDegree = 1) :
    P = X ∨ P = X + 1 := by
  have h₁ : P.coeff 1 = 1 := by
    rw [← hd, coeff_natDegree]
    exact monic_of_ne hp.ne_zero
  have h := P.as_sum_range_C_mul_X_pow
  rw [hd, sum_range_succ, sum_range_succ, sum_range_zero, h₁] at h
  rcases binary_cases (P.coeff 0) with e | e
  · left
    simpa only [e, C_0, C_1, zero_mul, zero_add, one_mul, pow_one] using h
  · right
    simpa only [e, C_1, pow_zero, zero_add, one_mul, pow_one, add_comm] using h

lemma card_primes_le {r : ℕ} (hr : 2 ≤ r) :
    (primes r).card ≤ 2 ^ (r-2) := by
  have hx : (X * (X+1) : R).natDegree = 2 := by
    rw [natDegree_mul X_ne_zero Xp1_ne_zero, natDegree_X, natDegree_Xp1]
  have h0 : (X * (X+1) : R) ≠ 0 := mul_ne_zero X_ne_zero Xp1_ne_zero
  have hc : IsCoprime (X : R) (X+1) :=
    irreducible_X.coprime_iff_not_dvd.mpr (by simp [X_dvd_iff])
  have hs : primes r ⊆ (monics r).filter (fun P => (X * (X+1) : R) ∣ P - 1) := by
    intro P hP
    obtain ⟨hPm,hPi⟩ := mem_primes.mp hP
    refine mem_filter.mpr ⟨hPm, hc.mul_dvd (X_dvd_iff.mpr ?_) ?_⟩
    · simp [prime_zero hr hP]
    have he : P.eval 1 = 1 := by
      refine (binary_cases _).resolve_left ?_
      intro h
      have hd : P.natDegree = 1 := natDegree_eq_of_degree_eq_some
        (degree_eq_one_of_irreducible_of_root hPi (show P.IsRoot 1 from h))
      have hd' := (mem_monics.mp hPm).2
      omega
    rw [← CharTwo.sub_eq_add, ← C_1, dvd_iff_isRoot, IsRoot]
    simp [he]
  apply (card_le_card hs).trans
  rw [card_monics_mod h0 (hx.le.trans hr), hx]

private lemma degree_two {P : R} (hp : Irreducible P) (hd : P.natDegree = 2) :
    P = phi3 := by
  have hc : (primes 2).card ≤ 1 := card_primes_le (r := 2) le_rfl
  apply card_le_one.mp hc
  · exact mem_primes.mpr ⟨mem_monics.mpr ⟨monic_of_ne hp.ne_zero, hd⟩, hp⟩
  · exact mem_primes.mpr ⟨mem_monics.mpr ⟨monic_of_ne phi3_ne_zero, natDegree_phi3⟩,
      phi3_irreducible⟩

/-- The lower bound for the totient of one divisor of degree 2r. -/
def totLower (r : ℕ) : ℝ :=
  if r = 2 then 15 else ((2:ℝ)^r - 1)^2

lemma totLower_pos (r : ℕ) (hr : 2 ≤ r) : 0 < totLower r := by
  unfold totLower
  split
  · norm_num
  · have h : 1 < (2:ℝ)^r := one_lt_pow₀ (by norm_num) (by omega)
    exact pow_pos (sub_pos.mpr h) _

private lemma prime_or_pair {A : R} {r : ℕ} (hr : 2 ≤ r) (hd : A.natDegree = 2*r)
    (hn : ¬ phi3 ∣ A) (hmin : ∀ p : R, Irreducible p → p ∣ A → r ≤ p.natDegree) :
    Irreducible A ∨ ∃ u v : R, A = u*v ∧ Irreducible u ∧ Irreducible v ∧
      u.natDegree = r ∧ v.natDegree = r ∧ r ≠ 2 := by
  have h0 : A ≠ 0 := fun h => hn (h ▸ dvd_zero _)
  have hnu : ¬ IsUnit A := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  have hf {u : R} (hu : ¬ IsUnit u) (hdu : u ∣ A) :
      r ≤ u.natDegree ∧ (u.natDegree = r → Irreducible u) := by
    have hu0 : u ≠ 0 := ne_zero_of_dvd_ne_zero h0 hdu
    obtain ⟨p, hp, hpu⟩ := WfDvdMonoid.exists_irreducible_factor hu hu0
    have h₁ := hmin p hp (hpu.trans hdu)
    have h₂ := natDegree_le_of_dvd hpu hu0
    refine ⟨h₁.trans h₂, fun he => ?_⟩
    have h : u = p := eq_of_monic_of_dvd_of_natDegree_le (monic_of_ne hp.ne_zero)
      (monic_of_ne hu0) hpu (by omega)
    exact h.symm ▸ hp
  by_cases hirr : Irreducible A
  · exact Or.inl hirr
  right
  rw [irreducible_iff] at hirr
  push Not at hirr
  obtain ⟨u,v,he,hu,hv⟩ := hirr hnu
  have huA : u ∣ A := ⟨v,he⟩
  have hvA : v ∣ A := ⟨u,by rw [he,mul_comm]⟩
  obtain ⟨hu₁,hu₂⟩ := hf hu huA
  obtain ⟨hv₁,hv₂⟩ := hf hv hvA
  have huv : u.natDegree + v.natDegree = 2*r := by
    rw [← natDegree_mul (ne_zero_of_dvd_ne_zero h0 huA) (ne_zero_of_dvd_ne_zero h0 hvA), ← he, hd]
  have hui := hu₂ (by omega)
  refine ⟨u,v,he,hui,hv₂ (by omega),by omega,by omega,fun he' => hn ?_⟩
  rw [← degree_two hui (by omega)]
  exact huA

private def factor (p : R) : ℝ := 1 - 1 / (2:ℝ)^p.natDegree

private def Cover (M : R) (S : Finset R) : Prop :=
  (∀ p ∈ S, Irreducible p) ∧ ∀ p : R, Irreducible p → p ∣ M → p ∈ S

private def base : Finset R := {X+1, phi3}

private lemma cover_base : Cover smallMod base := by
  constructor
  · intro p hp
    simp only [base, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact xp_irr
    · exact phi3_irreducible
  intro p hp h
  simp only [base, mem_insert, mem_singleton]
  rcases hp.prime.dvd_or_dvd h with h₁ | h₂
  · exact Or.inl (prime_eq hp xp_irr (hp.prime.dvd_of_dvd_pow h₁))
  exact Or.inr (prime_eq hp phi3_irreducible h₂)

private lemma cover_insert {M u : R} {S : Finset R}
    (h : Cover M S) (hu : Irreducible u) : Cover (M*u) (insert u S) := by
  constructor
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hu
    exact h.1 p hp
  intro p hp hpu
  rcases hp.prime.dvd_or_dvd hpu with hd | hd
  · exact mem_insert_of_mem (h.2 p hp hd)
  exact mem_insert.mpr (Or.inl (prime_eq hp hu hd))

private lemma factor_nonneg (p : R) : 0 ≤ factor p := by
  rw [factor, sub_nonneg, div_le_iff₀ (by positivity), one_mul]
  exact one_le_pow₀ (by norm_num)

private def mass (M : R) (S : Finset R) : ℝ := (2:ℝ)^M.natDegree * ∏ p ∈ S, factor p

private lemma mass_base : mass smallMod base = 6 := by
  have hn : X+1 ∉ ({phi3} : Finset R) := by
    rw [mem_singleton]
    intro h
    have h' := natDegree_Xp1
    rw [h, natDegree_phi3] at h'
    contradiction
  rw [mass, natDegree_smallMod, base, prod_insert hn, prod_singleton, factor, factor,
    natDegree_Xp1, natDegree_phi3]
  norm_num

private lemma mass_insert {M u : R} (hM : M ≠ 0) (hu : u ≠ 0) (S : Finset R) :
    mass M S * ((2:ℝ)^u.natDegree - 1) ≤ mass (M*u) (insert u S) := by
  have hprod : factor u * ∏ p ∈ S, factor p ≤ ∏ p ∈ insert u S, factor p := by
    by_cases h : u ∈ S
    · rw [insert_eq_of_mem h]
      exact mul_le_of_le_one_left (prod_nonneg fun p _ => factor_nonneg p)
        (sub_le_self _ (by positivity))
    rw [prod_insert h]
  rw [mass, mass, natDegree_mul hM hu, pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (by positivity))
  unfold factor
  field_simp
  exact le_of_eq (by ring)

lemma coprime_small {A : R} {r : ℕ} (hr : 2 ≤ r) (hn : ¬ phi3 ∣ A)
    (hmin : ∀ p : R, Irreducible p → p ∣ A → r ≤ p.natDegree) : IsCoprime smallMod A := by
  have hx : IsCoprime (X+1 : R) A := by
    refine xp_irr.coprime_iff_not_dvd.mpr fun h => ?_
    have := hmin _ xp_irr h
    rw [natDegree_Xp1] at this
    omega
  exact hx.pow_left.mul_left (phi3_irreducible.coprime_iff_not_dvd.mpr hn)

/-- The support supplied to the sieve may be a strict superset of the prime
support. In particular the same argument covers repeated prime factors. -/
theorem local_data {A : R} {r : ℕ} (hr : 2 ≤ r) (hd : A.natDegree = 2*r)
    (hn : ¬ phi3 ∣ A) (hmin : ∀ p : R, Irreducible p → p ∣ A → r ≤ p.natDegree) :
    ∃ S : Finset R, (∀ p ∈ S, Irreducible p) ∧
      (∀ p : R, Irreducible p → p ∣ smallMod*A → p ∈ S) ∧
      6 * totLower r ≤ (2:ℝ)^(smallMod*A).natDegree * ∏ p ∈ S, (1-1/(2:ℝ)^p.natDegree) := by
  rcases prime_or_pair hr hd hn hmin with hi | ⟨u,v,he,hu,hv,hdu,hdv,hr'⟩
  · have hc := cover_insert cover_base hi
    refine ⟨_,hc.1,hc.2,?_⟩
    refine le_trans ?_ (mass_insert smallMod_ne_zero hi.ne_zero base)
    rw [mass_base, hd, totLower]
    gcongr
    split
    · subst r
      norm_num
    rw [Nat.mul_comm, pow_mul]
    have h : 1 ≤ (2:ℝ)^r := one_le_pow₀ (by norm_num)
    nlinarith only [h]
  · subst A
    rw [← mul_assoc]
    have hc := cover_insert (cover_insert cover_base hu) hv
    refine ⟨_,hc.1,hc.2,?_⟩
    refine le_trans ?_ (mass_insert (mul_ne_zero smallMod_ne_zero hu.ne_zero) hv.ne_zero
      (insert u base))
    have ht : 0 ≤ (2:ℝ)^v.natDegree - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mass_insert smallMod_ne_zero hu.ne_zero base) ht)
    rw [mass_base, hdu, hdv, totLower, ite_eq_right hr', sq, mul_assoc]

end PosSplit.Recip

end

/-!
A telescoping majorant for all reciprocal sieve levels. The variable r is
half the degree. Levels 2 and 3 are reserved for direct progression estimates.
Levels 4 through 7 are treated individually. From level 8
the local sieve bound is geometric; for 4r > n we include the tail of the
elementary bound r / 2^r, which starts only at level 33.
-/

noncomputable section
namespace PosSplit.FastRecip
open Finset Polynomial Recip

/-- The powers of X take up at least one unit of the total prime power
weight in every degree above one. In particular there are at most three
quartic primes over the binary field. -/
private lemma prime_strict {r : ℕ} (hr : 2 ≤ r) :
    r * (primes r).card < 2^r := by
  let T := (primes r).image (fun p => (p, (1:ℕ)))
  have hn : (X,r) ∉ T := by
    rintro h
    obtain ⟨p, _, e⟩ := mem_image.mp h
    have : 1 = r := congrArg Prod.snd e
    omega
  have hs : insert (X,r) T ⊆ PP.powers r := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact PP.powers_mem.mpr ⟨monic_X, irreducible_X, by omega, by simp⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨hm,hi⟩ := mem_primes.mp hp
    obtain ⟨hm,hd⟩ := mem_monics.mp hm
    exact PP.powers_mem.mpr ⟨hm,hi,le_rfl,by simp [hd]⟩
  have hb : (∑ t ∈ insert (X,r) T, (t.1.natDegree:ℝ)) ≤ 2^r := by
    refine le_trans ?_ (PP.weight_one_le r)
    simp only [PP.weight,mul_one]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)
  rw [sum_insert hn, natDegree_X, Nat.cast_one] at hb
  have he : (∑ t ∈ T, (t.1.natDegree:ℝ)) = (r:ℝ) * (primes r).card := by
    unfold T
    rw [sum_image (fun _ _ _ _ e => congrArg Prod.fst e)]
    calc
      _ = ∑ _ ∈ primes r, (r:ℝ) := sum_congr rfl fun p hp =>
        congrArg Nat.cast (mem_monics.mp (mem_primes.mp hp).1).2
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [he] at hb
  exact_mod_cast (show (r:ℝ) * (primes r).card < 2^r by linarith only [hb])

def population (r : ℕ) : ℝ :=
  if r = 4 then 3 else if r = 5 then 6 else if r = 6 then 10 else
  if r = 7 then 18 else (2:ℝ)^r / 8

lemma population_bound {r : ℕ} (hr : 4 ≤ r) :
    ((primes r).card:ℝ) ≤ population r := by
  by_cases h : 8 ≤ r
  · unfold population
    split_ifs <;> try omega
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8), mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h : (8:ℝ) ≤ r)
      (Nat.cast_nonneg _)) (PP.primes_upper r)
  have hp := prime_strict (r := r) (by omega)
  have h' : r ≤ 7 := by omega
  generalize (primes r).card = c at hp ⊢
  interval_cases r <;> norm_num [population] at hp ⊢ <;> omega

private def tail (r : ℕ) : ℝ := (2 * (r : ℝ) + 2) / 2^r

private lemma tail_step (r : ℕ) : tail r - tail (r+1) = (r : ℝ) / 2^r := by
  rw [tail, tail, pow_succ]
  push_cast
  ring

private def reserve (r : ℕ) : ℝ :=
  if r = 2 then 53/1000 else if r = 3 then 3075/100000 else
  if r = 4 then 1864/100000 else if r = 5 then 890/100000 else
  if r = 6 then 424/100000 else if r = 7 then 231/100000 else
  (9/25)/2^r + tail (max r 33)

def cost (r : ℕ) := reserve r - reserve (r+1)

private lemma cost_formula {r : ℕ} (hr : 8 ≤ r) :
    cost r = (9/50:ℝ)/2^r + (if 33 ≤ r then (r:ℝ)/2^r else 0) := by
  have hb (i : ℕ) (hi : 8 ≤ i) :
      reserve i = (9/25:ℝ)/2^i + tail (max i 33) := by
    unfold reserve
    split_ifs <;> first | omega | rfl
  rw [cost, hb _ hr, hb _ (by omega), add_sub_add_comm]
  congr 1
  · rw [pow_succ]
    ring
  split
  · rw [max_eq_left (by omega : 33 ≤ r), max_eq_left (by omega : 33 ≤ r+1), tail_step]
  · rw [max_eq_right (by omega : r ≤ 33), max_eq_right (by omega : r+1 ≤ 33), sub_self]

lemma total_cost {n : ℕ} (hn : 128 ≤ n) :
    ∑ r ∈ Ico 2 (n/2+1), cost r ≤ 53/1000 := by
  have h : 0 ≤ reserve (n/2+1) := by
    unfold reserve tail
    split_ifs <;> positivity
  have h2 : reserve 2 = 53/1000 := by norm_num [reserve]
  rw [sum_Ico_eq_sub _ (by omega)]
  unfold cost
  rw [sum_range_sub', sum_range_sub', h2]
  linarith only [h]

lemma cost_two : cost 2 = 2225/100000 := by norm_num [cost, reserve]

lemma cost_three : cost 3 = 1211/100000 := by norm_num [cost, reserve]

private lemma cost_medium {r : ℕ} (hr : 8 ≤ r) :
    (256/61:ℝ) * (2 * population r) ≤ 6 * totLower r * cost r := by
  have hx : (256:ℝ) ≤ 2^r := by
    calc
      _ = (2:ℝ)^8 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr
  have hc : (9/50:ℝ) / 2^r ≤ cost r := by
    rw [cost_formula hr]
    exact le_add_of_nonneg_right (by split <;> positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc
    (mul_nonneg (by norm_num) (totLower_pos _ (by omega)).le))
  have he : population r = (2:ℝ)^r/8 := by
    unfold population
    split_ifs <;> first | omega | rfl
  rw [he, totLower, ite_eq_right (by omega : r ≠ 2), ← mul_div_assoc _ _ ((2:ℝ)^r),
    le_div_iff₀ (by positivity : 0 < (2:ℝ)^r)]
  nlinarith only [hx, sq_nonneg ((2:ℝ)^r-256)]

/-- If the modulus fits the sieve level, the local losses are covered by
a single term of the telescoping majorant. -/
lemma cost_local {n r L : ℕ} (hn : 128 ≤ n) (hr : 4 ≤ r) (hs : 4*r ≤ n)
    (hL : n ≤ 2*(L+1) + 3 + 2*r) :
    (n : ℝ) * (2 * population r) ≤ ((L+1:ℕ) : ℝ) * 6 * totLower r * cost r := by
  have hn' : (128:ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (n : ℝ) ≤ 2*((L+1:ℕ) : ℝ) + 3 + 2*r := by exact_mod_cast hL
  by_cases h : 8 ≤ r
  · have hs' : (4:ℝ)*r ≤ n := by exact_mod_cast hs
    have h₁ : (n:ℝ) ≤ ((L+1:ℕ) : ℝ) * (256/61) := by
      linarith only [hn', hL', hs']
    have hpop : 0 ≤ population r := by unfold population; split_ifs <;> positivity
    refine le_trans (mul_le_mul_of_nonneg_right h₁ (by positivity)) ?_
    rw [mul_assoc, mul_assoc _ 6, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cost_medium h) (Nat.cast_nonneg _)
  have hr' : r ≤ 7 := by omega
  interval_cases r <;> norm_num [cost, reserve, tail, totLower, population, max_def] at hL' ⊢ <;>
    linarith only [hn', hL']

lemma cost_large {n r : ℕ} (hn : 128 ≤ n) (hs : n < 4*r) (hr : 2*r ≤ n) :
    (n : ℝ) * (2^(r-2) * 2^(n-2*r)) ≤ (2:ℝ)^n * cost r := by
  have hc : (r:ℝ) / 2^r ≤ cost r := by
    rw [cost_formula (by omega : 8 ≤ r), ite_eq_left (by omega : 33 ≤ r)]
    exact le_add_of_nonneg_left (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  have he : (2:ℝ)^n = 2^(r-2) * 2^(n-2*r) * 4 * 2^r := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have hs' : (n:ℝ) ≤ 4*r := by exact_mod_cast hs.le
  rw [he, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (2:ℝ)^r)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs' (by positivity))
    (by positivity)) ?_
  exact le_of_eq (by ring)

end PosSplit.FastRecip

end

/-!
The two chosen classes modulo the small modulus rule out the two linear
trace polynomials. For all remaining trace primes, we use a progression
bound up to half the original degree, and elementary counting above that.
Direct progression estimates at the next three trace primes give a total
loss of at most (53/1000) 2^n/n for n ≥ 128.
-/

noncomputable section
namespace PosSplit
open Polynomial Finset
open scoped Classical

namespace FastRecip
open Recip BitPoly

private def line (n : ℕ) (f c A : R) :=
  (primes n).filter (fun G => smallMod ∣ G-c ∧ A ∣ f-G)

private def cut (n : ℕ) (f a b A : R) :=
  (pairBase n a b).filter (fun G => A ∣ f-G)

private def layer (n : ℕ) (f a b : R) (r : ℕ) :=
  (primes r).biUnion fun P => cut n f a b (tprime P)

/-- Transfer a bound for an arbitrary residue class of the full modulus
to one prescribed class of the small modulus and one trace divisor. -/
private lemma line_bound {n : ℕ} {A : R} {W U : ℝ} (f c : R)
    (hc : IsCoprime smallMod A) (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hb : ∀ b : R, (((primes n).filter (fun G => smallMod*A ∣ G-b)).card:ℝ) * W ≤ U) :
    ((line n f c A).card:ℝ) * W ≤ U := by
  rcases (line n f c A).eq_empty_or_nonempty with he | ⟨G₀, hg₀⟩
  · rw [he, card_empty, Nat.cast_zero, zero_mul]
    exact hU
  obtain ⟨hc₀,ha₀⟩ := (mem_filter.mp hg₀).2
  have hsub : line n f c A ⊆ (primes n).filter (fun G => smallMod*A ∣ G-G₀) := by
    intro G hg
    obtain ⟨hG,hg₁,hg₂⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨hG, hc.mul_dvd ?_ ?_⟩
    · simpa only [sub_sub_sub_cancel_right] using dvd_sub hg₁ hc₀
    simpa only [sub_sub_sub_cancel_left] using dvd_sub ha₀ hg₂
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) hW).trans (hb G₀)

private lemma cut_bound {n r : ℕ} {f a b P : R} {W U : ℝ}
    (h : ∀ G ∈ pairBase n a b, ¬ phi3 ∣ f-G)
    (hr : 2 ≤ r) (hp : P ∈ primes r) (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hb : ¬ phi3 ∣ tprime P → ∀ c : R,
      (((primes n).filter (fun G => smallMod*tprime P ∣ G-c)).card:ℝ) * W ≤ U) :
    ((cut n f a b (tprime P)).card:ℝ) * W ≤ 2*U := by
  by_cases h3 : phi3 ∣ tprime P
  · have he : cut n f a b (tprime P) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro G hg
      obtain ⟨hG,hdv⟩ := mem_filter.mp hg
      exact h G hG (h3.trans hdv)
    rw [he, card_empty, Nat.cast_zero, zero_mul]
    positivity
  have hsub : cut n f a b (tprime P) ⊆ line n f a (tprime P) ∪ line n f b (tprime P) := by
    intro G hg
    obtain ⟨hG,hdv⟩ := mem_filter.mp hg
    obtain ⟨hp',ha|hb⟩ := mem_pairBase.mp hG
    · exact mem_union_left _ (mem_filter.mpr ⟨hp',ha,hdv⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp',hb,hdv⟩)
  have hc : ((cut n f a b (tprime P)).card : ℝ) ≤
      (line n f a (tprime P)).card + ((line n f b (tprime P)).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hcop : IsCoprime smallMod (tprime P) := by
    apply coprime_small hr h3
    rw [← (mem_monics.mp (mem_primes.mp hp).1).2]
    exact fun _ => tprime_degree_le (mem_primes.mp hp).2
  refine le_trans (mul_le_mul_of_nonneg_right hc hW) ?_
  rw [add_mul, two_mul]
  exact add_le_add (line_bound f a hcop hW hU (hb h3)) (line_bound f b hcop hW hU (hb h3))

private lemma cut_sieve {n r L : ℕ} {f a b P : R}
    (h : ∀ G ∈ pairBase n a b, ¬ phi3 ∣ f-G)
    (hr : 2 ≤ r) (hp : P ∈ primes r) (hn : 4 + 2*r + 2*L ≤ n) :
    ((cut n f a b (tprime P)).card : ℝ) * (((L+1:ℕ) : ℝ) * 6 * totLower r) ≤ 2*2^n := by
  have ht := totLower_pos r hr
  refine cut_bound h hr hp (by positivity) (by positivity) ?_
  intro h3 c
  have hirr := (mem_primes.mp hp).2
  have hdP := (mem_monics.mp (mem_primes.mp hp).1).2
  have hd : (tprime P).natDegree = 2*r := by rw [tprime_degree, hdP]
  have hmin (p : R) (hi : Irreducible p) (hdv : p ∣ tprime P) : r ≤ p.natDegree := by
    rw [← hdP]
    exact tprime_degree_le hirr hi hdv
  obtain ⟨S, hS, hdiv, hlower⟩ := local_data hr hd h3 hmin
  have hA := tprime_ne_zero hirr.ne_zero
  have hsize : (smallMod*tprime P).natDegree + 2*L ≤ n := by
    rw [natDegree_mul smallMod_ne_zero hA, natDegree_smallMod, hd]
    exact hn
  have hb := Selberg.bt (r := c) (mul_ne_zero smallMod_ne_zero hA) hsize
    (show L < n by omega) hS hdiv
  rw [mul_assoc _ 6, ← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hlower (by positivity)) hb

private lemma layer_le {n r : ℕ} (f a b : R) :
    ((layer n f a b r).card:ℝ) ≤
      ∑ P ∈ primes r, ((cut n f a b (tprime P)).card:ℝ) := by
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

/-- The only quadratic trace prime is the binary word 7. -/
private lemma primes_two : primes 2 = {decode 7} := by
  symm
  apply eq_of_subset_of_card_le
  · rw [singleton_subset_iff]
    refine mem_primes.mpr ⟨mem_monics.mpr (decode_degree (by decide) (by decide)), ?_⟩
    have he : decode 7 = phi3 := by
      rw [show 7 = ((2^2) ^^^ (2^1)) ^^^ 1 by decide, decode_xor, decode_xor,
        decode_one, decode_two_pow, decode_two_pow, pow_one]
      rfl
    exact he.symm ▸ phi3_irreducible
  rw [card_singleton]
  exact card_primes_le le_rfl

private lemma cubic_word {i w : ℕ} (hi : 1 ≤ i) (hw : w = ((2^3) ^^^ (2^i)) ^^^ 1)
    (hl : 2^3 ≤ w) (hu : w < 2^4) : decode w ∈ primes 3 := by
  have hd := decode_degree (n := 3) hl hu
  refine mem_primes.mpr ⟨mem_monics.mpr hd, irreducible_of_degree_le_three_of_not_isRoot ?_ ?_⟩
  · rw [hd.2]; decide
  intro x
  rw [IsRoot, hw, decode_xor, decode_xor, decode_one, decode_two_pow, decode_two_pow,
    eval_add, eval_add, eval_one, eval_pow, eval_pow, eval_X]
  rcases binary_cases x with rfl|rfl
  · rw [zero_pow (by decide : 3 ≠ 0), zero_pow (by omega : i ≠ 0)]
    decide
  rw [one_pow, one_pow]
  decide

/-- The two cubic trace primes give different Euler factors. -/
private lemma primes_three : primes 3 = {decode 11, decode 13} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (cubic_word (i := 1) (by decide) (by decide) (by decide) (by decide))
      (singleton_subset_iff.mpr
        (cubic_word (i := 2) (by decide) (by decide) (by decide) (by decide)))
  have hn : decode 11 ∉ ({decode 13} : Finset R) := by
    rw [mem_singleton]
    exact fun e => (by decide : 11 ≠ 13) (decode_injective e)
  rw [card_insert_of_notMem hn, card_singleton]
  exact card_primes_le (by decide)

private def modulusWord (v : ℕ) : ℕ := (((v <<< 4) ^^^ (v <<< 3)) ^^^ (v <<< 1)) ^^^ v

private lemma modulusWord_eq (v : ℕ) : smallMod * decode v = decode (modulusWord v) := by
  have htwo : (2:R) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : F →+* R) (show (2:F) = 0 by decide)
  have hs : smallMod = X^4+X^3+X+1 := by
    rw [smallMod,phi3,add_sq,htwo,zero_mul,zero_mul,add_zero,one_pow]
    linear_combination X^2 * htwo
  rw [hs, modulusWord, decode_xor, decode_xor, decode_xor, decode_shiftLeft,
    decode_shiftLeft, decode_shiftLeft]
  ring

private lemma trace_word (r w m : ℕ) (hl : 2^r ≤ w) (hu : w < 2^(r+1))
    (he : modulusWord (makeT (2*r) w) = m) :
    smallMod * tprime (decode w) = decode m := by
  have hr : 2*r/2 = r := by omega
  rw [← he, ← modulusWord_eq, makeT_eq (by rwa [hr]), tpair, hr, Nat.mul_mod_right,
    pow_zero, one_mul, tprime, (decode_degree hl hu).2]

/-- A local progression estimate is needed only for these three moduli. -/
def Upper : Prop :=
  ∀ {n m : ℕ}, 128 ≤ n → (m=297 ∨ m=1539 ∨ m=1161) → ∀ b : R,
    (((primes n).filter (fun G => decode m ∣ G-b)).card:ℝ) *
      (if m=297 then 90 else if m=1539 then 378 else 294) ≤ (1001/1000:ℝ)*2^n / n

private lemma cut_small {n r m : ℕ} {f a b P : R}
    (hupper : Upper) (hn : 128 ≤ n)
    (h : ∀ G ∈ pairBase n a b, ¬ phi3 ∣ f-G)
    (hr : 2 ≤ r) (hp : P ∈ primes r) (hm : m=297 ∨ m=1539 ∨ m=1161)
    (he : smallMod * tprime P = decode m) :
    (n:ℝ) * ((cut n f a b (tprime P)).card:ℝ) *
      (if m=297 then 90 else if m=1539 then 378 else 294) ≤ 2*((1001/1000:ℝ)*2^n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [mul_assoc, mul_comm (n:ℝ), ← le_div_iff₀ hn', mul_div_assoc]
  refine cut_bound h hr hp (by split_ifs <;> positivity) (by positivity) ?_
  intro _ c
  rw [he]
  exact hupper hn hm c

private lemma layer_two {n : ℕ} {f a b : R} (hupper : Upper) (hn : 128 ≤ n)
    (h : ∀ G ∈ pairBase n a b, ¬ phi3 ∣ f-G) :
    (n:ℝ) * (layer n f a b 2).card ≤ (2:ℝ)^n * cost 2 := by
  have hp : decode 7 ∈ primes 2 := by rw [primes_two]; exact mem_singleton_self _
  have hc := cut_small hupper hn h le_rfl hp (Or.inl rfl)
    (trace_word 2 7 297 (by decide) (by decide) (by decide))
  refine le_trans (mul_le_mul_of_nonneg_left (layer_le f a b) (Nat.cast_nonneg _)) ?_
  rw [primes_two, sum_singleton, cost_two]
  rw [ite_eq_left rfl] at hc
  linarith only [hc, show (0:ℝ) < 2^n by positivity]

private lemma layer_three {n : ℕ} {f a b : R} (hupper : Upper) (hn : 128 ≤ n)
    (h : ∀ G ∈ pairBase n a b, ¬ phi3 ∣ f-G) :
    (n:ℝ) * (layer n f a b 3).card ≤ (2:ℝ)^n * cost 3 := by
  have hp : decode 11 ∈ primes 3 := by rw [primes_three]; exact mem_insert_self _ _
  have hq : decode 13 ∈ primes 3 := by
    rw [primes_three]
    exact mem_insert_of_mem (mem_singleton_self _)
  have hc := cut_small hupper hn h (by decide) hp (Or.inr (Or.inl rfl))
    (trace_word 3 11 1539 (by decide) (by decide) (by decide))
  have hd := cut_small hupper hn h (by decide) hq (Or.inr (Or.inr rfl))
    (trace_word 3 13 1161 (by decide) (by decide) (by decide))
  have hne : decode 11 ≠ decode 13 := fun e => (by decide : 11 ≠ 13) (decode_injective e)
  refine le_trans (mul_le_mul_of_nonneg_left (layer_le f a b) (Nat.cast_nonneg _)) ?_
  rw [primes_three, sum_pair hne, cost_three]
  rw [ite_eq_right (by decide : 1539 ≠ 297), ite_eq_left rfl] at hc
  rw [ite_eq_right (by decide : 1161 ≠ 297), ite_eq_right (by decide : 1161 ≠ 1539)] at hd
  linarith only [hc, hd, show (0:ℝ) < 2^n by positivity]

private lemma layer_medium {n r : ℕ} {f a b : R}
    (hn : 128 ≤ n) (hr : 4 ≤ r) (hs : 4*r ≤ n)
    (h : ∀ G ∈ pairBase n a b, ¬ phi3 ∣ f-G) :
    (n:ℝ) * (layer n f a b r).card ≤ (2:ℝ)^n * cost r := by
  let L := (n - (4 + 2*r)) / 2
  let W := ((L+1:ℕ) : ℝ) * 6 * totLower r
  have hW : 0 < W := by
    have := totLower_pos r (by omega)
    unfold W
    positivity
  have hL : 4 + 2*r + 2*L ≤ n := by unfold L; omega
  have hL' : n ≤ 2*(L+1) + 3 + 2*r := by unfold L; omega
  have hc : ((primes r).card : ℝ) ≤ population r := population_bound hr
  have hrow : ((layer n f a b r).card:ℝ) * W ≤ population r * (2*2^n) := by
    refine le_trans (mul_le_mul_of_nonneg_right (layer_le f a b) hW.le) ?_
    rw [sum_mul]
    refine le_trans (sum_le_sum (fun P hp => cut_sieve h (by omega) hp hL)) ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  apply le_of_mul_le_mul_right _ hW
  calc
    _ = (n:ℝ) * (((layer n f a b r).card : ℝ) * W) := mul_assoc _ _ _
    _ ≤ (n:ℝ) * (population r * (2*2^n)) :=
      mul_le_mul_of_nonneg_left hrow (Nat.cast_nonneg n)
    _ = (2:ℝ)^n * ((n:ℝ) * (2*population r)) := by ring
    _ ≤ (2:ℝ)^n * (W * cost r) :=
      mul_le_mul_of_nonneg_left (cost_local hn hr hs hL') (by positivity)
    _ = _ := by ring

private lemma layer_large {n r : ℕ} (f a b : R)
    (hn : 128 ≤ n) (hr : 2*r ≤ n) (hs : n < 4*r) :
    (n:ℝ) * (layer n f a b r).card ≤ (2:ℝ)^n * cost r := by
  have h1 (P : R) (hp : P ∈ primes r) :
      ((cut n f a b (tprime P)).card:ℝ) ≤ 2^(n-2*r) := by
    have hd : (tprime P).natDegree = 2*r := by
      rw [tprime_degree, (mem_monics.mp (mem_primes.mp hp).1).2]
    have h0 : tprime P ≠ 0 := tprime_ne_zero (mem_primes.mp hp).2.ne_zero
    have hsub : cut n f a b (tprime P) ⊆
        (monics n).filter (fun G => tprime P ∣ G - f) := by
      intro G hG
      obtain ⟨hb,hdiv⟩ := mem_filter.mp hG
      exact mem_filter.mpr ⟨(mem_primes.mp (mem_pairBase.mp hb).1).1, dvd_sub_comm.mp hdiv⟩
    have hh := card_le_card hsub
    rw [card_monics_mod h0 (hd.le.trans hr), hd] at hh
    exact_mod_cast hh
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (cost_large hn hs hr)
  refine (layer_le f a b).trans ((sum_le_sum h1).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_primes_le (r := r) (by omega))
    (by positivity)

private lemma cover {n : ℕ} {f a b : R} (hf : f.natDegree ≤ n)
    (h : ∀ G ∈ pairBase n a b, ¬ (X + 1)^2 ∣ f-G ∧ ¬ phi3 ∣ f-G) :
    (pairBase n a b).filter (fun G => badRev (f-G)) ⊆
      (Ico 2 (n/2+1)).biUnion (layer n f a b) := by
  intro G hG
  obtain ⟨hG',hb⟩ := mem_filter.mp hG
  obtain ⟨hp₁,hp₃⟩ := h G hG'
  obtain ⟨P,hP,hdiv⟩ := bad_tprime hb
  have hdeg : 2 ≤ P.natDegree := by
    by_contra! hl
    have hd := hP.natDegree_pos
    rcases degree_one hP (by omega) with e|e
    · rw [e,tprime_X] at hdiv
      exact hp₁ hdiv
    rw [e,tprime_X_add_one] at hdiv
    exact hp₃ hdiv
  have h0 : f-G ≠ 0 := by
    intro he
    rw [he] at hp₃
    exact hp₃ (dvd_zero _)
  have hdG := (mem_monics.mp (mem_primes.mp (mem_pairBase.mp hG').1).1).2
  have hd : 2 * P.natDegree ≤ n := by
    rw [← tprime_degree]
    exact (natDegree_le_of_dvd hdiv h0).trans
      ((natDegree_sub_le f G).trans (max_le hf hdG.le))
  have hm : P ∈ primes P.natDegree :=
    mem_primes.mpr ⟨mem_monics.mpr ⟨monic_of_ne hP.ne_zero, rfl⟩, hP⟩
  exact mem_biUnion.mpr ⟨P.natDegree, mem_Ico.mpr ⟨hdeg,by omega⟩,
    mem_biUnion.mpr ⟨P,hm,mem_filter.mpr ⟨hG', hdiv⟩⟩⟩

end FastRecip
open FastRecip

/-- The cost of removing all even reciprocal divisors from the two
prescribed classes, once the two linear trace primes have been excluded. -/
theorem badRev_bound_of_upper (hupper : Upper) {n : ℕ} (hn : 128 ≤ n) {f a b : R} (hf : f.natDegree ≤ n)
    (h : ∀ G ∈ pairBase n a b, ¬ (X + 1)^2 ∣ f - G ∧ ¬ phi3 ∣ f - G) :
    (((pairBase n a b).filter (fun G => badRev (f-G))).card : ℝ) ≤
      (53/1000 : ℝ) * 2^n / n := by
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsub : (((pairBase n a b).filter (fun G => badRev (f-G))).card : ℝ) ≤
      ∑ r ∈ Ico 2 (n/2+1), ((layer n f a b r).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card (cover hf h)).trans card_biUnion_le)
  rw [le_div_iff₀ h₀, mul_comm _ (n:ℝ)]
  refine le_trans (mul_le_mul_of_nonneg_left hsub h₀.le) ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ r ∈ Ico 2 (n/2+1), (2:ℝ)^n * cost r := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hr₀,hr'⟩ := mem_Ico.mp hr
      rcases eq_or_ne r 2 with rfl|hr2
      · exact layer_two hupper hn (fun G hG => (h G hG).2)
      rcases eq_or_ne r 3 with rfl|hr3
      · exact layer_three hupper hn (fun G hG => (h G hG).2)
      rcases le_or_gt (4*r) n with hs|hs
      · exact layer_medium hn (by omega) hs (fun G hG => (h G hG).2)
      exact layer_large f a b hn (by omega) hs
    _ ≤ _ := by
      rw [← mul_sum, mul_comm (53/1000:ℝ)]
      exact mul_le_mul_of_nonneg_left (total_cost hn) (by positivity)

end PosSplit

end
