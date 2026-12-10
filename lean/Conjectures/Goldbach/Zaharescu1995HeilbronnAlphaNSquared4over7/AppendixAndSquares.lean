import Mathlib

namespace ZaharescuRoots

private theorem root_coprime {m : ℕ} {a x : ℤ} (ha : a.natAbs.Coprime m)
    (hx : x ^ 2 ≡ a [ZMOD (m : ℤ)]) : x.natAbs.Coprime m := by
  have hac : IsCoprime a (m : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using ha)
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hx
  obtain ⟨u, v, huv⟩ := hac
  have hxc : IsCoprime x (m : ℤ) := ⟨u * x, v + u * t, by linear_combination huv - u * ht⟩
  simpa using Int.isCoprime_iff_nat_coprime.mp hxc

private theorem root_lift_step {p : ℤ} {a x : ℤ} (k : ℕ)
    (hx : x ^ 2 ≡ a [ZMOD p ^ (k + 1)]) (hc : IsCoprime (2 * x) p) :
    ∃ y : ℤ, y ^ 2 ≡ a [ZMOD p ^ (k + 2)] := by
  obtain ⟨s, t, hst⟩ := hc
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hx
  refine ⟨x + p ^ (k + 1) * (s * u), Int.modEq_iff_dvd.mpr ⟨t * u - p ^ k * (s * u) ^ 2, ?_⟩⟩
  have hlin : (2 * x) * s = 1 - p * t := by linarith only [hst]
  rw [pow_succ p (k + 1), pow_succ p k]
  rw [show a - (x + p ^ k * p * (s * u)) ^ 2 =
      (a - x ^ 2) - p ^ k * p * (((2 * x) * s) * u) -
        (p ^ k * p) ^ 2 * (s * u) ^ 2 by ring, hlin, hu, pow_succ p k]
  ring

private theorem root_odd_prime_power {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℤ}
    (ha : a.natAbs.Coprime p) (hbase : ∃ x : ℤ, x ^ 2 ≡ a [ZMOD (p : ℤ)]) :
    ∀ k : ℕ, ∃ x : ℤ, x ^ 2 ≡ a [ZMOD (p : ℤ) ^ k] := by
  intro k
  rcases k with _ | k
  · exact ⟨0, by simp [Int.ModEq]⟩
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    have hx' := hx.of_dvd (show (p : ℤ) ∣ (p : ℤ) ^ (k + 1) by rw [pow_succ]; exact dvd_mul_left _ _)
    have hc : x.natAbs.Coprime p := root_coprime ha hx'
    have h2p : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr <| fun hd =>
      hp2 ((Nat.dvd_prime hp).mp hd |>.resolve_left (by decide)).symm
    have hcx : IsCoprime (2 * x) (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by
      simpa [Int.natAbs_mul] using h2p.mul_left hc)
    exact root_lift_step k hx hcx

private theorem square_mod_mul {m n : ℕ} {a : ℤ} (hc : m.Coprime n)
    (hm : IsSquare (a : ZMod m)) (hn : IsSquare (a : ZMod n)) :
    IsSquare (a : ZMod (m * n)) := by
  let e := ZMod.chineseRemainder hc
  have h : IsSquare (e (a : ZMod (m * n))) := by
    rw [map_intCast]
    obtain ⟨x, hx⟩ := hm
    obtain ⟨y, hy⟩ := hn
    exact ⟨(x, y), Prod.ext hx hy⟩
  simpa using h.map e.symm

theorem square_of_local_odd {m : ℕ} {a : ℤ} (hm : Odd m) (ha : a.natAbs.Coprime m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → IsSquare (a : ZMod p)) :
    IsSquare (a : ZMod m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hm
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | prime_pow p k hp hk =>
    have hpd : p ∣ p ^ k := dvd_pow_self _ hk.ne'
    have hp2 : p ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr (he ▸ hpd))
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp (hs p hp hpd)
    have hr' : ((r.val : ℤ) : ZMod p) = r := by simp
    have hx : (r.val : ℤ) ^ 2 ≡ a [ZMOD (p : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
      rw [Int.cast_pow, hr', hr]
    obtain ⟨s, hroot⟩ := root_odd_prime_power hp hp2 (ha.coprime_dvd_right hpd) ⟨_, hx⟩ k
    refine (isSquare_iff_exists_sq _).mpr ⟨(s : ZMod (p ^ k)), ?_⟩
    rw [← Int.cast_pow]
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    simpa only [Nat.cast_pow] using hroot.symm
  | coprime m n hm' hn' hc ihm ihn =>
    have ho := Nat.odd_mul.mp hm
    refine square_mod_mul hc (ihm ho.1 ?_ ?_) (ihn ho.2 ?_ ?_)
    · exact ha.coprime_dvd_right (dvd_mul_right m n)
    · exact fun p hp hpd => hs p hp (hpd.trans (dvd_mul_right m n))
    · exact ha.coprime_dvd_right (dvd_mul_left n m)
    · exact fun p hp hpd => hs p hp (hpd.trans (dvd_mul_left n m))

def squareWeight (a : ℤ) (m : ℕ) : ℤ :=
  if a.natAbs.Coprime m then ∏ p ∈ m.primeFactors, (1 + jacobiSym a p) else 0

theorem squareWeight_nonneg (a : ℤ) (m : ℕ) : 0 ≤ squareWeight a m := by
  unfold squareWeight
  split
  · apply Finset.prod_nonneg
    intro p _
    rcases jacobiSym.trichotomy a p with h | h | h <;> omega
  · exact le_rfl

theorem square_of_squareWeight_pos {a : ℤ} {m : ℕ} (hm : Odd m)
    (h : 0 < squareWeight a m) : IsSquare (a : ZMod m) := by
  unfold squareWeight at h
  split at h
  next hc =>
    apply square_of_local_odd hm hc
    intro p hp hd
    have : Fact p.Prime := ⟨hp⟩
    by_contra hns
    have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by
      obtain ⟨k, hk⟩ := hm
      omega⟩
    have hj := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hns
    have hz : ∏ q ∈ m.primeFactors, (1 + jacobiSym a q) = 0 :=
      Finset.prod_eq_zero hmem (by simp [hj])
    omega
  next => omega

private theorem jacobi_sym_finset_prod (a : ℤ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 0 < p) :
    jacobiSym a (∏ p ∈ S, p) = ∏ p ∈ S, jacobiSym a p := by
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hp ih =>
    have hp0 := hS p (Finset.mem_insert_self ..)
    have hS0 (q : ℕ) (hq : q ∈ S) : 0 < q := hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      jacobiSym.mul_right' a hp0.ne' (Finset.prod_pos hS0).ne', ih hS0]

theorem squareWeight_expand {m : ℕ} (hm : m ≠ 0) (a : ℤ) :
    squareWeight a m = ∑ d ∈ m.divisors with Squarefree d,
      if a.natAbs.Coprime m then jacobiSym a d else 0 := by
  classical
  unfold squareWeight
  split
  next =>
    rw [Finset.prod_one_add, Nat.sum_divisors_filter_squarefree hm,
      Nat.factors_eq]
    change (∑ S ∈ m.primeFactors.powerset, ∏ p ∈ S, jacobiSym a p) =
      ∑ S ∈ m.primeFactors.powerset, jacobiSym a S.val.prod
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.prod_val]
    exact (jacobi_sym_finset_prod a S fun p hp =>
      (Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp hS) hp)).pos).symm
  next => simp

end ZaharescuRoots

namespace ZaharescuRoots

private lemma zmod_two_eq_one_of_sq (x : ZMod 2) (h : x ^ 2 = 1) : x = 1 := by
  revert x
  decide

private theorem twoPowerSquareLift {a : ℤ} (ha : (8 : ℤ) ∣ a - 1) (k : ℕ) :
    ∃ x : ℤ, (2 : ℤ) ^ (k + 3) ∣ x ^ 2 - a := by
  induction k with
  | zero =>
    refine ⟨1, ?_⟩
    have ha' : (8 : ℤ) ∣ 1 - a := by
      rw [← neg_sub, dvd_neg]
      exact ha
    simpa using ha'
  | succ k ih =>
    obtain ⟨x, y, hy⟩ := ih
    have hpy : (2 : ℤ) ^ (k + 3) = 2 * 2 ^ (k + 2) := by
      rw [show k + 3 = k + 2 + 1 by omega, pow_succ, mul_comm]
    have hxodd : (x : ZMod 2) = 1 := by
      have hHa := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) 2).mpr
        (show (2 : ℤ) ∣ a - 1 from (by norm_num : (2 : ℤ) ∣ 8).trans ha)
      push_cast at hHa
      have has : (a : ZMod 2) = 1 := sub_eq_zero.mp hHa
      have he := congrArg (fun z : ℤ => (z : ZMod 2)) hy
      push_cast at he
      have hpcast : (2 : ZMod 2) ^ (k + 3) = 0 := by
        rw [show (2 : ZMod 2) = 0 by decide, zero_pow (by omega)]
      rw [hpcast, zero_mul, has, sub_eq_zero] at he
      exact zmod_two_eq_one_of_sq _ he
    let t := -y
    let z := y + x * t + (2 : ℤ) ^ (k + 1) * t ^ 2
    have hz : (2 : ℤ) ∣ z := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp
      push_cast [z]
      have hpcast : (2 : ZMod 2) ^ (k + 1) = 0 := by
        rw [show (2 : ZMod 2) = 0 by decide, zero_pow (by omega)]
      simp [t, hxodd, hpcast]
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    obtain ⟨w, hw⟩ := hz
    refine ⟨x + (2 : ℤ) ^ (k + 2) * t, w, ?_⟩
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
    have hp2nk : ((2 : ℤ) ^ (k + 2)) ^ 2 = (2 : ℤ) ^ (k + 3) * (2 : ℤ) ^ (k + 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    calc
      _ = (x ^ 2 - a) + 2 * x * (2 : ℤ) ^ (k + 2) * t +
             ((2 : ℤ) ^ (k + 2)) ^ 2 * t ^ 2 := by ring
      _ = (2 : ℤ) ^ (k + 3) * z := by
        rw [hy, hp2nk]
        unfold z
        rw [hpy]
        ring
      _ = (2 : ℤ) ^ (k + 3) * 2 * w := by rw [hw]; ring

theorem twoPowerIsSquare {a : ℤ} (ha : (8 : ℤ) ∣ a - 1) (k : ℕ) :
    IsSquare (a : ZMod (2 ^ k)) := by
  obtain ⟨x, hx⟩ := twoPowerSquareLift ha k
  have hdiv : (((2 : ℕ) ^ k : ℕ) : ℤ) ∣ x ^ 2 - a := by
    push_cast
    exact (pow_dvd_pow (2 : ℤ) (by omega : k ≤ k + 3)).trans hx
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - a) (2 ^ k)).mpr hdiv
  push_cast at hcast
  exact ⟨(x : ZMod (2 ^ k)), by simpa only [pow_two] using (sub_eq_zero.mp hcast).symm⟩

theorem square_of_local {m : ℕ} {a : ℤ} (hm : 0 < m) (ha : a.natAbs.Coprime m)
    (h₂ : 2 ∣ m → (8 : ℤ) ∣ a - 1)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare (a : ZMod p)) :
    IsSquare (a : ZMod m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | prime_pow p k hp hk =>
    have hpd : p ∣ p ^ k := dvd_pow_self _ hk.ne'
    rcases eq_or_ne p 2 with rfl | hp2
    · exact twoPowerIsSquare (h₂ hpd) k
    · have : NeZero p := ⟨hp.ne_zero⟩
      obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp (hs p hp hpd hp2)
      have hx : (r.val : ℤ) ^ 2 ≡ a [ZMOD (p : ℤ)] := by
        apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
        simpa using hr.symm
      obtain ⟨x, hx⟩ := root_odd_prime_power hp hp2 (ha.coprime_dvd_right hpd) ⟨_, hx⟩ k
      refine (isSquare_iff_exists_sq _).mpr ⟨(x : ZMod (p ^ k)), ?_⟩
      rw [← Int.cast_pow]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by simpa only [Nat.cast_pow] using hx.symm)
  | coprime m n hm' hn' hc ihm ihn =>
    have hmd : m ∣ m * n := dvd_mul_right m n
    have hnd : n ∣ m * n := dvd_mul_left n m
    refine square_mod_mul hc (ihm (by omega) (ha.coprime_dvd_right hmd) ?_ ?_)
      (ihn (by omega) (ha.coprime_dvd_right hnd) ?_ ?_)
    · exact fun hd => h₂ (hd.trans hmd)
    · exact fun p hp hd => hs p hp (hd.trans hmd)
    · exact fun hd => h₂ (hd.trans hnd)
    · exact fun p hp hd => hs p hp (hd.trans hnd)

theorem exists_square_of_jacobi_sums {m r : ℕ} (hm : 0 < m) (hr : r.Coprime m)
    (A : Finset ℕ) (hcop : ∀ a ∈ A, a.Coprime m)
    (h₂ : ∀ a ∈ A, 2 ∣ m → (8 : ℤ) ∣ (a : ℤ) * r - 1)
    (hS : (∑ S ∈ (m.primeFactors.erase 2).powerset.erase ∅,
      |∑ a ∈ A, jacobiSym (a : ℤ) (∏ p ∈ S, p)|) < (A.card : ℤ)) :
    ∃ a ∈ A, ∃ c : ℤ, c.natAbs.Coprime m ∧ (a : ℤ) * r ≡ c ^ 2 [ZMOD (m : ℤ)] := by
  classical
  let P := m.primeFactors.erase 2
  let W (a : ℕ) : ℤ := ∏ p ∈ P, (1 + jacobiSym ((a : ℤ) * r) p)
  let F (S : Finset ℕ) : ℤ := jacobiSym (r : ℤ) (∏ p ∈ S, p) *
    ∑ a ∈ A, jacobiSym (a : ℤ) (∏ p ∈ S, p)
  have hW : ∑ a ∈ A, W a = ∑ S ∈ P.powerset, F S := by
    calc
      _ = ∑ a ∈ A, ∑ S ∈ P.powerset,
          jacobiSym (r : ℤ) (∏ p ∈ S, p) * jacobiSym (a : ℤ) (∏ p ∈ S, p) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        unfold W
        rw [Finset.prod_one_add]
        refine Finset.sum_congr rfl fun S hSP => ?_
        have hp (p : ℕ) (h : p ∈ S) : 0 < p :=
          (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ((Finset.mem_powerset.mp hSP) h))).pos
        rw [← jacobi_sym_finset_prod _ S hp, jacobiSym.mul_left, mul_comm]
      _ = _ := by rw [Finset.sum_comm]; simp only [F, Finset.mul_sum]
  have hF (S : Finset ℕ) :
      -|∑ a ∈ A, jacobiSym (a : ℤ) (∏ p ∈ S, p)| ≤ F S := by
    let x := ∑ a ∈ A, jacobiSym (a : ℤ) (∏ p ∈ S, p)
    change -|x| ≤ jacobiSym (r : ℤ) (∏ p ∈ S, p) * x
    have h₁ : -|x| ≤ -x := neg_le_neg (le_abs_self _)
    have h₂ : -|x| ≤ x := neg_abs_le _
    have h₃ := abs_nonneg x
    rcases jacobiSym.trichotomy (r : ℤ) (∏ p ∈ S, p) with h | h | h <;>
      rw [h] <;> simp <;> omega
  have H : 0 < ∑ a ∈ A, W a := by
    rw [hW, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset P)]
    have hprincipal : F ∅ = (A.card : ℤ) := by simp [F]
    rw [hprincipal]
    have hrest := Finset.sum_le_sum fun S (_ : S ∈ P.powerset.erase ∅) => hF S
    rw [Finset.sum_neg_distrib] at hrest
    exact lt_of_lt_of_le (sub_pos.mpr hS) (by
      rw [sub_eq_add_neg, add_comm (A.card : ℤ)]
      gcongr)
  have hex : ∃ a ∈ A, 0 < W a := by
    by_contra! h
    exact (not_le_of_gt H) (Finset.sum_nonpos h)
  obtain ⟨a, ha, hWpos⟩ := hex
  have hcar : ((a : ℤ) * (r : ℤ)).natAbs.Coprime m := by
    simpa [Int.natAbs_mul] using (hcop a ha).mul_left hr
  have hSquare := square_of_local hm hcar (h₂ a ha) (by
    intro p hp hd hne
    have : Fact p.Prime := ⟨hp⟩
    by_contra hns
    have hmem : p ∈ P := Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr ⟨hp, hd, hm.ne'⟩⟩
    have hj := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hns
    have hz : W a = 0 := Finset.prod_eq_zero hmem (by simp [hj])
    omega)
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq _).mp hSquare
  have hmod : ((a : ℤ) * r : ℤ) ≡ (z.val : ℤ) ^ 2 [ZMOD (m : ℤ)] := by
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using hz)
  exact ⟨a, ha, z.val, root_coprime hcar hmod.symm, hmod⟩

end ZaharescuRoots

open scoped BigOperators

namespace ZaharescuAppendix

private theorem pow_abs_sum_le {ι : Type*} (pairs : Finset ι) (s : ι → ℝ)
    (k : ℕ) (hk : Even k) (hkpos : 0 < k) :
    (∑ i ∈ pairs, |s i|) ^ k ≤ (pairs.card : ℝ) ^ (k - 1) * ∑ i ∈ pairs, (s i) ^ k := by
  cases k with
  | zero => exact (Nat.lt_irrefl _ hkpos).elim
  | succ k =>
    have he : ∀ i, |s i| ^ (k + 1) = (s i) ^ (k + 1) := fun i => hk.pow_abs (s i)
    simpa only [he, Nat.succ_sub_one] using
      (pow_sum_le_card_mul_sum_pow (s := pairs) (f := fun i => |s i|)
        (fun i _ => abs_nonneg (s i)) k)

private theorem weighted_square_le {η : Type*} (products : Finset η) (w f : η → ℝ)
    (K : ℝ) (hweight : ∀ n ∈ products, |w n| ≤ K) :
    (∑ n ∈ products, w n * f n) ^ 2 ≤
      (products.card : ℝ) * K ^ 2 * ∑ n ∈ products, (f n) ^ 2 := by
  have hw : ∑ n ∈ products, (w n) ^ 2 ≤ (products.card : ℝ) * K ^ 2 := by
    calc
      ∑ n ∈ products, (w n) ^ 2 ≤ ∑ _ ∈ products, K ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hweight n hn) 2
      _ = _ := by simp
  exact (Finset.sum_mul_sq_le_sq_mul_sq products w f).trans
    (mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun n _ => sq_nonneg (f n)))

private theorem sum_square_expansion {ι η : Type*} (pairs : Finset ι)
    (products : Finset η) (f : ι → η → ℝ) :
    (∑ n ∈ products, (∑ i ∈ pairs, f i n) ^ 2) =
      ∑ i ∈ pairs, ∑ j ∈ pairs, ∑ n ∈ products, f i n * f j n := by
  calc
    _ = ∑ n ∈ products, ∑ i ∈ pairs, ∑ j ∈ pairs, f i n * f j n := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum, mul_comm (f _ _) (f _ _)]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The moment estimate underlying the large-divisor bound. -/
theorem largeDivisorMoment {ι η : Type*} (pairs : Finset ι) (products : Finset η)
    (s : ι → ℝ) (w : η → ℝ) (f : ι → η → ℝ)
    (k : ℕ) (hk : Even k) (hkpos : 0 < k) (K : ℝ)
    (hweight : ∀ n ∈ products, |w n| ≤ K)
    (hexpand : ∀ i ∈ pairs, (s i) ^ k = ∑ n ∈ products, w n * f i n) :
    (∑ i ∈ pairs, |s i|) ^ (2 * k) ≤
      (pairs.card : ℝ) ^ (2 * (k - 1)) * ((products.card : ℝ) * K ^ 2) *
        ∑ i ∈ pairs, ∑ j ∈ pairs, ∑ n ∈ products, f i n * f j n := by
  have hexchange :
      (∑ i ∈ pairs, (s i) ^ k) = ∑ n ∈ products, w n * (∑ i ∈ pairs, f i n) := by
    calc
      ∑ i ∈ pairs, (s i) ^ k = ∑ i ∈ pairs, ∑ n ∈ products, w n * f i n :=
        Finset.sum_congr rfl hexpand
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
  have hpow := pow_abs_sum_le pairs s k hk hkpos
  have hleft : 0 ≤ (∑ i ∈ pairs, |s i|) ^ k :=
    pow_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (s i)) _
  have hsq := pow_le_pow_left₀ hleft hpow 2
  rw [← pow_mul, mul_comm k 2, mul_pow, ← pow_mul, mul_comm (k - 1) 2, hexchange] at hsq
  refine hsq.trans ?_
  rw [mul_assoc, ← sum_square_expansion]
  exact mul_le_mul_of_nonneg_left
    (weighted_square_le products w (fun n => ∑ i ∈ pairs, f i n) K hweight)
    (pow_nonneg (Nat.cast_nonneg _) _)

private def tupleProduct {A k : ℕ} (a : Fin k → Fin A) : ℕ :=
  ∏ i, ((a i : ℕ) + 1)

def orderedFactorWeight (A k n : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin k → Fin A => tupleProduct a = n).card

theorem orderedFactorWeight_le (A k : ℕ) {n : ℕ} (hn : 0 < n) :
    orderedFactorWeight A k n ≤ n.divisors.card ^ k := by
  let fiber := Finset.univ.filter fun a : Fin k → Fin A => tupleProduct a = n
  let coordinates (a : fiber) (i : Fin k) : n.divisors :=
    ⟨((a.val i : ℕ) + 1), by
      have he : tupleProduct a.val = n := (Finset.mem_filter.mp a.property).2
      refine Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩
      rw [← he]
      exact Finset.dvd_prod_of_mem (fun j => (a.val j : ℕ) + 1) (Finset.mem_univ i)⟩
  have hi : Function.Injective coordinates := by
    intro a b hab
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact Nat.succ.inj (congrArg Subtype.val (congrFun hab i))
  have hcard := Fintype.card_le_of_injective coordinates hi
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

theorem expandMultiplicativeMoment (A k : ℕ) (f : ℕ →* ℝ) :
    (∑ a : Fin A, f ((a : ℕ) + 1)) ^ k =
      ∑ n ∈ Finset.Icc 1 (A ^ k), (orderedFactorWeight A k n : ℝ) * f n := by
  have hproduct (a : Fin k → Fin A) : tupleProduct a ∈ Finset.Icc 1 (A ^ k) := by
    refine Finset.mem_Icc.mpr ⟨Finset.one_le_prod (fun i _ => Nat.succ_pos _), ?_⟩
    have h := Finset.prod_le_pow_card Finset.univ (fun i : Fin k => (a i : ℕ) + 1) A
      (fun i _ => (a i).isLt)
    simpa [tupleProduct] using h
  let v (a : Fin k → Fin A) := f (tupleProduct a)
  calc
    (∑ a : Fin A, f ((a : ℕ) + 1)) ^ k =
        ∏ _ : Fin k, ∑ a : Fin A, f ((a : ℕ) + 1) := by simp
    _ = ∑ a : Fin k → Fin A, ∏ i, f ((a i : ℕ) + 1) :=
      Fintype.prod_sum (fun (_ : Fin k) (a : Fin A) => f ((a : ℕ) + 1))
    _ = ∑ a, v a := by
      exact Finset.sum_congr rfl fun a _ => (map_prod f (fun i => (a i : ℕ) + 1) _).symm
    _ = ∑ n ∈ Finset.Icc 1 (A ^ k), ∑ a ∈ Finset.univ with tupleProduct a = n, v a :=
      (Finset.sum_fiberwise_of_maps_to (fun a _ => hproduct a) v).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      calc
        ∑ a ∈ Finset.univ with tupleProduct a = n, v a =
            ∑ _a ∈ (Finset.univ.filter fun a : Fin k → Fin A => tupleProduct a = n), f n := by
          apply Finset.sum_congr rfl
          intro a ha
          unfold v
          rw [(Finset.mem_filter.mp ha).2]
        _ = _ := by simp [orderedFactorWeight]

theorem abs_sum_Icc_le_period {p : ℕ} (hp : 0 < p) (f : ℕ → ℝ)
    (hper : Function.Periodic f p) (hbound : ∀ n, |f n| ≤ 1)
    (hvanish : ∑ n ∈ Finset.range p, f n = 0) (X : ℕ) :
    |∑ n ∈ Finset.Icc 1 X, f n| ≤ p := by
  let g (n : ℕ) : ℝ := f (1 + n)
  have hgper : Function.Periodic g p := fun n => by
    unfold g
    rw [← Nat.add_assoc]
    exact hper (1 + n)
  have hgvanish : ∑ n ∈ Finset.range p, g n = 0 := by
    have h := Finset.sum_range_add f 1 p
    rw [Nat.add_comm 1 p, Finset.sum_range_succ, hvanish, zero_add] at h
    have h0 : f p = f 0 := by simpa using hper 0
    rw [h0, Finset.sum_range_one] at h
    unfold g
    linarith
  have hmultiples (k : ℕ) : ∑ n ∈ Finset.range (k * p), g n = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add, ← hgvanish]
      apply Finset.sum_congr rfl
      intro n hn
      simpa [Nat.add_comm (k * p) n] using hgper.nat_mul k n
  have hIcc : Finset.Icc 1 X = Finset.Ico 1 (X + 1) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range, show X + 1 - 1 = X by omega]
  change |∑ n ∈ Finset.range X, g n| ≤ p
  let k := X / p
  let r := Nat.mod X p
  have hX : X = k * p + r := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact (Nat.mod_add_div X p).symm
  rw [hX, Finset.sum_range_add, hmultiples, zero_add]
  calc
    |∑ n ∈ Finset.range r, g (k * p + n)| ≤ ∑ n ∈ Finset.range r, |g (k * p + n)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range r, (1 : ℝ) :=
      Finset.sum_le_sum fun n _ => hbound (1 + (k * p + n))
    _ = (r : ℝ) := by simp
    _ ≤ (p : ℝ) := by exact_mod_cast (Nat.mod_lt X hp).le

noncomputable def restrictedJacobi (d b : ℕ) : ℕ →* ℝ where
  toFun n := if n.Coprime b then (jacobiSym (n : ℤ) d : ℝ) else 0
  map_one' := by simp [jacobiSym.one_left]
  map_mul' m n := by
    by_cases hm : m.Coprime b
    · by_cases hn : n.Coprime b
      · simp only [ite_eq_left hm, ite_eq_left hn, ite_eq_left (hm.mul_left hn), Nat.cast_mul,
          jacobiSym.mul_left, Int.cast_mul]
      · have hp : ¬(m * n).Coprime b := fun h => hn (Nat.coprime_mul_iff_left.mp h).2
        simp only [ite_eq_right hn, ite_eq_right hp, mul_zero]
    · have hp : ¬(m * n).Coprime b := fun h => hm (Nat.coprime_mul_iff_left.mp h).1
      simp only [ite_eq_right hm, ite_eq_right hp, zero_mul]

theorem restrictedJacobi_abs_le_one (d b n : ℕ) : |restrictedJacobi d b n| ≤ 1 := by
  change |if n.Coprime b then (jacobiSym (n : ℤ) d : ℝ) else 0| ≤ 1
  split_ifs with hn
  · rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]
  · simp

theorem restrictedJacobi_periodic {d b : ℕ} (hd : d ∣ b) :
    Function.Periodic (restrictedJacobi d b) b := by
  intro n
  change (if (n + b).Coprime b then (jacobiSym ((n + b : ℕ) : ℤ) d : ℝ) else 0) =
    (if n.Coprime b then (jacobiSym (n : ℤ) d : ℝ) else 0)
  have hc : (n + b).Coprime b ↔ n.Coprime b := by
    simp
  have hm : n + b ≡ n [MOD d] := by
    simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr hd).add_left n
  have hj := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hm)
  simp only [hc, hj]

theorem sum_range_eq_zero_of_negative_unit {p u : ℕ} [NeZero p] (hu : u.Coprime p)
    (f : ℕ →* ℝ) (hper : Function.Periodic f p) (hneg : f u = -1) :
    (∑ n ∈ Finset.range p, f n) = 0 := by
  have hval (n : ℕ) : f (ZMod.val (n : ZMod p)) = f n := by
    rw [ZMod.val_natCast]
    calc
      f (Nat.mod n p) = f (Nat.mod n p + (n / p) * p) :=
        (hper.nat_mul (n / p) (Nat.mod n p)).symm
      _ = f n := by
        rw [Nat.mul_comm (n / p) p]
        exact congrArg f (Nat.mod_add_div n p)
  let e := (ZMod.unitOfCoprime u hu).mulLeft
  have he (z : ZMod p) : f (e z).val = -1 * f z.val := by
    have heq : e z = ((u * z.val : ℕ) : ZMod p) := by
      change ((ZMod.unitOfCoprime u hu : (ZMod p)ˣ) : ZMod p) * z = _
      rw [ZMod.coe_unitOfCoprime, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [heq, hval, map_mul, hneg]
  have h := Equiv.sum_comp e (fun z => f z.val)
  simp only [he, ← Finset.mul_sum] at h
  have hs : ∑ z : ZMod p, f z.val = 0 := by linarith
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    ∑ n : Fin p, f (n : ℕ) = ∑ n : Fin p, f (ZMod.finEquiv p n).val := by
      apply Finset.sum_congr rfl
      intro n hn
      cases p with
      | zero => exact Fin.elim0 n
      | succ p => rfl
    _ = _ := ((ZMod.finEquiv p).toEquiv.sum_comp _).trans hs

private theorem jacobi_prod (a : ℤ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 0 < p) :
    jacobiSym a (∏ p ∈ S, p) = ∏ p ∈ S, jacobiSym a p := by
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hp ih =>
    have hp0 := hS p (Finset.mem_insert_self ..)
    have hS0 (q : ℕ) (hq : q ∈ S) : 0 < q := hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      jacobiSym.mul_right' a hp0.ne' (Finset.prod_pos hS0).ne', ih hS0]

private theorem exists_unit_jacobi_select {b p : ℕ} (hb : Odd b) (hb0 : b ≠ 0)
    (hpb : p ∈ b.primeFactors) :
    ∃ u : ℕ, u.Coprime b ∧ ∀ d : ℕ, Squarefree d → d ∣ b →
      jacobiSym (u : ℤ) d = if p ∣ d then -1 else 1 := by
  obtain ⟨hp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hpb
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : p ≠ 2 := by
    intro he
    rw [he] at hpdvd
    obtain ⟨k, hk⟩ := hpdvd
    obtain ⟨m, hm⟩ := hb
    omega
  obtain ⟨z, hz⟩ := quadraticChar_exists_neg_one (show ringChar (ZMod p) ≠ 2 by
    rwa [ZMod.ringChar_zmod_n])
  have hz' : jacobiSym (z.val : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p]
    change quadraticChar (ZMod p) ((z.val : ℤ) : ZMod p) = _
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val]
  let S := b.primeFactors.erase p
  let Q := ∏ q ∈ S, q
  have hpQ : p.Coprime Q := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hs := Finset.mem_erase.mp hq
    have hqprime := Nat.prime_of_mem_primeFactors hs.2
    exact hp.coprime_iff_not_dvd.mpr fun hd =>
      ((Nat.dvd_prime hqprime).mp hd).elim hp.ne_one hs.1.symm
  let u := Nat.chineseRemainder hpQ z.val 1
  have hnegative : jacobiSym (u.val : ℤ) p = -1 :=
    (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr u.property.1)).trans hz'
  have hother (q : ℕ) (hq : q ∈ b.primeFactors) (hne : q ≠ p) :
      (u.val ≡ 1 [MOD q]) := by
    have hqS : q ∈ S := Finset.mem_erase.mpr ⟨hne, hq⟩
    exact u.property.2.of_dvd (Finset.dvd_prod_of_mem id hqS)
  have hcop : u.val.Coprime b := by
    by_contra hn
    obtain ⟨q, hq, hqu, hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hqmem : q ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqb, hb0⟩
    by_cases he : q = p
    · subst q
      have hmod := Nat.modEq_zero_iff_dvd.mpr hqu
      have hzero := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hmod)
      rw [Int.natCast_zero, jacobiSym.zero_left hp.one_lt, hnegative] at hzero
      norm_num at hzero
    · have hmod := (Nat.modEq_zero_iff_dvd.mpr hqu).symm.trans (hother q hqmem he)
      have hdiv := Nat.modEq_zero_iff_dvd.mp hmod.symm
      exact hq.ne_one (Nat.dvd_one.mp hdiv)
  refine ⟨u.val, hcop, fun d hs hd => ?_⟩
  have hprod := jacobi_prod (u.val : ℤ) d.primeFactors
    (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  rw [Nat.prod_primeFactors_of_squarefree hs] at hprod
  have hother' (q : ℕ) (hq : q ∈ d.primeFactors) (hne : q ≠ p) :
      jacobiSym (u.val : ℤ) q = 1 := by
    have hqmem := Nat.primeFactors_mono hd hb0 hq
    have hm := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (hother q hqmem hne))
    simpa using hm
  rw [hprod]
  by_cases hpd : p ∣ d
  · have hpdm : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hs.ne_zero⟩
    rw [ite_eq_left hpd, Finset.prod_eq_single p hother' (fun h => (h hpdm).elim), hnegative]
  · rw [ite_eq_right hpd, Finset.prod_eq_one]
    intro q hq
    refine hother' q hq fun he => ?_
    subst q
    exact hpd (Nat.mem_primeFactors.mp hq).2.1

theorem restrictedJacobi_correlation {d₁ d₂ b₁ b₂ : ℕ} (hb₁ : Odd b₁) (hb₂ : Odd b₂)
    (hs₁ : Squarefree d₁) (hs₂ : Squarefree d₂) (hd₁ : d₁ ∣ b₁) (hd₂ : d₂ ∣ b₂)
    (X : ℕ) :
    |∑ n ∈ Finset.Icc 1 X, restrictedJacobi d₁ b₁ n * restrictedJacobi d₂ b₂ n| ≤
      if d₁ = d₂ then (X : ℝ) else (b₁ : ℝ) * b₂ := by
  let f := restrictedJacobi d₁ b₁ * restrictedJacobi d₂ b₂
  have hf n : f n = restrictedJacobi d₁ b₁ n * restrictedJacobi d₂ b₂ n := rfl
  have hbound (n : ℕ) : |f n| ≤ 1 := by
    rw [hf, abs_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul
        (restrictedJacobi_abs_le_one d₁ b₁ n) (restrictedJacobi_abs_le_one d₂ b₂ n)
        (abs_nonneg _) zero_le_one
      _ = 1 := one_mul _
  by_cases hdd : d₁ = d₂
  · rw [ite_eq_left hdd]
    simp_rw [← hf]
    calc
      |∑ n ∈ Finset.Icc 1 X, f n| ≤ ∑ n ∈ Finset.Icc 1 X, |f n| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 X, (1 : ℝ) := Finset.sum_le_sum fun n _ => hbound n
      _ = (X : ℝ) := by simp [Nat.card_Icc]
  · rw [ite_eq_right hdd]
    simp_rw [← hf]
    let b := b₁ * b₂
    have hb : Odd b := hb₁.mul hb₂
    have hbpos : 0 < b := by
      obtain ⟨t, ht⟩ := hb
      omega
    have : NeZero b := ⟨hbpos.ne'⟩
    have hnot : d₁.primeFactors ≠ d₂.primeFactors := fun he =>
      hdd ((Nat.prod_primeFactors_of_squarefree hs₁).symm.trans
        ((congrArg (fun S : Finset ℕ => ∏ q ∈ S, q) he).trans
          (Nat.prod_primeFactors_of_squarefree hs₂)))
    have hsep : ∃ p : ℕ, (p ∈ d₁.primeFactors ∧ p ∉ d₂.primeFactors) ∨
        (p ∈ d₂.primeFactors ∧ p ∉ d₁.primeFactors) := by
      by_cases h : d₁.primeFactors ⊆ d₂.primeFactors
      · have h' : ¬d₂.primeFactors ⊆ d₁.primeFactors :=
          fun h' => hnot (h.antisymm h')
        obtain ⟨p, hp, hp'⟩ := Finset.not_subset.mp h'
        exact ⟨p, Or.inr ⟨hp, hp'⟩⟩
      · obtain ⟨p, hp, hp'⟩ := Finset.not_subset.mp h
        exact ⟨p, Or.inl ⟨hp, hp'⟩⟩
    obtain ⟨p, hp⟩ := hsep
    have hd₁b : d₁ ∣ b := hd₁.trans (dvd_mul_right b₁ b₂)
    have hd₂b : d₂ ∣ b := hd₂.trans (dvd_mul_left b₂ b₁)
    have hpb : p ∈ b.primeFactors := hp.elim
      (fun h => Nat.primeFactors_mono hd₁b hbpos.ne' h.1)
      (fun h => Nat.primeFactors_mono hd₂b hbpos.ne' h.1)
    obtain ⟨u, huc, hu⟩ := exists_unit_jacobi_select hb hbpos.ne' hpb
    have hpprime := Nat.prime_of_mem_primeFactors hpb
    have hp₁ : p ∣ d₁ ↔ p ∈ d₁.primeFactors :=
      ⟨fun h => Nat.mem_primeFactors.mpr ⟨hpprime, h, hs₁.ne_zero⟩,
        fun h => (Nat.mem_primeFactors.mp h).2.1⟩
    have hp₂ : p ∣ d₂ ↔ p ∈ d₂.primeFactors :=
      ⟨fun h => Nat.mem_primeFactors.mpr ⟨hpprime, h, hs₂.ne_zero⟩,
        fun h => (Nat.mem_primeFactors.mp h).2.1⟩
    have hneg : f u = -1 := by
      rw [hf]
      change (if u.Coprime b₁ then (jacobiSym (u : ℤ) d₁ : ℝ) else 0) *
        (if u.Coprime b₂ then (jacobiSym (u : ℤ) d₂ : ℝ) else 0) = -1
      obtain ⟨hc₁, hc₂⟩ := Nat.coprime_mul_iff_right.mp huc
      simp only [ite_eq_left hc₁, ite_eq_left hc₂, hu d₁ hs₁ hd₁b, hu d₂ hs₂ hd₂b, hp₁, hp₂]
      rcases hp with ⟨hp, hp'⟩ | ⟨hp, hp'⟩ <;> norm_num [hp, hp']
    have hper : Function.Periodic f b := by
      intro n
      simp only [hf]
      have h₁ := (restrictedJacobi_periodic hd₁).nat_mul b₂ n
      have h₂ := (restrictedJacobi_periodic hd₂).nat_mul b₁ n
      rw [show b = b₂ * b₁ by exact Nat.mul_comm _ _]
      rw [show restrictedJacobi d₁ b₁ (n + b₂ * b₁) = restrictedJacobi d₁ b₁ n from h₁]
      rw [Nat.mul_comm b₂ b₁]
      exact congrArg (restrictedJacobi d₁ b₁ n * ·) h₂
    exact_mod_cast abs_sum_Icc_le_period hbpos f hper hbound
      (sum_range_eq_zero_of_negative_unit huc f hper hneg) X

private theorem sum_Icc_mul_divisibility {m X : ℕ} (hm : 0 < m) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 X with m ∣ n, f n) =
      ∑ k ∈ Finset.Icc 1 (X / m), f (m * k) := by
  have hset : (Finset.Icc 1 X).filter (fun n => m ∣ n) =
      (Finset.Icc 1 (X / m)).image (m * ·) := by
    ext n
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hn, ⟨k, rfl⟩⟩
      rw [Finset.mem_Icc] at hn
      refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra h
        have hk : k = 0 := by omega
        simp [hk] at hn
      · exact (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm] using hn.2)
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      refine ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm hk.1, ?_⟩, dvd_mul_right _ _⟩
      simpa only [Nat.mul_comm m k] using (Nat.le_div_iff_mul_le hm).mp hk.2
  rw [hset, Finset.sum_image]
  intro s hs t ht hst
  exact Nat.eq_of_mul_eq_mul_left hm hst

private theorem coprime_indicator_expansion {b : ℕ} (hb : b ≠ 0) (n : ℕ) :
    (if n.Coprime b then (1 : ℝ) else 0) =
      ∑ m ∈ b.divisors with m ∣ n, (ArithmeticFunction.moebius m : ℝ) := by
  have hset : b.divisors.filter (fun m => m ∣ n) = (n.gcd b).divisors := by
    ext m
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hg := Nat.gcd_ne_zero_right (m := n) hb
    tauto
  rw [hset]
  have h := ArithmeticFunction.coe_zeta_mul_apply
    (f := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) (x := n.gcd b)
  rw [ArithmeticFunction.coe_zeta_mul_coe_moebius, ArithmeticFunction.one_apply] at h
  exact h

theorem restricted_sum_expansion {b : ℕ} (hb : b ≠ 0) (X : ℕ) (f : ℕ →* ℝ) :
    (∑ n ∈ Finset.Icc 1 X, if n.Coprime b then f n else 0) =
      ∑ m ∈ b.divisors, (ArithmeticFunction.moebius m : ℝ) * f m *
        (∑ k ∈ Finset.Icc 1 (X / m), f k) := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 X, (∑ m ∈ b.divisors with m ∣ n,
        (ArithmeticFunction.moebius m : ℝ)) * f n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← coprime_indicator_expansion hb]
      split_ifs <;> simp
    _ = ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ b.divisors,
        if m ∣ n then (ArithmeticFunction.moebius m : ℝ) * f n else 0 := by
      simp only [Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
    _ = ∑ m ∈ b.divisors, (ArithmeticFunction.moebius m : ℝ) *
        (∑ n ∈ Finset.Icc 1 X with m ∣ n, f n) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mul_sum, Finset.sum_filter]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [sum_Icc_mul_divisibility (Nat.pos_of_mem_divisors hm),
        map_mul, Finset.mul_sum, mul_assoc]

private theorem moebius_real_abs_le_one (m : ℕ) :
    |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))

theorem restrictedJacobi_small {d b : ℕ} (hb : Odd b) (hb0 : b ≠ 0)
    (hs : Squarefree d) (hd : d ∣ b) (hd1 : d ≠ 1) (X : ℕ) :
    |∑ n ∈ Finset.Icc 1 X, restrictedJacobi d b n| ≤
      (b.divisors.card : ℝ) * d := by
  have hdp : 0 < d := Nat.pos_of_ne_zero hs.ne_zero
  have : NeZero d := ⟨hs.ne_zero⟩
  have hpne : d.primeFactors.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    exact fun h => (Nat.primeFactors_eq_empty.mp h).elim hs.ne_zero hd1
  obtain ⟨p, hp⟩ := hpne
  have hodd : Odd d := Nat.not_even_iff_odd.mp fun he =>
    hb.not_two_dvd_nat (he.two_dvd.trans hd)
  obtain ⟨u, huc, hu⟩ := exists_unit_jacobi_select hodd hs.ne_zero hp
  let f := restrictedJacobi d d
  have hneg : f u = -1 := by
    have hpd := (Nat.mem_primeFactors.mp hp).2.1
    change (if u.Coprime d then (jacobiSym (u : ℤ) d : ℝ) else 0) = _
    simp [ite_eq_left huc, hu d hs (dvd_refl d), hpd]
  have hper := restrictedJacobi_periodic (dvd_refl d)
  have hpartial (Y : ℕ) : |∑ n ∈ Finset.Icc 1 Y, f n| ≤ d :=
    abs_sum_Icc_le_period hdp f hper (restrictedJacobi_abs_le_one d d)
      (sum_range_eq_zero_of_negative_unit huc f hper hneg) Y
  have hrestrict (n : ℕ) : restrictedJacobi d b n = if n.Coprime b then f n else 0 := by
    by_cases h : n.Coprime b
    · have h' := h.coprime_dvd_right hd
      change (if n.Coprime b then (jacobiSym (n : ℤ) d : ℝ) else 0) =
        if n.Coprime b then (if n.Coprime d then (jacobiSym (n : ℤ) d : ℝ) else 0) else 0
      rw [ite_eq_left h, ite_eq_left h, ite_eq_left h']
    · change (if n.Coprime b then (jacobiSym (n : ℤ) d : ℝ) else 0) = _
      rw [ite_eq_right h, ite_eq_right h]
  simp_rw [hrestrict]
  rw [restricted_sum_expansion hb0]
  calc
    _ ≤ ∑ m ∈ b.divisors,
        |(ArithmeticFunction.moebius m : ℝ) * f m * ∑ k ∈ Finset.Icc 1 (X / m), f k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ b.divisors, (d : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      rw [abs_mul, abs_mul]
      calc
        _ ≤ (1 * 1) * (d : ℝ) := mul_le_mul
          (mul_le_mul (moebius_real_abs_le_one m) (restrictedJacobi_abs_le_one d d m)
            (abs_nonneg _) zero_le_one)
          (hpartial (X / m)) (abs_nonneg _) (by norm_num)
        _ = _ := by simp
    _ = _ := by simp

private theorem principalJacobi_count (b : ℕ) :
    (∑ n ∈ Finset.Icc 1 b, restrictedJacobi 1 b n) = b.totient := by
  let f := restrictedJacobi 1 b
  have hper := restrictedJacobi_periodic (one_dvd b)
  have hfb : f b = f 0 := by simpa [f] using hper 0
  have hIcc : Finset.Icc 1 b = Finset.Ico 1 (b + 1) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range, show b + 1 - 1 = b by omega]
  change (∑ n ∈ Finset.range b, f (1 + n)) = b.totient
  have h := Finset.sum_range_add f 1 b
  rw [Nat.add_comm 1 b, Finset.sum_range_succ, hfb, Finset.sum_range_one] at h
  calc
    ∑ n ∈ Finset.range b, f (1 + n) = ∑ n ∈ Finset.range b, f n := by linarith
    _ = ∑ n ∈ Finset.range b with b.Coprime n, (1 : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      change (if n.Coprime b then (jacobiSym (n : ℤ) 1 : ℝ) else 0) = _
      simp only [jacobiSym.one_right, Int.cast_one, Nat.coprime_comm (m := n)]
    _ = _ := by simp [Nat.totient_eq_card_coprime]

theorem restrictedJacobi_principal {b : ℕ} (hb : b ≠ 0) (X : ℕ) :
    |(∑ n ∈ Finset.Icc 1 X, restrictedJacobi 1 b n) - (X : ℝ) * b.totient / b| ≤
      (b.divisors.card : ℝ) := by
  have hexpand (Y : ℕ) : (∑ n ∈ Finset.Icc 1 Y, restrictedJacobi 1 b n) =
      ∑ m ∈ b.divisors, (ArithmeticFunction.moebius m : ℝ) * ((Y / m : ℕ) : ℝ) := by
    have he (n : ℕ) : restrictedJacobi 1 b n = if n.Coprime b then (1 : ℝ) else 0 := by
      change (if n.Coprime b then (jacobiSym (n : ℤ) 1 : ℝ) else 0) = _
      simp
    simpa [he, Nat.card_Icc] using (restricted_sum_expansion hb Y (1 : ℕ →* ℝ))
  have htotient : (b.totient : ℝ) =
      ∑ m ∈ b.divisors, (ArithmeticFunction.moebius m : ℝ) * ((b : ℝ) / m) := by
    rw [← principalJacobi_count b, hexpand]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hm) (by
      exact_mod_cast (Nat.pos_of_mem_divisors hm).ne')]
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hscale : (X : ℝ) * b.totient / b =
      ∑ m ∈ b.divisors, (ArithmeticFunction.moebius m : ℝ) * ((X : ℝ) / m) := by
    calc
      _ = ((X : ℝ) / b) * b.totient := by ring
      _ = _ := by
        rw [htotient, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        field_simp
  rw [hexpand, hscale, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ m ∈ b.divisors, |(ArithmeticFunction.moebius m : ℝ) * ((X / m : ℕ) : ℝ) -
        (ArithmeticFunction.moebius m : ℝ) * ((X : ℝ) / m)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ b.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      have hlo : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / m := Nat.cast_div_le
      have hhi : (X : ℝ) / m < ((X / m : ℕ) : ℝ) + 1 := by
        simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
          Nat.lt_floor_add_one ((X : ℝ) / m)
      have hdiff : |((X / m : ℕ) : ℝ) - (X : ℝ) / m| ≤ 1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
        linarith
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul (moebius_real_abs_le_one m) hdiff (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    _ = _ := by simp

end ZaharescuAppendix

namespace ZaharescuProgression

open Finset

def oddShifts (q r A : ℕ) : Finset ℕ :=
  (Icc 1 A).filter fun t => Odd (q + t * r)

def oddProgression (q r A : ℕ) : Finset ℕ :=
  (oddShifts q r A).image fun t => q + t * r

theorem mem_oddProgression {q r A b : ℕ} :
    b ∈ oddProgression q r A ↔ ∃ t : ℕ, 1 ≤ t ∧ t ≤ A ∧ Odd b ∧ b = q + t * r := by
  simp only [oddProgression, oddShifts, mem_image, mem_filter, mem_Icc]
  constructor
  · rintro ⟨t, ⟨⟨ht, htA⟩, ho⟩, rfl⟩
    exact ⟨t, ht, htA, ho, rfl⟩
  · rintro ⟨t, ht, htA, ho, rfl⟩
    exact ⟨t, ⟨⟨ht, htA⟩, ho⟩, rfl⟩

theorem mem_oddProgression_bounds {q r A b : ℕ} (hq : 0 < q) (hcop : q.Coprime r)
    (hb : b ∈ oddProgression q r A) :
    0 < b ∧ b ≤ q + A * r ∧ Odd b ∧ b.Coprime (2 * r) := by
  obtain ⟨t, ht, htA, ho, rfl⟩ := mem_oddProgression.mp hb
  refine ⟨hq.trans_le (Nat.le_add_right _ _), by gcongr,
    ho, Nat.coprime_mul_iff_right.mpr ⟨ho.coprime_two_right, ?_⟩⟩
  exact (Nat.coprime_add_mul_right_left q r t).mpr hcop

private theorem progression_injective (q : ℕ) {r : ℕ} (hr : 0 < r) :
    Function.Injective (fun t : ℕ => q + t * r) := by
  intro s t h
  exact Nat.eq_of_mul_eq_mul_right hr (Nat.add_left_cancel h)

theorem oddProgression_card_lower {q r : ℕ} (hr : 0 < r) (hcop : q.Coprime r) (A : ℕ) :
    A / 2 ≤ (oddProgression q r A).card := by
  rw [oddProgression, card_image_of_injective _ (progression_injective q hr)]
  rw [← card_range (A / 2)]
  have hp : Odd (q + r) ∨ Odd q := by
    by_contra! h
    have hn : 2 ∣ q := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hq := h.2
      rw [Nat.even_iff] at hq
      omega
    have hm : 2 ∣ r := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hs := h.1
      have hq := h.2
      rw [Nat.even_iff] at hs hq
      omega
    have hdiv := Nat.dvd_gcd hn hm
    norm_num [hcop.gcd_eq_one] at hdiv
  rcases hp with hp | hp
  · refine card_le_card_of_injOn (fun i : ℕ => 2 * i + 1) ?_ ?_
    · intro i hi
      have hi' := mem_range.mp hi
      simp only [mem_coe, oddShifts, mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show q + (2 * i + 1) * r = (q + r) + 2 * (i * r) by ring]
      exact hp.add_even ⟨i * r, by ring⟩
    · intro i hi j hj hij
      change 2 * i + 1 = 2 * j + 1 at hij
      omega
  · refine card_le_card_of_injOn (fun i : ℕ => 2 * i + 2) ?_ ?_
    · intro i hi
      have hi' := mem_range.mp hi
      simp only [mem_coe, oddShifts, mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show q + (2 * i + 2) * r = q + 2 * ((i + 1) * r) by ring]
      exact hp.add_even ⟨(i + 1) * r, by ring⟩
    · intro i hi j hj hij
      change 2 * i + 2 = 2 * j + 2 at hij
      omega

theorem oddProgression_divisor_card_upper {q r : ℕ} (hr : 0 < r) (hcop : q.Coprime r) (A d : ℕ) :
    ((oddProgression q r A).filter fun b => d ∣ b).card ≤ A / d + 1 := by
  have hfilter : (oddProgression q r A).filter (fun b => d ∣ b) =
      ((oddShifts q r A).filter fun t => d ∣ q + t * r).image (fun t => q + t * r) := by
    ext b
    simp only [oddProgression, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hd⟩
      exact ⟨t, ⟨ht, hd⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hd⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, hd⟩
  rw [hfilter, card_image_of_injective _ (progression_injective q hr), ← card_range (A / d + 1)]
  refine card_le_card_of_injOn (fun t : ℕ => t / d) ?_ ?_
  · intro t ht
    have htd := (mem_filter.mp ht).1
    have htA := (mem_Icc.mp (mem_filter.mp htd).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right htA))
  · intro t ht u hu hdiv
    change t / d = u / d at hdiv
    have htd := (mem_filter.mp ht).2
    have hud := (mem_filter.mp hu).2
    have htr : (q + t * r).Coprime r := (Nat.coprime_add_mul_right_left q r t).mpr hcop
    have hdc := htr.of_dvd_left htd
    have hmod : Nat.ModEq d (q + t * r) (q + u * r) :=
      (Nat.modEq_zero_iff_dvd.mpr htd).trans (Nat.modEq_zero_iff_dvd.mpr hud).symm
    have hrem : Nat.mod t d = Nat.mod u d :=
      (hmod.add_left_cancel' q).cancel_right_of_coprime hdc.gcd_eq_one
    calc
      t = Nat.mod t d + d * (t / d) := (Nat.mod_add_div t d).symm
      _ = Nat.mod u d + d * (u / d) := by rw [hrem, hdiv]
      _ = u := Nat.mod_add_div u d

end ZaharescuProgression

open scoped BigOperators

namespace ZaharescuAppendix

theorem le_totient_mul_divisorCount {b : ℕ} (hb : 0 < b) :
    b ≤ b.totient * b.divisors.card := by
  let pprod := ∏ p ∈ b.primeFactors, p
  have hp : 0 < pprod := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hpointwise (p : ℕ) (h : p ∈ b.primeFactors) :
      p ≤ (p - 1) * (b.factorization p + 1) := by
    have hp2 := (Nat.prime_of_mem_primeFactors h).two_le
    have hfac : 0 < b.factorization p :=
      (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd hb.ne'
        (Nat.mem_primeFactors.mp h).2.1
    calc
      p ≤ (p - 1) * 2 := by omega
      _ ≤ _ := Nat.mul_le_mul_left (p - 1) (by omega)
  have hprod : pprod ≤ ∏ p ∈ b.primeFactors, (p - 1) * (b.factorization p + 1) :=
    Finset.prod_le_prod hpointwise
  have hcount := Nat.card_divisors hb.ne'
  have htot := Nat.totient_mul_prod_primeFactors b
  have hle : b * pprod ≤ b.totient * b.divisors.card * pprod := by
    calc
      b * pprod ≤ b * ∏ p ∈ b.primeFactors, (p - 1) * (b.factorization p + 1) :=
        Nat.mul_le_mul_left _ hprod
      _ = (b * ∏ p ∈ b.primeFactors, (p - 1)) * b.divisors.card := by
        rw [Finset.prod_mul_distrib, hcount, mul_assoc]
      _ = _ := by
        rw [← htot]
        change b.totient * pprod * b.divisors.card = _
        ac_rfl
  exact Nat.le_of_mul_le_mul_right hle hp

theorem div_totient_lower {b : ℕ} (hb : 0 < b) :
    1 / (b.divisors.card : ℝ) ≤ (b.totient : ℝ) / b := by
  have hc : 0 < b.divisors.card := Finset.card_pos.mpr
    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd b, hb.ne'⟩⟩
  have hcR : 0 < (b.divisors.card : ℝ) := by exact_mod_cast hc
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  apply (div_le_div_iff₀ hcR hbR).mpr
  rw [one_mul]
  exact_mod_cast le_totient_mul_divisorCount hb

end ZaharescuAppendix

namespace ZaharescuDivisors

open Finset

theorem card_divisors_subpower {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨T, hT⟩ := Filter.tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop) (2 : ℝ)
  let a := (2 : ℝ) ^ ε
  have ha : 1 < a := Real.one_lt_rpow one_lt_two hε
  have ha₀ : 0 < a - 1 := sub_pos.mpr ha
  let D := max 1 (1 / (a - 1))
  have hD : 1 ≤ D := le_max_left ..
  have hD₀ := zero_le_one.trans hD
  have hDa : 1 ≤ D * (a - 1) := by
    calc
      1 = (1 / (a - 1)) * (a - 1) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) ha₀.le
  let G (p : ℕ) := if p < T then D else 1
  have hG : ∀ p : ℕ, 0 ≤ G p := fun p => by dsimp [G]; split <;> positivity
  refine ⟨D ^ T, one_le_pow₀ hD, ?_⟩
  intro n hn
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤ G p * ((p : ℝ) ^ n.factorization p) ^ ε := by
    let m := n.factorization p
    have hp₂ : 2 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp₀ : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    have hpa : a ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp₂ hε.le
    have hr : ((p : ℝ) ^ ε) ^ m = ((p : ℝ) ^ m) ^ ε := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ ε) m, ← Real.rpow_mul hp₀,
        ← Real.rpow_natCast (p : ℝ) m, ← Real.rpow_mul hp₀, mul_comm ε]
    change (m : ℝ) + 1 ≤ G p * ((p : ℝ) ^ m) ^ ε
    rw [← hr]
    by_cases hp' : p < T
    · have hml := mul_le_mul_of_nonneg_right hDa (Nat.cast_nonneg m : 0 ≤ (m : ℝ))
      have hpow := one_add_mul_sub_le_pow (show -1 ≤ a by linarith) m
      rw [show G p = D by simp [G, hp']]
      calc
        _ ≤ D * (1 + (m : ℝ) * (a - 1)) := by nlinarith only [hml, hD]
        _ ≤ D * a ^ m := mul_le_mul_of_nonneg_left hpow hD₀
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hpa _) hD₀
    have hp'₂ : (2 : ℝ) ≤ (p : ℝ) ^ ε := hT p (le_of_not_gt hp')
    have hml := mul_le_mul_of_nonneg_left (show 1 ≤ (p : ℝ) ^ ε - 1 by linarith)
      (Nat.cast_nonneg m : 0 ≤ (m : ℝ))
    rw [show G p = 1 by simp [G, hp'], one_mul]
    calc
      _ ≤ 1 + (m : ℝ) * ((p : ℝ) ^ ε - 1) := by linarith
      _ ≤ _ := one_add_mul_sub_le_pow (by linarith) _
  have hpG : ∏ p ∈ n.primeFactors, G p ≤ D ^ T := by
    have hcard := card_le_card (show n.primeFactors.filter (· < T) ⊆ range T from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)
    rw [card_range] at hcard
    rw [show (∏ p ∈ n.primeFactors, G p) = ∏ p ∈ n.primeFactors.filter (· < T), D by
      rw [prod_filter], prod_const]
    exact pow_le_pow_right₀ hD hcard
  have hpN : ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p = (n : ℝ) := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  push_cast
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (G p * ((p : ℝ) ^ n.factorization p) ^ ε) := by
      exact prod_le_prod₀ (by intro p hp; positivity) hpoint
    _ = (∏ p ∈ n.primeFactors, G p) * (n : ℝ) ^ ε := by
      rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (by intro p hp; positivity), hpN]
    _ ≤ D ^ T * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hpG (by positivity)

theorem totient_ratio_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n →
      1 / (C * (n : ℝ) ^ ε) ≤ (n.totient : ℝ) / n := by
  obtain ⟨C, hC, hdiv⟩ := card_divisors_subpower hε
  refine ⟨C, hC, ?_⟩
  intro n hn
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have htot : n ≤ n.divisors.card * n.totient := by
    calc
      n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
      _ ≤ ∑ _d ∈ n.divisors, n.totient := by
        exact sum_le_sum fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hn)
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by simp
  apply (div_le_div_iff₀ (by positivity) hn₀).mpr
  have htot' : (n : ℝ) ≤ (n.divisors.card : ℝ) * (n.totient : ℝ) := by exact_mod_cast htot
  rw [one_mul, mul_comm (n.totient : ℝ)]
  exact htot'.trans (mul_le_mul_of_nonneg_right (hdiv n hn) (by positivity))

end ZaharescuDivisors

namespace ZaharescuAppendix

open Finset
open scoped BigOperators

private def squareDivisors (b : ℕ) : Finset ℕ := b.divisors.filter Squarefree

private theorem mem_squareDivisors {b d : ℕ} (h : d ∈ squareDivisors b) :
    d ∣ b ∧ b ≠ 0 ∧ Squarefree d := by
  obtain ⟨hd, hs⟩ := mem_filter.mp h
  exact ⟨(Nat.mem_divisors.mp hd).1, (Nat.mem_divisors.mp hd).2, hs⟩

private def largePairs (B : Finset ℕ) (D : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  B.sigma fun b => (squareDivisors b).filter fun d => D < d

private theorem mem_largePairs {B : Finset ℕ} {D : ℕ} {p : Σ _ : ℕ, ℕ}
    (h : p ∈ largePairs B D) :
    p.1 ∈ B ∧ p.2 ∣ p.1 ∧ p.1 ≠ 0 ∧ Squarefree p.2 ∧ D < p.2 := by
  obtain ⟨hb, hd⟩ := mem_sigma.mp h
  obtain ⟨hds, hgt⟩ := mem_filter.mp hd
  obtain ⟨hdiv, hb0, hsq⟩ := mem_squareDivisors hds
  exact ⟨hb, hdiv, hb0, hsq, hgt⟩

private noncomputable def jacobiInterval (b d A : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 A, restrictedJacobi d b n

private noncomputable def largeError (B : Finset ℕ) (D A : ℕ) : ℝ :=
  ∑ p ∈ largePairs B D, |jacobiInterval p.1 p.2 A|

private noncomputable def squareTotal (b r A : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 A, (ZaharescuRoots.squareWeight ((a * r : ℕ) : ℤ) b : ℝ)

private theorem squareTotal_eq {b r A : ℕ} (hb : b ≠ 0) (hr : r.Coprime b) :
    squareTotal b r A =
      ∑ d ∈ squareDivisors b, (jacobiSym (r : ℤ) d : ℝ) * jacobiInterval b d A := by
  unfold squareTotal
  simp_rw [ZaharescuRoots.squareWeight_expand hb, Int.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  unfold jacobiInterval
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  change ((if ((a * r : ℕ) : ℤ).natAbs.Coprime b then jacobiSym ((a * r : ℕ) : ℤ) d
      else 0 : ℤ) : ℝ) =
    (jacobiSym (r : ℤ) d : ℝ) * (if a.Coprime b then (jacobiSym (a : ℤ) d : ℝ) else 0)
  have hc : ((a * r : ℕ) : ℤ).natAbs.Coprime b ↔ a.Coprime b := by
    rw [Int.natAbs_natCast, Nat.coprime_mul_iff_left]
    exact and_iff_left hr
  by_cases h : a.Coprime b
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h]
    simp only [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
    exact mul_comm _ _
  · simp only [ite_eq_right h, ite_eq_right (mt hc.mp h), Int.cast_zero, mul_zero]

private theorem localLower {b r A D : ℕ} (hodd : Odd b) (hb : 0 < b)
    (hr : r.Coprime b) (R : ℝ) (hR : 1 ≤ R) (hτ : (b.divisors.card : ℝ) ≤ R) :
    (A : ℝ) / R - (D + 1 : ℝ) * R ^ 2 -
      (∑ d ∈ (squareDivisors b).filter (fun d => D < d), |jacobiInterval b d A|) ≤
      squareTotal b r A := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hmain : (A : ℝ) / R - R ≤ jacobiInterval b 1 A := by
    have hφ := div_totient_lower hb
    have hτpos : 0 < (b.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd b, hb.ne'⟩⟩
    have hdens : 1 / R ≤ (b.totient : ℝ) / b :=
      (one_div_le_one_div_of_le hτpos hτ).trans hφ
    have hA := mul_le_mul_of_nonneg_left hdens (Nat.cast_nonneg (α := ℝ) A)
    have herror := neg_le_of_abs_le (restrictedJacobi_principal hb.ne' A)
    change -(b.divisors.card : ℝ) ≤ jacobiInterval b 1 A - (A : ℝ) * b.totient / b at herror
    rw [mul_one_div, ← mul_div_assoc] at hA
    linarith
  have hone : 1 ∈ squareDivisors b := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd b, hb.ne'⟩, squarefree_one⟩
  let U := (squareDivisors b).erase 1
  let loss (d : ℕ) : ℝ := if D < d then |jacobiInterval b d A| else 0
  have hpointwise (d : ℕ) (hd : d ∈ U) :
      -((D : ℝ) * R + loss d) ≤ (jacobiSym (r : ℤ) d : ℝ) * jacobiInterval b d A := by
    obtain ⟨hd1, hds⟩ := mem_erase.mp hd
    obtain ⟨hdiv, hb0, hs⟩ := mem_squareDivisors hds
    have hχ : |(jacobiSym (r : ℤ) d : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy (r : ℤ) d with h | h | h <;> simp [h]
    have habs : |(jacobiSym (r : ℤ) d : ℝ) * jacobiInterval b d A| ≤
        |jacobiInterval b d A| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hχ
    by_cases h : D < d
    · have hD : 0 ≤ (D : ℝ) * R := mul_nonneg (Nat.cast_nonneg _) hRpos.le
      have hlo := neg_le_of_abs_le habs
      simp only [loss, ite_eq_left h]
      linarith
    · have hsmall := restrictedJacobi_small hodd hb0 hs hdiv hd1 A
      change |jacobiInterval b d A| ≤ (b.divisors.card : ℝ) * d at hsmall
      have hreal : (d : ℝ) ≤ D := by exact_mod_cast (Nat.le_of_not_lt h)
      have hmul : (b.divisors.card : ℝ) * d ≤ (D : ℝ) * R := by
        rw [mul_comm (D : ℝ)]
        exact mul_le_mul hτ hreal (Nat.cast_nonneg _) hRpos.le
      simp only [loss, ite_eq_right h, add_zero]
      exact neg_le_of_abs_le (habs.trans (hsmall.trans hmul))
  have hUcard : (U.card : ℝ) ≤ R := by
    apply le_trans _ hτ
    exact_mod_cast card_le_card ((erase_subset 1 _).trans (filter_subset _ _))
  have hloss : (∑ d ∈ U, loss d) ≤
      ∑ d ∈ (squareDivisors b).filter (fun d => D < d), |jacobiInterval b d A| := by
    rw [sum_filter]
    apply sum_le_sum_of_subset_of_nonneg (erase_subset 1 _)
    exact fun d _ _ => by
      unfold loss
      split_ifs <;> positivity
  have htail : -(D : ℝ) * R ^ 2 -
      (∑ d ∈ (squareDivisors b).filter (fun d => D < d), |jacobiInterval b d A|) ≤
      ∑ d ∈ U, (jacobiSym (r : ℤ) d : ℝ) * jacobiInterval b d A := by
    have hsum := sum_le_sum hpointwise
    simp only [sum_neg_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
    have hprod := mul_le_mul_of_nonneg_right hUcard
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hRpos.le)
    nlinarith [hsum]
  rw [squareTotal_eq hb.ne' hr, ← sum_erase_add _ _ hone]
  rw [jacobiSym.one_right, Int.cast_one, one_mul]
  nlinarith [sq_nonneg (R - 1)]

theorem squareTotal_lower {B : Finset ℕ} {r A D : ℕ} (R : ℝ) (hR : 1 ≤ R)
    (hB : ∀ b ∈ B, 0 < b ∧ Odd b ∧ r.Coprime b ∧ (b.divisors.card : ℝ) ≤ R) :
    (B.card : ℝ) * ((A : ℝ) / R - (D + 1 : ℝ) * R ^ 2) - largeError B D A ≤
      ∑ b ∈ B, squareTotal b r A := by
  unfold largeError largePairs
  rw [sum_sigma]
  have h := sum_le_sum fun b hb =>
    localLower (hB b hb).2.1 (hB b hb).1 (hB b hb).2.2.1 R hR (hB b hb).2.2.2
      (A := A) (D := D)
  simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub] using h

private theorem largePairs_card_le {B : Finset ℕ} {D : ℕ} (R : ℝ)
    (hR : ∀ b ∈ B, (b.divisors.card : ℝ) ≤ R) :
    ((largePairs B D).card : ℝ) ≤ (B.card : ℝ) * R := by
  unfold largePairs
  rw [card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ B, R := by
      apply sum_le_sum
      intro b hb
      apply le_trans _ (hR b hb)
      exact_mod_cast card_le_card ((filter_subset _ _).trans (filter_subset _ _))
    _ = _ := by simp

private theorem largePairs_fiber_card_le {B : Finset ℕ} {D d : ℕ} :
    ((largePairs B D).filter (fun p => p.2 = d)).card ≤
      (B.filter fun b => d ∣ b).card := by
  apply card_le_card_of_injOn Sigma.fst
  · intro p hp
    obtain ⟨hm, he⟩ := mem_filter.mp hp
    obtain ⟨hb, hd, _⟩ := mem_largePairs hm
    exact mem_filter.mpr ⟨hb, he ▸ hd⟩
  · intro p hp q hq he
    obtain ⟨_, hp'⟩ := mem_filter.mp hp
    obtain ⟨_, hq'⟩ := mem_filter.mp hq
    exact Sigma.ext he (heq_of_eq (hp'.trans hq'.symm))

private theorem expandJacobiInterval (b d A k : ℕ) :
    (jacobiInterval b d A) ^ k = ∑ n ∈ Icc 1 (A ^ k),
      (orderedFactorWeight A k n : ℝ) * restrictedJacobi d b n := by
  unfold jacobiInterval
  have hIcc : Icc 1 A = Ico 1 (A + 1) := by
    ext n
    simp only [mem_Ico, mem_Icc]
    omega
  rw [hIcc, sum_Ico_eq_sum_range, show A + 1 - 1 = A by omega, ← Fin.sum_univ_eq_sum_range]
  simp only [Nat.add_comm 1]
  exact expandMultiplicativeMoment A k (restrictedJacobi d b)

theorem largeError_pow_le {B : Finset ℕ} {A D k : ℕ} (hk : Even k) (hkpos : 0 < k)
    (R W L U : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hB : ∀ b ∈ B, Odd b ∧ (b : ℝ) ≤ U ∧ (b.divisors.card : ℝ) ≤ R)
    (hW : ∀ n ∈ Icc 1 (A ^ k), (orderedFactorWeight A k n : ℝ) ≤ W)
    (hLcard : ∀ d : ℕ, D < d → ((B.filter fun b => d ∣ b).card : ℝ) ≤ L) :
    (largeError B D A) ^ (2 * k) ≤
      ((B.card : ℝ) * R) ^ (2 * (k - 1)) * (((A : ℝ) ^ k) * W ^ 2) *
        (((A : ℝ) ^ k) * L * ((B.card : ℝ) * R) +
          U ^ 2 * ((B.card : ℝ) * R) ^ 2) := by
  let P := largePairs B D
  let X := Icc 1 (A ^ k)
  let f (p : Σ _ : ℕ, ℕ) (n : ℕ) := restrictedJacobi p.2 p.1 n
  let K := (B.card : ℝ) * R
  let T := (A : ℝ) ^ k
  have hXcard : (X.card : ℝ) = T := by simp [X, T, Nat.card_Icc]
  have hK : (P.card : ℝ) ≤ K := largePairs_card_le R fun b hb => (hB b hb).2.2
  have hK₀ : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hR
  have hP₀ : 0 ≤ (P.card : ℝ) := Nat.cast_nonneg _
  have hT₀ : 0 ≤ T := pow_nonneg (Nat.cast_nonneg _) _
  have hcorr (p q : Σ _ : ℕ, ℕ) (hp : p ∈ P) (hq : q ∈ P) :
      (∑ n ∈ X, f p n * f q n) ≤ (if p.2 = q.2 then T else 0) + U ^ 2 := by
    obtain ⟨hpB, hpd, _, hps, _⟩ := mem_largePairs hp
    obtain ⟨hqB, hqd, _, hqs, _⟩ := mem_largePairs hq
    have h := (le_abs_self _).trans
      (restrictedJacobi_correlation (hB p.1 hpB).1 (hB q.1 hqB).1 hps hqs hpd hqd (A ^ k))
    by_cases hEq : p.2 = q.2
    · rw [ite_eq_left hEq] at h ⊢
      rw [Nat.cast_pow] at h
      exact h.trans (le_add_of_nonneg_right (sq_nonneg U))
    · rw [ite_eq_right hEq] at h ⊢
      rw [zero_add, pow_two]
      exact h.trans (mul_le_mul (hB p.1 hpB).2.1 (hB q.1 hqB).2.1
        (Nat.cast_nonneg _) hU)
  have hrow (p : Σ _ : ℕ, ℕ) (hp : p ∈ P) :
      (∑ q ∈ P, if p.2 = q.2 then T else 0) ≤ T * L := by
    simp only [eq_comm (a := p.2)]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm T]
    exact mul_le_mul_of_nonneg_right
      ((by exact_mod_cast largePairs_fiber_card_le (B := B) (D := D) (d := p.2) :
        ((P.filter fun q => q.2 = p.2).card : ℝ) ≤
          ((B.filter fun b => p.2 ∣ b).card : ℝ)).trans (hLcard p.2 (mem_largePairs hp).2.2.2.2))
      hT₀
  have hsum : (∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ X, f p n * f q n) ≤
      T * L * K + U ^ 2 * K ^ 2 := by
    calc
      _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((if p.2 = q.2 then T else 0) + U ^ 2) :=
        sum_le_sum fun p hp => sum_le_sum fun q hq => hcorr p q hp hq
      _ ≤ ∑ _ ∈ P, (T * L + (P.card : ℝ) * U ^ 2) := by
        apply sum_le_sum
        intro p hp
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
        gcongr
        exact hrow p hp
      _ = T * L * (P.card : ℝ) + U ^ 2 * (P.card : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by gcongr
  have hm := largeDivisorMoment P X (fun p => jacobiInterval p.1 p.2 A)
    (fun n => (orderedFactorWeight A k n : ℝ)) f k hk hkpos W
    (fun n hn => by simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (orderedFactorWeight A k n))] using hW n hn)
    (fun p _ => expandJacobiInterval p.1 p.2 A k)
  rw [hXcard] at hm
  refine hm.trans ?_
  have h₁ : 0 ≤ T * W ^ 2 := mul_nonneg hT₀ (sq_nonneg W)
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hP₀ hK _) h₁) hsum (by
      rw [← sum_square_expansion]
      exact sum_nonneg fun n _ => sq_nonneg _) (by positivity)

theorem exists_square_of_moment_bounds {B : Finset ℕ} {r A D k : ℕ}
    (hBpos : B.Nonempty) (hA : 0 < A) (hD : 0 < D) (hk : Even k) (hkpos : 0 < k)
    (R W L U G : ℝ) (hR : 1 ≤ R) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hB : ∀ b ∈ B, 0 < b ∧ Odd b ∧ r.Coprime b ∧ (b : ℝ) ≤ U ∧ (b.divisors.card : ℝ) ≤ R)
    (hW : ∀ n ∈ Icc 1 (A ^ k), (orderedFactorWeight A k n : ℝ) ≤ W)
    (hLcard : ∀ d : ℕ, D < d → ((B.filter fun b => d ∣ b).card : ℝ) ≤ L)
    (hdiag : L ≤ 6 * ((B.card : ℝ) * R) / D)
    (hoff : U ^ 2 ≤ (A : ℝ) ^ k * G / D)
    (hsmall : ((D : ℝ) + 1) * R ^ 2 ≤ (A : ℝ) / (2 * R))
    (hlarge : (2 * R) ^ (2 * k) * R ^ (2 * k) * W ^ 2 * (6 + G) < (D : ℝ)) :
    ∃ b ∈ B, ∃ a ∈ Icc 1 A, ∃ c : ℤ,
      c.natAbs.Coprime b ∧ (a : ℤ) * r ≡ c ^ 2 [ZMOD (b : ℤ)] := by
  let P : ℝ := B.card
  let K : ℝ := P * R
  let T : ℝ := (A : ℝ) ^ k
  let V : ℝ := P * A
  have hP : 0 < P := by
    dsimp [P]
    exact_mod_cast Finset.card_pos.mpr hBpos
  have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hK : 0 < K := mul_pos hP hR'
  have hT : 0 < T := pow_pos hA' _
  have hV : 0 < V := mul_pos hP hA'
  have hpair : T * L * K + U ^ 2 * K ^ 2 ≤ T * K ^ 2 * (6 + G) / D := by
    calc
      _ ≤ T * (6 * K / D) * K + (T * G / D) * K ^ 2 := by gcongr
      _ = _ := by ring
  have hpow : (largeError B D A) ^ (2 * k) ≤ V ^ (2 * k) * R ^ (2 * k) * W ^ 2 * (6 + G) / D := by
    have hm := largeError_pow_le hk hkpos R W L U hR'.le hL hU
      (fun b hb => ⟨(hB b hb).2.1, (hB b hb).2.2.2.1, (hB b hb).2.2.2.2⟩) hW hLcard
    have hKpow : K ^ (2 * (k - 1)) * K ^ 2 = K ^ (2 * k) := by
      rw [← pow_add]
      congr 1
      omega
    have hTV : T ^ 2 * K ^ (2 * k) = V ^ (2 * k) * R ^ (2 * k) := by
      unfold T K V
      rw [← pow_mul, Nat.mul_comm k 2, mul_pow, mul_pow]
      ring
    calc
      _ ≤ K ^ (2 * (k - 1)) * (T * W ^ 2) * (T * L * K + U ^ 2 * K ^ 2) := hm
      _ ≤ K ^ (2 * (k - 1)) * (T * W ^ 2) * (T * K ^ 2 * (6 + G) / D) := by gcongr
      _ = (T ^ 2 * (K ^ (2 * (k - 1)) * K ^ 2)) * W ^ 2 * (6 + G) / D := by ring
      _ = _ := by rw [hKpow, hTV]
  have hE : largeError B D A < V / (2 * R) := by
    apply lt_of_pow_lt_pow_left₀ (2 * k) (by positivity)
    apply hpow.trans_lt
    rw [div_pow]
    have hm := mul_lt_mul_of_pos_left hlarge (pow_pos hV (2 * k))
    apply (div_lt_div_iff₀ hD' (pow_pos (by positivity : 0 < 2 * R) (2 * k))).mpr
    convert hm using 1
    ring
  have hlo := squareTotal_lower (B := B) (r := r) (A := A) (D := D) R hR
    (fun b hb => ⟨(hB b hb).1, (hB b hb).2.1, (hB b hb).2.2.1, (hB b hb).2.2.2.2⟩)
  have hmain : V / (2 * R) ≤ P * ((A : ℝ) / R - ((D : ℝ) + 1) * R ^ 2) := by
    calc
      _ = P * ((A : ℝ) / R - (A : ℝ) / (2 * R)) := by dsimp [V]; ring
      _ ≤ _ := by gcongr
  have ht : 0 < ∑ b ∈ B, squareTotal b r A := by
    apply (sub_pos.mpr (hE.trans_le hmain)).trans_le
    exact hlo
  have hb : ∃ b ∈ B, 0 < squareTotal b r A := by
    by_contra! h
    exact ht.not_ge (sum_nonpos h)
  obtain ⟨b, hbB, hbpos⟩ := hb
  have ha : ∃ a ∈ Icc 1 A, 0 < ZaharescuRoots.squareWeight ((a * r : ℕ) : ℤ) b := by
    by_contra! h
    exact hbpos.not_ge (sum_nonpos (fun a ha => by exact_mod_cast h a ha))
  obtain ⟨a, haA, hap⟩ := ha
  have hcop : ((a * r : ℕ) : ℤ).natAbs.Coprime b := by
    unfold ZaharescuRoots.squareWeight at hap
    split at hap
    next h => exact h
    next => omega
  have : NeZero b := ⟨(hB b hbB).1.ne'⟩
  obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq _).mp
    (ZaharescuRoots.square_of_squareWeight_pos (hB b hbB).2.1 hap)
  have hmod : ((a * r : ℕ) : ℤ) ≡ (z.val : ℤ) ^ 2 [ZMOD (b : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using hz)
  exact ⟨b, hbB, a, haA, z.val, ZaharescuRoots.root_coprime hcop hmod.symm,
    by simpa only [Nat.cast_mul] using hmod⟩

theorem shifted_square_cosets_eventually {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℕ, ∀ q r : ℕ, 0 < q → q < r → q.Coprime r → r₀ ≤ r →
      ∃ (t : ℕ) (b c : ℤ), (b * (r : ℤ)) ≡ c ^ 2 [ZMOD ((q + t * r : ℕ) : ℤ)] ∧
        c.natAbs.Coprime (q + t * r) ∧ (t : ℝ) ≤ (r : ℝ) ^ η ∧ |(b : ℝ)| ≤ (r : ℝ) ^ η := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
  have hm' : 0 < (m : ℝ) := (one_div_pos.mpr hη).trans hm
  have hm₀ : 0 < m := Nat.cast_pos.mp hm'
  have hmη : 1 / (m : ℝ) ≤ η := (div_le_iff₀ hm').mpr (by
    have h := (div_lt_iff₀ hη).mp hm
    linarith)
  let k := 4 * (m + 1)
  let s := 8 * k
  let e := 2 * s * m
  have hk : Even k := ⟨2 * (m + 1), by dsimp [k]; omega⟩
  have hk₀ : 0 < k := by dsimp [k]; omega
  have hs₀ : 0 < s := by dsimp [s]; omega
  have he₀ : 0 < e := by dsimp [e]; positivity
  have he' : 0 < (e : ℝ) := by exact_mod_cast he₀
  have hsk : 0 < (2 * s * k : ℕ) := by positivity
  let γ : ℝ := 1 / (2 * s * k : ℕ)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨C, hC, hτ⟩ := ZaharescuDivisors.card_divisors_subpower hγ
  let U₀ : ℝ := 2 ^ (e + 1)
  have hU₀ : 1 ≤ U₀ := one_le_pow₀ (by norm_num)
  let G := U₀ ^ 2
  let F := max 1 (C * U₀ ^ γ)
  have hF : 1 ≤ F := le_max_left _ _
  have hF₀ := zero_lt_one.trans_le hF
  let J := (2 : ℝ) ^ (2 * k) * F ^ (6 * k) * (6 + G)
  have hJ : 0 ≤ J := by dsimp [J, G]; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (J + 4 * F ^ 3 + 2)
  have hM₂ : 2 ≤ (M : ℝ) := by nlinarith [show 0 ≤ F ^ 3 by positivity]
  have hMJ : J < (M : ℝ) := by nlinarith [show 0 ≤ F ^ 3 by positivity]
  have hMF : 4 * F ^ 3 ≤ (M : ℝ) := by linarith
  refine ⟨M ^ e, ?_⟩
  intro q r hq hqr hcop hr₀
  have hr : 0 < r := hq.trans hqr
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  let x : ℝ := (r : ℝ) ^ (1 / (e : ℝ))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxe : x ^ e = (r : ℝ) := by
    unfold x
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr'.le, one_div_mul_cancel he'.ne', Real.rpow_one]
  have hMx : (M : ℝ) ≤ x := (pow_le_pow_iff_left₀ (Nat.cast_nonneg M) hx he₀.ne').mp (by
    rw [hxe]
    exact_mod_cast hr₀)
  let v := ⌊x⌋₊
  have hMv : M ≤ v := Nat.le_floor hMx
  have hMv' : (M : ℝ) ≤ v := by exact_mod_cast hMv
  have hv₂ : (2 : ℝ) ≤ v := hM₂.trans hMv'
  have hv₁ : (1 : ℝ) ≤ v := by linarith
  have hv' := zero_lt_one.trans_le hv₁
  have hv₀ : 0 < v := by exact_mod_cast hv'
  let A := v ^ (2 * s)
  let D := v ^ s
  let U := (q : ℝ) + (A : ℝ) * r
  let R := F * (v : ℝ)
  let W := R ^ k
  let L := (A : ℝ) / (D : ℝ) + 1
  let B := ZaharescuProgression.oddProgression q r A
  have hA₀ : 0 < A := pow_pos hv₀ _
  have hD₀ : 0 < D := pow_pos hv₀ _
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD₀
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD₀
  have hDA : (A : ℝ) = (D : ℝ) ^ 2 := by
    simp only [A, D, Nat.cast_pow, ← pow_mul, Nat.mul_comm 2 s]
  have hA₂ : 2 ≤ A := by
    have hv₂' : 2 ≤ v := by exact_mod_cast hv₂
    exact hv₂'.trans (Nat.le_self_pow (by omega) v)
  have hR : 1 ≤ R := by dsimp [R]; exact one_le_mul_of_one_le_of_one_le hF hv₁
  have hR' := zero_lt_one.trans_le hR
  have hAr : (A : ℝ) ≤ (r : ℝ) ^ η := by
    have hvx : (v : ℝ) ≤ x := Nat.floor_le hx
    calc
      _ ≤ x ^ (2 * s) := by simpa only [A, Nat.cast_pow] using pow_le_pow_left₀ (Nat.cast_nonneg v) hvx (2 * s)
      _ = (r : ℝ) ^ (1 / (m : ℝ)) := by
        rw [← Real.rpow_natCast, show x = (r : ℝ) ^ (1 / (e : ℝ)) from rfl, ← Real.rpow_mul hr'.le]
        congr 1
        dsimp [e]
        push_cast
        field_simp
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hr₁ hmη
  have hrv : (r : ℝ) ≤ (2 * (v : ℝ)) ^ e := by
    have h := (Nat.lt_floor_add_one x).le.trans (show (v : ℝ) + 1 ≤ 2 * v by linarith)
    rw [← hxe]
    exact pow_le_pow_left₀ hx h e
  have hU : U ≤ U₀ * (v : ℝ) ^ (e + 2 * s) := by
    have hA₁ : (1 : ℝ) ≤ A := by exact_mod_cast hA₀
    have hqr' : (q : ℝ) ≤ r := by exact_mod_cast hqr.le
    calc
      U ≤ 2 * (A : ℝ) * r := by
        unfold U
        nlinarith only [hqr', mul_le_mul_of_nonneg_right hA₁ hr'.le]
      _ ≤ 2 * (A : ℝ) * (2 * (v : ℝ)) ^ e := by gcongr
      _ = _ := by
        dsimp [A, U₀]
        rw [Nat.cast_pow, mul_pow, pow_add, pow_succ (2 : ℝ)]
        ring
  have hpower : e + 2 * s ≤ 2 * s * k := by
    have h : m + 1 ≤ k := by dsimp [k]; omega
    simpa [e, Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left (2 * s) h
  have hU' : U ≤ U₀ * (A : ℝ) ^ k := by
    refine hU.trans ?_
    rw [show (A : ℝ) = (v : ℝ) ^ (2 * s) by simp [A], ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv₁ hpower) (by positivity)
  have hτR {n : ℕ} (hn : 0 < n) (hnU : (n : ℝ) ≤ U₀ * (A : ℝ) ^ k) :
      (n.divisors.card : ℝ) ≤ R := by
    have hγeq : ((2 * s * k : ℕ) : ℝ) * γ = 1 := by
      dsimp only [γ]
      field_simp [show ((2 * s * k : ℕ) : ℝ) ≠ 0 by exact_mod_cast hsk.ne']
    have hvpow : ((A : ℝ) ^ k) ^ γ = (v : ℝ) := by
      rw [show (A : ℝ) = (v : ℝ) ^ (2 * s) by simp [A], ← pow_mul,
        ← Real.rpow_natCast, ← Real.rpow_mul hv'.le, hγeq, Real.rpow_one]
    calc
      _ ≤ C * (n : ℝ) ^ γ := hτ n hn
      _ ≤ C * (U₀ * (A : ℝ) ^ k) ^ γ := by gcongr
      _ = (C * U₀ ^ γ) * (v : ℝ) := by
        rw [Real.mul_rpow (zero_le_one.trans hU₀) (by positivity), hvpow]
        ring
      _ ≤ R := mul_le_mul_of_nonneg_right (le_max_right _ _) hv'.le
  have hBcard := ZaharescuProgression.oddProgression_card_lower hr hcop A
  have hAP : (A : ℝ) ≤ 3 * (B.card : ℝ) := by
    exact_mod_cast (show A ≤ 3 * B.card by change A / 2 ≤ B.card at hBcard; omega)
  have hBpos : B.Nonempty := by
    apply Finset.card_pos.mp
    have hc : A / 2 ≤ B.card := hBcard
    omega
  have hOff : U ^ 2 ≤ (A : ℝ) ^ k * G / D := by
    have hpower' : 2 * (e + 2 * s) + s ≤ 2 * s * k := by
      have h : 2 * (m + 1) + 1 ≤ k := by dsimp [k]; omega
      have h' : 2 * (2 * (m + 1) + 1) ≤ 2 * k := by omega
      have h'' := Nat.mul_le_mul_left s h'
      calc
        _ ≤ s * (2 * (2 * (m + 1) + 1)) := by dsimp [e]; apply le_of_lt; nlinarith only [hs₀]
        _ ≤ s * (2 * k) := h''
        _ = _ := by ring
    apply (le_div_iff₀ hD').mpr
    calc
      _ ≤ (U₀ * (v : ℝ) ^ (e + 2 * s)) ^ 2 * (D : ℝ) := by gcongr
      _ = G * (v : ℝ) ^ (2 * (e + 2 * s) + s) := by
        simp only [G, D, Nat.cast_pow, mul_pow, ← pow_mul]
        rw [Nat.mul_comm (e + 2 * s) 2, mul_assoc, ← pow_add]
      _ ≤ _ := by
        rw [show (A : ℝ) = (v : ℝ) ^ (2 * s) by simp [A], ← pow_mul, mul_comm _ G]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv₁ hpower') (sq_nonneg _)
  have hDiag : L ≤ 6 * ((B.card : ℝ) * R) / D := by
    have hAD : (D : ℝ) ≤ (A : ℝ) := by rw [hDA]; nlinarith only [hD₁]
    have hRP := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) B.card)
    dsimp [L]
    apply (le_div_iff₀ hD').mpr
    rw [add_mul, div_mul_cancel₀ _ hD'.ne', one_mul]
    linarith only [hAD, hAP, hRP]
  have hSmall : ((D : ℝ) + 1) * R ^ 2 ≤ (A : ℝ) / (2 * R) := by
    have hpow : (v : ℝ) ^ 4 ≤ D := by
      rw [show (D : ℝ) = (v : ℝ) ^ s by simp [D]]
      exact pow_le_pow_right₀ hv₁ (by dsimp [s]; omega)
    have h4R : 4 * R ^ 3 ≤ (D : ℝ) := by
      calc
        _ = (4 * F ^ 3) * (v : ℝ) ^ 3 := by dsimp [R]; ring
        _ ≤ (v : ℝ) * (v : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (hMF.trans hMv') (by positivity)
        _ = (v : ℝ) ^ 4 := by ring
        _ ≤ _ := hpow
    apply (le_div_iff₀ (show 0 < 2 * R by positivity)).mpr
    calc
      _ ≤ (2 * (D : ℝ)) * R ^ 2 * (2 * R) := by gcongr; linarith
      _ = 4 * R ^ 3 * (D : ℝ) := by ring
      _ ≤ _ := by rw [hDA, pow_two]; exact mul_le_mul_of_nonneg_right h4R hD'.le
  have hLarge : (2 * R) ^ (2 * k) * R ^ (2 * k) * W ^ 2 * (6 + G) < (D : ℝ) := by
    have hp : (R ^ k) ^ 2 = R ^ (2 * k) := by rw [← pow_mul, Nat.mul_comm k 2]
    have hh : R ^ (2 * k) * R ^ (2 * k) * R ^ (2 * k) = R ^ (6 * k) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hJv : J < (v : ℝ) ^ (2 * k) := by
      exact (hMJ.trans_le hMv').trans_le (by
        simpa only [pow_one] using pow_le_pow_right₀ hv₁ (show 1 ≤ 2 * k by omega))
    calc
      _ = (2 : ℝ) ^ (2 * k) * (R ^ (2 * k) * R ^ (2 * k) * R ^ (2 * k)) * (6 + G) := by
        dsimp only [W]
        rw [hp, mul_pow]
        ring
      _ = J * (v : ℝ) ^ (6 * k) := by
        rw [hh]
        dsimp only [R, J]
        rw [mul_pow]
        ring
      _ < (v : ℝ) ^ (2 * k) * (v : ℝ) ^ (6 * k) := mul_lt_mul_of_pos_right hJv (by positivity)
      _ = _ := by rw [← pow_add]; dsimp [D, s]; push_cast; congr 1; omega
  obtain ⟨b, hbB, a, haA, c, hc, hmod⟩ := exists_square_of_moment_bounds hBpos hA₀ hD₀ hk hk₀
    R W L U G hR (by positivity) (by positivity) (by
      intro b hb
      obtain ⟨hb₀, hbound, hodd, hcopr⟩ := ZaharescuProgression.mem_oddProgression_bounds hq hcop hb
      have hbU : (b : ℝ) ≤ U := by unfold U; exact_mod_cast hbound
      exact ⟨hb₀, hodd, (Nat.coprime_mul_iff_right.mp hcopr).2.symm,
        hbU, hτR hb₀ (hbU.trans hU')⟩) (by
      intro n hn
      have hn' := mem_Icc.mp hn
      have hnU : (n : ℝ) ≤ U₀ * (A : ℝ) ^ k := by
        refine (by exact_mod_cast hn'.2 : (n : ℝ) ≤ (A : ℝ) ^ k).trans ?_
        exact le_mul_of_one_le_left (by positivity) hU₀
      have hweight := orderedFactorWeight_le A k (Nat.succ_le_iff.mp hn'.1)
      exact (by exact_mod_cast hweight : (orderedFactorWeight A k n : ℝ) ≤ (n.divisors.card : ℝ) ^ k).trans
        (pow_le_pow_left₀ (by positivity) (hτR (Nat.succ_le_iff.mp hn'.1) hnU) k)) (by
      intro d hd
      have hcard := ZaharescuProgression.oddProgression_divisor_card_upper hr hcop A d
      have hd' : (D : ℝ) ≤ d := by exact_mod_cast hd.le
      have hdp := hD'.trans_le hd'
      calc
        _ ≤ ((A / d : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
        _ ≤ (A : ℝ) / d + 1 := by
          gcongr
          exact (le_div_iff₀ hdp).mpr (by exact_mod_cast Nat.div_mul_le_self A d)
        _ ≤ L := by dsimp [L]; gcongr) hDiag hOff hSmall hLarge
  obtain ⟨t, _, htA, _, rfl⟩ := ZaharescuProgression.mem_oddProgression.mp hbB
  refine ⟨t, (a : ℤ), c, hmod, hc, (Nat.cast_le.mpr htA).trans hAr, ?_⟩
  simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a)]
  exact (Nat.cast_le.mpr (mem_Icc.mp haA).2).trans hAr

end ZaharescuAppendix
