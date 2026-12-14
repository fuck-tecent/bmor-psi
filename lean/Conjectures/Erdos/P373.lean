import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
import Conjectures.Erdos.P367

/- F. Luca, On factorials which are products of factorials (2007), established
the conditional finiteness statement. This proof uses the bound in P367 on
fixed intervals to bound the factorial contributions. -/
open Filter Real Finset
open scoped Classical
namespace Fact373

def V (n : ℕ) : ℕ := (Nat.factorial n).factorization 2

def F (s : List ℕ) := (s.map Nat.factorial).prod

def ABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a,b,c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (((a*b*c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

end Fact373

namespace Fact373
def U (i : ℕ) := ∏ p ∈ i.primeFactors.filter (fun p => 2 ≤ i.factorization p), p ^ i.factorization p

def T (b k : ℕ) := ∏ i ∈ Finset.Ioc b (b+k), U i

def SmallBlocks : Prop := ∀ᶠ b : ℕ in atTop, (T b 300000 : ℝ) ≤ ((b : ℝ)+1) ^ (3 : ℕ)


end Fact373

namespace Fact373

theorem valuation (n : ℕ) (hn : 2 ≤ n) :
    V n ≤ n ∧ (n : ℝ) - 4 * Real.log n ≤ V n ∧ (n : ℝ) ≤ 3 * V n := by
  have hn0 : n ≠ 0 := by omega
  have hlog : 0 < Nat.log 2 n := Nat.log_pos (by decide) hn
  have hv : V n = n - (Nat.digits 2 n).sum := by
    simpa [V] using Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two
  refine ⟨hv.le.trans (Nat.sub_le _ _), ?_, ?_⟩
  · have hbits (l : List ℕ) (hl : ∀ a ∈ l, a < 2) : l.sum ≤ l.length := by
      induction l with
      | nil => simp
      | cons a l ih =>
        have ha := hl a (by simp)
        have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        rw [List.sum_cons, List.length_cons]
        omega
    have hd := hbits (Nat.digits 2 n) (fun _ ha => Nat.digits_lt_base (by decide) ha)
    rw [Nat.length_digits 2 n (by decide) hn0] at hd
    have hbound : (n : ℝ) ≤ V n + 2 * (Nat.log 2 n : ℝ) := by
      exact_mod_cast (show n ≤ V n + 2 * Nat.log 2 n by omega)
    have hp : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
      exact_mod_cast Nat.pow_log_le_self 2 hn0
    have hreal := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hreal
    have htwo : 1 / 2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]
  · have hhalf : n / 2 ≤ V n := by
      unfold V
      rw [Nat.factorization_factorial Nat.prime_two (Nat.lt_succ_self (Nat.log 2 n))]
      simpa using Finset.single_le_sum (f := fun i : ℕ => n / 2 ^ i)
        (fun i _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log 2 n + 1) from
          mem_Ico.mpr ⟨le_rfl, by omega⟩)
    exact_mod_cast (show n ≤ 3 * V n by omega)

end Fact373

namespace Fact373

private theorem log_factorial_bound (a : ℕ) (ha : 1 ≤ a) :
    Real.log (Nat.factorial a) ≤ (a : ℝ) * Real.log a - ((a : ℝ) - 1) / 2 := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    have h : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hp : 0 < (a : ℝ) := by linarith
    have hs : 0 < (a : ℝ) + 1 := by positivity
    have hf : 0 < (a.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos a)
    have hd := Real.log_le_sub_one_of_pos (div_pos hp hs)
    rw [Real.log_div hp.ne' hs.ne'] at hd
    have hstep : (a : ℝ) * (Real.log a - Real.log ((a : ℝ) + 1)) ≤ -(1 / 2) := by
      refine (mul_le_mul_of_nonneg_left hd hp.le).trans ?_
      field_simp
      linarith
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul hs.ne' hf.ne']
    linarith

section

variable (val : ∀ n : ℕ, 2 ≤ n →
    V n ≤ n ∧ (n : ℝ) - 4 * Real.log n ≤ V n ∧ (n : ℝ) ≤ 3 * V n)

include val in
theorem sharp :
    ∀ᶠ b : ℕ in atTop, ∀ a : ℕ, 2 ≤ a → a ≤ b →
      Real.log (Nat.factorial a) ≤ (Real.log b - 1 / 10) * V a := by
  have hlim : Tendsto (fun b : ℕ => Real.log b) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop 721)] with b hb
  intro a ha hab
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hp : 0 < (a : ℝ) := by linarith
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ a by linarith)
  have hf := log_factorial_bound a (by omega)
  obtain ⟨hu, hlow, hthird⟩ := val a ha
  have hu' : (V a : ℝ) ≤ a := by exact_mod_cast hu
  have hv : 0 ≤ (V a : ℝ) := by positivity
  by_cases h : 240 ≤ Real.log a
  · have hc := Real.pow_div_factorial_le_exp (Real.log a) hl 3
    rw [Real.exp_log hp] at hc
    norm_num [Nat.factorial] at hc
    have hsq : 40 * Real.log a ^ 2 ≤ (a : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (Real.log a))]
    have hab' := Real.log_le_log hp (show (a : ℝ) ≤ b by exact_mod_cast hab)
    linarith [mul_le_mul_of_nonneg_right hab' hv, mul_le_mul_of_nonneg_left hlow hl]
  · have hsmall : 3 * Real.log a ≤ Real.log b - 1 / 10 := by linarith
    linarith [mul_le_mul_of_nonneg_right hsmall hv, mul_le_mul_of_nonneg_left hthird hl]

end

end Fact373

namespace Fact373

section

variable (val : ∀ n : ℕ, 2 ≤ n →
    V n ≤ n ∧ (n : ℝ) - 4 * Real.log n ≤ V n ∧ (n : ℝ) ≤ 3 * V n)

include val in
theorem agg (n b a : ℕ) (s : List ℕ) (hb : 2 ≤ b) (hbn : b < n)
    (hs : ∀ i ∈ s, 2 ≤ i ∧ i ≤ a) (he : n.factorial = b.factorial * F s)
    (c : ℝ) (hc : 0 ≤ c)
    (bound : ∀ i : ℕ, 2 ≤ i → i ≤ a → Real.log (Nat.factorial i) ≤ c * V i) :
    ((n : ℝ) - b) * Real.log b ≤ c * ((n : ℝ) - b + 4 * Real.log b) := by
  have hprod : ∀ t : List ℕ, (∀ i ∈ t, 2 ≤ i ∧ i ≤ a) →
      F t ≠ 0 ∧ Real.log (F t) ≤ c * ((F t).factorization 2 : ℝ) := by
    intro t ht
    induction t with
    | nil => simp [F]
    | cons i t ih =>
      obtain ⟨hi, hia⟩ := ht i (by simp)
      obtain ⟨ht0, htlog⟩ := ih (fun j hj => ht j (List.mem_cons_of_mem i hj))
      have hi0 := Nat.factorial_ne_zero i
      rw [show F (i :: t) = i.factorial * F t by simp [F]]
      refine ⟨mul_ne_zero hi0 ht0, ?_⟩
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hi0) (by exact_mod_cast ht0),
        Nat.factorization_mul hi0 ht0, Finsupp.add_apply, Nat.cast_add, mul_add]
      exact add_le_add (bound i hi hia) htlog
  obtain ⟨hs0, hslog⟩ := hprod s hs
  have hv : V n = V b + (F s).factorization 2 := by
    unfold V
    rw [he, Nat.factorization_mul (Nat.factorial_ne_zero b) hs0, Finsupp.add_apply]
  have hvn := (val n (hb.trans hbn.le)).1
  rw [hv] at hvn
  have hvreal : (V b : ℝ) + ((F s).factorization 2 : ℝ) ≤ n := by
    exact_mod_cast hvn
  have hmul : (b + 1).ascFactorial (n - b) = F s := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos b)
    rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hbn.le, he]
  have hpow : b ^ (n - b) ≤ F s := by
    rw [← hmul]
    exact (Nat.pow_le_pow_left (Nat.le_succ b) _).trans (Nat.pow_succ_le_ascFactorial _ _)
  have hbpos : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hlog := Real.log_le_log (pow_pos hbpos (n - b))
    (show (b : ℝ) ^ (n - b) ≤ (F s : ℝ) by exact_mod_cast hpow)
  rw [Real.log_pow, Nat.cast_sub hbn.le] at hlog
  refine (hlog.trans hslog).trans (mul_le_mul_of_nonneg_left ?_ hc)
  linarith only [hvreal, (val b hb).2.1]

end

end Fact373

namespace Fact373

theorem smooth (abc : ABC) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, 2 ≤ a →
      (∀ p ∈ (n * (n - 1)).primeFactors, p ≤ a) → Real.log n ≤ 10 * a := by
  obtain ⟨K, hK⟩ := abc 1 one_pos
  let C := max K 1
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C ^ 2))] with n hn hnC
  intro a _ ha
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : n - 1 + 1 = n := by omega
  have hc : (n - 1).Coprime n := by
    have h : (n - 1).Coprime (n - 1 + 1) :=
      Nat.coprime_self_add_right.mpr (by simp [Nat.Coprime])
    rwa [he] at h
  have hp : ({n - 1, 1, n} : Set ℕ).Pairwise Nat.Coprime := by
    simp only [Set.Pairwise, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hne <;>
      first | exact (hne rfl).elim | exact hc | exact hc.symm | simp [Nat.Coprime]
  have hb := hK (n - 1) 1 n (by omega) one_pos (by omega) hp he
  rw [mul_one, mul_comm (n - 1) n, show (1 : ℝ) + 1 = ↑(2 : ℕ) by norm_num,
    Real.rpow_natCast] at hb
  have hr : (n * (n - 1)).primeFactors.prod id ≤ 4 ^ a := by
    refine le_trans (Nat.le_of_dvd (primorial_pos a) ?_) (primorial_le_four_pow a)
    apply Finset.prod_dvd_prod_of_subset _ _ id
    intro p h
    exact mem_filter.mpr ⟨mem_range_succ_iff.mpr (ha p h), Nat.prime_of_mem_primeFactors h⟩
  have hr' : (((n * (n - 1)).primeFactors.prod id : ℕ) : ℝ) ≤ (4 : ℝ) ^ a := by
    exact_mod_cast hr
  have hbound : (n : ℝ) ≤ C * ((4 : ℝ) ^ a) ^ 2 :=
    hb.le.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) hr' 2)
      (by positivity) hC.le)
  have hlog := Real.log_le_log hn' hbound
  have hlogC := Real.log_le_log (pow_pos hC 2) hnC
  rw [Real.log_mul hC.ne' (by positivity), Real.log_pow, Real.log_pow] at hlog
  rw [Real.log_pow] at hlogC
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  norm_num at hlog hlogC
  linarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) a),
    Nat.cast_nonneg (α := ℝ) a]

end Fact373

namespace Fact373

section

variable (val : ∀ n : ℕ, 2 ≤ n →
    V n ≤ n ∧ (n : ℝ) - 4 * Real.log n ≤ V n ∧ (n : ℝ) ≤ 3 * V n)

include val in
theorem tail (n b : ℕ) (s : List ℕ) (hb : 2 ≤ b) (hbn : b + 2 ≤ n)
    (hs : ∀ i ∈ s, 2 ≤ i ∧ i ≤ b) (he : n.factorial = b.factorial * F s) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ b ∧ (∀ i ∈ s, i ≤ a) ∧
      (∀ p ∈ (n * (n - 1)).primeFactors, p ≤ a) ∧
      (a : ℝ) ≤ 3 * ((n : ℝ) - b + 4 * Real.log b) ∧
      a.factorial ∣ F s
    := by
  have hbn' : b ≤ n := by omega
  have hF : F s = n.descFactorial (n - b) := by
    apply Nat.mul_left_cancel (Nat.factorial_pos b)
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le n b)
    rw [Nat.sub_sub_self hbn'] at h
    exact he.symm.trans h.symm
  have hpos : 0 < F s := by
    rw [hF]
    exact Nat.descFactorial_pos.mpr (Nat.sub_le n b)
  have hd : n * (n - 1) ∣ F s := by
    have h := Nat.descFactorial_mul_descFactorial (n := n) (show 2 ≤ n - b by omega)
    rw [hF, ← h, Nat.descFactorial_succ n 1, Nat.descFactorial_one, Nat.mul_comm (n - 1) n]
    exact dvd_mul_left _ _
  have hne : s.toFinset.Nonempty := by
    cases s with
    | nil =>
      have hn : n ∣ 1 := (dvd_mul_right n (n - 1)).trans hd
      have := Nat.le_of_dvd Nat.one_pos hn
      omega
    | cons i t => exact ⟨i, List.mem_toFinset.mpr (by simp)⟩
  let a := s.toFinset.max' hne
  have ha : a ∈ s := List.mem_toFinset.mp (Finset.max'_mem _ hne)
  have hmax : ∀ i ∈ s, i ≤ a := fun i hi =>
    Finset.le_max' _ i (List.mem_toFinset.mpr hi)
  have had : a.factorial ∣ F s :=
    List.dvd_prod (List.mem_map.mpr ⟨a, ha, rfl⟩)
  obtain ⟨ha2, hab⟩ := hs a ha
  refine ⟨a, ha2, hab, hmax, ?_, ?_, ?_⟩
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hbound : ∀ t : List ℕ, p ∣ F t → (∀ i ∈ t, i ≤ a) → p ≤ a := by
      intro t
      induction t with
      | nil =>
        intro h
        exact (hprime.not_dvd_one h).elim
      | cons i t ih =>
        intro h hi
        change p ∣ i.factorial * F t at h
        rcases hprime.dvd_mul.mp h with hpi | hpt
        · exact (hprime.dvd_factorial.mp hpi).trans (hi i (by simp))
        · exact ih hpt (fun j hj => hi j (List.mem_cons_of_mem _ hj))
    exact hbound s ((Nat.dvd_of_mem_primeFactors hp).trans hd) hmax
  · have hV : V b + V a ≤ V n := by
      unfold V
      rw [he, Nat.factorization_mul (Nat.factorial_ne_zero b) hpos.ne', Finsupp.add_apply]
      exact Nat.add_le_add_left
        ((Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero a) hpos.ne').mpr had 2) _
    have hle : (V b : ℝ) + V a ≤ n := by
      exact_mod_cast hV.trans (val n (by omega)).1
    linarith only [hle, (val b hb).2.1, (val a ha2).2.2]
  · exact had

end

end Fact373

namespace Fact373

theorem numeric :
    ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ, 2 ≤ a → a ≤ b → b + 2 ≤ n →
    Real.log n ≤ 10 * a →
    (a : ℝ) ≤ 3 * ((n : ℝ) - b + 4 * Real.log b) →
    Real.log (Nat.factorial a) ≤ (((n : ℝ) - b) / 100000 + 3) * Real.log n + 2 * a →
    ((n : ℝ) - b) * Real.log b ≤ (Real.log b - 1 / 10) * ((n : ℝ) - b + 4 * Real.log b) →
    ((n : ℝ) - b) * Real.log b ≤ 3 * Real.log a * ((n : ℝ) - b + 4 * Real.log b) →
    False := by
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (10 * Real.exp 3000))] with n hn
  intro a b ha hab hbn hna hau hf hs ht'
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hA : 3000 ≤ Real.log a := by
    rw [← Real.log_exp 3000]
    exact Real.log_le_log (Real.exp_pos _) (by linarith only [hn, hna])
  have hB : 3000 ≤ Real.log b :=
    hA.trans (Real.log_le_log ha0 (by exact_mod_cast hab))
  have hB0 : 0 < Real.log b := by linarith only [hB]
  have hk0 : 0 ≤ (n : ℝ) - b := sub_nonneg.mpr (by exact_mod_cast (show b ≤ n by omega))
  have hk : (n : ℝ) - b ≤ 40 * Real.log b ^ 2 := by
    linarith only [hs, hB0]
  have haB : (a : ℝ) ≤ 132 * Real.log b ^ 2 := by
    have hsq := mul_le_mul_of_nonneg_right (show 1 ≤ Real.log b by linarith only [hB]) hB0.le
    linarith only [hsq, hk, hau]
  have hAB : 6 * Real.log a ≤ Real.log b := by
    have hx := Real.log_le_log ha0 haB
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hx
    have hy := Real.log_le_sub_one_of_pos (show 0 < Real.log b / 24 by positivity)
    rw [Real.log_div hB0.ne' (by norm_num)] at hy
    norm_num at hx
    linarith only [hx, hy, hB, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num),
      Real.log_le_sub_one_of_pos (show (0 : ℝ) < 132 by norm_num)]
  have hkA : (n : ℝ) - b ≤ 24 * Real.log a := by
    apply le_of_mul_le_mul_right _ hB0
    linarith only [ht', mul_le_mul_of_nonneg_left hAB hk0]
  have hu := mul_le_mul_of_nonneg_left hna
    (show 0 ≤ ((n : ℝ) - b) / 100000 + 3 by positivity)
  have hl := Stirling.le_log_factorial_stirling (show a ≠ 0 by omega)
  have hp : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith only [Real.pi_gt_three])
  linarith only [hf, hu, hl, hp, hA, ha0, mul_le_mul_of_nonneg_right hkA ha0.le,
    mul_le_mul_of_nonneg_left hA ha0.le]

end Fact373

namespace Fact373

theorem fin (h : ∀ᶠ n : ℕ in atTop, ∀ (b : ℕ) (s : List ℕ), 2 ≤ b → b + 2 ≤ n →
    (∀ i ∈ s, 2 ≤ i ∧ i ≤ b) → n.factorial = b.factorial * F s → False) :
    {x : ℕ × List ℕ | x.1.factorial = F x.2 ∧ x.2.Pairwise (· ≥ ·) ∧
      x.2.headI < (x.1 - 1 : ℕ) ∧ ∀ a ∈ x.2, 1 < a}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have lists (k : ℕ) :
      {s : List ℕ | s.length ≤ k ∧ ∀ i ∈ s, i ≤ N}.Finite := by
    induction k with
    | zero =>
      refine (Set.finite_singleton ([] : List ℕ)).subset ?_
      intro s hs
      exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hs.1)
    | succ k ih =>
      refine ((Set.Finite.image2 List.cons (Set.finite_le_nat N) ih).insert []).subset ?_
      rintro (_ | ⟨i, s⟩) ⟨hl, hi⟩
      · exact Set.mem_insert _ _
      · right
        exact ⟨i, hi i (by simp), s, ⟨Nat.le_of_succ_le_succ hl,
          fun j hj => hi j (List.mem_cons_of_mem _ hj)⟩, rfl⟩
  have len (s : List ℕ) (hs : ∀ i ∈ s, 1 < i) : s.length + 1 ≤ F s := by
    induction s with
    | nil => exact le_rfl
    | cons i s ih =>
      have hi : 2 ≤ i.factorial := (hs i (by simp)).trans_le (Nat.self_le_factorial i)
      have ht := ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))
      change s.length + 1 + 1 ≤ i.factorial * F s
      exact le_trans (by omega : s.length + 1 + 1 ≤ 2 * (s.length + 1)) (Nat.mul_le_mul hi ht)
  refine ((Set.finite_le_nat N).prod (lists N.factorial)).subset ?_
  rintro ⟨n, s⟩ ⟨he, hp, hh, hs⟩
  change n.factorial = F s at he
  change s.headI < n - 1 at hh
  have bounds : n ≤ N ∧ ∀ i ∈ s, i ≤ N := by
    cases s with
    | nil =>
      change n.factorial = 1 at he
      have := Nat.factorial_eq_one.mp he
      omega
    | cons b t =>
      change b < n - 1 at hh
      have hb : 2 ≤ b := hs b (by simp)
      have ht := (List.pairwise_cons.mp hp).1
      have hn : n < N := by
        by_contra! hge
        exact hN n hge b t hb (by omega)
          (fun i hi => ⟨hs i (List.mem_cons_of_mem _ hi), ht i hi⟩) he
      refine ⟨hn.le, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hit
      · omega
      · exact (ht i hit).trans (by omega)
  have hl := len s hs
  rw [← he] at hl
  exact ⟨bounds.1, (Nat.le_succ _).trans (hl.trans (Nat.factorial_le bounds.1)), bounds.2⟩

end Fact373

namespace Fact373




private theorem block_pos (b k : ℕ) : 0 < T b k := by
  unfold T
  apply Finset.prod_pos
  intro i _
  unfold U
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

private theorem block_split (b m k : ℕ) (hm : m ≤ k) :
    T b k = T b m * T (b + m) (k - m) := by
  unfold T
  rw [Nat.add_assoc, Nat.add_sub_of_le hm]
  exact (Finset.prod_Ioc_consecutive U (Nat.le_add_right b m) (Nat.add_le_add_left hm b)).symm

private theorem block_log_bound (b k : ℕ) (hk : 1 ≤ k)
    (hs : (T b 300000 : ℝ) ≤ ((b : ℝ) + 1) ^ (3 : ℕ)) :
    Real.log (T b 300000) ≤ 3 * Real.log (b + k : ℕ) := by
  have hle : (b : ℝ) + 1 ≤ ((b + k : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_left hk b
  calc
    _ ≤ Real.log (((b : ℝ) + 1) ^ (3 : ℕ)) :=
      Real.log_le_log (Nat.cast_pos.mpr (block_pos b 300000)) hs
    _ = 3 * Real.log ((b : ℝ) + 1) := by rw [Real.log_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hle) (by norm_num)

theorem blocks (sb : SmallBlocks) :
    ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k →
      Real.log (T b k) ≤ ((k : ℝ) / 100000 + 3) * Real.log (b + k : ℕ)
    := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 sb
  refine eventually_atTop.2 ⟨B, ?_⟩
  intro b hb k hk
  have hk' : 1 ≤ k := by omega
  clear hk
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    have hfirst := block_log_bound b k hk' (hB b hb)
    by_cases h : k ≤ 300000
    · have hle : T b k ≤ T b 300000 :=
        Nat.le_of_dvd (block_pos b 300000) ⟨_, block_split b k 300000 h⟩
      have hn : 0 ≤ Real.log (b + k : ℕ) := by
        apply Real.log_nonneg
        exact_mod_cast (show 1 ≤ b + k by omega)
      calc
        _ ≤ Real.log (T b 300000) :=
          Real.log_le_log (Nat.cast_pos.mpr (block_pos b k)) (Nat.cast_le.mpr hle)
        _ ≤ 3 * Real.log (b + k : ℕ) := hfirst
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hn
    · have hm : 300000 ≤ k := by omega
      have hrest := ih (k - 300000) (by omega) (b + 300000) (by omega) (by omega)
      rw [Nat.add_assoc, Nat.add_sub_of_le hm, Nat.cast_sub hm] at hrest
      rw [block_split b 300000 k hm, Nat.cast_mul,
        Real.log_mul (Nat.cast_pos.mpr (block_pos b 300000)).ne'
          (Nat.cast_pos.mpr (block_pos (b + 300000) (k - 300000))).ne']
      apply (add_le_add hfirst hrest).trans
      exact le_of_eq (by push_cast; ring)

end Fact373

namespace Fact373




private theorem extra_U_ne_zero (i : ℕ) : U i ≠ 0 := by
  unfold U
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero

private theorem extra_factorization {i p : ℕ} (hi : i ≠ 0) (hp : p.Prime) :
    i.factorization p ≤ (if p ∣ i then 1 else 0) + (U i).factorization p := by
  by_cases hd : p ∣ i
  · rw [ite_eq_left hd]
    by_cases he : 2 ≤ i.factorization p
    · apply le_add_left
      apply (hp.pow_dvd_iff_le_factorization (extra_U_ne_zero i)).mp
      unfold U
      exact Finset.dvd_prod_of_mem (fun q => q ^ i.factorization q)
        (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hi⟩, he⟩)
    · omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

private theorem extra_count {b k a p : ℕ} (hp : p.Prime) (hpa : p ≤ a) :
    ((Ioc b (b + k)).filter (fun i => p ∣ i)).card ≤
      (primorial a * primorial k ^ k).factorization p := by
  have hk0 := pow_ne_zero k (primorial_ne_zero k)
  rw [Nat.factorization_mul (primorial_ne_zero a) hk0, Finsupp.add_apply]
  by_cases hpk : p ≤ k
  · have hcard : (Ioc b (b + k)).card = k := by simp
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [hcard]
    apply le_add_left
    exact (hp.pow_dvd_iff_le_factorization hk0).mp
      (pow_dvd_pow_of_dvd (hp.dvd_primorial_iff.mpr hpk) k)
  · have h1 := (hp.dvd_iff_one_le_factorization (primorial_ne_zero a)).mp
      (hp.dvd_primorial_iff.mpr hpa)
    refine le_trans ?_ (Nat.le_add_right_of_le h1)
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, hdi⟩ := mem_filter.mp hi
    obtain ⟨hj, hdj⟩ := mem_filter.mp hj
    obtain ⟨hbi, hik⟩ := mem_Ioc.mp hi
    obtain ⟨hbj, hjk⟩ := mem_Ioc.mp hj
    rcases lt_trichotomy i j with hij | hij | hij
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) (Nat.dvd_sub hdj hdi)
      omega
    · exact hij
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) (Nat.dvd_sub hdi hdj)
      omega

theorem extra (b k a : ℕ) (ha : a.factorial ∣ ∏ i ∈ Finset.Ioc b (b + k), i) :
    a.factorial ∣ primorial a * primorial k ^ k * T b k := by
  have hi : ∀ i ∈ Ioc b (b + k), i ≠ 0 := by
    intro i h
    exact (lt_of_le_of_lt (Nat.zero_le b) (mem_Ioc.mp h).1).ne'
  have hu : ∀ i ∈ Ioc b (b + k), U i ≠ 0 := fun i _ => extra_U_ne_zero i
  have ht : T b k ≠ 0 := Finset.prod_ne_zero_iff.mpr hu
  have hm := mul_ne_zero (primorial_ne_zero a) (pow_ne_zero k (primorial_ne_zero k))
  apply (Nat.factorization_prime_le_iff_dvd (Nat.factorial_ne_zero a) (mul_ne_zero hm ht)).mp
  intro p hp
  by_cases hd : p ∣ a.factorial
  · have hprod : (∏ i ∈ Ioc b (b + k), i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hi
    refine le_trans ((Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero a) hprod).mpr ha p) ?_
    rw [Nat.factorization_mul hm ht, Finsupp.add_apply, Nat.factorization_prod_apply hi]
    unfold T
    rw [Nat.factorization_prod_apply hu]
    refine le_trans (sum_le_sum fun i h => extra_factorization (hi i h) hp) ?_
    rw [sum_add_distrib, ← Finset.sum_filter, sum_const, smul_eq_mul, mul_one]
    exact Nat.add_le_add_right (extra_count hp (hp.dvd_factorial.mp hd)) _
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

end Fact373

namespace Fact373




theorem smallK :
    ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ, 2 ≤ a → a ≤ b → b + 2 ≤ n →
    (a : ℝ) ≤ 3 * ((n : ℝ) - b + 4 * Real.log b) →
    ((n : ℝ) - b) * Real.log b ≤ (Real.log b - 1 / 10) * ((n : ℝ) - b + 4 * Real.log b) →
    ((n : ℝ) - b) * Real.log b ≤ 3 * Real.log a * ((n : ℝ) - b + 4 * Real.log b) →
    40 * ((n : ℝ) - b)^2 ≤ Real.log n := by
  have hsq (C : ℝ) (hC : 0 < C) : ∀ᶠ x : ℝ in atTop, C * log x ^ 2 ≤ x := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := 2)).bound
      (show 0 < 1 / C by positivity), eventually_ge_atTop (0 : ℝ)] with x hx hx0
    simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (sq_nonneg (log x)), abs_of_nonneg hx0] at hx
    rw [one_div, inv_mul_eq_div] at hx
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp hx
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop := tendsto_log_atTop.comp hn
  filter_upwards [hn.eventually (hsq 80 (by norm_num)),
    hlog.eventually (hsq 256000 (by norm_num)), hlog.eventually_ge_atTop 132,
    hlog.eventually (tendsto_log_atTop.eventually_ge_atTop 1)] with n hn2 hL2 hL hll
  intro a b ha hab hbn ha1 hfirst hsecond
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast ha.trans hab
  have hnb : (b : ℝ) + 2 ≤ n := by exact_mod_cast hbn
  have hb0 : (0 : ℝ) < b := by linarith only [hb2]
  have hn0 : (0 : ℝ) < n := by linarith only [hb2, hnb]
  have hb : 0 < log b := log_pos (by linarith only [hb2])
  have hbL := Real.log_le_log hb0 (show (b : ℝ) ≤ n by linarith only [hnb])
  set L := log (n : ℝ)
  have hk : 0 ≤ (n : ℝ) - b := by linarith only [hnb]
  set k := (n : ℝ) - b with hkdef
  have hk2 : k ≤ 40 * L ^ 2 := by
    linarith only [hfirst, hb, pow_le_pow_left₀ hb.le hbL 2]
  have hn_le : (n : ℝ) ≤ (b : ℝ) ^ 2 := by
    have hhalf : (n : ℝ) ≤ 2 * b := by linarith only [hk2, hn2, hkdef]
    linarith only [hhalf, mul_le_mul_of_nonneg_right hb2 hb0.le]
  have hLb : L ≤ 2 * log b := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hn0 hn_le
  have ha3 : (a : ℝ) ≤ L ^ 3 := by
    have hL0 : 0 ≤ L := by linarith only [hL]
    have hL1 : 1 ≤ L := by linarith only [hL]
    have haL : (a : ℝ) ≤ 132 * L ^ 2 := by
      linarith only [ha1, hk2, hbL, mul_le_mul_of_nonneg_right hL1 hL0]
    linarith only [haL, mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
  have hla : log a ≤ 3 * log L := by
    have ha0 : (0 : ℝ) < a := by linarith only [ha2]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log ha0 ha3
  have hsmall : 3 * log a ≤ log b / 2 := by
    linarith only [hla, hLb, hL2, hll, sq_nonneg (log L - 1)]
  have hk1 : k ≤ 80 * log L := by
    apply le_of_mul_le_mul_right _ hb
    linarith only [hsecond, mul_le_mul_of_nonneg_right hsmall hk,
      mul_le_mul_of_nonneg_right hla hb.le, mul_pos (show 0 < log L by linarith only [hll]) hb]
  linarith only [pow_le_pow_left₀ hk hk1 2, hL2]

end Fact373

namespace Fact373




theorem from367 (h : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let B (r n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => r ≤ n.factorization p), p ^ n.factorization p;
(∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)) ∧
(¬ ∀ k : ℕ, 1 ≤ k →
    (fun n ↦ ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (2 : ℝ))
))) : SmallBlocks := by
  extract_lets b at h
  have hb (m : ℕ) : b 2 m = U m := by
    unfold b U
    apply Finset.prod_congr
    · ext p
      simp only [Finset.mem_filter]
    · intro p _
      rfl
  have main (k : ℕ) (hk : 1 ≤ k) :
      ∀ᶠ a : ℕ in atTop, (T a k : ℝ) ≤ ((a : ℝ) + 1) ^ (3 : ℕ) := by
    obtain ⟨e, he, hp⟩ := h.1 k hk
    have he' : ∀ᶠ n in atTop, e n ≤ 1 := by
      filter_upwards [he.bound zero_lt_one] with n hn
      simp only [Pi.one_apply, norm_one, one_mul, Real.norm_eq_abs] at hn
      exact (le_abs_self _).trans hn
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hp,
      (tendsto_add_atTop_nat 1).eventually he'] with a ha ha'
    have ht : T a k = ∏ m ∈ Ico (a + 1) (a + 1 + k), b 2 m := by
      unfold T
      apply Finset.prod_congr
      · ext m
        simp only [mem_Ioc, mem_Ico]
        omega
      · exact fun m _ => (hb m).symm
    rw [ht]
    refine le_trans ha ?_
    rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · change e (a + 1) ≤ 1 at ha'
      norm_num
      linarith
  exact main 300000 (by decide)

end Fact373

namespace Fact373




theorem combine373 (abc : ABC) (sb : SmallBlocks)
    (valuation : ∀ (n : ℕ) (hn : 2 ≤ n), V n ≤ n ∧ (n : ℝ) - 4 * Real.log n ≤ V n ∧ (n : ℝ) ≤ 3 * V n)
    (sharp : ∀ᶠ b : ℕ in atTop, ∀ a : ℕ, 2 ≤ a → a ≤ b →
            Real.log (Nat.factorial a) ≤ (Real.log b - 1 / 10) * V a)
    (agg : ∀ (n b a : ℕ) (s : List ℕ) (hb : 2 ≤ b) (hbn : b < n)
          (hs : ∀ i ∈ s, 2 ≤ i ∧ i ≤ a) (he : n.factorial = b.factorial * F s)
          (c : ℝ) (hc : 0 ≤ c)
          (bound : ∀ i : ℕ, 2 ≤ i → i ≤ a → Real.log (Nat.factorial i) ≤ c * V i), ((n : ℝ) - b) * Real.log b ≤ c * ((n : ℝ) - b + 4 * Real.log b))
    (smooth : ∀ (abc : ABC), ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, 2 ≤ a →
            (∀ p ∈ (n * (n - 1)).primeFactors, p ≤ a) → Real.log n ≤ 10 * a)
    (tail : ∀ (n b : ℕ) (s : List ℕ) (hb : 2 ≤ b) (hbn : b + 2 ≤ n)
          (hs : ∀ i ∈ s, 2 ≤ i ∧ i ≤ b) (he : n.factorial = b.factorial * F s), ∃ a : ℕ, 2 ≤ a ∧ a ≤ b ∧ (∀ i ∈ s, i ≤ a) ∧
            (∀ p ∈ (n * (n - 1)).primeFactors, p ≤ a) ∧
            (a : ℝ) ≤ 3 * ((n : ℝ) - b + 4 * Real.log b) ∧
            a.factorial ∣ F s)
    (numeric : ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ, 2 ≤ a → a ≤ b → b + 2 ≤ n →
          Real.log n ≤ 10 * a →
          (a : ℝ) ≤ 3 * ((n : ℝ) - b + 4 * Real.log b) →
          Real.log (Nat.factorial a) ≤ (((n : ℝ) - b) / 100000 + 3) * Real.log n + 2 * a →
          ((n : ℝ) - b) * Real.log b ≤ (Real.log b - 1 / 10) * ((n : ℝ) - b + 4 * Real.log b) →
          ((n : ℝ) - b) * Real.log b ≤ 3 * Real.log a * ((n : ℝ) - b + 4 * Real.log b) →
          False)
    (blocks : ∀ (sb : SmallBlocks), ∀ᶠ b : ℕ in atTop, ∀ k : ℕ, 2 ≤ k →
            Real.log (T b k) ≤ ((k : ℝ) / 100000 + 3) * Real.log (b + k : ℕ))
    (extra : ∀ (b k a : ℕ) (ha : a.factorial ∣ ∏ i ∈ Finset.Ioc b (b + k), i), a.factorial ∣ primorial a * primorial k ^ k * T b k)
    (smallK : ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ, 2 ≤ a → a ≤ b → b + 2 ≤ n →
          (a : ℝ) ≤ 3 * ((n : ℝ) - b + 4 * Real.log b) →
          ((n : ℝ) - b) * Real.log b ≤ (Real.log b - 1 / 10) * ((n : ℝ) - b + 4 * Real.log b) →
          ((n : ℝ) - b) * Real.log b ≤ 3 * Real.log a * ((n : ℝ) - b + 4 * Real.log b) →
          40 * ((n : ℝ) - b)^2 ≤ Real.log n)
    : ∀ᶠ n : ℕ in atTop, ∀ (b : ℕ) (s : List ℕ), 2 ≤ b → b + 2 ≤ n →
    (∀ i ∈ s, 2 ≤ i ∧ i ≤ b) → n.factorial = b.factorial * F s → False := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB⟩ := eventually_atTop.1
    (sharp.and ((blocks sb).and (hlog.eventually (eventually_ge_atTop 1))))
  filter_upwards [smooth abc, numeric, smallK,
    hlog.eventually (eventually_ge_atTop (10 * (B : ℝ)))] with n hn hnum hsmall hnB
  intro b s hb hbn hs he
  obtain ⟨a, ha, hab, hsa, hp, hau, hd⟩ := tail n b s hb hbn hs he
  have hlower := hn a ha hp
  have hBa : B ≤ a := by
    have : (B : ℝ) ≤ a := by linarith only [hnB, hlower]
    exact_mod_cast this
  obtain ⟨hsharp, hblocks, hlogb⟩ := hB b (hBa.trans hab)
  have hagg := agg n b a s hb (by omega) (fun i hi => ⟨(hs i hi).1, hsa i hi⟩) he
  have hfirst := hagg (Real.log b - 1 / 10) (by linarith only [hlogb])
    (fun i hi hia => hsharp i hi (hia.trans hab))
  have hloga : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by omega))
  have hsecond := hagg (3 * Real.log a) (by positivity) (by
    intro i hi hia
    have hfac : (i.factorial : ℝ) ≤ (a : ℝ) ^ i := by
      exact_mod_cast (Nat.factorial_le_pow i).trans (Nat.pow_le_pow_left hia i)
    calc
      Real.log i.factorial ≤ Real.log ((a : ℝ) ^ i) :=
        Real.log_le_log (by exact_mod_cast Nat.factorial_pos i) hfac
      _ = (i : ℝ) * Real.log a := Real.log_pow _ _
      _ ≤ 3 * V i * Real.log a := mul_le_mul_of_nonneg_right (valuation i hi).2.2 hloga
      _ = 3 * Real.log a * V i := by ring)
  have hsq := hsmall a b ha hab hbn hau hfirst hsecond
  refine hnum a b ha hab hbn hlower hau ?_ hfirst hsecond
  let k := n - b
  have hk : 2 ≤ k := by omega
  have hnk : b + k = n := by omega
  have hkr : (k : ℝ) = (n : ℝ) - b := Nat.cast_sub (by omega : b ≤ n)
  have hprod : F s = ∏ i ∈ Finset.Ioc b (b + k), i := by
    have hf : F s = (b + 1).ascFactorial k := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos b)
      rw [Nat.factorial_mul_ascFactorial, hnk, he]
    rw [hf, Nat.ascFactorial_eq_prod_range]
    refine Finset.prod_bij (fun i _ => b + 1 + i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Ioc]
      omega
    · intro i _ j _ hij
      omega
    · intro j hj
      rw [Finset.mem_Ioc] at hj
      refine ⟨j - (b + 1), Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      rfl
  rw [hprod] at hd
  have ht : 0 < T b k := by
    unfold T U
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun p hp' => pow_pos ?_ _
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp').1).pos
  have hfac : a.factorial ≤ 4 ^ a * (4 ^ k) ^ k * T b k := by
    have hpos := Nat.mul_pos (Nat.mul_pos (primorial_pos a) (pow_pos (primorial_pos k) k)) ht
    refine (Nat.le_of_dvd hpos (extra b k a hd)).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (primorial_le_four_pow a)
      (Nat.pow_le_pow_left (primorial_le_four_pow k) k))
  have hreal : (a.factorial : ℝ) ≤ (4 : ℝ) ^ a * (4 ^ k) ^ k * T b k := by
    exact_mod_cast hfac
  have hlf := Real.log_le_log (by exact_mod_cast Nat.factorial_pos a) hreal
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlf
  have hfour : Real.log 4 ≤ 3 / 2 := by
    rw [Real.log_four_eq]
    linarith only [Real.log_two_lt_d9]
  have hblock := hblocks k hk
  rw [hnk, hkr] at hblock
  rw [hkr] at hlf
  linarith only [hlf, hblock, hsq, hlower,
    mul_le_mul_of_nonneg_left hfour (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_left hfour (sq_nonneg ((n : ℝ) - b)), Nat.cast_nonneg (α := ℝ) a]

end Fact373


theorem Conjectures.Erdos.P373 : (letI := Classical.propDecidable;
open scoped Nat in
let S : Set (ℕ × List ℕ) :=
  {(n, l) | n ! = (l.map Nat.factorial).prod ∧ l.Pairwise (· ≥ ·)
    ∧ l.headI < (n - 1 : ℕ) ∧ ∀ a ∈ l, 1 < a };
S.Finite) := by
  have abc : Fact373.ABC := Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
  have h367 := Conjectures.Erdos.P367
  exact Fact373.fin (Fact373.combine373 abc (Fact373.from367 h367)
    Fact373.valuation (Fact373.sharp Fact373.valuation) (Fact373.agg Fact373.valuation)
    Fact373.smooth (Fact373.tail Fact373.valuation) Fact373.numeric Fact373.blocks
    Fact373.extra Fact373.smallK)
