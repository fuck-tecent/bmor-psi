import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcDeviationAlmostAllSmallPrime.A

/-!
Skeleton for KcDeviationAlmostAllSmallPrime (GRH is a theorem: LFunction_eq_zero_re from Main).

Route (variance against a fixed-modulus model, Bessel on the circle):
fix eta, choose a prime cutoff z, V = primorial z. For N large put M = 3N,
P = floor (N ^ (1/16)), X = P / (log N)^2, Q = floor ((log N)^5), Delta = (log N)^3 / X.
a(t) = Lambda(t) exp(-t/X) for t in [1, N]; b(m) = W(m/M) log m on primes; the model
bt(m) = W(m/M) (V/phi V) [gcd(m,V) = 1]; W is a smooth bump, 1 on [1/4,3/4], support in [1/5,4/5].
For an exceptional even n in [N+1, 2N+2]:  r(n) = (a*b)(n) is at most X/12 while the model
(a*bt)(n) is at least X/3, so the coefficient of A*D (D the sum of b - bt) is at least X/4.
Bessel then bounds the number of exceptions by the energy of A*D, which is
split into minor arcs (A small), Gallagher arcs (B close to mu/phi times VW) and the model
arcs (bt close to mu/phi times VW when q divides V, totient tail when q does not).
-/

open scoped BigOperators

namespace KcAAS

-- @@ totient

theorem totient_odd_le (n : ℕ) : Odd n → n ≤ Nat.totient n ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd
    rw [Nat.totient_prime_pow hp hk]
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [pow_succ]; exact even_two.mul_left _)
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by have := hp.two_le; omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h1 : 1 ≤ (r + 3) ^ j := Nat.one_le_pow _ _ (by omega)
    have h2 : (r + 3) ≤ (r + 2) ^ 2 := by nlinarith
    calc (r + 3) ^ (j + 1) = (r + 3) ^ j * 1 * (r + 3) := by ring
      _ ≤ (r + 3) ^ j * (r + 3) ^ j * (r + 2) ^ 2 := by
          apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2
      _ = ((r + 3) ^ j * (r + 3 - 1)) ^ 2 := by
          rw [show r + 3 - 1 = r + 2 by omega]; ring
  | zero => intro h; simp
  | one => intro h; simp
  | coprime a b ha hb hab iha ihb =>
    intro hodd
    rw [Nat.totient_mul hab]
    have hoa : Odd a := (Nat.odd_mul.mp hodd).1
    have hob : Odd b := (Nat.odd_mul.mp hodd).2
    calc a * b ≤ Nat.totient a ^ 2 * Nat.totient b ^ 2 := Nat.mul_le_mul (iha hoa) (ihb hob)
      _ = (Nat.totient a * Nat.totient b) ^ 2 := by ring

theorem totient_le_two (q : ℕ) (hq : 1 ≤ q) : q ≤ 2 * Nat.totient q ^ 2 := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := q) (by omega)
  have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.mpr hm).pow_left k
  rw [Nat.totient_mul hcop]
  have hmle := totient_odd_le m hm
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp; omega
  · rw [Nat.totient_prime_pow Nat.prime_two hk]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    calc 2 ^ (j + 1) * m = 2 * (2 ^ j * 1) * m := by ring
      _ ≤ 2 * (2 ^ j * 2 ^ j) * Nat.totient m ^ 2 := by
          apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl h1)) hmle
      _ = 2 * (2 ^ j * (2 - 1) * Nat.totient m) ^ 2 := by ring

theorem totient_dvd_primorial (z q : ℕ) (hq : Squarefree q) (hz : q ≤ z) : q ∣ primorial z := by
  rw [← Nat.prod_primeFactors_of_squarefree hq]
  unfold primorial
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  have hp' := Nat.mem_primeFactors.mp hp
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, hp'.1⟩
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hp'.2.2) hp'.2.1
  omega

theorem totient_rpow_eq (q : ℕ) : (q : ℝ) ^ ((3 : ℝ) / 2) = (q : ℝ) * Real.sqrt q := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' (Nat.cast_nonneg _) (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

theorem totient_term (q : ℕ) (hq : 1 ≤ q) :
    1 / (Nat.totient q : ℝ) ^ 3 ≤ 3 * (1 / (q : ℝ) ^ ((3 : ℝ) / 2)) := by
  rw [totient_rpow_eq]
  have h := totient_le_two q hq
  have h' : (q : ℝ) ≤ 2 * (Nat.totient q : ℝ) ^ 2 := by exact_mod_cast h
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have htpos : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  set s := Real.sqrt (q : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hqpos
  have hss : s ^ 2 = q := Real.sq_sqrt hqpos.le
  set t := (Nat.totient q : ℝ)
  have hst : s ≤ 3 / 2 * t := by nlinarith
  have h3 : (q : ℝ) * s ≤ 3 * t ^ 3 := by
    calc (q : ℝ) * s ≤ 2 * t ^ 2 * (3 / 2 * t) := by
          apply mul_le_mul h' hst hs0.le (by positivity)
      _ = 3 * t ^ 3 := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem totient_sqrt (q : ℕ) (hq : 1 ≤ q) : Real.sqrt ((q : ℝ) / 2) ≤ (Nat.totient q : ℝ) := by
  have h := totient_le_two q hq
  have h' : (q : ℝ) ≤ 2 * (Nat.totient q : ℝ) ^ 2 := by exact_mod_cast h
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, by linarith⟩

theorem tail_small : ∀ ε : ℝ, 0 < ε → ∃ z : ℕ, ∀ Q : ℕ,
    ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ ¬ q ∣ primorial z),
      1 / (Nat.totient q : ℝ) ^ 3 ≤ ε := by
  intro ε hε
  set f : ℕ → ℝ := fun q => 3 * (1 / (q : ℝ) ^ ((3 : ℝ) / 2)) with hf
  have hf0 : ∀ q, 0 ≤ f q := fun q => by
    simp only [hf]; positivity
  have hsum : Summable f :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num)).mul_left 3
  have ht := tendsto_sum_nat_add f
  have hev := (tendsto_order.1 ht).2 ε hε
  obtain ⟨z, hz⟩ := Filter.eventually_atTop.mp hev
  refine ⟨z, fun Q => ?_⟩
  have hz1 := hz (z + 1) (by omega)
  calc ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ ¬ q ∣ primorial z),
        1 / (Nat.totient q : ℝ) ^ 3
      ≤ ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Squarefree q ∧ ¬ q ∣ primorial z), f q := by
        apply Finset.sum_le_sum
        intro q hq
        rw [Finset.mem_filter, Finset.mem_Icc] at hq
        exact totient_term q hq.1.1
    _ ≤ ∑ q ∈ Finset.Ico (z + 1) (Q + 1), f q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          rw [Finset.mem_filter, Finset.mem_Icc] at hq
          rw [Finset.mem_Ico]
          refine ⟨?_, by omega⟩
          by_contra hlt
          exact hq.2.2 (totient_dvd_primorial z q hq.2.1 (by omega))
        · intro i _ _; exact hf0 i
    _ = ∑ k ∈ Finset.range (Q + 1 - (z + 1)), f (k + (z + 1)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        apply Finset.sum_congr rfl
        intro k _
        rw [add_comm]
    _ ≤ ∑' k, f (k + (z + 1)) :=
        Summable.sum_le_tsum _ (fun i _ => hf0 _) ((summable_nat_add_iff (z + 1)).mpr hsum)
    _ ≤ ε := hz1.le

-- @@ lower

instance lower_instNZ (z : ℕ) : NeZero (primorial z) := ⟨(primorial_pos z).ne'⟩

/-- Residues b mod V with b and n - b both units. -/
noncomputable def lower_G (n V : ℕ) [NeZero V] : Finset (ZMod V) := by
  classical
  exact Finset.univ.filter (fun b : ZMod V => IsUnit b ∧ IsUnit ((n : ZMod V) - b))

theorem lower_G_mem {n V : ℕ} [NeZero V] (b : ZMod V) :
    b ∈ lower_G n V ↔ IsUnit b ∧ IsUnit ((n : ZMod V) - b) := by
  unfold lower_G
  simp

theorem lower_G_card_eq (n W W' : ℕ) [NeZero W] [NeZero W'] (h : W = W') :
    (lower_G n W).card = (lower_G n W').card := by
  subst h
  rfl

theorem lower_G_mul (n m k : ℕ) [NeZero m] [NeZero k] (h : Nat.Coprime m k) :
    (lower_G n (m * k)).card = (lower_G n m).card * (lower_G n k).card := by
  rw [← Finset.card_product]
  let e := ZMod.chineseRemainder h
  refine Finset.card_bij' (fun b _ => e b) (fun p _ => e.symm p) ?_ ?_ ?_ ?_
  · intro b hb
    rw [lower_G_mem] at hb
    have h1 : IsUnit (e b) := hb.1.map e
    have h2 : IsUnit (e ((n : ZMod (m*k)) - b)) := hb.2.map e
    rw [map_sub, map_natCast] at h2
    rw [Prod.isUnit_iff] at h1 h2
    simp only [Finset.mem_product, lower_G_mem]
    refine ⟨⟨h1.1, ?_⟩, h1.2, ?_⟩
    · simpa using h2.1
    · simpa using h2.2
  · intro p hp
    simp only [Finset.mem_product, lower_G_mem] at hp
    rw [lower_G_mem]
    have h1 : IsUnit p := Prod.isUnit_iff.mpr ⟨hp.1.1, hp.2.1⟩
    have h2 : IsUnit ((n : ZMod m × ZMod k) - p) :=
      Prod.isUnit_iff.mpr ⟨by simpa using hp.1.2, by simpa using hp.2.2⟩
    refine ⟨h1.map e.symm, ?_⟩
    have h3 := h2.map e.symm
    rwa [map_sub, map_natCast] at h3
  · intro b _
    simp
  · intro p _
    simp

theorem lower_G_prime (n p : ℕ) [NeZero p] (hp : p.Prime) :
    p - 2 ≤ (lower_G n p).card ∧ (p ∣ n → p - 1 ≤ (lower_G n p).card) := by
  classical
  have := Fact.mk hp
  have key : ∀ s : Finset (ZMod p), (0 : ZMod p) ∈ s → (n : ZMod p) ∈ s →
      p - s.card ≤ (lower_G n p).card := by
    intro s h0 hn
    have hsub : sᶜ ⊆ lower_G n p := by
      intro b hb
      rw [Finset.mem_compl] at hb
      rw [lower_G_mem]
      have hb0 : b ≠ 0 := fun h => hb (h ▸ h0)
      have hbn : (n : ZMod p) - b ≠ 0 := by
        intro h
        apply hb
        rw [sub_eq_zero] at h
        rw [← h]
        exact hn
      exact ⟨hb0.isUnit, hbn.isUnit⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_compl, ZMod.card] at this
    exact this
  refine ⟨?_, ?_⟩
  · have h1 := key {0, (n : ZMod p)} (by simp) (by simp)
    have h2 := Finset.card_le_two (a := (0 : ZMod p)) (b := (n : ZMod p))
    omega
  · intro hdvd
    have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hdvd
    have h1 := key {0} (by simp) (by simp [hn0])
    simpa using h1

theorem lower_G_one (n : ℕ) : (lower_G n 1).card = 1 := by
  have h : lower_G n 1 = Finset.univ := by
    ext b
    rw [lower_G_mem]
    simp only [Finset.mem_univ, iff_true]
    exact ⟨isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩
  rw [h, Finset.card_univ, ZMod.card]

theorem lower_primorial_succ (z : ℕ) :
    primorial (z+1) = if (z+1).Prime then primorial z * (z+1) else primorial z := by
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp), mul_comm]
  · rfl

theorem lower_primorial_coprime (z : ℕ) (hp : (z+1).Prime) :
    Nat.Coprime (primorial z) (z+1) := by
  unfold primorial
  apply Nat.Coprime.prod_left
  intro q hq
  rw [Finset.mem_filter, Finset.mem_range] at hq
  exact (Nat.coprime_primes hq.2 hp).mpr (by omega)

theorem lower_G_inv (n : ℕ) (hn : Even n) (j : ℕ) :
    (j+2) * (Nat.totient (primorial (j+2)))^2 ≤
      (lower_G n (primorial (j+2))).card * primorial (j+2) * (j+1) := by
  induction j with
  | zero =>
    have h2 : primorial 2 = 2 := by decide
    have : NeZero 2 := ⟨by norm_num⟩
    rw [lower_G_card_eq n (primorial (0+2)) 2 h2, h2]
    have hg := (lower_G_prime n 2 Nat.prime_two).2 (even_iff_two_dvd.mp hn)
    rw [Nat.totient_two]
    omega
  | succ j ih =>
    by_cases hp : (j+3).Prime
    · have hs : primorial (j+1+2) = primorial (j+2) * (j+3) := by
        rw [show j+1+2 = (j+2)+1 by omega, lower_primorial_succ (j+2)]
        simp [hp]
      have hc := lower_primorial_coprime (j+2) hp
      have : NeZero (j+3) := ⟨by omega⟩
      have : NeZero (primorial (j+2) * (j+3)) := ⟨Nat.mul_ne_zero (primorial_pos _).ne' (by omega)⟩
      rw [lower_G_card_eq n _ _ hs, lower_G_mul n _ _ hc, hs, Nat.totient_mul hc,
        Nat.totient_prime hp]
      obtain ⟨hg, -⟩ := lower_G_prime n (j+3) hp
      set a := (lower_G n (primorial (j+2))).card
      set g := (lower_G n (j+3)).card
      set V := primorial (j+2)
      set f := Nat.totient V
      have hg' : j + 1 ≤ g := by omega
      have e1 : j + 3 - 1 = j + 2 := by omega
      rw [e1]
      have k1 : (j+2) * f^2 * (j+2) * (j+3) ≤ a * V * (j+1) * (j+2) * (j+3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih)
      have k2 : a * V * (j+1) * (j+2) * (j+3) ≤ a * V * g * (j+2) * (j+3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg'))
      calc (j + 1 + 2) * (f * (j + 2)) ^ 2 = (j+2) * f^2 * (j+2) * (j+3) := by ring
        _ ≤ a * V * g * (j+2) * (j+3) := le_trans k1 k2
        _ = a * g * (V * (j + 3)) * (j + 1 + 1) := by ring
    · have hs : primorial (j+1+2) = primorial (j+2) := by
        rw [show j+1+2 = (j+2)+1 by omega, lower_primorial_succ (j+2)]
        simp [hp]
      rw [lower_G_card_eq n _ _ hs, hs]
      set a := (lower_G n (primorial (j+2))).card
      set V := primorial (j+2)
      set f := Nat.totient V
      have k1 : (j+1) * f^2 ≤ (j+1) * (a * V) := by
        calc (j+1) * f^2 ≤ (j+2) * f^2 := Nat.mul_le_mul_right _ (by omega)
          _ ≤ a * V * (j+1) := ih
          _ = (j+1) * (a * V) := by ring
      have k2 : f^2 ≤ a * V := Nat.le_of_mul_le_mul_left k1 (by omega)
      calc (j + 1 + 2) * f ^ 2 = (j+2) * f^2 + f^2 := by ring
        _ ≤ a * V * (j+1) + a * V := Nat.add_le_add ih k2
        _ = a * V * (j + 1 + 1) := by ring

theorem lower_G_count (n z : ℕ) (hn : Even n) :
    (Nat.totient (primorial z) : ℝ)^2 ≤
      ((lower_G n (primorial z)).card : ℝ) * (primorial z : ℝ) := by
  rcases Nat.lt_or_ge z 2 with hz | hz
  · have h1 : primorial z = 1 := by
      interval_cases z <;> decide
    rw [lower_G_card_eq n _ 1 h1, lower_G_one, h1]
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, z = j + 2 := ⟨z - 2, by omega⟩
    have h := lower_G_inv n hn j
    set a := (lower_G n (primorial (j+2))).card
    set V := primorial (j+2)
    set f := Nat.totient V
    have k : f^2 ≤ a * V := by
      have k1 : (j+1) * f^2 ≤ (j+1) * (a * V) := by
        calc (j+1) * f^2 ≤ (j+2) * f^2 := Nat.mul_le_mul_right _ (by omega)
          _ ≤ a * V * (j+1) := h
          _ = (j+1) * (a * V) := by ring
      exact Nat.le_of_mul_le_mul_left k1 (by omega)
    exact_mod_cast k

theorem lower_sum (n V T : ℕ) [NeZero V] (hTn : T ≤ n) (E : ℝ)
    (hC : ∀ a : ℕ, a.Coprime V →
      |∑ k ∈ Finset.range (T + 1) with k % V = a % V, ArithmeticFunction.vonMangoldt k -
        (T : ℝ) / (V.totient : ℝ)| ≤ E) :
    ((lower_G n V).card : ℝ) * ((T : ℝ) / V.totient - E) ≤
      ∑ t ∈ (Finset.Icc 1 T).filter (fun t => Nat.Coprime (n - t) V),
        (ArithmeticFunction.vonMangoldt t : ℝ) := by
  classical
  set s := (Finset.Icc 1 T).filter
    (fun t : ℕ => IsUnit ((t : ZMod V)) ∧ IsUnit ((n : ZMod V) - (t : ZMod V))) with hs
  have step1 : ∑ t ∈ s, (ArithmeticFunction.vonMangoldt t : ℝ) ≤
      ∑ t ∈ (Finset.Icc 1 T).filter (fun t => Nat.Coprime (n - t) V),
        (ArithmeticFunction.vonMangoldt t : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      rw [hs, Finset.mem_filter] at ht
      rw [Finset.mem_filter]
      refine ⟨ht.1, ?_⟩
      have htn : t ≤ n := le_trans (Finset.mem_Icc.mp ht.1).2 hTn
      rw [← ZMod.isUnit_iff_coprime, Nat.cast_sub htn]
      exact ht.2.2
    · intro t _ _
      exact ArithmeticFunction.vonMangoldt_nonneg
  have step2 := Finset.sum_fiberwise_of_maps_to (s := s) (t := lower_G n V)
    (g := fun t : ℕ => (t : ZMod V)) (by
      intro t ht
      rw [hs, Finset.mem_filter] at ht
      rw [lower_G_mem]
      exact ht.2) (fun t => (ArithmeticFunction.vonMangoldt t : ℝ))
  have step3 : ∀ b ∈ lower_G n V, (T : ℝ) / V.totient - E ≤
      ∑ t ∈ s with ((t : ℕ) : ZMod V) = b, (ArithmeticFunction.vonMangoldt t : ℝ) := by
    intro b hb
    have hb' := (lower_G_mem b).mp hb
    have hcop : b.val.Coprime V := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact hb'.1
    have hE := hC b.val hcop
    have heq : ∑ t ∈ s with ((t : ℕ) : ZMod V) = b, (ArithmeticFunction.vonMangoldt t : ℝ) =
        ∑ k ∈ Finset.range (T + 1) with k % V = b.val % V, ArithmeticFunction.vonMangoldt k := by
      apply Finset.sum_subset
      · intro t ht
        rw [Finset.mem_filter, hs, Finset.mem_filter, Finset.mem_Icc] at ht
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
        exact ht.2
      · intro t ht hnot
        rw [Finset.mem_filter, Finset.mem_range] at ht
        have hcast : (t : ZMod V) = b := by
          rw [← ZMod.natCast_zmod_val b, ZMod.natCast_eq_natCast_iff']
          exact ht.2
        rcases Nat.eq_zero_or_pos t with h0 | hpos
        · rw [h0]
          simp
        · exfalso
          apply hnot
          rw [Finset.mem_filter, hs, Finset.mem_filter, Finset.mem_Icc, hcast]
          exact ⟨⟨⟨hpos, by omega⟩, hb'⟩, rfl⟩
    rw [heq]
    have := (abs_le.mp hE).1
    linarith
  have step4 := Finset.sum_le_sum step3
  rw [Finset.sum_const, nsmul_eq_mul, step2] at step4
  exact le_trans step4 step1

theorem lower_tail (K V : ℝ) (hK : 0 ≤ K) (hV : 1 ≤ V) : ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
    Real.exp 1 * ((T : ℝ) + 1) / 3 + K * Real.sqrt T * Real.log (2 * V * T) ^ 2 ≤ T := by
  set K' := 64 * K * (2 * V) ^ (1/4 : ℝ) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set B := 11 * (1 + K') + 1 with hB
  refine ⟨Nat.ceil (B ^ 4), ?_⟩
  intro T hT
  have hT' : B ^ 4 ≤ (T : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hT)
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  have hT1 : (1 : ℝ) ≤ T := by
    have : (1:ℝ) ≤ B ^ 4 := one_le_pow₀ hB1
    linarith
  set u := (T : ℝ) ^ (1/4 : ℝ) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu4 : u ^ 4 = (T : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have huB : B ≤ u := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hu0 (by rw [hu4]; exact hT')
  have hu1 : 1 ≤ u := le_trans hB1 huB
  have hsq : Real.sqrt T = u ^ 2 := by
    rw [← hu4, show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  set y := 2 * V * (T : ℝ) with hy
  have hy1 : 1 ≤ y := by rw [hy]; nlinarith
  have hl0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hl : Real.log y ≤ y ^ (1/8 : ℝ) / (1/8) := Real.log_le_rpow_div (by positivity) (by norm_num)
  have hy8 : (y ^ (1/8 : ℝ)) ^ 2 = (2 * V) ^ (1/4 : ℝ) * u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hy,
      Real.mul_rpow (by positivity) (by positivity), hu]
    norm_num
  have hl2 : Real.log y ^ 2 ≤ 64 * ((2 * V) ^ (1/4 : ℝ) * u) := by
    have := pow_le_pow_left₀ hl0 hl 2
    rw [div_pow, hy8] at this
    have e : (1/8 : ℝ) ^ 2 = 1 / 64 := by norm_num
    rw [e] at this
    linarith [show (2 * V) ^ (1/4 : ℝ) * u / (1/64) = 64 * ((2 * V) ^ (1/4 : ℝ) * u) by ring]
  have hmain : K * Real.sqrt T * Real.log y ^ 2 ≤ K' * u ^ 3 := by
    rw [hsq]
    calc K * u ^ 2 * Real.log y ^ 2 ≤ K * u ^ 2 * (64 * ((2 * V) ^ (1/4 : ℝ) * u)) :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = K' * u ^ 3 := by rw [hK']; ring
  have he : Real.exp 1 ≤ 30 / 11 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have hkey : (1 + K') * u ^ 3 * 11 ≤ u ^ 4 := by
    have : 11 * (1 + K') ≤ u := by linarith
    calc (1 + K') * u ^ 3 * 11 = (11 * (1 + K')) * u ^ 3 := by ring
      _ ≤ u * u ^ 3 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = u ^ 4 := by ring
  have hT0 : 0 ≤ (T : ℝ) + 1 := by positivity
  have h1 : Real.exp 1 * ((T : ℝ) + 1) / 3 ≤ 10 / 11 * ((T : ℝ) + 1) := by
    nlinarith
  linarith

theorem lower_XN_ge (N : ℕ) (hN : 3 ≤ N) : ((N : ℝ) ^ (1/32 : ℝ) - 1) / 4096 ≤ XN N := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  set u := (N : ℝ) ^ (1/32 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow (by linarith) (by norm_num)
  have hu2 : (N : ℝ) ^ (1/16 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlog : Real.log N ≤ (N : ℝ) ^ (1/64 : ℝ) / (1/64) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have hlpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hv : ((N : ℝ) ^ (1/64 : ℝ)) ^ 2 = u := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlog2 : Real.log N ^ 2 ≤ 4096 * u := by
    have := pow_le_pow_left₀ hlpos.le hlog 2
    rw [div_pow, hv] at this
    have e : (1/64 : ℝ) ^ 2 = 1 / 4096 := by norm_num
    rw [e] at this
    linarith [show u / (1/4096) = 4096 * u by ring]
  have hP : u ^ 2 - 1 ≤ (PN N : ℝ) := by
    unfold PN
    rw [← hu2]
    exact (Nat.sub_one_lt_floor _).le
  have hl2pos : 0 < Real.log N ^ 2 := by positivity
  unfold XN
  calc (u - 1) / 4096 ≤ (u ^ 2 - 1) / (4096 * u) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
    _ ≤ (u ^ 2 - 1) / Real.log N ^ 2 :=
        div_le_div_of_nonneg_left (by nlinarith) hl2pos hlog2
    _ ≤ (PN N : ℝ) / Real.log N ^ 2 := div_le_div_of_nonneg_right hP hl2pos.le

theorem lower_XN_tendsto : Filter.Tendsto (fun N : ℕ => XN N) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) ^ (1/32 : ℝ) - 1) / 4096)
      Filter.atTop Filter.atTop := by
    have h0 := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/32)).comp
      tendsto_natCast_atTop_atTop
    have h2 := Filter.tendsto_atTop_add_const_right _ (-1 : ℝ) h0
    have h3 := h2.atTop_div_const (by norm_num : (0:ℝ) < 4096)
    refine h3.congr ?_
    intro N
    simp [sub_eq_add_neg]
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ h1
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN
  exact lower_XN_ge N hN

theorem lower_XN_le (N : ℕ) (hN : 16 ≤ N) : 4 * XN N ≤ N := by
  have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hl2 : 1 ≤ Real.log N ^ 2 := one_le_pow₀ hl
  have hP0 : (0 : ℝ) ≤ PN N := by positivity
  have h1 : XN N ≤ PN N := by
    unfold XN
    exact div_le_self hP0 hl2
  have h2 : (PN N : ℝ) ≤ (N : ℝ) ^ (1/16 : ℝ) := by
    unfold PN
    exact Nat.floor_le (by positivity)
  have h3 : (N : ℝ) ^ (1/16 : ℝ) ≤ (N : ℝ) ^ (1/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h4 : (N : ℝ) ^ (1/2 : ℝ) = Real.sqrt N := (Real.sqrt_eq_rpow _).symm
  have h5 : 4 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have h6 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
  nlinarith

theorem lower_eventually (T0 : ℕ) : ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N →
    T0 + 2 ≤ Nat.floor (XN N) ∧ 4 * Nat.floor (XN N) ≤ N ∧ 16 ≤ N := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp
    (lower_XN_tendsto.eventually_ge_atTop ((T0 : ℝ) + 2))
  refine ⟨max a 16, ?_⟩
  intro N hN
  have hNa : a ≤ N := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hX := ha N hNa
  have hX0 : 0 ≤ XN N := by linarith [show (0:ℝ) ≤ T0 from by positivity]
  refine ⟨?_, ?_, hN16⟩
  · apply Nat.le_floor
    push_cast
    exact hX
  · have h1 := lower_XN_le N hN16
    have h2 : (Nat.floor (XN N) : ℝ) ≤ XN N := Nat.floor_le hX0
    have h3 : ((4 * Nat.floor (XN N) : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h3


theorem main_lower (z : ℕ) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ n ∈ Finset.Icc (N+1) (2*N+2),
    Even n → XN N / 3 ≤ ‖conv (aW (XN N)) (mW bump (3*N) (primorial z)) N (3*N) n‖ := by
  classical
  obtain ⟨C, hC0, hC⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  obtain ⟨-, hb0, -, -, hb1⟩ := bump_props
  have hV1 : (1 : ℝ) ≤ (primorial z : ℝ) := by exact_mod_cast primorial_pos z
  obtain ⟨T0, hT0⟩ := lower_tail (C * (primorial z : ℝ) ^ 2) (primorial z : ℝ) (by positivity) hV1
  obtain ⟨N1, hN1⟩ := lower_eventually T0
  refine ⟨N1, ?_⟩
  intro N hN n hn heven
  obtain ⟨hTa, hTb, hN16⟩ := hN1 N hN
  rw [Finset.mem_Icc] at hn
  set V := primorial z with hVdef
  have hNZ : NeZero V := lower_instNZ z
  set X := XN N with hXdef
  set T := Nat.floor X with hTdef
  have hX0 : 0 ≤ X := by
    by_contra h
    have h := lt_of_not_ge h
    have : T = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega
  have hTX : (T : ℝ) ≤ X := Nat.floor_le hX0
  have hXT : X < T + 1 := Nat.lt_floor_add_one X
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast (by omega : 2 ≤ T)
  have hXpos : 0 < X := by linarith
  set φ := (Nat.totient V : ℝ) with hφdef
  have hφ1 : 1 ≤ φ := by
    have : 0 < Nat.totient V := Nat.totient_pos.mpr (primorial_pos z)
    rw [hφdef]
    exact_mod_cast this
  set aR : ℕ → ℝ := fun t => ArithmeticFunction.vonMangoldt t * Real.exp (-(t : ℝ) / X) with haR
  set dR : ℕ → ℝ := fun m => bump ((m : ℝ) / ((3 * N : ℕ) : ℝ)) * ((V : ℝ) / φ) *
    (if Nat.Coprime m V then 1 else 0) with hdR
  have hre : (conv (aW X) (mW bump (3 * N) V) N (3 * N) n).re =
      ∑ t ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (3 * N),
        (if t + m = n then aR t * dR m else 0) := by
    unfold conv aW mW
    simp only [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : t + m = n
    · rw [if_pos h, if_pos h, ← Complex.ofReal_mul, Complex.ofReal_re]
    · rw [if_neg h, if_neg h]
      simp
  have hnonneg : ∀ t m, 0 ≤ (if t + m = n then aR t * dR m else 0) := by
    intro t m
    split_ifs
    · apply mul_nonneg
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
      · apply mul_nonneg (mul_nonneg (hb0 _) (by positivity))
        split_ifs <;> norm_num
    · exact le_rfl
  set S := (Finset.Icc 1 T).filter (fun t => Nat.Coprime (n - t) V) with hS
  have hsub : S ⊆ Finset.Icc 1 N := by
    intro t ht
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at ht
    rw [Finset.mem_Icc]
    omega
  have hstep : ∑ t ∈ S, Real.exp (-1) * ((V : ℝ) / φ) * (ArithmeticFunction.vonMangoldt t : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (3 * N),
        (if t + m = n then aR t * dR m else 0) := by
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun t _ _ => Finset.sum_nonneg (fun m _ => hnonneg t m)))
    intro t ht
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at ht
    have htn : t ≤ n := by omega
    have hin : ∑ m ∈ Finset.Icc 1 (3 * N), (if t + m = n then aR t * dR m else 0) =
        aR t * dR (n - t) := by
      rw [Finset.sum_congr rfl (g := fun m => if n - t = m then aR t * dR m else 0)
        (by
          intro m _
          by_cases h : t + m = n
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)])]
      rw [Finset.sum_ite_eq, if_pos (by rw [Finset.mem_Icc]; omega)]
    rw [hin]
    have h1 : 3 * N ≤ 4 * (n - t) := by omega
    have h2 : 4 * (n - t) ≤ 9 * N := by omega
    have hNpos : (0 : ℝ) < ((3 * N : ℕ) : ℝ) := by
      have : 0 < 3 * N := by omega
      exact_mod_cast this
    have hbump : bump (((n - t : ℕ) : ℝ) / ((3 * N : ℕ) : ℝ)) = 1 := by
      apply hb1
      rw [Set.mem_Icc, le_div_iff₀ hNpos, div_le_iff₀ hNpos]
      have k1 : ((3 * N : ℕ) : ℝ) ≤ ((4 * (n - t) : ℕ) : ℝ) := by exact_mod_cast h1
      have k2 : ((4 * (n - t) : ℕ) : ℝ) ≤ ((9 * N : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at k1 k2 ⊢
      constructor <;> linarith
    have hexp : Real.exp (-1) ≤ Real.exp (-(t : ℝ) / X) := by
      apply Real.exp_le_exp.mpr
      have : (t : ℝ) ≤ X := le_trans (by exact_mod_cast ht.1.2) hTX
      rw [neg_div, neg_le_neg_iff, div_le_one hXpos]
      exact this
    have hL : 0 ≤ (ArithmeticFunction.vonMangoldt t : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
    have hVφ : 0 ≤ (V : ℝ) / φ := by positivity
    rw [haR, hdR]
    simp only []
    rw [hbump, if_pos ht.2]
    calc Real.exp (-1) * ((V : ℝ) / φ) * (ArithmeticFunction.vonMangoldt t : ℝ)
        = ((ArithmeticFunction.vonMangoldt t : ℝ) * Real.exp (-1)) * ((V : ℝ) / φ) := by ring
      _ ≤ ((ArithmeticFunction.vonMangoldt t : ℝ) * Real.exp (-(t : ℝ) / X)) * ((V : ℝ) / φ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hL) hVφ
      _ = (ArithmeticFunction.vonMangoldt t : ℝ) * Real.exp (-(t : ℝ) / X) *
            (1 * ((V : ℝ) / φ) * 1) := by ring
  set E := C * Real.sqrt T * Real.log (2 * V * T) ^ 2 with hEdef
  have hE0 : 0 ≤ E := by
    have : 0 ≤ Real.log (2 * (V : ℝ) * T) := Real.log_nonneg (by nlinarith)
    positivity
  have hsum := lower_sum n V T (by omega) E (fun a ha => hC V a T (primorial_pos z) ha (by omega))
  set g := ((lower_G n V).card : ℝ) with hgdef
  have hg : φ ^ 2 ≤ g * V := lower_G_count n z heven
  have hgV : g ≤ V := by
    have : (lower_G n V).card ≤ V := by
      have := Finset.card_le_univ (lower_G n V)
      rwa [ZMod.card] at this
    rw [hgdef]
    exact_mod_cast this
  have hg0 : 0 ≤ g := by positivity
  have htail := hT0 T (by omega)
  have htail' : Real.exp 1 * ((T : ℝ) + 1) / 3 + (V : ℝ) ^ 2 * E ≤ T := by
    rw [hEdef]
    have : (V : ℝ) ^ 2 * (C * Real.sqrt T * Real.log (2 * V * T) ^ 2) =
        C * (V : ℝ) ^ 2 * Real.sqrt T * Real.log (2 * V * T) ^ 2 := by ring
    rw [this]
    exact htail
  have hφ0 : 0 < φ := by linarith
  have hR : Real.exp 1 * ((T : ℝ) + 1) / 3 ≤ ((V : ℝ) / φ) * (g * ((T : ℝ) / φ - E)) := by
    have e1 : ((V : ℝ) / φ) * (g * ((T : ℝ) / φ - E)) =
        (g * V) * T / φ ^ 2 - (g * V) * E / φ := by
      field_simp
    have e2 : (T : ℝ) ≤ (g * V) * T / φ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have e3 : (g * V) * E / φ ≤ (V : ℝ) ^ 2 * E := by
      rw [div_le_iff₀ hφ0]
      have k : g * V ≤ (V : ℝ) ^ 2 * φ := by nlinarith
      nlinarith
    linarith
  have hfin : ((T : ℝ) + 1) / 3 ≤ Real.exp (-1) * (((V : ℝ) / φ) * (g * ((T : ℝ) / φ - E))) := by
    have k := mul_le_mul_of_nonneg_left hR (Real.exp_pos (-1)).le
    have k2 : Real.exp (-1) * (Real.exp 1 * ((T : ℝ) + 1) / 3) = ((T : ℝ) + 1) / 3 := by
      rw [Real.exp_neg]
      field_simp
    linarith
  have hchain : Real.exp (-1) * (((V : ℝ) / φ) * (g * ((T : ℝ) / φ - E))) ≤
      ∑ t ∈ S, Real.exp (-1) * ((V : ℝ) / φ) * (ArithmeticFunction.vonMangoldt t : ℝ) := by
    rw [← Finset.mul_sum, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hsum
  have hnorm := Complex.re_le_norm (conv (aW X) (mW bump (3 * N) V) N (3 * N) n)
  rw [hre] at hnorm
  linarith

-- @@ exc

theorem exc_card (P N : ℕ) (hP : 1 ≤ P) (hPN : P ≤ N) :
    ((((Finset.Icc 1 P).filter (fun t => IsPrimePow t ∧ ¬ Nat.Prime t)).card : ℕ) : ℝ) ≤
      Real.sqrt (P : ℝ) * (2 * Real.log (N : ℝ)) := by
  classical
  have hsub : (Finset.Icc 1 P).filter (fun t => IsPrimePow t ∧ ¬ Nat.Prime t) ⊆
      (Finset.Icc 1 (Nat.sqrt P) ×ˢ Finset.Icc 1 (Nat.log 2 P)).image (fun x => x.1 ^ x.2) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    obtain ⟨⟨_, htP⟩, hpp, hnp⟩ := ht
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff t).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      subst this
      exact hnp (by simpa using hp)
    rw [Finset.mem_image]
    refine ⟨(p, k), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨hp.one_lt.le, ?_⟩, ⟨by omega, ?_⟩⟩
    · rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ P := htP
    · apply Nat.le_log_of_pow_le (by norm_num)
      exact le_trans (Nat.pow_le_pow_left hp.two_le k) htP
  have hc := le_trans (Finset.card_le_card hsub) Finset.card_image_le
  rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc] at hc
  simp only [Nat.add_sub_cancel] at hc
  have hc' : ((((Finset.Icc 1 P).filter (fun t => IsPrimePow t ∧ ¬ Nat.Prime t)).card : ℕ) : ℝ)
      ≤ (Nat.sqrt P : ℝ) * (Nat.log 2 P : ℝ) := by exact_mod_cast hc
  have hK : (Nat.log 2 P : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h2 : 2 ^ Nat.log 2 P ≤ N := le_trans (Nat.pow_log_le_self 2 (by omega)) hPN
    have h2r : (2:ℝ) ^ Nat.log 2 P ≤ (N:ℝ) := by exact_mod_cast h2
    have hl := Real.log_le_log (by positivity) h2r
    rw [Real.log_pow] at hl
    have := Real.log_two_gt_d9
    have hL0 : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    nlinarith
  calc _ ≤ (Nat.sqrt P : ℝ) * (Nat.log 2 P : ℝ) := hc'
    _ ≤ Real.sqrt (P : ℝ) * (2 * Real.log (N : ℝ)) :=
      mul_le_mul Real.nat_sqrt_le_real_sqrt hK (by positivity) (Real.sqrt_nonneg _)

theorem exc_term (N n t m : ℕ) (X : ℝ) (hX : 0 < X) (hN : 1 ≤ N)
    (ht1 : 1 ≤ t) (htN : t ≤ N) (hn : n ≤ 3 * N) (htm : t + m = n)
    (hexc : ∀ t ∈ Finset.Icc 1 (PN N), ¬ (Nat.Prime t ∧ Nat.Prime (n - t)))
    (hPX : (PN N : ℝ) = Real.log (N : ℝ) ^ 2 * X) :
    ‖aW X t * bW bump (3*N) m‖ ≤ Real.log (N : ℝ) * Real.log ((3*N : ℕ) : ℝ) *
      ((if t ∈ (Finset.Icc 1 (PN N)).filter (fun t => IsPrimePow t ∧ ¬ Nat.Prime t)
        then 1 else 0) + Real.exp (-(Real.log (N : ℝ)) ^ 2)) := by
  classical
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hL3 : 0 ≤ Real.log ((3*N : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * N))
  have hrhs0 : 0 ≤ Real.log (N : ℝ) * Real.log ((3*N : ℕ) : ℝ) *
      ((if t ∈ (Finset.Icc 1 (PN N)).filter (fun t => IsPrimePow t ∧ ¬ Nat.Prime t)
        then 1 else 0) + Real.exp (-(Real.log (N : ℝ)) ^ 2)) := by
    apply mul_nonneg (mul_nonneg hL0 hL3)
    apply add_nonneg
    · split_ifs <;> norm_num
    · exact (Real.exp_pos _).le
  have hb := bump_props
  rw [norm_mul]
  unfold aW bW
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hΛ : ArithmeticFunction.vonMangoldt t = 0
  · rw [hΛ]; simpa using hrhs0
  by_cases hpm : Nat.Prime m
  swap
  · simp only [hpm, ↓reduceIte]; simpa using hrhs0
  simp only [hpm, ↓reduceIte]
  have hm1 : 1 ≤ m := hpm.one_lt.le
  have hΛ0 := (ArithmeticFunction.vonMangoldt_nonneg (n := t))
  have hΛle : ArithmeticFunction.vonMangoldt t ≤ Real.log (N : ℝ) :=
    le_trans ArithmeticFunction.vonMangoldt_le_log
      (Real.log_le_log (by exact_mod_cast ht1) (by exact_mod_cast htN))
  have hlogm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  have hlogm : Real.log (m : ℝ) ≤ Real.log ((3*N : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast (by omega : m ≤ 3 * N))
  have hw0 := hb.2.1 ((m : ℝ) / ((3*N : ℕ) : ℝ))
  have hw1 := hb.2.2.1 ((m : ℝ) / ((3*N : ℕ) : ℝ))
  have hE := Real.exp_pos (-(t : ℝ) / X)
  have ha : |ArithmeticFunction.vonMangoldt t * Real.exp (-(t : ℝ) / X)| ≤
      Real.log (N : ℝ) * Real.exp (-(t : ℝ) / X) := by
    rw [abs_of_nonneg (mul_nonneg hΛ0 hE.le)]
    exact mul_le_mul_of_nonneg_right hΛle hE.le
  have hbb : |bump ((m : ℝ) / ((3*N : ℕ) : ℝ)) * Real.log (m : ℝ)| ≤ Real.log ((3*N : ℕ) : ℝ) := by
    rw [abs_of_nonneg (mul_nonneg hw0 hlogm0)]
    calc _ ≤ 1 * Real.log (m : ℝ) := mul_le_mul_of_nonneg_right hw1 hlogm0
      _ ≤ _ := by rw [one_mul]; exact hlogm
  have hprod := mul_le_mul ha hbb (abs_nonneg _) (mul_nonneg hL0 hE.le)
  refine le_trans hprod ?_
  rw [show Real.log (N : ℝ) * Real.exp (-(t : ℝ) / X) * Real.log ((3*N : ℕ) : ℝ) =
    Real.log (N : ℝ) * Real.log ((3*N : ℕ) : ℝ) * Real.exp (-(t : ℝ) / X) by ring]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL0 hL3)
  by_cases htP : t ≤ PN N
  · have htS : t ∈ (Finset.Icc 1 (PN N)).filter (fun t => IsPrimePow t ∧ ¬ Nat.Prime t) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨ht1, htP⟩, ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ, ?_⟩
      intro htp
      apply hexc t (Finset.mem_Icc.mpr ⟨ht1, htP⟩)
      refine ⟨htp, ?_⟩
      rw [show n - t = m by omega]
      exact hpm
    simp only [htS, ↓reduceIte]
    have h1 : Real.exp (-(t : ℝ) / X) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by simp) hX.le
    have h2 := Real.exp_pos (-(Real.log (N : ℝ)) ^ 2)
    linarith
  · have hPt : (PN N : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : PN N ≤ t)
    have h1 : Real.exp (-(t : ℝ) / X) ≤ Real.exp (-(Real.log (N : ℝ)) ^ 2) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hX]
      linarith
    have h3 : (0:ℝ) ≤ if t ∈ (Finset.Icc 1 (PN N)).filter (fun t => IsPrimePow t ∧ ¬ Nat.Prime t)
        then 1 else 0 := by split_ifs <;> norm_num
    linarith

theorem exc_real : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 4 ≤ N ∧ 1 ≤ PN N ∧ PN N ≤ N ∧
    Real.log (N : ℝ) * Real.log ((3*N : ℕ) : ℝ) *
      (Real.sqrt (PN N : ℝ) * (2 * Real.log (N : ℝ)) +
        (N : ℝ) * Real.exp (-(Real.log (N : ℝ)) ^ 2)) ≤
      (PN N : ℝ) / Real.log (N : ℝ) ^ 2 / 12 := by
  have ho := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) (by norm_num : (0:ℝ) < 1/32)).bound
    (by norm_num : (0:ℝ) < 1/192)
  have hev := ho.and (Filter.eventually_ge_atTop (Real.exp 8 + 4))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Nat.ceil R, fun N hN => ?_⟩
  have hNR : R ≤ (N : ℝ) := le_trans (Nat.le_ceil R) (by exact_mod_cast hN)
  obtain ⟨h1, h2⟩ := hR (N : ℝ) hNR
  have he8 := Real.exp_pos 8
  have hN4r : (4:ℝ) ≤ (N : ℝ) := by linarith
  have hN4 : 4 ≤ N := by exact_mod_cast hN4r
  have hNpos : (0:ℝ) < (N : ℝ) := by linarith
  set L := Real.log (N : ℝ) with hLdef
  have hL8 : 8 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hNpos]; linarith
  set y := (N : ℝ) ^ (1/32 : ℝ) with hydef
  have hy0 : 0 < y := Real.rpow_pos_of_pos hNpos _
  have hy : 192 * L ^ 5 ≤ y := by
    have hL5 : Real.log (N : ℝ) ^ (5:ℝ) = L ^ 5 := by
      rw [← hLdef]; exact_mod_cast Real.rpow_natCast L 5
    rw [hL5, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg hy0.le] at h1
    linarith
  have hy2 : (N : ℝ) ^ (1/16 : ℝ) = y ^ 2 := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hL5big : (8:ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) hL8 5
  have hybig : 192 * 8 ^ 5 ≤ y := by linarith
  have hPfl : (PN N : ℝ) ≤ y ^ 2 := by
    unfold PN; rw [← hy2]; exact Nat.floor_le (by positivity)
  have hPlow : y ^ 2 / 2 ≤ (PN N : ℝ) := by
    have := Nat.sub_one_lt_floor ((N : ℝ) ^ (1/16 : ℝ))
    unfold PN; rw [← hy2]
    nlinarith
  have hP1r : (1:ℝ) ≤ (PN N : ℝ) := by nlinarith
  have hP1 : 1 ≤ PN N := by exact_mod_cast hP1r
  have hPN : PN N ≤ N := by
    have h16 : (N : ℝ) ^ (1/16 : ℝ) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (1/16 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    have : (PN N : ℝ) ≤ (N : ℝ) := by rw [← hy2] at hPfl; linarith
    exact_mod_cast this
  refine ⟨hN4, hP1, hPN, ?_⟩
  set P := (PN N : ℝ) with hPdef
  have hsq0 := Real.sqrt_nonneg P
  have hsqP : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt (by linarith)
  have hsq : y / 2 ≤ Real.sqrt P := by
    rw [Real.le_sqrt (by positivity) (by linarith)]; nlinarith
  have hA : 96 * L ^ 5 * Real.sqrt P ≤ P := by
    calc 96 * L ^ 5 * Real.sqrt P ≤ Real.sqrt P * Real.sqrt P :=
          mul_le_mul_of_nonneg_right (by linarith) hsq0
      _ = P := hsqP
  have hlog3 : Real.log ((3*N : ℕ) : ℝ) ≤ 2 * L := by
    rw [Nat.cast_mul, Real.log_mul (by norm_num) hNpos.ne']
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    norm_num at this ⊢; linarith
  have hlog30 : 0 ≤ Real.log ((3*N : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * N))
  have hLN : L ≤ (N : ℝ) := by
    have := Real.log_le_sub_one_of_pos hNpos; linarith
  set E := Real.exp (-(L) ^ 2) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hE8 : E * (N : ℝ) ^ 8 ≤ 1 := by
    have hN8 : (N : ℝ) ^ 8 = Real.exp ((8:ℕ) * L) := by
      rw [Real.exp_nat_mul, hLdef, Real.exp_log hNpos]
    rw [hN8, hEdef, ← Real.exp_add, Real.exp_le_one_iff]
    push_cast; nlinarith
  have hE1 : 48 * L ^ 4 * ((N : ℝ) * E) ≤ 1 := by
    have hL4 : L ^ 4 ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hLN 4
    have hN3 : (48:ℝ) ≤ (N : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hN4r 3
      norm_num at this; linarith
    have h5 : 48 * L ^ 4 * ((N : ℝ) * E) ≤ 48 * (N : ℝ) ^ 5 * E := by
      have : 48 * L ^ 4 * ((N : ℝ) * E) = 48 * L ^ 4 * (N : ℝ) * E := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ hE0.le
      nlinarith
    have h6 : 48 * (N : ℝ) ^ 5 * E ≤ 1 := by
      have : 48 * (N : ℝ) ^ 5 * E * (N : ℝ) ^ 3 = 48 * (E * (N : ℝ) ^ 8) := by ring
      have h7 : 48 * (N : ℝ) ^ 5 * E * (N : ℝ) ^ 3 ≤ 1 * (N : ℝ) ^ 3 := by
        rw [this]; nlinarith
      exact le_of_mul_le_mul_right h7 (by positivity)
    linarith
  have hL0 : 0 ≤ L := by linarith
  calc L * Real.log ((3*N : ℕ) : ℝ) * (Real.sqrt P * (2 * L) + (N : ℝ) * E)
      ≤ L * (2 * L) * (Real.sqrt P * (2 * L) + (N : ℝ) * E) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3 hL0)
        positivity
    _ ≤ P / L ^ 2 / 12 := by
        rw [div_div, le_div_iff₀ (by positivity)]
        nlinarith

theorem exc_small : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ n ∈ Finset.Icc (N+1) (2*N+2),
    (∀ t ∈ Finset.Icc 1 (PN N), ¬ (Nat.Prime t ∧ Nat.Prime (n - t))) →
    ‖conv (aW (XN N)) (bW bump (3*N)) N (3*N) n‖ ≤ XN N / 12 := by
  classical
  obtain ⟨N0, hN0⟩ := exc_real
  refine ⟨N0, fun N hN n hn hexc => ?_⟩
  obtain ⟨hN4, hP1, hPN, hreal⟩ := hN0 N hN
  rw [Finset.mem_Icc] at hn
  have hNpos : (0:ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hP1r : (1:ℝ) ≤ (PN N : ℝ) := by exact_mod_cast hP1
  have hX : 0 < XN N := by unfold XN; positivity
  have hPX : (PN N : ℝ) = Real.log (N : ℝ) ^ 2 * XN N := by
    unfold XN; field_simp
  set S := (Finset.Icc 1 (PN N)).filter (fun t => IsPrimePow t ∧ ¬ Nat.Prime t) with hS
  set C := Real.log (N : ℝ) * Real.log ((3*N : ℕ) : ℝ) with hC
  set E := Real.exp (-(Real.log (N : ℝ)) ^ 2) with hE
  have hC0 : 0 ≤ C := mul_nonneg hL.le
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * N)))
  have hE0 : 0 < E := Real.exp_pos _
  have hg0 : ∀ t : ℕ, 0 ≤ C * ((if t ∈ S then 1 else 0) + E) := by
    intro t
    apply mul_nonneg hC0
    apply add_nonneg _ hE0.le
    split_ifs <;> norm_num
  have hinner : ∀ t ∈ Finset.Icc 1 N,
      ∑ m ∈ Finset.Icc 1 (3*N), ‖(if t + m = n then aW (XN N) t * bW bump (3*N) m else 0)‖ ≤
        C * ((if t ∈ S then 1 else 0) + E) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    calc ∑ m ∈ Finset.Icc 1 (3*N), ‖(if t + m = n then aW (XN N) t * bW bump (3*N) m else 0)‖
        ≤ ∑ m ∈ Finset.Icc 1 (3*N), (if m = n - t then C * ((if t ∈ S then 1 else 0) + E) else 0) := by
          apply Finset.sum_le_sum
          intro m _
          by_cases h : t + m = n
          · have hm : m = n - t := by omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true hm)]
            exact exc_term N n t m (XN N) hX (by omega) ht.1 ht.2 (by omega) h hexc hPX
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h), norm_zero]
            exact ite_nonneg (hg0 t) (le_refl _)
      _ = if n - t ∈ Finset.Icc 1 (3*N) then C * ((if t ∈ S then 1 else 0) + E) else 0 :=
          Finset.sum_ite_eq' _ _ _
      _ ≤ C * ((if t ∈ S then 1 else 0) + E) := by
          by_cases h' : n - t ∈ Finset.Icc 1 (3*N)
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h')]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h')]
            exact hg0 t
  have hindic : ∑ t ∈ Finset.Icc 1 N, (if t ∈ S then (1:ℝ) else 0) ≤ (S.card : ℝ) := by
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_card (fun t ht => (Finset.mem_filter.mp ht).2)
  have hcard := exc_card (PN N) N hP1 hPN
  unfold conv
  calc ‖∑ t ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (3*N),
        (if t + m = n then aW (XN N) t * bW bump (3*N) m else 0)‖
      ≤ ∑ t ∈ Finset.Icc 1 N, ‖∑ m ∈ Finset.Icc 1 (3*N),
        (if t + m = n then aW (XN N) t * bW bump (3*N) m else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.Icc 1 N, C * ((if t ∈ S then 1 else 0) + E) := by
        apply Finset.sum_le_sum
        intro t ht
        exact le_trans (norm_sum_le _ _) (hinner t ht)
    _ = C * (∑ t ∈ Finset.Icc 1 N, (if t ∈ S then (1:ℝ) else 0) + (N : ℝ) * E) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
          nsmul_eq_mul]
        simp
    _ ≤ C * (Real.sqrt (PN N : ℝ) * (2 * Real.log (N : ℝ)) + (N : ℝ) * E) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        linarith
    _ ≤ XN N / 12 := by
        rw [hC]; unfold XN; exact hreal

-- @@ arcs

theorem arcs_cont (c : ℕ → ℂ) (L : ℕ) : Continuous (fun α : ℝ => expSum c L α) := by
  unfold expSum eF
  fun_prop

theorem arcs_cont_shift (c : ℕ → ℂ) (L : ℕ) (x : ℝ) :
    Continuous (fun β : ℝ => expSum c L (x + β)) :=
  (arcs_cont c L).comp (continuous_const.add continuous_id)

theorem arcs_P16 (N : ℕ) : ((PN N : ℝ)) ^ 16 ≤ (N : ℝ) := by
  have h0 : (0:ℝ) ≤ (N:ℝ) ^ (1/16 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h1 : (PN N : ℝ) ≤ (N:ℝ) ^ (1/16 : ℝ) := Nat.floor_le h0
  calc (PN N : ℝ) ^ 16 ≤ ((N:ℝ) ^ (1/16 : ℝ)) ^ 16 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 16
    _ = (N : ℝ) := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num

theorem arcs_pow (K : ℝ) (k : ℕ) : ∀ᶠ N : ℕ in Filter.atTop,
    K * (Real.log (N : ℝ)) ^ k ≤ (PN N : ℝ) := by
  have ho := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0:ℝ) < 1/16))
  have hc : (0:ℝ) < 1 / (2 * (|K| + 1)) := by positivity
  have h1 := ho.bound hc
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, (2:ℝ) ≤ x ^ (1/16 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually_ge_atTop 2
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, (1:ℝ) ≤ x := Filter.eventually_ge_atTop 1
  have h4 := (h1.and (h2.and h3))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h4] with N hN
  obtain ⟨hA, hB, hC⟩ := hN
  have hL0 : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg hC
  have hpow : Real.log (N:ℝ) ^ ((k:ℕ):ℝ) = Real.log (N:ℝ) ^ k := Real.rpow_natCast _ _
  rw [hpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hL0 _),
    abs_of_nonneg (show (0:ℝ) ≤ (N:ℝ) ^ (1/16:ℝ) by linarith)] at hA
  have hP := Nat.sub_one_lt_floor ((N:ℝ) ^ (1/16 : ℝ))
  have hK : K * Real.log (N:ℝ) ^ k ≤ (|K| + 1) * Real.log (N:ℝ) ^ k :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (pow_nonneg hL0 _)
  have hK2 : (|K| + 1) * Real.log (N:ℝ) ^ k ≤
      (|K|+1) * (1 / (2 * (|K| + 1)) * (N:ℝ) ^ (1/16:ℝ)) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have hK3 : (|K|+1) * (1 / (2 * (|K| + 1)) * (N:ℝ) ^ (1/16:ℝ)) = (N:ℝ) ^ (1/16:ℝ) / 2 := by
    have : (|K| + 1) ≠ 0 := by positivity
    field_simp
  unfold PN
  linarith

theorem arcs_L1 (N : ℕ) (h : (3:ℝ) ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem arcs_par (N : ℕ) (hN : (3:ℝ) ≤ N) (hP2 : 2 ≤ (PN N : ℝ))
    (hPL : (Real.log (N:ℝ)) ^ 2 ≤ (PN N : ℝ)) :
    1 ≤ Real.log (N:ℝ) ∧ (PN N : ℝ) ≤ N ∧ XN N = (PN N : ℝ) / (Real.log (N:ℝ)) ^ 2 ∧
    DN N = (Real.log (N:ℝ)) ^ 5 / (PN N : ℝ) ∧ 1 ≤ XN N ∧ XN N + 2 ≤ N ∧
    (QN N : ℝ) ≤ (Real.log (N:ℝ)) ^ 5 ∧ 0 ≤ Real.log (XN N + 2) ∧
    Real.log (XN N + 2) ≤ Real.log (N:ℝ) ∧
    Real.log ((3 * N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hL := arcs_L1 N hN
  have hL0 : 0 < Real.log (N:ℝ) := by linarith
  have h16 := arcs_P16 N
  have hPN : (PN N : ℝ) ≤ N := by
    have : (PN N : ℝ) ≤ (PN N : ℝ) ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hX : XN N = (PN N : ℝ) / (Real.log (N:ℝ)) ^ 2 := rfl
  have hXP : XN N ≤ (PN N : ℝ) := by
    rw [hX]; exact div_le_self (by linarith) (one_le_pow₀ hL)
  have hX1 : 1 ≤ XN N := by rw [hX, le_div_iff₀ (by positivity)]; linarith
  have hXN2 : XN N + 2 ≤ N := by
    have : (PN N : ℝ) ^ 2 ≤ (PN N : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  refine ⟨hL, hPN, hX, ?_, hX1, hXN2, ?_, ?_, ?_, ?_⟩
  · unfold DN
    rw [hX]
    have : (PN N : ℝ) ≠ 0 := by positivity
    field_simp
  · unfold QN
    exact Nat.floor_le (by positivity)
  · exact Real.log_nonneg (by linarith)
  · exact Real.log_le_log (by linarith) hXN2
  · rw [show (2:ℝ) * Real.log (N:ℝ) = Real.log ((N:ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
    apply Real.log_le_log (by push_cast; positivity)
    push_cast; nlinarith

theorem arcs_sq (a d x y u E : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ x + y) (hd0 : 0 ≤ d)
    (hd : d ≤ u + E) (_hx : 0 ≤ x) (_hy : 0 ≤ y) (_hu : 0 ≤ u) (_hE : 0 ≤ E) :
    a ^ 2 * d ^ 2 ≤ (2 * x ^ 2 + 2 * y ^ 2) * (2 * u ^ 2 + 2 * E ^ 2) := by
  have h1 : a ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
    nlinarith [sq_nonneg (x - y), mul_le_mul ha ha ha0 (by linarith)]
  have h2 : d ^ 2 ≤ 2 * u ^ 2 + 2 * E ^ 2 := by
    nlinarith [sq_nonneg (u - E), mul_le_mul hd hd hd0 (by linarith)]
  exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)

theorem arcs_vw (M : ℕ) (Δ : ℝ) (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1/2) :
    ∫ β in (-Δ)..Δ, ‖expSum (vW bump M) M β‖ ^ 2 ≤ (M : ℝ) := by
  have hp := parseval_sum (vW bump M) M (-1/2)
  rw [show (-1/2:ℝ) + 1 = 1/2 by norm_num] at hp
  calc ∫ β in (-Δ)..Δ, ‖expSum (vW bump M) M β‖ ^ 2
      ≤ ∫ β in (-1/2:ℝ)..(1/2), ‖expSum (vW bump M) M β‖ ^ 2 := by
        apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) h1
        · exact Filter.Eventually.of_forall (fun β => sq_nonneg _)
        · exact ((arcs_cont _ _).norm.pow 2).intervalIntegrable _ _
    _ = ∑ m ∈ Finset.Icc 1 M, ‖vW bump M m‖ ^ 2 := hp
    _ ≤ ∑ m ∈ Finset.Icc 1 M, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro m _
        have hb := bump_props
        unfold vW
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb.2.1 _)]
        exact pow_le_one₀ (hb.2.1 _) (hb.2.2.1 _)
    _ = M := by simp

theorem arcs_card (q : ℕ) :
    ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  rw [← Nat.filter_coprime_Ico_eq_totient q 1]
  have e : Finset.Icc 1 q = Finset.Ico 1 (1 + q) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [e]
  congr 1
  ext x
  simp only [Finset.mem_filter, Nat.coprime_comm]

theorem arcs_mu2 (q : ℕ) :
    (((ArithmeticFunction.moebius q : ℤ) : ℝ)) ^ 2 = if Squarefree q then 1 else 0 := by
  split_ifs with h
  · have h1 := ArithmeticFunction.abs_moebius_le_one (n := q)
    have h2 : ArithmeticFunction.moebius q ≠ 0 :=
      ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr h
    have h3 : ArithmeticFunction.moebius q = 1 ∨ ArithmeticFunction.moebius q = -1 := by
      rw [abs_le] at h1; omega
    rcases h3 with h3 | h3 <;> rw [h3] <;> norm_num
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; norm_num

theorem arcs_qalg (φ X Y s t N Q E Δ : ℝ) (hφ1 : 1 ≤ φ) (hφQ : φ ≤ Q) (hX0 : 0 ≤ X)
    (hY0 : 0 ≤ Y) (hYX : Y ≤ X) (hN : 0 ≤ N) (_hE : 0 ≤ E) (hΔ : 0 ≤ Δ) (hst : s = t * φ)
    (_ht0 : 0 ≤ t) (ht1 : t * φ ^ 2 ≤ 1) :
    φ * (4 * ((X / φ) ^ 2 + Y ^ 2) * s * (3 * N) + 4 * ((X / φ) ^ 2 + Y ^ 2) * E ^ 2 * (2 * Δ))
      ≤ 12 * X ^ 2 * N * t + (12 * Y ^ 2 * N + 16 * Q * Δ * X ^ 2 * E ^ 2) := by
  have hφne : φ ≠ 0 := by positivity
  have hXφ : X / φ ≤ X := div_le_self hX0 hφ1
  have hXφ0 : 0 ≤ X / φ := by positivity
  have e1 : φ * (4 * ((X / φ) ^ 2 + Y ^ 2) * s * (3 * N) +
      4 * ((X / φ) ^ 2 + Y ^ 2) * E ^ 2 * (2 * Δ)) =
      (12 * X ^ 2 * N * t + 12 * Y ^ 2 * N * (t * φ ^ 2)) +
        φ * (4 * ((X / φ) ^ 2 + Y ^ 2) * E ^ 2 * (2 * Δ)) := by
    rw [hst]; field_simp; ring
  have e2 : 12 * Y ^ 2 * N * (t * φ ^ 2) ≤ 12 * Y ^ 2 * N * 1 :=
    mul_le_mul_of_nonneg_left ht1 (by positivity)
  have e3 : φ * (4 * ((X / φ) ^ 2 + Y ^ 2) * E ^ 2 * (2 * Δ)) ≤
      Q * (4 * (X ^ 2 + X ^ 2) * E ^ 2 * (2 * Δ)) := by
    have f1 : (X / φ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hXφ0 hXφ 2
    have f2 : Y ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hY0 hYX 2
    have f3 : 4 * ((X / φ) ^ 2 + Y ^ 2) * E ^ 2 * (2 * Δ) ≤ 4 * (X ^ 2 + X ^ 2) * E ^ 2 * (2 * Δ) := by
      gcongr
    exact mul_le_mul hφQ f3 (by positivity) (by linarith)
  rw [e1]
  have e4 : Q * (4 * (X ^ 2 + X ^ 2) * E ^ 2 * (2 * Δ)) = 16 * Q * Δ * X ^ 2 * E ^ 2 := by ring
  linarith

theorem arcs_fin (Q L P X Y Δ E N K : ℝ) (hQ0 : 0 ≤ Q) (hQL : Q ≤ L ^ 5) (hL : 1 ≤ L)
    (hP1 : 1 ≤ P) (hPN : P ≤ N) (hX : X = P / L ^ 2) (_hX0 : 0 ≤ X) (_hY0 : 0 ≤ Y)
    (hY5 : Y ^ 5 = X ^ 4) (hΔ0 : 0 ≤ Δ) (hΔL : Δ ≤ L ^ 5) (hE0 : 0 ≤ E)
    (hEN : E * N ≤ K * L ^ 10) (h2 : 24 ^ 5 * L ^ 34 ≤ P) (h3 : 32 * K ^ 2 * L ^ 36 ≤ P) :
    Q * (12 * Y ^ 2 * N + 16 * Q * Δ * X ^ 2 * E ^ 2) ≤ X ^ 2 * N / L := by
  have hL0 : 0 < L := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hNpos : 0 < N := by linarith
  have c0 : 0 ≤ 24 * Q * L := by positivity
  have hc5 : (24 * Q * L) ^ 5 ≤ X ^ 2 := by
    have e1 : 24 * Q * L ≤ 24 * L ^ 6 := by
      calc 24 * Q * L ≤ 24 * L ^ 5 * L := by gcongr
        _ = 24 * L ^ 6 := by ring
    have e2 : (24 * L ^ 6) ^ 5 * L ^ 4 ≤ P ^ 2 := by
      have : P ≤ P ^ 2 := by nlinarith
      calc (24 * L ^ 6) ^ 5 * L ^ 4 = 24 ^ 5 * L ^ 34 := by ring
        _ ≤ P := h2
        _ ≤ P ^ 2 := this
    calc (24 * Q * L) ^ 5 ≤ (24 * L ^ 6) ^ 5 := pow_le_pow_left₀ c0 e1 5
      _ ≤ X ^ 2 := by
        rw [hX, div_pow, ← pow_mul, le_div_iff₀ (by positivity)]
        exact e2
  have hcY : (24 * Q * L) * Y ^ 2 ≤ X ^ 2 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (5:ℕ) ≠ 0)]
    calc ((24 * Q * L) * Y ^ 2) ^ 5 = (24 * Q * L) ^ 5 * (Y ^ 5) ^ 2 := by ring
      _ = (24 * Q * L) ^ 5 * X ^ 8 := by rw [hY5]; ring
      _ ≤ X ^ 2 * X ^ 8 := by gcongr
      _ = (X ^ 2) ^ 5 := by ring
  have hi : Q * (12 * Y ^ 2 * N) ≤ X ^ 2 * N / (2 * L) := by
    rw [le_div_iff₀ (by positivity)]
    calc Q * (12 * Y ^ 2 * N) * (2 * L) = ((24 * Q * L) * Y ^ 2) * N := by ring
      _ ≤ X ^ 2 * N := mul_le_mul_of_nonneg_right hcY hNpos.le
  have hK : 0 ≤ K * L ^ 10 := le_trans (by positivity) hEN
  have e2 : Q ^ 2 ≤ L ^ 10 := by
    calc Q ^ 2 ≤ (L ^ 5) ^ 2 := pow_le_pow_left₀ hQ0 hQL 2
      _ = L ^ 10 := by ring
  have hEN0 : 0 ≤ E * N := by positivity
  have key : 32 * Q ^ 2 * Δ * L * (E * N) ^ 2 ≤ N * N ^ 2 := by
    have f1 : (E * N) ^ 2 ≤ (K * L ^ 10) ^ 2 := pow_le_pow_left₀ hEN0 hEN 2
    have f2 : 32 * Q ^ 2 * Δ * L ≤ 32 * L ^ 10 * L ^ 5 * L := by gcongr
    calc 32 * Q ^ 2 * Δ * L * (E * N) ^ 2
        ≤ (32 * L ^ 10 * L ^ 5 * L) * (K * L ^ 10) ^ 2 :=
          mul_le_mul f2 f1 (by positivity) (by positivity)
      _ = 32 * K ^ 2 * L ^ 36 := by ring
      _ ≤ P := h3
      _ ≤ N := hPN
      _ ≤ N * N ^ 2 := le_mul_of_one_le_right hNpos.le (by nlinarith)
  have key2 : 32 * Q ^ 2 * Δ * L * E ^ 2 ≤ N := by
    have : 32 * Q ^ 2 * Δ * L * E ^ 2 * N ^ 2 ≤ N * N ^ 2 := by
      calc 32 * Q ^ 2 * Δ * L * E ^ 2 * N ^ 2 = 32 * Q ^ 2 * Δ * L * (E * N) ^ 2 := by ring
        _ ≤ _ := key
    exact le_of_mul_le_mul_right this (by positivity)
  have hii : Q * (16 * Q * Δ * X ^ 2 * E ^ 2) ≤ X ^ 2 * N / (2 * L) := by
    rw [le_div_iff₀ (by positivity)]
    calc Q * (16 * Q * Δ * X ^ 2 * E ^ 2) * (2 * L)
        = (32 * Q ^ 2 * Δ * L * E ^ 2) * X ^ 2 := by ring
      _ ≤ N * X ^ 2 := mul_le_mul_of_nonneg_right key2 (by positivity)
      _ = X ^ 2 * N := by ring
  have hsum : X ^ 2 * N / (2 * L) + X ^ 2 * N / (2 * L) = X ^ 2 * N / L := by
    field_simp; ring
  rw [mul_add]; linarith


theorem arcs_gallagher : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∑ q ∈ Finset.Icc 1 (QN N), ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      ∫ β in (-(DN N))..(DN N), ‖expSum (aW (XN N)) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 *
        ‖expSum (bW bump (3*N)) (3*N) ((a : ℝ) / (q : ℝ) + β) -
          (muPhi q : ℂ) * expSum (vW bump (3*N)) (3*N) β‖ ^ 2 ≤
      (XN N) ^ 2 * (N : ℝ) / Real.log (N : ℝ) := by
  obtain ⟨C, hC, hsup⟩ := A_sup
  obtain ⟨Cg, hCg, Ng, hg⟩ := gallagher_arc
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
    ((arcs_pow (12 * C ^ 2 * Cg) 20).and ((arcs_pow 2 10).and ((arcs_pow 1 20).and
      ((arcs_pow 1 2).and ((arcs_pow 2 0).and (Filter.eventually_ge_atTop (Ng + 3)))))))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hN0 N hN
  have hN3 : (3:ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  simp only [one_mul, pow_zero, mul_one] at h3 h4 h5
  obtain ⟨hL, hPN, hX, hD, hX1, hXN2, hQ, hlx0, hlx, hl3⟩ := arcs_par N hN3 h5 h4
  set L := Real.log (N:ℝ) with hLd
  set P := (PN N : ℝ) with hPd
  set X := XN N with hXd
  set Δ := DN N with hDd
  set S := C * X * Real.log (X + 2) with hSd
  have hS0 : 0 ≤ S := by positivity
  have hP1 : (1:ℝ) ≤ P := by linarith
  have hΔ0 : 0 ≤ Δ := by rw [hD]; positivity
  have hq : ∀ q ∈ Finset.Icc 1 (QN N),
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ β in (-Δ)..Δ, ‖expSum (aW X) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 *
          ‖expSum (bW bump (3*N)) (3*N) ((a : ℝ) / (q : ℝ) + β) -
            (muPhi q : ℂ) * expSum (vW bump (3*N)) (3*N) β‖ ^ 2 ≤
        S ^ 2 * (Cg * (QN N : ℝ) * Δ * ((3 * N : ℕ) : ℝ) * (Real.log ((3 * N : ℕ) : ℝ)) ^ 2) := by
    intro q hqm
    have hqI := Finset.mem_Icc.mp hqm
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hqI.1
    have hqQ : (q:ℝ) ≤ L ^ 5 := le_trans (by exact_mod_cast hqI.2) hQ
    have hstep : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ β in (-Δ)..Δ, ‖expSum (aW X) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 *
          ‖expSum (bW bump (3*N)) (3*N) ((a : ℝ) / (q : ℝ) + β) -
            (muPhi q : ℂ) * expSum (vW bump (3*N)) (3*N) β‖ ^ 2 ≤
        S ^ 2 * ∫ β in (-Δ)..Δ, ‖expSum (bW bump (3*N)) (3*N) ((a : ℝ) / (q : ℝ) + β) -
            (muPhi q : ℂ) * expSum (vW bump (3*N)) (3*N) β‖ ^ 2 := by
      intro a _
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by linarith)
      · exact (((arcs_cont_shift _ _ _).norm.pow 2).mul
          (((arcs_cont_shift _ _ _).sub (continuous_const.mul (arcs_cont _ _))).norm.pow 2)).intervalIntegrable _ _
      · exact (continuous_const.mul
          (((arcs_cont_shift _ _ _).sub (continuous_const.mul (arcs_cont _ _))).norm.pow 2)).intervalIntegrable _ _
      · intro β _
        have hA := hsup X hX1 N ((a : ℝ) / (q : ℝ) + β)
        have hA2 : ‖expSum (aW X) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤ S ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hA 2
        exact mul_le_mul_of_nonneg_right hA2 (by positivity)
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hq4 : q ^ 4 ≤ 3 * N := by
      have : (q:ℝ) ^ 4 ≤ (3 * N : ℝ) := by
        calc (q:ℝ) ^ 4 ≤ (L ^ 5) ^ 4 := pow_le_pow_left₀ (by linarith) hqQ 4
          _ = L ^ 20 := by ring
          _ ≤ P := h3
          _ ≤ 3 * N := by linarith
      exact_mod_cast this
    have hM : 1 / ((3 * N : ℕ) : ℝ) ≤ Δ := by
      rw [hD]; push_cast
      calc 1 / (3 * (N:ℝ)) ≤ 1 / P := one_div_le_one_div_of_le (by linarith) (by linarith)
        _ ≤ L ^ 5 / P := div_le_div_of_nonneg_right (one_le_pow₀ hL) (by linarith)
    have hq2 : Δ ≤ 1 / (2 * (q:ℝ)) := by
      rw [hD, div_le_div_iff₀ (by positivity) (by positivity)]
      have e1 : L ^ 5 * (2 * (q:ℝ)) ≤ L ^ 5 * (2 * L ^ 5) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e2 : L ^ 5 * (2 * L ^ 5) = 2 * L ^ 10 := by ring
      linarith
    refine le_trans (hg (3 * N) q Δ (by omega) hqI.1 hq4 hM hq2) ?_
    have hqQ' : (q:ℝ) ≤ (QN N : ℝ) := by exact_mod_cast hqI.2
    have hl0 : 0 ≤ Real.log ((3 * N : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
    have hMM : (0:ℝ) ≤ ((3 * N : ℕ) : ℝ) := by positivity
    gcongr
  refine le_trans (Finset.sum_le_sum hq) ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show QN N + 1 - 1 = QN N by omega]
  have hQ0 : (0:ℝ) ≤ (QN N : ℝ) := by positivity
  have hS : S ≤ C * X * L := by
    rw [hSd]; exact mul_le_mul_of_nonneg_left hlx (by positivity)
  have hl0 : 0 ≤ Real.log ((3 * N : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
  have hL0 : 0 < L := by linarith
  calc (QN N : ℝ) * (S ^ 2 * (Cg * (QN N : ℝ) * Δ * ((3 * N : ℕ) : ℝ) *
        (Real.log ((3 * N : ℕ) : ℝ)) ^ 2))
      ≤ L ^ 5 * ((C * X * L) ^ 2 * (Cg * L ^ 5 * Δ * ((3 * N : ℕ) : ℝ) * (2 * L) ^ 2)) := by
        gcongr
    _ = (12 * C ^ 2 * Cg * L ^ 20 / P) * (X ^ 2 * (N : ℝ) / L) := by
        rw [hD]; push_cast
        have : P ≠ 0 := by positivity
        field_simp
        ring
    _ ≤ 1 * (X ^ 2 * (N : ℝ) / L) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_one (by positivity)]; exact h1
    _ = X ^ 2 * (N : ℝ) / L := one_mul _

theorem arcs_model (z : ℕ) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∑ q ∈ Finset.Icc 1 (QN N), ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      ∫ β in (-(DN N))..(DN N), ‖expSum (aW (XN N)) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 *
        ‖(muPhi q : ℂ) * expSum (vW bump (3*N)) (3*N) β -
          expSum (mW bump (3*N) (primorial z)) (3*N) ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      12 * (XN N) ^ 2 * (N : ℝ) *
        (∑ q ∈ (Finset.Icc 1 (QN N)).filter (fun q => Squarefree q ∧ ¬ q ∣ primorial z),
          1 / (Nat.totient q : ℝ) ^ 3) +
      (XN N) ^ 2 * (N : ℝ) / Real.log (N : ℝ) := by
  obtain ⟨Cd, hCd, hdec⟩ := vw_decay
  obtain ⟨Nm, hmaj⟩ := A_major
  have hV1 : (1:ℝ) ≤ ((primorial z : ℕ) : ℝ) := by exact_mod_cast primorial_pos z
  have hVsq : Squarefree (primorial z) := squarefree_primorial z
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
    ((arcs_pow (2 * ((primorial z : ℕ) : ℝ)) 10).and ((arcs_pow (24 ^ 5) 34).and
      ((arcs_pow (32 * (Cd * ((primorial z : ℕ) : ℝ) ^ 5) ^ 2) 36).and
      ((arcs_pow 1 2).and ((arcs_pow 2 0).and (Filter.eventually_ge_atTop (Nm + 3)))))))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hN0 N hN
  have hN3 : (3:ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  simp only [one_mul, pow_zero, mul_one] at h4 h5
  obtain ⟨hL, hPN, hX, hD, hX1, hXN2, hQ, hlx0, hlx, hl3⟩ := arcs_par N hN3 h5 h4
  have hdM := hdec (3 * N) (by omega)
  set V := primorial z with hVd
  set L := Real.log (N:ℝ) with hLd
  set P := (PN N : ℝ) with hPd
  set X := XN N with hXd
  set Δ := DN N with hDd
  set Y := X ^ (4/5 : ℝ) with hYd
  set E := Cd * ((QN N : ℕ) : ℝ) ^ 2 * (V:ℝ) ^ 5 / ((3 * N : ℕ) : ℝ) with hEd
  have hP1 : (1:ℝ) ≤ P := by linarith
  have hPne : P ≠ 0 := by positivity
  have hL0 : 0 < L := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hΔ0 : 0 ≤ Δ := by rw [hD]; positivity
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hX0 _
  have hYX : Y ≤ X := by
    calc Y ≤ X ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = X := Real.rpow_one X
  have hE0 : 0 ≤ E := by positivity
  have hQ0 : (0:ℝ) ≤ (QN N : ℝ) := by positivity
  have hL5 : 1 ≤ L ^ 5 := one_le_pow₀ hL
  have hL510 : L ^ 5 ≤ L ^ 10 := pow_le_pow_right₀ hL (by norm_num)
  have hVL : L ^ 10 ≤ (V:ℝ) * L ^ 10 := le_mul_of_one_le_left (by positivity) hV1
  have hQVΔ : 2 * (QN N : ℝ) * (V:ℝ) * Δ ≤ 1 := by
    rw [hD]
    calc 2 * (QN N : ℝ) * (V:ℝ) * (L ^ 5 / P) ≤ 2 * L ^ 5 * (V:ℝ) * (L ^ 5 / P) := by gcongr
      _ = (2 * (V:ℝ) * L ^ 10) / P := by field_simp
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  have hΔh : Δ ≤ 1 / 2 := by
    rw [hD, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hq : ∀ q ∈ Finset.Icc 1 (QN N),
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ β in (-Δ)..Δ, ‖expSum (aW X) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 *
          ‖(muPhi q : ℂ) * expSum (vW bump (3*N)) (3*N) β -
            expSum (mW bump (3*N) V) (3*N) ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
        12 * X ^ 2 * (N:ℝ) *
          (if Squarefree q ∧ ¬ q ∣ V then 1 / (Nat.totient q : ℝ) ^ 3 else 0) +
        (12 * Y ^ 2 * (N:ℝ) + 16 * (QN N : ℝ) * Δ * X ^ 2 * E ^ 2) := by
    intro q hqm
    have hqI := Finset.mem_Icc.mp hqm
    have hmu : muPhi q ^ 2 = (if Squarefree q then 1 else 0) / (Nat.totient q : ℝ) ^ 2 := by
      unfold muPhi; rw [div_pow, arcs_mu2]
    have hφ1 : (1:ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqI.1
    have hφQ : (Nat.totient q : ℝ) ≤ (QN N : ℝ) := by
      exact_mod_cast le_trans (Nat.totient_le q) hqI.2
    set φ := (Nat.totient q : ℝ) with hφd
    have hφne : φ ≠ 0 := by positivity
    set s : ℝ := if q ∣ V then 0 else (muPhi q) ^ 2 with hsd
    set t : ℝ := if Squarefree q ∧ ¬ q ∣ V then 1 / φ ^ 3 else 0 with htd
    have hst : s = t * φ := by
      rw [hsd, htd]
      by_cases hqV : q ∣ V
      · simp [hqV]
      · by_cases hsq : Squarefree q
        · simp only [hqV, hsq, ite_false, ite_true, not_false_eq_true, and_self, hmu]
          field_simp
        · simp only [hqV, hsq, ite_false, false_and, hmu]
          simp
    have ht0 : 0 ≤ t := by rw [htd]; split_ifs <;> positivity
    have ht1 : t * φ ^ 2 ≤ 1 := by
      rw [htd]
      split_ifs
      · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        exact pow_le_pow_right₀ hφ1 (by norm_num)
      · simp
    have hs0 : 0 ≤ s := by rw [hst]; positivity
    have hint : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ∫ β in (-Δ)..Δ, ‖expSum (aW X) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 *
          ‖(muPhi q : ℂ) * expSum (vW bump (3*N)) (3*N) β -
            expSum (mW bump (3*N) V) (3*N) ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
        4 * ((X / φ) ^ 2 + Y ^ 2) * s * ((3 * N : ℕ) : ℝ) +
          4 * ((X / φ) ^ 2 + Y ^ 2) * E ^ 2 * (2 * Δ) := by
      intro a ha
      obtain ⟨ha1, hcop⟩ := Finset.mem_filter.mp ha
      have hpt : ∀ β ∈ Set.Icc (-Δ) Δ,
          ‖expSum (aW X) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 *
            ‖(muPhi q : ℂ) * expSum (vW bump (3*N)) (3*N) β -
              expSum (mW bump (3*N) V) (3*N) ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
          4 * ((X / φ) ^ 2 + Y ^ 2) * s * ‖expSum (vW bump (3*N)) (3*N) β‖ ^ 2 +
            4 * ((X / φ) ^ 2 + Y ^ 2) * E ^ 2 := by
        intro β hβ
        have hβa : |β| ≤ Δ := abs_le.mpr ⟨hβ.1, hβ.2⟩
        have hA := hmaj N (by omega) q hqm a ha1 hcop β hβa
        have hβQ : 2 * (QN N : ℝ) * (V:ℝ) * |β| ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_left hβa (by positivity)) hQVΔ
        have hm := model_arc Cd (3 * N) V (QN N) q a β (by omega) hdM hVsq hqm ha1 hcop hβQ
        set w := expSum (vW bump (3*N)) (3*N) β with hwd
        set B := expSum (mW bump (3*N) V) (3*N) ((a : ℝ) / (q : ℝ) + β) with hBd
        set u := (if q ∣ V then 0 else |muPhi q|) * ‖w‖ with hud
        have hu0 : 0 ≤ u := by rw [hud]; split_ifs <;> positivity
        have hu2 : u ^ 2 = s * ‖w‖ ^ 2 := by
          rw [hud, hsd]; split_ifs <;> simp [mul_pow, sq_abs]
        have hDn : ‖(muPhi q : ℂ) * w - B‖ ≤ u + E := by
          by_cases hqV : q ∣ V
          · simp only [hqV, ite_true] at hm
            rw [hud]
            simp only [hqV, ite_true, zero_mul, zero_add]
            rw [norm_sub_rev]
            exact hm
          · simp only [hqV, ite_false, zero_mul, sub_zero] at hm
            rw [hud]
            simp only [hqV, ite_false]
            calc ‖(muPhi q : ℂ) * w - B‖ ≤ ‖(muPhi q : ℂ) * w‖ + ‖B‖ := norm_sub_le _ _
              _ = |muPhi q| * ‖w‖ + ‖B‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ |muPhi q| * ‖w‖ + E := by linarith
        have hk := arcs_sq _ _ (X / φ) Y u E (norm_nonneg _) hA (norm_nonneg _) hDn
          (by positivity) hY0 hu0 hE0
        calc _ ≤ (2 * (X / φ) ^ 2 + 2 * Y ^ 2) * (2 * u ^ 2 + 2 * E ^ 2) := hk
          _ = _ := by rw [hu2]; ring
      have hc1 : Continuous (fun β : ℝ => ‖expSum (vW bump (3*N)) (3*N) β‖ ^ 2) :=
        (arcs_cont _ _).norm.pow 2
      calc _ ≤ ∫ β in (-Δ)..Δ, (4 * ((X / φ) ^ 2 + Y ^ 2) * s *
              ‖expSum (vW bump (3*N)) (3*N) β‖ ^ 2 + 4 * ((X / φ) ^ 2 + Y ^ 2) * E ^ 2) := by
            apply intervalIntegral.integral_mono_on (by linarith)
            · exact (((arcs_cont_shift _ _ _).norm.pow 2).mul
                (((continuous_const.mul (arcs_cont _ _)).sub
                  (arcs_cont_shift _ _ _)).norm.pow 2)).intervalIntegrable _ _
            · exact ((continuous_const.mul hc1).add continuous_const).intervalIntegrable _ _
            · exact hpt
        _ = 4 * ((X / φ) ^ 2 + Y ^ 2) * s *
              (∫ β in (-Δ)..Δ, ‖expSum (vW bump (3*N)) (3*N) β‖ ^ 2) +
              4 * ((X / φ) ^ 2 + Y ^ 2) * E ^ 2 * (2 * Δ) := by
            have hI := intervalIntegral.integral_add
              (f := fun β => 4 * ((X / φ) ^ 2 + Y ^ 2) * s * ‖expSum (vW bump (3*N)) (3*N) β‖ ^ 2)
              (g := fun _ => 4 * ((X / φ) ^ 2 + Y ^ 2) * E ^ 2) (μ := MeasureTheory.volume)
              (a := -Δ) (b := Δ)
              ((continuous_const.mul hc1).intervalIntegrable _ _) intervalIntegrable_const
            rw [hI, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
            ring
        _ ≤ _ := by
            gcongr
            exact arcs_vw (3 * N) Δ hΔ0 hΔh
    refine le_trans (Finset.sum_le_sum hint) ?_
    rw [Finset.sum_const, arcs_card q, nsmul_eq_mul]
    rw [← hφd]
    push_cast
    exact arcs_qalg φ X Y s t (N:ℝ) (QN N : ℝ) E Δ hφ1 hφQ hX0 hY0 hYX (by positivity) hE0 hΔ0
      hst ht0 ht1
  refine le_trans (Finset.sum_le_sum hq) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
    Nat.card_Icc, nsmul_eq_mul, show QN N + 1 - 1 = QN N by omega]
  have hY5 : Y ^ 5 = X ^ 4 := by
    rw [hYd, ← Real.rpow_mul_natCast hX0]; norm_num
  have hEN : E * (N:ℝ) ≤ (Cd * (V:ℝ) ^ 5) * L ^ 10 := by
    have e1 : E * (N:ℝ) = Cd * (QN N : ℝ) ^ 2 * (V:ℝ) ^ 5 / 3 := by
      rw [hEd]; push_cast; field_simp
    rw [e1]
    have e2 : (QN N : ℝ) ^ 2 ≤ L ^ 10 := by
      calc (QN N : ℝ) ^ 2 ≤ (L ^ 5) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
        _ = L ^ 10 := by ring
    have e3 : Cd * (QN N : ℝ) ^ 2 * (V:ℝ) ^ 5 ≤ Cd * L ^ 10 * (V:ℝ) ^ 5 := by gcongr
    have e4 : 0 ≤ Cd * (QN N : ℝ) ^ 2 * (V:ℝ) ^ 5 := by positivity
    nlinarith
  have hΔL : Δ ≤ L ^ 5 := by rw [hD]; exact div_le_self (by positivity) hP1
  have := arcs_fin (QN N : ℝ) L P X Y Δ E (N:ℝ) (Cd * (V:ℝ) ^ 5) hQ0 hQ hL hP1 hPN hX hX0 hY0
    hY5 hΔ0 hΔL hE0 hEN h2 h3
  linarith

-- @@ energy

theorem energy_cont (c : ℕ → ℂ) (L : ℕ) : Continuous (expSum c L) := by
  unfold expSum eF
  fun_prop

theorem energy_dsub (W : ℝ → ℝ) (M V : ℕ) (α : ℝ) :
    expSum (dW W M V) M α = expSum (bW W M) M α - expSum (mW W M V) M α := by
  unfold expSum dW
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

theorem energy_sq_sub (x y z : ℂ) : ‖x - z‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
  have h1 : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub x y z
  have h0 : 0 ≤ ‖x - z‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖x - y‖ - ‖y - z‖)]

theorem energy_log (L : ℝ) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → L ≤ Real.log (N : ℝ) := by
  refine ⟨Nat.ceil (Real.exp L), ?_⟩
  intro N hN
  have h1 : Real.exp L ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have h2 := Real.log_le_log (Real.exp_pos L) h1
  rwa [Real.log_exp] at h2

theorem energy_QD : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    0 < XN N ∧ 0 < DN N ∧ 2 * (QN N : ℝ) * DN N ≤ 1 := by
  have hlo := isLittleO_log_rpow_rpow_atTop (10 : ℝ) (by norm_num : (0:ℝ) < 1/16)
  have hb := hlo.bound (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp hb
  refine ⟨max (Nat.ceil x0) 65536, ?_⟩
  intro N hN
  have hN1 : Nat.ceil x0 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 65536 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (65536 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNx : x0 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN1)
  have hb2 := hx0 (N : ℝ) hNx
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hr : 0 < (N : ℝ) ^ (1/16 : ℝ) := Real.rpow_pos_of_pos hNpos _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), Real.norm_of_nonneg hr.le] at hb2
  have h10 : Real.log (N : ℝ) ^ (10 : ℝ) = Real.log (N : ℝ) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  rw [h10] at hb2
  have hr2 : (2 : ℝ) ≤ (N : ℝ) ^ (1/16 : ℝ) := by
    have h65 : (65536 : ℝ) ^ (1/16 : ℝ) = 2 := by
      rw [show (65536 : ℝ) = 2 ^ (16 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h65]
    exact Real.rpow_le_rpow (by norm_num) hNr (by norm_num)
  have hP : (N : ℝ) ^ (1/16 : ℝ) - 1 ≤ (PN N : ℝ) := by
    unfold PN
    have := Nat.lt_floor_add_one ((N : ℝ) ^ (1/16 : ℝ))
    linarith
  have hPpos : (0 : ℝ) < PN N := by linarith
  have hX : 0 < XN N := by unfold XN; positivity
  have hD : 0 < DN N := by unfold DN; positivity
  refine ⟨hX, hD, ?_⟩
  have hQ : (QN N : ℝ) ≤ Real.log (N : ℝ) ^ 5 := by
    unfold QN; exact Nat.floor_le (by positivity)
  have hDe : DN N = Real.log (N : ℝ) ^ 5 / (PN N : ℝ) := by
    unfold DN XN
    field_simp
  rw [hDe]
  have hQ0 : (0 : ℝ) ≤ QN N := Nat.cast_nonneg _
  rw [mul_div_assoc', div_le_one hPpos]
  have h5 : (0 : ℝ) ≤ Real.log (N : ℝ) ^ 5 := by positivity
  calc 2 * (QN N : ℝ) * Real.log (N : ℝ) ^ 5 ≤ 2 * Real.log (N : ℝ) ^ 5 * Real.log (N : ℝ) ^ 5 := by
        gcongr
    _ = 2 * Real.log (N : ℝ) ^ 10 := by ring
    _ ≤ (PN N : ℝ) := by linarith

theorem energy_dW_le (M V m : ℕ) (hV : 1 ≤ V) (hm : m ∈ Finset.Icc 1 M) :
    ‖dW bump M V m‖ ≤ Real.log (M : ℝ) + (V : ℝ) := by
  obtain ⟨_, hb0, hb1, _, _⟩ := bump_props
  have hm' := Finset.mem_Icc.mp hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'.1
  have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm'.2
  unfold dW
  refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
  · unfold bW
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
    have hlM : Real.log (m : ℝ) ≤ Real.log (M : ℝ) := Real.log_le_log (by linarith) hmM
    have hi0 : 0 ≤ (if Nat.Prime m then Real.log (m : ℝ) else 0) := by
      split_ifs <;> simp [hlog]
    have hi1 : (if Nat.Prime m then Real.log (m : ℝ) else 0) ≤ Real.log (M : ℝ) := by
      split_ifs <;> linarith
    rw [abs_of_nonneg (mul_nonneg (hb0 _) hi0)]
    calc bump ((m : ℝ) / (M : ℝ)) * (if Nat.Prime m then Real.log (m : ℝ) else 0)
        ≤ 1 * Real.log (M : ℝ) := mul_le_mul (hb1 _) hi1 hi0 zero_le_one
      _ = Real.log (M : ℝ) := one_mul _
  · unfold mW
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hphi : (1 : ℝ) ≤ (Nat.totient V : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg _
    have hq : (V : ℝ) / (Nat.totient V : ℝ) ≤ V := div_le_self hV0 hphi
    have hq0 : 0 ≤ (V : ℝ) / (Nat.totient V : ℝ) := by positivity
    have hi0 : (0 : ℝ) ≤ (if Nat.Coprime m V then 1 else 0) := by split_ifs <;> norm_num
    have hi1 : (if Nat.Coprime m V then 1 else 0 : ℝ) ≤ 1 := by split_ifs <;> norm_num
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hb0 _) hq0) hi0)]
    calc bump ((m : ℝ) / (M : ℝ)) * ((V : ℝ) / (Nat.totient V : ℝ)) *
          (if Nat.Coprime m V then 1 else 0)
        ≤ 1 * (V : ℝ) * 1 := by
          apply mul_le_mul (mul_le_mul (hb1 _) hq hq0 zero_le_one) hi1 hi0 (by positivity)
      _ = V := by ring


theorem energy_arc (X : ℝ) (N M V q : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) (a : ℕ) :
    ∫ β in (-Δ)..Δ, ‖expSum (aW X) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 *
      ‖expSum (dW bump M V) M ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
    2 * (∫ β in (-Δ)..Δ, ‖expSum (aW X) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 *
        ‖expSum (bW bump M) M ((a : ℝ) / (q : ℝ) + β) -
          (muPhi q : ℂ) * expSum (vW bump M) M β‖ ^ 2) +
    2 * (∫ β in (-Δ)..Δ, ‖expSum (aW X) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 *
        ‖(muPhi q : ℂ) * expSum (vW bump M) M β -
          expSum (mW bump M V) M ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) := by
  have hs : Continuous (fun β : ℝ => (a : ℝ) / (q : ℝ) + β) := continuous_const.add continuous_id
  have cA := (energy_cont (aW X) N).comp hs
  have cD := (energy_cont (dW bump M V) M).comp hs
  have cB := (energy_cont (bW bump M) M).comp hs
  have cMo := (energy_cont (mW bump M V) M).comp hs
  have cV := energy_cont (vW bump M) M
  have i1 : IntervalIntegrable (fun β : ℝ => ‖expSum (aW X) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 *
        ‖expSum (bW bump M) M ((a : ℝ) / (q : ℝ) + β) -
          (muPhi q : ℂ) * expSum (vW bump M) M β‖ ^ 2) MeasureTheory.volume (-Δ) Δ := by
    apply Continuous.intervalIntegrable
    exact (cA.norm.pow 2).mul ((cB.sub (continuous_const.mul cV)).norm.pow 2)
  have i2 : IntervalIntegrable (fun β : ℝ => ‖expSum (aW X) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 *
        ‖(muPhi q : ℂ) * expSum (vW bump M) M β -
          expSum (mW bump M V) M ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) MeasureTheory.volume (-Δ) Δ := by
    apply Continuous.intervalIntegrable
    exact (cA.norm.pow 2).mul (((continuous_const.mul cV).sub cMo).norm.pow 2)
  have i0 : IntervalIntegrable (fun β : ℝ => ‖expSum (aW X) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 *
      ‖expSum (dW bump M V) M ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) MeasureTheory.volume (-Δ) Δ := by
    apply Continuous.intervalIntegrable
    exact (cA.norm.pow 2).mul (cD.norm.pow 2)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i1.const_mul 2) (i2.const_mul 2)]
  apply intervalIntegral.integral_mono_on (by linarith) i0 ((i1.const_mul 2).add (i2.const_mul 2))
  intro β _
  rw [energy_dsub]
  have h := energy_sq_sub (expSum (bW bump M) M ((a : ℝ) / (q : ℝ) + β))
    ((muPhi q : ℂ) * expSum (vW bump M) M β) (expSum (mW bump M V) M ((a : ℝ) / (q : ℝ) + β))
  have h0 : 0 ≤ ‖expSum (aW X) N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h h0]

/-- The energy bound from the arc split with the intended parenthesization
B * (integral of g) + arcs. -/
theorem energy_core
    (hS : ∀ (f g : ℝ → ℝ), Continuous f → Continuous g → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      ∀ (Q : ℕ) (Δ B : ℝ), 0 < Δ → 2 * (Q : ℝ) * Δ ≤ 1 → 0 ≤ B →
      (∀ α ∈ Set.Icc Δ (1 + Δ), (∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ Finset.Icc 1 q,
        Nat.Coprime a q → Δ ≤ |α - (a : ℝ) / (q : ℝ)|) → f α ≤ B) →
      ∫ α in Δ..(1 + Δ), f α * g α ≤ B * (∫ α in Δ..(1 + Δ), g α) +
        ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ∫ β in (-Δ)..Δ, f ((a : ℝ) / (q : ℝ) + β) * g ((a : ℝ) / (q : ℝ) + β))
    (η : ℝ) (hη : 0 < η) : ∃ z N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∫ α in (DN N)..(1 + DN N), ‖expSum (aW (XN N)) N α‖ ^ 2 *
      ‖expSum (dW bump (3*N) (primorial z)) (3*N) α‖ ^ 2 ≤ η * (XN N) ^ 2 * (N : ℝ) := by
  obtain ⟨z, hz⟩ := tail_small (η / 100) (by positivity)
  obtain ⟨N1, h1⟩ := A_minor
  obtain ⟨N2, h2⟩ := arcs_gallagher
  obtain ⟨N3, h3⟩ := arcs_model z
  obtain ⟨N4, h4⟩ := energy_QD
  obtain ⟨N5, h5⟩ := energy_log (1 + (primorial z : ℝ) + 54 / η + 16 / η)
  refine ⟨z, max (max (max N1 N2) (max N3 N4)) (max N5 3), ?_⟩
  intro N hN
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN1, hN2⟩, ⟨hN3, hN4⟩⟩, ⟨hN5, hN6⟩⟩ := hN
  obtain ⟨hX, hD, hQD⟩ := h4 N hN4
  have hL := h5 N hN5
  have hG := h2 N hN2
  have hM := h3 N hN3
  have hT := hz (QN N)
  have hV1 : 1 ≤ primorial z := primorial_pos z
  have hVr : (0 : ℝ) ≤ (primorial z : ℝ) := Nat.cast_nonneg _
  have hηi1 : 0 ≤ 54 / η := by positivity
  have hηi2 : 0 ≤ 16 / η := by positivity
  set L := Real.log (N : ℝ) with hLdef
  set X := XN N with hXdef
  set V := primorial z with hVdef
  have hL1 : 1 ≤ L := by linarith
  have hLV : (V : ℝ) ≤ L := by linarith
  have hL54 : 54 / η ≤ L := by linarith
  have hL16 : 16 / η ≤ L := by linarith
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN6
  -- the split
  have hsplit := hS (fun α => ‖expSum (aW X) N α‖ ^ 2)
    (fun α => ‖expSum (dW bump (3*N) V) (3*N) α‖ ^ 2)
    ((energy_cont _ _).norm.pow 2) ((energy_cont _ _).norm.pow 2)
    (fun _ => by positivity) (fun _ => by positivity) (QN N) (DN N) ((X / L ^ 2) ^ 2) hD hQD
    (by positivity) (by
      intro α hα hmin
      have := h1 N hN1 α hα hmin
      exact pow_le_pow_left₀ (norm_nonneg _) this 2)
  refine le_trans hsplit ?_
  -- the g integral
  have hg : ∫ α in (DN N)..(1 + DN N), ‖expSum (dW bump (3*N) V) (3*N) α‖ ^ 2 ≤
      27 * (N : ℝ) * L ^ 2 := by
    rw [add_comm 1 (DN N), parseval_sum]
    have hlog3 : Real.log ((3 * N : ℕ) : ℝ) ≤ 2 * L := by
      have : ((3 * N : ℕ) : ℝ) ≤ (N : ℝ) * (N : ℝ) := by push_cast; nlinarith
      calc Real.log ((3 * N : ℕ) : ℝ) ≤ Real.log ((N : ℝ) * (N : ℝ)) :=
            Real.log_le_log (by push_cast; linarith) this
        _ = 2 * L := by rw [Real.log_mul (by linarith) (by linarith)]; ring
    have hterm : ∀ m ∈ Finset.Icc 1 (3 * N), ‖dW bump (3*N) V m‖ ^ 2 ≤ 9 * L ^ 2 := by
      intro m hm
      have := energy_dW_le (3 * N) V m hV1 hm
      have h0 : 0 ≤ ‖dW bump (3*N) V m‖ := norm_nonneg _
      nlinarith
    calc ∑ m ∈ Finset.Icc 1 (3 * N), ‖dW bump (3*N) V m‖ ^ 2
        ≤ ∑ m ∈ Finset.Icc 1 (3 * N), 9 * L ^ 2 := Finset.sum_le_sum hterm
      _ = 27 * (N : ℝ) * L ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  -- the arcs
  have harcs := Finset.sum_le_sum (fun q (_ : q ∈ Finset.Icc 1 (QN N)) =>
    Finset.sum_le_sum (fun a (_ : a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) =>
      energy_arc X N (3*N) V q (DN N) hD a))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at harcs
  -- arithmetic
  have hK : 0 ≤ X ^ 2 * (N : ℝ) := by positivity
  have hLpos : 0 < L := by linarith
  have hB : (X / L ^ 2) ^ 2 * ∫ α in (DN N)..(1 + DN N),
      ‖expSum (dW bump (3*N) V) (3*N) α‖ ^ 2 ≤ η / 2 * (X ^ 2 * (N : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left hg (by positivity)) ?_
    have e : (X / L ^ 2) ^ 2 * (27 * (N : ℝ) * L ^ 2) = 27 / L ^ 2 * (X ^ 2 * (N : ℝ)) := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hK
    rw [div_le_iff₀ (by positivity)]
    have : 54 ≤ η * L := by rwa [div_le_iff₀ hη, mul_comm] at hL54
    nlinarith
  have hinvL : X ^ 2 * (N : ℝ) / L ≤ η / 16 * (X ^ 2 * (N : ℝ)) := by
    rw [div_le_iff₀ hLpos]
    have : 16 ≤ η * L := by rwa [div_le_iff₀ hη, mul_comm] at hL16
    nlinarith
  have htail : 12 * X ^ 2 * (N : ℝ) *
      (∑ q ∈ (Finset.Icc 1 (QN N)).filter (fun q => Squarefree q ∧ ¬ q ∣ V),
        1 / (Nat.totient q : ℝ) ^ 3) ≤ 12 * X ^ 2 * (N : ℝ) * (η / 100) :=
    mul_le_mul_of_nonneg_left hT (by positivity)
  have hA := le_trans harcs (add_le_add (mul_le_mul_of_nonneg_left hG (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 2)))
  have hηK : 0 ≤ η * (X ^ 2 * (N : ℝ)) := by positivity
  have e : η * X ^ 2 * (N : ℝ) = η * (X ^ 2 * (N : ℝ)) := by ring
  rw [e]
  refine le_trans (add_le_add hB hA) ?_
  linarith

theorem energy (η : ℝ) (hη : 0 < η) : ∃ z N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∫ α in (DN N)..(1 + DN N), ‖expSum (aW (XN N)) N α‖ ^ 2 *
      ‖expSum (dW bump (3*N) (primorial z)) (3*N) α‖ ^ 2 ≤ η * (XN N) ^ 2 * (N : ℝ) := by
  exact energy_core (fun f g hf hg hf0 hg0 Q Δ B hΔ hQΔ hB hmin =>
    arc_split f g hf hg hf0 hg0 Q Δ B hΔ hQΔ hB hmin) η hη

-- @@ final

theorem final_conv_sub (a b c : ℕ → ℂ) (L M n : ℕ) :
    conv a (fun m => b m - c m) L M n = conv a b L M n - conv a c L M n := by
  unfold conv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  split_ifs <;> ring

theorem final_XN_pos (N : ℕ) (hN : 2 ≤ N) : 0 < XN N := by
  unfold XN PN
  have hN1 : (1:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hl : 0 < Real.log (N:ℝ) := Real.log_pos hN1
  have h1 : (1:ℝ) ≤ (N:ℝ) ^ (1/16 : ℝ) := Real.one_le_rpow hN1.le (by norm_num)
  have h2 : 1 ≤ Nat.floor ((N : ℝ) ^ (1/16 : ℝ)) := Nat.le_floor (by simpa using h1)
  have h3 : (0:ℝ) < (Nat.floor ((N : ℝ) ^ (1/16 : ℝ)) : ℝ) := by exact_mod_cast h2
  positivity

theorem core_count (η : ℝ) (hη : 0 < η) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ((excSet N).card : ℝ) ≤ η * (N : ℝ) := by
  classical
  obtain ⟨z, Ne, hE⟩ := energy (η/16) (by positivity)
  obtain ⟨Nl, hL⟩ := main_lower z
  obtain ⟨Nx, hX⟩ := exc_small
  refine ⟨max (max Ne Nl) (max Nx 2), ?_⟩
  intro N hN
  have hNe : Ne ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNl : Nl ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNx : Nx ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hXp := final_XN_pos N hN2
  have hpt : ∀ n ∈ excSet N, XN N / 4 ≤
      ‖conv (aW (XN N)) (dW bump (3*N) (primorial z)) N (3*N) n‖ := by
    intro n hn
    unfold excSet at hn
    simp only [Finset.mem_filter] at hn
    obtain ⟨hnI, hnE, hnB⟩ := hn
    have e1 := hL N hNl n hnI hnE
    have e2 := hX N hNx n hnI hnB
    have hd : conv (aW (XN N)) (dW bump (3*N) (primorial z)) N (3*N) n =
        conv (aW (XN N)) (bW bump (3*N)) N (3*N) n -
          conv (aW (XN N)) (mW bump (3*N) (primorial z)) N (3*N) n :=
      final_conv_sub _ _ _ N (3*N) n
    rw [hd]
    have e3 := norm_sub_norm_le (conv (aW (XN N)) (mW bump (3*N) (primorial z)) N (3*N) n)
      (conv (aW (XN N)) (bW bump (3*N)) N (3*N) n)
    rw [norm_sub_rev] at e3
    linarith
  have hsum : ((excSet N).card : ℝ) * (XN N / 4) ^ 2 ≤
      ∑ n ∈ excSet N, ‖conv (aW (XN N)) (dW bump (3*N) (primorial z)) N (3*N) n‖ ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun n hn => ?_)
    exact pow_le_pow_left₀ (by positivity) (hpt n hn) 2
  have hP := parseval_conv (aW (XN N)) (dW bump (3*N) (primorial z)) N (3*N) (excSet N) (DN N)
  have hE' := hE N hNe
  rw [add_comm (DN N) 1] at hP
  have hfin : ((excSet N).card : ℝ) * (XN N) ^ 2 ≤ (η * (N : ℝ)) * (XN N) ^ 2 := by
    nlinarith
  exact le_of_mul_le_mul_right hfin (by positivity)

theorem window_of_core : ∀ θ' : ℝ, 1/15 < θ' → θ' ≤ 1/2 → ∀ η : ℝ, 0 < η → ∃ N0 : ℝ,
    ∀ N : ℝ, N0 ≤ N →
      (((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧
        ∀ t ∈ Finset.Icc 1 (Nat.floor (N ^ θ')), ¬ (Nat.Prime t ∧ Nat.Prime (n - t)))).card : ℝ)
        ≤ η * N := by
  classical
  intro θ' hθ1 hθ2 η hη
  obtain ⟨N0, hN0⟩ := core_count η hη
  refine ⟨max (N0 : ℝ) 1, ?_⟩
  intro N hN
  have hN1 : (1:ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < N := by linarith
  have hKN0 : N0 ≤ Nat.floor N := Nat.le_floor (le_trans (le_max_left _ _) hN)
  have hKle : ((Nat.floor N : ℕ) : ℝ) ≤ N := Nat.floor_le hNpos.le
  have hNlt : N < ((Nat.floor N : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one N
  have h2N : Nat.floor (2 * N) < 2 * Nat.floor N + 2 := by
    rw [Nat.floor_lt (by linarith)]
    push_cast
    linarith
  have hPN : PN (Nat.floor N) ≤ Nat.floor (N ^ θ') := by
    unfold PN
    apply Nat.floor_le_floor
    calc ((Nat.floor N : ℕ) : ℝ) ^ (1/16 : ℝ) ≤ N ^ (1/16 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hKle (by norm_num)
      _ ≤ N ^ θ' := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsub : ((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧
        ∀ t ∈ Finset.Icc 1 (Nat.floor (N ^ θ')), ¬ (Nat.Prime t ∧ Nat.Prime (n - t)))) ⊆
      excSet (Nat.floor N) := by
    intro n hn
    unfold excSet
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    obtain ⟨⟨hn1, hn2⟩, hnE, hnB⟩ := hn
    refine ⟨⟨hn1, by omega⟩, hnE, ?_⟩
    intro t ht
    apply hnB t
    exact ⟨ht.1, le_trans ht.2 hPN⟩
  have hc := Finset.card_le_card hsub
  have hc' : (((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧
        ∀ t ∈ Finset.Icc 1 (Nat.floor (N ^ θ')), ¬ (Nat.Prime t ∧ Nat.Prime (n - t)))).card : ℝ)
        ≤ ((excSet (Nat.floor N)).card : ℝ) := by exact_mod_cast hc
  have hk := hN0 (Nat.floor N) hKN0
  have hk2 : η * ((Nat.floor N : ℕ) : ℝ) ≤ η * N := mul_le_mul_of_nonneg_left hKle hη.le
  linarith

end KcAAS

theorem Conjectures.Goldbach.KcDeviationAlmostAllSmallPrime : (by
  classical
  exact
    ∀ θ : ℝ, 1/15 < θ → ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → (((Finset.Icc 4 (Nat.floor X)).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ (p : ℝ) ≤ (n : ℝ) ^ θ)).card : ℝ) ≤ ε * X) :=
  KcAAS.task_of_window KcAAS.window_of_core
