import Mathlib
import Conjectures.Goldbach.Linnik1943Watson1951SevenCubesWaring.PrimeIntervals
import Conjectures.Goldbach.Linnik1943Watson1951SevenCubesWaring.CubeIdentity

namespace SevenCubesWaring

open Filter

/-
We use the symmetric construction in Ramaré, Acta Arithmetica 118 (2005),
375–382, Sections 2 and 3. The auxiliary primes are of size K = N^(1/120).
Their product squared determines the modulus for the prime of size K^36.
-/

private theorem prime_batch {K T : ℝ} (hK : 2000 ≤ K) (hKT : T ≤ K)
    (hprime : ∀ x ≥ T, ∀ q a : ℕ, 0 < q → a.Coprime q →
      (q : ℝ) ≤ x ^ (1 / 4 : ℝ) →
      ∃ p : ℕ, p.Prime ∧ Nat.ModEq q p a ∧ x < (p : ℝ) ∧
        (p : ℝ) ≤ (1 + 1 / 200000) * x) :
    ∃ S : Finset ℕ, S.card = 123 ∧
      ∀ p ∈ S, p.Prime ∧ Nat.ModEq 6 p 5 ∧ K < (p : ℝ) ∧
        (p : ℝ) ≤ (101 / 100) * K := by
  classical
  have hKpos : 0 < K := by linarith
  let X (i : Fin 123) : ℝ := (1 + (i.val : ℝ) / 100000) * K
  have hX (i : Fin 123) : K ≤ X i := by
    dsimp [X]
    nlinarith [mul_nonneg (show 0 ≤ (i.val : ℝ) by positivity) hKpos.le]
  have hex (i : Fin 123) :
      ∃ p : ℕ, p.Prime ∧ Nat.ModEq 6 p 5 ∧ X i < (p : ℝ) ∧
        (p : ℝ) ≤ (1 + 1 / 200000) * X i := by
    refine hprime (X i) (hKT.trans (hX i)) 6 5 (by decide) (by decide) ?_
    have h6 : ((6 : ℝ) ^ (4 : ℕ)) ≤ X i := by linarith [hX i]
    have h := Real.rpow_le_rpow (show 0 ≤ (6 : ℝ) ^ (4 : ℕ) by positivity)
      h6 (show 0 ≤ (1 / 4 : ℝ) by norm_num)
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num : 0 ≤ (6 : ℝ)) (by decide : (4 : ℕ) ≠ 0)] at h
    simpa only [Nat.cast_ofNat, one_div] using h
  choose p hp hmod hleft hright using hex
  have hlt {i j : Fin 123} (hij : i < j) : p i < p j := by
    have hdiff : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hi : (i.val : ℝ) ≤ 122 := by exact_mod_cast (show i.val ≤ 122 by omega)
    have hgap : (1 + 1 / 200000 : ℝ) * (1 + (i.val : ℝ) / 100000) <
        1 + (j.val : ℝ) / 100000 := by linarith
    have hsep : (1 + 1 / 200000 : ℝ) * X i < X j := by
      simpa only [X, mul_assoc] using mul_lt_mul_of_pos_right hgap hKpos
    exact_mod_cast ((hright i).trans_lt (hsep.trans (hleft j)))
  let P : Fin 123 ↪ ℕ := ⟨p, (show StrictMono p from fun _ _ h ↦ hlt h).injective⟩
  refine ⟨Finset.univ.map P, by simp, ?_⟩
  intro q hq
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hq
  refine ⟨hp i, hmod i, (hX i).trans_lt (hleft i), (hright i).trans ?_⟩
  have hi : (i.val : ℝ) ≤ 122 := by exact_mod_cast (show i.val ≤ 122 by omega)
  have hcoeff : (1 + 1 / 200000 : ℝ) * (1 + (i.val : ℝ) / 100000) ≤
      101 / 100 := by linarith
  simpa only [X, mul_assoc] using mul_le_mul_of_nonneg_right hcoeff hKpos.le

/-- A product of 120 distinct auxiliary prime divisors would exceed N. -/
private theorem filter_primes {N : ℕ} {K : ℝ} {S : Finset ℕ}
    (hK : 1 ≤ K) (hpN : K ^ (120 : ℕ) = (N : ℝ)) (hN : 0 < N)
    (hcard : S.card = 123)
    (hS : ∀ p ∈ S, p.Prime ∧ Nat.ModEq 6 p 5 ∧ K < (p : ℝ) ∧
      (p : ℝ) ≤ (101 / 100) * K) :
    ∃ u v w : ℕ, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (u.Prime ∧ Nat.ModEq 6 u 5 ∧ ¬ u ∣ N ∧ K < (u : ℝ) ∧
        (u : ℝ) ≤ (101 / 100) * K) ∧
      (v.Prime ∧ Nat.ModEq 6 v 5 ∧ ¬ v ∣ N ∧ K < (v : ℝ) ∧
        (v : ℝ) ≤ (101 / 100) * K) ∧
      (w.Prime ∧ Nat.ModEq 6 w 5 ∧ ¬ w ∣ N ∧ K < (w : ℝ) ∧
        (w : ℝ) ≤ (101 / 100) * K) := by
  classical
  let bad := S.filter (fun p => p ∣ N)
  let good := S.filter (fun p => ¬ p ∣ N)
  have hbsub : bad ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hpS, hpd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hS p hpS).1, hpd, hN.ne'⟩
  have hprod : (∏ p ∈ bad, p) ∣ N :=
    (Finset.prod_dvd_prod_of_subset bad N.primeFactors id hbsub).trans
      (Nat.prod_primeFactors_dvd N)
  have hbcard : bad.card < 120 := by
    by_contra! hbig
    have hne : bad.Nonempty := Finset.card_pos.mp (by omega)
    have hpow : K ^ bad.card < ∏ p ∈ bad, (p : ℝ) := by
      simpa only [Finset.prod_const] using
        (Finset.prod_lt_prod_of_nonempty₀ (f := fun _ : ℕ => K) (g := fun p => (p : ℝ))
          (fun _ _ => (show 0 < K by linarith))
          (fun p hp => (hS p (Finset.mem_filter.mp hp).1).2.2.1) hne)
    have hprodle : (∏ p ∈ bad, (p : ℝ)) ≤ (N : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hN hprod
    exact (hpN.symm.le.trans (pow_le_pow_right₀ hK hbig)).not_gt (hpow.trans_le hprodle)
  have hsum : bad.card + good.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun p => p ∣ N)
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < good.card by omega)
  have get (p : ℕ) (hp : p ∈ good) :
      p.Prime ∧ Nat.ModEq 6 p 5 ∧ ¬ p ∣ N ∧ K < (p : ℝ) ∧
        (p : ℝ) ≤ (101 / 100) * K := by
    obtain ⟨hpS, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP, hpM, hpL, hpR⟩ := hS p hpS
    exact ⟨hpP, hpM, hpd, hpL, hpR⟩
  exact ⟨u, v, w, huv, huw, hvw, get u hu, get v hv, get w hw⟩

private theorem progression_modulus_le {u v w : ℕ} {K : ℝ} (hK : 2000 ≤ K)
    (hu : (u : ℝ) ≤ (101 / 100) * K)
    (hv : (v : ℝ) ≤ (101 / 100) * K)
    (hw : (w : ℝ) ≤ (101 / 100) * K) :
    (↑(6 * (u * v * w) ^ 2 : ℕ) : ℝ) ≤ ((19 / 20 : ℝ) * K ^ 36) ^ (1 / 4 : ℝ) := by
  have hK0 : 0 ≤ K := by linarith
  let Q : ℝ := (↑(6 * (u * v * w) ^ 2 : ℕ) : ℝ)
  have hQ0 : 0 ≤ Q := by positivity
  have hQ : Q ≤ 12 * K ^ 6 := calc
    Q = 6 * ((u : ℝ) * (v : ℝ) * (w : ℝ)) ^ 2 := by simp [Q]
    _ ≤ 6 * (((101 / 100 : ℝ) * K) * ((101 / 100 : ℝ) * K) *
      ((101 / 100 : ℝ) * K)) ^ 2 := by gcongr
    _ = (6 * (101 / 100 : ℝ) ^ 6) * K ^ 6 := by ring
    _ ≤ 12 * K ^ 6 := by
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hK12 : (1000000 : ℝ) ≤ K ^ 12 := calc
    _ ≤ (2000 : ℝ) ^ 12 := by norm_num
    _ ≤ K ^ 12 := by gcongr
  have hQ4 : Q ^ 4 ≤ (19 / 20 : ℝ) * K ^ 36 := calc
    Q ^ 4 ≤ (12 * K ^ 6) ^ 4 := by gcongr
    _ = 20736 * K ^ 24 := by ring
    _ ≤ ((19 / 20 : ℝ) * K ^ 12) * K ^ 24 := by
      exact mul_le_mul_of_nonneg_right (by linarith only [hK12]) (by positivity)
    _ = (19 / 20 : ℝ) * K ^ 36 := by ring
  have h := Real.rpow_le_rpow (show 0 ≤ Q ^ (4 : ℕ) by positivity)
    hQ4 (show 0 ≤ (1 / 4 : ℝ) by norm_num)
  rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast hQ0 (by decide : (4 : ℕ) ≠ 0)] at h
  simpa only [Nat.cast_ofNat, one_div, Q] using h

private theorem eventually_scales (T T' : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      ∃ K : ℝ, 2000 ≤ K ∧ T ≤ K ∧ T' ≤ (19 / 20 : ℝ) * K ^ 36 ∧
        K ^ 120 = (N : ℝ) ∧ 0 < N := by
  let scale (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 120 : ℝ)
  have hscale : Tendsto scale atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (1 / 120 : ℝ) by norm_num)).comp
      tendsto_natCast_atTop_atTop
  have hlarge : Tendsto (fun x : ℝ => (19 / 20 : ℝ) * x ^ (36 : ℕ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by decide))
  filter_upwards [hscale.eventually (eventually_ge_atTop (max 2000 T)),
    (hlarge.comp hscale).eventually (eventually_ge_atTop T'),
    eventually_ge_atTop (1 : ℕ)] with N hK hX hN
  refine ⟨scale N, (le_max_left 2000 T).trans hK, (le_max_right 2000 T).trans hK, hX, ?_, hN⟩
  simpa only [scale, Nat.cast_ofNat, one_div] using
    (Real.rpow_inv_natCast_pow (x := (N : ℝ)) (by positivity)
      (by decide : (120 : ℕ) ≠ 0))

private theorem size_bounds {N p u v w t : ℕ} {K : ℝ}
    (hK : 2000 ≤ K) (hN : K ^ (120 : ℕ) = (N : ℝ))
    (huL : K < (u : ℝ)) (hvL : K < (v : ℝ)) (hwL : K < (w : ℝ))
    (huR : (u : ℝ) ≤ (101 / 100) * K) (hvR : (v : ℝ) ≤ (101 / 100) * K)
    (hwR : (w : ℝ) ≤ (101 / 100) * K)
    (hpL : (19 / 20) * K ^ (36 : ℕ) < (p : ℝ)) (hpR : (p : ℝ) ≤ K ^ (36 : ℕ))
    (ht : t < 6 * p * (u * v * w)) :
    let D := (u ^ 2 * v ^ 2) ^ 3 + (u ^ 2 * w ^ 2) ^ 3 + (v ^ 2 * w ^ 2) ^ 3
    t ^ 3 ≤ N ∧ p ^ 3 * D ≤ 4 * (N - t ^ 3) ∧
      4 * (N - t ^ 3) ≤ p ^ 3 * D + 3 * p ^ 3 * (u ^ 2 * v ^ 2) ^ 3 ∧
      4 * (N - t ^ 3) ≤ p ^ 3 * D + 3 * p ^ 3 * (u ^ 2 * w ^ 2) ^ 3 ∧
      4 * (N - t ^ 3) ≤ p ^ 3 * D + 3 * p ^ 3 * (v ^ 2 * w ^ 2) ^ 3 := by
  intro D
  have hK0 : 0 ≤ K := by linarith
  have hp0 : 0 ≤ (p : ℝ) ^ 3 := by positivity
  have pair {a b : ℝ} (ha : K ≤ a) (hb : K ≤ b)
      (ha' : a ≤ (101 / 100) * K) (hb' : b ≤ (101 / 100) * K) :
      K ^ 12 ≤ (a ^ 2 * b ^ 2) ^ 3 ∧ (a ^ 2 * b ^ 2) ^ 3 ≤ (6 / 5) * K ^ 12 := by
    have ha0 := hK0.trans ha
    have hb0 := hK0.trans hb
    constructor
    · calc
        K ^ 12 = (K ^ 2 * K ^ 2) ^ 3 := by ring
        _ ≤ (a ^ 2 * b ^ 2) ^ 3 := by gcongr
    · calc
        (a ^ 2 * b ^ 2) ^ 3 ≤
            (((101 / 100 : ℝ) * K) ^ 2 * ((101 / 100 : ℝ) * K) ^ 2) ^ 3 := by gcongr
        _ = (101 / 100 : ℝ) ^ 12 * K ^ 12 := by ring
        _ ≤ (6 / 5) * K ^ 12 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have huv := pair huL.le hvL.le huR hvR
  have huw := pair huL.le hwL.le huR hwR
  have hvw := pair hvL.le hwL.le hvR hwR
  have hD : (D : ℝ) =
      ((u : ℝ) ^ 2 * (v : ℝ) ^ 2) ^ 3 + ((u : ℝ) ^ 2 * (w : ℝ) ^ 2) ^ 3 +
        ((v : ℝ) ^ 2 * (w : ℝ) ^ 2) ^ 3 := by
    simp only [D, Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
  have hDlo : 3 * K ^ 12 ≤ (D : ℝ) := by
    rw [hD]
    linarith only [huv.1, huw.1, hvw.1]
  have hDhi : (D : ℝ) ≤ (18 / 5) * K ^ 12 := by
    rw [hD]
    linarith only [huv.2, huw.2, hvw.2]
  have hprod : ((u : ℝ) * (v : ℝ) * (w : ℝ)) ^ 3 ≤ 2 * K ^ 9 := by
    calc
      _ ≤ (((101 / 100 : ℝ) * K) * ((101 / 100 : ℝ) * K) *
          ((101 / 100 : ℝ) * K)) ^ 3 := by gcongr
      _ = (101 / 100 : ℝ) ^ 9 * K ^ 9 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hKbig : (6912 : ℝ) ≤ K ^ 3 := by
    calc
      _ ≤ (2000 : ℝ) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hK 3
  have hKpow : 6912 * K ^ 9 ≤ K ^ 12 := by
    calc
      _ ≤ K ^ 3 * K ^ 9 := mul_le_mul_of_nonneg_right hKbig (by positivity)
      _ = _ := by ring
  have htR : (t : ℝ) ≤ 6 * (p : ℝ) * ((u : ℝ) * (v : ℝ) * (w : ℝ)) := by
    exact_mod_cast ht.le
  let S := (p : ℝ) ^ 3 * K ^ 12
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  have hsmall : 4 * (t : ℝ) ^ 3 ≤ S / 4 := by
    calc
      _ ≤ 4 * (6 * (p : ℝ) * ((u : ℝ) * (v : ℝ) * (w : ℝ))) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htR 3) (by norm_num)
      _ = 864 * (p : ℝ) ^ 3 * ((u : ℝ) * (v : ℝ) * (w : ℝ)) ^ 3 := by ring
      _ ≤ 864 * (p : ℝ) ^ 3 * (2 * K ^ 9) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (p : ℝ) ^ 3 * (6912 * K ^ 9 / 4) := by ring
      _ ≤ (p : ℝ) ^ 3 * (K ^ 12 / 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hKpow (by norm_num)) hp0
      _ = S / 4 := by dsimp [S]; ring
  have hSlo : S ≤ (N : ℝ) := by
    rw [← hN]
    calc
      S ≤ (K ^ 36) ^ 3 * K ^ 12 := by dsimp [S]; gcongr
      _ = _ := by ring
  have hShi : 4 * (N : ℝ) ≤ 5 * S := by
    rw [← hN]
    calc
      _ ≤ (5 * (19 / 20 : ℝ) ^ 3) * K ^ 120 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 5 * ((19 / 20) * K ^ 36) ^ 3 * K ^ 12 := by ring
      _ = 5 * (((19 / 20) * K ^ 36) ^ 3 * K ^ 12) := by ring
      _ ≤ 5 * S := by dsimp [S]; gcongr
  have htN : t ^ 3 ≤ N := by
    have h : (t : ℝ) ^ 3 ≤ (N : ℝ) := by linarith only [hsmall, hSlo, hS0]
    exact_mod_cast h
  have hsub : ((N - t ^ 3 : ℕ) : ℝ) = (N : ℝ) - (t : ℝ) ^ 3 := by
    rw [Nat.cast_sub htN, Nat.cast_pow]
  have hlower : (p : ℝ) ^ 3 * (D : ℝ) ≤ 4 * ((N - t ^ 3 : ℕ) : ℝ) := by
    have hweighted : (p : ℝ) ^ 3 * (D : ℝ) ≤ (18 / 5) * S := calc
      _ ≤ (p : ℝ) ^ 3 * ((18 / 5) * K ^ 12) := mul_le_mul_of_nonneg_left hDhi hp0
      _ = _ := by dsimp [S]; ring
    rw [hsub]
    linarith only [hweighted, hsmall, hSlo, hS0]
  have hupper {r : ℕ} (hr : K ^ 12 ≤ (r : ℝ) ^ 3) :
      4 * (N - t ^ 3) ≤ p ^ 3 * D + 3 * p ^ 3 * r ^ 3 := by
    have hweighted : 6 * S ≤ (p : ℝ) ^ 3 * (D : ℝ) + 3 * (p : ℝ) ^ 3 * (r : ℝ) ^ 3 := calc
      _ = (p : ℝ) ^ 3 * (3 * K ^ 12) + 3 * (p : ℝ) ^ 3 * K ^ 12 := by dsimp [S]; ring
      _ ≤ _ := by gcongr
    have h : 4 * ((N - t ^ 3 : ℕ) : ℝ) ≤
        (p : ℝ) ^ 3 * (D : ℝ) + 3 * (p : ℝ) ^ 3 * (r : ℝ) ^ 3 := by
      rw [hsub]
      linarith only [hweighted, hShi, hS0, pow_nonneg (Nat.cast_nonneg t : 0 ≤ (t : ℝ)) 3]
    exact_mod_cast h
  refine ⟨htN, by exact_mod_cast hlower, hupper (r := u ^ 2 * v ^ 2) ?_,
    hupper (r := u ^ 2 * w ^ 2) ?_, hupper (r := v ^ 2 * w ^ 2) ?_⟩
  · simpa only [Nat.cast_mul, Nat.cast_pow] using huv.1
  · simpa only [Nat.cast_mul, Nat.cast_pow] using huw.1
  · simpa only [Nat.cast_mul, Nat.cast_pow] using hvw.1

private theorem prime_for_centers {K T : ℝ} {u v w a : ℕ} (hK : 2000 ≤ K)
    (hX : T ≤ (19 / 20 : ℝ) * K ^ 36)
    (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (huR : (u : ℝ) ≤ (101 / 100) * K)
    (hvR : (v : ℝ) ≤ (101 / 100) * K)
    (hwR : (w : ℝ) ≤ (101 / 100) * K)
    (ha : a.Coprime (6 * (u * v * w) ^ 2))
    (hprime : ∀ x ≥ T, ∀ q a : ℕ, 0 < q → a.Coprime q →
      (q : ℝ) ≤ x ^ (1 / 4 : ℝ) →
      ∃ p : ℕ, p.Prime ∧ Nat.ModEq q p a ∧ x < (p : ℝ) ∧
        (p : ℝ) ≤ (1 + 1 / 100) * x) :
    ∃ p : ℕ, p.Prime ∧ Nat.ModEq (6 * (u * v * w) ^ 2) p a ∧
      p ≠ u ∧ p ≠ v ∧ p ≠ w ∧
      (19 / 20 : ℝ) * K ^ 36 < (p : ℝ) ∧ (p : ℝ) ≤ K ^ 36 := by
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hqpos : 0 < 6 * (u * v * w) ^ 2 := by
    have := hu.pos
    have := hv.pos
    have := hw.pos
    positivity
  obtain ⟨p, hp, hpmod, hpL, hpR⟩ :=
    hprime _ hX _ _ hqpos ha (progression_modulus_le hK huR hvR hwR)
  have hsep : (101 / 100 : ℝ) * K < (19 / 20 : ℝ) * K ^ 36 := calc
    _ < ((19 / 20 : ℝ) * K) * K :=
      mul_lt_mul_of_pos_right (by linarith only [hK]) hK0
    _ = (19 / 20 : ℝ) * K ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK1 (by decide)) (by norm_num)
  have hpRu : (p : ℝ) ≤ K ^ 36 := hpR.trans (by
    calc _ = ((1 + 1 / 100) * (19 / 20) : ℝ) * K ^ 36 := by ring
         _ ≤ K ^ 36 := by
           nlinarith only [show 0 ≤ K ^ (36 : ℕ) by positivity])
  have hne (q : ℕ) (hq : (q : ℝ) ≤ (101 / 100 : ℝ) * K) : p ≠ q := by
    exact ne_of_gt (by exact_mod_cast (hq.trans_lt (hsep.trans hpL)))
  exact ⟨p, hp, hpmod, hne u huR, hne v hvR, hne w hwR, hpL, hpRu⟩

private theorem coprime_three_of_mod_six {q : ℕ} (h : Nat.ModEq 6 q 5) :
    Nat.Coprime 3 q :=
  (Nat.coprime_of_mul_modEq_one 2
    (((h.of_dvd (by decide : 3 ∣ 6)).mul_right 2).trans
      (by decide : Nat.ModEq 3 (5 * 2) 1))).symm

private theorem odd_of_mod_six {q : ℕ} (h : Nat.ModEq 6 q 5) : Odd q :=
  Nat.odd_iff.mpr (h.of_dvd (by decide : 2 ∣ 6))

theorem eventually_parameters : ∀ᶠ N : ℕ in atTop,
    ∃ p u v w t : ℕ,
      let D := (u ^ 2 * v ^ 2) ^ 3 + (u ^ 2 * w ^ 2) ^ 3 + (v ^ 2 * w ^ 2) ^ 3
      Odd p ∧ Odd u ∧ Odd v ∧ Odd w ∧ t ^ 3 ≤ N ∧ Odd (N - t ^ 3) ∧
        p ^ 3 * D ≤ 4 * (N - t ^ 3) ∧
        (3 * p * (u * v * w) ^ 2 ∣ 4 * (N - t ^ 3) - p ^ 3 * D) ∧
        4 * (N - t ^ 3) ≤ p ^ 3 * D + 3 * p ^ 3 * (u ^ 2 * v ^ 2) ^ 3 ∧
        4 * (N - t ^ 3) ≤ p ^ 3 * D + 3 * p ^ 3 * (u ^ 2 * w ^ 2) ^ 3 ∧
        4 * (N - t ^ 3) ≤ p ^ 3 * D + 3 * p ^ 3 * (v ^ 2 * w ^ 2) ^ 3 := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (eventually_prime_in_progression (ε := 1 / 200000) (by norm_num) (by norm_num))
  obtain ⟨T', hT'⟩ := eventually_atTop.mp
    (eventually_prime_in_progression (ε := 1 / 100) (by norm_num) (by norm_num))
  filter_upwards [eventually_scales T T'] with N hscales
  obtain ⟨K, hK, hKT, hX, hKN, hN⟩ := hscales
  obtain ⟨S, hcard, hS⟩ := prime_batch hK hKT hT
  obtain ⟨u, v, w, huv, huw, hvw, ⟨hu, hu6, hun, huL, huR⟩,
    ⟨hv, hv6, hvn, hvL, hvR⟩, ⟨hw, hw6, hwn, hwL, hwR⟩⟩ :=
    filter_primes (by linarith only [hK]) hKN hN hcard hS
  obtain ⟨a, ha, hclass⟩ :=
    exists_watson_progression hu hv hw hu6 hv6 hw6 huv huw hvw hun hvn hwn
  obtain ⟨p, hp, hpmod, hpu, hpv, hpw, hpL, hpR⟩ :=
    prime_for_centers hK hX hu hv hw huR hvR hwR ha hT'
  obtain ⟨hp6, hcu, hcv, hcw⟩ := hclass p hpmod
  obtain ⟨t, ht, ht3, htp, ht2, htP⟩ :=
    exists_watson_last_cube (n := N) hu hv hw hp hu6 hv6 hw6 hp6 hpu hpv hpw
  obtain ⟨htN, hlow, hup₁, hup₂, hup₃⟩ :=
    size_bounds hK hKN huL hvL hwL huR hvR hwR hpL hpR ht
  have hA := combine_bombieri_congruences ((Nat.coprime_primes hu hv).mpr huv)
    ((Nat.coprime_primes hu hw).mpr huw) ((Nat.coprime_primes hv hw).mpr hvw)
    hcu hcv hcw
  have hcop (q : ℕ) (hq : q.Prime) (hq6 : Nat.ModEq 6 q 5) (hd : p ≠ q) :
      (3 * p).Coprime q :=
    (coprime_three_of_mod_six hq6).mul_left ((Nat.coprime_primes hp hq).mpr hd)
  have hP : (3 * p).Coprime (u * v * w) :=
    ((hcop u hu hu6 hpu).mul_right (hcop v hv hv6 hpv)).mul_right (hcop w hw hw6 hpw)
  have hd := bombieri_dvd hu6 hv6 hw6 (coprime_three_of_mod_six hp6) hP hA htN ht3 htp htP
  exact ⟨p, u, v, w, t, odd_of_mod_six hp6, odd_of_mod_six hu6, odd_of_mod_six hv6,
    odd_of_mod_six hw6, htN, odd_remainder htN ht2, hlow, hd, hup₁, hup₂, hup₃⟩

end SevenCubesWaring
