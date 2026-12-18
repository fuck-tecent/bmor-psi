import Conjectures.BenGreen.PyjamaDouble.Part010

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)


















namespace OMA.Port25

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma star_gP : star gP = gPb := rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma star_gQ : star gQ = gQb := rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma star_gPb : star gPb = gP := rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma star_gQb : star gQb = gQ := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma prime_gPb : Prime gPb :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_norm_prime (by rw [norm_gPb]; norm_num))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma prime_gQb : Prime gQb :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_norm_prime (by rw [norm_gQb]; norm_num))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gQ_not_dvd_gQb' : ¬ gQ ∣ gQb := gQ_not_dvd_gQb


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma digitPrime_P : DigitPrime gP 5 where
  prime := by norm_num
  norm := by rw [norm_gP]; rfl
  not_dvd_star := by rw [star_gP]; exact gP_not_dvd_gPb


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma digitPrime_Q : DigitPrime gQ 13 where
  prime := by norm_num
  norm := by rw [norm_gQ]; rfl
  not_dvd_star := by rw [star_gQ]; exact gQ_not_dvd_gQb


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma val_cast_eq_castHom {p n : ℕ} [NeZero (p ^ n)] (hn : 2 ≤ n) (a : ZMod (p ^ n)) :
    ((a.val : ℕ) : ZMod (p ^ 2)) = ZMod.castHom (pow_dvd_pow p hn) (ZMod (p ^ 2)) a := by
  rw [ZMod.natCast_val, ZMod.castHom_apply]

section NumericFacts

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma zmod25_fact (x b : ZMod 25) (hx : x * x = -1) (hπ : (1 + 2 * x) * (1 + 2 * x) = 0)
    (hb : b * (2 + (-3) * x) = 2 + 3 * x) : b = 8 := by
  revert x b; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma zmod25_fact' (x b : ZMod 25) (hx : x * x = -1) (hπ : (1 + 2 * x) * (1 + 2 * x) = 0)
    (hb : b * (2 + 3 * x) = 2 + (-3) * x) : b = 22 := by
  revert x b; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma zmod169_root (x : ZMod 169) (hx : x * x = -1) (hπ : (2 + 3 * x) * (2 + 3 * x) = 0) :
    x = 99 := by
  revert x; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma zmod169_fact (b : ZMod 169) (hb : b * (1 + (-2) * 99) = 1 + 2 * 99) : b = 11 := by
  revert b; decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma zmod169_fact' (b : ZMod 169) (hb : b * (1 + 2 * 99) = 1 + (-2) * 99) : b = 123 := by
  revert b; decide

end NumericFacts


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma mult_P_Q_mod25 {n : ℕ} (hn : 2 ≤ n) :
    (((digitPrime_P.mult gQ n).val : ℕ) : ZMod (5 ^ 2)) = 8 := by
  have : NeZero (5 ^ n) := ⟨by positivity⟩
  have h := congrArg (ZMod.castHom (pow_dvd_pow 5 hn) (ZMod (5 ^ 2)))
    (digitPrime_P.mult_mul (by omega) (ρ := gQ) (by rw [star_gQ]; exact gP_not_dvd_gQb))
  rw [map_mul, digitPrime_P.cast_ψ hn, digitPrime_P.cast_ψ hn] at h
  have hx := digitPrime_P.cast_root_mul_self hn
  have hπ := digitPrime_P.cast_ψ_π_sq hn
  rw [digitPrime_P.cast_ψ hn] at hπ
  rw [val_cast_eq_castHom hn]
  exact zmod25_fact _ _ hx (by simpa [gP] using hπ) (by simpa [gQ, star_gQ, gQb] using h)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma mult_P_Qb_mod25 {n : ℕ} (hn : 2 ≤ n) :
    (((digitPrime_P.mult (star gQ) n).val : ℕ) : ZMod (5 ^ 2)) = 22 := by
  have : NeZero (5 ^ n) := ⟨by positivity⟩
  have h := congrArg (ZMod.castHom (pow_dvd_pow 5 hn) (ZMod (5 ^ 2)))
    (digitPrime_P.mult_mul (by omega) (ρ := star gQ) (by rw [star_star]; exact gP_not_dvd_gQ))
  rw [map_mul, digitPrime_P.cast_ψ hn, digitPrime_P.cast_ψ hn] at h
  have hx := digitPrime_P.cast_root_mul_self hn
  have hπ := digitPrime_P.cast_ψ_π_sq hn
  rw [digitPrime_P.cast_ψ hn] at hπ
  rw [val_cast_eq_castHom hn]
  exact zmod25_fact' _ _ hx (by simpa [gP] using hπ) (by simpa [gQ, star_gQ, gQb] using h)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma mult_Q_P_mod169 {n : ℕ} (hn : 2 ≤ n) :
    (((digitPrime_Q.mult gP n).val : ℕ) : ZMod (13 ^ 2)) = 11 := by
  have : NeZero (13 ^ n) := ⟨by positivity⟩
  have h := congrArg (ZMod.castHom (pow_dvd_pow 13 hn) (ZMod (13 ^ 2)))
    (digitPrime_Q.mult_mul (by omega) (ρ := gP) (by rw [star_gP]; exact gQ_not_dvd_gPb))
  rw [map_mul, digitPrime_Q.cast_ψ hn, digitPrime_Q.cast_ψ hn] at h
  have hx := digitPrime_Q.cast_root_mul_self hn
  have hπ := digitPrime_Q.cast_ψ_π_sq hn
  rw [digitPrime_Q.cast_ψ hn] at hπ
  have hr := zmod169_root _ hx (by simpa [gQ] using hπ)
  rw [hr] at h
  rw [val_cast_eq_castHom hn]
  exact zmod169_fact _ (by simpa [gP, star_gP, gPb] using h)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma mult_Q_Pb_mod169 {n : ℕ} (hn : 2 ≤ n) :
    (((digitPrime_Q.mult (star gP) n).val : ℕ) : ZMod (13 ^ 2)) = 123 := by
  have : NeZero (13 ^ n) := ⟨by positivity⟩
  have h := congrArg (ZMod.castHom (pow_dvd_pow 13 hn) (ZMod (13 ^ 2)))
    (digitPrime_Q.mult_mul (by omega) (ρ := star gP) (by rw [star_star]; exact gQ_not_dvd_gP))
  rw [map_mul, digitPrime_Q.cast_ψ hn, digitPrime_Q.cast_ψ hn] at h
  have hx := digitPrime_Q.cast_root_mul_self hn
  have hπ := digitPrime_Q.cast_ψ_π_sq hn
  rw [digitPrime_Q.cast_ψ hn] at hπ
  have hr := zmod169_root _ hx (by simpa [gQ] using hπ)
  rw [hr] at h
  rw [val_cast_eq_castHom hn]
  exact zmod169_fact' _ (by simpa [gP, star_gP, gPb] using h)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma orderOf_of_mod_sq {p : ℕ} (hpr : p.Prime) (hodd : Odd p) {B r : ℕ}
    (hBr : (B : ZMod (p ^ 2)) = (r : ZMod (p ^ 2))) (hr : 2 ≤ r) (hrp : r < p ^ 2)
    (h1 : orderOf ((r % p : ℕ) : ZMod p) = p - 1) (h2 : (r : ZMod (p ^ 2)) ^ (p - 1) ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    orderOf (B : ZMod (p ^ k)) = (p - 1) * p ^ (k - 1) := by
  have hmod : B % p ^ 2 = r := by
    rw [ZMod.natCast_eq_natCast_iff'] at hBr
    rw [hBr, Nat.mod_eq_of_lt hrp]
  have hB : 2 ≤ B := by
    have := Nat.mod_le B (p ^ 2); omega
  apply orderOf_natCast_prime_pow hpr hodd hB _ (by rwa [hBr]) hk
  have : (B : ZMod p) = ((r % p : ℕ) : ZMod p) := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod]
    rw [← hmod, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by norm_num))]
  rw [this, h1]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma orderOf_three_zmod5 : orderOf ((8 % 5 : ℕ) : ZMod 5) = 5 - 1 := by
  rw [orderOf_eq_iff (by norm_num)]; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma orderOf_two_zmod5 : orderOf ((22 % 5 : ℕ) : ZMod 5) = 5 - 1 := by
  rw [orderOf_eq_iff (by norm_num)]; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma orderOf_eleven_zmod13 : orderOf ((11 % 13 : ℕ) : ZMod 13) = 13 - 1 := by
  rw [orderOf_eq_iff (by norm_num)]; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma orderOf_six_zmod13 : orderOf ((123 % 13 : ℕ) : ZMod 13) = 13 - 1 := by
  rw [orderOf_eq_iff (by norm_num)]; decide


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma orderOf_mult_P_Q {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    orderOf (((digitPrime_P.mult gQ n).val : ℕ) : ZMod (5 ^ k)) = 4 * 5 ^ (k - 1) :=
  orderOf_of_mod_sq (r := 8) (by norm_num) (by decide) (by rw [mult_P_Q_mod25 hn]; rfl)
    (by norm_num) (by norm_num) orderOf_three_zmod5 (by decide) hk


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma orderOf_mult_P_Qb {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    orderOf (((digitPrime_P.mult (star gQ) n).val : ℕ) : ZMod (5 ^ k)) = 4 * 5 ^ (k - 1) :=
  orderOf_of_mod_sq (r := 22) (by norm_num) (by decide) (by rw [mult_P_Qb_mod25 hn]; rfl)
    (by norm_num) (by norm_num) orderOf_two_zmod5 (by decide) hk


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma orderOf_mult_Q_P {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    orderOf (((digitPrime_Q.mult gP n).val : ℕ) : ZMod (13 ^ k)) = 12 * 13 ^ (k - 1) :=
  orderOf_of_mod_sq (r := 11) (by norm_num) (by decide) (by rw [mult_Q_P_mod169 hn]; rfl)
    (by norm_num) (by norm_num) orderOf_eleven_zmod13 (by decide) hk


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma orderOf_mult_Q_Pb {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    orderOf (((digitPrime_Q.mult (star gP) n).val : ℕ) : ZMod (13 ^ k)) = 12 * 13 ^ (k - 1) :=
  orderOf_of_mod_sq (r := 123) (by norm_num) (by decide) (by rw [mult_Q_Pb_mod169 hn]; rfl)
    (by norm_num) (by norm_num) orderOf_six_zmod13 (by decide) hk

end OMA.Port25
