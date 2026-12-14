import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Foundations

/-! The finite degree checks used by the binary polynomial certificates. -/

namespace PosSplit.BitPoly
open Polynomial

/-- A fixed descending table avoids repeated primality tests in the certificates. -/
def primes255 : List ℕ :=
  [251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167,
   163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83,
   79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]

def points (n : ℕ) : List ℕ :=
  (primes255.filter (fun p => n % p == 0)).map (fun p => n / p)

private theorem primes255_complete : ∀ p : Fin 256, Nat.Prime p.val → p.val ∈ primes255 := by
  decide +kernel

theorem mem_points {p n : ℕ} (hn : 0 < n) (hn' : n ≤ 255)
    (hp : Nat.Prime p) (hpn : p ∣ n) : n / p ∈ points n := by
  have hle := (Nat.le_of_dvd hn hpn).trans hn'
  have hmem : p ∈ primes255 := primes255_complete ⟨p, by omega⟩ hp
  exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hmem, beq_iff_eq.mpr
    (Nat.mod_eq_zero_of_dvd hpn)⟩, rfl⟩

private theorem frobenius_factor (j : ℕ) :
    (X : R) ^ (2^j) - X = (X ^ (2^j - 1) - 1) * X := by
  rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow j 2 (by decide))]

theorem frobenius_dvd {m k : ℕ} (hm : m ∣ k) :
    ((X : R) ^ (2^m) - X) ∣ (X ^ (2^k) - X) := by
  rw [frobenius_factor, frobenius_factor]
  obtain ⟨u, hu⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 hm
  rw [hu, pow_mul]
  have h : (X : R) ^ (2^m - 1) - 1 ∣ (X ^ (2^m - 1)) ^ u - 1 := by
    simpa only [one_pow] using sub_dvd_pow_sub_pow ((X : R) ^ (2^m - 1)) 1 u
  exact mul_dvd_mul_right h X

/-- Rabin's irreducibility criterion, with the coprimality checks combined into one product. -/
theorem irreducible_of_checks {n : ℕ} {G : R}
    (hn : 0 < n) (hn' : n ≤ 255) (hd : G.natDegree = n)
    (hfin : G ∣ X^(2^n) - X)
    (hco : IsCoprime G (((points n).map fun j => (X : R)^(2^j) - X).prod)) :
    Irreducible G := by
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (hd.symm ▸ hn),
    hd, show Nat.card F = 2 from Nat.card_zmod _]
  refine ⟨hfin, ?_⟩
  intro m hm hne
  obtain ⟨p, hp, hpn, hmp⟩ := Nat.exists_prime_and_dvd_and_dvd_div hm hne
  apply hco.of_isCoprime_of_dvd_right
  exact (frobenius_dvd hmp).trans (List.dvd_prod (List.mem_map.mpr
    ⟨n / p, mem_points hn hn' hp hpn, rfl⟩))

end PosSplit.BitPoly

/-! Spread the 256 coefficient bits into eight-bit lanes and read the bottom
bit of each lane.  One stage splits or joins consecutive groups of d bits. -/

namespace PosSplit.BitPoly

private def laneMask (d : ℕ) : ℕ :=
  Nat.mul (Nat.div (Nat.shiftLeft 1 2048) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 d)) 1))
    (Nat.sub (Nat.shiftLeft 1 d) 1)

private def spreadStep (d x : ℕ) : ℕ :=
  Nat.land (Nat.xor x (Nat.shiftLeft x (Nat.mul 7 d))) (laneMask d)

private def joinStep (d x : ℕ) : ℕ :=
  Nat.land (Nat.xor x (Nat.shiftRight x (Nat.mul 7 d))) (laneMask (Nat.mul 2 d))

def encode8 (G : ℕ) : ℕ :=
  spreadStep 1 (spreadStep 2 (spreadStep 4 (spreadStep 8
    (spreadStep 16 (spreadStep 32 (spreadStep 64 (spreadStep 128 G)))))))

def compress8 (w : ℕ) : ℕ :=
  joinStep 128 (joinStep 64 (joinStep 32 (joinStep 16
    (joinStep 8 (joinStep 4 (joinStep 2 (joinStep 1 (Nat.land w (laneMask 1)))))))))

/-- Periodicity of the mask inside the fixed word. -/
private def MaskRec (d : ℕ) : Prop :=
  laneMask d = ((laneMask d <<< (8*d)) ||| (2^d - 1)) % 2^2048

private theorem mask_bits {d : ℕ} (hm : MaskRec d) (t r : ℕ) (hr : r < 8*d) :
    (laneMask d).testBit (8*(t*d)+r) =
      (decide (8*(t*d)+r < 2048) && decide (r < d)) := by
  change laneMask d = _ at hm
  induction t with
  | zero =>
    simp only [zero_mul, mul_zero, zero_add]
    rw [hm, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one]
    simp only [show ¬r ≥ 8*d by omega, decide_false, Bool.false_and, Bool.false_or]
  | succ t ih =>
    rw [Nat.succ_mul t d, hm, Nat.testBit_mod_two_pow, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    rw [decide_eq_true (show 8*(t*d+d)+r ≥ 8*d by omega),
      decide_eq_false (show ¬8*(t*d+d)+r < d by omega),
      show 8*(t*d+d)+r-8*d = 8*(t*d)+r by omega, ih]
    by_cases h : 8*(t*d+d)+r < 2048
    · simp only [h, show 8*(t*d)+r < 2048 by omega, decide_true, Bool.true_and, Bool.or_false]
    · simp only [h, decide_false, Bool.false_and]

private def Form (src : ℕ → Bool) (d x : ℕ) : Prop :=
  ∀ t r : ℕ, r < 8*d →
    x.testBit (8*(t*d)+r) = (decide (r < d) && src (t*d+r))

private def Cut (src : ℕ → Bool) : Prop := ∀ i, 256 ≤ i → src i = false

private theorem masked_form {src : ℕ → Bool} {d x : ℕ} (hc : Cut src) (hm : MaskRec d)
    (h : ∀ t r, r < d → x.testBit (8*(t*d)+r) = src (t*d+r)) :
    Form src d (Nat.land x (laneMask d)) := by
  intro t r hr
  change (x &&& laneMask d).testBit _ = _
  rw [Nat.testBit_and, mask_bits hm t r hr]
  by_cases hr' : r < d
  · rw [h t r hr']
    by_cases hu : 8*(t*d)+r < 2048
    · simp only [hr', hu, decide_true, Bool.and_true, Bool.true_and]
    · simp only [hc _ (show 256 ≤ t*d+r by omega), Bool.false_and, Bool.and_false]
  · simp only [hr', decide_false, Bool.and_false, Bool.false_and]

private theorem form_get {src : ℕ → Bool} {d x : ℕ} (h : Form src d x)
    (t r : ℕ) (hr : r < d) : x.testBit (8*(t*d)+r) = src (t*d+r) := by
  rw [h t r (by omega), decide_eq_true hr, Bool.true_and]

private theorem form_gap {src : ℕ → Bool} {d x : ℕ} (h : Form src d x)
    (t r : ℕ) (h1 : d ≤ r) (h2 : r < 8*d) : x.testBit (8*(t*d)+r) = false := by
  rw [h t r h2, decide_eq_false (not_lt.mpr h1), Bool.false_and]

private theorem spread_form {src : ℕ → Bool} {d x : ℕ} (hc : Cut src)
    (hm : MaskRec d) (h : Form src (2*d) x) : Form src d (spreadStep d x) := by
  apply masked_form hc hm
  intro t r hr
  change (x ^^^ (x <<< (7*d))).testBit _ = _
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  obtain ⟨k, hk⟩ : ∃ k, t = 2*k ∨ t = 2*k+1 := ⟨t/2, by omega⟩
  rcases hk with rfl | rfl
  · rw [show 2*k*d = k*(2*d) by ring, form_get h k r (by omega)]
    suffices (decide (8*(k*(2*d))+r ≥ 7*d) && x.testBit (8*(k*(2*d))+r-7*d)) = false by
      rw [this, Bool.xor_false]
    cases k with
    | zero =>
      rw [zero_mul, mul_zero, zero_add, decide_eq_false (show ¬r ≥ 7*d by omega), Bool.false_and]
    | succ k =>
      rw [show 8*(k.succ*(2*d))+r-7*d = 8*(k*(2*d))+(9*d+r) by rw [Nat.succ_mul k (2*d)]; omega,
        form_gap h k (9*d+r) (by omega) (by omega), Bool.and_false]
  · rw [show (2*k+1)*d = k*(2*d)+d by ring,
      show 8*(k*(2*d)+d)+r = 8*(k*(2*d))+(8*d+r) by omega,
      form_gap h k (8*d+r) (by omega) (by omega), Bool.false_xor,
      decide_eq_true (show 8*(k*(2*d))+(8*d+r) ≥ 7*d by omega), Bool.true_and,
      show 8*(k*(2*d))+(8*d+r)-7*d = 8*(k*(2*d))+(d+r) by omega,
      form_get h k (d+r) (by omega), add_assoc]

private theorem join_form {src : ℕ → Bool} {d x : ℕ} (hc : Cut src)
    (hm : MaskRec (2*d)) (h : Form src d x) : Form src (2*d) (joinStep d x) := by
  apply masked_form hc hm
  intro t r hr
  change (x ^^^ (x >>> (7*d))).testBit _ = _
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, show t*(2*d) = 2*t*d by ring]
  by_cases hrd : r < d
  · rw [form_get h (2*t) r hrd, show 7*d+(8*(2*t*d)+r) = 8*(2*t*d)+(7*d+r) by omega,
      form_gap h (2*t) (7*d+r) (by omega) (by omega), Bool.xor_false]
  · rw [form_gap h (2*t) r (by omega) (by omega), Bool.false_xor,
      show 7*d+(8*(2*t*d)+r) = 8*((2*t+1)*d)+(r-d) by rw [add_mul, one_mul]; omega,
      form_get h (2*t+1) (r-d) (by omega), add_mul, one_mul]
    congr 1
    omega

private theorem mask1 : MaskRec 1 := by unfold MaskRec; decide +kernel
private theorem mask2 : MaskRec 2 := by unfold MaskRec; decide +kernel
private theorem mask4 : MaskRec 4 := by unfold MaskRec; decide +kernel
private theorem mask8 : MaskRec 8 := by unfold MaskRec; decide +kernel
private theorem mask16 : MaskRec 16 := by unfold MaskRec; decide +kernel
private theorem mask32 : MaskRec 32 := by unfold MaskRec; decide +kernel
private theorem mask64 : MaskRec 64 := by unfold MaskRec; decide +kernel
private theorem mask128 : MaskRec 128 := by unfold MaskRec; decide +kernel
private theorem mask256 : MaskRec 256 := by unfold MaskRec; decide +kernel

private theorem source_cut {G : ℕ} (h : G < 2^256) : Cut G.testBit :=
  fun _ hi => Nat.testBit_eq_false_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hi))

private theorem initial_form {G : ℕ} (h : G < 2^256) : Form G.testBit 256 G := by
  intro t r _
  have hc := source_cut h
  cases t with
  | zero =>
    simp only [zero_mul, mul_zero, zero_add]
    by_cases hr : r < 256
    · rw [decide_eq_true hr, Bool.true_and]
    · rw [hc r (by omega), Bool.and_false]
  | succ t =>
    rw [hc _ (by omega), hc _ (by omega), Bool.and_false]

theorem encode8_bit {G : ℕ} (h : G < 2^256) (i : ℕ) :
    (encode8 G).testBit i = (decide (i % 8=0) && G.testBit (i/8)) := by
  have hc := source_cut h
  have hf : Form G.testBit 1 (encode8 G) :=
    spread_form hc mask1 (spread_form hc mask2 (spread_form hc mask4 (spread_form hc mask8
      (spread_form hc mask16 (spread_form hc mask32 (spread_form hc mask64
        (spread_form hc mask128 (initial_form h))))))))
  have hi := hf (i/8) (i % 8) (by omega)
  rw [mul_one, Nat.div_add_mod] at hi
  rw [hi]
  by_cases hr : i % 8 = 0
  · rw [hr, add_zero, decide_eq_true (show 0 < 1 by decide), decide_eq_true rfl]
  · rw [decide_eq_false (show ¬i % 8 < 1 by omega), decide_eq_false hr]
    rfl

theorem compress8_lt (w : ℕ) : compress8 w < 2^256 := by
  exact Nat.and_lt_two_pow _ (show laneMask (2*128) < 2^256 by decide +kernel)

private theorem high_bit {w n i : ℕ} (h : w < 2^n) (hi : n ≤ i) :
    w.testBit i = false :=
  Nat.testBit_eq_false_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hi))

theorem compress8_bit (w : ℕ) (h : w < 2^(8*256)) (i : ℕ) :
    (compress8 w).testBit i = w.testBit (8*i) := by
  let src := fun j : ℕ => w.testBit (8*j)
  have hc : Cut src := fun j hj =>
    high_bit (n := 8*256) (i := 8*j) h (Nat.mul_le_mul_left 8 hj)
  have h0 : Form src 1 (Nat.land w (laneMask 1)) := by
    apply masked_form hc mask1
    intro t r hr
    rw [show r = 0 by omega, add_zero, add_zero]
  have hf : Form src 256 (compress8 w) :=
    join_form (d := 128) hc mask256 (join_form (d := 64) hc mask128
      (join_form (d := 32) hc mask64 (join_form (d := 16) hc mask32
        (join_form (d := 8) hc mask16 (join_form (d := 4) hc mask8
          (join_form (d := 2) hc mask4 (join_form (d := 1) hc mask2 h0)))))))
  by_cases hi : i < 256
  · simpa only [zero_mul, mul_zero, zero_add] using form_get hf 0 i hi
  · exact (source_cut (compress8_lt w) i (by omega)).trans (hc i (by omega)).symm

end PosSplit.BitPoly

/-! Binary words as polynomials over the field with two elements. -/

noncomputable section
namespace PosSplit.BitPoly
open Polynomial Finset

/-- Bit zero is the constant coefficient. -/
def decode (w : ℕ) : R :=
  ∑ i ∈ range (w.log2+1), monomial i (if w.testBit i then 1 else 0)

@[simp] theorem coeff_decode (w i : ℕ) :
    (decode w).coeff i = if w.testBit i then 1 else 0 := by
  have h : w < 2^(w.log2+1) := Nat.lt_log2_self
  by_cases hi : i < w.log2+1
  · simp [decode, Finsupp.single_apply, hi]
  · have hb := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide)
      (le_of_not_gt hi)))
    simp [decode, Finsupp.single_apply, hi, hb]

theorem decode_injective : Function.Injective decode := by
  intro w v h
  apply Nat.eq_of_testBit_eq
  intro i
  have ht := congrArg (fun g : R => g.coeff i) h
  simp only [coeff_decode] at ht
  cases hw : w.testBit i <;> cases hv : v.testBit i <;> simp_all

theorem decode_xor (w v : ℕ) : decode (w ^^^ v) = decode w + decode v := by
  ext i
  rw [coeff_add, coeff_decode, coeff_decode, coeff_decode, Nat.testBit_xor]
  cases w.testBit i <;> cases v.testBit i <;> decide

@[simp] theorem decode_zero : decode 0 = 0 := by
  ext i
  simp

@[simp] theorem decode_one : decode 1 = 1 := by
  ext i
  simp [coeff_one, Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem decode_shiftLeft (w k : ℕ) : decode (w <<< k) = X^k * decode w := by
  ext i
  by_cases h : i < k
  · rw [coeff_decode, Nat.testBit_shiftLeft, coeff_X_pow_mul']
    simp [h.not_ge]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [add_comm k j, coeff_X_pow_mul]
    simp [Nat.testBit_shiftLeft]

theorem decode_two_pow (k : ℕ) : decode (2^k) = X^k := by
  simpa [Nat.shiftLeft_eq] using decode_shiftLeft 1 k

theorem decode_degree {w n : ℕ} (hl : 2^n ≤ w) (hu : w < 2^(n+1)) :
    (decode w).Monic ∧ (decode w).natDegree = n := by
  have hw : w ≠ 0 := (lt_of_lt_of_le (by positivity) hl).ne'
  have he : w.log2 = n := le_antisymm (le_of_not_gt fun h => hu.not_ge ((Nat.le_log2 hw).mp h)) ((Nat.le_log2 hw).mpr hl)
  have h : (decode w).coeff n = 1 := by simp [←he, Nat.testBit_log2 hw]
  have ht : (decode w).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_) (by simp [h])
    intro i hi
    have hb := Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right (by decide) hi))
    simp [hb]
  refine ⟨?_, ht⟩
  change (decode w).coeff (decode w).natDegree = 1
  rwa [ht]

end PosSplit.BitPoly

end

/-! For squarefree divisors of a Frobenius polynomial, a single nonzero
remainder suffices for the irreducibility check. -/

namespace PosSplit.BitPoly
open Polynomial

private theorem dvd_of_sqfree {G H : R} (hs : Squarefree G)
    (h : ∀ P : R, Irreducible P → P ∣ G → P ∣ H) : G ∣ H := by
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hs.ne_zero
  | unit u hu => exact hu.dvd
  | mul z p _ hp ih =>
    have hc : IsCoprime p z := hp.coprime_iff_not_dvd.mpr fun hd =>
      hp.not_isUnit (hs p (mul_dvd_mul_left p hd))
    exact hc.mul_dvd (h p hp (dvd_mul_right _ _))
      (ih hs.of_mul_right (fun f hf hd => h f hf (dvd_mul_of_dvd_right hd p)))

theorem irreducible_of_nondvd {n : ℕ} {G : R}
    (hn : 0 < n) (hn' : n ≤ 255) (hd : G.natDegree = n)
    (hfin : G ∣ X^(2^n) - X)
    (hco : ¬ G ∣ (((points n).map fun j => (X : R)^(2^j) - X).prod)) :
    Irreducible G := by
  have hs : ((X : R)^(2^n) - X).Separable := by
    have hz : (((2^n : ℕ) : F)) = 0 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show (2:F) = 0 by decide, zero_pow hn.ne']
    rw [Separable, map_sub, derivative_X_pow, hz, map_zero, zero_mul, derivative_X,
      zero_sub]
    exact isCoprime_one_right.neg_right
  by_contra hi
  apply hco
  apply dvd_of_sqfree (hs.of_dvd hfin).squarefree
  intro P hp hpG
  have hdeg : P.natDegree ∣ n := hp.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (by
    rw [show Nat.card F = 2 from Nat.card_zmod _]
    exact hpG.trans hfin)
  have hne : P.natDegree ≠ n := by
    intro he
    exact hi ((associated_of_dvd_of_natDegree_le hpG
      (ne_zero_of_natDegree_gt (hd.symm ▸ hn)) (by omega)).irreducible hp)
  obtain ⟨p, hpr, hpn, hpd⟩ := Nat.exists_prime_and_dvd_and_dvd_div hdeg hne
  have hdvd := hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hpd
  rw [show Nat.card F = 2 from Nat.card_zmod _] at hdvd
  exact hdvd.trans (List.dvd_prod (List.mem_map.mpr
    ⟨n / p, mem_points hn hn' hpr hpn, rfl⟩))

end PosSplit.BitPoly

/-! Binary gcd checks for polynomial words.  Removing the low zero bits removes
only factors of X, which are coprime to the odd pivot. -/

namespace PosSplit.BitPoly
open Polynomial

def trim (t : Nat) : Nat := Nat.div (Nat.mul 2 t) (Nat.add (Nat.xor t (Nat.sub t 1)) 1)
def fastAux : Nat → Nat → Nat → Bool := Nat.rec (fun _ _ => false) (fun _ recFn x y =>
    bif Nat.beq y 0 then Nat.beq x 1 else
      let z := trim y
      bif Nat.ble x z then recFn x (Nat.xor x z)
      else recFn z (Nat.xor x z)
)
def fastCo (n x y : Nat) : Bool := ((x &&& 1) == 1) && fastAux (2*n + 2) x y

private theorem trim_even {a : ℕ} (ha : 0 < a) : trim (2*a) = trim a := by
  have h : 2*a ^^^ (2*a-1) = 2 * (a ^^^ (a-1)) + 1 := by
    rw [show 2*a-1 = 2*(a-1)+1 by omega, ← Nat.bit_false_apply, ← Nat.bit_true_apply,
      Nat.xor_bit]
    rfl
  change 2 * (2*a) / ((2*a ^^^ (2*a-1)) + 1) = 2*a / ((a ^^^ (a-1))+1)
  rw [h, show 2 * (a ^^^ (a - 1)) + 1 + 1 = 2 * ((a ^^^ (a - 1)) + 1) by omega,
    Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

private theorem trim_odd (a : ℕ) : trim (2*a+1) = 2*a+1 := by
  have h : (2*a+1) ^^^ (2*a) = 1 := by
    rw [← Nat.bit_true_apply, ← Nat.bit_false_apply, Nat.xor_bit, Nat.xor_self]
    rfl
  change 2 * (2*a+1) / (((2*a+1) ^^^ (2*a+1-1)) + 1) = 2*a+1
  rw [Nat.add_sub_cancel, h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem trim_spec {y : ℕ} (hy : y ≠ 0) :
    Odd (trim y) ∧ ∃ k, decode y = X^k * decode (trim y) := by
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    rcases Nat.even_or_odd y with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [← two_mul] at hy ⊢
      obtain ⟨ho, k, h⟩ := ih a (by omega) (by omega)
      rw [trim_even (by omega)]
      refine ⟨ho, k+1, ?_⟩
      rw [show 2*a = a <<< 1 by simp [Nat.shiftLeft_eq, mul_comm],
        decode_shiftLeft, pow_one, h, pow_succ', mul_assoc]
    · rw [trim_odd]
      exact ⟨⟨a,rfl⟩, 0, by simp⟩

private theorem coprime_X_of_odd {x : ℕ} (hx : Odd x) : IsCoprime (decode x) X := by
  apply IsCoprime.symm
  apply irreducible_X.coprime_iff_not_dvd.mpr
  rw [X_dvd_iff, coeff_decode]
  have hb : x.testBit 0 = true := by simp [Nat.testBit_zero, Nat.odd_iff.mp hx]
  simp [hb]

private theorem fastAux_sound (k x y : ℕ) (hx : Odd x) (h : fastAux k x y = true) :
    IsCoprime (decode x) (decode y) := by
  induction k generalizing x y with
  | zero => contradiction
  | succ k ih =>
    change (bif Nat.beq y 0 then Nat.beq x 1 else
      bif Nat.ble x (trim y) then fastAux k x (x ^^^ trim y)
      else fastAux k (trim y) (x ^^^ trim y)) = true at h
    by_cases hy : y = 0
    · subst y
      have hx1 := Nat.eq_of_beq_eq_true (show Nat.beq x 1 = true from h)
      rw [hx1, decode_one]
      exact isCoprime_one_left
    have hh : Nat.beq y 0 = false := by
      cases he : Nat.beq y 0
      · rfl
      · exact (hy (Nat.eq_of_beq_eq_true he)).elim
    rw [hh, Bool.cond_false] at h
    obtain ⟨ho, i, hi⟩ := trim_spec hy
    rw [hi]
    refine (coprime_X_of_odd hx).pow_right.mul_right ?_
    cases hle : Nat.ble x (trim y)
    · rw [hle, Bool.cond_false] at h
      have hc := ih _ _ ho h
      rw [decode_xor] at hc
      apply IsCoprime.symm
      apply IsCoprime.of_add_mul_left_right (z := 1)
      simpa only [mul_one] using hc
    · rw [hle, Bool.cond_true] at h
      have hc := ih _ _ hx h
      rw [decode_xor] at hc
      apply IsCoprime.of_mul_add_left_right (z := 1)
      simpa only [mul_one] using hc

theorem fastCo_sound {n x y : ℕ} (h : fastCo n x y = true) :
    IsCoprime (decode x) (decode y) := by
  obtain ⟨hx, ha⟩ := Bool.and_eq_true_iff.mp h
  apply fastAux_sound _ _ _ _ ha
  rw [Nat.odd_iff]
  simpa [Nat.and_one_is_mod] using hx

end PosSplit.BitPoly

/-! Polynomial multiplication by Kronecker substitution.

Only one bit per byte is used in each input. If one input has at most 255 bits
set then no base-256 digit of the product can overflow. Reading the low bit of
each byte gives multiplication over the field of two elements.
-/

namespace PosSplit.BitPoly
open Polynomial Finset

/-- Mask selecting the least significant bit of each of the first n bytes. -/
def mask (n : ℕ) : ℕ := (2^(8*n) - 1) / 255

/-- An integer with at most one bit (the low bit) in each of n bytes. -/
def Sparse (n w : ℕ) : Prop :=
  ∀ i : ℕ, w.testBit i = true → i % 8 = 0 ∧ i < 8*n

theorem mask_bit (n i : ℕ) :
    (mask n).testBit i = true ↔ i % 8 = 0 ∧ i < 8*n := by
  induction n generalizing i with
  | zero => simp [mask]
  | succ n ih =>
    have h : 255 * mask n + 1 = 2^(8*n) := by
      have hh : 255 ∣ 2^(8*n) - 1 := by
        rw [pow_mul]
        have hx := Nat.sub_dvd_pow_sub_pow (2^8) 1 n
        rw [one_pow] at hx
        exact hx
      have hp : 0 < 2^(8*n) := by positivity
      unfold mask
      rw [Nat.mul_div_cancel' hh, Nat.sub_add_cancel hp]
    have hs : mask (n+1) = 2^8 * mask n + 1 := by
      conv_lhs => rw [mask, Nat.mul_succ, pow_add, ← h]
      omega
    rw [hs, Nat.testBit_two_pow_mul_add (mask n) (by decide : 1 < 2^8)]
    split_ifs with hi
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    · rw [ih]
      omega

theorem sparse_and_mask (w n : ℕ) : Sparse n (w &&& mask n) := by
  intro i hi
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  exact (mask_bit n i).mp hi.2

theorem Sparse.lt {n w : ℕ} (h : Sparse n w) : w < 2^(8*n) := by
  refine Nat.lt_pow_two_of_testBit w ?_
  intro i hi
  exact Bool.eq_false_iff.mpr fun he => hi.not_gt (h i he).2

theorem Sparse.xor {n w v : ℕ} (hw : Sparse n w) (hv : Sparse n v) :
    Sparse n (w ^^^ v) := by
  intro i hi
  rw [Nat.testBit_xor] at hi
  by_cases h : w.testBit i = true
  · exact hw i h
  · exact hv i (by simpa [Bool.eq_false_iff.mpr h] using hi)

theorem sparse_pow {n i : ℕ} (hi : i < n) : Sparse n (2^(8*i)) := by
  intro j hj
  simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hj
  subst j
  omega

noncomputable section

/-- The ordinary natural polynomial of the selected bits. -/
private def lanes (w : ℕ) : ℕ[X] :=
  ∑ i ∈ range (w.log2+1), monomial i (if w.testBit (8*i) then 1 else 0)

private theorem coeff_lanes (w i : ℕ) :
    (lanes w).coeff i = if w.testBit (8*i) then 1 else 0 := by
  by_cases h : i < w.log2+1
  · simp [lanes, Finsupp.single_apply, h]
  · have hb : w.testBit (8*i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [lanes, Finsupp.single_apply, h, hb]

/-- Read the least significant bit of each byte as a binary polynomial. -/
def unpack (w : ℕ) : R := (lanes w).map (Nat.castRingHom F)

@[simp] theorem coeff_unpack (w i : ℕ) :
    (unpack w).coeff i = if w.testBit (8*i) then 1 else 0 := by
  rw [unpack, coeff_map, coeff_lanes]
  split <;> simp

@[simp] theorem unpack_one : unpack 1 = 1 := by
  ext i
  simp [coeff_one, Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem unpack_pow (i : ℕ) : unpack (2^(8*i)) = X^i := by
  ext j
  simp [coeff_X_pow, Nat.testBit_two_pow, eq_comm]

theorem unpack_xor (w v : ℕ) : unpack (w ^^^ v) = unpack w + unpack v := by
  ext i
  simp only [coeff_unpack, coeff_add, Nat.testBit_xor]
  cases w.testBit (8*i) <;> cases v.testBit (8*i) <;> decide

private theorem byte_eval (f : ℕ[X]) (hf : ∀ j, f.coeff j < 256) (i : ℕ) :
    f.eval 256 / 256^i % 256 = f.coeff i := by
  have hd := congrArg (fun g : ℕ[X] => g.eval 256) f.divX_mul_X_add
  simp only [eval_add, eval_mul, eval_X, eval_C] at hd
  have h₀ := hf 0
  induction i generalizing f with
  | zero => rw [pow_zero, Nat.div_one]; omega
  | succ i ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have he : f.eval 256 / 256 = f.divX.eval 256 := by omega
    rw [he, ih f.divX, coeff_divX]
    · intro j; rw [coeff_divX]; exact hf _
    · simpa only [eval_add, eval_mul, eval_X, eval_C] using
        congrArg (fun g : ℕ[X] => g.eval 256) f.divX.divX_mul_X_add
    · rw [coeff_divX]; exact hf _

private theorem eval_bit (f : ℕ[X]) (hf : ∀ j, f.coeff j < 256) (i : ℕ) :
    (f.eval 256).testBit i = (f.coeff (i/8)).testBit (i % 8) := by
  rw [← byte_eval f hf, show (256:ℕ) = 2^8 by decide, ← pow_mul, ← Nat.shiftRight_eq_div_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, add_comm (8*(i/8)), Nat.mod_add_div i 8]
  simp [Nat.mod_lt _ (by decide : 0 < 8)]

private theorem eval_lanes {w n : ℕ} (h : Sparse n w) : (lanes w).eval 256 = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hb (j : ℕ) : (lanes w).coeff j < 256 := by rw [coeff_lanes]; split <;> decide
  rw [eval_bit _ hb, coeff_lanes]
  by_cases he : i % 8 = 0
  · have hi : 8*(i/8) = i := by omega
    rw [he, hi]
    cases w.testBit i <;> decide
  · have hw : w.testBit i = false := Bool.eq_false_iff.mpr fun hi => he (h i hi).1
    rw [hw]
    split
    · exact Bool.eq_false_iff.mpr fun hc => he (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hc)
    · simp

private theorem coeff_product_bound {n w : ℕ} (hn : n ≤ 255) (hw : Sparse n w)
    (v i : ℕ) : (lanes w * lanes v).coeff i < 256 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ j ∈ range (i+1), if j < n then (1 : ℕ) else 0 := by
      apply sum_le_sum
      intro j _
      simp only [coeff_lanes]
      by_cases h : j < n
      · split_ifs <;> omega
      · have he : w.testBit (8*j) = false := Bool.eq_false_iff.mpr fun h' => by
          have := (hw _ h').2
          omega
        simp [he, h]
    _ ≤ n := by
      rw [sum_boole, Nat.cast_id]
      refine (card_le_card (t := range n) ?_).trans (card_range n).le
      exact fun j hj => mem_range.mpr (mem_filter.mp hj).2
    _ < 256 := by omega

/-- The byte lanes in a product have no carries when one input has at most
255 possible nonzero bits. -/
theorem unpack_mul {n m w v : ℕ} (hn : n ≤ 255) (hw : Sparse n w) (hv : Sparse m v) :
    unpack (w * v) = unpack w * unpack v := by
  let f := lanes w * lanes v
  have hf := coeff_product_bound hn hw v
  have he : f.eval 256 = w*v := by rw [show f = _ by rfl, eval_mul, eval_lanes hw, eval_lanes hv]
  change unpack (w*v) = (lanes w).map _ * (lanes v).map _
  rw [← Polynomial.map_mul]
  ext i
  rw [coeff_unpack, coeff_map, ← he, eval_bit f hf, Nat.mul_div_cancel_left _ (by decide : 0<8),
    Nat.mul_mod_right, Nat.testBit_zero]
  change (if decide (f.coeff i % 2 = 1) = true then (1 : F) else 0) = ((f.coeff i : ℕ) : F)
  rw [← ZMod.natCast_mod (f.coeff i) 2]
  rcases Nat.mod_two_eq_zero_or_one (f.coeff i) with h|h <;> simp [h]

theorem Sparse.lt_tight {n w : ℕ} (h : Sparse n w) : w < 2^(8*n-7) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  refine Bool.eq_false_iff.mpr fun he => ?_
  obtain ⟨h₁,h₂⟩ := h _ he
  omega

theorem Sparse.mul_lt {n w v : ℕ} (hn : 0 < n) (hw : Sparse n w) (hv : Sparse (n+1) v) :
    w*v < 2^(8*(2*n)) := by
  have h := Nat.mul_lt_mul_of_lt_of_lt hw.lt_tight hv.lt_tight
  rw [← pow_add] at h
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem coeff_mask (w n i : ℕ) :
    (unpack (w &&& mask n)).coeff i = if i < n then (unpack w).coeff i else 0 := by
  simp only [coeff_unpack, Nat.testBit_and, Bool.and_eq_true, mask_bit]
  by_cases hi : i < n
  · simp [hi]
  · simp [hi]

theorem unpack_mask_dvd (w n : ℕ) :
    (X:R)^n ∣ unpack (w &&& mask n) - unpack w := by
  rw [X_pow_dvd_iff]
  intro i hi
  simp only [coeff_sub, coeff_mask, hi, ite_true, sub_self]

theorem unpack_mask_eq {w n : ℕ} (hw : w < 2^(8*n)) :
    unpack (w &&& mask n) = unpack w := by
  ext i
  rw [coeff_mask]
  split_ifs with hi
  · rfl
  · have hb := Nat.testBit_lt_two_pow (hw.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : 8*n ≤ 8*i)))
    simp [hb]

theorem unpack_shift {w n : ℕ} (hw : w < 2^(8*(2*n))) (hd : (X:R)^n ∣ unpack w) :
    X^n * unpack ((w >>> (8*n)) &&& mask n) = unpack w := by
  ext i
  rw [coeff_X_pow_mul']
  split_ifs with hi
  · rw [coeff_mask]
    by_cases hu : i-n < n
    · rw [ite_eq_left hu, coeff_unpack, coeff_unpack, Nat.testBit_shiftRight]
      rw [show 8*n + 8*(i-n) = 8*i by omega]
    · have hb := Nat.testBit_lt_two_pow (hw.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : 8*(2*n) ≤ 8*i)))
      simp [hb, hu]
  · exact (X_pow_dvd_iff.mp hd i (lt_of_not_ge hi)).symm

end
end PosSplit.BitPoly

/-! A binary polynomial test for the finite certificates. All check computations
are on natural numbers, with the low bit of each byte used as one coefficient. -/

namespace PosSplit.BitPoly

/-- Guess the inverse of g modulo X^n by eight precision doublings.
The checker verifies the result independently. -/
def guess (n g : ℕ) : ℕ :=
  let m := mask n
  let step := fun (x : ℕ) => Nat.land (Nat.mul (Nat.land (Nat.mul x x) m) g) m
  step (step (step (step (step (step (step (step 1)))))))

/-- Product divided by X^n modulo g, using the checked reciprocal a. -/
def mont (n g a x y : ℕ) : ℕ :=
  let z := Nat.land (Nat.mul x y) (mask (2*n))
  let t := Nat.land (Nat.mul z a) (mask n)
  Nat.land (Nat.shiftRight (Nat.xor z (Nat.mul t g)) (8*n)) (mask n)

/-- Use groups of eight to reduce recursion overhead in the kernel. -/
def oct (f : ℕ → ℕ) (x : ℕ) : ℕ := f (f (f (f (f (f (f (f x)))))))

def repeatNat (f : ℕ → ℕ) (x k : ℕ) : ℕ := Nat.rec x (fun _ y => f y) k

def advance (n g a x k : ℕ) : ℕ :=
  let f := fun y => mont n g a y y
  repeatNat f (repeatNat (oct f) x (k/8)) (k % 8)

def initial (n : ℕ) : ℕ := 2^(8*(n-1))

/-- Accumulate the product of all the tests in q and check it for nonvanishing.
Here x is a Montgomery representative of the i-th Frobenius power of X⁻¹. -/
def probe (n g a : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], i, x, q =>
    i ≤ n && advance n g a x (n-i) == initial n && 0 < q
  | j::js, i, x, q =>
    i ≤ j &&
    let y := advance n g a x (j-i)
    probe n g a js j y (mont n g a q (Nat.xor y (initial n)))

/-- A sufficient test for the packed binary word G to be irreducible of degree n. -/
def check (n G : ℕ) : Bool :=
  0 < n && n ≤ 255 && 2^n ≤ G && G < 2^(n+1) && G.testBit 0 &&
    let g := encode8 G
    let a := guess n g
    (Nat.land (Nat.mul a g) (mask n) == 1) && probe n g a (points n) 0 (initial n) 1

end PosSplit.BitPoly

/-! Soundness of the finite binary irreducibility checks.
The Montgomery radix is X^n. The initial value X^(n-1) therefore represents
X⁻¹. After i squarings the representative r satisfies r X^(2^i) ≡ X^n.
-/

namespace PosSplit.BitPoly
open Polynomial

private theorem sparse_encode {G n : ℕ} (hn : n ≤ 255) (h : G < 2^(n+1)) :
    Sparse (n+1) (encode8 G) := by
  have hu : G < 2^256 := h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  intro i hi
  rw [encode8_bit hu, Bool.and_eq_true, decide_eq_true_eq] at hi
  refine ⟨hi.1, ?_⟩
  by_contra! hl
  have hz := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide)
    (by omega : n+1 ≤ i/8)))
  simp [hz] at hi

private theorem unpack_encode {G : ℕ} (h : G < 2^256) : unpack (encode8 G) = decode G := by
  ext i
  simp [encode8_bit h]

/-- Facts about the modulus and its verified reciprocal. -/
private structure Key (n G g a : ℕ) : Prop where
  hn : 0 < n
  hu : n ≤ 255
  hg : Sparse (n+1) g
  he : unpack g = decode G
  co : IsCoprime (decode G) X
  ha : Sparse n a
  inv : a*g &&& mask n = 1

private theorem mont_sparse (n g a x y : ℕ) : Sparse n (mont n g a x y) :=
  sparse_and_mask _ n

variable {n G g a x y : ℕ}

private theorem Key.mul (key : Key n G g a) (hx : Sparse n x) (hy : Sparse n y) :
    decode G ∣ X^n * unpack (mont n g a x y) - unpack x * unpack y := by
  let z := x*y &&& mask (2*n)
  let t := z*a &&& mask n
  have hz : Sparse (2*n) z := sparse_and_mask _ _
  have ht : Sparse n t := sparse_and_mask _ _
  have hxy : x*y < 2^(8*(2*n)) := by
    have h := Nat.mul_lt_mul_of_lt_of_lt hx.lt hy.lt
    rw [← pow_add, show 8*n + 8*n = 8*(2*n) by omega] at h
    exact h
  have he : unpack z = unpack x * unpack y :=
    (unpack_mask_eq hxy).trans (unpack_mul key.hu hx hy)
  have hi := unpack_mask_dvd (a*g) n
  rw [key.inv, unpack_one, unpack_mul key.hu key.ha key.hg] at hi
  have hc : (X:R)^n ∣ unpack t - unpack a * unpack z := by
    rw [← unpack_mul key.hu key.ha hz, mul_comm a z]
    exact unpack_mask_dvd _ _
  have hd : (X:R)^n ∣ unpack (z ^^^ (t*g)) := by
    rw [unpack_xor, unpack_mul key.hu ht key.hg, add_comm, ← CharTwo.sub_eq_add]
    convert dvd_sub (dvd_mul_of_dvd_left hc (unpack g)) (dvd_mul_of_dvd_left hi (unpack z))
      using 1
    ring
  have hm := unpack_shift (Nat.xor_lt_two_pow hz.lt (ht.mul_lt key.hn key.hg)) hd
  change (X:R)^n * unpack (mont n g a x y) = _ at hm
  rw [hm, unpack_xor, unpack_mul key.hu ht key.hg, he, add_sub_cancel_left, key.he]
  exact dvd_mul_left _ _

private theorem repeatNat_eq (f : ℕ → ℕ) (x k : ℕ) : repeatNat f x k = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

private theorem advance_eq (n g a x k : ℕ) :
    advance n g a x k = (fun y => mont n g a y y)^[k] x := by
  have he (f : ℕ → ℕ) : oct f = f^[8] := rfl
  unfold advance
  dsimp only
  rw [repeatNat_eq, repeatNat_eq, he, ← Function.iterate_mul, ← Function.iterate_add_apply,
    Nat.mod_add_div]

private def State (n G i x : ℕ) : Prop :=
  Sparse n x ∧ decode G ∣ unpack x * X^(2^i) - X^n

private theorem start (n G : ℕ) (hn : 0 < n) : State n G 0 (initial n) := by
  refine ⟨sparse_pow (by omega : n-1 < n), ?_⟩
  rw [initial, unpack_pow, pow_zero, pow_one, ← pow_succ, Nat.sub_add_cancel hn, sub_self]
  exact dvd_zero _

private theorem Key.step (key : Key n G g a) {i : ℕ} (hx : State n G i x) :
    State n G (i+1) (mont n g a x x) := by
  refine ⟨mont_sparse _ _ _ _ _, key.co.pow_right.dvd_of_dvd_mul_left (y := X^n) ?_⟩
  rw [pow_succ, pow_mul]
  have h := key.mul hx.1 hx.1
  convert dvd_add (dvd_mul_of_dvd_left h (((X:R)^(2^i))^2))
    (dvd_mul_of_dvd_left hx.2 (unpack x * X^(2^i) + X^n)) using 1
  ring

private theorem Key.move (key : Key n G g a) {i j : ℕ} (hij : i ≤ j)
    (hx : State n G i x) : State n G j (advance n g a x (j-i)) := by
  rw [advance_eq]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact key.step (ih (by omega))

private theorem unpack_nondvd {q : ℕ} (hd : (decode G).natDegree = n) (hn : 0 < n)
    (hq : Sparse n q) (hp : 0 < q) : ¬ decode G ∣ unpack q := by
  have he : unpack q ≠ 0 := by
    intro hz
    have hb := Nat.testBit_log2 hp.ne'
    have hw : 8*(q.log2/8) = q.log2 := by have := (hq _ hb).1; omega
    have ht := congrArg (fun f : R => f.coeff (q.log2/8)) hz
    simp [hw, hb] at ht
  have hu : (unpack q).natDegree ≤ n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have hb : q.testBit (8*i) = false := Bool.eq_false_iff.mpr fun ht => by
      have := (hq _ ht).2
      omega
    simp [hb]
  intro h
  have hl := natDegree_le_of_dvd h he
  omega

private theorem Key.pass (key : Key n G g a) {i q : ℕ} (hx : State n G i x)
    (hq : Sparse n q) {P : R}
    (hc : ¬ decode G ∣ unpack (mont n g a q (x ^^^ initial n)) * P) :
    ¬ decode G ∣ unpack q * ((X^(2^i) - X)*P) := by
  intro hd
  have hz := key.mul hq (hx.1.xor (start n G key.hn).1)
  rw [unpack_xor, ← CharTwo.sub_eq_add] at hz
  have h₀ := (start n G key.hn).2
  rw [pow_zero, pow_one] at h₀
  apply hc
  apply (key.co.pow_right (n := n)).dvd_of_dvd_mul_left
  apply key.co.dvd_of_dvd_mul_left
  convert dvd_sub
      (dvd_add (dvd_mul_of_dvd_left hz ((X:R)*P)) (dvd_mul_of_dvd_left hx.2 (unpack q*P)))
      (dvd_add (dvd_mul_of_dvd_left hd (unpack x)) (dvd_mul_of_dvd_left h₀ (unpack q*P)))
    using 1
  ring

private theorem Key.finish (key : Key n G g a) (hx : State n G n (initial n)) :
    decode G ∣ X^(2^n) - X := by
  apply key.co.pow_right.dvd_of_dvd_mul_left (y := X^(n-1))
  rw [mul_sub, ← pow_succ, Nat.sub_add_cancel key.hn, ← unpack_pow]
  exact hx.2

private theorem Key.probe_sound (key : Key n G g a) (hd : (decode G).natDegree = n)
    (js : List ℕ) {i q : ℕ} (hx : State n G i x) (hq : Sparse n q)
    (h : probe n g a js i x q = true) :
    decode G ∣ X^(2^n) - X ∧
      ¬decode G ∣ unpack q * (js.map fun j => (X:R)^(2^j)-X).prod := by
  induction js generalizing i x q with
  | nil =>
    simp only [probe, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hi,he⟩,hp⟩ := h
    have hy := key.move hi hx
    rw [he] at hy
    refine ⟨key.finish hy, ?_⟩
    rw [List.map_nil, List.prod_nil, mul_one]
    exact unpack_nondvd hd key.hn hq hp
  | cons j js ih =>
    rw [probe, Bool.and_eq_true, decide_eq_true_eq] at h
    have hy := key.move h.1 hx
    obtain ⟨hf,hc⟩ := ih hy (mont_sparse _ _ _ _ _) h.2
    exact ⟨hf,key.pass hy hq hc⟩

/-- A successful numerical test proves membership in the exact finite set of
monic irreducibles of degree n used by the splitting construction. -/
theorem check_sound {n G : ℕ} (h : check n G = true) : decode G ∈ primes n := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn,hu⟩,hl⟩,hr⟩,hb⟩,hinv,hp⟩ := h
  have hg : G < 2^256 := hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : IsCoprime (decode G) X := by
    apply IsCoprime.symm
    apply irreducible_X.coprime_iff_not_dvd.mpr
    simp [X_dvd_iff, hb]
  have key : Key n G (encode8 G) (guess n (encode8 G)) :=
    ⟨hn,hu,sparse_encode hu hr,unpack_encode hg,hc,sparse_and_mask _ n,hinv⟩
  have he : Sparse n 1 := by simpa using sparse_pow (i := 0) hn
  have hd := decode_degree hl hr
  obtain ⟨hfin,hco⟩ := key.probe_sound hd.2 _ (start n G hn) he hp
  rw [unpack_one, one_mul] at hco
  exact mem_primes.mpr ⟨mem_monics.mpr hd, irreducible_of_nondvd hn hu hd.2 hfin hco⟩

end PosSplit.BitPoly
