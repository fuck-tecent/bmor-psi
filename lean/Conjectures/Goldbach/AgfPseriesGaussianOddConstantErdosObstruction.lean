import Mathlib

namespace SpiralObstruction

-- Coefficient recursion adapted from Conjectures.Goldbach.PowerSeriesTwoIrreduciblesIff.
lemma split_series (g : PowerSeries GaussianInt) (a b : GaussianInt)
    (h0 : PowerSeries.coeff 0 g = a * b)
    (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) (hbez : IsCoprime a b) :
    ¬ Irreducible g := by
  obtain ⟨u, v, huv⟩ := hbez
  rw [mul_comm u, mul_comm v] at huv
  let step : ℕ → (ℕ → GaussianInt × GaussianInt) → (ℕ → GaussianInt × GaussianInt) := fun m prev =>
    let s : GaussianInt := ∑ i ∈ Finset.range m, (prev (i + 1)).1 * (prev (m - i)).2
    let c : GaussianInt := PowerSeries.coeff (m + 1) g - s
    fun k => if k = m + 1 then (v * c, u * c) else prev k
  let seq : ℕ → (ℕ → GaussianInt × GaussianInt) := Nat.rec (fun _ => (a, b)) step
  let AB : ℕ → GaussianInt × GaussianInt := fun n => seq n n
  have hseq_stable : ∀ n k, k ≤ n → seq n k = AB k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rfl
    | succ m ih =>
      intro k hk
      by_cases hkm : k = m + 1
      · subst hkm; rfl
      · have hle : k ≤ m := by omega
        change (if k = m + 1 then _ else seq m k) = AB k
        rw [ite_eq_right (fun h => absurd h hkm)]
        exact ih k hle
  have hAB0 : AB 0 = (a, b) := rfl
  have hAB_succ : ∀ m : ℕ,
      let s : GaussianInt := ∑ i ∈ Finset.range m, (AB (i + 1)).1 * (AB (m - i)).2
      let c : GaussianInt := PowerSeries.coeff (m + 1) g - s
      AB (m + 1) = (v * c, u * c) := by
    intro m
    change (if m + 1 = m + 1 then _ else seq m (m + 1)) = _
    simp only [↓reduceIte]
    have hs_eq :
        ∑ i ∈ Finset.range m, (seq m (i + 1)).1 * (seq m (m - i)).2 =
        ∑ i ∈ Finset.range m, (AB (i + 1)).1 * (AB (m - i)).2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi_lt : i < m := Finset.mem_range.mp hi
      rw [hseq_stable m (i + 1) (by omega), hseq_stable m (m - i) (by omega)]
    change (v * (PowerSeries.coeff (m + 1) g -
        ∑ i ∈ Finset.range m, (seq m (i + 1)).1 * (seq m (m - i)).2),
      u * (PowerSeries.coeff (m + 1) g -
        ∑ i ∈ Finset.range m, (seq m (i + 1)).1 * (seq m (m - i)).2)) = _
    rw [hs_eq]
  let A : PowerSeries GaussianInt := PowerSeries.mk (fun n => (AB n).1)
  let B : PowerSeries GaussianInt := PowerSeries.mk (fun n => (AB n).2)
  have hmul : g = A * B := by
    ext1 n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [A, B, hAB0, h0]
    | succ m =>
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [A, B, PowerSeries.coeff_mk, Nat.sub_self, Nat.sub_zero]
      have hsub : ∀ i ∈ Finset.range m, m + 1 - (i + 1) = m - i := fun i _ => by omega
      have hmid :
          ∑ i ∈ Finset.range m, (AB (i + 1)).1 * (AB (m + 1 - (i + 1))).2 =
          ∑ i ∈ Finset.range m, (AB (i + 1)).1 * (AB (m - i)).2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hsub i hi]
      rw [hmid]
      have hsucc := hAB_succ m
      have hA1 : (AB (m + 1)).1 = v * (PowerSeries.coeff (m + 1) g -
          ∑ i ∈ Finset.range m, (AB (i + 1)).1 * (AB (m - i)).2) := congrArg Prod.fst hsucc
      have hB1 : (AB (m + 1)).2 = u * (PowerSeries.coeff (m + 1) g -
          ∑ i ∈ Finset.range m, (AB (i + 1)).1 * (AB (m - i)).2) := congrArg Prod.snd hsucc
      have hA0 : (AB 0).1 = a := congrArg Prod.fst hAB0
      have hB0 : (AB 0).2 = b := congrArg Prod.snd hAB0
      rw [hA1, hB1, hA0, hB0]
      set S := ∑ i ∈ Finset.range m, (AB (i + 1)).1 * (AB (m - i)).2
      calc PowerSeries.coeff (m + 1) g
          = S + (a * u + b * v) * (PowerSeries.coeff (m + 1) g - S) := by rw [huv]; ring
        _ = S + a * (u * (PowerSeries.coeff (m + 1) g - S)) +
            v * (PowerSeries.coeff (m + 1) g - S) * b := by ring
  intro hirr
  rcases hirr.isUnit_or_isUnit hmul with h | h
  · apply ha
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff] at h
    simpa [A, hAB0] using h
  · apply hb
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff] at h
    simpa [B, hAB0] using h

lemma locked (g : PowerSeries GaussianInt) (hg : Irreducible g)
    (h0 : PowerSeries.coeff 0 g ≠ 0) :
    ∃ (π u : GaussianInt) (k : ℕ), 1 ≤ k ∧ Prime π ∧ IsUnit u ∧ PowerSeries.coeff 0 g = u * π ^ k := by
  have hn : ¬ IsUnit (PowerSeries.coeff 0 g) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.isUnit_iff_constantCoeff]
    exact hg.not_isUnit
  obtain ⟨p, hp, hd⟩ := WfDvdMonoid.exists_irreducible_factor hn h0
  obtain ⟨b, he, hb⟩ :=
    (FiniteMultiplicity.of_not_isUnit hp.not_isUnit h0).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity p (PowerSeries.coeff 0 g) = k at he
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at he
    exact hb (he ▸ hd)
  refine ⟨p, b, k, by omega, hp.prime, ?_, he.trans (mul_comm _ _)⟩
  by_contra h
  exact split_series g _ b he (mt (isUnit_pow_iff hk).mp hp.not_isUnit) h
    (hp.coprime_iff_not_dvd.mpr hb).pow_left hg


-- CRT solution for the divisors below, also zero modulo 23.
def target : GaussianInt := ⟨167055490978987775744145252996710433937620721212909012100552837342440073533022622038531683599562642222680895570697359658764212545822826303798882065308634843741, 167072787437765851805652128607811409488526177488661462518808281914196973050307298814680825548730690614070055994927922788062696493317803846681719432315150658480⟩
def ii : GaussianInt := ⟨0, 1⟩
def b : GaussianInt := ⟨1, 1⟩

lemma units {u : GaussianInt} (hu : IsUnit u) : ∃ t : ℕ, t < 4 ∧ u = ii ^ t := by
  have h := (Zsqrtd.norm_eq_one_iff' (by decide) u).mpr hu
  rw [Zsqrtd.norm_def] at h
  have ha : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg u.im]
  have hb : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg u.re]
  rcases u with ⟨x,y⟩
  change -1 ≤ x ∧ x ≤ 1 at ha
  change -1 ≤ y ∧ y ≤ 1 at hb
  change x*x - -1*y*y = 1 at h
  obtain ⟨hx, hx'⟩ := ha
  obtain ⟨hy, hy'⟩ := hb
  interval_cases x <;> interval_cases y <;> norm_num at h
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

-- If d divides a prime power, its exponent must be odd.
def oddExp (d : GaussianInt) : Prop :=
  ∀ (p : GaussianInt) (e : ℕ), Associated d (p ^ e) → Odd e

lemma oddNorm (d : GaussianInt) (l : ℤ)
    (h : 0 ≤ l ∧ l*l < d.norm ∧ d.norm < (l+1)*(l+1)) : oddExp d := by
  intro p e he
  by_contra hne
  obtain ⟨n, rfl⟩ := Nat.not_odd_iff_even.mp hne
  obtain ⟨u, hu⟩ := he
  rw [pow_add] at hu
  have heq := congrArg Zsqrtd.norm hu
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, (Zsqrtd.norm_eq_one_iff' (by decide) _).mpr u.isUnit, mul_one] at heq
  have hn := GaussianInt.norm_nonneg (p^n)
  rcases le_or_gt (p^n).norm l with hl | hl
  · nlinarith [h.1,h.2.1]
  · have : l+1 ≤ (p^n).norm := by omega
    nlinarith [h.1,h.2.2]

lemma oddPrime (d : GaussianInt) (hd : Prime d) : oddExp d := by
  intro p e he
  by_contra hne
  obtain ⟨n, rfl⟩ := Nat.not_odd_iff_even.mp hne
  have hp := he.irreducible hd.irreducible
  have hu := hp.isUnit_or_isUnit (pow_add p n n)
  exact hp.not_isUnit ((pow_add p n n).symm ▸ (hu.elim id id).mul (hu.elim id id) : IsUnit (p ^ (n+n)))

def red (x : GaussianInt) : GaussianInt := ⟨Int.emod x.re 32, Int.emod x.im 32⟩

lemma redMul {x x' y y' : GaussianInt} (hx : red x = red x') (hy : red y = red y') :
    red (x*y) = red (x'*y') := by
  have a : Int.ModEq 32 x.re x'.re := congrArg Zsqrtd.re hx
  have b' : Int.ModEq 32 x.im x'.im := congrArg Zsqrtd.im hx
  have c : Int.ModEq 32 y.re y'.re := congrArg Zsqrtd.re hy
  have d : Int.ModEq 32 y.im y'.im := congrArg Zsqrtd.im hy
  exact Zsqrtd.ext ((a.mul c).add ((b'.mul_left (-1)).mul d)) ((a.mul d).add (b'.mul c))

lemma redSub {x x' y y' : GaussianInt} (hx : red x = red x') (hy : red y = red y') :
    red (x-y) = red (x'-y') := by
  have a : Int.ModEq 32 x.re x'.re := congrArg Zsqrtd.re hx
  have b' : Int.ModEq 32 x.im x'.im := congrArg Zsqrtd.im hx
  have c : Int.ModEq 32 y.re y'.re := congrArg Zsqrtd.re hy
  have d : Int.ModEq 32 y.im y'.im := congrArg Zsqrtd.im hy
  exact Zsqrtd.ext (a.sub c) (b'.sub d)

lemma redPow {x y : GaussianInt} (h : red x = red y) (n : ℕ) :
    red (x^n) = red (y^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact redMul ih h

lemma periodic {x : GaussianInt} (h : red (x^16) = red 1) (n : ℕ) :
    red (x^n) = red (x^(Nat.mod n 16)) := by
  calc
    _ = red (x^(Nat.mod n 16) * (x^16)^(n/16)) := by rw [← pow_mul, ← pow_add, show Nat.mod n 16 + 16 * (n / 16) = n from Nat.mod_add_div _ _]
    _ = red (x^(Nat.mod n 16) * 1^(n/16)) := redMul rfl (redPow h _)
    _ = _ := by simp

def avoid (d z : GaussianInt) : Bool :=
  decide (red (d^16) = red 1 ∧ red (z^16) = red 1) &&
    (List.range 16).all fun n => (List.range 4).all fun u =>
      decide (red z ≠ red (d^n * ii^u))

def good (y : GaussianInt) : Prop :=
  ∀ (p : GaussianInt) (n : ℕ), Prime p → Associated y (p^n) → False

-- Raise an association to an odd exponent whose eighth power is one modulo 16.
lemma separate {d y z : GaussianInt} (ho : oddExp d) (hd : d ∣ y)
    (hz : red y = red z) (ha : avoid d z = true) : good y := by
  intro p n hp hy
  obtain ⟨e, _, he⟩ := (dvd_prime_pow hp n).mp (hd.trans hy.dvd)
  have hc : Nat.Coprime e 16 := (Nat.coprime_two_right.mpr (ho p e he)).pow_right 4
  have hm : Nat.mod (e^8) 16 = 1 := Nat.ModEq.pow_totient hc
  have hr : Associated (d^(n*e^7)) (y^(e^8)) := by
    apply (he.pow_pow).trans
    rw [← pow_mul, show e * (n * e ^ 7) = n * e ^ 8 by ring, pow_mul]
    exact hy.symm.pow_pow
  obtain ⟨v,hv⟩ := hr
  obtain ⟨u,hu,heu⟩ := units v.isUnit
  rw [heu] at hv
  unfold avoid at ha
  rw [Bool.and_eq_true, decide_eq_true_eq] at ha
  have hneq := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp ha.2 (Nat.mod (n*e^7) 16) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
    u (List.mem_range.mpr hu))
  apply hneq
  calc
    _ = red (z^(e^8)) := by rw [periodic ha.1.2, hm, pow_one]
    _ = red (y^(e^8)) := redPow hz.symm _
    _ = _ := by rw [← hv]; exact redMul (periodic ha.1.1 _) rfl

def z0 : GaussianInt := ⟨29,16⟩

def bp (n : ℕ) : GaussianInt :=
  ⟨Int.ofNat (16 ^ (n / 8)),0⟩ * b ^ Nat.mod n 8

lemma bp_eq (n : ℕ) : bp n = b^n := by
  have hs : b^8 = (16 : ℕ) := by decide
  calc
    _ = ((16 : ℕ) : GaussianInt) ^ (n / 8) * b ^ Nat.mod n 8 := by
      rw [← Nat.cast_pow]
      rfl
    _ = _ := by
      rw [← hs, ← pow_mul, ← pow_add, show 8 * (n / 8) + Nat.mod n 8 = n from Nat.div_add_mod _ _]

def divides (d y : GaussianInt) : Bool :=
  let w : GaussianInt := ⟨(y.re*d.re+y.im*d.im) / d.norm, (y.im*d.re-y.re*d.im) / d.norm⟩
  decide (d * w = y)

lemma divides_true {d y : GaussianInt} (h : divides d y = true) : d ∣ y :=
  ⟨_,(of_decide_eq_true h).symm⟩

def spiral (n t : ℕ) := ii ^ t * bp n

def valid (d : GaussianInt) (p : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  decide (Nat.mod 2880 p = 0) && divides d (bp p - 1) && avoid d z0 &&
    xs.all fun w => decide (w.2 < 4) && divides d (target - spiral w.1 w.2)

-- Bit 4*n+t represents the term i^t times (1+i)^n.
def bits (xs : List (ℕ × ℕ)) : ℕ :=
  xs.foldr (fun w m => 2 ^ (4*w.1+w.2) ||| m) 0

lemma bits_sound (xs : List (ℕ × ℕ)) (i : ℕ) (h : (bits xs).testBit i = true) :
    ∃ w ∈ xs, i = 4*w.1+w.2 := by
  induction xs with
  | nil => simp [bits] at h
  | cons w xs ih =>
    change (2 ^ (4*w.1+w.2) ||| bits xs).testBit i = true at h
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨w,List.mem_cons_self,h.symm⟩
    obtain ⟨v,hv,he⟩ := ih h
    exact ⟨v,List.mem_cons_of_mem _ hv,he⟩

def tile (s v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => v ||| (tile s v n <<< s)

lemma tile_sound (s v n i : ℕ) (h : (tile s v n).testBit i = true) :
    ∃ a q : ℕ, v.testBit a = true ∧ i = a + s*q := by
  induction n generalizing i with
  | zero => simp [tile] at h
  | succ n ih =>
    rw [tile,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨hl, h⟩
    · exact ⟨i,0,h,by simp⟩
    obtain ⟨a,q,ha,he⟩ := ih _ h
    exact ⟨a,q+1,ha,by rw [Nat.mul_add, Nat.mul_one]; omega⟩

def mask (p : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  tile (4*p) (bits xs) (2880 / p)

def safe (m : ℕ) : Prop :=
  ∀ n t : ℕ, 10 ≤ n → t < 4 → m.testBit (4 * Nat.mod n 2880 + t) = true →
    good (target - ii ^ t * b ^ n)

lemma safeOr {x y : ℕ} (hx : safe x) (hy : safe y) : safe (x ||| y) := by
  intro n t hn ht h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (hx n t hn ht) (hy n t hn ht)

lemma safeRow (d : GaussianInt) (p : ℕ) (xs : List (ℕ × ℕ)) (ho : oddExp d)
    (hv : valid d p xs = true) : safe (mask p xs) := by
  intro n t hn ht h
  obtain ⟨a,q,ha,he⟩ := tile_sound _ _ _ _ h
  obtain ⟨⟨r,u⟩,hw,rfl⟩ := bits_sound xs a ha
  unfold valid at hv
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  obtain ⟨⟨⟨hper,hs⟩,hz⟩,hx⟩ := hv
  obtain ⟨hu,hr⟩ := hx _ hw
  change u < 4 at hu
  change 4 * Nat.mod n 2880 + t = 4*r+u+4*p*q at he
  rw [mul_assoc 4 p q] at he
  have htu : t = u := by omega
  subst u
  have hp : p ∣ 2880 := Nat.dvd_of_mod_eq_zero hper
  obtain ⟨l,hl⟩ := hp
  have he' : Nat.mod n 2880 = r + p*q := by omega
  have hn' : n = r + p * (q + l * (n / 2880)) := by
    calc
      _ = Nat.mod n 2880 + 2880 * (n/2880) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [he', show 2880 * (n/2880) = p*l*(n/2880) from congrArg (· * (n/2880)) hl]; ring
  apply separate ho _ _ hz
  · have hd := divides_true hs
    rw [bp_eq] at hd
    have h1 := hd.trans (sub_dvd_pow_sub_pow _ _ (q+l*(n/2880)))
    rw [one_pow] at h1
    have h2 := divides_true hr
    simp only [spiral,bp_eq] at h2
    rw [hn',pow_add,pow_mul]
    convert dvd_sub h2 (dvd_mul_of_dvd_right h1 (ii^t*b^r)) using 1
    ring
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    have hb : red (b^10) = red 0 := by decide +kernel
    have h0 : red (ii^t * b^n) = red 0 := by
      rw [hk,pow_add]
      calc
        _ = red (ii^t * (0 * b^k)) := redMul rfl (redMul hb rfl)
        _ = _ := by simp
    simpa only [sub_zero] using redSub (show red target = red z0 by decide +kernel) h0

-- Each row checks one divisor and its four residue classes.
lemma odd0 : oddExp ⟨2,1⟩ := oddNorm _ 2 (by decide +kernel)

lemma odd1 : oddExp ⟨2,-1⟩ := oddNorm _ 2 (by decide +kernel)

lemma odd2 : oddExp ⟨3,0⟩ := by
  apply oddPrime
  have h : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).mpr (by decide)

lemma odd3 : oddExp ⟨3,-2⟩ := oddNorm _ 3 (by decide +kernel)

lemma odd4 : oddExp ⟨3,2⟩ := oddNorm _ 3 (by decide +kernel)

lemma odd5 : oddExp ⟨4,1⟩ := oddNorm _ 4 (by decide +kernel)

lemma odd6 : oddExp ⟨4,-1⟩ := oddNorm _ 4 (by decide +kernel)

lemma odd7 : oddExp ⟨5,4⟩ := oddNorm _ 6 (by decide +kernel)

lemma odd8 : oddExp ⟨5,-4⟩ := oddNorm _ 6 (by decide +kernel)

lemma odd9 : oddExp ⟨7,0⟩ := by
  apply oddPrime
  have h : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 7).mpr (by decide)

lemma odd10 : oddExp ⟨16,-1⟩ := oddNorm _ 16 (by decide +kernel)

lemma odd11 : oddExp ⟨16,1⟩ := oddNorm _ 16 (by decide +kernel)

lemma odd12 : oddExp ⟨6,-1⟩ := oddNorm _ 6 (by decide +kernel)

lemma odd13 : oddExp ⟨6,1⟩ := oddNorm _ 6 (by decide +kernel)

lemma odd14 : oddExp ⟨10,3⟩ := oddNorm _ 10 (by decide +kernel)

lemma odd15 : oddExp ⟨10,-3⟩ := oddNorm _ 10 (by decide +kernel)

lemma odd16 : oddExp ⟨31,0⟩ := by
  apply oddPrime
  have h : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 31).mpr (by decide)

lemma odd17 : oddExp ⟨11,0⟩ := by
  apply oddPrime
  have h : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 11).mpr (by decide)

lemma odd18 : oddExp ⟨15,4⟩ := oddNorm _ 15 (by decide +kernel)

lemma odd19 : oddExp ⟨15,-4⟩ := oddNorm _ 15 (by decide +kernel)

lemma odd20 : oddExp ⟨6,5⟩ := oddNorm _ 7 (by decide +kernel)

lemma odd21 : oddExp ⟨36,5⟩ := oddNorm _ 36 (by decide +kernel)

lemma odd22 : oddExp ⟨36,-5⟩ := oddNorm _ 36 (by decide +kernel)

lemma odd23 : oddExp ⟨6,-5⟩ := oddNorm _ 7 (by decide +kernel)

lemma odd24 : oddExp ⟨256,-1⟩ := oddNorm _ 256 (by decide +kernel)

lemma odd25 : oddExp ⟨256,1⟩ := oddNorm _ 256 (by decide +kernel)

lemma odd26 : oddExp ⟨8,-3⟩ := oddNorm _ 8 (by decide +kernel)

lemma odd27 : oddExp ⟨8,3⟩ := oddNorm _ 8 (by decide +kernel)

lemma odd28 : oddExp ⟨19,0⟩ := by
  apply oddPrime
  have h : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 19).mpr (by decide)

lemma odd29 : oddExp ⟨241,-60⟩ := oddNorm _ 248 (by decide +kernel)

lemma odd30 : oddExp ⟨241,60⟩ := oddNorm _ 248 (by decide +kernel)

lemma odd31 : oddExp ⟨9,4⟩ := oddNorm _ 9 (by decide +kernel)

lemma odd32 : oddExp ⟨23,-12⟩ := oddNorm _ 25 (by decide +kernel)

lemma odd33 : oddExp ⟨9,-4⟩ := oddNorm _ 9 (by decide +kernel)

lemma odd34 : oddExp ⟨23,12⟩ := oddNorm _ 25 (by decide +kernel)

lemma odd35 : oddExp ⟨331,0⟩ := by
  apply oddPrime
  have h : Fact (Nat.Prime 331) := ⟨by norm_num⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 331).mpr (by decide)

lemma odd36 : oddExp ⟨151,0⟩ := by
  apply oddPrime
  have h : Fact (Nat.Prime 151) := ⟨by norm_num⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 151).mpr (by decide)

lemma odd37 : oddExp ⟨17,-12⟩ := oddNorm _ 20 (by decide +kernel)

lemma odd38 : oddExp ⟨159,116⟩ := oddNorm _ 196 (by decide +kernel)

lemma odd39 : oddExp ⟨17,12⟩ := oddNorm _ 20 (by decide +kernel)

lemma odd40 : oddExp ⟨159,-116⟩ := oddNorm _ 196 (by decide +kernel)

lemma odd41 : oddExp ⟨65281,4080⟩ := oddNorm _ 65408 (by decide +kernel)

lemma odd42 : oddExp ⟨65281,-4080⟩ := oddNorm _ 65408 (by decide +kernel)

lemma odd43 : oddExp ⟨5331,910⟩ := oddNorm _ 5408 (by decide +kernel)

lemma odd44 : oddExp ⟨5331,-910⟩ := oddNorm _ 5408 (by decide +kernel)

lemma odd45 : oddExp ⟨10,9⟩ := oddNorm _ 13 (by decide +kernel)

lemma odd46 : oddExp ⟨199,120⟩ := oddNorm _ 232 (by decide +kernel)

lemma odd47 : oddExp ⟨10,-9⟩ := oddNorm _ 13 (by decide +kernel)

lemma odd48 : oddExp ⟨199,-120⟩ := oddNorm _ 232 (by decide +kernel)

lemma odd49 : oddExp ⟨12,-7⟩ := oddNorm _ 13 (by decide +kernel)

lemma odd50 : oddExp ⟨12,7⟩ := oddNorm _ 13 (by decide +kernel)

lemma odd51 : oddExp ⟨4084,-2361⟩ := oddNorm _ 4717 (by decide +kernel)

lemma odd52 : oddExp ⟨65281,-17340⟩ := oddNorm _ 67544 (by decide +kernel)

lemma odd53 : oddExp ⟨65281,17340⟩ := oddNorm _ 67544 (by decide +kernel)

lemma odd54 : oddExp ⟨24,1⟩ := oddNorm _ 24 (by decide +kernel)

lemma odd55 : oddExp ⟨697832,-29247⟩ := oddNorm _ 698444 (by decide +kernel)

lemma odd56 : oddExp ⟨24,-1⟩ := oddNorm _ 24 (by decide +kernel)

lemma odd57 : oddExp ⟨697832,29247⟩ := oddNorm _ 698444 (by decide +kernel)

lemma odd58 : oddExp ⟨639,80⟩ := oddNorm _ 643 (by decide +kernel)

lemma odd59 : oddExp ⟨6620799,-802640⟩ := oddNorm _ 6669273 (by decide +kernel)

lemma odd60 : oddExp ⟨639,-80⟩ := oddNorm _ 643 (by decide +kernel)

lemma odd61 : oddExp ⟨6620799,802640⟩ := oddNorm _ 6669273 (by decide +kernel)

lemma odd62 : oddExp ⟨631,0⟩ := by
  apply oddPrime
  have h : Fact (Nat.Prime 631) := ⟨by norm_num⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 631).mpr (by decide)

lemma odd63 : oddExp ⟨23311,0⟩ := by
  apply oddPrime
  have h : Fact (Nat.Prime 23311) := ⟨by norm_num⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 23311).mpr (by decide)

lemma odd64 : oddExp ⟨3680,2301⟩ := oddNorm _ 4340 (by decide +kernel)

lemma odd65 : oddExp ⟨3680,-2301⟩ := oddNorm _ 4340 (by decide +kernel)

lemma odd66 : oddExp ⟨33,-8⟩ := oddNorm _ 33 (by decide +kernel)

lemma odd67 : oddExp ⟨71,36⟩ := oddNorm _ 79 (by decide +kernel)

lemma odd68 : oddExp ⟨33,8⟩ := oddNorm _ 33 (by decide +kernel)

lemma odd69 : oddExp ⟨71,-36⟩ := oddNorm _ 79 (by decide +kernel)

lemma odd70 : oddExp ⟨129,80⟩ := oddNorm _ 151 (by decide +kernel)

lemma odd71 : oddExp ⟨129,-80⟩ := oddNorm _ 151 (by decide +kernel)

lemma odd72 : oddExp ⟨23,0⟩ := by
  apply oddPrime
  have h : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  exact (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 23).mpr (by decide)

def mask0 := mask 4 [⟨0,0⟩,⟨1,2⟩,⟨2,0⟩,⟨3,2⟩]

set_option maxHeartbeats 2000000 in
lemma row0 : safe mask0 :=
  safeRow ⟨2,1⟩ 4 [⟨0,0⟩,⟨1,2⟩,⟨2,0⟩,⟨3,2⟩] odd0 (by decide +kernel)

def mask1 := mask 4 [⟨0,0⟩,⟨1,1⟩,⟨2,2⟩,⟨3,3⟩]

set_option maxHeartbeats 2000000 in
lemma row1 : safe mask1 :=
  safeRow ⟨2,-1⟩ 4 [⟨0,0⟩,⟨1,1⟩,⟨2,2⟩,⟨3,3⟩] odd1 (by decide +kernel)

def mask2 := mask 8 [⟨0,0⟩,⟨2,1⟩,⟨4,2⟩,⟨6,3⟩]

set_option maxHeartbeats 2000000 in
lemma row2 : safe mask2 :=
  safeRow ⟨3,0⟩ 8 [⟨0,0⟩,⟨2,1⟩,⟨4,2⟩,⟨6,3⟩] odd2 (by decide +kernel)

def mask3 := mask 12 [⟨2,0⟩,⟨5,0⟩,⟨8,0⟩,⟨11,0⟩]

set_option maxHeartbeats 2000000 in
lemma row3 : safe mask3 :=
  safeRow ⟨3,-2⟩ 12 [⟨2,0⟩,⟨5,0⟩,⟨8,0⟩,⟨11,0⟩] odd3 (by decide +kernel)

def mask4 := mask 12 [⟨0,0⟩,⟨3,1⟩,⟨6,2⟩,⟨9,3⟩]

set_option maxHeartbeats 2000000 in
lemma row4 : safe mask4 :=
  safeRow ⟨3,2⟩ 12 [⟨0,0⟩,⟨3,1⟩,⟨6,2⟩,⟨9,3⟩] odd4 (by decide +kernel)

def mask5 := mask 16 [⟨0,0⟩,⟨4,3⟩,⟨8,2⟩,⟨12,1⟩]

set_option maxHeartbeats 2000000 in
lemma row5 : safe mask5 :=
  safeRow ⟨4,1⟩ 16 [⟨0,0⟩,⟨4,3⟩,⟨8,2⟩,⟨12,1⟩] odd5 (by decide +kernel)

def mask6 := mask 16 [⟨0,0⟩,⟨4,1⟩,⟨8,2⟩,⟨12,3⟩]

set_option maxHeartbeats 2000000 in
lemma row6 : safe mask6 :=
  safeRow ⟨4,-1⟩ 16 [⟨0,0⟩,⟨4,1⟩,⟨8,2⟩,⟨12,3⟩] odd6 (by decide +kernel)

def mask7 := mask 20 [⟨2,0⟩,⟨7,0⟩,⟨12,0⟩,⟨17,0⟩]

set_option maxHeartbeats 2000000 in
lemma row7 : safe mask7 :=
  safeRow ⟨5,4⟩ 20 [⟨2,0⟩,⟨7,0⟩,⟨12,0⟩,⟨17,0⟩] odd7 (by decide +kernel)

def mask8 := mask 20 [⟨1,0⟩,⟨6,3⟩,⟨11,2⟩,⟨16,1⟩]

set_option maxHeartbeats 2000000 in
lemma row8 : safe mask8 :=
  safeRow ⟨5,-4⟩ 20 [⟨1,0⟩,⟨6,3⟩,⟨11,2⟩,⟨16,1⟩] odd8 (by decide +kernel)

def mask9 := mask 24 [⟨1,1⟩,⟨7,2⟩,⟨13,3⟩,⟨19,0⟩]

set_option maxHeartbeats 2000000 in
lemma row9 : safe mask9 :=
  safeRow ⟨7,0⟩ 24 [⟨1,1⟩,⟨7,2⟩,⟨13,3⟩,⟨19,0⟩] odd9 (by decide +kernel)

def mask10 := mask 32 [⟨0,0⟩,⟨8,3⟩,⟨16,2⟩,⟨24,1⟩]

set_option maxHeartbeats 2000000 in
lemma row10 : safe mask10 :=
  safeRow ⟨16,-1⟩ 32 [⟨0,0⟩,⟨8,3⟩,⟨16,2⟩,⟨24,1⟩] odd10 (by decide +kernel)

def mask11 := mask 32 [⟨0,0⟩,⟨8,1⟩,⟨16,2⟩,⟨24,3⟩]

set_option maxHeartbeats 2000000 in
lemma row11 : safe mask11 :=
  safeRow ⟨16,1⟩ 32 [⟨0,0⟩,⟨8,1⟩,⟨16,2⟩,⟨24,3⟩] odd11 (by decide +kernel)

def mask12 := mask 36 [⟨5,3⟩,⟨14,3⟩,⟨23,3⟩,⟨32,3⟩]

set_option maxHeartbeats 2000000 in
lemma row12 : safe mask12 :=
  safeRow ⟨6,-1⟩ 36 [⟨5,3⟩,⟨14,3⟩,⟨23,3⟩,⟨32,3⟩] odd12 (by decide +kernel)

def mask13 := mask 36 [⟨2,2⟩,⟨11,1⟩,⟨20,0⟩,⟨29,3⟩]

set_option maxHeartbeats 2000000 in
lemma row13 : safe mask13 :=
  safeRow ⟨6,1⟩ 36 [⟨2,2⟩,⟨11,1⟩,⟨20,0⟩,⟨29,3⟩] odd13 (by decide +kernel)

def mask14 := mask 36 [⟨4,3⟩,⟨13,1⟩,⟨22,3⟩,⟨31,1⟩]

set_option maxHeartbeats 2000000 in
lemma row14 : safe mask14 :=
  safeRow ⟨10,3⟩ 36 [⟨4,3⟩,⟨13,1⟩,⟨22,3⟩,⟨31,1⟩] odd14 (by decide +kernel)

def mask15 := mask 36 [⟨8,2⟩,⟨17,3⟩,⟨26,0⟩,⟨35,1⟩]

set_option maxHeartbeats 2000000 in
lemma row15 : safe mask15 :=
  safeRow ⟨10,-3⟩ 36 [⟨8,2⟩,⟨17,3⟩,⟨26,0⟩,⟨35,1⟩] odd15 (by decide +kernel)

def mask16 := mask 40 [⟨0,0⟩,⟨10,3⟩,⟨20,2⟩,⟨30,1⟩]

set_option maxHeartbeats 2000000 in
lemma row16 : safe mask16 :=
  safeRow ⟨31,0⟩ 40 [⟨0,0⟩,⟨10,3⟩,⟨20,2⟩,⟨30,1⟩] odd16 (by decide +kernel)

def mask17 := mask 40 [⟨2,3⟩,⟨12,0⟩,⟨22,1⟩,⟨32,2⟩]

set_option maxHeartbeats 2000000 in
lemma row17 : safe mask17 :=
  safeRow ⟨11,0⟩ 40 [⟨2,3⟩,⟨12,0⟩,⟨22,1⟩,⟨32,2⟩] odd17 (by decide +kernel)

def mask18 := mask 48 [⟨1,3⟩,⟨13,2⟩,⟨25,1⟩,⟨37,0⟩]

set_option maxHeartbeats 2000000 in
lemma row18 : safe mask18 :=
  safeRow ⟨15,4⟩ 48 [⟨1,3⟩,⟨13,2⟩,⟨25,1⟩,⟨37,0⟩] odd18 (by decide +kernel)

def mask19 := mask 48 [⟨1,2⟩,⟨13,3⟩,⟨25,0⟩,⟨37,1⟩]

set_option maxHeartbeats 2000000 in
lemma row19 : safe mask19 :=
  safeRow ⟨15,-4⟩ 48 [⟨1,2⟩,⟨13,3⟩,⟨25,0⟩,⟨37,1⟩] odd19 (by decide +kernel)

def mask20 := mask 60 [⟨3,0⟩,⟨18,0⟩,⟨33,0⟩,⟨48,0⟩]

set_option maxHeartbeats 2000000 in
lemma row20 : safe mask20 :=
  safeRow ⟨6,5⟩ 60 [⟨3,0⟩,⟨18,0⟩,⟨33,0⟩,⟨48,0⟩] odd20 (by decide +kernel)

def mask21 := mask 60 [⟨9,2⟩,⟨24,1⟩,⟨39,0⟩,⟨54,3⟩]

set_option maxHeartbeats 2000000 in
lemma row21 : safe mask21 :=
  safeRow ⟨36,5⟩ 60 [⟨9,2⟩,⟨24,1⟩,⟨39,0⟩,⟨54,3⟩] odd21 (by decide +kernel)

def mask22 := mask 60 [⟨0,2⟩,⟨15,0⟩,⟨30,2⟩,⟨45,0⟩]

set_option maxHeartbeats 2000000 in
lemma row22 : safe mask22 :=
  safeRow ⟨36,-5⟩ 60 [⟨0,2⟩,⟨15,0⟩,⟨30,2⟩,⟨45,0⟩] odd22 (by decide +kernel)

def mask23 := mask 60 [⟨6,1⟩,⟨21,2⟩,⟨36,3⟩,⟨51,0⟩]

set_option maxHeartbeats 2000000 in
lemma row23 : safe mask23 :=
  safeRow ⟨6,-5⟩ 60 [⟨6,1⟩,⟨21,2⟩,⟨36,3⟩,⟨51,0⟩] odd23 (by decide +kernel)

def mask24 := mask 64 [⟨0,0⟩,⟨16,3⟩,⟨32,2⟩,⟨48,1⟩]

set_option maxHeartbeats 2000000 in
lemma row24 : safe mask24 :=
  safeRow ⟨256,-1⟩ 64 [⟨0,0⟩,⟨16,3⟩,⟨32,2⟩,⟨48,1⟩] odd24 (by decide +kernel)

def mask25 := mask 64 [⟨0,3⟩,⟨16,0⟩,⟨32,1⟩,⟨48,2⟩]

set_option maxHeartbeats 2000000 in
lemma row25 : safe mask25 :=
  safeRow ⟨256,1⟩ 64 [⟨0,3⟩,⟨16,0⟩,⟨32,1⟩,⟨48,2⟩] odd25 (by decide +kernel)

def mask26 := mask 72 [⟨7,3⟩,⟨25,2⟩,⟨43,1⟩,⟨61,0⟩]

set_option maxHeartbeats 2000000 in
lemma row26 : safe mask26 :=
  safeRow ⟨8,-3⟩ 72 [⟨7,3⟩,⟨25,2⟩,⟨43,1⟩,⟨61,0⟩] odd26 (by decide +kernel)

def mask27 := mask 72 [⟨1,2⟩,⟨19,1⟩,⟨37,0⟩,⟨55,3⟩]

set_option maxHeartbeats 2000000 in
lemma row27 : safe mask27 :=
  safeRow ⟨8,3⟩ 72 [⟨1,2⟩,⟨19,1⟩,⟨37,0⟩,⟨55,3⟩] odd27 (by decide +kernel)

def mask28 := mask 72 [⟨5,0⟩,⟨23,1⟩,⟨41,2⟩,⟨59,3⟩]

set_option maxHeartbeats 2000000 in
lemma row28 : safe mask28 :=
  safeRow ⟨19,0⟩ 72 [⟨5,0⟩,⟨23,1⟩,⟨41,2⟩,⟨59,3⟩] odd28 (by decide +kernel)

def mask29 := mask 80 [⟨14,3⟩,⟨34,2⟩,⟨54,1⟩,⟨74,0⟩]

set_option maxHeartbeats 2000000 in
lemma row29 : safe mask29 :=
  safeRow ⟨241,-60⟩ 80 [⟨14,3⟩,⟨34,2⟩,⟨54,1⟩,⟨74,0⟩] odd29 (by decide +kernel)

def mask30 := mask 80 [⟨14,1⟩,⟨34,2⟩,⟨54,3⟩,⟨74,0⟩]

set_option maxHeartbeats 2000000 in
lemma row30 : safe mask30 :=
  safeRow ⟨241,60⟩ 80 [⟨14,1⟩,⟨34,2⟩,⟨54,3⟩,⟨74,0⟩] odd30 (by decide +kernel)

def mask31 := mask 96 [⟨1,0⟩,⟨25,3⟩,⟨49,2⟩,⟨73,1⟩]

set_option maxHeartbeats 2000000 in
lemma row31 : safe mask31 :=
  safeRow ⟨9,4⟩ 96 [⟨1,0⟩,⟨25,3⟩,⟨49,2⟩,⟨73,1⟩] odd31 (by decide +kernel)

def mask32 := mask 96 [⟨1,2⟩,⟨25,1⟩,⟨49,0⟩,⟨73,3⟩]

set_option maxHeartbeats 2000000 in
lemma row32 : safe mask32 :=
  safeRow ⟨23,-12⟩ 96 [⟨1,2⟩,⟨25,1⟩,⟨49,0⟩,⟨73,3⟩] odd32 (by decide +kernel)

def mask33 := mask 96 [⟨7,2⟩,⟨31,3⟩,⟨55,0⟩,⟨79,1⟩]

set_option maxHeartbeats 2000000 in
lemma row33 : safe mask33 :=
  safeRow ⟨9,-4⟩ 96 [⟨7,2⟩,⟨31,3⟩,⟨55,0⟩,⟨79,1⟩] odd33 (by decide +kernel)

def mask34 := mask 96 [⟨7,0⟩,⟨31,1⟩,⟨55,2⟩,⟨79,3⟩]

set_option maxHeartbeats 2000000 in
lemma row34 : safe mask34 :=
  safeRow ⟨23,12⟩ 96 [⟨7,0⟩,⟨31,1⟩,⟨55,2⟩,⟨79,3⟩] odd34 (by decide +kernel)

def mask35 := mask 120 [⟨18,3⟩,⟨48,2⟩,⟨78,1⟩,⟨108,0⟩]

set_option maxHeartbeats 2000000 in
lemma row35 : safe mask35 :=
  safeRow ⟨331,0⟩ 120 [⟨18,3⟩,⟨48,2⟩,⟨78,1⟩,⟨108,0⟩] odd35 (by decide +kernel)

def mask36 := mask 120 [⟨28,2⟩,⟨58,3⟩,⟨88,0⟩,⟨118,1⟩]

set_option maxHeartbeats 2000000 in
lemma row36 : safe mask36 :=
  safeRow ⟨151,0⟩ 120 [⟨28,2⟩,⟨58,3⟩,⟨88,0⟩,⟨118,1⟩] odd36 (by decide +kernel)

def mask37 := mask 144 [⟨13,0⟩,⟨49,3⟩,⟨85,2⟩,⟨121,1⟩]

set_option maxHeartbeats 2000000 in
lemma row37 : safe mask37 :=
  safeRow ⟨17,-12⟩ 144 [⟨13,0⟩,⟨49,3⟩,⟨85,2⟩,⟨121,1⟩] odd37 (by decide +kernel)

def mask38 := mask 144 [⟨31,0⟩,⟨67,3⟩,⟨103,2⟩,⟨139,1⟩]

set_option maxHeartbeats 2000000 in
lemma row38 : safe mask38 :=
  safeRow ⟨159,116⟩ 144 [⟨31,0⟩,⟨67,3⟩,⟨103,2⟩,⟨139,1⟩] odd38 (by decide +kernel)

def mask39 := mask 144 [⟨23,2⟩,⟨59,3⟩,⟨95,0⟩,⟨131,1⟩]

set_option maxHeartbeats 2000000 in
lemma row39 : safe mask39 :=
  safeRow ⟨17,12⟩ 144 [⟨23,2⟩,⟨59,3⟩,⟨95,0⟩,⟨131,1⟩] odd39 (by decide +kernel)

def mask40 := mask 144 [⟨23,0⟩,⟨59,1⟩,⟨95,2⟩,⟨131,3⟩]

set_option maxHeartbeats 2000000 in
lemma row40 : safe mask40 :=
  safeRow ⟨159,-116⟩ 144 [⟨23,0⟩,⟨59,1⟩,⟨95,2⟩,⟨131,3⟩] odd40 (by decide +kernel)

def mask41 := mask 160 [⟨6,1⟩,⟨46,0⟩,⟨86,3⟩,⟨126,2⟩]

set_option maxHeartbeats 2000000 in
lemma row41 : safe mask41 :=
  safeRow ⟨65281,4080⟩ 160 [⟨6,1⟩,⟨46,0⟩,⟨86,3⟩,⟨126,2⟩] odd41 (by decide +kernel)

def mask42 := mask 160 [⟨6,3⟩,⟨46,0⟩,⟨86,1⟩,⟨126,2⟩]

set_option maxHeartbeats 2000000 in
lemma row42 : safe mask42 :=
  safeRow ⟨65281,-4080⟩ 160 [⟨6,3⟩,⟨46,0⟩,⟨86,1⟩,⟨126,2⟩] odd42 (by decide +kernel)

def mask43 := mask 180 [⟨9,0⟩,⟨54,0⟩,⟨99,0⟩,⟨144,0⟩]

set_option maxHeartbeats 2000000 in
lemma row43 : safe mask43 :=
  safeRow ⟨5331,910⟩ 180 [⟨9,0⟩,⟨54,0⟩,⟨99,0⟩,⟨144,0⟩] odd43 (by decide +kernel)

def mask44 := mask 180 [⟨24,1⟩,⟨69,0⟩,⟨114,3⟩,⟨159,2⟩]

set_option maxHeartbeats 2000000 in
lemma row44 : safe mask44 :=
  safeRow ⟨5331,-910⟩ 180 [⟨24,1⟩,⟨69,0⟩,⟨114,3⟩,⟨159,2⟩] odd44 (by decide +kernel)

def mask45 := mask 180 [⟨19,1⟩,⟨64,3⟩,⟨109,1⟩,⟨154,3⟩]

set_option maxHeartbeats 2000000 in
lemma row45 : safe mask45 :=
  safeRow ⟨10,9⟩ 180 [⟨19,1⟩,⟨64,3⟩,⟨109,1⟩,⟨154,3⟩] odd45 (by decide +kernel)

def mask46 := mask 180 [⟨39,0⟩,⟨84,2⟩,⟨129,0⟩,⟨174,2⟩]

set_option maxHeartbeats 2000000 in
lemma row46 : safe mask46 :=
  safeRow ⟨199,120⟩ 180 [⟨39,0⟩,⟨84,2⟩,⟨129,0⟩,⟨174,2⟩] odd46 (by decide +kernel)

def mask47 := mask 180 [⟨44,1⟩,⟨89,2⟩,⟨134,3⟩,⟨179,0⟩]

set_option maxHeartbeats 2000000 in
lemma row47 : safe mask47 :=
  safeRow ⟨10,-9⟩ 180 [⟨44,1⟩,⟨89,2⟩,⟨134,3⟩,⟨179,0⟩] odd47 (by decide +kernel)

def mask48 := mask 180 [⟨23,2⟩,⟨68,3⟩,⟨113,0⟩,⟨158,1⟩]

set_option maxHeartbeats 2000000 in
lemma row48 : safe mask48 :=
  safeRow ⟨199,-120⟩ 180 [⟨23,2⟩,⟨68,3⟩,⟨113,0⟩,⟨158,1⟩] odd48 (by decide +kernel)

def mask49 := mask 192 [⟨32,3⟩,⟨80,2⟩,⟨128,1⟩,⟨176,0⟩]

set_option maxHeartbeats 2000000 in
lemma row49 : safe mask49 :=
  safeRow ⟨12,-7⟩ 192 [⟨32,3⟩,⟨80,2⟩,⟨128,1⟩,⟨176,0⟩] odd49 (by decide +kernel)

def mask50 := mask 192 [⟨16,1⟩,⟨64,2⟩,⟨112,3⟩,⟨160,0⟩]

set_option maxHeartbeats 2000000 in
lemma row50 : safe mask50 :=
  safeRow ⟨12,7⟩ 192 [⟨16,1⟩,⟨64,2⟩,⟨112,3⟩,⟨160,0⟩] odd50 (by decide +kernel)

def mask51 := mask 192 [⟨32,0⟩,⟨80,1⟩,⟨128,2⟩,⟨176,3⟩]

set_option maxHeartbeats 2000000 in
lemma row51 : safe mask51 :=
  safeRow ⟨4084,-2361⟩ 192 [⟨32,0⟩,⟨80,1⟩,⟨128,2⟩,⟨176,3⟩] odd51 (by decide +kernel)

def mask52 := mask 240 [⟨26,0⟩,⟨86,3⟩,⟨146,2⟩,⟨206,1⟩]

set_option maxHeartbeats 2000000 in
lemma row52 : safe mask52 :=
  safeRow ⟨65281,-17340⟩ 240 [⟨26,0⟩,⟨86,3⟩,⟨146,2⟩,⟨206,1⟩] odd52 (by decide +kernel)

def mask53 := mask 240 [⟨46,1⟩,⟨106,2⟩,⟨166,3⟩,⟨226,0⟩]

set_option maxHeartbeats 2000000 in
lemma row53 : safe mask53 :=
  safeRow ⟨65281,17340⟩ 240 [⟨46,1⟩,⟨106,2⟩,⟨166,3⟩,⟨226,0⟩] odd53 (by decide +kernel)

def mask54 := mask 288 [⟨55,1⟩,⟨127,0⟩,⟨199,3⟩,⟨271,2⟩]

set_option maxHeartbeats 2000000 in
lemma row54 : safe mask54 :=
  safeRow ⟨24,1⟩ 288 [⟨55,1⟩,⟨127,0⟩,⟨199,3⟩,⟨271,2⟩] odd54 (by decide +kernel)

def mask55 := mask 288 [⟨55,3⟩,⟨127,2⟩,⟨199,1⟩,⟨271,0⟩]

set_option maxHeartbeats 2000000 in
lemma row55 : safe mask55 :=
  safeRow ⟨697832,-29247⟩ 288 [⟨55,3⟩,⟨127,2⟩,⟨199,1⟩,⟨271,0⟩] odd55 (by decide +kernel)

def mask56 := mask 288 [⟨7,3⟩,⟨79,0⟩,⟨151,1⟩,⟨223,2⟩]

set_option maxHeartbeats 2000000 in
lemma row56 : safe mask56 :=
  safeRow ⟨24,-1⟩ 288 [⟨7,3⟩,⟨79,0⟩,⟨151,1⟩,⟨223,2⟩] odd56 (by decide +kernel)

def mask57 := mask 288 [⟨7,1⟩,⟨79,2⟩,⟨151,3⟩,⟨223,0⟩]

set_option maxHeartbeats 2000000 in
lemma row57 : safe mask57 :=
  safeRow ⟨697832,29247⟩ 288 [⟨7,1⟩,⟨79,2⟩,⟨151,3⟩,⟨223,0⟩] odd57 (by decide +kernel)

def mask58 := mask 320 [⟨32,3⟩,⟨112,2⟩,⟨192,1⟩,⟨272,0⟩]

set_option maxHeartbeats 2000000 in
lemma row58 : safe mask58 :=
  safeRow ⟨639,80⟩ 320 [⟨32,3⟩,⟨112,2⟩,⟨192,1⟩,⟨272,0⟩] odd58 (by decide +kernel)

def mask59 := mask 320 [⟨0,1⟩,⟨80,0⟩,⟨160,3⟩,⟨240,2⟩]

set_option maxHeartbeats 2000000 in
lemma row59 : safe mask59 :=
  safeRow ⟨6620799,-802640⟩ 320 [⟨0,1⟩,⟨80,0⟩,⟨160,3⟩,⟨240,2⟩] odd59 (by decide +kernel)

def mask60 := mask 320 [⟨48,0⟩,⟨128,1⟩,⟨208,2⟩,⟨288,3⟩]

set_option maxHeartbeats 2000000 in
lemma row60 : safe mask60 :=
  safeRow ⟨639,-80⟩ 320 [⟨48,0⟩,⟨128,1⟩,⟨208,2⟩,⟨288,3⟩] odd60 (by decide +kernel)

def mask61 := mask 320 [⟨16,2⟩,⟨96,3⟩,⟨176,0⟩,⟨256,1⟩]

set_option maxHeartbeats 2000000 in
lemma row61 : safe mask61 :=
  safeRow ⟨6620799,802640⟩ 320 [⟨16,2⟩,⟨96,3⟩,⟨176,0⟩,⟨256,1⟩] odd61 (by decide +kernel)

def mask62 := mask 360 [⟨34,3⟩,⟨124,2⟩,⟨214,1⟩,⟨304,0⟩]

set_option maxHeartbeats 2000000 in
lemma row62 : safe mask62 :=
  safeRow ⟨631,0⟩ 360 [⟨34,3⟩,⟨124,2⟩,⟨214,1⟩,⟨304,0⟩] odd62 (by decide +kernel)

def mask63 := mask 360 [⟨38,1⟩,⟨128,0⟩,⟨218,3⟩,⟨308,2⟩]

set_option maxHeartbeats 2000000 in
lemma row63 : safe mask63 :=
  safeRow ⟨23311,0⟩ 360 [⟨38,1⟩,⟨128,0⟩,⟨218,3⟩,⟨308,2⟩] odd63 (by decide +kernel)

def mask64 := mask 360 [⟨74,3⟩,⟨164,0⟩,⟨254,1⟩,⟨344,2⟩]

set_option maxHeartbeats 2000000 in
lemma row64 : safe mask64 :=
  safeRow ⟨3680,2301⟩ 360 [⟨74,3⟩,⟨164,0⟩,⟨254,1⟩,⟨344,2⟩] odd64 (by decide +kernel)

def mask65 := mask 360 [⟨8,2⟩,⟨98,3⟩,⟨188,0⟩,⟨278,1⟩]

set_option maxHeartbeats 2000000 in
lemma row65 : safe mask65 :=
  safeRow ⟨3680,-2301⟩ 360 [⟨8,2⟩,⟨98,3⟩,⟨188,0⟩,⟨278,1⟩] odd65 (by decide +kernel)

def mask66 := mask 576 [⟨0,2⟩,⟨144,1⟩,⟨288,0⟩,⟨432,3⟩]

set_option maxHeartbeats 2000000 in
lemma row66 : safe mask66 :=
  safeRow ⟨33,-8⟩ 576 [⟨0,2⟩,⟨144,1⟩,⟨288,0⟩,⟨432,3⟩] odd66 (by decide +kernel)

def mask67 := mask 576 [⟨96,0⟩,⟨240,3⟩,⟨384,2⟩,⟨528,1⟩]

set_option maxHeartbeats 2000000 in
lemma row67 : safe mask67 :=
  safeRow ⟨71,36⟩ 576 [⟨96,0⟩,⟨240,3⟩,⟨384,2⟩,⟨528,1⟩] odd67 (by decide +kernel)

def mask68 := mask 576 [⟨48,3⟩,⟨192,0⟩,⟨336,1⟩,⟨480,2⟩]

set_option maxHeartbeats 2000000 in
lemma row68 : safe mask68 :=
  safeRow ⟨33,8⟩ 576 [⟨48,3⟩,⟨192,0⟩,⟨336,1⟩,⟨480,2⟩] odd68 (by decide +kernel)

def mask69 := mask 576 [⟨48,1⟩,⟨192,2⟩,⟨336,3⟩,⟨480,0⟩]

set_option maxHeartbeats 2000000 in
lemma row69 : safe mask69 :=
  safeRow ⟨71,-36⟩ 576 [⟨48,1⟩,⟨192,2⟩,⟨336,3⟩,⟨480,0⟩] odd69 (by decide +kernel)

def mask70 := mask 960 [⟨64,1⟩,⟨304,0⟩,⟨544,3⟩,⟨784,2⟩]

set_option maxHeartbeats 2000000 in
lemma row70 : safe mask70 :=
  safeRow ⟨129,80⟩ 960 [⟨64,1⟩,⟨304,0⟩,⟨544,3⟩,⟨784,2⟩] odd70 (by decide +kernel)

def mask71 := mask 960 [⟨144,0⟩,⟨384,1⟩,⟨624,2⟩,⟨864,3⟩]

set_option maxHeartbeats 2000000 in
lemma row71 : safe mask71 :=
  safeRow ⟨129,-80⟩ 960 [⟨144,0⟩,⟨384,1⟩,⟨624,2⟩,⟨864,3⟩] odd71 (by decide +kernel)

def full := ((((((mask0 ||| mask1) ||| (mask2 ||| mask3)) ||| ((mask4 ||| mask5) ||| (mask6 ||| (mask7 ||| mask8)))) ||| (((mask9 ||| mask10) ||| (mask11 ||| mask12)) ||| ((mask13 ||| mask14) ||| (mask15 ||| (mask16 ||| mask17))))) ||| ((((mask18 ||| mask19) ||| (mask20 ||| mask21)) ||| ((mask22 ||| mask23) ||| (mask24 ||| (mask25 ||| mask26)))) ||| (((mask27 ||| mask28) ||| (mask29 ||| mask30)) ||| ((mask31 ||| mask32) ||| (mask33 ||| (mask34 ||| mask35)))))) ||| (((((mask36 ||| mask37) ||| (mask38 ||| mask39)) ||| ((mask40 ||| mask41) ||| (mask42 ||| (mask43 ||| mask44)))) ||| (((mask45 ||| mask46) ||| (mask47 ||| mask48)) ||| ((mask49 ||| mask50) ||| (mask51 ||| (mask52 ||| mask53))))) ||| ((((mask54 ||| mask55) ||| (mask56 ||| mask57)) ||| ((mask58 ||| mask59) ||| (mask60 ||| (mask61 ||| mask62)))) ||| (((mask63 ||| mask64) ||| (mask65 ||| mask66)) ||| ((mask67 ||| mask68) ||| (mask69 ||| (mask70 ||| mask71)))))))

lemma allSafe : safe full :=
  (safeOr (safeOr (safeOr (safeOr (safeOr (safeOr row0 row1) (safeOr row2 row3)) (safeOr (safeOr row4 row5) (safeOr row6 (safeOr row7 row8)))) (safeOr (safeOr (safeOr row9 row10) (safeOr row11 row12)) (safeOr (safeOr row13 row14) (safeOr row15 (safeOr row16 row17))))) (safeOr (safeOr (safeOr (safeOr row18 row19) (safeOr row20 row21)) (safeOr (safeOr row22 row23) (safeOr row24 (safeOr row25 row26)))) (safeOr (safeOr (safeOr row27 row28) (safeOr row29 row30)) (safeOr (safeOr row31 row32) (safeOr row33 (safeOr row34 row35)))))) (safeOr (safeOr (safeOr (safeOr (safeOr row36 row37) (safeOr row38 row39)) (safeOr (safeOr row40 row41) (safeOr row42 (safeOr row43 row44)))) (safeOr (safeOr (safeOr row45 row46) (safeOr row47 row48)) (safeOr (safeOr row49 row50) (safeOr row51 (safeOr row52 row53))))) (safeOr (safeOr (safeOr (safeOr row54 row55) (safeOr row56 row57)) (safeOr (safeOr row58 row59) (safeOr row60 (safeOr row61 row62)))) (safeOr (safeOr (safeOr row63 row64) (safeOr row65 row66)) (safeOr (safeOr row67 row68) (safeOr row69 (safeOr row70 row71)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma complete : full = 2^11520 - 1 := by decide +kernel

lemma smallCase (n t : ℕ) (d z : GaussianInt) (ho : oddExp d)
    (h : divides d (target - spiral n t) = true ∧
         red (target - spiral n t) = red z ∧ avoid d z = true) :
    good (target - ii ^ t * b ^ n) := by
  simp only [spiral,bp_eq] at h
  exact separate ho (divides_true h.1) h.2.1 h.2.2

set_option maxHeartbeats 3000000 in
lemma excludes (n t : ℕ) (hn : 1 ≤ n) (ht : t < 4) :
    good (target - ii ^ t * b ^ n) := by
  by_cases h : 10 ≤ n
  · apply allSafe n t h ht
    rw [complete, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    have : Nat.mod n 2880 < 2880 := Nat.mod_lt _ (by decide)
    omega
  have hn' : n ≤ 9 := by omega
  interval_cases n <;> interval_cases t
  · exact smallCase 1 0 _ ⟨28,15⟩ odd8 (by decide +kernel)
  · exact smallCase 1 1 _ ⟨30,15⟩ odd1 (by decide +kernel)
  · exact smallCase 1 2 _ ⟨30,17⟩ odd0 (by decide +kernel)
  · exact smallCase 1 3 _ ⟨28,17⟩ odd18 (by decide +kernel)
  · exact smallCase 2 0 _ ⟨29,14⟩ odd0 (by decide +kernel)
  · exact smallCase 2 1 _ ⟨31,16⟩ odd2 (by decide +kernel)
  · exact smallCase 2 2 _ ⟨29,18⟩ odd1 (by decide +kernel)
  · exact smallCase 2 3 _ ⟨27,16⟩ odd17 (by decide +kernel)
  · exact smallCase 3 0 _ ⟨31,14⟩ odd20 (by decide +kernel)
  · exact smallCase 3 1 _ ⟨31,18⟩ odd4 (by decide +kernel)
  · exact smallCase 3 2 _ ⟨27,18⟩ odd0 (by decide +kernel)
  · exact smallCase 3 3 _ ⟨27,14⟩ odd1 (by decide +kernel)
  · exact smallCase 4 0 _ ⟨1,16⟩ odd0 (by decide +kernel)
  · exact smallCase 4 1 _ ⟨29,20⟩ odd6 (by decide +kernel)
  · exact smallCase 4 2 _ ⟨25,16⟩ odd2 (by decide +kernel)
  · exact smallCase 4 3 _ ⟨29,12⟩ odd5 (by decide +kernel)
  · exact smallCase 5 0 _ ⟨1,20⟩ odd3 (by decide +kernel)
  · exact smallCase 5 1 _ ⟨25,20⟩ odd1 (by decide +kernel)
  · exact smallCase 5 2 _ ⟨25,12⟩ odd0 (by decide +kernel)
  · exact smallCase 5 3 _ ⟨1,12⟩ odd12 (by decide +kernel)
  · exact smallCase 6 0 _ ⟨29,24⟩ odd0 (by decide +kernel)
  · exact smallCase 6 1 _ ⟨21,16⟩ odd23 (by decide +kernel)
  · exact smallCase 6 2 _ ⟨29,8⟩ odd1 (by decide +kernel)
  · exact smallCase 6 3 _ ⟨5,16⟩ odd2 (by decide +kernel)
  · exact smallCase 7 0 _ ⟨21,24⟩ odd7 (by decide +kernel)
  · exact smallCase 7 1 _ ⟨21,8⟩ odd57 (by decide +kernel)
  · exact smallCase 7 2 _ ⟨5,8⟩ odd0 (by decide +kernel)
  · exact smallCase 7 3 _ ⟨5,24⟩ odd1 (by decide +kernel)
  · exact smallCase 8 0 _ ⟨13,16⟩ odd0 (by decide +kernel)
  · exact smallCase 8 1 _ ⟨29,0⟩ odd11 (by decide +kernel)
  · exact smallCase 8 2 _ ⟨13,16⟩ odd5 (by decide +kernel)
  · exact smallCase 8 3 _ ⟨29,0⟩ odd10 (by decide +kernel)
  · exact smallCase 9 0 _ ⟨13,0⟩ odd43 (by decide +kernel)
  · exact smallCase 9 1 _ ⟨13,0⟩ odd1 (by decide +kernel)
  · exact smallCase 9 2 _ ⟨13,0⟩ odd0 (by decide +kernel)
  · exact smallCase 9 3 _ ⟨13,0⟩ odd4 (by decide +kernel)

lemma target_good : good target :=
  separate odd72 (divides_true (by decide +kernel))
    (show red target = red z0 by decide +kernel) (by decide +kernel)

lemma primeB : Prime b := by
  apply irreducible_iff_prime.mp
  have hn : b.norm = 2 := by decide
  constructor
  · rw [← Zsqrtd.norm_eq_one_iff' (by decide),hn]
    decide
  intro x y h
  rw [h,Zsqrtd.norm_mul] at hn
  rw [← Zsqrtd.norm_eq_one_iff' (by decide), ← Zsqrtd.norm_eq_one_iff' (by decide)]
  by_contra! hne
  have hx := GaussianInt.norm_nonneg x
  have hy := GaussianInt.norm_nonneg y
  have hx' : 2 ≤ x.norm := by
    have : x.norm ≠ 0 := by intro he; rw [he,zero_mul] at hn; contradiction
    omega
  have hy' : 2 ≤ y.norm := by
    have : y.norm ≠ 0 := by intro he; rw [he,mul_zero] at hn; contradiction
    omega
  nlinarith

lemma evenB (x : GaussianInt) : b ∣ x ↔ Even (x.re + x.im) := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.re, by simp [b]⟩
  · rintro ⟨w, hw⟩
    refine ⟨⟨w,x.im-w⟩, ?_⟩
    apply Zsqrtd.ext <;> simp [b]; omega

lemma parity {x y : GaussianInt} (h : x + y = target) :
    (b ∣ x ∧ ¬ b ∣ y) ∨ (b ∣ y ∧ ¬ b ∣ x) := by
  have hr := congrArg Zsqrtd.re h
  have hi := congrArg Zsqrtd.im h
  simp only [Zsqrtd.re_add,Zsqrtd.im_add,target] at hr hi
  simp only [evenB, Int.even_iff]
  omega

lemma impossible (g h : PowerSeries GaussianInt) (hg : Irreducible g) (hh : Irreducible h)
    (hs : PowerSeries.coeff 0 g + PowerSeries.coeff 0 h = target)
    (hx : b ∣ PowerSeries.coeff 0 g) (hy : ¬ b ∣ PowerSeries.coeff 0 h) : False := by
  have hn : PowerSeries.coeff 0 h ≠ 0 := fun he => hy (he.symm ▸ dvd_zero _)
  obtain ⟨p,u,k,_,hp,hu,he⟩ := locked h hh hn
  have hbad : ¬ good (PowerSeries.coeff 0 h) := by
    rw [he,mul_comm]
    exact fun H => H p k hp (associated_mul_unit_left _ _ hu)
  apply hbad
  rw [eq_sub_of_add_eq' hs]
  by_cases h0 : PowerSeries.coeff 0 g = 0
  · rw [h0,sub_zero]
    exact target_good
  obtain ⟨q,v,n,hpos,hq,hv,heq⟩ := locked g hg h0
  rw [heq,hv.dvd_mul_left] at hx
  have hassoc := primeB.associated_of_dvd hq (primeB.dvd_of_dvd_pow hx)
  obtain ⟨w,hw⟩ := (show Associated (b^n) (q^n) from hassoc.pow_pow)
  obtain ⟨t,ht,het⟩ := units (hv.mul w.isUnit)
  rw [heq,← hw,mul_left_comm v,het,mul_comm (b^n)]
  exact excludes n t hpos ht

end SpiralObstruction

open SpiralObstruction

theorem Conjectures.Goldbach.AgfPseriesGaussianOddConstantErdosObstruction : (by
  classical
  exact
    (∀ g : PowerSeries GaussianInt, Irreducible g → PowerSeries.coeff 0 g ≠ 0 →
      ∃ (π u : GaussianInt) (k : ℕ), 1 ≤ k ∧ Prime π ∧ IsUnit u ∧ PowerSeries.coeff 0 g = u * π ^ k) ∧
    (¬ ∀ f : PowerSeries GaussianInt,
      ∃ g h : PowerSeries GaussianInt, Irreducible g ∧ Irreducible h ∧ g + h = f)) := by
  refine ⟨locked, ?_⟩
  intro H
  obtain ⟨g,h,hg,hh,he⟩ := H (PowerSeries.C target)
  have hs := congrArg (PowerSeries.coeff 0) he
  rw [map_add,PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.constantCoeff_C,
    ← PowerSeries.coeff_zero_eq_constantCoeff] at hs
  rcases parity hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact impossible g h hg hh hs hx hy
  · exact impossible h g hh hg ((add_comm _ _).trans hs) hx hy
