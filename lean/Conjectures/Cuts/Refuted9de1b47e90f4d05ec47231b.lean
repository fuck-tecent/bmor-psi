import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat


namespace FastBitmaskSieve

def repMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := repMask d k
    w ||| (w <<< (d * 2 ^ k))

theorem testBit_repMask (d : ℕ) (hd : 0 < d) :
    ∀ k t : ℕ, (repMask d k).testBit t = decide (d ∣ t ∧ t < d * 2 ^ k)
  | 0, t => by
    simp only [repMask, Nat.pow_zero, mul_one]
    by_cases ht : t = 0
    · subst ht; simp [hd]
    · have hb : (1 : ℕ).testBit t = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht
        rw [Nat.div_eq_of_lt h1]
        rfl
      rw [hb]
      symm
      rw [decide_eq_false_iff_not]
      intro ⟨hdiv, hlt⟩
      exact ht (Nat.eq_zero_of_dvd_of_lt hdiv hlt)
  | k + 1, t => by
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_repMask d hd k]
    by_cases hle : d * 2 ^ k ≤ t
    · have hlt_false : ¬ (t < d * 2 ^ k) := Nat.not_lt.mpr hle
      simp only [hlt_false, and_false, decide_false, Bool.false_or, ge_iff_le, hle, decide_true, Bool.true_and]
      have hsub : d ∣ t - d * 2 ^ k ↔ d ∣ t := by
        have hmul : d ∣ d * 2 ^ k := dvd_mul_right d _
        exact Nat.dvd_sub_iff_left hle hmul
      have hpow : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      simp only [hsub, hpow]
      have hlt_iff : t - d * 2 ^ k < d * 2 ^ k ↔ t < d * 2 ^ k + d * 2 ^ k := by omega
      simp [hlt_iff]
    · have hlt : t < d * 2 ^ k := Nat.lt_of_not_ge hle
      have hlt2 : t < d * 2 ^ (k + 1) := by
        have : d * 2 ^ k ≤ d * 2 ^ (k + 1) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      simp [hle, hlt, hlt2]

def compRow (B d : ℕ) : ℕ :=
  (repMask d 12) <<< (2 * d)

theorem not_prime_of_testBit_compRow {B d t : ℕ} (hd : 2 ≤ d)
    (h : (compRow B d).testBit t = true) : ¬ Nat.Prime t := by
  simp only [compRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  have hdvd : d ∣ t := by
    obtain ⟨m, hm⟩ := hbit.1
    refine ⟨m + 2, ?_⟩
    rw [Nat.mul_add]
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

def compMask (B : ℕ) : ℕ → ℕ
  | 0 => 3
  | j + 1 => compMask B j ||| compRow B (j + 2)

theorem not_prime_of_testBit_compMask {B t : ℕ} :
    ∀ j : ℕ, (compMask B j).testBit t = true → ¬ Nat.Prime t
  | 0, h => by
    have : t < 2 := by
      by_contra hge
      have hdiv : 3 / 2 ^ t = 0 := Nat.div_eq_of_lt (by
        have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      simp [compMask, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at h
    intro hp
    have := hp.two_le
    omega
  | j + 1, h => by
    simp only [compMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact not_prime_of_testBit_compMask j h1
    · exact not_prime_of_testBit_compRow (by omega) h2

def shiftCompRow (B M d : ℕ) : ℕ :=
  (repMask d 12) <<< (M % d)

theorem dvd_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d) (hx : x ≤ M)
    (h : (shiftCompRow B M d).testBit x = true) : d ∣ (M - x) := by
  simp only [shiftCompRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  obtain ⟨q, hq⟩ := hbit.1
  refine ⟨M / d - q, ?_⟩
  have hdiv : d * (M / d) + M % d = M := Nat.div_add_mod M d
  have hle_q : q ≤ M / d := by
    have : d * q ≤ d * (M / d) := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  rw [Nat.mul_sub]
  omega

theorem not_prime_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d)
    (hx : x + 2 * d ≤ M) (h : (shiftCompRow B M d).testBit x = true) :
    ¬ Nat.Prime (M - x) := by
  have hdvd := dvd_sub_of_testBit_shiftCompRow hd (by omega) h
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

theorem mark {x d : ℕ} (hd : 2 ≤ d) (h : d ∣ x) (hl : 2*d ≤ x) (hx : x ≤ 2300) :
    (compRow 2300 d).testBit x = true := by
  simp only [compRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    testBit_repMask d (by omega)]
  refine ⟨hl, (Nat.dvd_sub_iff_left hl (dvd_mul_left d 2)).mpr h, ?_⟩
  have hq : 2300 / d < 2^12 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hh := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp hq
  rw [Nat.mul_comm d]
  exact lt_of_le_of_lt (by omega : x - 2*d ≤ 2300) hh

theorem marked {x d : ℕ} (hd : 2 ≤ d) (h : (compRow 2300 d).testBit x = true) :
    ∀ j : ℕ, d ≤ j+1 → (compMask 2300 j).testBit x = true
  | 0, _ => by omega
  | j+1, hj => by
    rw [compMask, Nat.testBit_or, Bool.or_eq_true]
    by_cases e : d = j+2
    · exact Or.inr (e ▸ h)
    · exact Or.inl (marked hd h j (by omega))

theorem primal {x : ℕ} (h : 5 ≤ x) (hx : x ≤ 2300) :
    Nat.Prime x ↔ (compMask 2300 47).testBit x = false := by
  constructor
  · intro hp
    exact Bool.eq_false_iff.mpr (fun ht => not_prime_of_testBit_compMask 47 ht hp)
  intro he
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hn
  have hd := (Nat.minFac_prime (by omega : x ≠ 1)).two_le
  rw [sq] at hs
  have hu : x.minFac ≤ 48 := by
    by_contra! hh
    have := Nat.mul_le_mul hh hh
    omega
  have hl := Nat.mul_le_mul_right x.minFac hd
  have := marked hd (mark hd (Nat.minFac_dvd x) (by omega) hx) 47 hu
  simp [he] at this

def shifted : List ℕ → ℕ
  | [] => 0
  | d::ds => shiftCompRow 2300 311932 (min 560 (d+2)) ||| shifted ds

theorem excluded {x : ℕ} (hx : x ≤ 2300) (hp : Nat.Prime (311932-x)) :
    ∀ ds, (shifted ds).testBit x = false
  | [] => by simp [shifted]
  | d::ds => by
    rw [shifted, Nat.testBit_or, excluded hx hp ds, Bool.or_false]
    exact Bool.eq_false_iff.mpr fun ht =>
      not_prime_sub_of_testBit_shiftCompRow (by omega) (by omega) ht hp
def divisors : List ℕ := [1, 3, 5, 9, 11, 15, 17, 21, 29, 35, 39, 41, 45, 51, 57, 65, 71, 87, 95, 99, 101, 107, 125, 149, 155, 161, 171, 177, 179, 227, 237, 239, 255, 269, 281, 305, 329, 351, 377, 381, 407, 489]
def R : ℕ := 1092490602964480316023744613512095597825670119034050861003470518716506332791196642900137613501399041
def C : ℕ := 436665740009815211560610079930268280727764212737210726939423615583856981248735735189378385552997964694287071853644151879439324444426888688282461013287014218905843892546271131384338655825969357383892250503054113652183691446347940301686270644329924876152792495881795119184650100193606624518047997777937251155568188119056518884533185345346186892251129529878081879908031300728182869309770455203776711217850507413838952079093965079862807513992816102420375449700780842829113972574801333531343847920501182595980543719718457610898893157626982133040923557207997369915625989141578854414152892310425439075210051411216611380158633941206460510458164994812678774691613740032441411439521214073031965606795091
def S : ℕ := 459919822666507451951352184097909800794145385413120927348307227377527791558906110566320782376386272857389937158816979530383791504459145186445541911687907745714321562603396884578753742552308899261668393446985611491277041030936207643019381497771782637739579361496444470534384823187376870376054130456918834725463483279808825751696788294855234258489784686151711871679765291421665814543408525262150436162548073786933383795792987362205701831942395370182041709594431682130100238791956585713720510642077884416798944828446055234572638842240250131766148244487609977142472806980231719117722731832286347624721861933771079450114079035650445399317233281614617265960924016876725675997434607759105436749119230
theorem cval : compMask 2300 47 % (1 <<< 2301) = C := Eq.refl C
theorem sval : shifted divisors % (1 <<< 2301) = S := Eq.refl S

def closed (d : ℕ) : Bool :=
  (((R <<< d) % (1 <<< 330)) ||| R) == R

def scan (b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, _, _ => a == b
  | n+1, a, c, s =>
    (c % 2 == 1 || s % 2 == 1 || closed (a+1)) &&
      scan b n (a + (1 - c % 2)) (c >>> 1) (s >>> 1)


def pool := (Finset.range 311932).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
def cnt (x : ℕ) := (pool.filter (fun q => q < x)).card

theorem cbit {x : ℕ} (h : 5 ≤ x) (u : x ≤ 2300) :
    x ∈ pool ↔ (C >>> x) % 2 = 0 := by
  have e := congrArg (fun z : ℕ => z.testBit x) cval
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, decide_eq_true (by omega : x < 2301),
    Bool.true_and] at e
  have f := Nat.testBit_shiftRight (i := x) (j := 0) C
  rw [Nat.testBit_zero, Nat.add_zero] at f
  simp only [pool, Finset.mem_filter, Finset.mem_range, show x < 311932 by omega, h,
    true_and, primal h u, e, ← f, decide_eq_false_iff_not]
  omega

theorem sbit {x : ℕ} (u : x ≤ 2300) (hp : 311932-x ∈ pool) :
    (S >>> x) % 2 ≠ 1 := by
  have e := congrArg (fun z : ℕ => z.testBit x) sval
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, decide_eq_true (by omega : x < 2301),
    Bool.true_and, excluded u (Finset.mem_filter.mp hp).2.2] at e
  rw [← Nat.add_zero x, ← Nat.testBit_shiftRight, Nat.testBit_zero] at e
  exact of_decide_eq_false e.symm

def Good (x a : ℕ) : Prop :=
  cnt x = a ∧ ∀ p < x, p ∈ pool → 311932-p ∈ pool → closed (cnt p + 1) = true

theorem step {x a b n : ℕ} (h : 5 ≤ x) (u : x+n ≤ 2300) (g : Good x a)
    (w : scan b n a (C >>> x) (S >>> x) = true) : Good (x+n) b := by
  induction n generalizing x a with
  | zero =>
    simp [scan] at w
    exact w ▸ g
  | succ n ih =>
    rw [scan, Bool.and_eq_true, ← Nat.shiftRight_add, ← Nat.shiftRight_add] at w
    rw [show x+(n+1) = x+1+n by omega]
    refine ih (by omega) (by omega) ?_ w.2
    constructor
    · have ga := g.1
      unfold cnt at ga ⊢
      by_cases hx : x ∈ pool
      · have he : pool.filter (fun q => q < x+1) = insert x (pool.filter (fun q => q < x)) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_insert]
          by_cases eq : q = x
          · subst q; simp [hx]
          · simp [eq, show q < x+1 ↔ q < x by omega]
        rw [he, Finset.card_insert_of_notMem (by simp), ga, (cbit h (by omega)).mp hx]
      · have he : pool.filter (fun q => q < x+1) = pool.filter (fun q => q < x) := by
          ext q
          by_cases eq : q = x
          · subst q; simp [hx]
          · simp [show q < x+1 ↔ q < x by omega]
        rw [he, ga]
        have := mt (cbit h (by omega)).mpr hx
        omega
    · intro p hp pm pn
      by_cases e : p = x
      · subst p
        have hh := w.1
        simp only [Bool.or_eq_true, beq_iff_eq, (cbit h (by omega)).mp pm,
          sbit (by omega) pn] at hh
        rw [g.1]
        simpa using hh
      · exact g.2 p (by omega) pm pn

theorem g5 : Good 5 0 := by
  have he : pool.filter (fun q => q < 5) = ∅ := by
    ext q
    simp [pool]
    omega
  refine ⟨by simp [cnt, he], ?_⟩
  intro p hp pm
  have := (Finset.mem_filter.mp pm).2.1
  omega
theorem g69 : Good 69 17 := step (x := 5) (n := 64) (by omega) (by omega) g5 (by rfl)
theorem g133 : Good 133 30 := step (x := 69) (n := 64) (by omega) (by omega) g69 (by rfl)
theorem g197 : Good 197 42 := step (x := 133) (n := 64) (by omega) (by omega) g133 (by rfl)
theorem g261 : Good 261 53 := step (x := 197) (n := 64) (by omega) (by omega) g197 (by rfl)
theorem g325 : Good 325 64 := step (x := 261) (n := 64) (by omega) (by omega) g261 (by rfl)
theorem g389 : Good 389 74 := step (x := 325) (n := 64) (by omega) (by omega) g325 (by rfl)
theorem g453 : Good 453 85 := step (x := 389) (n := 64) (by omega) (by omega) g389 (by rfl)
theorem g517 : Good 517 95 := step (x := 453) (n := 64) (by omega) (by omega) g453 (by rfl)
theorem g581 : Good 581 104 := step (x := 517) (n := 64) (by omega) (by omega) g517 (by rfl)
theorem g645 : Good 645 115 := step (x := 581) (n := 64) (by omega) (by omega) g581 (by rfl)
theorem g709 : Good 709 124 := step (x := 645) (n := 64) (by omega) (by omega) g645 (by rfl)
theorem g773 : Good 773 134 := step (x := 709) (n := 64) (by omega) (by omega) g709 (by rfl)
theorem g837 : Good 837 143 := step (x := 773) (n := 64) (by omega) (by omega) g773 (by rfl)
theorem g901 : Good 901 152 := step (x := 837) (n := 64) (by omega) (by omega) g837 (by rfl)
theorem g965 : Good 965 160 := step (x := 901) (n := 64) (by omega) (by omega) g901 (by rfl)
theorem g1029 : Good 1029 170 := step (x := 965) (n := 64) (by omega) (by omega) g965 (by rfl)
theorem g1093 : Good 1093 180 := step (x := 1029) (n := 64) (by omega) (by omega) g1029 (by rfl)
theorem g1157 : Good 1157 189 := step (x := 1093) (n := 64) (by omega) (by omega) g1093 (by rfl)
theorem g1221 : Good 1221 197 := step (x := 1157) (n := 64) (by omega) (by omega) g1157 (by rfl)
theorem g1285 : Good 1285 206 := step (x := 1221) (n := 64) (by omega) (by omega) g1221 (by rfl)
theorem g1349 : Good 1349 215 := step (x := 1285) (n := 64) (by omega) (by omega) g1285 (by rfl)
theorem g1413 : Good 1413 221 := step (x := 1349) (n := 64) (by omega) (by omega) g1349 (by rfl)
theorem g1477 : Good 1477 231 := step (x := 1413) (n := 64) (by omega) (by omega) g1413 (by rfl)
theorem g1541 : Good 1541 240 := step (x := 1477) (n := 64) (by omega) (by omega) g1477 (by rfl)
theorem g1605 : Good 1605 250 := step (x := 1541) (n := 64) (by omega) (by omega) g1541 (by rfl)
theorem g1669 : Good 1669 260 := step (x := 1605) (n := 64) (by omega) (by omega) g1605 (by rfl)
theorem g1733 : Good 1733 267 := step (x := 1669) (n := 64) (by omega) (by omega) g1669 (by rfl)
theorem g1797 : Good 1797 276 := step (x := 1733) (n := 64) (by omega) (by omega) g1733 (by rfl)
theorem g1861 : Good 1861 281 := step (x := 1797) (n := 64) (by omega) (by omega) g1797 (by rfl)
theorem g1925 : Good 1925 291 := step (x := 1861) (n := 64) (by omega) (by omega) g1861 (by rfl)
theorem g1989 : Good 1989 298 := step (x := 1925) (n := 64) (by omega) (by omega) g1925 (by rfl)
theorem g2053 : Good 2053 307 := step (x := 1989) (n := 64) (by omega) (by omega) g1989 (by rfl)
theorem g2117 : Good 2117 317 := step (x := 2053) (n := 64) (by omega) (by omega) g2053 (by rfl)
theorem g2181 : Good 2181 325 := step (x := 2117) (n := 64) (by omega) (by omega) g2117 (by rfl)
theorem g2245 : Good 2245 332 := step (x := 2181) (n := 64) (by omega) (by omega) g2181 (by rfl)
theorem g2300 : Good 2300 340 := step (x := 2245) (n := 55) (by omega) (by omega) g2245 (by rfl)

theorem carry {d t : ℕ} (hd : closed d = true) (dt : d ≤ t) (ht : t ≤ 329)
    (hm : R.testBit t = false) : R.testBit (t-d) = false := by
  unfold closed at hd
  have e := congrArg (fun z : ℕ => z.testBit t) (eq_of_beq hd)
  simp only [Nat.testBit_or, Nat.shiftLeft_eq 1, one_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, decide_eq_true dt, decide_eq_true (by omega : t < 330),
    Bool.true_and, hm, Bool.or_false] at e
  exact e

theorem allowed {p : ℕ} (pm : p ∈ pool) (pn : 311932-p ∈ pool)
    (hr : cnt p + 1 ≤ 329) : closed (cnt p + 1) = true := by
  apply g2300.2 p _ pm pn
  by_contra! h
  have e : cnt 2300 ≤ cnt p := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨m, l⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨m, lt_of_lt_of_le l h⟩
  rw [g2300.1] at e
  omega

end FastBitmaskSieve
open FastBitmaskSieve

theorem Conjectures.Cuts.Refuted9de1b47e90f4d05ec47231b : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let r := fun p : ℕ => (P.filter (fun q => q<p)).card+1
      let D := P.filter (fun p => n-p ∈ P)
      ∃ F : ℕ → ℚ, F 0=1 ∧
        (∀ t : ℕ, 0<t → t ≤ 2*k^2 →
          (t : ℚ)*F t = ∑ p ∈ D.filter (fun p => r p ≤ t), F (t-r p)) ∧
        ∀ t : ℕ, k^2 ≤ t → t ≤ 2*k^2 → 1 ≤ (k : ℚ)^7 * F t) := by

  intro H
  have hl : Nat.log 2 311932 = 18 := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  specialize H 311932 (by omega) ⟨155966, by omega⟩
  rw [hl] at H
  obtain ⟨F, _, recF, bound⟩ := H
  have vanish : ∀ t : ℕ, t ≤ 329 → R.testBit t = false → F t = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht hm
      have pos : 0 < t := by
        by_contra! h
        have : t = 0 := by omega
        subst t
        have e : R.testBit 0 = true := by rfl
        simp [e] at hm
      have eq := recF t pos (by omega)
      have z : (t : ℚ) * F t = 0 := by
        rw [eq]
        apply Finset.sum_eq_zero
        intro p hp
        obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hp
        obtain ⟨pm, pn⟩ := Finset.mem_filter.mp hp
        change cnt p + 1 ≤ t at hr
        change F (t-(cnt p+1)) = 0
        exact ih _ (by omega) (by omega) (carry (allowed pm pn (by omega)) hr ht hm)
      exact (mul_eq_zero.mp z).resolve_left (Nat.cast_ne_zero.mpr pos.ne')
  have hb := bound 329 (by omega) (by omega)
  rw [vanish 329 le_rfl (by rfl), mul_zero] at hb
  exact (not_le_of_gt one_pos) hb
