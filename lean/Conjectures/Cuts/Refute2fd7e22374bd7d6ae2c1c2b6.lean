import Mathlib
namespace FibMask
open Finset
def pat (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let w := pat d k; w ||| (w <<< (d * 2^k))

lemma pattern (d k p : ℕ) (hd : 0 < d) :
    (pat d k).testBit p = true ↔ p < d * 2^k ∧ d ∣ p := by
  induction k generalizing p with
  | zero =>
    rw [pat, show (1:ℕ) = 2^0 by rfl, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, pow_zero, mul_one]
    constructor
    · rintro rfl; simp [hd]
    · rintro ⟨hl, h⟩
      by_contra he
      exact (not_le_of_gt hl) (Nat.le_of_dvd (by omega) h)
  | succ k ih =>
    simp only [pat, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← mul_assoc]
    by_cases h : d * 2^k ≤ p
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_right d _)]
      omega
    · omega

def sieve : ℕ → ℕ
  | 0 => 3
  | j+1 => let d := j+2
           sieve j ||| (pat d (17 - Nat.log 2 d) <<< (2*d))
def primes := (2^66129 - 1) ^^^ (sieve 257 &&& (2^66129-1))
lemma span (d : ℕ) (hd : 2 ≤ d) : 66129 ≤ d * 2^(17 - Nat.log 2 d) := by
  have e := Nat.pow_log_le_self 2 (x := d) (by omega)
  calc
    _ ≤ 2^17 := by decide
    _ ≤ 2^(Nat.log 2 d + (17 - Nat.log 2 d)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ e

lemma sieve_hit (p j : ℕ) (hp : p < 66129) :
    (sieve j).testBit p = true ↔ p < 2 ∨
      ∃ d, 2 ≤ d ∧ d ≤ j+1 ∧ 2*d ≤ p ∧ d ∣ p := by
  induction j with
  | zero =>
    rw [sieve, show (3:ℕ) = 2^2 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact ⟨Or.inl, by rintro (h|⟨d,h,h',-⟩) <;> omega⟩
  | succ j ih =>
    simp only [sieve, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, pattern (j+2) _ _ (by omega)]
    constructor
    · rintro ((h|⟨d,h,h',he⟩)|⟨h,-,he⟩)
      · exact .inl h
      · exact .inr ⟨d,h,by omega,he⟩
      · exact .inr ⟨j+2,by omega,by omega,h,(Nat.dvd_sub_iff_left h (dvd_mul_left _ _)).mp he⟩
    · rintro (h|⟨d,h,h',he,hv⟩)
      · exact .inl (.inl h)
      by_cases e : d = j+2
      · subst d
        have := span (j+2) (by omega)
        exact .inr ⟨he,by omega,(Nat.dvd_sub_iff_left he (dvd_mul_left _ _)).mpr hv⟩
      · exact .inl (.inr ⟨d,h,by omega,he,hv⟩)

lemma correct (p : ℕ) : primes.testBit p = true ↔ p < 66129 ∧ p.Prime := by
  simp only [primes, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < 66129
  · simp [hp, ← Bool.not_eq_true, sieve_hit p 257 hp]
    constructor
    · rintro ⟨h, he⟩
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hl hv => ?_⟩
      have hu := Nat.le_sqrt.mp hl
      have h2 := Nat.mul_le_mul_right d hd
      have h3 := Nat.sqrt_le_sqrt hp.le
      have h4 : Nat.sqrt 66129 ≤ 258 := by rw [← Nat.lt_succ_iff, ← not_le, Nat.le_sqrt];decide
      exact he d hd (by omega) (by omega) hv
    · intro a
      refine ⟨a.two_le, fun d hd _ h hv => ?_⟩
      have := a.eq_one_or_self_of_dvd _ hv;omega
  · simp [hp]

def pcAux (d k x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => pcAux d k x i + ((x >>> i) &&& pat d k) % (2^d-1)
def pc (d k x : ℕ) := pcAux d k x d
def bits (x l : ℕ) := (range l).filter (fun i => x.testBit i)
lemma lane {d : ℕ} (hd : 0 < d) (y : ℕ)
    (hy : ∀ p, y.testBit p = true → d ∣ p) (l : ℕ) :
    y % 2^l ≡ (bits y l).card [MOD 2^d-1] := by
  induction l with
  | zero => simp [bits,Nat.mod_one];rfl
  | succ l ih =>
    have e := Nat.mod_add_div (y % (2^l*2)) (2^l)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at e
    rw [pow_succ,← e]
    unfold bits at *
    rw [range_add_one,filter_insert]
    by_cases h : y.testBit l = true
    · have a := hy l h
      have b : y / 2^l % 2 = 1 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using h
      rw [ite_eq_left h,card_insert_of_notMem (by simp),b,mul_one]
      apply ih.add
      obtain ⟨u,rfl⟩ := a
      have hh : 1 ≤ 2^d := Nat.one_le_two_pow
      have hm : 1 ≡ 2^d [MOD 2^d-1] := (Nat.modEq_iff_dvd' hh).mpr (dvd_refl _)
      rw [pow_mul]
      simpa using (hm.pow u).symm
    · have a : y / 2^l % 2 ≠ 1 := by simpa [Nat.testBit_eq_decide_div_mod_eq] using h
      rw [ite_eq_right h,show y / 2^l % 2 = 0 by omega,mul_zero,add_zero]
      exact ih

lemma auxSum (d k x i : ℕ) :
    pcAux d k x i = ∑ r ∈ range i, ((x >>> r) &&& pat d k) % (2^d-1) := by
  induction i with
  | zero => simp [pcAux]
  | succ i ih => rw [pcAux,ih,sum_range_succ]

lemma fast {d k x l : ℕ} (hd : 0 < d) (hl : l ≤ d*2^k)
    (hs : l < 2^d-1) (hx : x < 2^l) : pc d k x = (bits x l).card := by
  unfold pc
  rw [auxSum]
  symm
  have e := sum_card_fiberwise_eq_card_filter (bits x l) (range d) (fun p => p % d)
  rw [filter_true_of_mem (by intro p _; exact mem_range.mpr (Nat.mod_lt _ hd))] at e
  rw [← e]
  apply sum_congr rfl
  intro r hr
  have hr' := mem_range.mp hr
  let y := (x >>> r) &&& pat d k
  have ly : y < 2^l := lt_of_le_of_lt (Nat.and_le_left.trans (Nat.shiftRight_le x _)) hx
  have hy (p : ℕ) : y.testBit p = true ↔ x.testBit (r+p) = true ∧ p < d*2^k ∧ d ∣ p := by
    simp only [y,Nat.testBit_land,Bool.and_eq_true,Nat.testBit_shiftRight,pattern d k p hd]
  have u := lane hd y (fun p h => ((hy p).mp h).2.2) l
  have ll : (bits y l).card < 2^d-1 := lt_of_le_of_lt
    ((card_filter_le _ _).trans (card_range l).le) hs
  unfold Nat.ModEq at u
  rw [Nat.mod_eq_of_lt ly,Nat.mod_eq_of_lt ll] at u
  rw [u]
  symm
  refine card_bij' (fun i _ => r+i) (fun p _ => p-r) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h1,h2,h3⟩ := (hy i).mp (mem_filter.mp hi).2
    have le : r+i < l := by
      by_contra! he
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) he))] at h1
      contradiction
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr le,h1⟩,by simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd h3,Nat.mod_eq_of_lt hr']⟩
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    obtain ⟨hl',he⟩ := mem_filter.mp h1
    have ht := mem_range.mp hl'
    have hh : r ≤ p := h2 ▸ Nat.mod_le p d
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(hy _).mpr ⟨by rwa [Nat.add_sub_of_le hh],
      by omega,(Nat.modEq_iff_dvd' hh).mp (by rw [← h2];exact Nat.mod_modEq _ _)⟩⟩
  · intros;omega
  · intro p hp
    exact Nat.add_sub_of_le ((mem_filter.mp hp).2 ▸ Nat.mod_le _ _)

def base := (primes &&& (2^33065-1)) ^^^ 12
def pref (p : ℕ) := pc 17 12 (base % 2^p)
def encode (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | p::l => 2^(f p) ||| encode f l
def shift (u : ℕ) := (2047*u+341) % 2048
def tag (f : ℕ → ℕ) (p : ℕ) := if pref p < 2048 then f (pref p) else 2048
def revRow (d : ℕ) := pat d (17 - Nat.log 2 d) <<< (66128 % d)
def rev : ℕ → ℕ
  | 0 => 0
  | j+1 => rev j ||| revRow (j+2)
def good := base ^^^ (base &&& rev 257)
def L : List ℕ := [19, 61, 199, 229, 277, 367, 397, 409, 421, 499, 541, 547, 571, 577, 607, 631, 691, 709, 757, 859, 1009, 1039, 1117, 1201, 1237, 1249, 1279, 1381, 1549, 1747, 1801, 2131, 2179, 2221, 2287, 2347, 2437, 2521, 2539, 2551, 2689, 2707, 2719, 2731, 2767, 2791, 2797, 2851, 2887, 2917, 3001, 3049, 3061, 3259, 3301, 3469, 3511, 3547, 3631, 3727, 4057, 4111, 4201, 4219, 4441, 4447, 4519, 4567, 4621, 4657, 4789, 4831, 4987, 4999, 5077, 5101, 5167, 5209, 5227, 5449, 5479, 5521, 5527, 5701, 5791, 5839, 5857, 5869, 6037, 6091, 6199, 6337, 6421, 6469, 6547, 6571, 6619, 6661, 6709, 6907, 6961, 7207, 7219, 7297, 7417, 7549, 7561, 7591, 7687, 7717, 7759, 8017, 8101, 8269, 8377, 8419, 8431, 8461, 8527, 8599, 8641, 8731, 8761, 8779, 8887, 9091, 9187, 9199, 9319, 9349, 9391, 9397, 9601, 9619, 9649, 9661, 9697, 9769, 9817, 9829, 9859, 9931, 9949, 10141, 10321, 10627, 10687, 10729, 10789, 10837, 10909, 10957, 11071, 11119, 11149, 11251, 11299, 11329, 11497, 11527, 11551, 11587, 11719, 12007, 12037, 12211, 12241, 12409, 12511, 12517, 12577, 12601, 12721, 12829, 12889, 12967, 12979, 13147, 13171, 13177, 13249, 13267, 13291, 13381, 13417, 13567, 13627, 13759, 13807, 13879, 14071, 14107, 14221, 14341, 14407, 14437, 14449, 14551, 14767, 14779, 14821, 14887, 14929, 15139, 15199, 15271, 15289, 15307, 15361, 15541, 15601, 15667, 15787, 15817, 15901, 15907, 16189, 16339, 16381, 16417, 16447, 16651, 16699, 16759, 16831, 16921, 16927, 17011, 17047, 17137, 17239, 17257, 17341, 17377, 17449, 17467, 17509, 17539, 17791, 17881, 17971, 18049, 18181, 18211, 18217, 18427, 18637, 18859, 18979, 19009, 19069, 19087, 19267, 19309, 19381, 19441, 19447, 19489, 19681, 19687, 19717, 19777, 19801, 19819, 19867, 19891, 20029, 20101, 20107, 20149, 20287, 20431, 20809, 20947, 21001, 21067, 21121, 21157, 21169, 21211, 21277, 21319, 21481, 21487, 21739, 21757, 21859, 21871, 21997, 22027, 22039, 22111, 22159, 22369, 22501, 22531, 22549, 22717, 22807, 22921, 23011, 23167, 23227, 23269, 23431, 23539, 23557, 23629, 23671, 23677, 23719, 23971, 24109, 24169, 24181, 24391, 24469, 24481, 24517, 24847, 24859, 24907, 24967, 24979, 25111, 25117, 25189, 25261, 25309, 25357, 25537, 25609, 25621, 25657, 25741, 25771, 25939, 25951, 25999, 26017, 26029, 26041, 26119, 26227, 26251, 26449, 26497, 26731, 26947, 27031, 27109, 27211, 27277, 27337, 27361, 27457, 27697, 27751, 27799, 27847, 27961, 28081, 28297, 28411, 28429, 28537, 28549, 28579, 28591, 28621, 28627, 28687, 28759, 28771, 28789, 28807, 28927, 29131, 29209, 29251, 29347, 29389, 29437, 29569, 29587, 29599, 29671, 29851, 30091, 30259, 30319, 30559, 30637, 30727, 30817, 30871, 31039, 31069, 31147, 31189, 31231, 31321, 31477, 31627, 31657, 31699, 31957, 31981, 32089, 32191, 32257, 32299, 32359, 32371, 32377, 32491, 32719, 32779, 32797, 32839, 32917, 33037]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma cert : pref 33065 = 3542 ∧ good = encode id L ∧
    (encode (tag id) L &&& encode (tag shift) L) % 2^2048 = 0 := by decide +kernel
def pool := (Icc 5 (66128/2)).filter Nat.Prime
lemma baseOk (p : ℕ) : base.testBit p = true ↔ p ∈ pool := by
  rw [base,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_two_pow_sub_one]
  by_cases h : p < 5
  · have e : primes.testBit p = decide (p < 66129 ∧ p.Prime) := Bool.eq_iff_iff.mpr (by simp only [correct,decide_eq_true_eq])
    rw [e]
    simp only [pool,mem_filter,mem_Icc,show 66128 / 2 = 33064 by rfl]
    interval_cases p <;> decide
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 12 < 2^5)
      (Nat.pow_le_pow_right (by decide) (by omega : 5 ≤ p)))]
    simp only [Bool.xor_false,Bool.and_eq_true,correct,decide_eq_true_eq,pool,mem_filter,mem_Icc,show 66128 / 2 = 33064 by rfl]
    grind

lemma ranking (p : ℕ) (hp : p ≤ 33065) :
    pref p = (pool.filter (fun q => q < p)).card := by
  unfold pref
  rw [fast (by decide) (by omega : p ≤ 17*2^12) (by omega)
    (Nat.mod_lt _ (by positivity))]
  apply congrArg Finset.card
  ext q
  simp only [bits,mem_filter,mem_range,Nat.testBit_mod_two_pow,Bool.and_eq_true,
    decide_eq_true_eq,baseOk]
  tauto

lemma revEq (p j : ℕ) (hp : p ≤ 33064) (hj : j ≤ 257) :
    (rev j).testBit p = (sieve j).testBit (66128-p) := by
  induction j with
  | zero =>
    rw [rev,sieve,show (3:ℕ) = 2^2 - 1 by rfl,Nat.testBit_two_pow_sub_one]
    simp [show ¬ 66128-p < 2 by omega]
  | succ j ih =>
    have := span (j+2) (by omega)
    simp only [rev,sieve,Nat.testBit_lor,ih (by omega)]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [revRow,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,pattern (j+2) _ _ (by omega)]
    have hu : 2*(j+2) ≤ 66128-p := by omega
    rw [Nat.dvd_sub_iff_left hu (dvd_mul_left _ _), ← Nat.modEq_iff_dvd' (by omega : p ≤ 66128)]
    constructor
    · rintro ⟨h,-,he⟩
      exact ⟨hu,by omega,((Nat.modEq_iff_dvd' h).mpr he).symm.trans (Nat.mod_modEq _ _)⟩
    · rintro ⟨-,-,h⟩
      have e : p % (j+2) = 66128 % (j+2) := h
      have he : 66128 % (j+2) ≤ p := e ▸ Nat.mod_le p _
      exact ⟨he,by omega,(Nat.modEq_iff_dvd' he).mp ((Nat.mod_modEq _ _).trans h.symm)⟩
lemma goodBit (p : ℕ) (hp : p ∈ pool) (h : Nat.Prime (66128-p)) :
    good.testBit p = true := by
  have hl := (mem_Icc.mp (mem_filter.mp hp).1).2
  have e := (correct (66128-p)).mpr ⟨by omega,h⟩
  simp only [primes,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_two_pow_sub_one,
    decide_eq_true (by omega : 66128-p < 66129),Bool.and_true] at e
  rw [good,Nat.testBit_xor,Nat.testBit_land,(baseOk p).mpr hp,revEq _ _ hl (by decide),Bool.true_and]
  exact e

lemma encoded (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (encode f l).testBit i = true ↔ ∃ p ∈ l, f p = i := by
  induction l with
  | nil => simp [encode]
  | cons a l ih =>
    simp only [encode,Nat.testBit_lor,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    grind

lemma disj (l : List ℕ) (p q : ℕ)
    (he : (encode (tag id) l &&& encode (tag shift) l) % 2^2048 = 0)
    (hp : (encode id l).testBit p = true) (hq : (encode id l).testBit q = true)
    (a : pref p < 2048) (b : pref q < 2048) (h : shift (pref p) = pref q) : False := by
  obtain ⟨p,r,rfl⟩ := (encoded _ _ _).mp hp
  obtain ⟨q,s,rfl⟩ := (encoded _ _ _).mp hq
  change pref p < 2048 at a
  change pref q < 2048 at b
  change shift (pref p) = pref q at h
  have x := (encoded l (tag id) (pref q)).mpr ⟨q,s,by simp only [tag,b,ite_true,id]⟩
  have y := (encoded l (tag shift) (pref q)).mpr ⟨p,r,by simp only [tag,a,ite_true,h]⟩
  have ee := congrArg (fun z : ℕ => z.testBit (pref q)) he
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_land,x,y,decide_eq_true b] at ee
  simp at ee

lemma size : pool.card = 3542 := by
  have e := ranking 33065 (by decide)
  rw [filter_true_of_mem (by intro p hp;have := (mem_Icc.mp (mem_filter.mp hp).1).2;omega)] at e
  exact e.symm.trans cert.1
lemma exclusion (p q : ℕ) (hp : p ∈ pool) (hq : q ∈ pool)
    (ap : Nat.Prime (66128-p)) (aq : Nat.Prime (66128-q))
    (a : pref p < 2048) (b : pref q < 2048) (h : shift (pref p) = pref q) : False := by
  have g := goodBit p hp ap
  have f := goodBit q hq aq
  rw [cert.2.1] at g f
  exact disj L p q cert.2.2 g f a b h

def statement (n : ℕ) (P : Finset ℕ) (m : ℕ) :=
      let r := fun p : ℕ => (P.filter (fun q => q < p)).card
      ∃ D : Finset ℕ, D ⊆ P ∧ D.card^2 ≤ 3*m*Nat.log 2 n ∧
        (∀ p ∈ D, r p < m ∧ Nat.Prime (n-p)) ∧
        ∀ a b : ℕ, a < m → Odd a → b < m →
          ∃ p ∈ D, ∃ q ∈ D, (a*r p + b) % m = r q

lemma transfer (P : Finset ℕ) (f : ℕ → ℕ)
    (hs : P.card = 3542)
    (hr : ∀ p ∈ P, f p = (P.filter (fun q => q < p)).card)
    (hn : ∀ p q : ℕ, p ∈ P → q ∈ P → Nat.Prime (66128-p) → Nat.Prime (66128-q) →
      f p < 2048 → f q < 2048 → shift (f p) = f q → False)
    (hu : statement 66128 P (2^(Nat.log 2 P.card))) : False := by
  rw [hs,show 2^(Nat.log 2 3542) = 2048 by decide] at hu
  obtain ⟨D,hD,_,hd,e⟩ := hu
  obtain ⟨p,hp,q,hq,h⟩ := e 2047 341 (by decide) ⟨1023,rfl⟩ (by decide)
  have ep := hd p hp
  have eq := hd q hq
  apply hn p q (hD hp) (hD hq) ep.2 eq.2
  · rw [hr p (hD hp)];exact ep.1
  · rw [hr q (hD hq)];exact eq.1
  · rw [hr p (hD hp),hr q (hD hq)];exact h

lemma ranked (p : ℕ) (hp : p ∈ pool) :
    pref p = (pool.filter (fun q => q < p)).card :=
  ranking p (Nat.le_trans (mem_Icc.mp (mem_filter.mp hp).1).2 (by decide))
lemma liftStatement
    (h : ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Icc 5 (n/2)).filter Nat.Prime
      statement n P (2^(Nat.log 2 P.card))) (n : ℕ) (hn : 65536 ≤ n) (he : Even n)
    (P : Finset ℕ) (hP : P = (Icc 5 (n/2)).filter Nat.Prime) :
    statement n P (2^(Nat.log 2 P.card)) := by
  subst P
  exact h n hn he
end FibMask
open FibMask
theorem Conjectures.Cuts.Refute2fd7e22374bd7d6ae2c1c2b6 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Icc 5 (n/2)).filter Nat.Prime
      let m := 2^(Nat.log 2 P.card)
      let r := fun p : ℕ => (P.filter (fun q => q < p)).card
      ∃ D : Finset ℕ, D ⊆ P ∧ D.card^2 ≤ 3*m*Nat.log 2 n ∧
        (∀ p ∈ D, r p < m ∧ Nat.Prime (n-p)) ∧
        ∀ a b : ℕ, a < m → Odd a → b < m →
          ∃ p ∈ D, ∃ q ∈ D, (a*r p + b) % m = r q) := by

  intro H
  have hh := liftStatement H 66128 (by decide) ⟨33064,rfl⟩ pool rfl
  exact transfer pool pref FibMask.size ranked exclusion hh
