import Conjectures.ArxivProblems.FactorialSeparation.Part01

namespace FactorialSeparation
open Nat Finset

lemma exponent_lt_two_mul {n m k d : ℕ} (hn : 8 ≤ n)
    (hm : 2 ≤ m) (hk : 2 ≤ k) (hd : 0 < d) (hdn : d ≤ n)
    (heq : m^k = n.factorial + d ∨ n.factorial = m^k + d) : k < 2*n := by
  have hb := half_lt_base hn hm hk hd hdn heq
  by_contra! hbnd
  have hm2 : 2*n ≤ m*m := by
    exact le_trans (by omega) (Nat.mul_le_mul_right m (show 4 ≤ m by omega))
  have hlo : (2*n)^n ≤ m^k := by
    calc
      (2*n)^n ≤ (m*m)^n := Nat.pow_le_pow_left hm2 n
      _ = m^(2*n) := by rw [pow_mul, pow_two]
      _ ≤ m^k := Nat.pow_le_pow_right (by omega) hbnd
  have hf := Nat.factorial_le_pow n
  have hlarge : n^n+n < (2*n)^n := by
    rw [mul_pow]
    have h2 : 3 ≤ (2:ℕ)^n := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h3 := Nat.mul_le_mul_right (n^n) h2
    have hnn : n ≤ n^n := by
      simpa only [pow_one] using (Nat.pow_le_pow_right (show 0<n by omega) (show 1 ≤ n by omega))
    omega
  omega

lemma reduce_to_prime (H : ∀ n m k : ℕ, 8 ≤ n → 2 ≤ m → k.Prime →
    n < (Int.ofNat n.factorial - (Int.ofNat m)^k).natAbs) :
    ∀ n m k : ℕ, 8 ≤ n → 2 ≤ m → 2 ≤ k →
      (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ)^k| := by
  intro n m k hn hm hk
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  obtain ⟨s, he⟩ := hpk
  have hs : 0 < s := by by_contra! h; simp [show s=0 by omega] at he; omega
  have hm' : 2 ≤ m^s := by
    have h := Nat.pow_le_pow_right (show 0 < m by omega) (show 1 ≤ s by omega)
    simpa using hm.trans (by simpa using h)
  have h := H n (m^s) p hn hm' hp
  change n < ((n.factorial : ℤ) - (((m^s : ℕ) : ℤ)^p)).natAbs at h
  rw [Nat.cast_pow, ← pow_mul, mul_comm s p, ← he] at h
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

lemma near_power_disjunction {n m k : ℕ} (hn : 8 ≤ n) (hk : 2 ≤ k)
    (h : (Int.ofNat n.factorial - (Int.ofNat m)^k).natAbs ≤ n) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (m^k = n.factorial+d ∨ n.factorial = m^k+d) := by
  have ne := not_factorial_power (m := m) hn hk
  rcases lt_or_gt_of_ne ne with hlt|hgt
  · refine ⟨m^k-n.factorial, by omega, ?_, Or.inl (by omega)⟩
    have he : (Int.ofNat n.factorial - (Int.ofNat m)^k).natAbs = m^k-n.factorial := by
      have ht : (n.factorial : ℤ) < ((m^k : ℕ) : ℤ) := by exact_mod_cast hlt
      change ((n.factorial : ℤ) - (m : ℤ)^k).natAbs = _
      apply Int.ofNat_inj.mp
      rw [Int.natCast_natAbs, abs_of_neg (sub_neg.mpr (by exact_mod_cast hlt : (n.factorial : ℤ) < (m : ℤ)^k)), Nat.cast_sub hlt.le, Nat.cast_pow]
      ring
    rwa [he] at h
  · refine ⟨n.factorial-m^k, by omega, ?_, Or.inr (by omega)⟩
    have he : (Int.ofNat n.factorial - (Int.ofNat m)^k).natAbs = n.factorial-m^k := by
      change ((n.factorial : ℤ) - (m : ℤ)^k).natAbs = _
      apply Int.ofNat_inj.mp
      rw [Int.natCast_natAbs, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hgt.le : (m : ℤ)^k ≤ (n.factorial : ℤ))), Nat.cast_sub hgt.le, Nat.cast_pow]
    rwa [he] at h

end FactorialSeparation
namespace FactorialSeparation

theorem square_mod_eight : ∀ m s d : ZMod 8,
    (s = 1 ∨ s = -1) → d.val % 2 = 1 → m^2 = s*d → m^2 = 1 := by decide +kernel

lemma no_square_prime_displacement {n m l : ℕ} {s : ℤ}
    (hn : 8 ≤ n) (hl : l.Prime) (hnl : n < 2*l) (hln : l ≤ n)
    (hs : s = 1 ∨ s = -1) (he : (m : ℤ)^2 = n.factorial + s*l) : False := by
  letI : Fact l.Prime := ⟨hl⟩
  have hl2 : l ≠ 2 := by omega
  have hlo := (Nat.Prime.mod_two_eq_one_iff_ne_two hl).2 hl2
  have hfac {q : ℕ} [NeZero q] (hq : q ≤ n) (hqpos : 0 < q) :
      (m : ZMod q)^2 = (s : ZMod q) * (l : ZMod q) := by
    have hz : (n.factorial : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_factorial hqpos hq)
    have e := congrArg (fun a : ℤ => (a : ZMod q)) he
    push_cast at e
    simpa only [hz, zero_add] using e
  have h8 := hfac (q := 8) hn (by decide)
  have h8s : ((s : ℤ) : ZMod 8) = 1 ∨ ((s : ℤ) : ZMod 8) = -1 := by
    rcases hs with rfl|rfl <;> simp
  have h8one := square_mod_eight (m : ZMod 8) (s : ZMod 8) (l : ZMod 8)
    h8s (by rw [ZMod.val_natCast]; omega) h8
  have hs8 : (s : ZMod 8) * (l : ZMod 8) = 1 := h8.symm.trans h8one
  have hres : (s = 1 ∧ l % 8 = 1) ∨ (s = -1 ∧ l % 8 = 7) := by
    rcases hs with rfl | rfl
    · left
      simp only [Int.cast_one, one_mul] at hs8
      exact ⟨rfl, by simpa [ZMod.val_natCast, show (1 : ZMod 8).val = 1 by decide] using congrArg ZMod.val hs8⟩
    · right
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hs8
      have hn7 : (l : ZMod 8) = -1 := by simpa using congrArg Neg.neg hs8
      exact ⟨rfl, by simpa [ZMod.val_natCast] using congrArg ZMod.val hn7⟩
  have prime_res (p : ℕ) (pp : p.Prime) (hp : p < l) : legendreSym l (p : ℤ) = 1 := by
    by_cases h2 : p = 2
    · subst p
      change legendreSym l 2 = 1
      rw [legendreSym.at_two hl2]
      rcases hres with ⟨_,h⟩|⟨_,h⟩ <;> rw [ZMod.χ₈_nat_mod_eight, h] <;> decide
    letI : Fact p.Prime := ⟨pp⟩
    have hpo := (Nat.Prime.eq_two_or_odd pp).resolve_left h2
    have hlnz : (l : ZMod p) ≠ 0 := by
      intro hh
      have h := (ZMod.natCast_eq_zero_iff l p).1 hh
      rcases (Nat.dvd_prime hl).1 h with e|e
      · exact pp.ne_one e
      · omega
    have hm : (m : ZMod p) ≠ 0 := by
      have hnz : (s : ZMod p) ≠ 0 := by rcases hs with rfl | rfl <;> simp
      intro h
      have hsq := hfac (q := p) (by omega) pp.pos
      rw [h, zero_pow (by decide)] at hsq
      exact mul_ne_zero hnz hlnz hsq.symm
    have hsq : legendreSym p (s*(l:ℤ)) = 1 := by
      have h := legendreSym.sq_one' p (a := (m : ℤ)) (by exact_mod_cast hm)
      have heq : (↑((m : ℤ)^2) : ZMod p) = (↑(s*(l : ℤ)) : ZMod p) := by
        push_cast
        exact hfac (q := p) (by omega) pp.pos
      simpa only [legendreSym, heq] using h
    rw [legendreSym.mul] at hsq
    have hf : (-1 : ℤ) ^ (p/2 * (l/2)) = legendreSym p s := by
      rw [Nat.mul_comm, pow_mul]
      rcases hres with ⟨rfl,hr⟩|⟨rfl,hr⟩
      · rw [legendreSym.at_one]
        have heven : Even (l/2) := ⟨l/4, by omega⟩
        simp [heven.neg_one_pow]
      · rw [legendreSym.at_neg_one h2, ZMod.χ₄_eq_neg_one_pow hpo]
        have hodd : Odd (l/2) := ⟨l/4, by omega⟩
        simp [hodd.neg_one_pow]
    rw [legendreSym.quadratic_reciprocity' (p := p) (q := l) h2 hl2, hf]
    exact hsq
  have all_res (b : ℕ) (hb : 0 < b) (hbl : b < l) : legendreSym l (b : ℤ) = 1 := by
    induction b using Nat.strong_induction_on with
    | ind b ih =>
      rcases b with _|b
      · omega
      change legendreSym l (b.succ : ℤ) = 1
      by_cases ho : b.succ = 1
      · rw [ho]; exact legendreSym.at_one l
      obtain ⟨p, pp, j, heq⟩ := Nat.exists_prime_and_dvd ho
      have hj : 0 < j := by by_contra! h; simp [show j=0 by omega] at heq
      have hp := Nat.le_of_dvd hb (show p ∣ b.succ from ⟨j,heq⟩)
      have hjb : j < b.succ := by
        have h := Nat.mul_le_mul_right j pp.two_le
        omega
      rw [heq, Nat.cast_mul, legendreSym.mul, prime_res p pp (by omega),
        ih j hjb hj (by omega), one_mul]
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod l) (by simpa [ZMod.ringChar_zmod_n] using hl2)
  have hx0 : x ≠ 0 := by intro e; exact hx ⟨0, by simp [e]⟩
  have hval : 0 < x.val := Nat.pos_of_ne_zero (by
    intro h
    apply hx0
    simpa [h] using (ZMod.natCast_zmod_val x).symm)
  have h := all_res x.val hval (ZMod.val_lt x)
  have hnz : (((x.val : ℕ) : ℤ) : ZMod l) ≠ 0 := by simpa using hx0
  exact hx (by simpa using (legendreSym.eq_one_iff l hnz).1 h)

end FactorialSeparation

namespace FactorialSeparation
open Nat Real

lemma no_negative_square_shift {n a m : ℕ} (hn : 8 ≤ n) (ha : 0 < a)
    (ham : a ∣ m) (han : a^2 ≤ n) : n.factorial ≠ m^2+a^2 := by
  intro eq
  obtain ⟨x,hx⟩ := ham
  have hh : n.factorial = a^2*(x^2+1) := by rw [eq,hx]; ring
  have hv := valuation_lt_factorial hn (pow_pos ha 2) han Nat.prime_three (by omega)
  rw [hh,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply] at hv
  have hd := (Nat.prime_three.dvd_iff_one_le_factorization (by positivity : x^2+1≠0)).2
    (by omega : 1 ≤ (x^2+1).factorization 3)
  have hz : (↑(x^2+1 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have hb : ∀ t : ZMod 3, t^2+1 ≠ 0 := by decide +kernel
  exact hb _ hz

theorem factorialSquareComplete
    (finiteSieve : ∀ n a m : ℕ, 8 ≤ n → n < cutoffIndex .square → 0 < a →
      a^2 ≤ n → m^2 ≠ n.factorial+a^2)
    {n m d : ℕ} (hn : 8 ≤ n) (hm : 2 ≤ m) (hd : 0 < d) (hdn : d ≤ n)
    (he : m^2=n.factorial+d ∨ n.factorial=m^2+d) : False := by
  rcases displacement hn hm (by decide : 2≤2) hd hdn he with ⟨hp,hpn⟩ | ⟨a,ha,ham,rfl⟩
  · rcases he with he|he
    · apply no_square_prime_displacement hn hp hpn hdn (s := 1) (by simp)
      push_cast
      simpa using (show ((m:ℤ)^2) = n.factorial+(d:ℤ) by exact_mod_cast he)
    · apply no_square_prime_displacement hn hp hpn hdn (s := -1) (by simp)
      have hZ : (n.factorial:ℤ) = (m:ℤ)^2+(d:ℤ) := by exact_mod_cast he
      change (m:ℤ)^2 = (n.factorial:ℤ) + (-1 : ℤ) * (d:ℤ)
      linarith only [hZ]
  · rcases he with he|he
    · by_cases h : n < cutoffIndex .square
      · exact finiteSieve n a m hn h ha hdn he
      · have hh := factorialSquareBranch (by omega : 1≤n) ha hdn he
        have hg := weightedFactorial_gap .square (by omega : cutoffIndex .square ≤ n)
        exact (lt_asymm hh) hg
    · exact no_negative_square_shift hn ha ham hdn he

theorem factorialOddOfGap (high : Bool) {n m k d : ℕ} (hn : 8 ≤ n) (hm : 2 ≤ m)
    (hgap : weightedFactorial (oddRow high) n.factorial + 2*Real.log n + 22 <
      indexSlope (oddRow high)*Real.log (n.factorial:ℝ))
    (hk : powCutoff high ≤ k) (hd : 0 < d) (hdn : d≤n)
    (he : m^k=n.factorial+d ∨ n.factorial=m^k+d) : False := by
  let B := n.factorial/d
  let C := m^k/d
  have hBdvd : d ∣ n.factorial := Nat.dvd_factorial hd hdn
  have hCdvd : d ∣ m^k := by
    rcases he with h|h
    · exact h.symm ▸ Nat.dvd_add hBdvd (dvd_refl _)
    · rw [show m^k=n.factorial-d by omega]
      exact Nat.dvd_sub hBdvd (dvd_refl _)
  have hB : B*d=n.factorial := Nat.div_mul_cancel hBdvd
  have hC : C*d=m^k := Nat.div_mul_cancel hCdvd
  have hb : 0 < B := Nat.pos_of_ne_zero (fun hz => n.factorial_ne_zero (by simpa [hz] using hB.symm))
  have hc : 0 < C := Nat.pos_of_ne_zero (fun hz => pow_ne_zero k (by omega : m≠0) (by simpa [hz] using hC.symm))
  have hcon : B+1=C ∨ C+1=B := by
    rcases he with he|he
    · left
      apply Nat.eq_of_mul_eq_mul_right hd
      rw [add_mul,one_mul,hB,hC,he]
    · right
      apply Nat.eq_of_mul_eq_mul_right hd
      rw [add_mul,one_mul,hB,hC,he]
  have hcop : B.Coprime C := by
    have hbd := Nat.gcd_dvd_left B C
    have hcd := Nat.gcd_dvd_right B C
    rcases hcon with hh|hh
    · have z := Nat.dvd_sub hcd hbd
      rw [← hh,show B+1-B=1 by omega] at z
      simpa only [← hh] using (Nat.dvd_one.mp z)
    · have z := Nat.dvd_sub hbd hcd
      rw [← hh,show C+1-C=1 by omega] at z
      simpa only [← hh] using (Nat.dvd_one.mp z)
  have hsmall := factorialOddBranch high (by omega : 0<n) hd hdn hb hc hB hC hcop hcon hk
  have hf := hgap
  have hsl : indexSlope (oddRow high)=oddGamma high := by cases high <;> rfl
  rw [hsl] at hf
  linarith


theorem factorialOddLarge (high : Bool) {n m k d : ℕ} (hn : 8 ≤ n) (hm : 2 ≤ m)
    (hnl : cutoffIndex (oddRow high) ≤ n) (hk : powCutoff high ≤ k) (hd : 0 < d) (hdn : d≤n)
    (he : m^k=n.factorial+d ∨ n.factorial=m^k+d) : False :=
  factorialOddOfGap high hn hm (weightedFactorial_gap (oddRow high) hnl) hk hd hdn he

end FactorialSeparation

namespace FactorialSeparation
open Real Finset OAI.NumberTheory.Beal.Cyclic
noncomputable section

def primeWindow (x : ℕ) (p : Nat.Primes) : ℝ :=
  if p.val≤x then 1 else 0

lemma primeWindowFinite (x : ℕ) : (primeWindow x).HasFiniteSupport := by
  refine ((Set.finite_Iic x).preimage Subtype.val_injective.injOn).subset ?_
  intro p hp
  have h : primeWindow x p ≠ 0 := hp
  change p.val ≤ x
  by_contra! hh
  exact h (by simp [primeWindow,not_le.mpr hh])

lemma primeWindowLog (x : ℕ) :
    primeSum (primeWindow x) = Chebyshev.theta x := by
  classical
  let P := (Nat.primesLE x).subtype Nat.Prime
  have hmem (p : Nat.Primes) : p ∈ P ↔ p.val ≤ x := by
    exact Finset.mem_subtype.trans (Nat.mem_primesLE.trans (and_iff_left p.property))
  unfold primeSum
  rw [finsum_eq_sum_of_support_subset (s:=P) (fun p => primeWindow x p*log p.val) (by
    intro p hp
    apply (hmem p).2
    by_contra! he
    exact hp (by simp [primeWindow,not_le.mpr he]))]
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  calc
    _ = ∑ p ∈ P, log p.val := sum_congr rfl fun p h => by simp [primeWindow,(hmem p).1 h]
    _ = _ := (sum_subtype_eq_sum_filter (s:=Nat.primesLE x) (p:=Nat.Prime)
      (fun p : ℕ => log p)).trans (by
        rw [filter_eq_self.2 (fun _ h => (Nat.mem_primesLE.1 h).2)])

def squareFloors : List (ℕ×ℝ) :=
  [(1,736/1000),(2,-264/1000),(3,-72/1000),(4,-72/1000),(5,-58/1000),
   (6,-40/1000),(7,-31/1000),(8,-26/1000),(9,-19/1000),(10,-16/1000)]

def floorComb (x : ℕ) (cs : List (ℕ×ℝ)) (p : Nat.Primes) : ℝ :=
  (cs.map fun (d,c) => c*primeWindow (x/d) p).sum

lemma floorCombFinite (x : ℕ) (cs : List (ℕ×ℝ)) :
    (floorComb x cs).HasFiniteSupport := by
  induction cs with
  | nil => exact (Function.hasFiniteSupport_zero : (0 : Nat.Primes → ℝ).HasFiniteSupport)
  | cons a cs ih =>
    exact ((primeWindowFinite (x/a.1)).mul_right (fun _ : Nat.Primes => a.2)).add ih

lemma floorCombLog (x : ℕ) (cs : List (ℕ×ℝ)) :
    primeSum (floorComb x cs) = (cs.map fun (d,c) => c*Chebyshev.theta (x/d:ℕ)).sum := by
  induction cs with
  | nil => simp [floorComb,primeSum]
  | cons a cs ih =>
    change primeSum ((fun _ => a.2)*primeWindow (x/a.1) + floorComb x cs) = _
    rw [primeSum_add ((primeWindowFinite (x/a.1)).mul_right _) (floorCombFinite x cs),
      primeSum_scale _ _ (primeWindowFinite (x/a.1)),primeWindowLog,ih]
    rfl

lemma floorComb_square (x : ℕ) (p : Nat.Primes) :
    weight .square (x/p.val) = floorComb x squareFloors p := by
  have h (d : ℕ) (hd : 0 < d) : p.val≤x/d ↔ d ≤ x/p.val := by
    rw [Nat.le_div_iff_mul_le hd,Nat.le_div_iff_mul_le p.property.pos,Nat.mul_comm]
  simp only [floorComb,squareFloors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,primeWindow,
    h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),
    h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide)]
  set m := x/p.val
  by_cases hm : m ≤ 10
  · interval_cases m <;> norm_num [weight]
  · have h10 : 10 ≤ m := by omega
    have h1 : 1 ≤ m := by omega
    have h2 : 2 ≤ m := by omega
    have h3 : 3 ≤ m := by omega
    have h4 : 4 ≤ m := by omega
    have h5 : 5 ≤ m := by omega
    have h6 : 6 ≤ m := by omega
    have h7 : 7 ≤ m := by omega
    have h8 : 8 ≤ m := by omega
    have h9 : 9 ≤ m := by omega
    norm_num [weight,min_eq_right h10,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]

def squareFloorUpper (lo hi : ℕ) : ℝ :=
  (736/1000:ℝ)*Chebyshev.theta (hi:ℝ) - (264/1000:ℝ)*Chebyshev.theta (lo/2:ℕ) -
    (72/1000:ℝ)*Chebyshev.theta (lo/3:ℕ) - (72/1000:ℝ)*Chebyshev.theta (lo/4:ℕ) -
    (58/1000:ℝ)*Chebyshev.theta (lo/5:ℕ) - (40/1000:ℝ)*Chebyshev.theta (lo/6:ℕ) -
    (31/1000:ℝ)*Chebyshev.theta (lo/7:ℕ) - (26/1000:ℝ)*Chebyshev.theta (lo/8:ℕ) -
    (19/1000:ℝ)*Chebyshev.theta (lo/9:ℕ) - (16/1000:ℝ)*Chebyshev.theta (lo/10:ℕ)

lemma squareFactorialBox {lo n hi : ℕ} (hlo : lo≤n) (hhi : n≤hi) :
    weightedFactorial .square n.factorial ≤ squareFloorUpper lo hi := by
  have hw := primeSum_mono (factorSupport n.factorial (fun _ => weight .square) (fun _ => weight_zero _))
    (floorCombFinite n squareFloors) (fun p => (weight_antitone_factorial .square n p).trans_eq (floorComb_square n p))
  change weightedFactorial .square n.factorial ≤ primeSum (floorComb n squareFloors) at hw
  rw [floorCombLog] at hw
  apply hw.trans
  have hθ : ∀ d : ℕ, Chebyshev.theta (lo/d:ℕ) ≤ Chebyshev.theta (n/d:ℕ) :=
    fun d => Chebyshev.theta_mono (by exact_mod_cast Nat.div_le_div_right hlo)
  have hh : Chebyshev.theta n ≤ Chebyshev.theta hi := Chebyshev.theta_mono (by exact_mod_cast hhi)
  simp only [squareFloorUpper,squareFloors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp_rw [Nat.div_one]
  linarith [hθ 2,hθ 3,hθ 4,hθ 5,hθ 6,hθ 7,hθ 8,hθ 9,hθ 10]

end
end FactorialSeparation

namespace FactorialSeparation
open Real Finset
noncomputable section

def mantissaBits (i : ℕ) : ℕ :=
  (0x807f7e7d7d7c7b7a7a797877777675747473727170706f6e6d6d6c6b6a6968686766656464636261605f5e5e5d5c5b5a59585756565554535251504f4e4d4c4b4a494847464645444342403f3e3d3c3b3a393837363534333231302e2d2c2b2a29282625242322201f1e1d1c1a19181715141311100f0d0c0b0908070504020100 >>> (8*i)) % 256

def checkMantissa (lo count : ℕ) : Bool :=
  (List.range' lo count).all fun i =>
    decide ((2:ℕ)^(896+mantissaBits i) ≤ (128+i)^128 ∧
      (128+i)^128 < (2:ℕ)^(897+mantissaBits i))

lemma checkMantissa_correct {lo count i : ℕ} (hc : checkMantissa lo count = true)
    (hl : lo ≤ i) (hr : i < lo+count) :
    (2:ℕ)^(896+mantissaBits i) ≤ (128+i)^128 ∧
      (128+i)^128 < (2:ℕ)^(897+mantissaBits i) := by
  have h : i ∈ List.range' lo count := by
    rw [List.mem_range']
    exact ⟨i-lo,by omega,by omega⟩
  exact of_decide_eq_true (List.all_eq_true.1 hc i h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mantissaCheck0 : checkMantissa 0 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mantissaCheck16 : checkMantissa 16 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mantissaCheck32 : checkMantissa 32 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mantissaCheck48 : checkMantissa 48 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mantissaCheck64 : checkMantissa 64 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mantissaCheck80 : checkMantissa 80 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mantissaCheck96 : checkMantissa 96 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mantissaCheck112 : checkMantissa 112 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem mantissaCheck128 : checkMantissa 128 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma mantissa_checked {i : ℕ} (h : i ≤ 128) :
    (2:ℕ)^(896+mantissaBits i) ≤ (128+i)^128 ∧
      (128+i)^128 < (2:ℕ)^(897+mantissaBits i) := by
  by_cases h0 : i < 16
  · exact checkMantissa_correct mantissaCheck0 (by omega) (by omega)
  by_cases h16 : i < 32
  · exact checkMantissa_correct mantissaCheck16 (by omega) (by omega)
  by_cases h32 : i < 48
  · exact checkMantissa_correct mantissaCheck32 (by omega) (by omega)
  by_cases h48 : i < 64
  · exact checkMantissa_correct mantissaCheck48 (by omega) (by omega)
  by_cases h64 : i < 80
  · exact checkMantissa_correct mantissaCheck64 (by omega) (by omega)
  by_cases h80 : i < 96
  · exact checkMantissa_correct mantissaCheck80 (by omega) (by omega)
  by_cases h96 : i < 112
  · exact checkMantissa_correct mantissaCheck96 (by omega) (by omega)
  by_cases h112 : i < 128
  · exact checkMantissa_correct mantissaCheck112 (by omega) (by omega)
  exact checkMantissa_correct mantissaCheck128 (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def bucket (p : ℕ) : ℕ := 128*p/(2^p.log2) - 128

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def approxBitsLo (p : ℕ) : ℕ :=
  128*p.log2 + mantissaBits (bucket p)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def approxBitsHi (p : ℕ) : ℕ :=
  128*p.log2 + mantissaBits (bucket p + 1) + 1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma approxBits_bounds {p : ℕ} (hp : 0 < p) :
    (2:ℕ)^approxBitsLo p ≤ p^128 ∧ p^128 ≤ (2:ℕ)^approxBitsHi p := by
  let d := (2:ℕ)^p.log2
  have hd : 0 < d := by positivity
  have h1 : d ≤ p := (Nat.le_log2 hp.ne').1 le_rfl
  have h2 : p < 2*d := by
    have ht := (Nat.log2_lt hp.ne').1 (show p.log2 < p.log2+1 by omega)
    simpa only [pow_succ',mul_comm] using ht
  have ha : 128 ≤ 128*p/d := (Nat.le_div_iff_mul_le hd).2 (Nat.mul_le_mul_left _ h1)
  have hb : 128*p/d < 256 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  let j := bucket p
  have hj : 128+j = 128*p/d := by dsimp [j,bucket,d] at *; omega
  have hja : j+1 ≤ 128 := by omega
  have hLo : (128+j)*d ≤ 128*p := by rw [hj]; exact Nat.div_mul_le_self _ _
  have hHi : 128*p ≤ (128+(j+1))*d := by
    have hh := (Nat.lt_div_mul_add hd : 128*p < 128*p/d*d+d).le
    rw [← hj] at hh
    simpa only [← Nat.add_assoc,Nat.add_mul,one_mul] using hh
  have hM0 := (mantissa_checked (i:=j) (by omega)).1
  have hM1 := (mantissa_checked (i:=j+1) hja).2.le
  have e128 : (128:ℕ)^128 = 2^896 := by
    calc
      (128:ℕ)^128 = (2^7)^128 := rfl
      _ = 2^(7*128) := (pow_mul _ _ _).symm
      _ = 2^896 := rfl
  constructor
  · apply Nat.le_of_mul_le_mul_right (c:=128^128) _ (by positivity)
    calc
      2^approxBitsLo p * 128^128 = d^128 * 2^(896+mantissaBits j) := by
        simp only [approxBitsLo,d,j,e128,pow_add,← pow_mul,Nat.mul_comm (p.log2) 128]
        ring
      _ ≤ d^128 * (128+j)^128 := Nat.mul_le_mul_left _ hM0
      _ = ((128+j)*d)^128 := by rw [mul_pow,Nat.mul_comm]
      _ ≤ (128*p)^128 := Nat.pow_le_pow_left hLo _
      _ = p^128 * 128^128 := by rw [mul_pow,Nat.mul_comm]
  · apply Nat.le_of_mul_le_mul_right (c:=128^128) _ (by positivity)
    calc
      p^128 * 128^128 = (128*p)^128 := by rw [mul_pow,Nat.mul_comm]
      _ ≤ ((128+(j+1))*d)^128 := Nat.pow_le_pow_left hHi _
      _ = d^128 * (128+(j+1))^128 := by rw [mul_pow,Nat.mul_comm]
      _ ≤ d^128 * 2^(897+mantissaBits (j+1)) := Nat.mul_le_mul_left _ hM1
      _ = 2^approxBitsHi p * 128^128 := by
        simp only [approxBitsHi,d,j,e128,pow_add,← pow_mul,Nat.mul_comm (p.log2) 128]
        rw [show (2:ℕ)^897 = 2 * 2^896 by rw [show 897=1+896 by decide,pow_add,pow_one]]
        ring


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def logrLo (p : ℕ) : ℝ :=
  (693147180/1000000000:ℝ)*(approxBitsLo p:ℝ)/128
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def logrHi (p : ℕ) : ℝ :=
  (693147181/1000000000:ℝ)*(approxBitsHi p:ℝ)/128

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma logRatio_bounds {p : ℕ} (hp : 0 < p) : logrLo p ≤ log p ∧ log p ≤ logrHi p := by
  have ⟨hlo,hhi⟩ := approxBits_bounds hp
  have ha : (2:ℝ)^approxBitsLo p ≤ (p:ℝ)^128 := by exact_mod_cast hlo
  have hb : (p:ℝ)^128 ≤ (2:ℝ)^approxBitsHi p := by exact_mod_cast hhi
  have h₁ := log_le_log (by positivity : (0:ℝ)<2^approxBitsLo p) ha
  have h₂ := log_le_log (by positivity : (0:ℝ)<(p:ℝ)^128) hb
  rw [log_pow,log_pow] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left log_two_gt_d9.le (show (0:ℝ) ≤ approxBitsLo p by positivity)
  have h₄ := mul_le_mul_of_nonneg_left
    (show log 2 ≤ (693147181/1000000000:ℝ) by linarith [log_two_lt_d9])
    (show (0:ℝ) ≤ approxBitsHi p by positivity)
  norm_num at h₁ h₂
  unfold logrLo logrHi
  constructor <;> linarith

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def thetaLo (x : ℕ) : ℝ :=
  (693147180/1000000000:ℝ) * (↑(∑ p ∈ Nat.primesLE x, approxBitsLo p) : ℝ)/128
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def thetaHi (x : ℕ) : ℝ :=
  (693147181/1000000000:ℝ) * (↑(∑ p ∈ Nat.primesLE x, approxBitsHi p) : ℝ)/128

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma theta_bounds (x : ℕ) : thetaLo x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ thetaHi x := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  have h₁ : ∑ p ∈ Nat.primesLE x, logrLo p ≤ ∑ p ∈ Nat.primesLE x, log p :=
    sum_le_sum fun p hp => (logRatio_bounds (Nat.mem_primesLE.1 hp).2.pos).1
  have h₂ : ∑ p ∈ Nat.primesLE x, log p ≤ ∑ p ∈ Nat.primesLE x, logrHi p :=
    sum_le_sum fun p hp => (logRatio_bounds (Nat.mem_primesLE.1 hp).2.pos).2
  simp only [thetaLo, thetaHi, logrLo, logrHi, Nat.cast_sum, Nat.cast_add, Nat.cast_one,
    div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul] at h₁ h₂ ⊢
  refine ⟨h₁,h₂.trans_eq ?_⟩
  rw [← Finset.sum_mul, ← Finset.mul_sum]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def squareBoxUpperRat (lo hi : ℕ) : ℚ :=
  let U (i : ℕ) : ℚ := (693147181/1000000000:ℚ)*(↑(∑ p ∈ Nat.primesLE i, approxBitsHi p):ℚ)/128
  let L (i : ℕ) : ℚ := (693147180/1000000000:ℚ)*(↑(∑ p ∈ Nat.primesLE i, approxBitsLo p):ℚ)/128
  (736/1000:ℚ)*U hi - (264/1000:ℚ)*L (lo/2) -
    (72/1000:ℚ)*L (lo/3) - (72/1000:ℚ)*L (lo/4) - (58/1000:ℚ)*L (lo/5) -
    (40/1000:ℚ)*L (lo/6) - (31/1000:ℚ)*L (lo/7) - (26/1000:ℚ)*L (lo/8) -
    (19/1000:ℚ)*L (lo/9) - (16/1000:ℚ)*L (lo/10)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma squareBoxUpper_bound (lo hi : ℕ) : squareFloorUpper lo hi ≤ (squareBoxUpperRat lo hi:ℝ) := by
  unfold squareFloorUpper squareBoxUpperRat
  push_cast
  have u := (theta_bounds hi).2
  have l (j : ℕ) := (theta_bounds (lo/j)).1
  unfold thetaHi at u
  simp only [thetaLo] at l
  have z2 := l 2
  have z3 := l 3
  have z4 := l 4
  have z5 := l 5
  have z6 := l 6
  have z7 := l 7
  have z8 := l 8
  have z9 := l 9
  have z10 := l 10
  norm_num at u z2 z3 z4 z5 z6 z7 z8 z9 z10 ⊢
  linarith only [u,z2,z3,z4,z5,z6,z7,z8,z9,z10]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def squareBoxPass (lo hi : ℕ) : Prop :=
  squareBoxUpperRat lo hi + 2*((693147181/1000000000:ℚ)*(↑(approxBitsHi hi):ℚ)/128) + 22 <
    (69/1000:ℚ) * ((lo:ℚ)*((693147180/1000000000:ℚ)*(approxBitsLo lo:ℚ)/128)-lo+1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma squareBox_gap {lo n hi : ℕ} (hl : 0<lo) (hlo : lo≤n) (hhi : n≤hi)
    (h : squareBoxPass lo hi) :
    weightedFactorial .square n.factorial + 2*log n + 22 <
      (69/1000:ℝ)*log (n.factorial:ℝ) := by
  have hlR : (0:ℝ)<lo := by exact_mod_cast hl
  have hnR : (0:ℝ)<n := by exact_mod_cast hl.trans_le hlo
  have hw := squareFactorialBox hlo hhi
  have ht := squareBoxUpper_bound lo hi
  have hiR : (0:ℕ)<hi := hl.trans_le (hlo.trans hhi)
  have hHi := (log_le_log hnR (by exact_mod_cast hhi : (n:ℝ)≤hi)).trans (logRatio_bounds hiR).2
  have hF := log_le_log (by positivity : (0:ℝ)<(lo.factorial:ℝ))
    (by exact_mod_cast Nat.factorial_le hlo : (lo.factorial:ℝ) ≤ (n.factorial:ℝ))
  have hloF := (logFactorial_sandwich lo hl).1
  have hloF' := mul_le_mul_of_nonneg_left (logRatio_bounds hl).1 hlR.le
  have hcast : (squareBoxUpperRat lo hi:ℝ)+2*logrHi hi+22 <
      (69/1000:ℝ) * ((lo:ℝ)*logrLo lo-lo+1) := by
    unfold logrLo logrHi
    unfold squareBoxPass at h
    have h' := (Rat.cast_lt (K := ℝ)).2 h
    simp only [Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] at h'
    exact h'
  unfold balanceFn at hloF
  linarith only [hw,ht,hHi,hF,hloF,hloF',hcast]

end

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def thetaCoeff (incr p : ℕ) : ℕ :=
  if incr = 0 then approxBitsLo p else approxBitsHi p

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def primeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n.sqrt-1)).all (fun d => n % d != 0)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma primeFast_correct (n : ℕ) : primeFast n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h₂,h⟩
    refine ⟨h₂,?_⟩
    intro m hl hh
    apply h m
    rw [List.mem_range']
    exact ⟨m-2, by omega, by omega⟩
  · rintro ⟨h₂,h⟩
    refine ⟨h₂,?_⟩
    intro m hm
    obtain ⟨k,hk,rfl⟩ := List.mem_range'.1 hm
    exact h _ (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def thetaFold (incr : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | a, len+1 => (if primeFast a then thetaCoeff incr a else 0) + thetaFold incr (a+1) len

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def thetaBlock (incr a len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, if (a+i).Prime then thetaCoeff incr (a+i) else 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma thetaFold_eq (incr a len : ℕ) : thetaFold incr a len = thetaBlock incr a len := by
  induction len generalizing a with
  | zero => simp [thetaFold,thetaBlock]
  | succ j ih =>
    rw [thetaFold,ih]
    unfold thetaBlock
    rw [Finset.sum_range_succ']
    simp only [primeFast_correct,add_zero,← Nat.add_assoc,Nat.add_right_comm a]
    omega

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma thetaBlock_add (incr a b : ℕ) :
    thetaBlock incr 0 (a+b) = thetaBlock incr 0 a + thetaBlock incr a b := by
  unfold thetaBlock
  simp only [zero_add]
  rw [Finset.sum_range_add]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma thetaBlock_prefix (incr x : ℕ) :
    (∑ i ∈ Nat.primesLE x, thetaCoeff incr i) = thetaBlock incr 0 (x+1) := by
  rw [Nat.primesLE_eq_filter_range,Finset.sum_filter]
  simp only [thetaBlock,zero_add]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma thetaBlock_increment {i a b k v r : ℕ}
    (ha : thetaBlock i 0 a = v) (hb : thetaBlock i a b = r)
    (h : a + b = k) : thetaBlock i 0 k = v+r := by
  rw [← h,thetaBlock_add,ha,hb]

noncomputable section
open Real Finset OAI.NumberTheory.Beal.Cyclic
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def higherFloors : List (ℕ×ℝ) :=
  [(1,829/1000),(2,-172/1000),(3,-121/1000),(4,-121/1000),(5,-92/1000),
   (6,-57/1000),(7,-40/1000),(8,-29/1000),(9,-23/1000),(10,-17/1000)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma floorComb_higher (x : ℕ) (p : Nat.Primes) :
    weight .higher (x/p.val) = floorComb x higherFloors p := by
  have h (d : ℕ) (hd : 0 < d) : p.val≤x/d ↔ d ≤ x/p.val := by
    rw [Nat.le_div_iff_mul_le hd,Nat.le_div_iff_mul_le p.property.pos,Nat.mul_comm]
  simp only [floorComb,higherFloors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,primeWindow,
    h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),
    h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide)]
  set m := x/p.val
  by_cases hm : m ≤ 10
  · interval_cases m <;> norm_num [weight]
  · have h10 : 10 ≤ m := by omega
    have h1 : 1 ≤ m := by omega
    have h2 : 2 ≤ m := by omega
    have h3 : 3 ≤ m := by omega
    have h4 : 4 ≤ m := by omega
    have h5 : 5 ≤ m := by omega
    have h6 : 6 ≤ m := by omega
    have h7 : 7 ≤ m := by omega
    have h8 : 8 ≤ m := by omega
    have h9 : 9 ≤ m := by omega
    norm_num [weight,min_eq_right h10,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def higherFloorUpper (lo hi : ℕ) : ℝ :=
  (829/1000:ℝ)*Chebyshev.theta (hi:ℝ) - (172/1000:ℝ)*Chebyshev.theta (lo/2:ℕ) -
    (121/1000:ℝ)*Chebyshev.theta (lo/3:ℕ) - (121/1000:ℝ)*Chebyshev.theta (lo/4:ℕ) -
    (92/1000:ℝ)*Chebyshev.theta (lo/5:ℕ) - (57/1000:ℝ)*Chebyshev.theta (lo/6:ℕ) -
    (40/1000:ℝ)*Chebyshev.theta (lo/7:ℕ) - (29/1000:ℝ)*Chebyshev.theta (lo/8:ℕ) -
    (23/1000:ℝ)*Chebyshev.theta (lo/9:ℕ) - (17/1000:ℝ)*Chebyshev.theta (lo/10:ℕ)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma higherFactorialBox {lo n hi : ℕ} (hlo : lo≤n) (hhi : n≤hi) :
    weightedFactorial .higher n.factorial ≤ higherFloorUpper lo hi := by
  have hw := primeSum_mono (factorSupport n.factorial (fun _ => weight .higher) (fun _ => weight_zero _))
    (floorCombFinite n higherFloors) (fun p => (weight_antitone_factorial .higher n p).trans_eq (floorComb_higher n p))
  change weightedFactorial .higher n.factorial ≤ primeSum (floorComb n higherFloors) at hw
  rw [floorCombLog] at hw
  apply hw.trans
  have hθ : ∀ d : ℕ, Chebyshev.theta (lo/d:ℕ) ≤ Chebyshev.theta (n/d:ℕ) :=
    fun d => Chebyshev.theta_mono (by exact_mod_cast Nat.div_le_div_right hlo)
  have hh : Chebyshev.theta n ≤ Chebyshev.theta hi := Chebyshev.theta_mono (by exact_mod_cast hhi)
  simp only [higherFloorUpper,higherFloors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp_rw [Nat.div_one]
  linarith [hθ 2,hθ 3,hθ 4,hθ 5,hθ 6,hθ 7,hθ 8,hθ 9,hθ 10]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def higherBoxUpperRat (lo hi : ℕ) : ℚ :=
  let U (i : ℕ) : ℚ := (693147181/1000000000:ℚ)*(↑(∑ p ∈ Nat.primesLE i, approxBitsHi p):ℚ)/128
  let L (i : ℕ) : ℚ := (693147180/1000000000:ℚ)*(↑(∑ p ∈ Nat.primesLE i, approxBitsLo p):ℚ)/128
  (829/1000:ℚ)*U hi - (172/1000:ℚ)*L (lo/2) -
    (121/1000:ℚ)*L (lo/3) - (121/1000:ℚ)*L (lo/4) - (92/1000:ℚ)*L (lo/5) -
    (57/1000:ℚ)*L (lo/6) - (40/1000:ℚ)*L (lo/7) - (29/1000:ℚ)*L (lo/8) -
    (23/1000:ℚ)*L (lo/9) - (17/1000:ℚ)*L (lo/10)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma higherBoxUpper_bound (lo hi : ℕ) : higherFloorUpper lo hi ≤ (higherBoxUpperRat lo hi:ℝ) := by
  unfold higherFloorUpper higherBoxUpperRat
  push_cast
  have u := (theta_bounds hi).2
  have l (j : ℕ) := (theta_bounds (lo/j)).1
  unfold thetaHi at u
  simp only [thetaLo] at l
  have z2 := l 2
  have z3 := l 3
  have z4 := l 4
  have z5 := l 5
  have z6 := l 6
  have z7 := l 7
  have z8 := l 8
  have z9 := l 9
  have z10 := l 10
  norm_num at u z2 z3 z4 z5 z6 z7 z8 z9 z10 ⊢
  linarith only [u,z2,z3,z4,z5,z6,z7,z8,z9,z10]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def higherBoxPass (lo hi : ℕ) : Prop :=
  higherBoxUpperRat lo hi + 2*((693147181/1000000000:ℚ)*(↑(approxBitsHi hi):ℚ)/128) + 22 <
    (946/10000:ℚ) * ((lo:ℚ)*((693147180/1000000000:ℚ)*(approxBitsLo lo:ℚ)/128)-lo+1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma higherBox_gap {lo n hi : ℕ} (hl : 0<lo) (hlo : lo≤n) (hhi : n≤hi)
    (h : higherBoxPass lo hi) :
    weightedFactorial .higher n.factorial + 2*log n + 22 <
      (946/10000:ℝ)*log (n.factorial:ℝ) := by
  have hlR : (0:ℝ)<lo := by exact_mod_cast hl
  have hnR : (0:ℝ)<n := by exact_mod_cast hl.trans_le hlo
  have hw := higherFactorialBox hlo hhi
  have ht := higherBoxUpper_bound lo hi
  have hiR : (0:ℕ)<hi := hl.trans_le (hlo.trans hhi)
  have hHi := (log_le_log hnR (by exact_mod_cast hhi : (n:ℝ)≤hi)).trans (logRatio_bounds hiR).2
  have hF := log_le_log (by positivity : (0:ℝ)<(lo.factorial:ℝ))
    (by exact_mod_cast Nat.factorial_le hlo : (lo.factorial:ℝ) ≤ (n.factorial:ℝ))
  have hloF := (logFactorial_sandwich lo hl).1
  have hloF' := mul_le_mul_of_nonneg_left (logRatio_bounds hl).1 hlR.le
  have hcast : (higherBoxUpperRat lo hi:ℝ)+2*logrHi hi+22 <
      (946/10000:ℝ) * ((lo:ℝ)*logrLo lo-lo+1) := by
    unfold logrLo logrHi
    unfold higherBoxPass at h
    have h' := (Rat.cast_lt (K := ℝ)).2 h
    simp only [Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] at h'
    exact h'
  unfold balanceFn at hloF
  linarith only [hw,ht,hHi,hF,hloF,hloF',hcast]

end

open Finset Real

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_0 : thetaBlock 0 0 0 = 0 := rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_0 : thetaFold 0 0 128 = 20650 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_128 : thetaBlock 0 0 128 = 20650 :=
  thetaBlock_increment prefix0_0 ((thetaFold_eq 0 0 128).symm.trans thetaStep0_0) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_128 : thetaFold 0 128 123 = 21165 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_251 : thetaBlock 0 0 251 = 41815 :=
  thetaBlock_increment prefix0_128 ((thetaFold_eq 0 128 123).symm.trans thetaStep0_128) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_250 : (∑ i ∈ Nat.primesLE 250, approxBitsLo i) = 41815 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 250).trans prefix0_251
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_251 : thetaFold 0 251 4 = 1020 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_255 : thetaBlock 0 0 255 = 42835 :=
  thetaBlock_increment prefix0_251 ((thetaFold_eq 0 251 4).symm.trans thetaStep0_251) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_254 : (∑ i ∈ Nat.primesLE 254, approxBitsLo i) = 42835 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 254).trans prefix0_255
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_255 : thetaFold 0 255 5 = 1024 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_260 : thetaBlock 0 0 260 = 43859 :=
  thetaBlock_increment prefix0_255 ((thetaFold_eq 0 255 5).symm.trans thetaStep0_255) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_259 : (∑ i ∈ Nat.primesLE 259, approxBitsLo i) = 43859 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 259).trans prefix0_260
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_260 : thetaFold 0 260 6 = 1028 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_266 : thetaBlock 0 0 266 = 44887 :=
  thetaBlock_increment prefix0_260 ((thetaFold_eq 0 260 6).symm.trans thetaStep0_260) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_265 : (∑ i ∈ Nat.primesLE 265, approxBitsLo i) = 44887 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 265).trans prefix0_266
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_266 : thetaFold 0 266 6 = 2065 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_272 : thetaBlock 0 0 272 = 46952 :=
  thetaBlock_increment prefix0_266 ((thetaFold_eq 0 266 6).symm.trans thetaStep0_266) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_271 : (∑ i ∈ Nat.primesLE 271, approxBitsLo i) = 46952 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 271).trans prefix0_272
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_272 : thetaFold 0 272 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_276 : thetaBlock 0 0 276 = 46952 :=
  thetaBlock_increment prefix0_272 ((thetaFold_eq 0 272 4).symm.trans thetaStep0_272) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_275 : (∑ i ∈ Nat.primesLE 275, approxBitsLo i) = 46952 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 275).trans prefix0_276
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_276 : thetaFold 0 276 2 = 1037 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_278 : thetaBlock 0 0 278 = 47989 :=
  thetaBlock_increment prefix0_276 ((thetaFold_eq 0 276 2).symm.trans thetaStep0_276) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_277 : (∑ i ∈ Nat.primesLE 277, approxBitsLo i) = 47989 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 277).trans prefix0_278
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_278 : thetaFold 0 278 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_281 : thetaBlock 0 0 281 = 47989 :=
  thetaBlock_increment prefix0_278 ((thetaFold_eq 0 278 3).symm.trans thetaStep0_278) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_280 : (∑ i ∈ Nat.primesLE 280, approxBitsLo i) = 47989 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 280).trans prefix0_281
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_281 : thetaFold 0 281 2 = 1040 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_283 : thetaBlock 0 0 283 = 49029 :=
  thetaBlock_increment prefix0_281 ((thetaFold_eq 0 281 2).symm.trans thetaStep0_281) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_282 : (∑ i ∈ Nat.primesLE 282, approxBitsLo i) = 49029 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 282).trans prefix0_283
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_283 : thetaFold 0 283 3 = 1041 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_286 : thetaBlock 0 0 286 = 50070 :=
  thetaBlock_increment prefix0_283 ((thetaFold_eq 0 283 3).symm.trans thetaStep0_283) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_285 : (∑ i ∈ Nat.primesLE 285, approxBitsLo i) = 50070 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 285).trans prefix0_286
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_286 : thetaFold 0 286 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_288 : thetaBlock 0 0 288 = 50070 :=
  thetaBlock_increment prefix0_286 ((thetaFold_eq 0 286 2).symm.trans thetaStep0_286) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_287 : (∑ i ∈ Nat.primesLE 287, approxBitsLo i) = 50070 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 287).trans prefix0_288
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_288 : thetaFold 0 288 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_291 : thetaBlock 0 0 291 = 50070 :=
  thetaBlock_increment prefix0_288 ((thetaFold_eq 0 288 3).symm.trans thetaStep0_288) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_290 : (∑ i ∈ Nat.primesLE 290, approxBitsLo i) = 50070 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 290).trans prefix0_291
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_291 : thetaFold 0 291 5 = 1048 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_296 : thetaBlock 0 0 296 = 51118 :=
  thetaBlock_increment prefix0_291 ((thetaFold_eq 0 291 5).symm.trans thetaStep0_291) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_295 : (∑ i ∈ Nat.primesLE 295, approxBitsLo i) = 51118 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 295).trans prefix0_296
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_296 : thetaFold 0 296 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_300 : thetaBlock 0 0 300 = 51118 :=
  thetaBlock_increment prefix0_296 ((thetaFold_eq 0 296 4).symm.trans thetaStep0_296) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_299 : (∑ i ∈ Nat.primesLE 299, approxBitsLo i) = 51118 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 299).trans prefix0_300
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_300 : thetaFold 0 300 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_302 : thetaBlock 0 0 302 = 51118 :=
  thetaBlock_increment prefix0_300 ((thetaFold_eq 0 300 2).symm.trans thetaStep0_300) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_301 : (∑ i ∈ Nat.primesLE 301, approxBitsLo i) = 51118 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 301).trans prefix0_302
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_302 : thetaFold 0 302 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_306 : thetaBlock 0 0 306 = 51118 :=
  thetaBlock_increment prefix0_302 ((thetaFold_eq 0 302 4).symm.trans thetaStep0_302) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_305 : (∑ i ∈ Nat.primesLE 305, approxBitsLo i) = 51118 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 305).trans prefix0_306
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_306 : thetaFold 0 306 5 = 1056 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_311 : thetaBlock 0 0 311 = 52174 :=
  thetaBlock_increment prefix0_306 ((thetaFold_eq 0 306 5).symm.trans thetaStep0_306) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_310 : (∑ i ∈ Nat.primesLE 310, approxBitsLo i) = 52174 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 310).trans prefix0_311
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_311 : thetaFold 0 311 1 = 1059 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_312 : thetaBlock 0 0 312 = 53233 :=
  thetaBlock_increment prefix0_311 ((thetaFold_eq 0 311 1).symm.trans thetaStep0_311) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_311 : (∑ i ∈ Nat.primesLE 311, approxBitsLo i) = 53233 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 311).trans prefix0_312
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_312 : thetaFold 0 312 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_313 : thetaBlock 0 0 313 = 53233 :=
  thetaBlock_increment prefix0_312 ((thetaFold_eq 0 312 1).symm.trans thetaStep0_312) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_312 : (∑ i ∈ Nat.primesLE 312, approxBitsLo i) = 53233 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 312).trans prefix0_313
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_313 : thetaFold 0 313 4 = 1060 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_317 : thetaBlock 0 0 317 = 54293 :=
  thetaBlock_increment prefix0_313 ((thetaFold_eq 0 313 4).symm.trans thetaStep0_313) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_316 : (∑ i ∈ Nat.primesLE 316, approxBitsLo i) = 54293 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 316).trans prefix0_317
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_317 : thetaFold 0 317 1 = 1062 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_318 : thetaBlock 0 0 318 = 55355 :=
  thetaBlock_increment prefix0_317 ((thetaFold_eq 0 317 1).symm.trans thetaStep0_317) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_317 : (∑ i ∈ Nat.primesLE 317, approxBitsLo i) = 55355 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 317).trans prefix0_318
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_318 : thetaFold 0 318 6 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_324 : thetaBlock 0 0 324 = 55355 :=
  thetaBlock_increment prefix0_318 ((thetaFold_eq 0 318 6).symm.trans thetaStep0_318) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_323 : (∑ i ∈ Nat.primesLE 323, approxBitsLo i) = 55355 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 323).trans prefix0_324
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_324 : thetaFold 0 324 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_326 : thetaBlock 0 0 326 = 55355 :=
  thetaBlock_increment prefix0_324 ((thetaFold_eq 0 324 2).symm.trans thetaStep0_324) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_325 : (∑ i ∈ Nat.primesLE 325, approxBitsLo i) = 55355 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 325).trans prefix0_326
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_326 : thetaFold 0 326 7 = 1070 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_333 : thetaBlock 0 0 333 = 56425 :=
  thetaBlock_increment prefix0_326 ((thetaFold_eq 0 326 7).symm.trans thetaStep0_326) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_332 : (∑ i ∈ Nat.primesLE 332, approxBitsLo i) = 56425 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 332).trans prefix0_333
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_333 : thetaFold 0 333 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_334 : thetaBlock 0 0 334 = 56425 :=
  thetaBlock_increment prefix0_333 ((thetaFold_eq 0 333 1).symm.trans thetaStep0_333) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_333 : (∑ i ∈ Nat.primesLE 333, approxBitsLo i) = 56425 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 333).trans prefix0_334
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_334 : thetaFold 0 334 5 = 1074 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_339 : thetaBlock 0 0 339 = 57499 :=
  thetaBlock_increment prefix0_334 ((thetaFold_eq 0 334 5).symm.trans thetaStep0_334) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_338 : (∑ i ∈ Nat.primesLE 338, approxBitsLo i) = 57499 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 338).trans prefix0_339
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_339 : thetaFold 0 339 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_342 : thetaBlock 0 0 342 = 57499 :=
  thetaBlock_increment prefix0_339 ((thetaFold_eq 0 339 3).symm.trans thetaStep0_339) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_341 : (∑ i ∈ Nat.primesLE 341, approxBitsLo i) = 57499 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 341).trans prefix0_342
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_342 : thetaFold 0 342 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_345 : thetaBlock 0 0 345 = 57499 :=
  thetaBlock_increment prefix0_342 ((thetaFold_eq 0 342 3).symm.trans thetaStep0_342) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_344 : (∑ i ∈ Nat.primesLE 344, approxBitsLo i) = 57499 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 344).trans prefix0_345
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_345 : thetaFold 0 345 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_346 : thetaBlock 0 0 346 = 57499 :=
  thetaBlock_increment prefix0_345 ((thetaFold_eq 0 345 1).symm.trans thetaStep0_345) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_345 : (∑ i ∈ Nat.primesLE 345, approxBitsLo i) = 57499 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 345).trans prefix0_346
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_346 : thetaFold 0 346 5 = 2159 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_351 : thetaBlock 0 0 351 = 59658 :=
  thetaBlock_increment prefix0_346 ((thetaFold_eq 0 346 5).symm.trans thetaStep0_346) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_350 : (∑ i ∈ Nat.primesLE 350, approxBitsLo i) = 59658 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 350).trans prefix0_351
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_351 : thetaFold 0 351 6 = 1082 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_357 : thetaBlock 0 0 357 = 60740 :=
  thetaBlock_increment prefix0_351 ((thetaFold_eq 0 351 6).symm.trans thetaStep0_351) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_356 : (∑ i ∈ Nat.primesLE 356, approxBitsLo i) = 60740 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 356).trans prefix0_357
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_357 : thetaFold 0 357 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_358 : thetaBlock 0 0 358 = 60740 :=
  thetaBlock_increment prefix0_357 ((thetaFold_eq 0 357 1).symm.trans thetaStep0_357) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_357 : (∑ i ∈ Nat.primesLE 357, approxBitsLo i) = 60740 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 357).trans prefix0_358
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_358 : thetaFold 0 358 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_359 : thetaBlock 0 0 359 = 60740 :=
  thetaBlock_increment prefix0_358 ((thetaFold_eq 0 358 1).symm.trans thetaStep0_358) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_358 : (∑ i ∈ Nat.primesLE 358, approxBitsLo i) = 60740 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 358).trans prefix0_359
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_359 : thetaFold 0 359 3 = 1085 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_362 : thetaBlock 0 0 362 = 61825 :=
  thetaBlock_increment prefix0_359 ((thetaFold_eq 0 359 3).symm.trans thetaStep0_359) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_361 : (∑ i ∈ Nat.primesLE 361, approxBitsLo i) = 61825 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 361).trans prefix0_362
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_362 : thetaFold 0 362 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_364 : thetaBlock 0 0 364 = 61825 :=
  thetaBlock_increment prefix0_362 ((thetaFold_eq 0 362 2).symm.trans thetaStep0_362) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_363 : (∑ i ∈ Nat.primesLE 363, approxBitsLo i) = 61825 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 363).trans prefix0_364
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_364 : thetaFold 0 364 7 = 1090 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_371 : thetaBlock 0 0 371 = 62915 :=
  thetaBlock_increment prefix0_364 ((thetaFold_eq 0 364 7).symm.trans thetaStep0_364) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_370 : (∑ i ∈ Nat.primesLE 370, approxBitsLo i) = 62915 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 370).trans prefix0_371
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_371 : thetaFold 0 371 4 = 1093 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_375 : thetaBlock 0 0 375 = 64008 :=
  thetaBlock_increment prefix0_371 ((thetaFold_eq 0 371 4).symm.trans thetaStep0_371) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_374 : (∑ i ∈ Nat.primesLE 374, approxBitsLo i) = 64008 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 374).trans prefix0_375
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_375 : thetaFold 0 375 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_378 : thetaBlock 0 0 378 = 64008 :=
  thetaBlock_increment prefix0_375 ((thetaFold_eq 0 375 3).symm.trans thetaStep0_375) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_377 : (∑ i ∈ Nat.primesLE 377, approxBitsLo i) = 64008 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 377).trans prefix0_378
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_378 : thetaFold 0 378 2 = 1095 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_380 : thetaBlock 0 0 380 = 65103 :=
  thetaBlock_increment prefix0_378 ((thetaFold_eq 0 378 2).symm.trans thetaStep0_378) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_379 : (∑ i ∈ Nat.primesLE 379, approxBitsLo i) = 65103 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 379).trans prefix0_380
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_380 : thetaFold 0 380 8 = 1097 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_388 : thetaBlock 0 0 388 = 66200 :=
  thetaBlock_increment prefix0_380 ((thetaFold_eq 0 380 8).symm.trans thetaStep0_380) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_387 : (∑ i ∈ Nat.primesLE 387, approxBitsLo i) = 66200 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 387).trans prefix0_388
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_388 : thetaFold 0 388 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_389 : thetaBlock 0 0 389 = 66200 :=
  thetaBlock_increment prefix0_388 ((thetaFold_eq 0 388 1).symm.trans thetaStep0_388) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_388 : (∑ i ∈ Nat.primesLE 388, approxBitsLo i) = 66200 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 388).trans prefix0_389
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_389 : thetaFold 0 389 5 = 1100 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_394 : thetaBlock 0 0 394 = 67300 :=
  thetaBlock_increment prefix0_389 ((thetaFold_eq 0 389 5).symm.trans thetaStep0_389) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_393 : (∑ i ∈ Nat.primesLE 393, approxBitsLo i) = 67300 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 393).trans prefix0_394
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_394 : thetaFold 0 394 5 = 1104 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_399 : thetaBlock 0 0 399 = 68404 :=
  thetaBlock_increment prefix0_394 ((thetaFold_eq 0 394 5).symm.trans thetaStep0_394) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_398 : (∑ i ∈ Nat.primesLE 398, approxBitsLo i) = 68404 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 398).trans prefix0_399
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_399 : thetaFold 0 399 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_401 : thetaBlock 0 0 401 = 68404 :=
  thetaBlock_increment prefix0_399 ((thetaFold_eq 0 399 2).symm.trans thetaStep0_399) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_400 : (∑ i ∈ Nat.primesLE 400, approxBitsLo i) = 68404 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 400).trans prefix0_401
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_401 : thetaFold 0 401 1 = 1106 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_402 : thetaBlock 0 0 402 = 69510 :=
  thetaBlock_increment prefix0_401 ((thetaFold_eq 0 401 1).symm.trans thetaStep0_401) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_401 : (∑ i ∈ Nat.primesLE 401, approxBitsLo i) = 69510 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 401).trans prefix0_402
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_402 : thetaFold 0 402 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_407 : thetaBlock 0 0 407 = 69510 :=
  thetaBlock_increment prefix0_402 ((thetaFold_eq 0 402 5).symm.trans thetaStep0_402) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_406 : (∑ i ∈ Nat.primesLE 406, approxBitsLo i) = 69510 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 406).trans prefix0_407
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_407 : thetaFold 0 407 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_408 : thetaBlock 0 0 408 = 69510 :=
  thetaBlock_increment prefix0_407 ((thetaFold_eq 0 407 1).symm.trans thetaStep0_407) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_407 : (∑ i ∈ Nat.primesLE 407, approxBitsLo i) = 69510 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 407).trans prefix0_408
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_408 : thetaFold 0 408 8 = 1110 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_416 : thetaBlock 0 0 416 = 70620 :=
  thetaBlock_increment prefix0_408 ((thetaFold_eq 0 408 8).symm.trans thetaStep0_408) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_415 : (∑ i ∈ Nat.primesLE 415, approxBitsLo i) = 70620 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 415).trans prefix0_416
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_416 : thetaFold 0 416 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_417 : thetaBlock 0 0 417 = 70620 :=
  thetaBlock_increment prefix0_416 ((thetaFold_eq 0 416 1).symm.trans thetaStep0_416) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_416 : (∑ i ∈ Nat.primesLE 416, approxBitsLo i) = 70620 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 416).trans prefix0_417
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_417 : thetaFold 0 417 3 = 1114 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_420 : thetaBlock 0 0 420 = 71734 :=
  thetaBlock_increment prefix0_417 ((thetaFold_eq 0 417 3).symm.trans thetaStep0_417) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_419 : (∑ i ∈ Nat.primesLE 419, approxBitsLo i) = 71734 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 419).trans prefix0_420
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_420 : thetaFold 0 420 4 = 1115 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_424 : thetaBlock 0 0 424 = 72849 :=
  thetaBlock_increment prefix0_420 ((thetaFold_eq 0 420 4).symm.trans thetaStep0_420) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_423 : (∑ i ∈ Nat.primesLE 423, approxBitsLo i) = 72849 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 423).trans prefix0_424
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_424 : thetaFold 0 424 3 = 0 := by decide +kernel
end FactorialSeparation
