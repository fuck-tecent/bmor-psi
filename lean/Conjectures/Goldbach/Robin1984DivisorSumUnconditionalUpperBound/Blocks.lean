import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Rows
namespace Robin1984

def robinPrimeBlockProduct (start count : Nat) (f : Nat -> Nat) : Nat :=
  (Finset.range count).prod (fun i => if Nat.Prime (start + i) then f (start + i) else 1)

theorem robinPrimeBlockProduct_add (start a b : Nat) (f : Nat -> Nat) :
    robinPrimeBlockProduct start (a + b) f =
      robinPrimeBlockProduct start a f * robinPrimeBlockProduct (start + a) b f := by
  unfold robinPrimeBlockProduct
  rw [Finset.prod_range_add]
  simp only [Nat.add_assoc]

theorem robinPrimeBlockProduct_eq_primesLE (c : Nat) (f : Nat -> Nat) :
    robinPrimeBlockProduct 0 (c + 1) f = (Nat.primesLE c).prod f := by
  simp only [robinPrimeBlockProduct, Nat.primesLE_eq_filter_range, Finset.prod_filter,
    Nat.zero_add]

structure RobinPrimeProductBlock where
  start : Nat
  count : Nat
  numerator : Nat
  denominator : Nat
  baseProduct : Nat

private def trialBase : ℕ := 651882155326212417858147094237849542681860050212687135153517004038579013464728372119714602035004329466671572234845662510945166715997461762829722280970763586242215464697433513556842598937613152329728175025413688250237120666642182317870874022832174244983688993647106238831233625782334877590402070459102730430482577279254078711903789731062343047343050779911483314816506438268353868865512587825898442110487885948281897047501734653470476262470504898746699111962581109334906090985613083911047771291275517834988599582251798203333202665444224285464309335915638963608764271360748497246617600000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem trialBase_eq : trialBase = Nat.factorial 317 := by decide +kernel
def RobinPrimeTrial (n : ℕ) : Prop := if n ≤ 317 then n.Prime else n.Coprime trialBase
instance (n : ℕ) : Decidable (RobinPrimeTrial n) := by
  unfold RobinPrimeTrial;split <;> infer_instance
theorem robinPrimeTrial_iff {n : ℕ} (hn : n ≤ 100000) : RobinPrimeTrial n ↔ n.Prime := by
  unfold RobinPrimeTrial
  split_ifs with h
  · rfl
  rw [trialBase_eq]
  constructor
  · intro cop
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega,?_⟩
    intro d hd hs dv
    have hs' : Nat.sqrt n < 318 := Nat.sqrt_lt.mpr (by omega)
    have dg := Nat.dvd_gcd dv (Nat.dvd_factorial (by omega : 0<d) (by omega : d ≤ 317))
    rw [cop.gcd_eq_one] at dg
    have := Nat.dvd_one.mp dg
    omega
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun dv => h (hp.dvd_factorial.mp dv))

def robinPrimeBlockProductFast (start : Nat) (count : Nat) (f : Nat → Nat) : Nat :=
  match count with
  | 0 => 1
  | n+1 => robinPrimeBlockProductFast start n f * (if RobinPrimeTrial (start+n) then f (start+n) else 1)

theorem robinPrimeBlockProductFast_eq {start count : Nat}
    (h : start + count ≤ 100000) (f : Nat → Nat) :
    robinPrimeBlockProductFast start count f = robinPrimeBlockProduct start count f := by
  induction count with
  | zero => simp [robinPrimeBlockProductFast,robinPrimeBlockProduct]
  | succ n ih =>
    rw [robinPrimeBlockProductFast,ih (by omega)]
    simp only [robinPrimeBlockProduct,Finset.prod_range_succ,robinPrimeTrial_iff (by omega : start+n ≤ 100000)]

def RobinPrimeProductBlockChecks (b : RobinPrimeProductBlock) : Prop :=
  And (b.count <= 1024)
    (And (b.start + b.count <= 100000)
    (And (robinPrimeBlockProductFast b.start b.count (fun p => p^2 - 1) = b.numerator)
    (And (robinPrimeBlockProductFast b.start b.count (fun p => p * (p - 1)) = b.denominator)
      (robinPrimeBlockProductFast b.start b.count (fun p => p) = b.baseProduct))))

instance (b : RobinPrimeProductBlock) : Decidable (RobinPrimeProductBlockChecks b) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ (And _ _)))))

theorem RobinPrimeProductBlockChecks.numerator_eq {b : RobinPrimeProductBlock}
    (h : RobinPrimeProductBlockChecks b) :
    robinPrimeBlockProduct b.start b.count (fun p => p^2 - 1) = b.numerator :=
  (robinPrimeBlockProductFast_eq h.2.1 _).symm.trans h.2.2.1

theorem RobinPrimeProductBlockChecks.denominator_eq {b : RobinPrimeProductBlock}
    (h : RobinPrimeProductBlockChecks b) :
    robinPrimeBlockProduct b.start b.count (fun p => p * (p - 1)) = b.denominator :=
  (robinPrimeBlockProductFast_eq h.2.1 _).symm.trans h.2.2.2.1

theorem RobinPrimeProductBlockChecks.baseProduct_eq {b : RobinPrimeProductBlock}
    (h : RobinPrimeProductBlockChecks b) :
    robinPrimeBlockProduct b.start b.count (fun p => p) = b.baseProduct :=
  (robinPrimeBlockProductFast_eq h.2.1 _).symm.trans h.2.2.2.2

def RobinPrimeBlocksCover (lo hi : Nat) : List RobinPrimeProductBlock -> Prop
  | [] => lo = hi
  | b :: bs => And (lo = b.start) (RobinPrimeBlocksCover (b.start + b.count) hi bs)

instance robinPrimeBlocksCoverDecidable (lo hi : Nat) (bs : List RobinPrimeProductBlock) :
    Decidable (RobinPrimeBlocksCover lo hi bs) :=
  match bs with
  | [] => inferInstanceAs (Decidable (lo = hi))
  | b :: tail => by
    letI := robinPrimeBlocksCoverDecidable (b.start + b.count) hi tail
    exact inferInstanceAs (Decidable (And _ _))

theorem RobinPrimeBlocksCover.product {lo hi : Nat} {bs : List RobinPrimeProductBlock}
    (hCover : RobinPrimeBlocksCover lo hi bs)
    (f : Nat -> Nat) (v : RobinPrimeProductBlock -> Nat)
    (hValues : forall b, Membership.mem bs b -> robinPrimeBlockProduct b.start b.count f = v b) :
    robinPrimeBlockProduct 0 hi f = robinPrimeBlockProduct 0 lo f * (bs.map v).prod := by
  induction bs generalizing lo with
  | nil =>
    change lo = hi at hCover
    subst lo
    simp
  | cons b tail ih =>
    change And (lo = b.start) (RobinPrimeBlocksCover (b.start + b.count) hi tail) at hCover
    have hTail := ih hCover.2 (fun c hc => hValues c (List.mem_cons_of_mem b hc))
    have hFirst := hValues b (by simp)
    rw [hTail, robinPrimeBlockProduct_add, Nat.zero_add, hFirst]
    rw [hCover.1]
    simp only [List.map_cons, List.prod_cons]
    exact mul_assoc _ _ _

theorem RobinPrimeBlocksCover.prime_prefix {c : Nat} {bs : List RobinPrimeProductBlock}
    (hCover : RobinPrimeBlocksCover 0 (c + 1) bs)
    (f : Nat -> Nat) (v : RobinPrimeProductBlock -> Nat)
    (hValues : forall b, Membership.mem bs b -> robinPrimeBlockProduct b.start b.count f = v b) :
    (Nat.primesLE c).prod f = (bs.map v).prod := by
  have h := hCover.product f v hValues
  rw [robinPrimeBlockProduct_eq_primesLE] at h
  simpa only [robinPrimeBlockProduct, Finset.range_zero, Finset.prod_empty, one_mul] using h

theorem robinBoxProduct_cons (c : Nat) (cuts : List Nat) (f : Prod Nat Nat -> Nat) :
    robinBoxProduct (c :: cuts) f = (Nat.primesLE c).prod (fun p => f (p, 1)) *
      robinBoxProduct cuts (fun v => f (v.1, v.2 + 1)) := by
  simp [robinBoxProduct, Finset.prod_range_succ', Nat.add_assoc, mul_comm]

end Robin1984
namespace Robin1984

def RobinReducedProductChecks (r : RobinFiniteRow) (tail : List Nat) (u v w : Nat) : Prop :=
  And (1 <= r.gainUpper)
    (And ((2 : Rat)^(robinRatLogScale r.gainUpper) <= r.gainUpper)
    (And (1 <= r.heightMantissa)
    (And (((u * robinBoxProduct tail (fun x => x.1^(x.2 + 2) - 1) : Nat) : Rat) <=
      r.gainUpper * ((v * robinBoxProduct tail (fun x => x.1 * (x.1^(x.2 + 1) - 1)) : Nat) : Rat))
      ((2 : Rat)^r.heightExponent * r.heightMantissa <=
        ((w * robinBoxProduct tail Prod.fst : Nat) : Rat)))))

instance (r : RobinFiniteRow) (tail : List Nat) (u v w : Nat) :
    Decidable (RobinReducedProductChecks r tail u v w) :=
  inferInstanceAs (Decidable (And _ (And _ (And _ (And _ _)))))

theorem RobinFiniteProductChecks.of_first_layer_products
    {r : RobinFiniteRow} {c : Nat} {tail : List Nat} {u v w : Nat}
    (hCuts : r.cuts = c :: tail)
    (hNum : (Nat.primesLE c).prod (fun p => p^2 - 1) = u)
    (hDen : (Nat.primesLE c).prod (fun p => p * (p - 1)) = v)
    (hBase : (Nat.primesLE c).prod (fun p => p) = w)
    (h : RobinReducedProductChecks r tail u v w) :
    RobinFiniteProductChecks r := by
  unfold RobinFiniteProductChecks
  rw [hCuts]
  simp only [robinBoxProduct_cons c tail, Nat.reduceAdd, pow_one]
  rw [hNum, hDen, hBase]
  exact h

theorem RobinFiniteProductChecks.of_first_layer_blocks
    {r : RobinFiniteRow} {c : Nat} {tail : List Nat} {bs : List RobinPrimeProductBlock}
    (hCuts : r.cuts = c :: tail)
    (hCover : RobinPrimeBlocksCover 0 (c + 1) bs)
    (hBlocks : forall b, Membership.mem bs b -> RobinPrimeProductBlockChecks b)
    (h : RobinReducedProductChecks r tail
      (bs.map RobinPrimeProductBlock.numerator).prod
      (bs.map RobinPrimeProductBlock.denominator).prod
      (bs.map RobinPrimeProductBlock.baseProduct).prod) :
    RobinFiniteProductChecks r := by
  apply RobinFiniteProductChecks.of_first_layer_products hCuts
  . exact hCover.prime_prefix _ _ (fun b hb => (hBlocks b hb).numerator_eq)
  . exact hCover.prime_prefix _ _ (fun b hb => (hBlocks b hb).denominator_eq)
  . exact hCover.prime_prefix _ _ (fun b hb => (hBlocks b hb).baseProduct_eq)
  . exact h

end Robin1984
