import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Binary
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Sieve

/-! A finite collection of witnesses suffices to charge every bad index. -/

namespace PosSplit.Middle

open Finset
open scoped Classical

theorem count_hits {l : ℕ} (good : ℕ → Prop) (hit : ℕ → R → Prop) (cost : R → ℕ)
    (hgood : ∀ i < l, ∀ j < l, good i → good j → i = j)
    (hbad : ∀ i < l, ¬good i → ∃ P, hit i P)
    (hcost : ∀ P, (∃ i < l, hit i P) →
      24 * ((range l).filter (fun i => hit i P)).card ≤ cost P) :
    ∃ S : Finset R, (∀ P ∈ S, ∃ i < l, hit i P) ∧ 24*l ≤ 24 + ∑ P ∈ S, cost P := by
  choose! f hf using hbad
  let bad := (range l).filter (fun i => ¬good i)
  let S := bad.image f
  have hS (P : R) (hP : P ∈ S) : ∃ i < l, hit i P := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hP
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    exact ⟨i, mem_range.mp hi, hf i (mem_range.mp hi) hn⟩
  refine ⟨S, hS, ?_⟩
  have hg : ((range l).filter good).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨hi, hgi⟩ := mem_filter.mp hi
    obtain ⟨hj, hgj⟩ := mem_filter.mp hj
    exact hgood i (mem_range.mp hi) j (mem_range.mp hj) hgi hgj
  have hb : bad ⊆ S.biUnion (fun P => (range l).filter (fun i => hit i P)) := by
    intro i hi
    refine mem_biUnion.mpr ⟨f i, mem_image_of_mem f hi, ?_⟩
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, hf i (mem_range.mp hi) hn⟩
  have he : 24 * bad.card ≤ ∑ P ∈ S, cost P := by
    refine (Nat.mul_le_mul_left 24 ((card_le_card hb).trans card_biUnion_le)).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun P hP => hcost P (hS P hP)
  have htot := card_filter_add_card_filter_not (s := range l) good
  rw [card_range] at htot
  unfold bad at he
  omega

end PosSplit.Middle

/-! Bit-parallel lane operations for the finite frequency tests.
A lane has 23 data bits and one guard bit. -/

namespace PosSplit.Pack

def lane (N i : Nat) : Nat := (N >>> (24*i)) % (2^24)

def fill (l : Nat) : Nat := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 l)) 1) 16777215

def stage (h dir j x : Nat) : Nat :=
  let a := Nat.shiftLeft 24 j
  let y := Nat.shiftRight x a
  let sel := Nat.div h (Nat.succ (Nat.shiftLeft 1 a))
  let up := Nat.land (Nat.xor (Nat.sub (Nat.lor h x) y) dir) sel
  let flip := Nat.land (Nat.xor x y) (Nat.sub up (Nat.shiftRight up 23))
  Nat.xor (Nat.xor x flip) (Nat.shiftLeft flip a)

def passAux (h dir : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun x => x) (fun j prev x => prev (stage h dir j x))

def orderAux (h : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun x => x) (fun j prev x =>
    let a := Nat.shiftLeft 48 j
    let dir := Nat.shiftLeft (Nat.div h (Nat.succ (Nat.shiftLeft 1 a))) a
    passAux h dir (j+1) (prev x))

def checkCap (N l c : Nat) : Bool :=
  let k := (l-1).log2 + 1
  let s := Nat.shiftLeft 1 k
  let t := Nat.mul 8388607 (fill (s - l))
  let H := Nat.shiftLeft (fill s) 23
  let z := orderAux H k (Nat.lor N (Nat.shiftLeft t (Nat.mul 24 l)))
  let m := Nat.shiftLeft (fill (l - c)) 23
  let b := Nat.sub (Nat.lor (Nat.shiftRight z (Nat.mul 24 c)) H) (Nat.add z (fill s))
  Nat.beq (Nat.shiftRight z (Nat.mul 24 l)) t && Nat.beq (Nat.land b m) m

end PosSplit.Pack

/-! Extraction and independent arithmetic of packed 24-bit coefficients. -/

namespace PosSplit.Pack

theorem lane_lt (x i : ℕ) : lane x i < 2^24 := Nat.mod_lt _ (by decide)

@[simp] theorem lane_zero (i : ℕ) : lane 0 i = 0 := by
  simp [lane, Nat.shiftRight_eq_div_pow]

theorem lane_first (x : ℕ) : lane x 0 = x % 2^24 := by simp [lane]

theorem lane_testBit (x i : ℕ) {k : ℕ} (hk : k < 24) :
    (lane x i).testBit k = x.testBit (24*i + k) := by
  rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hk]

theorem lane_ext {x y : ℕ} (h : ∀ i, lane x i = lane y i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hk := Nat.mod_lt j (by decide : 0 < 24)
  have he : 24 * (j / 24) + j % 24 = j := Nat.div_add_mod j 24
  have hp := congrArg (fun w => Nat.testBit w (j % 24)) (h (j/24))
  simpa only [lane_testBit _ _ hk, he] using hp

theorem lane_xor (x y i : ℕ) : lane (x ^^^ y) i = lane x i ^^^ lane y i := by
  unfold lane
  rw [Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]

theorem lane_lor (x y i : ℕ) : lane (x ||| y) i = lane x i ||| lane y i := by
  unfold lane
  rw [Nat.shiftRight_or_distrib, Nat.or_mod_two_pow]

theorem lane_land (x y i : ℕ) : lane (x &&& y) i = lane x i &&& lane y i := by
  unfold lane
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

theorem lane_right (x t i : ℕ) : lane (x >>> (24*t)) i = lane x (i+t) := by
  unfold lane
  rw [← Nat.shiftRight_add, Nat.mul_add, add_comm (24*t)]

theorem lane_left (x t i : ℕ) : lane (x <<< (24*t)) i = if i < t then 0 else lane x (i-t) := by
  unfold lane
  split
  next h =>
    rw [show 24*t = 24*(t-i) + 24*i by omega, Nat.shiftLeft_add, Nat.shiftLeft_shiftRight]
    apply Nat.mod_eq_zero_of_dvd
    rw [Nat.shiftLeft_eq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  next h =>
    rw [show 24*i = 24*t + 24*(i-t) by omega, Nat.shiftRight_add, Nat.shiftLeft_shiftRight]

theorem lane_zero_of_lt {N l i : ℕ} (h : N < 2^(24*l)) (hi : l ≤ i) : lane N i = 0 := by
  have h' := h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 24 hi))
  rw [lane, Nat.shiftRight_eq_zero _ _ h', Nat.zero_mod]

theorem lt_of_lane_zero {N l : ℕ} (h : ∀ i, l ≤ i → lane N i = 0) : N < 2^(24*l) := by
  have he : N >>> (24*l) = 0 := by
    apply lane_ext
    intro i
    rw [lane_right, h (i+l) (by omega), lane_zero]
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at he
  exact he.resolve_left (by positivity)

theorem lane_succ (x i : ℕ) : lane x (i+1) = lane (x / 2^24) i := by
  simpa only [mul_one, Nat.shiftRight_eq_div_pow] using (lane_right x 1 i).symm

theorem lane_add (x y i : ℕ) (h : ∀ t, lane x t + lane y t < 2^24) :
    lane (x+y) i = lane x i + lane y i := by
  have h0 : x % 2^24 + y % 2^24 < 2^24 := by simpa only [lane_first] using h 0
  induction i generalizing x y with
  | zero =>
    rw [lane_first, lane_first, lane_first, Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    rw [lane_succ, lane_succ, lane_succ, Nat.add_div_eq_of_add_mod_lt h0]
    apply ih
    · simpa only [lane_succ] using fun t => h (t+1)
    · simpa only [lane_succ, lane_first] using h (0+1)

theorem le_of_lane_le {x y : ℕ} (h : ∀ t, lane y t ≤ lane x t) : y ≤ x := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · have : y = x := lane_ext fun i => le_antisymm (h i) (by simp [hx])
      exact this.le
    have h0 : y % 2^24 ≤ x % 2^24 := by simpa only [lane_first] using h 0
    have hq : y / 2^24 ≤ x / 2^24 :=
      ih _ (Nat.div_lt_self (by omega) (by decide)) (by
        simpa only [lane_succ] using fun t => h (t+1))
    calc
      y = y % 2^24 + 2^24 * (y / 2^24) := (Nat.mod_add_div _ _).symm
      _ ≤ x % 2^24 + 2^24 * (x / 2^24) := Nat.add_le_add h0 (Nat.mul_le_mul_left _ hq)
      _ = x := Nat.mod_add_div _ _

theorem lane_sub (x y i : ℕ) (h : ∀ t, lane y t ≤ lane x t) :
    lane (x-y) i = lane x i - lane y i := by
  induction i generalizing x y with
  | _ =>
    have h0 : y % 2^24 ≤ x % 2^24 := by simpa only [lane_first] using h 0
    have hnext : ∀ t, lane (y / 2^24) t ≤ lane (x / 2^24) t := by
      simpa only [lane_succ] using fun t => h (t+1)
    have hq := le_of_lane_le hnext
    have hlt : x % 2^24 - y % 2^24 < 2^24 :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by decide))
    have hs : x - y = (x % 2^24 - y % 2^24) + 2^24 * (x/2^24 - y/2^24) := by
      rw [Nat.mul_sub]
      have hx := Nat.mod_add_div x (2^24)
      have hy := Nat.mod_add_div y (2^24)
      omega
    first
    | rw [lane_first, lane_first, lane_first, hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    | rw [lane_succ, lane_succ, lane_succ, hs, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt hlt, zero_add]
      solve_by_elim

theorem fill_spec (l : ℕ) : fill l * (2^24-1) + 1 = 2^(24*l) := by
  have hd : 2^24 - 1 ∣ (2:ℕ)^(24*l) - 1 := by
    rw [pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  change ((1:ℕ) <<< (24*l) - 1) / (2^24-1) * (2^24-1) + 1 = _
  rw [Nat.one_shiftLeft, Nat.div_mul_cancel hd,
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]

theorem fill_add (l m : ℕ) : fill (l + m) = fill l + 2^(24*l) * fill m := by
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2^24-1)
  rw [Nat.add_mul, Nat.mul_assoc]
  have h := fill_spec (l+m)
  rw [Nat.mul_add, pow_add, ← fill_spec l, ← fill_spec m] at h
  rw [← fill_spec l]
  nlinarith only [h]

theorem lane_fill_mul (l i : ℕ) {u : ℕ} (hu : u < 2^24) :
    lane (fill l * u) i = if i < l then u else 0 := by
  induction l generalizing i with
  | zero =>
    rw [show fill 0 = 0 by rfl, zero_mul, lane_zero, ite_eq_right (Nat.not_lt_zero _)]
  | succ l ih =>
    rw [add_comm l 1, fill_add, show fill 1 = 1 by rfl, mul_one, add_mul, one_mul, mul_assoc]
    cases i with
    | zero => rw [lane_first, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu,
        ite_eq_left (by omega)]
    | succ i =>
      rw [lane_succ, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hu, zero_add,
        ih, add_comm 1]
      simp only [Nat.succ_lt_succ_iff]

theorem lane_fill (l i : ℕ) : lane (fill l) i = if i < l then 1 else 0 := by
  simpa only [mul_one] using lane_fill_mul l i (by decide : 1 < 2^24)

end PosSplit.Pack

/-! Binary polynomial division on packed 24-bit words. A step reads
the coefficient at degree `j+t` in every lane, then cancels that bit. -/

namespace PosSplit.Pack

def remStep (f r j t n : Nat) : Nat :=
  Nat.xor n (Nat.mul (Nat.land (Nat.shiftRight n (Nat.add j t)) f) (Nat.shiftLeft r t))

def remAux (f r j : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun n => n) (fun t prev n => prev (remStep f r j t n))

def rem (N l r j : Nat) : Nat := remAux (fill l) r j (Nat.sub 23 j) N

end PosSplit.Pack

/-!
A fixed remainder among distinct polynomials of bounded degree and zero
constant term. Adding a common higher monomial makes the family monic,
so the two-modulus counting formula applies even for very large moduli.
-/

namespace PosSplit
open Polynomial Finset

theorem remainder_fiber_bound {ι : Type*} (S : Finset ι) (B : ι → R)
    (hinj : Set.InjOn B S) {k K : ℕ} (hsize : ∀ i ∈ S, (B i).natDegree ≤ k)
    (hzero : ∀ i ∈ S, (B i).coeff 0 = 0) {P : R} (hP : Irreducible P)
    (hp : K < P.natDegree) (hK : 1 ≤ K) (C : R) :
    (S.filter (fun i => B i % P = C)).card ≤ 2^(k-(K+1)) := by
  classical
  let N := max k P.natDegree + 1
  have hN : k < N := by unfold N; omega
  have hPX : IsCoprime P X := by
    refine hP.coprime_iff_not_dvd.mpr fun h => ?_
    have := natDegree_le_of_dvd h X_ne_zero
    rw [natDegree_X] at this
    omega
  let T := ((monics N).filter (fun G => P ∣ G - (C + X^N))).filter (fun G => X ∣ G)
  let w (i : ι) := B i + X^N
  have hm : Set.MapsTo w (S.filter (fun i => B i % P = C) : Finset ι) (T : Set R) := by
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_monics.mpr ?_, ?_⟩, ?_⟩
    · have hlt := (hsize i hi).trans_lt hN
      have hw : (w i).natDegree = N := by
        unfold w
        rw [natDegree_add_eq_right_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
      refine ⟨?_, hw⟩
      change (w i).coeff (w i).natDegree = 1
      rw [hw]
      unfold w
      rw [coeff_add, coeff_eq_zero_of_natDegree_lt hlt, coeff_X_pow, ite_eq_left rfl, zero_add]
    · unfold w
      rw [add_sub_add_right_eq_sub, ← he, EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]
      exact dvd_mul_right _ _
    · unfold w
      rw [X_dvd_iff, coeff_add, hzero i hi, coeff_X_pow]
      simp
  have hw : Set.InjOn w (S.filter (fun i => B i % P = C) : Finset ι) :=
    fun _ hi _ hj he => hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1 (add_right_cancel he)
  refine (card_le_card_of_injOn w hm hw).trans ?_
  unfold T
  rw [card_monics_mod_dvd hP.ne_zero X_ne_zero hPX
    (by rw [natDegree_X]; unfold N; omega), natDegree_X]
  exact Nat.pow_le_pow_right (by decide) (by unfold N; omega)

/-- A common second linear constraint removes one further binary degree of freedom. -/
theorem remainder_fiber_bound_dvd {ι : Type*} (S : Finset ι) (B : ι → R)
    (hinj : Set.InjOn B S) {k K : ℕ} (hsize : ∀ i ∈ S, (B i).natDegree ≤ k)
    (hzero : ∀ i ∈ S, ∀ j ∈ S, X * (X+1) ∣ B i + B j) {P : R} (hP : Irreducible P)
    (hp : K < P.natDegree) (hK : 1 ≤ K) (C : R) :
    (S.filter (fun i => B i % P = C)).card ≤ 2^(k-(K+2)) := by
  classical
  obtain hS | ⟨i₀, hi₀⟩ := S.eq_empty_or_nonempty
  · simp [hS]
  let D : R := X * (X+1)
  have hd : (X+1 : R).natDegree = 1 := by simp
  have hu : (X+1 : R).Monic := by simpa using monic_X_add_C (1 : ZMod 2)
  have hD : D.Monic := monic_X.mul hu
  have hdeg : D.natDegree = 2 := by
    unfold D
    rw [natDegree_mul X_ne_zero hu.ne_zero, natDegree_X, hd]
  have hPX (Y : R) (hY : Y ≠ 0) (hdY : Y.natDegree = 1) : IsCoprime P Y := by
    refine hP.coprime_iff_not_dvd.mpr fun h => ?_
    have := natDegree_le_of_dvd h hY
    omega
  have hPD : IsCoprime P D :=
    (hPX X X_ne_zero natDegree_X).mul_right (hPX _ hu.ne_zero hd)
  let N := max (k+1) (P.natDegree+2)
  let V := D * X^(N-2)
  have hV : V.Monic := hD.mul (monic_X_pow _)
  have hVN : V.natDegree = N := by
    unfold V
    rw [natDegree_mul hD.ne_zero (monic_X_pow _).ne_zero, natDegree_X_pow, hdeg]
    unfold N
    omega
  let T := ((monics N).filter (fun G => P ∣ G - (C + (B i₀ + V)))).filter (fun G => D ∣ G)
  let w (i : ι) := B i + (B i₀ + V)
  have hm : Set.MapsTo w (S.filter (fun i => B i % P = C) : Finset ι) (T : Set R) := by
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_monics.mpr ?_, ?_⟩, ?_⟩
    · unfold w
      rw [← add_assoc]
      have hlt : (B i + B i₀).natDegree < V.natDegree :=
        (natDegree_add_le _ _).trans_lt <| by
          rw [hVN]
          have := hsize i hi
          have := hsize i₀ hi₀
          unfold N
          omega
      refine ⟨hV.add_of_right (degree_lt_degree hlt), ?_⟩
      rw [natDegree_add_eq_right_of_natDegree_lt hlt, hVN]
    · unfold w
      rw [add_sub_add_right_eq_sub, ← he, EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]
      exact dvd_mul_right _ _
    · unfold w
      rw [← add_assoc]
      exact dvd_add (hzero i hi i₀ hi₀) (dvd_mul_right _ _)
  have hw : Set.InjOn w (S.filter (fun i => B i % P = C) : Finset ι) :=
    fun _ hi _ hj he => hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1 (add_right_cancel he)
  refine (card_le_card_of_injOn w hm hw).trans ?_
  unfold T
  rw [card_monics_mod_dvd hP.ne_zero hD.ne_zero hPD
    (by rw [hdeg]; unfold N; omega), hdeg]
  exact Nat.pow_le_pow_right (by decide) (by unfold N; omega)

end PosSplit

/-! Multiplicity bounds from comparisons between lanes at a fixed distance. -/

namespace PosSplit.Pack
open Finset

def countLane (x s r : ℕ) : ℕ :=
  ((range s).filter (fun i => lane x i = r)).card

private theorem lt_of_modEq {x l c i j : ℕ}
    (h : ∀ t, t + c < l → lane x t < lane x (t+c))
    (hi : i < j) (hj : j < l) (he : i % c = j % c) : lane x i < lane x j := by
  have step (k : ℕ) (hk : i + c*k < l) : lane x i ≤ lane x (i + c*k) := by
    induction k with
    | zero => simp only [mul_zero, add_zero, le_refl]
    | succ k ih =>
      rw [Nat.mul_succ, ← add_assoc] at hk ⊢
      exact (ih (by omega)).trans (h _ hk).le
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hi.le).mp he
  have hjk : j = i + c*k := by omega
  cases k with
  | zero => simp only [mul_zero, add_zero] at hjk; omega
  | succ k =>
    rw [Nat.mul_succ, ← add_assoc] at hjk
    rw [hjk] at hj ⊢
    exact (step k (by omega)).trans_lt (h _ hj)

/-- Equal entries have distinct indices modulo c. No global sorting
hypothesis is needed. -/
theorem countLane_le_of_strict {x l c : ℕ}
    (h : ∀ i, i + c < l → lane x i < lane x (i+c)) (r : ℕ) :
    countLane x l r ≤ c := by
  by_cases hc : c = 0
  · subst c
    have hl : l = 0 := by
      by_contra! hn
      exact (lt_irrefl _ (h 0 (by omega)))
    simp [countLane, hl]
  unfold countLane
  refine le_trans (card_le_card_of_injOn (t := range c) (fun i => i % c) ?_ ?_)
    (card_range c).le
  · exact fun i _ => mem_range.mpr (Nat.mod_lt i (Nat.pos_of_ne_zero hc))
  · intro i hi j hj hij
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact ((lt_of_modEq h hlt (mem_range.mp hj) hij).ne (hi'.trans hj'.symm)).elim
    · exact he
    · exact ((lt_of_modEq h hgt (mem_range.mp hi) hij.symm).ne (hj'.trans hi'.symm)).elim

/-- Equal frequency in full words with an identical suffix implies
equal frequency in their prefixes. -/
theorem countLane_eq_of_tail {x y l s : ℕ} (h : l ≤ s)
    (he : ∀ i, l ≤ i → lane x i = lane y i) (r : ℕ)
    (hc : countLane x s r = countLane y s r) : countLane x l r = countLane y l r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [countLane, card_filter, sum_range_add] at hc ⊢
  have ht : (∑ i ∈ range k, if lane x (l+i) = r then 1 else 0) =
      ∑ i ∈ range k, if lane y (l+i) = r then 1 else 0 := by
    refine sum_congr rfl (fun i _ => ?_)
    rw [he _ (by omega)]
  rw [ht] at hc
  exact Nat.add_right_cancel hc

end PosSplit.Pack

/-!
The mask for a layer of disjoint compare-and-swap operations. Only the
disjointness of the chosen pairs is needed, not the comparison rule.
-/

namespace PosSplit.Pack

def guards (s : ℕ) : ℕ := fill s * 2^23

theorem lane_guards (s i : ℕ) : lane (guards s) i = if i < s then 2^23 else 0 :=
  lane_fill_mul _ _ (by decide)

/-- Guard bits in the lower halves of blocks of length twice the stride. -/
private def lower (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => guards d + (lower d m <<< (24*(2*d)))

private theorem lower_spec (d m : ℕ) :
    lower d m * (2^(24*d) + 1) = guards (2*d*m) := by
  induction m with
  | zero => simp [lower, guards, show fill 0 = 0 by rfl]
  | succ m ih =>
    rw [lower, Nat.shiftLeft_eq, add_mul, mul_right_comm (lower d m), ih,
      Nat.mul_succ (2*d) m, add_comm (2*d*m) (2*d)]
    unfold guards
    rw [fill_add, show 2*d = d+d by omega, fill_add d d]
    ring

private theorem lower_lane (d m i : ℕ) :
    lane (lower d m) i = if i < 2*d*m ∧ i % (2*d) < d then 2^23 else 0 := by
  induction m generalizing i with
  | zero => simp [lower]
  | succ m ih =>
    rw [lower, lane_add, lane_guards, lane_left, ih, Nat.mul_succ]
    · by_cases h : i < 2*d
      · rw [Nat.mod_eq_of_lt h]
        split_ifs <;> omega
      · have he : (i - 2*d) % (2*d) = i % (2*d) := by
          conv => rhs; rw [← Nat.sub_add_cancel (le_of_not_gt h), Nat.add_mod_right]
        rw [he]
        split_ifs <;> omega
    · intro t
      rw [lane_guards, lane_left, ih]
      split_ifs <;> omega

theorem lane_selector {s d : ℕ} (hs : 2*d ∣ s) (i : ℕ) :
    lane (guards s / (2^(24*d) + 1)) i =
      if i < s ∧ i % (2*d) < d then 2^23 else 0 := by
  obtain ⟨m, rfl⟩ := hs
  rw [← lower_spec, Nat.mul_div_cancel _ (Nat.succ_pos _), lower_lane]

theorem land_guard (x : ℕ) :
    x &&& 2^23 = if x.testBit 23 then 2^23 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : 23 = i
  · subst i
    cases Nat.testBit x 23 <;> decide
  · split <;> simp only [Nat.testBit_two_pow, hi, decide_false, Bool.and_false, Nat.zero_testBit]

/-- Disjoint guard flags: a nonzero flag selects a pair entirely within
the word, and the upper member cannot start another selected pair. -/
def Flags (s d b : ℕ) : Prop :=
  ∀ i, lane b i = 0 ∨ (lane b i = 2^23 ∧ i+d < s ∧ lane b (i+d) = 0)

theorem flags_of_selector {s d : ℕ} (hs : 2*d ∣ s) (x : ℕ) :
    Flags s d (x &&& (guards s / (2^(24*d) + 1))) := by
  intro i
  rw [lane_land, lane_selector hs]
  split
  next h =>
    rw [land_guard]
    split
    · right
      have he : (i+d) % (2*d) = i % (2*d) + d := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : d < 2*d),
          Nat.mod_eq_of_lt (by omega : i % (2*d) + d < 2*d)]
      have hl : i+d < s := by
        obtain ⟨m, hm⟩ := hs
        have hi : i / (2*d) < m :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*d)).mpr (by rw [mul_comm, ← hm]; exact h.1)
        have hle : 2*d * (i / (2*d) + 1) ≤ s := by
          rw [hm]
          exact Nat.mul_le_mul_left _ hi
        rw [Nat.mul_succ] at hle
        have hq := Nat.mod_add_div i (2*d)
        omega
      refine ⟨rfl, hl, ?_⟩
      rw [lane_land, lane_selector hs, ite_eq_right (by omega), Nat.and_zero]
    · exact Or.inl rfl
  next => simp

variable {s d b : ℕ}

private theorem Flags.shift (hb : Flags s d b) (i : ℕ) :
    lane (b >>> 23) i = if lane b i = 0 then 0 else 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 24
  · rw [lane_testBit _ _ hk, Nat.testBit_shiftRight]
    by_cases he : k = 0
    · subst k
      rw [show 23+(24*i+0) = 24*i + 23 by omega, ← lane_testBit _ _ (by decide)]
      rcases hb i with h | ⟨h, _⟩ <;> rw [h] <;> decide
    · rw [show 23+(24*i+k) = 24*(i+1)+(k-1) by omega, ← lane_testBit _ _ (by omega)]
      have hlo : k-1 ≠ 23 := by omega
      have hz : Nat.testBit (lane b (i+1)) (k-1) = false := by
        rcases hb (i+1) with h | ⟨h, _⟩
        · rw [h, Nat.zero_testBit]
        · rw [h, Nat.testBit_two_pow_of_ne hlo.symm]
      rw [hz]
      split
      · rw [Nat.zero_testBit]
      · exact (Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega : k ≠ 0))).symm
  · have h1 := (lane_lt (b >>> 23) i).trans_le
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt hk))
    rw [Nat.testBit_lt_two_pow h1]
    split
    · rw [Nat.zero_testBit]
    · exact (Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega : k ≠ 0))).symm

theorem Flags.mask (hb : Flags s d b) (i : ℕ) :
    lane (b - (b >>> 23)) i = if lane b i = 0 then 0 else 2^23 - 1 := by
  rw [lane_sub, hb.shift]
  · rcases hb i with h | ⟨h, _⟩ <;> rw [h] <;> decide
  · intro t
    rw [hb.shift]
    rcases hb t with h | ⟨h, _⟩ <;> rw [h] <;> decide

/-- Partner of the active lane at distance d, or the same index if inactive. -/
def partner (d b i : ℕ) : ℕ :=
  if lane b i ≠ 0 then i+d else if d ≤ i ∧ lane b (i-d) ≠ 0 then i-d else i

theorem Flags.part (hb : Flags s d b) {i : ℕ} (hi : lane b i ≠ 0) :
    i+d < s ∧ lane b (i+d) = 0 := ((hb i).resolve_left hi).2

theorem Flags.before (hb : Flags s d b) {i : ℕ} (hi : lane b i ≠ 0) (hd : d ≤ i) :
    lane b (i-d) = 0 := by
  by_contra hh
  exact hi (by simpa only [Nat.sub_add_cancel hd] using (hb.part hh).2)

theorem Flags.invol (hb : Flags s d b) : Function.Involutive (partner d b) := by
  intro i
  by_cases hi : lane b i ≠ 0
  · have hz := (hb.part hi).2
    rw [partner.eq_1 d b i, ite_eq_left hi, partner, ite_eq_right (not_not_intro hz),
      Nat.add_sub_cancel, ite_eq_left ⟨Nat.le_add_left _ _, hi⟩]
  · by_cases hj : d ≤ i ∧ lane b (i-d) ≠ 0
    · rw [partner.eq_1 d b i, ite_eq_right hi, ite_eq_left hj, partner, ite_eq_left hj.2,
        Nat.sub_add_cancel hj.1]
    · rw [partner.eq_1 d b i, ite_eq_right hi, ite_eq_right hj, partner, ite_eq_right hi, ite_eq_right hj]

theorem Flags.lt (hb : Flags s d b) {i : ℕ} (hi : i < s) : partner d b i < s := by
  unfold partner
  split
  next h => exact (hb.part h).1
  next => split <;> omega

theorem Flags.fixed (hb : Flags s d b) {i : ℕ} (hi : s ≤ i) : partner d b i = i := by
  unfold partner
  split
  next h => have := (hb.part h).1; omega
  next =>
    split
    next h => have := (hb.part h.2).1; omega
    next => rfl

private def exchange (x d b : ℕ) : ℕ :=
  let flip := (x ^^^ (x >>> (24*d))) &&& (b - (b >>> 23))
  (x ^^^ flip) ^^^ (flip <<< (24*d))

private theorem exchange_lane (hb : Flags s d b) {x : ℕ} (hx : ∀ i, lane x i < 2^23)
    (i : ℕ) : lane (exchange x d b) i = lane x (partner d b i) := by
  have hf (j : ℕ) : lane ((x ^^^ (x >>> (24*d))) &&& (b - (b >>> 23))) j =
      if lane b j = 0 then 0 else lane x j ^^^ lane x (j+d) := by
    rw [lane_land, lane_xor, lane_right, hb.mask]
    split
    · rw [Nat.and_zero]
    · exact Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.xor_lt_two_pow (hx _) (hx _))
  unfold exchange
  dsimp only
  rw [lane_xor, lane_xor, lane_left, hf, hf, partner]
  by_cases h : lane b i = 0
  · rw [ite_eq_left h, Nat.xor_zero, ite_eq_right (not_not_intro h)]
    by_cases hl : i < d
    · rw [ite_eq_left hl, Nat.xor_zero, ite_eq_right (by omega)]
    rw [ite_eq_right hl, Nat.sub_add_cancel (le_of_not_gt hl)]
    by_cases h' : lane b (i-d) = 0
    · rw [ite_eq_left h', Nat.xor_zero, ite_eq_right (by simp [h'])]
    · rw [ite_eq_right h', ite_eq_left ⟨le_of_not_gt hl, h'⟩,
        Nat.xor_comm (lane x (i-d)), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [ite_eq_right h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, ite_eq_left h]
    split
    · rw [Nat.xor_zero]
    next hle => rw [ite_eq_left (hb.before h (le_of_not_gt hle)), Nat.xor_zero]

theorem stage_exchange {s j x : ℕ} (dir : ℕ) (hs : 2*2^j ∣ s) (hx : ∀ i, lane x i < 2^23) :
    ∃ b : ℕ, Flags s (2^j) b ∧
      ∀ i, lane (stage (guards s) dir j x) i = lane x (partner (2^j) b i) := by
  let a := 24 * 2^j
  let w := ((guards s ||| x) - (x >>> a)) ^^^ dir
  have hb := flags_of_selector hs w
  refine ⟨_, hb, fun i => ?_⟩
  unfold stage
  dsimp only [Nat.shiftLeft_eq', Nat.shiftRight_eq']
  rw [Nat.shiftLeft_eq 24, Nat.one_shiftLeft]
  exact exchange_lane hb hx i

end PosSplit.Pack

/-! Combine two lists of binary polynomials, and check the maximal
multiplicity of their residues. Each input entry uses at most 23 bits. -/

namespace PosSplit.Pack

/-- Keep the original list and append its translate by the polynomial d. -/
def both (N l d : ℕ) : ℕ :=
  Nat.xor N (Nat.shiftLeft (Nat.xor N (Nat.mul (fill l) d)) (Nat.mul 24 l))

/-- Check the frequency bound c after parallel reduction modulo r. -/
def capMod (N l r j c : ℕ) : Bool := checkCap (rem N l r j) l c

theorem both_lt {N l d : ℕ} (hN : N < 2^(24*l)) (hd : d < 2^23) :
    both N l d < 2^(24*(2*l)) := by
  apply lt_of_lane_zero
  intro i hi
  change lane (N ^^^ ((N ^^^ (fill l * d)) <<< (24*l))) i = 0
  have hdi : d < 2^24 := hd.trans (by decide)
  rw [lane_xor, lane_left, ite_eq_right (by omega), lane_xor, lane_fill_mul _ _ hdi,
    ite_eq_right (by omega), lane_zero_of_lt hN (by omega), lane_zero_of_lt hN (by omega),
    Nat.xor_zero, Nat.xor_zero]

theorem both_low {N l : ℕ} (_hN : N < 2^(24*l)) (d : ℕ) {i : ℕ} (hi : i < l) :
    lane (both N l d) i = lane N i := by
  change lane (N ^^^ ((N ^^^ (fill l * d)) <<< (24*l))) i = _
  rw [lane_xor, lane_left, ite_eq_left hi, Nat.xor_zero]

theorem both_high {N l d : ℕ} (hN : N < 2^(24*l)) (hd : d < 2^23) {i : ℕ} (hi : i < l) :
    lane (both N l d) (l+i) = lane N i ^^^ d := by
  change lane (N ^^^ ((N ^^^ (fill l * d)) <<< (24*l))) (l+i) = _
  have hdi : d < 2^24 := hd.trans (by decide)
  rw [lane_xor, lane_zero_of_lt hN (by omega), Nat.zero_xor, lane_left, ite_eq_right (by omega),
    Nat.add_sub_cancel_left, lane_xor, lane_fill_mul _ _ hdi, ite_eq_left hi]

theorem both_lane_lt {N l d : ℕ} (hv : ∀ i < l, lane N i < 2^23)
    (hN : N < 2^(24*l)) (hd : d < 2^23) {i : ℕ} (hi : i < 2*l) :
    lane (both N l d) i < 2^23 := by
  by_cases hi' : i < l
  · rw [both_low hN d hi']
    exact hv _ hi'
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi')
    have hi'' : i < l := by omega
    rw [both_high hN hd hi'']
    exact Nat.xor_lt_two_pow (hv _ hi'') hd

end PosSplit.Pack

/-! Correctness of simultaneous reduction modulo a binary polynomial.
The scalar multiplication of the packed indicator has no carries
across the 24-bit lanes. Each step reduces the degree bound by one. -/

namespace PosSplit.Pack

open Polynomial BitPoly

private theorem low_div_mul {x d B : ℕ} (h : x % B * d < B) :
    x*d / B = x/B * d := by
  have hb : 0 < B := lt_of_le_of_lt (Nat.zero_le _) h
  calc
    _ = (x % B + B * (x / B)) * d / B := by rw [Nat.mod_add_div]
    _ = _ := by
      rw [add_mul, Nat.mul_assoc, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h, zero_add]

private theorem packed_quotient (N d i : ℕ) (h : ∀ t, lane N t * d < 2^24) :
    N*d / 2^(24*i) = N / 2^(24*i) * d := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
    apply low_div_mul
    simpa only [lane, Nat.shiftRight_eq_div_pow] using h i

theorem lane_mul (N d i : ℕ) (h : ∀ t, lane N t * d < 2^24) :
    lane (N*d) i = lane N i * d := by
  have hi := h i
  simp only [lane, Nat.shiftRight_eq_div_pow] at hi ⊢
  rw [packed_quotient N d i h, ← Nat.mod_mul_mod, Nat.mod_eq_of_lt hi]

private theorem top_bit {n d : ℕ} (hl : 2^d ≤ n) (hu : n < 2^(d+1)) :
    n.testBit d = true := by
  have hn : n ≠ 0 := (lt_of_lt_of_le (by positivity) hl).ne'
  have hd : n.log2 = d := le_antisymm
    (le_of_not_gt fun h => hu.not_ge ((Nat.le_log2 hn).mp h)) ((Nat.le_log2 hn).mpr hl)
  rw [← hd, Nat.testBit_log2 hn]

private theorem shifted_degree {r j : ℕ} (hr : 2^j ≤ r) (hr' : r < 2^(j+1)) (t : ℕ) :
    2^(j+t) ≤ r <<< t ∧ r <<< t < 2^(j+t+1) := by
  rw [Nat.shiftLeft_eq, show j+t+1 = j+1+t by omega, pow_add _ (j+1), pow_add _ j]
  exact ⟨Nat.mul_le_mul_right _ hr, Nat.mul_lt_mul_of_pos_right hr' (by positivity)⟩

private lemma cancel_top {n r j t : ℕ} (hr : 2^j ≤ r) (hr' : r < 2^(j+1))
    (hn : n < 2^(j+t+1)) :
    n ^^^ (if n.testBit (j+t) then r <<< t else 0) < 2^(j+t) := by
  obtain ⟨hl, hu⟩ := shifted_degree hr hr' t
  apply Nat.lt_pow_two_of_testBit
  intro d hd
  rw [Nat.testBit_xor]
  rcases hd.eq_or_lt with h | h
  · subst d
    cases hb : n.testBit (j+t) <;> simp [top_bit hl hu]
  · have hd' : 2^(j+t+1) ≤ 2^d := Nat.pow_le_pow_right (by decide) h
    rw [Nat.testBit_lt_two_pow (hn.trans_le hd')]
    split <;> simp [Nat.testBit_lt_two_pow (hu.trans_le hd')]

private lemma cancel_mod (n r j t : ℕ) :
    decode (n ^^^ (if n.testBit (j+t) then r <<< t else 0)) % decode r =
      decode n % decode r := by
  split
  · rw [decode_xor, decode_shiftLeft, Polynomial.add_mod,
      EuclideanDomain.mod_eq_zero.mpr (dvd_mul_left (decode r) (X^t)), add_zero]
  · rw [Nat.xor_zero]

private lemma low_mod {n r j : ℕ} (hr : 2^j ≤ r) (hr' : r < 2^(j+1)) (hn : n < 2^j) :
    decode n % decode r = decode n := by
  obtain ⟨hmon, hdeg⟩ := decode_degree hr hr'
  apply (Polynomial.mod_eq_self_iff hmon.ne_zero).mpr
  rw [degree_eq_natDegree hmon.ne_zero, hdeg]
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  have h := Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by decide) hk))
  simp [h]

private lemma flag_lane (N l k i : ℕ) (hk : k < 24) :
    lane ((N >>> k) &&& fill l) i =
      if i < l then (if (lane N i).testBit k then 1 else 0) else 0 := by
  rw [lane_land, lane_fill]
  split
  · have h : (lane (N >>> k) i).testBit 0 = (lane N i).testBit k := by
      rw [lane_testBit _ _ (by decide), lane_testBit _ _ hk, Nat.testBit_shiftRight]
      simp [Nat.add_comm]
    rw [Nat.and_one_is_mod, ← h]
    cases he : (lane (N >>> k) i).testBit 0
    · exact Nat.mod_two_eq_zero_iff_testBit_zero.mpr he
    · exact Nat.mod_two_eq_one_iff_testBit_zero.mpr he
  · simp

private lemma flag_product (N l r j t : ℕ) (ht : j+t < 23)
    (hr : 2^j ≤ r) (hr' : r < 2^(j+1)) (i : ℕ) :
    lane ((N >>> (j+t)) &&& fill l) i * (r <<< t) < 2^24 := by
  have hu := (shifted_degree hr hr' t).2.trans_le (Nat.pow_le_pow_right
    (by decide) (by omega : j+t+1 ≤ 24))
  rw [flag_lane _ _ _ _ (by omega)]
  split_ifs <;> simp [hu]

private theorem lane_remStep (N l r j t i : ℕ) (ht : j+t < 23)
    (hr : 2^j ≤ r) (hr' : r < 2^(j+1)) :
    lane (remStep (fill l) r j t N) i = lane N i ^^^
      (if i < l then (if (lane N i).testBit (j+t) then r <<< t else 0) else 0) := by
  change lane (N ^^^ (((N >>> (j+t)) &&& fill l) * (r <<< t))) i = _
  rw [lane_xor, lane_mul _ _ _ (flag_product N l r j t ht hr hr'),
    flag_lane _ _ _ _ (by omega)]
  split_ifs <;> simp

private theorem reduce_lane {l r j : ℕ} (hr : 2^j ≤ r) (hr' : r < 2^(j+1))
    (t : ℕ) (ht : j+t ≤ 23) (N i : ℕ) (hi : i < l)
    (hn : lane N i < 2^(j+t)) :
    lane (remAux (fill l) r j t N) i < 2^j ∧
    decode (lane (remAux (fill l) r j t N) i) = decode (lane N i) % decode r := by
  induction t generalizing N with
  | zero =>
    change lane N i < 2^j ∧ decode (lane N i) = _
    exact ⟨hn, (low_mod hr hr' hn).symm⟩
  | succ t ih =>
    have h := lane_remStep N l r j t i (by omega) hr hr'
    rw [ite_eq_left hi] at h
    have hu : lane (remStep (fill l) r j t N) i < 2^(j+t) := by
      rw [h]
      exact cancel_top hr hr' hn
    have g := ih (by omega) _ hu
    rw [h, cancel_mod] at g
    exact g

private theorem reduce_outside {l r j : ℕ} (hr : 2^j ≤ r) (hr' : r < 2^(j+1))
    (t : ℕ) (ht : j+t ≤ 23) (N i : ℕ) (hi : l ≤ i) (hn : lane N i = 0) :
    lane (remAux (fill l) r j t N) i = 0 := by
  induction t generalizing N with
  | zero => exact hn
  | succ t ih =>
    change lane (remAux (fill l) r j t (remStep (fill l) r j t N)) i = 0
    apply ih (by omega)
    rw [lane_remStep _ _ _ _ _ _ (by omega) hr hr', ite_eq_right hi.not_gt, Nat.xor_zero, hn]

variable {N l r j i : ℕ}

theorem rem_spec (hv : ∀ t < l, lane N t < 2^23) (hN : N < 2^(24*l))
    (hr : 2^j ≤ r) (hr' : r < 2^(j+1)) (hj : j ≤ 15) :
    rem N l r j < 2^(24*l) ∧
      ∀ i < l, lane (rem N l r j) i < 2^j ∧
        decode (lane (rem N l r j) i) = decode (lane N i) % decode r := by
  have ht : j + (23 - j) = 23 := by omega
  refine ⟨lt_of_lane_zero (fun i hi => ?_), fun i hi => ?_⟩
  · exact reduce_outside hr hr' (23-j) ht.le N i hi (lane_zero_of_lt hN hi)
  · exact reduce_lane hr hr' (23-j) ht.le N i hi (ht.symm ▸ hv i hi)

theorem rem_lt (hv : ∀ t < l, lane N t < 2^23) (hN : N < 2^(24*l))
    (hr : 2^j ≤ r) (hr' : r < 2^(j+1)) (hj : j ≤ 15) :
    rem N l r j < 2^(24*l) :=
  (rem_spec hv hN hr hr' hj).1

theorem rem_lane_lt (hv : ∀ t < l, lane N t < 2^23) (hN : N < 2^(24*l))
    (hr : 2^j ≤ r) (hr' : r < 2^(j+1)) (hj : j ≤ 15) (hi : i < l) :
    lane (rem N l r j) i < 2^j :=
  ((rem_spec hv hN hr hr' hj).2 i hi).1

theorem rem_lane (hv : ∀ t < l, lane N t < 2^23) (hN : N < 2^(24*l))
    (hr : 2^j ≤ r) (hr' : r < 2^(j+1)) (hj : j ≤ 15) (hi : i < l) :
    decode (lane (rem N l r j) i) = decode (lane N i) % decode r :=
  ((rem_spec hv hN hr hr' hj).2 i hi).2

end PosSplit.Pack

/-! Invariance of the data-bit bound and multiplicities under all the
compare-and-swap layers. We only need each layer to permute the lanes. -/

namespace PosSplit.Pack

open Finset

private def Preserves (s x y : ℕ) : Prop :=
  (∀ i, lane y i < 2^23) ∧ (∀ r, countLane y s r = countLane x s r)

private theorem Preserves.trans {s x y z : ℕ} (h : Preserves s x y) (h' : Preserves s y z) :
    Preserves s x z :=
  ⟨h'.1, fun r => (h'.2 r).trans (h.2 r)⟩

private theorem stage_preserves {s j x : ℕ} (dir : ℕ)
    (hs : 2^(j+1) ∣ s) (hx : ∀ i, lane x i < 2^23) :
    Preserves s x (stage (guards s) dir j x) := by
  rw [pow_succ'] at hs
  obtain ⟨b, hb, h⟩ := stage_exchange dir hs hx
  refine ⟨fun i => by rw [h]; exact hx _, fun r => ?_⟩
  unfold countLane
  apply card_bij (fun i _ => partner (2^j) b i)
  · intro i hi
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (hb.lt (mem_range.mp hi)), (h i).symm.trans hi'⟩
  · exact fun _ _ _ _ heq => hb.invol.injective heq
  · intro i hi
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    refine ⟨partner (2^j) b i, mem_filter.mpr ⟨mem_range.mpr (hb.lt (mem_range.mp hi)), ?_⟩,
      hb.invol i⟩
    rw [h, hb.invol i, hi']

private theorem pass_preserves {s k x : ℕ} (dir : ℕ)
    (hs : 2^k ∣ s) (hx : ∀ i, lane x i < 2^23) :
    Preserves s x (passAux (guards s) dir k x) := by
  induction k generalizing x with
  | zero => exact ⟨hx, fun _ => rfl⟩
  | succ k ih =>
    have h := stage_preserves dir hs hx
    exact h.trans (ih (dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) hs) h.1)

private theorem order_preserves {s k x : ℕ}
    (hs : 2^k ∣ s) (hx : ∀ i, lane x i < 2^23) :
    Preserves s x (orderAux (guards s) k x) := by
  induction k with
  | zero => exact ⟨hx, fun _ => rfl⟩
  | succ k ih =>
    have h := ih (dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) hs)
    let a := Nat.shiftLeft 48 k
    let dir := Nat.shiftLeft (Nat.div (guards s) (Nat.succ (Nat.shiftLeft 1 a))) a
    exact h.trans (pass_preserves dir hs h.1)

theorem orderAux_spec {s k x : ℕ} (hs : s = 2^k) (hx : ∀ i, lane x i < 2^23) :
    (∀ i, lane (orderAux (guards s) k x) i < 2^23) ∧
      (∀ r, countLane (orderAux (guards s) k x) s r = countLane x s r) :=
  order_preserves (dvd_of_eq hs.symm) hx

end PosSplit.Pack

/-!
Soundness of the parallel frequency bound. The layers preserve multiplicities.
After the layers, the checker only needs strict increase along the residue
classes of indices modulo the requested multiplicity bound.
-/

namespace PosSplit.Pack
open Finset

private theorem guard_or {x : ℕ} (hx : x < 2^23) :
    x ||| 2^23 = 2^23+x := by
  rw [Nat.or_comm, ← Nat.one_shiftLeft, ← Nat.shiftLeft_add_eq_or_of_lt hx]

private theorem strict_of_guard {l s c z : ℕ} (hl : l ≤ s)
    (hz : ∀ i, lane z i < 2^23) (ht : ∀ i, s ≤ i → lane z i = 0)
    (h : ((((z >>> (24*c)) ||| guards s) - (z + fill s)) &&& guards (l-c)) =
      guards (l-c)) : ∀ i, i + c < l → lane z i < lane z (i+c) := by
  have ha : ∀ i, lane z i + lane (fill s) i < 2^24 := by
    intro i
    rw [lane_fill]
    have := hz i
    split <;> omega
  have hb : ∀ i, lane (z + fill s) i ≤ lane ((z >>> (24*c)) ||| guards s) i := by
    intro i
    rw [lane_add _ _ _ ha, lane_fill, lane_lor, lane_right, lane_guards]
    by_cases hi : i < s
    · rw [ite_eq_left hi, ite_eq_left hi, guard_or (hz _)]
      have := hz i
      omega
    · rw [ite_eq_right hi, ht _ (le_of_not_gt hi), add_zero]
      exact Nat.zero_le _
  intro i hi
  have hx := congrArg (fun t => lane t i) h
  have hli : i < l-c := by omega
  have hsi : i < s := by omega
  rw [lane_land, lane_sub _ _ _ hb, lane_add _ _ _ ha, lane_lor, lane_right, lane_guards,
    lane_guards, lane_fill, ite_eq_left hli, ite_eq_left hsi, ite_eq_left hsi,
    guard_or (hz _), land_guard] at hx
  by_contra! hle
  have hsmall : 2^23 + lane z (i+c) - (lane z i + 1) < 2^23 := by omega
  rw [Nat.testBit_lt_two_pow hsmall] at hx
  contradiction

private theorem guards_shift (l : ℕ) : fill l <<< 23 = guards l := by
  rw [Nat.shiftLeft_eq]; rfl

/-- If the packed test accepts, no residue occurs more than c times. -/
theorem checkCap_sound {N l c : ℕ} (h : checkCap N l c = true)
    (hv : ∀ i < l, lane N i < 2^23) (hN : N < 2^(24*l)) (r : ℕ) :
    ((range l).filter (fun i => lane N i = r)).card ≤ c := by
  let k := (l-1).log2 + 1
  let s := 2^k
  have hl : l ≤ s := by
    have : l - 1 < s := Nat.lt_log2_self
    omega
  let t := 8388607 * fill (s-l)
  let x := N ||| (t <<< (24*l))
  let z := orderAux (guards s) k x
  have h1 (i : ℕ) (hi : i < l) : lane x i = lane N i := by
    unfold x
    rw [lane_lor, lane_left, ite_eq_left hi, Nat.or_zero]
  have h2 (i : ℕ) (hi : l ≤ i) : lane x i = lane t (i-l) := by
    unfold x
    rw [lane_lor, lane_left, ite_eq_right (not_lt.mpr hi), lane_zero_of_lt hN hi, Nat.zero_or]
  have ht (i : ℕ) : lane t i = if i < s-l then 8388607 else 0 := by
    unfold t
    rw [mul_comm]
    exact lane_fill_mul _ _ (by decide)
  have hx (i : ℕ) : lane x i < 2^23 := by
    rcases lt_or_ge i l with hi | hi
    · rw [h1 i hi]
      exact hv i hi
    · rw [h2 i hi, ht]
      split <;> decide
  obtain ⟨hz, hc⟩ := orderAux_spec (s := s) (k := k) rfl hx
  change (∀ i, lane z i < 2^23) at hz
  change (∀ r, countLane z s r = countLane x s r) at hc
  unfold checkCap at h
  dsimp only [Nat.shiftLeft_eq', Nat.shiftRight_eq'] at h
  rw [Nat.one_shiftLeft, guards_shift, guards_shift] at h
  obtain ⟨htop, htest⟩ := Bool.and_eq_true_iff.mp h
  have htail : z >>> (24*l) = t := Nat.eq_of_beq_eq_true htop
  have hs : ∀ i, l ≤ i → lane z i = lane x i := by
    intro i hi
    rw [h2 _ hi, ← htail, lane_right, Nat.sub_add_cancel hi]
  have hhigh : ∀ i, s ≤ i → lane z i = 0 := by
    intro i hi
    rw [hs _ (by omega), h2 _ (by omega), ht, ite_eq_right (by omega)]
  have hstrict := strict_of_guard (c := c) hl hz hhigh (Nat.eq_of_beq_eq_true htest)
  have hlow : countLane N l r = countLane x l r := by
    unfold countLane
    congr 1
    exact filter_congr fun i hi => by rw [h1 _ (mem_range.mp hi)]
  change countLane N l r ≤ c
  rw [hlow, ← countLane_eq_of_tail hl hs r (hc r)]
  exact countLane_le_of_strict hstrict r

end PosSplit.Pack

/-! Certifying distinctness and the coefficient constraints of a packed family. -/

namespace PosSplit.Pack
open Polynomial Finset BitPoly

/-- The coefficient mask excludes the constant term. The optional final
test asks that every lane have equal remainder modulo X(X+1). -/
def lanesOK (N l q k : ℕ) (p : Bool) : Bool :=
  let m := k + (if p then 1 else 0)
  let B := both N l q
  let W := fill (2*l) * (2^(m+1)-2)
  let V := rem B (2*l) 6 2
  (N >>> (24*l) == 0) && (q < 2^23) && (m < 23) &&
    ((B &&& W) == B) && checkCap B (2*l) 1 &&
    (!p || (V == fill (2*l) * lane V 0))

private theorem masked_lane {B l m : ℕ} (hm : m < 23)
    (h : B &&& (fill l * (2^(m+1)-2)) = B)
    {i : ℕ} (hi : i < l) : lane B i < 2^(m+1) ∧ (decode (lane B i)).coeff 0 = 0 := by
  have hm' : 2^(m+1) ≤ (2:ℕ)^23 := Nat.pow_le_pow_right (by decide) hm
  have hw : 2^(m+1)-2 < (2:ℕ)^24 := by omega
  have e := congrArg (fun b => lane b i) h
  change lane (B &&& _) i = lane B i at e
  rw [lane_land, lane_fill_mul _ _ hw, ite_eq_left hi] at e
  constructor
  · have h1 : (2:ℕ) ≤ 2^(m+1) := Nat.one_lt_two_pow (by omega)
    exact e ▸ lt_of_le_of_lt Nat.and_le_right (by omega)
  · have hbit : Nat.testBit (2^(m+1)-2) 0 = false := by
      rw [Nat.testBit_zero, pow_succ]
      simp only [decide_eq_false_iff_not]
      omega
    rw [← e, coeff_decode, Nat.testBit_and, hbit, Bool.and_false]
    rfl

private theorem lanes_injective {B l : ℕ} (hc : checkCap B l 1 = true)
    (hv : ∀ i < l, lane B i < 2^23) (hb : B < 2^(24*l)) :
    Set.InjOn (fun i => decode (lane B i)) (range l) := by
  intro i hi j hj he
  have e : lane B i = lane B j := decode_injective he
  exact card_le_one.mp (checkCap_sound hc hv hb (lane B j)) _ (mem_filter.mpr ⟨hi, e⟩)
    _ (mem_filter.mpr ⟨hj, rfl⟩)

private theorem common_six {u v : R} (he : u % decode 6 = v % decode 6) :
    X*(X+1) ∣ u + v := by
  have hs : decode 6 = X*(X+1) := by
    rw [show (6:ℕ) = 2^2 ^^^ 2^1 by decide, decode_xor, decode_two_pow, decode_two_pow,
      pow_one, pow_two, mul_add, mul_one]
  rw [← hs, ← CharTwo.sub_eq_add]
  rw [EuclideanDomain.mod_eq_sub_mul_div, EuclideanDomain.mod_eq_sub_mul_div] at he
  refine ⟨u / decode 6 - v / decode 6, ?_⟩
  linear_combination he

theorem lanesOK_sound {N l q k : ℕ} {p : Bool} (h : lanesOK N l q k p = true) :
    N < 2^(24*l) ∧ (∀ i < l, lane N i < 2^23) ∧
    Set.InjOn (fun i => decode (lane (both N l q) i)) (range (2*l)) ∧
    (∀ i < 2*l, (decode (lane (both N l q) i)).natDegree ≤ k + (if p then 1 else 0)) ∧
    (∀ i < 2*l, (decode (lane (both N l q) i)).coeff 0 = 0) ∧
    (p = true → ∀ i < 2*l, ∀ j < 2*l,
      X*(X+1) ∣ decode (lane (both N l q) i) + decode (lane (both N l q) j)) := by
  simp only [lanesOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn,hq⟩,hm⟩,hw⟩,hc⟩,hr⟩ := h
  have hN : N < 2^(24*l) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at hn
    exact hn.resolve_left (by positivity)
  have hv (i : ℕ) (hi : i < 2*l) : lane (both N l q) i < 2^23 :=
    (masked_lane hm hw hi).1.trans_le (Nat.pow_le_pow_right (by decide) hm)
  have hb := both_lt hN hq
  refine ⟨hN, ?_, lanes_injective hc hv hb, ?_, fun _ hi => (masked_lane hm hw hi).2, ?_⟩
  · intro i hi
    rw [← both_low hN q hi]
    exact hv i (by omega)
  · intro i hi
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have hz := Nat.testBit_lt_two_pow
      ((masked_lane hm hw hi).1.trans_le (Nat.pow_le_pow_right (by decide) hj))
    rw [coeff_decode, hz]
    rfl
  · intro hp i hi j hj
    simp only [hp, Bool.not_true, Bool.false_or, beq_iff_eq] at hr
    apply common_six
    have hr' {u : ℕ} (hu : u < 2*l) := rem_lane (r := 6) (j := 2) hv hb (by decide) (by decide) (by decide) hu
    rw [← hr' hi, ← hr' hj, hr, lane_fill_mul _ _ (lane_lt _ _), lane_fill_mul _ _ (lane_lt _ _),
        ite_eq_left hi, ite_eq_left hj]

end PosSplit.Pack

namespace PosSplit.Pack

open Finset BitPoly

/-- Passing from words to polynomials does not identify two distinct residues. -/
theorem capMod_sound {N l r j c : ℕ} (h : capMod N l r j c = true)
    (hv : ∀ i < l, lane N i < 2^23) (hN : N < 2^(24*l))
    (hr : 2^j ≤ r) (hr' : r < 2^(j+1)) (hj : j ≤ 15) (B : R) :
    ((range l).filter (fun i => decode (lane N i) % decode r = B)).card ≤ c := by
  have hfit : ∀ i < l, lane (rem N l r j) i < 2^23 := by
    intro i hi
    exact (rem_lane_lt hv hN hr hr' hj hi).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hc := checkCap_sound (N := rem N l r j) (l := l) (c := c)
    h hfit (rem_lt hv hN hr hr' hj)
  by_cases he : ∃ b, decode b = B
  · obtain ⟨b, rfl⟩ := he
    refine (card_le_card ?_).trans (hc b)
    intro i hi
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, decode_injective
      ((rem_lane hv hN hr hr' hj (mem_range.mp hi)).trans hi')⟩
  · refine (card_le_card ?_).trans (hc 0)
    intro i hi
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    exact (he ⟨_, (rem_lane hv hN hr hr' hj (mem_range.mp hi)).trans hi'⟩).elim

theorem card_both {N l d : ℕ} (hN : N < 2^(24*l)) (hd : d < 2^23)
    (P : R → Prop) [DecidablePred P] :
    ((range (2*l)).filter (fun i => P (decode (lane (both N l d) i)))).card =
      ((range l).filter (fun i => P (decode (lane N i)))).card +
      ((range l).filter (fun i => P (decode (lane N i) + decode d))).card := by
  simp only [two_mul, card_filter, sum_range_add]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [both_low hN d (mem_range.mp hi)]
  · refine sum_congr rfl fun i hi => ?_
    rw [both_high hN hd (mem_range.mp hi), decode_xor]

/-- A single check on the combined list bounds the number of indices forbidden
by at least one of the two translates. -/
theorem capMod_both {N l d r j c : ℕ} (h : capMod (both N l d) (2*l) r j c = true)
    (hv : ∀ i < l, lane N i < 2^23) (hN : N < 2^(24*l)) (hd : d < 2^23)
    (hr : 2^j ≤ r) (hr' : r < 2^(j+1)) (hj : j ≤ 15) (B : R) :
    ((range l).filter (fun i => decode (lane N i) % decode r = B ∨
      (decode (lane N i) + decode d) % decode r = B)).card ≤ c := by
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  rw [← card_both hN hd (fun G => G % decode r = B)]
  exact capMod_sound h (fun _ hi => both_lane_lt hv hN hd hi) (both_lt hN hd) hr hr' hj B

/-- A translate divisible by the modulus leaves every residue unchanged. -/
theorem capMod_dvd {N l d r j c : ℕ} (h : capMod N l r j c = true)
    (hv : ∀ i < l, lane N i < 2^23) (hN : N < 2^(24*l)) (hd : decode r ∣ decode d)
    (hr : 2^j ≤ r) (hr' : r < 2^(j+1)) (hj : j ≤ 15) (B : R) :
    ((range l).filter (fun i => decode (lane N i) % decode r = B ∨
      (decode (lane N i) + decode d) % decode r = B)).card ≤ c := by
  simp only [Polynomial.add_mod, EuclideanDomain.mod_eq_zero.mpr hd, add_zero, or_self]
  exact capMod_sound h hv hN hr hr' hj B

end PosSplit.Pack

/-! For large moduli, apply the polynomial fiber bound to the combined
list in place of the finite frequency test. -/

namespace PosSplit.Pack
open Finset Polynomial BitPoly

theorem capHigh {N l q k K : ℕ} {p : Bool} (hK : 1 ≤ K)
    (hq : q < 2^23) (hN : N < 2^(24*l))
    (hinj : Set.InjOn (fun i => decode (lane (both N l q) i)) (range (2*l)))
    (hdeg : ∀ i < 2*l, (decode (lane (both N l q) i)).natDegree ≤ k + (if p then 1 else 0))
    (hzero : ∀ i < 2*l, (decode (lane (both N l q) i)).coeff 0 = 0)
    (hp : p = true → ∀ i < 2*l, ∀ j < 2*l,
      X*(X+1) ∣ decode (lane (both N l q) i) + decode (lane (both N l q) j))
    {P : R} (hP : Irreducible P) (hpdeg : K < P.natDegree) (B : R) :
    ((range l).filter (fun i => decode (lane N i) % P = B ∨
      (decode (lane N i) + decode q) % P = B)).card ≤ 2^(k-(K+1)) := by
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  rw [← card_both hN hq (fun G => G % P = B)]
  let f := fun i => decode (lane (both N l q) i)
  cases p with
  | false =>
    refine remainder_fiber_bound (range (2*l)) f hinj (k := k) ?_
      (fun i hi => hzero i (mem_range.mp hi)) hP hpdeg hK B
    exact fun i hi => hdeg i (mem_range.mp hi)
  | true =>
    rw [show k - (K+1) = k+1 - (K+2) by omega]
    exact remainder_fiber_bound_dvd (range (2*l)) f hinj (k := k+1)
      (fun i hi => hdeg i (mem_range.mp hi))
      (fun i hi j hj => hp rfl i (mem_range.mp hi) j (mem_range.mp hj)) hP hpdeg hK B

end PosSplit.Pack
