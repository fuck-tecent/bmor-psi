import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Packed
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Tables
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Trace

/-! Check both polynomials attached to every lane of a packed family. -/

namespace PosSplit.Pack
open BitPoly

/-- In each lane compute the symmetric shift only once, then test the two
members separated by the fixed difference d. -/
def pairPrime (n a d N l : ℕ) : Bool :=
  Nat.rec true (fun i previous =>
    previous &&
    let z := Nat.xor a (makeTFast n (lane N i))
    check n z && check n (Nat.xor z d)) l

theorem pairPrime_sound {n a d N l : ℕ} (h : pairPrime n a d N l = true)
    {i : ℕ} (hi : i < l) (hb : lane N i < 2^(n/2+1)) :
    decode a + tpair n (decode (lane N i)) ∈ primes n ∧
    decode a + tpair n (decode (lane N i)) + decode d ∈ primes n := by
  induction l with
  | zero => omega
  | succ l ih =>
    change (pairPrime n a d N l &&
      (check n (a ^^^ makeTFast n (lane N l)) &&
       check n ((a ^^^ makeTFast n (lane N l)) ^^^ d))) = true at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨hp,h₁,h₂⟩ := h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · exact ih hp hlt
    · simpa only [decode_xor, makeTFast_eq hb] using
        And.intro (check_sound h₁) (check_sound h₂)

end PosSplit.Pack

/-!
Uniform low-degree frequency caps. The certificate stores one byte per
irreducible modulus, in ascending degree and then in mask order. Its excess
over the degree price is charged just once, independently of the candidate
list to which the caps are applied.
-/

open private PosSplit.TCert.row_data PosSplit.TCert.decode_clmul from Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Tables

namespace PosSplit.Pack
open Finset BitPoly

private def lowEntries (K : ℕ) : List (ℕ × ℕ) :=
  (List.range (K-1)).flatMap (fun i => (tPrimes (i+2)).map (fun d => (i+2,d)))

private def charges (w : ℕ) (rows : List (ℕ × ℕ)) : ℕ → ℕ :=
  rows.foldr (fun jd prev C =>
    Nat.add (Nat.sub (Nat.mul 24 (Nat.land C 255)) (Nat.mul w jd.1))
      (prev (Nat.shiftRight C 8))) (fun _ => 0)

private def readCaps (N l q : ℕ) (rows : List (ℕ × ℕ)) : ℕ → Bool :=
  rows.foldr (fun jd prev C =>
    (if jd.1 ≤ 3 then capMod N l jd.2 jd.1 (Nat.land C 255)
      else capMod (both N l q) (Nat.mul 2 l) jd.2 jd.1 (Nat.land C 255)) &&
    prev (Nat.shiftRight C 8)) (fun _ => true)

def priceOK (K w C budget : ℕ) : Bool :=
  Nat.ble (charges w (lowEntries K) C) budget

def checkLow (K q C N l : ℕ) : Bool :=
  readCaps N l q (lowEntries K) C

private lemma lowEntries_iff {K j d : ℕ} :
    (j,d) ∈ lowEntries K ↔ 2 ≤ j ∧ j ≤ K ∧ d ∈ tPrimes j := by
  unfold lowEntries
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hd⟩
    obtain ⟨r, hr, h⟩ := List.mem_map.mp hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have := List.mem_range.mp hi
    exact ⟨by omega, by omega, hr⟩
  · rintro ⟨hj, hjK, hd⟩
    refine ⟨j-2, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hj]
    exact List.mem_map_of_mem hd

private lemma small_translate {j d : ℕ} (hj : 2 ≤ j) (hj' : j ≤ 3)
    (hd : d ∈ tPrimes j) : decode d ∣ decode 1806 := by
  have h : d = 7 ∨ d = 11 ∨ d = 13 := by
    rcases (by omega : j = 2 ∨ j = 3) with rfl|rfl
    · rw [show tPrimes 2 = [7] by decide +kernel] at hd
      exact Or.inl (List.mem_singleton.mp hd)
    · rw [show tPrimes 3 = [11,13] by decide +kernel] at hd
      exact Or.inr (by simpa using hd)
  rcases h with rfl|rfl|rfl
  · refine ⟨decode 258, ?_⟩
    rw [← PosSplit.TCert.decode_clmul _ _ 4 (by decide)]
    rfl
  · refine ⟨decode 202, ?_⟩
    rw [← PosSplit.TCert.decode_clmul _ _ 4 (by decide)]
    rfl
  · refine ⟨decode 166, ?_⟩
    rw [← PosSplit.TCert.decode_clmul _ _ 4 (by decide)]
    rfl

private theorem charge_bound (w C : ℕ) (rows : List (ℕ × ℕ))
    (hrows : ∀ j d, (j,d) ∈ rows → 2 ≤ j ∧ d ∈ tPrimes j) :
    ∃ (T : Finset R) (loss : R → ℕ), (∑ P ∈ T, loss P) ≤ charges w rows C ∧
      (∀ P, loss P ≠ 0 → P ∈ T) ∧
      ∀ {N l : ℕ}, readCaps N l 1806 rows C = true →
        (∀ i < l, lane N i < 2^23) → N < 2^(24*l) →
        ∀ j d, (j,d) ∈ rows → ∀ B : R,
        24 * ((range l).filter (fun i => decode (lane N i) % decode d = B ∨
          (decode (lane N i) + decode 1806) % decode d = B)).card ≤ w*j + loss (decode d) := by
  induction rows generalizing C with
  | nil => exact ⟨∅, fun _ => 0, by simp [charges], by simp, by simp⟩
  | cons jd rows ih =>
    obtain ⟨j,d⟩ := jd
    obtain ⟨hj, hd⟩ := hrows j d (List.mem_cons_self ..)
    obtain ⟨T,loss,hs,ht,hb⟩ := ih (C >>> 8)
      (fun r u hu => hrows r u (List.mem_cons_of_mem _ hu))
    let v := 24 * (C &&& 255) - w*j
    refine ⟨insert (decode d) T, fun P => loss P + if P = decode d then v else 0, ?_, ?_, ?_⟩
    · have hsum : ∑ P ∈ insert (decode d) T, loss P = ∑ P ∈ T, loss P := by
        refine (sum_subset (subset_insert _ _) fun P _ hp => ?_).symm
        exact of_not_not fun he => hp (ht _ he)
      rw [sum_add_distrib, hsum, sum_ite_eq', ite_eq_left (mem_insert_self ..)]
      change _ ≤ v + charges w rows (C >>> 8)
      omega
    · intro P hP
      by_cases h : P = decode d
      · exact mem_insert.mpr (Or.inl h)
      · simp only [ite_eq_right h, add_zero] at hP
        exact mem_insert_of_mem (ht _ hP)
    · intro N l h hv hN r a ha B
      change ((if j ≤ 3 then capMod N l d j (C &&& 255)
        else capMod (both N l 1806) (2*l) d j (C &&& 255)) &&
        readCaps N l 1806 rows (C >>> 8)) = true at h
      obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp ha with hr | hr
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr.symm
        have hJ := (TCert.descriptor hd).1.2
        obtain ⟨hlo,hhi⟩ := (PosSplit.TCert.row_data (by omega : 1 ≤ j) hJ).1 d hd
        have hcap : ((range l).filter (fun i => decode (lane N i) % decode d = B ∨
            (decode (lane N i) + decode 1806) % decode d = B)).card ≤ (C &&& 255) := by
          split at hx
          · exact capMod_dvd hx hv hN (small_translate hj (by assumption) hd) hlo hhi hJ B
          · exact capMod_both hx hv hN (by decide) hlo hhi hJ B
        simp only [ite_true]
        unfold v
        omega
      · exact (hb hy hv hN r a hr B).trans
          (Nat.add_le_add_left (Nat.le_add_right _ _) _)

theorem priceOK_sound {K w C budget : ℕ} (h : priceOK K w C budget = true) (hK : K ≤ 15) :
    ∃ (T : Finset R) (loss : R → ℕ), (∑ P ∈ T, loss P) ≤ budget ∧
      (∀ P, loss P ≠ 0 → P ∈ T) ∧
      ∀ {q N l : ℕ}, q = 1806 → checkLow K q C N l = true →
        (∀ i < l, lane N i < 2^23) → N < 2^(24*l) →
        ∀ {P : R}, Irreducible P → 2 ≤ P.natDegree → P.natDegree ≤ K → ∀ B : R,
          24 * ((range l).filter (fun i => decode (lane N i) % P = B ∨
            (decode (lane N i) + decode q) % P = B)).card ≤ w*P.natDegree + loss P := by
  have hd (j d : ℕ) (he : (j,d) ∈ lowEntries K) : 2 ≤ j ∧ d ∈ tPrimes j :=
    ⟨(lowEntries_iff.mp he).1, (lowEntries_iff.mp he).2.2⟩
  obtain ⟨T,loss,hs,ht,hb⟩ := charge_bound w C _ hd
  refine ⟨T,loss,hs.trans (Nat.le_of_ble_eq_true h),ht,?_⟩
  rintro q N l rfl hx hv hN P hP hj hJ B
  obtain ⟨d, hmem, he⟩ := mem_tPrimes (by omega : 1 ≤ P.natDegree) (by omega) hP rfl
  have ha := hb hx hv hN _ d (lowEntries_iff.mpr ⟨hj,hJ,hmem⟩) B
  rwa [he] at ha

end PosSplit.Pack

/-! Integer certificate format. Each row stores a base point and the
representatives of pairs in 24-bit slots. The byte table C is shared by
the four rows. -/

namespace PosSplit.Middle
open BitPoly Pack

structure Row where
  a : ℕ
  l : ℕ
  data : ℕ

structure Sheet where
  k : ℕ
  K : ℕ
  w : ℕ
  C : ℕ
  budget : ℕ
  v : ℕ
  r₀ : Row
  r₁ : Row
  r₂ : Row
  r₃ : Row

def Shift (n : ℕ) : ℕ := makeTFast n 1806

def verifyRow (n t e : ℕ) (p : Bool) (s : Sheet) (r : Row) : Bool :=
  pCheck n r.a (Shift n) t e p &&
  lanesOK r.data r.l 1806 s.k p &&
  pairPrime n r.a (Shift n) r.data r.l &&
  checkLow s.K 1806 s.C r.data r.l

def separated (n : ℕ) (s : Sheet) : Bool :=
  let a := s.v
  let b := 2*a
  let c := a ^^^ b
  sepPair n s.r₀.a s.r₁.a a true &&
  sepPair n s.r₀.a s.r₂.a b true &&
  sepPair n s.r₀.a s.r₃.a c true &&
  sepPair n s.r₁.a s.r₂.a c true &&
  sepPair n s.r₁.a s.r₃.a b true &&
  sepPair n s.r₂.a s.r₃.a a true

def verifySheet (n : ℕ) (p : Bool) (s : Sheet) : Bool :=
  20 ≤ n && 1 ≤ s.K && s.K ≤ 15 &&
  s.k + (if p then 1 else 0) ≤ n/2 &&
  24 * 2^(s.k - (s.K+1)) ≤ s.w*(s.K+1) &&
  4*(24 + s.w*(n/2)) + s.budget < 24*(s.r₀.l+s.r₁.l+s.r₂.l+s.r₃.l) &&
  separated n s &&
  priceOK s.K s.w s.C s.budget

def Verified (n t e : ℕ) (p : Bool) : Prop :=
  ∃ s : Sheet, verifySheet n p s = true ∧
    verifyRow n t e p s s.r₀ = true ∧ verifyRow n t e p s s.r₁ = true ∧
    verifyRow n t e p s s.r₂ = true ∧ verifyRow n t e p s s.r₃ = true

def Covered (n : ℕ) : Prop :=
  ∀ t e : ℕ, t ≤ 1 → e ≤ 1 → ∀ p : Bool, Verified n t e p

end PosSplit.Middle
