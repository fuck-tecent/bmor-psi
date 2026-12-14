import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Select
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Binary

/-! The byte encoding and the no-carry lemmas are adapted from the Binary
module of AlgfPolyPoscoeffEqualDegreeConjecture. Here we retain the first
two bits of each even coefficient of the square. -/

namespace CapelliSplit
open Polynomial PosSplit PosSplit.BitPoly Finset

def fingerprint (w : ℕ) : ℕ := let v := encode8 w; Nat.mul v v

def evenMask : ℕ := (2^2048 - 1) / 65535

def matchesSq (x y : ℕ) : Bool :=
  let z := Nat.xor x y
  let t := Nat.land (Nat.shiftRight z 1) evenMask
  Nat.beq (Nat.land t z) t

private theorem maskEven {i : ℕ} (hi : evenMask.testBit i = true) : 16 ∣ i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hl : i < 16
    · have e : evenMask % 2^16 = 1 := by decide +kernel
      have h := congrArg (fun t : ℕ => t.testBit i) e
      simp only [Nat.testBit_mod_two_pow,hl,hi,decide_true,Bool.true_and,eq_comm (a := true),Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      rw [h]; exact dvd_zero _
    have e : (evenMask ||| (evenMask >>> 16)) = evenMask := by decide +kernel
    have h := congrArg (fun t : ℕ => t.testBit (i-16)) e
    have h' : evenMask.testBit (i-16) = true := by
      simpa only [Nat.testBit_or,Nat.testBit_shiftRight, Nat.add_sub_of_le (by omega : 16 ≤ i),
        hi,Bool.or_true] using h.symm
    have := ih (i-16) (by omega) h'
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


private def integerLift (G : ℕ) : ℤ[X] := (lanes (encode8 G)).map (Nat.castRingHom ℤ)

private theorem redInteger {G : ℕ} (h : G < 2^128) : red (integerLift G) = decode G := by
  have hu : G < 2^256 := h.trans_le (by decide +kernel)
  ext i
  rw [coeff_red,integerLift,coeff_map,coeff_lanes,encode8_bit hu,coeff_decode]
  simp [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]

private theorem fingerprintBit {G : ℕ} (h : G < 2^128) (i b : ℕ) (hb : b < 8) :
    (fingerprint G).testBit (b+16*i) =
      ((integerLift G ^ 2).coeff (2*i)).natAbs.testBit b := by
  have hs := sparse_encode (n := 127) (by decide) h
  let p := lanes (encode8 G)
  have hl : ∀ j, (p*p).coeff j < 256 := coeff_product_bound (by decide) hs _
  have he : fingerprint G = (p*p).eval 256 := by rw [eval_mul]; unfold p; rw [eval_lanes hs]; rfl
  rw [he, eval_bit _ hl, show (b+16*i)/8 = 2*i by omega,show (b+16*i) % 8 = b by omega,
    integerLift, sq, ← Polynomial.map_mul,coeff_map,Nat.coe_castRingHom,Int.natAbs_natCast]

private theorem lowBit {G : ℕ} (h : G < 2^128) (i : ℕ) :
    (decode G).coeff i = if (fingerprint G).testBit (16*i) then 1 else 0 := by
  rw [← redInteger h,coeff_red,← redSquare _ i]
  have he := fingerprintBit h i 0 (by decide)
  rw [zero_add] at he
  rw [he]
  have hz (x : ℤ) : (x : F) = if x.natAbs.testBit 0 then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [pow_zero,Nat.div_one,decide_eq_true_eq]
    split
    · rename_i ho
      have hn : (x:F) ≠ 0 := by
        rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
        norm_num
        omega
      exact (binary_cases _).resolve_left hn
    · rename_i he
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      norm_num
      omega
  exact hz _

private theorem hiBit {G J : ℕ} (hg : G < 2^128) (hj : J < 2^128)
    (hc : Compatible (decode G) (decode J)) {i : ℕ}
    (h : (fingerprint G).testBit (16*i) = (fingerprint J).testBit (16*i)) :
    (fingerprint G).testBit (1+16*i) = (fingerprint J).testBit (1+16*i) := by
  have hm := hc _ _ (redInteger hg) (redInteger hj) i (by rw [lowBit hg,lowBit hj,h])
  rw [fingerprintBit hg _ _ (by decide),fingerprintBit hj _ _ (by decide)]
  unfold integerLift at hm ⊢
  simp only [sq, ← Polynomial.map_mul,coeff_map,Nat.coe_castRingHom,Int.natAbs_natCast,
    Nat.testBit_eq_decide_div_mod_eq,Int.ModEq] at hm ⊢
  simp only [pow_one,decide_eq_decide]; omega

theorem matchesSound {G J : ℕ} (hg : G < 2^128) (hj : J < 2^128)
    (hc : Compatible (decode G) (decode J)) :
    matchesSq (fingerprint G) (fingerprint J) = true := by
  unfold matchesSq
  dsimp only
  apply Nat.beq_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  let z := (fingerprint G) ^^^ (fingerprint J)
  change (((z >>> 1) &&& evenMask) &&& z).testBit i = ((z >>> 1) &&& evenMask).testBit i
  simp only [z,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_xor]
  by_cases he : evenMask.testBit i = true
  · obtain ⟨j,rfl⟩ := maskEven he
    by_cases hb : (fingerprint G).testBit (16*j) = (fingerprint J).testBit (16*j)
    · simp [hb,hiBit hg hj hc hb]
    · cases hg' : (fingerprint G).testBit (16*j) <;>
        cases hj' : (fingerprint J).testBit (16*j) <;> simp_all
  · simp [he]

end
end CapelliSplit
