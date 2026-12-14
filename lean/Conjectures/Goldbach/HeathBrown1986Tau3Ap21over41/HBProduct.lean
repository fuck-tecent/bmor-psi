import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauBuckets
import Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41.HBMass
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.ReciprocalBase

/-!
Uniform control of weighted product fibers in the second auxiliary
estimate of D. R. Heath-Brown, *The divisor function d₃(n) in arithmetic
progressions*, Acta Arith. 47 (1986), pp. 45–47, (6.1)–(6.5).
https://matwbn.icm.edu.pl/ksiazki/aa/aa47/aa4713.pdf

For a signed frequency of length s and a positive factor y we group
directly by the sign and the integer quotient of s y by q. On a fixed
product fiber these two data determine the positive integer s y. Each
choice of a divisor y then recovers the original signed frequency.
-/

noncomputable section

open Finset
namespace Dwork.Tau
open Recip
namespace HBProduct

variable {q v V X : ℕ} [NeZero q] {r : ZMod q} {x y : ZMod q × ℕ}

def terms (v V : ℕ) (r : ZMod q) : Finset (ZMod q × ℕ) :=
  (((univ : Finset (ZMod q)).erase 0) ×ˢ units q v V).filter
    (fun x => x.1 * (x.2 : ZMod q) = r)

def mag (x : ZMod q × ℕ) : ℕ := CRT.length x.1 * x.2

def tag (x : ZMod q × ℕ) : Bool × ℕ := ((CRT.label x.1).2, mag x / q)

lemma data (h : x ∈ terms v V r) :
    x.1 ≠ 0 ∧ 0 < x.2 ∧ x.2 ≤ V ∧ x.1 * (x.2 : ZMod q) = r := by
  obtain ⟨h₁,he⟩ := mem_filter.mp h
  obtain ⟨ht,hu⟩ := mem_product.mp h₁
  obtain ⟨⟨hx,hy⟩,_⟩ := mem_units.mp hu
  exact ⟨(mem_erase.mp ht).1,Nat.zero_lt_of_lt hx,hy,he⟩

lemma mag_pos (h : x ∈ terms v V r) : 0 < mag x :=
  Nat.mul_pos (CRT.length_pos (data h).1) (data h).2.1

lemma mag_lt (h : x ∈ terms v V r) : mag x < q * V := by
  have hlt : CRT.length x.1 < q := (min_le_left _ _).trans_lt x.1.val_lt
  exact (Nat.mul_lt_mul_of_pos_right hlt (data h).2.1).trans_le
    (Nat.mul_le_mul_left _ (data h).2.2.1)

lemma tag_mem (h : x ∈ terms v V r) : tag x ∈ (univ : Finset Bool) ×ˢ range V := by
  refine mem_product.mpr ⟨mem_univ _, mem_range.mpr ?_⟩
  exact (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr ((mag_lt h).trans_eq (mul_comm q V))

lemma residue (h : x ∈ terms v V r) :
    CRT.sign q (tag x).1 * (mag x : ZMod q) = r := by
  change CRT.sign q (CRT.label x.1).2 * (↑(CRT.length x.1 * x.2) : ZMod q) = r
  rw [Nat.cast_mul, ← mul_assoc, CRT.reconstruct]
  exact (data h).2.2.2

lemma mag_eq (hx : x ∈ terms v V r) (hy : y ∈ terms v V r) (he : tag x = tag y) :
    mag x = mag y := by
  have hm : (mag x : ZMod q) = (mag y : ZMod q) := by
    apply (CRT.sign_unit q (tag x).1).mul_left_cancel
    rw [residue hx,he,residue hy]
  have hmod : mag x % q = mag y % q := (ZMod.natCast_eq_natCast_iff _ _ _).mp hm
  have hd : mag x / q = mag y / q := congrArg Prod.snd he
  exact (Nat.mod_add_div _ q).symm.trans (by rw [hmod,hd,Nat.mod_add_div])

lemma eq_of_snd (hx : x ∈ terms v V r) (hy : y ∈ terms v V r)
    (he : tag x = tag y) (hs : x.2 = y.2) : x = y := by
  have hm := mag_eq hx hy he
  unfold mag at hm
  rw [hs] at hm
  have hl := Nat.eq_of_mul_eq_mul_right (data hy).2.1 hm
  have hsign : (CRT.label x.1).2 = (CRT.label y.1).2 := congrArg Prod.fst he
  refine Prod.ext ?_ hs
  exact (CRT.reconstruct x.1).symm.trans (by rw [hl,hsign,CRT.reconstruct])

lemma card_fiber (hq : q ≤ X) (hv : V ≤ X) (i : Bool × ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ X ^ 2 ∧
      ((terms v V r).filter (fun x => tag x = i)).card ≤ m.divisors.card := by
  let T := (terms v V r).filter (fun x => tag x = i)
  rcases T.eq_empty_or_nonempty with e | ⟨x,hx⟩
  · refine ⟨1,le_rfl,one_le_pow₀ ((NeZero.one_le : 1 ≤ q).trans hq),?_⟩
    change T.card ≤ _
    rw [e,card_empty]
    exact Nat.zero_le _
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  refine ⟨mag x,mag_pos hx,(mag_lt hx).le.trans ?_,?_⟩
  · rw [sq]
    exact Nat.mul_le_mul hq hv
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro y hy
    obtain ⟨hy,he'⟩ := mem_filter.mp hy
    refine Nat.mem_divisors.mpr ⟨?_, (mag_pos hx).ne'⟩
    rw [mag_eq hx hy (he.trans he'.symm)]
    exact dvd_mul_left _ _
  intro y hy z hz e
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  exact eq_of_snd hy hz (ey.trans ez.symm) e

lemma card_fiber_le (η : ℝ) (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ X q v V : ℕ, ∀ [NeZero q], q ≤ X → V ≤ X →
      ∀ (r : ZMod q) (i : Bool × ℕ),
        (((terms v V r).filter (fun x => tag x = i)).card : ℝ) ≤ D * (X : ℝ) ^ η := by
  obtain ⟨D,hD,hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow _ (half_pos hη)
  refine ⟨D,hD,?_⟩
  intro X q v V _ hq hv r i
  obtain ⟨m,hm,hm',hc⟩ := card_fiber (r := r) (v := v) hq hv i
  refine (Nat.cast_le.mpr hc).trans ((hτ m hm).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hD)
  refine (Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hm') (half_pos hη).le).trans_eq ?_
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  push_cast
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

lemma sum_terms (w W : ℕ) (r : ZMod q) (v V : ℕ) :
    (∑ t ∈ (univ : Finset (ZMod q)).erase 0, ∑ y ∈ units q v V,
      if t * (y : ZMod q) = r then ‖coef (Ioc w W) t‖ else 0) =
      ∑ x ∈ terms v V r, ‖coef (Ioc w W) x.1‖ := by
  rw [terms, sum_filter, sum_product]

lemma sum_terms_le (w W : ℕ) {D : ℝ}
    (hD : ∀ i, (((terms v V r).filter (fun x => tag x = i)).card : ℝ) ≤ D) :
    (∑ x ∈ terms v V r, ‖coef (Ioc w W) x.1‖) ≤
      2 * D * ∑ j ∈ range V, cost V W j := by
  rw [← sum_fiberwise_of_maps_to (s := terms v V r) (g := tag)
    (t := (univ : Finset Bool) ×ˢ range V) (fun _ h => tag_mem h)]
  calc
    _ ≤ ∑ i ∈ (univ : Finset Bool) ×ˢ range V, D * cost V W i.2 := by
      refine sum_le_sum fun i _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hD i) (cost_nonneg _ _ _))
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      rw [← he]
      exact norm_coef_le_cost (data hx).2.2.1 (data hx).1
    _ = _ := by
      rw [sum_product]
      simp only [← mul_sum, sum_const, nsmul_eq_mul, card_univ, Fintype.card_bool,
        Nat.cast_ofNat, mul_assoc]
      exact mul_left_comm _ _ _

end HBProduct

open HBProduct in
theorem product_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X q v V w W : ℕ, ∀ [NeZero q],
      2 ≤ X → q ≤ X → v < V → V ≤ X → ∀ r : ZMod q,
      (∑ t ∈ (univ : Finset (ZMod q)).erase 0, ∑ y ∈ units q v V,
        if t * (y : ZMod q) = r then ‖coef (Ioc w W) t‖ else 0) ≤
        C * (X : ℝ) ^ η * ((W : ℝ) + V) := by
  obtain ⟨D,hD,hτ⟩ := card_fiber_le _ (half_pos hη)
  obtain ⟨C,hC,hcost⟩ := sum_cost_le _ (half_pos hη)
  refine ⟨2 * D * C,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hD) hC,?_⟩
  intro X q v V w W _ hX hq _ hv r
  have hD0 := zero_le_one.trans hD
  rw [sum_terms]
  refine (sum_terms_le w W (hτ X q v V hq hv r)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hcost X V W hX hv) (by positivity)).trans_eq ?_
  rw [show (X : ℝ) ^ η = (X : ℝ) ^ (η / 2) * (X : ℝ) ^ (η / 2) by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < X), add_halves]]
  ring

end Dwork.Tau
