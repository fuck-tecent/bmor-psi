import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part000DivisorBounds
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part012SourceFields

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.CubicChart
section

/-!
# Facts about a cubic chart

From just the equation and pole conditions:

* upgrade to cubic data (including generation, the involution, and lifting of affine points);
* affine coordinates separate points;
* no function has a single simple pole at the origin.

Thus one can work with the affine equation and a single place at infinity.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

namespace CubicChart

open scoped IntermediateField
variable [DivisorTheory] [IsCurve F] {O P Q : Place F} (s : CubicChart O)

lemma leading_x : Leading O 2 s.x := .of_poles s.poles_x (by decide)

lemma leading_y : Leading O 3 s.y := .of_poles s.poles_y (by decide)

private lemma gen : K⟮s.x, s.y⟯ = ⊤ := by
  apply generates_of_coprime
  rw [s.leading_x.rank (by decide), s.leading_y.rank (by decide)]
  decide

private lemma fix_pair (σ : F ≃ₐ[K] F) (x : σ s.x = s.x) (y : σ s.y = s.y) :
    ∀ z, σ z = z :=
  fixed_of_adjoin s.gen σ (by simpa using And.intro x y)

private def swap : F ≃ₐ[K] F :=
  (exists_nontrivial_aut s.x (s.leading_x.rank (by decide))).choose

private lemma swap_x : s.swap s.x = s.x :=
  (exists_nontrivial_aut s.x (s.leading_x.rank (by decide))).choose_spec.1

private lemma swap_ne : ¬ ∀ z, s.swap z = z :=
  (exists_nontrivial_aut s.x (s.leading_x.rank (by decide))).choose_spec.2

private lemma swap_y : s.swap s.y = -s.y := by
  have e : (s.swap s.y)^2 = s.y^2 := by
    rw [← map_pow, s.equation]
    simp [s.swap_x]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left
    (fun h => s.swap_ne (s.fix_pair _ s.swap_x h))

private lemma invol : Function.Involutive s.swap :=
  s.fix_pair (s.swap.trans s.swap)
    (by rw [AlgEquiv.trans_apply, swap_x, swap_x])
    (by rw [AlgEquiv.trans_apply, swap_y, map_neg, swap_y, neg_neg])

private abbrev opp : Place F ≃ Place F := placeEquiv s.swap

private lemma opp_O : s.opp O = O := by
  apply s.leading_x.unique_pole
  unfold opp
  rw [placeEquiv_ord, swap_x, s.leading_x.ord]
  decide

private lemma opp_aff (p : P ≠ O) : s.opp P ≠ O :=
  fun e => p (s.opp.injective (e.trans s.opp_O.symm))

private lemma res_opp_x : (s.opp P).res s.x = P.res s.x := by
  rw [opp, placeEquiv_res, swap_x]

private lemma res_opp_y : (s.opp P).res s.y = -P.res s.y := by
  rw [opp, placeEquiv_res, swap_y, P.res_neg]

lemma res_equation (p : P ≠ O) :
    (P.res s.y)^2 = (P.res s.x)^3 + s.a * P.res s.x + s.b := by
  have hx := s.leading_x.reg p
  have hx3 := P.reg_pow hx 3
  have ha := P.reg_algebraMap s.a
  have hax := P.reg_mul ha hx
  rw [← P.res_pow, s.equation, P.res_add (P.reg_add hx3 hax) (P.reg_algebraMap _),
    P.res_add hx3 hax, P.res_pow, P.res_mul ha hx, P.res_algebraMap, P.res_algebraMap]

lemma exists_res (u v : K) (h : v^2 = u^3 + s.a*u + s.b) :
    ∃ P : Place F, P ≠ O ∧ P.res s.x = u ∧ P.res s.y = v := by
  obtain ⟨P, p, rfl⟩ := s.leading_x.exists_res (by decide) u
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (s.res_equation p).symm) with rfl | rfl
  · exact ⟨P, p, rfl, rfl⟩
  · exact ⟨_, s.opp_aff p, s.res_opp_x, s.res_opp_y⟩

lemma simple_root (p : P ≠ O) (hy : P.res s.y = 0) :
    3*(P.res s.x)^2 + s.a ≠ 0 := by
  intro e
  apply s.smooth
  have eq := s.res_equation p
  rw [hy] at eq
  have a : s.a = -3*(P.res s.x)^2 := by linear_combination e
  rw [a] at eq
  have b : s.b = 2*(P.res s.x)^3 := by linear_combination -eq
  rw [a, b]
  ring

private lemma ram_order (p : P ≠ O) (hy : P.res s.y = 0) :
    P.ord (s.x - (algebraMap K F) (P.res s.x)) = 2 * P.ord s.y := by
  let u := P.res s.x
  have root : 0 = u^3 + s.a*u + s.b := by
    simpa [hy] using s.res_equation p
  let f := s.x^2 + (algebraMap K F) u * s.x + (algebraMap K F) (u^2 + s.a)
  have factor : s.y^2 = (s.x - (algebraMap K F) u)*f := by
    have r := congrArg (algebraMap K F) root
    unfold f
    rw [s.equation]
    simp only [map_zero, map_add, map_pow, map_mul] at r ⊢
    linear_combination -r
  have hx := s.leading_x.reg p
  have hx2 := P.reg_pow hx 2
  have hu := P.reg_algebraMap u
  have hux := P.reg_mul hu hx
  have val : P.res f = 3*(P.res s.x)^2 + s.a := by
    unfold f
    rw [P.res_add (P.reg_add hx2 hux) (P.reg_algebraMap _), P.res_add hx2 hux,
      P.res_pow, P.res_mul hu hx, P.res_algebraMap, P.res_algebraMap]
    unfold u
    ring
  obtain ⟨f0, of0⟩ := P.res_ne_zero_iff.mp (val.symm ▸ s.simple_root p hy : P.res f ≠ 0)
  have ord := congrArg P.ord factor
  rw [P.ord_pow, P.ord_mul (s.leading_x.shift u (by decide)).ne f0, of0, add_zero] at ord
  exact ord.symm

private lemma ram_lower (p : P ≠ O) (hy : P.res s.y = 0) :
    2 ≤ P.ord (s.x - (algebraMap K F) (P.res s.x)) := by
  have pos := s.leading_x.pos_of_res (by decide) p rfl
  have eq := s.ram_order p hy
  omega

private lemma opp_fixed (p : P ≠ O) (hy : P.res s.y = 0) :
    s.opp P = P ∧ P.ord s.y = 1 := by
  have t := s.leading_x.shift (P.res s.x) (by decide)
  have sat := t.exhaust (by decide) (s.ram_lower p hy)
  constructor
  · exact sat.unique_pole (by
      rw [Place.ord_inv, neg_neg_iff_pos]
      exact s.leading_x.pos_of_res (by decide) (s.opp_aff p) s.res_opp_x)
  · have ord := sat.ord
    rw [P.ord_inv, s.ram_order p hy] at ord
    omega

private lemma y_zero (hy : (s.opp P).res s.y = P.res s.y) : P.res s.y = 0 := by
  rw [s.res_opp_y] at hy
  linear_combination -hy/2

open Finsupp (single)

private lemma zeros (p : P ≠ O) :
    poles (s.x - (algebraMap K F) (P.res s.x))⁻¹ = single P 1 + single (s.opp P) 1 := by
  classical
  symm
  apply eq_of_le_of_deg_eq
  · intro R
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, poles_apply,
      Place.ord_inv, neg_neg]
    split_ifs with h1 h2 h2
    · subst R
      exact (s.ram_lower p (s.y_zero (by rw [h2]))).trans (le_max_left _ _)
    · subst R
      have := s.leading_x.pos_of_res (by decide) p rfl
      omega
    · subst R
      have := s.leading_x.pos_of_res (by decide) (s.opp_aff p) s.res_opp_x
      omega
    · rw [add_zero]
      exact le_max_right _ _
  · rw [map_add, deg_single, deg_single, deg_poles, fdeg_inv,
      (s.leading_x.shift _ (by decide)).degree]
    decide

lemma res_injective (p : P ≠ O) (q : Q ≠ O)
    (x : P.res s.x = Q.res s.x) (y : P.res s.y = Q.res s.y) : P = Q := by
  by_cases ne : P = Q
  · exact ne
  by_cases e : P = s.opp Q
  · subst P
    exact (s.opp_fixed q (s.y_zero y)).1
  have val : 0 < poles (s.x - (algebraMap K F) (Q.res s.x))⁻¹ P := by
    rw [poles_apply_pos, Place.ord_inv, neg_neg_iff_pos]
    exact s.leading_x.pos_of_res (by decide) p x
  rw [s.zeros q, Finsupp.add_apply, Finsupp.single_eq_of_ne ne,
    Finsupp.single_eq_of_ne e, add_zero] at val
  exact absurd val (lt_irrefl _)

/-- Upgrade to full data as needed for the necessity proof. -/
def upgrade : CubicData O where
  toCubicChart := s
  generate := s.gen
  lift := s.exists_res
  σ := s.swap
  σx := s.swap_x
  σy := s.swap_y
  σ_involutive := s.invol
  div_x P Q p e := by
    rw [show Q = s.opp P from Place.ext e, ← s.zeros p, poles_inv, poles_sub_C,
      s.poles_x, add_sub_cancel_left]

include s in
/-- There is no function with a single simple pole at O.

If t were such, all zeros of y (which are simple) would also be zeros of
σ(t)−t, yet the latter has at worst a simple pole at O rather than triple.
-/
lemma no_simple {t : F} : ¬ Leading O 1 t := by
  intro ht
  have gen : K⟮t⟯ = ⊤ :=
    (fdeg_eq_one_iff (ht.nonconstant (by decide))).mp ht.degree
  have sf : Below O 1 (s.swap t) := by
    refine ⟨?_, fun p => ht.reg (s.opp_aff p)⟩
    change _ ≤ (s.opp O).ord t
    rw [s.opp_O, ht.ord]
  have sub := sf.sub ht.toBelow
  have ne : s.swap t - t ≠ 0 :=
    sub_ne_zero.mpr fun e => s.swap_ne (fixed_of_adjoin gen s.swap (by simpa))
  have lt : O.ord s.y < O.ord (s.swap t - t) := by
    rw [s.leading_y.ord]
    exact lt_of_lt_of_le (by decide) sub.bound
  have le : divs s.y ≤ divs (s.swap t - t) := by
    intro P
    rw [divs_apply, divs_apply]
    by_cases p : P = O
    · rw [p]; exact lt.le
    by_cases y : P.res s.y = 0
    · obtain ⟨e, ord⟩ := s.opp_fixed p y
      have z : P.res (s.swap t - t) = 0 := by
        rw [P.res_sub (sf.reg p) (ht.reg p), sub_eq_zero, ← placeEquiv_res]
        change (s.opp P).res _ = _
        rw [e]
      rw [P.res_eq_zero_iff (sub.reg p), P.van_iff ne] at z
      omega
    · rw [(P.res_ne_zero_iff.mp y).2]
      exact sub.reg p
  have eq := eq_of_le_of_deg_eq le (by simp)
  rw [← divs_apply, eq, divs_apply] at lt
  exact lt_irrefl _ lt

end CubicChart

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.CubicEquation
section

/-!
# Obtaining the short cubic equation

Starting with functions x, y with a double and triple pole at O (and no others),
cancel leading poles in y²−x³ by successive changes of coordinates, using that
the only functions with poles at most O are the constants. We also check smoothness,
since in the singular case we'd get a function with a single simple pole.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

variable {O : Place F} {x y : F}

section
variable [PlaceTheory] [IsCurve F]

private theorem reduce6 (hx : Leading O 2 x) (hy : Leading O 3 y) :
    ∃ x', Leading O 2 x' ∧ Below O 5 (y^2 - x'^3) := by
  obtain ⟨c, hc, h⟩ := Leading.cancel (n := 5) (hy.pow 2) (hx.pow 3)
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 3 by decide)
  refine ⟨(algebraMap K F) t * x, hx.cmul (fun e => hc (by rw [e]; norm_num)), ?_⟩
  rwa [mul_pow, ← map_pow]

private theorem reduce5 (hx : Leading O 2 x) (hy : Leading O 3 y)
    (h : Below O 5 (y^2 - x^3)) :
    ∃ y', Leading O 3 y' ∧ Below O 4 (y'^2 - x^3) := by
  obtain ⟨c, hc⟩ := h.cancel (hx.mul hy)
  obtain ⟨t, rfl⟩ : ∃ t, c = 2*t := ⟨c/2, by field_simp⟩
  refine ⟨y - (algebraMap K F) t * x, hy.sub (hx.toBelow.cmul t) (by decide), ?_⟩
  rw [show (y - (algebraMap K F) t * x)^2 - x^3 =
    (y^2 - x^3 - (algebraMap K F) (2*t) * (x*y)) + (algebraMap K F) (t^2) * x^2 by simp [map_ofNat]; ring]
  exact hc.add ((hx.pow 2).toBelow.cmul _)

private theorem reduce4 (hx : Leading O 2 x) (h : Below O 4 (y^2 - x^3)) :
    ∃ x', Leading O 2 x' ∧ Below O 3 (y^2 - x'^3) := by
  obtain ⟨c, hc⟩ := h.cancel (hx.pow 2)
  obtain ⟨t, rfl⟩ : ∃ t, c = -3*t := ⟨-(c/3), by field_simp⟩
  refine ⟨x - (algebraMap K F) t, hx.shift t (by decide), ?_⟩
  rw [show y^2 - (x - (algebraMap K F) t)^3 =
    (y^2 - x^3 - (algebraMap K F) (-3*t) * x^2) - (algebraMap K F) (3*t^2)*x + (algebraMap K F) (t^3) by simp [map_ofNat]; ring]
  exact (hc.sub ((hx.toBelow.cmul _).mono (by decide))).add (.const _)

private theorem reduce3 (hy : Leading O 3 y) (h : Below O 3 (y^2 - x^3)) :
    ∃ y', Leading O 3 y' ∧ Below O 2 (y'^2 - x^3) := by
  obtain ⟨c, hc⟩ := h.cancel hy
  obtain ⟨t, rfl⟩ : ∃ t, c = 2*t := ⟨c/2, by field_simp⟩
  refine ⟨y - (algebraMap K F) t, hy.shift t (by decide), ?_⟩
  rw [show (y - (algebraMap K F) t)^2 - x^3 =
    (y^2 - x^3 - (algebraMap K F) (2*t) * y) + (algebraMap K F) (t^2) by simp [map_ofNat]; ring]
  exact hc.add (.const _)

end

private theorem of_singular {a b : K} (h : 4*a^3 + 27*b^2 = 0) :
    ∃ r, a = -3*r^2 ∧ b = 2*r^3 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-a/3) (show 0 < 2 by decide)
  obtain rfl : a = -3*r^2 := by rw [hr]; field_simp
  have e : b^2 = (2*r^3)^2 := by linear_combination h/27
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp e) with eq | eq
  · exact ⟨r, rfl, eq⟩
  · exact ⟨-r, by ring, by rw [eq]; ring⟩

private theorem simple_of_sq {t : F} (h : Leading O 2 (t^2)) : Leading O 1 t := by
  refine .of_pos ?_ ?_ (by decide)
  · have := h.ord
    rw [O.ord_pow] at this
    norm_num at this
    omega
  · intro P ne
    have := h.reg ne
    rw [Place.Reg, P.ord_pow] at this
    norm_num at this
    unfold Place.Reg
    omega

private theorem smooth (hx : Leading O 2 x) {a b : K}
    (e : y^2 = x^3 + (algebraMap K F) a * x + (algebraMap K F) b)
    (h1 : ∀ t, Below O 1 t → ∃ c, t = (algebraMap K F) c) :
    4*a^3 + 27*b^2 ≠ 0 := by
  intro h
  obtain ⟨r, rfl, rfl⟩ := of_singular h
  let t := y / (x - (algebraMap K F) r)
  have eq : t^2 = x - (algebraMap K F) (-2*r) := by
    rw [show t = _/_ by rfl, div_pow, e]
    apply (div_eq_iff (pow_ne_zero _ (hx.shift r (by decide)).ne)).mpr
    simp [map_ofNat]
    ring
  have ht : Leading O 1 t := simple_of_sq (by rw [eq]; exact hx.shift _ (by decide))
  obtain ⟨c, hc⟩ := h1 t ht.toBelow
  exact ht.nonconstant (by decide) ⟨c, hc.symm⟩

/-- Construct short Weierstrass coordinates by leading-term cancellation. -/
theorem exists_equation [PlaceTheory] [IsCurve F]
    (h1 : ∀ t, Below O 1 t → ∃ c, t = (algebraMap K F) c)
    (h2 : ∃ x, Leading O 2 x) (h3 : ∃ y, Leading O 3 y) :
    ∃ x y a b, Leading O 2 x ∧ Leading O 3 y ∧
      y^2 = x^3 + (algebraMap K F) a * x + (algebraMap K F) b ∧ 4*a^3 + 27*b^2 ≠ 0 := by
  obtain ⟨x, hx⟩ := h2
  obtain ⟨y, hy⟩ := h3
  obtain ⟨x, hx, h⟩ := reduce6 hx hy
  obtain ⟨y, hy, h⟩ := reduce5 hx hy h
  obtain ⟨x, hx, h⟩ := reduce4 hx h
  obtain ⟨y, hy, h⟩ := reduce3 hy h
  obtain ⟨a, ha⟩ := h.cancel hx
  obtain ⟨b, hb⟩ := h1 _ ha
  have e : y^2 = x^3 + (algebraMap K F) a * x + (algebraMap K F) b := by rw [← hb]; ring
  exact ⟨x, y, a, b, hx, hy, e, smooth hx e h1⟩

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Classification
section

/-!
# Classification in genus zero and one

Use weak RR and the pole filtration to characterize genus via possible
pole orders at a point. In genus zero we just need a function with a
simple pole. In genus one, this gives functions with double and triple
poles; we invoke `exists_equation` for the construction of a cubic chart.
Also prove the converses: such coordinates determine the genus.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

variable [RiemannRochBounds] [IsCurve F] {O : Place F}

open Finsupp (single)

private theorem lead_iff (n : ℕ) :
    (∃ x, Leading O (n+1) x) ↔
      ell (single O (n:ℤ)) < ell (single O (↑(n+1 : ℕ) : ℤ)) := by
  have eq : single O (n:ℤ) = single O (↑(n+1 : ℕ) : ℤ) - single O 1 := by
    rw [Nat.cast_add, Nat.cast_one, Finsupp.single_add, add_sub_cancel_right]
  rw [eq, ell_jump_iff, Finsupp.single_eq_same]
  exact exists_congr fun x => ⟨fun h => ⟨below_iff.mp h.toBelow, h.ne, h.ord⟩,
    fun ⟨b, ne, ord⟩ => ⟨below_iff.mpr b, ne, ord⟩⟩

private theorem genus_le (g : ℕ) (h : ∀ n ≥ g, ∃ x, Leading O (n+1) x) : genus F ≤ g := by
  have low (n : ℕ) (hn : g ≤ n) : n + 1 ≤ ell (single O (n:ℤ)) + g := by
    induction n, hn using Nat.le_induction with
    | base =>
      have pos : 0 < ell (single O (g:ℤ)) :=
        ell_pos_iff.mpr ⟨1, one_mem_space.mpr
          (Finsupp.single_nonneg.mpr (Int.natCast_nonneg _)), one_ne_zero⟩
      omega
    | succ n hn ih =>
      have := (lead_iff n).mp (h n hn)
      omega
  obtain ⟨m, hm⟩ := rr_high F
  specialize hm (single O (↑(g + m.toNat) : ℤ)) (by rw [deg_single]; omega)
  rw [deg_single] at hm
  have := low (g + m.toNat) (Nat.le_add_right ..)
  omega

theorem Leading.genus_zero {x : F} (h : Leading O 1 x) : genus F = 0 := by
  refine Nat.eq_zero_of_le_zero (genus_le (O := O) 0 ?_)
  exact fun n _ => ⟨x^(n+1), by simpa using h.pow (n+1)⟩

theorem exists_line (hg : genus F = 0) (O : Place F) : ∃ x, Leading O 1 x := by
  rw [lead_iff]
  have := ell_genus_zero (D := single O 1) hg (by simp)
  simp at this ⊢
  omega

theorem CubicChart.leading_term (s : CubicChart O) {n : ℕ} (hn : n ≠ 1) :
    Leading O n (term 1 n s.x s.y) := by
  rw [term, ite_eq_right (by decide : (1:ℕ) ≠ 0)]
  split
  · simpa only [show n/2*2 = n by omega] using s.leading_x.pow (n/2)
  · simpa only [show (n-3)/2*2 + 3 = n by omega] using
      (s.leading_x.pow ((n-3)/2)).mul s.leading_y

theorem CubicChart.genus_one (s : CubicChart O) : genus F = 1 := by
  have le : genus F ≤ 1 := genus_le (O := O) 1 fun n hn => ⟨_, s.leading_term (by omega)⟩
  by_contra ne
  obtain ⟨x, hx⟩ := exists_line (by omega) O
  exact s.no_simple hx

private theorem no_simple_of_genus_one (hg : genus F = 1) : ¬ ∃ x, Leading O 1 x := by
  rintro ⟨x, hx⟩
  have := hx.genus_zero; omega

private theorem lead_of_genus_one (hg : genus F = 1) (n : ℕ) (hn : 0 < n) :
    ∃ x, Leading O (n+1) x := by
  have one : ell (single O 1) ≤ 1 := by
    have := no_simple_of_genus_one (O := O) hg
    rw [lead_iff] at this
    simpa using this
  have up := deficiency_mono (show single O 1 ≤ single O (n:ℤ) from
    (single_le_divisor (Finsupp.single_nonneg.mpr (Int.natCast_nonneg _))).mpr
      (by rw [Finsupp.single_eq_same]; omega))
  have lo := rr_lower (single O (↑(n+1 : ℕ) : ℤ))
  simp only [deg_single] at up lo
  rw [lead_iff]
  omega

theorem exists_chart (hg : genus F = 1) (O : Place F) : Nonempty (CubicChart O) := by
  have h1 : ∀ t, Below O 1 t → ∃ c, t = (algebraMap K F) c := by
    intro t ht
    have drop := ht.drop (fun e => no_simple_of_genus_one hg ⟨t, e⟩)
    obtain ⟨c, rfl⟩ := constant_of_reg drop.reg_all
    exact ⟨c, rfl⟩
  obtain ⟨x, y, a, b, hx, hy, eq, sm⟩ := exists_equation h1
    (lead_of_genus_one hg 1 (by decide)) (lead_of_genus_one hg 2 (by decide))
  exact ⟨⟨a, b, sm, x, y, eq, hx.poles_eq, hy.poles_eq⟩⟩

/-- Provide the low-genus classification interface. -/
theorem classification : Classification where
  line h O := by
    obtain ⟨x, hx⟩ := exists_line h O
    exact ⟨x, hx.poles_eq⟩
  cubic h O := by
    obtain ⟨s⟩ := exists_chart h O
    exact ⟨s.upgrade⟩

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

end
end
