import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportShort
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- ShortCombine -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Actual polynomial pairs used by the short sum, with bad multipliers removed. -/
noncomputable def shortGoodPairs (m t : ℕ) [Fintype (V3 m)]
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀] (S : Finset R3) :
    Finset (R3 × R3) :=
  ((univ : Finset (V3 m)) ×ˢ (univ \ shortBad m t B₀ S)).image
    fun z => (z.1.val,z.2.val.val)

theorem shortGoodPairs_sum (m t : ℕ) [Fintype (V3 m)]
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀] (S : Finset R3)
    (G : R3 × R3 → ℝ) :
    (∑ z ∈ shortGoodPairs m t B₀ S, G z) =
      ∑ w : V3 m, ∑ b ∈ univ \ shortBad m t B₀ S, G (w.val,b.val.val) := by
  have hi : Function.Injective (fun z : V3 m × B₀ => (z.1.val,z.2.val.val)) := by
    intro z z' he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Subtype.ext (Subtype.ext (congrArg Prod.snd he)))
  rw [shortGoodPairs, sum_image hi.injOn, sum_product]

theorem shortGoodPairs_card (m t : ℕ) [Fintype (V3 m)]
    (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀] (S : Finset R3) :
    (shortGoodPairs m t B₀ S).card ≤ 3^m * Fintype.card B₀ := by
  refine card_image_le.trans ?_
  rw [card_product, card_univ, degreeLT_card_three]
  exact Nat.mul_le_mul_left _ (card_le_univ _)

variable {m t j : ℕ} [Fintype (V3 m)] [Fintype (V3 t)]
    (χ : AddChar (V3 m) ℂ) (B₀ : Submodule (ZMod 3) (V3 (m-t))) [Fintype B₀]
    (hB : ∀ b ∈ B₀, ∀ (a : V3 t) (x : V3 m), x.val = a.val*b.val → χ x = 1)
    (f : V3 m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1)
    {S : Finset R3} (hmt : 2*t ≤ m) (htj : t ≤ j) (hjm : j ≤ m-t)
    (hc : 3^(m-2*t) ≤ Fintype.card B₀) (hS : ∀ P ∈ S, P ≠ 0 ∧ j ≤ P.natDegree)
    {Y : Type*} [Fintype Y] [DecidableEq Y] (p : R3 × R3 → Y) (F : Y → ℝ)
    (hF : ∀ (w : V3 m) (b : B₀), b ∉ shortBad m t B₀ S →
      ‖∑ a : V3 t, f (w + shortMul m t a b.val)‖ ≤ |F (p (w.val,b.val.val))|)
    (r : ℕ) (hr : 0 < r)

include hB hf hmt htj hjm hc hS hF hr

/-- The positive part after removing the bad-multiplier error is bounded
by the actual collision count and the complete moment on Y. -/
theorem shortCombine :
    let T := shortGoodPairs m t B₀ S
    (max 0 ((3:ℝ)^t * Fintype.card B₀ * ‖∑ w : V3 m, χ w*f w‖ -
      (3:ℝ)^(m+2*t-j) * S.card * Fintype.card B₀))^(2*r) ≤
      (T.card:ℝ)^(2*r-2) * (((T ×ˢ T).filter fun z => p z.1 = p z.2).card:ℝ) *
        ∑ y, |F y|^(2*r) := by
  intro T
  refine le_trans ?_ (shortHolder_collision T p F r hr)
  apply pow_le_pow_left₀ (le_max_left _ _)
  apply max_le (sum_nonneg fun _ _ => abs_nonneg _)
  apply sub_le_iff_le_add.mpr
  refine (shortTriangle_counted χ B₀ hB f hf hmt htj hjm hc hS).trans (add_le_add ?_ le_rfl)
  unfold T
  rw [shortGoodPairs_sum]
  exact sum_le_sum fun w _ => sum_le_sum fun b hb => hF w b (mem_sdiff.mp hb).2

/-- Insert collision and moment estimates and take the 2r-th root.
The explicit error from discarded multipliers remains outside the root. -/
theorem shortCombine_bound {K M : ℝ}
    (hK : (((shortGoodPairs m t B₀ S ×ˢ shortGoodPairs m t B₀ S).filter
      fun z => p z.1 = p z.2).card : ℝ) ≤ K)
    (hM : (∑ y, |F y|^(2*r)) ≤ M) :
    (3:ℝ)^t * Fintype.card B₀ * ‖∑ w : V3 m, χ w*f w‖ ≤
      (((3:ℝ)^m * Fintype.card B₀)^(2*r-2) * K * M) ^ (((2*r : ℕ) : ℝ)⁻¹) +
        (3:ℝ)^(m+2*t-j) * S.card * Fintype.card B₀ := by
  have ht := shortCombine χ B₀ hB f hf hmt htj hjm hc hS p F hF r hr
  have hn : ((shortGoodPairs m t B₀ S).card:ℝ) ≤ (3:ℝ)^m * Fintype.card B₀ := by
    exact_mod_cast shortGoodPairs_card m t B₀ S
  have hK₀ : 0 ≤ K := (Nat.cast_nonneg _).trans hK
  have hm₀ : 0 ≤ ∑ y, |F y|^(2*r) := sum_nonneg fun _ _ => by positivity
  have hM₀ := hm₀.trans hM
  apply sub_le_iff_le_add.mp
  refine le_trans (le_max_right 0 _) ?_
  apply (Real.le_rpow_inv_iff_of_pos (le_max_left _ _) (by positivity) (by positivity)).mpr
  rw [Real.rpow_natCast]
  refine ht.trans (mul_le_mul ?_ hM hm₀ (by positivity))
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hn _) hK (by positivity) (by positivity)

end Chowla02

/- ShortRatio -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {b : R3}

section Local
variable {P : R3} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
  [DecidableEq (AdjoinRoot P)]

/-- Only the multiplier must be a unit. This identity still holds if a
shifted argument vanishes and its quadratic character is zero. -/
theorem shortRatio_term (hb : AdjoinRoot.mk P b ≠ 0) (w a c : R3) :
    quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P (w + a*b + c)) =
      quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P b) *
        quadraticChar (AdjoinRoot P)
          (AdjoinRoot.mk P (w+c) / AdjoinRoot.mk P b + AdjoinRoot.mk P a) := by
  rw [← map_mul, mul_add, mul_div_cancel₀ _ hb]
  apply congrArg (quadraticChar (AdjoinRoot P))
  rw [map_add, map_add, map_mul, map_add]
  ring

theorem shortRatio_single (hb : AdjoinRoot.mk P b ≠ 0) (c : ι → R3) (w a : R3) :
    (∏ j, quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P (w + a*b + c j))) =
      quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P b) ^ Fintype.card ι *
        ∏ j, quadraticChar (AdjoinRoot P)
          (AdjoinRoot.mk P (w+c j) / AdjoinRoot.mk P b + AdjoinRoot.mk P a) := by
  simp only [shortRatio_term hb w a, prod_mul_distrib, prod_const, card_univ]

theorem shortRatio_single_real (hb : AdjoinRoot.mk P b ≠ 0) (c : ι → R3) (w a : R3) :
    (∏ j, (quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P (w + a*b + c j)) : ℝ)) =
      (quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P b) : ℝ) ^ Fintype.card ι *
        ∏ j, (quadraticChar (AdjoinRoot P)
          (AdjoinRoot.mk P (w+c j) / AdjoinRoot.mk P b + AdjoinRoot.mk P a) : ℝ) := by
  simpa only [Int.cast_prod, Int.cast_mul, Int.cast_pow] using
    congrArg (fun x : ℤ => (x : ℝ)) (shortRatio_single hb c w a)

theorem shortRatio_unit (hb : AdjoinRoot.mk P b ≠ 0) (n : ℕ) :
    |(quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P b) : ℝ) ^ n| = 1 := by
  rw [abs_pow]
  rcases quadraticChar_dichotomy hb with h | h <;> simp [h]

end Local

section Product
variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]

/-- The primes are indexed by the subtype of S, so their residue fields
can be used as the dependent family of fields in the moment estimate. -/
theorem shortRatio_prod (hb : ∀ P : S, AdjoinRoot.mk P.val b ≠ 0)
    (c : ι → R3) (w a : R3) :
    (∏ P : S, ∏ j, (quadraticChar (AdjoinRoot P.val)
      (AdjoinRoot.mk P.val (w + a*b + c j)) : ℝ)) =
      (∏ P : S, (quadraticChar (AdjoinRoot P.val) (AdjoinRoot.mk P.val b) : ℝ) ^
        Fintype.card ι) *
      ∏ P : S, ∏ j, (quadraticChar (AdjoinRoot P.val)
        (AdjoinRoot.mk P.val (w+c j) / AdjoinRoot.mk P.val b + AdjoinRoot.mk P.val a) : ℝ) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun P _ => shortRatio_single_real (hb P) c w a

/-- The factor depending on b is independent of every a in the short box
and has absolute value one, even for an empty index or prime set. -/
theorem shortRatio_abs_sum (hb : ∀ P : S, AdjoinRoot.mk P.val b ≠ 0)
    (c : ι → R3) (w : R3) (t : ℕ) :
    |∑ a ∈ basisBox t, ∏ P : S, ∏ j, (quadraticChar (AdjoinRoot P.val)
      (AdjoinRoot.mk P.val (w + a*b + c j)) : ℝ)| =
    |∑ a ∈ basisBox t, ∏ P : S, ∏ j, (quadraticChar (AdjoinRoot P.val)
      (AdjoinRoot.mk P.val (w+c j) / AdjoinRoot.mk P.val b + AdjoinRoot.mk P.val a) : ℝ)| := by
  simp_rw [shortRatio_prod S hb c w]
  rw [← mul_sum, abs_mul, Finset.abs_prod, prod_eq_one (fun P _ => shortRatio_unit (hb P) _),
    one_mul]

/-- Normalized short average in the order x i + (φ a i + s i j) used
by the complete shifted moment bound. -/
theorem shortRatio_moment (hb : ∀ P : S, AdjoinRoot.mk P.val b ≠ 0)
    (c : ι → R3) (w : R3) (t : ℕ) [Fintype (V3 t)] :
    |((3 : ℝ)^t)⁻¹ * ∑ a ∈ basisBox t, ∏ P : S, ∏ j, (quadraticChar (AdjoinRoot P.val)
      (AdjoinRoot.mk P.val (w + a*b + c j)) : ℝ)| =
    |(Fintype.card (V3 t) : ℝ)⁻¹ * ∑ a : V3 t, ∏ P : S, ∏ j, (quadraticChar (AdjoinRoot P.val)
      (AdjoinRoot.mk P.val w / AdjoinRoot.mk P.val b +
        (AdjoinRoot.mk P.val a.val + AdjoinRoot.mk P.val (c j) / AdjoinRoot.mk P.val b)) : ℝ)| := by
  rw [abs_mul, shortRatio_abs_sum S hb c w t, basisBox_sum, abs_mul,
    degreeLT_card_three, Nat.cast_pow, Nat.cast_ofNat]
  congr 2
  refine sum_congr rfl fun a _ => prod_congr rfl fun P _ => prod_congr rfl fun j _ => ?_
  rw [map_add (AdjoinRoot.mk P.val) w (c j), add_div, add_assoc]
  rw [add_comm (_ / _) (AdjoinRoot.mk P.val a.val)]

end Product
end Chowla02

/- ShortCRT -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {S T : Finset R3} {n K : ℕ}

/-- Any consistent tuple of residues cuts out a single class modulo the
whole product. This includes the empty product and a box of length zero. -/
theorem shortCRT_fiber (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hT : T ⊆ basisBox n) (a : S → R3) :
    (T.filter fun b => ∀ P : S, P.val ∣ b-a P).card ≤
      3^(n-(∏ P ∈ S, P).natDegree) := by
  let R := ∏ P ∈ S, P
  have hr : R.Monic := monic_prod_of_monic _ _ fun P hp => (hS P hp).1
  rcases (T.filter fun b => ∀ P : S, P.val ∣ b-a P).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he, card_empty]
    exact Nat.zero_le _
  refine (card_le_card ?_).trans (countFiber hr.ne_zero n x)
  intro b hb
  obtain ⟨hbt,hd⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨hT hbt, varShared_prod_dvd hS ?_⟩
  intro P hp
  have hsub := dvd_sub (hd ⟨P,hp⟩) ((mem_filter.mp hx).2 ⟨P,hp⟩)
  rwa [sub_sub_sub_cancel_right] at hsub

/-- The list of residue representatives may vary independently at each prime. -/
theorem shortCRT_finset (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hT : T ⊆ basisBox n) (A : R3 → Finset R3) (hA : ∀ P ∈ S, (A P).card ≤ K)
    (ha : ∀ P ∈ S, ∀ b ∈ T, ∃ a ∈ A P, P ∣ b-a) :
    T.card ≤ K^S.card * 3^(n-(∏ P ∈ S, P).natDegree) := by
  let C : Finset (S → R3) := Fintype.piFinset (fun P : S => A P.val)
  let D (a : S → R3) := T.filter fun b => ∀ P : S, P.val ∣ b-a P
  have hsub : T ⊆ C.biUnion D := by
    intro b hb
    have hx (P : S) : ∃ a ∈ A P.val, P.val ∣ b-a := ha P.val P.property b hb
    let a (P : S) := Classical.choose (hx P)
    have he (P : S) : a P ∈ A P.val ∧ P.val ∣ b-a P := Classical.choose_spec (hx P)
    exact mem_biUnion.mpr ⟨a, Fintype.mem_piFinset.mpr (fun P => (he P).1),
      mem_filter.mpr ⟨hb, fun P => (he P).2⟩⟩
  have hc : C.card ≤ K^S.card := by
    unfold C
    rw [Fintype.card_piFinset]
    exact (prod_le_pow_card _ _ K fun P _ => hA P.val P.property).trans_eq
      (by rw [card_univ, Fintype.card_coe])
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul C D _
    (fun a _ => shortCRT_fiber hS hT a)).trans (Nat.mul_le_mul_right _ hc))

theorem shortCRT {ι : Type*} [Fintype ι] (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hT : T ⊆ basisBox n) (a : R3 → ι → R3)
    (ha : ∀ P ∈ S, ∀ b ∈ T, ∃ i : ι, P ∣ b-a P i) :
    T.card ≤ Fintype.card ι ^ S.card * 3^(n-(∏ P ∈ S, P).natDegree) := by
  refine shortCRT_finset hS hT (fun P => univ.image (a P)) (fun P _ => ?_) ?_
  · exact card_image_le.trans_eq card_univ
  intro P hp b hb
  obtain ⟨i,hi⟩ := ha P hp b hb
  exact ⟨a P i, mem_image_of_mem (a P) (mem_univ i), hi⟩

theorem shortCRT_nonzero {R : R3} (hR : R ≠ 0) (n : ℕ) (x : R3) :
    ((basisBox n).filter fun U => U ≠ 0 ∧ R ∣ U-x).card ≤ 3^(n-R.natDegree) := by
  refine (card_le_card ?_).trans (countFiber hR n x)
  intro U hu
  obtain ⟨hm,_,hd⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hm,hd⟩

end Chowla02

/- ShortLock -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {ι : Type*} {P b u v : R3} {t : ℕ}

/-- Reduction is injective on the short box, including the endpoint t = deg P. -/
theorem shortLock_diff (hP : P.Monic) (ht : t ≤ P.natDegree)
    {x y : R3} (hx : x ∈ basisBox t) (hy : y ∈ basisBox t) (hne : x ≠ y) :
    ¬ P ∣ x - y := by
  intro hd
  have hx' : x ∈ V3 t := mem_degreeLT.mpr ((basisBox_mem t x).mp hx)
  have hy' : y ∈ V3 t := mem_degreeLT.mpr ((basisBox_mem t y).mp hy)
  have hn := sub_ne_zero.mpr hne
  have hlo := hP.natDegree_le_of_dvd hn hd
  have hhi : (x-y).natDegree < t :=
    (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp ((V3 t).sub_mem hx' hy'))
  omega

/-- Each ordered pair of distinct labels determines exactly one residue
class of multipliers. The table is chosen before the multiplier. -/
theorem shortLock_iff (hP : P.Monic) (hi : Irreducible P) (ht : t ≤ P.natDegree)
    (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t) (u v : R3) :
    ∃ A : ι × ι → R3, ∀ i j, a i ≠ a j → ∀ b : R3,
      P ∣ (a i-a j)*b - (v-u) ↔ P ∣ b - A (i,j) := by
  let _ : Fact (Irreducible P) := ⟨hi⟩
  let φ := AdjoinRoot.mk P
  have hpre (k : ι × ι) : ∃ x : R3, φ x = φ (v-u) / φ (a k.1-a k.2) :=
    AdjoinRoot.mk_surjective _
  choose A hA using hpre
  refine ⟨A, ?_⟩
  intro i j hn b
  have hne : φ (a i-a j) ≠ 0 := fun h =>
    shortLock_diff hP ht (ha i) (ha j) hn (AdjoinRoot.mk_eq_zero.mp h)
  rw [← AdjoinRoot.mk_eq_mk, ← AdjoinRoot.mk_eq_mk]
  change φ ((a i - a j)*b) = φ (v-u) ↔ φ b = φ (A (i,j))
  rw [hA, map_mul, eq_div_iff hne, mul_comm]

theorem shortLock (hP : P.Monic) (hi : Irreducible P) (ht : t ≤ P.natDegree)
    (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t) (u v : R3) :
    ∃ A : ι × ι → R3, ∀ b : R3,
      (∃ i j, a i ≠ a j ∧ P ∣ (a i-a j)*b - (v-u)) → ∃ k, P ∣ b - A k := by
  obtain ⟨A, hA⟩ := shortLock_iff hP hi ht a ha u v
  refine ⟨A, ?_⟩
  rintro b ⟨i, j, hn, hd⟩
  exact ⟨(i,j), (hA i j hn b).mp hd⟩

/-- The two columns of root labels. Negating every label preserves
coincidences, so the signs of the roots are immaterial. -/
noncomputable def shortLockRoot (P b u v : R3) (a : ι → R3) (s : ι × Bool) :
    AdjoinRoot P :=
  AdjoinRoot.mk P (a s.1 * b + if s.2 then v else u)

/-- Without a cross-column collision, the fiber of the first column at i
is the copy of the entire multiplicity class of a i in that column. -/
theorem shortLock_fiber (hP : P.Monic) (hi : Irreducible P) (ht : t ≤ P.natDegree)
    (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t)
    (hb : ¬ P ∣ b) (huv : ¬ P ∣ v-u)
    (hn : ¬ ∃ i j, a i ≠ a j ∧ P ∣ (a i-a j)*b - (v-u)) (i : ι) (s : ι × Bool) :
    shortLockRoot P b u v a s = shortLockRoot P b u v a (i,false) ↔
      a s.1 = a i ∧ s.2 = false := by
  rcases s with ⟨j, _ | _⟩
  · change AdjoinRoot.mk P (a j*b+u) = AdjoinRoot.mk P (a i*b+u) ↔ a j = a i ∧ false = false
    rw [AdjoinRoot.mk_eq_mk, add_sub_add_right_eq_sub, ← sub_mul,
      (hi.coprime_iff_not_dvd.mpr hb).dvd_mul_right_iff, and_iff_left rfl]
    constructor
    · exact fun hd => by_contra fun he => shortLock_diff hP ht (ha j) (ha i) he hd
    · intro he
      rw [he, sub_self]
      exact dvd_zero _
  · constructor
    · intro he
      have hd : P ∣ a i*b+u - (a j*b+v) := AdjoinRoot.mk_eq_mk.mp he.symm
      rw [show a i*b+u - (a j*b+v) = (a i-a j)*b - (v-u) by ring] at hd
      have hne : a i ≠ a j := by
        intro hh
        rw [hh, sub_self, zero_mul, zero_sub, dvd_neg] at hd
        exact huv hd
      exact (hn ⟨i, j, hne, hd⟩).elim
    · exact fun h => Bool.noConfusion h.2

/-- A singleton label forces a cross-column collision if every position
has another position with the same residue. -/
theorem shortLock_unique (hP : P.Monic) (hi : Irreducible P) (ht : t ≤ P.natDegree)
    (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t) (hb : ¬ P ∣ b) (huv : ¬ P ∣ v-u)
    (hu : ∃ i, ∀ j, a i = a j → i = j)
    (hp : ∀ s, ∃ s', s ≠ s' ∧ shortLockRoot P b u v a s = shortLockRoot P b u v a s') :
    ∃ i j, a i ≠ a j ∧ P ∣ (a i-a j)*b - (v-u) := by
  by_contra hn
  obtain ⟨i, hi'⟩ := hu
  obtain ⟨s, hs, he⟩ := hp (i,false)
  obtain ⟨h₁, h₂⟩ := (shortLock_fiber hP hi ht a ha hb huv hn i s).mp he.symm
  exact hs (Prod.ext (hi' s.1 h₁.symm) h₂.symm)

/-- Under the even multiplicities from the complete moment, a single odd
multiplicity in the input tuple suffices. -/
theorem shortLock_odd [Fintype ι] (hP : P.Monic) (hi : Irreducible P)
    (ht : t ≤ P.natDegree) (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t)
    (hb : ¬ P ∣ b) (huv : ¬ P ∣ v-u)
    (ho : ∃ i, Odd ((univ.filter fun j => a j = a i).card))
    (hp : ∀ y : AdjoinRoot P, Even ((univ.filter fun s => shortLockRoot P b u v a s = y).card)) :
    ∃ i j, a i ≠ a j ∧ P ∣ (a i-a j)*b - (v-u) := by
  by_contra hn
  obtain ⟨i, hodd⟩ := ho
  have he : (univ.filter fun j => a j = a i).card =
      (univ.filter fun s => shortLockRoot P b u v a s = shortLockRoot P b u v a (i,false)).card := by
    refine card_bij (fun j _ => (j,false)) ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (shortLock_fiber hP hi ht a ha hb huv hn i _).mpr
        ⟨(mem_filter.mp hj).2, rfl⟩⟩
    · exact fun _ _ _ _ heq => congrArg Prod.fst heq
    · intro s hs
      obtain ⟨h₁, h₂⟩ := (shortLock_fiber hP hi ht a ha hb huv hn i s).mp (mem_filter.mp hs).2
      exact ⟨s.1, mem_filter.mpr ⟨mem_univ _,h₁⟩, Prod.ext rfl h₂.symm⟩
  rw [he] at hodd
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨l, hl⟩ := hp (shortLockRoot P b u v a (i,false))
  omega

/-- A single table of at most |ι|² classes covers all multipliers for which
the normalized two-shift grid in the moment calculation has even fibers. -/
theorem shortLock_ratio [Fintype ι] [Fact (Irreducible P)]
    (hP : P.Monic) (ht : t ≤ P.natDegree) (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t)
    (u v : R3) (huv : ¬ P ∣ v-u)
    (ho : ∃ i, Odd ((univ.filter fun j => a j = a i).card)) :
    ∃ A : ι × ι → R3, ∀ b : R3, ¬ P ∣ b →
      (∀ y : AdjoinRoot P, Even ((univ.filter fun s : ι × Bool =>
        AdjoinRoot.mk P (a s.1) + AdjoinRoot.mk P (if s.2 then v else u) /
          AdjoinRoot.mk P b = y).card)) →
      ∃ k, P ∣ b - A k := by
  have hi : Irreducible P := Fact.out
  obtain ⟨A, hA⟩ := shortLock hP hi ht a ha u v
  refine ⟨A, ?_⟩
  intro b hb hp
  apply hA b
  apply shortLock_odd hP hi ht a ha hb huv ho
  intro y
  have hn : AdjoinRoot.mk P b ≠ 0 := fun h => hb (AdjoinRoot.mk_eq_zero.mp h)
  have he (s : ι × Bool) : AdjoinRoot.mk P (a s.1) +
      AdjoinRoot.mk P (if s.2 then v else u) / AdjoinRoot.mk P b = y / AdjoinRoot.mk P b ↔
      shortLockRoot P b u v a s = y := by
    rw [eq_div_iff hn, add_mul, div_mul_cancel₀ _ hn, shortLockRoot, map_add, map_mul]
  simpa only [he] using hp (y / AdjoinRoot.mk P b)

end Chowla02

/- ShortAnchor -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {P b u v : R3} {t : ℕ}

/-- With no restriction on the shift difference, the first column at the
chosen odd label must meet the second column at least once. -/
theorem shortAnchor_cross (hP : P.Monic) (hi : Irreducible P)
    (ht : t ≤ P.natDegree) (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t)
    (hb : ¬ P ∣ b) (i : ι) (ho : Odd ((univ.filter fun j => a j = a i).card))
    (hp : ∀ y : AdjoinRoot P, Even ((univ.filter fun s => shortLockRoot P b u v a s = y).card)) :
    ∃ j, P ∣ (a i-a j)*b - (v-u) := by
  by_contra hn
  let y := shortLockRoot P b u v a (i,false)
  have he : (univ.filter fun j => a j = a i).card =
      (univ.filter fun s => shortLockRoot P b u v a s = y).card := by
    refine card_bij (fun j _ => (j,false)) ?_ ?_ ?_
    · intro j hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change AdjoinRoot.mk P (a j*b+u) = AdjoinRoot.mk P (a i*b+u)
      rw [(mem_filter.mp hj).2]
    · exact fun _ _ _ _ heq => congrArg Prod.fst heq
    · rintro ⟨j, _ | _⟩ hs
      · have hd : P ∣ a j*b+u - (a i*b+u) := AdjoinRoot.mk_eq_mk.mp (mem_filter.mp hs).2
        rw [add_sub_add_right_eq_sub, ← sub_mul,
          (hi.coprime_iff_not_dvd.mpr hb).dvd_mul_right_iff] at hd
        have hji : a j = a i := by_contra fun he => shortLock_diff hP ht (ha j) (ha i) he hd
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, hji⟩, rfl⟩
      · have hd : P ∣ a i*b+u - (a j*b+v) := AdjoinRoot.mk_eq_mk.mp (mem_filter.mp hs).2.symm
        rw [show a i*b+u - (a j*b+v) = (a i-a j)*b - (v-u) by ring] at hd
        exact (hn ⟨j,hd⟩).elim
  obtain ⟨k,hk⟩ := ho
  obtain ⟨l,hl⟩ := hp y
  omega

/-- Fix the same odd label i at every prime. Separation of the shifts
rules out every j carrying the label a i, in particular j = i. -/
theorem shortAnchor_odd (hP : P.Monic) (hi : Irreducible P)
    (ht : t ≤ P.natDegree) (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t)
    (hb : ¬ P ∣ b) (huv : ¬ P ∣ v-u) (i : ι)
    (ho : Odd ((univ.filter fun j => a j = a i).card))
    (hp : ∀ y : AdjoinRoot P, Even ((univ.filter fun s => shortLockRoot P b u v a s = y).card)) :
    ∃ j, a i ≠ a j ∧ P ∣ (a i-a j)*b - (v-u) := by
  obtain ⟨j, hd⟩ := shortAnchor_cross hP hi ht a ha hb i ho hp
  refine ⟨j, ?_, hd⟩
  intro he
  rw [he, sub_self, zero_mul, zero_sub, dvd_neg] at hd
  exact huv hd

/-- Only the other indices are needed in the local table. -/
theorem shortAnchor_classes (hP : P.Monic) (hi : Irreducible P)
    (ht : t ≤ P.natDegree) (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t)
    (u v : R3) (huv : ¬ P ∣ v-u) (i : ι)
    (ho : Odd ((univ.filter fun j => a j = a i).card)) :
    ∃ C : Finset R3, C.card ≤ Fintype.card ι - 1 ∧ ∀ b : R3, ¬ P ∣ b →
      (∀ y : AdjoinRoot P, Even ((univ.filter fun s => shortLockRoot P b u v a s = y).card)) →
      ∃ c ∈ C, P ∣ b-c := by
  obtain ⟨A, hA⟩ := shortLock_iff hP hi ht a ha u v
  refine ⟨(univ.erase i).image (fun j => A (i,j)), ?_, ?_⟩
  · exact card_image_le.trans (by rw [card_erase_of_mem (mem_univ i), card_univ])
  · intro b hb hp
    obtain ⟨j, hn, hd⟩ := shortAnchor_odd hP hi ht a ha hb huv i ho hp
    have hji : j ≠ i := fun h => hn (congrArg a h.symm)
    exact ⟨A (i,j), mem_image.mpr ⟨j,mem_erase.mpr ⟨hji,mem_univ _⟩,rfl⟩, (hA i j hn b).mp hd⟩

end Chowla02

/- ShortCost -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {n d t K B A : ℕ}

theorem shortCRT_small (h : A ≤ K * 3^(n-d)) (hB : 3^(n-t) ≤ B)
    (ht : 2*t ≤ d) (hd : d ≤ n) :
    A^2 * 3^d ≤ K^2 * B^2 := by
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)).trans ?_
  rw [mul_pow, mul_assoc, ← pow_mul, ← pow_add]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.pow_le_pow_left hB 2)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem shortCRT_large (h : A ≤ K * 3^(n-d)) (hB : 3^(n-t) ≤ B) (hd : n ≤ d) :
    A * 3^(n-t) ≤ K * B := by
  rw [Nat.sub_eq_zero_of_le hd, pow_zero, mul_one] at h
  exact Nat.mul_le_mul h hB

/-- This tail estimate is for one fixed tuple of labels. -/
theorem shortCRT_tail {S T : Finset R3} (bad : R3 → Finset R3)
    (h : ∀ b ∈ T, bad b ⊆ S)
    (hc : ∀ J ⊆ S, (T.filter fun b => J ⊆ bad b).card ≤
      K^J.card * 3^(n-(∏ P ∈ J,P).natDegree)) :
    (T.filter fun b => n ≤ (∏ P ∈ bad b,P).natDegree).card ≤
      (1+K)^S.card := by
  let C (J : Finset R3) := T.filter fun b => J ⊆ bad b
  let U := S.powerset.filter fun J => n ≤ (∏ P ∈ J,P).natDegree
  have hs : T.filter (fun b => n ≤ (∏ P ∈ bad b,P).natDegree) ⊆ U.biUnion C := by
    intro b hb
    obtain ⟨hb,hd⟩ := mem_filter.mp hb
    exact mem_biUnion.mpr ⟨bad b, mem_filter.mpr ⟨mem_powerset.mpr (h b hb),hd⟩,
      mem_filter.mpr ⟨hb,Subset.rfl⟩⟩
  have hh (J : Finset R3) (hJ : J ∈ U) : (C J).card ≤ K^J.card := by
    obtain ⟨hJ,hd⟩ := mem_filter.mp hJ
    have hl := hc J (mem_powerset.mp hJ)
    rwa [Nat.sub_eq_zero_of_le hd, pow_zero, mul_one] at hl
  refine (card_le_card hs).trans (card_biUnion_le.trans ((sum_le_sum hh).trans ?_))
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)).trans_eq ?_
  simpa only [prod_const] using (Finset.prod_one_add (f := fun _ => K) S).symm

end Chowla02

/- ShortPaired -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {ι : Type*} [Fintype ι] {S T J : Finset R3} {t n : ℕ}

noncomputable def shortPaired (S : Finset R3) (a : ι → R3) (u v : R3 → R3)
    (b : R3) : Finset R3 :=
  S.filter fun P => ∀ y : AdjoinRoot P, Even
    ((univ.filter fun s => shortLockRoot P b (u P) (v P) a s = y).card)

variable (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ t ≤ P.natDegree)
  (hT : T ⊆ basisBox n) (hb : ∀ b ∈ T, ∀ P ∈ S, ¬P ∣ b)
  (a : ι → R3) (ha : ∀ i, a i ∈ basisBox t)
  (u v : R3 → R3) (huv : ∀ P ∈ S, ¬ P ∣ v P-u P)
  (ho : ∃ i, Odd ((univ.filter fun j => a j = a i).card))
include hS hT hb ha huv ho

theorem shortPaired_bound (hj : J ⊆ S) :
    (T.filter fun b => J ⊆ shortPaired S a u v b).card ≤
      (Fintype.card ι - 1)^J.card * 3^(n-(∏ P ∈ J,P).natDegree) := by
  obtain ⟨i,hi⟩ := ho
  have ht (P : R3) (hp : P ∈ J) :=
    shortAnchor_classes (hS P (hj hp)).1 (hS P (hj hp)).2.1 (hS P (hj hp)).2.2
      a ha (u P) (v P) (huv P (hj hp)) i hi
  choose! A hA hB using ht
  refine shortCRT_finset (fun P hp => ⟨(hS P (hj hp)).1,(hS P (hj hp)).2.1⟩)
    ((filter_subset _ _).trans hT) A hA ?_
  intro P hp b h
  obtain ⟨hbt,hb'⟩ := mem_filter.mp h
  exact hB P hp b (hb b hbt P (hj hp)) (mem_filter.mp (hb' hp)).2

theorem shortPaired_tail :
    (T.filter fun b => n ≤ (∏ P ∈ shortPaired S a u v b,P).natDegree).card ≤
      (Fintype.card ι)^S.card := by
  have hr := shortCRT_tail (shortPaired S a u v) (fun _ _ => filter_subset _ _)
    (fun _ hj => shortPaired_bound hS hT hb a ha u v huv ho hj)
  have hp : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨ho.choose⟩
  rwa [show 1 + (Fintype.card ι - 1) = Fintype.card ι by omega] at hr

theorem shortPaired_small {B : ℕ} (hj : J ⊆ S) (hB : 3^(n-t) ≤ B)
    (hd : 2*t ≤ (∏ P ∈ J,P).natDegree) (hl : (∏ P ∈ J,P).natDegree ≤ n) :
    (T.filter fun b => J ⊆ shortPaired S a u v b).card^2 * 3^(∏ P ∈ J,P).natDegree ≤
      ((Fintype.card ι - 1)^J.card)^2 * B^2 :=
  shortCRT_small (shortPaired_bound hS hT hb a ha u v huv ho hj) hB hd hl

end Chowla02

/- ShortInject -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

noncomputable def shortCollisions (R c : R3) (T : Finset (R3 × R3)) :=
  (T ×ˢ T).filter fun z =>
    R ∣ z.1.2*(z.2.1-z.1.1) - (z.2.2-z.1.2)*(z.1.1+c)

noncomputable def shortReps (R c : R3) (m n : ℕ) (w v : R3) : Finset R3 :=
  (basisBox (m+n)).filter fun U => U ≠ 0 ∧ R ∣ U - v*(w+c)

noncomputable def shortDivs (n : ℕ) (U : R3) : Finset R3 :=
  (basisBox n).filter fun b => b ∣ U

variable {m n H D : ℕ} {R c : R3} {T : Finset (R3 × R3)} {B : Finset R3}

/-- Record the first base point, multiplier difference, nonzero product
and first multiplier. The last two recover the difference of base points. -/
noncomputable def shortCode (z : (R3 × R3) × (R3 × R3)) :=
  ((z.1.1,z.2.2-z.1.2),(z.1.2*(z.2.1-z.1.1),z.1.2))

theorem shortCode_injOn (R c : R3) (T : Finset (R3 × R3)) :
    Set.InjOn shortCode
      ↑((shortCollisions R c T).filter fun z => z.1.2*(z.2.1-z.1.1) ≠ 0) := by
  rintro ⟨⟨w,b⟩,z,d⟩ hx ⟨⟨w',b'⟩,z',d'⟩ _ he
  have hb : b ≠ 0 := left_ne_zero_of_mul (mem_filter.mp hx).2
  simp only [shortCode, Prod.mk.injEq] at he
  obtain ⟨⟨rfl,hd⟩,hz,rfl⟩ := he
  have he₁ := sub_left_inj.mp hd
  have he₂ := sub_left_inj.mp (mul_left_cancel₀ hb hz)
  rw [he₁,he₂]

theorem shortReps_mem {w z b d : R3} (hw : w ∈ V3 m) (hz : z ∈ V3 m)
    (hb : b ∈ V3 n) (he : R ∣ b*(z-w) - (d-b)*(w+c)) (hne : b*(z-w) ≠ 0) :
    b*(z-w) ∈ shortReps R c m n w (d-b) := by
  refine mem_filter.mpr ⟨(basisBox_mem _ _).mpr ?_,hne,he⟩
  have hb' := (natDegree_lt_iff_degree_lt (left_ne_zero_of_mul hne)).mpr (mem_degreeLT.mp hb)
  have hz' := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul hne)).mpr
    (mem_degreeLT.mp ((V3 m).sub_mem hz hw))
  exact (natDegree_lt_iff_degree_lt hne).mp (natDegree_mul_le.trans_lt (by omega))

/-- Count the nonzero-product part of the collision set by independently
bounding residue representatives and their admissible polynomial factors. -/
theorem shortInject (hT : ∀ p ∈ T, p.1 ∈ V3 m ∧ p.2 ∈ V3 n)
    (hB : ∀ p ∈ T, ∀ q ∈ T, q.2-p.2 ∈ B)
    (hH : ∀ w ∈ basisBox m, ∀ v ∈ B, (shortReps R c m n w v).card ≤ H)
    (hD : ∀ U ∈ basisBox (m+n), U ≠ 0 → (shortDivs n U).card ≤ D) :
    ((shortCollisions R c T).filter fun z => z.1.2*(z.2.1-z.1.1) ≠ 0).card ≤
      3^m * B.card * H * D := by
  let A := basisBox m ×ˢ B
  let L (s : R3 × R3) := (shortReps R c m n s.1 s.2).biUnion fun U =>
    ({U} : Finset R3) ×ˢ shortDivs n U
  let C := A.biUnion fun s => ({s} : Finset (R3 × R3)) ×ˢ L s
  have hL (s : R3 × R3) (hs : s ∈ A) : (L s).card ≤ H * D := by
    obtain ⟨hw,hv⟩ := mem_product.mp hs
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _U ∈ shortReps R c m n s.1 s.2, D := by
        refine sum_le_sum fun U hU => ?_
        obtain ⟨hm,hn,_⟩ := mem_filter.mp hU
        rw [card_product, card_singleton, one_mul]
        exact hD U hm hn
      _ ≤ _ := by
        rw [sum_const, Nat.nsmul_eq_mul]
        exact Nat.mul_le_mul_right D (hH s.1 hw s.2 hv)
  have hC : C.card ≤ 3^m * B.card * H * D := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _s ∈ A, H * D := by
        refine sum_le_sum fun s hs => ?_
        rw [card_product, card_singleton, one_mul]
        exact hL s hs
      _ = _ := by
        rw [sum_const, Nat.nsmul_eq_mul, show A = basisBox m ×ˢ B by rfl,
          card_product, basisBox_card, mul_assoc _ H D]
  refine le_trans (card_le_card_of_injOn shortCode ?_ (shortCode_injOn R c T)) hC
  rintro ⟨⟨w,b⟩,z,d⟩ hx
  obtain ⟨ht,hne⟩ := mem_filter.mp hx
  obtain ⟨hp,he⟩ := mem_filter.mp ht
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
  obtain ⟨hw,hb⟩ := hT _ hp₁
  have hz := (hT _ hp₂).1
  have hv := hB _ hp₁ _ hp₂
  have hU : b*(z-w) ∈ shortReps R c m n w (d-b) :=
    shortReps_mem (d := d) hw hz hb he hne
  have ha : (w,d-b) ∈ A := mem_product.mpr ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp hw),hv⟩
  have hu : b ∈ shortDivs n (b*(z-w)) :=
    mem_filter.mpr ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp hb),dvd_mul_right _ _⟩
  exact mem_biUnion.mpr ⟨(w,d-b),ha,mem_product.mpr
    ⟨mem_singleton_self _,mem_biUnion.mpr
      ⟨b*(z-w),hU,mem_product.mpr ⟨mem_singleton_self _,hu⟩⟩⟩⟩

end Chowla02

/- ShortZero -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {S : Finset R3} {m n : ℕ}

theorem shortZero_pairs (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hn : n ≤ m) (c : R3) :
    (((basisBox m) ×ˢ (basisBox n)).filter fun z =>
      (∏ P ∈ S, P) ∣ z.2*(z.1+c)).card ≤
      2^S.card * 3^(m + (n-(∏ P ∈ S, P).natDegree)) := by
  let D (J : Finset R3) := ∏ P ∈ J, P
  let C (J : Finset R3) :=
    ((basisBox m).filter fun w => D (S \ J) ∣ w - (-c)) ×ˢ
      ((basisBox n).filter fun v => D J ∣ v - 0)
  have hsub : (((basisBox m) ×ˢ (basisBox n)).filter fun z =>
      (∏ P ∈ S, P) ∣ z.2*(z.1+c)) ⊆ S.powerset.biUnion C := by
    intro z hz
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    obtain ⟨hw,hv⟩ := mem_product.mp hz
    let J := S.filter fun P => P ∣ z.2
    have hj : J ⊆ S := filter_subset _ _
    refine mem_biUnion.mpr ⟨J,mem_powerset.mpr hj,mem_product.mpr
      ⟨mem_filter.mpr ⟨hw,?_⟩,mem_filter.mpr ⟨hv,?_⟩⟩⟩
    · rw [sub_neg_eq_add]
      apply varShared_prod_dvd (fun P hp => hS P (mem_sdiff.mp hp).1)
      intro P hp
      obtain ⟨hP,hJ⟩ := mem_sdiff.mp hp
      have ha := (hS P hP).2.prime.dvd_or_dvd ((dvd_prod_of_mem (fun Q => Q) hP).trans hd)
      exact ha.resolve_left fun hh => hJ (mem_filter.mpr ⟨hP,hh⟩)
    · rw [sub_zero]
      exact varShared_prod_dvd (fun P hp => hS P (hj hp)) (fun _ hp => (mem_filter.mp hp).2)
  refine (card_le_card hsub).trans ?_
  rw [← card_powerset]
  refine card_biUnion_le_card_mul _ C _ ?_
  intro J hJ
  have hj := mem_powerset.mp hJ
  have hnz (I : Finset R3) (hi : I ⊆ S) : D I ≠ 0 :=
    (monic_prod_of_monic I (fun P => P) (fun P hp => (hS P (hi hp)).1)).ne_zero
  have hj' : S \ J ⊆ S := sdiff_subset
  have he : (∏ P ∈ S,P).natDegree = (D (S \ J)).natDegree + (D J).natDegree := by
    rw [← natDegree_mul (hnz _ hj') (hnz _ hj)]
    exact congrArg natDegree (prod_sdiff hj).symm
  unfold C
  rw [card_product]
  refine (Nat.mul_le_mul (countFiber (hnz _ hj') m (-c)) (countFiber (hnz _ hj) n 0)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

end Chowla02

/- ShortCollision -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {m n D : ℕ} {S B : Finset R3} {T : Finset (R3 × R3)}

/-- For a zero product the base points agree because the first multiplier
is nonzero. The multiplier difference and first multiplier recover the other. -/
theorem shortCollision_zero (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hn : n ≤ m) (c : R3)
    (hT : ∀ p ∈ T, p.1 ∈ V3 m ∧ p.2 ∈ V3 n)
    (hb : ∀ p ∈ T, p.2 ∈ B ∧ p.2 ≠ 0) :
    ((shortCollisions (∏ P ∈ S, P) c T).filter fun z =>
      z.1.2*(z.2.1-z.1.1) = 0).card ≤
      2^S.card * 3^(m + (n-(∏ P ∈ S, P).natDegree)) * B.card := by
  let R := ∏ P ∈ S, P
  let Z := (shortCollisions R c T).filter fun z => z.1.2*(z.2.1-z.1.1) = 0
  let U := (basisBox m ×ˢ basisBox n).filter fun s => R ∣ s.2*(s.1+c)
  let code (z : (R3 × R3) × (R3 × R3)) := ((z.1.1,z.2.2-z.1.2),z.1.2)
  have he (z) (hz : z ∈ Z) : z.2.1 = z.1.1 := by
    obtain ⟨hp,hz'⟩ := mem_filter.mp hz
    have ht := (mem_product.mp (mem_filter.mp hp).1).1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left (hb z.1 ht).2)
  have hi : Set.InjOn code (↑Z : Set ((R3 × R3) × (R3 × R3))) := by
    intro u hu v hv heq
    simp only [code, Prod.mk.injEq] at heq
    obtain ⟨⟨hw,hd⟩,hb'⟩ := heq
    rw [hb'] at hd
    exact Prod.ext (Prod.ext hw hb')
      (Prod.ext ((he u hu).trans (hw.trans (he v hv).symm)) (sub_left_inj.mp hd))
  have hm : ∀ z ∈ Z, code z ∈ U ×ˢ B := by
    intro z hz
    obtain ⟨hp,hz'⟩ := mem_filter.mp hz
    obtain ⟨ht,hd⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp ht
    rw [hz',zero_sub,dvd_neg] at hd
    obtain ⟨hw,hb'⟩ := hT _ hu
    have hdiff := (V3 n).sub_mem (hT _ hv).2 hb'
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨(basisBox_mem _ _).mpr (mem_degreeLT.mp hw),
        (basisBox_mem _ _).mpr (mem_degreeLT.mp hdiff)⟩,hd⟩,(hb _ hu).1⟩
  refine (card_le_card_of_injOn code hm hi).trans ?_
  rw [card_product]
  exact Nat.mul_le_mul_right _ (shortZero_pairs hS hn c)

/-- Add the zero-product bound to the representative and divisor count. -/
theorem shortCollision (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hn : n ≤ m) (c : R3)
    (hT : ∀ p ∈ T, p.1 ∈ V3 m ∧ p.2 ∈ V3 n)
    (hb : ∀ p ∈ T, p.2 ∈ B ∧ p.2 ≠ 0)
    (hB : ∀ p ∈ T, ∀ q ∈ T, q.2-p.2 ∈ B)
    (hD : ∀ U ∈ basisBox (m+n), U ≠ 0 → (shortDivs n U).card ≤ D) :
    (shortCollisions (∏ P ∈ S, P) c T).card ≤
      2^S.card * 3^(m + (n-(∏ P ∈ S, P).natDegree)) * B.card +
      3^m * B.card * 3^(m+n-(∏ P ∈ S, P).natDegree) * D := by
  let R := ∏ P ∈ S, P
  have hR : R ≠ 0 := prod_ne_zero_iff.mpr fun P hp => (hS P hp).1.ne_zero
  have hH : ∀ w ∈ basisBox m, ∀ v ∈ B,
      (shortReps R c m n w v).card ≤ 3^(m+n-R.natDegree) :=
    fun w _ v _ => shortCRT_nonzero hR (m+n) (v*(w+c))
  rw [← card_filter_add_card_filter_not
    (s := shortCollisions R c T) (fun z => z.1.2*(z.2.1-z.1.1) = 0)]
  exact Nat.add_le_add (shortCollision_zero hS hn c hT hb) (shortInject hT hB hH hD)

end Chowla02

/- Local source credit: Chowla02, Task02Collisions.lean. The proof text is included here. -/
