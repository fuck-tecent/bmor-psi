import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Tactic.NoncommRing

section
namespace RootTwoDot.HinzBridge

private theorem nearest_rat (x : ℚ) : ∃ m : ℤ, |x - (m : ℚ)| ≤ 1 / 2 := by
  refine ⟨⌊x + 1 / 2⌋, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := Int.floor_le (x + 1 / 2)
    linarith
  · have h := Int.lt_floor_add_one (x + 1 / 2)
    linarith


theorem exists_norm_small (x y : ℚ) :
    ∃ m n : ℤ,
      |QuadraticAlgebra.norm
        (⟨x - (m : ℚ), y - (n : ℚ)⟩ : QuadraticAlgebra ℚ 1 2)| < 1 := by
  obtain ⟨m, hm⟩ := nearest_rat (x + y)
  obtain ⟨n, hn⟩ := nearest_rat y
  refine ⟨m - n, n, ?_⟩
  rw [QuadraticAlgebra.norm_def]
  change |(x - ↑(m - n)) * (x - ↑(m - n)) +
    2 * (x - ↑(m - n)) * (y - ↑n) - 1 * (y - ↑n) * (y - ↑n)| < (1 : ℚ)
  rw [Int.cast_sub]
  have hs (u : ℚ) (h : |u| ≤ 1 / 2) : u ^ 2 ≤ 1 / 4 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    nlinarith
  have h1 := hs _ hm
  have h2 := hs _ hn
  exact abs_lt.mpr ⟨by nlinarith [sq_nonneg (x + y - ↑m)], by nlinarith [sq_nonneg (y - ↑n)]⟩

theorem roots_bounds {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) :
    2<r ∧ r<5/2 ∧ s<0 ∧ 1<r-s := by
  have hs : s < 0 := neg_of_mul_neg_right (by linarith : r * s < 0) (by linarith : 0 ≤ r)
  have hl : 2 < r := by linarith
  have he : r * r = 1 + 2*r := by linear_combination r*ht - hn
  refine ⟨hl, ?_, hs, by linarith⟩
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ r - 5/2 by linarith) (show 0 ≤ r + 1/2 by linarith)]

theorem positive_trace_norm_iff {x y : ℝ} :
    (0 < x + y ∧ 0 < x * y) ↔ (0 < x ∧ 0 < y) := by
  constructor
  · rintro ⟨ht, hn⟩
    rcases mul_pos_iff.mp hn with h | h
    · exact h
    · linarith [h.1, h.2]
  · rintro ⟨hx, hy⟩
    exact ⟨add_pos hx hy, mul_pos hx hy⟩


theorem frozen_pos_iff {a b r s : ℝ} (htr : r + s = 2) (hnm : r * s = -1) :
    (0 < 2 * a + 2 * b ∧ 0 < a * a + 2 * a * b - b * b) ↔
      (0 < a + b * r ∧ 0 < a + b * s) := by
  have ht : (a + b * r) + (a + b * s) = 2 * a + 2 * b := by
    linear_combination b * htr
  have hn : (a + b * r) * (a + b * s) = a * a + 2 * a * b - b * b := by
    linear_combination (a * b) * htr + (b * b) * hnm
  rw [← ht, ← hn]
  exact positive_trace_norm_iff

abbrev R2Int := QuadraticAlgebra ℤ 1 2
abbrev R2Rat := QuadraticAlgebra ℚ 1 2

def toRat : R2Int →+* R2Rat where
  toFun z := ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' x y := by ext <;> simp
  map_mul' x y := by
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

theorem norm_toRat (z : R2Int) :
    QuadraticAlgebra.norm (toRat z) = ((QuadraticAlgebra.norm z : ℤ) : ℚ) := by
  simp [QuadraticAlgebra.norm_def, toRat]


theorem exists_euclidean_remainder (x y : R2Int)
    (hy : QuadraticAlgebra.norm y ≠ 0) :
    ∃ q : R2Int, |QuadraticAlgebra.norm (x - y * q)| < |QuadraticAlgebra.norm y| := by
  have hyq : QuadraticAlgebra.norm (toRat y) ≠ 0 := by
    rw [norm_toRat]
    exact_mod_cast hy
  obtain ⟨u, hu⟩ := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (isUnit_iff_ne_zero.mpr hyq)
  let d : R2Rat := toRat x * ↑u⁻¹
  have hd : toRat y * d = toRat x := by
    dsimp [d]
    rw [← hu, mul_left_comm]
    simp
  obtain ⟨m,n,hr⟩ := exists_norm_small d.re d.im
  let q : R2Int := ⟨m,n⟩
  have he : d - toRat q =
      (⟨d.re - (m : ℚ), d.im - (n : ℚ)⟩ : R2Rat) := by
    ext <;> simp [toRat, q]
  have hs : |QuadraticAlgebra.norm (d - toRat q)| < 1 := he ▸ hr
  have habs : 0 < |QuadraticAlgebra.norm (toRat y)| := abs_pos.mpr hyq
  have hh : |QuadraticAlgebra.norm (toRat (x - y * q))| <
      |QuadraticAlgebra.norm (toRat y)| := by
    rw [map_sub, map_mul, ← hd, ← mul_sub, map_mul, abs_mul]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hs habs
  rw [norm_toRat, norm_toRat] at hh
  exact ⟨q, by exact_mod_cast hh⟩

theorem discr_not_square : ¬ IsSquare (QuadraticAlgebra.discr (1 : ℤ) 2) := by
  rintro ⟨z, hz⟩
  change (8 : ℤ) = z * z at hz
  have hz' := congrArg (fun a : ℤ => (a : ZMod 3)) hz
  have impossible : ∀ a : ZMod 3, (8 : ZMod 3) ≠ a * a := by decide
  exact impossible _ (by push_cast at hz'; exact hz')

theorem norm_ne_zero {z : R2Int} (hz : z ≠ 0) : QuadraticAlgebra.norm z ≠ 0 := by
  let : IsDomain R2Int := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  exact mem_nonZeroDivisors_iff_ne_zero.mp
    (QuadraticAlgebra.norm_mem_nonZeroDivisors_iff.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr hz))


theorem golden_principal_ideals : IsPrincipalIdealRing R2Int := by
  classical
  constructor
  intro I
  by_cases hI : I = ⊥
  · exact ⟨0, hI.trans Ideal.span_singleton_zero.symm⟩
  have hx : ∃ x ∈ I, x ≠ 0 := by
    by_contra! h
    exact hI (le_antisymm (fun x hx => Ideal.mem_bot.mpr (h x hx)) bot_le)
  let P : ℕ → Prop := fun k =>
    ∃ g ∈ I, g ≠ 0 ∧ (QuadraticAlgebra.norm g).natAbs = k
  have hP : ∃ k, P k := by
    obtain ⟨x, hxI, hx0⟩ := hx
    exact ⟨_, x, hxI, hx0, rfl⟩
  obtain ⟨g, hgI, hg0, hgn⟩ := Nat.find_spec hP
  refine ⟨g, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgI))⟩
  intro z hz
  rw [Ideal.mem_span_singleton]
  obtain ⟨q, hq⟩ := exists_euclidean_remainder z g (norm_ne_zero hg0)
  let r := z - g * q
  have hrI : r ∈ I := I.sub_mem hz (by simpa only [mul_comm] using I.mul_mem_left q hgI)
  have hr0 : r = 0 := by
    by_contra hr0
    have hlt : (QuadraticAlgebra.norm r).natAbs < (QuadraticAlgebra.norm g).natAbs := by
      rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs]
      exact hq
    rw [hgn] at hlt
    exact (not_lt_of_ge (Nat.find_min' hP ⟨r, hrI, hr0, rfl⟩)) hlt
  exact ⟨q, sub_eq_zero.mp hr0⟩

private def phiUnit : R2Intˣ :=
  ⟨⟨0, 1⟩, ⟨-2, 1⟩,
    by ext <;> norm_num [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one],
    by ext <;> norm_num [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]⟩

private theorem phiUnit_norm : QuadraticAlgebra.norm (phiUnit : R2Int) = -1 := by
  rw [QuadraticAlgebra.norm_def]
  change (0 : ℤ) * 0 + 2 * 0 * 1 - 1 * 1 * 1 = -1
  norm_num

def tr (z : R2Int) := 2 * z.re + 2 * z.im

private theorem tr_ne_zero_of_norm_pos {z : R2Int} (h : 0 < QuadraticAlgebra.norm z) :
    tr z ≠ 0 := by
  intro hz
  unfold tr at hz
  rw [QuadraticAlgebra.norm_def] at h
  nlinarith [sq_nonneg z.im, sq_nonneg (2 * z.re + 2 * z.im), congrArg (fun t : ℤ => t ^ 2) hz]


theorem exists_totally_positive_unit_mul (z : R2Int) (hz : z ≠ 0) :
    ∃ u : R2Intˣ, 0 < tr ((u : R2Int) * z) ∧ 0 < QuadraticAlgebra.norm ((u : R2Int) * z) := by
  obtain ⟨v, hv⟩ : ∃ v : R2Intˣ, 0 < QuadraticAlgebra.norm ((v : R2Int) * z) := by
    rcases lt_or_gt_of_ne (norm_ne_zero hz) with hn | hn
    · refine ⟨phiUnit, ?_⟩
      rw [map_mul, phiUnit_norm]
      simpa using neg_pos.mpr hn
    · exact ⟨1, by simpa using hn⟩
  rcases lt_or_gt_of_ne (tr_ne_zero_of_norm_pos hv) with ht | ht
  · refine ⟨-v, ?_, ?_⟩
    · change 0 < tr (-(v : R2Int) * z)
      rw [neg_mul]
      unfold tr at ht ⊢
      simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]
      linarith
    · change 0 < QuadraticAlgebra.norm (-(v : R2Int) * z)
      rw [neg_mul, QuadraticAlgebra.norm_neg]
      exact hv
  · exact ⟨v, ht, hv⟩

private theorem fundamental_discr : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (1 : ℤ) 2) := by
  change Int.IsFundamentalDiscr 8
  apply Int.isFundamentalDiscr_iff_squarefree.mpr
  exact Or.inr ⟨by decide, Int.squarefree_natAbs.mp Nat.prime_two.squarefree, by decide⟩

instance ratDiscrFact : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 2)) :=
  ⟨fun h => discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩


noncomputable def golden_order_equiv_ringOfIntegers : R2Int ≃ₐ[ℤ] NumberField.RingOfIntegers R2Rat :=
  QuadraticAlgebra.Int.algEquivIntegralClosure fundamental_discr


theorem exists_totally_positive_prime_generator (I : Ideal R2Int)
    (hI : I.IsPrime) (h0 : I ≠ ⊥) :
    ∃ p : R2Int, Prime p ∧ 0 < tr p ∧ 0 < QuadraticAlgebra.norm p ∧
      Ideal.span ({p} : Set R2Int) = I := by
  let : IsDomain R2Int := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  let : IsPrincipalIdealRing R2Int := golden_principal_ideals
  let hpr : I.IsPrincipal := inferInstance
  obtain ⟨g, hg⟩ := hpr.principal
  change I = Ideal.span ({g} : Set R2Int) at hg
  have hg0 : g ≠ 0 := by rintro rfl; exact h0 (hg.trans Ideal.span_singleton_zero)
  obtain ⟨u, hut, hun⟩ := exists_totally_positive_unit_mul g hg0
  have hs : Ideal.span ({(u : R2Int) * g} : Set R2Int) = I :=
    (Ideal.span_singleton_eq_span_singleton.mpr
      (associated_unit_mul_left g (u : R2Int) u.isUnit)).trans hg.symm
  have hpg : (u : R2Int) * g ≠ 0 := mul_ne_zero u.ne_zero hg0
  exact ⟨(u : R2Int) * g, (Ideal.span_singleton_prime hpg).mp (hs.symm ▸ hI), hut, hun, hs⟩

def TP (z : R2Int) := 0 < tr z ∧ 0 < QuadraticAlgebra.norm z
noncomputable def atRoot (r : ℝ) (x : R2Int) : ℝ :=
  (x.re : ℝ) + (x.im : ℝ) * r

theorem atRoot_mul (r : ℝ) (hr : r * r = 1 + 2*r) (x y : R2Int) :
    atRoot r (x * y) = atRoot r x * atRoot r y := by
  simp only [atRoot, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul,
    Int.cast_mul, Int.cast_add, Int.cast_ofNat]
  linear_combination -((x.im : ℝ) * (y.im : ℝ)) * hr

theorem tp_iff_roots (r s : ℝ) (h1 : r + s = 2) (h2 : r * s = -1) (x : R2Int) :
    TP x ↔ (0 < atRoot r x ∧ 0 < atRoot s x) := by
  unfold TP tr atRoot
  simp only [QuadraticAlgebra.norm_def, one_mul, ← Int.cast_pos (R := ℝ),
    Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
  exact frozen_pos_iff h1 h2

theorem tp_of_mul_right (x y : R2Int) (hxy : TP (x * y)) (hy : TP y) : TP x := by
  let r : ℝ := 1 + Real.sqrt 2
  let s : ℝ := 1 - Real.sqrt 2
  have h1 : r + s = 2 := by dsimp [r,s]; ring
  have h2 : r * s = -1 := by
    dsimp [r,s]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hr : r * r = 1 + 2*r := by linear_combination r * h1 - h2
  have hs : s * s = 1 + 2*s := by linear_combination s * h1 - h2
  have hxy' := (tp_iff_roots r s h1 h2 _).mp hxy
  have hy' := (tp_iff_roots r s h1 h2 _).mp hy
  rw [atRoot_mul r hr, atRoot_mul s hs] at hxy'
  exact (tp_iff_roots r s h1 h2 x).mpr
    ⟨pos_of_mul_pos_left hxy'.1 hy'.1.le, pos_of_mul_pos_left hxy'.2 hy'.2.le⟩



theorem positive_two_prime_ideal_factors {z : R2Int} (hz : TP z) {I J : Ideal R2Int}
    (hI : I.IsPrime) (hI0 : I ≠ ⊥) (hJ : J.IsPrime) (hJ0 : J ≠ ⊥)
    (hprod : Ideal.span ({z} : Set R2Int) = I * J) :
    ∃ a b : R2Int, Prime a ∧ Prime b ∧ TP a ∧ TP b ∧ z = a * b := by
  let : IsDomain R2Int := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  obtain ⟨p, hp, _, _, hps⟩ := exists_totally_positive_prime_generator I hI hI0
  obtain ⟨q, hq, hqt, hqn, hqs⟩ := exists_totally_positive_prime_generator J hJ hJ0
  have hspan : Ideal.span ({p * q} : Set R2Int) = Ideal.span ({z} : Set R2Int) := by
    rw [← Ideal.span_singleton_mul_span_singleton, hps, hqs, hprod]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  let a := p * (u : R2Int)
  have eqz : z = a * q := by
    rw [← hu]
    dsimp [a]
    ac_rfl
  have ha : Prime a := (associated_mul_unit_left p (u : R2Int) u.isUnit).symm.prime hp
  have hqp : TP q := ⟨hqt,hqn⟩
  exact ⟨a, q, ha, hq, tp_of_mul_right a q (eqz ▸ hz) hqp, hqp, eqz⟩




def AnalyticRepresentation : Prop :=
  ∃ N : ℕ, ∀ z : R2Int, TP z → (N : ℤ) ≤ QuadraticAlgebra.norm z → (⟨-1, 1⟩ : R2Int) ∣ z →
    ∃ p q : R2Int, TP p ∧ TP q ∧
      (Ideal.span ({p} : Set R2Int)).IsPrime ∧
      ((Ideal.span ({q} : Set R2Int)).IsPrime ∨
       ∃ I J : Ideal R2Int, I.IsPrime ∧ I ≠ ⊥ ∧ J.IsPrime ∧ J ≠ ⊥ ∧
          Ideal.span ({q} : Set R2Int) = I * J) ∧
      p + q = z

private theorem TP.ne_zero {z : R2Int} (hz : TP z) : z ≠ 0 := by
  have h := hz.2
  rintro rfl
  simp at h


theorem frozen_hinz_of_analytic_representation (h : AnalyticRepresentation) :
    ∃ N : ℕ, ∀ z : QuadraticAlgebra ℤ 1 2,
      0 < 2 * z.re + 2 * z.im → 0 < QuadraticAlgebra.norm z →
      (N : ℤ) ≤ QuadraticAlgebra.norm z → (⟨-1, 1⟩ : R2Int) ∣ z →
      ∃ p q : QuadraticAlgebra ℤ 1 2,
        Prime p ∧ 0 < 2 * p.re + 2 * p.im ∧ 0 < QuadraticAlgebra.norm p ∧
        0 < 2 * q.re + 2 * q.im ∧ 0 < QuadraticAlgebra.norm q ∧
        (Prime q ∨ ∃ a b : QuadraticAlgebra ℤ 1 2,
          Prime a ∧ Prime b ∧
          0 < 2 * a.re + 2 * a.im ∧ 0 < QuadraticAlgebra.norm a ∧
          0 < 2 * b.re + 2 * b.im ∧ 0 < QuadraticAlgebra.norm b ∧ q = a * b) ∧
        p + q = z := by
  let : IsDomain R2Int := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun z ht hn hsize hpi => ?_⟩
  obtain ⟨p,q,hp,hq,hpi,hqi,heq⟩ := hN z ⟨ht, hn⟩ hsize hpi
  refine ⟨p,q,(Ideal.span_singleton_prime hp.ne_zero).mp hpi,hp.1,hp.2,hq.1,hq.2,?_,heq⟩
  rcases hqi with hqI | ⟨I,J,hI,hI0,hJ,hJ0,hprod⟩
  · exact Or.inl ((Ideal.span_singleton_prime hq.ne_zero).mp hqI)
  · obtain ⟨a,b,ha,hb,hat,hbt,hab⟩ := positive_two_prime_ideal_factors hq hI hI0 hJ hJ0 hprod
    exact Or.inr ⟨a,b,ha,hb,hat.1,hat.2,hbt.1,hbt.2,hab⟩

end RootTwoDot.HinzBridge
end
