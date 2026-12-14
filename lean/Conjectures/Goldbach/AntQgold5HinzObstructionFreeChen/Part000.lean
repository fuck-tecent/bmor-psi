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
namespace GoldbachDot.HinzBridge

private theorem nearest_rat (x : ℚ) : ∃ m : ℤ, |x - (m : ℚ)| ≤ 1 / 2 := by
  refine ⟨⌊x + 1 / 2⌋, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := Int.floor_le (x + 1 / 2)
    linarith
  · have h := Int.lt_floor_add_one (x + 1 / 2)
    linarith

 
theorem exists_norm_small (x y : ℚ) :
    ∃ m n : ℤ,
      |QuadraticAlgebra.norm
        (⟨x - (m : ℚ), y - (n : ℚ)⟩ : QuadraticAlgebra ℚ 1 1)| < 1 := by
  obtain ⟨m, hm⟩ := nearest_rat x
  obtain ⟨n, hn⟩ := nearest_rat y
  let r : ℚ := x - m
  let s : ℚ := y - n
  have hr : |r| ≤ 1 / 2 := hm
  have hs : |s| ≤ 1 / 2 := hn
  have hrr : |r * r| ≤ (1 / 4 : ℚ) := by
    rw [abs_mul]
    calc
      |r| * |r| ≤ (1 / 2 : ℚ) * (1 / 2) :=
        mul_le_mul hr hr (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  have hrs : |r * s| ≤ (1 / 4 : ℚ) := by
    rw [abs_mul]
    calc
      |r| * |s| ≤ (1 / 2 : ℚ) * (1 / 2) :=
        mul_le_mul hr hs (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  have hss : |s * s| ≤ (1 / 4 : ℚ) := by
    rw [abs_mul]
    calc
      |s| * |s| ≤ (1 / 2 : ℚ) * (1 / 2) :=
        mul_le_mul hs hs (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  refine ⟨m, n, ?_⟩
  rw [QuadraticAlgebra.norm_def]
  change |r * r + 1 * r * s - 1 * s * s| < 1
  simp only [one_mul]
  calc
    |r * r + r * s - s * s| ≤ |r * r + r * s| + |s * s| := abs_sub _ _
    _ ≤ (|r * r| + |r * s|) + |s * s| :=
      ( add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (1 / 4 : ℚ) + 1 / 4 + 1 / 4 := add_le_add (add_le_add hrr hrs) hss
    _ < 1 := by norm_num

 
theorem positive_trace_norm_iff {x y : ℝ} :
    (0 < x + y ∧ 0 < x * y) ↔ (0 < x ∧ 0 < y) := by
  constructor
  · rintro ⟨ht, hn⟩
    rcases mul_pos_iff.mp hn with h | h
    · exact h
    · linarith [h.1, h.2]
  · rintro ⟨hx, hy⟩
    exact ⟨add_pos hx hy, mul_pos hx hy⟩

 
theorem frozen_pos_iff {a b r s : ℝ} (htr : r + s = 1) (hnm : r * s = -1) :
    (0 < 2 * a + b ∧ 0 < a * a + a * b - b * b) ↔
      (0 < a + b * r ∧ 0 < a + b * s) := by
  have ht : (a + b * r) + (a + b * s) = 2 * a + b := by
    linear_combination b * htr
  have hn : (a + b * r) * (a + b * s) = a * a + a * b - b * b := by
    linear_combination (a * b) * htr + (b * b) * hnm
  rw [← ht, ← hn]
  exact positive_trace_norm_iff

private abbrev GZ := QuadraticAlgebra ℤ 1 1
private abbrev GQ := QuadraticAlgebra ℚ 1 1

def toRat : GZ →+* GQ where
  toFun z := ⟨(z.re : ℚ), (z.im : ℚ)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' x y := by ext <;> simp
  map_mul' x y := by
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

theorem norm_toRat (z : GZ) :
    QuadraticAlgebra.norm (toRat z) = ((QuadraticAlgebra.norm z : ℤ) : ℚ) := by
  simp [QuadraticAlgebra.norm_def, toRat]

 
theorem exists_euclidean_remainder (x y : GZ)
    (hy : QuadraticAlgebra.norm y ≠ 0) :
    ∃ q : GZ, |QuadraticAlgebra.norm (x - y * q)| < |QuadraticAlgebra.norm y| := by
  have hyq : QuadraticAlgebra.norm (toRat y) ≠ 0 := by
    rw [norm_toRat]
    exact_mod_cast hy
  obtain ⟨u, hu⟩ := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (isUnit_iff_ne_zero.mpr hyq)
  let d : GQ := toRat x * ↑u⁻¹
  have hd : toRat y * d = toRat x := by
    dsimp [d]
    rw [← hu, mul_left_comm]
    simp
  obtain ⟨m,n,hr⟩ := exists_norm_small d.re d.im
  let q : GZ := ⟨m,n⟩
  have he : d - toRat q =
      (⟨d.re - (m : ℚ), d.im - (n : ℚ)⟩ : GQ) := by
    ext <;> simp [toRat, q]
  have hs : |QuadraticAlgebra.norm (d - toRat q)| < 1 := he ▸ hr
  have habs : 0 < |QuadraticAlgebra.norm (toRat y)| := abs_pos.mpr hyq
  have hh : |QuadraticAlgebra.norm (toRat (x - y * q))| <
      |QuadraticAlgebra.norm (toRat y)| := by
    rw [map_sub, map_mul, ← hd, ← mul_sub, map_mul, abs_mul]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hs habs
  rw [norm_toRat, norm_toRat] at hh
  exact ⟨q, by exact_mod_cast hh⟩

theorem discr_not_square : ¬ IsSquare (QuadraticAlgebra.discr (1 : ℤ) 1) := by
  rintro ⟨z, hz⟩
  change (5 : ℤ) = z * z at hz
  have hz' := congrArg (fun a : ℤ => (a : ZMod 3)) hz
  have impossible : ∀ a : ZMod 3, (5 : ZMod 3) ≠ a * a := by decide
  exact impossible _ (by push_cast at hz'; exact hz')

theorem norm_ne_zero {z : GZ} (hz : z ≠ 0) : QuadraticAlgebra.norm z ≠ 0 := by
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  exact mem_nonZeroDivisors_iff_ne_zero.mp
    (QuadraticAlgebra.norm_mem_nonZeroDivisors_iff.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr hz))

 
theorem golden_principal_ideals : IsPrincipalIdealRing GZ := by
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

private def phiUnit : GZˣ :=
  ⟨⟨0, 1⟩, ⟨-1, 1⟩,
    by ext <;> norm_num [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one],
    by ext <;> norm_num [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]⟩

private theorem phiUnit_norm : QuadraticAlgebra.norm (phiUnit : GZ) = -1 := by
  rw [QuadraticAlgebra.norm_def]
  change (0 : ℤ) * 0 + 1 * 0 * 1 - 1 * 1 * 1 = -1
  norm_num

private def tr (z : GZ) := 2 * z.re + z.im

private theorem tr_ne_zero_of_norm_pos {z : GZ} (h : 0 < QuadraticAlgebra.norm z) :
    tr z ≠ 0 := by
  intro hz
  unfold tr at hz
  rw [QuadraticAlgebra.norm_def] at h
  nlinarith [sq_nonneg z.im, sq_nonneg (2 * z.re + z.im), congrArg (fun t : ℤ => t ^ 2) hz]

 
theorem exists_totally_positive_unit_mul (z : GZ) (hz : z ≠ 0) :
    ∃ u : GZˣ, 0 < tr ((u : GZ) * z) ∧ 0 < QuadraticAlgebra.norm ((u : GZ) * z) := by
  obtain ⟨v, hv⟩ : ∃ v : GZˣ, 0 < QuadraticAlgebra.norm ((v : GZ) * z) := by
    rcases lt_or_gt_of_ne (norm_ne_zero hz) with hn | hn
    · refine ⟨phiUnit, ?_⟩
      rw [map_mul, phiUnit_norm]
      simpa using neg_pos.mpr hn
    · exact ⟨1, by simpa using hn⟩
  rcases lt_or_gt_of_ne (tr_ne_zero_of_norm_pos hv) with ht | ht
  · refine ⟨-v, ?_, ?_⟩
    · change 0 < tr (-(v : GZ) * z)
      rw [neg_mul]
      unfold tr at ht ⊢
      simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]
      linarith
    · change 0 < QuadraticAlgebra.norm (-(v : GZ) * z)
      rw [neg_mul, QuadraticAlgebra.norm_neg]
      exact hv
  · exact ⟨v, ht, hv⟩

private theorem fundamental_discr : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (1 : ℤ) 1) := by
  change Int.IsFundamentalDiscr 5
  apply Int.isFundamentalDiscr_iff_squarefree.mpr
  exact Or.inl ⟨by decide, Int.squarefree_natAbs.mp Nat.prime_five.squarefree⟩

local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 1)) :=
  ⟨fun h => discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩

 
noncomputable def golden_order_equiv_ringOfIntegers : GZ ≃ₐ[ℤ] NumberField.RingOfIntegers GQ :=
  QuadraticAlgebra.Int.algEquivIntegralClosure fundamental_discr

 
theorem exists_totally_positive_prime_generator (I : Ideal GZ)
    (hI : I.IsPrime) (h0 : I ≠ ⊥) :
    ∃ p : GZ, Prime p ∧ 0 < tr p ∧ 0 < QuadraticAlgebra.norm p ∧
      Ideal.span ({p} : Set GZ) = I := by
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  let : IsPrincipalIdealRing GZ := golden_principal_ideals
  let hpr : I.IsPrincipal := inferInstance
  obtain ⟨g, hg⟩ := hpr.principal
  change I = Ideal.span ({g} : Set GZ) at hg
  have hg0 : g ≠ 0 := by rintro rfl; exact h0 (hg.trans Ideal.span_singleton_zero)
  obtain ⟨u, hut, hun⟩ := exists_totally_positive_unit_mul g hg0
  have hs : Ideal.span ({(u : GZ) * g} : Set GZ) = I :=
    (Ideal.span_singleton_eq_span_singleton.mpr
      (associated_unit_mul_left g (u : GZ) u.isUnit)).trans hg.symm
  have hpg : (u : GZ) * g ≠ 0 := mul_ne_zero u.ne_zero hg0
  exact ⟨(u : GZ) * g, (Ideal.span_singleton_prime hpg).mp (hs.symm ▸ hI), hut, hun, hs⟩

private def TP (z : GZ) := 0 < tr z ∧ 0 < QuadraticAlgebra.norm z
private noncomputable def atRoot (r : ℝ) (x : GZ) : ℝ :=
  (x.re : ℝ) + (x.im : ℝ) * r

private theorem atRoot_mul (r : ℝ) (hr : r * r = 1 + r) (x y : GZ) :
    atRoot r (x * y) = atRoot r x * atRoot r y := by
  simp only [atRoot, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, one_mul,
    Int.cast_mul, Int.cast_add]
  linear_combination -((x.im : ℝ) * (y.im : ℝ)) * hr

private theorem tp_iff_roots (r s : ℝ) (h1 : r + s = 1) (h2 : r * s = -1) (x : GZ) :
    TP x ↔ (0 < atRoot r x ∧ 0 < atRoot s x) := by
  unfold TP tr atRoot
  simp only [QuadraticAlgebra.norm_def, one_mul, ← Int.cast_pos (R := ℝ),
    Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
  exact frozen_pos_iff h1 h2

private theorem tp_of_mul_right (x y : GZ) (hxy : TP (x * y)) (hy : TP y) : TP x := by
  let r : ℝ := (1 + Real.sqrt 5) / 2
  let s : ℝ := (1 - Real.sqrt 5) / 2
  have h1 : r + s = 1 := by dsimp [r,s]; ring
  have h2 : r * s = -1 := by
    dsimp [r,s]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hr : r * r = 1 + r := by linear_combination r * h1 - h2
  have hs : s * s = 1 + s := by linear_combination s * h1 - h2
  have hxy' := (tp_iff_roots r s h1 h2 _).mp hxy
  have hy' := (tp_iff_roots r s h1 h2 _).mp hy
  rw [atRoot_mul r hr, atRoot_mul s hs] at hxy'
  exact (tp_iff_roots r s h1 h2 x).mpr
    ⟨pos_of_mul_pos_left hxy'.1 hy'.1.le, pos_of_mul_pos_left hxy'.2 hy'.2.le⟩

 

theorem positive_two_prime_ideal_factors {z : GZ} (hz : TP z) {I J : Ideal GZ}
    (hI : I.IsPrime) (hI0 : I ≠ ⊥) (hJ : J.IsPrime) (hJ0 : J ≠ ⊥)
    (hprod : Ideal.span ({z} : Set GZ) = I * J) :
    ∃ a b : GZ, Prime a ∧ Prime b ∧ TP a ∧ TP b ∧ z = a * b := by
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  obtain ⟨p, hp, _, _, hps⟩ := exists_totally_positive_prime_generator I hI hI0
  obtain ⟨q, hq, hqt, hqn, hqs⟩ := exists_totally_positive_prime_generator J hJ hJ0
  have hspan : Ideal.span ({p * q} : Set GZ) = Ideal.span ({z} : Set GZ) := by
    rw [← Ideal.span_singleton_mul_span_singleton, hps, hqs, hprod]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  let a := p * (u : GZ)
  have eqz : z = a * q := by
    rw [← hu]
    dsimp [a]
    ac_rfl
  have ha : Prime a := (associated_mul_unit_left p (u : GZ) u.isUnit).symm.prime hp
  have hqp : TP q := ⟨hqt,hqn⟩
  exact ⟨a, q, ha, hq, tp_of_mul_right a q (eqz ▸ hz) hqp, hqp, eqz⟩

 


def AnalyticRepresentation : Prop :=
  ∃ N : ℕ, ∀ z : GZ, TP z → (N : ℤ) ≤ QuadraticAlgebra.norm z →
    ∃ p q : GZ, TP p ∧ TP q ∧
      (Ideal.span ({p} : Set GZ)).IsPrime ∧
      ((Ideal.span ({q} : Set GZ)).IsPrime ∨
       ∃ I J : Ideal GZ, I.IsPrime ∧ I ≠ ⊥ ∧ J.IsPrime ∧ J ≠ ⊥ ∧
          Ideal.span ({q} : Set GZ) = I * J) ∧
      p + q = z

private theorem TP.ne_zero {z : GZ} (hz : TP z) : z ≠ 0 := by
  have h := hz.2
  rintro rfl
  simp at h

 
theorem frozen_hinz_of_analytic_representation (h : AnalyticRepresentation) :
    ∃ N : ℕ, ∀ z : QuadraticAlgebra ℤ 1 1,
      0 < 2 * z.re + z.im → 0 < QuadraticAlgebra.norm z →
      (N : ℤ) ≤ QuadraticAlgebra.norm z →
      ∃ p q : QuadraticAlgebra ℤ 1 1,
        Prime p ∧ 0 < 2 * p.re + p.im ∧ 0 < QuadraticAlgebra.norm p ∧
        0 < 2 * q.re + q.im ∧ 0 < QuadraticAlgebra.norm q ∧
        (Prime q ∨ ∃ a b : QuadraticAlgebra ℤ 1 1,
          Prime a ∧ Prime b ∧
          0 < 2 * a.re + a.im ∧ 0 < QuadraticAlgebra.norm a ∧
          0 < 2 * b.re + b.im ∧ 0 < QuadraticAlgebra.norm b ∧ q = a * b) ∧
        p + q = z := by
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun z ht hn hsize => ?_⟩
  obtain ⟨p,q,hp,hq,hpi,hqi,heq⟩ := hN z ⟨ht, hn⟩ hsize
  refine ⟨p,q,(Ideal.span_singleton_prime hp.ne_zero).mp hpi,hp.1,hp.2,hq.1,hq.2,?_,heq⟩
  rcases hqi with hqI | ⟨I,J,hI,hI0,hJ,hJ0,hprod⟩
  · exact Or.inl ((Ideal.span_singleton_prime hq.ne_zero).mp hqI)
  · obtain ⟨a,b,ha,hb,hat,hbt,hab⟩ := positive_two_prime_ideal_factors hq hI hI0 hJ hJ0 hprod
    exact Or.inr ⟨a,b,ha,hb,hat.1,hat.2,hbt.1,hbt.2,hab⟩

private theorem norm_one_first_embedding_gap_aux {t u : ℝ} {n : ℤ}
    (htt : 1 < t) (hu : 0 < u) (hprod : t * u = 1) (hsum : (n : ℝ) = t + u) :
    2 < t := by
  have hu1 : u < 1 := by
    nlinarith [mul_pos (sub_pos.mpr htt) hu]
  have ht : 0 < t := by linarith
  have hmul : 0 < t * (t + u - 2) := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt htt))]
  have hsum2 : 2 < t + u := by
    have hh := pos_of_mul_pos_right hmul ht.le
    linarith
  have hn : (2 : ℤ) < n := by exact_mod_cast (show (2 : ℝ) < (n : ℝ) by linarith)
  have hn3 : (3 : ℤ) ≤ n := by omega
  have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  linarith

 

theorem positive_norm_one_embedding_gap {r s : ℝ} (h1 : r + s = 1) (h2 : r * s = -1)
    (x : GZ) (hx : TP x) (hn : QuadraticAlgebra.norm x = 1) (ht : 1 < atRoot r x) :
    2 < atRoot r x := by
  have hx' := (tp_iff_roots r s h1 h2 x).mp hx
  have hsum : (tr x : ℝ) = atRoot r x + atRoot s x := by
    simp only [tr, atRoot, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -(x.im : ℝ) * h1
  have hnorm : ((QuadraticAlgebra.norm x : ℤ) : ℝ) = atRoot r x * atRoot s x := by
    simp only [QuadraticAlgebra.norm_def, atRoot, one_mul, Int.cast_add, Int.cast_mul, Int.cast_sub]
    linear_combination -((x.re : ℝ) * (x.im : ℝ)) * h1 -
      ((x.im : ℝ) * (x.im : ℝ)) * h2
  rw [hn, Int.cast_one] at hnorm
  exact norm_one_first_embedding_gap_aux ht hx'.2 hnorm.symm hsum

 
theorem ordered_positive_units_double {r s : ℝ} (h1 : r + s = 1) (h2 : r * s = -1)
    (u v : GZˣ) (hu : TP (u : GZ)) (hv : TP (v : GZ))
    (hlt : atRoot r (u : GZ) < atRoot r (v : GZ)) :
    2 * atRoot r (u : GZ) < atRoot r (v : GZ) := by
  let w : GZ := (v : GZ) * ↑u⁻¹
  have hw : w * (u : GZ) = (v : GZ) := by simp [w, mul_assoc]
  have hwp : TP w := tp_of_mul_right _ _ (hw.symm ▸ hv) hu
  have hwU : IsUnit w := v.isUnit.mul u⁻¹.isUnit
  have hnorm := Int.isUnit_iff_abs_eq.mp (hwU.map QuadraticAlgebra.norm)
  rw [abs_of_pos hwp.2] at hnorm
  have hr : r * r = 1 + r := by linear_combination r * h1 - h2
  have hval : atRoot r w * atRoot r (u : GZ) = atRoot r (v : GZ) := by
    rw [← atRoot_mul r hr, hw]
  have hupos := ((tp_iff_roots r s h1 h2 _).mp hu).1
  have hw1 : 1 < atRoot r w := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h hupos.le
    rw [hval, one_mul] at hh
    exact (not_le_of_gt hlt) hh
  have hh := mul_lt_mul_of_pos_right
    (positive_norm_one_embedding_gap h1 h2 w hwp hnorm hw1) hupos
  rwa [hval] at hh

 

theorem finite_geometric_spacing {A B : ℝ} (S : Finset ℝ) (hS : S.Nonempty)
    (hbox : ∀ x ∈ S, A ≤ x ∧ x ≤ B)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → 2 * x ≤ y) :
    (2 : ℝ) ^ (S.card - 1) * A ≤ B := by
  let f : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have hf (i : Fin S.card) : f i ∈ S := S.orderEmbOfFin_mem rfl i
  have hpow : ∀ (j : ℕ) (hj : j < S.card), (2 : ℝ) ^ j * A ≤ f ⟨j,hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      simpa using (hbox _ (hf ⟨0,hj⟩)).1
    | succ j ih =>
      intro hj
      have hj' : j < S.card := by omega
      let i : Fin S.card := ⟨j,hj'⟩
      let k : Fin S.card := ⟨j+1,hj⟩
      have hik : i < k := Nat.lt_succ_self j
      calc
        (2 : ℝ) ^ (j+1) * A = 2 * ((2 : ℝ) ^ j * A) := by rw [pow_succ]; ring
        _ ≤ 2 * f i := mul_le_mul_of_nonneg_left (ih hj') (by norm_num)
        _ ≤ f k := hsep _ (hf i) _ (hf k) (f.strictMono hik)
  have hc : 0 < S.card := Finset.card_pos.mpr hS
  have hj : S.card - 1 < S.card := by omega
  exact (hpow _ hj).trans (hbox _ (hf ⟨_,hj⟩)).2

private theorem norm_cast_eq_roots {r s : ℝ} (h1 : r + s = 1) (h2 : r * s = -1)
    (x : GZ) :
    ((QuadraticAlgebra.norm x : ℤ) : ℝ) = atRoot r x * atRoot s x := by
  simp only [QuadraticAlgebra.norm_def, atRoot, one_mul, Int.cast_add, Int.cast_mul, Int.cast_sub]
  linear_combination -((x.re : ℝ) * (x.im : ℝ)) * h1 -
    ((x.im : ℝ) * (x.im : ℝ)) * h2

private theorem atRoot_injective {r s : ℝ} (h1 : r + s = 1) (h2 : r * s = -1) :
    Function.Injective (atRoot r) := by
  intro x y hxy
  have hz : atRoot r (x - y) = 0 := by
    simp only [atRoot, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, Int.cast_sub] at hxy ⊢
    linear_combination hxy
  have hn : ((QuadraticAlgebra.norm (x - y) : ℤ) : ℝ) = 0 := by
    rw [norm_cast_eq_roots h1 h2, hz, zero_mul]
  have hn' : QuadraticAlgebra.norm (x - y) = 0 := by exact_mod_cast hn
  exact sub_eq_zero.mp (by by_contra h; exact norm_ne_zero h hn')

 

theorem positive_units_in_box_count {r s : ℝ} (h1 : r + s = 1) (h2 : r * s = -1)
    (z : GZ) (hz : TP z) (U : Finset GZˣ) (hne : U.Nonempty)
    (hU : ∀ u ∈ U, TP (u : GZ) ∧
      atRoot r (u : GZ) < atRoot r z ∧ atRoot s (u : GZ) < atRoot s z) :
    (2 : ℝ) ^ (U.card - 1) ≤ ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  let e : GZˣ ↪ ℝ := ⟨fun u => atRoot r (u : GZ), fun x y h =>
    Units.ext (atRoot_injective h1 h2 h)⟩
  have hzs := ((tp_iff_roots r s h1 h2 z).mp hz).2
  have hgeom := finite_geometric_spacing (A := (atRoot s z)⁻¹) (B := atRoot r z)
    (U.map e) hne.map (by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hutp, hur, hus⟩ := hU u hu
      have huabs := Int.isUnit_iff_abs_eq.mp (u.isUnit.map QuadraticAlgebra.norm)
      rw [abs_of_pos hutp.2] at huabs
      have hunit := norm_cast_eq_roots h1 h2 (u : GZ)
      rw [huabs, Int.cast_one] at hunit
      have hup := ((tp_iff_roots r s h1 h2 _).mp hutp).1
      refine ⟨?_, hur.le⟩
      change (atRoot s z)⁻¹ ≤ atRoot r (u : GZ)
      rw [← one_div, div_le_iff₀ hzs]
      exact hunit.trans_le (mul_le_mul_of_nonneg_left hus.le hup.le)) (by
      intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      exact (ordered_positive_units_double h1 h2 u v (hU u hu).1 (hU v hv).1 hxy).le)
  rw [Finset.card_map] at hgeom
  have h := mul_le_mul_of_nonneg_right hgeom hzs.le
  rw [mul_assoc, inv_mul_cancel₀ hzs.ne', mul_one, ← norm_cast_eq_roots h1 h2] at h
  exact h

 
theorem weighted_sieve_error_sq {ι : Type*} (S : Finset ι) (w err : ι → ℝ)
    (herr : ∀ i ∈ S, 0 ≤ err i) :
    (∑ i ∈ S, w i * err i) ^ 2 ≤ (∑ i ∈ S, err i) * ∑ i ∈ S, w i ^ 2 * err i := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S herr
    (fun i hi => mul_nonneg (sq_nonneg _) (herr i hi)) (fun i _ => ?_)
  exact le_of_eq (by ring)

 
theorem no_golden_ideal_of_norm_two (I : Ideal GZ) : Nat.card (GZ ⧸ I) ≠ 2 := by
  classical
  intro hn
  let R := GZ ⧸ I
  have h01 : (0 : R) ≠ 1 := by
    intro h
    have hs : Subsingleton R := subsingleton_of_zero_eq_one h
    have hcard : Nat.card R ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr hs
    change Nat.card R = 2 at hn
    omega
  have hu := (Nat.card_eq_two_iff' (0 : R)).mp hn
  have hcases (x : R) : x = 0 ∨ x = 1 := by
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr (hu.unique hx (Ne.symm h01))
  let φ : GZ := ⟨0, 1⟩
  have hφ : φ * φ = 1 + φ := by
    ext <;> norm_num [φ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  let w : R := Ideal.Quotient.mk I φ
  have hw : w * w = 1 + w := by
    simpa only [w, map_mul, map_add, map_one] using congrArg (Ideal.Quotient.mk I) hφ
  rcases hcases w with h | h
  · exact h01 (by simpa [h] using hw)
  · have hh : (1 : R) + 0 = 1 + 1 := by simpa [h] using hw
    exact h01 (add_left_cancel hh)

private noncomputable def atRootMonoidHom (r : ℝ) (hr : r * r = 1 + r) : GZ →* ℝ where
  toFun := atRoot r
  map_one' := by simp [atRoot, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' := atRoot_mul r hr

private theorem atRoot_unit_zpow (r : ℝ) (hr : r * r = 1 + r) (u : GZˣ) (n : ℤ) :
    atRoot r ((u ^ n : GZˣ) : GZ) = atRoot r (u : GZ) ^ n := by
  let f := Units.map (atRootMonoidHom r hr)
  change ((f (u ^ n) : ℝˣ) : ℝ) = ((f u : ℝˣ) : ℝ) ^ n
  rw [map_zpow, Units.val_zpow_eq_zpow_val]

 


theorem balance_first_embedding {r : ℝ} (hr : r * r = 1 + r) (u : GZˣ)
    (hu : 1 < atRoot r (u : GZ)) (z : GZ) (hz : 0 < atRoot r z) {d : ℝ} (hd : 0 < d) :
    ∃ n : ℤ, d < atRoot r (((u ^ n : GZˣ) : GZ) * z) ∧
      atRoot r (((u ^ n : GZˣ) : GZ) * z) ≤ atRoot r (u : GZ) * d := by
  obtain ⟨n, hn₁, hn₂⟩ := exists_mem_Ico_zpow (div_pos hd hz) hu
  refine ⟨n+1, ?_, ?_⟩
  · rw [atRoot_mul r hr, atRoot_unit_zpow r hr]
    exact (div_lt_iff₀ hz).mp hn₂
  · rw [atRoot_mul r hr, atRoot_unit_zpow r hr,
      zpow_add₀ (ne_of_gt (zero_lt_one.trans hu)), zpow_one]
    have h := (le_div_iff₀ hz).mp hn₁
    calc
      _ = atRoot r (u : GZ) * (atRoot r (u : GZ) ^ n * atRoot r z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (zero_lt_one.trans hu).le

 
theorem balanced_nonzero_positive_box {r s : ℝ} (h1 : r + s = 1) (h2 : r * s = -1)
    (u : GZˣ) (hu : TP (u : GZ)) (hu1 : 1 < atRoot r (u : GZ))
    (z : GZ) (hz : TP z) :
    let d : ℝ := Real.sqrt ((QuadraticAlgebra.norm z : ℤ) : ℝ)
    ∃ v : GZˣ, TP ((v : GZ) * z) ∧ QuadraticAlgebra.norm ((v : GZ) * z) = QuadraticAlgebra.norm z ∧
      d < atRoot r ((v : GZ) * z) ∧ atRoot r ((v : GZ) * z) ≤ atRoot r (u : GZ) * d ∧
      d / atRoot r (u : GZ) ≤ atRoot s ((v : GZ) * z) ∧ atRoot s ((v : GZ) * z) < d := by
  dsimp only
  let t : ℝ := ((QuadraticAlgebra.norm z : ℤ) : ℝ)
  let d := Real.sqrt t
  have ht : 0 < t := by
    dsimp [t]
    exact_mod_cast hz.2
  have hd : 0 < d := Real.sqrt_pos.mpr ht
  have hd2 : d*d = t := Real.mul_self_sqrt ht.le
  have hr : r * r = 1 + r := by linear_combination r * h1 - h2
  have hs : s * s = 1 + s := by linear_combination s * h1 - h2
  have hz' := (tp_iff_roots r s h1 h2 z).mp hz
  have hu' := (tp_iff_roots r s h1 h2 _).mp hu
  obtain ⟨n, hlow, hhigh⟩ := balance_first_embedding hr u hu1 z hz'.1 hd
  let v : GZˣ := u ^ n
  let x := atRoot r ((v : GZ) * z)
  let y := atRoot s ((v : GZ) * z)
  have hy : 0 < y := by
    dsimp [y,v]
    rw [atRoot_mul s hs, atRoot_unit_zpow s hs]
    exact mul_pos (zpow_pos hu'.2 _) hz'.2
  have hn := Int.isUnit_iff_abs_eq.mp (u.isUnit.map QuadraticAlgebra.norm)
  rw [abs_of_pos hu.2] at hn
  have hunit := norm_cast_eq_roots h1 h2 (u : GZ)
  rw [hn, Int.cast_one] at hunit
  have hxy : x*y = t := by
    dsimp [x,y,v]
    rw [atRoot_mul r hr, atRoot_mul s hs, atRoot_unit_zpow r hr, atRoot_unit_zpow s hs]
    calc
      _ = (atRoot r (u : GZ) ^ n * atRoot s (u : GZ) ^ n) * (atRoot r z * atRoot s z) := by ring
      _ = _ := by rw [← mul_zpow, ← hunit, one_zpow, one_mul, ← norm_cast_eq_roots h1 h2]
  have hnorm : QuadraticAlgebra.norm ((v : GZ) * z) = QuadraticAlgebra.norm z := by
    have hnreal := (norm_cast_eq_roots h1 h2 ((v : GZ)*z)).trans hxy
    change ((QuadraticAlgebra.norm ((v : GZ)*z) : ℤ) : ℝ) =
      ((QuadraticAlgebra.norm z : ℤ) : ℝ) at hnreal
    exact_mod_cast hnreal
  have htp := (tp_iff_roots r s h1 h2 ((v : GZ)*z)).mpr ⟨hd.trans hlow, hy⟩
  refine ⟨v, htp, hnorm, hlow, hhigh, ?_, ?_⟩
  · apply (div_le_iff₀ hu'.1).mpr
    apply (mul_le_mul_iff_right₀ hd).mp
    calc
      d*d = x*y := hd2.trans hxy.symm
      _ ≤ (atRoot r (u : GZ) * d)*y := mul_le_mul_of_nonneg_right hhigh hy.le
      _ = _ := by ring
  · change y < d
    apply (mul_lt_mul_iff_right₀ hd).mp
    calc
      d*y < x*y := mul_lt_mul_of_pos_right (show d < x from hlow) hy
      _ = d*d := hxy.trans hd2.symm

 
def goldenTracePair (z : GQ) : ℚ × ℚ :=
  (2 * z.re + z.im, z.re + 3 * z.im)

 
theorem golden_norm_trace_pair (z : GQ) :
    5 * QuadraticAlgebra.norm z =
      (goldenTracePair z).1 ^ 2 + (goldenTracePair z).1 * (goldenTracePair z).2 -
        (goldenTracePair z).2 ^ 2 := by
  simp only [QuadraticAlgebra.norm_def, goldenTracePair, one_mul]
  ring

private theorem abs_mul_le_of_le_max (a b : ℚ) :
    |a*b| ≤ (max |a| |b|) ^ 2 := by
  rw [abs_mul, pow_two]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _)
    ((abs_nonneg a).trans (le_max_left _ _))

 
theorem golden_trace_pair_bound (z : GQ) :
    5 * |QuadraticAlgebra.norm z| ≤
      3 * (max |(goldenTracePair z).1| |(goldenTracePair z).2|) ^ 2 := by
  let a := (goldenTracePair z).1
  let b := (goldenTracePair z).2
  let M := max |a| |b|
  have ha : |a^2| ≤ M^2 := by
    rw [pow_two a, abs_mul, pow_two M]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _)
      ((abs_nonneg a).trans (le_max_left _ _))
  have hb : |b^2| ≤ M^2 := by
    rw [pow_two b, abs_mul, pow_two M]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _)
      ((abs_nonneg b).trans (le_max_right _ _))
  have hab : |a*b| ≤ M^2 := abs_mul_le_of_le_max a b
  calc
    _ = |5 * QuadraticAlgebra.norm z| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 5)]
    _ = |a^2 + a*b - b^2| := congrArg abs (golden_norm_trace_pair z)
    _ ≤ |a^2 + a*b| + |b^2| := abs_sub _ _
    _ ≤ (|a^2| + |a*b|) + |b^2| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 3 * M^2 := by linarith only [ha,hb,hab]

 

theorem trace_frequency_separation (Q : ℚ) (hQ : 0 < Q) (z : GQ) (d w : GZ)
    (hw : w ≠ 0) (hd : (|(QuadraticAlgebra.norm d : ℤ)| : ℚ) ≤ 5 * Q^2)
    (hdz : toRat d * z = toRat w) :
    1 / (2 * Q) ≤ max |(goldenTracePair z).1| |(goldenTracePair z).2| := by
  let M := max |(goldenTracePair z).1| |(goldenTracePair z).2|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hwN : (1 : ℤ) ≤ |QuadraticAlgebra.norm w| := by
    have h := abs_pos.mpr (norm_ne_zero hw)
    omega
  have hwQ : (1 : ℚ) ≤ |((QuadraticAlgebra.norm w : ℤ) : ℚ)| := by exact_mod_cast hwN
  have hn := congrArg QuadraticAlgebra.norm hdz
  rw [map_mul, norm_toRat, norm_toRat] at hn
  have hone : (1 : ℚ) ≤ 5 * Q^2 * |QuadraticAlgebra.norm z| := by
    rw [← hn, abs_mul] at hwQ
    exact hwQ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (abs_nonneg _))
  have hbig : (1 : ℚ) ≤ 3 * (Q * M)^2 := calc
    _ ≤ 5 * Q^2 * |QuadraticAlgebra.norm z| := hone
    _ = Q^2 * (5 * |QuadraticAlgebra.norm z|) := by ring
    _ ≤ Q^2 * (3 * M^2) :=
      mul_le_mul_of_nonneg_left (golden_trace_pair_bound z) (sq_nonneg _)
    _ = _ := by ring
  change 1 / (2 * Q) ≤ M
  by_contra! h
  have ht : Q*M < 1/2 := by
    have h' := (lt_div_iff₀ (by positivity : 0 < (2 : ℚ) * Q)).mp h
    linarith only [show 2 * (Q*M) < 1 by simpa [mul_assoc, mul_left_comm, mul_comm] using h']
  have hqm : 0 ≤ Q*M := mul_nonneg hQ.le hM
  have hsq : (Q*M)^2 < (1/2 : ℚ)^2 :=
    (sq_lt_sq₀ hqm (by norm_num)).mpr ht
  nlinarith only [hbig,hsq]

def differentGenerator : GZ := ⟨-1, 2⟩
private def traceShift (m n : ℤ) : GQ :=
  ⟨(3 * (m : ℚ) - (n : ℚ)) / 5, (2 * (n : ℚ) - (m : ℚ)) / 5⟩

private theorem tracePair_shift (m n : ℤ) : goldenTracePair (traceShift m n) = ((m:ℚ),(n:ℚ)) := by
  simp only [goldenTracePair, traceShift, Prod.mk.injEq]
  constructor <;> ring

private theorem tracePair_sub (x y : GQ) :
    goldenTracePair (x-y) =
      ((goldenTracePair x).1-(goldenTracePair y).1, (goldenTracePair x).2-(goldenTracePair y).2) := by
  simp only [goldenTracePair, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, Prod.mk.injEq]
  constructor <;> ring

private theorem different_mul_traceShift (m n : ℤ) :
    toRat differentGenerator * traceShift m n = toRat ⟨n-m,m⟩ := by
  ext <;> simp [toRat, differentGenerator, traceShift] <;> ring

private theorem different_norm : QuadraticAlgebra.norm differentGenerator = -5 := by
  rw [QuadraticAlgebra.norm_def]
  decide

 

theorem trace_frequency_torus_separation (Q : ℚ) (hQ : 0 < Q) (z : GQ) (d w : GZ)
    (hd0 : d ≠ 0) (hd : (|(QuadraticAlgebra.norm d : ℤ)| : ℚ) ≤ Q^2)
    (hdz : toRat (d * differentGenerator) * z = toRat w)
    (m n : ℤ) (hz : goldenTracePair z ≠ ((m:ℚ),(n:ℚ))) :
    1 / (2 * Q) ≤ max |(goldenTracePair z).1 - (m:ℚ)| |(goldenTracePair z).2 - (n:ℚ)| := by
  let v : GZ := ⟨n-m,m⟩
  have hmul : toRat (d * differentGenerator) * (z - traceShift m n) = toRat (w - d*v) := by
    rw [mul_sub, hdz, map_sub, map_mul toRat d differentGenerator, mul_assoc,
      different_mul_traceShift, map_mul]
  have hz' : z - traceShift m n ≠ 0 := by
    intro h
    exact hz ((congrArg goldenTracePair (sub_eq_zero.mp h)).trans (tracePair_shift m n))
  have hdN : QuadraticAlgebra.norm (d * differentGenerator) ≠ 0 := by
    rw [map_mul, different_norm]
    exact mul_ne_zero (norm_ne_zero hd0) (by norm_num)
  have hdq : toRat (d * differentGenerator) ≠ 0 := by
    intro h
    apply hdN
    have hh := congrArg QuadraticAlgebra.norm h
    rw [norm_toRat, QuadraticAlgebra.norm_zero] at hh
    exact_mod_cast hh
  have hw : w-d*v ≠ 0 := by
    intro h
    rw [h, map_zero] at hmul
    exact hz' ((mul_eq_zero.mp hmul).resolve_left hdq)
  have hmax : (|(QuadraticAlgebra.norm (d * differentGenerator) : ℤ)| : ℚ) ≤ 5 * Q^2 := by
    rw [map_mul, different_norm, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
      abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 5), mul_comm]
    exact mul_le_mul_of_nonneg_left hd (by norm_num)
  simpa only [tracePair_sub, tracePair_shift] using
    trace_frequency_separation Q hQ (z - traceShift m n) (d*differentGenerator) (w-d*v) hw hmax hmul

private theorem tracePair_injective : Function.Injective goldenTracePair := by
  intro x y h
  have hp := congrArg Prod.fst h
  have hq := congrArg Prod.snd h
  simp only [goldenTracePair] at hp hq
  ext <;> linarith only [hp,hq]

theorem toRat_injective : Function.Injective toRat := by
  intro x y h
  have hp := congrArg QuadraticAlgebra.re h
  have hq := congrArg QuadraticAlgebra.im h
  change (x.re : ℚ) = (y.re : ℚ) at hp
  change (x.im : ℚ) = (y.im : ℚ) at hq
  ext
  · exact_mod_cast hp
  · exact_mod_cast hq

 
theorem trace_frequency_pair_separation (Q : ℚ) (hQ : 0 < Q) (z₁ z₂ : GQ)
    (d₁ d₂ a₁ a₂ : GZ) (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0)
    (hN₁ : |((QuadraticAlgebra.norm d₁ : ℤ) : ℚ)| ≤ Q)
    (hN₂ : |((QuadraticAlgebra.norm d₂ : ℤ) : ℚ)| ≤ Q)
    (ha₁ : toRat (d₁ * differentGenerator) * z₁ = toRat a₁)
    (ha₂ : toRat (d₂ * differentGenerator) * z₂ = toRat a₂)
    (hne : ¬ d₁*d₂ ∣ d₂*a₁ - d₁*a₂) (m n : ℤ) :
    1 / (2 * Q) ≤
      max |(goldenTracePair z₁).1 - (goldenTracePair z₂).1 - (m:ℚ)|
        |(goldenTracePair z₁).2 - (goldenTracePair z₂).2 - (n:ℚ)| := by
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  let d := d₁*d₂
  let w := d₂*a₁-d₁*a₂
  have hd : d ≠ 0 := mul_ne_zero h₁ h₂
  have hnorm : |((QuadraticAlgebra.norm d : ℤ) : ℚ)| ≤ Q^2 := by
    change |((QuadraticAlgebra.norm (d₁*d₂) : ℤ) : ℚ)| ≤ Q^2
    rw [map_mul, Int.cast_mul, abs_mul, pow_two]
    exact mul_le_mul hN₁ hN₂ (abs_nonneg _) hQ.le
  have hclear : toRat (d*differentGenerator)*(z₁-z₂) = toRat w := by
    dsimp [d,w]
    simp only [map_mul, map_sub] at ha₁ ha₂ ⊢
    calc
      _ = toRat d₂ * (toRat d₁ * toRat differentGenerator * z₁) -
          toRat d₁ * (toRat d₂ * toRat differentGenerator * z₂) := by ring
      _ = _ := by rw [ha₁,ha₂]
  have hz : goldenTracePair (z₁-z₂) ≠ ((m:ℚ),(n:ℚ)) := by
    intro h
    have heq := tracePair_injective (h.trans (tracePair_shift m n).symm)
    rw [heq, map_mul toRat d differentGenerator, mul_assoc, different_mul_traceShift,
      ← map_mul] at hclear
    exact hne ⟨⟨n-m,m⟩, (toRat_injective hclear).symm⟩
  simpa only [tracePair_sub] using
    trace_frequency_torus_separation Q hQ (z₁-z₂) d w hd hnorm hclear m n hz

 
theorem primitive_distinct_denominators (d₁ d₂ a₁ a₂ : GZ)
    (h₁ : IsCoprime d₁ a₁) (h₂ : IsCoprime d₂ a₂) (hd : ¬ Associated d₁ d₂) :
    ¬ d₁*d₂ ∣ d₂*a₁-d₁*a₂ := by
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  rintro ⟨c,h⟩
  have hleft : d₁ ∣ d₂*a₁ := ⟨a₂+d₂*c, by linear_combination h⟩
  have hright : d₂ ∣ d₁*a₂ := ⟨a₁-d₁*c, by linear_combination -h⟩
  exact hd (dvd_dvd_iff_associated.mp
    ⟨h₁.dvd_of_dvd_mul_right hleft, h₂.dvd_of_dvd_mul_right hright⟩)

 
theorem distinct_residues_with_same_denominator (d a b : GZ) (hd : d ≠ 0)
    (hab : ¬ d ∣ a-b) : ¬ d*d ∣ d*a-d*b := by
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  rintro ⟨c,h⟩
  have h' : d*(a-b) = d*(d*c) := by linear_combination h
  exact hab ⟨c,mul_left_cancel₀ hd h'⟩

private theorem different_mul_trace_coords (z : GQ) :
    toRat differentGenerator * z =
      ⟨(goldenTracePair z).2 - (goldenTracePair z).1,(goldenTracePair z).1⟩ := by
  ext <;> simp [toRat, differentGenerator, goldenTracePair] <;> ring

 
theorem integral_trace_pair_iff_different_multiple (z : GQ) :
    (∃ m n : ℤ, goldenTracePair z = ((m:ℚ),(n:ℚ))) ↔
      ∃ w : GZ, toRat differentGenerator * z = toRat w := by
  constructor
  · rintro ⟨m,n,h⟩
    have hz : z = traceShift m n := tracePair_injective (h.trans (tracePair_shift m n).symm)
    exact ⟨⟨n-m,m⟩, hz.symm ▸ different_mul_traceShift m n⟩
  · rintro ⟨w,hw⟩
    rw [different_mul_trace_coords] at hw
    have hp := congrArg QuadraticAlgebra.re hw
    have hq := congrArg QuadraticAlgebra.im hw
    change (goldenTracePair z).2-(goldenTracePair z).1 = (w.re:ℚ) at hp
    change (goldenTracePair z).1 = (w.im:ℚ) at hq
    refine ⟨w.im,w.re+w.im,Prod.ext hq ?_⟩
    push_cast
    linarith only [hp,hq]

end GoldbachDot.HinzBridge

end

section
namespace GoldbachDot.GoldenGauss

variable {R : Type*} [CommRing R] [Fintype R]

 
theorem shifted_gauss_zero_of_stabilizer (χ : MulChar R ℂ) (ψ : AddChar R ℂ)
    (a : R) (u : Rˣ) (ha : a*(u:R)=a) (hu : χ (u:R) ≠ 1) :
    gaussSum χ (ψ.mulShift a) = 0 := by
  have hshift : (ψ.mulShift a).mulShift (u:R) = ψ.mulShift a := by
    ext x
    simp only [AddChar.mulShift_apply, ← mul_assoc, ha]
  have h := gaussSum_mulShift χ (ψ.mulShift a) u
  rw [hshift] at h
  exact eq_zero_of_mul_eq_self_left hu h

 

theorem finite_gauss_shift_transform (χ : MulChar R ℂ) (ψ : AddChar R ℂ)
    (hχ : ∀ a : R, ¬ IsUnit a → ∃ u : Rˣ, a*(u:R)=a ∧ χ (u:R) ≠ 1)
    (a : R) : gaussSum χ (ψ.mulShift a) = χ⁻¹ a * gaussSum χ ψ := by
  by_cases ha : IsUnit a
  · obtain ⟨u,rfl⟩ := ha
    exact gaussSum_mulShift_eq χ ψ u
  · obtain ⟨u,hu,hχu⟩ := hχ a ha
    rw [shifted_gauss_zero_of_stabilizer χ ψ a u hu hχu, MulChar.map_nonunit χ⁻¹ ha, zero_mul]

 
theorem finite_additive_parseval {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive)
    (hchar : 0 < ringChar R) (f : R → ℂ) :
    (∑ a : R, ‖∑ x : R, f x * ψ (a*x)‖^2) =
      (Fintype.card R : ℝ) * ∑ x : R, ‖f x‖^2 := by
  classical
  have hc : ((∑ a : R, ‖∑ x : R, f x * ψ (a*x)‖^2 : ℝ) : ℂ) =
      (Fintype.card R : ℂ) * ∑ x : R, ((‖f x‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hn (a : R) : ((‖∑ x : R, f x * ψ (a*x)‖^2 : ℝ) : ℂ) =
        (∑ x : R, f x * ψ (a*x)) * starRingEnd ℂ (∑ x : R, f x * ψ (a*x)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hn, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    have hswap :
        ∑ a : R, ∑ x : R, ∑ y : R,
          f x * ψ (a*x) * (starRingEnd ℂ (f y) * starRingEnd ℂ (ψ (a*y))) =
        ∑ x : R, ∑ y : R, f x * starRingEnd ℂ (f y) * ∑ a : R, ψ (a*(x-y)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [AddChar.starComp_apply hchar, AddChar.inv_apply, mul_sub, sub_eq_add_neg,
        AddChar.map_add_eq_mul]
      ring
    rw [hswap]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hterm (y : R) :
        f x * starRingEnd ℂ (f y) * ∑ a : R, ψ (a*(x-y)) =
          if y=x then (Fintype.card R : ℂ) * (f x * starRingEnd ℂ (f x)) else 0 := by
      rw [AddChar.sum_mulShift _ hψ]
      by_cases hy : y=x
      · subst hy
        simp [mul_comm]
      · simp [hy, sub_ne_zero.mpr (Ne.symm hy)]
    simp_rw [hterm]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact_mod_cast hc

 

theorem finite_gauss_norm_sq (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (hchar : 0 < ringChar R)
    (hχ : ∀ a : R, ¬ IsUnit a → ∃ u : Rˣ, a*(u:R)=a ∧ χ (u:R) ≠ 1) :
    ‖gaussSum χ ψ‖^2 = (Fintype.card R : ℝ) := by
  classical
  have hshift : ∀ a : R, ‖gaussSum χ (ψ.mulShift a)‖^2 =
      ‖gaussSum χ ψ‖^2 * ‖χ a‖^2 := by
    intro a
    rw [finite_gauss_shift_transform χ ψ hχ a, norm_mul, mul_pow, ← MulChar.star_apply']
    simp [mul_comm]
  have hP := finite_additive_parseval hψ hchar (fun x => χ x)
  change (∑ a : R, ‖gaussSum χ (ψ.mulShift a)‖^2) =
    (Fintype.card R : ℝ) * ∑ x : R, ‖χ x‖^2 at hP
  simp_rw [hshift, ← Finset.mul_sum] at hP
  have hS : (0 : ℝ) < ∑ x : R, ‖χ x‖^2 := by
    calc
      (0 : ℝ) < ‖χ (1:R)‖^2 := by norm_num
      _ ≤ _ := Finset.single_le_sum (fun x _ => sq_nonneg ‖χ x‖) (Finset.mem_univ (1:R))
  exact mul_right_cancel₀ hS.ne' hP

 

def PrimitiveOnCongruenceKernels (χ : MulChar R ℂ) : Prop :=
  ∀ I : Ideal R, I ≠ ⊥ → ∃ u : Rˣ, (u:R)-1 ∈ I ∧ χ (u:R) ≠ 1

 

theorem primitive_congruence_has_stabilizers (χ : MulChar R ℂ)
    (hχ : PrimitiveOnCongruenceKernels χ) (a : R) (ha : ¬ IsUnit a) :
    ∃ u : Rˣ, a*(u:R)=a ∧ χ (u:R) ≠ 1 := by
  let I : Ideal R :=
    { carrier := {x | a*x=0}
      zero_mem' := mul_zero _, add_mem' := fun {x y} hx hy => by
        change a*x=0 at hx
        change a*y=0 at hy
        change a*(x+y)=0
        rw [mul_add,hx,hy,add_zero]
      smul_mem' := fun c x hx => by
        change a*x=0 at hx
        change a*(c*x)=0
        rw [mul_left_comm,hx,mul_zero] }
  have hI : I ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective (fun x : R => a*x) := by
      intro x y hxy
      change a*x = a*y at hxy
      have hsub : x-y ∈ I := by change a*(x-y)=0; rw [mul_sub,hxy,sub_self]
      rw [hbot] at hsub
      exact sub_eq_zero.mp (Ideal.mem_bot.mp hsub)
    have hsurj := Finite.injective_iff_surjective.mp hinj
    obtain ⟨b,hb⟩ := hsurj 1
    exact ha (isUnit_iff_exists_inv.mpr ⟨b,hb⟩)
  obtain ⟨u,hu,hune⟩ := hχ I hI
  change a*((u:R)-1)=0 at hu
  rw [mul_sub,mul_one,sub_eq_zero] at hu
  exact ⟨u,hu,hune⟩

 

theorem finite_gauss_norm_sq_of_primitive_congruence (χ : MulChar R ℂ)
    (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (hchar : 0 < ringChar R)
    (hχ : PrimitiveOnCongruenceKernels χ) :
    ‖gaussSum χ ψ‖^2 = (Fintype.card R : ℝ) :=
  finite_gauss_norm_sq χ ψ hψ hchar (primitive_congruence_has_stabilizers χ hχ)

omit [Fintype R] in
theorem primitive_congruence_inv {χ : MulChar R ℂ}
    (hχ : PrimitiveOnCongruenceKernels χ) : PrimitiveOnCongruenceKernels χ⁻¹ := by
  intro I hI
  obtain ⟨u,hu,hne⟩ := hχ I hI
  refine ⟨u,hu,?_⟩
  intro h
  have hh : χ (u:R) * χ⁻¹ (u:R) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
  exact hne (by simpa [h] using hh)

section Characters
open scoped Classical
variable [Fintype (MulChar R ℂ)]

private lemma enoughRoots (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
  ⟨⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩,
    inferInstance⟩

private theorem sum_character_values (x : R) :
    ∑ χ : MulChar R ℂ, χ x = if x = 1 then (Fintype.card (MulChar R ℂ) : ℂ) else 0 := by
  classical
  have : NeZero (Monoid.exponent Rˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Rˣ) := enoughRoots _
  by_cases hx : x=1
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    obtain ⟨χ,hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ hx
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ (fun _ => rfl)

private theorem sum_character_cross {a : R} (ha : IsUnit a) (b : R) :
    ∑ χ : MulChar R ℂ, χ⁻¹ a * χ b =
      if a=b then (Fintype.card (MulChar R ℂ) : ℂ) else 0 := by
  classical
  rcases ha with ⟨u,rfl⟩
  have hr (χ : MulChar R ℂ) : χ⁻¹ (u:R) * χ b = χ (((u⁻¹ : Rˣ):R)*b) := by
    rw [map_mul]
    congr 1
    have h₁ : χ (u:R) * χ ((u⁻¹ : Rˣ):R) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have h₂ : χ (u:R) * χ⁻¹ (u:R) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
    exact mul_left_cancel₀ ((MulChar.apply_ne_zero_iff).mpr u.isUnit) (h₂.trans h₁.symm)
  simp_rw [hr,sum_character_values]
  have hiff : (((u⁻¹ : Rˣ):R)*b=1) ↔ (u:R)=b := by
    constructor
    · intro h
      have h' := congrArg (fun t : R => (u:R)*t) h
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at h'
      exact h'.symm
    · rintro rfl
      rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
  simp [hiff]

 
theorem finite_multiplicative_parseval (F : R → ℂ) :
    ∑ χ : MulChar R ℂ, ‖∑ a : R, χ⁻¹ a * F a‖^2 =
      (Fintype.card (MulChar R ℂ) : ℝ) * ∑ a ∈ Finset.univ.filter IsUnit, ‖F a‖^2 := by
  classical
  have hC : ((∑ χ : MulChar R ℂ, ‖∑ a : R, χ⁻¹ a * F a‖^2 : ℝ) : ℂ) =
      (Fintype.card (MulChar R ℂ) : ℂ) *
        ∑ a ∈ Finset.univ.filter IsUnit, ((‖F a‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hnorm (χ : MulChar R ℂ) : ((‖∑ a : R, χ⁻¹ a * F a‖^2 : ℝ) : ℂ) =
        (∑ a : R, χ⁻¹ a * F a) * starRingEnd ℂ (∑ a : R, χ⁻¹ a * F a) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        ∑ a : R, ∑ χ : MulChar R ℂ, ∑ b : R,
          χ⁻¹ a * F a * (starRingEnd ℂ (χ⁻¹ b) * starRingEnd ℂ (F b)) =
        ∑ a : R, ∑ b : R, F a * starRingEnd ℂ (F b) *
          ∑ χ : MulChar R ℂ, χ⁻¹ a * χ b := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun χ _ => ?_)
      rw [show (starRingEnd ℂ) (χ⁻¹ b) = χ b by
        change star (χ⁻¹ b) = χ b
        simpa only [inv_inv] using MulChar.star_apply' χ⁻¹ b]
      ring
    rw [hswap, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases ha : IsUnit a
    · simp only [ha, ↓reduceIte]
      have hterm (b : R) :
          F a * starRingEnd ℂ (F b) * (∑ χ : MulChar R ℂ, χ⁻¹ a * χ b) =
            if b=a then (Fintype.card (MulChar R ℂ) : ℂ) * (F a * starRingEnd ℂ (F a)) else 0 := by
        rw [sum_character_cross ha b]
        by_cases hba : b=a
        · subst hba; simp [mul_comm]
        · simp [hba, Ne.symm hba]
      simp only [hterm,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,
        Complex.mul_conj,Complex.normSq_eq_norm_sq]
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      have hzero : ∑ χ : MulChar R ℂ, χ⁻¹ a * χ b = 0 :=
        Finset.sum_eq_zero (fun χ _ => by simp [MulChar.map_nonunit χ⁻¹ ha])
      rw [hzero,mul_zero]
  exact_mod_cast hC

 

theorem finite_multiplicative_to_additive {ι : Type*} (S : Finset ι) (e : ι → R)
    (b : ι → ℂ) (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (hchar : 0 < ringChar R)
    (J : Finset (MulChar R ℂ)) (hJ : ∀ χ ∈ J, PrimitiveOnCongruenceKernels χ) :
    (Fintype.card R : ℝ) * (∑ χ ∈ J, ‖∑ n ∈ S, b n * χ (e n)‖^2) ≤
      (Fintype.card (MulChar R ℂ) : ℝ) *
        ∑ a ∈ Finset.univ.filter IsUnit, ‖∑ n ∈ S, b n * ψ (a*e n)‖^2 := by
  classical
  let F : R → ℂ := fun a => ∑ n ∈ S, b n * ψ (a*e n)
  have hconv (χ : MulChar R ℂ) (hχ : PrimitiveOnCongruenceKernels χ) :
      gaussSum χ⁻¹ ψ * (∑ n ∈ S, b n * χ (e n)) = ∑ a : R, χ⁻¹ a * F a := by
    rw [Finset.mul_sum]
    have hterm (n : ι) :
        gaussSum χ⁻¹ ψ * (b n * χ (e n)) =
          b n * gaussSum χ⁻¹ (ψ.mulShift (e n)) := by
      rw [finite_gauss_shift_transform χ⁻¹ ψ
        (primitive_congruence_has_stabilizers χ⁻¹ (primitive_congruence_inv hχ)), inv_inv]
      ring
    simp_rw [hterm,gaussSum,Finset.mul_sum,AddChar.mulShift_apply,F]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [mul_comm (e n) a]
    ring
  have heq (χ : MulChar R ℂ) (hχ : PrimitiveOnCongruenceKernels χ) :
      (Fintype.card R : ℝ) * ‖∑ n ∈ S, b n * χ (e n)‖^2 =
        ‖∑ a : R, χ⁻¹ a * F a‖^2 := by
    rw [← hconv χ hχ, norm_mul, mul_pow,
      finite_gauss_norm_sq_of_primitive_congruence χ⁻¹ ψ hψ hchar
        (primitive_congruence_inv hχ)]
  calc
    _ = ∑ χ ∈ J, ‖∑ a : R, χ⁻¹ a * F a‖^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun χ hχ => heq χ (hJ χ hχ))
    _ ≤ ∑ χ : MulChar R ℂ, ‖∑ a : R, χ⁻¹ a * F a‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := finite_multiplicative_parseval F

end Characters
end GoldbachDot.GoldenGauss

end

section
namespace GoldbachDot.GoldenModulus
open HinzBridge GoldenGauss
open scoped Classical
abbrev GZ := QuadraticAlgebra ℤ 1 1
abbrev GMod (d : GZ) := GZ ⧸ Ideal.span ({d} : Set GZ)

theorem golden_quotient_card (d : GZ) :
    Nat.card (GMod d) = (QuadraticAlgebra.norm d).natAbs := by
  let : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr discr_not_square
  let : IsPrincipalIdealRing GZ := golden_principal_ideals
  let : IsDedekindDomain GZ := inferInstance
  let : Infinite GZ := Module.Free.infinite ℤ GZ
  change Submodule.cardQuot (Ideal.span ({d} : Set GZ)) = _
  rw [← Ideal.absNorm_apply, Ideal.absNorm_span_singleton, Algebra.norm_quadraticAlgebra_apply]

noncomputable abbrev fintypeGMod {d : GZ} (hd : d ≠ 0) : Fintype (GMod d) := by
  haveI : Finite (GMod d) := Nat.finite_of_card_ne_zero (by
    rw [golden_quotient_card]
    exact Int.natAbs_ne_zero.mpr (norm_ne_zero hd))
  exact Fintype.ofFinite _

 
theorem card_mulchar_eq_card_units (R : Type*) [CommRing R] [Fintype R] [Fintype Rˣ]
    [Fintype (MulChar R ℂ)] : Fintype.card (MulChar R ℂ) = Fintype.card Rˣ := by
  have : NeZero (Monoid.exponent Rˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Rˣ) :=
    ⟨⟨Complex.exp (2 * Real.pi * Complex.I / (Monoid.exponent Rˣ)),
      Complex.isPrimitiveRoot_exp _ (NeZero.ne _)⟩,inferInstance⟩
  rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card]

set_option maxHeartbeats 1200000 in
 

theorem golden_modulus_gauss_bound {d : GZ} [Fintype (GMod d)]
    [Fintype (MulChar (GMod d) ℂ)] {ι : Type*} (S : Finset ι) (e : ι → GMod d)
    (b : ι → ℂ) (ψ : AddChar (GMod d) ℂ) (hψ : ψ.IsPrimitive)
    (J : Finset (MulChar (GMod d) ℂ)) (hJ : ∀ χ ∈ J, PrimitiveOnCongruenceKernels χ) :
    (((QuadraticAlgebra.norm d).natAbs : ℝ) / (Fintype.card (GMod d)ˣ : ℝ)) *
      (∑ χ ∈ J, ‖∑ n ∈ S, b n * χ (e n)‖^2) ≤
        ∑ a : (GMod d)ˣ, ‖∑ n ∈ S, b n * ψ ((a : GMod d)*e n)‖^2 := by
  have hchar : 0 < ringChar (GMod d) := Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite _)
  have h := finite_multiplicative_to_additive S e b ψ hψ hchar J hJ
  rw [Fintype.card_eq_nat_card (α:=GMod d), golden_quotient_card,
      card_mulchar_eq_card_units] at h
  have hphi : (0 : ℝ) < Fintype.card (GMod d)ˣ := by
    exact_mod_cast Fintype.card_pos (α := (GMod d)ˣ)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hphi).mpr
  conv_rhs => rw [mul_comm]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_of_eq
  symm
  refine Finset.sum_nbij (fun u : (GMod d)ˣ => (u : GMod d)) ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u.isUnit⟩
  · intro u _ v _ h
    exact Units.ext h
  · intro a ha
    have hu := (Finset.mem_filter.mp ha).2
    exact ⟨hu.unit,Finset.mem_univ _,hu.unit_spec⟩
  · intro a _
    rfl

end GoldbachDot.GoldenModulus

end

section
namespace GoldbachDot.HinzVaughan
open IncidenceAlgebra
open scoped Classical BigOperators

section Poset
variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
abbrev IA (α : Type*) [PartialOrder α] := IncidenceAlgebra ℝ α

noncomputable def low (w : α→ℝ) (U : ℝ) (f : IA α) : IA α where
  toFun a b := if w a ≤ U*w b then f a b else 0
  eq_zero_of_not_le' := by intro a b h; split_ifs <;> simp [apply_eq_zero_of_not_le h]

noncomputable def logKernel (w : α→ℝ) : IA α where
  toFun a b := if a≤b then Real.log (w a) - Real.log (w b) else 0
  eq_zero_of_not_le' := by intro a b h; simp [h]

noncomputable def mangoldt (w : α→ℝ) : IA α := mu ℝ * logKernel w

theorem sum_mangoldt_eq_log (w : α→ℝ) : zeta ℝ * mangoldt w = logKernel w := by
  rw [mangoldt, ←mul_assoc,zeta_mul_mu,one_mul]

 

def FourTermsStatement (w : α→ℝ) (U : ℝ) : Prop :=
    let Λ := mangoldt w
    let G := low w U (mu ℝ)
    let L := low w U Λ
    let Z : IA α := zeta ℝ
    Λ = L - G*Z*L + G*logKernel w - (G*Z-1)*(Λ-L)

theorem four_terms (w : α→ℝ) (U : ℝ) :
    let Λ := mangoldt w
    let G := low w U (mu ℝ)
    let L := low w U Λ
    let Z : IA α := zeta ℝ
    Λ = L - G*Z*L + G*logKernel w - (G*Z-1)*(Λ-L) := by
  dsimp only
  rw [←sum_mangoldt_eq_log w]
  simp only [sub_mul,mul_sub,one_mul,←mul_assoc]
  abel

 

theorem small_mobius_remainder (w : α→ℝ) (hw : Antitone w) {U : ℝ} (hU : 0≤U)
    {a b : α} (h : w a ≤ U*w b) :
    (low w U (mu ℝ) * zeta ℝ - 1 : IA α) a b = 0 := by
  have hs : (low w U (mu ℝ) * zeta ℝ : IA α) a b = (mu ℝ * zeta ℝ : IA α) a b := by
    rw [IncidenceAlgebra.mul_apply,IncidenceAlgebra.mul_apply]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := (Finset.mem_Icc.mp hk).2
    have hcut := h.trans (mul_le_mul_of_nonneg_left (hw hk') hU)
    simp [low,hcut]
  rw [IncidenceAlgebra.sub_apply, hs, mu_mul_zeta, sub_self]

 

def DoubleHighStatement (w : α→ℝ) (U : ℝ) (a b : α) : Prop :=
    let Λ := mangoldt w
    let T : IA α := low w U (mu ℝ) * zeta ℝ - 1
    (T*(Λ-low w U Λ)) a b =
      ∑ k∈Finset.Icc a b, if U*w k < w a ∧ U*w b < w k then T a k * Λ k b else 0

theorem typeII_exact (w : α→ℝ) (hw : Antitone w) {U : ℝ} (hU : 0≤U)
    (a b : α) :
    let Λ := mangoldt w
    let T : IA α := low w U (mu ℝ) * zeta ℝ - 1
    (T*(Λ-low w U Λ)) a b =
      ∑ k∈Finset.Icc a b, if U*w k < w a ∧ U*w b < w k then T a k * Λ k b else 0 := by
  dsimp only
  rw [IncidenceAlgebra.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hak : w a ≤ U*w k
  · rw [small_mobius_remainder w hw hU hak]
    simp [not_lt_of_ge hak]
  · by_cases hkb : w k ≤ U*w b
    · simp [low,IncidenceAlgebra.sub_apply,hkb, not_lt_of_ge hkb]
    · simp [low,IncidenceAlgebra.sub_apply,hkb,lt_of_not_ge hak,lt_of_not_ge hkb]

end Poset

abbrev GI := GoldenModulus.GZ

private noncomputable instance : IsDomain GI := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GI := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GI := Module.Free.infinite ℤ GI
private noncomputable instance goldenFiniteQ : Ring.HasFiniteQuotients GI where
  finiteQuotient := by
    intro I hI
    obtain ⟨t,ht⟩ := (inferInstance : I.IsPrincipal).principal
    change I = Ideal.span ({t} : Set GI) at ht
    have ht0 : t ≠ 0 := by rintro rfl; exact hI (ht.trans Ideal.span_singleton_zero)
    rw [ht]
    letI := GoldenModulus.fintypeGMod ht0
    exact Finite.of_fintype (GoldenModulus.GMod t)

noncomputable def normI (I : Ideal GI) : ℝ := Nat.card (GI ⧸ I)

theorem normI_mul (a b : Ideal GI) : normI (a*b) = normI a * normI b := by
  simp only [normI,←Ideal.absNorm_eq_natCard, map_mul,Nat.cast_mul]

 
abbrev DivWindow (t : GI) := { I : Ideal GI // t∈I }

noncomputable instance windowFinite (t : GI) [NeZero t] : Fintype (DivWindow t) :=
  (Ring.HasFiniteQuotients.finite_setOfPred_mem t (NeZero.ne t)).fintype

noncomputable instance windowLocallyFinite (t : GI) [NeZero t] : LocallyFiniteOrder (DivWindow t) :=
  Fintype.toLocallyFiniteOrder

noncomputable def windowNorm (t : GI) (I : DivWindow t) := normI I.1

theorem windowNorm_pos (t : GI) [NeZero t] (a : DivWindow t) : 0<windowNorm t a := by
  have hne : a.1 ≠ ⊥ := by
    intro h
    exact NeZero.ne t (Ideal.mem_bot.mp (h ▸ a.2))
  dsimp only [windowNorm,normI]
  rw [← Ideal.absNorm_eq_natCard,Nat.cast_pos]
  exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hne)

theorem windowNorm_antitone (t : GI) [NeZero t] : Antitone (windowNorm t) := by
  intro a b hab
  have hd : b.1 ∣ a.1 := Ideal.dvd_iff_le.mpr hab
  have hw := map_dvd Ideal.absNorm hd
  have hh := windowNorm_pos t a
  dsimp only [windowNorm,normI] at hh ⊢
  simp only [← Ideal.absNorm_eq_natCard, Nat.cast_pos,Nat.cast_le] at hh ⊢
  exact Nat.le_of_dvd hh hw

 

theorem golden_ideal_vaughan (t : GI) [NeZero t] (U : ℝ) : FourTermsStatement (windowNorm t) U :=
  four_terms (α:=DivWindow t) (windowNorm t) U

theorem golden_ideal_vaughan_double_high (t : GI) [NeZero t] {U : ℝ} (hU : 0≤U)
    (a b : DivWindow t) : DoubleHighStatement (windowNorm t) U a b :=
  typeII_exact (windowNorm t) (windowNorm_antitone t) hU a b

 

theorem log_norm_prime_powers (I : Ideal GI) (hI : I ≠ ⊥) :
    let m := UniqueFactorizationMonoid.normalizedFactors I
    Real.log (normI I) =
      ∑ p ∈ m.toFinset, ∑ _k ∈ Finset.range (m.count p), Real.log (normI p) := by
  classical
  let m := UniqueFactorizationMonoid.normalizedFactors I
  have hm : m.prod = I := Ideal.prod_normalizedFactors_eq_self hI
  have hp (p : Ideal GI) (h : p∈m.toFinset) : normI p ≠ 0 := by
    have hp0 := (UniqueFactorizationMonoid.prime_of_normalized_factor p
      (Multiset.mem_toFinset.mp h)).ne_zero
    rw [normI, ← Ideal.absNorm_eq_natCard, Nat.cast_ne_zero]
    exact Ideal.absNorm_eq_zero_iff.not.mpr hp0
  let φ : Ideal GI →* ℝ :=
    { toFun := normI
      map_one' := by simp [normI, ←Ideal.absNorm_eq_natCard]
      map_mul' := normI_mul }
  have H := congrArg (fun d => Real.log (φ d)) hm
  rw [map_multiset_prod, Finset.prod_multiset_map_count] at H
  change Real.log (∏ p∈m.toFinset, normI p ^ m.count p) = Real.log (normI I) at H
  rw [Real.log_prod (fun p h=>pow_ne_zero (m.count p) (hp p h))] at H
  change _ = ∑ p ∈ m.toFinset, ∑ _k ∈ Finset.range (m.count p), Real.log (normI p)
  rw [← H]
  simp [φ, Real.log_pow]

end GoldbachDot.HinzVaughan

namespace GoldbachDot.HinzVaughan
open UniqueFactorizationMonoid
open scoped Classical BigOperators

 
noncomputable def lambdaI (a : Ideal GI) : ℝ :=
  if h : ∃ p : Ideal GI, Prime p ∧ ∃ n : ℕ, a=p^(n+1)
    then Real.log (normI h.choose) else 0

theorem prime_power_unique {p q : Ideal GI} (hp : Prime p) (hq : Prime q)
    {i j : ℕ} (he : p^(i+1)=q^(j+1)) : p=q ∧ i=j := by
  have hdiv : p ∣ q^(j+1) := he ▸ dvd_pow_self p (by omega : i+1 ≠ 0)
  have hpow := hp.dvd_of_dvd_pow hdiv
  have hsame : p=q := associated_iff_eq.mp (hp.irreducible.associated_of_dvd hq.irreducible hpow)
  subst q
  exact ⟨rfl, Nat.succ.inj ((pow_inj_of_not_isUnit hp.not_isUnit hp.ne_zero).mp he)⟩

theorem lambdaI_power (p : Ideal GI) (hp : Prime p) (n : ℕ) :
    lambdaI (p^(n+1))=Real.log (normI p) := by
  have H : ∃ q : Ideal GI, Prime q ∧ ∃ j : ℕ, p^(n+1)=q^(j+1) := ⟨p,hp,n,rfl⟩
  rw [lambdaI,dif_pos H]
  obtain ⟨j,hj⟩ := H.choose_spec.2
  rw [←(prime_power_unique hp H.choose_spec.1 hj).1]

theorem power_dvd_iff_count {I p : Ideal GI} (hI : I≠⊥) (hp : Prime p) (k : ℕ) :
    p^k ∣ I ↔ k≤(normalizedFactors I).count p := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hp.ne_zero) hI,
    normalizedFactors_pow, normalizedFactors_irreducible hp.irreducible,
    Multiset.nsmul_singleton,←Multiset.le_count_iff_replicate_le]
  simp

 


theorem lambdaI_divisor_sum (I : Ideal GI) (hI : I≠⊥) (S : Finset (Ideal GI))
    (hS : ∀ a, a∈S ↔ a∣I) :
    (∑ a∈S, lambdaI a) = Real.log (normI I) := by
  classical
  let m := normalizedFactors I
  let P := m.toFinset.sigma (fun p=>Finset.range (m.count p))
  let f (z : (p : Ideal GI) × ℕ) := z.1 ^ (z.2+1)
  have H {z} (hz : z∈P) : Prime z.1 ∧ z.2<m.count z.1 := by
    have h := Finset.mem_sigma.mp hz
    exact ⟨prime_of_normalized_factor _ (Multiset.mem_toFinset.mp h.1), Finset.mem_range.mp h.2⟩
  have hs : P.image f ⊆ S := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    exact (hS _).mpr ((power_dvd_iff_count hI (H hz).1 (z.2+1)).mpr (H hz).2)
  have hzero (a : Ideal GI) (ha : a∈S) (hnot : a∉P.image f) : lambdaI a=0 := by
    unfold lambdaI
    split_ifs with h
    · exfalso; apply hnot
      obtain ⟨p,hp,n,rfl⟩ := h
      have hct := (power_dvd_iff_count hI hp (n+1)).mp ((hS _).mp ha)
      have hmem : p∈m := Multiset.count_pos.mp (by change 0<(normalizedFactors I).count p; omega)
      exact Finset.mem_image.mpr ⟨⟨p,n⟩,Finset.mem_sigma.mpr
        ⟨Multiset.mem_toFinset.mpr hmem,Finset.mem_range.mpr hct⟩,rfl⟩
    · rfl
  rw [←Finset.sum_subset hs hzero, Finset.sum_image]
  · rw [log_norm_prime_powers I hI, Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro n _
    exact lambdaI_power p (prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hp)) n
  · rintro ⟨p,i⟩ hi ⟨q,j⟩ hj he
    obtain ⟨rfl,rfl⟩ := prime_power_unique (H hi).1 (H hj).1 he
    rfl

end GoldbachDot.HinzVaughan

namespace GoldbachDot.HinzVaughan
open IncidenceAlgebra
open scoped Classical BigOperators

noncomputable def quotI (a b : Ideal GI) : Ideal GI :=
  if h : a≤b then (Ideal.dvd_iff_le.mpr h).choose else 0

theorem quotI_spec {a b : Ideal GI} (h : a≤b) : a = b*quotI a b := by
  rw [quotI, dite_eq_left h]
  exact (Ideal.dvd_iff_le.mpr h).choose_spec

theorem window_ne_zero (t : GI) [NeZero t] (a : DivWindow t) : a.1 ≠ (0:Ideal GI) :=
  by
  intro h
  change a.1 = ⊥ at h
  exact NeZero.ne t (Ideal.mem_bot.mp (h ▸ a.2))

 
noncomputable def standardKernel (t : GI) : IA (DivWindow t) where
  toFun a b := if a≤b then lambdaI (quotI a.1 b.1) else 0
  eq_zero_of_not_le' := by intro a b h; simp [h]

 


theorem usual_kernel_zeta (t : GI) [NeZero t] :
    (zeta ℝ : IA (DivWindow t)) * standardKernel t = logKernel (windowNorm t) := by
  classical
  apply IncidenceAlgebra.ext
  intro a b hab
  let D := quotI a.1 b.1
  let f (k : DivWindow t) := quotI k.1 b.1
  let S := (Finset.Icc a b).image f
  have hb := window_ne_zero t b
  have ha := window_ne_zero t a
  have hd : a.1 = b.1*D := quotI_spec hab
  have hD : D ≠ 0 := by intro e; exact ha (by rw [hd,e,mul_zero])
  have hS (d : Ideal GI) : d∈S ↔ d∣D := by
    constructor
    · intro hy
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hak,hkb⟩ := Finset.mem_Icc.mp hk
      obtain ⟨e,he⟩ := Ideal.dvd_iff_le.mpr (show a.1≤k.1 from hak)
      have hkf : k.1 = b.1*f k := quotI_spec hkb
      exact ⟨e, mul_left_cancel₀ hb (calc
        b.1*D = a.1 := hd.symm
        _ = k.1*e := he
        _ = b.1*(f k*e) := by rw [hkf,mul_assoc])⟩
    · rintro ⟨e,he⟩
      have hadd : a.1 = (b.1*d)*e := by rw [hd,he,mul_assoc]
      have hak : a.1 ≤ b.1*d := Ideal.dvd_iff_le.mp ⟨e,hadd⟩
      have hkb : b.1*d ≤ b.1 := Ideal.mul_le_left
      let k : DivWindow t := ⟨b.1*d,hak a.2⟩
      refine Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨hak,hkb⟩,?_⟩
      exact mul_left_cancel₀ hb (quotI_spec hkb).symm
  have hii : Set.InjOn f (Finset.Icc a b : Finset (DivWindow t)) := by
    intro k hk l hl hkl
    apply Subtype.ext
    have ek : k.1 = b.1*f k := quotI_spec (Finset.mem_Icc.mp hk).2
    have el : l.1 = b.1*f l := quotI_spec (Finset.mem_Icc.mp hl).2
    rw [ek,el,hkl]
  have hBD : 0<normI D := by
    rw [normI,←Ideal.absNorm_eq_natCard,Nat.cast_pos]
    exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD)
  have hpd : Real.log (normI D) = Real.log (windowNorm t a)-Real.log (windowNorm t b) := by
    have eq := congrArg (fun x => Real.log (normI x)) hd
    change Real.log (normI a.1) = Real.log (normI (b.1*D)) at eq
    have hbpos : 0<normI b.1 := windowNorm_pos t b
    rw [normI_mul,Real.log_mul hbpos.ne' hBD.ne'] at eq
    change _ = Real.log (normI a.1)-Real.log (normI b.1)
    linarith
  calc
    _ = ∑ k∈Finset.Icc a b, lambdaI (f k) := by
      rw [IncidenceAlgebra.mul_apply]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [IncidenceAlgebra.zeta_of_le (Finset.mem_Icc.mp hk).1, standardKernel,
        IncidenceAlgebra.coe_mk, if_pos (Finset.mem_Icc.mp hk).2,one_mul,f]
    _ = ∑ d∈S,lambdaI d := (Finset.sum_image hii).symm
    _ = Real.log (normI D) := lambdaI_divisor_sum D hD S hS
    _ = _ := by simpa [logKernel,hab] using hpd

 

theorem mangoldt_eq_standard (t : GI) [NeZero t] :
    mangoldt (windowNorm t) = standardKernel t := by
  rw [mangoldt,←usual_kernel_zeta t,←mul_assoc,mu_mul_zeta]
  apply IncidenceAlgebra.ext
  intro a b hab
  rw [IncidenceAlgebra.mul_apply]
  simp [IncidenceAlgebra.one_apply,hab]

theorem standard_mangoldt_apply (t : GI) [NeZero t] {a b : DivWindow t} (hab : a≤b) :
    mangoldt (windowNorm t) a b = lambdaI (quotI a.1 b.1) := by
  rw [mangoldt_eq_standard]
  simp [standardKernel,hab]

end GoldbachDot.HinzVaughan

end

section
namespace GoldbachDot.HinzMobius
open HinzVaughan UniqueFactorizationMonoid
open scoped Classical BigOperators

noncomputable def muI (I : Ideal GI) : ℝ :=
  if (normalizedFactors I).Nodup then (-1:ℝ)^(normalizedFactors I).card else 0

theorem abs_muI_le (I : Ideal GI) : |muI I| ≤ 1 := by
  unfold muI; split_ifs <;> simp [abs_pow]

 
theorem alternating_subset_sum {α : Type*} (S : Finset α) :
    (∑ T∈S.powerset, (-1:ℝ)^T.card) = (if S.Nonempty then 0 else 1) := by
  classical
  have h := Finset.prod_add_one (f:=fun _ : α => (-1:ℝ)) S
  simp only [neg_add_cancel,Finset.prod_const] at h
  rw [←h]
  by_cases hs : S.Nonempty
  · simp [hs,Finset.card_ne_zero.mpr hs]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

 
theorem muI_divisor_sum (I : Ideal GI) (hI : I≠⊥) (S : Finset (Ideal GI))
    (hS : ∀ a, a∈S ↔ a∣I) :
    (∑ a∈S, muI a) = if I=1 then 1 else 0 := by
  classical
  let m := normalizedFactors I
  let F : Finset (Ideal GI) → Ideal GI := fun U=>U.val.prod
  have spec (U : Finset (Ideal GI)) (hU : U∈m.toFinset.powerset) :
      normalizedFactors (F U)=U.val := by
    apply normalizedFactors_prod_eq_self_of_subset (a:=I)
    intro p hp
    exact Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hU (show p∈U from hp))
  have hinj : Set.InjOn F (m.toFinset.powerset : Finset (Finset (Ideal GI))) := by
    intro U hU V hV hUV; apply Finset.val_inj.mp
    rw [←spec U hU,←spec V hV,hUV]
  have hSsub : m.toFinset.powerset.image F ⊆ S := by
    intro I' hi
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hi
    apply (hS _).mpr
    have hnon : F U ≠ 0 := by
      dsimp [F]
      apply Multiset.prod_ne_zero
      intro hp
      have hp' : (0:Ideal GI) ∈ normalizedFactors I := Multiset.mem_toFinset.mp
        (Finset.mem_powerset.mp hU (show (0:Ideal GI)∈U from hp))
      exact (prime_of_normalized_factor _ hp').ne_zero rfl
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hnon hI, spec U hU]
    apply (Multiset.le_iff_subset U.nodup).mpr
    intro p hp
    exact Multiset.mem_toFinset.mp (Finset.mem_powerset.mp hU (show p∈U from hp))
  have hzero (a : Ideal GI) (ha : a∈S) (hn : a∉m.toFinset.powerset.image F) : muI a=0 := by
    have hd := (hS a).mp ha
    have ha0 : a≠0 := by rintro rfl; exact hI (zero_dvd_iff.mp hd)
    have hall := (dvd_iff_normalizedFactors_le_normalizedFactors ha0 hI).mp hd
    unfold muI
    split_ifs with h
    · exfalso; apply hn
      let U := (normalizedFactors a).toFinset
      have hU : U⊆m.toFinset := by
        intro p hp
        exact Multiset.mem_toFinset.mpr (Multiset.subset_of_le hall (Multiset.mem_toFinset.mp hp))
      refine Finset.mem_image.mpr ⟨U,Finset.mem_powerset.mpr hU,?_⟩
      dsimp [F,U]
      simpa [h.dedup] using Ideal.prod_normalizedFactors_eq_self ha0
    · rfl
  rw [← Finset.sum_subset hSsub hzero,Finset.sum_image hinj]
  calc
    _ = ∑ U∈m.toFinset.powerset,(-1:ℝ)^U.card := by
      apply Finset.sum_congr rfl
      intro U hu
      simp [muI,spec U hu,U.nodup]
    _ = _ := by
      rw [alternating_subset_sum]
      by_cases h : I=1
      · subst I; simp [m]
      · have hm : m≠0 := by
          intro e
          have hp := Ideal.prod_normalizedFactors_eq_self hI
          change m.prod=I at hp
          exact h (by simpa only [e,Multiset.prod_zero] using hp.symm)
        have hne : m.toFinset.Nonempty := by
          obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero hm
          exact ⟨p,Multiset.mem_toFinset.mpr hp⟩
        rw [if_pos hne,if_neg h]


open IncidenceAlgebra

 
noncomputable def scalarKernel (F : Ideal GI → ℝ) (t : GI) : IA (DivWindow t) where
  toFun a b := if a≤b then F (quotI a.1 b.1) else 0
  eq_zero_of_not_le' := by intro a b h; simp [h]

theorem zeta_scalar (t : GI) [NeZero t] {a b : DivWindow t} (hab : a ≤ b)
    (F G : Ideal GI → ℝ) (hG : ∀ D : Ideal GI, D≠⊥ → ∀ S : Finset (Ideal GI),
      (∀ e, e∈S ↔ e∣D) → (∑ e∈S, F e) = G D) :
    ((zeta ℝ : IA (DivWindow t)) * scalarKernel F t) a b =
      G (quotI a.1 b.1) := by
  classical
  let D := quotI a.1 b.1
  let f (k : DivWindow t) := quotI k.1 b.1
  let S := (Finset.Icc a b).image f
  have hb := window_ne_zero t b
  have ha := window_ne_zero t a
  have hd : a.1 = b.1*D := quotI_spec hab
  have hD : D ≠ 0 := by intro e; exact ha (by rw [hd,e,mul_zero])
  have hS (d : Ideal GI) : d∈S ↔ d∣D := by
    constructor
    · intro hy
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hak,hkb⟩ := Finset.mem_Icc.mp hk
      obtain ⟨e,he⟩ := Ideal.dvd_iff_le.mpr (show a.1≤k.1 from hak)
      have hkf : k.1 = b.1*f k := quotI_spec hkb
      exact ⟨e, mul_left_cancel₀ hb (calc
        b.1*D = a.1 := hd.symm
        _ = k.1*e := he
        _ = b.1*(f k*e) := by rw [hkf,mul_assoc])⟩
    · rintro ⟨e,he⟩
      have hadd : a.1 = (b.1*d)*e := by rw [hd,he,mul_assoc]
      have hak : a.1 ≤ b.1*d := Ideal.dvd_iff_le.mp ⟨e,hadd⟩
      have hkb : b.1*d ≤ b.1 := Ideal.mul_le_left
      let k : DivWindow t := ⟨b.1*d,hak a.2⟩
      refine Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨hak,hkb⟩,?_⟩
      exact mul_left_cancel₀ hb (quotI_spec hkb).symm
  have hii : Set.InjOn f (Finset.Icc a b : Finset (DivWindow t)) := by
    intro k hk l hl hkl
    apply Subtype.ext
    have ek : k.1 = b.1*f k := quotI_spec (Finset.mem_Icc.mp hk).2
    have el : l.1 = b.1*f l := quotI_spec (Finset.mem_Icc.mp hl).2
    rw [ek,el,hkl]
  calc
    _ = ∑ k∈Finset.Icc a b, F (f k) := by
      rw [IncidenceAlgebra.mul_apply]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [IncidenceAlgebra.zeta_of_le (Finset.mem_Icc.mp hk).1, scalarKernel,
        IncidenceAlgebra.coe_mk, if_pos (Finset.mem_Icc.mp hk).2,one_mul,f]
    _ = ∑ d∈S,F d := (Finset.sum_image hii).symm
    _ = _ := hG D hD S hS

theorem zeta_scalar_muI (t : GI) [NeZero t] :
    (zeta ℝ : IA (DivWindow t)) * scalarKernel muI t = 1 := by
  apply IncidenceAlgebra.ext
  intro a b hab
  rw [zeta_scalar t hab muI (fun e=>if e=1 then 1 else 0) muI_divisor_sum]
  have hb := window_ne_zero t b
  have hd := quotI_spec (show a.1≤b.1 from hab)
  have hiff : quotI a.1 b.1=1 ↔ a=b := by
    constructor
    · intro h
      apply Subtype.ext
      simpa only [h,mul_one] using hd
    · rintro rfl
      exact mul_left_cancel₀ hb (by rw [←hd,mul_one])
  simp only [IncidenceAlgebra.one_apply,hiff]

theorem incidence_mu_eq_scalar (t : GI) [NeZero t] :
    (mu ℝ : IA (DivWindow t)) = scalarKernel muI t := by
  calc
    _ = mu ℝ * ((zeta ℝ : IA (DivWindow t)) * scalarKernel muI t) := by
      rw [zeta_scalar_muI]; exact (mul_one _).symm
    _ = _ := by rw [←mul_assoc, mu_mul_zeta]; exact one_mul _

theorem incidence_mu_abs_le_one (t : GI) [NeZero t] (a b : DivWindow t) :
    |(mu ℝ : IA (DivWindow t)) a b| ≤ 1 := by
  rw [incidence_mu_eq_scalar]
  by_cases h : a≤b
  · simpa [scalarKernel,h] using abs_muI_le (quotI a.1 b.1)
  · simp [scalarKernel,h]

end GoldbachDot.HinzMobius

end
