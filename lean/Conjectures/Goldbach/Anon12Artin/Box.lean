import Conjectures.Goldbach.Anon12Artin.Densities
import Conjectures.Goldbach.Anon12Artin.Splitting

namespace Conjectures.Goldbach.Anon12Artin_aux.Selberg

open Finset

noncomputable section

def normPair (point : ℕ × ℕ) := point.1^2 + point.2^2

def height (X : ℕ) := ⌊Real.sqrt X⌋₊

def limited (X z q : ℕ) :=
  (Icc 1 z ×ˢ range (height X+1)).filter fun point => Nat.ModEq q (normPair point) 1

def label (q : ℕ) (point : ℕ × ℕ) := (point.1, point.2/q)

lemma two_roots (X z : ℕ) {q : ℕ} (hq : q.Prime) (row : ℕ × ℕ) :
    ((limited X z q).filter fun point => label q point = row).card ≤ 2 := by
  have : Fact q.Prime := ⟨hq⟩
  let fiber := (limited X z q).filter fun point => label q point = row
  have hsame {left right : ℕ × ℕ} (hl : left ∈ fiber) (hr : right ∈ fiber) :
      left.1 = right.1 ∧ left.2 / q = right.2 / q :=
    Prod.mk.inj ((mem_filter.mp hl).2.trans (mem_filter.mp hr).2.symm)
  by_cases hne : fiber.Nonempty
  · obtain ⟨pivot, hp⟩ := hne
    let residue := fun point : ℕ × ℕ => (point.2 : ZMod q)
    let roots : Finset (ZMod q) := {residue pivot, -residue pivot}
    have hmaps : Set.MapsTo residue fiber roots := by
      intro point hpoint
      have hmod := ((mem_filter.mp (mem_filter.mp hpoint).1).2).trans
        (mem_filter.mp (mem_filter.mp hp).1).2.symm
      have hsq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      simp only [normPair, Nat.cast_add, Nat.cast_pow, (hsame hpoint hp).1, add_right_inj] at hsq
      exact (mem_insert.trans (or_congr (Iff.rfl) mem_singleton)).mpr
        (eq_or_eq_neg_of_sq_eq_sq _ _ hsq)
    have hinj : Set.InjOn residue fiber := by
      intro left hl right hr he
      obtain ⟨hu,hv⟩ := hsame hl hr
      have hmod : Nat.ModEq q left.2 right.2 := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
      have heq := Nat.div_add_mod left.2 q
      rw [hv, show left.2 % q = right.2 % q from hmod, Nat.div_add_mod] at heq
      exact Prod.ext hu heq.symm
    exact (card_le_card_of_injOn residue hmaps hinj).trans
      ((card_insert_le _ _).trans (by simp))
  · exact le_of_eq_of_le (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)) (by decide)

lemma limited_bound (X z : ℕ) {q : ℕ} (hq : q.Prime) :
    ((limited X z q).card : ℝ) ≤ 2 * z * (Real.sqrt X / q + 1) := by
  let rows := Icc 1 z ×ˢ range (height X/q + 1)
  have hmaps : Set.MapsTo (label q) (limited X z q) rows := by
    intro point hp
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨hu, mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.lt_succ_iff.mp (mem_range.mp hv))))⟩
  have hsize : (limited X z q).card ≤ 2 * z * (height X/q + 1) := by
    rw [card_eq_sum_card_fiberwise hmaps]
    refine (sum_le_sum (fun row _ => two_roots X z hq row)).trans ?_
    simp [rows, Nat.card_Icc, mul_comm, mul_left_comm, mul_assoc]
  have hdiv : ((height X/q : ℕ) : ℝ) ≤ Real.sqrt X / q :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _))
  refine (Nat.cast_le.mpr hsize).trans ?_
  push_cast
  gcongr

def probe (both : Bool) (point : ℕ × ℕ) :=
  if both then point.1 * normPair point else point.1

def conditions (both : Bool) (b : ℤ) (X q : ℕ) (point : ℕ × ℕ) : Prop :=
  if both then Nat.ModEq q (normPair point) 1 else
    Odd point.1 ∧ X < 2 * normPair point ∧ normPair point ≤ X ∧
      (normPair point).Prime ∧ offender b q (normPair point)

def samples (both : Bool) (b : ℤ) (X q : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (range (height X+1) ×ˢ range (height X+1)).filter (conditions both b X q)

def survivors (both : Bool) (b : ℤ) (X q z : ℕ) :=
  (samples both b X q).filter fun point =>
    z < point.1 ∧ point.1.Prime ∧ (normPair point).Prime

def event (both : Bool) (b : ℤ) (q p : ℕ) := if both then q ∣ p-1 else offender b q p

lemma cover (both : Bool) (b : ℤ) (X q : ℕ) {z : ℕ} (hz : 2 ≤ z) :
    count (block X) (event both b q) ≤
      ((limited X z q).card : ℝ) + (survivors both b X q z).card := by
  classical
  rw [count, ← Nat.cast_add, Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_image_le (f := normPair) |>.trans
    (card_union_le (limited X z q) (survivors both b X q z)))
  intro p hp
  obtain ⟨hmem, hev⟩ := mem_select.mp hp
  obtain ⟨hle, hlo, hrep⟩ := mem_block.mp hmem
  obtain ⟨hp',u,v,hu,he⟩ := (natRepresentation p).mp hrep
  have hmod : Nat.ModEq q p 1 := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' hp'.one_le]
    cases both
    · exact (order_divisibility hp' hev).1
    · exact hev
  have hcoord {arg : ℕ} (ha : arg^2 ≤ X) : arg ≤ height X :=
    Nat.le_floor (Real.le_sqrt_of_sq_le (by exact_mod_cast ha))
  have hrow : v ∈ range (height X+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (hcoord (by omega)))
  have he' : normPair (u,v) = p := he.symm
  refine mem_image.mpr ⟨(u,v), ?_, he'⟩
  rcases le_or_gt u z with hsmall | hlarge
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu.pos,hsmall⟩,hrow⟩,
      by rw [he']; exact hmod⟩)
  · refine mem_union_right _ (mem_filter.mpr ⟨?_, hlarge, hu, he'.symm ▸ hp'⟩)
    rw [samples, mem_filter]
    refine ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hcoord (by change u^2 ≤ X; omega))),hrow⟩, ?_⟩
    rw [conditions, he']
    cases both
    · exact ⟨hu.odd_of_ne_two (by omega),hlo,hle,hp',hev⟩
    · exact hmod

lemma survives {both : Bool} {b : ℤ} {X q z U : ℕ} {point : ℕ × ℕ}
    (hp : point ∈ survivors both b X q z) {d : ℕ} (hd : d ∈ divisors U (sieving z q))
    (hdv : d ∣ probe both point) : d = 1 := by
  obtain ⟨_,hlarge,hu,hprime⟩ := mem_filter.mp hp
  by_contra hne
  obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hne
  have hdiv := hrd.trans (Nat.dvd_of_mem_divisors (mem_divisors.mp hd).1)
  have hprod : 0 < ∏ r ∈ sieving z q, r := prod_pos fun _ hs => (admissible_prob both hs).1.pos
  have hfac := Nat.mem_primeFactors.mpr ⟨hr,hdiv,hprod.ne'⟩
  rw [Nat.primeFactors_prod (fun _ hs => (admissible_prob both hs).1)] at hfac
  have hrz := (Nat.mem_primesLE.mp (mem_filter.mp hfac).1).1
  have hsmall : r < point.1 := hrz.trans_lt hlarge
  have hsmall' : r < normPair point := hsmall.trans_le
    ((Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _).trans (Nat.le_add_right _ _))
  have hnot := mt (Nat.prime_dvd_prime_iff_eq hr hu).mp hsmall.ne
  have hnot' := mt (Nat.prime_dvd_prime_iff_eq hr hprime).mp hsmall'.ne
  have hd' := hrd.trans hdv
  cases both
  · exact hnot hd'
  · exact (hr.dvd_mul.mp hd').elim hnot hnot'

end

end Conjectures.Goldbach.Anon12Artin_aux.Selberg
