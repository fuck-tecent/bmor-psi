import Conjectures.Goldbach.FnsTwistsAtTwo.AdditiveRootCases
import Conjectures.Goldbach.FnsTwistsAtTwo.CentralCertificates
import Conjectures.Goldbach.FnsTwistsAtTwo.FreyInertiaKernel

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open AdditiveCertificates RadicalBase AdditiveRootCases QuarticSeparation
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private abbrev L := AlgebraicClosure ℚ

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

def switchClass (j : Fin 4) : Fin 4 := ![2, 3, 0, 1] j

def twistClass (j : Fin 13) (d : ℤ) : Fin 4 :=
  if d % 2 = 0 then switchClass (comparisonClass j) else comparisonClass j

private theorem residue_trivial_ring (v : Valuation L Γ₀) (g : L ≃ₐ[ℚ] L)
    (hres : ∀ z, v z ≤ 1 → v (g z - z) < 1) : ResidueTrivial v g.toRingEquiv := by
  intro z hz
  change v (z - g z) < 1
  rw [← neg_sub (g z) z, v.map_neg]
  exact hres z hz

theorem local_root_fixed (v : Valuation L Γ₀) (h2 : v 2 < 1) {B : RadicalBasis L}
    {a b : ℤ} {z : L} {n : ℕ} (P : LocalRoot v B a b z n)
    (hpar : Odd (a ^ 2 + b ^ 3) ∨ Odd b)
    (g : L ≃ₐ[ℚ] L) (hg : ∀ x, v x ≤ 1 → v (g x - x) < 1)
    (hπ : g B.pi = B.pi) (hz : g z = z) : ∀ i, g (P.resolvent.root i) = P.resolvent.root i := by
  let R := P.resolvent
  let x := R.root P.index
  let hv := Values.of_two (R := B) (v := v) h2
  have hh := residue_trivial_ring v g hg
  have hη := P.eta_fixed g.toRingEquiv hh
  have hζ := P.fixes_zeta h2 g.toRingEquiv hh
  have hSep {i j : Fin 4} (hne : i ≠ j) : v B.pi ^ (8 + n) < v (R.root i - R.root j) := by
    have hηc : v (R.eta - 1) ≤ v (2 : L) ∨ R.eta = 2 := P.eta_near_one_or_two
    rcases hηc with hc | hc
    · have he : v R.eta = 1 := by
        have hlt : v (R.eta - 1) < v 1 := by simpa only [map_one] using hc.trans_lt h2
        simpa only [map_one] using v.map_eq_of_sub_lt hlt
      rw [R.unit_separation v h2 (intCast_valuation_le_one v b) he hne, hv.two]
      exact pow_lt_pow_right_of_lt_one₀ hv.pi_pos hv.pi_lt_one (by omega)
    · have hbo : Odd b := hpar.resolve_left fun ho => by
        have he := P.eta_unit_of_odd h2 ho
        rw [show P.resolvent.eta = 2 from hc] at he
        exact h2.ne he
      have hb : v (b : L) = 1 := by
        refine (intCast_valuation_le_one v b).antisymm (not_lt.mp fun he => ?_)
        have hd := (intCast_valuation_lt_one_iff v h2 b).mp he
        have hb₂ := Int.odd_iff.mp hbo
        omega
      rw [R.two_separation v h2 hb (congrArg v hc) hv.two.symm hne]
      exact pow_lt_pow_right_of_lt_one₀ hv.pi_pos hv.pi_lt_one (by omega)
  have hπ₀ : B.pi ≠ 0 := (map_ne_zero v).mp hv.pi_pos.ne'
  have hx : v (x - z) ≤ v B.pi ^ (8 + n) := by
    rw [← neg_sub z x, v.map_neg]
    exact P.close
  have hgx : v (g x - z) ≤ v B.pi ^ (8 + n) := by
    rw [← map_pow] at hx ⊢
    exact valuation_sub_le_of_residue_trivial v g hg hz (by rw [map_pow, hπ]) (pow_ne_zero _ hπ₀) hx
  have hsmall := v.map_sub_le hgx hx
  rw [show g x - z - (x - z) = g x - x by ring] at hsmall
  have hroot : quartic (a : L) (b : L) (g x) = 0 := by
    simpa only [quartic, map_add, map_sub, map_mul, map_pow, map_ofNat, map_intCast, map_zero] using
      congrArg g (R.quartic_zero P.index)
  obtain ⟨i, hi⟩ := (R.quartic_zero_iff _).mp hroot
  have hix : i = P.index := by
    by_contra hne
    rw [hi] at hsmall
    exact (hSep hne).not_ge hsmall
  apply R.fixes_all_of_fixes_one g.toRingEquiv (map_intCast g a) (map_intCast g b) hη hζ P.injective
  exact hi.trans (congrArg R.root hix)

private theorem twist_index_square (B : Realization L) {s d : ℤ}
    (hs : s = 1 ∨ s = -1) (hd : d ∣ 6) :
    ∃ q : L, q ∈ radicalField B.basis ∧ q ≠ 0 ∧
      ((d : L) * (s : L)) = (if d % 2 = 0 then (2 : L) else 1) * q ^ 2 := by
  let F := radicalField B.basis
  let u := B.i * (2 * B.basis.z + 1)
  have hu : u ^ 2 = 3 := by
    dsimp [u]
    rw [mul_pow, B.i_sq]
    have hz : B.basis.z ^ 2 + B.basis.z + 1 = 0 := by linear_combination B.basis.z_sq
    linear_combination -4 * hz
  have hui : u ∈ F := mul_mem B.i_mem
    (add_mem (mul_mem (F.natCast_mem 2) (z_mem _)) (one_mem F))
  have hi₀ : B.i ≠ 0 := fun h => by
    have hi := B.i_sq
    rw [h] at hi
    norm_num at hi
  have hu₀ : u ≠ 0 := fun h => by rw [h] at hu; norm_num at hu
  have hneg : (u * B.i) ^ 2 = -3 := by rw [mul_pow, hu, B.i_sq]; ring
  rcases hs with rfl | rfl <;> rcases twist_divisors hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | refine ⟨1, one_mem F, one_ne_zero, ?_⟩
      norm_num
      done
    | refine ⟨B.i, B.i_mem, hi₀, ?_⟩
      norm_num [B.i_sq]
      done
    | refine ⟨u, hui, hu₀, ?_⟩
      norm_num [hu]
      done
    | refine ⟨u * B.i, mul_mem hui B.i_mem, mul_ne_zero hu₀ hi₀, ?_⟩
      norm_num [hneg]

private theorem scale_to_switch_square (B : RadicalBasis L) (i : Fin 4) :
    ∃ q : L, q ∈ radicalField B ∧ q ≠ 0 ∧
      2 * (referenceRoot i).eval B = (referenceRoot (switchClass i)).eval B * q ^ 2 := by
  fin_cases i
  · exact ⟨1, one_mem _, one_ne_zero, by simp [switchClass, referenceRoot_eval_twice_zero]⟩
  · exact ⟨1, one_mem _, one_ne_zero, by simp [switchClass, referenceRoot_eval_twice_one]⟩
  · exact ⟨2, (radicalField B).natCast_mem 2, by norm_num, by
      simp [switchClass, referenceRoot_eval_twice_zero]; ring⟩
  · exact ⟨2, (radicalField B).natCast_mem 2, by norm_num, by
      simp [switchClass, referenceRoot_eval_twice_one]; ring⟩

/-- The selected actual root, after applying its twist, has the character
specified by the finite square-defect certificates. -/
theorem fixes_sqrt_actual_to_class (v : Valuation L Γ₀) (h2 : v 2 < 1) (B : Realization L)
    {a b d s : ℤ} (hd : d ∣ 6) (hs : s = 1 ∨ s = -1) (j : Fin 13)
    (P : LocalRoot v B.basis a b ((s : L) * (approximateRoot j).eval B.basis) (approximateRootLevel j))
    (hpar : Odd (a ^ 2 + b ^ 3) ∨ Odd b)
    (g : L ≃ₐ[ℚ] L) (hg : ∀ z, v z ≤ 1 → v (g z - z) < 1)
    (hfix : ∀ z ∈ radicalField B.basis, g z = z) {r : L}
    (hr : r ^ 2 = ((d : L) * P.resolvent.root P.index) / (referenceRoot (twistClass j d)).eval B.basis) :
    g r = r := by
  let F := radicalField B.basis
  let X := P.resolvent.root P.index
  let Y := (approximateRoot j).eval B.basis
  let R := (referenceRoot (comparisonClass j)).eval B.basis
  let R' := (referenceRoot (twistClass j d)).eval B.basis
  let δ : L := if d % 2 = 0 then 2 else 1
  have hv := Values.of_two (R := B.basis) (v := v) h2
  have hδ : δ ≠ 0 := by dsimp only [δ]; split <;> norm_num
  have hdL : (d : L) ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero (by decide : (6 : ℤ) ≠ 0) hd
  have hsL : (s : L) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hY := approximateRoot_ne_zero v hv j
  have hR := referenceRoot_ne_zero v hv (comparisonClass j)
  have hR' := referenceRoot_ne_zero v hv (twistClass j d)
  have hgX := local_root_fixed v h2 P hpar g hg (hfix _ (pi_mem _))
    (hfix _ (mul_mem (F.intCast_mem s) (expression_mem _ _))) P.index
  have hvY : v ((s : L) * Y) = v B.basis.pi ^ approximateRootLevel j := by
    rw [map_mul, approximateRoot_valuation hv j]
    rcases hs with rfl | rfl <;> simp [v.map_neg]
  have hclose : v (X - (s : L) * Y) ≤ v (2 : L) ^ 2 * v ((s : L) * Y) := by
    rw [← neg_sub ((s : L) * Y) X, v.map_neg, hvY, hv.two, ← pow_mul, ← pow_add]
    exact P.close
  have hA (z : L) (hz : z ^ 2 = ((d : L) * X) / ((d : L) * ((s : L) * Y))) : g z = z := by
    rw [mul_div_mul_left _ _ hdL] at hz
    exact fixes_sqrt_ratio_of_close v h2 g hg (mul_ne_zero hsL hY) hgX
      (hfix _ (mul_mem (F.intCast_mem s) (expression_mem _ _))) hclose z hz
  obtain ⟨q, hqF, hq₀, hq⟩ := twist_index_square B hs hd
  have hB (z : L) (hz : z ^ 2 = ((d : L) * ((s : L) * Y)) / (δ * R)) : g z = z := by
    rw [← mul_assoc, hq,
      show δ * q ^ 2 * Y / (δ * R) = (Y / R) * q ^ 2 by field_simp [hδ, hR]] at hz
    exact fixes_sqrt_mul_square g hq₀ (hfix _ hqF)
      (fun z hz => fixes_sqrt_ratio_to_reference v h2 _ j g hg hfix hz) hz
  have hC (z : L) (hz : z ^ 2 = (δ * R) / R') : g z = z := by
    have hc : ∃ q : L, q ∈ F ∧ q ≠ 0 ∧ δ * R = R' * q ^ 2 := by
      by_cases he : d % 2 = 0
      · simpa only [δ, R, R', twistClass, ite_eq_left he] using scale_to_switch_square B.basis (comparisonClass j)
      · exact ⟨1, one_mem F, one_ne_zero, by simp [δ, R, R', twistClass, he]⟩
    obtain ⟨q, hqF, -, hq⟩ := hc
    rw [hq, mul_div_cancel_left₀ _ hR'] at hz
    obtain he | he := sq_eq_sq_iff_eq_or_eq_neg.mp hz
    · rw [he, hfix _ hqF]
    · rw [he, map_neg, hfix _ hqF]
  exact fixes_sqrt_ratio_trans g (mul_ne_zero hdL (mul_ne_zero hsL hY)) hR' hA
    (fixes_sqrt_ratio_trans g (mul_ne_zero hδ hR) hR' hB hC) r hr

end Conjectures.Goldbach.FnsTwistsAtTwoAux
