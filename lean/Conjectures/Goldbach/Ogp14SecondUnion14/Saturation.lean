import Conjectures.Goldbach.Ogp14SecondUnion14.Height

open Filter WeierstrassCurve Affine
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

lemma height_lower : ∃ err : ℝ, ∀ (pt : curve.Point) (amount : ℕ),
    (pt.naiveHeight - err) * (amount : ℝ)^2 ≤ (amount • pt).naiveHeight := by
  let _ : curve.IsElliptic := elliptic
  obtain ⟨err,bound⟩ := approx_parallelogram_law curve
  have nonneg := (abs_nonneg _).trans (bound 0 0)
  refine ⟨err,fun pt => ?_⟩
  have dif (amount : ℕ) : (pt.naiveHeight - err) * (2 * (amount : ℝ) + 1) ≤
      ((amount+1) • pt).naiveHeight - (amount • pt).naiveHeight := by
    induction amount with
    | zero => simpa [height_zero]
    | succ amount ih =>
      have law := (abs_le.mp (bound ((amount+1) • pt) pt)).1
      have sub : (amount+1) • pt - pt = amount • pt := by rw [succ_nsmul, add_sub_cancel_right]
      rw [← succ_nsmul, sub] at law
      push_cast
      linarith
  intro amount
  induction amount with
  | zero => simp [height_zero]
  | succ amount ih => push_cast; linarith [dif amount]

variable {dim : ℕ} {family : Fin dim → curve.Point}

lemma fixed_divisor (li : LinearIndependent ℤ family) (pt : curve.Point) :
    ∀ᶠ ell : ℕ in atTop, ell.Prime → ∀ coeff : Fin dim → ℤ,
      Fintype.linearCombination ℤ family coeff = ell • pt → ∀ idx, (ell : ℤ) ∣ coeff idx := by
  let comb := Fintype.linearCombination ℤ family
  by_cases some : ∃ mult : ℕ, 0 < mult ∧ ∃ vec, comb vec = mult • pt
  · obtain ⟨mult,pos,vec,eq⟩ := some
    filter_upwards [eventually_gt_atTop mult] with ell big
    intro prime coeff rel idx
    have compare : (mult : ℤ) • coeff = (ell : ℤ) • vec := by
      apply li.fintypeLinearCombination_injective
      change comb _ = comb _
      rw [map_smul, map_smul, eq, show comb coeff = ell • pt from rel,
        natCast_zsmul,natCast_zsmul,smul_comm]
    have he := congrFun compare idx
    simp only [Pi.smul_apply,smul_eq_mul] at he
    have dvd : (ell : ℤ) ∣ (mult : ℤ) * coeff idx := ⟨vec idx,he⟩
    exact ((Nat.prime_iff_prime_int.mp prime).dvd_or_dvd dvd).resolve_left
      (fun hd => big.not_ge (Nat.le_of_dvd pos (Int.natCast_dvd_natCast.mp hd)))
  exact Eventually.of_forall fun ell prime coeff eq =>
    (some ⟨ell,prime.pos,coeff,eq⟩).elim

theorem eventually_saturated (li : LinearIndependent ℤ family) :
    ∀ᶠ ell : ℕ in atTop, ell.Prime → ∀ (coeff : Fin dim → ℤ) (pt : curve.Point),
      Fintype.linearCombination ℤ family coeff = ell • pt → ∀ idx, (ell : ℤ) ∣ coeff idx := by
  obtain ⟨cost,_,bound⟩ := height_box family
  obtain ⟨err,low⟩ := height_lower
  have finite := finite_naiveHeight_le curve (cost + err)
  have all := finite.eventually_all.mpr fun pt _ => fixed_divisor li pt
  filter_upwards [all] with ell good
  intro prime coeff pt eq idx
  let comb := Fintype.linearCombination ℤ family
  let rem := fun pos => HMod.hMod (coeff pos) (ell : ℤ)
  let div := fun pos => coeff pos / (ell : ℤ)
  have pos : 0 < (ell : ℤ) := by exact_mod_cast prime.pos
  have small : inBox ell rem := by
    intro index
    have upper := Int.emod_lt_of_pos (coeff index) pos
    have lower := Int.emod_nonneg (coeff index) pos.ne'
    unfold rem
    omega
  have dec : coeff = rem + (ell : ℤ) • div := by
    funext index
    exact (Int.emod_add_mul_ediv _ _).symm
  let base := pt - comb div
  have rel : comb rem = ell • base := by
    change comb coeff = _ at eq
    rw [dec,map_add,map_smul,natCast_zsmul] at eq
    rw [show base = pt - comb div from rfl,nsmul_sub,← eq,add_sub_cancel_right]
  have short : base.naiveHeight ≤ cost + err := by
    have hb := bound ell prime.pos rem small
    rw [show Fintype.linearCombination ℤ family rem = ell • base from rel] at hb
    have gt : 0 < (ell : ℝ) := by exact_mod_cast prime.pos
    exact sub_le_iff_le_add.mp ((mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < (ell : ℝ)^2)).mp
      ((low base ell).trans hb))
  have hd := good base short prime rem rel idx
  rw [dec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact dvd_add hd (dvd_mul_right _ _)

theorem parameter_indivisible {pts : Points} (hp : GivenPoints pts) :
    ∀ᶠ ell : ℕ in atTop, ell.Prime → ∀ (param : ℤ) (pt : curve.Point),
      parameter pts param ≠ ell • pt := by
  have li : LinearIndependent ℤ pts := Fintype.linearIndependent_iff.mpr (independent hp)
  filter_upwards [eventually_saturated li] with ell sat
  intro prime param pt eq
  have hd := sat prime (fun idx => param ^ idx.val) pt eq 0
  simp only [Fin.val_zero,pow_zero] at hd
  exact (Nat.prime_iff_prime_int.mp prime).not_isUnit (isUnit_of_dvd_one hd)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
