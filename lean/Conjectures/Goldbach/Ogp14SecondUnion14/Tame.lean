import Conjectures.Goldbach.Ogp14SecondUnion14.Level

open OAI.NumberTheory.Transcendence Arith Local WeierstrassCurve Affine FiniteLevel ArtinTwo IsUltrametricDist
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {ell : ℕ} [hp : Fact ell.Prime]

lemma ultra_diff (left right : Qpbar ell) : ‖left - right‖ ≤ max ‖left‖ ‖right‖ := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans_eq (by rw [norm_neg])

lemma residue_trans {fst snd third : Qpbar ell} (left : ‖fst - snd‖ < 1) (right : ‖snd - third‖ < 1) :
    ‖fst - third‖ < 1 := by
  have bound := (norm_add_le_max _ _).trans_lt (max_lt left right)
  rwa [sub_add_sub_cancel] at bound

lemma character_equal {left right : (ZMod ell)ˣ}
    (close : ‖(left.val.val : Qpbar ell) - (right.val.val : Qpbar ell)‖ < 1) : left = right := by
  let place : Nat.Primes := ⟨ell,hp.out⟩
  have zero : IsLocalRing.residue (locIntegers place)
      ((left.val.val : locIntegers place) - (right.val.val : locIntegers place)) = 0 := by
    apply (small_residue _).mpr
    change ‖(locIntegers place).subtype ((left.val.val : locIntegers place) - (right.val.val : locIntegers place))‖ < 1
    rw [map_sub,map_natCast,map_natCast]
    exact close
  rw [map_sub,map_natCast,map_natCast,sub_eq_zero] at zero
  apply Units.ext
  apply (inclP place).injective
  rw [← ZMod.natCast_zmod_val left.val,← ZMod.natCast_zmod_val right.val,map_natCast,map_natCast]
  exact zero

lemma ratio_congr (elem : GQp ell) (mem : elem ∈ inertia ell)
    {left right : Qpbar ell} (nz : right ≠ 0) (same : ‖left‖ = ‖right‖) :
    ‖elem left / left - elem right / right‖ < 1 := by
  have pos := norm_pos_iff.mpr nz
  have ne := norm_pos_iff.mp (same.symm ▸ pos : 0 < ‖left‖)
  have inert := mem_inertia_iff_norm.mp mem (left / right) (by rw [norm_div,same,div_self pos.ne'])
  have eq : elem left / left - elem right / right =
      (elem (left / right) - left / right) * (elem right / left) := by
    rw [map_div₀]
    have nonzero := (map_ne_zero elem).mpr nz
    field_simp
  rwa [eq,norm_mul,norm_div,norm_gqp_apply,same,div_self pos.ne',mul_one]

lemma power_ratio {root : Qpbar ell} (nz : root - 1 ≠ 0) (norm : ‖root‖ = 1)
    (close : ‖root - 1‖ < 1) (num : ℕ) : ‖(root ^ num - 1) / (root - 1) - (num : Qpbar ell)‖ < 1 := by
  induction num with
  | zero => simp
  | succ num ih =>
    have eq : (root ^ (num + 1) - 1) / (root - 1) - ((num + 1 : ℕ) : Qpbar ell) =
        root * ((root ^ num - 1) / (root - 1) - num) + num * (root - 1) := by
      rw [pow_succ,Nat.cast_succ]
      field_simp
      ring
    rw [eq]
    apply (norm_add_le_max _ _).trans_lt
    rw [norm_mul,norm_mul,norm,one_mul]
    exact max_lt ih ((mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one _ _)).trans_lt close)

theorem character_from_parameter (emb : qbar →+* Qpbar ell) (elem : GQp ell) (mem : elem ∈ inertia ell)
    {param : Qpbar ell} (radius : ‖param‖ ^ (ell - 1) = ‖(ell : Qpbar ell)‖)
    {scalar : (ZMod ell)ˣ} (close : ‖elem param / param - (scalar.val.val : Qpbar ell)‖ < 1) :
    scalar = modCyc ell (resQ emb elem) := by
  obtain ⟨zeta,prim⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot qbar ell
  have root := prim.map_of_injective emb.injective
  have same : ‖emb zeta - 1‖ ^ (ell - 1) = ‖(ell : Qpbar ell)‖ := by
    have pow : IsPrimitiveRoot (emb zeta) (ell ^ (0 + 1)) := by simpa using root
    simpa [Nat.totient_prime hp.out] using pow.ultra_norm_sub_one_pow
  have high : 0 < ell - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have normEq : ‖param‖ = ‖emb zeta - 1‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) high.ne').mp (radius.trans same.symm)
  have nz : emb zeta - 1 ≠ 0 := sub_ne_zero.mpr (root.ne_one hp.out.one_lt)
  have low : ‖emb zeta - 1‖ < 1 := by
    by_contra! ge
    have bound := one_le_pow₀ ge (n := ell - 1)
    rw [same,norm_p ell] at bound
    exact (inv_lt_one_of_one_lt₀ (show (1 : ℝ) < ell by exact_mod_cast hp.out.one_lt)).not_ge bound
  apply character_equal
  refine residue_trans (by rw [norm_sub_rev]; exact close) (residue_trans (ratio_congr elem mem nz normEq) ?_)
  rw [map_sub,map_one,← resQ_apply,modCyc_spec _ prim.pow_eq_one,map_pow]
  exact power_ratio nz (root.norm_is_one hp.out.ne_zero) low _

def ParameterEstimates (ell : ℕ) [hp : Fact ell.Prime] : Prop :=
  ∀ emb : qbar →+* Qpbar ell, ∀ vec : Vec ell, ∀ character, ActsOn vec character →
    ∀ absc ord : qbar, ∀ good : geometric.Nonsingular absc ord,
      torsionPoint ell vec = Point.some absc ord good → 1 < ‖emb absc‖ →
      let param := emb absc / emb ord
      ‖param‖ ^ (ell - 1) = ‖(ell : Qpbar ell)‖ ∧
      ∀ elem ∈ inertia ell, ‖elem param / param - ((character (resQ emb elem)).val.val : Qpbar ell)‖ < 1

theorem formal_of_parameter (estimates : ParameterEstimates ell) : FormalCharacter ell := by
  intro emb vec character act absc ord good pt high elem mem
  obtain ⟨radius,close⟩ := estimates emb vec character act absc ord good pt high
  exact character_from_parameter emb elem mem radius (close elem mem)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
