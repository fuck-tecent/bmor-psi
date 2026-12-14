import Conjectures.Goldbach.Ogp14SecondUnion14.Characters

open OAI.NumberTheory.Transcendence Arith Local WeierstrassCurve Affine FiniteLevel IsUltrametricDist
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem model_squarefree : Squarefree model.Δ.natAbs := by
  have first : Nat.Prime 3527 := by norm_num
  have second : Nat.Prime 518717629 := by norm_num
  rw [discriminant]
  change Squarefree (3527 * 518717629 : ℕ)
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 3527 518717629)).mpr
    ⟨(Nat.prime_iff.mp first).squarefree,(Nat.prime_iff.mp second).squarefree⟩

variable {prime : Nat.Primes}

theorem int_norm_unit {num : ℤ} (nd : ¬ prime.val ∣ num.natAbs) :
    ‖(num : Qpbar prime.val)‖ = 1 := by
  have unit : IsUnit (num : locIntegers prime) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit,map_intCast]
    change (num : ResP prime) ≠ 0
    intro zero
    apply nd
    rw [← CharP.cast_eq_zero_iff (ResP prime) prime.val]
    rcases le_total 0 num with pos | neg
    · rw [← Int.cast_natCast,Int.natAbs_of_nonneg pos,zero]
    · rw [← Int.cast_natCast,Int.ofNat_natAbs_of_nonpos neg,Int.cast_neg,zero,neg_zero]
  have eq := isUnit_iff_norm.mp unit
  change ‖((num : locIntegers prime) : Qpbar prime.val)‖ = 1 at eq
  simpa using eq

theorem discr_lower (prime : Nat.Primes) :
    ‖(prime.val : Qpbar prime.val)‖ ^ 2 < ‖(model.Δ : Qpbar prime.val)‖ := by
  have bound : ‖(prime.val : Qpbar prime.val)‖ < 1 := by
    rw [norm_p prime.val]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast prime.property.one_lt)
  by_cases div : prime.val ∣ model.Δ.natAbs
  · obtain ⟨quot,eq⟩ := Int.natCast_dvd.mpr div
    have nd : ¬ prime.val ∣ quot.natAbs := by
      intro dvd
      apply Nat.squarefree_iff_prime_squarefree.mp model_squarefree prime.val prime.property
      rw [eq,Int.natAbs_mul,Int.natAbs_natCast]
      exact mul_dvd_mul_left _ dvd
    rw [eq,Int.cast_mul,Int.cast_natCast,norm_mul,int_norm_unit nd,mul_one,sq]
    have pos : 0 < ‖(prime.val : Qpbar prime.val)‖ := by
      rw [norm_p prime.val]
      exact inv_pos.mpr (by exact_mod_cast prime.property.pos)
    exact mul_lt_of_lt_one_right pos bound
  · rw [int_norm_unit div,sq]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) bound.le) bound

lemma discr_identity {field : Type} [Field field] (absc ord : field)
    (equation : ord ^ 2 + ord = absc ^ 3 - 1387 * absc + 68046) :
    let deriv := 3 * absc ^ 2 - 1387
    let vert := 2 * ord + 1
    (model.Δ : field) = deriv ^ 2 * (144 * absc ^ 2 - 64 * deriv) +
      vert ^ 2 * (-27 * vert ^ 2 - 432 * absc ^ 3 + 216 * deriv * absc) := by
  dsimp only
  rw [show (2 * ord + 1) ^ 2 = 4 * (ord ^ 2 + ord) + 1 by ring,equation,discriminant]
  push_cast
  ring

lemma norm_poly_sub {left right : Qpbar prime.val} (hl : ‖left‖ ≤ 1) (hr : ‖right‖ ≤ 1) :
    ‖left - right‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans (max_le hl (by rwa [norm_neg]))

lemma unram_bound {val : Qpbar prime.val} (mem : val ∈ unram prime.val) (small : ‖val‖ < 1) :
    ‖val‖ ≤ ‖(prime.val : Qpbar prime.val)‖ := by
  rw [norm_p prime.val]
  simpa using norm_le_zpow_of_mem_unram mem (-1) (by simpa using small)

lemma unram_smooth {absc ord : Qpbar prime.val}
    (equation : ord ^ 2 + ord = absc ^ 3 - 1387 * absc + 68046)
    (integral : ‖absc‖ ≤ 1) (hx : absc ∈ unram prime.val) (hy : ord ∈ unram prime.val)
    (singX : ‖3 * absc ^ 2 - 1387‖ < 1) (singY : ‖2 * ord + 1‖ < 1) : False := by
  let deriv := 3 * absc ^ 2 - 1387
  let vert := 2 * ord + 1
  have dx : ‖deriv‖ ≤ ‖(prime.val : Qpbar prime.val)‖ :=
    unram_bound (by unfold deriv; exact sub_mem (mul_mem (natCast_mem _ 3) (pow_mem hx 2)) (natCast_mem _ 1387)) singX
  have dy : ‖vert‖ ≤ ‖(prime.val : Qpbar prime.val)‖ :=
    unram_bound (by unfold vert; exact add_mem (mul_mem (natCast_mem _ 2) hy) (one_mem _)) singY
  have const (num : ℕ) : ‖(num : Qpbar prime.val)‖ ≤ 1 := norm_natCast_le_one _ _
  have mul {left right : Qpbar prime.val} (hl : ‖left‖ ≤ 1) (hr : ‖right‖ ≤ 1) : ‖left * right‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans hr
  have pow {val : Qpbar prime.val} (hv : ‖val‖ ≤ 1) (exp : ℕ) : ‖val ^ exp‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hv
  have first : ‖144 * absc ^ 2 - 64 * deriv‖ ≤ 1 :=
    norm_poly_sub (mul (const 144) (pow integral 2)) (mul (const 64) singX.le)
  have second : ‖-27 * vert ^ 2 - 432 * absc ^ 3 + 216 * deriv * absc‖ ≤ 1 := by
    apply (norm_add_le_max _ _).trans
    apply max_le _ (mul (mul (const 216) singX.le) integral)
    exact norm_poly_sub (mul (by rw [norm_neg]; exact const 27) (pow singY.le 2))
      (mul (const 432) (pow integral 3))
  apply (discr_lower prime).not_ge
  rw [discr_identity absc ord equation]
  apply (norm_add_le_max _ _).trans
  apply max_le
  · rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) first).trans (pow_le_pow_left₀ (norm_nonneg _) dx 2)
  · rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) second).trans (pow_le_pow_left₀ (norm_nonneg _) dy 2)

def smooth (emb : EmbP prime) : AddSubgroup geometric.Point :=
  ((locCurve emb).toAffine.nonsingularReduction (locVal prime)).comap (locMap emb)

lemma geo_equation {absc ord : qbar} (good : geometric.Nonsingular absc ord) :
    ord ^ 2 + ord = absc ^ 3 - 1387 * absc + 68046 := by
  have eq := (equation_iff absc ord).mp good.1
  simpa [geometric,curve,model,WeierstrassCurve.baseChange,WeierstrassCurve.map,toAffine,sub_eq_add_neg] using eq

lemma local_equation (emb : EmbP prime) {absc ord : qbar} (good : geometric.Nonsingular absc ord) :
    emb ord ^ 2 + emb ord = emb absc ^ 3 - 1387 * emb absc + 68046 := by
  simpa only [map_add,map_pow,map_sub,map_mul,map_ofNat] using congrArg emb (geo_equation good)

lemma small_residue (val : locIntegers prime) :
    IsLocalRing.residue (locIntegers prime) val = 0 ↔ ‖(val : Qpbar prime.val)‖ < 1 := by
  rw [← not_iff_not,not_lt]
  change IsLocalRing.residue (locIntegers prime) val ≠ 0 ↔ _
  rw [IsLocalRing.residue_ne_zero_iff_isUnit,isUnit_iff_norm]
  exact ⟨fun eq => eq.ge,fun ge => le_antisymm (norm_le_one val) ge⟩

set_option maxHeartbeats 1000000 in
lemma nodal_coords (emb : EmbP prime) {absc ord : qbar} (good : geometric.Nonsingular absc ord)
    (sing : Point.some absc ord good ∉ smooth emb) :
    ‖emb absc‖ ≤ 1 ∧ ‖emb ord‖ ≤ 1 ∧ ‖3 * emb absc ^ 2 - 1387‖ < 1 ∧ ‖2 * emb ord + 1‖ < 1 ∧
    3 * rho emb absc ^ 2 = 1387 ∧ 8 * 1387 * rho emb absc = 3 * 272185 := by
  have lift : (locCurve emb).toAffine.Nonsingular (emb absc) (emb ord) :=
    (geometric.map_nonsingular emb.injective absc ord).mpr good
  change Point.mapAlong emb emb.injective (Point.some absc ord good) ∉
    (locCurve emb).toAffine.nonsingularReduction (locVal prime) at sing
  rw [Point.mapAlong_some] at sing
  have hx : locVal prime (emb absc) ≤ 1 := le_of_not_gt (fun high =>
    sing (mem_nonsingularReduction_of_one_lt (locVal prime) (by rwa [Point.xCoord_some])))
  have hy := valuation_y_le_one_of_valuation_x_le_one (locVal prime) lift.left hx
  have ax : ‖emb absc‖ ≤ 1 := NNReal.coe_le_coe.mpr hx
  have ay : ‖emb ord‖ ≤ 1 := NNReal.coe_le_coe.mpr hy
  have fst : smallLift emb absc = ⟨emb absc,(Valuation.mem_valuationSubring_iff _ _).mpr hx⟩ :=
    lift_unique emb rfl
  have snd : smallLift emb ord = ⟨emb ord,(Valuation.mem_valuationSubring_iff _ _).mpr hy⟩ :=
    lift_unique emb rfl
  have bad : ¬ (locRed emb).toAffine.Nonsingular (rho emb absc) (rho emb ord) := by
    unfold rho
    rw [fst,snd]
    exact fun proof => sing ((some_mem_nonsingularReduction_iff (locVal prime) lift hx).mpr proof)
  have numeral (num : ℕ) [num.AtLeastTwo] : ((ofNat(num) : locIntegers prime) : Qpbar prime.val) = ofNat(num) :=
    map_ofNat (locIntegers prime).subtype num
  have eq : smallLift emb ord ^ 2 + smallLift emb ord =
      smallLift emb absc ^ 3 - 1387 * smallLift emb absc + 68046 := by
    apply Subtype.ext
    simp [numeral,lift_eq emb ax,lift_eq emb ay,local_equation emb good]
  have redEq : rho emb ord ^ 2 + rho emb ord = rho emb absc ^ 3 - 1387 * rho emb absc + 68046 := by
    simpa only [rho,map_ofNat,map_mul,map_sub,map_add,map_pow] using congrArg (IsLocalRing.residue (locIntegers prime)) eq
  rw [locRed_eq,nonsingular_iff,equation_iff] at bad
  simp [red,toAffine,WeierstrassCurve.map,model,map_ofNat,← sub_eq_add_neg,redEq] at bad
  have deriv : 3 * rho emb absc ^ 2 = 1387 := sub_eq_zero.mp bad.1.symm
  have vert : 2 * rho emb ord + 1 = 0 := by linear_combination bad.2
  refine ⟨ax,ay,?_,?_,deriv,?_⟩
  · have zero : IsLocalRing.residue (locIntegers prime) (3 * smallLift emb absc ^ 2 - 1387) = 0 := by
      simpa [rho,map_ofNat] using sub_eq_zero.mpr deriv
    have norm := (small_residue _).mp zero
    simpa [numeral,lift_eq emb ax] using norm
  · have zero : IsLocalRing.residue (locIntegers prime) (2 * smallLift emb ord + 1) = 0 := by
      simpa [rho,map_ofNat] using vert
    have norm := (small_residue _).mp zero
    simpa [numeral,lift_eq emb ay] using norm
  · linear_combination 12 * redEq + 4 * rho emb absc * deriv - 3 * (2 * rho emb ord + 1) * vert

theorem fixed_smooth (emb : EmbP prime) (pt : geometric.Point)
    (fix : ∀ elem ∈ inertia prime.val, galoisAct (resQ emb elem) pt = pt) : pt ∈ smooth emb := by
  cases pt with
  | zero => exact (smooth emb).zero_mem
  | some absc ord good =>
    by_contra sing
    obtain ⟨hx,_,dx,dy,_⟩ := nodal_coords emb good sing
    have fixed (elem : GQp prime.val) (mem : elem ∈ inertia prime.val) :
        elem (emb absc) = emb absc ∧ elem (emb ord) = emb ord := by
      rw [← resQ_apply,← resQ_apply]
      have same := fix elem mem
      rw [galoisAct,Point.mapEquiv_apply,Point.map_some,Point.some.injEq] at same
      exact ⟨congrArg emb same.1,congrArg emb same.2⟩
    refine unram_smooth (local_equation emb good) hx ?_ ?_ dx dy
    · rw [mem_unram]
      exact fun elem mem => (fixed elem mem).1
    · rw [mem_unram]
      exact fun elem mem => (fixed elem mem).2

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
