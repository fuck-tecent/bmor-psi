import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TraceDefs
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftCore
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SplitTower
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveComm
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftRelations
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftEuler
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TeichSum

/-!
The shifted extraction needs strictly positive multiples of the period,
including at the coordinate hyperplanes. We add a negative mass at zero
before taking the sixfold product. The roots of unity argument follows
IterTrace in FriedlanderIwaniec1985Tau3Ap58over115 and DiskFrobenius in
Deligne1977HyperKloostermanKl3PrimeBound. The latter was adapted from
Google DeepMind formal-papers, Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DiskFrobenius.lean
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section
namespace Dwork.FKM.Tr
open Finset
open scoped Classical

variable {p m : ℕ} [Fact p.Prime]

theorem period_pos (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) : 0 < p^m-1 := by
  have := one_lt_pow₀ (Fact.out : p.Prime).one_lt (show m ≠ 0 by omega)
  omega

private theorem eval_units (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∑ x : (FqSubfield p 1 m)ˣ, teichLift p (x : FqSubfield p 1 m).1 ^ n) =
      if p^m-1 ∣ n then ((p^m-1:ℕ):ℂ_[p]) else 0 := by
  obtain ⟨ζ,hζ⟩ := exists_isPrimitiveRoot_padicComplex (p := p) (period_pos p hm)
  obtain ⟨e,he⟩ := exists_teichLift_units_equiv (d := 1) (m := m) le_rfl hm
    (show IsPrimitiveRoot ζ (p ^ (1*m) - 1) by simpa only [one_mul] using hζ)
  rw [show (∑ x : (FqSubfield p 1 m)ˣ, teichLift p (x : FqSubfield p 1 m).1 ^ n) =
      ∑ j : Fin (p^(1*m)-1), (ζ ^ n)^j.val from
        Fintype.sum_equiv e _ _ (fun x => by rw [he, ← pow_mul, mul_comm, pow_mul])]
  rw [Fin.sum_univ_eq_sum_range (fun i => (ζ ^ n)^i), one_mul]
  split_ifs with h
  · simp [(hζ.pow_eq_one_iff_dvd n).mpr h]
  · have hn : ζ ^ n - 1 ≠ 0 := sub_ne_zero.mpr (mt (hζ.pow_eq_one_iff_dvd n).mp h)
    apply (mul_eq_zero.mp _).resolve_right hn
    rw [geom_sum_mul, ← pow_mul, mul_comm n, pow_mul, hζ.pow_eq_one, one_pow, sub_self]

private theorem sum_nonzero {K : Type*} [Field K] [Fintype K] [Fintype Kˣ]
    (f : K → ℂ_[p]) : ∑ x, f x = (∑ x : Kˣ, f x) + f 0 := by
  rw [← sum_erase_add univ f (mem_univ 0)]
  congr 1
  symm
  refine sum_bij (fun x _ => (x:K)) (fun x _ => mem_erase.mpr ⟨x.ne_zero, mem_univ _⟩)
    (fun x _ y _ h => Units.ext h) ?_ (fun x _ => rfl)
  intro y hy
  exact ⟨Units.mk0 y (mem_erase.mp hy).1, mem_univ _, rfl⟩

private theorem eval_all (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∑ x : FqSubfield p 1 m,
      (if x = 0 then -((p^m-1:ℕ):ℂ_[p]) else 1) * teichLift p x.1 ^ n) =
      if 0 < n ∧ p^m-1 ∣ n then ((p^m-1:ℕ):ℂ_[p]) else 0 := by
  rw [sum_nonzero]
  simp only [Units.ne_zero, ite_false, one_mul, eval_units p hm, ite_true,
    ZeroMemClass.coe_zero, teichLift_zero]
  cases n with
  | zero => simp
  | succ n => simp

private def diag (P : ℕ) (v : Idx) : Idx := fun j => P * (v j + 1)

private theorem diag_inj {P : ℕ} (hP : 0 < P) : Function.Injective (diag P) := by
  intro v w h
  funext j
  exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hP (congrFun h j))

private theorem diag_full (P : ℕ) (v : Idx) (hv : ∀ j, 0 < v j ∧ P ∣ v j) :
    v ∈ Set.range (diag P) := by
  choose w hw using fun j => (hv j).2
  refine ⟨fun j => w j - 1, ?_⟩
  funext j
  have hwj : 1 ≤ w j := by
    by_contra! h
    have hc := (hv j).1
    rw [hw j, show w j = 0 by omega, mul_zero] at hc
    omega
  exact (congrArg (P * ·) (Nat.sub_add_cancel hwj)).trans (hw j).symm

private theorem weighted_monomial {m : ℕ} (hm : 1 ≤ m) (v : Idx) :
    (∑ x : Fin 6 → FqSubfield p 1 m, weights x * ∏ j, τ x j ^ v j) =
      if ∀ j, 0 < v j ∧ p^m-1 ∣ v j then ((p^m-1:ℕ):ℂ_[p])^6 else 0 := by
  have h := Fintype.prod_sum (fun (j : Fin 6) (x : FqSubfield p 1 m) =>
    (if x = 0 then -((p^m-1:ℕ):ℂ_[p]) else 1) * teichLift p x.1 ^ v j)
  simp only [eval_all p hm, prod_ite_zero, mem_univ, forall_const, prod_const,
    card_univ, Fintype.card_fin, prod_mul_distrib] at h
  exact h.symm


private theorem diag_sum {P : ℕ} (hp : 0 < P) (f : Idx → ℂ_[p]) :
    (∑' v, f (diag P v)) =
      ∑' v, if ∀ j, 0 < v j ∧ P ∣ v j then f v else 0 := by
  have he : Function.support (fun v => if ∀ j, 0 < v j ∧ P ∣ v j then f v else 0)
      ⊆ Set.range (diag P) := by
    intro v hv
    exact diag_full P v (by by_contra h; exact hv (ite_eq_right h))
  rw [← (diag_inj hp).tsum_eq he]
  refine tsum_congr fun v => (ite_eq_left ?_).symm
  exact fun j => ⟨Nat.mul_pos hp (Nat.succ_pos _), dvd_mul_right _ _⟩

theorem trace_filter {m : ℕ} (hm : 1 ≤ m) (f : DworkSpace p 6 0) :
    ((p^m-1:ℕ):ℂ_[p])^6 * (∑' v : Idx, f.coeff (fun j => (p^m-1)*(v j+1))) =
      ∑ x : Fin 6 → FqSubfield p 1 m, weights x * ev x 0 f le_rfl := by
  let U (x : Fin 6 → FqSubfield p 1 m) (v : Idx) :=
    weights x * (f.coeff v * ∏ j, τ x j ^ v j)
  have hs (x : Fin 6 → FqSubfield p 1 m) : Summable (U x) := by
    have hx : ∀ j, ‖τ x j‖ ≤ (p:ℝ) ^ (0:ℝ) := by
      simpa only [pow_zero, pow_one] using norm_τ_pow x 0 (ρ := 0) le_rfl
    exact (DworkSpace.summable_eval (τ x) hx f).mul_left _
  have he (x : Fin 6 → FqSubfield p 1 m) :
      weights x * ev x 0 f le_rfl = ∑' v : Idx, U x v := by
    change weights x * (∑' v : Idx, f.coeff v * ∏ j, (τ x j ^ (p^0)) ^ v j) = _
    simp only [pow_zero, pow_one, U, tsum_mul_left]
  change _ * (∑' v : Idx, f.coeff (diag (p^m-1) v)) = _
  simp_rw [he]
  rw [← Summable.tsum_finsetSum (fun x _ => hs x), diag_sum (period_pos p hm),
    ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have h (x : Fin 6 → FqSubfield p 1 m) :
      U x v = f.coeff v * (weights x * ∏ j, τ x j ^ v j) := mul_left_comm _ _ _
  simp_rw [h]
  rw [← mul_sum, weighted_monomial hm]
  split_ifs <;> ring

end Dwork.FKM.Tr

end

/-!
Iterating a shifted extraction. Restricting only the coefficient calculation
to the closed unit disk makes all intermediate radii identical. The actual
endomorphisms and their nuclear trace are still on the larger space.
-/

noncomputable section
namespace Dwork.FKM.Tr
open Finset DworkSpace
open scoped Classical

variable {p m : ℕ} [Fact p.Prime] {ρ : ℝ}

private abbrev Disk (p : ℕ) [Fact p.Prime] := DworkSpace p 6 0

private def up (k : ℕ) (hk : 0 < k) (f : Disk p) : Disk p :=
  restrict (show 0 ≤ (k:ℝ)*0 by simp) (dworkUpShift k hk (k-1) f)

private def stretch (k : ℕ) (hk : 0 < k) (f : Disk p) : Disk p :=
  dworkFrob k hk (restrict (show (k:ℝ)*0 ≤ 0 by simp) f)

private theorem up_mul {k : ℕ} (hk : 0 < k) (f g : Disk p) :
    up k hk (stretch k hk f * g) = f * up k hk g := by
  unfold up stretch
  rw [dworkUpShift_mul_dworkFrob hk (by omega), map_mul]
  exact congrArg (fun a : Disk p => a * _)
    (DworkSpace.ext (fun _ => rfl))

private theorem up_one (f : Disk p) : up 1 one_pos f = f := by
  refine DworkSpace.ext fun v => ?_
  change f.coeff (fun j => 1 * v j + (1-1)) = f.coeff v
  simp

private theorem up_comp {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (f : Disk p) :
    up l hl (up k hk f) = up (k*l) (Nat.mul_pos hk hl) f := by
  refine DworkSpace.ext fun v => congrArg (coeff f) ?_
  funext j
  change k * (l * v j + (l-1)) + (k-1) = k*l*v j + (k*l-1)
  have h : k * (l-1) + k = k*l := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hl]
  rw [mul_add, ← mul_assoc]
  omega

private theorem ev_stretch (x : Fin 6 → FqSubfield p 1 m)
    (i : ℕ) (f : DworkSpace p 6 ρ) (hρ : 0 ≤ ρ) :
    ev x 0 (stretch (p^i) (pow_pos (Fact.out : p.Prime).pos _) (restrict hρ f)) le_rfl =
      ev x i f hρ := by
  have hx : ∀ j, ‖τ x j‖ ≤ (p:ℝ) ^ (0:ℝ) := by
    simpa only [pow_zero, pow_one] using norm_τ_pow x 0 (ρ := 0) le_rfl
  unfold stretch
  simp only [ev, pow_zero, pow_one]
  rw [eval_dworkFrob]
  rfl

private def joined (hρ : 0 ≤ ρ) (f : ℕ → DworkSpace p 6 ρ) (d : ℕ) : Disk p :=
  ∏ i ∈ range d, stretch (p^i) (pow_pos (Fact.out : p.Prime).pos _) (restrict hρ (f i))

private theorem ev_joined (hρ : 0 ≤ ρ) (f : ℕ → DworkSpace p 6 ρ)
    (x : Fin 6 → FqSubfield p 1 m) :
    ev x 0 (joined hρ f m) le_rfl = ∏ i ∈ range m, ev x i (f i) hρ := by
  unfold joined ev
  rw [map_prod]
  exact prod_congr rfl fun i _ => ev_stretch x i (f i) hρ

private def small (w : W p) : Disk p := restrict (by norm_num) w

private theorem orbit_up (hρ : 0 ≤ ρ) (T : ℕ → EndW p) (f : ℕ → DworkSpace p 6 ρ)
    (h : ∀ i w, small (T i w) = up p (Fact.out : p.Prime).pos (restrict hρ (f i) * small w))
    (w : W p) (d : ℕ) :
    small (orbit T d w) =
      up (p^d) (pow_pos (Fact.out : p.Prime).pos _) (joined hρ f d * small w) := by
  induction d with
  | zero => simp [orbit, joined, up_one]
  | succ d ih =>
    rw [orbit, ContinuousLinearMap.comp_apply, h, ih, ← up_mul, up_comp]
    unfold joined
    rw [prod_range_succ, ← mul_assoc, mul_comm (stretch _ _ _) (∏ i ∈ range d, _)]
    simp only [pow_succ p d]

private theorem diagonal (k : ℕ) (hk : 0 < k) (f : Disk p) (v : Idx) :
    (up k hk (f * small (mk v))).coeff v =
      f.coeff (fun j => (k-1) * (v j+1)) := by
  let x : Idx := fun j => k * v j + (k-1)
  have hx : v ≤ x := by
    intro j
    exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_add_right _ _)
  have he : x - v = fun j => (k-1)*(v j+1) := by
    funext j
    change k * v j + (k-1) - v j = (k-1)*(v j+1)
    have hs : (k-1) * v j + v j = k * v j := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    rw [mul_add, mul_one]
    omega
  rw [mul_comm]
  change (small (mk v) * f).coeff x = _
  rw [coeff_mul, sum_eq_single_of_mem v (mem_multiIic.mpr hx)]
  · simp only [small, mk, coeff_restrict, coeff_monomial, ite_true, one_mul, he]
  · intro y _ hy
    simp only [small, mk, coeff_restrict, coeff_monomial, ite_eq_right hy, zero_mul]

theorem trace_orbit (hm : 1 ≤ m) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1/6)
    (T : ℕ → EndW p) (f : ℕ → DworkSpace p 6 ρ)
    (h : ∀ i w v, (T i w).coeff v =
      (f i * restrict hr w).coeff (fun j => p * v j + (p-1))) :
    ((p^m-1:ℕ):ℂ_[p])^6 * tr (orbit T m) =
      ∑ x : Fin 6 → FqSubfield p 1 m, weights x * ∏ i ∈ range m, ev x i (f i) hρ := by
  have hs (i : ℕ) (w : W p) :
      small (T i w) = up p (Fact.out : p.Prime).pos (restrict hρ (f i) * small w) := by
    refine DworkSpace.ext fun v => ?_
    rw [show small w = restrict hρ (restrict hr w) from DworkSpace.ext (fun _ => rfl),
      ← map_mul]
    exact h i w v
  have hd (v : Idx) : matrixEntry (dworkToWeightedOp (orbit T m)) v v =
      (joined hρ f m).coeff (fun j => (p^m-1)*(v j+1)) := by
    change (small (orbit T m (mk v))).coeff v = _
    rw [orbit_up hρ T f hs, diagonal]
  unfold tr
  rw [nuclearTrace_def]
  simp_rw [hd]
  exact (trace_filter hm _).trans (sum_congr rfl (fun x _ =>
    congrArg (weights x * ·) (ev_joined hρ f x)))

end Dwork.FKM.Tr

end

/-!
On a Frobenius orbit the geometric factors combine into one factor
of length p^m. Taking the alternating sum over the three omitted
relations then recovers the product of the three differences.
-/

noncomputable section
namespace Dwork.FKM.Tr

open Finset DworkSpace
open scoped Classical

variable {p m : ℕ} [Fact p.Prime]

private theorem geom_self (n : ℕ) (u : ℂ_[p]) :
    geom n u u = n * u^(n-1) := by
  unfold geom
  calc
    _ = ∑ _k ∈ range n, u^(n-1) := by
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.mp hk
      rw [← pow_add, Nat.add_sub_of_le (show k ≤ n-1 by omega)]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem geom_mul {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (u v : ℂ_[p]) :
    geom n u v * geom k (u^n) (v^n) = geom (n*k) u v := by
  by_cases h : u = v
  · subst v
    have hnk : n-1+n*(k-1) = n*k-1 := by
      have h1 : n*(k-1)+n = n*k := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
      omega
    simp only [geom_self, Nat.cast_mul, ← pow_mul]
    rw [mul_mul_mul_comm, ← pow_add, hnk]
  · refine mul_left_cancel₀ (sub_ne_zero.mpr h) ?_
    unfold geom
    rw [← mul_assoc, (Commute.all u v).mul_geom_sum₂,
      (Commute.all (u^n) (v^n)).mul_geom_sum₂, (Commute.all u v).mul_geom_sum₂,
      pow_mul, pow_mul v]

theorem geom_prod (u v : ℂ_[p]) (m : ℕ) :
    (∏ i ∈ range m, geom p (u^(p^i)) (v^(p^i))) = geom (p^m) u v := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    rw [prod_range_succ, ih, geom_mul (pow_pos (Fact.out : p.Prime).pos m)
      (Fact.out : p.Prime).pos, pow_succ]

private theorem flag_prod (j : Bool) (u v : ℂ_[p]) (m : ℕ) :
    (∏ i ∈ range m, if j then 1 else geom p (u^(p^i)) (v^(p^i))) =
      if j then 1 else geom (p^m) u v := by
  cases j <;> simp [geom_prod]

private theorem flag_eval {ρ : ℝ} (e : DworkSpace p 6 ρ →ₐ[ℂ_[p]] ℂ_[p])
    (j : Bool) (u v : DworkSpace p 6 ρ) :
    e (if j then 1 else Shift.h p u v) = if j then 1 else geom p (e u) (e v) := by
  cases j <;> simp [Shift.h, geom, map_sum]

private def evalFactors (q : ℕ) (large j1 j2 j3 : Bool)
    (a b l : ℂ_[p]) (x : Fin 6 → FqSubfield p 1 m) : ℂ_[p] :=
  (if j1 then 1 else geom q (τ x 0 * τ x 3) a) *
  (if j2 then 1 else geom q (if large then τ x 1 * τ x 4 else τ x 4) b) *
  (if j3 then 1 else geom q (if large then τ x 2 * τ x 5 else τ x 1 * τ x 2 * τ x 5)
    (if large then l * (τ x 3 * τ x 4) else l * τ x 3))

private theorem eval_product (large j1 j2 j3 : Bool) (a b l : ℂ_[p])
    (x : Fin 6 → FqSubfield p 1 m) (θ : DworkSpace p 6 (Shift.rho p)) :
    (∏ i ∈ range m, ev x i
      (θ * Shift.Hprod p large j1 j2 j3 (a^(p^i)) (b^(p^i)) (l^(p^i)))
        (Shift.rho_nonneg p)) =
      (∏ i ∈ range m, ev x i θ (Shift.rho_nonneg p)) *
        evalFactors (p^m) large j1 j2 j3 a b l x := by
  cases large <;>
    simp only [ev, Shift.Hprod, map_mul, flag_eval, L1, L2, L3, M1, M2, M3, evalFactors,
      ite_true, Bool.false_eq_true, ite_false, eval_var, AlgHom.commutes,
      Algebra.algebraMap_self_apply, map_smul, smul_eq_mul, ← mul_pow, prod_mul_distrib,
      flag_prod]

def iter (hp : 101 < p) (large : Bool) (a b l : ℂ_[p]) (m : ℕ)
    (j1 j2 j3 : Bool) : EndW p :=
  orbit (fun i => Shift.T p hp large j1 j2 j3 (a^(p^i)) (b^(p^i)) (l^(p^i))) m

def alt (f : Bool → Bool → Bool → ℂ_[p]) : ℂ_[p] :=
  ((f false false false - f true false false) - (f false true false - f true true false)) -
    ((f false false true - f true false true) - (f false true true - f true true true))

private theorem iter_sum (hp : 101 < p) (hm : 1 ≤ m) (large j1 j2 j3 : Bool) (a b l : ℂ_[p]) :
    ((p^m-1:ℕ):ℂ_[p])^6 * tr (iter hp large a b l m j1 j2 j3) =
      ∑ x : Fin 6 → FqSubfield p 1 m, weights x *
        ((∏ i ∈ range m, ev x i (Shift.theta6 p hp large) (Shift.rho_nonneg p)) *
          evalFactors (p^m) large j1 j2 j3 a b l x) := by
  refine (trace_orbit hm (Shift.rho_nonneg p) (Shift.rho_lt p hp).le _
    (fun i => Shift.theta6 p hp large *
       Shift.Hprod p large j1 j2 j3 (a^(p^i)) (b^(p^i)) (l^(p^i)))
    (fun i => Shift.T_coeff p hp large j1 j2 j3 _ _ _)).trans ?_
  exact sum_congr rfl fun x _ => congrArg (weights x * ·) (eval_product _ _ _ _ _ _ _ x _)


private theorem alt_sum {I : Type*} [Fintype I] (z : ℂ_[p])
    (f : Bool → Bool → Bool → ℂ_[p]) (g : Bool → Bool → Bool → I → ℂ_[p])
    (he : ∀ i j k, z * f i j k = ∑ x, g i j k x) :
    z * alt f = ∑ x, alt (fun i j k => g i j k x) := by
  simp only [alt, mul_sub, he, sum_sub_distrib]

private theorem alt_value (large : Bool) (a b l : ℂ_[p])
    (x : Fin 6 → FqSubfield p 1 m) (u v : ℂ_[p]) :
    alt (fun i j k => u * (v * evalFactors (p^m) large i j k a b l x)) =
      u * v * factor large a b l x := by
  simp only [alt, evalFactors, factor, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem alternating_sum (hp : 101 < p) (hm : 1 ≤ m) (large : Bool) (a b l : ℂ_[p]) :
    ((p^m-1:ℕ):ℂ_[p])^6 * alt (fun i j k => tr (iter hp large a b l m i j k)) =
      ∑ x : Fin 6 → FqSubfield p 1 m, weights x *
        (∏ i ∈ range m, ev x i (Shift.theta6 p hp large) (Shift.rho_nonneg p)) *
        factor large a b l x := by
  refine (alt_sum _ _ (fun i j k (x : Fin 6 → FqSubfield p 1 m) => weights x *
    ((∏ n ∈ range m, ev x n (Shift.theta6 p hp large) (Shift.rho_nonneg p)) *
      evalFactors (p^m) large i j k a b l x))
    (fun i j k => iter_sum hp hm large i j k a b l)).trans ?_
  exact sum_congr rfl fun x _ => alt_value _ _ _ _ x _ _

end Dwork.FKM.Tr

end

/-!
Trace on a split quotient. Both the input and output projections of a
relation are kept, since the last relation changes the Euler shifts.
-/

noncomputable section
namespace Dwork.FKM.Tr

variable {p : ℕ} [Fact p.Prime]
variable {U V P Q P₀ P₁ L : EndW p}

theorem nuc.left (h : nuc U) (V : EndW p) : nuc (V.comp U) := by
  rw [nuc, dworkToWeightedOp_comp]
  exact IsNuclear.comp_left _ h

theorem nuc.right (h : nuc U) (V : EndW p) : nuc (U.comp V) := by
  rw [nuc, dworkToWeightedOp_comp]
  exact IsNuclear.comp_right h _

theorem tr_cycle (h : nuc U) (V : EndW p) : tr (U.comp V) = tr (V.comp U) := by
  simp only [tr, dworkToWeightedOp_comp]
  exact nuclearTrace_comp_comm h _

theorem tr_sub (hU : nuc U) (hV : nuc V) : tr (U - V) = tr U - tr V := by
  rw [tr, dworkToWeightedOp_sub]
  exact nuclearTrace_sub hU hV

theorem tr_smul (a : ℂ_[p]) (U : EndW p) : tr (a • U) = a * tr U := by
  rw [tr, dworkToWeightedOp_smul]
  exact nuclearTrace_smul _ _

def Maps (P Q U : EndW p) : Prop := ∀ v, Q (U (P v)) = Q (U v)

theorem Maps.start (U : EndW p) : Maps 1 1 U := fun _ => rfl

theorem Maps.next {S S' : Idx → Prop} {P₀' P₁' L' P' : EndW p}
    (h : Maps P₀ P₀' U)
    (s : Stage S P₀ P₁ L P) (t : Stage S' P₀' P₁' L' P')
    (hL : ∀ v, ∃ w, U (L v) = L' w) : Maps P P' U := by
  refine s.descent (P'.comp U).toLinearMap ?_ ?_
  · intro v
    change P' (U (P₀ v)) = P' (U v)
    rw [← t.old, h, t.old]
  · intro v
    obtain ⟨w,hw⟩ := hL v
    change P' (U (L v)) = 0
    rw [hw, t.kill]

private theorem left_split (h : SplitStep P₀ P₁ (P₀.comp L) P Q)
    (hU : Maps P₀ P₀ U) (hL : Maps P₁ P₀ L) (he : ∀ w, U (L w) = L (V w)) :
    (Q.comp U).comp (P₀.comp L) = P₁.comp V := by
  have hQ (w : W p) : Q (P₀ w) = Q w :=
    congrArg (fun f : EndW p => f w) h.div_in
  have hI (w : W p) : Q (P₀ (L (P₁ w))) = P₁ w :=
    congrArg (fun f : EndW p => f w) h.left_inv
  refine ContinuousLinearMap.ext fun w => ?_
  change Q (U (P₀ (L w))) = P₁ (V w)
  rw [← hQ, hU, he, ← hL, hI]

theorem stage_trace {S : Idx → Prop} (s : Stage S P₀ P₁ L P)
    (hu : nuc U) (hU : Maps P₀ P₀ U) (hL : Maps P₁ P₀ L)
    (he : ∀ w, U (L w) = L (V w)) :
    tr (P.comp U) = tr (P₀.comp U) - tr (P₁.comp V) := by
  obtain ⟨Q,hQ⟩ := s.split
  have heq : P.comp U = P₀.comp U - (P₀.comp L).comp (Q.comp U) := by
    rw [hQ.remainder]
    rfl
  rw [heq, tr_sub (hu.left _) ((hu.left Q).left _), ← tr_cycle (hu.left Q),
    left_split hQ hU hL he]

theorem stage_scalar {S : Idx → Prop} (s : Stage S P₀ P₀ L P)
    (hu : nuc U) (hU : Maps P₀ P₀ U) (hL : Maps P₀ P₀ L)
    (q : ℂ_[p]) (he : ∀ w, U (L w) = q • L (U w)) :
    tr (P.comp U) = (1 - q) * tr (P₀.comp U) := by
  have ht (w : W p) : U (L w) = L ((q • U) w) := by rw [he]; simp
  have hs : P₀.comp (q • U) = q • (P₀.comp U) := by
    ext w
    simp
  rw [stage_trace s hu hU hL ht, hs, tr_smul, sub_mul, one_mul]

end Dwork.FKM.Tr

end

/-!
The three Euler operators contribute a factor of one minus q each.
The other three relations contribute an alternating sum of eight traces.
-/

noncomputable section
namespace Dwork.FKM.Tr
variable {p : ℕ} [Fact p.Prime] {σ : Type} {Z : σ → ℂ_[p]} {large : Bool}
  {A : Params large Z}

structure Closed (large : Bool) (a b l q : ℂ_[p]) (T : Bool → Bool → Bool → EndW p) : Prop where
  nuclear : ∀ i j k, nuc (T i j k)
  x : ∀ i j k v, T i j k (dxe k v) = q • dxe k (T i j k v)
  y : ∀ i j k v, T i j k (dye large k v) = q • dye large k (T i j k v)
  z : ∀ i j k v, T i j k (dz v) = q • dz (T i j k v)
  one : ∀ j k v, T false j k (R1 a v) = R1 a (T true j k v)
  two : ∀ i k v, T i false k (R2 large b v) = R2 large b (T i true k v)
  three : ∀ i j v, T i j false (R3 large l v) = R3 large l (T i j true v)

section
variable (D : Tower A) (t : σ)

private theorem dymap (e : Bool) :
    Maps (D.P1 e t) (D.P1 e t) (dye large e) :=
  (Maps.start _).next (D.step1 e t) (D.step1 e t)
    (fun v => ⟨_, (dxe_dye large e v).symm⟩)

private theorem dzmap (e : Bool) :
    Maps (D.P2 e t) (D.P2 e t) dz :=
  ((Maps.start _).next (D.step1 e t) (D.step1 e t)
    (fun v => ⟨_, (dxe_dz e v).symm⟩)).next (D.step2 e t) (D.step2 e t)
    (fun v => ⟨_, (dye_dz large e v).symm⟩)

private theorem oneMap (e : Bool) :
    Maps (D.P3 e t) (D.P3 e t) (R1 (A.a t)) :=
  (((Maps.start _).next (D.step1 e t) (D.step1 e t)
    (fun v => ⟨_, (dxe_R1 e _ v).symm⟩)).next (D.step2 e t) (D.step2 e t)
    (fun v => ⟨_, (dye_R1 large e _ v).symm⟩)).next (D.step3 e t) (D.step3 e t)
    (fun v => ⟨_, (dz_R1 _ v).symm⟩)

private theorem twoMap (e : Bool) :
    Maps (D.P4 e t) (D.P4 e t) (R2 large (A.b t)) :=
  ((((Maps.start _).next (D.step1 e t) (D.step1 e t)
    (fun v => ⟨_, (dxe_R2 large e _ v).symm⟩)).next (D.step2 e t) (D.step2 e t)
    (fun v => ⟨_, (dye_R2 large e _ v).symm⟩)).next (D.step3 e t) (D.step3 e t)
    (fun v => ⟨_, (dz_R2 large _ v).symm⟩)).next (D.step4 e t) (D.step4 e t)
    (fun v => ⟨_, (R1_R2 large _ _ v).symm⟩)

private theorem threeMap :
    Maps (D.P5 true t) (D.P5 false t) (R3 large (A.l t)) :=
  (((((Maps.start _).next (D.step1 true t) (D.step1 false t)
    (fun v => ⟨_, (dxe_R3 large _ v).symm⟩)).next (D.step2 true t) (D.step2 false t)
    (fun v => ⟨_, (dye_R3 large _ v).symm⟩)).next (D.step3 true t) (D.step3 false t)
    (fun v => ⟨_, (dz_R3 large _ v).symm⟩)).next (D.step4 true t) (D.step4 false t)
    (fun v => ⟨_, (R1_R3 large _ _ v).symm⟩)).next (D.step5 true t) (D.step5 false t)
    (fun v => ⟨_, (R2_R3 large _ _ v).symm⟩)

private theorem scaled {U L : EndW p} {q : ℂ_[p]}
    (h : ∀ v, U (L v) = q • L (U v)) (v : W p) : ∃ w, U (L v) = L w :=
  ⟨q • U v, (h v).trans (map_smul L _ _).symm⟩

variable {q : ℂ_[p]} {T : Bool → Bool → Bool → EndW p}
    (h : Closed large (A.a t) (A.b t) (A.l t) q T)
include h

private theorem firstThree (i j k : Bool) :
    Maps (D.P3 k t) (D.P3 k t) (T i j k) ∧
    tr ((D.P3 k t).comp (T i j k)) = (1-q)^3 * tr (T i j k) := by
  have h0 := Maps.start (T i j k)
  have h1 := h0.next (D.step1 k t) (D.step1 k t) (scaled (h.x i j k))
  have h2 := h1.next (D.step2 k t) (D.step2 k t) (scaled (h.y i j k))
  refine ⟨h2.next (D.step3 k t) (D.step3 k t) (scaled (h.z i j k)), ?_⟩
  rw [stage_scalar (D.step3 k t) (h.nuclear i j k) h2 (dzmap D t k) q (h.z i j k),
    stage_scalar (D.step2 k t) (h.nuclear i j k) h1 (dymap D t k) q (h.y i j k),
    stage_scalar (D.step1 k t) (h.nuclear i j k) h0 (Maps.start _) q (h.x i j k)]
  rw [show (1 : EndW p).comp (T i j k) = T i j k by rfl]
  ring

private theorem firstFour (j k : Bool) :
    Maps (D.P4 k t) (D.P4 k t) (T false j k) ∧
    tr ((D.P4 k t).comp (T false j k)) =
      (1-q)^3 * (tr (T false j k) - tr (T true j k)) := by
  have h3 := firstThree D t h false j k
  refine ⟨h3.1.next (D.step4 k t) (D.step4 k t) (fun v => ⟨_, h.one j k v⟩), ?_⟩
  rw [stage_trace (D.step4 k t) (h.nuclear false j k) h3.1 (oneMap D t k) (h.one j k),
    h3.2, (firstThree D t h true j k).2, mul_sub]

private theorem firstFive (k : Bool) :
    Maps (D.P5 k t) (D.P5 k t) (T false false k) ∧
    tr ((D.P5 k t).comp (T false false k)) =
      (1-q)^3 * ((tr (T false false k) - tr (T true false k)) -
        (tr (T false true k) - tr (T true true k))) := by
  have h4 := firstFour D t h false k
  refine ⟨h4.1.next (D.step5 k t) (D.step5 k t) (fun v => ⟨_, h.two false k v⟩), ?_⟩
  rw [stage_trace (D.step5 k t) (h.nuclear false false k) h4.1 (twoMap D t k) (h.two false k),
    h4.2, (firstFour D t h true k).2, ← mul_sub]

theorem tower_trace :
    tr ((D.P t).comp (T false false false)) =
      (1-q)^3 * alt (fun i j k => tr (T i j k)) := by
  have h5 := firstFive D t h false
  rw [stage_trace (D.step6 t) (h.nuclear false false false) h5.1 (threeMap D t)
    (h.three false false), h5.2, (firstFive D t h true).2, ← mul_sub]
  rfl

end

theorem orbit_scaled (T : ℕ → EndW p) (L : EndW p) (q : ℂ_[p])
    (h : ∀ i v, T i (L v) = q • L (T i v)) (m : ℕ) (v : W p) :
    orbit T m (L v) = q^m • L (orbit T m v) := by
  induction m with
  | zero => simp [orbit]
  | succ m ih =>
    rw [orbit, ContinuousLinearMap.comp_apply, ih, map_smul, h, smul_smul,
      ← pow_succ, ContinuousLinearMap.comp_apply]

theorem orbit_lift (T V L : ℕ → EndW p)
    (h : ∀ i v, T i (L i v) = L (i+1) (V i v)) (m : ℕ) (v : W p) :
    orbit T m (L 0 v) = L m (orbit V m v) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [orbit, orbit, ContinuousLinearMap.comp_apply, ih, h]; rfl

structure EulerLaw (hp : 101 < p) (large : Bool) : Prop where
  x : ∀ i j k a b l v, Shift.T p hp large i j k a b l (dxe k v) =
    (p:ℂ_[p]) • dxe k (Shift.T p hp large i j k a b l v)
  y : ∀ i j k a b l v, Shift.T p hp large i j k a b l (dye large k v) =
    (p:ℂ_[p]) • dye large k (Shift.T p hp large i j k a b l v)
  z : ∀ i j k a b l v, Shift.T p hp large i j k a b l (dz v) =
    (p:ℂ_[p]) • dz (Shift.T p hp large i j k a b l v)

variable {m : ℕ} {hp : 101 < p}

private theorem nuc_iter (hp : 101 < p) (hm : 1 ≤ m) (large : Bool) (a b l : ℂ_[p])
    (i j k : Bool) : nuc (iter hp large a b l m i j k) := by
  cases m with
  | zero => omega
  | succ m =>
    unfold iter
    rw [orbit]
    exact nuc.right (Shift.T_nuclear p hp large i j k _ _ _) _

private theorem iter_lift {x : ℂ_[p]} (hx : x^(p^m) = x)
    (T V : ℕ → EndW p) (L : ℂ_[p] → EndW p)
    (h : ∀ i v, T i (L (x^(p^i)) v) = L ((x^(p^i))^p) (V i v)) (v : W p) :
    orbit T m (L x v) = L x (orbit V m v) := by
  have he (i : ℕ) (w : W p) : T i (L (x^(p^i)) w) = L (x^(p^(i+1))) (V i w) := by
    rw [h, pow_succ, pow_mul]
  simpa only [pow_zero, pow_one, hx] using orbit_lift T V (fun i => L (x^(p^i))) he m v

theorem closed_iter (hE : EulerLaw hp large) (hm : 1 ≤ m) {a b l : ℂ_[p]}
    (ha : a^(p^m) = a) (hb : b^(p^m) = b) (hl : l^(p^m) = l) :
    Closed large a b l ((p^m:ℕ):ℂ_[p]) (iter hp large a b l m) := by
  refine ⟨nuc_iter hp hm large a b l, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k v
    rw [Nat.cast_pow]
    exact orbit_scaled _ _ _ (fun _ => hE.x i j k _ _ _) _ _
  · intro i j k v
    rw [Nat.cast_pow]
    exact orbit_scaled _ _ _ (fun _ => hE.y i j k _ _ _) _ _
  · intro i j k v
    rw [Nat.cast_pow]
    exact orbit_scaled _ _ _ (fun _ => hE.z i j k _ _ _) _ _
  · intro j k v
    exact iter_lift ha _ _ R1 (fun _ => Shift.T_R1 p hp large j k _ _ _) v
  · intro i k v
    exact iter_lift hb _ _ (R2 large) (fun _ => Shift.T_R2 p hp large i k _ _ _) v
  · intro i j v
    exact iter_lift hl _ _ (R3 large) (fun _ => Shift.T_R3 p hp large i j _ _ _) v

theorem maps_step (D : Tower A) (hE : EulerLaw hp large) {t u : σ}
    (ha : A.a u = (A.a t)^p) (hb : A.b u = (A.b t)^p) (hl : A.l u = (A.l t)^p) :
    Maps (D.P t) (D.P u)
      (Shift.T p hp large false false false (A.a t) (A.b t) (A.l t)) := by
  let T := Shift.T p hp large false false false (A.a t) (A.b t) (A.l t)
  refine D.descent t ((D.P u).comp T).toLinearMap ?_ ?_ ?_ ?_ ?_ ?_
  · intro v
    change D.P u (T (dxe false v)) = 0
    unfold T
    rw [hE.x, map_smul, D.kill_dx, smul_zero]
  · intro v
    change D.P u (T (dye large false v)) = 0
    unfold T
    rw [hE.y, map_smul, D.kill_dy, smul_zero]
  · intro v
    change D.P u (T (dz v)) = 0
    unfold T
    rw [hE.z, map_smul, D.kill_dz, smul_zero]
  · intro v
    change D.P u (T (R1 (A.a t) v)) = 0
    unfold T
    rw [Shift.T_R1, ← ha, D.kill_R1]
  · intro v
    change D.P u (T (R2 large (A.b t) v)) = 0
    unfold T
    rw [Shift.T_R2, ← hb, D.kill_R2]
  · intro v
    change D.P u (T (R3 large (A.l t) v)) = 0
    unfold T
    rw [Shift.T_R3, ← hl, D.kill_R3]

end Dwork.FKM.Tr

end

/-!
A finite-coordinate expansion gives the nuclear trace as a matrix trace.
Iteration starts at length one, so no coordinates outside the projected
subspace need to be fixed by a projection at length zero.
-/

noncomputable section
namespace Dwork.FKM.Tr

variable {p n m : ℕ} [Fact p.Prime]

theorem trace_coords (T : EndW p) (coord : Fin n → W p →L[ℂ_[p]] ℂ_[p])
    (basis : Fin n → W p)
    (he : ∀ v, T v = ∑ i, coord i (T v) • basis i) :
    tr T = ∑ i, coord i (T (basis i)) := by
  have hs (i : Fin n) :
      HasSum (fun v : Idx => coord i (T (mk v)) * (basis i).coeff v)
        (coord i (T (basis i))) := by
    let c := (coord i).comp T
    have h : HasSum (fun v => c (DworkSpace.monomial v ((basis i).coeff v))) (c (basis i)) :=
      (DworkSpace.hasSum_monomial (basis i)).map c.toLinearMap.toAddMonoidHom c.continuous
    refine h.congr_fun (fun v => ?_)
    rw [show DworkSpace.monomial v ((basis i).coeff v) = (basis i).coeff v • mk v by
      rw [mk, ← DworkSpace.monomial_smul, mul_one], map_smul, smul_eq_mul, mul_comm]
    rfl
  have hd (v : Idx) :
      matrixEntry (dworkToWeightedOp T) v v = ∑ i, coord i (T (mk v)) * (basis i).coeff v := by
    change (T (mk v)).coeff v = _
    conv_lhs => rw [he, DworkSpace.coeff_sum]
    simp only [DworkSpace.coeff_smul]
  rw [tr, nuclearTrace_def]
  simp_rw [hd]
  rw [Summable.tsum_finsetSum (fun i _ => (hs i).summable)]
  exact Finset.sum_congr rfl fun i _ => (hs i).tsum_eq

theorem eval_norm {R : PosReal} (hR : 1 < R.1) {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) (i : ℕ) :
    ‖z^(p^i)‖ ≤ R.1 := by
  rw [norm_pow]
  exact (pow_le_one₀ (norm_nonneg z) hz).trans hR.le

section

variable {R : PosReal}
    (hR : 1 < R.1) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1)
    (M : Matrix (Fin n) (Fin n) (TateDisk p R))
    (coord : Fin n → W p →L[ℂ_[p]] ℂ_[p]) (basis : Fin n → W p)
    (P T : ℕ → EndW p)
    (hP : ∀ i v, P i v = ∑ j, coord j (P i v) • basis j)
    (hT : ∀ i, Maps (P i) (P (i+1)) (T i))
    (hM : ∀ i j k, (M.map (TateDisk.eval (z^(p^i)) (eval_norm hR hz i))) j k =
      coord j (P (i+1) (T i (basis k))))

include hP hT hM

theorem matrix_eq (hm : 1 ≤ m) (j k : Fin n) :
    frobMatIter hR p M m z hz j k = coord j (P m (orbit T m (basis k))) := by
  induction m, hm using Nat.le_induction generalizing j k with
  | base =>
    rw [frobMatIter_succ, frobMatIter_zero, Matrix.mul_one, hM]
    rfl
  | succ m hm ih =>
    rw [frobMatIter_succ, Matrix.mul_apply, orbit, ContinuousLinearMap.comp_apply,
      ← hT m, hP m, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hM, ih, map_smul, map_smul, map_smul, smul_eq_mul, mul_comm]

theorem trace_matrix (hm : 1 ≤ m) :
    Matrix.trace (frobMatIter hR p M m z hz) = tr ((P m).comp (orbit T m)) := by
  rw [trace_coords _ coord basis (fun v => hP m (orbit T m v))]
  exact Finset.sum_congr rfl fun i _ => matrix_eq hR z hz M coord basis P T hP hT hM hm i i

end
end Dwork.FKM.Tr

end

/-! Trace of the projected Frobenius around a full orbit. -/
noncomputable section
namespace Dwork.FKM.Tr
open Finset
variable {p m n : ℕ} [Fact p.Prime] {large : Bool}
      {σ : Type} {Z : σ → ℂ_[p]} {A : Params large Z}
      {R : PosReal}

theorem trace_frob_of_law
        (hp : 101 < p) (hE : EulerLaw hp large) (hm : 1 ≤ m) (hR : 1 < R.1)
        (D : Tower A) (t : ℕ → σ) (hcycle : t m = t 0)
        (z : ℂ_[p]) (hz : ‖z‖ ≤ 1)
        (M : Matrix (Fin n) (Fin n) (TateDisk p R))
        (coord : Fin n → W p →L[ℂ_[p]] ℂ_[p]) (basis : Fin n → W p)
        (hP : ∀ i (v : W p), D.P (t i) v = ∑ j, coord j (D.P (t i) v) • basis j)
        (_hbi : ∀ i j, coord i (basis j) = if i = j then 1 else 0)
        (hM : ∀ i j k, (M.map (TateDisk.eval (z^(p^i))
          (eval_norm hR hz i))) j k =
          coord j (D.P (t (i+1)) (Shift.T p hp large false false false
            (A.a (t i)) (A.b (t i)) (A.l (t i)) (basis k))))
        (a b l : ℂ_[p])
        (ha : ∀ i, A.a (t i) = a^(p^i))
        (hb : ∀ i, A.b (t i) = b^(p^i))
        (hl : ∀ i, A.l (t i) = l^(p^i)) :
        ((p^m-1:ℕ):ℂ_[p])^6 * Matrix.trace (frobMatIter hR p M m z hz) =
        (1-((p^m:ℕ):ℂ_[p]))^3 *
          (∑ x : Fin 6 → FqSubfield p 1 m, weights x *
           (∏ i ∈ range m, ev x i (Shift.theta6 p hp large) (Shift.rho_nonneg p)) *
           factor large a b l x) := by
  let U (i : ℕ) := Shift.T p hp large false false false
    (A.a (t i)) (A.b (t i)) (A.l (t i))
  have step (f : σ → ℂ_[p]) (x : ℂ_[p]) (h : ∀ i, f (t i) = x^(p^i)) (i : ℕ) :
      f (t (i+1)) = f (t i)^p := by rw [h, h, pow_succ, pow_mul]
  have hU (i : ℕ) : Maps (D.P (t i)) (D.P (t (i+1))) (U i) :=
    maps_step D hE (step _ _ ha i) (step _ _ hb i) (step _ _ hl i)
  have htr := trace_matrix hR z hz M coord basis (fun i => D.P (t i)) U hP hU hM hm
  have cyc (f : σ → ℂ_[p]) (x : ℂ_[p]) (h : ∀ i, f (t i) = x^(p^i)) :
      x^(p^m) = x := by rw [← h m, hcycle, h, pow_zero, pow_one]
  have hClosed : Closed large (A.a (t 0)) (A.b (t 0)) (A.l (t 0)) ((p^m:ℕ):ℂ_[p])
      (iter hp large a b l m) := by
    rw [ha, hb, hl, pow_zero, pow_one, pow_one, pow_one]
    exact closed_iter hE hm (cyc _ _ ha) (cyc _ _ hb) (cyc _ _ hl)
  have he : orbit U m = iter hp large a b l m false false false := by
    unfold iter
    apply congrArg (fun f => orbit f m)
    funext i
    unfold U
    rw [ha, hb, hl]
  rw [htr, he, hcycle, tower_trace D (t 0) hClosed, mul_left_comm, alternating_sum hp hm]

theorem trace_frob_S_of_law
        (hp : 101 < p) (hE : EulerLaw hp large) (hm : 1 ≤ m) (hR : 1 < R.1)
        (D : Tower A) (t : ℕ → σ) (hcycle : t m = t 0)
        (z : ℂ_[p]) (hz : ‖z‖ ≤ 1)
        (M : Matrix (Fin n) (Fin n) (TateDisk p R))
        (coord : Fin n → W p →L[ℂ_[p]] ℂ_[p]) (basis : Fin n → W p)
        (hP : ∀ i (v : W p), D.P (t i) v = ∑ j, coord j (D.P (t i) v) • basis j)
        (hbi : ∀ i j, coord i (basis j) = if i = j then 1 else 0)
        (hM : ∀ i j k, (M.map (TateDisk.eval (z^(p^i))
          (eval_norm hR hz i))) j k =
          coord j (D.P (t (i+1)) (Shift.T p hp large false false false
            (A.a (t i)) (A.b (t i)) (A.l (t i)) (basis k))))
        {a b c : ZMod p} (ha : a ≠ 0) (hc : c ≠ 0) (hb : large = true ↔ b ≠ 0)
        (u : (FqSubfield p 1 m)ˣ) (hu : z = teichLift p (u : FqSubfield p 1 m).1)
        (hA : ∀ i, A.a (t i) = (teichA a * z^(r large))^(p^i))
        (hB : ∀ i, A.b (t i) = (teichB large b * z^(if large then s large else 0))^(p^i))
        (hL : ∀ i, A.l (t i) = (teichL large a b c * z^(if large then 0 else s large))^(p^i)) :
        Matrix.trace (frobMatIter hR p M m z hz) =
          -SAt p m (r large) (s large) a b c u (dworkTheta p 1) dworkTheta_one_pow_p := by
  apply teich_trace hm
  rw [trace_frob_of_law hp hE hm hR D t hcycle z hz M coord basis hP hbi hM _ _ _ hA hB hL]
  apply congrArg (_ * ·)
  simp only [hu]
  exact teich_sum hp hm ha hc hb u

theorem eulerLaw (hp : 101 < p) (large : Bool) : EulerLaw hp large :=
  ⟨Shift.T_dxe p hp large, Shift.T_dye p hp large, Shift.T_dz p hp large⟩

theorem trace_frob
        (hp : 101 < p) (hm : 1 ≤ m) (hR : 1 < R.1)
        (D : Tower A) (t : ℕ → σ) (hcycle : t m = t 0)
        (z : ℂ_[p]) (hz : ‖z‖ ≤ 1)
        (M : Matrix (Fin n) (Fin n) (TateDisk p R))
        (coord : Fin n → W p →L[ℂ_[p]] ℂ_[p]) (basis : Fin n → W p)
        (hP : ∀ i (v : W p), D.P (t i) v = ∑ j, coord j (D.P (t i) v) • basis j)
        (hbi : ∀ i j, coord i (basis j) = if i = j then 1 else 0)
        (hM : ∀ i j k, (M.map (TateDisk.eval (z^(p^i))
          (eval_norm hR hz i))) j k =
          coord j (D.P (t (i+1)) (Shift.T p hp large false false false
            (A.a (t i)) (A.b (t i)) (A.l (t i)) (basis k))))
        (a b l : ℂ_[p])
        (ha : ∀ i, A.a (t i) = a^(p^i))
        (hb : ∀ i, A.b (t i) = b^(p^i))
        (hl : ∀ i, A.l (t i) = l^(p^i)) :
        ((p^m-1:ℕ):ℂ_[p])^6 * Matrix.trace (frobMatIter hR p M m z hz) =
        (1-((p^m:ℕ):ℂ_[p]))^3 *
          (∑ x : Fin 6 → FqSubfield p 1 m, weights x *
           (∏ i ∈ range m, ev x i (Shift.theta6 p hp large) (Shift.rho_nonneg p)) *
           factor large a b l x) :=
  trace_frob_of_law hp (eulerLaw hp large) hm hR D t hcycle z hz M coord basis hP hbi hM a b l ha hb hl

theorem trace_frob_S
        (hp : 101 < p) (hm : 1 ≤ m) (hR : 1 < R.1)
        (D : Tower A) (t : ℕ → σ) (hcycle : t m = t 0)
        (z : ℂ_[p]) (hz : ‖z‖ ≤ 1)
        (M : Matrix (Fin n) (Fin n) (TateDisk p R))
        (coord : Fin n → W p →L[ℂ_[p]] ℂ_[p]) (basis : Fin n → W p)
        (hP : ∀ i (v : W p), D.P (t i) v = ∑ j, coord j (D.P (t i) v) • basis j)
        (hbi : ∀ i j, coord i (basis j) = if i = j then 1 else 0)
        (hM : ∀ i j k, (M.map (TateDisk.eval (z^(p^i))
          (eval_norm hR hz i))) j k =
          coord j (D.P (t (i+1)) (Shift.T p hp large false false false
            (A.a (t i)) (A.b (t i)) (A.l (t i)) (basis k))))
        {a b c : ZMod p} (ha : a ≠ 0) (hc : c ≠ 0) (hb : large = true ↔ b ≠ 0)
        (u : (FqSubfield p 1 m)ˣ) (hu : z = teichLift p (u : FqSubfield p 1 m).1)
        (hA : ∀ i, A.a (t i) = (teichA a * z^(r large))^(p^i))
        (hB : ∀ i, A.b (t i) = (teichB large b * z^(if large then s large else 0))^(p^i))
        (hL : ∀ i, A.l (t i) = (teichL large a b c * z^(if large then 0 else s large))^(p^i)) :
        Matrix.trace (frobMatIter hR p M m z hz) =
          -SAt p m (r large) (s large) a b c u (dworkTheta p 1) dworkTheta_one_pow_p :=
  trace_frob_S_of_law hp (eulerLaw hp large) hm hR D t hcycle z hz M coord basis hP hbi hM
    ha hc hb u hu hA hB hL

end Dwork.FKM.Tr

end
