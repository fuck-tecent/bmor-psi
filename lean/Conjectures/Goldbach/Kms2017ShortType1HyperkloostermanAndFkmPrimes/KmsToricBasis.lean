import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsLiftedCone

/- Use substitution from a free power series space to define the logarithmic
operators. A perturbation of the leading homogeneous family supplies
coordinates adapted to their common quotient. -/

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {p n : ℕ} [Fact p.Prime] {r : ℝ}

section Ultra

variable {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
  [NormedSpace ℂ_[p] V] [NormedSpace ℂ_[p] W] [IsUltrametricDist W]

lemma operator_ultra (A B : V →L[ℂ_[p]] W) : ‖A+B‖ ≤ max ‖A‖ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _))
  intro x
  rw [add_apply, max_mul_of_nonneg _ _ (norm_nonneg x)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (A.le_opNorm _) (B.le_opNorm _))

scoped instance ultrametric_operator : IsUltrametricDist (V →L[ℂ_[p]] W) where
  dist_triangle_max A B C := by
    simp only [dist_eq_norm]
    simpa only [sub_add_sub_cancel] using operator_ultra (A-B) (B-C)

end Ultra

open DworkSpace

section Extension

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [CompleteSpace V]
  [IsUltrametricDist V]

lemma ext_sum {F : (Fin n → ℕ) → V} (h : ∀ a, ‖F a‖ ≤ (dworkWeight p n r a).val)
    (f : DworkSpace p n r) : Summable fun a => f.coeff a • F a := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun a => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h a) (norm_nonneg _))
    (tendsto_coeff_zero f)

def extend (F : (Fin n → ℕ) → V) (h : ∀ a, ‖F a‖ ≤ (dworkWeight p n r a).val) :
    DworkSpace p n r →L[ℂ_[p]] V :=
  LinearMap.mkContinuous
    { toFun := fun f => ∑' a, f.coeff a • F a
      map_add' := fun f g => by
        simp only [coeff_add, add_smul]
        exact (ext_sum h f).tsum_add (ext_sum h g)
      map_smul' := fun c f => by
        simp only [coeff_smul, mul_smul, RingHom.id_apply]
        exact (ext_sum h f).tsum_const_smul c }
    1 (fun f => by
      rw [one_mul]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun a => ?_
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (h a) (norm_nonneg _)).trans (term_le_norm f a))

lemma extend_norm (F : (Fin n → ℕ) → V) (h : ∀ a, ‖F a‖ ≤ (dworkWeight p n r a).val) :
    ‖extend F h‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma extend_monomial (F : (Fin n → ℕ) → V) (h : ∀ a, ‖F a‖ ≤ (dworkWeight p n r a).val)
    (a : Fin n → ℕ) (c : ℂ_[p]) : extend F h (monomial a c) = c • F a := by
  change (∑' v, (monomial a c : DworkSpace p n r).coeff v • F v) = _
  rw [tsum_eq_single a, coeff_monomial_same]
  intro b hb
  rw [coeff_monomial_ne hb,zero_smul]

end Extension

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {ι J : Type} [Fintype J] {p n : ℕ} [Fact p.Prime] {e : J → Lat ι} {r : ℝ}

abbrev EndTor (p : ℕ) [Fact p.Prime] (e : J → Lat ι) (r : ℝ) :=
  Tor p e r →L[ℂ_[p]] Tor p e r

def transOp (hr : 0 ≤ r) (x : sat e) : EndTor p e r :=
  seriesOp (fun y => ket (x+y)) (rad p r (height x)) (rad_pos _ _ _).le (fun y => by
    rw [norm_ket, ← rad_add]
    exact rad_mono hr (height_add x y))

lemma transOp_ket (hr : 0 ≤ r) (x y : sat e) :
    transOp (p:=p) hr x (ket y) = ket (x+y) := seriesOp_ket _ _ _ _ _

lemma norm_transOp (hr : 0 ≤ r) (x : sat e) :
    ‖transOp (p:=p) hr x‖ ≤ rad p r (height x) := seriesOp_le _ _ _ _

lemma transOp_add (hr : 0 ≤ r) (x y : sat e) :
    transOp (p:=p) hr (x+y) = transOp hr x * transOp hr y := by
  apply by_ket
  intro z
  rw [mul_apply_eq_comp, transOp_ket, transOp_ket, transOp_ket, add_assoc]

def shiftIdx (e : J → Lat ι) (τ : Fin n ≃ J) (v : Fin n → ℕ) : sat e :=
  ∑ i, v i • atom e (τ i)

lemma shiftIdx_add (τ : Fin n ≃ J) (v w : Fin n → ℕ) :
    shiftIdx e τ (v+w) = shiftIdx e τ v + shiftIdx e τ w := by
  simp only [shiftIdx, Pi.add_apply, add_smul, sum_add_distrib]

lemma shiftIdx_single (τ : Fin n ≃ J) (j : Fin n) (m : ℕ) :
    shiftIdx e τ (Pi.single j m) = m • atom e (τ j) := by
  rw [shiftIdx, sum_eq_single_of_mem j (mem_univ j), Pi.single_eq_same]
  exact fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]

lemma shiftIdx_scale (τ : Fin n ≃ J) (v : Fin n → ℕ) (m : ℕ) :
    shiftIdx e τ (m • v) = m • shiftIdx e τ v := by
  simp only [shiftIdx, Pi.smul_apply, smul_eq_mul, smul_sum, mul_smul]

lemma height_sum {U : Type} (s : Finset U) (v : U → sat e) :
    height (∑ i ∈ s, v i) ≤ ∑ i ∈ s, height (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, height_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (height_add _ _).trans (Nat.add_le_add_left ih _)

lemma shiftIdx_height (τ : Fin n ≃ J) (v : Fin n → ℕ) :
    height (shiftIdx e τ v) ≤ ∑ i, v i := by
  apply (height_sum _ _).trans
  refine sum_le_sum fun i _ => ?_
  exact (height_nsmul _ _).trans ((Nat.mul_le_mul_left (v i) (height_atom e (τ i))).trans_eq
    (Nat.mul_one _))

lemma powers_add {R : Type} [CommMonoid R] (c : J → R) (a b : J → ℕ) :
    powers c (a+b) = powers c a * powers c b := by
  simp only [powers, Pi.add_apply, pow_add, prod_mul_distrib]

lemma powers_single {R : Type} [CommMonoid R] [DecidableEq J] (c : J → R) (i : J) (m : ℕ) :
    powers c (Pi.single i m) = c i ^ m := by
  rw [powers, prod_eq_single_of_mem i (mem_univ i), Pi.single_eq_same]
  exact fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero]

lemma powers_scale {R : Type} [CommMonoid R] (c : J → R) (v : J → ℕ) (m : ℕ) :
    powers c (m • v) = powers (fun j => c j ^ m) v := by
  simp only [powers, Pi.smul_apply, smul_eq_mul, pow_mul]

lemma powers_bound (c : J → padicValSubring p) (a : J → ℕ) :
    ‖powers (coeffLift c) a‖ ≤ 1 := by
  have he : powers (coeffLift c) a = (padicValSubring p).subtype (powers c a) := by
    simp only [powers, coeffLift, Function.comp_apply, map_prod, map_pow]
  rw [he]
  exact (powers c a).property

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open DworkSpace

variable {ι J : Type} [Fintype J] {p n : ℕ} [Fact p.Prime] {e : J → Lat ι} {r : ℝ}

lemma mon_induction (f : DworkSpace p n r) {P : DworkSpace p n r → Prop}
    (mon : ∀ a, P (monomial a 1)) (add : ∀ u v, P u → P v → P (u+v))
    (smul : ∀ (c : ℂ_[p]) f, P f → P (c • f)) (closed : IsClosed {f | P f}) : P f := by
  apply closed.mem_of_tendsto (hasSum_monomial f)
  apply Eventually.of_forall
  intro s
  change P _
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    simpa only [zero_smul] using smul 0 _ (mon 0)
  | @insert a s ha ih =>
    rw [sum_insert ha]
    have hm := smul (f.coeff a) _ (mon a)
    rw [← monomial_smul, mul_one] at hm
    exact add _ _ hm ih

lemma dweight_eq (p n : ℕ) [Fact p.Prime] (r : ℝ) (v : Fin n → ℕ) :
    (dworkWeight p n r v).val = rad p r (∑ i, v i) := by
  rw [rad, dworkRadius_val, dworkWeight_val, Nat.cast_sum, mul_comm]

def substMon (e : J → Lat ι) (τ : Fin n ≃ J) (c : J → padicValSubring p)
    (hr : 0 ≤ r) (a : Fin n → ℕ) : EndTor p e r :=
  powers (coeffLift c ∘ τ) a • transOp hr (shiftIdx e τ a)

lemma substMon_norm (e : J → Lat ι) (τ : Fin n ≃ J) (c : J → padicValSubring p)
    (hr : 0 ≤ r) (a : Fin n → ℕ) :
    ‖substMon e τ c hr a‖ ≤ (dworkWeight p n r a).val := by
  rw [substMon, norm_smul, dweight_eq]
  exact (mul_le_of_le_one_left (norm_nonneg _) (powers_bound (c ∘ τ) a)).trans
    ((norm_transOp _ _).trans (rad_mono hr (shiftIdx_height τ a)))

def substOp (e : J → Lat ι) (τ : Fin n ≃ J) (c : J → padicValSubring p)
    (hr : 0 ≤ r) : DworkSpace p n r →L[ℂ_[p]] EndTor p e r :=
  extend _ (substMon_norm e τ c hr)

variable (e) (τ : Fin n ≃ J) (c : J → padicValSubring p) (hr : 0 ≤ r)

lemma substOp_norm (f : DworkSpace p n r) : ‖substOp e τ c hr f‖ ≤ ‖f‖ :=
  ((substOp e τ c hr).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg _) (extend_norm _ _))

lemma substOp_mon (a : Fin n → ℕ) (k : ℂ_[p]) :
    substOp e τ c hr (monomial a k) = k •
      powers (coeffLift c ∘ τ) a • transOp hr (shiftIdx e τ a) := extend_monomial _ _ _ _

lemma substOp_unit (a : Fin n → ℕ) :
    substOp e τ c hr (monomial a 1) =
      powers (coeffLift c ∘ τ) a • transOp hr (shiftIdx e τ a) := by
  rw [substOp_mon, one_smul]

lemma substOp_var (i : Fin n) : substOp e τ c hr (var i) =
    coeffLift c (τ i) • transOp hr (atom e (τ i)) := by
  rw [var, substOp_unit, powers_single, shiftIdx_single, pow_one, one_smul]; rfl

set_option maxHeartbeats 500000 in
lemma substOp_mul (f g : DworkSpace p n r) :
    substOp e τ c hr (f*g) = substOp e τ c hr f * substOp e τ c hr g := by
  induction f using mon_induction with
  | mon a =>
    induction g using mon_induction with
    | mon b =>
      rw [monomial_mul_monomial, one_mul, substOp_unit, substOp_unit, substOp_unit,
        shiftIdx_add, powers_add, transOp_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    | add u v hu hv => rw [mul_add, map_add, hu, hv, map_add, mul_add]
    | smul k g hg => rw [mul_smul_comm, map_smul, hg, map_smul, mul_smul_comm]
    | closed =>
      exact isClosed_eq ((substOp e τ c hr).continuous.comp (continuous_const.mul continuous_id))
        (continuous_const.mul (substOp e τ c hr).continuous)
  | add u v hu hv => rw [add_mul, map_add, hu, hv, map_add, add_mul]
  | smul k f hf => rw [smul_mul_assoc, map_smul, hf, map_smul, smul_mul_assoc]
  | closed =>
    exact isClosed_eq ((substOp e τ c hr).continuous.comp (continuous_id.mul continuous_const))
      ((substOp e τ c hr).continuous.mul continuous_const)

lemma substOp_comm (f g : DworkSpace p n r) :
    Commute (substOp e τ c hr f) (substOp e τ c hr g) := by
  show _ * _ = _ * _
  rw [← substOp_mul, ← substOp_mul, mul_comm f g]

end KmsFkm.Toric

end
end

section
open Finset hiding sum_apply
open Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open DworkSpace

variable {ι J : Type} [Fintype J] {p n : ℕ} [Fact p.Prime] {e : J → Lat ι} {r : ℝ}

def euler (i : ι) : EndTor p e r :=
  WeightedC0.diagCLM (fun x : sat e => (x.val i : ℂ_[p])) 1 zero_le_one
    (fun _ => IsUltrametricDist.norm_intCast_le_one _ _)

lemma euler_coeff (i : ι) (v : Tor p e r) (x : sat e) :
    euler i v x = (x.val i : ℂ_[p]) * v x := rfl

lemma euler_norm (i : ι) : ‖euler (p:=p) (e:=e) (r:=r) i‖ ≤ 1 :=
  WeightedC0.norm_diagCLM_le _ _ _ _

lemma euler_ket (i : ι) (x : sat e) :
    euler (p:=p) (r:=r) i (ket x) = (x.val i : ℂ_[p]) • ket x := by
  classical
  apply WeightedC0.ext
  intro y
  rw [euler_coeff, WeightedC0.smul_apply, ket_apply]
  by_cases h : y = x
  · rw [h]
  simp [h]

lemma euler_comm (i j : ι) :
    Commute (euler (p:=p) (r:=r) (e:=e) i) (euler j) := by
  show _ * _ = _ * _
  apply by_ket
  intro x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, euler_ket, euler_ket, map_smul, map_smul,
    euler_ket, euler_ket, smul_comm]

lemma euler_trans (i : ι) (hr : 0 ≤ r) (x : sat e) :
    euler i * transOp (p:=p) hr x =
      transOp hr x * euler i + (x.val i : ℂ_[p]) • transOp hr x := by
  apply by_ket
  intro y
  rw [mul_apply_eq_comp, transOp_ket, euler_ket, add_apply, mul_apply_eq_comp, euler_ket,
    map_smul, smul_apply, transOp_ket, AddSubmonoid.coe_add, Pi.add_apply,
    Int.cast_add, add_smul, add_comm]

variable (e) (τ : Fin n ≃ J)

def deltaOp (i : ι) : DworkSpace p n r →L[ℂ_[p]] DworkSpace p n r :=
  ∑ j, (e (τ j) i : ℂ_[p]) • eulerOp j

lemma shiftIdx_apply (a : Fin n → ℕ) (i : ι) :
    ((shiftIdx e τ a).val i : ℂ_[p]) =
      ∑ j, (e (τ j) i : ℂ_[p]) * (a j : ℂ_[p]) := by
  have he : (shiftIdx e τ a).val = lin (e ∘ τ) a := by
    change (sat e).subtype _ = _
    rw [shiftIdx, map_sum, lin]
    exact sum_congr rfl fun _ _ => rfl
  simp only [he, lin_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Function.comp_apply,
    mul_comm]

lemma deltaOp_mon (i : ι) (a : Fin n → ℕ) :
    deltaOp e τ (p:=p) (r:=r) i (monomial a 1) =
      ((shiftIdx e τ a).val i : ℂ_[p]) • monomial a 1 := by
  rw [deltaOp, sum_apply, shiftIdx_apply, sum_smul]
  exact sum_congr rfl fun j _ => by rw [smul_apply, eulerOp_monomial, smul_smul]

set_option maxHeartbeats 400000 in
lemma euler_subst (c : J → padicValSubring p) (hr : 0 ≤ r) (i : ι) (f : DworkSpace p n r) :
    euler i * substOp e τ c hr f =
      substOp e τ c hr f * euler i + substOp e τ c hr (deltaOp e τ i f) := by
  let A := euler (p:=p) (e:=e) (r:=r) i
  let B := substOp e τ c hr
  let M := ContinuousLinearMap.mul ℂ_[p] (EndTor p e r)
  suffices he : (M A).comp B = (M.flip A).comp B + B.comp (deltaOp e τ i) from
    DFunLike.congr_fun he f
  apply clm_eq_of_monomial
  intro a
  change euler i * substOp e τ c hr (monomial a 1) =
    substOp e τ c hr (monomial a 1) * euler i + substOp e τ c hr (deltaOp e τ i (monomial a 1))
  rw [deltaOp_mon, map_smul, substOp_unit, mul_smul_comm, euler_trans, smul_add, smul_mul_assoc,
    smul_comm]

end KmsFkm.Toric

end
end

section
open Finset hiding sum_apply
open Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open DworkSpace

variable {ι J : Type} [Fintype J] {p n : ℕ} [Fact p.Prime] {r : ℝ}
  (e : J → Lat ι) (τ : Fin n ≃ J)

def etaVec (h : r < (p:ℝ)/((p:ℝ)-1)) (i : ι) : DworkSpace p n r :=
  ∑ j, (e (τ j) i : ℂ_[p]) • etaElem h j

omit [Fintype J] in
lemma delta_eta_symm (h : r < (p:ℝ)/((p:ℝ)-1)) (i k : ι) :
    deltaOp e τ i (etaVec e τ h k) = deltaOp e τ k (etaVec e τ h i) := by
  rw [etaVec, etaVec, map_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, deltaOp, deltaOp, sum_apply, sum_apply,
    smul_sum, smul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [smul_apply, smul_apply]
  by_cases hm : m = j
  · subst m; rw [smul_comm]
  rw [eulerOp_etaElem_ne h hm, smul_zero, smul_zero, smul_zero, smul_zero]

def twist (c : J → padicValSubring p) (hr : 0 ≤ r)
    (h : r < (p:ℝ)/((p:ℝ)-1)) (i : ι) : EndTor p e r :=
  euler i + substOp e τ c hr (etaVec e τ h i)

lemma twist_comm (c : J → padicValSubring p) (hr : 0 ≤ r)
    (h : r < (p:ℝ)/((p:ℝ)-1)) (i k : ι) :
    Commute (twist e τ c hr h i) (twist e τ c hr h k) := by
  show _ * _ = _ * _
  rw [twist, twist, add_mul, add_mul, mul_add, mul_add, mul_add, mul_add,
    euler_subst, euler_subst, delta_eta_symm e τ h i k, (euler_comm i k).eq,
    (substOp_comm e τ c hr (etaVec e τ h i) (etaVec e τ h k)).eq]
  abel

def bigR (p : ℕ) [Fact p.Prime] := (p:ℝ) * dworkC p

lemma big_pos : 0 < bigR p :=
  mul_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) dworkC_pos

lemma big_lt : bigR p < (p:ℝ)/((p:ℝ)-1) := p_mul_dworkC_lt

def diffOp (c : J → padicValSubring p) (i : ι) : EndTor p e (bigR p) :=
  (dworkGamma p)⁻¹ • twist e τ c big_pos.le big_lt i

lemma diff_comm (c : J → padicValSubring p) (i k : ι) :
    Commute (diffOp e τ c i) (diffOp e τ c k) := by
  show _ * _ = _ * _
  rw [diffOp, diffOp, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    (twist_comm e τ c big_pos.le big_lt i k).eq]

end KmsFkm.Toric

end
end

section
open Finset hiding sum_apply
open Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {ι J : Type} [Fintype J] {p : ℕ} [Fact p.Prime] {e : J → Lat ι} {r : ℝ}

def topStep (j : J) (x : sat e) : Tor p e r :=
  if height (atom e j + x) = height x + 1 then ket (atom e j + x) else 0

lemma topStep_norm (j : J) (x : sat e) :
    ‖topStep (p:=p) (r:=r) j x‖ ≤ rad p r 1 * rad p r (height x) := by
  rw [topStep, ← rad_add, add_comm 1]
  split_ifs with h
  · rw [norm_ket, h]
  rw [norm_zero]
  exact (rad_pos _ _ _).le

def topTrans (j : J) : EndTor p e r := seriesOp (topStep j) (rad p r 1)
  (rad_pos _ _ _).le (topStep_norm j)

lemma topTrans_ket (j : J) (x : sat e) :
    topTrans (p:=p) (r:=r) j (ket x) = topStep j x := seriesOp_ket _ _ _ _ _

lemma topTrans_norm (j : J) :
    ‖topTrans (p:=p) (e:=e) (r:=r) j‖ ≤ rad p r 1 := seriesOp_le _ _ _ _

lemma topTrans_error (hr : 0 ≤ r) (j : J) :
    ‖transOp (p:=p) hr (atom e j) - topTrans j‖ ≤ 1 := by
  apply norm_by_ket _ zero_le_one
  intro x
  rw [sub_apply, transOp_ket, topTrans_ket, topStep, one_mul]
  split_ifs with h
  · rw [sub_self, norm_zero]
    exact (rad_pos _ _ _).le
  rw [sub_zero, norm_ket]
  have ha := height_add (atom e j) x
  have hb := height_atom e j
  exact rad_mono hr (by omega)

lemma topTrans_fall (j : J) (f : ConeRing ℂ_[p] (cols e)) :
    topTrans j (toSeries height r (fall ℂ_[p] f)) =
      toSeries height r (fall ℂ_[p] (term ℂ_[p] (atom (cols e) (some j)) * f)) := by
  induction f using term_induction with
  | basis x =>
    rw [← term_add, fall_term, fall_term, down_add, down_atom]
    have h0 := down_ht x
    have h1 := height_add (atom e j) (down x)
    have h2 := height_atom e j
    have hx : ht none (atom (cols e) (some j) + x) = 1 + ht none x := rfl
    rw [hx]
    split_ifs with h k
    · rw [toSeries_term, topTrans_ket, topStep, ite_eq_left (by omega), toSeries_term]
    · rw [toSeries_term, topTrans_ket, topStep, ite_eq_right (by omega), map_zero]
    · omega
    rw [map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, mul_add, map_add, map_add]
  | smul c f hf => rw [map_smul, map_smul, map_smul, hf, mul_smul_comm, map_smul, map_smul]

variable (e) (c : J → padicValSubring p)

def principalOp (i : ι) : EndTor p e r :=
  ∑ j, ((e j i : ℂ_[p])*coeffLift c j) • topTrans j

lemma principal_norm (i : ι) : ‖principalOp (r:=r) e c i‖ ≤ rad p r 1 := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (rad_pos _ _ _).le fun j _ => ?_
  rw [norm_smul, norm_mul]
  have ht := (mul_le_of_le_one_left (norm_nonneg (coeffLift c j))
    (IsUltrametricDist.norm_intCast_le_one ℂ_[p] (e j i))).trans (c j).property
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (topTrans_norm _)

lemma principal_fall (i : ι) (f : ConeRing ℂ_[p] (cols e)) :
    principalOp e c i (toSeries height r (fall ℂ_[p] f)) =
      toSeries height r (fall ℂ_[p] (param e (coeffLift c) (some i) * f)) := by
  rw [principalOp, sum_apply, param_some, sum_mul, map_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_apply, topTrans_fall, smul_mul_assoc, map_smul, map_smul]

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open DworkSpace

def gap (p : ℕ) := (p:ℝ)^(-(1:ℝ)/2)

variable {ι J : Type} [Fintype J] {p n : ℕ} [Fact p.Prime] {e : J → Lat ι}

lemma gap_pos : 0 < gap p :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

lemma gap_lt : gap p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num)

lemma gamma_ne : dworkGamma p ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_dworkGamma]
  exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _).ne'

lemma gamma_cost :
    ‖(dworkGamma p)⁻¹‖ ≤ gap p * rad p (bigR p) 1 := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [norm_inv, norm_dworkGamma, ← Real.rpow_neg (by linarith : (0:ℝ) ≤ p),
    gap, rad_one, ← Real.rpow_add (by linarith : (0:ℝ) < p)]
  apply Real.rpow_le_rpow_of_exponent_le hp.le
  have h := dworkB_add_quarter_le_p_mul_dworkC (p:=p)
  rw [dworkB] at h
  rw [bigR, neg_div, neg_neg]
  linarith

lemma error_budget : 1 ≤ gap p * rad p (bigR p) 1 := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine le_trans ?_ (gamma_cost (p:=p))
  rw [norm_inv, norm_dworkGamma, ← Real.rpow_neg (by linarith : (0:ℝ) ≤ p), neg_div, neg_neg]
  exact Real.one_le_rpow hp.le (by have := sub_pos.mpr hp; positivity)

lemma gamma_times_R :
    ‖(dworkGamma p)⁻¹‖ * ((p:ℝ)^(bigR p - 1/((p:ℝ)-1))) = rad p (bigR p) 1 := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Fact.out : p.Prime).pos
  rw [norm_inv, norm_dworkGamma, ← Real.rpow_neg hp.le, ← Real.rpow_add hp, rad_one]
  congr 1
  ring

variable (e) (τ : Fin n ≃ J) (c : J → padicValSubring p)

lemma tail_cost (j : Fin n) :
    ‖(dworkGamma p)⁻¹ • substOp e τ c big_pos.le (etaTail big_lt j)‖ ≤
      gap p * rad p (bigR p) 1 := by
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left ((substOp_norm _ _ _ _ _).trans
    (norm_etaTail_le (ρ:=bigR p) le_rfl j)) (norm_nonneg _)).trans_eq ?_
  rw [norm_gamma_smul_var, ← mul_assoc, gamma_times_R, mul_comm]
  rfl

lemma step_cost (j : Fin n) :
    ‖(dworkGamma p)⁻¹ • substOp e τ c big_pos.le (etaElem big_lt j) -
      coeffLift c (τ j) • topTrans (τ j)‖ ≤ gap p * rad p (bigR p) 1 := by
  rw [etaElem_eq_add_tail, map_add, map_smul, smul_add, inv_smul_smul₀ gamma_ne,
    substOp_var, add_sub_right_comm, ← smul_sub]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  refine max_le ?_ (tail_cost e τ c j)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (c (τ j)).property).trans
    ((topTrans_error _ _).trans error_budget)

lemma diff_error (i : ι) :
    ‖diffOp e τ c i - principalOp e c i‖ ≤ gap p * rad p (bigR p) 1 := by
  rw [diffOp, twist, smul_add, add_sub_assoc, principalOp, ← τ.sum_comp, etaVec,
    map_sum, smul_sum, ← sum_sub_distrib]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  refine max_le ?_ ?_
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (euler_norm _)).trans gamma_cost
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg gap_pos.le (rad_pos _ _ _).le) fun j _ => ?_
  rw [map_smul, smul_comm, mul_smul, ← smul_sub, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans
    (step_cost e τ c j)

lemma diff_norm (i : ι) : ‖diffOp e τ c i‖ ≤ rad p (bigR p) 1 := by
  have he := (IsUltrametricDist.norm_add_le_max
    (diffOp e τ c i - principalOp e c i) (principalOp e c i)).trans
    (max_le ((diff_error e τ c i).trans (mul_le_of_le_one_left
      (rad_pos _ _ _).le gap_lt.le)) (principal_norm _ _ _))
  rwa [sub_add_cancel] at he

end KmsFkm.Toric

end
end

section
open Finset Filter
noncomputable section
namespace KmsFkm.Toric
variable {I M : Type} [Fintype I] [DecidableEq I] [Monoid M]

def mass (a : I → ℕ) := ∑ i, a i

omit [DecidableEq I] in
lemma mass_add (a b : I → ℕ) : mass (a+b) = mass a + mass b := by
  simp only [mass, Pi.add_apply, sum_add_distrib]

omit [DecidableEq I] in
lemma mass_zero : mass (0 : I → ℕ) = 0 := sum_const_zero

lemma mass_single (i : I) (m : ℕ) : mass (Pi.single i m) = m := by
  rw [mass, sum_eq_single_of_mem i (mem_univ i), Pi.single_eq_same]
  exact fun j _ hj => Pi.single_eq_of_ne hj _

omit [Fintype I] in
lemma step_cases {a : I → ℕ} (ha : a ≠ 0) : ∃ (i : I) (b : I → ℕ), a = Pi.single i 1 + b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  refine ⟨i,a - Pi.single i 1,funext fun j => ?_⟩
  rw [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl]
    omega
  simp [h]

lemma multi_induction (a : I → ℕ) {P : (I → ℕ) → Prop} (zero : P 0)
    (step : ∀ i a, P a → P (Pi.single i 1 + a)) : P a := by
  induction ha : mass a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases h : a = 0
    · exact h.symm ▸ zero
    obtain ⟨i,b,rfl⟩ := step_cases h
    rw [mass_add, mass_single] at ha
    exact step i b (ih _ (by omega : mass b < n) b rfl)

def Acts (D : I → M) (A : (I → ℕ) → M) : Prop :=
  A 0 = 1 ∧ ∀ i a, A (Pi.single i 1 + a) = D i * A a

lemma acts_exists {D : I → M} (h : ∀ i j, Commute (D i) (D j)) :
    ∃ A, Acts D A := by
  let T := Submonoid.closure (Set.range D)
  let _ : IsMulCommutative T := Submonoid.isMulCommutative_closure M (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact h i j)
  let _ : CommMonoid T := { (inferInstance : Monoid T) with
    mul_comm := fun x y => Subtype.ext (setLike_mul_comm x.property y.property) }
  let d : I → T := fun i => ⟨D i,Submonoid.subset_closure (Set.mem_range_self i)⟩
  refine ⟨fun a => (powers d a).val,?_,fun i a => ?_⟩
  · simp [powers]
  dsimp only
  rw [powers_add, powers_single, pow_one]
  rfl
end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {ι J S : Type} [Fintype ι] [DecidableEq ι] [Fintype J] {p n : ℕ} [Fact p.Prime]
  {e : J → Lat ι} {r : ℝ} {v : S → sat (cols e)} {τ : Fin n ≃ J}
  {c : J → padicValSubring p}

lemma ord_step (i : ι) (s : S) (a : ι → ℕ) :
    ord v (s,Pi.single i 1 + a) = 1 + ord v (s,a) := by
  change _ + mass (Pi.single i 1 + a) = 1 + (_ + mass a)
  rw [mass_add, mass_single, add_left_comm]

omit [DecidableEq ι] in
lemma initial_zero (hm : ∀ i, (height (down (v i)):ℤ) = ht none (v i)) (s : S) :
    initial (coeffLift c) v r (s,0) = ket (down (v s)) := by
  rw [initial, floor_zero, fall_term, ite_eq_left (hm s), toSeries_term]

lemma fill_step (P : Option ι → ConeRing ℂ_[p] (cols e)) (i : ι) (s : S) (a : ι → ℕ) :
    vector P v (fill 0 (s,Pi.single i 1 + a)) =
      P (some i) * vector P v (fill 0 (s,a)) := by
  have h : (fill 0 (s,Pi.single i 1 + a)).2 =
      Pi.single (some i) 1 + (fill 0 (s,a)).2 := by
    funext j
    cases j <;> simp [fill, Pi.single_apply]
  rw [vector, vector, h, powers_add, powers_single, pow_one, mul_assoc]
  rfl

lemma initial_step (i : ι) (s : S) (a : ι → ℕ) :
    initial (coeffLift c) v r (s,Pi.single i 1 + a) =
      principalOp e c i (initial (coeffLift c) v r (s,a)) := by
  rw [initial, initial, floorVec, floorVec, fill_step, principal_fall]

def orbit (v : S → sat (cols e)) (A : (ι → ℕ) → EndTor p e r)
    (u : S × (ι → ℕ)) : Tor p e r := A u.2 (ket (down (v u.1)))

variable {A : (ι → ℕ) → EndTor p e (bigR p)}

omit [Fintype ι] in
lemma orbit_step (ha : Acts (diffOp e τ c) A) (i : ι) (s : S) (a : ι → ℕ) :
    orbit v A (s,Pi.single i 1 + a) = diffOp e τ c i (orbit v A (s,a)) := by
  simp only [orbit, ha.2, mul_apply_eq_comp]

lemma orbit_error (ha : Acts (diffOp e τ c) A)
    (hm : ∀ i, (height (down (v i)):ℤ) = ht none (v i))
    (hb : ∀ u, ‖initial (coeffLift c) v (bigR p) u‖ ≤ rad p (bigR p) (ord v u))
    (u : S × (ι → ℕ)) :
    ‖orbit v A u - initial (coeffLift c) v (bigR p) u‖ ≤ gap p * rad p (bigR p) (ord v u) := by
  obtain ⟨s,a⟩ := u
  induction a using multi_induction with
  | zero =>
    rw [initial_zero hm, orbit, ha.1, one_apply_eq_self, sub_self, norm_zero]
    exact mul_nonneg gap_pos.le (rad_pos _ _ _).le
  | step i a ih =>
    rw [orbit_step ha, initial_step, ord_step, rad_add]
    let X := orbit v A (s,a)
    let Y := initial (coeffLift c) v (bigR p) (s,a)
    let D := diffOp e τ c i
    let G := principalOp (r:=bigR p) e c i
    have he : D X - G Y = D (X-Y) + (D-G) Y := by rw [map_sub, sub_apply]; abel
    rw [he]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le
    · exact (D.le_opNorm _).trans ((mul_le_mul (diff_norm e τ c i) ih
        (norm_nonneg _) (rad_pos _ _ _).le).trans_eq (mul_left_comm _ _ _))
    exact ((D-G).le_opNorm _).trans ((mul_le_mul (diff_error e τ c i)
      (hb (s,a)) (norm_nonneg _) (mul_nonneg gap_pos.le (rad_pos _ _ _).le)).trans_eq
        (mul_assoc _ _ _))


lemma orbit_basis (c : J → padicValSubring p) (ha : Acts (diffOp e τ c) A)
    (hm : ∀ i, (height (down (v i)):ℤ) = ht none (v i))
    {L : Frame p v (bigR p) →L[ℂ_[p]] Tor p e (bigR p)}
    (hL : ‖L‖ ≤ 1) (hS : SplitOp L)
    (he : ∀ u, L (ket u) = initial (coeffLift c) v (bigR p) u) :
    ∃ E : Frame p v (bigR p) ≃L[ℂ_[p]] Tor p e (bigR p), ∀ u, E (ket u) = orbit v A u := by
  have hb (u) : ‖initial (coeffLift c) v (bigR p) u‖ ≤ rad p (bigR p) (ord v u) := by
    rw [← he, ← norm_ket (p:=p) (dx:=ord v)]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  let F := fun u => orbit v A u - initial (coeffLift c) v (bigR p) u
  let T := seriesOp F (gap p) gap_pos.le (orbit_error ha hm hb)
  have ht : ‖L+T-L‖ < 1 := by
    rw [add_sub_cancel_left]
    exact (seriesOp_le _ _ _ _).trans_lt gap_lt
  obtain ⟨E,hE⟩ := perturb hS ht
  refine ⟨E,fun u => ?_⟩
  rw [hE, add_apply, he]
  have h : T (ket u) = F u := seriesOp_ket _ _ _ _ _
  rw [h]
  exact add_sub_cancel _ _

abbrev Room (p : ℕ) [Fact p.Prime] (e : J → Lat ι) := Tor p e (bigR p)

def Ladder (v : S → sat (cols e)) (D : ι → EndTor p e (bigR p))
    (E : Frame p v (bigR p) ≃L[ℂ_[p]] Room p e) : Prop :=
  ∀ (i : ι) (s : S) (a : ι → ℕ), E (ket (s,Pi.single i 1 + a)) = D i (E (ket (s,a)))

theorem ladder_exists (τ : Fin n ≃ J) {c : J → AlgebraicClosure (ZMod p)} (hi : FullRank e)
    (hn : Nondeg e (padicResidueLift p ∘ c)) :
    ∃ (S : Type) (_ : Fintype S) (v : S → sat (cols e)),
      (∀ D : ℕ, (∀ j i, |e j i| ≤ D) → Fintype.card S ≤ dimCap ι D) ∧
      ∃ E : Frame p v (bigR p) ≃L[ℂ_[p]] Room p e, Ladder v (diffOp e τ (liftTeich p ∘ c)) E := by
  obtain ⟨S,_,v,hm,hcap,L,hL,hS,he⟩ := leading_exists hi hn (bigR p)
  let b := liftTeich p ∘ c
  obtain ⟨A,hA⟩ := acts_exists (diff_comm e τ b)
  obtain ⟨E,hE⟩ := orbit_basis b hA hm hL hS he
  refine ⟨S,‹_›,v,hcap,E,fun i s a => ?_⟩
  rw [hE, hE, orbit_step hA]
end KmsFkm.Toric

end
end
