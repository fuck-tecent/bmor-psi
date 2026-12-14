import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part016CalibrationGrid
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part024DiskExcursions
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part052HeightBudget
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part064EndpointBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part088SimultaneousMarkings

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.FieldTheory.RootsOfUnity
section

/-!
# Comparing roots with equal powers

Two nonzero complex numbers with the same nth power differ by a power of
a primitive nth root of unity.
-/

noncomputable section
namespace OAI.FieldTheory
open Classical

/-- An exponent of `ζ` taking `x` to `y` by multiplication, when one exists. -/
def rootOffset (N : ℕ) (ζ x y : ℂ) : ZMod N :=
  if x = y then 0 else epsilon fun d : ZMod N => y = ζ ^ d.val * x

lemma rootOffset_self (N : ℕ) (ζ x : ℂ) : rootOffset N ζ x x = 0 := by
  simp [rootOffset]

lemma eq_rootOffset_pow_mul {N : ℕ} [NeZero N] {ζ x y : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (hx : x ≠ 0) (he : x ^ N = y ^ N) :
    y = ζ ^ (rootOffset N ζ x y).val * x := by
  by_cases h : x = y
  · subst y; rw [rootOffset_self]; simp
  have ratio : (y / x) ^ N = 1 := by
    rw [div_pow, ← he, div_self (pow_ne_zero _ hx)]
  obtain ⟨i, hi, he⟩ := hζ.eq_pow_of_pow_eq_one ratio
  have ex : ∃ d : ZMod N, y = ζ ^ d.val * x :=
    ⟨i, by rw [ZMod.val_natCast_of_lt hi, he, div_mul_cancel₀ _ hx]⟩
  rw [rootOffset, ite_eq_right h]
  exact epsilon_spec ex

end OAI.FieldTheory

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.MarkingTower
section

/-!
# Compatible extensions of packet markings

Choose roots at a larger prime-power modulus whose powers recover the
original packet marking.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open Filter

section

variable {L : ℕ}

/-- A choice of long-level markings lifting packet markings. -/
structure Towers {I : Type} {p n : ℕ} [Fact p.Prime]
    {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    {P : Packet C z t tc L} {B : Base P} {A : Preset B}
    {i : I} {w : ℕ} (M : Marks A i (L ^ w)) : Prop where
  le : P.m i ≤ w
  ζ : M.ζ ^ (L ^ (w - P.m i)) = P.ζ i
  r (j) : M.r (.x (.inl (P.sel j))) ^ (L ^ (w - P.m i)) = P.r i j

variable [Fact L.Prime]

private lemma exists_primitiveRoot_pow_eq {ζ : ℂ} {m w : ℕ} (hle : m ≤ w) (hζ : IsPrimitiveRoot ζ (L ^ m)) :
    ∃ ξ : ℂ, IsPrimitiveRoot ξ (L ^ w) ∧ ξ ^ (L ^ (w - m)) = ζ := by
  have h := Polylogarithm.spin_primitive (L ^ w)
  by_cases hm : m = 0
  · subst m
    exact ⟨_, h, by simpa only [tsub_zero, h.pow_eq_one, pow_zero, pow_one] using hζ.pow_eq_one.symm⟩
  have e : L ^ w = L ^ (w - m) * L ^ m := by rw [← pow_add, Nat.sub_add_cancel hle]
  obtain ⟨j, -, hj, hj'⟩ := (h.pow (NeZero.pos _) e).isPrimitiveRoot_iff.mp hζ
  exact ⟨_, h.pow_of_coprime j ((hj.of_dvd_right (dvd_pow_self L hm)).pow_right w),
    (pow_right_comm _ _ _).trans hj'⟩

variable {I : Type} {p n : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

lemma exists_marking (A : Preset B) (i : I) (w : ℕ) :
    ∃ M : Marks A i (L ^ w), P.m i ≤ w → Towers M := by
  have pos := NeZero.pos (L ^ w)
  by_cases hle : P.m i ≤ w
  · have lift_r (q : ThetaLimit n) :
        ∃ r : ℂ, r ^ (L ^ w) = A.raw i q ∧
          ∀ j, q = .x (.inl (P.sel j)) → r ^ (L ^ (w - P.m i)) = P.r i j := by
      by_cases hq : ∃ j, q = .x (.inl (P.sel j))
      · obtain ⟨j, rfl⟩ := hq
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (P.r i j) (NeZero.pos (L ^ (w - P.m i)))
        refine ⟨r, ?_, fun k hk => ?_⟩
        · have e : L ^ w = L ^ (w - P.m i) * L ^ P.m i := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          rw [e, pow_mul, hr]
          exact P.r_pow i j
        · obtain rfl := P.sel_inj (Sum.inl.inj (ThetaLimit.x.inj hk))
          exact hr
      · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (A.raw i q) pos
        exact ⟨r, hr, fun j hj => (hq ⟨j, hj⟩).elim⟩
    obtain ⟨ξ, hξ, hξ'⟩ := exists_primitiveRoot_pow_eq hle (P.ζ_prim i)
    choose r hr hr' using lift_r
    exact ⟨⟨ξ, hξ, r, hr⟩, fun _ => ⟨hle, hξ', fun j => hr' _ j rfl⟩⟩
  · choose r hr using fun q => IsAlgClosed.exists_pow_nat_eq (A.raw i q) pos
    exact ⟨⟨_, Polylogarithm.spin_primitive _, r, hr⟩, fun h => (hle h).elim⟩

end

open OAI.NumberTheory.Transcendence.Schanuel
variable {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}

variable [StateSpace.Facts]
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}

lemma exists_eventually_compatible_markings [Fact L.Prime] (A : Preset B) (s : MeasurementStage (P.job d)) :
    ∃ mark : ∀ m, Marks A m (s.rootsOfUnityOrder L m), ∀ᶠ m in D.U, Towers (mark m) := by
  choose mark hmark using fun m => exists_marking A m (MatrixModels.depth L (s.bits m))
  have hr : (1 : ℝ) ≤ s.R := by
    exact_mod_cast (Nat.le_add_left _ _).trans s.R_big
  refine ⟨mark, ?_⟩
  filter_upwards [((D.clock.kpow_rate D.clock.a).const_mul (L : ℝ)).vs
      (s.rootsOfUnityOrder_growth L).hi (by linarith [D.clock.a_lt])] with m hm
  apply hmark
  apply (Nat.pow_le_pow_iff_right (Fact.out (p := L.Prime)).one_lt).mp
  exact_mod_cast (P.m_le m).trans hm.le

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.SpecializationData
section

/-!
# Compatible archimedean and p-adic specializations

The two families of torus evaluations use compatible lifts of packet
markings. The admissible evaluations satisfy the same local endpoint bounds
at both types of place.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice UltrametricAbsoluteValue Filter
variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}

structure MarkedCover (A : Preset B) (s : MeasurementStage (P.job d)) (u : LocalPriceExtension p) where
  easy : ComplexPoints.AvoidsSmallExceptions s.f
  mark (m : ℕ) : Marks A m (s.rootsOfUnityOrder L m)
  towers : ∀ᶠ m in D.U, Towers (mark m)
  screen : MetricComparison.ArchimedeanPhases (P.job d) s.f s.w
  charge (α : (P.job d).P) : MetricComparison.PairedEvaluations u screen
  paid (α i b) : (charge α).lamp.σ i b ∈ P.bag (s.f.n i) (P.digit (s.f.n i) α)
  shifted (α i b) : let S := (charge α).shot true i b
    S.y = S.σ ((mark (s.f.n i)).r .t)
  arch : ∀ᶠ i in s.f.V, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud,
    Ready A (s.f.n i) (s.rootsOfUnityOrder L (s.f.n i)) (screen.shot i b) s.s
  loc (α) : ∀ᶠ i in s.f.V, ∀ b a,
    Ready A (s.f.n i) (s.rootsOfUnityOrder L (s.f.n i)) ((charge α).shot a i b) s.s

variable [Fact L.Prime]

private def schedule (s : MeasurementStage (P.job d)) : ℕ → ℕ → MetricComparison.Key → ℝ :=
  MetricComparison.Key.radii _ s.w (fun m _ => -(D.clock.k m ^ s.s) / s.rootsOfUnityOrder L m)
    (fun m _ => Real.log ‖t‖ * D.clock.k m ^ D.clock.a / s.rootsOfUnityOrder L m)

omit [HasFullValueGroup] in
lemma stage_budget (A : Preset B) (s : MeasurementStage (P.job d)) :
    ∃ R : ℕ → Places.Place → ℝ, D.clock.Sub (fun m => (P.μ m).toLaw.mean (R m)) ∧
      ∀ᶠ m in D.U, Places.Light (R m) ∧ ∀ v, Envelope A m (s.rootsOfUnityOrder L m) v (R m v) (R m v) :=
  A.budget _ (s.rootsOfUnityOrder_growth L).log_sub

variable {f : MetricComparison.ArchimedeanPhases (P.job d) s.f s.w}

omit [HasFullValueGroup] in
private lemma arch_ready (A : Preset B) (easy : ComplexPoints.AvoidsSmallExceptions s.f) (hr : f.r = schedule s) :
    ∀ᶠ i in s.f.V, ∀ᶠ b in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud,
      Ready A (s.f.n i) (s.rootsOfUnityOrder L (s.f.n i)) (f.shot i b) s.s := by
  obtain ⟨R, hmean, hR⟩ := stage_budget A s
  let δ := D.clock.a / 10000
  have hp : 0 < δ := div_pos D.clock.a_pos (by norm_num)
  have le := ((D.clock.kpow_rate (δ/2)).mul_sub ((D.clock.sub_const 1).add hmean)).le
    (half_lt_self hp)
  filter_upwards [easy.actual R
      (hR.mono (fun _ h => ⟨h.1, fun v => (h.2 v).nonneg⟩)) _ (half_pos hp),
      s.f.eventually le, s.f.eventually hR, s.f.eventually
        (margin n s.s_mem (neg_pos.mpr B.tlog_neg))]
    with i hcost hle hr' mar
  filter_upwards [hcost ()] with b hb
  have av : (f.shot i b).v.a = 1 := rfl
  have scale_eq_one : (f.shot i b).h (D.clock.k (s.f.n i)) D.clock.a = 1 := by simp [Shot.h, av]
  have rad := f.radius i b
  rw [hr] at rad
  refine ⟨mar, .inl (fun _ => rfl), ?_, ?_, ?_⟩
  · rw [av, one_mul]
    exact (hr'.2 _).mono (hb.trans hle) (hb.trans hle) le_rfl
  · rw [scale_eq_one, div_one]
    exact rad .u
  · rw [scale_eq_one, div_one]
    exact rad .t

private lemma loc_ready (A : Preset B) (hne : L ≠ p)
    (hr : f.r = schedule s) (c : MetricComparison.PairedEvaluations u f) (α : (P.job d).P)
    (paid : ∀ i b, c.lamp.σ i b ∈ P.bag (s.f.n i) (P.digit (s.f.n i) α)) :
    ∀ᶠ i in s.f.V, ∀ b a, Ready A (s.f.n i) (s.rootsOfUnityOrder L (s.f.n i)) (c.shot a i b) s.s := by
  filter_upwards [s.f.eventually A.envelope_loc,
      s.f.eventually (margin n s.s_mem (neg_pos.mpr B.tlog_neg))]
    with i env mar b a
  have av : (c.shot a i b).v.a = 0 := rfl
  have cop : Nat.Coprime p (s.rootsOfUnityOrder L (s.f.n i)) :=
    ((Nat.coprime_primes Fact.out Fact.out).mpr hne.symm).pow_right _
  have rad := c.radius_point a i b
  rw [CalibrationProblem.plan_h, hr] at rad
  refine ⟨mar, .inr ⟨LocalWeights.valuationPlace.nonarch, ?_⟩, ?_, ?_, ?_⟩
  · rw [← map_natCast (c.shot a i b).σ, Shot.map_abv]
    exact ProductFormula.padicPlace_coprime _ cop
  · rw [av, zero_mul]
    exact env _ _ (paid i b) _ cop
  · rw [Shot.h, ite_eq_left av]
    exact rad .u
  · rw [Shot.h, ite_eq_left av]
    exact rad .t

private lemma radius_t {m} (M : Marks A m (s.rootsOfUnityOrder L m)) (u : LocalPriceExtension p) {σ : ProductFormula.PadicAlgEquiv p}
    (ht : σ tc = t) (b : ℕ) :
    ν (u.emb σ (M.r .t)) =
      Real.exp (schedule s m b .t / (P.job d).plan.h m) := by
  let N := s.rootsOfUnityOrder L m
  apply (pow_left_inj₀ (ν.nonneg _) (Real.exp_pos _).le (NeZero.ne N)).mp
  rw [← map_pow, ← map_pow, M.r_pow, u.norm_emb, Preset.raw, ht,
    ← Real.exp_nat_mul, CalibrationProblem.plan_h]
  change ‖t‖ = Real.exp (N * (Real.log ‖t‖ * (D.clock.k m ^ D.clock.a) /
    N / (D.clock.k m ^ D.clock.a)))
  rw [← mul_div_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N)),
    mul_div_cancel_right₀ _ (D.clock.kpow_pos ..).ne', Real.exp_log (norm_pos_iff.mpr B.t_ne)]

lemma exists_specialization (A : Preset B) (hne : L ≠ p)
    (easy : ComplexPoints.AvoidsSmallExceptions s.f) (lights : Sampling.HasCoupledSelection u (P.job d) s.f MetricComparison.Key) :
    Nonempty (MarkedCover A s u) := by
  obtain ⟨M, towers⟩ := exists_eventually_compatible_markings A s
  obtain ⟨w, hw, hall⟩ := lights (schedule s)
  let f : MetricComparison.ArchimedeanPhases (P.job d) s.f s.w :=
    ⟨schedule s, fun _ _ => rfl, fun _ _ => rfl, w, hw⟩
  choose lamp paid echo using hall
  let c (α : (P.job d).P) : MetricComparison.PairedEvaluations u f := {
    lamp := lamp α
    echo := echo α
    y := fun i b => Units.mk0 ((lamp α).π i b ((M (s.f.n i)).r .t))
      ((map_ne_zero _).mpr ((M (s.f.n i)).r_ne .t))
    radius := fun i b => radius_t (s := s) _ _ (paid α i b).1 b }
  exact ⟨⟨easy, M, towers, f, c, paid, fun _ _ _ => rfl,
    arch_ready A easy rfl, fun α => loc_ready A hne rfl (c α) α (paid α)⟩⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.ArchimedeanLimit
section

/-!
# Limits of archimedean torus specializations

One chooses limiting values of the specialization coordinates along the
ultrafilter and preserves the required endpoint inequalities.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open Filter OAI.NumberTheory.Transcendence.Schanuel Places ThermalPrice
open scoped Topology

section
variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

private def coordinateValues (A : Preset B) (i : I) : Set ℂ :=
  Set.range (A.raw i) ∪ Set.range (fun x : Coord n × ℕ => (B.X i x.1).coeff x.2)

private lemma coordinateValues_countable (A : Preset B) (i : I) : (coordinateValues A i).Countable :=
  (Set.countable_range _).union (Set.countable_range _)

variable {A : Preset B} {i : I}
variable {sig : ℕ → Arch} {σ : Arch}
variable (dr : ∀ x ∈ coordinateValues A i, Tendsto (fun k => sig k x) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 (σ x)))
include dr

private lemma tendsto_log (x) (hx : x ∈ coordinateValues A i) :
    Tendsto (fun k => (Place.arch (sig k)).log x) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 ((Place.arch σ).log x)) := by
  by_cases e : x = 0
  · simp [e, Place.log]
  exact (dr x hx).norm.log (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr e))

private lemma tendsto_on_adjoin (x) (hx : x ∈ Algebra.adjoin ℤ (Set.range (P.b i))) :
    Tendsto (fun k => sig k x) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 (σ x)) := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨j, rfl⟩ := h
    exact dr _ (Or.inl ⟨.x j,rfl⟩)
  | algebraMap r =>
    simp
  | add x y _ _ hx hy =>
    simpa only [map_add] using hx.add hy
  | mul x y _ _ hx hy =>
    simpa only [map_mul] using hx.mul hy

private lemma heightBounds_of_tendsto {N r b}
    (h : ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, Envelope A i N (.arch (sig k)) r b) :
    Envelope A i N (.arch σ) r b := by
  obtain ⟨k, hk⟩ := h.exists
  refine ⟨hk.nonneg, hk.le, hk.a, ?_, ?_, ?_, ?_⟩
  · have val (τ : Arch) : (Place.arch τ).log N = Real.log ‖(N : ℂ)‖ := by
      change Real.log ‖τ N‖ = _
      rw [map_natCast]
    rw [val, ← val (sig k)]
    exact hk.logN
  · exact fun j d =>
      le_of_tendsto (tendsto_log dr _ (Or.inr ⟨⟨j, d⟩, rfl⟩)) (h.mono fun _ h => h.coeff j d)
  · exact fun q =>
      le_of_tendsto (tendsto_log dr _ (Or.inl ⟨q, rfl⟩)) (h.mono fun _ h => h.upper q)
  · exact fun q =>
      le_of_tendsto (tendsto_log dr _ (Or.inl ⟨q, rfl⟩)).neg (h.mono fun _ h => h.lower q)

variable {N : ℕ} {u y : ℕ → ℂ}

private lemma tendsto_center {u₀ y₀ : ℂ}
    (hu : Tendsto u OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 u₀)) (hy : Tendsto y OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 y₀)) (arc q) :
    Tendsto (fun k => A.center i N (.arch (sig k) (u k) (y k)) arc q) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud
      (𝓝 (A.center i N (.arch σ u₀ y₀) arc q)) := by
  cases q with
  | x j =>
    cases arc
    · exact dr _ (Or.inl ⟨.x j, rfl⟩)
    simp only [Preset.center, ↓reduceIte, Base.rise, add_sub_cancel,
      Polynomial.eval₂_eq_sum_range]
    apply tendsto_finsetSum
    intro d _
    exact (dr _ (Or.inr ⟨⟨j, d⟩, rfl⟩)).mul ((hy.pow _).pow _)
  | t =>
    cases arc
    · exact dr _ (Or.inl ⟨.t,rfl⟩)
    exact hy.pow _
  | u => exact hu.pow _
  | _ =>
    rw [Preset.center]
    exact dr _ (Or.inl ⟨_, rfl⟩)

omit dr in
private lemma exists_limit_mem_sphere {r : ℝ} {w : ℕ → ℂ} (h : ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, ‖w k‖ = r) :
    ∃ w₀ : ℂ, ‖w₀‖ = r ∧ Tendsto w OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 w₀) := by
  obtain ⟨w₀, hw, lim⟩ := (isCompact_sphere (0:ℂ) r).ultrafilter_le_nhds'
    (OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud.map w) (h.mono fun _ e => by rwa [Metric.mem_sphere, dist_zero_right])
  exact ⟨w₀, by simpa using hw, lim⟩

private lemma still [NeZero N] {s : ℝ} (M : Marks A i N)
    (h : ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, Ready A i N (.arch (sig k) (u k) (y k)) s) :
    ∃ p : ℂ × ℂ,
      (A.torusCenters i σ p.1 p.2).RegularSplit (C.k i) C.a s ∧
      ‖p.2‖ = Real.exp (Real.log ‖t‖ * C.k i ^ C.a) ∧
      (∀ arc q, Tendsto (fun k => A.center i N (.arch (sig k) (u k) (y k)) arc q) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud
        (𝓝 ((A.torusCenters i σ p.1 p.2).q arc false false q))) ∧
      ∀ j, (A.torusCenters i σ p.1 p.2).q true false false (.x j) ∈ Complex.slitPlane := by
  let H := (Shot.arch σ 0 0).h (C.k i) C.a
  obtain ⟨u₀, un, hu⟩ := exists_limit_mem_sphere (w := u) (r := Real.exp (-(C.k i ^ s) / N / H))
    (h.mono fun _ hk => hk.radius_u)
  obtain ⟨y₀, yn, hy⟩ := exists_limit_mem_sphere (w := y) (r := Real.exp (Real.log ‖t‖ * C.k i ^ C.a / N / H))
    (h.mono fun _ hk => hk.radius_y)
  have ready : Ready A i N (.arch σ u₀ y₀) s := by
    obtain ⟨k, hk⟩ := h.exists
    exact ⟨hk.margin, hk.tame, heightBounds_of_tendsto dr (h.mono fun _ h => h.envelope), un, yn⟩
  refine ⟨⟨u₀ ^ N, y₀ ^ N⟩, ready.exists_regularSplit rfl (A.torusCenters_q_eq_center i N σ u₀ y₀), ?_, fun arc q => ?_, fun j => ?_⟩
  · have av : (Shot.arch σ u₀ y₀).v.a = 1 := rfl
    have yr := ready.y_pow
    rw [Shot.h, av, ite_eq_right one_ne_zero, div_one] at yr
    exact yr
  · dsimp only
    rw [Preset.torusCenters_q_eq_center]
    exact tendsto_center dr hu hy arc q
  · dsimp only
    rw [Preset.torusCenters_q_eq_center]
    exact Complex.mem_slitPlane_of_norm_lt_one (ready.branch M j).small

end

variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}

private lemma b_sub (b : MarkedCover A s u) {σ} (dr : ComplexPoints.ConvergesAtEmbeddings s.f () (coordinateValues A) σ) (j) :
    s.clock.Sub (fun i => Real.log ‖σ i (P.b (s.f.n i) j)‖) := by
  intro ε hε
  have fee := ((D.clock.kpow_rate (ε/2)).mul_sub
    ((D.clock.sub_const 1).add (P.b_height j))).le (half_lt_self hε)
  filter_upwards [s.f.eventually fee,
    b.easy.nominal dr (fun m => P.b m j) (.of_forall fun _ => Or.inl ⟨.x j,rfl⟩)
      _ (half_pos hε)] with i hf hi
  exact hi.trans hf

lemma MarkedCover.portrait [Fact L.Prime] (b : MarkedCover A s u) :
    ∃ F : Sprite A s, ∀ᶠ i in s.f.V,
      (∀ arc q, Tendsto
        (fun k => A.center (s.f.n i) (s.rootsOfUnityOrder L (s.f.n i)) (b.screen.shot i k) arc q)
        OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 ((F.torusCenters i).q arc false false q))) ∧
      ∀ j, (F.torusCenters i).q true false false (.x j) ∈ Complex.slitPlane := by
  obtain ⟨σ, dr⟩ := b.easy.limit () (coordinateValues A) (coordinateValues_countable A)
  obtain ⟨z, hz⟩ := ((dr.and b.arch).mono fun i hi =>
    still (u := fun k => (b.screen.shot i k).u) (y := fun k => (b.screen.shot i k).y)
      hi.1 (b.mark _) hi.2).choice
  let F : Sprite A s := {
    σ := σ
    u := fun i => (z i).1
    y := fun i => (z i).2
    easy := b.easy
    drifts := dr.mono fun _ h => tendsto_on_adjoin h
    b_sub := b_sub b dr
    exists_regularSplit := hz.mono fun _ h => h.1
    y_norm := hz.mono fun _ h => h.2.1 }
  exact ⟨F, hz.mono fun _ h => h.2.2⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.PadicMarking
section

/-!
# Differences of p-adic root markings

The difference of two root choices varies only in the packet coordinates.
Reducing the difference to the packet modulus recovers its prescribed digit.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice UltrametricAbsoluteValue Filter

section Offset

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}
variable {A : Preset B} {i : I}

section
variable {N : ℕ} (M : Marks A i N)

private def markingDifference (v : AbsoluteValue ℂ ℝ) (σ : ℂ →+* ℂ) : ThetaLimit n → ZMod N
  | .x j => OAI.FieldTheory.rootOffset N (σ M.ζ) (σ (M.r (.x j))) (Radicals.branchRoot N v (σ (P.b i j) - 1))
  | _ => 0

private lemma support (v) (σ) (q) (hq : ∀ j, q ≠ .x j) : markingDifference M v σ q = 0 := by
  cases q
  case x j => exact (hq j rfl).elim
  all_goals rfl

variable [NeZero N]

private lemma eq_markingDifference_pow_mul {S : Shot} {s}
    (h : Ready A i N S s) (hy : S.y = S.σ (M.r .t)) (q) :
    M.root true S q =
      S.σ M.ζ ^ (markingDifference M S.v.abv S.σ q).val * M.root false S q := by
  cases q with
  | x j =>
    have rise : B.rise i N S j = S.σ (P.b i j) - 1 := by
      rw [Base.rise, hy, ← map_pow, M.r_pow, Preset.raw, Polynomial.eval₂_at_apply, B.eval_tc]
    rw [markingDifference, ← rise]
    apply OAI.FieldTheory.eq_rootOffset_pow_mul (M.ζ_prim.map_of_injective S.σ.injective) ((h.good M false).ne (.x j))
    rw [h.root, h.root]
    simp [Preset.center, rise, Preset.raw]
  | t => simpa [markingDifference, Marks.root] using hy
  | _ => simp [markingDifference, Marks.root]

end

/-- Comparing two near representatives after shortening. -/
private lemma eq_mod_of_near_pow {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v)
    {K N : ℕ} [NeZero N] (div : K ∣ N)
    (hvN : v N = 1)
    {ζ x : ℂ} (hζ : IsPrimitiveRoot ζ K) (d : ZMod N) (b : ℕ)
    (near : v (ζ ^ d.val * x - 1) < 1)
    (near' : v (x / ζ ^ b - 1) < 1) :
    ((-d).val : ZMod K) = (b : ZMod K) := by
  have neK := ne_zero_of_dvd_ne_zero (NeZero.ne N) div
  have rot := (hζ.pow_eq_one_iff_dvd _).mpr div
  have eq : ζ ^ d.val * x = x / ζ ^ b :=
    Radicals.near_pow_inj hv hvN near near' (by
      rw [mul_pow, div_pow, pow_right_comm ζ _ N, pow_right_comm ζ b N, rot]
      simp)
  have xn : x ≠ 0 := by rintro rfl; simp [v.map_neg] at near
  have pow : ζ ^ (d.val + b) = 1 := by
    apply mul_right_cancel₀ xn
    rw [pow_add, mul_right_comm, eq, div_mul_cancel₀ _ (pow_ne_zero _ (hζ.ne_zero neK)), one_mul]
  have zero : ((d.val + b : ℕ) : ZMod K) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr (hζ.dvd_of_pow_eq_one _ pow)
  rw [← ZMod.cast_eq_val, ZMod.cast_neg div, ZMod.cast_eq_val, neg_eq_iff_add_eq_zero]
  rwa [Nat.cast_add] at zero

private lemma markingDifference_mod_eq_digit [Fact L.Prime] {w : ℕ} (M : Marks A i (L ^ w)) (hm : Towers M)
    {S : Shot} {s} (h : Ready A i (L ^ w) S s) (hy : S.y = S.σ (M.r .t))
    (hv : IsNonarchimedean S.v.abv) (a : Fin P.h → ℕ)
    {σ : ProductFormula.PadicAlgEquiv p} (paid : σ ∈ P.bag i a) (place : S.place = ProductFormula.padicPlace σ) (j) :
    ((-(markingDifference M S.v.abv S.σ (.x (.inl (P.sel j))))).val : ZMod (L ^ P.m i)) =
      ((P.u i * a j : ℕ) : ZMod (L ^ P.m i)) := by
  have tame := (h.tame.resolve_left (Radicals.not_arch hv)).2
  apply eq_mod_of_near_pow hv (pow_dvd_pow L hm.le) tame
    ((P.ζ_prim i).map_of_injective S.σ.injective) (x := S.σ (P.r i j))
  · rw [← hm.r, ← hm.ζ, map_pow, map_pow, pow_right_comm, ← mul_pow]
    apply Radicals.near_pow hv
    have hnear := (h.branch M (.inl (P.sel j))).finite hv
    rw [eq_markingDifference_pow_mul M h hy] at hnear
    exact hnear
  · rw [← map_pow, ← map_div₀, ← map_one S.σ, ← map_sub, S.map_abv, place]
    change ‖σ _‖ < 1
    rw [map_sub, map_one, map_div₀, map_pow]
    exact paid.2.2 j

end Offset

variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}
variable [Fact L.Prime] (b : MarkedCover A s u) (α : (P.job d).P)

lemma MarkedCover.shifts :
    ∃ shift : ∀ i, ThetaLimit n → MatrixModels.R L (s.band i),
      (∀ i q, (∀ j, q ≠ .x j) → shift i q = 0) ∧
      (∀ᶠ i in s.f.V, ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, ∀ q, let m := s.f.n i
        let S := (b.charge α).shot true i k
        (b.mark m).root true S q =
          (S.σ (b.mark m).ζ) ^ (shift i q).val * (b.mark m).root false S q) ∧
      (∀ᶠ i in s.f.V, ∀ j, let m := s.f.n i
        ((-(shift i (.x (.inl (P.sel j))))).val : ZMod (L ^ P.m m)) =
          (P.u m : ZMod (L ^ P.m m)) * (MomentPacking.samplePoints _ _ α j : ZMod (L ^ P.m m))) ∧
      ∃ δ : ∀ m, ProductFormula.PadicAlgEquiv p → ThetaLimit n → MatrixModels.R L (s.bits m),
        ∀ᶠ i in s.f.V, ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud,
          shift i = δ (s.f.n i) ((b.charge α).lamp.σ i k) := by
  let δ (m : ℕ) (σ : ProductFormula.PadicAlgEquiv p) := markingDifference (b.mark m) ν (u.emb σ)
  have ex (i : s.f.I) : ∃ d : ThetaLimit n → MatrixModels.R L (s.band i), ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud,
      d = δ (s.f.n i) ((b.charge α).lamp.σ i k) :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_, rfl⟩)
  choose shift adapts using ex
  refine ⟨shift, ?_, ?_, ?_, δ, .of_forall adapts⟩
  · intro i q hq
    obtain ⟨k, hk⟩ := (adapts i).exists
    rw [hk]
    exact support _ _ _ _ hq
  · filter_upwards [b.loc α] with i hi
    filter_upwards [adapts i] with k hk q
    rw [hk]
    exact eq_markingDifference_pow_mul _ (hi k true) (b.shifted α i k) q
  · filter_upwards [b.loc α, s.f.eventually b.towers] with i hi tw j
    obtain ⟨k, hk⟩ := (adapts i).exists
    dsimp only
    rw [hk]
    have sh := markingDifference_mod_eq_digit _ tw (hi k true) (b.shifted α i k) LocalWeights.valuationPlace.nonarch _ (b.paid α i k) rfl j
    rw [Nat.cast_mul, Packet.digit, ZMod.natCast_zmod_val] at sh
    exact sh

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.SimultaneousMarkingProof
section

/-!
# Existence of simultaneous root markings

Choose compatible logarithms and normalize the exponents of roots of
unity. This produces the prescribed local comparisons and archimedean
limit together.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open Filter Polylogarithm OAI.NumberTheory.Transcendence.Schanuel ThermalPrice
open scoped Topology

section Steering

private def usePrincipalLog {n : ℕ} (arc : Bool) : ThetaLimit n → Bool
  | .x _ => arc
  | _ => false

private def normalizedBranchLog (main : Bool) (z x : ℂ) : ℂ :=
  if main then Complex.log x / tatePeriod
  else Complex.log z / tatePeriod + Complex.log (x / z) / tatePeriod

private lemma tendsto_normalizedBranchLog (main) {z : ℂ} (hz : z ≠ 0) (hm : main = true → z ∈ Complex.slitPlane)
    {x : ℕ → ℂ} (h : Tendsto x OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 z)) :
    Tendsto (fun k => normalizedBranchLog main z (x k)) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 (Complex.log z / tatePeriod)) := by
  cases main
  · have r := h.div_const z
    rw [div_self hz] at r
    have c := ((r.clog Complex.one_mem_slitPlane).div_const tatePeriod).const_add
      (Complex.log z / tatePeriod)
    rw [Complex.log_one, zero_div, add_zero] at c
    exact c
  exact (h.clog (hm rfl)).div_const _

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}
variable {A : Preset B} {i : I} {N : ℕ}

private def rootPhase (M : Marks A i N) (S : Shot) (arc : Bool) (q : ThetaLimit n) (log : ℂ) : ZMod N :=
  if usePrincipalLog arc q then 0
  else OAI.FieldTheory.rootOffset N (spin (1/N)) (spin (log / N)) (M.root arc S q)

private lemma eq_rootPhase_pow_mul [NeZero N] (M : Marks A i N) {S : Shot} {s}
    (arch : ∀ x, S.v.abv x = ‖x‖) (ready : Ready A i N S s)
    (arc : Bool) (q : ThetaLimit n) {w : ℂ} (hw : w ≠ 0) :
    let log := normalizedBranchLog (usePrincipalLog arc q) w (A.center i N S arc q)
    M.root arc S q = spin (1/N) ^ (rootPhase M S arc q log).val * spin (log/N) := by
  dsimp only
  by_cases h : usePrincipalLog arc q = true
  · rw [rootPhase, ite_eq_left h, ZMod.val_zero, pow_zero, one_mul, normalizedBranchLog, ite_eq_left h, spin,
      ← mul_div_assoc, mul_div_cancel₀ _ tatePeriod_ne_zero]
    cases q with
    | x j =>
      have eq : arc = true := h
      subst arc
      exact (ready.branch M j).arch arch
    | _ => cases h
  rw [rootPhase, ite_eq_right h]
  apply OAI.FieldTheory.eq_rootOffset_pow_mul (spin_primitive _) (spin_ne _)
  rw [ready.root, spin_div_pow, normalizedBranchLog, ite_eq_right h, spin_add, spin_log hw,
    spin_log (div_ne_zero (ready.ne arc q) hw), mul_div_cancel₀ _ hw]

end Steering

section

variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}
variable [Fact L.Prime] (b : MarkedCover A s u)

private lemma exists_primitiveRoot_exponents (i : s.f.I) :
    ∃ χ : (MatrixModels.R L (s.band i))ˣ, ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, let m := s.f.n i
      s.f.σ i () k (b.mark m).ζ =
        spin (1 / s.rootsOfUnityOrder L m) ^ (χ : MatrixModels.R L (s.band i)).val := by
  apply Ultrafilter.eventually_exists_iff.mp
  refine .of_forall fun k => ?_
  obtain ⟨j, hj, cop, eq⟩ := (spin_primitive _).isPrimitiveRoot_iff.mp
    ((b.mark (s.f.n i)).ζ_prim.map_of_injective (s.f.σ i () k).injective)
  refine ⟨ZMod.unitOfCoprime j cop, ?_⟩
  change _ = _ ^ (j : ZMod (s.rootsOfUnityOrder L (s.f.n i))).val
  rw [ZMod.val_natCast_of_lt hj, eq]

include b in
private theorem nonempty_simultaneousMarkings : Nonempty (SimultaneousMarking A s u) := by
  choose χ phase using exists_primitiveRoot_exponents b
  choose shift support loc_mark short adapt using b.shifts
  obtain ⟨F, lim⟩ := b.portrait
  let logs (arc) (i) (k) (q) :=
    normalizedBranchLog (usePrincipalLog arc q) ((F.torusCenters i).q arc false false q)
      (A.center (s.f.n i) (s.rootsOfUnityOrder L (s.f.n i)) (b.screen.shot i k) arc q)
  have have_colors (i) : ∃ c : Bool → ThetaLimit n → MatrixModels.R L (s.band i),
      ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, c = fun arc q =>
        rootPhase (b.mark (s.f.n i)) (b.screen.shot i k) arc q (logs arc i k q) :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_, rfl⟩)
  choose colors hc using have_colors
  refine ⟨{
    sprite := F
    mark := b.mark
    screen := b.screen
    charge := b.charge
    logs := logs
    drift := ?_
    χ := χ
    phase := .of_forall phase
    shade := fun arc i => colors i arc
    shade_x := ?_
    arch_mark := ?_
    shift := shift
    shift_support := support
    loc_mark := loc_mark
    short := short
    adapt := adapt
    rootsOfUnityOrder := b.towers.mono fun _ h => h.le
    budget := stage_budget A s
    arch_good := b.arch.mono fun _ hi => hi.mono fun _ hk => hk.good _
    loc_good := fun α => (b.loc α).mono fun _ h =>
      .of_forall fun k arc a => (h k a).good _ arc }⟩
  · filter_upwards [lim, F.exists_regularSplit] with i hi br arc
    refine tendsto_pi_nhds.mpr fun q => tendsto_normalizedBranchLog _ (br.ne _ _ _ _) (fun h => ?_) (hi.1 arc q)
    cases q with
    | x j => rw [show arc = true from h]; exact hi.2 j
    | _ => cases h
  · intro i j
    obtain ⟨k, hk⟩ := (hc i).exists
    rw [hk]
    rfl
  · filter_upwards [b.arch, F.exists_regularSplit] with i hi br
    filter_upwards [hi, hc i] with k hk col arc q
    rw [col]
    exact eq_rootPhase_pow_mul _ (fun _ => rfl) hk arc q (br.ne _ _ _ _)

end

theorem HasSimultaneousMarkings.holds : HasSimultaneousMarkings := by
  intro _ _ p n L _ _ hne D z t tc P B d A s u easy lights
  obtain ⟨b⟩ := exists_specialization (s := s) A hne easy lights
  exact nonempty_simultaneousMarkings b

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

end
end
