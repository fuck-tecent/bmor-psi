import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part039TopPath
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part093Height
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part032Specialization
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part051Amplification
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part079CauchyBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part091MarkingBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part101Comparison
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part109Transport
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part110Loops
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part111Synchronization
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part093TransvectionReturns

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.RootCovers
section

/-!
# Kummer covers with cyclotomic markings

We construct covers of the multiplicative line over `ℚ` containing a prescribed
root of its coordinate and the needed roots of unity. The marking of the sheets
gives formulas for monodromy and comparison across embeddings. The associated
arithmetic operators satisfy height bounds.

The cover construction follows the root covers in `Curves.GM.Cover`; the local
geometry uses the transversality estimates from `Schanuel.Cylinder`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Kummer
open Curves OAI.NumberTheory.Transcendence.Schanuel Meromorphic

def line : Line ℚ := ⟨Polynomial.X, Polynomial.X_ne_zero⟩

structure RootCover (N : ℕ) where
  A : Cover line
  root : A
  root_pow : root ^ N = A.t
  pos : 0 < A.deg
  cheap : A.SplittingBudget A.deg
  bound : A.deg ≤ N^2

/-! ## Building the cover -/

open Module
open scoped TensorProduct

private theorem basic (N : ℕ) [NeZero N] :
    ∃ (A : Cover line) (x : A), x ^ N = A.t ∧ A.deg = N ∧
      ∀ (B : Cover line) (y : B), y ^ N = B.t → ∃ f : A →ₐ[(line.R)] B, f x = y := by
  have unit : IsUnit (N : (line.R)) := by
    rw [← map_natCast (algebraMap ℚ (line.R))]
    exact (NeZero.ne (N : ℚ)).isUnit.map _
  let P : EtRoot (line.R) := ⟨N, NeZero.ne _, line.t, line.d_unit, unit⟩
  refine ⟨.ofRing line P.Alg, P.root, P.root_pow, ?_, fun B y h =>
    ⟨Sol.equivAlgHom (P.lift _ _ h), P.lift_root _ _ h⟩⟩
  change finrank (line.R) P.Alg = P.n
  rw [(AdjoinRoot.powerBasis' P.monic).finrank, AdjoinRoot.powerBasis'_dim,
    EtRoot.poly, Polynomial.natDegree_X_pow_sub_C]

section
variable (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

open Algebra.TensorProduct in
private theorem adjoin (A : Cover line) (hA : 0 < A.deg) :
    ∃ (T : Cover line) (f : A →ₐ[(line.R)] T) (g : K →ₐ[ℚ] T),
      T.deg = A.deg * finrank ℚ K ∧
      ∀ (a : A →ₐ[(line.R)] T) (b : K →ₐ[ℚ] T),
        ∃ σ : T →ₐ[(line.R)] T, (∀ x, σ (f x) = a x) ∧ ∀ y, σ (g y) = b y := by
  let B := A ⊗[ℚ] K
  have : Nontrivial A := finrank_pos_iff.mp hA
  have : Algebra.Etale ℚ K := ⟨.of_isSeparable ..,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have : Module.Finite (line.R) B := Module.Finite.trans A B
  have : Algebra.Etale (line.R) B := Algebra.Etale.comp (line.R) A B
  refine ⟨{carrier := B}, (includeLeft : A →ₐ[(line.R)] B), (includeRight : K →ₐ[ℚ] B),
    ?_, ?_⟩
  · change finrank (line.R) B = finrank (line.R) A * _
    rw [← finrank_mul_finrank (line.R) A B]
    congr 1
    exact finrank_baseChange ..
  · change ∀ (a : A →ₐ[(line.R)] B) (b : K →ₐ[ℚ] B), _
    intro a b
    let h : ∀ x y, Commute (a x) (b y) := fun _ _ => Commute.all ..
    exact ⟨lift a b h, DFunLike.congr_fun (lift_comp_includeLeft a b h),
      DFunLike.congr_fun (lift_comp_includeRight a b h)⟩

private theorem mk [IsGalois ℚ K] (N : ℕ) [NeZero N] (small : finrank ℚ K ≤ N)
    (ζ : K) (hz : IsPrimitiveRoot ζ N) : Nonempty (RootCover N) := by
  classical
  obtain ⟨A,x,hx,d,lift⟩ := basic N
  have hA : 0 < A.deg := d.symm ▸ NeZero.pos N
  obtain ⟨T,f,g,e,ext⟩ := adjoin K A hA
  have pos : 0 < T.deg := e.symm ▸ mul_pos hA finrank_pos
  have rt : (f x) ^ N = T.t := by rw [← map_pow, hx]; exact f.commutes _
  refine ⟨⟨T, f x, rt, pos, ?_, e.trans_le (by rw [d, sq]; gcongr)⟩⟩
  suffices h : T.SplitBy T from h.budget ⟨h,pos.ne'⟩

  have step (i : Fin N) (τ : Gal(K/ℚ)) : ∃ σ : T →ₐ[(line.R)] T,
      σ (f x) = g (ζ ^ i.val) * f x ∧ ∀ y, σ (g y) = g (τ y) := by
    obtain ⟨a,ha⟩ := lift T (g (ζ ^ i.val) * f x) (by
      rw [mul_pow, rt, ← map_pow, pow_right_comm, hz.pow_eq_one, one_pow, map_one, one_mul])
    obtain ⟨σ,h,k⟩ := ext a (g.comp τ.toAlgHom)
    exact ⟨σ, (h x).trans ha, k⟩
  choose σ hs ht using step
  let : Fintype Gal(K/ℚ) := Fintype.ofFinite _
  refine Cover.SplitBy.of_fiber (ι := algebraMap ℚ ℂ) (z := 1) (Function.uncurry σ)
    ?_ (by simp [line]) ?_
  · rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, e, d]
  · rintro p ⟨i,τ⟩ ⟨j,ρ⟩ h
    have inj := (p.val.toRingHom.comp g.toRingHom).injective
    have nonzero : p.val (f x) ≠ 0 := by
      intro k
      have a : (p.val (f x)) ^ N = 1 := by rw [← map_pow, rt]; exact p.property
      rw [k, zero_pow (NeZero.ne _)] at a
      exact zero_ne_one a
    have eq (z : T) : p.val (σ i τ z) = p.val (σ j ρ z) :=
      DFunLike.congr_fun (congrArg Subtype.val h) z
    refine Prod.ext (Fin.ext (hz.pow_inj i.isLt j.isLt (inj ?_))) (AlgEquiv.ext fun y => inj ?_)
    · apply mul_right_cancel₀ nonzero
      simpa only [hs, map_mul] using! eq (f x)
    · simpa only [ht] using! eq (g y)

end

theorem exists_root_cover (N : ℕ) [NeZero N] : Nonempty (RootCover N) := by
  have : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) := by
    exact CyclotomicField.isCyclotomicExtension N ℚ
  have := IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)
  refine mk (CyclotomicField N ℚ) N ?_ _ (IsCyclotomicExtension.zeta_spec N ℚ _)
  rw [IsCyclotomicExtension.finrank _ (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))]
  exact Nat.totient_le N

/-! ## Geometry -/

open Complex Metric

lemma pole_iff (z : ℂ) : z ∈ poles line ↔ z = 0 := by
  rw [poles, Line.mem_poles]
  simp [line]

lemma mem_base (z : ℂ) : z ∈ Base line ↔ z ≠ 0 := by
  rw [Base, U, Set.mem_compl_iff, Finset.mem_coe, pole_iff]

lemma core {x : ℂ} {H : ℝ} (hx : ‖x‖ ≤ H) : Core line H (exp x) := by
  refine ⟨?_, fun z hz => ?_⟩
  · rw [norm_exp, Real.exp_le_exp]
    exact (re_le_norm x).trans hx
  · rw [(pole_iff z).1 hz, dist_zero_right, norm_exp, Real.exp_le_exp]
    exact (abs_le.mp ((abs_re_le_norm x).trans hx)).1

private lemma around {x y : ℂ} (h : dist y x < 1 / 2) :
    segment ℝ (exp x) (exp y) ⊆ Base line := by
  have sub : ball (exp x) ‖exp x‖ ⊆ Base line := by
    intro z hz
    rw [mem_base]
    rintro rfl
    exact (mem_ball.mp hz).ne (dist_zero_left _)
  have pos := norm_pos_iff.mpr (exp_ne_zero x)
  refine Set.Subset.trans ((convex_ball _ _).segment_subset
    (mem_ball_self pos) ?_) sub
  have eq : exp y - exp x = (exp (y - x) - 1) * exp x := by
    rw [sub_mul, ← exp_add, sub_add_cancel, one_mul]
  rw [mem_ball, dist_eq_norm_sub, eq, norm_mul]
  rw [dist_eq_norm_sub] at h
  apply mul_lt_of_lt_one_left pos
  exact (norm_exp_sub_one_le (h.le.trans (by norm_num))).trans_lt (by linarith)

/-! ## Markings

At log x, sheet root r, read the tag h, the Kummer winding mod N:

    exp(τ h / N) = exp(M x / N) / r^M.

Use parameter a (the knot intended to hit x = τ a / M).
The geometric marking blocks by χ⁻¹(h−a). At that knot it
matches the arithmetic marking. See `sync`.
-/

open Equiv

/-- Which permutations to use; e.g. a permutation representation
of Dᵃ T(h). -/
structure Code (N : ℕ) (Z : Type) where
  mark : ℕ → ZMod N → Perm Z
  add (a h j) : mark a (h + j) = mark a h * mark 0 j

/-- Pick an exponent, for roots of unity. -/
def count (ζ w : ℂ) : ℕ :=
  Classical.epsilon fun i => ζ ^ i = w

variable {N : ℕ}

private lemma count_spec [NeZero N] {ζ w : ℂ} (h : IsPrimitiveRoot ζ N) (hw : w ^ N = 1) :
    ζ ^ count ζ w = w := by
  obtain ⟨i,-,e⟩ := h.eq_pow_of_pow_eq_one hw
  exact Classical.epsilon_spec (p := fun j : ℕ => ζ ^ j = w) ⟨i, e⟩

private lemma char_nat [NeZero N] (a : ℕ) :
    (ZMod.stdAddChar) (a : ZMod N) = exp ((tatePeriod) / N) ^ a := by
  have h := ZMod.stdAddChar_coe (N := N) a
  push_cast at h
  rw [h, ← exp_nat_mul, ← mul_div_assoc, mul_comm]
  rfl

/-- Choice of arithmetic M-th root of unity. -/
structure Mooring (M : ℕ) where
  w : ℂ
  ne : w ≠ 0
  root : w ^ M = 1

def knot (M a : ℕ) : ℂ := a * ((tatePeriod) / M)

lemma knot_zero (M) : knot M 0 = 0 := by simp [knot]

variable {M : ℕ}

/-- Embedding hitting the standard M-th root of unity. -/
def Mooring.Hit (m : Mooring M) (σ : Places.Arch) : Prop :=
  σ m.w = exp ((tatePeriod) / M)

def down (x : ℂ) : Base line := ⟨exp x, (mem_base _).mpr (exp_ne_zero _)⟩

namespace RootCover

variable (T : RootCover N) {Z : Type}

def tag (M : ℕ) (x : ℂ) (p : T.A.Pt (algebraMap ℚ ℂ)) : ZMod N :=
  count (exp ((tatePeriod) / N)) (exp (M*x/N) / p T.root ^ M)

def geo (c : Code N Z) (M : ℕ) (χ : (ZMod N)ˣ) (a : ℕ) (x : ℂ) : Point T.A Z :=
  ⟨down x, fun p => c.mark a ((χ⁻¹).val * (T.tag M x p.val - a))⟩

def ground (c : Code N Z) (m : Mooring M) (ζ : ℂ) (a : ℕ) : Point T.A Z :=
  ⟨⟨m.w ^ a, (mem_base _).mpr (pow_ne_zero _ m.ne)⟩,
    fun p => c.mark a (count ζ (p.val T.root ^ M)⁻¹)⟩

variable (c : Code N Z)

lemma geo_z (M χ a x) : (T.geo c M χ a x).z = exp x := rfl

lemma ground_z (m : Mooring M) (ζ a) : (T.ground c m ζ a).z = m.w ^ a := rfl

private lemma power (p : T.A.Pt (algebraMap ℚ ℂ)) : (p T.root)^N = T.A.z p := by
  rw [← map_pow, T.root_pow]
  rfl

variable [NeZero N]

private lemma ne (p : T.A.Pt (algebraMap ℚ ℂ)) : p T.root ≠ 0 := by
  intro h
  exact T.A.z_notMem_poles p ((pole_iff _).mpr (by rw [← T.power, h, zero_pow (NeZero.ne _)]))

private lemma tag_rule (M : ℕ) (x : ℂ) (p : T.A.Pt (algebraMap ℚ ℂ)) (hp : T.A.z p = exp x) :
    (ZMod.stdAddChar) (T.tag M x p) = exp (M*x/N) / p T.root ^ M := by
  rw [tag, char_nat]
  refine count_spec (isPrimitiveRoot_exp N (NeZero.ne _)) ?_
  rw [div_pow, ← exp_nat_mul, pow_right_comm, T.power, hp, ← exp_nat_mul,
    mul_div_cancel₀ _ (NeZero.ne _), div_self (exp_ne_zero _)]

private lemma tag_move (M : ℕ) (x y : ℂ) (h : dist y x < 1/2)
    (p : T.A.Fiber (algebraMap ℚ ℂ) (down x)) :
    T.tag M x p.val =
      T.tag M y (T.A.monodromy (direct (down x) (down y)) p).val := by
  let q (z : ℂ) := T.A.monodromy (direct (down x) (down z)) p
  let winding (z : ℂ) := (ZMod.stdAddChar) (T.tag M z (q z).val)
  apply ZMod.injective_stdAddChar
  rw [show p.val = (q x).val by simp [q]]
  change winding x = winding y
  refine (convex_ball x (1/2)).isPreconnected.constant_of_mapsTo (f := winding)
    (Set.finite_range (ZMod.stdAddChar (N := N))).isDiscrete ?_ (fun z _ => ⟨_, rfl⟩)
    (mem_ball_self (by norm_num)) h
  have cd : Continuous down := continuous_exp.subtype_mk _
  refine ContinuousOn.congr (f := fun z => exp (M*z/N) / (q z).val T.root ^ M)
    ?_ (fun z _ => tag_rule _ _ _ _ (q z).property)
  refine (continuous_exp.comp (by fun_prop)).continuousOn.div
    (((Sol.continuous_apply _).comp_continuousOn ?_).pow _)
    (fun z _ => pow_ne_zero _ (T.ne _))
  intro z hz
  exact ((T.A.continuousAt_monodromy p (y := down z) (around hz)).comp
    cd.continuousAt).continuousWithinAt

theorem geo_move (M χ a x y) (h : dist y x < 1/2) :
    (T.geo c M χ a x).move (exp y) = T.geo c M χ a y := by
  refine (Point.move_coe _ (down y)).trans ?_
  refine Point.ext rfl (fun p q e => ?_)
  let p' := (T.A.monodromy (direct (down x) (down y))).symm p
  have step := T.tag_move M x y h p'
  have eq : T.A.monodromy (direct (down x) (down y)) p' = q :=
    (Equiv.apply_symm_apply _ _).trans (Subtype.ext e)
  rw [eq] at step
  exact congrArg (fun t => c.mark a ((χ⁻¹).val * (t - a))) step

private lemma tag_shift (M : ℕ) (x : ℂ) (k : ℤ) (p : T.A.Pt (algebraMap ℚ ℂ)) (hp : T.A.z p = exp x) :
    T.tag M (x + k * (tatePeriod)) p = M * k + T.tag M x p := by
  apply ZMod.injective_stdAddChar
  have add : T.A.z p = exp (x + k * (tatePeriod)) := by
    rw [hp, exp_add, exp_int_mul, exp_tatePeriod, one_zpow, mul_one]
  have kz : (M : ZMod N) * k = ((M * k : ℤ) : ZMod N) := by push_cast; rfl
  rw [tag_rule _ _ _ _ add, kz, AddChar.map_add_eq_mul, tag_rule _ _ _ _ hp,
    ZMod.stdAddChar_coe, ← mul_div_assoc, ← exp_add]
  push_cast
  congr 2
  unfold tatePeriod
  ring

theorem geo_shift (M χ a x) (k : ℤ) :
    T.geo c M χ a (x + k*(tatePeriod)) = (T.geo c M χ 0 x).shift
      (c.mark a ((χ⁻¹).val * (M*k - a))) := by
  refine Point.ext (by simp [geo_z, exp_add, exp_int_mul]) (fun p q e => ?_)
  dsimp only [geo, Point.shift]
  rw [e, tag_shift _ _ _ _ _ q.property, ← c.add]
  push_cast
  congr 1
  ring

/-- Comparing arithmetic and analytic markings. -/
theorem sync [NeZero M] (m : Mooring M) (σ : Places.Arch) (hm : m.Hit σ)
    (χ : (ZMod N)ˣ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ N)
    (hχ : σ ζ = exp ((tatePeriod) / N) ^ χ.val.val) (a : ℕ) :
    Vertex.Mirror σ 1 1 ⟨T.ground c m ζ a, 0⟩
      ⟨T.geo c M χ a (knot M a), 0⟩ := by
  have center : σ (m.w ^ a) = exp (knot M a) := by
    rw [map_pow, knot, exp_nat_mul, hm]
  refine ⟨center, map_zero σ, fun p q h => ?_⟩
  dsimp only [ground, geo]
  rw [one_mul, mul_one]
  congr 1
  let i := count ζ (p.val T.root ^ M)⁻¹
  have hp : ζ ^ i = (p.val T.root ^ M)⁻¹ :=
    count_spec hz (by
      rw [inv_pow, pow_right_comm, T.power, show T.A.z p.val = m.w ^ a from p.property,
        pow_right_comm, m.root, one_pow, inv_one])
  change (i : ZMod N) = _
  suffices T.tag M (knot M a) q.val = a + i * χ.val by
    rw [this, add_sub_cancel_left, mul_left_comm, Units.inv_mul, mul_one]

  apply ZMod.injective_stdAddChar
  have std : (ZMod.stdAddChar) χ.val = σ ζ := by rw [hχ, ← char_nat (N := N), ZMod.natCast_zmod_val]
  rw [tag_rule _ _ _ _ q.property, AddChar.map_add_eq_mul, char_nat, ← exp_nat_mul,
    ← nsmul_eq_mul i, AddChar.map_nsmul_eq_pow, std, ← map_pow σ, hp, map_inv₀, map_pow, h]
  have : (M : ℂ) * knot M a / N = a * ((tatePeriod) / N) := by
    rw [knot, mul_left_comm, mul_div_cancel₀ _ (NeZero.ne _), mul_div_assoc]
  rw [this, div_eq_mul_inv]

end RootCover

/-! ## Travel -/

open Places Filter
open scoped Topology

lemma moor (M : ℕ) [NeZero M] (u : Ultrafilter Arch) :
    ∃ m : Mooring M, ∀ᶠ σ in u, m.Hit σ := by
  let s := Polynomial.nthRootsFinset M (1 : ℂ)
  have h : ∀ᶠ σ : Arch in u, ∃ w ∈ (s : Set ℂ), σ w = exp (tatePeriod / M) := by
    refine .of_forall fun σ => ⟨σ.symm _, (Polynomial.mem_nthRootsFinset
      (NeZero.pos M) 1).mpr ?_, σ.apply_symm_apply _⟩
    rw [← map_pow, ← exp_nat_mul, mul_div_cancel₀ _ (NeZero.ne _), exp_tatePeriod, map_one]
  obtain ⟨w,hw,e⟩ := (Ultrafilter.eventually_exists_mem_iff s.finite_toSet).mp h
  refine ⟨⟨w, ?_, (Polynomial.mem_nthRootsFinset (NeZero.pos M) 1).mp hw⟩, e⟩
  obtain ⟨σ,h⟩ := e.exists
  intro k
  rw [k, map_zero] at h
  exact exp_ne_zero _ h.symm

/-- Sufficiently large fixed M. -/
structure Fine (M : ℕ) : Prop where
  norm : ‖knot M 1‖ < 1 / 2
  short : dist (exp (knot M 1)) 1 ≤ Real.exp (-1000)

lemma fine : ∃ M, NeZero M ∧ Fine M := by
  have h : Tendsto (fun M => knot M 1) atTop (𝓝 0) := by
    simpa [knot] using tendsto_const_div_atTop_nhds_zero_nat tatePeriod
  refine Eventually.exists (f := atTop) ?_
  have e := h.cexp
  rw [exp_zero] at e
  filter_upwards [eventually_gt_atTop 0,
    h.norm.eventually (gt_mem_nhds (b := ‖(0 : ℂ)‖) (a := 1/2) (by norm_num)),
    Metric.tendsto_nhds.mp e _ (Real.exp_pos (-1000))]
    with M p q r using ⟨⟨p.ne'⟩, q, r.le⟩

namespace RootCover
variable (T : RootCover N) {Z : Type} (c : Code N Z)

/-- Endpoints of the analytically marked travel. -/
abbrev port (M : ℕ) (χ : (ZMod N)ˣ) (a : ℕ) := T.geo c M χ a (knot M a)

variable [DecidableEq Z]

/-- Exact analytic travel. -/
abbrev travel (M : ℕ) (χ : (ZMod N)ˣ) (D : ℕ) :=
  exactTransport (T.port c M χ 0) (T.port c M χ 1) D

/-- Arithmetic implementation. -/
def rail (m : Mooring M) (ζ : ℂ) (D : ℕ) :=
  trip ⟨T.ground c m ζ 0, 0⟩ ⟨T.ground c m ζ 1, 0⟩ D 0

private lemma eval_zero (P Q : Vertex T.A Z) (D) (z : ℂ) :
    (trip P Q D 0).map (Polynomial.eval z) = exactTransport P.toPoint Q.toPoint D := by
  ext i j
  simp [trip, PowerSeries.trunc_apply, Vertex.atZ]

lemma run [Fintype Z] [NeZero M] [NeZero N] (kit : HeightEstimates.{0}) (σ : Arch)
    {m : Mooring M} (hit : m.Hit σ)
    (χ : (ZMod N)ˣ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ N)
    (hχ : σ ζ = exp (tatePeriod / N) ^ χ.val.val) (D : ℕ) (z : ℂ) :
    MatrixHeight.run σ z (T.rail c m ζ D) = T.travel c M χ D := by
  let P a : Vertex T.A Z := ⟨T.port c M χ a, 0⟩
  have h := T.sync c m σ hit χ ζ hz hχ
  change _ = exactTransport (P 0).toPoint (P 1).toPoint _
  have map : (T.rail c m ζ D).map (Polynomial.map σ.toAlgHom.toRingHom) =
      trip (P 0) (P 1) D 0 := kit.mirror T.pos (h 0) (h 1) D 0
  rw [← T.eval_zero _ _ _ z, ← map]
  ext
  exact Polynomial.eval₂_eq_eval_map _

end RootCover

lemma ticket (kit : HeightEstimates.{0}) [NeZero M] (m : Mooring M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N} (T : RootCover N), ∃ B : ℝ, 0 ≤ B ∧
      ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (c : Code N Z) ζ (μ : Law) (D : ℕ),
      MatrixHeight.MeanPolyBound μ 0 ((B + C*D) * (1 + Real.log T.A.deg)) (T.rail c m ζ D) := by
  obtain ⟨C,hC,h⟩ := kit.height line
  refine ⟨C,hC,fun {N} T => ?_⟩
  obtain ⟨B,hB,h⟩ := h T.A T.pos
  refine ⟨B,hB,fun {Z} _ _ c ζ μ D => ?_⟩
  have hm : μ.h m.w = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (NeZero.ne (M : ℝ))
    rw [← μ.h_pow, m.root, μ.h_one]
  let P a : Vertex T.A Z := ⟨T.ground c m ζ a, 0⟩
  have hz a : μ.h (P a).z ≤ 0 := by simp [P, RootCover.ground_z, hm]
  simpa only [Nat.cast_zero, add_zero] using!
    h _ T.cheap μ 0 Z (P 0) (P 1) (hz _) μ.h_zero.le (hz _) μ.h_zero.le D 0

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Kummer

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.RaisingOperatorsProof
section

/-!
# Construction of grade-raising operators

Kummer covers realize marking changes by monodromy. The height and leakage bounds
control the resulting arithmetic operators. Block dilation extends the operators to
involutions while controlling their displacement on recorded states.

The estimates use meromorphic transport, the sampling results in `Schanuel.PathProfiles`,
and the displacement bounds in `Schanuel.PathCalibration`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison

open OAI.NumberTheory.Transcendence.Schanuel Filter
open Leakage PathTransport OAI.NumberTheory.Transcendence.Schanuel.Calibration
open scoped Topology Kronecker Matrix.Norms.L2Operator

namespace Raising

/-! ## Cost of a Kummer trip -/

open Kummer

section
variable {p : Plan} {D : ℕ → ℕ → ℕ+} {η : ℝ}

lemma countD (w : Waist p) (modes : ∀ n, Modes p n η (D n)) :
    p.Bounded (fun n b => p.t n b * w.S n * (D n b : ℝ)) := by
  refine ⟨η + 1, ?_⟩
  filter_upwards [(H_ratio_grows p).eventually (eventually_ge_atTop 1)] with n hn
  filter_upwards [(modes n).eventually (ge_mem_nhds (lt_add_one η))] with b hb
  rw [mul_right_comm]
  apply le_trans _ hb
  have := p.t_pos n b
  gcongr
  exact (w.S_lt n).le.trans ((one_le_div (p.K_pos n)).mp hn)

lemma afford (kit : Meromorphic.HeightEstimates.{0})
    (w : Waist p) (X : Rack)
    (modes : ∀ n, Modes p n η (D n))
    {M : ℕ} [NeZero M] (m : Mooring M)
    {N : ℕ → ℕ} (T : ∀ n, RootCover (N n))
    (fits : ∀ᶠ n in p.U, Real.log (T n).A.deg ≤ p.h n)
    (c : ∀ n b, Code (N n) (X n b)) (ζ : ℕ → ℂ) :
    Affordable w ((modeRack D).prod X)
      (fun n b => (T n).rail (c n b) m (ζ n) (D n b)) := by
  obtain ⟨C,hC,h⟩ := ticket kit m
  choose B hB pay using fun n => h (T n)
  have cpos := zero_le_one.trans hC
  refine ⟨fun _ _ => 0, fun n b => (B n + C * D n b) * p.h n ^ 2, ?_, ?_, ?_⟩
  · simpa using Plan.Bounded.const (p := p) 0
  · simp only [add_mul, mul_assoc C]
    exact (Plan.Cheap.constCloud _).add
      ((cheap_height_sq w (countD w modes)).const_mul cpos)
  · filter_upwards [fits, p.h_grows.eventually (eventually_ge_atTop 3)] with n log high
    have := hB n
    exact Eventually.of_forall fun b => (pay n _ _ _ _).mono le_rfl
      (mul_le_mul_of_nonneg_left (by nlinarith only [high, log]) (by positivity))

end

/-! ## Short trip traces a marking change -/

open Presentation PathCalibration

lemma traces {ι : Type} {w : ThermalScale ι} {V : ThermalReg w}
    (sheetTransport : Meromorphic.TransportEstimates.{0}) {M N : ℕ} [NeZero N]
    (T : RootCover N) (c : ∀ i, Code N (V i)) (χ : (ZMod N)ˣ)
    (fine : Fine M)
    {η h : ℝ} {D : ι → ℕ} (tune : Tuned w D η h) :
    ExpClose w (fun i => T.travel (c i) M χ (D i))
      (fun i => 1 ⊗ₖ ((c i).mark 1 (-χ⁻¹.val)).pmat ℂ) := by
  let e i := (c i).mark 1 (-χ⁻¹.val)
  let x i := T.port (c i) M χ 0
  let y i := T.geo (c i) M χ 0 (knot M 1)
  have hop : ExpClose w (fun i => Meromorphic.exactTransport (x i) (y i) (D i)) (fun _ => 1) := by
    have neg : -1 * η / h < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg_one_lt_zero tune.1) tune.2.1
    refine ExpClose.of_error neg (bound_one w)
      (tune.short_bound sheetTransport T.pos le_rfl
        (.of_forall fun i => core (by simp [knot_zero]))
        (.of_forall fun i => ?_)
        (.of_forall fun i => T.geo_move _ _ _ _ _ _ ?_))
    · simpa only [x, y, RootCover.port, RootCover.geo_z, knot_zero, Complex.exp_zero, mul_one]
        using fine.short
    · simpa only [knot_zero, dist_zero_right] using fine.norm
  refine ((ExpClose.refl (bound_mode_pmat w _ e)).mul hop).congr
    (.of_forall fun i => ?_) (.of_forall fun i => mul_one _)
  have shift : T.port (c i) M χ 1 = (y i).shift (e i) := by
    simpa using T.geo_shift (c i) M χ 1 (knot M 1) 0
  rw [RootCover.travel, shift, ← (T.port (c i) M χ 0).shift_one,
    Meromorphic.exactTransport_shift, Equiv.reindex_pmat, Equiv.pmat_prodCongr, Equiv.pmat_refl]
  rw [show (Equiv.prodCongr (.refl (Fin (D i))) (1 : Equiv.Perm (V i))).symm = 1 from rfl,
    Equiv.pmat_one, mul_one]

/-! ## Displacement after block dilation

If a cheap implementation traces an involution and has low leakage,
its block dilation gives an involution with small displacement.
-/

open Circuit CAT
variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {job : OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationProblem p} {s : MeasurementStage job}

lemma tracesWithSmallDisplacement_of_leakage [ShearLaws] (b : MeasurementData s) (X M : Rack)
    (y : b.Strip X) (ε : ℝ) {r : ℝ} (small : 3*r ≤ ε)
    (e : ∀ i n, Equiv.Perm (X (s.f.n i) n)) (invol : ∀ i n, e i n * e i n = 1)
    {A : Raw (M.prod X)} (cheap : Affordable s.w (M.prod X) A)
    (a : ∀ i, PostMat ((M.prod X).post job.plan (s.f.n i)))
    (bind : ∀ᶠ i in s.f.V, ∀ᶠ n in cloud, ∀ z,
      MatrixHeight.run (s.f.σ i () n) z (A (s.f.n i) n) = a i n)
    (tr : ∀ i, ExpClose (job.plan.sky (s.f.n i)) (a i) (fun n => 1 ⊗ₖ (e i n).pmat ℂ))
    (leak : ∀ᶠ i in s.f.V, ∀ᶠ n in hyperfilter ℕ,
      let x := (Wiring.pack ((b.engine i).cold (M.post job.plan (s.f.n i))) ((y i).rep n))
      (b.engine i).pal.leak x x (a i) ≤ r) :
    TracesWithSmallDisplacement b X (doubles M) y ε e := by
  choose g mat disp using fun i =>
    exists_blockDilation (b.engine i).pal (M := M.post job.plan (s.f.n i))
      (A := X.post job.plan (s.f.n i)) (tr i).left.moderate
  refine ⟨g, ⟨_, cheap.usable_blockDilation, ?_⟩, ?_⟩
  · filter_upwards [bind] with i h _ θ
    filter_upwards [h] with n h
    refine (mat i n).trans ?_
    rw [← h (Phase.z (s.w.S (s.f.n i)) (θ n))]
    exact (OAI.Analysis.BlockShear.blockDilation_map ..).symm
  · filter_upwards [leak] with i h
    constructor
    · have hc := StateLimit.lim_pure (b.engine i)
        ((b.engine i).cold ((doubles M).post job.plan (s.f.n i)))
      have lim := hc.pack (y i).lim_rep
      exact le_of_tendsto ((lim.run (g i)).dist lim)
        (h.mono fun _ k => (disp i _).trans
          ((mul_le_mul_of_nonneg_left k (by norm_num)).trans small))
    · exact ((tr i).blockDilation_close (.of_forall (invol i))).1.congr
        (.of_forall fun n => (mat i n).symm) (.of_forall fun _ => rfl)

/-! ## Asymptotic disk height bounds -/

open MovingFlags

abbrev haze (s : MeasurementStage job) (i : s.f.I) := H job.plan (s.f.n i)

lemma high (s : MeasurementStage job) (c : ℝ) : ∀ᶠ i in s.f.V, c ≤ haze s i :=
  ((H_grows job.plan).comp s.f.tendsto).eventually (eventually_ge_atTop c)

lemma fades (c : ℂ) {x : s.f.I → ℂ}
    (h : ∀ᶠ i in s.f.V, ‖x i‖ ≤ Real.exp (-haze s i)) :
    s.K.Tiny (seqGerm s.f.V (fun i => c * x i)) := by
  refine (s.K.sub_const c).toMild.mul_tiny ((s.K.tiny_seqGerm x).mpr (fun t _ => ?_))
  filter_upwards [h,
    ((H_ratio_grows job.plan).comp s.f.tendsto).eventually (eventually_ge_atTop t)]
    with i hi r
  exact hi.trans (Real.exp_le_exp.mpr <| by
    rw [neg_mul]; exact neg_le_neg ((le_div_iff₀ (job.plan.K_pos _)).mp r))

lemma low (s : MeasurementStage job) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in s.f.V, c * haze s i ≤ ε * (s.K.height i * Real.log (s.K.height i)) := by
  filter_upwards [(Real.tendsto_sqrt_atTop.comp s.K.log.grows).eventually
    (eventually_ge_atTop (c/ε))] with i hi
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀' hε).mp hi)
    (H_pos job.plan (s.f.n i)).le).trans_eq ?_
  dsimp only [Function.comp_apply, LogScale.log, H]
  rw [mul_assoc, mul_left_comm (Real.sqrt _), Real.mul_self_sqrt (job.plan.log_K_pos _).le]

/-! ## Kummer covers with transvection matrices -/

open Matrix MatrixModels Transvection
open scoped Alphabet

variable {d L : ℕ} (j : Fin d)

abbrev order (s : MeasurementStage job) (L n : ℕ) := L ^ MatrixModels.depth L (s.bits n)

abbrev register (s : MeasurementStage job) (d : ℕ) (i : s.f.I) :=
  (s.words (Fin (d+1))).post job.plan (s.f.n i)

variable (d) in
def send (s : MeasurementStage job) (n b : ℕ) :
    Equiv.Perm (s.wordsBase (Fin (d+1)) n) →* Equiv.Perm (s.words (Fin (d+1)) n b) where
  toFun := Equiv.arrowCongr (.refl (OAI.NumberTheory.Transcendence.Schanuel.Calibration.Site b))
  map_one' := rfl
  map_mul' _ _ := rfl

variable (L) in
def code (s : MeasurementStage job) (n b : ℕ) :
    Code (order s L n) (s.words (Fin (d+1)) n b) where
  mark a h := send d s n b (fly (signedTransvection j a h))
  add a h k := by rw [signedTransvection_add, map_mul, map_mul]

variable (q : CyclotomicMarking s L)
variable (T : ∀ n, RootCover (order s L n))

def endpointFamily (M a : ℕ) (i : s.f.I) :
    EndpointFamily (T (s.f.n i)).A (register s d i) :=
  fun b => (T _).port (code L j s _ b) M (q.χ i) a

lemma nearMarking (M a : ℕ) (i : s.f.I) :
    NearMarking (haze s i) ((Complex.exp) (knot M a)) (endpointFamily j q T M a i) :=
  nearMarking_of_tendsto _ tendsto_const_nhds

/-! ## Return voyage -/

open Cylinder

variable {M a : ℕ} {C ω : ℝ}

abbrev Return (s : MeasurementStage job) (C ω : ℝ) (M a : ℕ) (i : s.f.I) (z : ℂ) :=
  Turn.Disk C ω (haze s i) (knot M 0) (knot M a) z

/-- Data for a thermal test on a return. -/
structure Note (s : MeasurementStage job) (d : ℕ) (i : s.f.I) where
  f : ℂ → ℂ
  turn : Circle → ℤ
  mask : Mask (register s d i)

instance (i : s.f.I) : Nonempty (Note s d i) :=
  ⟨⟨0,0,∅,1,by simp,by simp⟩⟩

variable {i : s.f.I} {z : ℂ}

def note (u : Return s C ω M a i z) : Note s d i where
  f := u.f
  turn := u.turn
  mask := {
    good := u.good
    perm w b := send d s _ b (move j q a i (M * u.turn w - a))
    locally_eq w h := (u.locally_eq w h).mono fun _ k => ⟨k.1, by rw [k.2]⟩
    finite := (Set.finite_range (fun e b => send d s (s.f.n i) b e)).subset
      fun _ ⟨_,_,he⟩ => ⟨_,he⟩
  }

variable [Fact L.Prime]

lemma voyage (u : Return s C ω M a i z) (high : 4 ≤ haze s i) :
    MarkedDisk (haze s i) ((Complex.exp) (knot M 0)) (endpointFamily j q T M 0 i) (endpointFamily j q T M a i)
      z (note j q u).mask (fun w => (Complex.exp) (u.f w)) := by
  refine ⟨fun w h => (u.analytic w h).cexp, u.center, fun w _ => (down _).property,
    u.away, u.close, .of_forall fun b => ?_⟩
  refine ⟨fun w => (T _).geo (code L j s _ b) M (q.χ i) a (u.f w),
    fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro w h
    filter_upwards [Metric.tendsto_nhds.mp (u.analytic w h).continuousAt _
      (by norm_num : (0:ℝ) < 1/2)] with w' h'
    exact ((T _).geo_move _ _ _ _ _ _ h').symm
  · exact ((T _).geo_move _ _ _ _ _ _ (u.start.trans_lt (Turn.small high))).symm
  · intro w h
    have near := (u.hit w h).trans_lt (Turn.small high)
    rw [← RootCover.geo_move _ _ _ _ _ _ _ near, RootCover.geo_shift, Meromorphic.Point.shift_move]
    dsimp only [note, move]
    push_cast
    rfl

/-! ## Thermal test from a note -/

open Metric

def OnKey (C ω : ℝ) (M a : ℕ) (i : s.f.I) (x : Note s d i) : Prop :=
  ∃ z, ∃ u : Return s C ω M a i z, x = note j q u

def slope (M a : ℕ) : ℂ := (-1)^a * M / tatePeriod

omit [StateSpace.Facts] in
lemma error [NeZero M] (a : ℕ) (w : ℂ) (n : ℤ) :
    (-1)^a * ((↑M * n - a : ℤ) : ℂ) - slope M a * (w - knot M a) =
      slope M a * (knot M 0 + n * tatePeriod - w) := by
  rw [knot_zero, knot, slope]
  push_cast
  have h := NeZero.ne (M : ℂ)
  field_simp
  ring

variable [HasMatrixPermutationModels] [Recenter.Laws]
variable {m : ℕ}

lemma dialog (b : MeasurementData s) [NeZero M] (bound : m+d ≤ s.N)
    (x : ∀ i, Note s d i) (hx : ∀ᶠ i in s.f.V, OnKey j q C ω M a i (x i)) :
    b.ReturnTest (s.wordsBase (Fin (d+1))) 1 (Transvection.gradedTateProfile d q m) (Transvection.gradedTateProfile d q m)
      (fun i => (x i).mask) ω := by
  let β := slope M a
  refine Transvection.returnTest_of_analytic j q b m a bound (fun i w => β * ((x i).f w - knot M a))
    ?_ ?_ (fades _ ?_) _ _ ?_ ?_
  · filter_upwards [hx] with i hi
    obtain ⟨z,u,e⟩ := hi
    rw [e]
    exact analyticOnNhd_const.mul (u.analytic.sub analyticOnNhd_const)
  · intro ε h
    filter_upwards [hx, high s ‖knot M a‖, low s (‖β‖ * (C+1)) h] with i hi k lo w hw
    obtain ⟨z,u,e⟩ := hi
    refine le_trans ?_ lo
    rw [e, norm_mul, mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le ..).trans (add_le_add (u.bound w hw) k)) (norm_nonneg _)
  · filter_upwards [hx] with i hi
    obtain ⟨z,u,e⟩ := hi
    rw [e, ← dist_eq_norm_sub]
    exact u.start
  · filter_upwards [hx] with i hi
    obtain ⟨z,u,e⟩ := hi
    rw [e]
    exact u.small_bad
  · intro w hw
    refine ⟨fun i => M * (x i).turn (w i) - a, ?_, ?_⟩
    · simp only [β, error]
      apply fades
      filter_upwards [hx, hw] with i hi good
      obtain ⟨z,u,e⟩ := hi
      rw [e] at good
      rw [e, ← dist_eq_norm_sub, dist_comm]
      exact u.hit _ good
    · filter_upwards [hx] with i hi
      obtain ⟨z,u,e⟩ := hi
      rw [e]
      rfl

/-! ## Leakage -/

variable [NeZero M] {b : MeasurementData s}

lemma ports {η t r B ζ : ℝ} (cyl : DiskReturn.CylinderReturns)
    (bound : m+d ≤ s.N)
    {y} (tape : b.Records (s.wordsBase (Fin (d+1))) (Transvection.gradedTateProfile d q m) y)
    (screen : b.Screen (s.wordsBase (Fin (d+1))) 1 η t r B ζ ω) :
    ∀ᶠ i in s.f.V, Ports (haze s i) ((Complex.exp) (knot M 0)) ((Complex.exp) (knot M 1))
      (endpointFamily j q T M 0 i) (endpointFamily j q T M 1 i)
      (fun _ mask => mask.LiftSuccess (y i) (y i) B (ω/2) ω) := by
  obtain ⟨C,-,go⟩ := Turn.disks cyl ω screen.quotas.omega_pos
  have test (a : ℕ) : ∀ᶠ i in s.f.V, ∀ x, OnKey j q C ω M a i x →
      x.mask.LiftSuccess (y i) (y i) B (ω/2) ω :=
    MeasurementData.uniform_map fun x hx => screen.liftSuccess tape tape (dialog j q b bound x hx)
  filter_upwards [test 0, test 1, high s 4, high s (2*‖knot M 1‖)] with i src tgt hi k
  have k1 : ‖knot M 1‖ ≤ haze s i / 2 := by linarith
  have k0 : ‖knot M 0‖ ≤ haze s i / 2 := by rw [knot_zero, norm_zero]; linarith
  refine ⟨hi, core (by linarith), core (by linarith), nearMarking .., nearMarking .., ?_, ?_⟩
  · intro z near far
    obtain ⟨u⟩ := go _ hi _ _ z k0 k0 near far
    exact ⟨_,_, src _ ⟨z,u,rfl⟩, voyage j q T u hi⟩
  · intro z near far
    obtain ⟨u⟩ := go _ hi _ _ z k0 k1 near far
    exact ⟨_,_, tgt _ ⟨z,u,rfl⟩, voyage j q T u hi⟩

variable {η : ℝ} [ShearLaws] [CauchyBound]

def ride (M : ℕ) (D : ℕ → ℕ → ℕ+) (i : s.f.I) :
    PostMat (((modeRack D).prod (s.words (Fin (d+1)))).post job.plan (s.f.n i)) :=
  fun n => (T _).travel (code L j s _ n) M (q.χ i) (D (s.f.n i) n)

lemma leak (diskCalibration : DiskCalibration) (cyl : DiskReturn.CylinderReturns)
    {D : ℕ → ℕ → ℕ+} (modes : ∀ n, Modes job.plan n η (D n)) (hη : 0 < η)
    (bound : m+d ≤ s.N)
    {y} (tape : b.Records (s.wordsBase (Fin (d+1))) (Transvection.gradedTateProfile d q m) y) :
    ∀ᶠ i in s.f.V, ∀ᶠ n in hyperfilter ℕ,
      let x := (Wiring.pack ((b.engine i).cold ((modeRack D).post job.plan (s.f.n i))) ((y i).rep n))
      (b.engine i).pal.leak x x (ride j q T M D i) ≤ 10^6 * (η/2) := by
  obtain ⟨t,r,B,ζ,ω,screen⟩ :=
    b.screening (s.wordsBase (Fin (d+1))) (s.bus_bdd (Fin (d+1))) 1 _ (half_pos hη)
  filter_upwards [ports j q T (M := M) cyl bound tape screen, screen.short tape,
    screen.deep tape] with i port sh dp
  exact PathProfiles.cold_gate diskCalibration (b.engine i).tailed (T _).pos
    ((modes (s.f.n i)).tuned hη) screen.quotas sh dp
    (by simpa only [ite_self] using port)
    port.nearX.drift port.nearY.drift (y i).lim_rep (y i).lim_rep

/-! ## Putting together -/

set_option maxHeartbeats 720000 in
theorem hasGradeRaisingOperators (diskCalibration : DiskCalibration) (cyl : DiskReturn.CylinderReturns)
    (sheetTransport : Meromorphic.TransportEstimates.{0}) (kit : Meromorphic.HeightEstimates.{0})
    {y} (tape : b.Records (s.wordsBase (Fin (d+1))) (Transvection.gradedTateProfile d q m) y)
    (bound : m+d ≤ s.N) :
    HasGradeRaisingOperators b L d y := by

  let T n := Classical.choice (exists_root_cover (order s L n))
  have fits : ∀ᶠ n in job.plan.U, Real.log (T n).A.deg ≤ job.plan.h n := by
    filter_upwards [(Specialization.fitsBand job.plan s.R).log 2] with n h
    exact h _ ((T n).bound.trans (Nat.pow_le_pow_left (pow_depth_le L _) 2))
  -- arithmetic endpoint
  obtain ⟨M,nz,hM⟩ := fine
  obtain ⟨endPt,hits⟩ := moor M (s.f.V.bind fun i => cloud.map (s.f.σ i ()))
  change ∀ᶠ i in s.f.V, ∀ᶠ n in cloud, endPt.Hit (s.f.σ i () n) at hits
  -- modes
  intro ε hε
  let η := ε / (2 * 10^6)
  have hη : 0 < η := by unfold η; positivity
  have small : 3 * (10^6 * (η/2)) ≤ ε := by unfold η; linarith
  choose D modes using fun n => exists_modes job.plan n hη
  refine ⟨mode2Rack D, sized_mode2Rack (.of_forall modes), fun j => ?_⟩
  -- Grade-raising involution
  refine ⟨fun i => signedTransvection j 1 (-(q.χ i)⁻¹.val), fun i => signedTransvection_one_mul_self ..,
    fun i v h => hasLeadingUnitAt_signedTransvection j h _ (Units.isUnit _).neg, ?_⟩
  -- Control displacement after block dilation
  refine tracesWithSmallDisplacement_of_leakage b _ (modeRack D) y ε small
    (fun i n => send d s _ n (fly (signedTransvection j 1 (-(q.χ i)⁻¹.val)))) ?_
    (afford kit s.w _ modes endPt T fits (code L j s) q.ζ)
    (ride j q T M D) ?_ ?_
    (leak j q T diskCalibration cyl modes hη bound tape)
  · intro i n
    rw [← map_mul, ← map_mul, signedTransvection_one_mul_self, map_one, map_one]
  · filter_upwards [hits, q.agree] with i h k
    filter_upwards [h,k] with n hm hχ z
    exact (T _).run _ kit _ hm _ _ (q.primitive _) hχ _ z
  · intro i
    exact traces (V := register s d i) sheetTransport (T _) (code L j s _) (q.χ i) hM
      ((modes (s.f.n i)).tuned hη)

end Raising

theorem RaisingOperators.of_kummerCovers [MatrixModels.HasMatrixPermutationModels] [ShearLaws] [CauchyBound]
    (diskCalibration : DiskCalibration) (cyl : DiskReturn.CylinderReturns)
    (sheetTransport : Meromorphic.TransportEstimates.{0}) (kit : Meromorphic.HeightEstimates.{0}) : RaisingOperators := by
  constructor
  intro p _ _ job s _ b L _ q m d bound y tape
  exact Raising.hasGradeRaisingOperators q diskCalibration cyl sheetTransport kit tape bound

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison

end
end
