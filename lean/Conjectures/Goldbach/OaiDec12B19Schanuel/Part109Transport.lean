import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part000Puiseux
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part040Analytic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part060Orbit
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part090JetHeight
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part106Tracing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part032Specialization
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part051Amplification
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part079CauchyBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part091MarkingBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part097RecordBounds
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part098Horizontal
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part101Comparison

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.HeightClosure
section

/-!
# Clearing height budgets by closure properties

Functions of a place and of parameters (samples) are managed
if bounded with expense of mean O(1+height(center)) uniformly;
place-expense can depend only on the center (zone) and the place.
Managed quantities form an integrally closed-in-ambient-ring
subalgebra in the sense of the `roots` lemma below. At full samples
(center and place, no restrictions), complex-valued functions of the
center alone can furthermore be inverted, by product formula.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build
open Places Real Polynomial

structure Fund (b : ℂ → Place → ℝ) : Prop where
  nonneg (t v) : 0 ≤ b t v
  light (t) : Light (b t)
  bound : ∃ C, 0 ≤ C ∧ ∀ (t) (μ : Law), μ.mean (b t) ≤ C * (1 + μ.h t)

variable {b c : ℂ → Place → ℝ}

lemma Fund.a : Fund (fun _ v => v.a) where
  nonneg _ := Place.a_nonneg
  light _ := .a
  bound := ⟨1, zero_le_one, fun t μ => by simpa using μ.h_nonneg t⟩

lemma Fund.add (hb : Fund b) (hc : Fund c) : Fund (fun t v => b t v + c t v) where
  nonneg t v := add_nonneg (hb.nonneg t v) (hc.nonneg t v)
  light t := (hb.light t).add (hc.light t)
  bound := by
    obtain ⟨B,hB,h⟩ := hb.bound; obtain ⟨C,hC,k⟩ := hc.bound
    refine ⟨B+C, add_nonneg hB hC, fun t μ => ?_⟩
    rw [mean_add, add_mul]
    exact add_le_add (h ..) (k ..)

variable {S T : Type*}

def BoundBy (s : S → ℂ × Place) (b : ℂ → Place → ℝ) (x : S → ℂ) : Prop :=
  ∀ i, (s i).2.abv (x i) ≤ exp (b (s i).1 (s i).2)

def Managed (s : S → ℂ × Place) (x : S → ℂ) : Prop :=
  ∃ b, Fund b ∧ BoundBy s b x

variable {s : S → ℂ × Place} {x y : S → ℂ}

lemma BoundBy.mono (h : BoundBy s b x) (le : ∀ t v, b t v ≤ c t v) : BoundBy s c x :=
  fun i => (h i).trans (exp_le_exp.mpr (le ..))

namespace Managed

lemma comp (h : Managed s x) (g : T → S) : Managed (fun i => s (g i)) (fun i => x (g i)) := by
  obtain ⟨_,hb,b⟩ := h; exact ⟨_,hb,fun i => b _⟩

lemma small (h : ∀ i, (s i).2.abv (x i) ≤ 1) : Managed s x :=
  ⟨_,.a,fun i => (h i).trans (one_le_exp_iff.mpr (Place.a_nonneg _))⟩

lemma zero : Managed s (fun _ => 0) := small (by simp)
lemma one : Managed s (fun _ => 1) := small (by simp)

lemma neg (h : Managed s x) : Managed s (fun i => -x i) := by
  obtain ⟨_,hb,b⟩ := h; exact ⟨_,hb,fun i => by simpa using b i⟩

lemma mul (h : Managed s x) (k : Managed s y) : Managed s (fun i => x i * y i) := by
  obtain ⟨_,hb,b⟩ := h; obtain ⟨_,hc,c⟩ := k
  exact ⟨_,hb.add hc,fun i => Place.mul_le _ (b i) (c i)⟩

lemma add (h : Managed s x) (k : Managed s y) : Managed s (fun i => x i + y i) := by
  obtain ⟨b,hb,h⟩ := h; obtain ⟨c,hc,k⟩ := k
  refine ⟨_, Fund.a.add (hb.add hc), fun i => ?_⟩
  let both t v := b t v + c t v
  have b' : BoundBy s both x := h.mono fun t v => le_add_of_nonneg_right (hc.nonneg t v)
  have c' : BoundBy s both y := k.mono fun t v => le_add_of_nonneg_left (hb.nonneg t v)
  refine (Place.add_le _ (b' i) (c' i)).trans (exp_le_exp.mpr (add_le_add ?_ le_rfl))
  exact mul_le_of_le_one_right (Place.a_nonneg _)
    (by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])

def ring (s : S → ℂ × Place) : Subring (S → ℂ) := {
  carrier := {x | Managed s x}
  , add_mem' := add
  mul_mem' := mul
  neg_mem' := neg
  zero_mem' := zero
  one_mem' := one }

lemma pow (h : Managed s x) (n : ℕ) : Managed s (fun i => x i ^ n) :=
  (ring s).pow_mem (x := x) h n

lemma sub (h : Managed s x) (k : Managed s y) : Managed s (fun i => x i - y i) :=
  (ring s).sub_mem (x := x) (y := y) h k

abbrev Full (z : ℂ → ℂ) := Managed id (fun i : ℂ × Place => z i.1)

lemma of_full {z} (h : Full z) : Managed s (fun i => z (s i).1) :=
  h.comp s

lemma full_iff (z) : Full z ↔
    ∃ C, 0 ≤ C ∧ ∀ (t) (μ : Law), μ.h (z t) ≤ C * (1 + μ.h t) := by
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨C,hC,k⟩ := hb.bound
    exact ⟨C,hC,fun t μ =>
      (μ.h_le (hb.light t) (hb.nonneg t) (fun v => h (t,v))).trans (k t μ)⟩
  · exact fun k =>
      ⟨(fun t v => max (v.log (z t)) 0), ⟨fun _ _ => le_max_right ..,
        fun _ => (LogBoundedOn.log _).max .zero,k⟩,
        fun _ => Place.le_exp_max_log ..⟩

lemma center : Managed s (fun i => (s i).1) :=
  of_full ((full_iff id).mpr ⟨1,zero_le_one,by intros; dsimp; linarith⟩)

lemma full_inv {z} (h : Full z) : Full (fun t => (z t)⁻¹) := by
  simpa only [full_iff, Law.h_inv] using h

lemma intCast (n : ℤ) : Managed s (fun _ => (n : ℂ)) := by
  have t : Managed s (n : S → ℂ) := intCast_mem (ring s) n
  exact t

lemma ratCast (q : ℚ) : Managed s (fun _ => (q : ℂ)) := by
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul (intCast _) (of_full (full_inv (z := fun _ => q.den) (by
    simpa using intCast (s := id) (q.den : ℤ))))

lemma eval (h : Managed s x) (P : ℚ[X]) :
    Managed s (fun i => P.eval₂ (algebraMap ℚ ℂ) (x i)) := by
  induction P using Polynomial.induction_on' with
  | add _ _ p q => simp only [eval₂_add]; exact p.add q
  | monomial n a =>
    simp only [eval₂_monomial, eq_ratCast]
    exact (ratCast a).mul (h.pow n)

lemma diff_geo (h : Managed s x) (k : Managed s y) (P : ℚ[X]) :
    ∃ z : S → ℂ, Managed s z ∧ ∀ i,
      P.eval₂ (algebraMap ℚ ℂ) (x i) - P.eval₂ (algebraMap ℚ ℂ) (y i) =
        (x i-y i)*z i := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨_,zero,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha,ea⟩ := hp; obtain ⟨b,hb,eb⟩ := hq
    refine ⟨_,ha.add hb,fun i => ?_⟩
    rw [eval₂_add, eval₂_add, mul_add, ← ea, ← eb]
    ring
  | monomial n a hn =>
    obtain ⟨r,hr,e⟩ := hn
    refine ⟨_, (h.mul hr).add (k.eval (C a * X^n)), fun i => ?_⟩
    rw [pow_succ, ← mul_assoc, eval₂_mul_X, eval₂_mul_X]
    linear_combination x i * e i

lemma all {ι : Type*} (f : ι → S → ℂ) (hf : ∀ k, Managed s (f k)) (w : Finset ι) :
    ∃ b, Fund b ∧ ∀ k ∈ w, BoundBy s b (f k) := by
  classical
  induction w using Finset.induction_on with
  | empty => exact ⟨_,.a,by simp⟩
  | @insert a w _ ih =>
    obtain ⟨b,hb,h⟩ := hf a; obtain ⟨c,hc,k⟩ := ih
    refine ⟨_,hb.add hc,fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hw
    · exact h.mono (fun t v => le_add_of_nonneg_right (hc.nonneg t v))
    · exact (k _ hw).mono (fun t v => le_add_of_nonneg_left (hb.nonneg t v))

lemma root (v : Place) {P : ℂ[X]} (hp : P.Monic) {z : ℂ} (hz : P.IsRoot z)
    {h : ℝ} (hc : ∀ n, v.abv (P.coeff n) ≤ exp h) :
    v.abv z ≤ exp (v.a + h) := by
  cases v with
  | arch σ =>
    rw [Place.a_arch, exp_add, ← Place.norm_hom]
    refine (Arith.norm_root_le (a := exp h) (hp.map _).ne_zero (hz.map (Place.arch σ).hom) ?_).trans ?_
    · intro n
      rw [coeff_map, (hp.map _).leadingCoeff, norm_one, mul_one]
      exact hc n
    · gcongr
      linarith [add_one_le_exp 1]
  | fin v =>
    rw [Place.a_fin, zero_add]
    exact Arith.abv_root_le v.abv v.nonarch hp.ne_zero hz (fun i => by simpa [hp.leadingCoeff] using hc i)

/-- Monic equations over a fixed ring of managed functions. -/
lemma roots {R : Type*} [CommRing R] (f : S → R →+* ℂ)
    (hf : ∀ a, Managed s (fun i => f i a))
    {P : R[X]} (hp : P.Monic)
    (hx : ∀ i, (P.map (f i)).IsRoot (x i)) : Managed s x := by
  obtain ⟨b,hb,h⟩ := all _ (fun n => hf (P.coeff n)) P.support
  refine ⟨_,.add .a hb,fun i => root _ (hp.map _) (hx i) (fun n => ?_)⟩
  rw [coeff_map]
  by_cases e : P.coeff n = 0
  · simp [e,exp_nonneg]
  · exact h n (mem_support_iff.mpr e) i

end Managed
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Cauchy
section

/-! # Exponential Cauchy estimates, also for matrices -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Real Metric Topology Filter PowerSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {c : ℂ} {r b : ℝ} {f : ℂ → E}

def Disk (c : ℂ) (r b : ℝ) (f : ℂ → E) : Prop :=
  ∀ z, dist z c ≤ exp (-r) → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ exp b

lemma Disk.onDisk (h : Disk c r b f) : Curves.Continuation.OnDisk r b c f where
  diff := (show AnalyticOnNhd ℂ f (closedBall c (exp (-r))) from fun z hz => (h z hz).1)
    |>.differentiableOn |>.diffContOnCl_ball Set.Subset.rfl
  bound z hz := (h z hz.le).2

lemma Disk.analytic (h : Disk c r b f) : AnalyticAt ℂ f c :=
  (h c (by simpa using exp_nonneg _)).1

variable [CompleteSpace E]

lemma Disk.cauchy (h : Disk c r b f) (n : ℕ) :
    ‖tcoeff f c n‖ ≤ exp (b + n*r) :=
  h.onDisk.tcoeff n

lemma sum_tcoeff {s : ℝ} (hf : DifferentiableOn ℂ f (ball c s))
    {z} (hz : z ∈ ball c s) :
    HasSum (fun n => (z-c)^n • tcoeff f c n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n => by
    rw [tcoeff, smul_comm]

lemma Disk.tail (h : Disk c r b f) {s : ℝ} (hs : r+1 ≤ s)
    {z} (hz : dist z c ≤ exp (-s)) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, (z-c)^k • tcoeff f c k - f z‖ ≤
      exp (b + 1 + (r-s)*n) := by
  have inb : z ∈ ball c (exp (-r)) := hz.trans_lt (exp_lt_exp.mpr (by linarith))
  have small : exp (r-s) < 1 := exp_lt_one_iff.mpr (by linarith)
  have est k : ‖(z-c)^k • tcoeff f c k‖ ≤ exp b * exp (r-s) ^ k := by
    rw [norm_smul, norm_pow, ← dist_eq_norm]
    calc
      _ ≤ exp (-s)^k * exp (b + k*r) := by gcongr; exact h.cauchy k
      _ = _ := by rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]; ring_nf
  refine (norm_sub_le_of_geometric_bound_of_hasSum small est
    (sum_tcoeff h.onDisk.diff.differentiableOn inb) n).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - exp (r-s)), ← exp_nat_mul, ← exp_add]
  have e : exp 1 * exp (r-s) ≤ 1 := by rw [← exp_add]; exact exp_le_one_iff.mpr (by linarith)
  rw [show b+1+(r-s)*n = b+n*(r-s)+1 by ring, exp_add _ 1, mul_assoc]
  exact le_mul_of_one_le_right (exp_nonneg _) (by linarith [add_one_le_exp 1])

lemma Disk.high (h : Disk c r b f) {s : ℝ} (hs : r+1 ≤ s)
    {z} (hz : dist z c ≤ exp (-s)) (n : ℕ) (hv : ∀ k < n, tcoeff f c k = 0) :
    ‖f z‖ ≤ exp (b + 1 + (r-s)*n) := by
  have t := h.tail hs hz n
  rw [Finset.sum_eq_zero (fun k hk => by rw [hv k (Finset.mem_range.mp hk), smul_zero]),
    zero_sub, norm_neg] at t
  exact t

lemma map_tcoeff (hf : AnalyticAt ℂ f c) (g : E →L[ℂ] ℂ) (n : ℕ) :
    g (tcoeff f c n) = coeff n (taylorSeries c (fun z => g (f z))) := by
  symm
  refine coeff_taylorSeries_of_eventually_hasSum (a := fun n => g (tcoeff f c n)) ?_ n
  obtain ⟨s,hs,h⟩ := hf.exists_ball_analyticOnNhd
  filter_upwards [ball_mem_nhds c hs] with z hz
  refine (g.hasSum (sum_tcoeff h.differentiableOn hz)).congr_fun fun k => ?_
  simp [mul_comm]

lemma tcoeff_scalar (g : ℂ → ℂ) (n : ℕ) :
    tcoeff g c n = coeff n (taylorSeries c g) := by
  simp [tcoeff, coeff_taylorSeries, div_eq_inv_mul]

open scoped Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

lemma tcoeff_apply {f : ℂ → Matrix m n ℂ} (hf : AnalyticAt ℂ f c) (k : ℕ) (a b) :
    tcoeff f c k a b = coeff k (taylorSeries c (fun z => f z a b)) :=
  map_tcoeff hf ((Matrix.entryLinearMap ℂ ℂ a b).mkContinuous 1
    (fun x => by rw [one_mul]; exact Matrix.norm_entry_le_l2_opNorm x a b)) k

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Radii
section

/-! # Managed radii for ordinary disks; section bounds -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

open Curves Places Real

variable {v : Place} {S : Type*} {s : S → ℂ × Place}
variable {L : Curves.Line ℚ} {A : Cover L}

/-- Reciprocal control via managing a divided difference. -/
private lemma margin {x y : ℂ} {r : ℝ} (h : exp (-r) ≤ v.abv x)
    (hd : v.abv (x-y) < exp (-(v.a+r))) :
    exp (-(v.a+r)) ≤ v.abv y := by
  by_contra! k
  cases v with
  | arch σ =>
    have le := (Place.arch σ).abv.add_le (x-y) y
    rw [sub_add_cancel] at le
    rw [Place.a_arch] at hd k
    refine (not_lt_of_ge (h.trans le)) ((add_lt_add hd k).trans_le ?_)
    rw [← mul_two, show -r = -(1+r)+1 by ring, exp_add _ 1]
    gcongr; linarith [add_one_le_exp 1]
  | fin w =>
    have le := w.nonarch (x-y) y
    rw [sub_add_cancel] at le
    rw [Place.a_fin, zero_add] at hd k
    exact (not_lt_of_ge (h.trans le)) (max_lt hd k)

abbrev pe (L : Curves.Line ℚ) (z : ℂ) := L.d.eval₂ (algebraMap ℚ ℂ) z

lemma Managed.near {y : S → ℂ} (h : ∀ i, (s i).2.abv (y i - (s i).1) ≤ 1) :
    Managed s y := by
  simpa using (Managed.small h).add Managed.center

structure Radius (L : Curves.Line ℚ) (r : ℂ → Place → ℝ) : Prop extends Fund r where
  lower {t : ℂ} {v : Place} (ht : pe L t ≠ 0)
    {y : ℂ} (hy : v.abv (y-t) < exp (-r t v)) :
      exp (-r t v) ≤ v.abv (pe L y)

private structure Near where
  t : ℂ
  v : Place
  y : ℂ
  near : v.abv (y-t) ≤ 1

lemma radius (L : Curves.Line ℚ) : ∃ r, Radius L r := by
  have h : Managed (fun i : Near => (i.t,i.v)) Near.y := Managed.near Near.near
  obtain ⟨z,⟨c,hc,k⟩,e⟩ := Managed.center.diff_geo h L.d
  have hinv : Managed.Full (fun t => (pe L t)⁻¹) :=
    Managed.full_inv (z := pe L) (Managed.center.eval _)
  obtain ⟨b,hb,h⟩ := hinv
  refine ⟨_, (Fund.a.add hb).add hc, ?_⟩
  intro t v ht y hy
  let i : Near := ⟨t,v,y,hy.le.trans (exp_le_one_iff.mpr (neg_nonpos.mpr
    (((Fund.a.add hb).add hc).nonneg t v)))⟩
  have t0 : exp (-b t v) ≤ v.abv (pe L t) := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (v.abv.pos_iff.mpr ht), ← map_inv₀]
    exact h (t,v)
  have diff : pe L t - pe L y = (t-y)*z i := e i
  refine le_trans ?_ (margin t0 ?_)
  · rw [exp_le_exp]; linarith [hc.nonneg t v]
  · rw [diff, map_mul, show t-y = -(y-t) by ring, AbsoluteValue.map_neg]
    calc
      _ ≤ v.abv (y-t) * exp (c t v) :=
        mul_le_mul_of_nonneg_left (k i) (AbsoluteValue.nonneg ..)
      _ < exp (-(v.a+b t v+c t v)) * exp (c t v) :=
        mul_lt_mul_of_pos_right hy (exp_pos _)
      _ = _ := by rw [← exp_add]; ring_nf

namespace Radius
variable {r : ℂ → Place → ℝ} (h : Radius L r)
include h

lemma ordinary {t : ℂ} (ht : pe L t ≠ 0)
    {y : ℂ} (hy : v.abv (y-t) < exp (-r t v)) : pe L y ≠ 0 :=
  v.abv.pos_iff.mp ((exp_pos _).trans_le (h.lower ht hy))

lemma line (p : S → Sol (algebraMap ℚ ℂ) L.R) (ht : ∀ i, pe L (s i).1 ≠ 0)
    (hp : ∀ i, (s i).2.abv (p i L.t - (s i).1) < exp (-r (s i).1 (s i).2))
    (a : L.R) :
    Managed s (fun i => p i a) := by
  have hm : Managed s (fun i => p i L.t) :=
    Managed.near (fun i => (hp i).le.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (h.nonneg ..))))
  have inv : Managed s (fun i => (pe L (p i L.t))⁻¹) := by
    refine ⟨r,h.toFund,fun i => ?_⟩
    have l := h.lower (ht i) (hp i)
    dsimp only
    rw [map_inv₀, inv_le_comm₀ ((exp_pos _).trans_le l) (exp_pos _), ← exp_neg]
    exact l
  obtain ⟨n,b,e⟩ := IsLocalization.Away.surj L.d a
  have eq i : p i a = b.eval₂ (algebraMap ℚ ℂ) (p i L.t) * ((pe L (p i L.t))⁻¹)^n := by
    rw [pe, ← L.sol_poly, ← L.sol_poly, ← e, map_mul, map_pow, inv_pow]
    exact (mul_inv_cancel_right₀ (pow_ne_zero n
      ((L.d_unit.map (p i)).ne_zero)) _).symm
  rw [funext eq]
  exact (hm.eval b).mul (inv.pow n)

lemma sheetValue (p : S → A.Pt (algebraMap ℚ ℂ)) (ht : ∀ i, pe L (s i).1 ≠ 0)
    (hp : ∀ i, (s i).2.abv (A.z (p i) - (s i).1) < exp (-r (s i).1 (s i).2))
    (a : A) :
    Managed s (fun i => p i a) := by
  obtain ⟨P,hP,e⟩ := Algebra.IsIntegral.isIntegral (R := L.R) a
  exact Managed.roots (fun i => ((p i).restrict L.R).toRingHom)
    (h.line (fun i => (p i).restrict L.R) ht hp) hP
    (fun i => Sol.isRoot_restrict e (p i))

end Radius

private structure Sample (A : Cover L) (r : ℂ → Place → ℝ) where
  t : ℂ
  v : Place
  p : A.Pt (algebraMap ℚ ℂ)
  good : pe L t ≠ 0
  near : v.abv (A.z p - t) < exp (-r t v)

lemma Radius.uniform {r} (h : Radius L r) {ι : Type*} [Fintype ι] (a : ι → A) :
    ∃ b, Fund b ∧ ∀ (t) (v : Place) (p : A.Pt (algebraMap ℚ ℂ)), pe L t ≠ 0 →
      v.abv (A.z p - t) < exp (-r t v) → ∀ i, v.abv (p (a i)) ≤ exp (b t v) := by
  have f := h.sheetValue (s := fun x : Sample A r => (x.t,x.v)) Sample.p Sample.good Sample.near
  obtain ⟨b,hb,k⟩ := Managed.all _ (fun i => f (a i)) Finset.univ
  exact ⟨b,hb,fun t v p ht hp i => k i (Finset.mem_univ _) ⟨t,v,p,ht,hp⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Coefficients
section

/-! # Coefficient heights -/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open Polynomial
namespace OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight

open Places

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
variable {μ : Law} {v : Place} {d : ℕ} {b : ℝ} {A : Matrix ι κ ℂ[X]}

/-- Choose a Fourier grid size which allows non-expanding averaging. -/
private lemma grid (v : Place) (i : ℕ) :
    ∃ n : ℕ, i < n ∧ Real.exp (Real.log n * v.a) ≤ v.abv n := by
  cases v with
  | arch σ =>
    refine ⟨i+1, by omega, ?_⟩
    rw [Place.a_arch, mul_one, Real.exp_log (by positivity),
      Place.abv_arch, map_natCast, Complex.norm_natCast]
  | fin w =>
    have h := w.nonarch (((i+1+1 : ℕ) : ℂ)) (-((i+1 : ℕ) : ℂ))
    rw [AbsoluteValue.map_neg, ← sub_eq_add_neg, Nat.cast_succ, add_sub_cancel_left, map_one, ← Nat.cast_succ, le_max_iff] at h

    simp only [Place.a_fin, mul_zero, Real.exp_zero, Place.abv_fin]
    rcases h with h|h <;> exact ⟨_, by omega, h⟩

lemma LocalPolyBound.coeff (h : LocalPolyBound v d b A) (k : ℕ) :
    LocalBound v b (A.map (fun p => p.coeff k)) := by
  obtain ⟨n,hn,g⟩ := grid v (max d k)
  have pos : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ n
  have hz1 : v.abv z = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (v.abv.nonneg _) pos.ne',
      ← map_pow, hz.pow_eq_one, map_one]
  let T (j : ℕ) := ((z^k)^j)⁻¹ • A.map (Polynomial.eval (z^j))
  have f : A.map (fun p => p.coeff k) = (n : ℂ)⁻¹ • ∑ j ∈ Finset.range n, T j := by
    ext i j
    simp only [T, Matrix.map_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [eq_inv_mul_iff_mul_eq₀ (show (n : ℂ) ≠ 0 by exact_mod_cast pos.ne')]
    simpa [div_eq_mul_inv, mul_comm] using Curves.DiskEstimates.fourier_coeff (A i j)
      ((h.degree i j).trans_lt (by omega)) hz (show k < n by omega) 1
  rw [f]
  have one (j) : LocalBound v b (T j) := by
    rw [← zero_add b]
    exact (h.eval _ (by simp [hz1])).smul (by simp [hz1])
  have sum := LocalBound.sum (s := Finset.range n) (fun j _ => one j)
  rw [Finset.card_range] at sum
  have vni : v.abv (n : ℂ)⁻¹ ≤ Real.exp (-(Real.log n * v.a)) := by
    rw [map_inv₀, Real.exp_neg]
    gcongr
  simpa using sum.smul vni

lemma MeanPolyBound.coeff (h : MeanPolyBound μ d b A) (k : ℕ) :
    MeanBound μ b (A.map fun p => p.coeff k) :=
  MeanMajorant.imp h fun _ _ p => p.coeff k

lemma LocalBound.eval_of_coeff (hd : ∀ i j, (A i j).natDegree ≤ d)
    (hc : ∀ k ≤ d, LocalBound v b (A.map fun p => p.coeff k)) {z : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hz : v.abv z ≤ Real.exp r) :
    LocalBound v (Real.log (d+1)*v.a + (d*r + b)) (A.map (eval z)) := by
  have e : A.map (eval z) =
      ∑ k ∈ Finset.range (d+1), z^k • A.map fun p => p.coeff k := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    simp [eval_eq_sum_range' (Nat.lt_succ_of_le (hd i j)), mul_comm]
  rw [e, show (d : ℝ)+1 = (Finset.range (d+1)).card by simp]
  refine LocalBound.sum fun k hk => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  apply (hc k hk).smul
  rw [map_pow]
  calc
    _ ≤ Real.exp r ^ k := by gcongr
    _ ≤ _ := by rw [← Real.exp_nat_mul]; gcongr

lemma LocalPolyBound.of_coeff (hd : ∀ i j, (A i j).natDegree ≤ d)
    (hc : ∀ k ≤ d, LocalBound v b (A.map fun p => p.coeff k)) :
    LocalPolyBound v d (Real.log (d+1)*v.a + b) A :=
  ⟨hd, fun z hz => by
    simpa using LocalBound.eval_of_coeff hd hc (z := z) le_rfl (by simpa)⟩

lemma MeanPolyBound.eval (h : MeanPolyBound μ d b A) (z : ℂ) :
    MeanBound μ (Real.log (d+1) + (d*μ.h z + b)) (A.map (Polynomial.eval z)) := by
  obtain ⟨B,l,n,e,p⟩ := h
  refine ⟨fun v => Real.log (d+1) * v.a + (d * max (v.log z) 0 + B v),
    (.add (.const_mul _ .a) (.add (.const_mul _ (.max (.log z) .zero)) l)), fun v => add_nonneg
      (mul_nonneg (Real.log_nonneg (by simp)) v.a_nonneg)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right ..)) (n v)),
    ?_, fun v => LocalBound.eval_of_coeff (p v).degree (fun k _ => (p v).coeff k) (le_max_right ..)
      ((v.abv_le_exp_log z).trans (Real.exp_le_exp.mpr (le_max_left ..)))⟩
  rw [mean_add, mean_const_mul, μ.mean_a, mul_one, mean_add, mean_const_mul]
  exact add_le_add le_rfl (add_le_add le_rfl e)

end OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Sheets
section

/-!
# Sheet formula in varying scalar ring

`seat` and `join` implement `slot` and `sheet`. Inputs are section
evaluations in an arbitrary ring (not necessarily an algebra; not
even assumed linear).
-/

noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] {L : Curves.Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

namespace Build
open PowerSeries

section
variable {R S : Type*} [CommRing R] [CommRing S]

def seat (x : A → R) (b : A) (q : R) (j i : ℕ) : R :=
  coeff i (mk (fun n => x (A.hasse n b)) * (X + C (x A.t - q)) ^ j)

def join (x y : A → R) (q : R) (D j i : ℕ) : R :=
  ∑ b : Fin A.deg, ∑ r ∈ Finset.range (2*D),
    seat x (A.traceDual A.basis b) q j r * seat y (A.basis b) (x A.t) r i

variable (x y : A → R) (q : R)

lemma map_seat (b : A) (j i : ℕ) (f : R →+* S) :
    f (seat x b q j i) = seat (f ∘ x) b (f q) j i := by
  have e : map f (mk (fun n => x (A.hasse n b))) =
      mk (fun n => (f ∘ x) (A.hasse n b)) := by ext; simp
  rw [seat, seat, ← coeff_map, map_mul, e]
  simp

lemma map_join (D j i : ℕ) (f : R →+* S) :
    f (join x y q D j i) = join (f ∘ x) (f ∘ y) (f q) D j i := by
  simp [join, map_seat]

lemma seat_base (b : A) (i : ℕ) : seat x b q 0 i = x (A.hasse i b) := by
  simp [seat]

lemma seat_zero (b : A) (j : ℕ) : seat x b q j 0 = x b * (x A.t - q) ^ j := by
  simp [seat, coeff_zero_eq_constantCoeff]

lemma seat_rec (b : A) (j i : ℕ) :
    seat x b q (j+1) i =
      (if 1 ≤ i then seat x b q j (i-1) else 0) + seat x b q j i * (x A.t - q) := by
  have c (f : R⟦X⟧) : coeff i (f * X) = if 1 ≤ i then coeff (i-1) f else 0 := by
    simpa using coeff_mul_X_pow' f 1 i
  rw [seat, pow_succ, ← mul_assoc, mul_add, map_add, coeff_mul_C, c]
  rfl
end

variable [Algebra k ℂ]

lemma slot_eq (x : A.Pt (algebraMap k ℂ)) (b : A) (q j i) :
    slot x b q j i = seat x b q j i := by
  have hx : A.taylor x b = mk (fun n => x (A.hasse n b)) := by ext; simp [Cover.coeff_taylor]
  rw [slot, hx]
  rfl

lemma sheet_eq (x y : A.Pt (algebraMap k ℂ)) (q D j i) :
    sheet x y q D j i = join x y q D j i := by
  simp_rw [sheet, slot_eq]; rfl

/-- Germ of the sheet-level gate along any deformation of the input sheets. -/
lemma jet_sheet {x y : ℂ → A.Pt (algebraMap k ℂ)} {q : ℂ → ℂ} {z : ℂ}
    (hx : ∀ b, AnalyticAt ℂ (fun s => x s b) z)
    (hy : ∀ b, AnalyticAt ℂ (fun s => y s b) z) (hq : AnalyticAt ℂ q z)
    (D j i : ℕ) :
    AnalyticAt ℂ (fun s => sheet (x s) (y s) (q s) D j i) z ∧
    taylorSeries z (fun s => sheet (x s) (y s) (q s) D j i) =
      join (fun b => taylorSeries z (fun s => x s b))
        (fun b => taylorSeries z (fun s => y s b)) (taylorSeries z q) D j i := by
  let R := analyticAtSubalgebra z
  let g : R := join (fun b : A => (⟨_,hx b⟩ : R)) (fun b => ⟨_,hy b⟩) ⟨_,hq⟩ D j i
  have : g.val = fun s => sheet (x s) (y s) (q s) D j i := by
    funext s
    rw [sheet_eq]
    exact map_join _ _ _ _ _ _ ((Pi.evalRingHom _ s).comp R.val.toRingHom)
  rw [← this]
  exact ⟨g.property, map_join _ _ _ _ _ _ (taylorSeriesHom z).toRingHom⟩

lemma join_air_coeff (x y : A.Pt (algebraMap k ℂ)) (q D j i) :
    coeff i (join (C ∘ x) (A.taylor y) (C q) D j 0) =
      sheet x y q D j i := by
  have h (b : A) (r) :
      coeff i (seat (A.taylor y) b (C (A.z x)) r 0) =
        slot y b (A.z x) r i := by
    rw [seat_zero, Cover.taylor_t, slot, map_sub]
    congr 3
    abel
  simp only [join, ← map_seat, sheet, map_sum, coeff_C_mul]
  simp_rw [Function.comp_apply, show x A.t = A.z x from rfl, h, slot_eq]

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Relabel
section

/-! # Gate when basepoints coincide; marking operations -/

noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

open PowerSeries

lemma Point.good (p : Point A Z) :
    L.d.eval₂ (algebraMap k ℂ) p.z ≠ 0 :=
  mt (L.mem_poles ..).mpr p.base.property

namespace Build

private lemma convolution {i d : ℕ} (hi : i < d) (F G H : ℂ⟦X⟧) :
    ∑ r ∈ Finset.range d, coeff r (F * H) * coeff i (G * X ^ r) =
      coeff i (G * F * H) := by
  rw [← Finset.sum_range_add_sum_Ico _ hi]
  rw [mul_assoc G, mul_comm G (F * H), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_zero (s := Finset.Ico ..), add_zero]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [coeff_mul_X_pow', ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  · intro k hk
    rw [coeff_mul_X_pow', ite_eq_right (Nat.not_le_of_lt (Finset.mem_Ico.mp hk).1), mul_zero]

open scoped Classical in
lemma sheet_same (p : Point A Z) (x y : p.Sheets) (q : ℂ) (D j i : ℕ) (hi : i < 2*D) :
    sheet x.val y.val q D j i =
      if y = x then coeff i ((X + C (p.z-q)) ^ j) else 0 := by
  have dot : ∑ b : Fin A.deg, A.taylor y.val (A.basis b) *
      A.taylor x.val (A.traceDual A.basis b) = if y = x then 1 else 0 :=
    (A.isSplitting p.good).taylor.dot A.basis y x
  simp only [sheet, slot, x.property, y.property, sub_self, map_zero, add_zero,
    convolution hi, ← map_sum, ← Finset.sum_mul]
  rw [dot]
  split <;> simp

variable [DecidableEq Z]

lemma wave_same (hA : 0 < A.deg) (p : Point A Z) (q : ℂ) (D j i : ℕ) (hi : i < 2*D) :
    wave p p q D j i =
      coeff i ((X + C (p.z-q)) ^ j) • (1 : Matrix Z Z ℂ) := by
  classical
  have card : Fintype.card p.Sheets = A.deg := (A.isSplitting p.good).card
  simp [wave, sheet_same p _ _ q D j i hi, ite_smul, card, ← Nat.cast_smul_eq_nsmul ℂ,
    show (A.deg : ℂ) ≠ 0 by exact_mod_cast hA.ne']

end Build

def Point.relabel (p : Point A Z) (e f : Perm Z) : Point A Z :=
  ⟨p.base, fun x => f * p.mark x * e⁻¹⟩

lemma Point.relabel_one (p : Point A Z) (f : Perm Z) :
    p.relabel 1 f = p.shift f := by simp [relabel, shift]

lemma Point.shift_one (p : Point A Z) : p.shift 1 = p := by simp [shift]

lemma relabel_entry [DecidableEq Z]
    (e f g r s : Perm Z) (a b : Z) :
    ((g * r * e⁻¹) * (f * s * e⁻¹)⁻¹).pmat ℂ (g a) (f b) =
      (r * s⁻¹).pmat ℂ a b := by
  simp [Equiv.pmat_apply']
  rfl

namespace Build
variable [DecidableEq Z]

lemma wave_relabel_apply
    (p w : Point A Z) (e f g : Perm Z) (q : ℂ) (D j i : ℕ) (a b : Z) :
    wave (p.relabel e f) (w.relabel e g) q D j i (g a) (f b) =
      wave p w q D j i a b := by
  simp only [Point.relabel, wave, Matrix.sum_apply, Matrix.smul_apply, relabel_entry]
  rfl
end Build

open Build
variable [DecidableEq Z]

lemma exactTransport_relabel (p q : Point A Z) (e f g : Perm Z) (D : ℕ) :
    exactTransport (p.relabel e f) (q.relabel e g) D =
      Matrix.reindex (prodCongr (.refl _) g) (prodCongr (.refl _) f) (exactTransport p q D) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simpa using! wave_relabel_apply p q e f g q.z D j i (g.symm a) (f.symm b)

lemma exactTransport_shift (p q : Point A Z) (f g : Perm Z) (D : ℕ) :
    exactTransport (p.shift f) (q.shift g) D =
      Matrix.reindex (prodCongr (.refl _) g) (prodCongr (.refl _) f) (exactTransport p q D) := by
  simpa [Point.relabel_one] using exactTransport_relabel p q 1 f g D

lemma sheetTransport_shift [Fintype Z] (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z) (g : Perm Z) :
    sheetTransport p q D (w.shift g) = g.pmat ℂ * sheetTransport p q D w := by
  rw [Equiv.pmat_mul]
  ext a ⟨j,b⟩
  simpa [Point.relabel_one, Point.shift_one] using!
    wave_relabel_apply p w 1 1 g q D j 0 (g.symm a) b

lemma exactTransport_self (hA : 0 < A.deg) (p : Point A Z) (D : ℕ) :
    exactTransport p p D = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change wave p p p.z D j i a b = _
  rw [wave_same hA _ _ _ _ _ (by omega)]
  by_cases h : i = j <;> simp [coeff_X_pow, Matrix.one_apply, h]
  exact fun _ h' => h (Fin.ext h')

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Averages
section

/-! # Averaging worksheets and jets on the marked surface -/

noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

namespace Build
open PowerSeries

abbrev Ride (p : Point A Z) (x : p.Sheets) (z : ℂ) := A.directSection p.base x z

lemma ride_self (p : Point A Z) (x : p.Sheets) : Ride p x p.z = x.val := by simp [Ride, Point.z]

lemma analytic_ride (p : Point A Z) (x : p.Sheets) (b : A) {t : ℂ}
    (h : segment ℝ p.z t ⊆ Base L) :
    AnalyticAt ℂ (fun z => Ride p x z b) t :=
  A.analytic_directSection (x := p.base) x h b

lemma seg_self (p : Point A Z) : segment ℝ p.z p.z ⊆ Base L := by
  simp [p.base.property, Point.z]

lemma series_ride (p : Point A Z) (x : p.Sheets) (b : A) :
    taylorSeries p.z (fun z => Ride p x z b) = A.taylor x.val b := by
  rw [A.taylorSeries_eq_taylor _ (fun a => analytic_ride p x a (seg_self p)), ride_self]
  exact ((isOpen_U _).eventually_mem p.base.property).mono fun _ h =>
    A.z_directSection (x := p.base) x h

variable [DecidableEq Z]

def mix (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ) : Matrix Z Z ℂ :=
  (A.deg : ℂ)⁻¹ • ∑ x, ∑ y,
    f x y • (w.mark y * (p.mark x)⁻¹).pmat ℂ

lemma mix_band (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ) :
    mix p w f ∈ Band p w := by
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro x _
  apply Submodule.sum_mem
  intro y _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨x,y,rfl⟩

lemma wave_move (p w : Point A Z) (a b q : ℂ) (D j i : ℕ) :
    wave (p.move a) (w.move b) q D j i =
      mix p w (fun x y => sheet (Ride p x a) (Ride w y b) q D j i) := by
  unfold wave mix
  congr 1
  let E : p.Sheets ≃ (p.move a).Sheets := A.monodromy (direct p.base _)
  let F : w.Sheets ≃ (w.move b).Sheets := A.monodromy (direct w.base _)
  symm
  refine Fintype.sum_equiv E _ _ fun x => Fintype.sum_equiv F _ _ fun y => ?_
  change _ = _ • (w.mark (F.symm (F y)) * (p.mark (E.symm (E x)))⁻¹).pmat ℂ
  rw [E.symm_apply_apply, F.symm_apply_apply]
  rfl

lemma mix_apply (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ) (a b : Z) :
    mix p w f a b = (A.deg : ℂ)⁻¹ *
      ∑ x, ∑ y, (w.mark y * (p.mark x)⁻¹).pmat ℂ a b * f x y := by
  simp [mix, Matrix.sum_apply, mul_comm]

lemma jet_mix (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ → ℂ) {z}
    (hf : ∀ x y, AnalyticAt ℂ (f x y) z) (a b : Z) :
    AnalyticAt ℂ (fun t => mix p w (fun x y => f x y t) a b) z ∧
    ∀ n, coeff n (taylorSeries z (fun t => mix p w (fun x y => f x y t) a b)) =
      mix p w (fun x y => coeff n (taylorSeries z (f x y))) a b := by
  simp only [mix_apply]
  constructor
  · fun_prop
  intro n
  rw [taylorSeries_const_mul, coeff_C_mul, taylorSeries_fun_sum, map_sum]
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [taylorSeries_fun_sum, map_sum]
    · simp only [taylorSeries_const_mul, coeff_C_mul]
    · intros; fun_prop
  · intros; fun_prop

def lift (p : Point A Z) (x : p.Sheets) (α : ℂ → ℂ) (z : ℂ) (a : A) : ℂ⟦X⟧ :=
  taylorSeries z (fun t => Ride p x (α t) a)

lemma jet_wave (p w : Point A Z) (D j i : ℕ) (a b : Z)
    {α β q : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ α z) (hb : AnalyticAt ℂ β z) (hq : AnalyticAt ℂ q z)
    (hα : segment ℝ p.z (α z) ⊆ Base L) (hβ : segment ℝ w.z (β z) ⊆ Base L) :
    let g := fun t => wave (p.move (α t)) (w.move (β t)) (q t) D j i a b
    AnalyticAt ℂ g z ∧
    ∀ n, coeff n (taylorSeries z g) = mix p w (fun x y => coeff n
      (join (lift p x α z) (lift w y β z) (taylorSeries z q) D j i)) a b := by
  simp only [wave_move]
  have H (x : p.Sheets) (y : w.Sheets) := jet_sheet
    (x := fun t => Ride p x (α t)) (y := fun t => Ride w y (β t))
    (fun c => (analytic_ride p x c hα).comp ha)
    (fun c => (analytic_ride w y c hβ).comp hb) hq D j i
  obtain ⟨hg, e⟩ := jet_mix p w _ (fun x y => (H x y).1) a b
  refine ⟨hg, fun n => ?_⟩
  rw [e]
  simp_rw [fun x y => (H x y).2]
  rfl

lemma analytic_air_entry (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z)
    {z : ℂ} (hz : segment ℝ w.z z ⊆ Base L) (a : Z) (b : Fin D × Z) :
    AnalyticAt ℂ (fun t => sheetTransport p q D (w.move t) a b) z := by
  simpa using! (jet_wave p w D b.1 0 a b.2
    analyticAt_const analyticAt_id (q := fun _ => q) analyticAt_const (seg_self p) hz).1

lemma coeff_sheetTransport (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z)
    (a : Z) (b : Fin D × Z) (n : ℕ) :
    coeff n (taylorSeries w.z (fun t => sheetTransport p q D (w.move t) a b)) =
      wave p w q D b.1 n a b.2 := by
  have ex (x : p.Sheets) : lift p x (fun _ => p.z) w.z = C ∘ x.val := by
    funext c; simp only [lift, ride_self, taylorSeries_const, Function.comp_apply]
  have ey (y : w.Sheets) : lift w y id w.z = A.taylor y.val := by
    funext c; exact series_ride w y c
  have h := (jet_wave p w D b.1 0 a b.2
    analyticAt_const analyticAt_id (q := fun _ => q)
      analyticAt_const (seg_self p) (seg_self w)).2 n
  simpa only [Point.move_self, ex, ey, taylorSeries_const, join_air_coeff] using! h

lemma coeff_exactTransport (p q : Point A Z) (D : ℕ) (a b : Fin D × Z) :
    coeff a.1.val (taylorSeries q.z (fun t => sheetTransport p q.z D (q.move t) a.2 b)) =
      exactTransport p q D a b := coeff_sheetTransport p q.z D q a.2 b a.1

lemma principal (hA : 0 < A.deg) (p : Point A Z) (q : ℂ) (D : ℕ)
    (a : Z) (b : Fin D × Z) (n : ℕ) (hn : n < 2*D) :
    coeff n (taylorSeries p.z (fun t => sheetTransport p q D (p.move t) a b -
      if a = b.2 then (t-q)^b.1.val else 0)) = 0 := by
  rw [taylorSeries_fun_sub (analytic_air_entry _ _ _ _ (seg_self p) a b),
    map_sub, coeff_sheetTransport, wave_same hA p q D b.1 n hn]
  · simp only [Matrix.smul_apply, Matrix.one_apply]
    split_ifs
    · rw [taylorSeries_fun_pow, taylorSeries_fun_sub,
        taylorSeries_fun_id, taylorSeries_const, map_sub, add_sub_assoc,
        smul_eq_mul, mul_one, sub_self] <;> fun_prop
    · simp
  · split_ifs <;> fun_prop

lemma jet_exactTransport (p w : Point A Z) (D : ℕ) (a b : Fin D × Z)
    {α β : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ α z) (hb : AnalyticAt ℂ β z)
    (hα : segment ℝ p.z (α z) ⊆ Base L) (hβ : segment ℝ w.z (β z) ⊆ Base L) :
    let g := fun t => exactTransport (p.move (α t)) (w.move (β t)) D a b
    AnalyticAt ℂ g z ∧
    ∀ n, coeff n (taylorSeries z g) = mix p w (fun x y => coeff n
      (join (lift p x α z) (lift w y β z) (taylorSeries z β) D b.1 a.1)) a.2 b.2 := by
  intro g
  obtain ⟨h,k⟩ := jet_wave p w D b.1 a.1 a.2 b.2 ha hb hb hα hβ
  have e : g =ᶠ[𝓝 z] (fun t => wave (p.move (α t)) (w.move (β t)) (β t) D b.1 a.1 a.2 b.2) := by
    filter_upwards [hb.continuousAt.eventually
      ((isOpen_U _).eventually_mem (hβ (right_mem_segment ..)))] with t ht
    simp only [g, exactTransport, Matrix.of_apply, w.move_z ht]
  exact ⟨h.congr e.symm, by rw [taylorSeries_congr e]; exact k⟩

end Build

def Vertex.path (P : Vertex A Z) (s : ℂ) := P.z + s * P.slope

@[simp] lemma Vertex.path_zero (P : Vertex A Z) : P.path 0 = P.z := by simp [path]

lemma Vertex.path_analytic (P : Vertex A Z) (s : ℂ) : AnalyticAt ℂ P.path s := by
  unfold Vertex.path; fun_prop

namespace Build
open PowerSeries

/-- Scalar power series whose truncations enter the trip. -/
def curl (P Q : Vertex A Z) (D j i : ℕ) (x : P.Sheets) (y : Q.Sheets) : ℂ⟦X⟧ :=
  join (lift P.toPoint x P.path 0) (lift Q.toPoint y Q.path 0)
    (taylorSeries 0 Q.path) D j i

variable [DecidableEq Z]

lemma trip_coeff (P Q : Vertex A Z) (D M : ℕ) {n : ℕ} (hn : n ≤ M)
    (a b : Fin D × Z) :
    (trip P Q D M a b).coeff n = mix P.toPoint Q.toPoint
      (fun x y => coeff n (curl P Q D b.1 a.1 x y)) a.2 b.2 := by
  rw [trip, Matrix.of_apply, coeff_trunc, ite_eq_left (Nat.lt_succ_of_le hn)]
  exact (jet_exactTransport P.toPoint Q.toPoint D a b
    (P.path_analytic 0) (Q.path_analytic 0)
    (by rw [P.path_zero]; exact seg_self _)
    (by rw [Q.path_zero]; exact seg_self _)).2 n

lemma trip_degree (P Q : Vertex A Z) (D M : ℕ) (a b : Fin D × Z) :
    (trip P Q D M a b).natDegree ≤ M :=
  Nat.lt_succ_iff.mp (natDegree_trunc_lt ..)

lemma trip_band (P Q : Vertex A Z) (D M : ℕ) (i j : Fin D) (s : ℂ) :
    ((trip P Q D M).map (Polynomial.eval s)).submatrix (Prod.mk i) (Prod.mk j) ∈
      Band P.toPoint Q.toPoint := by
  let v (n : ℕ) := mix P.toPoint Q.toPoint (fun x y => coeff n (curl P Q D j i x y))
  have mem : ∑ n ∈ Finset.range (M+1), s^n • v n ∈ Band P.toPoint Q.toPoint :=
    Submodule.sum_mem _ (fun _ _ => Submodule.smul_mem _ _ (mix_band _ _ _))
  refine (Set.mem_of_eq_of_mem ?_ mem)
  symm
  ext a b
  rw [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.map_apply,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (trip_degree ..))]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [trip_coeff P Q D M (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)),
    Matrix.smul_apply, smul_eq_mul]
  exact mul_comm ..

lemma wave_band (p w : Point A Z) (q : ℂ) (D j i : ℕ) :
    wave p w q D j i ∈ Band p w :=
  mix_band p w _

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.MatrixBounds
section

/-! # Matrix estimates for blocks and averages -/

noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

namespace Build
open MatrixHeight Places
variable {b : ℝ} {v : Place}

section
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {D : ℕ}

lemma norm_rows_exp {T : Matrix (Fin D × m) n ℂ}
    (h : ∀ i, ‖T.submatrix (Prod.mk i) id‖ ≤ Real.exp b) :
    ‖T‖ ≤ Real.exp (D + b) := by
  have h' : ‖T‖ ≤ Real.sqrt (Fintype.card (Fin D)) * Real.exp b :=
    Leakage.norm_rows (f := fun i => T.submatrix (Prod.mk i) id) (Real.exp_nonneg _) h
  rw [Fintype.card_fin] at h'
  refine h'.trans ?_
  rw [Real.exp_add]
  gcongr
  exact (Real.sqrt_le_left (Real.exp_nonneg _)).mpr (by nlinarith [Real.add_one_le_exp D])

lemma norm_cols_exp {T : Matrix m (Fin D × n) ℂ}
    (h : ∀ j, ‖T.submatrix id (Prod.mk j)‖ ≤ Real.exp b) :
    ‖T‖ ≤ Real.exp (D + b) := by
  classical
  rw [← Matrix.l2_opNorm_conjTranspose]
  exact norm_rows_exp fun j =>
    (Matrix.l2_opNorm_conjTranspose (T.submatrix id (Prod.mk j))).le.trans (h j)

lemma pays_blocks {T : Matrix (Fin D × m) (Fin D × n) ℂ}
    (h : ∀ i j, LocalBound v b (T.submatrix (Prod.mk i) (Prod.mk j))) :
    LocalBound v (D*v.a + (D*v.a + b)) T := by
  cases v with
  | arch σ =>
    rw [LocalBound, Place.a_arch, mul_one]
    exact norm_rows_exp fun i => norm_cols_exp fun j => h i j
  | fin w =>
    rw [Place.a_fin, mul_zero, zero_add, zero_add]
    exact fun i j => h i.1 j.1 i.2 j.2
end

variable [Fintype Z] [DecidableEq Z]

lemma pays_mix (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ)
    (h : ∀ x y, v.abv (f x y) ≤ Real.exp b) :
    LocalBound v (v.log ((A.deg : ℂ)⁻¹) + (2 * Real.log A.deg * v.a + b))
      (mix p w f) := by
  unfold mix
  refine LocalBound.smul ?_ (v.abv_le_exp_log _)
  have e (x y) :
      LocalBound v (b+0) (f x y • (w.mark y * (p.mark x)⁻¹).pmat ℂ) :=
    (LocalBound.permMatrix (w.mark y * (p.mark x)⁻¹)⁻¹).smul (h x y)
  have hh := LocalBound.sum (s := Finset.univ) fun x _ =>
    LocalBound.sum (s := Finset.univ) fun y _ => e x y
  have card (p : Point A Z) : Fintype.card p.Sheets = A.deg := (A.isSplitting p.good).card
  simpa only [Finset.card_univ, card, add_zero, two_mul, add_mul, add_assoc] using hh

lemma norm_mix (p w : Point A Z) (f : p.Sheets → w.Sheets → ℂ)
    (h : ∀ x y, ‖f x y‖ ≤ Real.exp b) :
    ‖mix p w f‖ ≤ Real.exp (Real.log A.deg + b) := by
  let σ : Arch := 1
  have t := (pays_mix (v := .arch σ) p w f h).arch
  rw [Place.log_inv, Place.a_arch, Place.log, Place.abv_arch, map_natCast,
    Complex.norm_natCast] at t
  exact t.trans (Real.exp_le_exp.mpr (by linarith))

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Analyticity
section

/-! # Analytic laws of sheetTransport, and analytic variation of exactTransport -/

noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

namespace Build
variable [Fintype Z] [DecidableEq Z]

lemma analytic_exactTransport (p q : Point A Z) (D : ℕ) {z : ℂ}
    (hz : segment ℝ q.z z ⊆ Base L) :
    AnalyticAt ℂ (fun t => exactTransport p (q.move t) D) z := by
  refine Leakage.analyticAt_l2.mpr fun a b => ?_
  simpa using (jet_exactTransport p q D a b analyticAt_const analyticAt_id (seg_self p) hz).1

lemma analytic_sheetTransport (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z)
    {z : ℂ} (hz : segment ℝ w.z z ⊆ Base L) :
    AnalyticAt ℂ (fun t => sheetTransport p q D (w.move t)) z :=
  Leakage.analyticAt_l2.mpr (analytic_air_entry p q D w hz)

lemma analytic_arc (P Q : Vertex A Z) (D : ℕ) {s : ℂ}
    (hP : segment ℝ P.z (P.path s) ⊆ Base L)
    (hQ : segment ℝ Q.z (Q.path s) ⊆ Base L) :
    AnalyticAt ℂ (fun t => exactTransport (P.atZ t) (Q.atZ t) D) s :=
  Leakage.analyticAt_l2.mpr fun a b =>
    (jet_exactTransport _ _ D a b (P.path_analytic s) (Q.path_analytic s) hP hQ).1

lemma laws (hA : 0 < A.deg) : TransportLaws A Z where
  sheetTransport_shift := sheetTransport_shift
  sheetTransport_band p q D w j := wave_band p w q D j 0
  analytic_sheetTransport := analytic_sheetTransport
  principal p q D a b n hn := by
    let f := fun t => sheetTransport p q D (p.move t) a b -
      if a = b.2 then (t-q)^b.1.val else 0
    rw [taylorSeries_comp_const_add 0 p.z f, add_zero]
    exact principal hA p q D a b n hn
  jet p q D a b := by
    rw [taylorSeries_comp_const_add 0 q.z (fun t => sheetTransport p q.z D (q.move t) a.2 b), add_zero]
    exact coeff_exactTransport p q D a b
  analytic_exactTransport := analytic_exactTransport
  exactTransport_band p q D i j := wave_band p q q.z D j i
  trip_band := trip_band

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Galois
section

/-! # Galois covariance -/

noncomputable section

open Equiv
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {L : Curves.Line ℚ}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

open Places

namespace Build
open PowerSeries

lemma lift_coeff (P : Vertex A Z) (x : P.Sheets) (b : A) (n : ℕ) :
    coeff n (lift P.toPoint x P.path 0 b) =
      P.slope ^ n * x.val (A.hasse n b) := by
  let f (z) := Ride P.toPoint x z b
  have hf : AnalyticAt ℂ (fun s => f (P.z + s)) 0 :=
    (show AnalyticAt ℂ f (P.z + 0) by
      rw [add_zero]
      exact analytic_ride P.toPoint x b (seg_self _)).comp
        (f := fun s => P.z + s) (analyticAt_const.add analyticAt_id)
  change coeff n (taylorSeries 0 (fun s => f (P.z + s * P.slope))) = _
  rw [Leakage.coeff_taylor_scale hf, taylorSeries_comp_const_add, add_zero]
  exact congrArg (P.slope ^ n * ·) (by rw [show taylorSeries P.z f = _
    from series_ride _ x b, Cover.coeff_taylor])

lemma series_path (P : Vertex A Z) :
    taylorSeries 0 P.path = C P.z + X * C P.slope := by
  unfold Vertex.path
  rw [taylorSeries_fun_add, taylorSeries_const,
    taylorSeries_fun_mul, taylorSeries_fun_id, taylorSeries_const, map_zero, add_zero]
    <;> fun_prop

private abbrev r (σ : Arch) := σ.toAlgHom.toRingHom

variable {σ : Arch} {e f g : Perm Z} {P P' Q Q' : Vertex A Z}

private abbrev τ (h : Vertex.Mirror σ e f P P') :
    P.Sheets ≃ P'.Sheets :=
  A.mapFiberOf (r σ) (Subsingleton.elim _ _) h.1

private lemma map_lift (h : Vertex.Mirror σ e f P P') (x : P.Sheets) :
    map (r σ) ∘ lift P.toPoint x P.path 0 =
      lift P'.toPoint (τ h x) P'.path 0 := by
  funext b
  ext n
  rw [Function.comp_apply, coeff_map, lift_coeff, lift_coeff, map_mul, map_pow]
  rw [show r σ P.slope = _ from h.2.1]
  erw [τ, Cover.mapFiberOf_apply]

private lemma map_path (h : Vertex.Mirror σ e f P P') :
    map (r σ) (taylorSeries 0 P.path) = taylorSeries 0 P'.path := by
  rw [series_path, series_path, map_add, map_mul, map_X, map_C, map_C]
  rw [show r σ P.slope = _ from h.2.1, show r σ P.z = _ from h.1]

private lemma map_curl (hp : Vertex.Mirror σ e f P P')
    (hq : Vertex.Mirror σ e g Q Q') (x : P.Sheets) (y : Q.Sheets) (D j i n) :
    r σ (coeff n (curl P Q D j i x y)) =
      coeff n (curl P' Q' D j i (τ hp x) (τ hq y)) := by
  rw [← coeff_map, curl, map_join, map_lift hp, map_lift hq, map_path hq]
  rfl

private lemma mark (h : Vertex.Mirror σ e f P P') (x : P.Sheets) :
    P'.mark (τ h x) = f * P.mark x * e⁻¹ := by
  rw [h.2.2 x (τ h x) (fun a => by erw [τ, Cover.mapFiberOf_apply]; rfl)]
  group

lemma mirror_entry [DecidableEq Z]
    (hp : Vertex.Mirror σ e f P P') (hq : Vertex.Mirror σ e g Q Q')
    (D M : ℕ) (i j : Fin D) (a b : Z) :
    Polynomial.map σ.toAlgHom.toRingHom (trip P Q D M (i,a) (j,b)) =
      trip P' Q' D M (i,g a) (j,f b) := by
  ext n
  rw [Polynomial.coeff_map]
  by_cases hn : n ≤ M
  · rw [trip_coeff _ _ _ _ hn, trip_coeff _ _ _ _ hn, mix_apply, mix_apply,
      map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Fintype.sum_equiv (τ hp) _ _ fun x => ?_
    rw [map_sum]
    refine Fintype.sum_equiv (τ hq) _ _ fun y => ?_
    rw [map_mul, map_curl hp hq, mark hp, mark hq, relabel_entry]
    simp [Equiv.pmat_apply]
  · replace hn := Nat.lt_of_not_le hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((trip_degree ..).trans_lt hn),
        Polynomial.coeff_eq_zero_of_natDegree_lt ((trip_degree ..).trans_lt hn), map_zero]

lemma mirror [DecidableEq Z]
    (hp : Vertex.Mirror σ e f P P') (hq : Vertex.Mirror σ e g Q Q')
    (D M : ℕ) :
    Matrix.reindex (Equiv.prodCongr (.refl _) g) (Equiv.prodCongr (.refl _) f)
      ((trip P Q D M).map (Polynomial.map σ.toAlgHom.toRingHom)) =
        trip P' Q' D M := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  simpa using mirror_entry hp hq D M i j (g.symm a) (f.symm b)

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Growth
section

/-! # Global growth of sheetTransport -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves PowerSeries Real Metric

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

variable {H J B : ℝ}

lemma Core.seg {z w : ℂ} (h : Core L H z) (hw : dist w z ≤ Real.exp (-(H+1))) :
    segment ℝ z w ⊆ Base L :=
  ((convex_ball z _).segment_subset (mem_ball_self (exp_pos _))
    (hw.trans_lt (exp_lt_exp.mpr (by linarith)))).trans h.ball

lemma core_compact_pt (A : Cover L) (J : ℝ) :
    IsCompact {x : A.Pt (algebraMap k ℂ) | Core L J (A.z x)} := by
  have h : IsCompact {z : Base L | Core L J z} := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    convert Core.compact L J using 1
    ext
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy, fun hz => ⟨⟨_,Core.mem hz⟩,hz,rfl⟩⟩
  exact (A.isProperMap_proj _).isCompact_preimage h

namespace Build

lemma le_exp (x : ℝ) : x ≤ Real.exp x := by linarith [add_one_le_exp x]

lemma cap (J : ℝ) {ι : Type*} [Fintype ι] (basis : ι → A) :
    ∃ B, 0 ≤ B ∧ ∀ x : A.Pt (algebraMap k ℂ), Core L J (A.z x) →
      ∀ i, ‖x (basis i)‖ ≤ Real.exp B := by
  obtain ⟨B,h⟩ := (core_compact_pt A J).exists_bound_of_continuousOn
    (continuous_pi fun i => Sol.continuous_apply (basis i)).continuousOn
  exact ⟨max B 0, le_max_right .., fun x hx i => (norm_le_pi_norm (fun i => x (basis i)) i).trans
    ((h x hx).trans ((le_max_left ..).trans (le_exp _)))⟩

lemma double {x : ℝ} : Real.exp x + Real.exp x ≤ Real.exp (x+1) := by
  rw [← mul_two, exp_add]
  gcongr
  linarith [add_one_le_exp 1]

lemma dist_exp {z w : ℂ} {x : ℝ} (hz : ‖z‖ ≤ Real.exp x) (hw : ‖w‖ ≤ Real.exp x) :
    dist z w ≤ Real.exp (x+1) := by
  rw [dist_eq_norm]
  exact (norm_sub_le ..).trans ((add_le_add hz hw).trans double)

lemma norm_slot (p : Point A Z) (x : p.Sheets) (b : A) (q : ℂ)
    (hH : 0 ≤ H) (hp : Core L H p.z) (hq : ‖q‖ ≤ Real.exp H)
    (hc : ∀ y : A.Pt (algebraMap k ℂ), Core L (H+1) (A.z y) → ‖y b‖ ≤ Real.exp B)
    (j r : ℕ) :
    ‖slot x.val b q j r‖ ≤ Real.exp (B + j*(H+1+1) + r*(H+1)) := by
  have h : Disk p.z (H+1) (B + j*(H+1+1)) (fun z => Ride p x z b * (z-q)^j) := by
    intro z hz
    have hw := hp.near hH hz
    refine ⟨(analytic_ride p x b (hp.seg hz)).mul (by fun_prop), ?_⟩
    rw [norm_mul, norm_pow, ← dist_eq_norm, exp_add B, exp_nat_mul]
    gcongr
    · exact hc _ (by rw [Ride, A.z_directSection x hw.mem]; exact hw)
    · exact dist_exp hw.1 (hq.trans (by gcongr; linarith))
  have t := h.cauchy r
  rw [tcoeff_scalar, taylorSeries_fun_mul (analytic_ride p x b (seg_self _)),
    series_ride, taylorSeries_fun_pow, taylorSeries_fun_sub, taylorSeries_fun_id,
    taylorSeries_const, add_sub_assoc, ← map_sub] at t
  · rw [slot, x.property]; exact t
  all_goals fun_prop

lemma norm_sum_exp {ι : Type*} {s : Finset ι} {f : ι → ℂ}
    (h : ∀ i ∈ s, ‖f i‖ ≤ Real.exp B) :
    ‖∑ i ∈ s, f i‖ ≤ Real.exp (s.card + B) := by
  refine (norm_sum_le_of_le _ h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, exp_add]
  gcongr
  exact le_exp _

lemma pow_max {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (h : m ≤ n) :
    x^m ≤ max 1 (x^n) := by
  rcases le_total x 1 with hx'|hx'
  · exact (pow_le_one₀ hx hx').trans (le_max_left ..)
  · exact (pow_le_pow_right₀ hx' h).trans (le_max_right ..)

variable [Fintype Z] [DecidableEq Z]

structure GrowthBound (A : Cover L) (Z : Type u) [Fintype Z] [DecidableEq Z] (H J B : ℝ) : Prop where
  nonneg : 0 ≤ B
  one_le : 1 ≤ H
  bound {p : Point A Z} {q : ℂ} (D : ℕ) {w : Point A Z}
      (hp : Core L H p.z) (hq : ‖q‖ ≤ Real.exp H) (hw : Core L J w.z) :
    ‖sheetTransport p q D w‖ ≤ Real.exp (B + 20*H*D) * max 1 (dist w.z p.z ^ (2*D))

omit [Fintype Z] in
lemma sheetTransport_col (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z) (j : Fin D) :
    (sheetTransport p q D w).submatrix id (Prod.mk j) =
      mix p w (fun x y => sheet x.val y.val q D j 0) := rfl

lemma sky (A : Cover L) (H J : ℝ) (hH : 1 ≤ H) :
    ∃ B, 0 ≤ B ∧ ∀ (Z : Type u) [Fintype Z] [DecidableEq Z], GrowthBound A Z H J B := by
  obtain ⟨S,hS,cS⟩ := cap (H+1) (A.traceDual A.basis)
  obtain ⟨T,hT,cT⟩ := cap J A.basis
  let B := max (log A.deg + A.deg + S + T) 0
  refine ⟨B, le_max_right .., fun Z _ _ => ⟨le_max_right ..,hH,?_⟩⟩
  intro p q D w hp hq hw
  let d := log (max 1 (dist w.z p.z ^ (2*D)))
  have hd : Real.exp d = max 1 (dist w.z p.z ^ (2*D)) := exp_log (by positivity)
  have est (x : p.Sheets) (y : w.Sheets) (j : Fin D) (b : Fin A.deg) (r : ℕ) (hr : r < 2*D) :
      ‖slot x.val (A.traceDual A.basis b) q j r *
        slot y.val (A.basis b) (A.z x.val) r 0‖ ≤ Real.exp ((S+10*H*D)+(T+d)) := by
    rw [norm_mul, exp_add]; gcongr
    · refine (norm_slot p x _ q (by linarith) hp hq (fun a ha => cS a ha b) j r).trans ?_
      have hj : (j.val : ℝ) < D := by exact_mod_cast j.isLt
      have : (r : ℝ) < 2*D := by exact_mod_cast hr
      rw [exp_le_exp]
      nlinarith only [this, hj, hH, Nat.cast_nonneg (α := ℝ) D]
    · rw [slot_eq, seat_zero, show y.val A.t = w.z from y.property, x.property,
        norm_mul, norm_pow, ← dist_eq_norm, exp_add, hd]
      exact mul_le_mul (cT _ (by rw [y.property]; exact hw) b)
        (pow_max dist_nonneg hr.le) (by positivity) (by positivity)
  have est' (x : p.Sheets) (y : w.Sheets) (j : Fin D) :
      ‖sheet x.val y.val q D j 0‖ ≤ Real.exp (A.deg + (2*D + ((S+10*H*D)+(T+d)))) := by
    simpa only [sheet, Finset.card_univ, Finset.card_range, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat] using norm_sum_exp (s := Finset.univ) fun b _ =>
        norm_sum_exp fun r hr => est x y j b r (Finset.mem_range.mp hr)
  refine (norm_cols_exp (T := sheetTransport p q D w) fun j =>
    (congrArg norm (sheetTransport_col p q D w j)).le.trans (norm_mix p w _ (fun x y => est' x y j))).trans ?_
  rw [← hd, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) D),
    Nat.cast_nonneg (α := ℝ) D,
    show log A.deg + A.deg + S + T ≤ B from le_max_left ..]

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.LocalBounds
section

/-! # Local bounds, truncated series at a place -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

universe u

open Curves PowerSeries Places Real

variable {L : Curves.Line ℚ} {A : Cover L} {Z : Type u}
variable {v : Place} {b c h : ℝ} {M : ℕ}

def Safe (v : Place) (M : ℕ) (b : ℝ) (f : ℂ⟦X⟧) : Prop :=
  ∀ n ≤ M, v.abv (coeff n f) ≤ Real.exp b

lemma log_nat (n : ℕ) : log n ≤ (n : ℝ) := by
  obtain rfl|hn := n.eq_zero_or_pos
  · simp
  · linarith [log_le_sub_one_of_pos (show (0:ℝ) < n by positivity)]

lemma log_succ (n : ℕ) : log ((n:ℝ)+1) ≤ n := by
  linarith [log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)]

namespace Safe
variable {f g : ℂ⟦X⟧}

lemma mono (hf : Safe v M b f) (le : b ≤ c) : Safe v M c f :=
  fun n hn => (hf n hn).trans (exp_le_exp.mpr le)

lemma zero : Safe v M b 0 := fun n _ => by rw [map_zero, map_zero]; positivity

lemma neg (hf : Safe v M b f) : Safe v M b (-f) :=
  fun n hn => by rw [map_neg, AbsoluteValue.map_neg]; exact hf n hn

lemma add (hf : Safe v M b f) (hg : Safe v M b g) :
    Safe v M (b+v.a) (f+g) := by
  intro n hn
  rw [map_add]
  refine (v.add_le (hf n hn) (hg n hn)).trans ?_
  have h : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h v.a_nonneg]

lemma sub (hf : Safe v M b f) (hg : Safe v M b g) :
    Safe v M (b+v.a) (f-g) := sub_eq_add_neg f g ▸ hf.add hg.neg

lemma mul_X (hf : Safe v M b f) : Safe v M b (f*X) := by
  intro n hn
  cases n with
  | zero =>
    simp [coeff_zero_eq_constantCoeff, exp_nonneg]
  | succ n =>
    rw [coeff_succ_mul_X]
    exact hf n (by omega)

lemma mul_C (hf : Safe v M b f) {z : ℂ} (hz : v.abv z ≤ Real.exp h) :
    Safe v M (b+h) (f*C z) :=
  fun n hn => by rw [coeff_mul_C]; exact v.mul_le (hf n hn) hz

lemma mul_path (hf : Safe v M b f) {P : Vertex A Z}
    (hz : v.abv P.z ≤ Real.exp h) (hs : v.abv P.slope ≤ Real.exp h) :
    Safe v M (b+h+v.a) (f * taylorSeries 0 P.path) := by
  rw [series_path, mul_add, ← mul_assoc]
  exact (hf.mul_C hz).add (hf.mul_X.mul_C hs)

lemma sum {ι : Type*} {s : Finset ι} {F : ι → ℂ⟦X⟧}
    (h : ∀ i ∈ s, Safe v M b (F i)) :
    Safe v M (v.a*s.card + b) (∑ i ∈ s, F i) := by
  intro n hn
  rw [map_sum]
  refine (v.sum_le (fun i hi => h i hi n hn)).trans ?_
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (log_nat s.card) v.a_nonneg]

lemma mul (hf : Safe v M b f) (hg : Safe v M c g) :
    Safe v M (v.a*M + (b+c)) (f*g) := by
  intro n hn
  rw [coeff_mul]
  refine (v.sum_le (r := b+c) (fun i hi => ?_)).trans ?_
  · have : i.1+i.2=n := by simpa using hi
    exact v.mul_le (hf i.1 (by omega)) (hg i.2 (by omega))
  · rw [exp_le_exp, Finset.Nat.card_antidiagonal]
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((log_succ _).trans (by exact_mod_cast hn)) v.a_nonneg) le_rfl

end Safe

lemma choose_le (v : Place) (n k : ℕ) :
    v.abv (n.choose k) ≤ Real.exp (n*v.a) := by
  by_cases e : n.choose k = 0
  · simp [e,exp_nonneg]
  have h := v.int_le (n.choose k)
  push_cast at h
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at h
  refine h.trans ?_
  have c : (n.choose k : ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n k
  rw [exp_le_exp, mul_comm _ v.a]
  refine mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (by positivity)).mpr ?_) v.a_nonneg
  rw [← mul_one (n : ℝ), exp_nat_mul]
  exact c.trans (pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _)

lemma power_le {x : ℂ} (hx : v.abv x ≤ Real.exp h) (n : ℕ) :
    v.abv (x^n) ≤ Real.exp (n*h) := by
  rw [map_pow, exp_nat_mul]
  exact pow_le_pow_left₀ (AbsoluteValue.nonneg ..) hx _

lemma lift_t (P : Vertex A Z) (x : P.Sheets) :
    lift P.toPoint x P.path 0 A.t = taylorSeries 0 P.path := by
  apply taylorSeries_congr
  have h : P.path 0 ∈ Base L := P.path_zero.symm ▸ P.base.property
  exact ((P.path_analytic 0).continuousAt.eventually ((isOpen_U _).eventually_mem h)).mono
    fun z hz => A.z_directSection x hz

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.DiskBounds
section

/-! # Local estimates via disks -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves PowerSeries Real Metric

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

variable {H J B : ℝ}

namespace Build

lemma hd_mul {H : ℝ} (h : 1 ≤ H) (D : ℕ) : D ≤ H*(D : ℝ) :=
  le_mul_of_one_le_left (by positivity) h

variable [Fintype Z] [DecidableEq Z] {p w : Point A Z} {q : ℂ}

lemma GrowthBound.disk (s : GrowthBound A Z H J B) (hJ : H+1 ≤ J)
    (hp : Core L H p.z) (hq : ‖q‖ ≤ Real.exp H) (D : ℕ) (hw : Core L H w.z) :
    Disk w.z (H+1) (B+30*H*D) (fun z => sheetTransport p q D (w.move z)) := by
  intro z hz
  refine ⟨analytic_sheetTransport _ _ _ _ (hw.seg hz), ?_⟩
  have hH := s.one_le
  have ht := hw.near (by linarith) hz
  refine (s.bound D hp hq (w := w.move z)
    (by rw [w.move_z ht.mem]; exact ht.mono hJ)).trans ?_
  have h : dist z p.z ≤ Real.exp (H+1+1) :=
    dist_exp ht.1 (hp.mono (by linarith)).1
  rw [w.move_z ht.mem]
  calc
    _ ≤ Real.exp (B+20*H*D) * Real.exp (H+1+1) ^ (2*D) := by
        gcongr
        exact max_le (one_le_pow₀ (one_le_exp_iff.mpr (by linarith)))
          (pow_le_pow_left₀ dist_nonneg h _)
    _ ≤ _ := by
        rw [← exp_nat_mul, ← exp_add, exp_le_exp]
        push_cast
        linarith [hd_mul hH D]

lemma rows_disk {D : ℕ} {c : ℂ} {r b : ℝ}
    {T : Matrix (Fin D × Z) (Fin D × Z) ℂ}
    {f : ℂ → Matrix Z (Fin D × Z) ℂ}
    (hr : 0 ≤ r) (h : Disk c r b f)
    (he : ∀ (i j : Fin D × Z), coeff i.1.val (taylorSeries c (fun z => f z i.2 j)) = T i j) :
    ‖T‖ ≤ Real.exp (D + (b + D*r)) := by
  refine norm_rows_exp (fun i => ?_)
  have e : tcoeff f c i.val = T.submatrix (Prod.mk i) id := by
    ext a j
    rw [tcoeff_apply h.analytic]
    exact he (i,a) j
  rw [← e]
  refine (h.cauchy _).trans ?_
  gcongr
  exact i.isLt.le

lemma GrowthBound.norm_trip (s : GrowthBound A Z H J B) (hJ : H+1 ≤ J)
    (hp : Core L H p.z) (hw : Core L H w.z) (D : ℕ) :
    ‖exactTransport p w D‖ ≤ Real.exp (B+40*H*D) := by
  have hH := s.one_le
  refine (rows_disk (by linarith) (s.disk hJ hp hw.1 D hw) (coeff_exactTransport p w D)).trans ?_
  rw [exp_le_exp]
  linarith [hd_mul hH D]

end Build

lemma Vertex.win {P : Vertex A Z} (hH : 1 ≤ H)
    (hp : Core L H P.z) (hp' : ‖P.slope‖ ≤ Real.exp H)
    {s} (hs : ‖s‖ ≤ Real.exp (-(4*H))) :
    Core L (H+1) (P.atZ s).z ∧ segment ℝ P.z (P.path s) ⊆ Base L := by
  have h : dist (P.path s) P.z ≤ Real.exp (-(H+1)) := by
    rw [dist_eq_norm, path, add_sub_cancel_left, norm_mul]
    refine (mul_le_mul hs hp' (norm_nonneg _) (exp_nonneg _)).trans ?_
    rw [← exp_add, exp_le_exp]; linarith
  have k := hp.near (by linarith) h
  rw [show P.atZ s = P.move (P.path s) from rfl, P.move_z k.mem]
  exact ⟨k,hp.seg h⟩

namespace Build.GrowthBound
variable [Fintype Z] [DecidableEq Z] {P Q : Vertex A Z}

lemma arc (u : GrowthBound A Z (H+1) J B) (hJ : H+1+1 ≤ J) (hH : 1 ≤ H)
    (hp : Core L H P.z) (hq : Core L H Q.z)
    (hp' : ‖P.slope‖ ≤ Real.exp H) (hq' : ‖Q.slope‖ ≤ Real.exp H)
    (D M : ℕ) {S : ℝ} (hS : 10*H ≤ S) {s} (hs : ‖s‖ ≤ Real.exp (-S)) :
    ‖(trip P Q D M).map (Polynomial.eval s) - exactTransport (P.atZ s) (Q.atZ s) D‖ ≤
      Real.exp (B+100*H*D + (5*H-S)*(M+1)) := by
  let f z := exactTransport (P.atZ z) (Q.atZ z) D
  have h : Disk 0 (4*H) (B+40*(H+1)*D) f := by
    intro z hz
    rw [dist_zero_right] at hz
    have a := Vertex.win hH hp hp' hz
    have b := Vertex.win hH hq hq' hz
    exact ⟨analytic_arc _ _ _ a.2 b.2,u.norm_trip hJ a.1 b.1 D⟩
  have e : (trip P Q D M).map (Polynomial.eval s) =
      ∑ k ∈ Finset.range (M+1), (s-0)^k • tcoeff f 0 k := by
    ext i j
    rw [Matrix.map_apply, Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le (trip_degree ..)), Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [trip, Matrix.of_apply, coeff_trunc, ite_eq_left (Finset.mem_range.mp hk),
        Matrix.smul_apply, tcoeff_apply h.analytic, smul_eq_mul, sub_zero]
    exact mul_comm ..
  rw [e]
  refine (h.tail (s := S) (by linarith) (by rwa [dist_zero_right]) (M+1)).trans ?_
  rw [exp_le_exp]
  push_cast
  linarith [hd_mul hH D, hd_mul hH M]

end Build.GrowthBound
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Truncation
section

/-! # Local cost of the Taylor-truncated gate -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

universe u

open Curves PowerSeries Places Real

variable {L : Curves.Line ℚ} {A : Cover L} {Z : Type u}
variable {v : Place} {b c h : ℝ} {M : ℕ}

/-- Sections used in our gates. -/
def wing (A : Cover L) : (Fin A.deg ⊕ Fin A.deg) → A :=
  Sum.elim (A.traceDual A.basis) A.basis

/-- Input estimates at one end of the step.
`h` is the local cost per Taylor order; `b` a surcharge
allowed more dependence on the cover. -/
structure Spot (v : Place) (P : Vertex A Z) (h b : ℝ) : Prop where
  fee : v.a ≤ h
  z : v.abv P.z ≤ Real.exp h
  slope : v.abv P.slope ≤ Real.exp h
  slots (i) (x : P.Sheets) (n : ℕ) :
    v.abv (x.val (A.hasse n (wing A i))) ≤ Real.exp (b+n*h)
  deg : v.a * A.deg ≤ b
  inv : v.log ((A.deg : ℂ)⁻¹) ≤ b

variable {P Q : Vertex A Z}
namespace Spot

lemma nonneg (p : Spot v P h b) : 0 ≤ h := v.a_nonneg.trans p.fee

lemma surcharge (p : Spot v P h b) : 0 ≤ b :=
  (mul_nonneg v.a_nonneg (Nat.cast_nonneg _)).trans p.deg

lemma mono (p : Spot v P h b) {h' b'} (hh : h ≤ h') (hb : b ≤ b') : Spot v P h' b' where
  fee := p.fee.trans hh
  z := p.z.trans (exp_le_exp.mpr hh)
  slope := p.slope.trans (exp_le_exp.mpr hh)
  slots i x n := (p.slots i x n).trans (by gcongr)
  deg := p.deg.trans hb
  inv := p.inv.trans hb

lemma abv_lift (p : Spot v P h b) (x : P.Sheets) (w) (i n : ℕ) :
    v.abv (coeff n (lift P.toPoint x P.path 0 (A.hasse i (wing A w)))) ≤
      Real.exp (b+3*(n+i)*h) := by
  rw [lift_coeff, Cover.hasse_hasse, map_mul x.val, map_natCast]
  refine (v.mul_le (power_le p.slope _) (v.mul_le (choose_le ..) (p.slots _ _ _))).trans ?_
  rw [exp_le_exp, Nat.cast_add]
  linarith [mul_nonneg (Nat.cast_nonneg i) p.nonneg,
    mul_le_mul_of_nonneg_left p.fee (show (0:ℝ) ≤ n+i by positivity)]

lemma safe_seat (p : Spot v P h b) (q : Spot v Q h b)
    (M K : ℕ) (x : P.Sheets) (w) (j : ℕ) {i : ℕ} (hi : i ≤ K) :
    Safe v M (b+3*(M+K)*h + 4*j*h)
      (seat (lift P.toPoint x P.path 0) (wing A w) (taylorSeries 0 Q.path) j i) := by
  induction j generalizing i with
  | zero =>
    rw [seat_base]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    intro n hn
    have := p.nonneg
    exact (p.abv_lift _ _ _ _).trans (by gcongr)
  | succ j ih =>
    rw [seat_rec, lift_t, mul_sub]
    have r := ((ih hi).mul_path p.z p.slope).sub ((ih hi).mul_path q.z q.slope)
    refine (Safe.add ?_ r).mono ?_
    · split
      · exact (ih (by omega)).mono (by linarith [p.nonneg,v.a_nonneg])
      · exact Safe.zero
    · push_cast
      linarith [p.fee]

lemma safe_seat' (p : Spot v P h b) (q : Spot v Q h b)
    (M D : ℕ) (x : P.Sheets) (w) {j i : ℕ} (hj : j ≤ 2*D) (hi : i ≤ 2*D) :
    Safe v M (b+20*(D+M)*h)
      (seat (lift P.toPoint x P.path 0) (wing A w) (taylorSeries 0 Q.path) j i) := by
  refine (p.safe_seat q M _ x w j hi).mono ?_
  have hj' : (j : ℝ) ≤ 2*D := by exact_mod_cast hj
  push_cast
  linarith [mul_le_mul_of_nonneg_right hj' p.nonneg, mul_nonneg (Nat.cast_nonneg D) p.nonneg,
    mul_nonneg (Nat.cast_nonneg M) p.nonneg]

lemma fee_mul (p : Spot v P h b) (n : ℕ) : 0 ≤ v.a*n ∧ v.a*n ≤ h*n :=
  ⟨mul_nonneg v.a_nonneg (by positivity), mul_le_mul_of_nonneg_right p.fee (by positivity)⟩

lemma safe_curl (p : Spot v P h b) (q : Spot v Q h b)
    (M D : ℕ) (j i : Fin D) (x : P.Sheets) (y : Q.Sheets) :
    Safe v M (3*b+50*(D+M)*h) (curl P Q D j i x y) := by
  have hj : j.val ≤ 2*D := by omega
  have hi : i.val ≤ 2*D := by omega
  simp only [curl, join, lift_t]
  have t := Safe.sum (s := Finset.univ) fun w _ =>
    Safe.sum (s := Finset.range (2*D)) fun r hr =>
      (p.safe_seat' q M D x (.inl w) hj (Finset.mem_range.mp hr).le).mul
        (q.safe_seat' p M D y (.inr w) (Finset.mem_range.mp hr).le hi)
  simp only [Finset.card_range, Finset.card_univ, Fintype.card_fin, wing,
    Sum.elim_inl, Sum.elim_inr, Nat.cast_mul, Nat.cast_ofNat] at t
  exact t.mono (by linarith [p.deg,p.fee_mul M,p.fee_mul D])

open MatrixHeight
variable [Fintype Z] [DecidableEq Z]

lemma trip_coeff_pays (p : Spot v P h b) (q : Spot v Q h b)
    (D M : ℕ) {n : ℕ} (hn : n ≤ M) :
    LocalBound v (6*b+60*(D+M)*h) ((trip P Q D M).map fun r => r.coeff n) := by
  let c := v.log ((A.deg : ℂ)⁻¹) +
    (2*log A.deg * v.a + (3*b+50*(D+M)*h))
  refine (pays_blocks (b := c) (fun i j => ?_)).mono ?_
  · let f x y := coeff n (curl P Q D j i x y)
    have e : ((trip P Q D M).map fun r => r.coeff n).submatrix (Prod.mk i) (Prod.mk j) =
        mix P.toPoint Q.toPoint f :=
      Matrix.ext fun a d => trip_coeff P Q D M hn (i,a) (j,d)
    rw [e]
    exact pays_mix _ _ _ fun x y => p.safe_curl q M D j i x y n hn
  · dsimp [c]
    linarith [p.inv,p.deg,p.fee_mul D,p.fee_mul M,
      mul_le_mul_of_nonneg_left (log_nat A.deg) v.a_nonneg]

lemma pays (p : Spot v P h b) (q : Spot v Q h b) (D M : ℕ) :
    LocalPolyBound v M (6*b+100*(D+M)*h) (trip P Q D M) := by
  refine (LocalPolyBound.of_coeff (trip_degree P Q D M)
    (fun _ => p.trip_coeff_pays q D M)).mono le_rfl ?_
  linarith [mul_le_mul_of_nonneg_left (log_succ M) v.a_nonneg,
    p.fee_mul D,p.fee_mul M]

end Spot
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Approximation
section

/-! # Accuracy on very short steps; TransportEstimates -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves PowerSeries Real Metric

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Curves.Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

variable {H J B : ℝ}

namespace Build

variable [Fintype Z] [DecidableEq Z]

def bar (Z : Type u) [DecidableEq Z] (D : ℕ) (q z : ℂ) : Matrix Z (Fin D × Z) ℂ :=
  .of fun a j => if a = j.2 then (z-q)^j.1.val else 0

lemma norm_bar (D : ℕ) {q z : ℂ} (h : dist z q ≤ 1) :
    ‖bar Z D q z‖ ≤ Real.exp D := by
  rw [← add_zero (D : ℝ)]
  refine norm_cols_exp fun j => ?_
  have e : (bar Z D q z).submatrix id (Prod.mk j) =
      (z-q)^j.val • (1 : Matrix Z Z ℂ) := by
    ext; simp [bar, Matrix.one_apply]
  rw [e, norm_smul, norm_pow, ← dist_eq_norm, exp_zero]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ dist_nonneg h)).trans
      Matrix.l2_opNorm_one_le

lemma analytic_bar (D : ℕ) (q z : ℂ) : AnalyticAt ℂ (bar Z D q) z := by
  refine Leakage.analyticAt_l2.mpr fun i j => ?_
  simp only [bar, Matrix.of_apply]
  split_ifs <;> fun_prop

variable {p q : Point A Z}

def gap (p q : Point A Z) (D : ℕ) (z : ℂ) :=
  sheetTransport p q.z D (p.move z) - bar Z D q.z z

open Filter
lemma coeff_gap (hq : segment ℝ p.z q.z ⊆ Base L) (he : p.move q.z = q)
    (D : ℕ) (i j : Fin D × Z) :
    coeff i.1.val (taylorSeries q.z (fun z => gap p q D z i.2 j)) =
      (exactTransport p q D - 1) i j := by
  have ev := p.eventually_move_move hq
  rw [he] at ev
  simp only [gap, Matrix.sub_apply]
  rw [taylorSeries_fun_sub (analytic_air_entry _ _ _ _ hq _ _)
    (Leakage.analyticAt_l2.mp (analytic_bar _ _ _) _ _), map_sub, ← coeff_exactTransport]
  apply congrArg₂ (· - ·)
  · rw [taylorSeries_congr (show (fun z => sheetTransport p q.z D (p.move z) i.2 j) =ᶠ[nhds q.z]
         (fun z => sheetTransport p q.z D (q.move z) i.2 j) from ev.mono fun z hz => by simp only [hz])]
  · simp only [bar, Matrix.of_apply]
    split_ifs with h
    · rw [taylorSeries_fun_pow (by fun_prop), taylorSeries_fun_sub_center]
      simp [coeff_X_pow, Matrix.one_apply, Prod.ext_iff, h, Fin.ext_iff]
    · simp [Prod.ext_iff, h]

lemma GrowthBound.short (hA : 0 < A.deg) (u : GrowthBound A Z (H+1) J B)
    (hJ : H+1+1 ≤ J) (hH : 1 ≤ H)
    (hp : Core L H p.z) (hq : dist q.z p.z ≤ Real.exp (-1000*H))
    (he : p.move q.z = q) (D : ℕ) :
    ‖exactTransport p q D - 1‖ ≤ Real.exp (B+2 - H*D) := by
  have hp' := hp.mono (show H ≤ H+1 by linarith)
  have hq' : dist q.z p.z ≤ Real.exp (-(H+1)) :=
    hq.trans (by rw [exp_le_exp]; linarith)
  have h : Disk p.z (H+1+1) (B+30*(H+1)*D+1) (gap p q D) := by
    intro z hz
    obtain ⟨ha,hb⟩ := u.disk hJ hp' (hp.near (by linarith) hq').1 D hp' z hz
    refine ⟨ha.sub (analytic_bar ..),
      (norm_sub_le ..).trans ((add_le_add hb ((norm_bar D ?_).trans ?_)).trans double)⟩
    · refine (dist_triangle z p.z q.z).trans ?_
      rw [dist_comm p.z q.z]
      have hz' : dist z p.z ≤ Real.exp (-(H+1)) := hz.trans (by rw [exp_le_exp]; linarith)
      exact (add_le_add hz' hq').trans (double.trans (exp_le_one_iff.mpr (by linarith)))
    · rw [exp_le_exp]
      linarith [hd_mul hH D,u.nonneg]
  have hv (k : ℕ) (hk : k < 2*D) : tcoeff (gap p q D) p.z k = 0 := by
    ext a b
    rw [tcoeff_apply h.analytic]
    exact principal hA p q.z D a b k hk
  have h2 : Disk q.z (1000*H) (B+2 - 1500*H*D) (gap p q D) := by
    intro z hz
    rw [← neg_mul] at hz
    have dz : dist z p.z ≤ Real.exp (-(999*H)) := (dist_triangle ..).trans
      ((add_le_add hz hq).trans (double.trans (exp_le_exp.mpr (by linarith))))
    refine ⟨(h z (dz.trans (exp_le_exp.mpr (by linarith)))).1,
      (h.high (by linarith) dz _ hv).trans ?_⟩
    rw [exp_le_exp]
    push_cast
    linarith [hd_mul hH D]
  refine (rows_disk (by linarith) h2 (coeff_gap (hp.seg hq') he D)).trans ?_
  rw [exp_le_exp]
  linarith [hd_mul hH D]

end Build
open Build

theorem TransportEstimates.of_estimates : TransportEstimates.{u} where
  laws hA := Build.laws hA
  bounds {k _ _ L A} hA H J hH := by
    obtain ⟨B,hB,s⟩ := sky.{u} A (H+1) (max J (H+1+1)) (by linarith)
    refine ⟨B+2,by positivity, fun Z _ _ => ?_⟩
    have e : H ≤ H+1 := by linarith
    specialize s Z
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q D w hp hq hw
      refine (s.bound D (hp.mono e) (hq.trans (exp_le_exp.mpr e))
        (hw.mono (le_max_left ..))).trans ?_
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hd_mul hH D]))
        (by positivity)
    · intro p q D hp hq
      refine (s.norm_trip (le_max_right ..) (hp.mono e) (hq.mono e) D).trans ?_
      rw [exp_le_exp]
      linarith [hd_mul hH D]
    · intro p q D hp hq he
      exact s.short hA (le_max_right ..) hH hp hq he D
    · intro P Q D M hp hq hp' hq' S hS z hz
      refine (s.arc (le_max_right ..) hH hp hq hp' hq' D M hS hz).trans ?_
      rw [exp_le_exp]
      linarith [hd_mul hH D]

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Spectrum
section

/-! # Local spectral estimates and height cost -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

open Curves Places Real

universe u
variable {L : Curves.Line ℚ} {A : Cover L} {Z : Type u}
variable {g : ℕ} {b c : ℝ}

def ht (x : ℂ) (v : Place) := max (v.log x) 0

lemma ht_nn (x : ℂ) (v : Place) : 0 ≤ ht x v := le_max_right _ _

lemma ht_light (x : ℂ) : Light (ht x) := (LogBoundedOn.log x).max .zero

private lemma onto (v : Place) : Function.Surjective v.hom := by
  cases v with
  | arch σ => exact σ.surjective
  | fin w => exact fun y => ⟨y,rfl⟩

private abbrev inc (v : Place) := v.hom.comp (algebraMap ℚ ℂ)

variable [Cover.SpectralKit]

private lemma db (hg : A.SplittingBudget g) (v : Place) {t : v.Ω}
    (hd : ∀ z, ‖z-t‖ < exp (-c) → L.d.eval₂ (inc v) z ≠ 0) :
    ∃ S W loss, A.DiskBounds (inc v) t (exp (-c)) S W loss ∧
      exp (-(c+2*ht ((g : ℂ)⁻¹) v)) ≤ S := by
  cases v with
  | arch σ =>
    refine ⟨_,_,_,Cover.SpectralKit.diskComplex _ _ (exp_pos _) hd,?_⟩
    rw [exp_le_exp]
    linarith [ht_nn ((g : ℂ)⁻¹) (.arch σ)]
  | fin w =>
    let v := Place.fin w
    have hp : 0 < v.abv g := v.abv.pos_iff.mpr (by exact_mod_cast hg.ne_zero)
    have t' : exp (- ht ((g : ℂ)⁻¹) v) ≤ ‖(g : v.Ω)‖ := by
      rw [← map_natCast v.hom, Place.norm_hom,
        exp_neg, inv_le_comm₀ (exp_pos _) hp, ← map_inv₀]
      exact v.le_exp_max_log _
    refine ⟨_,_,_,Cover.SpectralKit.diskFinite _ _ hg (exp_pos _) hd,?_⟩
    rw [neg_add, ← mul_neg, exp_add, two_mul, exp_add, ← sq]
    gcongr

lemma place_cauchy (hg : A.SplittingBudget g) (v : Place) {t : ℂ}
    (hd : ∀ z, v.abv (z-t) < exp (-c) → pe L z ≠ 0)
    {a : A} (hb : ∀ y : A.Pt (algebraMap ℚ ℂ), v.abv (A.z y - t) < exp (-c) →
      v.abv (y a) ≤ exp b)
    (x : A.Fiber (algebraMap ℚ ℂ) t) (n : ℕ) :
    v.abv (x.val (A.hasse n a)) ≤ exp (b + n*(c+2*ht ((g : ℂ)⁻¹) v)) := by
  have hd' : ∀ z, ‖z - v.hom t‖ < exp (-c) → L.d.eval₂ (inc v) z ≠ 0 := by
    intro z h
    obtain ⟨w,rfl⟩ := onto v z
    rw [← map_sub, Place.norm_hom] at h
    rw [inc, ← Polynomial.hom_eval₂]
    exact (map_ne_zero v.hom).mpr (hd w h)
  have hb' : ∀ y : A.Pt (inc v), ‖A.z y - v.hom t‖ < exp (-c) → ‖y a‖ ≤ exp b := by
    intro y h
    obtain ⟨w,e⟩ := onto v (A.z y)
    rw [← e, ← map_sub, Place.norm_hom] at h
    let z := (A.mapFiber v.hom (x := w) (ι := algebraMap ℚ ℂ)).symm ⟨y,e.symm⟩
    have ez : v.hom (z.val a) = y a := A.mapFiber_symm_apply ..
    rw [← ez, Place.norm_hom]
    exact hb _ (by rwa [z.property])
  obtain ⟨_,_,_,d,k⟩ := db hg v hd'
  have h := d.cauchy (exp_nonneg b) hb' (A.pushFiber v.hom x) n
  rw [Cover.coeff_taylor] at h
  change ‖v.hom (x.val (A.hasse n a))‖ * _ ≤ _ at h
  rw [Place.norm_hom] at h
  set m := c+2*ht ((g : ℂ)⁻¹) v
  apply le_of_mul_le_mul_right _ (show 0 < exp (-m) ^ n by positivity)
  rw [← exp_nat_mul, ← exp_add, show b+n*m+n*-m = b by ring, exp_nat_mul]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_nonneg _) k _) (AbsoluteValue.nonneg ..)).trans h

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Heights
section

/-! # HeightEstimates -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

open Curves Places Real

universe u
variable {L : Curves.Line ℚ} {A : Cover L} {Z : Type u}
variable {g : ℕ} {b c : ℝ}

open MatrixHeight

variable {μ : Law} {P Q : Vertex A Z}

def PaidSpot (μ : Law) (P : Vertex A Z) (C B : ℝ) : Prop :=
  ∃ h b, Light h ∧ Light b ∧ μ.mean h ≤ C ∧ μ.mean b ≤ B ∧
    ∀ v, Spot v P (h v) (b v)

lemma PaidSpot.trip [Fintype Z] [DecidableEq Z]
    (hp : PaidSpot μ P c b) (hq : PaidSpot μ Q c b) (D M : ℕ) :
    MeanPolyBound μ M (6*(b+b)+100*(D+M)*(c+c)) (trip P Q D M) := by
  obtain ⟨h,a,lh,la,mh,ma,p⟩ := hp
  obtain ⟨i,d,li,ld,mi,md,q⟩ := hq
  refine ⟨(fun v => 6*(a v+d v)+100*(D+M)*(h v+i v)), ?_, ?_, ?_, ?_⟩
  · exact ((la.add ld).const_mul _).add ((lh.add li).const_mul _)
  · intro v
    have := (p v).surcharge; have := (q v).surcharge
    have := (p v).nonneg; have := (q v).nonneg
    positivity
  · rw [mean_add, mean_const_mul, mean_const_mul, mean_add, mean_add]
    gcongr
  · intro v
    exact ((p v).mono (le_add_of_nonneg_right (q v).nonneg)
      (le_add_of_nonneg_right (q v).surcharge)).pays
        ((q v).mono (le_add_of_nonneg_left (p v).nonneg)
          (le_add_of_nonneg_left (p v).surcharge)) D M

lemma log_nat_nn (n : ℕ) : 0 ≤ log (n : ℝ) := by
  obtain rfl|hn := n.eq_zero_or_pos
  · simp
  exact log_nonneg (by exact_mod_cast hn)

lemma height_nat (μ : Law) (n : ℕ) : μ.h n ≤ log n := by
  rw [← one_mul (log _), ← μ.mean_a, ← mean_mul_const]
  refine μ.h_le (LogBoundedOn.a.mul_const (log n))
    (fun v => mul_nonneg v.a_nonneg (log_nat_nn n)) ?_
  intro v
  simpa using v.int_le n

lemma height_nat_inv (μ : Law) (n : ℕ) :
    μ.mean (ht ((n:ℂ)⁻¹)) ≤ log n := (μ.h_inv _).le.trans (height_nat ..)

variable [Cover.SpectralKit]

lemma paidSpot (L : Curves.Line ℚ) :
    ∃ C, 1 ≤ C ∧ ∀ A : Cover L,
    ∃ B, 0 ≤ B ∧ ∀ (g : ℕ), A.SplittingBudget g →
      ∀ (μ : Law) (H : ℝ) (Z : Type u) (P : Vertex A Z),
        μ.h P.z ≤ H → μ.h P.slope ≤ H →
        PaidSpot μ P (C*(1+H+log g)) (B*(1+H+log g)) := by
  obtain ⟨r,R⟩ := radius L
  obtain ⟨C,hC,cost⟩ := R.bound
  refine ⟨C+4,by linarith,fun A => ?_⟩
  obtain ⟨e,E,k⟩ := R.uniform (wing A)
  obtain ⟨B,hB,surcharge⟩ := E.bound
  refine ⟨B+2*A.deg, by positivity, ?_⟩
  intro g hg μ H Z P hz hs
  have hH := (μ.h_nonneg P.z).trans hz
  have hn := log_nat_nn g
  refine ⟨(fun v => v.a + ht P.z v + ht P.slope v + (r P.z v + 2*ht ((g:ℂ)⁻¹) v)),
    (fun v => e P.z v + v.a*A.deg + ht ((A.deg:ℂ)⁻¹) v), ?_, ?_, ?_, ?_, ?_⟩
  · exact ((LogBoundedOn.a.add (ht_light _)).add (ht_light _)).add
      ((R.light _).add ((ht_light _).const_mul _))
  · exact ((E.light _).add (LogBoundedOn.a.mul_const _)).add (ht_light _)
  · rw [mean_add, mean_add, mean_add, mean_add, mean_const_mul, μ.mean_a]
    have hc : μ.mean (r P.z) ≤ C * (1+H+log g) :=
      (cost P.z μ).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    change μ.mean (ht P.z) ≤ H at hz
    change μ.mean (ht P.slope) ≤ H at hs
    linarith [height_nat_inv μ g]
  · rw [mean_add, mean_add, mean_mul_const, μ.mean_a]
    have hc : μ.mean (e P.z) ≤ B * (1+H+log g) :=
      (surcharge P.z μ).trans (mul_le_mul_of_nonneg_left (by linarith) hB)
    linarith [(height_nat_inv μ A.deg).trans (log_nat _),
      mul_nonneg (Nat.cast_nonneg A.deg) (add_nonneg hH hn)]
  · intro v
    have := v.a_nonneg; have := ht_nn P.z v; have := ht_nn P.slope v
    have := R.nonneg P.z v; have := ht_nn ((g:ℂ)⁻¹) v
    have := E.nonneg P.z v; have := mul_nonneg v.a_nonneg (Nat.cast_nonneg A.deg)
    have := ht_nn ((A.deg:ℂ)⁻¹) v
    constructor
    · linarith
    · exact (show v.abv P.z ≤ exp (ht P.z v) from v.le_exp_max_log _).trans
        (exp_le_exp.mpr (by linarith))
    · exact (show v.abv P.slope ≤ exp (ht P.slope v) from v.le_exp_max_log _).trans
        (exp_le_exp.mpr (by linarith))
    · intro i x n
      refine (place_cauchy hg v (fun _ h => R.ordinary P.toPoint.good h)
        (fun y h => k _ v y P.toPoint.good h i) x n).trans ?_
      exact exp_le_exp.mpr (add_le_add (by linarith)
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)))
    · linarith
    · exact (le_max_left ..).trans (le_add_of_nonneg_left (by linarith))

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves Build
universe u

theorem HeightEstimates.of_estimates [Cover.SpectralKit] : HeightEstimates.{u} where
  mirror _ := Build.mirror
  height L := by
    obtain ⟨C,hC,k⟩ := paidSpot.{u} L
    refine ⟨200*C, by linarith, fun A _ => ?_⟩
    obtain ⟨B,hB,l⟩ := k A
    refine ⟨12*B,by positivity,?_⟩
    intro g hg μ H Z _ _ P Q hp hp' hq hq' D M
    specialize l g hg μ H Z
    exact ((l P hp hp').trip (l Q hq hq') D M).mono le_rfl (le_of_eq (by ring))

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Holomorphic
section

/-!
# Holomorphic actuators for a cylinder

Interface. HolomorphicGain here is a calibration *ingredient* for the cylinder
rule, not a result claim on its own.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Turn

open CAT Circuit Presentation Leakage
open Filter Metric Set
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w}
variable {P : Pattern w} {B : Broadcast} {A : StateSpace}

/-- Analytic matrix disk with low boundary leakage between specified states.
Leakage's matrix argument is evaluated at a *cloud* circle point near
the nominal circle point. Leakage's state arguments are representatives at
the nominal point. -/
structure Gain (S : Transmission E P B A) (pal : RowMaps E.cold)
    (D : ι → ℕ) [∀ i, NeZero (D i)] (η : ℝ)
    {X : Type} [Alphabet X] (a b : Circle → A X) where
  mat (i : ι) : ℂ → ModeMat (P.block X i) (D i)
  analytic (i : ι) : AnalyticOnNhd ℂ (mat i) (closedBall 0 1)
  moderate (z : ι → ℂ) : (∀ i, ‖z i‖ ≤ 1) → Moderate w (fun i => mat i (z i))
  center (i : ι) : mat i 0 = 1
  boundary (p : Circle) (x y : ℕ → E (P.block X))
    (hx : UL.Lim x (S.stone 0 (a p))) (hy : UL.Lim y (S.stone 0 (b p))) :
    ∃ s ∈ 𝓝 p, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ z : ι → Circle,
      (∀ᶠ i in w.U, z i ∈ s) →
      pal.modeLeak (mode w D) (fun i => mat i (z i)) (x n) (y n) ≤ 10^6 * η

/-- Assembly node. Holomorphic actuators from sample at u to sample at v
with the leakage property. Use ErrorBudget as in the Leakage theorem. -/
def HolomorphicGain : Prop :=
  ∀ (ω : ℝ), 0 < ω → ∃ M : ℝ, 1 ≤ M ∧
  ∀ {H η t T C ζ τ d : ℝ}, 4 ≤ H → ErrorBudget η t T C ζ τ ω → d ≤ τ / 4 →
  ∀ {ι : Type} {w : ThermalScale ι} (D : ι → ℕ) [∀ i, NeZero (D i)], Tuned w D η H →
  ∀ {E : ThermalSystem w} {P : Pattern w} {B : Broadcast} {A : StateSpace}
    [E.Buffered] [B.Buffered] [A.Buffered] [HasHol E] [TightFix E]
    (S : Transmission E P B A) [S.Buffered] (pal : RowMaps E.cold),
    pal.Tailed (fun x y s => tailNorm x y s) →
  ∀ {X : Type} [AddCommGroup X] [Alphabet X],
    (∀ x y : A X, StateSpace.Caps 0 1 x → StateSpace.Caps 0 1 y →
      dist x y ≤ C / 2 * √(Real.log P.k)) →
    (∀ x : A X, StateSpace.Caps 0 1 x →
      tailNorm x (A.anchor X 0) (t * √(Real.log P.k)) ≤ η / 2 * √(Real.log P.k)) →
    (∀ x : A X, StateSpace.Caps 0 1 x →
      tailNorm x (A.anchor X 0) (T * √(Real.log P.k)) ≤ ζ / 2 * √(Real.log P.k)) →
  ∀ (g : Equiv.Perm X) (f : Circle → ℂ → A X),
    (∀ z, Cylindrical (d * √(Real.log P.k)) (M * H) H g (f z)) →
  ∀ (u v : ℂ → ℂ), Sail (H / 2) u → Sail (H / 2) v → u 0 = v 0 →
    Nonempty (Gain S pal D η (fun z => f z (u z)) (fun z => f z (v z)))

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Turn

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Uniformity
section

/-!
# The uniform cylinder rule
-/

noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder.UniformRule

open Circuit CAT Presentation Leakage
open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w}

section ThermalSystem

variable [ShearLaws] (pal : RowMaps E.cold) (M : ThermalReg w) {V : ThermalReg w}

/-- A uniform leakage bound on the boundary holds at the center.
For a normalized analytic matrix disk this bounds leakage at the identity. -/
private theorem engine_major [HasHol E]
    (f : ∀ i, ℂ → Matrix (((GateSystem.pair M V)) i) (((GateSystem.pair M V)) i) ℂ)
    (analytic : ∀ i, AnalyticOnNhd ℂ (f i) (Metric.closedBall 0 1))
    (moderate : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Moderate w (fun i => f i (z i)))
    (center : ∀ i, f i 0 = 1)
    (x y : C(Circle, E V)) (r : ℝ)
    (bound : ∀ (p : Circle) (z : ι → Circle), Tendsto z w.U (𝓝 p) →
      pal.modeLeak M (fun i => f i (z i)) (x p) (y p) ≤ r) :
    pal.modeLeak M (fun _ => 1) (wCenter x) (wCenter y) ≤ r := by
  let pack (u : C(Circle, E V)) : C(Circle, E ((GateSystem.pair M V))) :=
    ⟨_, (isometry_pack_left (E.cold M)).continuous.comp u.continuous⟩
  have w_pack u : (Wiring.pack (E.cold M) (wCenter u)) = wCenter (pack u) := by
    simpa only [wCenter_const] using PreservesInterpolation.wMap_pack.map (ContinuousMap.const _ (E.cold M))
      u (pack u) (fun _ => rfl)
  rw [RowMaps.modeLeak, w_pack, w_pack, ← funext center]
  refine (pal.law.major f (.of_forall analytic) moderate (pack x) (pack y)
    (ContinuousMap.const _ r) (fun z p => bound p z)).trans ?_
  simp

private theorem engine_dist [TightFix E] (x y : E V) (ε : ℝ)
    (h : pal.modeLeak M (fun _ => 1) x y ≤ ε / 3)
    (g : pal.modeLeak M (fun _ => 1) y x ≤ ε / 3) :
    dist x y ≤ ε := by
  rw [← dist_pack_left (E.cold M)]
  refine (PathCalibration.dist_le_leak pal _ _).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) g).trans_eq
    (by ring)

end ThermalSystem

section Lift

variable {P : Pattern w} {B : Broadcast} {A : StateSpace}
variable {X : Type} [Alphabet X]

/-- Lift a loop to the engine, controlling both boundary and W center. -/
private theorem lift_loop (S : Transmission E P B A) (x : C(Circle, A X)) :
    ∃ xx : ℕ → C(Circle, E (P.block X)),
      UL.LimC (fun n => xx n) (fun p => S.stone 0 (x p)) ∧
      UL.Lim (fun n => wCenter (xx n)) (S.stone 0 (wCenter x)) := by
  have hw := S.wMap_stone (X := X) 0
  obtain ⟨xx, lim⟩ := UL.exists_limC ⟨_, hw.continuous.comp x.continuous⟩
  refine ⟨xx, lim, ?_⟩
  rw [hw.map x ⟨_, hw.continuous.comp x.continuous⟩ (fun _ => rfl)]
  exact lim.wCenter

variable {S : Transmission E P B A} {pal : RowMaps E.cold}
variable {D : ι → ℕ} [∀ i, NeZero (D i)]
variable {η d ε : ℝ}
variable {a b : Circle → A X} {x y : C(Circle, A X)}
variable [ShearLaws] [HasHol E]

/-- Boundary leakage of the gain targets the original samples; transfer to
lifted loops despite two ultrafilter scales. The steering at phase `p` must
work not just for cloud phases converging to `p`, but uniformly in a whole
neighborhood. Then one can vary the phase with the ancient index. -/
private theorem lift_major
    (small : 10 ^ 6 * η + 2 * d < ε / 3)
    (gain : Turn.Gain S pal D η a b)
    (hx : ∀ p, dist (x p) (a p) ≤ d * √(Real.log P.k))
    (hy : ∀ p, dist (y p) (b p) ≤ d * √(Real.log P.k))
    (xx yy : ℕ → C(Circle, E (P.block X)))
    (limx : UL.LimC (fun n => xx n) (fun p => S.stone 0 (x p)))
    (limy : UL.LimC (fun n => yy n) (fun p => S.stone 0 (y p))) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      pal.modeLeak (mode w D) (fun _ => 1) (wCenter (xx n)) (wCenter (yy n)) ≤ ε / 3 := by
  -- At each n use submean; use compactness in varying boundary point r n.
  refine Eventually.mono ?_ (fun n =>
    engine_major (V := P.block X) pal (mode w D) gain.mat gain.analytic gain.moderate gain.center
      (xx n) (yy n) (ε / 3))
  refine UL.compact_test (fun r p hr => ?_)
  have la := (S.stone 0 (a p)).lim_rep
  have lb := (S.stone 0 (b p)).lim_rep
  obtain ⟨s, hs, bound⟩ := gain.boundary p _ _ la lb
  have hstone (u v : A X) (h : dist u v ≤ d * √(Real.log P.k)) :
      dist (S.stone 0 u) (S.stone 0 v) ≤ d :=
    le_of_mul_le_mul_right ((S.dist_stone 0 u v).trans_le h) (Real.sqrt_pos.mpr P.log_pos)
  -- Cost to replace lifted states at r n by fixed sample reps at p.
  have err := ((limx hr).dist la).max ((limy hr).dist lb)
  have err' := ((err.const_mul 2).const_add (10 ^ 6 * η)).eventually_lt_const <|
    lt_of_le_of_lt (add_le_add le_rfl <| mul_le_mul_of_nonneg_left
      (max_le (hstone _ _ (hx p)) (hstone _ _ (hy p))) (by norm_num)) small
  -- r n is eventually interior to s; so cloud phases approaching r n are allowed.
  filter_upwards [bound, err', hr.eventually (eventually_eventually_nhds.mpr hs)]
    with n bn en rn z hz
  exact (pal.modeLeak_lip _ _ _ _ _ _).trans <|
    (add_le_add (bn z (hz.eventually rn)) le_rfl).trans en.le

/-- Two gains control distance between W centers. -/
private theorem centers [TightFix E]
    (small : 10 ^ 6 * η + 2 * d < ε / 3)
    (fwd : Nonempty (Turn.Gain S pal D η a b))
    (bwd : Nonempty (Turn.Gain S pal D η b a))
    (hx : ∀ p, dist (x p) (a p) ≤ d * √(Real.log P.k))
    (hy : ∀ p, dist (y p) (b p) ≤ d * √(Real.log P.k)) :
    dist (wCenter x) (wCenter y) ≤ ε * √(Real.log P.k) := by
  obtain ⟨xy⟩ := fwd
  obtain ⟨yx⟩ := bwd
  obtain ⟨xx, limx, wx⟩ := lift_loop S x
  obtain ⟨yy, limy, wy⟩ := lift_loop S y
  rw [← S.dist_stone 0]
  refine mul_le_mul_of_nonneg_right (le_of_tendsto (wx.dist wy) ?_) (Real.sqrt_nonneg _)
  filter_upwards [lift_major small xy hx hy xx yy limx limy,
    lift_major small yx hy hx yy xx limy limx] with n fw bw
  exact engine_dist pal _ _ _ _ fw bw

end Lift

section Caps

variable {A : StateSpace} {X : Type} [AddCommGroup X] [Alphabet X]
variable {C k : ℝ} (hC : 0 < C) (hk : 0 < Real.log k)
variable (hw : width X ≤ C * Real.log k)
include hC hk hw

private theorem caps_diam [StateSpace.Facts]
    (x y : A X) (hx : StateSpace.Caps 0 1 x) (hy : StateSpace.Caps 0 1 y) :
    dist x y ≤ 4 * √C / 2 * √(Real.log k) := by
  have bd {z : A X} (hz : StateSpace.Caps 0 1 z) :
      dist z (A.anchor X 0) ≤ √C * √(Real.log k) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hk.le]
    linear_combination hz.dist_lower + hz.dist_upper + hw +
      sq_nonneg (dist z (A.anchor X 1))
  exact (dist_triangle_right _ _ (A.anchor X 0)).trans <|
    (add_le_add (bd hx) (bd hy)).trans_eq (by ring)

private theorem caps_fee [A.Buffered] {η : ℝ} (hη : 0 < η)
    (x : A X) (hx : StateSpace.Caps 0 1 x) :
    tailNorm x (A.anchor X 0) (800 * C / η * √(Real.log k)) ≤ η / 2 * √(Real.log k) := by
  have pos : 0 < 800 * C / η * √(Real.log k) := by positivity
  refine le_of_mul_le_mul_left ((hx.tailNorm_anchor_lower _).trans ?_) pos
  calc
    _ ≤ 400 * (C * Real.log k) := by linear_combination 400 * hw
    _ = _ := by field_simp; rw [Real.sq_sqrt hk.le]; ring

end Caps

/-- A state space equipped as in the theorem. -/
private inductive Equipped : StateSpace → ℝ → Prop
  | mk {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
      {B : Broadcast} {A : StateSpace} [E.Buffered] [B.Buffered] [A.Buffered]
      [HasHol E] [TightFix E] (S : Transmission E P B A) [S.Buffered] (pal : RowMaps E.cold) :
      pal.Tailed tailNorm → Equipped A P.k

theorem ExistsRule.of_estimates [ShearLaws] [StateSpace.Facts] (turn : Turn.HolomorphicGain) : ExistsRule := by
  refine ⟨Equipped, ?_, fun S _ pal => Equipped.mk S pal⟩
  intro C hC ε hε

  let η := ε / 10 ^ 8
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨ζ, hζ, supply⟩ := exists_errorBudget hη (show 0 < 800 * C / η by positivity)
  obtain ⟨τ, hτ, quotas⟩ := supply (800 * C / ζ) (by positivity) (4 * √C) (by positivity)
  obtain ⟨M, hM, make⟩ := turn τ hτ
  let d := min (τ / 4) η
  have small : 10 ^ 6 * η + 2 * d < ε / 3 := by
    have : d ≤ η := min_le_right _ _
    unfold η at this ⊢
    linarith only [this, hε]

  refine ⟨d, by unfold d; positivity, M, hM, 4, ?_⟩
  intro H hH A k _ equipped
  obtain @⟨ι, w, E, P, B, _, _, _, _, _, _, S, _, pal, tail⟩ := equipped
  intro X _ _ hw g f barrel u v hu hv h x y hx hy

  obtain ⟨n, tune⟩ := exists_tuned_dyadic w hη (show 0 < H by linarith only [hH])
  have gains := make hH quotas (show d ≤ τ / 4 from min_le_left _ _) (fun i => 2 ^ n i)
    tune S pal tail
    (caps_diam hC P.log_pos hw)
    (caps_fee hC P.log_pos hw hη)
    (caps_fee hC P.log_pos hw hζ)
    g f barrel
  exact centers small (gains u v hu hv h) (gains v u hv hu h.symm) hx.close hy.close

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder.UniformRule

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Transport
section

/-! Construction of analytic matrix disks from marked pairs. -/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Turn

open CAT Circuit Presentation Leakage Meromorphic
open Filter Metric Set Equiv
open scoped Matrix.Norms.L2Operator Topology
open Real (exp)

variable {ι : Type} {w : ThermalScale ι} {P : Pattern w}
variable {A : StateSpace} {X : Type} [Alphabet X] {g : Perm X}
  (T : Tower g) {M ω H : ℝ} {x y z : ℂ}

/-- Simultaneous marking at x for the pattern-replicated action. -/
def Tower.endpointFamily (T : Tower g) (P : Pattern w) (x : ℂ) : EndpointFamily T.cover (P.block X) :=
  fun i => T.pt (P.liftPerm X i) x

lemma Tower.endpointFamily_z (i : ι) : (T.endpointFamily P x i).z = (Complex.exp) x := T.z _ _

private lemma Tower.flat (i : ι) {f : ℂ → ℂ} {t : ℂ} (hf : AnalyticAt ℂ f t) :
    ∀ᶠ t' in 𝓝 t, T.endpointFamily P (f t') i = (T.endpointFamily P (f t) i).move ((Complex.exp) (f t')) :=
  (Metric.tendsto_nhds.mp hf.continuousAt _ (by norm_num : (0 : ℝ) < 1 / 2)).mono
    fun _ h => T.move _ _ _ h

private lemma Tower.nearMarking : NearMarking H ((Complex.exp) x) (T.endpointFamily P x) :=
  .of_forall fun i => by rw [T.endpointFamily_z, dist_self]; positivity

namespace Disk

def mask (s : Disk M ω H x y z) (P : Pattern w) (g : Perm X) : Mask (P.block X) where
  good := s.good
  perm t := P.embedEquiv (g ^ s.turn t)
  locally_eq t ht := (s.locally_eq t ht).mono fun _ h => ⟨h.1, by rw [h.2]⟩
  finite :=
    letI : Finite X := Alphabet.finite
    (finite_range fun e : Perm X => P.embedEquiv e).subset
      fun _ ⟨_, _, eq⟩ => ⟨_, eq⟩

lemma voyage (s : Disk M ω H x y z) (hH : 4 ≤ H) :
    MarkedDisk H ((Complex.exp) x) (T.endpointFamily P x) (T.endpointFamily P y) z (s.mask P g) (fun t => (Complex.exp) (s.f t)) := by
  refine ⟨fun t ht => (s.analytic t ht).cexp, s.center, fun _ _ => exp_mem _,
    s.away, s.close, .of_forall fun i => ?_⟩
  refine ⟨_, fun _ _ => T.endpointFamily_z i, fun t ht => T.flat i (s.analytic t ht), ?_, ?_⟩
  · exact T.move _ _ _ (s.start.trans_lt (small hH))
  · intro t ht
    unfold Tower.endpointFamily
    rw [T.move _ _ _ ((s.hit t ht).trans_lt (small hH)), T.shift, Point.shift_move]
    rfl

lemma success (s : Disk M ω H x y z) [AddCommGroup X]
    {B τ d : ℝ} {f : ℂ → A X}
    (diam : ∀ a b : A X, StateSpace.Caps 0 1 a → StateSpace.Caps 0 1 b → dist a b ≤ B)
    (b : Cylindrical d (M * H) H g f)
    (hx : ‖x‖ ≤ M * H) (hy : ‖y‖ ≤ M * H) (hd : d + d ≤ τ) :
    (s.mask P g).Success (f x) (f y) (fun t => run (g ^ s.turn t) (f x)) B τ ω := by
  obtain ⟨l, hl, hw⟩ := b.vertical s.f ⟨s.analytic, s.bound⟩
  refine ⟨s.small_bad, l, ?_, fun t => diam _ _ (hl.caps t) (b.caps x), ?_⟩
  · refine (dist_triangle ..).trans ((add_le_add hw ?_).trans hd)
    have h := b.shift _ _ 0 (s.bound 0 (by simp)) hy (by simpa [dist_eq_norm_sub] using s.start)
    rw [zpow_zero, show run (1 : Perm X) (f y) = _ from run_id (f y)] at h
    exact h
  · intro t ht
    refine (dist_triangle ..).trans ((add_le_add (hl.close t) ?_).trans hd)
    apply b.shift _ _ _ (s.bound _ (by simp)) hx
    rw [sub_sub, ← dist_eq_norm_sub]
    exact s.hit t ht

end Disk

lemma Tower.markedPair [AddCommGroup X] {B τ d : ℝ} {f : ℂ → A X}
    (hH : 4 ≤ H) (hM : 1 ≤ M) (go : HasDisks M ω H)
    (diam : ∀ a b : A X, StateSpace.Caps 0 1 a → StateSpace.Caps 0 1 b →
      dist a b ≤ B * √(Real.log P.k))
    (b : Cylindrical d (M * H) H g f) (hd : d + d ≤ τ * √(Real.log P.k))
    (hx : ‖x‖ ≤ H / 2) (hy : ‖y‖ ≤ H / 2) :
    MarkedPair P H (Complex.exp x) (Complex.exp y) (T.endpointFamily P x) (T.endpointFamily P y) (f x) (f y) B τ ω := by
  have h : H / 2 ≤ H := by linarith
  have mh : H / 2 ≤ M * H := h.trans (le_mul_of_one_le_left (by linarith) hM)
  refine {
    height := hH
    coreX := core (hx.trans h)
    coreY := core (hy.trans h)
    nearX := T.nearMarking
    nearY := T.nearMarking
    fromX := ?_
    fromY := ?_
    start := .of_forall fun _ => (T.mark _ _).subset
    stop := .of_forall fun _ => (T.mark _ _).subset
  }
  · intro z h₁ h₂
    obtain ⟨s⟩ := go x x z hx hx h₁ h₂
    refine ⟨_, _, ?_, s.voyage T hH⟩
    exact ⟨fun t => g ^ s.turn t, fun _ _ => rfl,
      s.success diam b (hx.trans mh) (hx.trans mh) hd⟩
  · intro z h₁ h₂
    obtain ⟨s⟩ := go x y z hx hy h₁ h₂
    refine ⟨_, _, ?_, s.voyage T hH⟩
    exact ⟨fun t => g ^ s.turn t, fun _ _ => rfl,
      s.success diam b (hx.trans mh) (hy.trans mh) hd⟩

namespace Tower

variable {u v : ℂ → ℂ} {D : ι → ℕ} {L η : ℝ}

/-- Air transport between marked points in log coordinates along disk u and disk v. -/
def mat (P : Pattern w) (D : ι → ℕ) (u v : ℂ → ℂ)
    (i : ι) (z : ℂ) : ModeMat (P.block X i) (D i) :=
  exactTransport (T.endpointFamily P (u z) i) (T.endpointFamily P (v z) i) (D i)

lemma analytic (hu : Sail L u) (hv : Sail L v) (i : ι) :
    AnalyticOnNhd ℂ (T.mat P D u v i) (closedBall 0 1) := by
  intro z hz
  have au := hu.analytic z hz
  have av := hv.analytic z hz
  refine analyticAt_l2.mpr fun a b => ?_
  refine (Build.jet_exactTransport (T.endpointFamily P (u z) i) (T.endpointFamily P (v z) i)
    (D i) a b au.cexp av.cexp ?_ ?_).1.congr ?_
  · rw [Function.comp_apply, endpointFamily_z, segment_same, singleton_subset_iff]
    exact exp_mem _
  · rw [Function.comp_apply, endpointFamily_z, segment_same, singleton_subset_iff]
    exact exp_mem _
  · filter_upwards [T.flat (P := P) i au, T.flat (P := P) i av] with z' h₁ h₂
    rw [mat, h₁, h₂]
    rfl

lemma center (h : u 0 = v 0) (i : ι) : T.mat P D u v i 0 = 1 := by
  rw [mat, h, exactTransport_self T.positive]

lemma moderate (sheetTransport : TransportEstimates.{0}) (tune : Tuned w D η H)
    (hu : Sail L u) (hv : Sail L v)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    Moderate w (fun i => T.mat P D u v i (z i)) := by
  have core' (u : ℂ → ℂ) (h : Sail L u) :
      ∀ᶠ i in w.U, Core line (max 1 L) (T.endpointFamily P (u (z i)) i).z :=
    .of_forall fun i => by
      rw [endpointFamily_z]
      exact core (le_max_of_le_right (h.bound _ (by simpa using hz i)))
  exact (tune.trip_bound sheetTransport T.positive (le_max_left ..)
    (core' u hu) (core' v hv)).moderate

lemma drift (H : ℝ) (hu : Sail L u) (p : Circle) :
    ∃ s ∈ 𝓝 p, ∀ z : ι → Circle, (∀ᶠ i in w.U, z i ∈ s) →
      Drift H (Complex.exp (u p)) (T.endpointFamily P (u p)) (fun i => T.endpointFamily P (u (z i)) i) := by
  have cont : ContinuousAt (fun z : Circle => u z) p :=
    (hu.analytic p (by simp)).continuousAt.comp continuous_subtype_val.continuousAt
  refine ⟨{z : Circle | dist (u z) (u p) < 1 / 2 ∧
    dist (Complex.exp (u z)) (Complex.exp (u p)) < exp (-6 * H)}, ?_, fun z hz => ⟨?_, ?_⟩⟩
  · exact (Metric.tendsto_nhds.mp cont _ (by norm_num)).and
      (Metric.tendsto_nhds.mp cont.cexp _ (Real.exp_pos _))
  · exact hz.mono fun i hi => by rw [endpointFamily_z]; exact hi.2.le
  · exact hz.mono fun i hi => by rw [endpointFamily_z]; exact (T.move _ _ _ hi.1).symm

end Tower

theorem HolomorphicGain.of_estimates [Curves.Cover.RET] [CauchyBound]
    (cyl : DiskReturn.CylinderReturns) (sheetTransport : TransportEstimates.{0}) (diskCalibration : DiskCalibration) :
    HolomorphicGain := by
  intro ω hω
  obtain ⟨M, hM, go⟩ := disks cyl ω hω
  refine ⟨M, hM, ?_⟩
  intro H η t k C ζ τ d hH quota hd ι w D _ tune E P B A _ _ _ _ _
    S _ pal tail X _ _ diam small big g f b u v hu hv center
  have : Finite X := Alphabet.finite
  obtain ⟨T⟩ := tower g
  refine ⟨⟨T.mat P D u v, T.analytic hu hv, T.moderate sheetTransport tune hu hv,
    T.center center, ?_⟩⟩
  intro p x y hx hy
  let R := √(Real.log P.k)
  have hd' : d * R + d * R ≤ τ / 2 * R := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hd]) (Real.sqrt_nonneg _)
  have wf := T.markedPair (P := P) hH hM (go _ hH) diam (b p) hd'
    (hu.bound p (by simp)) (hv.bound p (by simp))
  have caps := (b p).caps (u p)
  have bd := wf.bound diskCalibration T.positive S pal tail quota
    (small _ caps) (big _ caps) hx hy
  obtain ⟨s, hs, ds⟩ := T.drift (P := P) H hu p
  obtain ⟨r, hr, dr⟩ := T.drift (P := P) H hv p
  exact ⟨s ∩ r, inter_mem hs hr, bd.mono fun _ h z hz =>
    h tune (ds z (hz.mono fun _ e => e.1)) (dr z (hz.mono fun _ e => e.2))⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Turn

end
end
end
