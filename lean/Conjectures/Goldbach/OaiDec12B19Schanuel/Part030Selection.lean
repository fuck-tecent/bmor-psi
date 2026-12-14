import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part010Upgrade
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part024Kronecker
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part026Plane

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Eigenvector
section

/-!
## Common eigenvector lemma

An elementary multiplicative extraction technique in the spirit of
Perron–Frobenius. Applies to a cone with compact normalized slice,
closed under a family of shifts, orbit coordinates uniformly bounded
by multiples of the normalizing coordinate.

The trick used here: impose the closed tests “shift by x is ≥ scalar
b throughout, or is ≤ throughout”. To add such a test, pass to
Cesàro sums of iterates (shifted and divided by b), and normalize.
Commutation preserves older tests. If normalizers before division
tend to infinity, compactness gives the ≥ side; otherwise we get ≤.

Requesting ≥ for a single target shift at all growth rates seen
infinitely often from a given input, then adding the tests for all
shifts, gives a common eigenvector realizing (at least) those rates.

We state this in a form suited to tensor applications where
commutations and unit laws are only literal at the level of the
evaluations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Filter Topology

structure Extract (X : Type*) where
  ok : (X → ℝ) → Prop
  e : X
  act : X → X → X
  nonneg {p} : ok p → ∀ y, 0 ≤ p y
  smul {p} : ok p → ∀ c : ℝ, 0 ≤ c → ok (c • p)
  add {p q} : ok p → ok q → ok (p + q)
  shift {p} : ok p → ∀ x, ok (p ∘ act x)
  unit {p} : ok p → ∀ x, p (act x e) = p x
  commute {p} : ok p → ∀ x y z, p (act x (act y z)) = p (act y (act x z))
  bound (x) : ∃ C, ∀ p, ok p → p x ≤ C * p e
  closed : IsClosed {p | ok p}

namespace Extract

variable {X : Type*} (E : Extract X)

def slice : Set (X → ℝ) := {p | E.ok p ∧ p E.e = 1}

lemma compact : IsCompact E.slice := by
  choose C h using E.bound
  have K := isCompact_univ_pi (fun x => isCompact_Icc (a := (0:ℝ)) (b := C x))
  refine K.of_isClosed_subset (E.closed.inter (isClosed_eq (continuous_apply E.e) continuous_const)) ?_
  intro p hp x _
  exact ⟨E.nonneg hp.1 x, by simpa [hp.2] using h x p hp.1⟩

/-- A closed half-test. -/
def half (x : X) (a b : ℝ) : Set (X → ℝ) :=
  {p | ∀ z, a * p z ≤ b * p (E.act x z)}

def split (x : X) (a : ℝ) := E.half x a 1 ∪ E.half x (-a) (-1)

lemma closed_half (x : X) (a b : ℝ) : IsClosed (E.half x a b) := by
  unfold half; rw [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_le (by fun_prop) (by fun_prop)

lemma closed_split (x : X) (a : ℝ) : IsClosed (E.split x a) :=
  (E.closed_half ..).union (E.closed_half ..)

def keeps (p q : X → ℝ) : Prop := ∀ x a b, p ∈ E.half x a b → q ∈ E.half x a b

lemma keeps_smul {p q : X → ℝ} (h : E.keeps p q) (c : ℝ) (hc : 0 ≤ c) : E.keeps p (c • q) := by
  intro x a b hp z
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h x a b hp z) hc

lemma keeps_add {p q r : X → ℝ} (h : E.keeps p q) (g : E.keeps p r) : E.keeps p (q + r) := by
  intro x a b hp z
  rw [Pi.add_apply, Pi.add_apply, mul_add, mul_add]
  exact add_le_add (h x a b hp z) (g x a b hp z)

lemma keeps_shift {p q : X → ℝ} (hq : E.ok q) (h : E.keeps p q) (y : X) :
    E.keeps p (q ∘ E.act y) := by
  intro x a b hp z
  rw [Function.comp_apply, Function.comp_apply, E.commute hq y x]
  exact h x a b hp _

def growth (p : X → ℝ) (x : X) (b : ℝ) : Prop :=
  ∃ᶠ n in atTop, b ^ n ≤ p ((E.act x)^[n] E.e)

lemma step {p} (hp : p ∈ E.slice) (x : X) {b : ℝ} (hb : 0 < b) :
    ∃ q ∈ E.slice, E.keeps p q ∧ q ∈ E.split x b ∧
      (E.growth p x b → q ∈ E.half x b 1) := by
  let f (n : ℕ) (y : X) := p ((E.act x)^[n] y) / b ^ n
  have f0 : f 0 = p := by ext; simp [f]
  have fs (n) : f (n+1) = b⁻¹ • (f n ∘ E.act x) := by
    ext; simp only [f, Function.iterate_succ_apply, pow_succ, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, div_mul_eq_div_div, ← div_eq_inv_mul]
  have fo (n) : E.ok (f n) ∧ E.keeps p (f n) := by
    induction n with
    | zero => rw [f0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [fs]
      exact ⟨E.smul (E.shift ih.1 x) _ (by positivity),
        E.keeps_smul (E.keeps_shift ih.1 ih.2 x) _ (by positivity)⟩
  have fn n := E.nonneg (fo n).1

  let t (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i
  have t0 : t 0 = p := by simp [t, f0]
  have ts (n) : t (n+1) = t n + f (n+1) := Finset.sum_range_succ _ _
  have t1 (n) : 1 ≤ t n E.e := by
    induction n with
    | zero => rw [t0, hp.2]
    | succ n ih => rw [ts, Pi.add_apply]; exact ih.trans (le_add_of_nonneg_right (fn _ _))
  have toK (n) : E.ok (t n) ∧ E.keeps p (t n) := by
    induction n with
    | zero => rw [t0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [ts]
      exact ⟨E.add ih.1 (fo _).1, E.keeps_add ih.2 (fo _).2⟩
  have tel (n) (y) : t n (E.act x y) = b * (t n y + f (n+1) y - p y) := by
    have fact (m) : f m (E.act x y) = b * f (m+1) y := by
      simp [fs, mul_inv_cancel_left₀ hb.ne']
    induction n with
    | zero => simpa [t0, f0] using fact 0
    | succ n ih =>
      rw [ts, Pi.add_apply, Pi.add_apply, ih, fact]
      ring

  let g (n) := (t n E.e)⁻¹ • t n
  have tp (n) := zero_lt_one.trans_le (t1 n)
  have gm n : g n ∈ E.slice :=
    ⟨E.smul (toK n).1 _ (inv_pos.mpr (tp n)).le, inv_mul_cancel₀ (tp n).ne'⟩
  have gk n := E.keeps_smul (toK n).2 _ (inv_pos.mpr (tp n)).le

  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ul : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨q,hq,hq'⟩ := E.compact.ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr (show ∀ᶠ n : ℕ in u, g n ∈ E.slice from .of_forall gm))
  have tend : Tendsto g u (𝓝 q) := hq'
  have tq := tendsto_pi_nhds.mp tend
  refine ⟨q, hq, fun x a c h => (E.closed_half ..).mem_of_tendsto tend
    (.of_forall fun n => gk n x a c h), ?_⟩

  by_cases hs : Summable (fun n => f n E.e)
  · have hng : ¬E.growth p x b := by
      intro hg
      obtain ⟨n,hl,hr⟩ := (hg.and_eventually
        (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))).exists
      exact (not_lt_of_ge ((le_div_iff₀ (pow_pos hb n)).mpr (by simpa using hl))) hr
    refine ⟨Or.inr ?_, fun h => (hng h).elim⟩
    intro y
    rw [neg_mul, neg_mul, one_mul, neg_le_neg_iff, ← add_zero (q y)]
    obtain ⟨C,hC⟩ := E.bound y
    have fz : Tendsto (fun n => f (n+1) y) u (𝓝 0) := by
      refine squeeze_zero (fun n => fn _ _) (fun n => hC _ (fo _).1) ?_
      simpa using (hs.tendsto_atTop_zero.comp ((tendsto_add_atTop_nat 1).mono_left ul)).const_mul C
    refine le_of_tendsto_of_tendsto (tq _) (((tq y).add fz).const_mul b) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul]
    rw [tel, mul_left_comm]
    gcongr
    rw [mul_sub, mul_add]
    exact (sub_le_self _ (mul_nonneg (inv_pos.mpr (tp n)).le (E.nonneg hp.1 y))).trans
      (add_le_add le_rfl (mul_le_of_le_one_left (fn _ _) (inv_le_one_of_one_le₀ (t1 n))))
  · suffices h : q ∈ E.half x b 1 from ⟨Or.inl h, fun _ => h⟩
    have ts' : Tendsto (fun n => t n E.e) u atTop := by
      simp only [t, Finset.sum_apply]
      exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => fn n E.e)).mp hs).comp
        ((tendsto_add_atTop_nat 1).mono_left ul)
    intro y
    rw [one_mul, ← sub_zero (q y), ← zero_mul (p y)]
    refine le_of_tendsto_of_tendsto (((tq y).sub
      (ts'.inv_tendsto_atTop.mul_const (p y))).const_mul b) (tq _) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul, Pi.inv_apply]
    rw [tel, ← mul_sub, mul_left_comm b]
    gcongr
    · exact (inv_pos.mpr (tp n)).le
    · exact le_add_of_nonneg_right (fn _ _)

lemma split_to_mul {q} (hq : q ∈ E.slice)
    (h : ∀ x b, 0 < b → q ∈ E.split x b) (x y : X) : q (E.act x y) = q x * q y := by
  have qn := E.nonneg hq.1
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Ioi (q x)))).mul_const _) ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : q x < b)
    rcases h x b ((qn _).trans_lt hb) with inc|dec
    · have := inc E.e
      rw [E.unit hq.1, hq.2, one_mul, mul_one] at this
      exact (hb.not_ge this).elim
    · simpa using dec y
  · rcases (qn x).eq_or_lt with hx | hx
    · simpa [← hx] using qn (E.act x y)
    refine le_of_tendsto_of_tendsto
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Iio (q x)))).mul_const _) tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with b hb
    rcases h x b hb.1 with inc|dec
    · simpa using inc y
    · have := dec E.e
      rw [E.unit hq.1, hq.2, neg_one_mul, mul_one, neg_le_neg_iff] at this
      exact (hb.2.not_ge this).elim

/-- Multiplicative extraction, preserving orbit growth. -/
theorem find {p} (hp : p ∈ E.slice) (x : X) :
    ∃ q ∈ E.slice, (∀ y z, q (E.act y z) = q y * q z) ∧
      ∀ b, q x < b → ∀ᶠ n in atTop, p ((E.act x)^[n] E.e) < b ^ n := by
  classical
  let B := {r : ℝ // 0 < r ∧ E.growth p x r}
  let target := ⋂ b : B, E.half x b.1 1
  have nt : (E.slice ∩ target).Nonempty := by
    refine E.compact.inter_iInter_nonempty _ (fun _ => E.closed_half ..) (fun s => ?_)
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨p,hp,by simp⟩
    let b := s.max' hne
    obtain ⟨q,hq,_,_,h⟩ := E.step hp x b.property.1
    refine ⟨q,hq,Set.mem_iInter₂.mpr fun a ha z => ?_⟩
    exact (mul_le_mul_of_nonneg_right (show a.1 ≤ b.1 from s.le_max' a ha)
      (E.nonneg hq.1 _)).trans (h b.property.2 z)
  have ct : IsCompact (E.slice ∩ target) :=
    E.compact.inter_right (isClosed_iInter fun _ => E.closed_half ..)
  refine Exists.elim (ct.inter_iInter_nonempty
    (fun a : X × {r : ℝ // 0 < r} => E.split a.1 a.2.1) (fun _ => E.closed_split ..) ?_) ?_
  swap
  · rintro q ⟨⟨hq,ht⟩,hs⟩
    refine ⟨q,hq,E.split_to_mul hq (fun y a ha => Set.mem_iInter.mp hs ⟨y,a,ha⟩), ?_⟩
    intro b hb
    by_contra! hg
    have := Set.mem_iInter.mp ht ⟨b,(E.nonneg hq.1 x).trans_lt hb,hg⟩ E.e
    change b * _ ≤ _ at this
    rw [hq.2, E.unit hq.1, mul_one, one_mul] at this
    exact hb.not_ge this
  · intro s
    induction s using Finset.induction with
    | empty => simpa using nt
    | @insert a s _ ih =>
      obtain ⟨q', ⟨hq',ht'⟩, hs'⟩ := ih
      obtain ⟨q,hq,hk,hs,_⟩ := E.step hq' a.1 a.2.2
      refine ⟨q, ⟨hq, Set.mem_iInter.mpr fun b => hk _ _ _ (Set.mem_iInter.mp ht' b)⟩,
        Set.mem_iInter₂.mpr fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hs
      · exact Or.imp (hk _ _ _) (hk _ _ _) (Set.mem_iInter₂.mp hs' z hz)

end Extract

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.CompactSelection
section

/-!
## A simultaneous selection trick with no measures

Continuous scores f on a compact space of solutions. We can find a
solution with nonnegative score. Furthermore we can simultaneously
saturate all spendable nonpositive penalties, where to score_approx a penalty
it suffices to dominate a score approximately *on adding translates*.

Convolution supplies the additivity trick.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

structure ScoreSystem (A : Type*) [AddCommMonoid A] (X : Type*) where
  shift : A → X → X
  base (x) : shift 0 x = x
  compose (a b x) : shift (a+b) x = shift a (shift b x)
  score : AddSubmonoid (X → ℝ)
  stable {f} : f ∈ score → ∀ a, f ∘ shift a ∈ score
  win {f} : f ∈ score → ∃ x, 0 ≤ f x

namespace ScoreSystem

variable {A : Type*} [AddCommMonoid A] {X : Type*} (E : ScoreSystem A X)

/-- Spendable: some sum of translates, up to arbitrarily small
error per term, dominates a score function. -/
def ScoreApprox (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → A), ∃ g ∈ E.score,
      ∀ x, g x ≤ ∑ i, (f (E.shift (a i) x) + ε)

lemma score_approx {f} (h : f ∈ E.score) : E.ScoreApprox f := by
  intro ε he
  exact ⟨Unit, inferInstance, inferInstance, fun _ => 0, f, h, fun x => by simp [E.base, he.le]⟩

lemma add {f g} (hf : E.ScoreApprox f) (hg : E.ScoreApprox g) : E.ScoreApprox (f + g) := by
  intro ε he
  obtain ⟨I,_,_,a,F,hF,fF⟩ := hf _ (half_pos he)
  obtain ⟨J,_,_,b,G,hG,gG⟩ := hg _ (half_pos he)
  refine ⟨I × J, inferInstance, inferInstance, fun p => a p.1 + b p.2,
    (∑ j, F ∘ E.shift (b j)) + ∑ i, G ∘ E.shift (a i),
    E.score.add_mem (E.score.sum_mem fun _ _ => E.stable hF _)
      (E.score.sum_mem fun _ _ => E.stable hG _), fun x => ?_⟩
  simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply]
  refine (add_le_add (Finset.sum_le_sum fun _ _ => fF _) (Finset.sum_le_sum fun _ _ => gG _)).trans ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← E.compose, ← E.compose, add_comm (b j) (a i)]
  exact le_of_eq (by ring)

variable [TopologicalSpace X] [CompactSpace X]

lemma pick {f} (cf : Continuous f) (hf : E.ScoreApprox f) : ∃ x, 0 ≤ f x := by
  obtain ⟨y,_⟩ := E.win E.score.zero_mem
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨y,trivial⟩ cf.continuousOn
  refine ⟨x, ?_⟩
  by_contra! h
  obtain ⟨I,_,_,a,g,hg,hgf⟩ := hf (-f x / 2) (by linarith)
  obtain ⟨z,hz⟩ := E.win hg
  apply not_lt_of_ge (hz.trans (hgf z))
  refine Finset.sum_neg (fun i _ => ?_) Finset.univ_nonempty
  have : f (E.shift (a i) z) ≤ f x := hx trivial
  linarith

/-- Spendable, continuous, nonpositive. -/
def penalties (E : ScoreSystem A X) : AddSubmonoid (X → ℝ) := {
  carrier := {g | E.ScoreApprox g ∧ Continuous g ∧ ∀ x, g x ≤ 0}
  zero_mem' := ⟨E.score_approx E.score.zero_mem, continuous_const, fun _ => le_rfl⟩
  , add_mem' hf hg := ⟨E.add hf.1 hg.1, hf.2.1.add hg.2.1,
    fun x => add_nonpos (hf.2.2 x) (hg.2.2 x)⟩ }

theorem saturate {f} (cf : Continuous f) (hf : E.ScoreApprox f) :
    ∃ x, 0 ≤ f x ∧ ∀ g ∈ E.penalties, g x = 0 := by
  let t (p : E.penalties) : Set X := {x | 0 ≤ f x + p.1 x}
  have htc (p) : IsClosed (t p) := isClosed_le continuous_const (cf.add p.property.2.1)
  have hd : Directed (· ⊇ ·) t := by
    intro p q
    refine ⟨p+q, ?_, ?_⟩ <;> intro x h <;>
      change 0 ≤ f x + (p.1 x + q.1 x) at h <;> change 0 ≤ f x + _ <;>
      linarith [p.property.2.2 x, q.property.2.2 x]
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd
    (fun p => E.pick (cf.add p.property.2.1) (E.add hf p.property.1))
    (fun p => (htc p).isCompact) htc
  have h (g) (hg : g ∈ E.penalties) : 0 ≤ f x + g x := Set.mem_iInter.mp hx ⟨g,hg⟩
  refine ⟨x, by simpa using h _ E.penalties.zero_mem, fun g hg => ?_⟩
  by_contra! he
  obtain ⟨n,hn⟩ := exists_nat_gt (f x / -g x)
  rw [div_lt_iff₀ (neg_pos.mpr ((hg.2.2 x).lt_of_ne he))] at hn
  have := h _ (E.penalties.nsmul_mem hg n)
  rw [Pi.smul_apply, nsmul_eq_mul] at this
  linarith

end ScoreSystem

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Dyadic
section

/-!
## Coarse dyadic norm in exp units
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight

variable {K : Type} [Field K]

def level (x : K) : ℤ := sInf {k : ℤ | DyadicBound k x}
def dy (x : K) : ℝ := if x = 0 then 0 else 2 ^ level x

@[simp] lemma dy_zero : dy (0 : K) = 0 := ite_eq_left rfl
lemma dy_pos {x : K} (hx : x ≠ 0) : 0 < dy x := by rw [dy, ite_eq_right hx]; positivity
lemma dy_nn (x : K) : 0 ≤ dy x := by unfold dy; split <;> positivity

variable [NumberField K]

lemma dy_potential (x : K) : ∃ k : ℤ, DyadicBound k x := by
  obtain ⟨m, s, hm, hx⟩ := IsAlgebraic.exists_nsmul_eq (NumberField.RingOfIntegers K)
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x))
  obtain ⟨k,d,hd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  refine ⟨k,k,le_rfl,d,hd,?_⟩
  rw [zpow_natCast, mul_assoc, mul_comm x, ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul,
    ← nsmul_eq_mul, hx]
  exact s.prop

lemma dy_no {a : ℝ} (h : DyadicBound a (1 : K)) : 0 ≤ a := by
  by_contra! hn
  let u : LocalIndex K → ℝ | none => a | some _ => 0
  refine one_ne_zero (exit_zero u 1 isIntegral_one ((tax_neg_iff _).2 ?_) ?_ h)
  · simp [u, hn, Fintype.card_pos, mul_neg_of_pos_of_neg]
  · simp [u]

private lemma dy_bdd {x : K} (hx : x ≠ 0) : BddBelow {k : ℤ | DyadicBound k x} := by
  obtain ⟨l,hl⟩ := dy_potential x⁻¹
  refine ⟨-l, fun k hk => ?_⟩
  have h := hl.mul (show DyadicBound k x from hk)
  rw [inv_mul_cancel₀ hx] at h
  exact_mod_cast neg_le_iff_add_nonneg'.2 (dy_no h)

lemma level_small (x : K) : DyadicBound (level x) x := by
  by_cases hx : x = 0
  · rw [hx]; exact DyadicBound.zero
  · exact Int.csInf_mem (s := {k : ℤ | DyadicBound k x}) (dy_potential x) (dy_bdd hx)

lemma dy_le {x : K} {a : ℝ} : dy x ≤ 2 ^ a ↔ DyadicBound a x := by
  by_cases hx : x = 0
  · rw [hx,dy_zero]; exact iff_of_true (by positivity) DyadicBound.zero
  rw [dy, ite_eq_right hx, ← Real.rpow_intCast, Real.rpow_le_rpow_left_iff (by norm_num)]
  refine ⟨fun h => (level_small _).mono h, ?_⟩
  rintro ⟨k,hk,d⟩
  refine le_trans ?_ hk
  exact_mod_cast csInf_le (dy_bdd hx) (show DyadicBound k x from ⟨k,le_rfl,d⟩)

lemma dy_integral {x : K} (hx : IsIntegral ℤ x) : dy x ≤ 1 := by
  simpa using dy_le.mpr (DyadicBound.of_int hx)

@[simp] lemma dy_one : dy (1 : K) = 1 := by
  apply le_antisymm (dy_integral isIntegral_one)
  rw [dy, ite_eq_right one_ne_zero, ← Real.rpow_intCast]
  exact Real.one_le_rpow (by norm_num) (dy_no (level_small _))

lemma dy_cost : dy (2 : K) ≤ (2:ℝ)⁻¹ := by
  simpa only [Real.rpow_neg_one] using dy_le.mpr (show DyadicBound (-1) (2 : K) from
    ⟨-1,by simp,1,odd_one,by norm_num; exact isIntegral_one⟩)

lemma dy_mul (x y : K) : dy (x*y) ≤ dy x * dy y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  simpa only [dy, ite_eq_right hx, ite_eq_right hy, TensorHeight.two_add, Real.rpow_intCast]
    using dy_le.mpr ((level_small x).mul (level_small y))

private lemma dy_on {x : K} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a : ℝ, b ≤ 2 ^ a → DyadicBound a x) : dy x ≤ b := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  rw [← Real.rpow_logb (b := 2) (by norm_num) (by norm_num) (hb.trans_lt hc)]
  exact dy_le.mpr (h _ (by rw [Real.rpow_logb (by norm_num) (by norm_num) (hb.trans_lt hc)]
                           exact hc.le))

lemma dy_add (x y : K) : dy (x+y) ≤ max (dy x) (dy y) :=
  dy_on ((dy_nn x).trans (le_max_left ..)) fun _ h =>
    (dy_le.mp (max_le_iff.mp h).1).add (dy_le.mp (max_le_iff.mp h).2)

variable {X : Type}

lemma dy_sum [Fintype X] {x : X → K} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, dy (x i) ≤ b) : dy (∑ i, x i) ≤ b :=
  dy_on hb fun _ ha => DyadicBound.sum _ _ fun i _ => dy_le.mp ((h i).trans ha)

lemma dy_bound [Finite X] {x : X → K} {b : ℝ} (hb : 0 < b)
    (h : ∀ i, dy (x i) ≤ b) : DyadicNormBound x b := by
  let := Fintype.ofFinite X
  let a := Real.logb 2 b
  have ha : (2:ℝ) ^ a = b := Real.rpow_logb (by norm_num) (by norm_num) hb
  choose d hd hInt using fun i => (dy_le.mp ((h i).trans ha.ge)).at_floor
  refine ⟨-⌊a⌋, ∏ i, d i, Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    (fun i _ => hd i), ?_, fun i => ?_⟩
  · rw [neg_neg, ← Real.rpow_intCast]
    exact (two_mono (Int.floor_le _)).trans ha.le
  · rw [neg_neg, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Nat.cast_mul, ← mul_assoc]
    exact (hInt i).mul (isIntegral_natCast _)

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Observation
section

/-!
## Observations and complete operator bounds
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight
open scoped Kronecker BigOperators

variable {K : Type} [Field K]
variable {I X Y Z : Type} [Fintype I] [Fintype X] [Fintype Y]

section
variable [Nonempty X]

/-- Observed size -/
def obs (c : LocalIndex K) (x : X → K) : ℝ :=
  match c with
  | none => Finset.univ.sup' Finset.univ_nonempty (fun i => dy (x i))
  | some σ => eu (σ ∘ x)

lemma obs_none_le {x : X → K} {a : ℝ} : obs none x ≤ a ↔ ∀ i, dy (x i) ≤ a := by
  simp [obs]

lemma dy_le_obs (x : X → K) (i) : dy (x i) ≤ obs none x := obs_none_le.mp le_rfl i

lemma obs_nn (c : LocalIndex K) (x : X → K) : 0 ≤ obs c x := by
  cases c with
  | none => exact (dy_nn _).trans (dy_le_obs x (Classical.arbitrary _))
  | some _ => exact eu_nonneg _

@[simp] lemma obs_zero (c : LocalIndex K) : obs c (0 : X → K) = 0 := by
  cases c with
  | none => exact le_antisymm (obs_none_le.mpr (by simp)) (obs_nn ..)
  | some σ => rw [obs, show σ ∘ (0 : X → K) = (0 : X → ℂ) by ext; simp, eu_zero]

variable [NumberField K]

lemma obs_unit (c : LocalIndex K) : obs c (1 : Unit → K) = 1 := by
  cases c with
  | none => simp [obs]
  | some σ =>
    rw [obs]
    apply (sq_eq_sq₀ (eu_nonneg _) zero_le_one).mp
    rw [eu_sq]
    simp

lemma obs_sum (c : LocalIndex K) (x : I → X → K) :
    obs c (∑ i, x i) ≤ ∑ i, obs c (x i) := by
  cases c with
  | none =>
    rw [obs_none_le]
    intro j
    rw [Finset.sum_apply]
    refine dy_sum (Finset.sum_nonneg fun i _ => obs_nn ..) fun i =>
      (dy_le_obs (x i) j).trans (Finset.single_le_sum (fun i _ => obs_nn ..) (Finset.mem_univ i))
  | some σ =>
    rw [obs, show σ ∘ ∑ i, x i = ∑ i, σ ∘ x i by ext; simp]
    exact eu_sum ..

end

/-- Bounds for deterministic operators -/
def Safe (c : LocalIndex K) (M : Matrix X Y K) (b : ℝ) : Prop :=
  match c with
  | none => 0 ≤ b ∧ ∀ i j, dy (M i j) ≤ b
  | some σ => Op (M.map σ) b

lemma Safe.nn {c : LocalIndex K} {M : Matrix X Y K} {b : ℝ} (h : Safe c M b) : 0 ≤ b := by
  cases c <;> exact h.1

lemma Safe.col (c : LocalIndex K) [Nonempty X] (x : X → K) :
    Safe c (Matrix.of fun i (_ : Unit) => x i) (obs c x) := by
  cases c with
  | none => exact ⟨obs_nn .., fun i _ => dy_le_obs x i⟩
  | some σ => exact Op.col (σ ∘ x)

omit [Fintype X] [Fintype Y] in
lemma policy_map [DecidableEq Y] (f : X → Y) (σ : K →+* ℂ) :
    (policy K f).map σ = policy ℂ f := by
  ext
  simp [policy, apply_ite σ]

lemma Safe.policy [DecidableEq Y] [NumberField K] (c : LocalIndex K)
    {f : X → Y} (hf : Function.Injective f) : Safe c (policy K f) 1 := by
  cases c with
  | none =>
    refine ⟨zero_le_one, fun i j => ?_⟩
    simp only [ThermalPrice.policy, Matrix.of_apply]
    split <;> simp
  | some σ => rw [Safe, policy_map]; exact Op.policy hf

/-- Bounds for randomized operators -/
def MeanBound (c : LocalIndex K) (M : I → Matrix X Y K) (b : ℝ) : Prop :=
  0 ≤ b ∧
  match c with
  | none => ∀ r i j, dy (M r i j) ≤ b
  | some σ => ∀ u, (∑ r, eu ((M r).map σ *ᵥ u) ^ 2) ≤ (Fintype.card I * b ^ 2) * eu u ^ 2

lemma Safe.cool {c : LocalIndex K} {M : Matrix X Y K} {b : ℝ} (h : Safe c M b) :
    MeanBound c (fun _ : Unit => M) b := by
  refine ⟨h.nn, ?_⟩
  cases c with
  | none => exact fun _ => h.2
  | some σ => intro u; simpa using (show Op _ _ from h).sq u

variable {c : LocalIndex K} {M : I → Matrix X Y K} {b : ℝ}

omit [Fintype X] in
lemma toss (σ : K →+* ℂ) (N : Matrix X Y K) (y) :
    σ ∘ (N *ᵥ y) = N.map σ *ᵥ (σ ∘ y) := by
  ext
  simp [Matrix.mulVec, dotProduct]

lemma MeanBound.sq [NumberField K] [Nonempty X] [Nonempty Y]
    (h : MeanBound c M b) (y) :
    ∑ r, obs c (M r *ᵥ y) ^ 2 ≤ Fintype.card I * (b * obs c y) ^ 2 := by
  cases c with
  | none =>
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (obs_nn ..) (obs_none_le.mpr fun i =>
      dy_sum (mul_nonneg h.1 (obs_nn ..)) fun j =>
        (dy_mul ..).trans (mul_le_mul (h.2 r i j) (dy_le_obs ..) (dy_nn _) h.1)) _
  | some σ =>
    simp only [obs, toss, mul_pow, ← mul_assoc]
    exact h.2 _

variable [Fintype Z]

lemma eu_sq_slices (u : X × Z → ℂ) :
    eu u ^ 2 = ∑ z, eu (fun i => u (i,z)) ^ 2 := by
  simp only [eu_sq, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma MeanBound.right [DecidableEq Z] (h : MeanBound c M b) :
    MeanBound c (fun r => M r ⊗ₖ (1 : Matrix Z Z K)) b := by
  refine ⟨h.1, ?_⟩
  cases c with
  | none =>
    rintro r ⟨i,z⟩ ⟨j,z'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    split
    · simpa using h.2 r i j
    · simpa using h.1
  | some σ =>
    have eq (r) : (M r ⊗ₖ (1 : Matrix Z Z K)).map σ =
        (M r).map σ ⊗ₖ (1 : Matrix Z Z ℂ) := by
      ext
      simp [Matrix.one_apply, apply_ite σ]
    intro u
    simp only [eq, eu_sq_slices, kronecker_one_mulVec]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => h.2 _

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Profile
section

/-!
# Profiles restricted to tensors over a subfield of ℂ
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

abbrev PlaneTensor (K : Subfield ℂ) := Obj K Plane

def planeTensor [Finite X] (L : Layout Plane X) (x : X → K) : PlaneTensor K := (Raw.of L x).obj

abbrev ground := Layout.subsingle Plane Unit

lemma planeTensor_ground : planeTensor ground (1 : Unit → K) = 1 := rfl

lemma planeTensor_zero [Finite X] {x : X → K} : planeTensor LX x = 0 ↔ x = 0 := Raw.obj_zero

lemma planeTensor_tmul [Finite X] [Finite Y] (x : X → K) (y : Y → K) :
    planeTensor (LX.prod LY) (tmul x y) = planeTensor LX x * planeTensor LY y := rfl

lemma planeTensor_pow [Finite X] (x : X → K) (n : ℕ) :
    planeTensor (LX.pow n) (tpow x n) = planeTensor LX x ^ n :=
  (Raw.of LX x).power_obj n

lemma planeTensor_prod [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout Plane (A i)) (x : ∀ i, A i → K) :
    planeTensor (Layout.pi L) (tpi x) = ∏ i, planeTensor (L i) (x i) :=
  Raw.pi_obj (fun i => Raw.of (L i) (x i))

lemma planeTensor_ind {motive : PlaneTensor K → Prop} (c : PlaneTensor K)
    (mk : ∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x : X → K),
      motive (planeTensor L x)) : motive c := by
  obtain ⟨r,rfl⟩ := Obj.exists_rep c
  by_cases z : r.obj = 0
  · rw [z, ← (@planeTensor_zero K Unit ground _ 0).mpr rfl]; apply mk
  obtain ⟨i,_⟩ := r.exists_ne z
  let : Nonempty r.X := ⟨i⟩
  let := Fintype.ofFinite r.X
  exact mk r.lay r.val

lemma planeTensor_equiv [Finite X] [Finite Y] {x : X → K} {y : Y → K} (e : X ≃ Y)
    (he : LX.Local LY e) (h : ∀ i, x i = y (e i)) :
    planeTensor LX x = planeTensor LY y := Raw.obj_eq.mpr (.inl ⟨e,he,h⟩)

lemma planeTensor_map [Finite X] (x : X → K) (f : Plane → Plane) :
    planeTensor (LX.map f) x = Obj.map f (planeTensor LX x) := rfl

def cold (v : Profile) (L : Layout Plane X) (x : X → K) : ℝ := v.ρ L (K.subtype ∘ x)

lemma inj_ne {x : X → K} (hx : x ≠ 0) : K.subtype ∘ x ≠ 0 :=
  fun h => hx (funext fun i => Subtype.ext (congrFun h i))

variable (v : Profile)

section

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

lemma cold_nn (L : Layout Plane X) (x : X → K) : 0 ≤ cold v L x := v.nonneg ..

@[simp] lemma cold_zero (L : Layout Plane X) : cold v L (0 : X → K) = 0 := v.zero _

lemma cold_one_le (L : Layout Plane X) {x : X → K} (hx : x ≠ 0) : 1 ≤ cold v L x :=
  v.one_le _ (inj_ne hx)

lemma cold_pos (L : Layout Plane X) {x : X → K} (hx : x ≠ 0) : 0 < cold v L x :=
  zero_lt_one.trans_le (cold_one_le v L hx)

lemma cold_pure {x : X → K} (h : LX.Pure x) : cold v LX x ≤ 1 :=
  v.le_one (h.hom _)

@[simp] lemma cold_ground : cold v ground (1 : Unit → K) = 1 :=
  le_antisymm (cold_pure v (Layout.pure_const ..)) (cold_one_le v _ one_ne_zero)

lemma cold_mono {x : X → K} {y : Y → K} (h : LY.Res y LX x) : cold v LX x ≤ cold v LY y :=
  v.mono (h.hom _)

lemma cold_pull {x : X → K} {y : Y → K} {f : X → Y}
    (hf : LX.Local LY f) (h : ∀ i, x i = y (f i)) : cold v LX x ≤ cold v LY y :=
  v.pull hf (fun i => congrArg K.subtype (h i))

lemma cold_tmul (L : Layout Plane X) (M : Layout Plane Y) (x : X → K) (y : Y → K) :
    cold v (L.prod M) (tmul x y) = cold v L x * cold v M y :=
  v.mul _ _ (K.subtype ∘ x) (K.subtype ∘ y)

lemma cold_right [Finite Z] [Nonempty Z] [DecidableEq Z]
    (L : Layout Plane X) (M : Layout Plane Y) (N : Layout Plane Z) (A : Matrix X Y K) :
    cold v ((L.prod N).prod (M.prod N)) (vec (A ⊗ₖ (1 : Matrix Z Z K)))
      ≤ cold v (L.prod M) (vec A) := by
  let out := (L.prod N).prod (M.prod N)
  have l : out.Local N (fun p => p.1.2) := fun _ _ _ h => h.1.2
  have r : out.Local N (fun p => p.2.2) := fun _ _ _ h => h.2.2
  have e : out.Local (L.prod M) (fun p => (p.1.1, p.2.1)) := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  apply cold_mono
  unfold vec
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  exact Layout.res_pull_mul (vec A) e (Layout.pure_eq l r)

end

lemma cold_contract [Finite X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (L : Layout Plane X) (M : Layout Plane Y) (A : Matrix X Y K) (y) :
    cold v L (A *ᵥ y) ≤ cold v (L.prod M) (vec A) * cold v M y := by
  rw [← cold_tmul]
  let t : X × Y → K := fun p => A p.1 p.2 * y p.2
  exact (cold_mono v (Layout.res_contract L M t)).trans
    (cold_pull v (f := fun p => (p,p.2)) (fun _ _ _ h => ⟨h,h.2⟩) (fun _ => rfl))

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Transform
section

/-!
## Transforming tensors for a fee
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

def cost (v : Profile) (c : LocalIndex K) (t : ℝ) [Fintype X] [Nonempty X]
    (L : Layout Plane X) (x : X → K) : ℝ :=
  cold v L x * obs c x ^ t

lemma cost_nn (v : Profile) (c : LocalIndex K) (t : ℝ) [Fintype X] [Nonempty X]
    (L : Layout Plane X) (x : X → K) : 0 ≤ cost v c t L x :=
  mul_nonneg (cold_nn ..) (Real.rpow_nonneg (obs_nn ..) _)

lemma cost_ground [NumberField K] (v : Profile) (c : LocalIndex K) (t : ℝ) :
    cost v c t ground 1 = 1 := by simp [cost, obs_unit]

/-- One randomized transformation, exact on the specified input -/
inductive Transform (v : Profile) (c : LocalIndex K) (t : ℝ) [Fintype Y] [Fintype X]
    (L : Layout Plane Y) (y : Y → K) (N : Layout Plane X) (x : X → K) : ℝ → Prop
  | random {I : Type} [Fintype I] [Nonempty I] (M : I → Matrix X Y K) {a b : ℝ}
      (cold : ∀ i, cold v (N.prod L) (vec (M i)) ≤ a) (cool : MeanBound c M b)
      (exact : ∀ i, M i *ᵥ y = x) : Transform v c t L y N x (a * b ^ t)

namespace Transform

variable {v : Profile} {c : LocalIndex K} {t w : ℝ}

variable [Fintype Y] [Fintype X] {y : Y → K} {x : X → K} {d : ℝ}

lemma sure (M : Matrix X Y K) {a b : ℝ} (h : cold v (LX.prod LY) (vec M) ≤ a)
    (hb : Safe c M b) (he : M *ᵥ y = x) :
    Transform v c t LY y LX x (a * b ^ t) := .random _ (fun _ => h) hb.cool (fun _ => he)

variable [Nonempty Y] [Nonempty X]

lemma free (M : Matrix X Y K) {b : ℝ} (h : (LX.prod LY).Pure (vec M))
    (hb : Safe c M b) (he : M *ᵥ y = x) :
    Transform v c t LY y LX x (b ^ t) := by
  rw [← one_mul (b ^ t)]
  exact .sure M (cold_pure v h) hb he

lemma upper (v : Profile) (c : LocalIndex K) (t : ℝ) (L : Layout Plane X) (x : X → K) :
    Transform v c t ground 1 L x (cost v c t L x) := by
  refine .sure _ (cold_pull v (Layout.local_fst _ _) (fun _ => rfl)) (.col c x) ?_
  ext
  simp [Matrix.mulVec, dotProduct]

lemma nn (D : Transform v c t LY y LX x d) : 0 ≤ d := by
  obtain ⟨M,h,hb,_⟩ := D
  exact mul_nonneg ((cold_nn ..).trans (h (Classical.arbitrary _)))
    (Real.rpow_nonneg hb.1 _)

lemma pull [NumberField K] {f : X → Y} (h : LX.Local LY f)
    (hf : Function.Injective f) (he : ∀ i, x i = y (f i)) :
    Transform v c t LY y LX x 1 := by
  suffices Transform v c t LY y LX x (1 ^ t) by simpa
  refine .free _ (policy_pure h) (.policy c hf) ?_
  rw [policy_apply]
  exact (funext he).symm

open scoped Matrix.Norms.L2Operator in
lemma all (hy : y ≠ 0) : ∃ d, Transform v c t LY y LX x d := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  let M := Matrix.of fun j k => if k = i then x j / y i else 0
  have : ∃ b, Safe c M b := by
    cases c with
    | some σ => exact ⟨_, Op.norm (M.map σ)⟩
    | none =>
      exact ⟨_, obs_nn none (vec M), fun j k => dy_le_obs (vec M) (j,k)⟩
  obtain ⟨b,hb⟩ := this
  refine ⟨_, .sure M le_rfl hb ?_⟩
  ext
  simp [Matrix.mulVec, dotProduct, M, div_mul_cancel₀ _ hi]

lemma right [Fintype Z] [Nonempty Z] (D : Transform v c t LY y LX x d)
    (L : Layout Plane Z) (z : Z → K) :
    Transform v c t (LY.prod L) (tmul y z) (LX.prod L) (tmul x z) d := by
  obtain ⟨M,h,hb,e⟩ := D
  refine .random _ (fun i => (cold_right v LX LY L _).trans (h i)) hb.right fun i => ?_
  rw [← e i]
  funext ⟨j,k⟩
  simp [Matrix.mulVec, dotProduct, tmul, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.sum_mul, mul_assoc]

lemma translate (D : Transform v c t LY y LX x d) (h : Stable v) (z : Plane) :
    Transform v c t (LY.map (z + ·)) y (LX.map (z + ·)) x d := by
  obtain ⟨M,hM,hb,e⟩ := D
  refine .random _ (fun i => ?_) hb e
  rw [← Layout.map_prod, cold, h]
  exact hM i

end Transform
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.LocalPrice
section

/-!
## Admissible prices, without sum condition
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

structure Admissible (v : Profile) (c : LocalIndex K) (t : ℝ) (p : PlaneTensor K → ℝ) : Prop where
  tpos : 0 < t
  nn (s) : 0 ≤ p s
  zero : p 0 = 0
  one : p 1 = 1
  mul (s r) : p (s*r) = p s * p r
  pay {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {L : Layout Plane X} {N : Layout Plane Y} {x y d}
    (h : Transform v c t L x N y d) :
    p (planeTensor N y) ≤ d * p (planeTensor L x)

lemma admissible_iff (v : Profile) (c : LocalIndex K) (t : ℝ) (p : PlaneTensor K → ℝ) :
    Admissible v c t p ↔ 0 < t ∧ (∀ s, 0 ≤ p s) ∧ p 0 = 0 ∧ p 1 = 1 ∧
      (∀ s r, p (s*r) = p s * p r) ∧
      (∀ {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
        {L : Layout Plane X} {N : Layout Plane Y} {x : X → K} {y : Y → K} {d : ℝ},
        Transform v c t L x N y d → p (planeTensor N y) ≤ d * p (planeTensor L x)) := by
  constructor
  · intro h
    exact ⟨h.tpos,h.nn,h.zero,h.one,h.mul,@h.pay⟩
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨a,b,c,d,e,@f⟩

abbrev LocalPrice (v : Profile) (c : LocalIndex K) (t : ℝ) := {p // Admissible v c t p}

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}

variable (P : LocalPrice v c t)

def hom : PlaneTensor K →*₀ ℝ where
  toFun := P.val
  map_one' := P.property.one
  map_mul' := P.property.mul
  map_zero' := P.property.zero

def ρ [Finite X] (L : Layout Plane X) (x : X → K) := P.hom (planeTensor L x)
def log [Finite X] (L : Layout Plane X) (x : X → K) := Real.log (P.ρ L x)

include P in
lemma tpos : 0 < t := P.property.tpos

lemma pay [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {x y d} (h : Transform v c t LX x LY y d) :
    P.ρ LY y ≤ d * P.ρ LX x := P.property.pay h

@[simp] lemma unit : P.ρ ground 1 = 1 := P.property.one

lemma upper [Fintype X] [Nonempty X] (L : Layout Plane X) (x) :
    P.ρ L x ≤ cost v c t L x := by simpa using P.pay (.upper v c t L x)

section

variable [Finite X] [Finite Y] (L : Layout Plane X)

lemma nn (x) : 0 ≤ P.ρ L x := P.property.nn _

@[simp] lemma zero : P.ρ L 0 = 0 := by rw [ρ, planeTensor_zero.mpr rfl, map_zero]

lemma pos {x} (hx : x ≠ 0) : 0 < P.ρ L x := by
  let : Nonempty X := (Function.ne_iff.mp hx).nonempty
  let := Fintype.ofFinite X
  obtain ⟨d,h⟩ : ∃ d, Transform v c t L x ground 1 d := Transform.all hx
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by simp) (P.pay h)) h.nn

lemma exp_log {x} (hx : x ≠ 0) : Real.exp (P.log L x) = P.ρ L x :=
  Real.exp_log (P.pos L hx)

lemma mul (N : Layout Plane Y) (x y) :
    P.ρ (L.prod N) (tmul x y) = P.ρ L x * P.ρ N y :=
  P.property.mul (planeTensor L x) (planeTensor N y)

lemma log_mul (N : Layout Plane Y) {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.log (L.prod N) (tmul x y) = P.log L x + P.log N y := by
  unfold log
  rw [mul, Real.log_mul (P.pos _ hx).ne' (P.pos _ hy).ne']

lemma pow (x) (n : ℕ) : P.ρ (L.pow n) (tpow x n) = P.ρ L x ^ n := by
  rw [ρ, planeTensor_pow, map_pow]
  rfl

end

section

variable [Fintype I] {A : I → Type} [∀ i, Finite (A i)] (L : ∀ i, Layout Plane (A i))

lemma prod (x) : P.ρ (Layout.pi L) (tpi x) = ∏ i, P.ρ (L i) (x i) := by
  rw [ρ, planeTensor_prod, map_prod]
  rfl

lemma log_prod {x : ∀ i, A i → K} (hx : ∀ i, x i ≠ 0) :
    P.log (Layout.pi L) (tpi x) = ∑ i, P.log (L i) (x i) := by
  unfold log
  rw [prod, Real.log_prod (fun i _ => (P.pos _ (hx i)).ne')]

end

lemma continuous_ρ [Finite X] (L : Layout Plane X) (x) :
    Continuous (fun P : LocalPrice v c t => P.ρ L x) :=
  (continuous_apply _).comp continuous_subtype_val

lemma continuous_log [Finite X] (L : Layout Plane X) (x) :
    Continuous (fun P : LocalPrice v c t => P.log L x) := by
  by_cases hx : x = 0
  · simp [hx,log,continuous_const]
  · exact (continuous_ρ ..).log fun P => (P.pos L hx).ne'

instance : CompactSpace (LocalPrice v c t) := by
  have hc : IsClosed {p | Admissible v c t p} := by
    simp only [admissible_iff, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter isClosed_const (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
    all_goals
      repeat' refine isClosed_iInter fun _ => ?_
      first | apply isClosed_eq | apply isClosed_le
      all_goals fun_prop
  have h (s : PlaneTensor K) : ∃ C, ∀ p, Admissible v c t p → p s ≤ C := by
    induction s using planeTensor_ind with
    | mk L x => exact ⟨_, fun p hp => (show LocalPrice v c t from ⟨p,hp⟩).upper L x⟩
  choose C hC using h
  exact isCompact_iff_compactSpace.mp (isCompact_Icc.of_isClosed_subset hc
    (show _ ⊆ Set.Icc 0 C from fun p hp => ⟨hp.nn, fun s => hC s p hp⟩))

def shift (h : Stable v) (z : Plane) : LocalPrice v c t :=
  let f := Obj.map (K := K) (z + ·)
  ⟨P.val ∘ f, {
    tpos := P.tpos
    nn := fun _ => P.property.nn _
    zero := by rw [Function.comp_apply, map_zero, P.property.zero]
    one := by rw [Function.comp_apply, map_one, P.property.one]
    mul := by intro s r; simp only [Function.comp_apply,map_mul,P.property.mul]
    pay := fun D => P.pay (D.translate h z)
  }⟩

lemma shift_ρ [Finite X] (h : Stable v) (z : Plane) (L : Layout Plane X) (x) :
    (P.shift h z).ρ L x = P.ρ (L.map (z + ·)) x := rfl

lemma shift_log [Finite X] (h : Stable v) (z : Plane) (L : Layout Plane X) (x) :
    (P.shift h z).log L x = P.log (L.map (z + ·)) x := rfl

lemma shift_zero (h : Stable v) : P.shift h 0 = P := by
  apply Subtype.ext
  funext s
  exact congrArg P.val (show Obj.map (0 + ·) s = s by simp only [zero_add]; exact Obj.map_id s)

lemma shift_add (h : Stable v) (z y : Plane) :
    P.shift h (z + y) = (P.shift h y).shift h z := by
  apply Subtype.ext
  funext s
  refine congrArg P.val (show Obj.map (z + y + ·) s = Obj.map (y + ·) (Obj.map (z + ·) s)
    from ?_)
  rw [Obj.map_map, add_comm z y]
  simp [add_assoc,Function.comp_def]

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Cone
section

/-!
## The cone for multiplicative extraction
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

/-- Cone of prices in 1/w units. -/

structure Admits (v : Profile) (c : LocalIndex K) (t w : ℝ) (p : PlaneTensor K → ℝ) : Prop where
  nn (s) : 0 ≤ p s
  zero : p 0 = 0
  plus {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x y : X → K) :
    p (planeTensor L (x + y)) ≤ p (planeTensor L x) + p (planeTensor L y)
  pay {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {L : Layout Plane X} {N : Layout Plane Y} {x y d}
    (h : Transform v c t L x N y d) :
    p (planeTensor N y) ≤ d ^ w⁻¹ * p (planeTensor L x)

lemma admits_iff (v : Profile) (c : LocalIndex K) (t w : ℝ) (p : PlaneTensor K → ℝ) :
    Admits v c t w p ↔ (∀ s, 0 ≤ p s) ∧ p 0 = 0 ∧
      (∀ {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (x y : X → K),
        p (planeTensor L (x+y)) ≤ p (planeTensor L x) + p (planeTensor L y)) ∧
      (∀ {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
        {L : Layout Plane X} {N : Layout Plane Y} {x : X → K} {y : Y → K} {d : ℝ},
        Transform v c t L x N y d → p (planeTensor N y) ≤ d ^ w⁻¹ * p (planeTensor L x)) := by
  constructor
  · intro h
    exact ⟨h.nn,h.zero,@h.plus,@h.pay⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,b,@c,@d⟩

namespace Admits
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {p q : PlaneTensor K → ℝ}

lemma add (hp : Admits v c t w p) (hq : Admits v c t w q) : Admits v c t w (p + q) where
  nn _ := add_nonneg (hp.nn _) (hq.nn _)
  zero := by simp [hp.zero, hq.zero]
  plus L x y := by
    simp only [Pi.add_apply]
    exact (add_le_add (hp.plus ..) (hq.plus ..)).trans (add_add_add_comm ..).le
  pay h := by
    simp only [Pi.add_apply, mul_add]
    exact add_le_add (hp.pay h) (hq.pay h)

lemma smul (hp : Admits v c t w p) (a : ℝ) (ha : 0 ≤ a) :
    Admits v c t w (a • p) where
  nn _ := mul_nonneg ha (hp.nn _)
  zero := by simp [hp.zero]
  plus L x y := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hp.plus ..) ha
  pay h := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (hp.pay h) ha).trans (mul_left_comm ..).le

lemma shift (hp : Admits v c t w p) (s : PlaneTensor K) :
    Admits v c t w (p ∘ (· * s)) := by
  induction s using planeTensor_ind with
  | mk L z =>
    refine ⟨fun _ => hp.nn _, by simp [hp.zero], ?_, ?_⟩
    · intro X _ _ N x y
      simp only [Function.comp_apply, ← planeTensor_tmul,
        show tmul (x+y) z = tmul x z + tmul y z from funext fun _ => add_mul ..]
      exact hp.plus ..
    · intro X Y _ _ _ _ _ _ _ _ _ h
      exact hp.pay (h.right L z)

lemma closed (v : Profile) (c : LocalIndex K) (t w : ℝ) : IsClosed {p | Admits v c t w p} := by
  simp only [admits_iff, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)
  · exact isClosed_eq (continuous_apply _) continuous_const
  all_goals
    repeat' refine isClosed_iInter fun _ => ?_
    apply isClosed_le <;> fun_prop

def cone (v : Profile) (c : LocalIndex K) (t w : ℝ) : Extract (PlaneTensor K) where
  ok := Admits v c t w
  e := 1
  act x y := y * x
  nonneg hp := hp.nn
  smul hp := hp.smul
  add hp hq := hp.add hq
  shift hp := hp.shift
  unit _ _ := congrArg _ (one_mul _)
  commute _ _ _ _ := congrArg _ (mul_right_comm ..)
  bound s := by
    induction s using planeTensor_ind with
    | mk L x => exact ⟨_, fun p hp => hp.pay (.upper _ _ _ _ _)⟩
  closed := closed ..

lemma find (hp : Admits v c t w p) (he : p 1 = 1) (s : PlaneTensor K) :
    ∃ q, Admits v c t w q ∧ q 1 = 1 ∧ (∀ x y, q (x*y) = q x * q y) ∧
      ∀ b, q s < b → ∀ᶠ n : ℕ in atTop, p (s ^ n) < b ^ n := by
  let E := cone v c t w
  obtain ⟨q,⟨hq,hu⟩,hm,h⟩ := E.find (p := p) ⟨hp,he⟩ s
  refine ⟨q,hq,hu, fun x y => (hm y x).trans (mul_comm ..), ?_⟩
  have iter (n) : (E.act s)^[n] E.e = s ^ n := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]; rfl
  simpa only [iter] using h

end Admits
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Triangle
section

/-!
## Sum conditions
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

def heat (c : LocalIndex K) (t : ℝ) : ℝ :=
  match c with
  | none => 0
  | some _ => t

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

def Plus (P : LocalPrice v c t) (w : ℝ) [Finite X] (L : Layout Plane X) : Prop :=
  ∀ x y, P.ρ L (x+y) ^ w⁻¹ ≤ P.ρ L x ^ w⁻¹ + P.ρ L y ^ w⁻¹

lemma Plus.sum {P : LocalPrice v c t} [Finite X] (hw : 0 < w)
    (h : P.Plus w LX) [Fintype I] (x : I → X → K) :
    P.ρ LX (∑ i, x i) ^ w⁻¹ ≤ ∑ i, P.ρ LX (x i) ^ w⁻¹ := by
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => simp [Real.zero_rpow (inv_pos.mpr hw).ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ _).trans (add_le_add le_rfl ih)

def Weak (P : LocalPrice v c t) (w : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X), P.Plus w L

def TriangleBound (P : LocalPrice v c t) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {s : Finset Plane}
    {u : ℝ}, 0 < u → Flat.width s + heat c t ≤ u → L.supp ⊆ s → P.Plus u L

lemma isClosed_triangleBound (v : Profile) (c : LocalIndex K) (t : ℝ) :
    IsClosed {P : LocalPrice v c t | P.TriangleBound} := by
  simp only [TriangleBound,Plus,Set.ofPred_forall]
  repeat' refine isClosed_iInter fun _ => ?_
  rename_i X _ _ L s u hu _ _ x y
  have con (z) := (continuous_ρ (v := v) (c := c) (t := t) L z).rpow_const
    (fun _ => Or.inr (inv_pos.mpr hu).le)
  exact isClosed_le (con _) ((con _).add (con _))

instance : CompactSpace {P : LocalPrice v c t // P.TriangleBound} :=
  isCompact_iff_compactSpace.mp (isClosed_triangleBound ..).isCompact

lemma TriangleBound.shift {P : LocalPrice v c t} (h : P.TriangleBound) (hv : Stable v) (z : Plane) :
    (P.shift hv z).TriangleBound := by
  intro X _ _ L s u hu hu' hL x y
  simp only [shift_ρ]
  refine h hu (s := s.image (z + ·)) (by rwa [width_shift]) ?_ _ _
  rw [Layout.supp_map,Finset.coe_image]
  exact Set.image_mono hL

end LocalPrice

abbrev LocalFamily (K : Subfield ℂ) (v : Profile) (t : ℝ) :=
  (c : LocalIndex K) → {P : LocalPrice v c t // P.TriangleBound}

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Envelope
section

/-!
## Cost envelope as a starting point for extraction
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

namespace Envelope

section

variable (v : Profile) (c : LocalIndex K) (t w : ℝ)
variable [Fintype X] [Nonempty X] (L : Layout Plane X)

def offers (x : X → K) : Set ℝ :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → X → K), ∑ i, y i = x ∧
    r = ∑ i, cost v c t L (y i) ^ w⁻¹}

def val (x : X → K) := sInf (offers v c t w L x)

lemma single (x : X → K) : cost v c t L x ^ w⁻¹ ∈ offers v c t w L x :=
  ⟨Unit, inferInstance, fun _ => x, by simp, by simp⟩

lemma nonempty (x : X → K) : (offers v c t w L x).Nonempty := ⟨_, single ..⟩

lemma lower (x : X → K) : 0 ∈ lowerBounds (offers v c t w L x) := by
  rintro _ ⟨I,_,y,_,rfl⟩
  exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (cost_nn ..) _

lemma glb (x : X → K) : IsGLB (offers v c t w L x) (val v c t w L x) :=
  isGLB_csInf (nonempty ..) ⟨_, lower ..⟩

lemma nn (x : X → K) : 0 ≤ val v c t w L x := (glb ..).2 (lower ..)

@[simp] lemma zero : val v c t w L 0 = 0 := by
  refine le_antisymm ((glb ..).1 ?_) (nn ..)
  exact ⟨Empty,inferInstance,0,by simp,by simp⟩

lemma plus (x y : X → K) :
    val v c t w L (x+y) ≤ val v c t w L x + val v c t w L y := by
  apply ((glb ..).add (glb ..)).2
  rintro _ ⟨_,⟨I,_,z,rfl,rfl⟩,_,⟨J,_,u,rfl,rfl⟩,rfl⟩
  exact (glb ..).1 ⟨I ⊕ J,inferInstance,Sum.elim z u,by simp,by simp⟩

end

lemma sub_sum {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i)
    (s : Finset I) : (∑ i ∈ s, a i) ^ q ≤ ∑ i ∈ s, a i ^ q := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hq.ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (ha i)
      (Finset.sum_nonneg fun _ _ => ha _) hq.le hq1).trans (add_le_add le_rfl ih)

lemma rms [Fintype I] [Nonempty I] {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) {b : ℝ} (hb : 0 ≤ b)
    (h : ∑ i, a i ^ 2 ≤ Fintype.card I * b ^ 2) :
    ∑ i, a i ^ q ≤ Fintype.card I * b ^ q := by
  have e (x : ℝ) (hx : 0 ≤ x) : (x ^ 2) ^ (q/2) = x ^ q := by
    rw [← Real.rpow_natCast_mul hx]; congr 1; push_cast; ring
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  have j := (Real.concaveOn_rpow (p := q/2) (by positivity) (by linarith)).le_map_sum
    (t := Finset.univ) (p := fun i => a i ^ 2) (w := fun _ => (Fintype.card I : ℝ)⁻¹)
    (fun _ _ => by positivity) (by simp [hn.ne']) (fun _ _ => Set.mem_Ici.mpr (sq_nonneg _))
  simp only [smul_eq_mul, ← Finset.mul_sum, fun i => e _ (ha i)] at j
  rw [← e b hb, ← inv_mul_le_iff₀ hn]
  exact j.trans (Real.rpow_le_rpow (by positivity) ((inv_mul_le_iff₀ hn).mpr h)
    (by positivity))

variable {v : Profile} {c : LocalIndex K} {t w : ℝ}

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma fee (v : Profile) (c : LocalIndex K) (t w : ℝ) (L : Layout Plane X) (x : X → K) :
    cost v c t L x ^ w⁻¹ = cold v L x ^ w⁻¹ * obs c x ^ (t/w) := by
  rw [cost, Real.mul_rpow (cold_nn ..) (Real.rpow_nonneg (obs_nn ..) _),
    ← Real.rpow_mul (obs_nn ..), div_eq_mul_inv]

variable [NumberField K]

lemma low (v : Profile) (c : LocalIndex K) (ht : 0 < t) (hw : t ≤ w)
    (L : Layout Plane X) (x : X → K) :
    obs c x ^ (t/w) ≤ val v c t w L x := by
  have wp := ht.trans_le hw
  apply (glb ..).2
  rintro _ ⟨I,_,y,rfl,rfl⟩
  refine (Real.rpow_le_rpow (obs_nn ..) (obs_sum c y) (by positivity)).trans ?_
  refine (sub_sum (by positivity) ((div_le_one wp).mpr hw) (fun _ => obs_nn ..) _).trans
    (Finset.sum_le_sum fun i _ => ?_)
  rw [fee]
  by_cases hy : y i = 0
  · simp [hy,Real.zero_rpow (show t/w ≠ 0 by positivity)]
  exact le_mul_of_one_le_left (Real.rpow_nonneg (obs_nn ..) _)
    (Real.one_le_rpow (cold_one_le _ _ hy) (by positivity))

lemma cool_sum (ht : 0 < t) (hw : t ≤ w) [Fintype I] [Nonempty I]
    {M : I → Matrix X Y K} {a b : ℝ}
    (ha : ∀ i, cold v (LX.prod LY) (vec (M i)) ≤ a) (hb : MeanBound c M b) (y) :
    ∑ i, cost v c t LX (M i *ᵥ y) ^ w⁻¹ ≤
    Fintype.card I * ((a * b ^ t) ^ w⁻¹ * cost v c t LY y ^ w⁻¹) := by
  have wp := ht.trans_le hw
  have ap := (cold_nn ..).trans (ha (Classical.arbitrary _))
  simp only [fee]
  calc
    _ ≤ (a * cold v LY y) ^ w⁻¹ * ∑ i, obs c (M i *ᵥ y) ^ (t/w) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (cold_nn ..) ((cold_contract ..).trans
            (mul_le_mul_of_nonneg_right (ha i) (cold_nn ..))) (by positivity))
          (Real.rpow_nonneg (obs_nn ..) _)
    _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left
          (rms (by positivity) ((div_le_one wp).mpr hw) (fun _ => obs_nn ..)
            (mul_nonneg hb.1 (obs_nn ..)) (hb.sq y))
          (Real.rpow_nonneg (mul_nonneg ap (cold_nn ..)) _)).trans (le_of_eq ?_)
        rw [Real.mul_rpow ap (cold_nn ..), Real.mul_rpow hb.1 (obs_nn ..),
          Real.mul_rpow ap (Real.rpow_nonneg hb.1 _), ← Real.rpow_mul hb.1, div_eq_mul_inv]
        ring

lemma pay (ht : 0 < t) (hw : t ≤ w) {x y d}
    (D : Transform v c t LY y LX x d) :
    val v c t w LX x ≤ d ^ w⁻¹ * val v c t w LY y := by
  apply ((glb ..).mul_left (Real.rpow_nonneg D.nn _)).2
  rintro _ ⟨_,⟨J,_,z,rfl,rfl⟩,rfl⟩
  obtain @⟨I,_,_,M,a,b,ha,hb,e⟩ := D
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card I : ℝ) by positivity)
  calc
    _ ≤ ∑ i, ∑ j, cost v c t LX (M i *ᵥ z j) ^ w⁻¹ := by
        rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i _ => (glb ..).1
          ⟨J,inferInstance, fun j => M i *ᵥ z j, ?_,rfl⟩
        rw [← Matrix.mulVec_sum, e]
    _ ≤ _ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => cool_sum ht hw ha hb (z j)

lemma mono (ht : 0 < t) (hw : t ≤ w) {x : X → K} {y : Y → K} (v : Profile) (c : LocalIndex K)
    (e : planeTensor LX x = planeTensor LY y) :
    val v c t w LX x ≤ val v c t w LY y := by
  rcases Raw.obj_eq.mp e with ⟨f,h,h'⟩ | ⟨hx,hy⟩
  · simpa using pay ht hw (v := v) (c := c) (x := x) (y := y) (LX := LX) (LY := LY)
      (.pull h f.injective h')
  · simp [show x = 0 from hx, show y = 0 from hy]

theorem start (v : Profile) (c : LocalIndex K) (ht : 0 < t) (hw : t ≤ w) :
    ∃ p, Admits v c t w p ∧ p 1 = 1 ∧
      ∀ {A : Type} [Fintype A] [Nonempty A] (L : Layout Plane A) (x : A → K),
        p (planeTensor L x) = val v c t w L x := by
  have h (s : PlaneTensor K) : ∃ r, ∀ {A : Type} [Fintype A] [Nonempty A]
      (L : Layout Plane A) (x : A → K), s = planeTensor L x → r = val v c t w L x := by
    induction s using planeTensor_ind with
    | mk L y =>
      exact ⟨_, fun _ _ e => le_antisymm (mono ht hw v c e) (mono ht hw v c e.symm)⟩
  choose p hp using h
  have e {A : Type} [Fintype A] [Nonempty A] (L : Layout Plane A) (x : A → K) :=
    hp _ L x rfl
  refine ⟨p, ⟨?_,?_,?_,?_⟩, ?_, @e⟩
  · intro s
    induction s using planeTensor_ind
    rw [e]; exact nn ..
  · rw [← (planeTensor_zero (LX := ground)).mpr rfl, e, zero]
  · intros; simp only [e]; exact plus ..
  · intros; simp only [e]; exact pay ht hw ‹_›
  · rw [← planeTensor_ground, e]
    apply le_antisymm
    · simpa [cost_ground] using (glb ..).1 (single v c t w ground 1)
    · simpa [obs_unit] using low v c ht hw ground 1

end Envelope
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Words
section

/-!
## Powering and words (as for profiles; cf. `Tensor.Flat.Profile`)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable (P : LocalPrice v c t)

variable {n : ℕ}

abbrev word (x : I → X → K) (f : Fin n → I) := tpi (fun j => x (f j))

variable [Fintype I] (L : Layout Plane X)

omit [Fintype I] in
lemma word_equiv (x : I → X → K) {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n → X), (L.pow n).Local (L.pow n) e ∧
      ∀ i, word x g i = word x f (e i) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  refine ⟨Equiv.arrowCongr e.symm (Equiv.refl _), (fun _ _ _ h j => h _), fun i => ?_⟩
  symm
  change (∏ j, x (f j) (i (e j))) = ∏ j, x (g j) (i j)
  exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])

abbrev row (x : I → X → K) (a : I → Fin (n+1)) :=
  ∑ g : {g // wordType g = a}, word x g.val

lemma expansion (x : I → X → K) (n : ℕ) :
    tpow (∑ i, x i) n = ∑ a, row x a := by
  unfold row
  rw [Fintype.sum_fiberwise wordType (word x)]
  ext
  simp [word, Fintype.prod_sum]

variable [Finite X]

def pot (x : I → X → K) (u : ℝ) (a : I → Fin (n+1)) :=
  ∑ g : {g // wordType g = a}, P.ρ (L.pow n) (word x g.val) ^ u⁻¹

def charge (x : I → X → K) (u : ℝ) (f : Fin n → I) :=
  P.ρ (L.pow n) (word x f) * (Fintype.card (Profile.fiber f) : ℝ) ^ u

lemma pot_nn (x : I → X → K) (u : ℝ) (a : I → Fin (n+1)) : 0 ≤ P.pot L x u a :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (P.nn ..) _

lemma charge_nn (x : I → X → K) (u : ℝ) (f : Fin n → I) : 0 ≤ P.charge L x u f :=
  mul_nonneg (P.nn ..) (by positivity)

lemma pot_charge (x : I → X → K) (hu : 0 < u) (f : Fin n → I) :
    P.pot L x u (wordType f) = P.charge L x u f ^ u⁻¹ := by
  rw [charge, Real.mul_rpow (P.nn ..) (by positivity),
    Real.rpow_rpow_inv (by positivity) hu.ne', mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  unfold pot
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨e,hl,h⟩ := word_equiv L x g.property.symm
  unfold ρ
  rw [planeTensor_equiv e hl h]

lemma pool (x : I → X → K) (u : ℝ) (n : ℕ) :
    (∑ i, P.ρ L (x i) ^ u⁻¹) ^ n = ∑ a : I → Fin (n+1), P.pot L x u a := by
  unfold pot
  rw [Fintype.sum_fiberwise wordType (fun f => P.ρ (L.pow n) (word x f) ^ u⁻¹)]
  have h (f : Fin n → I) :
      ∏ j, P.ρ L (x (f j)) ^ u⁻¹ = P.ρ (L.pow n) (word x f) ^ u⁻¹ := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ => P.nn ..)]
    exact congrArg (· ^ u⁻¹) (P.prod _ _).symm
  rw [Finset.sum_congr rfl (fun f _ => (h f).symm),
    ← Fintype.prod_sum (fun (_ : Fin n) i => P.ρ L (x i) ^ u⁻¹)]
  simp

lemma low (x : I → X → K) (hu : 0 < u)
    (h : ∀ n (f : Fin n → I), P.charge L x u f ≤ P.ρ L (∑ i, x i) ^ n) :
    ∑ i, P.ρ L (x i) ^ u⁻¹ ≤ P.ρ L (∑ i, x i) ^ u⁻¹ := by
  have hn := Real.rpow_nonneg (P.nn L (∑ i, x i)) u⁻¹
  refine Profile.le_of_slow I hn zero_le_one fun n => ?_
  rw [pool, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases isEmpty_or_nonempty {g // wordType g = a} with he | ⟨⟨f,rfl⟩⟩
  · rw [pot,Fintype.sum_empty]
    exact pow_nonneg hn _
  · rw [pot_charge _ _ _ hu,Profile.pow_rpow_comm (P.nn ..)]
    exact Real.rpow_le_rpow (P.charge_nn ..) (h n f) (by positivity)

lemma high (x : I → X → K) (hu : 0 < u) (hw : 0 < w)
    (hp : ∀ n, P.Plus w (L.pow n))
    (h : ∀ n (f : Fin n → I),
      P.ρ (L.pow n) (row x (wordType f)) ≤ P.charge L x u f) :
    P.ρ L (∑ i, x i) ^ u⁻¹ ≤ ∑ i, P.ρ L (x i) ^ u⁻¹ := by
  have exp : u⁻¹ * (u/w) = w⁻¹ := by field_simp
  have hn : 0 ≤ ∑ i, P.ρ L (x i) ^ u⁻¹ :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (P.nn ..) _
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (P.nn ..) _) hn (div_pos hu hw),
    ← Real.rpow_mul (P.nn ..), exp]
  refine Profile.le_of_slow I (Real.rpow_nonneg hn _) zero_le_one fun n => ?_
  rw [Profile.pow_rpow_comm (P.nn ..), ← pow, expansion,
    one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine (Plus.sum hw (hp n) _).trans (Finset.sum_le_sum fun a _ => ?_)
  rcases isEmpty_or_nonempty {g // wordType g = a} with he | ⟨⟨f,rfl⟩⟩
  · rw [row,Fintype.sum_empty,P.zero,Real.zero_rpow (inv_pos.mpr hw).ne']
    positivity
  · rw [Profile.pow_rpow_comm hn, pool]
    refine (Real.rpow_le_rpow (P.nn ..) (h n f) (by positivity)).trans ?_
    rw [← exp,Real.rpow_mul (P.charge_nn ..), ← pot_charge _ _ _ hu]
    exact Real.rpow_le_rpow (P.pot_nn ..) (Finset.single_le_sum
      (fun a _ => P.pot_nn L x u a) (Finset.mem_univ (wordType f))) (by positivity)

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Archimedean
section

/-!
# Local prices at archimedean embeddings
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable {σ : K →+* ℂ} (P : LocalPrice v (some σ) t)

variable [Nonempty X] [Nonempty Y]

section

variable [Fintype X] [Fintype Y]

lemma safe (L : Layout Plane X) (N : Layout Plane Y)
    {M : Matrix X Y K} {b} (h : Op (M.map σ) b) (y) :
    P.ρ L (M *ᵥ y) ≤ cold v (L.prod N) (vec M) * b ^ t * P.ρ N y :=
  P.pay (.sure M le_rfl h rfl)

lemma pure {M : Matrix X Y K} {b} (hp : (LX.prod LY).Pure (vec M))
    (h : Op (M.map σ) b) (y) :
    P.ρ LX (M *ᵥ y) ≤ b ^ t * P.ρ LY y :=
  P.pay (.free M hp h rfl)

lemma pure_one {M : Matrix X Y K} (hp : (LX.prod LY).Pure (vec M))
    (h : Op (M.map σ) 1) (y) : P.ρ LX (M *ᵥ y) ≤ P.ρ LY y := by simpa using P.pure hp h y

end

variable [Finite X] [Finite Y]

lemma pull {f : X → Y} (hl : LX.Local LY f) (hf : Function.Injective f) (y) :
    P.ρ LX (y ∘ f) ≤ P.ρ LY y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [← policy_apply]
  exact P.pure_one (policy_pure hl) (by rw [policy_map]; exact Op.policy hf) y

lemma embed {f : X → Y} (hl : LX.Local LY f) (hf : Function.Injective f)
    (y : Y → K) (hy : ∀ j, j ∉ Set.range f → y j = 0) :
    P.ρ LX (y ∘ f) = P.ρ LY y := by
  refine le_antisymm (P.pull hl hf _) ?_
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  conv_lhs => rw [← policy_transpose_apply hf y hy]
  exact P.pure_one (policy_transpose_pure hl)
    (by rw [Matrix.transpose_map,policy_map]; exact (Op.policy hf).transpose) _

lemma mask {f : X → K} (hf : LX.Pure f) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, ‖σ (f i)‖ ≤ b) (x) :
    P.ρ LX (fun i => f i * x i) ≤ b ^ t * P.ρ LX x := by
  let := Fintype.ofFinite X
  rw [show (fun i => f i * x i) = Matrix.diagonal f *ᵥ x by
    funext i; simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply]]
  refine P.pure ?_ ?_ _
  · refine ((hf.pull (LX.local_fst LX)).mul (policy_pure (K := K) LX.local_id)).congr ?_
    intro i
    simp [vec,Matrix.diagonal_apply,policy]
  · rw [show (Matrix.diagonal f).map σ = Matrix.diagonal (σ ∘ f) by
      ext; simp [Matrix.diagonal_apply,apply_ite σ]]
    exact Op.diagonal _ hb h

lemma smul_le (L : Layout Plane X) (a : K) (x) :
    P.ρ L (a • x) ≤ ‖σ a‖ ^ t * P.ρ L x :=
  P.mask (L.pure_const a) (norm_nonneg _) (fun _ => le_rfl) x

lemma smul (L : Layout Plane X) (a : K) (x) :
    P.ρ L (a • x) = ‖σ a‖ ^ t * P.ρ L x := by
  by_cases ha : a = 0
  · simp [ha,Real.zero_rpow P.tpos.ne']
  have h := P.smul_le L a⁻¹ (a • x)
  rw [inv_smul_smul₀ ha,map_inv₀,norm_inv,Real.inv_rpow (norm_nonneg _)] at h
  have : 0 < ‖σ a‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr ha)
  exact le_antisymm (P.smul_le ..) ((le_inv_mul_iff₀ (by positivity)).mp h)

lemma lower (L : Layout Plane X) (x) (i : X) : ‖σ (x i)‖ ^ t ≤ P.ρ L x := by
  have h := P.pull (ground.local_const L i) (fun _ _ _ => Subsingleton.elim ..) x
  rwa [show x ∘ (fun _ : Unit => i) = x i • 1 from funext fun _ => (mul_one _).symm,
    smul, P.unit, mul_one] at h

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Powers
section

/-!
# Local prices from the growth of tensor powers
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}

lemma Admits.mint {q} (hq : Admits v c t w q) (he : q 1 = 1)
    (hm : ∀ s r, q (s*r) = q s * q r) (ht : 0 < t) (hw : 0 < w) :
    ∃ P : LocalPrice v c t, P.Weak w ∧ ∀ s, P.val s ^ w⁻¹ = q s := by
  let p (s) := q s ^ w
  have eq (s) : p s ^ w⁻¹ = q s := Real.rpow_rpow_inv (hq.nn s) hw.ne'
  refine ⟨⟨p,{
    tpos := ht
    nn := fun _ => Real.rpow_nonneg (hq.nn _) _
    zero := by simp [p,hq.zero,Real.zero_rpow hw.ne']
    one := by simp [p,he]
    mul := by intro s r; simp [p,hm,Real.mul_rpow (hq.nn s) (hq.nn r)]
    pay := by
      intro X Y _ _ _ _ L N x y d D
      refine (Real.rpow_le_rpow (hq.nn _) (hq.pay D) hw.le).trans ?_
      rw [Real.mul_rpow (Real.rpow_nonneg D.nn _) (hq.nn _),
        Real.rpow_inv_rpow D.nn hw.ne']
  }⟩, ?_, eq⟩
  intro X _ _ L x y
  let := Fintype.ofFinite X
  change p _ ^ _ ≤ p _ ^ _ + p _ ^ _
  simpa only [eq] using hq.plus L x y

variable [Fintype X] [Nonempty X]

/-- Harvested through powers -/
def PowerGrowth (P : LocalPrice v c t) (w : ℝ) (L : Layout Plane X) (x : X → K) : Prop :=
  ∀ a, P.log L x < a → ∀ᶠ n : ℕ in atTop,
    Envelope.val v c t w (L.pow n) (tpow x n) < Real.exp (n * a) ^ w⁻¹

lemma exists_price [NumberField K] (v : Profile) (c : LocalIndex K) (ht : 0 < t) (hw : t ≤ w)
    (L : Layout Plane X) {x : X → K} (hx : x ≠ 0) :
    ∃ P : LocalPrice v c t, P.Weak w ∧ PowerGrowth P w L x := by
  have wp := ht.trans_le hw
  obtain ⟨p,hp,he,pe⟩ := Envelope.start v c ht hw
  obtain ⟨q,hq,hqe,hqm,high⟩ := hp.find he (planeTensor L x)
  obtain ⟨P,hP,qP⟩ := hq.mint hqe hqm ht wp
  refine ⟨P,hP, fun a ha => ?_⟩
  have h : q (planeTensor L x) < Real.exp a ^ w⁻¹ := by
    rw [← qP]
    exact Real.rpow_lt_rpow (P.nn _ _) ((P.exp_log L hx).symm.trans_lt (Real.exp_lt_exp.mpr ha))
      (inv_pos.mpr wp)
  filter_upwards [high _ h] with n hn
  rw [← pe, planeTensor_pow, Real.exp_nat_mul, ← Profile.pow_rpow_comm (Real.exp_pos _).le]
  exact hn

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.SharpBounds
section

/-!
## Sharpening ordinary sums, including the heat-free dyadic rule
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable [Fintype I] [Nonempty I] [Fintype X] [Fintype Y]

lemma cold_blend [Nonempty X] (hv : v.Tight) (hL : LX.supp ⊆ s) (x : I → X → K)
    (h : ∀ i, cold v LX (x i) ≤ 1) :
    cold v LX (∑ i, x i) ≤ (Fintype.card I : ℝ) ^ Flat.width s := by
  obtain ⟨i,hi⟩ := v.sum hL (fun j => K.subtype ∘ x j)
  unfold cold
  rw [show K.subtype ∘ ∑ i, x i = ∑ i, K.subtype ∘ x i by ext; simp]
  refine hi.trans ?_
  rw [hv.overhead,mul_comm (Flat.width s),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),rpow_bits]
  exact mul_le_of_le_one_left (by positivity) (h i)

variable [NumberField K]

omit [Nonempty I] in
lemma safe_blend (M : I → Matrix X Y K) (h : ∀ i, Safe c (M i) 1) (t : ℝ) :
    ∃ b, Safe c (∑ i, M i) b ∧ b ^ t = (Fintype.card I : ℝ) ^ heat c t := by
  cases c with
  | none =>
    refine ⟨1, ⟨zero_le_one, fun j k => ?_⟩, by simp [heat]⟩
    rw [Matrix.sum_apply]
    exact dy_sum zero_le_one (fun i => (h i).2 j k)
  | some σ =>
    refine ⟨_, ?_, rfl⟩
    rw [Safe, show (∑ i, M i).map σ = ∑ i, (M i).map σ by ext; simp [Matrix.sum_apply]]
    convert Op.sum Finset.univ (fun i (_ : i ∈ Finset.univ) =>
      show Op _ _ from h i) using 1
    simp

namespace LocalPrice

variable (P : LocalPrice v c t)

lemma shuffle [Nonempty X] (hv : v.Tight) (hL : LX.supp ⊆ s) (hu : Flat.width s + heat c t ≤ u)
    (x : X → K) (y : I → X → K)
    (h : ∀ i, ∃ e : Equiv.Perm X, LX.Local LX e ∧ ∀ j, y i j = x (e j)) :
    P.ρ LX (∑ i, y i) ≤ P.ρ LX x * (Fintype.card I : ℝ) ^ u := by
  choose e hl he using h
  let M (i) := policy K (e i)
  obtain ⟨b,hb,eb⟩ := safe_blend M (fun i => .policy c (e i).injective) t
  have hc : cold v (LX.prod LX) (vec (∑ i, M i)) ≤ (Fintype.card I : ℝ) ^ Flat.width s := by
    rw [show vec (∑ i, M i) = ∑ i, vec (M i) by ext; simp [vec, Matrix.sum_apply]]
    exact cold_blend hv ((LX.supp_prod _).trans (Set.union_subset hL hL)) _
      (fun i => cold_pure v (policy_pure (hl i)))
  have ok : (∑ i, M i) *ᵥ x = ∑ i, y i := by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun i _ =>
      (policy_apply _ _).trans (funext (he i)).symm
  refine (P.pay (.sure _ hc hb ok)).trans ?_
  rw [eb, ← Real.rpow_add (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Fintype.card_pos) hu)
    (P.nn ..)

lemma sharpen (hv : v.Tight) (hw : 0 < w) (h : P.Weak w) : P.TriangleBound := by
  intro A _ _ L s u hu hu' hL x y
  let := Fintype.ofFinite A
  have high := P.high L ![x,y] hu hw (fun n => h (L.pow n))
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at high
  refine high fun n f => ?_
  let : Nonempty (Profile.fiber f) := ⟨⟨f,rfl⟩⟩
  exact P.shuffle hv ((L.supp_pow _).trans hL) hu' (word ![x,y] f)
    (fun g : Profile.fiber f => word ![x,y] g.val)
    (fun g => word_equiv _ _ g.property.symm)

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Label
section

/-!
## Exact labeling
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

lemma label_ne (J X : Type) [Nonempty X] : shared J X K ≠ 0 :=
  fun h => by simpa [shared] using congrFun h (fun _ => Classical.arbitrary X)

lemma label_embedding (σ : K →+* ℂ) (J X : Type) :
    σ ∘ shared J X K = shared J X ℂ := by
  ext; simp [shared, apply_ite σ]

lemma label_cold (K : Subfield ℂ) (hv : v.Tight) (s : Finset Plane)
    (X : Type) [Fintype X] [Nonempty X] :
    cold v (sh s X) (shared s X K) = (Fintype.card X : ℝ) ^ Flat.width s := by
  rw [cold,label_embedding,v.sh_eq_exp,hv.overhead,mul_comm (Flat.width s),
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),rpow_bits]

lemma label_length (J X : Type) [Fintype X] [Nonempty J] [Fintype (J → X)] :
    eu (shared J X ℂ) ^ 2 = Fintype.card X := by
  rw [eu_sq]
  have e (f) : ‖shared J X ℂ f‖ ^ 2 = shared J X ℝ f * 1 := by
    unfold shared; split <;> simp
  simp only [e]
  rw [Layout.sum_shared_mul]
  simp

namespace LocalPrice

variable {σ : K →+* ℂ} (P : LocalPrice v (some σ) t)

def label (s : Finset Plane) (X : Type) [Finite X] :=
  P.ρ (sh s X) (shared s X K)

lemma label_pos (s : Finset Plane) (X : Type) [Finite X] [Nonempty X] :
    0 < P.label s X :=
  P.pos _ (label_ne _ _)

def Sharp : Prop :=
  ∀ s : Finset Plane, s.Nonempty → P.label s (ZMod 2) = (2 : ℝ) ^ (Flat.width s + t/2)

lemma label_le (hv : v.Tight) (hs : s.Nonempty) (X : Type) [Fintype X] [Nonempty X] :
    P.label s X ≤ (Fintype.card X : ℝ) ^ (Flat.width s + t/2) := by
  let : Nonempty (↥s) := hs.to_subtype
  refine (P.upper (sh s X) _).trans ?_
  rw [cost,label_cold K hv,obs,label_embedding, Real.rpow_add (by positivity),
    ← label_length s X, ← Real.rpow_natCast_mul (eu_nonneg _),
    ← Real.rpow_natCast_mul (eu_nonneg _)]
  apply le_of_eq
  push_cast; rw [show 2 * (t/2) = t by ring]

lemma label_mono (s : Finset Plane)
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (h : Fintype.card X ≤ Fintype.card Y) :
    P.label s X ≤ P.label s Y := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  let g : (s → X) → (s → Y) := fun p => f ∘ p
  have hl : (sh s X).Local (sh s Y) g :=
    fun _ _ _ h i hi => congrArg f (h i hi)
  have hg : Function.Injective g := fun _ _ h => funext fun i => f.injective (congrFun h i)
  have e : shared s Y K ∘ g = shared s X K := by
    funext p
    simp [shared,g]
  unfold label
  rw [← e]
  exact P.pull hl hg _

lemma label_pow (s : Finset Plane) (X : Type) [Finite X] (n : ℕ) :
    P.label s X ^ n = P.label s (Fin n → X) := by
  unfold label ρ
  rw [← map_pow]
  exact congrArg _ (Raw.label_pow K (X := X) (fun i : s => (i : Plane)) n)

lemma label_eq (hv : v.Tight) (hs : s.Nonempty) (hp : P.Sharp)
    (X : Type) [Fintype X] [Nonempty X] :
    P.label s X = (Fintype.card X : ℝ) ^ (Flat.width s + t/2) := by
  let u := Flat.width s + t/2
  have hu : 0 ≤ u := add_nonneg (PeriodRelations.TensorCost.width_nonneg _) (by have := P.tpos; positivity)
  refine le_antisymm (P.label_le hv hs X) ?_
  by_contra! hn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((2:ℝ) ^ u)
    ((one_lt_div (P.label_pos s X)).mpr hn)
  change _ < ((_ ^ u) / _) ^ n at hn
  rw [div_pow, lt_div_iff₀ (pow_pos (P.label_pos s X) n),
    Profile.pow_rpow_comm (by positivity)] at hn
  obtain ⟨m,lo,hi⟩ := exists_nat_pow_near (x := Fintype.card X ^ n)
    (by exact Nat.succ_le_of_lt (by positivity)) (show 1 < 2 by decide)
  have pm := P.label_mono s (X := Fin m → ZMod 2) (Y := Fin n → X)
    (by simpa [ZMod.card])
  rw [← label_pow, ← label_pow, hp s hs, Profile.pow_rpow_comm (by positivity)] at pm
  rw [pow_succ'] at hi
  refine hn.not_ge ((Real.rpow_le_rpow (by positivity)
    (show (Fintype.card X : ℝ)^n ≤ 2 * 2^m by exact_mod_cast hi.le) hu).trans ?_)
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left pm (by positivity)

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Sparse
section

/-!
## Sparse support relabeling
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable {σ : K →+* ℂ} (P : LocalPrice v (some σ) t)

lemma extend_local [Nonempty Y] {p : I → X} {q : I → Y}
    (h : ∀ i j a, LX.rel a (p i) (p j) → LY.rel a (q i) (q j)) :
    ∃ f, LX.Local LY f ∧ ∀ i, f (p i) = q i := by
  have ft (a) : Function.FactorsThrough (LY.coord a ∘ q) (LX.coord a ∘ p) :=
    fun i j e => LY.at_coord _ _ _ (h i j a ((LX.coord_eq_iff ..).mp e))
  choose g hg using fun a => (Function.factorsThrough_iff _).mp (ft a)
  let f x := LY.legEquiv.symm fun a => g a (LX.coord a x)
  have e x a : LY.coord a (f x) = g a (LX.coord a x) :=
    congrFun (LY.legEquiv.apply_symm_apply _) a
  refine ⟨f, fun a x y hr => ?_, fun i => LY.separate fun a => ?_⟩
  · rw [← LY.coord_eq_iff,e,e, LX.at_coord _ _ _ hr]
  · rw [← LY.coord_eq_iff,e]
    exact congrFun (hg a).symm i

lemma sparse [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {x : X → K} {y : Y → K}
    (p : I → X) (q : I → Y)
    (hl : ∀ i j a, LX.rel a (p i) (p j) ↔ LY.rel a (q i) (q j))
    (he : ∀ i, x (p i) = y (q i))
    (hx : ∀ j, x j ≠ 0 → j ∈ Set.range p)
    (hy : ∀ j, y j ≠ 0 → j ∈ Set.range q) :
    P.ρ LX x = P.ρ LY y := by
  obtain ⟨f,lf,ef⟩ := extend_local (fun i j a => (hl i j a).mp)
  obtain ⟨g,lg,eg⟩ := extend_local (fun i j a => (hl i j a).mpr)
  let z (j : X × Y) := if ∃ i, (p i, q i) = j then x j.1 else 0
  have ex : x = z ∘ (fun j => (j,f j)) := by
    funext j
    dsimp [z]
    split
    · rfl
    · rename_i n
      by_contra h
      obtain ⟨i,rfl⟩ := hx j h
      exact n ⟨i,by rw [ef]⟩
  have ey : y = z ∘ (fun j => (g j,j)) := by
    funext j
    dsimp [z]
    split
    · rename_i h
      obtain ⟨i,h⟩ := h
      obtain rfl : q i = j := congrArg Prod.snd h
      rw [eg,he]
    · rename_i n
      by_contra h
      obtain ⟨i,rfl⟩ := hy j h
      exact n ⟨i,by rw [eg]⟩
  rw [ex,ey]
  trans P.ρ (LX.prod LY) z
  · refine P.embed (LX.local_id.prod lf) (fun _ _ e => congrArg Prod.fst e) z
      (fun j n => ite_eq_right ?_)
    rintro ⟨i,rfl⟩
    exact n ⟨p i,Prod.ext rfl (ef _)⟩
  · symm
    refine P.embed (lg.prod LY.local_id) (fun _ _ e => congrArg Prod.snd e) z
      (fun j n => ite_eq_right ?_)
    rintro ⟨i,rfl⟩
    exact n ⟨q i,Prod.ext (eg _) rfl⟩

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.GeometricMean
section

/-!
## Cheap splitting at the geometric mean
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

lemma ratio_geom (hu : 0 < u) (ht : 0 < t) {a b A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 < A) (hB : 0 < B) :
    min (a ^ u⁻¹ / A ^ u⁻¹) (b / B) ≤
      (a * b ^ t) ^ (u+t)⁻¹ / (A * B ^ t) ^ (u+t)⁻¹ := by
  rw [← Real.div_rpow ha hA.le, ← Real.div_rpow (by positivity) (by positivity),
    mul_div_mul_comm, ← Real.div_rpow hb hB.le]
  let m := min ((a/A) ^ u⁻¹) (b/B)
  have hm : 0 ≤ m := by unfold m; positivity
  calc
    _ = (m ^ (u+t)) ^ (u+t)⁻¹ :=
        (Real.rpow_rpow_inv hm (by positivity)).symm
    _ ≤ _ := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [Real.rpow_add_of_nonneg hm hu.le ht.le]
        refine mul_le_mul ?_ (Real.rpow_le_rpow hm (min_le_right ..) ht.le)
          (by positivity) (by positivity)
        exact (Real.rpow_le_rpow hm (min_le_left ..) hu.le).trans
          (Real.rpow_inv_rpow (by positivity) hu.ne').le

variable [Fintype X] [Nonempty X]

lemma cold_sum (hL : LX.supp ⊆ s) (hu : 0 < v.overhead s) [Fintype I] (x : I → X → K) :
    cold v LX (∑ i, x i) ^ (v.overhead s)⁻¹ ≤ ∑ i, cold v LX (x i) ^ (v.overhead s)⁻¹ := by
  unfold cold
  rw [show K.subtype ∘ ∑ i, x i = ∑ i, K.subtype ∘ x i from by ext; simp]
  exact v.sum_le hL _ hu

lemma split_some (v : Profile) (c : LocalIndex K) (L : Layout Plane X) (hu : 0 < u) (ht : 0 < t)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (x : X → K) :
    let r := cost v c t L x ^ (u+t)⁻¹ / (A * B ^ t) ^ (u+t)⁻¹
    ∃ y, cold v L (x-y) ^ u⁻¹ / A ^ u⁻¹ ≤ r ∧ obs c y / B ≤ r := by
  intro r
  have hr : 0 ≤ r := div_nonneg (Real.rpow_nonneg (cost_nn ..) _) (by positivity)
  rcases min_le_iff.mp (ratio_geom hu ht (cold_nn v L x) (obs_nn c x) hA hB) with hl | hh
  · refine ⟨0, ?_, ?_⟩
    · rw [sub_zero]; exact hl
    · simpa using hr
  · exact ⟨x, by simpa [Real.zero_rpow (inv_pos.mpr hu).ne'] using hr, hh⟩

lemma split_env [NumberField K] (hL : LX.supp ⊆ s) (hu : 0 < v.overhead s) (ht : 0 < t)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {x : X → K}
    (h : Envelope.val v c t (v.overhead s + t) LX x < (A * B ^ t) ^ (v.overhead s + t)⁻¹) :
    ∃ y, cold v LX (x-y) ≤ A ∧ obs c y ≤ B := by
  obtain ⟨_,⟨J,_,z,rfl,rfl⟩,_,hz⟩ := (Envelope.glb ..).exists_between h
  choose y hc ho using fun j => split_some v c LX hu ht hA hB (z j)
  refine ⟨∑ j, y j, ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    apply (Real.rpow_le_rpow_iff (cold_nn ..) hA.le (inv_pos.mpr hu)).mp
    refine (cold_sum hL hu _).trans ?_
    rw [← div_le_one (by positivity), Finset.sum_div]
    refine (Finset.sum_le_sum fun j _ => hc j).trans ?_
    rw [← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hz.le
  · refine (obs_sum c y).trans ?_
    rw [← div_le_one hB, Finset.sum_div]
    refine (Finset.sum_le_sum fun j _ => ho j).trans ?_
    rw [← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hz.le

lemma PowerGrowth.split [NumberField K] {P : LocalPrice v c t} {x : X → K}
    (h : PowerGrowth P (v.overhead s + t) LX x) (hL : LX.supp ⊆ s) (hu : 0 < v.overhead s)
    {a b : ℝ} (hab : P.log LX x < a + b*t) :
    ∀ᶠ n : ℕ in atTop, ∃ y,
      cold v (LX.pow n) (tpow x n - y) ≤ Real.exp (n*a) ∧ obs c y ≤ Real.exp (n*b) := by
  filter_upwards [h _ hab] with n hn
  refine split_env ((LX.supp_pow _).trans hL) hu P.tpos (Real.exp_pos _) (Real.exp_pos _) ?_
  rwa [← Real.exp_mul, ← Real.exp_add, mul_assoc, ← mul_add]

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Surplus
section

/-!
## Surplus and its nonnegativity
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

def frost (v : Profile) (L : Layout Plane X) (x : X → K) := Real.log (cold v L x)

structure NonzeroIntegral (x : X → K) : Prop where
  ne : x ≠ 0
  int (i) : IsIntegral ℤ (x i)

def priceAt (p : LocalFamily K v t) (c : LocalIndex K) : LocalPrice v c t := (p c).val

lemma priceAt_triangle (p : LocalFamily K v t) (c : LocalIndex K) : (priceAt p c).TriangleBound := (p c).property

variable [NumberField K]

/-- Average arch log price -/
def arch [Finite X] (p : LocalFamily K v t) (L : Layout Plane X) (x : X → K) :=
  𝔼 σ, (priceAt p (some σ)).log L x

def surplus [Finite X] (L : Layout Plane X) (x : X → K) (p : LocalFamily K v t) :=
  arch p L x + (priceAt p none).log L x - 2 * frost v L x

lemma nonneg_of_grown [Fintype X] [Nonempty X] (hb : Height K v)
    (p : LocalFamily K v t) {x : X → K} (hx : NonzeroIntegral x)
    (hL : LX.supp ⊆ s) (hu : 0 < v.overhead s)
    (hg : ∀ c, PowerGrowth (priceAt p c) (v.overhead s + t) LX x) :
    0 ≤ surplus LX x p := by
  by_contra! hn
  obtain ⟨δ,hd,d⟩ := exists_between (show 0 < -surplus LX x p / 4 by
    exact div_pos (neg_pos.mpr hn) (by norm_num))
  let a := frost v LX x - δ
  let err (c : LocalIndex K) := ((priceAt p c).log LX x + δ - a) / t
  have ht := (priceAt p none).tpos
  have he : (𝔼 σ, (err (some σ) + err none)) < 0 := by
    rw [Finset.expect_add_distrib,Fintype.expect_const]
    unfold err
    rw [← Finset.expect_div,Finset.expect_sub_distrib,Finset.expect_add_distrib,
      Fintype.expect_const,Fintype.expect_const,← add_div,div_lt_iff₀ ht,zero_mul]
    unfold a
    unfold surplus arch at d
    linarith only [d]
  rw [Fintype.expect_eq_sum_div_card, div_lt_iff₀ (by positivity), zero_mul] at he
  have ec (c : LocalIndex K) : (priceAt p c).log LX x < a + err c * t := by
    unfold err
    rw [div_mul_cancel₀ _ ht.ne', add_sub_cancel]
    exact lt_add_of_pos_right _ hd
  refine hb LX x hx.ne hx.int (fun σ => err (some σ)) _ δ hd he ?_
  filter_upwards [eventually_all.mpr fun c => (hg c).split hL hu (ec c)] with n h
  obtain ⟨y,hy,hy'⟩ := h none
  exact ⟨fun σ => h (some σ),y,hy,dy_bound (Real.exp_pos _) (obs_none_le.mp hy')⟩

/-- Fundamental product inequality for some LocalFamily (depending on the test x). -/
theorem surplus_survives (hb : Height K v) (hv : v.Tight) (ht : 0 < t)
    [Finite X] (L : Layout Plane X) {x : X → K} (hx : NonzeroIntegral x) :
    ∃ p : LocalFamily K v t, 0 ≤ surplus L x p := by
  let := Fintype.ofFinite X
  let : Nonempty X := (Function.ne_iff.mp hx.ne).nonempty
  obtain ⟨a,b,hab⟩ := exists_pair_ne Plane
  let S := insert a (insert b L.finite_supp.toFinset)
  have hs : 1 < S.card := Finset.one_lt_card.mpr ⟨a,by simp [S],b,by simp [S],hab⟩
  have hL : L.supp ⊆ S := fun i hi => by simp [S,hi]
  have hu := hv.pos hs
  choose P hP hg using fun c => exists_price v c ht (le_add_of_nonneg_left hu.le) L hx.ne
  exact ⟨fun c => ⟨P c, (P c).sharpen hv (add_pos hu ht) (hP c)⟩,
    nonneg_of_grown hb _ hx hL hu hg⟩

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.LogPrice
section

/-!
## Log price bookkeeping
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

lemma LocalPrice.log_le {P : LocalPrice v c t} [Finite X] {x : X → K}
    (hx : x ≠ 0) {a : ℝ} (h : P.ρ LX x ≤ Real.exp a) : P.log LX x ≤ a := by
  rwa [← Real.exp_le_exp, P.exp_log _ hx]

lemma LocalPrice.log_add_le {P : LocalPrice v c t} [Finite X] [Finite Y] {x : X → K} {y : Y → K}
    (hx : x ≠ 0) (hy : y ≠ 0) {a : ℝ} (h : P.ρ LX x ≤ Real.exp a * P.ρ LY y) :
    P.log LX x ≤ a + P.log LY y := by
  apply LocalPrice.log_le hx
  rwa [Real.exp_add, P.exp_log _ hy]

lemma two_exp (a : ℝ) : Real.exp (a * Real.log 2) = 2 ^ a := by
  rw [mul_comm,Real.exp_mul,Real.exp_log (by norm_num)]

lemma LocalPrice.log_charge {P : LocalPrice v c t} [Finite X] [Finite Y] {x : X → K} {y : Y → K}
    (hx : x ≠ 0) (hy : y ≠ 0) {a : ℝ} (h : P.ρ LX x ≤ 2 ^ a * P.ρ LY y) :
    P.log LX x ≤ a * Real.log 2 + P.log LY y :=
  LocalPrice.log_add_le hx hy (by rwa [two_exp])

lemma sturdy_ground : NonzeroIntegral (1 : Unit → K) := ⟨one_ne_zero, fun _ => isIntegral_one⟩

lemma sturdy_mul {x : X → K} {y : Y → K} (hx : NonzeroIntegral x) (hy : NonzeroIntegral y) :
    NonzeroIntegral (tmul x y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.ne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy.ne
  exact ⟨fun h => mul_ne_zero hi hj (congrFun h (i,j)), fun p => (hx.int _).mul (hy.int _)⟩

section
variable [Fintype I] {A : I → Type}

lemma tpi_nz {x : ∀ i, A i → K} (hx : ∀ i, x i ≠ 0) : tpi x ≠ 0 := by
  choose f h using fun i => Function.ne_iff.mp (hx i)
  exact fun h' => Finset.prod_ne_zero_iff.mpr (fun i _ => h i) (congrFun h' f)

lemma sturdy_prod {x : ∀ i, A i → K} (hx : ∀ i, NonzeroIntegral (x i)) : NonzeroIntegral (tpi x) :=
  ⟨tpi_nz fun i => (hx i).ne, fun j =>
    (integralClosure ℤ K).prod_mem fun i _ => (hx i).int (j i)⟩

variable [∀ i, Finite (A i)] (v : Profile) (L : ∀ i, Layout Plane (A i))

lemma cold_prod [∀ i, Nonempty (A i)] (x : ∀ i, A i → K) :
    cold v (Layout.pi L) (tpi x) = ∏ i, cold v (L i) (x i) := by
  unfold cold
  rw [show K.subtype ∘ tpi x = tpi (fun i => K.subtype ∘ x i) by ext; simp, v.prod]

lemma frost_prod [∀ i, Nonempty (A i)] {x : ∀ i, A i → K} (hx : ∀ i, x i ≠ 0) :
    frost v (Layout.pi L) (tpi x) = ∑ i, frost v (L i) (x i) := by
  unfold frost
  rw [cold_prod, Real.log_prod (fun i _ => (cold_pos _ _ (hx i)).ne')]

lemma arch_prod [NumberField K] {v : Profile} (p : LocalFamily K v t) {x : ∀ i, A i → K}
    (hx : ∀ i, x i ≠ 0) :
    arch p (Layout.pi L) (tpi x) = ∑ i, arch p (L i) (x i) := by
  unfold arch
  simp only [LocalPrice.log_prod _ _ hx]
  rw [Finset.expect_sum_comm]

end

lemma exp_frost [Finite X] [Nonempty X] (v : Profile) (L : Layout Plane X)
    {x : X → K} (hx : x ≠ 0) :
    Real.exp (frost v L x) = cold v L x := Real.exp_log (cold_pos v L hx)

lemma frost_shift [Finite X] [Nonempty X] (hv : Stable v) (z : Plane)
    (L : Layout Plane X) (x : X → K) :
    frost v (L.map (z + ·)) x = frost v L x := by unfold frost cold; rw [hv]

lemma dy_sturdy [Finite X] [Nonempty X] [NumberField K] (P : LocalPrice v none t)
    (L : Layout Plane X) {x : X → K} (hx : NonzeroIntegral x) :
    P.log L x ≤ frost v L x := by
  let := Fintype.ofFinite X
  apply LocalPrice.log_le hx.ne
  rw [exp_frost _ _ hx.ne]
  exact (P.upper L x).trans (mul_le_of_le_one_right (cold_nn ..)
    (Real.rpow_le_one (obs_nn ..) (obs_none_le.mpr fun i => dy_integral (hx.int _)) P.tpos.le))

def LocalFamily.shift (hv : Stable v) (z : Plane) (p : LocalFamily K v t) : LocalFamily K v t :=
  fun c => ⟨(priceAt p c).shift hv z, LocalPrice.TriangleBound.shift (priceAt_triangle p c) hv z⟩

variable [NumberField K] [Finite X] [Finite Y]

lemma arch_shift (hv : Stable v) (z : Plane) (p : LocalFamily K v t) (L : Layout Plane X) (x) :
    arch (LocalFamily.shift hv z p) L x = arch p (L.map (z + ·)) x := rfl

lemma continuous_arch (L : Layout Plane X) (x : X → K) :
    Continuous (fun p : LocalFamily K v t => arch p L x) := by
  simp only [arch,Fintype.expect_eq_sum_div_card]
  exact (continuous_finsetSum _ fun σ _ =>
    (LocalPrice.continuous_log L x).comp (continuous_subtype_val.comp (continuous_apply (some σ))))
    |>.div_const _

lemma continuous_surplus (L : Layout Plane X) (x : X → K) :
    Continuous (surplus L x : LocalFamily K v t → ℝ) :=
  ((continuous_arch L x).add
    ((LocalPrice.continuous_log L x).comp (continuous_subtype_val.comp
      (continuous_apply none)))).sub continuous_const

lemma surplus_ground (p : LocalFamily K v t) : surplus ground 1 p = 0 := by
  simp [surplus,arch,frost,LocalPrice.log]

variable [Nonempty X] [Nonempty Y]

lemma surplus_mul (L : Layout Plane X) (N : Layout Plane Y) {x : X → K} {y : Y → K}
    (hx : x ≠ 0) (hy : y ≠ 0) (p : LocalFamily K v t) :
    surplus (L.prod N) (tmul x y) p = surplus L x p + surplus N y p := by
  simp only [surplus,arch,frost,cold_tmul,LocalPrice.log_mul _ _ _ hx hy,Finset.expect_add_distrib]
  rw [Real.log_mul (cold_pos _ _ hx).ne' (cold_pos _ _ hy).ne']
  ring

lemma surplus_shift (hv : Stable v) (z : Plane) (p : LocalFamily K v t) (L : Layout Plane X) (x) :
    surplus L x (LocalFamily.shift hv z p) = surplus (L.map (z + ·)) x p := by
  unfold surplus
  rw [frost_shift hv]; rfl

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Selection
section

/-!
# Selection of a family of prices with sharp label bounds
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

abbrev die (s : Finset Plane) := sh s (ZMod 2)

abbrev face (K : Subfield ℂ) (s : Finset Plane) := shared s (ZMod 2) K

def par (t : ℝ) (s : Finset Plane) := (Flat.width s + t/2) * Real.log 2

/-- label redemption goal -/
def LabelApprox (K : Subfield ℂ) (v : Profile) (t : ℝ) : Prop :=
  ∀ s : Finset Plane, s.Nonempty → ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (z : I → Plane),
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (L : Layout Plane A) (y : A → K),
      NonzeroIntegral y ∧ ∀ σ (P : LocalPrice v (some σ) t),
        P.log L y - frost v L y ≤
        ∑ i, (P.log ((die s).map (z i + ·)) (face K s) - par t s + ε)

variable [NumberField K]

def scores (K : Subfield ℂ) [NumberField K] (v : Profile) (t : ℝ) :
    AddSubmonoid (LocalFamily K v t → ℝ) := {
  carrier := {f | ∃ (A : Type) (_ : Finite A) (_ : Nonempty A)
    (L : Layout Plane A) (x : A → K), NonzeroIntegral x ∧ f = surplus L x}
  zero_mem' := ⟨Unit, inferInstance, inferInstance, ground,1,sturdy_ground,
    funext fun p => (surplus_ground p).symm⟩
  , add_mem' := by
    rintro _ _ ⟨A,_,_,L,x,hx,rfl⟩ ⟨B,_,_,N,y,hy,rfl⟩
    exact ⟨A × B,inferInstance,inferInstance,L.prod N,_,sturdy_mul hx hy,
      funext fun p => (surplus_mul L N hx.ne hy.ne p).symm⟩ }

def scoreSystem (hb : Height K v) (hv : v.Tight) (hk : Stable v) (ht : 0 < t) :
    ScoreSystem Plane (LocalFamily K v t) where
  shift := LocalFamily.shift hk
  base p := funext fun c => Subtype.ext ((priceAt p c).shift_zero hk)
  compose z y p := funext fun c => Subtype.ext ((priceAt p c).shift_add hk z y)
  score := scores K v t
  stable := by
    rintro _ ⟨A,_,_,L,x,hx,rfl⟩ z
    exact ⟨A,inferInstance,inferInstance,L.map (z + ·),x,hx,
      funext fun p => surplus_shift hk z p L x⟩
  win := by
    rintro _ ⟨A,_,_,L,x,hx,rfl⟩
    exact surplus_survives hb hv ht L hx

/-- Shortfall with sign (nonpositive) -/
def dent (s : Finset Plane) (p : LocalFamily K v t) := arch p (die s) (face K s) - par t s

variable (hb : Height K v) (hv : v.Tight) (hk : Stable v) (ht : 0 < t)

omit [NumberField K] in
lemma die_le (hv : v.Tight) (hs : s.Nonempty) {σ : K →+* ℂ} (P : LocalPrice v (some σ) t) :
    P.log (die s) (face K s) ≤ par t s := by
  apply LocalPrice.log_le (label_ne _ _)
  rw [par,two_exp]
  simpa [LocalPrice.label,ZMod.card] using P.label_le hv hs (ZMod 2)

lemma dent_penalty (h : LabelApprox K v t) (hs : s.Nonempty) :
    dent s ∈ (scoreSystem hb hv hk ht).penalties := by
  refine ⟨?_, (continuous_arch ..).sub continuous_const, ?_⟩
  · intro ε he
    obtain ⟨I,_,_,z,A,_,_,L,y,hy,w⟩ := h s hs ε he
    refine ⟨I,inferInstance,inferInstance,z,surplus L y,
      ⟨A,inferInstance,inferInstance,L,y,hy,rfl⟩, fun p => ?_⟩
    have gain := Finset.expect_le_expect (s := Finset.univ)
      (fun σ _ => w σ (priceAt p (some σ)))
    rw [Finset.expect_sum_comm] at gain
    simp only [Finset.expect_add_distrib,Finset.expect_sub_distrib,Fintype.expect_const] at gain
    refine le_trans ?_ gain
    unfold surplus arch
    linarith only [dy_sturdy (priceAt p none) L hy]
  · intro p
    refine sub_nonpos.mpr ?_
    unfold arch
    rw [← Fintype.expect_const (ι := K →+* ℂ) (par t s)]
    exact Finset.expect_le_expect fun _ _ => die_le hv hs _

def SharpSelection (K : Subfield ℂ) [NumberField K] (v : Profile) (t : ℝ) : Prop :=
  ∀ {A : Type} [Finite A] [Nonempty A] (L : Layout Plane A) (x : A → K), NonzeroIntegral x →
    ∃ p : LocalFamily K v t, 0 ≤ surplus L x p ∧ ∀ σ, (priceAt p (some σ)).Sharp

include hb hv hk ht in
theorem balance (h : LabelApprox K v t) : SharpSelection K v t := by
  let E := scoreSystem hb hv hk ht
  intro A _ _ L x hx
  obtain ⟨p,hp,sat⟩ := E.saturate (continuous_surplus L x)
    (E.score_approx ⟨A,inferInstance,inferInstance,L,x,hx,rfl⟩)
  refine ⟨p,hp, fun σ s hs => ?_⟩
  have hz : (𝔼 i, ((priceAt p (some i)).log (die s) (face K s) - par t s)) = 0 := by
    rw [Finset.expect_sub_distrib,Fintype.expect_const]
    exact sat _ (dent_penalty hb hv hk ht h hs)
  have eq := sub_eq_zero.mp ((Finset.expect_eq_zero_iff_of_nonpos
    (fun i _ => sub_nonpos.mpr (die_le hv hs (priceAt p (some i))))).mp hz σ (Finset.mem_univ _))
  change (priceAt p (some σ)).ρ (die s) (face K s) = _
  rw [← LocalPrice.exp_log _ _ (label_ne _ _),eq,par,two_exp]

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end
end
