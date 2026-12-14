import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Order.Filter.Ultrafilter.Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part021ThetaNorm
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part039Decoding
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part043FiniteProduct
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part046Radial
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Register.CarryEntropy
section

/-!
# Carry entropy on digital wires

Carries cost bounded entropy per wire since they have boundedly many values.
When adding a small shift to an independent uniform label, even less is
lost: the probability of carry is the mean fractional size of the shift,
and entropy goes to zero with that size. The estimate needs no independence
beyond measure preservation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

variable {a b n : ℕ} {ι : Type}

namespace Bits

def carry (x y : Bits a) : Bool := decide (2^a ≤ x.val + y.val)

lemma val_add_carry (x y : Bits a) :
    (x+y).val + 2^a * (carry x y).toNat = x.val + y.val := by
  rcases lt_or_ge (x.val + y.val) (2^a) with h|h
  · simp [carry, not_le.mpr h, ZMod.val_add_of_lt h]
  · simp only [ZMod.val_add_of_le h, carry, decide_eq_true h, Bool.toNat_true, mul_one,
      Nat.sub_add_cancel h]

lemma frac_add_carry (x y : Bits a) :
    (x+y).frac + (carry x y).toNat = x.frac + y.frac := by
  unfold frac
  field_simp
  exact_mod_cast val_add_carry x y

lemma chart_symm_add (h : n = a+b)
    (x y : Bits a) (u v : Bits b) :
    (chart a b h).symm (x,u) + (chart a b h).symm (y,v) =
      (chart a b h).symm (x+y, u+v+↑(carry x y).toNat) := by
  have highc : high (by omega : b ≤ n) ↑(carry x y).toNat =
      2^a * ↑(carry x y).toNat := by
    simpa only [Int.cast_natCast, show n-b = a by omega] using
      high_intCast (by omega : b ≤ n) ↑(carry x y).toNat
  simp only [chart_symm_apply, place, pow_zero, one_mul, map_add, highc]
  have val : ((x+y).val : Bits n) + 2^a * ↑(carry x y).toNat =
      (x.val : Bits n) + y.val := by
    norm_cast
    rw [val_add_carry]
  rw [add_add_add_comm, ← val]
  abel

end Bits

namespace ComplexDigits

def carry (x y : ComplexDigits a ι) : ι → Bool × Bool := fun i =>
  (Bits.carry (x i).1 (y i).1, Bits.carry (x i).2 (y i).2)

def loadCarry (b : ℕ) (f : ι → Bool × Bool) : ComplexDigits b ι := fun i =>
  (↑(f i).1.toNat, ↑(f i).2.toNat)

lemma chart_symm_add (h : n = a+b)
    (x y : ComplexDigits a ι) (u v : ComplexDigits b ι) :
    (chart a b h ι).symm (x,u) + (chart a b h ι).symm (y,v) =
      (chart a b h ι).symm (x+y, u+v+loadCarry b (carry x y)) :=
  funext fun i => Prod.ext
    (Bits.chart_symm_add h (x i).1 (y i).1 (u i).1 (v i).1)
    (Bits.chart_symm_add h (x i).2 (y i).2 (u i).2 (v i).2)
end ComplexDigits

variable {X : Type} [Alphabet X]

lemma ComplexDigits.carry_shannon_le [Finite ι] (x y : X → ComplexDigits a ι) :
    shannon (fun z => ComplexDigits.carry (x z) (y z)) ≤ 2 * Nat.card ι := by
  refine (shannon_le_target _).trans ?_
  simp only [width, Nat.card_fun, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow]
  rw [Real.log_mul (by norm_num) (by norm_num), mul_comm]
  gcongr
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma shannon_bool (f : X → Bool) :
    shannon f = Real.binEntropy ((unif X).avg fun x => ((f x).toNat : ℝ)) := by
  unfold shannon Law.H
  rw [← Law.avg_map _ f (fun b => (b.toNat : ℝ))]
  generalize (unif X).map f = μ
  have w := μ.avg_const (1 : ℝ)
  simp only [Law.ent, Law.avg_eq_sum _ _ (Finset.subset_univ _), Fintype.sum_bool,
    Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, smul_eq_mul,
    mul_one, mul_zero, add_zero] at w ⊢
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1 - μ.weight true = μ.weight false by linarith]
  simp [Real.negMulLog]

lemma Bits.carry_shannon (x y : X → Bits a)
    (e : Equiv.Perm X) (he : ∀ z, x (e z) = x z + y z) :
    shannon (fun z => Bits.carry (x z) (y z)) =
      Real.binEntropy ((unif X).avg fun z => Bits.frac (y z)) := by
  rw [shannon_bool]
  congr 1
  apply add_left_cancel (a := (unif X).avg fun z => Bits.frac (x z))
  conv_lhs =>
    arg 1
    rw [← map_unif e, Law.avg_map]
  rw [← Law.avg_add, ← Law.avg_add]
  exact Law.avg_congr fun z _ => by rw [he, Bits.frac_add_carry]

lemma Bits.carry_shannon_le (x y : X → Bits a)
    (e : Equiv.Perm X) (he : ∀ z, x (e z) = x z + y z)
    {r : ℝ} (hr : r ≤ 2⁻¹) (hy : ∀ z, Bits.frac (y z) ≤ r) :
    shannon (fun z => Bits.carry (x z) (y z)) ≤ Real.binEntropy r := by
  rw [Bits.carry_shannon x y e he]
  have lo := (unif X).avg_nonneg fun z _ => Bits.frac_nonneg (y z)
  have hi := (unif X).avg_le fun z _ => hy z
  exact Real.binEntropy_strictMonoOn.monotoneOn
    ⟨lo, hi.trans hr⟩ ⟨lo.trans hi, hr⟩ hi

lemma ComplexDigits.carry_shannon_small [Finite ι] (x y : X → ComplexDigits a ι)
    (e : Equiv.Perm X) (he : ∀ z, x (e z) = x z + y z)
    {r : ℝ} (hr : r ≤ 2⁻¹)
    (hy : ∀ z i, Bits.frac (y z i).1 ≤ r ∧ Bits.frac (y z i).2 ≤ r) :
    shannon (fun z => ComplexDigits.carry (x z) (y z)) ≤ 2 * Nat.card ι * Real.binEntropy r := by
  let := Fintype.ofFinite ι
  refine ((unif X).H_pi_le _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => Real.binEntropy r + Real.binEntropy r)
    (fun i _ => (shannon_pair_le ..).trans (add_le_add ?_ ?_))) ?_
  · exact Bits.carry_shannon_le _ _ e
      (fun z => congrArg (fun v : ComplexDigits a ι => (v i).1) (he z)) hr (fun z => (hy z i).1)
  · exact Bits.carry_shannon_le _ _ e
      (fun z => congrArg (fun v : ComplexDigits a ι => (v i).2) (he z)) hr (fun z => (hy z i).2)
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GridAction.Entropy
section

/-!
# Entropy germs

The filter on pairs of sequences tests eventual agreement of statistics
whose entropies tend to zero along a free ultrafilter. Agreement controls
the entropy cost of composing finite permutations.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Filter Topology

abbrev gridFilter : Filter ℕ := Filter.hyperfilter ℕ

abbrev Pairs (A : ℕ → Type) := (∀ n, A n) × (∀ n, A n)

variable {A B : ℕ → Type} [∀ n, Alphabet (A n)]

/-- Tagging: partition with entropy tending to zero. -/
structure Tag (A : ℕ → Type) [∀ n, Alphabet (A n)] where
  val : ℕ → Type
  mark : ∀ n, A n → val n
  small : Tendsto (fun n => shannon (mark n)) gridFilter (𝓝 0)

instance : Nonempty (Tag A) := ⟨{
  val := fun _ => Unit
  mark := fun _ _ => ()
  small := by simp [shannon_const]
}⟩

def Tag.zip (p q : Tag A) : Tag A where
  val n := p.val n × q.val n
  mark n a := (p.mark n a, q.mark n a)
  small := squeeze_zero (fun _ => shannon_nonneg _)
    (fun n => shannon_pair_le (p.mark n) (q.mark n))
    (by simpa using p.small.add q.small)

def Tag.Agree (p : Tag A) (x : Pairs A) : Prop :=
  ∀ᶠ n in gridFilter, p.mark n (x.1 n) = p.mark n (x.2 n)

/-- Germwise (`∀ᶠ x in germ A, ...`) means: given suitable tagging, holds
on every pair of label sequences agreeing on tag. -/
def germ (A : ℕ → Type) [∀ n, Alphabet (A n)] : Filter (Pairs A) where
  sets := {s | ∃ p : Tag A, ∀ x, p.Agree x → x ∈ s}
  univ_sets := ⟨Classical.ofNonempty, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨p,h⟩ i
    exact ⟨p, fun x e => i (h x e)⟩
  inter_sets := by
    rintro s t ⟨p,h⟩ ⟨q,k⟩
    refine ⟨p.zip q, fun x e => ⟨h x ?_, k x ?_⟩⟩
    · exact e.mono fun _ h => congrArg Prod.fst h
    · exact e.mono fun _ h => congrArg Prod.snd h

lemma Tag.agree (p : Tag A) : ∀ᶠ x in germ A, p.Agree x :=
  ⟨p, fun _ h => h⟩

lemma agree_of_small (t : ∀ n, A n → B n)
    (h : Tendsto (fun n => shannon (t n)) gridFilter (𝓝 0)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, t n (x.1 n) = t n (x.2 n) :=
  Tag.agree ⟨B, t, h⟩

section Fair

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

variable {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z]

/-- Label map carrying uniform law to uniform law. -/
def Fair (f : X → Y) : Prop := (unif X).map f = unif Y

lemma Fair.equivalence (e : X ≃ Y) : Fair e := map_unif e

lemma Fair.comp {f : X → Y} {g : Y → Z} (hg : Fair g) (hf : Fair f) :
    Fair (fun x => g (f x)) := by
  rw [Fair, ← Law.map_map, hf, hg]

lemma Fair.fst : Fair (Prod.fst : X × Y → X) := by
  rw [Fair, unif_prod, Law.map_fst_prod]

lemma Fair.snd : Fair (Prod.snd : X × Y → Y) := by
  rw [Fair, unif_prod, Law.map_snd_prod]

lemma Fair.eval {ι : Type} [Finite ι] {F : ι → Type} [∀ i, Alphabet (F i)]
    (i : ι) : Fair (fun x : ∀ i, F i => x i) := by
  classical
  exact Fair.fst.comp (.equivalence (Equiv.piSplitAt i F))

lemma Fair.shannon_comp {f : X → Y} (hf : Fair f) {S : Type} (p : Y → S) :
    shannon (fun x => p (f x)) = shannon p := by
  unfold shannon
  change (unif X).H (p ∘ f) = _
  rw [← Law.H_map, hf]

lemma Fair.shannon {f : X → Y} (hf : Fair f) : shannon f = width Y :=
  (hf.shannon_comp id).trans (shannon_id Y)

end Fair

omit [∀ n, Alphabet (A n)] in
def both (f : ∀ n, A n → B n) (x : Pairs A) : Pairs B :=
  (fun n => f n (x.1 n), fun n => f n (x.2 n))

section

variable [∀ n, Alphabet (B n)]

lemma tendsto_germ (f : ∀ n, A n → B n) (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    Tendsto (both f) (germ A) (germ B) := by
  rintro s ⟨p, h⟩
  let t : Tag A := {
    val := p.val
    mark n x := p.mark n (f n x)
    small := p.small.congr' (hf.mono fun _ hn => (hn.shannon_comp _).symm)
  }
  exact ⟨t, fun x e => h (both f x) e⟩

lemma germ_pull (f : ∀ n, A n → B n) (hf : ∀ n, Fair (f n))
    {P : Pairs B → Prop} (h : ∀ᶠ x in germ B, P x) :
    ∀ᶠ x in germ A, P (both f x) :=
  (tendsto_germ f (.of_forall hf)).eventually h

lemma germ_equiv_iff (e : ∀ n, A n ≃ B n)
    (P : Pairs B → Prop) :
    (∀ᶠ x in germ B, P x) ↔ ∀ᶠ x in germ A, P (both (fun n => e n) x) := by
  refine ⟨germ_pull _ (fun n => .equivalence _), fun h => ?_⟩
  simpa [both] using
    germ_pull (fun n => (e n).symm) (fun n => .equivalence _) h

end

/-! ## Transfer -/

open scoped Alphabet

lemma forall_gridFilter {P : ∀ n, B n → Prop} [∀ n, Nonempty (B n)]
    (h : ∀ x : ∀ n, B n, ∀ᶠ n in gridFilter, P n (x n)) :
    ∀ᶠ n in gridFilter, ∀ b, P n b := by
  classical
  have this (n) : ∃ b, P n b → ∀ c, P n c := by
    by_cases w : ∀ c, P n c
    · exact ⟨Classical.ofNonempty, fun _ => w⟩
    · obtain ⟨b,w⟩ := not_forall.mp w
      exact ⟨b, fun e => (w e).elim⟩
  choose x w using this
  exact (h x).mono w

lemma Tag.transfer (p : Tag A) (P : ∀ n, A n → A n → Prop)
    (h : ∀ x : Pairs A, p.Agree x → ∀ᶠ n in gridFilter, P n (x.1 n) (x.2 n)) :
    ∀ᶠ n in gridFilter, ∀ a b, p.mark n a = p.mark n b → P n a b := by
  apply forall_gridFilter
  intro x
  apply forall_gridFilter
  intro y
  exact Ultrafilter.eventually_imp.mpr (h (x,y))

lemma cost_of_germ {C : ℕ → Type} (f : ∀ n, A n → B n) (g : ∀ n, A n → C n)
    (h : ∀ᶠ x in germ A,
      (∀ᶠ n in gridFilter, f n (x.1 n) = f n (x.2 n)) →
      ∀ᶠ n in gridFilter, g n (x.1 n) = g n (x.2 n)) :
    Tendsto (fun n => shannon (fun a => (f n a, g n a)) - shannon (f n))
      gridFilter (𝓝 0) := by
  obtain ⟨p,h⟩ := h
  refine squeeze_zero' (.of_forall fun n => sub_nonneg.mpr
    (shannon_mono Refines.fst)) ?_ p.small
  filter_upwards [p.transfer (fun n a b => f n a = f n b → g n a = g n b)
    (fun x hx => Ultrafilter.eventually_imp.mpr (h x hx))]
    with n hn
  refine (sub_le_iff_le_add'.mpr (le_trans (shannon_mono ?_)
    (shannon_pair_le (f n) (p.mark n))))
  refine Refines.fst.pair ?_
  intro a b e
  exact hn a b (congrArg Prod.snd e) (congrArg Prod.fst e)

lemma slow (P : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ n in gridFilter, P n k) :
    ∃ t : ℕ → ℕ, Tendsto t gridFilter atTop ∧ (∀ n, t n ≤ n) ∧ ∀ᶠ n in gridFilter, P n (t n) := by
  classical
  refine ⟨fun n => Nat.findGreatest (P n) n, tendsto_atTop.2 (fun k => ?_),
    fun _ => Nat.findGreatest_le _, (h 0).mono (fun n => Nat.findGreatest_spec (Nat.zero_le n))⟩
  have hk : ∀ᶠ n in gridFilter, k ≤ n := (eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop
  exact (hk.and (h k)).mono fun n hw => Nat.le_findGreatest hw.1 hw.2

/-- Germwise overspill with a fixed tagging witness across k. -/
lemma slow_germ {P : ∀ n, ℕ → A n → A n → Prop}
    (h : ∀ᶠ x in germ A, ∀ k, ∀ᶠ n in gridFilter, P n k (x.1 n) (x.2 n)) :
    ∃ t : ℕ → ℕ, Tendsto t gridFilter atTop ∧ (∀ n, t n ≤ n) ∧
      ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, P n (t n) (x.1 n) (x.2 n) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨t,ht,hle,w⟩ := slow
    (fun n k => ∀ a b, p.mark n a = p.mark n b → P n k a b)
    (fun k => p.transfer _ (fun x hx => h x hx k))
  refine ⟨t,ht,hle,p,fun x hx => ?_⟩
  exact (w.and hx).mono fun _ e => e.1 _ _ e.2

end OAI.NumberTheory.Transcendence.Schanuel.GridAction

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.Ultralimit
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Filter
open scoped Topology unitInterval

structure Microstates where
  A : StateSpace
  lo : ℝ
  hi : ℝ
  ok : lo ≤ hi

namespace Microstates

/-- Pad register: `ι` complex wires, digits numbered `[-n,n)`. -/
abbrev Board (n : ℕ) (ι : Type) := ComplexDigits (n+n) ι

abbrev u : Ultrafilter ℕ := Filter.hyperfilter ℕ
abbrev filt : Filter ℕ := u

theorem filt_le : filt ≤ atTop := Nat.hyperfilter_le_atTop

theorem eventually_large (k : ℕ) : ∀ᶠ n in filt, k ≤ n :=
  (eventually_ge_atTop k).filter_mono filt_le

/-- Insert low `[-n,-t)` digits. The part not translated is *not*
immune from carries when this is added! -/
def tiny (n t : ℕ) (ι : Type) (x : ComplexDigits (n-t) ι) : Board n ι := fun i =>
  ((x i).1.place 0 (n+n), (x i).2.place 0 (n+n))

/-- Extract high `[t,n)` digits. -/
def coarse (n t : ℕ) (ι : Type) (x : Board n ι) : ComplexDigits (n-t) ι :=
  ComplexDigits.cut (n+t) (n-t) x

variable (d : Microstates)

/-- Cold anchor. -/
abbrev cold (X : Type) [Alphabet X] : d.A X := d.A.anchor X d.lo
/-- Hot anchor. -/
abbrev hot (X : Type) [Alphabet X] : d.A X := d.A.anchor X d.hi

variable {a b c n p q r : ℕ} {ι : Type}

/-- Join two digit bands, low first. -/
def splice (h : n = a+b) (x : d.A (ComplexDigits a ι)) (y : d.A (ComplexDigits b ι)) : d.A (ComplexDigits n ι) :=
  run (ComplexDigits.chart a b h ι).symm ((Wiring.pack x y))

variable [Finite ι]

lemma splice_anchor (h : n = a+b) (t : ℝ) :
    d.splice h (d.A.anchor (ComplexDigits a ι) t) (d.A.anchor (ComplexDigits b ι) t) = d.A.anchor _ t := by
  rw [splice, ← d.A.anchor_prod, d.A.run_anchor]

/-- Extend a register below with `p` cold bits and above with `q` hot bits. -/
def extendDigits (p q : ℕ) (h : n = p+r+q) (x : d.A (ComplexDigits r ι)) : d.A (ComplexDigits n ι) :=
  d.splice h (d.splice rfl (d.cold (ComplexDigits p ι)) x) (d.hot (ComplexDigits q ι))

lemma dist_extendDigits (h : n = p+r+q) (x y : d.A (ComplexDigits r ι)) :
    dist (d.extendDigits p q h x) (d.extendDigits p q h y) = dist x y := by
  simp [extendDigits, splice]

/-- Step state: negative digits cold, nonnegative hot. -/
def step (ι : Type) [Finite ι] (n : ℕ) : d.A (Board n ι) :=
  d.splice rfl (d.cold (ComplexDigits n ι)) (d.hot (ComplexDigits n ι))

abbrev Series (ι : Type) := ∀ n : ℕ, d.A (Board n ι)

/-- Ambient pointed ultralimit. -/
abbrev Ambient (ι : Type) [Finite ι] := UL u (d.step ι)

/-- Grow a board to arbitrary larger radii, using a junk value at smaller radii. -/
def grow (x : d.A (Board r ι)) : d.Series ι := fun n =>
  if h : r ≤ n then d.extendDigits (n-r) (n-r) (by omega) x else d.step ι n

lemma grow_eq (h : r ≤ n) (x : d.A (Board r ι)) :
    d.grow x n = d.extendDigits (n-r) (n-r) (by omega) x := dite_eq_left h

lemma dist_grow (h : r ≤ n) (x y : d.A (Board r ι)) :
    dist (d.grow x n) (d.grow y n) = dist x y := by
  rw [grow_eq _ h, grow_eq _ h, dist_extendDigits]

section
variable (hp : p = a+b) (h : n = p+c) (hq : q = b+c)
include hp h hq

omit [Finite ι] in
lemma jam_assoc (x : ComplexDigits a ι) (y : ComplexDigits b ι) (z : ComplexDigits c ι) :
    (ComplexDigits.chart p c h ι).symm ((ComplexDigits.chart a b hp ι).symm (x, y), z) =
      (ComplexDigits.chart a q (by omega) ι).symm (x, (ComplexDigits.chart b c hq ι).symm (y, z)) := by
  have H (x : Bits a) (y : Bits b) (z : Bits c) :
      (Bits.chart p c h).symm ((Bits.chart a b hp).symm (x,y), z) =
        (Bits.chart a q (by omega)).symm (x, (Bits.chart b c hq).symm (y,z)) := by
    apply ZMod.val_injective
    simp only [Bits.chart_symm_val, add_assoc, mul_add, ← mul_assoc, ← pow_add, ← hp]
  exact funext fun i =>
    Prod.ext (H (x i).1 (y i).1 (z i).1) (H (x i).2 (y i).2 (z i).2)

omit [Finite ι] in
lemma splice_assoc (x : d.A (ComplexDigits a ι)) (y : d.A (ComplexDigits b ι)) (z : d.A (ComplexDigits c ι)) :
    d.splice h (d.splice hp x y) z =
      d.splice (by omega) x (d.splice hq y z) := by
  have hg : ((GateSystem.seq (((GateSystem.par ((ComplexDigits.chart a b hp ι).symm) idG))) ((ComplexDigits.chart p c h ι).symm)) :
      (GateSystem.Gate (GateSystem.pair (((GateSystem.pair (ComplexDigits a ι) (ComplexDigits b ι)))) (ComplexDigits c ι)) (ComplexDigits n ι))) =
      (GateSystem.seq assocG (GateSystem.seq (((GateSystem.par idG ((ComplexDigits.chart b c hq ι).symm)))) ((ComplexDigits.chart a q (by omega) ι).symm))) :=
    Equiv.ext fun xyz => jam_assoc hp h hq xyz.1.1 xyz.1.2 xyz.2
  have hz := congrArg (run · ((Wiring.pack (((Wiring.pack x y))) z))) hg
  rw [run_seq, run_seq, run_assoc, run_seq, run_par, run_par, run_id, run_id] at hz
  exact hz
end

lemma grow_step (h : r ≤ n) :
    d.grow (d.step ι r) n = d.step ι n := by
  rw [grow_eq _ h, extendDigits, step,
    ← splice_assoc d (p := n) (by omega) (by omega),
    splice_assoc d (q := n) _ _ (by omega)]
  rw [splice_anchor, splice_anchor]
  rfl

lemma grow_near (x : d.A (Board r ι)) : UL.Near u (d.grow x) (d.step ι) := by
  refine ⟨dist x (d.step ι r), (eventually_large r).mono fun n h => ?_⟩
  exact ((congrArg _ (d.grow_step (ι := ι) h).symm).trans (d.dist_grow h ..)).le

def embed (x : d.A (Board r ι)) : d.Ambient ι := (d.grow_near x).pt

lemma lim_embed (x : d.A (Board r ι)) :
    UL.Lim (d.grow x) (d.embed x) := (d.grow_near x).lim_pt

lemma dist_embed (x y : d.A (Board r ι)) :
    dist (d.embed x) (d.embed y) = dist x y :=
  tendsto_nhds_unique ((d.lim_embed x).dist (d.lim_embed y))
    (tendsto_const_nhds.congr' ((eventually_large r).mono fun _ h => (d.dist_grow h ..).symm))

lemma isometry_embed : Isometry (d.embed (r := r) (ι := ι)) :=
  Isometry.of_dist_eq d.dist_embed

lemma grow_half (h : r ≤ n) (x : d.A (ComplexDigits r ι)) :
    d.grow (r := r) (d.splice rfl x (d.hot _)) n =
    d.extendDigits (n-r) n (by omega) x := by
  rw [grow_eq _ h, extendDigits,
    ← splice_assoc d (p := (n-r)+r) (by rfl) (by omega),
    splice_assoc d (q := n) _ _ (by omega), splice_anchor]
  rfl
end Microstates

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GridAction.Boundary
section

/-!
# Boundary estimates for uniform digits

A sufficiently small displacement of a uniform digit agrees germwise with
the actual displacement. Uniformity before and after a small shift also
controls the wrap around the boundary.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Filter Topology

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation in
lemma ent_bool (μ : Law Bool) : μ.ent = Real.binEntropy (μ.weight true) := by
  have h := μ.avg_eq_sum (fun _ => (1 : ℝ)) (Finset.subset_univ _)
  simp at h
  have w : μ.weight false = 1 - μ.weight true := by linarith
  rw [Law.ent, μ.avg_eq_sum _ (Finset.subset_univ _)]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [Real.negMulLog, w]
  ring

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation in
lemma shannon_bool {X : Type} [Alphabet X] (p : X → Bool) :
    shannon p = Real.binEntropy
      (Nat.card {x // p x = true} / (Nat.card X : ℝ)) := by
  rw [shannon, Law.H, ent_bool, weight_map_unif]

variable {A : ℕ → Type} [∀ n, Alphabet (A n)] {b r : ℕ → ℕ}

/-- A negligible zone near an edge, in bits of varying width. -/
def SmallBoundary (b r : ℕ → ℕ) : Prop :=
  Tendsto (fun n => (r n : ℝ) / 2 ^ b n) gridFilter (𝓝 0)

lemma SmallBoundary.valid (h : SmallBoundary b r) :
    ∀ᶠ n in gridFilter, 3 * r n < 2 ^ b n := by
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1/3 by norm_num))] with n hn
  have := (div_lt_iff₀ (by positivity)).mp hn
  exact_mod_cast (show 3 * (r n : ℝ) < 2 ^ b n by linarith)

lemma SmallBoundary.agree (h : SmallBoundary b r) {f : ∀ n, A n → Bits (b n)}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) (p : ∀ n, Bits (b n) → Bool)
    (hp : ∀ n, Nat.card {x // p n x = true} ≤ r n) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, p n (f n (x.1 n)) = p n (f n (x.2 n)) := by
  have s : Tendsto (fun n => (Nat.card {x // p n x = true} : ℝ) /
      Nat.card (Bits (b n))) gridFilter (𝓝 0) := by
    simp only [Nat.card_zmod, Nat.cast_pow, Nat.cast_ofNat]
    refine squeeze_zero (fun _ => by positivity) (fun n => ?_) h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hp n)) (by positivity)
  refine (tendsto_germ f hf).eventually (agree_of_small p ?_)
  simp_rw [shannon_bool]
  exact Real.binEntropy_zero ▸ (Real.binEntropy_continuous.tendsto 0).comp s

private lemma left_card (b t : ℕ) :
    Nat.card {x : Bits b // decide (x.val < t) = true} ≤ t := by
  let f (x : {x : Bits b // decide (x.val < t) = true}) : Fin t :=
    ⟨x.1.val, of_decide_eq_true x.2⟩
  refine (Nat.card_le_card_of_injective f (fun x y e => ?_)).trans_eq (Nat.card_fin _)
  exact Subtype.ext (ZMod.val_injective _ (congrArg Fin.val e))

private lemma right_card (b t : ℕ) :
    Nat.card {x : Bits b // decide (2 ^ b ≤ x.val + t) = true} ≤ t := by
  let f (x : {x : Bits b // decide (2 ^ b ≤ x.val + t) = true}) : Fin t :=
    ⟨2 ^ b - x.1.val - 1, by
      have := of_decide_eq_true x.2
      have := ZMod.val_lt x.1
      omega⟩
  refine (Nat.card_le_card_of_injective f (fun x y e => ?_)).trans_eq (Nat.card_fin _)
  have he : 2 ^ b - x.1.val - 1 = 2 ^ b - y.1.val - 1 := congrArg Fin.val e
  have := ZMod.val_lt x.1
  have := ZMod.val_lt y.1
  exact Subtype.ext (ZMod.val_injective _ (by omega))

private lemma wrap {b t : ℕ} (ht : 3 * t < 2 ^ b)
    (x y : Bits b) (z : ℤ) (hz : |z| ≤ t) (e : (z : Bits b) = x - y) :
    (x.val : ℤ) - y.val - z =
      if x.val < t ∧ 2 ^ b ≤ y.val + t then -((2 ^ b : ℕ) : ℤ)
      else if y.val < t ∧ 2 ^ b ≤ x.val + t then (2 ^ b : ℕ)
      else 0 := by
  have h : ((2 ^ b : ℕ) : ℤ) ∣ (x.val : ℤ) - y.val - z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [e])
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rw [abs_le] at hz
  split_ifs
  · exact sub_eq_zero.mp <| Int.eq_zero_of_abs_lt_dvd (dvd_sub h (dvd_neg.mpr dvd_rfl)) (by rw [abs_lt]; omega)
  · exact sub_eq_zero.mp <| Int.eq_zero_of_abs_lt_dvd (dvd_sub h dvd_rfl) (by rw [abs_lt]; omega)
  · exact Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)

private lemma edge (h : SmallBoundary b r) {f : ∀ n, A n → Bits (b n)}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter,
      ((f n (x.1 n)).val < r n ↔ (f n (x.2 n)).val < r n) ∧
      (2 ^ b n ≤ (f n (x.1 n)).val + r n ↔ 2 ^ b n ≤ (f n (x.2 n)).val + r n) := by
  filter_upwards [
    h.agree hf (fun n a => decide (a.val < r n)) (fun _ => left_card ..),
    h.agree hf (fun n a => decide (2 ^ b n ≤ a.val + r n)) (fun _ => right_card ..)]
    with x hx hx'
  simpa using hx.and hx'

lemma SmallBoundary.straight (h : SmallBoundary b r) {f : ∀ n, A n → Bits (b n)}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, ∀ z : ℤ, |z| ≤ r n →
      (z : Bits (b n)) = f n (x.1 n) - f n (x.2 n) →
      ((f n (x.1 n)).val : ℤ) - (f n (x.2 n)).val = z := by
  filter_upwards [edge h hf] with x hx
  filter_upwards [hx, h.valid] with n he hn z hz e
  rw [← sub_eq_zero, wrap hn _ _ z hz e]
  split_ifs
  · omega
  · omega
  · rfl

lemma SmallBoundary.wrap_eq (h : SmallBoundary b r) {f g : ∀ n, A n → Bits (b n)}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) (hg : ∀ᶠ n in gridFilter, Fair (g n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, ∀ z z' : ℤ, |z| ≤ r n → |z'| ≤ r n →
      (z : Bits (b n)) = f n (x.1 n) - g n (x.1 n) →
      (z' : Bits (b n)) = f n (x.2 n) - g n (x.2 n) →
      ((f n (x.1 n)).val : ℤ) - (g n (x.1 n)).val - z =
        ((f n (x.2 n)).val : ℤ) - (g n (x.2 n)).val - z' := by
  filter_upwards [edge h hf, edge h hg] with x hx hx'
  filter_upwards [hx, hx', h.valid] with n he he' hn z z' hz hz' e e'
  rw [wrap hn _ _ z hz e, wrap hn _ _ z' hz' e']
  simp only [he.1, he.2, he'.1, he'.2]

lemma SmallBoundary.pow {b k : ℕ → ℕ} (h : Tendsto (fun n => b n - k n) gridFilter atTop) :
    SmallBoundary b (fun n => 2 ^ k n) := by
  refine (tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp h)).congr' ?_
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
  simp [pow_sub₀ (2 : ℝ) (by norm_num) (show k n ≤ b n by omega), div_eq_mul_inv]

end OAI.NumberTheory.Transcendence.Schanuel.GridAction

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.Tightness
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Filter
open scoped Topology unitInterval

namespace Microstates
open StateSpace

/-- Radii through which to look for leakage. -/
def Probe (t : ℕ → ℕ) : Prop :=
  Tendsto t filt atTop ∧ ∀ n, t n ≤ n

variable (d : Microstates) {n : ℕ} {ι : Type} [Finite ι]

def lowTest (t : ℕ) (x : d.A (Board n ι)) : ℝ :=
  displacement (tiny n t ι) (d.cold _) x

def highTest (t : ℕ) (x : d.A (Board n ι)) : ℝ :=
  displacement (coarse n t ι) x (d.hot _)

abbrev Capped {X : Type} [AddCommGroup X] : d.A X → Prop :=
  Caps d.lo d.hi

structure Tight (f : d.Series ι) : Prop where
  low {t} (ht : Probe t) : Tendsto (fun n => d.lowTest (t n) (f n)) filt (𝓝 0)
  high {t} (ht : Probe t) : Tendsto (fun n => d.highTest (t n) (f n)) filt (𝓝 0)

structure Fine (f : d.Series ι) : Prop where
  near : UL.Near u f (d.step ι)
  caps : ∀ᶠ n in filt, d.Capped (f n)
  tight : d.Tight f

def tightSet (ι : Type) [Finite ι] : Set (d.Ambient ι) :=
  {x | ∃ f, UL.Lim f x ∧ d.Fine f}

def Pad (ι : Type) [Finite ι] := ↥(d.tightSet ι)

instance : MetricSpace (d.Pad ι) := inferInstanceAs (MetricSpace ↥(d.tightSet ι))

variable {d}

namespace Pad

def val (x : d.Pad ι) : d.Ambient ι := x.1

lemma isometry_val : Isometry (val (d := d) (ι := ι)) :=
  isometry_subtype_coe

lemma ext {x y : d.Pad ι} (h : x.val = y.val) : x = y := isometry_val.injective h

@[simp] lemma dist_val (x y : d.Pad ι) : dist x.val y.val = dist x y := rfl

lemma continuous_val : Continuous (val (d := d) (ι := ι)) :=
  isometry_val.continuous

end Pad

/-- Representation in the ambient UL only (doesn't require `Fine`).
Implemented in terms of `UL.Lim`; methods such as `.eq_iff`, `.congr`,
`.congr_dist`, `.dist` also work here. -/
abbrev Realizes (f : d.Series ι) (x : d.Pad ι) : Prop :=
  UL.Lim f x.val

lemma Realizes.unique {f : d.Series ι} {x y : d.Pad ι}
    (hx : Realizes f x) (hy : Realizes f y) : x = y :=
  Pad.ext (UL.Lim.unique hx hy)

lemma Realizes.dist {f g : d.Series ι} {x y : d.Pad ι}
    (hx : Realizes f x) (hy : Realizes g y) :
    Tendsto (fun n => Dist.dist (f n) (g n)) filt (𝓝 (dist x y)) :=
  UL.Lim.dist hx hy

lemma Realizes.eq_iff {f g : d.Series ι} {x y : d.Pad ι}
    (hx : Realizes f x) (hy : Realizes g y) :
    x = y ↔ Tendsto (fun n => Dist.dist (f n) (g n)) filt (𝓝 0) :=
  Pad.isometry_val.injective.eq_iff.symm.trans (UL.Lim.eq_iff hx hy)

def Fine.pad {f : d.Series ι} (hf : d.Fine f) : d.Pad ι :=
  ⟨hf.near.pt, f, hf.near.lim_pt, hf⟩

lemma Fine.realizes {f : d.Series ι} (hf : d.Fine f) : Realizes f hf.pad := hf.near.lim_pt

namespace Pad

lemma exists_realizes (x : d.Pad ι) : ∃ f, Realizes f x ∧ d.Fine f := x.2

def rep (x : d.Pad ι) : d.Series ι := x.exists_realizes.choose

lemma realizes (x : d.Pad ι) : Realizes x.rep x := x.exists_realizes.choose_spec.1

lemma fine (x : d.Pad ι) : d.Fine x.rep := x.exists_realizes.choose_spec.2

end Pad

/-- Assembly interface: nonemptiness, even near each embedded capped state.
We include the nonempty corollary explicitly. -/
class Ready : Prop where
  nonempty_pad (d : Microstates) (ι : Type) [Finite ι] : Nonempty (d.Pad ι)
  cover : ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : Microstates) {ι : Type} [Finite ι] {n}
    (x : d.A (Board n ι)), d.Capped x →
    ∃ y : d.Pad ι, dist (d.embed x) y.val ≤ C * (d.hi - d.lo) * √(Nat.card ι)

instance fieldsch19444p0 : OAI.schProjectionType (@Ready.nonempty_pad) := @Ready.nonempty_pad

variable (d)

lemma lowTest_nonneg (t) (x : d.A (Board n ι)) : 0 ≤ d.lowTest t x := dist_nonneg

lemma highTest_nonneg (t) (x : d.A (Board n ι)) : 0 ≤ d.highTest t x := dist_nonneg

lemma lowTest_le (t) (x y : d.A (Board n ι)) :
    d.lowTest t x ≤ d.lowTest t y + 2 * dist x y := by
  unfold lowTest displacement
  refine (dist_triangle4 _ (run (shear (tiny n t ι)) ((Wiring.pack (d.cold _) y))) ((Wiring.pack (d.cold _) y)) _).trans ?_
  rw [dist_run, dist_pack_left, dist_pack_left, dist_comm y x]
  exact le_of_eq (by ring)

lemma highTest_le (t) (x y : d.A (Board n ι)) :
    d.highTest t x ≤ d.highTest t y + 2 * dist x y := by
  unfold highTest displacement
  refine (dist_triangle4 _ (run (shear (coarse n t ι)) ((Wiring.pack y (d.hot _)))) ((Wiring.pack y (d.hot _))) _).trans ?_
  rw [dist_run, dist_pack_right, dist_pack_right, dist_comm y x]
  exact le_of_eq (by ring)

variable {d}

lemma Tight.congr_dist {f g : d.Series ι} (hf : d.Tight f)
    (h : Tendsto (fun n => dist (g n) (f n)) filt (𝓝 0)) : d.Tight g where
  low {_} ht := squeeze_zero (fun _ => lowTest_nonneg ..)
    (fun n => lowTest_le d _ _ (f n))
    (by simpa using (hf.low ht).add (h.const_mul 2))
  high {_} ht := squeeze_zero (fun _ => highTest_nonneg ..)
    (fun n => highTest_le d _ _ (f n))
    (by simpa using (hf.high ht).add (h.const_mul 2))

lemma Realizes.tight {f : d.Series ι} {x : d.Pad ι} (hx : Realizes f x) : d.Tight f :=
  x.fine.tight.congr_dist ((hx.eq_iff x.realizes).mp rfl)

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GridAction.Lifts
section

/-!
# Lifts of dyadic grid points

Rescaling integer coordinates by powers of two converts convergence on the
grid into convergence of complex displacements.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Filter Topology

/-- Vector of integer pixel coordinates. -/
abbrev GridPoint (ι : Type) := ι ⊕ ι → ℤ

variable {ι : Type} {b : ℕ}

/-- ThermalReg to bus labels. -/
def post (b : ℕ) : GridPoint ι →+ ComplexDigits b ι where
  toFun z := (ComplexDigits.bits b ι).symm (fun i => (z i : Bits b))
  map_zero' := by ext i <;> simp [ComplexDigits.bits_symm_apply]
  map_add' z z' := by rw [← map_add]; simp; rfl

lemma post_bits (z : GridPoint ι) :
    ComplexDigits.bits b ι (post b z) = fun i => (z i : Bits b) :=
  AddEquiv.apply_symm_apply _ _

/-- Unsigned representative. -/
def raw (x : ComplexDigits b ι) : GridPoint ι := fun i => (ComplexDigits.bits b ι x i).val

lemma post_raw (x : ComplexDigits b ι) : post b (raw x) = x := by
  apply (ComplexDigits.bits b ι).injective
  rw [post_bits]
  funext i
  simp [raw]

/-- Physical value with mesh 2⁻ⁿ. -/
def phys (n : ℕ) : GridPoint ι →+ (ι → ℂ) where
  toFun z := (ComplexDigits.parts ι).symm (fun i => z i / (2 : ℝ) ^ n)
  map_zero' := by
    rw [← map_zero (ComplexDigits.parts ι).symm]
    simp; rfl
  map_add' z z' := by rw [← map_add]; simp [add_div]; rfl

lemma phys_coord (n) (z : GridPoint ι) (i) :
    ComplexDigits.parts ι (phys n z) i = z i / (2 : ℝ) ^ n :=
  congrFun ((ComplexDigits.parts ι).apply_symm_apply _) i

/-- Physical value with mesh 2⁻ⁿ. -/
def loc (n : ℕ) (x : ComplexDigits b ι) : ι → ℂ :=
  phys n (raw x)

lemma loc_value (n) (x : ComplexDigits b ι) :
    loc n x = (2 ^ n : ℝ)⁻¹ • ComplexDigits.value x := by
  apply (ComplexDigits.parts ι).injective
  rw [map_smul, ComplexDigits.parts_value]
  funext i
  rw [loc, phys_coord, Pi.smul_apply, smul_eq_mul]
  simp [raw, Chip.value, div_eq_inv_mul]

lemma continuous_parts : Continuous (ComplexDigits.parts ι) := by
  refine continuous_pi fun i => ?_
  cases i <;> simp <;> fun_prop

lemma continuous_parts_symm : Continuous (ComplexDigits.parts ι).symm := by
  refine continuous_pi fun i => ?_
  simp [ComplexDigits.parts_symm]
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

lemma tendsto_via_parts {x : ℕ → ι → ℂ} {v : ι → ℂ} :
    Tendsto x gridFilter (𝓝 v) ↔ ∀ i,
      Tendsto (fun n => ComplexDigits.parts ι (x n) i) gridFilter (𝓝 (ComplexDigits.parts ι v i)) := by
  refine ⟨fun h => tendsto_pi_nhds.mp ((continuous_parts.tendsto _).comp h), fun h => ?_⟩
  simpa [Function.comp_def] using
    (continuous_parts_symm.tendsto _).comp
      (tendsto_pi_nhds.mpr h)

lemma tendsto_phys {z : ℕ → GridPoint ι} {v : ι → ℂ} :
    Tendsto (fun n => phys n (z n)) gridFilter (𝓝 v) ↔ ∀ i,
      Tendsto (fun n => z n i / (2 : ℝ)^n) gridFilter (𝓝 (ComplexDigits.parts ι v i)) := by
  simp only [tendsto_via_parts, phys_coord]

def Fits (r : ℕ) (z : GridPoint ι) : Prop :=
  ∀ i, |z i| ≤ r

lemma fits_raw (x : ComplexDigits b ι) : Fits (2^b) (raw x) := by
  intro i
  rw [raw, abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast (ZMod.val_lt _).le

lemma fits_sub_raw (x y : ComplexDigits b ι) : Fits (2^b) (raw x - raw y) := by
  intro i
  rw [Pi.sub_apply, abs_le]
  unfold raw
  have := ZMod.val_lt (ComplexDigits.bits b ι x i)
  have := ZMod.val_lt (ComplexDigits.bits b ι y i)
  omega

lemma fits_div {n k : ℕ} {z : GridPoint ι} :
    Fits (2 ^ (n + k)) z ↔ ∀ i, |z i / (2 : ℝ)^n| ≤ 2^k := by
  apply forall_congr'
  intro i
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2^n by positivity),
    div_le_iff₀ (by positivity), mul_comm, ← pow_add]
  norm_cast

lemma fits_div_sub {n k : ℕ} {z : GridPoint ι} (hk : k ≤ n) :
    Fits (2 ^ (n - k)) z ↔ ∀ i, |z i / (2 : ℝ)^n| ≤ (2^k)⁻¹ := by
  apply forall_congr'
  intro i
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2^n by positivity),
    div_le_iff₀ (by positivity), mul_comm, ← pow_sub₀ 2 (by norm_num) hk]
  norm_cast

lemma fits_of_tendsto_zero [Finite ι] {z : ℕ → GridPoint ι}
    (h : Tendsto (fun n => phys n (z n)) gridFilter (𝓝 0)) (k : ℕ) :
    ∀ᶠ n in gridFilter, Fits (2 ^ (n - k)) (z n) := by
  have ge : ∀ᶠ n in gridFilter, k ≤ n := (eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop
  have small : ∀ᶠ n in gridFilter, ∀ i, |z n i / (2 : ℝ)^n| ≤ (2^k)⁻¹ := by
    refine eventually_all.mpr fun i => ?_
    have hh := (tendsto_phys.mp h i).abs
    rw [map_zero, Pi.zero_apply, abs_zero] at hh
    exact hh.eventually (ge_mem_nhds (by positivity))
  exact (ge.and small).mono fun _ e => (fits_div_sub e.1).mpr e.2

lemma fits_of_tendsto [Finite ι] {z : ℕ → GridPoint ι} {v : ι → ℂ}
    (h : Tendsto (fun n => phys n (z n)) gridFilter (𝓝 v))
    {k : ℕ → ℕ} (hk : Tendsto k gridFilter atTop) :
    ∀ᶠ n in gridFilter, Fits (2 ^ (n + k n)) (z n) := by
  have hk' := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp hk
  simp_rw [fits_div]
  refine eventually_all.mpr fun i => ?_
  obtain ⟨c,hc⟩ := exists_gt |ComplexDigits.parts ι v i|
  exact (((tendsto_phys.mp h i).abs.eventually (ge_mem_nhds hc)).and
    (hk'.eventually (eventually_ge_atTop c))).mono fun _ e => le_trans e.1 e.2

lemma converge_of_fits {z : ℕ → GridPoint ι} {k : ℕ}
    (h : ∀ᶠ n in gridFilter, Fits (2 ^ (n + k)) (z n)) :
    ∃ v, Tendsto (fun n => phys n (z n)) gridFilter (𝓝 v) := by
  have each (i) : ∃ c, Tendsto (fun n => z n i / (2 : ℝ)^n) gridFilter (𝓝 c) := by
    obtain ⟨c, -, hc⟩ := isCompact_iff_ultrafilter_le_nhds.mp
      (isCompact_Icc (a := -(2^k)) (b := 2^k))
      (Ultrafilter.map (fun n => z n i / (2 : ℝ)^n) (hyperfilter ℕ))
      (le_principal_iff.mpr (h.mono fun _ e => abs_le.mp (fits_div.mp e i)))
    exact ⟨c,hc⟩
  choose c hc using each
  refine ⟨(ComplexDigits.parts ι).symm c, tendsto_phys.mpr ?_⟩
  simpa using hc

lemma vanish_of_fits {z : ℕ → GridPoint ι} {k : ℕ → ℕ}
    (hk : Tendsto k gridFilter atTop) (kle : ∀ᶠ n in gridFilter, k n ≤ n)
    (h : ∀ᶠ n in gridFilter, Fits (2 ^ (n - k n)) (z n)) :
    Tendsto (fun n => phys n (z n)) gridFilter (𝓝 0) := by
  rw [tendsto_phys, map_zero]
  intro i
  rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
    ((kle.and h).mono fun _ e => (fits_div_sub e.1).mp e.2 i)
    (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp hk))

section Edge

variable {A : ℕ → Type} [∀ n, Alphabet (A n)]

private lemma fair_bits [Finite ι] {b : ℕ → ℕ} {f : ∀ n, A n → ComplexDigits (b n) ι}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) (i) :
    ∀ᶠ n in gridFilter, Fair (fun x => ComplexDigits.bits (b n) ι (f n x) i) :=
  hf.mono fun _ hn => (Fair.eval i).comp ((Fair.equivalence (ComplexDigits.bits _ _).toEquiv).comp hn)

lemma zone_straight [Finite ι] {b r : ℕ → ℕ} (h : SmallBoundary b r)
    {f : ∀ n, A n → ComplexDigits (b n) ι} (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, ∀ z, Fits (r n) z →
      post (b n) z = f n (x.1 n) - f n (x.2 n) →
      raw (f n (x.1 n)) - raw (f n (x.2 n)) = z := by
  filter_upwards [eventually_all.mpr (fun i => h.straight (fair_bits hf i))] with x hx
  filter_upwards [eventually_all.mpr hx] with n hn z hz e
  funext i
  apply hn i _ (hz i)
  rw [← Pi.sub_apply, ← map_sub, ← e, post_bits]

lemma zone_wrap [Finite ι] {b r : ℕ → ℕ} (h : SmallBoundary b r)
    {f g : ∀ n, A n → ComplexDigits (b n) ι}
    (hf : ∀ᶠ n in gridFilter, Fair (f n)) (hg : ∀ᶠ n in gridFilter, Fair (g n)) :
    ∀ᶠ x in germ A, ∀ᶠ n in gridFilter, ∀ z z',
      Fits (r n) z → Fits (r n) z' →
      post (b n) z = f n (x.1 n) - g n (x.1 n) →
      post (b n) z' = f n (x.2 n) - g n (x.2 n) →
      raw (f n (x.1 n)) - raw (g n (x.1 n)) - z =
        raw (f n (x.2 n)) - raw (g n (x.2 n)) - z' := by
  filter_upwards [eventually_all.mpr
    (fun i => h.wrap_eq (fair_bits hf i) (fair_bits hg i))] with x hx
  filter_upwards [eventually_all.mpr hx] with n hn z z' hz hz' e e'
  funext i
  apply hn i _ _ (hz i) (hz' i)
  · rw [← Pi.sub_apply, ← map_sub, ← e, post_bits]
  · rw [← Pi.sub_apply, ← map_sub, ← e', post_bits]

lemma straight [Finite ι] {b : ℕ → ℕ} (h : Tendsto (fun n => b n - n) gridFilter atTop)
    {f : ∀ n, A n → ComplexDigits (b n) ι} (hf : ∀ᶠ n in gridFilter, Fair (f n)) :
    ∀ᶠ x in germ A, ∀ (z : ℕ → GridPoint ι) v,
      Tendsto (fun n => phys n (z n)) gridFilter (𝓝 v) →
      (∀ᶠ n in gridFilter, post (b n) (z n) = f n (x.1 n) - f n (x.2 n)) →
      ∀ᶠ n in gridFilter, raw (f n (x.1 n)) - raw (f n (x.2 n)) = z n := by
  let t n := (b n - n) / 2
  have ht : Tendsto t gridFilter atTop := tendsto_atTop.2 fun k =>
    (tendsto_atTop.1 h (2*k)).mono fun n hn => by dsimp [t]; omega
  have hgap : Tendsto (fun n => b n - (n + t n)) gridFilter atTop :=
    tendsto_atTop_mono (fun n => by dsimp [t]; omega) ht
  filter_upwards [zone_straight (SmallBoundary.pow hgap) hf] with x hx z v hz e
  filter_upwards [hx, fits_of_tendsto hz ht, e] with n hn hr hp
  exact hn _ hr hp

end Edge

def chop (x : ι → ℂ) : GridPoint ι :=
  fun i => ⌊ComplexDigits.parts ι x i⌋

lemma post_chop (x : ι → ℂ) : post b (chop x) = ComplexDigits.rd b x := by
  apply (ComplexDigits.bits b ι).injective
  rw [post_bits, ComplexDigits.bits_rd]
  rfl

lemma chop_limit (x : ℕ → ι → ℂ) :
    Tendsto (fun n => (2 ^ n : ℝ)⁻¹ • x n - phys n (chop (x n))) gridFilter (𝓝 0) := by
  rw [tendsto_via_parts, map_zero]
  intro i
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    phys_coord, chop, Pi.zero_apply, ← div_eq_inv_mul, ← sub_div]
  have van : Tendsto (fun n => 1 / (2 : ℝ)^n) gridFilter (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))).mono_left Nat.hyperfilter_le_atTop
  refine squeeze_zero
    (fun _ => div_nonneg (sub_nonneg.mpr (Int.floor_le _)) (by positivity))
    (fun _ => div_le_div_of_nonneg_right ?_ (by positivity)) van
  exact (Int.fract_lt_one _).le

end OAI.NumberTheory.Transcendence.Schanuel.GridAction

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.ShearBound
section

/-!
# Upper bound on shear displacement by peeling the high block

Given a target spliced from low and high digit bands, one may implement
controlled subtraction into the target by subtracting into each band and
then adjusting for the borrow/carry. Under caps hypotheses, the correction
costs $O(T\sqrt{m})$ in m wires. This bound iterates over several spliced
bands; note the one-sided temperature assumptions, so we don't need upper
caps on spliced states.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Filter
open scoped Topology unitInterval

local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))

namespace Microstates
open StateSpace

section Gate

variable {A : StateSpace} {X Y L H : Type}
  [AddCommGroup Y] [AddCommGroup L] [AddCommGroup H]
  (x : A X) (y : A L) (z : A H)

private lemma peel_aux (f : X → Y) (g : X → L × H)
    (e : L × H ≃ Y) (c : X × L → H)
    (hf : ∀ i j k, e (j, k - c (i,j)) + f i = e ((j,k) + g i)) :
    displacement f x (run e ((Wiring.pack y z))) ≤
      displacement g x ((Wiring.pack y z)) + displacement c ((Wiring.pack x y)) z := by
  let corr : (GateSystem.Gate (GateSystem.pair X (GateSystem.pair L H)) (GateSystem.pair X (GateSystem.pair L H))) := (GateSystem.seq (invG assocG) (GateSystem.seq (shear c) assocG))
  have hg : ((GateSystem.seq (GateSystem.par idG e) (shear f)) : (GateSystem.Gate (GateSystem.pair X (GateSystem.pair L H)) (GateSystem.pair X Y))) =
      (GateSystem.seq (shear g) (GateSystem.seq corr (GateSystem.par idG e))) := by
    apply Equiv.ext
    rintro ⟨i,p⟩
    obtain ⟨j,k⟩ := p
    apply Prod.ext
    · rfl
    · let q := (j,k) - g i
      change e (j,k) - f i = e (q.1, q.2 - c (i,q.1))
      rw [sub_eq_iff_eq_add, hf, Prod.mk.eta, sub_add_cancel]
  have hc : dist (run corr ((Wiring.pack x (Wiring.pack y z)))) ((Wiring.pack x (Wiring.pack y z))) = displacement c ((Wiring.pack x y)) z := by
    unfold corr
    rw [← run_assoc, run_seq, run_seq, run_inv, dist_run]
    rfl
  unfold displacement
  rw [show (Wiring.pack x (run e ((Wiring.pack y z)))) =
      run ((GateSystem.par idG e)) ((Wiring.pack x (Wiring.pack y z))) by rw [run_par, run_id],
    ← run_seq, hg, run_seq, run_seq, dist_run]
  exact (dist_triangle _ (run corr ((Wiring.pack x (Wiring.pack y z)))) _).trans_eq (by rw [dist_run, hc]; rfl)

private lemma peel_pair (g : X → L × H) :
    displacement g x ((Wiring.pack y z)) ≤
      displacement (fun i => (g i).1) x y + displacement (fun i => (g i).2) x z := by
  rw [show g = (fun i => ((g i).1, 0) + (0, (g i).2)) by ext <;> simp]
  simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  refine (displacement_add (fun i => ((g i).1, 0)) (fun i => (0, (g i).2)) x ((Wiring.pack y z))).trans ?_
  rw [displacement_weaken_target₁, displacement_weaken_target₂]
end Gate

variable (d : Microstates) [StateSpace.Facts] {X Y : Type}

lemma disp_bound [Alphabet X] [AddCommGroup Y] {x : d.A X} {y : d.A Y}
    (hx : Lower d.lo x) (hy : Upper d.hi y)
    (f : X → Y) (N : ℝ) (hN : shannon f ≤ 2 * N) :
    displacement f x y ≤ 6 * (d.hi - d.lo) * √N := by
  have hT := sub_nonneg.mpr d.ok
  have hn : 0 ≤ N := by linarith only [hN, shannon_nonneg f]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hn]
  calc
    _ ≤ _ := displacement_sq_le f hx hy d.ok
    _ ≤ 2*(d.hi-d.lo) * (8*(d.hi-d.lo) * (2*N)) :=
      mul_le_mul_of_nonneg_left
        ((defect_le f hx hy d.ok).trans (mul_le_mul_of_nonneg_left hN (by positivity)))
        (by positivity)
    _ ≤ _ := by
      linear_combination 4*(d.hi-d.lo)^2*hn

variable {ι : Type} [Finite ι] {a b n : ℕ}

lemma displacement_splice [Alphabet X] {x : d.A X}
    {y : d.A (ComplexDigits a ι)} {z : d.A (ComplexDigits b ι)}
    (hx : Lower d.lo x) (hy : Lower d.lo y) (hz : Upper d.hi z)
    (h : n = a+b) (f : X → ComplexDigits n ι) :
    displacement f x (d.splice h y z) ≤
      displacement (fun i => (ComplexDigits.chart a b h ι (f i)).1) x y +
      displacement (fun i => (ComplexDigits.chart a b h ι (f i)).2) x z +
      6 * (d.hi - d.lo) * √(Nat.card ι) := by
  let e := ComplexDigits.chart a b h ι
  let g := fun i => e (f i)
  let c := fun p : X × ComplexDigits a ι => ComplexDigits.loadCarry b (ComplexDigits.carry p.2 (g p.1).1)
  have hc : shannon c ≤ 2 * Nat.card ι :=
    le_trans (shannon_mono (.of_comp (g := ComplexDigits.loadCarry b))) (ComplexDigits.carry_shannon_le ..)
  refine (peel_aux x y z f g e.symm c ?_).trans
    (add_le_add (peel_pair ..) (d.disp_bound (hx.pack hy) hz _ _ hc))
  intro i j k
  have : f i = e.symm ((g i).1, (g i).2) := (e.symm_apply_apply _).symm
  rw [this, ComplexDigits.chart_symm_add]
  apply congrArg _
  change (_, k - c (i,j) + (g i).2 + c (i,j)) = _
  rw [add_right_comm, sub_add_cancel]
  rfl

lemma caps_cold (Y : Type) [Alphabet Y] [AddCommGroup Y] : d.Capped (d.cold Y) :=
  caps_anchor d.A le_rfl d.ok

lemma caps_hot (Y : Type) [Alphabet Y] [AddCommGroup Y] : d.Capped (d.hot Y) :=
  caps_anchor d.A d.ok le_rfl

lemma free {x : d.A X} [AddCommGroup Y] {y : d.A Y} {t : ℝ}
    (hx : Lower t x) (hy : Upper t y) (f : X → Y) :
    displacement f x y = 0 :=
  dist_eq_zero.mpr (fix_shear f hx hy)

omit [Finite ι] in
lemma lower_splice {y : d.A (ComplexDigits a ι)} {z : d.A (ComplexDigits b ι)}
    (h : n = a+b) (hy : Lower d.lo y) (hz : Lower d.lo z) :
    Lower d.lo (d.splice h y z) :=
  Lower.run (hy.pack hz) _

variable {p q r : ℕ}

lemma lower_extendDigits (h : n = p+r+q) {y : d.A (ComplexDigits r ι)}
    (hy : Lower d.lo y) :
    Lower d.lo (d.extendDigits p q h y) :=
  d.lower_splice h (d.lower_splice rfl (d.caps_cold _).lower hy) (d.caps_hot _).lower

omit [StateSpace.Facts] [Finite ι] in
private lemma core (h : n = p+r+q) (x : ComplexDigits n ι) :
    (ComplexDigits.chart p r rfl ι (ComplexDigits.chart (p+r) q h ι x).1).2 =
      ComplexDigits.cut p r x := by
  have m (z : Bits n) :
      Bits.cut p r (Bits.low (by omega : p+r ≤ n) z) = Bits.cut p r z := by
    rw [← Bits.cut_zero_eq_low, Bits.cut_cut _ _ _ le_rfl, zero_add]
  exact funext fun i => Prod.ext (m (x i).1) (m (x i).2)

lemma displacement_extendDigits [Alphabet X] {x : d.A X} {y : d.A (ComplexDigits r ι)}
    (hx : Lower d.lo x) (hy : d.Capped y)
    (h : n = p+r+q) (f : X → ComplexDigits n ι) :
    displacement f x (d.extendDigits p q h y) ≤
      displacement (fun i => ComplexDigits.cut p r (f i)) x y +
      displacement (fun i => ComplexDigits.cut (p+r) q (f i)) x (d.hot _) +
      12 * (d.hi - d.lo) * √(Nat.card ι) := by
  refine (d.displacement_splice hx
    (d.lower_splice rfl (d.caps_cold _).lower hy.lower) (d.caps_hot _).upper h f).trans
    ((add_le_add (add_le_add
      (d.displacement_splice hx (d.caps_cold _).lower hy.upper rfl _) le_rfl) le_rfl).trans ?_)
  rw [d.free hx (upper_anchor d.A _)]
  simp only [core]
  rw [show (fun i => (ComplexDigits.chart _ _ h ι (f i)).2) = (fun i => ComplexDigits.cut (p+r) q (f i)) from rfl]
  exact le_of_eq (by ring)

lemma hot_to_extendDigits (h : n = p+r+q) {y : d.A (ComplexDigits r ι)} (hy : d.Capped y) :
    displacement id (d.hot _) (d.extendDigits p q h y) ≤
      12 * (d.hi - d.lo) * √(Nat.card ι) := by
  refine (d.displacement_extendDigits (d.caps_hot _).lower hy h id).trans ?_
  rw [d.free (lower_anchor d.A _) hy.upper,
    d.free (lower_anchor d.A _) (upper_anchor d.A _), zero_add, zero_add]

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GridAction.Displacements
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Microstates Filter Topology

abbrev Deck (ι : Type) (n : ℕ) := Board n ι

variable {ι : Type} {n : ℕ} {A U : ℕ → Type}

def Same (x : Pairs A) : Prop := ∀ᶠ n in gridFilter, x.1 n = x.2 n

lemma Same.both (f : ∀ n, A n → U n) {x : Pairs A} (h : Same x) : Same (both f x) :=
  h.mono fun n => congrArg (f n)

def gap (x : Pairs (Deck ι)) (n : ℕ) : GridPoint ι := raw (x.1 n) - raw (x.2 n)

lemma post_gap (x : Pairs (Deck ι)) (n) :
    post (n+n) (gap x n) = x.1 n - x.2 n := by
  rw [gap, map_sub, post_raw, post_raw]

/-- Limiting value difference. -/
def Delta (x : Pairs (Deck ι)) (v : ι → ℂ) : Prop :=
  Tendsto (fun n => phys n (gap x n)) gridFilter (𝓝 v)

lemma delta_iff {x : Pairs (Deck ι)} {v} :
    Delta x v ↔ Tendsto (fun n => loc n (x.1 n) - loc n (x.2 n)) gridFilter (𝓝 v) := by
  simp only [Delta, gap, map_sub, loc]

lemma delta_iff_coord {x : Pairs (Deck ι)} {v} :
    Delta x v ↔ ∀ i,
      Tendsto (fun n => loc n (x.1 n) i - loc n (x.2 n) i) gridFilter (𝓝 (v i)) := by
  rw [delta_iff, tendsto_pi_nhds]; rfl

lemma loc_apply (x : ComplexDigits n ι) (m) (i) :
    loc m x i = (2 ^ m : ℝ)⁻¹ • (x i).value := by
  rw [loc_value]
  rfl

lemma Delta.precomp {κ : Type} (s : κ → ι)
    {x : Pairs (Deck ι)} {v} (h : Delta x v) :
    Delta (both (fun n (b : Deck ι n) => (b ∘ s : Deck κ n)) x) (v ∘ s) := by
  rw [delta_iff_coord] at h ⊢
  simp only [loc_apply] at h ⊢
  exact fun i => h (s i)

lemma delta_sum_iff {κ : Type} {x : Pairs (Deck (ι ⊕ κ))} {v} :
    Delta x v ↔
      Delta (both (fun n b => (ComplexDigits.binary (n+n) ι κ b).1) x) (v ∘ Sum.inl) ∧
      Delta (both (fun n b => (ComplexDigits.binary (n+n) ι κ b).2) x) (v ∘ Sum.inr) := by
  refine ⟨fun h => ⟨h.precomp _, h.precomp _⟩, ?_⟩
  simp only [delta_iff_coord, loc_apply]
  exact fun h => Sum.rec h.1 h.2

/-- Modular version. -/
def HasLift (x : Pairs (Deck ι)) (v : ι → ℂ) : Prop :=
  ∃ z : ℕ → GridPoint ι,
    Tendsto (fun n => phys n (z n)) gridFilter (𝓝 v) ∧
    ∀ᶠ n in gridFilter, post (n+n) (z n) = x.1 n - x.2 n

lemma Delta.drifts {x : Pairs (Deck ι)} {v} (h : Delta x v) : HasLift x v :=
  ⟨gap x, h, .of_forall (post_gap x)⟩

lemma delta_lift [Finite ι] :
    ∀ᶠ x in germ (Deck ι), ∀ v, HasLift x v → Delta x v := by
  have hn : Tendsto (fun n : ℕ => n+n-n) gridFilter atTop := by
    simp only [Nat.add_sub_cancel]
    exact (tendsto_id'.mpr filt_le)
  filter_upwards [straight hn (f := fun n (x : Deck ι n) => x)
    (.of_forall fun n => .equivalence (.refl _))] with x hx
  rintro v ⟨z,h,e⟩
  refine h.congr' ?_
  filter_upwards [hx z v h e] with n g
  exact congrArg _ g.symm

lemma HasLift.add {x y : Pairs (Deck ι)} {v w}
    (h : HasLift x v) (g : HasLift y w) : HasLift (x + y) (v + w) := by
  obtain ⟨a,h,e⟩ := h
  obtain ⟨b,g,f⟩ := g
  refine ⟨fun n => a n + b n, by simpa only [map_add] using h.add g, ?_⟩
  filter_upwards [e,f] with n i j
  rw [map_add, i, j]
  change _ = x.1 n + y.1 n - (x.2 n + y.2 n)
  abel

lemma HasLift.sub {x y : Pairs (Deck ι)} {v w}
    (h : HasLift x v) (g : HasLift y w) : HasLift (x - y) (v - w) := by
  obtain ⟨a,h,e⟩ := h
  obtain ⟨b,g,f⟩ := g
  refine ⟨fun n => a n - b n, by simpa only [map_sub] using h.sub g, ?_⟩
  filter_upwards [e,f] with n i j
  rw [map_sub, i, j]
  change _ = x.1 n - y.1 n - (x.2 n - y.2 n)
  abel

lemma Same.drifts {x : Pairs (Deck ι)} (h : Same x) : HasLift x 0 :=
  ⟨fun _ => 0, by simp, h.mono fun _ e => by rw [e, sub_self, map_zero]⟩

lemma tiny_post (t) (x : ComplexDigits (n-t) ι) : post (n+n) (raw x) = tiny n t ι x := by
  apply (ComplexDigits.bits ..).injective
  rw [post_bits]
  funext i
  cases i <;> simp [raw, ComplexDigits.bits_apply, tiny, Bits.place]

lemma lift_tiny {t} (h : Probe t)
    (x : Pairs (fun n => ComplexDigits (n-t n) ι)) :
    HasLift (both (fun n => tiny n (t n) ι) x) 0 := by
  refine ⟨fun n => raw (x.1 n) - raw (x.2 n),
    vanish_of_fits h.1 (.of_forall h.2) (.of_forall fun _ => fits_sub_raw _ _), ?_⟩
  exact .of_forall fun n => by
    rw [map_sub, tiny_post, tiny_post]
    rfl

section Coarse

lemma raw_injective : Function.Injective (raw : ComplexDigits n ι → _) :=
  Function.LeftInverse.injective post_raw

variable {a b : ℕ}

private lemma raw_split (h : n = a+b) (x : ComplexDigits n ι) (i) :
    raw x i = raw (ComplexDigits.chart a b h ι x).1 i +
      2^a * raw (ComplexDigits.chart a b h ι x).2 i := by
  suffices g : ∀ y : Bits n, (y.val : ℤ) =
      (Bits.chart a b h y).1.val + 2^a * (Bits.chart a b h y).2.val by
    cases i with
    | inl i => exact g (x i).1
    | inr i => exact g (x i).2
  intro y
  have e := Bits.chart_symm_val a b h (Bits.chart a b h y)
  rw [Equiv.symm_apply_apply] at e
  exact_mod_cast e

private lemma high_eq (h : n = a+b) (x y : ComplexDigits n ι) :
    (ComplexDigits.chart a b h ι x).2 = (ComplexDigits.chart a b h ι y).2 ↔
    raw (ComplexDigits.chart a b h ι x).1 - raw (ComplexDigits.chart a b h ι y).1 =
      raw x - raw y := by
  rw [← raw_injective.eq_iff, funext_iff, funext_iff]
  apply forall_congr'
  intro i
  rw [Pi.sub_apply, Pi.sub_apply, raw_split h x, raw_split h y]
  generalize raw (ComplexDigits.chart a b h ι x).2 i = s, raw (ComplexDigits.chart a b h ι y).2 i = t
  constructor
  · rintro rfl; ring
  · intro e
    apply mul_left_cancel₀ (show (2:ℤ)^a ≠ 0 by positivity)
    linear_combination -e

private lemma post_low (h : n = a+b) (x : ComplexDigits n ι) :
    post a (raw x) = (ComplexDigits.chart a b h ι x).1 := by
  apply (ComplexDigits.bits ..).injective
  rw [post_bits]
  have g (y : Bits n) :
      ((y.val : ℤ) : Bits a) = (Bits.chart a b h y).1 := by
    rw [Bits.chart_apply, Int.cast_natCast]
    exact (Bits.low_apply _ _).symm
  funext i
  cases i with
  | inl i => exact g (x i).1
  | inr i => exact g (x i).2

abbrev view {t : ℕ} (h : t ≤ n) (ι : Type) :=
  ComplexDigits.chart (n+t) (n-t) (show n+n = _ by omega) ι

lemma fits_of_coarse {x y : Deck ι n} {t} (h : t ≤ n)
    (he : coarse n t ι x = coarse n t ι y) :
    Fits (2^(n+t)) (raw x - raw y) := by
  change (view h ι x).2 = _ at he
  rw [← (high_eq _ x y).mp he]
  exact fits_sub_raw _ _

lemma delta_of_same (k : ℕ) {x : Pairs (Deck ι)}
    (he : Same (both (fun n => coarse n k ι) x)) :
    ∃ v, Delta x v := by
  apply converge_of_fits (z := gap x) (k := k)
  filter_upwards [he, eventually_large k] with n i j
  exact fits_of_coarse j i

lemma fair_coarse [Finite ι] {t} (h : t ≤ n) :
    Fair (coarse n t ι) :=
  (Fair.snd.comp (.equivalence (view h ι)) : Fair (fun x => (view h ι x).2))

lemma same_coarse [Finite ι] {t} (h : Probe t) :
    ∀ᶠ x in germ (Deck ι), ∀ v, Delta x v →
      Same (both (fun n => coarse n (t n) ι) x) := by
  let f (n) (a : Deck ι n) := (view (h.2 n) ι a).1
  have w : Tendsto (fun n => n + t n - n) gridFilter atTop := by
    simpa using h.1
  filter_upwards [straight w (f := f)
    (.of_forall fun _ => Fair.fst.comp (.equivalence _))] with x hx
  intro v hv
  have eq (n) : post (n + t n) (gap x n) = f n (x.1 n) - f n (x.2 n) := by
    unfold f view
    rw [gap, map_sub, ← post_low, ← post_low]
  exact (hx (gap x) v hv (.of_forall eq)).mono fun n g =>
    show (view (h.2 n) ι _).2 = _ from (high_eq _ _ _).mpr g

end Coarse

section Zoom

variable [∀ n, Alphabet (A n)]

/-- Replace has delta by coarse agrees at some growing radius. -/
lemma zoom (b : ∀ n, A n → Deck ι n) (u : ∀ n, A n → U n)
    (P : ∀ n, ℕ → A n → A n → Prop)
    (h : ∀ᶠ x in germ A, Same (both u x) → ∀ v, Delta (both b x) v →
      ∀ k, ∀ᶠ n in gridFilter, P n k (x.1 n) (x.2 n)) :
    ∃ t, Probe t ∧
      ∀ᶠ x in germ A, Same (both u x) →
        Same (both (fun n => coarse n (t n) ι) (both b x)) →
        ∀ᶠ n in gridFilter, P n (t n) (x.1 n) (x.2 n) := by
  let Q n k x y := u n x = u n y →
    coarse n k ι (b n x) = coarse n k ι (b n y) → P n k x y
  have w : ∀ᶠ x in germ A, ∀ k, ∀ᶠ n in gridFilter, Q n k (x.1 n) (x.2 n) := by
    filter_upwards [h] with x hx k
    refine Ultrafilter.eventually_imp.mpr fun hu => Ultrafilter.eventually_imp.mpr fun he => ?_
    obtain ⟨v,hv⟩ := delta_of_same k (x := both b x) he
    exact hx hu v hv k
  obtain ⟨t,ht,hle,g⟩ := slow_germ (P := Q) w
  refine ⟨t,⟨ht,hle⟩,g.mono fun x gx hu he => ?_⟩
  exact (gx.and (hu.and he)).mono fun _ q => q.1 q.2.1 q.2.2

lemma zoom_agree {B : ℕ → Type}
    (b : ∀ n, A n → Deck ι n) (u : ∀ n, A n → U n) (g : ∀ n, A n → B n)
    (h : ∀ᶠ x in germ A, Same (both u x) → ∀ v, Delta (both b x) v → Same (both g x)) :
    ∃ t, Probe t ∧
      ∀ᶠ x in germ A, Same (both u x) →
        Same (both (fun n => coarse n (t n) ι) (both b x)) → Same (both g x) :=
  zoom b u (fun n _ x y => g n x = g n y) (h.mono fun _ h i v d _ => h i v d)

open scoped Alphabet

/-- Quantize a statistic with vanishing variation (in physical units).
Produces a hint with vanishing error even relative to a tiny block.
Germwise on pairs with delta and equal hot control `u`, the hint agrees. -/
lemma hint [Finite ι] (b : ∀ n, A n → Deck ι n) (hb : ∀ n, Fair (b n))
    (u : ∀ n, A n → U n) (g : ∀ n, A n → GridPoint ι)
    (h : ∀ᶠ x in germ A, Same (both u x) → ∀ v, Delta (both b x) v →
      Tendsto (fun n => phys n (g n (x.1 n) - g n (x.2 n))) gridFilter (𝓝 0)) :
    ∃ t r, ∃ (d : ∀ n, A n → GridPoint ι), Probe t ∧ SmallBoundary (fun n => n-t n) r ∧
      (∀ᶠ n in gridFilter, ∀ x, Fits (r n) (g n x - d n x)) ∧
      ∀ᶠ x in germ A, Same (both u x) → ∀ v, Delta (both b x) v → Same (both d x) := by
  obtain ⟨s,hs,p,w⟩ := zoom b u
    (fun n k x y => Fits (2 ^ (n-k)) (g n x - g n y))
    (h.mono fun x hx i v d => fits_of_tendsto_zero (hx i v d))
  let key n x := (p.mark n x, u n x, coarse n (s n) ι (b n x))
  let rep n x := Function.invFun (key n) (key n x)
  refine ⟨fun n => s n / 2, fun n => 2 ^ (n - s n),
    fun n x => g n (rep n x), ⟨?_, fun n => (Nat.div_le_self ..).trans (hs.2 n)⟩, ?_, ?_, ?_⟩
  · refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hs.1.eventually (eventually_ge_atTop (k*2))] with n hn
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hn
  · refine SmallBoundary.pow (tendsto_atTop.2 fun k => ?_)
    filter_upwards [hs.1.eventually (eventually_ge_atTop (k*2))] with n hn
    have : k*2 ≤ s n := hn
    have := hs.2 n
    change k ≤ n - s n / 2 - (n - s n)
    omega
  · apply forall_gridFilter
    intro x
    let y n := rep n (x n)
    have e (n) : key n (x n) = key n (y n) :=
      (Function.invFun_eq ⟨x n,rfl⟩).symm
    exact w (x,y)
      (.of_forall fun n => congrArg Prod.fst (e n))
      (.of_forall fun n => congrArg (fun z => z.2.1) (e n))
      (.of_forall fun n => congrArg (fun z => z.2.2) (e n))
  · filter_upwards [p.agree, germ_pull b hb (same_coarse hs)] with x m c i v d
    unfold Same
    filter_upwards [m, i, c v d] with n m i c
    have e : key n (x.1 n) = key n (x.2 n) :=
      Prod.ext m (Prod.ext i c)
    exact congrArg (fun z => g n (Function.invFun (key n) z)) e

end Zoom

lemma deslow (P : ℕ → ℕ → Prop)
    (h : ∀ t, Probe t → ∀ᶠ n in gridFilter, P n (t n)) :
    ∃ k, ∀ᶠ n in gridFilter, P n k := by
  by_contra! g
  obtain ⟨t,ht,hle,w⟩ := slow (fun n k => ¬ P n k) g
  exact ((h t ⟨ht,hle⟩).and w).exists.elim fun _ ⟨a,e⟩ => e a

lemma coarse_cost [Finite ι] [∀ n, Alphabet (A n)]
    (b : ∀ n, A n → Deck ι n) (hb : ∀ n, Fair (b n))
    (f : ∀ n, A n → U n)
    (h : ∀ᶠ x in germ A, Same (both f x) → ∃ v, Delta (both b x) v) :
    ∃ C, ∀ᶠ n in gridFilter,
      shannon (fun a => (f n a, coarse n 0 ι (b n a))) - shannon (f n) ≤ C := by
  let g n k a := coarse n k ι (b n a)
  let joint n k a := (f n a, g n k a)
  have slim t (ht : Probe t) :
      ∀ᶠ n in gridFilter, shannon (joint n (t n)) - shannon (f n) ≤ 1 := by
    apply Tendsto.eventually (cost_of_germ f (fun n => g n (t n)) ?_) (ge_mem_nhds zero_lt_one)
    filter_upwards [h, germ_pull b hb (same_coarse ht)] with x hx cx i
    obtain ⟨v,hv⟩ := hx i
    exact cx v hv
  obtain ⟨k,hk⟩ := deslow (fun n k => shannon (joint n k) - shannon (f n) ≤ 1) slim
  use 1 + width (ComplexDigits k ι)
  filter_upwards [eventually_large k, hk] with n hn en
  let c := ComplexDigits.chart k (n-k) (show n-0 = _ by omega) ι
  have tall a : (c (g n 0 a)).2 = g n k a := by
    funext i
    apply Prod.ext
    · exact Bits.cut_cut _ _ (b n a i).1 (by omega)
    · exact Bits.cut_cut _ _ (b n a i).2 (by omega)
  let extra a := (c (g n 0 a)).1
  have ref : Refines (fun a => (joint n k a, extra a)) (joint n 0) := by
    intro a b e
    have hg : g n 0 a = g n 0 b := c.injective
      (Prod.ext (congrArg Prod.snd e) (by
        rw [tall,tall]; exact congrArg (fun z => z.1.2) e))
    exact Prod.ext (congrArg (fun z => z.1.1) e) hg
  apply sub_le_iff_le_add'.mpr
  rw [← add_assoc]
  exact (shannon_mono ref).trans
    ((shannon_pair_le _ _).trans
      (add_le_add (sub_le_iff_le_add'.mp en) (shannon_le_target _)))

end OAI.NumberTheory.Transcendence.Schanuel.GridAction

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Microstates.Truncation
section

/-!
# Recapping and tight tests

Given a state with lower cap, capUpper by gradeQuotient with a fresh hot summand.
If the input has a cold low block, the low shear test is bounded in terms
of entropy of escaping carry; similarly for hot high block and high test.
No upper-cap assumption on the input is needed. `Ready` then follows
by applying to inputs grow(capped state).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT

local instance {V W : Type} [Alphabet V] [Alphabet W] :
    Alphabet (GateSystem.pair V W) := inferInstanceAs (Alphabet (V × W))

namespace Microstates

variable (d : Microstates)
variable {X : Type} [Alphabet X] [AddCommGroup X]

def capUpper (x : d.A X) : d.A X :=
  gradeQuotient (mixQuot id) ((Wiring.pack x (d.hot X)))

variable [StateSpace.Facts]

theorem capped_capUpper {x : d.A X} (hx : Lower d.lo x) :
    d.Capped (d.capUpper x) :=
  ⟨d.ok, Lower.gradeQuotient (hx.pack (d.caps_hot _).lower) _,
    upper_gradeQuotient_mix _ _ (d.caps_hot _).upper⟩

theorem dist_capUpper {x : d.A X} (hx : Lower d.lo x) :
    dist (d.capUpper x) x ≤ displacement id (d.hot X) x :=
  dist_gradeQuotient_mix hx _

theorem defect_capUpper_out {Y : Type} [AddCommGroup Y]
    (f : X → Y) (x : d.A X) (y : d.A Y) :
    defect f (d.capUpper x) y ≤ defect (fun p => f (p.1 + p.2)) ((Wiring.pack x (d.hot X))) y :=
  defect_gradeQuotient_out ..

theorem defect_capUpper_in {Y : Type} (f : Y → X) (y : d.A Y) (x : d.A X) :
    defect f y (d.capUpper x) ≤
    defect (fun p => f p.1 - p.2) ((Wiring.pack y x)) (d.hot X) -
    defect (fun p => -p.2) ((Wiring.pack y x)) (d.hot X) := by
  have hg := entropy_gradeQuotient (zipChart (allQ Y) (mixQuot id))
    ((Wiring.pack y (((Wiring.pack x (d.hot X)))))) (fun p => p.2 - f p.1)
  rewrite [gradeQuotient_zip, gradeQuotient_allQ] at hg
  have hc := entropy_pack_right y ((Wiring.pack x (d.hot X))) (fun p => p.1 + p.2)
  unfold defect capUpper
  rewrite [gradeQuotient_length, add_sub_add_right_eq_sub]
  refine (add_le_add hg le_rfl).trans (le_of_eq ?_)
  change _ + -entropy ((Wiring.pack x (d.hot X))) (fun p => p.1 + p.2) = _
  rewrite [← hc, ← run_assoc, entropy_run, entropy_run, ← sub_eq_add_neg]
  refine congrArg₂ (· - ·) (congrArg (entropy _) (funext fun p => ?_))
    (congrArg (entropy _) (funext fun p => ?_))
  · change p.1.2 + p.2 - f p.1.1 = p.2 - (f p.1.1 - p.1.2)
    abel
  · change p.1.2 + p.2 = p.2 - (-p.1.2)
    abel

variable {ι : Type} {a b m n : ℕ}

section
omit [StateSpace.Facts]

private def foot (n : ℕ) (x : ComplexDigits m ι) : ComplexDigits n ι := fun i =>
  ((x i).1.place 0 n, (x i).2.place 0 n)

private theorem foot_add (h : n = a+b) (x : ComplexDigits a ι) (y : ComplexDigits b ι) :
    (ComplexDigits.chart a b h ι).symm (x,y) =
    foot n x + (ComplexDigits.chart a b h ι).symm (0, y) := by
  have p (x : Bits a) (y : Bits b) :
      (Bits.chart a b h).symm (x, y) =
      x.place 0 n + (Bits.chart a b h).symm (0, y) := by
    simp [Bits.chart_symm_apply]
  exact funext fun i => Prod.ext (p (x i).1 (y i).1) (p (x i).2 (y i).2)

private theorem foot_splice (h : n = a+b) (hm : m ≤ a) (x : ComplexDigits m ι) :
    foot n x = (ComplexDigits.chart a b h ι).symm (foot a x, 0) := by
  have p (x : Bits m) :
      x.place 0 n = (Bits.chart a b h).symm (x.place 0 a, 0) := by
    simp only [Bits.chart_symm_apply, map_zero, add_zero]
    rw [Bits.place_place (by omega)]
  exact funext fun i => Prod.ext (p (x i).1) (p (x i).2)

private theorem cost [Finite ι] {P Z : Type} [Alphabet P]
    (hm : m < a) (x : P → ComplexDigits a ι) (y : P → ComplexDigits m ι) (e : Equiv.Perm P)
    (he : ∀ p, x (e p) = x p + foot a (y p))
    (g : (ι → Bool × Bool) → Z) (f : P → Z)
    (h : ∀ p, f p = g (ComplexDigits.carry (x p) (foot a (y p)))) :
    shannon f ≤ 2 * Nat.card ι * Real.binEntropy (((2:ℝ)^(a-m))⁻¹) := by
  rw [funext h]
  refine le_trans (shannon_mono (.of_comp (g := g))) ?_
  refine ComplexDigits.carry_shannon_small _ _ e he ?_ ?_
  · gcongr
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ a-m by omega)
  · have hf (z : Bits m) : (z.place 0 a).frac ≤ ((2:ℝ)^(a-m))⁻¹ := by
      rw [Bits.frac, Bits.place_val (by omega), pow_zero, one_mul,
        div_le_iff₀ (by positivity)]
      rw [pow_sub₀ _ (by norm_num) hm.le]
      field_simp
      exact_mod_cast (ZMod.val_lt z).le
    exact fun _ _ => ⟨hf _, hf _⟩

end

variable [Finite ι]

private theorem low_defect (h : n = a+b) (hm : m < a)
    {y : d.A (ComplexDigits b ι)} (hy : Lower d.lo y) :
    defect (foot n) (d.cold (ComplexDigits m ι)) (d.capUpper (d.splice h (d.cold _) y)) ≤
    8 * (d.hi - d.lo) * (2 * Nat.card ι * Real.binEntropy (((2:ℝ)^(a-m))⁻¹)) := by
  refine (d.defect_capUpper_in ..).trans ?_
  let E := ComplexDigits.chart a b h ι
  let J := ComplexDigits m ι
  let P := (J × ComplexDigits a ι) × ComplexDigits b ι
  let g : (GateSystem.Gate P P) := (GateSystem.par ((shear (foot a)).symm) idG)
  let src : d.A P := (Wiring.pack (d.cold _) y)
  let e : (GateSystem.Gate P (GateSystem.pair J (ComplexDigits n ι))) := (GateSystem.seq assocG (GateSystem.par idG E.symm))
  have hs : run e src = (Wiring.pack (d.cold J) (d.splice h (d.cold _) y)) := by
    rw [show src = (Wiring.pack (((Wiring.pack (d.cold J) (d.cold _)))) y) by rw [← d.A.anchor_prod]]
    unfold e
    rw [run_seq, run_assoc, run_par, run_id]
    rfl
  have hg : run g src = src := by
    unfold src g
    rw [run_par, d.A.run_anchor, run_id]
  rewrite [← hs, defect_run, defect_run]
  conv => lhs; lhs; rw [← hg, defect_run]
  have low : Lower d.lo src := Lower.pack (lower_anchor d.A _) hy
  refine (sub_le_iff_le_add').mpr ?_
  refine (defect_le_perturb _ _ low (upper_anchor d.A _) d.ok).trans (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by have := d.ok; positivity)
  refine cost hm (fun p : P => p.1.2) (fun p => p.1.1) g (fun _ => rfl)
    (fun c => E.symm (0, ComplexDigits.loadCarry b c)) _ ?_
  rintro ⟨⟨v,l⟩,u⟩
  change foot n v - E.symm (l + foot a v, u) - -E.symm (l,u) = _
  rw [sub_neg_eq_add, sub_add_eq_add_sub, sub_eq_iff_eq_add]
  rw [add_comm (foot n v), foot_splice h hm.le, ComplexDigits.chart_symm_add, add_zero]
  symm
  rw [add_comm, (ComplexDigits.goodChart ..).add_symm]

private theorem high_defect (h : n = a+b) (hm : m < a)
    {r} (hr : n = m+r) {x : d.A (ComplexDigits m ι)} (hx : Lower d.lo x) :
    defect (ComplexDigits.cut a b) (d.capUpper (d.splice hr x (d.hot _))) (d.hot _) ≤
    8 * (d.hi - d.lo) * (2 * Nat.card ι * Real.binEntropy (((2:ℝ)^(a-m))⁻¹)) := by
  refine (d.defect_capUpper_out ..).trans ?_
  let E := ComplexDigits.chart a b h ι
  let S := (ComplexDigits.chart m r hr ι).symm
  let P := (ComplexDigits r ι × ComplexDigits n ι) × ComplexDigits m ι
  let main := fun q : ComplexDigits r ι × ComplexDigits n ι => S (0, q.1) + q.2
  let src : d.A P := Wiring.pack (d.hot (ComplexDigits r ι × ComplexDigits n ι)) x
  let e : (GateSystem.Gate P (GateSystem.pair (ComplexDigits n ι) (ComplexDigits n ι))) := (GateSystem.seq swapG (GateSystem.seq (invG assocG) (GateSystem.par S idG)))
  have hs : run e src = (Wiring.pack (d.splice hr x (d.hot _)) (d.hot _)) := by
    unfold e src hot
    erw [run_seq, run_seq, run_swap, d.A.anchor_prod, ← run_assoc, run_inv, run_par, run_id]
    rfl
  have h0 : defect (fun p => (E (main p.1)).2) src (d.hot _) = 0 :=
    (defect_pack_src (fun q => (E (main q)).2) _ x _).trans
      (defect_eq_zero_of_caps _ (lower_anchor d.A _) (upper_anchor d.A _))
  rw [← hs, defect_run, ← zero_add (8 * _ * _), ← h0]
  have low : Lower d.lo src := Lower.pack (d.caps_hot (ComplexDigits r ι × ComplexDigits n ι)).lower hx
  refine (defect_le_perturb _ _ low (upper_anchor d.A _) d.ok).trans (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by have := d.ok; positivity)
  let g : (GateSystem.Gate P P) := (GateSystem.seq swapG (GateSystem.seq ((shear (Y := ComplexDigits r ι × ComplexDigits n ι) (fun l => (0, foot n l))).symm) swapG))
  refine cost hm (fun p : P => (E (main p.1)).1) Prod.snd g ?_ (ComplexDigits.loadCarry b) _ ?_
  · rintro ⟨⟨u,v⟩,l⟩
    change (E (S (0, u+0) + (v + foot n l))).1 = _
    rw [add_zero, ← add_assoc, (ComplexDigits.goodChart ..).add,
      foot_splice h hm.le, Equiv.apply_symm_apply]
  · rintro ⟨⟨u,v⟩,l⟩
    have split : S (l,u) + v = main (u,v) + E.symm (foot a l, 0) := by
      rw [foot_add hr, add_assoc, foot_splice h hm.le, add_comm]
    change (E (S (l,u) + v)).2 - (E (main (u,v))).2 =
      ComplexDigits.loadCarry b (ComplexDigits.carry (E (main (u,v))).1 (foot a l))
    rw [split]
    obtain ⟨⟨p,q⟩, he⟩ := E.symm.surjective (main (u,v))
    rw [← he, ComplexDigits.chart_symm_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, add_zero, add_sub_cancel_left]

open Filter Topology

variable {r : ℕ}

omit [StateSpace.Facts] [Finite ι] in
private theorem small_of_bound (t : ℕ → ℕ) (ht : Probe t) (r : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n, r < t n → f n ^ 2 ≤ 2 * (d.hi - d.lo) *
      (8 * (d.hi - d.lo) * (2 * Nat.card ι *
        Real.binEntropy (((2:ℝ)^(t n-r))⁻¹)))) :
    Tendsto f filt (𝓝 0) := by
  have h₁ : Tendsto (fun n => t n - r) filt atTop :=
    tendsto_atTop.2 fun b => (ht.1.eventually (eventually_ge_atTop (b+r))).mono
      fun n hn => Nat.le_sub_of_add_le hn
  have h₂ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp h₁).inv_tendsto_atTop
  have h₃ := (Real.binEntropy_continuous.tendsto 0).comp h₂
  have hl := (((h₃.const_mul ((2:ℝ) * Nat.card ι)).const_mul
    (8 * (d.hi - d.lo))).const_mul (2 * (d.hi - d.lo))).sqrt
  simp only [Real.binEntropy_zero, mul_zero, Real.sqrt_zero] at hl
  exact squeeze_zero' (.of_forall hf)
    ((ht.1.eventually (eventually_gt_atTop r)).mono fun n hn =>
      Real.le_sqrt_of_sq_le (h n hn)) hl

/-- Landing near the image of any capped point. -/
theorem near_embed (x : d.A (Board r ι)) (hx : d.Capped x) :
    ∃ y : d.Pad ι,
      dist (d.embed x) y.val ≤ 12 * (d.hi - d.lo) * √(Nat.card ι) := by
  let f : d.Series ι := fun n => d.capUpper (d.grow x n)
  have hl n (hn : r ≤ n) : Lower d.lo (d.grow x n) := by
    rw [grow_eq _ hn]
    exact d.lower_extendDigits _ hx.lower
  have hd : ∀ᶠ n in filt,
      dist (f n) (d.grow x n) ≤ 12 * (d.hi - d.lo) * √(Nat.card ι) := by
    refine (eventually_large r).mono fun n hn => (d.dist_capUpper (hl n hn)).trans ?_
    rw [grow_eq _ hn]
    exact d.hot_to_extendDigits _ hx
  have hc n (hn : r ≤ n) : d.Capped (f n) := d.capped_capUpper (hl n hn)
  suffices hf : d.Fine f from
    ⟨hf.pad, (dist_comm ..).trans_le (le_of_tendsto (UL.Lim.dist hf.realizes (d.lim_embed x)) hd)⟩
  refine ⟨UL.Near.trans ⟨_, hd⟩ (d.grow_near x), (eventually_large r).mono hc, ?_⟩
  have hpos : 0 ≤ 2 * (d.hi - d.lo) := by have := d.ok; positivity
  constructor
  · intro t ht
    refine small_of_bound (ι := ι) d t ht r _ (fun _ => lowTest_nonneg ..) ?_
    intro n hn
    have := ht.2 n
    refine (displacement_sq_le (tiny n (t n) ι) (d.caps_cold _).lower
      (hc n (by omega)).upper d.ok).trans (mul_le_mul_of_nonneg_left ?_ hpos)
    unfold f
    rw [grow_eq _ (show r ≤ n by omega), extendDigits, splice_assoc d _ _ rfl]
    conv_rhs => rw [show t n - r = (n-r)-(n-t n) by omega]
    exact low_defect d _ (by omega)
      (d.lower_splice _ hx.lower (d.caps_hot _).lower)
  · intro t ht
    refine small_of_bound (ι := ι) d t ht r _ (fun _ => highTest_nonneg ..) ?_
    intro n hn
    have := ht.2 n
    refine (displacement_sq_le (coarse n (t n) ι) (hc n (by omega)).lower
      (d.caps_hot _).upper d.ok).trans (mul_le_mul_of_nonneg_left ?_ hpos)
    unfold f
    rw [grow_eq _ (show r ≤ n by omega), extendDigits]
    conv_rhs => rw [show t n - r = (n+t n)-(n-r+(r+r)) by omega]
    exact high_defect d (by omega) (by omega) _
      (d.lower_splice _ (d.caps_cold _).lower hx.lower)

theorem Ready.of_estimates : Ready where
  nonempty_pad d α _ :=
    let x := d.cold (Board 0 α)
    (d.near_embed x (d.caps_cold _)).nonempty
  cover := ⟨12, by norm_num, fun d => d.near_embed⟩

end Microstates

end OAI.NumberTheory.Transcendence.Schanuel

end
end
