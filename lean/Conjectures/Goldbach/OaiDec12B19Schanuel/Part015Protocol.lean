import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part004Sums
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part065Final
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part010Upgrade
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Robust.Twirl
section

/-!
# Frobenius estimates with signed permutations

For an additive tensor with subgroup target, consider random
signed permutations that preserve that target. We specialize
to alphabets of exponent two, so all characters are signs.

Two uses, both adaptations of paper I §S.6 and the robust Euclidean
paper §§shared labels and modular approximation of shared labels:

* A table with Frobenius estimates survives pushing through a
  routing kernel that separates in each coset of the subgroup.
  Indeed we can transform the table by a signed permutation to
  get desirable row estimates after the push. This will show,
  using `not_ready_of_discount`, that there cannot be a modular
  approximation with a saving — with archimedean error measured
  in relative Frobenius norm.
* We can use the signed permutations to convert a fixed noisy
  target to an exponentially good approximation to the target,
  by averaging after taking powers (next file).

Throughout, squared norms are more convenient than norms.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

open scoped Classical BigOperators ComplexConjugate

namespace Robust

section Energy

variable {X : Type} [Fintype X]

/-- Squared Frobenius norm. -/
def energy (T : X → ℂ) : ℝ := ∑ x, ‖T x‖ ^ 2

theorem energy_nonneg (T : X → ℂ) : 0 ≤ energy T :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_smul (c : ℂ) (T : X → ℂ) :
    energy (c • T) = ‖c‖ ^ 2 * energy T := by
  simp [energy, mul_pow, Finset.mul_sum]

theorem energy_neg (T : X → ℂ) : energy (-T) = energy T := by
  simp [energy]

theorem energy_add (T U : X → ℂ) :
    energy (T + U) ≤ 2 * (energy T + energy U) := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
  linarith only [sq_nonneg (‖T x‖ - ‖U x‖)]

theorem energy_sub (T U : X → ℂ) :
    energy (T - U) ≤ 2 * (energy T + energy U) := by
  simpa only [sub_eq_add_neg, energy_neg] using energy_add T (-U)

theorem energy_pi {I : Type} [Fintype I] [DecidableEq I] (T : I → X → ℂ) :
    energy (tpi T) = ∏ i, energy (T i) := by
  simp only [energy, tpi_apply, norm_prod, ← Finset.prod_pow]
  exact (Fintype.prod_sum fun i x => ‖T i x‖ ^ 2).symm

theorem energy_pow (T : X → ℂ) (n : ℕ) :
    energy (tpow T n) = energy T ^ n := by
  simp [tpow, energy_pi]

end Energy

/-! ## Additive layouts -/

variable {X : Type} [AddCommGroup X]

/-- Index group of exponent two, translations local. -/
structure Binary (L : Layout Plane X) : Prop where
  double (x : X) : x + x = 0
  translate (x : X) : L.Local L (· + x)

namespace Binary

variable {L : Layout Plane X}

theorem map (h : Binary L) (f : Plane → Plane) : Binary (L.map f) where
  double := h.double
  translate x := (h.translate x).map f

theorem array {I : Type} {L : I → Layout Plane X}
    (h : ∀ i, Binary (L i)) : Binary (Layout.pi L) where
  double _ := funext fun i => (h i).double _
  translate x _ _ _ e i := (h i).translate (x i) _ (e i)

theorem rel_add (h : Binary L) {p : Plane} {x y z w}
    (ha : L.rel p x y) (hb : L.rel p z w) :
    L.rel p (x + z) (y + w) := by
  apply L.trans (h.translate z _ ha)
  beta_reduce
  rw [add_comm y z, add_comm y w]
  exact h.translate y _ hb

theorem rel_sum (h : Binary L) {p : Plane} {I : Type}
    {s : Finset I} {f g : I → X} (he : ∀ i, L.rel p (f i) (g i)) :
    L.rel p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.rel_add (he i) ih

/-- Every character splits as a product over sites. -/
theorem pure [Finite X] (h : Binary L) (χ : AddChar X ℂ) :
    L.Pure (χ : X → ℂ) := by
  let sites := L.finite_supp.toFinset
  -- projection onto the coordinate at site q
  choose proj hproj using fun (q : Plane) x =>
    L.glue 0 (fun p => if q = p then x else 0)
  refine ⟨sites, 1, fun q x => χ (proj q x), ?_, ?_⟩
  · intro q x y e
    apply congrArg χ
    refine L.separate fun p => L.trans (hproj q x p)
      (L.trans ?_ (L.symm (hproj q y p)))
    split
    · subst p; exact e
    · exact L.refl _ _
  · intro x
    have esum : ∑ q ∈ sites, proj q x = x := by
      refine L.separate fun p => ?_
      by_cases hp : p ∈ L.supp
      · have hp' : p ∈ sites := by simpa [sites]
        simpa [hp'] using h.rel_sum (s := sites) (fun q => hproj q x p)
      · exact L.rel_of_notMem hp _ _
    rw [one_mul]
    apply (congrArg χ esum.symm).trans
    exact (congrArg χ.toMonoidHom (ofAdd_sum sites (proj · x))).trans (map_prod ..)

theorem sign (h : Binary L) (χ : AddChar X ℂ) (x : X) :
    χ x = 1 ∨ χ x = -1 := by
  have : χ x ^ 2 = 1 := by
    rw [sq, ← χ.map_add_eq_mul, h.double, χ.map_zero_eq_one]
  exact sq_eq_one_iff.mp this

end Binary

/-! ## Twirling -/

namespace Twirl

variable (H : AddSubgroup X)

/-- Uniform randomness for twirling. -/
abbrev Seed := H × AddChar (X ⧸ H) ℂ

def phase (s : Seed H) : AddChar X ℂ :=
  s.2.compAddMonoidHom (QuotientAddGroup.mk' H)

/-- Monomial matrix (signed permutation in exponent two) preserving the subgroup indicator. -/
def run (s : Seed H) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun T x := T (x + s.1.val) * phase H s x
  map_add' _ _ := funext fun _ => add_mul ..
  map_smul' _ _ := funext fun _ => mul_assoc ..

theorem run_apply (s : Seed H) (T : X → ℂ) (x : X) :
    run H s T x = T (x + s.1.val) * s.2 (x : X ⧸ H) := rfl

theorem run_ind (s : Seed H) :
    run H s (fun x => ind (x ∈ H)) = (fun x => ind (x ∈ H)) := by
  funext x
  rw [run_apply, AddSubgroup.add_mem_cancel_right (H := H) s.1.property]
  by_cases hx : x ∈ H
  · simp [hx, (QuotientAddGroup.eq_zero_iff x).mpr hx]
  · simp [hx]

theorem divisible {L : Layout Plane X} (hb : Binary L)
    (s : Seed H) {d : ℤ} {T : X → ℂ} (h : ∀ x, DivBy (T x) d)
    (x : X) : DivBy (run H s T x) d := by
  change DivBy (_ * phase H s x) _
  rcases hb.sign (phase H s) x with e | e
  · rw [e, mul_one]
    exact h _
  · rw [e, mul_neg_one]
    exact (h _).neg

variable [Fintype X]

theorem tp {L : Layout Plane X} (hb : Binary L)
    (s : Seed H) {p : ℝ} {T : X → ℂ} (h : TP L T p) :
    TP L (run H s T) p :=
  ((h.pull (hb.translate s.1.val)).mul (hb.pure (phase H s)).tp).mono (add_zero p).le

theorem energy_run (s : Seed H) (T : X → ℂ) :
    energy (run H s T) = energy T := by
  simp only [energy, run_apply, norm_mul, AddChar.norm_apply, mul_one]
  exact Equiv.sum_comp (Equiv.addRight s.1.val) (fun x => ‖T x‖ ^ 2)

/-- Diagonal projection coefficient. -/
def coeff (T : X → ℂ) : ℂ := 𝔼 x : H, T x

theorem expect_run (T : X → ℂ) (x : X) :
    𝔼 s : Seed H, run H s T x = coeff H T * ind (x ∈ H) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp only [run_apply, ← Finset.mul_expect, AddChar.expect_apply_eq_ite,
    QuotientAddGroup.eq_zero_iff]
  by_cases hx : x ∈ H
  · simp only [hx, ite_true, ind_true, mul_one]
    exact Fintype.expect_equiv (Equiv.addLeft (⟨x, hx⟩ : H)) _ (fun y => T y) (fun _ => rfl)
  · simp [hx]

/-- Orthogonality across different support cosets. -/
theorem cross (T : X → ℂ) {x y : X} (h : x - y ∉ H) :
    𝔼 s : Seed H, conj (run H s T y) * run H s T x = 0 := by
  have e (s : Seed H) :
      conj (run H s T y) * run H s T x =
        (conj (T (y + s.1.val)) * T (x + s.1.val)) * s.2 ((x - y : X) : X ⧸ H) := by
    simp [run_apply, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    ring
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp only [e, ← Finset.mul_expect, AddChar.expect_apply_eq_ite, QuotientAddGroup.eq_zero_iff]
  simp [h]

/-- On a transversal, mean-square of sum is at most the relative energy.
This estimate prevents dimension-dependent losses during routing. -/
theorem expect_sq_sum_le (T : X → ℂ) (t : Finset X)
    (h : ∀ x ∈ t, ∀ y ∈ t, x - y ∈ H → x = y) :
    𝔼 s : Seed H, ‖∑ x ∈ t, run H s T x‖ ^ 2 ≤ energy T / Fintype.card H := by
  have e :
      𝔼 s : Seed H, ‖∑ x ∈ t, run H s T x‖ ^ 2 =
        𝔼 s : Seed H, ∑ x ∈ t, ‖run H s T x‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_expect, Complex.ofReal_sum, Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun y hy => Finset.sum_eq_single_of_mem y hy ?_
    exact fun x hx hne => cross H T (hne ∘ h x hx y hy)
  rw [e, ← Finset.univ_product_univ, Finset.expect_product]
  simp only [run_apply, norm_mul, AddChar.norm_apply, mul_one, Fintype.expect_const]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let f := fun z : H × X => z.2 + z.1.val
  have hf : Set.InjOn f (Finset.univ ×ˢ t : Finset (H × X)) := by
    rintro ⟨a, x⟩ hx ⟨b, y⟩ hy e
    change x + a.val = y + b.val at e
    have hd : x - y = b.val - a.val := by rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
    have eq := h x (Finset.mem_product.mp hx).2 y (Finset.mem_product.mp hy).2
      (hd ▸ H.sub_mem b.property a.property)
    subst y
    exact Prod.ext (Subtype.ext (add_left_cancel e)) rfl
  rw [← Finset.sum_product', ← Finset.sum_image (f := fun x => ‖T x‖ ^ 2) hf]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

end Twirl

/-! ## Frobenius table estimates -/

namespace Table

variable {I J : Type} [Fintype I] [Fintype J]

private theorem simultaneous {S : Type} [Fintype S] [Nonempty S] [Nonempty I]
    (g : S → I → ℂ) (a : I → ℝ)
    (h : ∀ i, 𝔼 s : S, ‖g s i‖ ^ 2 ≤ ((2 : ℝ) ^ a i) ^ 2) :
    ∃ s, ∀ i, ‖g s i‖ ≤ (2 : ℝ) ^ (a i + bits I) := by
  let f := fun s i => ‖g s i‖ ^ 2 / ((2 : ℝ) ^ a i)^2
  have hsum : 𝔼 s : S, ∑ i : I, f s i ≤ (Fintype.card I : ℝ) := by
    rw [Finset.expect_sum_comm]
    apply (Finset.sum_le_sum (g := fun _ => 1) _).trans (by simp)
    intro i _
    simp only [f, div_eq_mul_inv, ← Finset.expect_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (h i)
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hsum
  refine ⟨s, fun i => ?_⟩
  rw [Real.rpow_add (by norm_num)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← div_le_iff₀' (by positivity)]
  apply ((Finset.single_le_sum (f := f s)
    (fun _ _ => by dsimp [f]; positivity) (Finset.mem_univ i)).trans hs).trans
  exact ((bits_le_iff I _).mp le_rfl).trans
    (le_self_pow₀ (Real.one_le_rpow (by norm_num) (bits_nonneg _)) (by decide))

variable (H : AddSubgroup X)

/-- Apply twirl to every tensor in a table. -/
def twirled (T : Table I J X) (s : Twirl.Seed H) : Table I J X where
  z i j := Twirl.run H s (T.z i j)
  a := T.a
  d := T.d

omit [Fintype I] in
theorem twirled_row (T : Table I J X) (s : Twirl.Seed H) (i : I) :
    (T.twirled H s).row i = Twirl.run H s (T.row i) := by
  ext
  simp [twirled, row, Twirl.run_apply, Finset.sum_mul]

variable [Fintype X] {T : Table I J X} {L : Layout Plane X}

theorem Plan.twirled (hb : Binary L) {c α β : ℝ}
    (hp : T.Plan L (· ∈ H) c α β) (s : Twirl.Seed H) :
    (T.twirled H s).Plan L (· ∈ H) c α β where
  total x := by
    rw [Table.total]
    simp_rw [twirled_row, Twirl.run_apply]
    rw [← Finset.sum_mul, ← Table.total, hp.total]
    exact congrFun (Twirl.run_ind H s) x
  divisible i j := Twirl.divisible H hb s (hp.divisible i j)
  priced i j := Twirl.tp H hb s (hp.priced i j)

variable [Nonempty I]

/-- Survival for tables meeting the relative energy estimates.
Choose the signed permutation simultaneously for all rows and outputs. -/
theorem survives_of_energy (hb : Binary L)
    (hr : ∀ i, energy (T.row i) ≤ ((2 : ℝ) ^ (-T.a i)) ^ 2 * Fintype.card H) :
    T.Survives L (· ∈ H) (fun x y => x - y ∈ H) := by
  intro Z _ _ M Q d ok hk c α β hp
  refine Exists.elim (simultaneous
    (fun s (iz : I × Z) => ((T.twirled H s).push ok).row iz.1 iz.2)
    (fun iz => -T.a iz.1) ?_) (fun s hs =>
      ⟨_, hp.twirled H hb s, fun i z => by rw [← bits_prod]; exact hs (i, z)⟩)
  · rintro ⟨i, z⟩
    simp_rw [push_row, twirled_row]
    let t := Finset.univ.filter (fun x => ok (x, z))
    have e (w : X → ℂ) :
        (∑ x, w x * ind (ok (x, z))) = ∑ x ∈ t, w x := by
      simp [ind, t, Finset.sum_filter]
    simp_rw [e]
    refine (Twirl.expect_sq_sum_le H (T.row i) t (fun _ hx _ hy =>
      hk.sep z (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)).trans ?_
    exact (div_le_iff₀ (by positivity)).mpr (hr i)

end Table

/-! ## Power compatibility -/

/-- Pointwise subgroup in a power. -/
def many (H : AddSubgroup X) (U : Type) : AddSubgroup (U → X) := {
  carrier := { x | ∀ u, x u ∈ H }
  , add_mem' hx hy u := H.add_mem (hx u) (hy u)
  zero_mem' _ := H.zero_mem
  neg_mem' hx u := H.neg_mem (hx u) }

theorem many_eq (H : AddSubgroup X) (U : Type) :
    many H U = AddSubgroup.pi Set.univ (fun _ => H) :=
  SetLike.ext fun x => by
    change (∀ u, x u ∈ H) ↔ _
    simp [AddSubgroup.mem_pi]

def manyEquiv (H : AddSubgroup X) (U : Type) : (many H U) ≃ (U → H) where
  toFun x u := ⟨x.val u, x.property u⟩
  invFun y := ⟨fun u => (y u).val, fun u => (y u).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X]

theorem many_card (H : AddSubgroup X) (U : Type) [Fintype U] [DecidableEq U] :
    Fintype.card (many H U) = Fintype.card H ^ Fintype.card U := by
  rw [Fintype.card_congr (manyEquiv ..), Fintype.card_fun]

namespace Table

theorem ready_of_energy
    {I J : Type} [Fintype I] [Fintype J] [Nonempty I] {T : Table I J X}
    (H : AddSubgroup X) {L : Layout Plane X} (hb : Binary L)
    (hr : ∀ i, energy (T.row i) ≤ ((2 : ℝ) ^ (-T.a i)) ^ 2 * Fintype.card H) :
    T.Ready L (· ∈ H) (fun x y => x - y ∈ H) := by
  intro U _ _ f
  refine survives_of_energy (many H U) (Binary.array fun u => hb.map (f u)) ?_
  intro i
  have e : (T.power U).row i = tpi (fun u => T.row (i u)) :=
    funext (power_row T i)
  rw [e, energy_pi, many_card]
  apply (Finset.prod_le_prod₀ (fun _ _ => energy_nonneg _) (fun _ _ => hr _)).trans
  simp only [power, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [Finset.prod_mul_distrib, ← Finset.prod_pow, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow]

end Table

variable (H : AddSubgroup X)

theorem energy_ind :
    energy (fun x => ind (x ∈ H)) = Fintype.card H := by
  simp only [energy, ind, apply_ite (‖·‖), norm_one, norm_zero, ite_pow, one_pow,
    zero_pow (by decide : 2 ≠ 0)]
  simp
  exact (Fintype.card_subtype _).symm

namespace Table

theorem splitTable_ready {L : Layout Plane X} (hb : Binary L)
    {Y Z D : X → ℂ} (hY : Y = fun x => ind (x ∈ H))
    {n : ℕ} (herr : energy (Y - Z - D) ≤ (((2 : ℝ)^n)⁻¹)^2 * energy Y)
    (a b : ℤ) :
    (splitTable Y Z D n a b).Ready L (· ∈ H) (fun x y => x - y ∈ H) := by
  apply ready_of_energy H hb
  have e : energy Y = Fintype.card H := hY ▸ energy_ind H
  rw [← e]
  rintro (_ | _)
  · rw [show (splitTable Y Z D n a b).row false = Y - (Y - Z - D) from
      funext (fun x => splitTable_unmarked ..)]
    apply (energy_sub _ _).trans
    have le : energy (Y - Z - D) ≤ energy Y := herr.trans
      (mul_le_of_le_one_left (energy_nonneg _)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))))
    norm_num [splitTable]
    linarith only [le, energy_nonneg Y]
  · rw [show (splitTable Y Z D n a b).row true = Y - Z - D from
      funext (fun x => splitTable_marked ..)]
    apply herr.trans
    rw [← Real.rpow_natCast _ n, ← Real.rpow_neg (by norm_num)]
    gcongr
    · exact energy_nonneg _
    · norm_num
    · simp [splitTable]

end Table

omit [Fintype X] in
theorem ind_pow (n : ℕ) {Y : X → ℂ} (h : Y = fun x => ind (x ∈ H)) :
    tpow Y n = fun x => ind (x ∈ many H (Fin n)) := by
  subst Y
  funext x
  exact (ind_forall (fun i => x i ∈ H)).symm

/-- Frobenius-error form of the robust obstruction, for binary
subgroup targets admitting the stronger amplification. -/
theorem energy_obstruction [BlockObstruction]
    {L : Layout Plane X} (hb : Binary L)
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) (htp : TP L Y w)
    (hind : Y = fun x => ind (x ∈ H))
    (ha : Amplifies L Y (fun x y => x - y ∈ H) w)
    {u v : ℕ} {g h : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h) (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ Z D,
      TP (L.pow n) Z ((w - g) * n) →
      TP (L.pow n) D ((w + h) * n) →
      (∀ x, DivBy (Z x) (-↑(u * n))) →
      (∀ x, DivBy (D x) (v * n)) →
      ¬ energy (tpow Y n - Z - D) ≤ (((2 : ℝ)^n)⁻¹)^2 * energy (tpow Y n) := by
  have he (x : X) : Y x ≠ 0 ↔ x ∈ H := by simp [hind, ind]
  filter_upwards [not_ready_of_discount hY htp ha
    (fun _ _ hx hy => H.sub_mem ((he _).mp hx) ((he _).mp hy)) hg hh hgap] with n hno
  intro Z D hZ hD hdZ hdD herr
  apply hno Z D hZ hD hdZ hdD
  simp only [tpow, tpi_ne_zero, he]
  exact Table.splitTable_ready (many H (Fin n)) (Binary.array fun _ => hb)
    (ind_pow H n hind) herr _ _

end Robust
end OAI.NumberTheory.Transcendence.Tensor

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Basic
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

open Filter

/-! ### Rules of the price -/

def det (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

/-- A directed side of a convex polygon: nontrivial maximal edge, polygon
on the left. A segment as polygon gives both directions. -/
def Side (K : Set Plane) (a b : Plane) : Prop :=
  a ≠ b ∧ a ∈ K ∧ b ∈ K ∧ ∀ x ∈ K,
    0 ≤ det (b - a) (x - a) ∧ (det (b - a) (x - a) = 0 → x ∈ segment ℝ a b)

def halfPerimeter (K : Set Plane) : ℝ :=
  (∑ᶠ e : {e : Plane × Plane // Side K e.1 e.2}, dist e.val.1 e.val.2) / 2

def Δ (S : Finset Plane) : ℝ :=
  halfPerimeter (convexHull ℝ (S : Set Plane))

/-- Leg layout for an agreement tensor. -/
abbrev broadcast (S : Finset Plane) (A : Type) :=
  Layout.shared (fun x : S => (x : Plane)) A

def readable {X A : Type} (L : Layout Plane X) (t : X → ℂ) (f : X → A)
    (S : Finset Plane) : Prop :=
  ∀ s ∈ S, ∀ x y, t x ≠ 0 → t y ≠ 0 → L.rel s x y → f x = f y

def extended {X A : Type} (t : X → ℂ) (f : X → A) (S : Finset Plane) :
    X × (S → A) → ℂ :=
  fun (x, y) => if y = (fun _ => f x) then t x else 0

/-- In real-bound form. `FTP L t c` reads “the price of t placed
according to L is ≤ c”. -/
structure Rules : Prop where
  sides_finite (S : Finset Plane) :
    Set.Finite {e : Plane × Plane | Side (convexHull ℝ (S : Set Plane)) e.1 e.2}
  delta_eq_width (S : Finset Plane) : Δ S = width S

  -- Local rules
  zero {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (c : ℝ) :
    FTP L 0 c
  price {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ) :
    t ≠ 0 → ∃ p : ℝ, 0 ≤ p ∧ ∀ c, (FTP L t c ↔ p ≤ c)
  single {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    (hL : L.supp.Subsingleton) (t : X → ℂ) : FTP L t 0
  reindex {X X' : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    (t : X → ℂ) (e : X' ≃ X) (c : ℝ) :
    FTP (L.comap e) (t ∘ e) c ↔ FTP L t c
  res {X X' : Type} [Finite X] [Finite X'] [Nonempty X] [Nonempty X']
    {L : Layout Plane X} {L' : Layout Plane X'} {t : X → ℂ} {t' : X' → ℂ} {c : ℝ} :
    L.Res t L' t' → FTP L t c → FTP L' t' c
  product {X X' : Type} [Finite X] [Finite X'] [Nonempty X] [Nonempty X']
    {L : Layout Plane X} {L' : Layout Plane X'} {t : X → ℂ} {t' : X' → ℂ} {c c' : ℝ} :
    FTP L t c → FTP L' t' c' → FTP (L.prod L') (tmul t t') (c + c')

  -- Sums
  sum {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    {S : Finset Plane} (hS : L.supp ⊆ S) {I : Type} [Fintype I] [Nonempty I]
    (t : I → X → ℂ) (c : I → ℝ) (b : ℝ)
    (ht : ∀ i, FTP L (t i) (c i)) (hb : ∀ i, c i ≤ b) :
    FTP L (∑ i, t i) (b + Δ S * bits I) ∧
    (0 < Δ S →
      let p := Δ S * Real.logb 2 (∑ i, (2 : ℝ) ^ (c i / Δ S))
      FTP L (∑ i, t i) p ∧ p ≤ b + Δ S * bits I)

  -- Cloning
  agreement (S : Finset Plane) (A : Type) [Finite A] [Nonempty A] (c : ℝ) :
    FTP (broadcast S A) (shared S A ℂ) c ↔ Δ S * bits A ≤ c
  payback {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    (t : X → ℂ) (S : Finset Plane) (A : Type) [Finite A] [Nonempty A] (c : ℝ) :
    FTP (L.prod (broadcast S A)) (tmul t (shared S A ℂ)) (c + Δ S * bits A) ↔ FTP L t c
  move {X A : Type} [Finite X] [Finite A] [Nonempty X] [Nonempty A]
    (L : Layout Plane X) (a b : Plane) (t : X × A → ℂ) (c : ℝ) :
    FTP (L.prod (Layout.atom a A)) t c →
    FTP (L.prod (Layout.atom b A)) t (c + dist a b * bits A)

  -- Copying
  copy {X A : Type} [Finite X] [Finite A] [Nonempty X] [Nonempty A]
    {L : Layout Plane X} {t : X → ℂ} {f : X → A} {S : Finset Plane} {c : ℝ}
    (ht : FTP L t c) (hS : S.Nonempty) (hr : readable L t f S)
    (h : ℕ) (hh : (f '' Function.support t).ncard ≤ h) (S' : Finset Plane) :
    FTP (L.prod (broadcast S' A)) (extended t f S')
      (c + (Δ (S ∪ S') - Δ S) * Real.logb 2 h)

  -- Limits
  closed {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (c : ℝ) :
    IsClosed {t : X → ℂ | FTP L t c}

/-! ### The test -/

def plus : Plane := !₂[1/2, 0]
def minus : Plane := !₂[-1/2, 0]
def u (η : ℝ) : Plane := !₂[0, η]
def v (η : ℝ) : Plane := !₂[-1/2, 4 * η]
def w (η : ℝ) : Plane := !₂[1/2, 4 * η]
def triangle (η : ℝ) : Finset Plane := {u η, v η, w η}

structure Test where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1
  Pass : Type
  [passGroup : AddCommGroup Pass]
  [passFinite : Fintype Pass]
  Sym : Type
  [symGroup : AddCommGroup Sym]
  [symFinite : Fintype Sym]

instance fieldsch19330p0 : OAI.schProjectionType (@Test.passGroup) := @Test.passGroup
instance fieldsch19330p1 : OAI.schProjectionType (@Test.passFinite) := @Test.passFinite
instance fieldsch19330p2 : OAI.schProjectionType (@Test.symGroup) := @Test.symGroup
instance fieldsch19330p3 : OAI.schProjectionType (@Test.symFinite) := @Test.symFinite

namespace Test

variable (t : Test)

/-- Pass symbols; then endpoint symbols; then the three inputs. -/
abbrev X := (t.Pass × t.Pass) × (t.Sym × t.Sym) × t.Sym × t.Sym × t.Sym

def sites : Layout Plane t.X :=
  (Layout.wire plus minus _).prod
    ((Layout.wire plus minus _).prod (Layout.triple (u t.η) (v t.η) (w t.η) _))

def Y : t.X → ℂ := fun ((j, k), (x, y), p, q, r) =>
  if j = k ∧ x = y ∧ x = p + q + r then 1 else 0

def value : ℝ :=
  bits (t.Pass × t.Sym) +
    (Δ (triangle t.η) + (Real.sqrt (1/4 + t.η^2) - 1/2)) * bits t.Sym

end Test

/-! ### The barrier -/

def fro {X : Type} [Fintype X] (f : X → ℂ) : ℝ :=
  Real.sqrt (∑ x, ‖f x‖ ^ 2)

def K (L : ℝ) := (2 : ℝ) ^ (L ^ 2)

def Q (L : ℝ) := ⌊Real.sqrt (K L)⌋₊

def mass {I : Type} (F : MvPolynomial I ℤ) : ℝ :=
  ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|

/-- Certification at price c. Bounds on total degrees, log coefficient
norms, log parameter magnitudes are respectively D, M, H. -/
def Certified {X : Type} (L : Layout Plane X) (x : X → ℂ) (c D M H : ℝ) : Prop :=
  ∃ (I : Type) (F : X → MvPolynomial I ℤ) (a : I → ℂ),
    (∀ i, ((F i).totalDegree : ℝ) ≤ D) ∧
    (∀ i, Real.logb 2 (1 + mass (F i)) ≤ M) ∧
    (∀ j, Real.logb 2 (max 1 ‖a j‖) ≤ H) ∧
    (∀ z : I → ℂ, FTP L (fun i => MvPolynomial.aeval z (F i)) c) ∧
    (∀ i, x i = MvPolynomial.aeval a (F i))

/-- **thm:T (price barrier).** Even a certain inverse polynomial
tolerance on the relative error suffices. -/
structure Barrier : Prop where
  rules : Rules
  test (t : Test) (c : ℝ) : FTP t.sites t.Y c ↔ t.value ≤ c
  result (size degree logMass logMagnitude : Polynomial ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ b : ℕ, ∀ᶠ L : ℝ in atTop, ∀ t : Test,
      bits t.X ≤ size.eval L →
      ∀ (x G E : t.X → ℂ),
        (∀ i, t.Y i = (x i).re + G i + E i) →
        (∀ i, ∃ z : ℤ, G i = 2 ^ Q L * (z : ℂ)) →
        fro E / fro t.Y ≤ 1 / L ^ b →
        ∀ c : ℝ, Certified t.sites x c (degree.eval L) (logMass.eval L)
          (logMagnitude.eval (K L)) →
        t.value - C * L ^ 2 ≤ c

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth
section

/-!
# Perimeter and Gaussian width; the test geometry

Fix a horizontal projection. Every vertical line across the range
meets a unique lower side, using half-open horizontal intervals.
We construct these sides by a sweep in slope, and thus also get
finiteness. This yields the perimeter formula by averaging over
projection directions.

We then collect facts on the shapes for the geometric amplifier,
including the stencil cover check.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

open scoped RealInnerProductSpace

namespace Sweep

def X (g : Plane) : Plane →ₗ[ℝ] ℝ := (innerSL ℝ g).toLinearMap

lemma X_eq (g x : Plane) : X g x = ⟪x, g⟫ := real_inner_comm x g

def Y (g : Plane) (m : ℝ) : Plane →ₗ[ℝ] ℝ :=
  X (Cap.orth g) - m • X g

lemma Y_eq (g : Plane) (m : ℝ) (x : Plane) :
    Y g m x = X (Cap.orth g) x - m * X g x := rfl

variable {g : Plane} {m : ℝ}

lemma coord_ext (hg : g ≠ 0) {x y : Plane}
    (h : X g x = X g y) (h' : Y g m x = Y g m y) : x = y := by
  rw [Y_eq, Y_eq, h, sub_left_inj] at h'
  simp only [X_eq] at h h'
  exact ext_inner_right ℝ fun z => mul_right_cancel₀ (show ‖g‖^2 ≠ 0 by positivity)
    (by rw [Cap.projection, Cap.projection, h, h'])

lemma det_XY (g : Plane) (m : ℝ) (p q : Plane) :
    ‖g‖^2 * det p q = X g p * Y g m q - Y g m p * X g q := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [det, Real.inner_apply, Y_eq, X_eq, PiLp.inner_apply, Cap.orth, Fin.sum_univ_two]
  simp
  ring

variable {A : Set Plane} {a b : Plane}

/-- Description of lower side via minimizing the oblique coordinate. -/
structure Low (g : Plane) (m : ℝ) (A : Set Plane) (a b : Plane) : Prop where
  left : a ∈ A
  right : b ∈ A
  lt : X g a < X g b
  level : Y g m b = Y g m a
  minimal : ∀ z ∈ A, Y g m a ≤ Y g m z
  hull : ∀ z ∈ A, Y g m z = Y g m a → X g z ∈ Set.Icc (X g a) (X g b)

lemma side_iff (hg : g ≠ 0) (hl : X g a < X g b)
    (he : Y g m b = Y g m a) : Side A a b ↔ Low g m A a b := by
  have im (f : Plane →ₗ[ℝ] ℝ) : f '' segment ℝ a b = segment ℝ (f a) (f b) :=
    image_segment ℝ f.toAffineMap a b
  have ix (z : Plane) (hz : Y g m z = Y g m a) :
      z ∈ segment ℝ a b ↔ X g z ∈ Set.Icc (X g a) (X g b) := by
    rw [← segment_eq_Icc hl.le, ← im]
    refine ⟨Set.mem_image_of_mem _, ?_⟩
    rintro ⟨w, hw, h⟩
    suffices w = z by rwa [← this]
    apply coord_ext hg h (m := m)
    have := Set.mem_image_of_mem (Y g m) hw
    rwa [im, he, ← hz, segment_same, Set.mem_singleton_iff] at this
  have hm (z : Plane) :
      ‖g‖^2 * det (b-a) (z-a) =
        (X g b - X g a) * (Y g m z - Y g m a) := by
    simp [det_XY g m, map_sub, he]
  have p : 0 < ‖g‖^2 := by positivity
  have q := sub_pos.mpr hl
  have hs z : (0 ≤ det (b-a) (z-a)) ↔ Y g m a ≤ Y g m z := by
    rw [← mul_nonneg_iff_of_pos_left p, hm, mul_nonneg_iff_of_pos_left q, sub_nonneg]
  have heq z : det (b-a) (z-a) = 0 ↔ Y g m z = Y g m a := by
    rw [← mul_eq_zero_iff_left p.ne', hm, mul_eq_zero_iff_left q.ne', sub_eq_zero]
  simp only [Side, hs, heq]
  refine ⟨fun h => ⟨h.2.1, h.2.2.1, hl, he, fun z h' => (h.2.2.2 z h').1, ?_⟩, ?_⟩
  · exact fun z hz hy => (ix z hy).mp ((h.2.2.2 z hz).2 hy)
  · intro h
    exact ⟨ne_of_apply_ne _ hl.ne, h.left, h.right, fun z hz =>
      ⟨h.minimal z hz, fun hy => (ix z hy).mpr (h.hull z hz hy)⟩⟩

def slope (g a b : Plane) : ℝ :=
  (X (Cap.orth g) b - X (Cap.orth g) a) / (X g b - X g a)

lemma Y_le_left (hx : X g a < X g b) : Y g m a ≤ Y g m b ↔ m ≤ slope g a b := by
  rw [slope, le_div_iff₀ (sub_pos.mpr hx), Y_eq, Y_eq]
  constructor <;> intro h <;> linarith only [h]

lemma Y_le_right (hx : X g a < X g b) : Y g m b ≤ Y g m a ↔ slope g a b ≤ m := by
  rw [slope, div_le_iff₀ (sub_pos.mpr hx), Y_eq, Y_eq]
  constructor <;> intro h <;> linarith only [h]

lemma side_low (hg : g ≠ 0) (hx : X g a < X g b) :
    Side A a b ↔ Low g (slope g a b) A a b :=
  side_iff hg hx (le_antisymm ((Y_le_right hx).mpr le_rfl) ((Y_le_left hx).mpr le_rfl))

variable {u : ℝ} {c d : Plane}

lemma Low.same (hg : g ≠ 0) (h : Low g m A a b) (k : Low g m A c d) :
    a = c ∧ b = d := by
  have e := le_antisymm (h.minimal _ k.left) (k.minimal _ h.left)
  refine ⟨coord_ext hg ?_ e, coord_ext hg ?_ (h.level.trans (e.trans k.level.symm))⟩
  · exact le_antisymm (h.hull _ k.left e.symm).1 (k.hull _ h.left e).1
  · exact le_antisymm (k.hull _ h.right (h.level.trans e)).2
      (h.hull _ k.right (k.level.trans e.symm)).2

lemma Low.le {m' : ℝ} (h : Low g m A a b) (k : Low g m' A c d) (hx : X g a < X g d) :
    m ≤ m' :=
  le_trans ((Y_le_left hx).mp (h.minimal _ k.right))
    ((Y_le_right hx).mp (k.level.le.trans (k.minimal _ h.left)))

lemma unique_side (hg : g ≠ 0) (h : Side A a b) (k : Side A c d)
    (hx : u ∈ Set.Ico (X g a) (X g b)) (kx : u ∈ Set.Ico (X g c) (X g d)) :
    a = c ∧ b = d := by
  rw [side_low hg (hx.1.trans_lt hx.2)] at h
  rw [side_low hg (kx.1.trans_lt kx.2)] at k
  have e := le_antisymm (h.le k (hx.1.trans_lt kx.2)) (k.le h (kx.1.trans_lt hx.2))
  rw [e] at h
  exact Low.same hg h k

lemma Low.inHull (h : Low g m A a b) :
    Low g m (convexHull ℝ A) a b := by
  let y := Y g m a
  have hb : convexHull ℝ A ⊆ {z | y ≤ Y g m z ∧
      (Y g m z = y → X g z ∈ Set.Icc (X g a) (X g b))} := by
    refine convexHull_min (fun z hz => ⟨h.minimal z hz, h.hull z hz⟩) ?_
    rw [convex_iff_forall_pos]
    rintro c ⟨hc, ic⟩ d ⟨hd, id⟩ r s hr hs e
    simp only [Set.mem_ofPred, map_add, map_smul]
    refine ⟨convex_Ici y hc hd hr.le hs.le e, fun he => convex_Icc _ _ (ic ?_) (id ?_)
      hr.le hs.le e⟩
    · refine le_antisymm (le_of_not_gt fun hh => ?_) hc
      have := add_lt_add_of_lt_of_le (smul_lt_smul_of_pos_left hh hr)
        (smul_le_smul_of_nonneg_left hd hs.le)
      rw [he, ← add_smul, e, one_smul] at this
      exact lt_irrefl _ this
    · refine le_antisymm (le_of_not_gt fun hh => ?_) hd
      have := add_lt_add_of_le_of_lt (smul_le_smul_of_nonneg_left hc hr.le)
        (smul_lt_smul_of_pos_left hh hs)
      rw [he, ← add_smul, e, one_smul] at this
      exact lt_irrefl _ this
  exact ⟨subset_convexHull _ _ h.left, subset_convexHull _ _ h.right, h.lt, h.level,
    fun _ hz => (hb hz).1, fun _ hz => (hb hz).2⟩

lemma get_slope {L R : Finset Plane} (hl : L.Nonempty) (hr : R.Nonempty)
    (hlr : ∀ a ∈ L, ∀ b ∈ R, X g a < X g b) :
    ∃ m y : ℝ, (∃ a ∈ L, Y g m a = y) ∧ (∃ b ∈ R, Y g m b = y) ∧
      ∀ z ∈ L ∪ R, y ≤ Y g m z := by
  -- First slope at which some right point gets under all left points
  let beneath b := L.sup' hl (fun a => slope g a b)
  obtain ⟨b, hb, hb'⟩ := R.exists_min_image beneath hr
  let m := beneath b
  have under (a) (ha : a ∈ L) : Y g m b ≤ Y g m a :=
    (Y_le_right (hlr a ha b hb)).mpr (L.le_sup' (fun a => slope g a b) ha)
  have chooseLeft z (hz : z ∈ R) : ∃ a ∈ L, Y g m a ≤ Y g m z := by
    have : m ≤ L.sup' hl (fun a => slope g a z) := hb' z hz
    obtain ⟨a, ha, h⟩ := (Finset.le_sup'_iff _).mp this
    exact ⟨a, ha, (Y_le_left (hlr a ha z hz)).mpr h⟩
  obtain ⟨a, ha, h⟩ := chooseLeft b hb
  refine ⟨m, Y g m b, ⟨a, ha, le_antisymm h (under a ha)⟩, ⟨b, hb, rfl⟩, ?_⟩
  rintro z hz
  rcases Finset.mem_union.mp hz with h | h
  · exact under z h
  · obtain ⟨w, hw, e⟩ := chooseLeft z h
    exact (under w hw).trans e

open Cap
variable {s : Finset Plane}
abbrev H (s : Finset Plane) := convexHull ℝ (s : Set Plane)

lemma xmax (hs : s.Nonempty) (g : Plane) : ∃ a ∈ s, X g a = support s g := by
  simpa [support, hs, X_eq, eq_comm] using Finset.exists_mem_eq_sup' hs (fun a => ⟪a, g⟫)

lemma supports_nonneg (s : Finset Plane) (g : Plane) : -support s (-g) ≤ support s g := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [support]
  have := le_support hx (-g)
  rw [inner_neg_right] at this
  exact (neg_le.mp this).trans (le_support hx g)

lemma H_le {z : Plane} (hz : z ∈ H s) (g : Plane) : X g z ≤ support s g := by
  apply show H s ⊆ X g ⁻¹' Set.Iic (support s g) from ?_
  · exact hz
  · refine convexHull_min (fun x hx => ?_) ((convex_Iic _).linear_preimage _)
    simpa [X_eq] using le_support hx g

lemma H_ge {z : Plane} (hz : z ∈ H s) (g : Plane) : -support s (-g) ≤ X g z := by
  rw [neg_le]
  simpa [X_eq] using H_le hz (-g)

lemma exists_side (hu : u ∈ Set.Ico (-support s (-g)) (support s g)) :
    ∃ a ∈ s, ∃ b ∈ s, Side (H s) a b ∧ u ∈ Set.Ico (X g a) (X g b) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [support] at hu
  let L := s.filter fun a => X g a ≤ u
  let R := s.filter fun a => u < X g a
  have hl : L.Nonempty := by
    obtain ⟨x, hx, e⟩ := xmax hs (-g)
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, by simpa [← e, X_eq] using hu.1⟩⟩
  have hr : R.Nonempty := by
    obtain ⟨x, hx, e⟩ := xmax hs g
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, e.symm ▸ hu.2⟩⟩
  obtain ⟨m, y, ⟨c, hc, ec⟩, ⟨d, hd, ed⟩, h⟩ := get_slope (g := g) hl hr
    (fun _ hc _ hd => lt_of_le_of_lt (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2)
  let F := s.filter fun a => Y g m a = y
  have hc' : c ∈ F := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, ec⟩
  have hd' : d ∈ F := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, ed⟩
  obtain ⟨a, ha, ha'⟩ := F.exists_min_image (X g) ⟨_, hc'⟩
  obtain ⟨b, hb, hb'⟩ := F.exists_max_image (X g) ⟨_, hc'⟩
  obtain ⟨ha, ea⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, eb⟩ := Finset.mem_filter.mp hb
  have la := (ha' _ hc').trans (Finset.mem_filter.mp hc).2
  have lb : u < X g b := lt_of_lt_of_le (Finset.mem_filter.mp hd).2 (hb' _ hd')
  have low : Low g m (s : Set Plane) a b := by
    refine ⟨ha, hb, la.trans_lt lb, eb.trans ea.symm, ?_, ?_⟩
    · intro z hz
      refine ea.le.trans (h z ?_)
      simpa [L, R, (show z ∈ s from hz)] using le_or_gt (X g z) u
    · intro z hz e
      have hz' : z ∈ F := Finset.mem_filter.mpr ⟨hz, e.trans ea⟩
      exact ⟨ha' z hz', hb' z hz'⟩
  have hg : g ≠ 0 := by
    intro eg
    simpa [X_eq, eg] using low.lt
  exact ⟨a, ha, b, hb, (side_iff hg low.lt low.level).mpr low.inHull, la, lb⟩

abbrev sides (s : Finset Plane) := {e : Plane × Plane | Side (H s) e.1 e.2}

lemma finite (s : Finset Plane) : (sides s).Finite := by
  refine (s.finite_toSet.prod s.finite_toSet).subset ?_
  rintro ⟨a, b⟩ (h : Side (H s) a b)
  let g := b - a
  have hg : g ≠ 0 := sub_ne_zero.mpr h.1.symm
  have hx : X g a < X g b := by
    rw [← sub_pos, ← map_sub, X_eq]
    change 0 < ⟪g, g⟫
    rw [real_inner_self_eq_norm_sq]
    positivity
  obtain ⟨c, hc, d, hd, k, e⟩ :=
    exists_side ⟨H_ge h.2.1 _, hx.trans_le (H_le h.2.2.1 _)⟩
  obtain ⟨rfl, rfl⟩ := unique_side hg h k ⟨le_rfl, hx⟩ e
  exact ⟨hc, hd⟩

open MeasureTheory

lemma sweep (s : Finset Plane) [Fintype (sides s)] (g : Plane) :
    support s g + support s (-g) =
      ∑ e : sides s, max ⟪e.val.2 - e.val.1, g⟫ 0 := by
  have heq : Set.Ico (-support s (-g)) (support s g) =
      ⋃ e : sides s, Set.Ico (X g e.val.1) (X g e.val.2) := by
    ext t
    rw [Set.mem_iUnion]
    constructor
    · intro ht
      obtain ⟨a, _, b, _, h, hx⟩ := exists_side ht
      exact ⟨⟨⟨a, b⟩, h⟩, hx⟩
    · rintro ⟨⟨e, h⟩, hx⟩
      exact ⟨(H_ge h.2.1 _).trans hx.1, hx.2.trans_le (H_le h.2.2.1 _)⟩
  have hm := congrArg volume.real heq
  rw [Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr (supports_nonneg s g)),
    measureReal_iUnion_fintype _ (fun _ => measurableSet_Ico) (fun _ => by simp)] at hm
  · simpa only [Real.volume_real_Ico, sub_neg_eq_add, X_eq, inner_sub_left] using hm
  · rintro ⟨e, h⟩ ⟨f, k⟩ ne
    apply Set.disjoint_left.mpr
    intro t he hf
    have hg : g ≠ 0 := by
      intro eg
      simp [X_eq, eg] at he
    obtain ⟨l, r⟩ := unique_side hg h k he hf
    exact ne (Subtype.ext (Prod.ext l r))

lemma sweep' (s : Finset Plane) [Fintype (sides s)] (g : Plane) :
    support s g + support s (-g) =
      (∑ e : sides s, |⟪e.val.2 - e.val.1, g⟫|) / 2 := by
  have e := congrArg₂ (· + ·) (sweep s g) (sweep s (-g))
  have add (x : ℝ) : max x 0 + max (-x) 0 = |x| := by grind [abs_eq_max_neg]
  simp only [neg_neg, ← Finset.sum_add_distrib, inner_neg_right, add] at e
  linarith

open ProbabilityTheory Filter

lemma formula (s : Finset Plane) : Δ s = width s := by
  -- Pairing and Gaussian normalization, as in Flat.Geometry width_triangle
  let := (finite s).fintype
  have hμ : MeasurePreserving (fun g => -g) μ μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) μ :=
    (hμ.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂μ) = ∫ g, support s g ∂μ := by
    rw [← integral_map hμ.measurable.aemeasurable (f := support s)
      (by rwa [hμ.map_eq]), hμ.map_eq]
  have hi' := integral_congr_ae (μ := μ) (.of_forall (sweep' s))
  rw [integral_add (integrable s) hn, hm, integral_div,
    integral_finsetSum _ (fun _ _ => (integ _).abs)] at hi'
  have hi'' := congrArg (√(2 * Real.pi) * ·) hi'
  simp only [← mul_div_assoc, Finset.mul_sum, abs_projection] at hi''
  rw [← Finset.mul_sum] at hi''
  rw [width_eq]
  change (∑ᶠ e : sides s, dist e.val.1 e.val.2) / _ = _
  simp only [finsum_eq_sum_of_fintype, dist_eq_norm_sub']
  linarith

end Sweep

open Cap
open MeasureTheory
open scoped Pointwise

section Width

variable {S T : Finset Plane}

lemma width_empty : width ∅ = 0 := by simp [width]

lemma width_singleton (p : Plane) : width {p} = 0 := by
  simpa using Cap.width_pair p p

lemma width_mono (hn : S.Nonempty) (h : S ⊆ T) : width S ≤ width T := by
  rw [width_eq, width_eq]
  apply mul_le_mul_of_nonneg_left (integral_mono (integrable S) (integrable T) _) (by positivity)
  intro g
  rw [support, dite_eq_left hn]
  exact Finset.sup'_le _ _ fun x hx => le_support (h hx) _

lemma width_nonneg (S : Finset Plane) : 0 ≤ width S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact width_empty.ge
  · simpa [width_singleton] using
      width_mono (Finset.singleton_nonempty x) (Finset.singleton_subset_iff.mpr hx)

lemma width_add (hS : S.Nonempty) (hT : T.Nonempty) :
    width (S + T) = width S + width T := by
  rw [width_eq, width_eq, width_eq, ← mul_add, ← integral_add (integrable S) (integrable T)]
  congr 1
  refine integral_congr_ae (.of_forall fun g => le_antisymm ?_ ?_)
  · rw [support, dite_eq_left (hS.add hT)]
    refine Finset.sup'_le _ _ fun z hz => ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_left]
    exact add_le_add (le_support hx g) (le_support hy g)
  · obtain ⟨x, hx, e⟩ := Sweep.xmax hS g
    obtain ⟨y, hy, f⟩ := Sweep.xmax hT g
    dsimp only
    rw [← e, ← f, ← map_add, Sweep.X_eq]
    exact le_support (Finset.add_mem_add hx hy) _

lemma width_translate (S : Finset Plane) (p : Plane) :
    width ({p} + S) = width S := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  rw [width_add (Finset.singleton_nonempty p) h, width_singleton, zero_add]

end Width

namespace Test

variable (t : Test)

def a := plus - u t.η
def b := minus - u t.η
def c := t.b - t.a
def d := t.a + t.a + t.b
def e := t.a + t.b + t.b

lemma norm_c : ‖t.c‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  norm_num [EuclideanSpace.norm_sq_eq, c, a, b, plus, minus, u, Fin.sum_univ_two]

lemma norm_a : ‖t.a‖ = √(1/4 + t.η^2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  norm_num [EuclideanSpace.norm_sq_eq, a, plus, u, Fin.sum_univ_two]

lemma norm_b : ‖t.b‖ = √(1/4 + t.η^2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  norm_num [EuclideanSpace.norm_sq_eq, b, minus, u, Fin.sum_univ_two]

lemma v_eq : v t.η = u t.η - t.d := by
  ext i
  fin_cases i <;> simp [v, u, d, a, b, plus, minus] <;> ring

lemma w_eq : w t.η = u t.η - t.e := by
  ext i
  fin_cases i <;> simp [w, u, e, a, b, plus, minus] <;> ring

def queryCost : ℝ :=
  width {u t.η, plus, minus} + width (triangle t.η)

lemma first_width :
    width {u t.η, plus, minus} = (‖t.a‖ + 1 + ‖t.b‖) / 2 := by
  rw [width_triangle, perim3]
  have hc : minus - plus = t.c := by simp [c, a, b]
  rw [dist_eq_norm_sub', dist_eq_norm_sub', dist_eq_norm, hc, norm_c]
  rfl

lemma second_width :
    width (triangle t.η) = (‖t.d‖ + 1 + ‖t.e‖) / 2 := by
  have hc : t.e - t.d = t.c := by unfold e d c; abel
  simp only [triangle, width_triangle, perim3, t.v_eq, t.w_eq]
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm_sub']
  simp [hc, norm_c]

lemma value_eq : t.value = bits t.Pass + t.queryCost * bits t.Sym := by
  rw [value, Sweep.formula, queryCost, t.first_width, t.norm_a, t.norm_b, bits_prod]
  ring

lemma value_nonneg : 0 ≤ t.value := by
  rw [value_eq, queryCost]
  exact add_nonneg (bits_nonneg _) (mul_nonneg
    (add_nonneg (width_nonneg _) (width_nonneg _)) (bits_nonneg _))

/-- Auxiliary label clone shape S. -/
def shape : Finset Plane :=
  {3 • (t.a + t.b)} +
    ({0, -t.a, -t.b} + {0, -t.d, -t.e} + {0, t.a} + {0, t.b})

lemma shape_nonempty : t.shape.Nonempty := by simp [shape]

lemma shape_width : width t.shape = t.queryCost + (‖t.a‖ + ‖t.b‖) := by
  have hab : t.b - t.a = t.c := rfl
  have hed : t.e - t.d = t.c := by unfold e d c; abel
  rw [shape, width_translate, width_add, width_add, width_add, width_pair, width_pair,
    width_triangle, width_triangle, queryCost, t.first_width, t.second_width]
  · simp only [perim3, dist_eq_norm, neg_sub_neg]
    simp [hab, hed, norm_c, add_assoc]
  all_goals simp

/-- Axes: 0 and five more. -/
abbrev Axis := Fin 6

def step : Axis → Plane :=
  ![t.c, t.c, t.a + t.a, t.b + t.b, t.d, t.e]

lemma sum_step_norm : (∑ i, ‖t.step i‖) = width t.shape + t.queryCost := by
  rw [t.shape_width, queryCost, t.first_width, t.second_width]
  simp [step, Fin.sum_univ_succ, ← two_smul ℝ, norm_smul, norm_c]
  ring

namespace Stencil

-- Finite check in coordinates
abbrev Vec := ℤ × ℤ
def A : Vec := (1, 0)
def B : Vec := (0, 1)
def C := B - A
def D := A + A + B
def E := A + B + B

def pool : List Vec := do
  let x ← [0, -A, -B]
  let y ← [0, -D, -E]
  let z ← [0, A]
  let w ← [0, B]
  return 3 • (A + B) + (x + y + z + w)

def bit (b : Bool) (x : Vec) := if b then x else 0

lemma coverPool : ∀ i j k l m : Bool,
    let p := A + (bit i C + bit j (A+A) + bit k (B+B) + bit l D + bit m E)
    (A + p ∈ pool ∧ B + p ∈ pool) ∨ p ∈ pool ∨ p - D ∈ pool ∨ p - E ∈ pool := by
  intro i j k l m
  dsimp only
  cases i <;> cases j <;> cases k <;> cases l <;> cases m
  · exact Or.inl ⟨List.mem_iff_get.mpr ⟨⟨32, by decide⟩, rfl⟩, List.mem_iff_get.mpr ⟨⟨20, by decide⟩, rfl⟩⟩
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨6, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨10, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨2, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨4, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨13, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨0, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨13, by decide⟩, rfl⟩)))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨34, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨26, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨34, by decide⟩, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨26, by decide⟩, rfl⟩)))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨11, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨3, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨11, by decide⟩, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨3, by decide⟩, rfl⟩)))
  · exact Or.inl ⟨List.mem_iff_get.mpr ⟨⟨20, by decide⟩, rfl⟩, List.mem_iff_get.mpr ⟨⟨16, by decide⟩, rfl⟩⟩
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨5, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨6, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨1, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨17, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (List.mem_iff_get.mpr ⟨⟨17, by decide⟩, rfl⟩)))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨13, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (List.mem_iff_get.mpr ⟨⟨13, by decide⟩, rfl⟩)))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨8, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨0, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨26, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨0, by decide⟩, rfl⟩)))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨7, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (List.mem_iff_get.mpr ⟨⟨7, by decide⟩, rfl⟩)))
  · exact Or.inr (Or.inl (List.mem_iff_get.mpr ⟨⟨3, by decide⟩, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (List.mem_iff_get.mpr ⟨⟨3, by decide⟩, rfl⟩)))


def send : Vec →+ Plane where
  toFun v := v.1 • t.a + v.2 • t.b
  map_zero' := by simp
  map_add' v w := by simp [add_smul]; abel

lemma A_eq : send t A = t.a := by simp [A, send]
lemma B_eq : send t B = t.b := by simp [B, send]
lemma C_eq : send t C = t.c := by simp [C, c, A_eq, B_eq]
lemma D_eq : send t D = t.d := by simp [D, d, A_eq, B_eq]
lemma E_eq : send t E = t.e := by simp [E, e, A_eq, B_eq]
lemma bit_eq (b : Bool) (v : Vec) : send t (bit b v) = if b then send t v else 0 := by
  cases b <;> simp [bit]

lemma mem_shape {p : Vec} (h : p ∈ pool) : send t p ∈ t.shape := by
  simp only [pool, List.bind_eq_flatMap, List.mem_flatMap,
    show ∀ x : Vec, (pure x : List Vec) = [x] from fun _ => rfl,
    List.mem_singleton] at h
  obtain ⟨x, hx, y, hy, z, hz, w, hw, rfl⟩ := h
  rw [map_add, map_nsmul, map_add, A_eq, B_eq, map_add, map_add, map_add]
  apply Finset.add_mem_add (Finset.mem_singleton_self _)
  refine Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add ?_ ?_) ?_) ?_
  · simp at hx; rcases hx with rfl | rfl | rfl <;> simp [A_eq, B_eq]
  · simp at hy; rcases hy with rfl | rfl | rfl <;> simp [D_eq, E_eq]
  · simp at hz; rcases hz with rfl | rfl <;> simp [A_eq]
  · simp at hw; rcases hw with rfl | rfl <;> simp [B_eq]

end Stencil

open Stencil in
/-- Geometric fact for the stencil protocol. Corner shift sum omitting
axis 0. Label can be read at both output sites, or at one of the three
input sites. -/
lemma stencil (J : Finset Axis) (hJ : 0 ∉ J) :
    let p := t.a + ∑ i ∈ J, t.step i
    (t.a + p ∈ t.shape ∧ t.b + p ∈ t.shape) ∨
      p ∈ t.shape ∨ p - t.d ∈ t.shape ∨ p - t.e ∈ t.shape := by
  let h (i : Axis) := decide (i ∈ J)
  let z := A + (bit (h 1) C + bit (h 2) (A+A) + bit (h 3) (B+B) + bit (h 4) D + bit (h 5) E)
  have ez : t.a + ∑ i ∈ J, t.step i = send t z := by
    rw [show (∑ i ∈ J, t.step i) = ∑ i, if i ∈ J then t.step i else 0 by simp]
    rw [Fin.sum_univ_succ]
    simp [z, h, bit_eq, A_eq, B_eq, C_eq, D_eq, E_eq, step, Fin.sum_univ_succ, hJ, add_assoc]
  dsimp only
  rw [ez, ← A_eq, ← B_eq, ← D_eq, ← E_eq, ← map_add, ← map_add, ← map_sub, ← map_sub]
  rcases coverPool (h 1) (h 2) (h 3) (h 4) (h 5) with hh | hh | hh | hh
  · exact .inl ⟨mem_shape _ hh.1, mem_shape _ hh.2⟩
  · exact .inr (.inl (mem_shape _ hh))
  · exact .inr (.inr (.inl (mem_shape _ hh)))
  · exact .inr (.inr (.inr (mem_shape _ hh)))

/-- A fixed finite site set containing test layout support,
with a coarse width bound. -/
def cloud : Finset Plane :=
  {u t.η, plus, minus} + {0, -t.d, -t.e}

lemma cloud_width : width t.cloud ≤ 20 := by
  have ha : ‖t.a‖ ≤ 2 := by
    rw [t.norm_a]
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith [t.pos, t.small]
  have hb : ‖t.b‖ ≤ 2 := by rwa [t.norm_b, ← t.norm_a]
  have hd : ‖t.d‖ ≤ 6 := (norm_add_le _ _).trans (by linarith [norm_add_le t.a t.a])
  have he : ‖t.e‖ ≤ 6 := (norm_add_le _ _).trans (by linarith [norm_add_le t.a t.b])
  have hc : t.e - t.d = t.c := by unfold e d c; abel
  rw [cloud, width_add (by simp) (by simp), t.first_width, width_triangle]
  simp only [perim3, dist_eq_norm, neg_sub_neg, hc]
  simp [norm_c]
  linarith

lemma supp_cloud : t.sites.supp ⊆ t.cloud := by
  let L : Finset Plane := {u t.η, plus, minus}
  have incl {s : Plane} (hs : s ∈ L) : s ∈ t.cloud :=
    Finset.mem_add.mpr ⟨_, hs, 0, by simp, add_zero _⟩
  rintro s ⟨x, y, h⟩
  change s ∈ t.cloud
  by_contra hs
  apply h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> intro e <;> exfalso <;> subst s <;> apply hs
  · exact incl (by simp [L])
  · exact incl (by simp [L])
  · exact incl (by simp [L])
  · exact incl (by simp [L])
  · exact incl (by simp [L])
  · rw [t.v_eq, sub_eq_add_neg]
    exact Finset.add_mem_add (by simp) (by simp)
  · rw [t.w_eq, sub_eq_add_neg]
    exact Finset.add_mem_add (by simp) (by simp)

end Test

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Modular
section

/-!
# Form of the modular price inequality, prop:T-modular of Paper 7
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

variable {X : Type} [Fintype X]

def loss (p : ℝ) := -p * Real.logb 2 p

structure Modular (L : Layout Plane X) (S : Finset Plane) (Y : X → ℂ) (w : ℝ) : Prop where
  inequality (Z E G : X → ℂ) (b q : ℕ) (hq : 1 ≤ q)
    (hsum : Y = Z + E + G)
    (hz : ∀ i, ∃ m : ℤ, Z i = (m : ℂ) / 2 ^ b)
    (hg : ∀ i, ∃ m : ℤ, G i = 2 ^ q * (m : ℂ)) :
    let α := Real.logb 2 (1 + 3 * (fro E / fro Y))
    let β := (b : ℝ) / (q + b)
    let θ := 1 - α - β
    0 < θ → Z ≠ 0 ∧
    ∀ z e g : ℝ, FTP L Z z → FTP L E e → FTP L G g →
      θ * (w - z) ≤ α * max 0 (e - w) + β * max 0 (g - w) +
        Δ S * (loss θ + loss α + loss β)
  mod_two (Z : X → ℂ) (hz : ∀ i, ∃ m : ℤ, Y i - Z i = 2 * (m : ℂ))
    (c : ℝ) (hc : FTP L Z c) : w ≤ c

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Profiles
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

open Filter

/-- Price bound at one profile. -/
def Cost (v : Profile) {X : Type} (L : Layout Plane X) (t : X → ℂ) (c : ℝ) : Prop :=
  v.ρ L t ≤ 2 ^ c

variable {X Y : Type} {v : Profile} {c d : ℝ} {L : Layout Plane X} {M : Layout Plane Y}
variable {t t' : X → ℂ} {u : Y → ℂ}

lemma flatTest_iff : FTP L t c ↔ ∀ v : Profile, v.Tight → Cost v L t c :=
  Profile.ftp_iff

namespace Cost

lemma mono (h : Cost v L t c) (le : c ≤ d) : Cost v L t d :=
  le_trans h (Real.rpow_le_rpow_of_exponent_le (by norm_num) le)

lemma congr (h : Cost v L t c) (e : ∀ x, t x = t' x) : Cost v L t' c :=
  (funext e : t = t') ▸ h

lemma of_forall (h : ∀ ε : ℝ, 0 < ε → Cost v L t (c + ε)) : Cost v L t c := by
  have e : Continuous (fun ε => (2 : ℝ) ^ (c + ε)) :=
    continuous_const.rpow (continuous_const.add continuous_id) (fun _ => .inl (by norm_num))
  unfold Cost
  simpa using ge_of_tendsto (e.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    (eventually_mem_nhdsWithin.mono fun _ => h _)

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

lemma zero (v : Profile) (L : Layout Plane X) (c : ℝ) : Cost v L 0 c := by
  unfold Cost
  rw [v.zero]
  positivity

lemma pure (hp : L.Pure t) : Cost v L t 0 := by simpa [Cost] using v.le_one hp

lemma log_le (ht : t ≠ 0) : Cost v L t c ↔ v.log L t ≤ c := by
  rw [Cost, ← v.rpow_log L ht, Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)]

lemma smul (h : Cost v L t c) (z : ℂ) : Cost v L (z • t) c := (v.smul_le L t z).trans h

lemma res (h : Cost v L t c) (hr : L.Res t M u) : Cost v M u c :=
  (v.mono hr).trans h

lemma mul_pure (h : Cost v L t c) (hp : L.Pure t') : Cost v L (fun x => t x * t' x) c :=
  h.res (Layout.res_mul _ hp)

lemma pull (h : Cost v L t c) {f : Y → X} (hf : M.Local L f) :
    Cost v M (fun y => t (f y)) c := h.res (Layout.res_pull _ hf)

lemma tmul' (h : Cost v L t c) (k : Cost v M u d) :
    Cost v (L.prod M) (tmul t u) (c + d) := by
  rw [Cost, v.mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul h k (v.nonneg ..) (by positivity)

lemma mul (h : Cost v L t c) (k : Cost v L t' d) :
    Cost v L (fun x => t x * t' x) (c + d) :=
  (h.tmul' k).pull (L.local_id.prod L.local_id)

lemma contract {Z : Type} [Fintype Z] [Nonempty Z] {N : Layout Plane Z} {t : X × Z → ℂ}
    (h : Cost v (L.prod N) t c) : Cost v L (fun x => ∑ z, t (x,z)) c :=
  h.res (Layout.res_contract ..)

lemma act {Z : Type} [Fintype Z] [Nonempty Z] {N : Layout Plane Z}
    {t : Z → ℂ} {k : Z × X → ℂ}
    (h : Cost v N t c) (hk : Cost v (N.prod L) k d) :
    Cost v L (fun x => ∑ z, t z * k (z,x)) (c+d) :=
  ((h.pull (L.local_snd N)).mul (hk.pull ((L.local_snd N).prod (L.local_fst N)))).contract

lemma pow (h : Cost v L t c) (n : ℕ) : Cost v (L.pow n) (tpow t n) (c * n) := by
  rw [Cost, v.pow, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  exact pow_le_pow_left₀ (v.nonneg ..) h _

lemma of_pow {n : ℕ} (hn : 0 < n)
    (h : Cost v (L.pow n) (tpow t n) (c * n)) : Cost v L t c := by
  rw [Cost, v.pow, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)] at h
  exact le_of_pow_le_pow_left₀ hn.ne' (by positivity) h

variable {I : Type} [Fintype I]

lemma pi {Z : I → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    {N : ∀ i, Layout Plane (Z i)} {a} {p : I → ℝ}
    (h : ∀ i, Cost v (N i) (a i) (p i)) :
    Cost v (Layout.pi N) (tpi a) (∑ i, p i) := by
  rw [Cost, v.prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg ..) (fun i _ => h i)

variable {S : Finset Plane}

lemma sum {a : I → X → ℂ} (hS : L.supp ⊆ S) (h : ∀ i, Cost v L (a i) c) :
    Cost v L (∑ i, a i) (c + v.overhead S * bits I) := v.bound_sum hS h

lemma add (h : Cost v L t c) (k : Cost v L t' c) (hS : L.supp ⊆ S) :
    Cost v L (t+t') (c + v.overhead S) := v.bound_add hS h k

lemma any (hS : L.supp ⊆ S) (t : X → ℂ) :
    Cost v L t (v.overhead S * bits X) := v.bound_any hS t

lemma share (S : Finset Plane) (A : Type) [Finite A] [Nonempty A] :
    Cost v (broadcast S A) (shared S A ℂ) (v.overhead S * bits A) := (v.sh_eq_exp S A).le

lemma payback (S : Finset Plane) (A : Type) [Finite A] [Nonempty A] :
    Cost v (L.prod (broadcast S A)) (tmul t (shared S A ℂ)) (c + v.overhead S * bits A) ↔
      Cost v L t c := by
  change Cost v (L.prod (sh S A)) .. ↔ _
  rw [Cost, v.mul, v.sh_eq_exp, Real.rpow_add (by norm_num : (0:ℝ)<2),
    mul_le_mul_iff_left₀ (by positivity)]
  rfl

lemma wire' (hv : v.Tight) (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
    Cost v (Layout.wire a b A) (wire A ℂ) (dist a b * bits A) := by
  rw [Cost, v.wire_eq, hv]

lemma move (hv : v.Tight) {a : Plane} (b : Plane)
    {t : X × Y → ℂ} (h : Cost v (L.prod (Layout.atom a Y)) t c) :
    Cost v (L.prod (Layout.atom b Y)) t (c + dist a b * bits Y) := by
  let := Fintype.ofFinite Y
  let A := Layout.atom a Y
  let B := Layout.atom b Y
  have h1 : ((L.prod B).prod A).Local (L.prod A) (fun p => (p.1.1, p.2)) :=
    fun _ _ _ r => ⟨r.1.1, r.2⟩
  have h2 : ((L.prod B).prod A).Local (Layout.wire a b Y) (fun p => (p.2,p.1.2)) :=
    fun _ _ _ r => ⟨r.2,r.1.2⟩
  refine (((h.pull h1).mul ((wire' hv a b Y).pull h2)).contract).congr ?_
  simp [wire]

lemma weighted [Nonempty I] (hS : L.supp ⊆ S) (hp : 0 < v.overhead S)
    (a : I → X → ℂ) (p : I → ℝ) (h : ∀ i, Cost v L (a i) (p i)) :
    Cost v L (∑ i, a i)
      (v.overhead S * Real.logb 2 (∑ i, (2:ℝ) ^ (p i / v.overhead S))) := by
  unfold Cost
  rw [mul_comm (v.overhead S), Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  rw [← Real.rpow_le_rpow_iff (v.nonneg ..) (by positivity) (inv_pos.mpr hp),
    Real.rpow_rpow_inv (by positivity) hp.ne']
  refine (v.sum_le hS a hp).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [div_eq_mul_inv, Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  exact Real.rpow_le_rpow (v.nonneg ..) (h i) (by positivity)

lemma weighted_bound [Nonempty I] (hp : 0 < d)
    (p : I → ℝ) (h : ∀ i, p i ≤ c) :
    d * Real.logb 2 (∑ i, (2:ℝ) ^ (p i / d)) ≤ c + d * bits I := by
  rw [mul_comm d, ← le_div_iff₀ hp, Real.logb_le_iff_le_rpow (by norm_num) (by positivity), add_div, mul_div_cancel_left₀ _ hp.ne', Real.rpow_add (by norm_num : (0:ℝ)<2),

      rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (h i) hp.le))

lemma closed (hv : v.Good) (L : Layout Plane X) (c : ℝ) : IsClosed {t | Cost v L t c} := by
  apply isClosed_of_closure_subset
  intro t ht
  refine of_forall (fun ε he => ?_)
  obtain ⟨n, hn, span⟩ := ((eventually_gt_atTop 0).and (Profile.eventually_span L he)).exists
  apply of_pow hn
  let cheap := {w | Cost v L w c}
  let A := (fun w => tpow w n) '' cheap
  apply span _ hv c A
  · rintro _ ⟨_, _, rfl⟩
    exact isSymmetric_tpow _ _
  · rintro _ ⟨_, hw, rfl⟩
    exact pow hw n
  let D := Submodule.span ℂ A
  have cont : Continuous (fun w : X → ℂ => tpow w n) := by
    refine continuous_pi (fun x => ?_)
    simp only [tpow_apply]
    fun_prop
  refine closure_minimal ?_
    (D.closed_of_finiteDimensional.preimage cont) ht
  exact fun w hw => Submodule.subset_span ⟨w,hw,rfl⟩

lemma comap (e : Y ≃ X) :
    Cost v (L.comap e) (t ∘ e) c ↔ Cost v L t c := by
  rw [Cost, Cost, v.equiv e (L.local_comap e) (T := t) (U := t ∘ e) (fun _ => rfl)]

lemma single (h : L.supp.Subsingleton) (t : X → ℂ) : Cost v L t 0 := by
  obtain ⟨a, ha⟩ : ∃ a, L.supp ⊆ {a} := by
    rcases L.supp.eq_empty_or_nonempty with e|⟨x,hx⟩
    · exact ⟨0, by simp [e]⟩
    · exact ⟨x, fun _ hy => h hy hx⟩
  apply pure
  refine Layout.At.pure (s := a) (fun x y r => congrArg t <| L.separate fun b => ?_)
  by_cases hb : b ∈ L.supp
  · have e : b = a := ha hb
    exact e.symm ▸ r
  exact L.rel_of_notMem hb x y

end Cost

/-! ### Plane symmetries -/

def relocate (f : Plane → Plane) (v : Profile) : Profile where
  ρ L := v.ρ (L.map f)
  nonneg _ _ := v.nonneg _ _
  zero _ := v.zero _
  mono h := v.mono (h.map f)
  prod _ _ := by rw [Layout.map_pi, v.prod]
  weak S := by
    obtain ⟨c, hc, h⟩ := v.weak (S.image f)
    refine ⟨c, hc, fun L hL => h _ ?_⟩
    rw [Layout.supp_map, Finset.coe_image]
    exact Set.image_mono hL

lemma relocate_tight {f : Plane → Plane} (hf : Isometry f)
    (hv : v.Tight) : (relocate f v).Tight := by
  intro a b
  apply (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).injective
  have e := (relocate f v).wire_eq a b Bool
  rw [bits_bool,mul_one] at e
  dsimp only
  rw [← e]
  change v.ρ ((Layout.wire a b Bool).map f) _ = _
  rw [Layout.wire, Layout.map_prod, Layout.map_atom, Layout.map_atom]
  change v.ρ (Layout.wire _ _ _) _ = _
  rw [v.wire_eq, bits_bool, mul_one, hv, hf.dist_eq]

lemma flatTest_map (h : FTP L t c) {f : Plane → Plane} (hf : Isometry f) :
    FTP (L.map f) t c :=
  flatTest_iff.mpr fun _ hv => flatTest_iff.mp h _ (relocate_tight hf hv)

lemma flatTest_price [TPComplete] [BlockObstruction]
    [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ) (ht : t ≠ 0) :
    ∃ p, 0 ≤ p ∧ ∀ c, (FTP L t c ↔ p ≤ c) := by
  let A := {x | ∃ v : Profile, v.Tight ∧ x = v.log L t}
  obtain ⟨w, hw⟩ := Profile.exists_tight
  have mw : w.log L t ∈ A := ⟨_, hw, rfl⟩
  let S := L.finite_supp.toFinset
  have sub : L.supp ⊆ S := by simp [S]
  have bd : BddAbove A := by
    refine ⟨width S * bits X, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [← Cost.log_le ht, ← hu.overhead]
    exact Cost.any sub t
  refine ⟨sSup A, (w.log_nn L t).trans (le_csSup bd mw), fun c => ?_⟩
  simp_rw [flatTest_iff, Cost.log_le ht, csSup_le_iff bd ⟨_,mw⟩]
  exact ⟨by rintro h _ ⟨_, hv, rfl⟩; exact h _ hv,
    fun h _ hv => h _ ⟨_, hv, rfl⟩⟩

/-! ### Test upper bound -/

lemma endpoints : dist plus minus = 1 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  norm_num [plus, minus, Fin.sum_univ_two]

lemma Test.upper_tp (τ : Test) : TP τ.sites τ.Y τ.value := by
  let M := τ.sites.prod (Layout.atom (u τ.η) τ.Sym)
  have hl : M.Local (Layout.wire plus minus τ.Pass) (fun z => z.1.1) :=
    fun _ _ _ r => r.1.1
  have hk : M.Local (Layout.triple (u τ.η) plus minus τ.Sym) (fun z => (z.2,z.1.2.1)) :=
    fun _ _ _ r => ⟨r.2, r.1.2.1⟩
  have hp : M.At (u τ.η) (fun z => -z.2 + z.1.2.2.1) :=
    fun x y h => by dsimp only; rw [h.2 rfl, h.1.2.2.1 rfl]
  have hq : M.At (TensorCost.v τ.η) (fun z => z.1.2.2.2.1) :=
    fun _ _ r => r.1.2.2.2.1 rfl
  have hr : M.At (w τ.η) (fun z => z.1.2.2.2.2) :=
    fun _ _ r => r.1.2.2.2.2 rfl
  have g := (tp_wire _ _ _).pull hl
  rw [endpoints, one_mul] at g
  rw [τ.value_eq, Test.queryCost, Cap.width_triangle, triangle, Cap.width_triangle, add_mul]
  refine (g.mul (((tp_triple _ _ _ _).pull hk).mul (Cap.tp_zero_sum hp hq hr))).contract.congr ?_
  rintro ⟨⟨j,k⟩, ⟨x,y⟩, p,q,r⟩
  rw [Finset.sum_eq_single x]
  · simp [wire, triple, Test.Y, add_assoc, neg_add_eq_zero, ← ite_and]
    exact if_congr (by tauto) rfl rfl
  · intro z _ hz
    simp [triple, hz]
  · simp

lemma Test.upper (τ : Test) : FTP τ.sites τ.Y τ.value :=
  flatTest_iff.mpr fun _ hv => hv.good.tp τ.upper_tp

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Rotation
section

/-!
# Integer twirl

Variant of Tensor.Robust.Twirl. The group exponent M is fixed.
We still mask by a random character, but to keep the result integral
apply an integer-part projection to the mask. Use cyclotomic
interpolation: there is such a projection given by fixed weights on a
set of powers prime to M, so all terms are masks with the original
distribution.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

open Tensor.Robust
open scoped BigOperators

structure Spin (M : ℕ) where
  J : Type
  [fin : Fintype J]
  k : J → ℕ
  cop (j) : M.Coprime (k j)
  w : J → ℂ
  unit : ∑ j, w j = 1
  int {z : ℂ} : z ^ M = 1 → ∃ a : ℤ, ∑ j, w j * z^(k j) = (a : ℂ)

instance fieldsch19533p0 : OAI.schProjectionType (@Spin.fin) := @Spin.fin

namespace Spin

section

open Polynomial Lagrange

lemma exists_spin (M : ℕ) (h : 0 < M) : Nonempty (Spin M) := by
  have : NeZero M := ⟨h.ne'⟩
  let J := ↥(primitiveRoots M ℂ)
  obtain ⟨ζ, hz⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ M := ⟨_, Complex.isPrimitiveRoot_exp M h.ne'⟩
  have : Nonempty J := ⟨⟨_, (mem_primitiveRoots h).mpr hz⟩⟩
  let nodes : J → ℂ := Subtype.val
  have hin : Set.InjOn nodes ↑(Finset.univ (α := J)) := Subtype.val_injective.injOn
  have hn (j) : IsPrimitiveRoot (nodes j) M := (mem_primitiveRoots h).mp j.property
  choose k _ hk he using fun j => hz.isPrimitiveRoot_iff.mp (hn j)
  refine ⟨⟨J, k, fun j => (hk j).symm, fun j => eval 0 (Lagrange.basis Finset.univ nodes j),
    ?_, ?_⟩⟩
  · simpa [interpolate_apply, eval_finsetSum] using
      congrArg (eval 0) (interpolate_one hin Finset.univ_nonempty)
  intro z hz'
  obtain ⟨a, _, rfl⟩ := hz.eq_pow_of_pow_eq_one hz'
  let p := Polynomial.modByMonic (X^a) (cyclotomic M ℤ)
  let φ := Int.castRingHom ℂ
  have deg : degree (p.map φ) < (Finset.univ (α := J)).card := by
    rw [Finset.card_univ, Fintype.card_coe, hz.card_primitiveRoots,
      ← degree_cyclotomic M ℤ]
    exact degree_map_le.trans_lt (degree_modByMonic_lt _ (cyclotomic.monic ..))
  have eq : p.map φ = interpolate Finset.univ nodes (fun j => (ζ^a)^(k j)) := by
    refine eq_interpolate_of_eval_eq _ hin deg (fun j _ => ?_)
    have root : (cyclotomic M ℂ).eval (nodes j) = 0 := (hn j).isRoot_cyclotomic h
    have hs := congrArg (fun q => eval (nodes j) (map φ q))
      (modByMonic_add_div (X^a) (cyclotomic M ℤ))
    simp only [Polynomial.map_add, Polynomial.map_mul, map_cyclotomic, eval_add,
      eval_mul, root, zero_mul, add_zero, Polynomial.map_pow, map_X, eval_pow, eval_X] at hs
    rw [← pow_mul, mul_comm, pow_mul, he]
    exact hs
  refine ⟨p.eval 0, ?_⟩
  change _ = φ (p.eval 0)
  rw [← eval_map_apply, map_zero, eq, interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [eval_mul, eval_C, mul_comm]

end

variable {X : Type} [AddCommGroup X] {L : Layout Plane X}

structure Shift (L : Layout Plane X) : Prop where
  translate (a : X) : L.Local L (· + a)

namespace Shift
-- Next three lemmas directly from Tensor/Robust/Twirl,
-- removing an extra assumption of exponent two.

theorem rel_add (h : Shift L) {p : Plane} {x y z w}
    (ha : L.rel p x y) (hb : L.rel p z w) :
    L.rel p (x + z) (y + w) := by
  apply L.trans (h.translate z _ ha)
  beta_reduce
  rw [add_comm y z, add_comm y w]
  exact h.translate y _ hb

theorem rel_sum (h : Shift L) {p : Plane} {I : Type}
    {s : Finset I} {f g : I → X} (he : ∀ i, L.rel p (f i) (g i)) :
    L.rel p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.rel_add (he i) ih

/-- Every character splits as a product over sites. -/
theorem pure [Finite X] (h : Shift L) (χ : AddChar X ℂ) :
    L.Pure (χ : X → ℂ) := by
  let sites := L.finite_supp.toFinset
  -- projection onto the coordinate at site q
  choose proj hproj using fun (q : Plane) x =>
    L.glue 0 (fun p => if q = p then x else 0)
  refine ⟨sites, 1, fun q x => χ (proj q x), ?_, ?_⟩
  · intro q x y e
    apply congrArg χ
    refine L.separate fun p => L.trans (hproj q x p)
      (L.trans ?_ (L.symm (hproj q y p)))
    split
    · subst p; exact e
    · exact L.refl _ _
  · intro x
    have esum : ∑ q ∈ sites, proj q x = x := by
      refine L.separate fun p => ?_
      by_cases hp : p ∈ L.supp
      · have hp' : p ∈ sites := by simpa [sites]
        simpa [hp'] using h.rel_sum (s := sites) (fun q => hproj q x p)
      · exact L.rel_of_notMem hp _ _
    rw [one_mul]
    apply (congrArg χ esum.symm).trans
    exact (congrArg χ.toMonoidHom (ofAdd_sum sites (proj · x))).trans (map_prod ..)

end Shift

open Twirl

variable {M : ℕ} (r : Spin M) {H : AddSubgroup X}

def rotate (j : r.J) (s : Seed H) : Seed H := (s.1, s.2^(r.k j))

def mix (s : Seed H) := ∑ j, r.w j • run H (r.rotate j s)

lemma mix_apply (s : Seed H) (t : X → ℂ) :
    r.mix s t = ∑ j, r.w j • run H (r.rotate j s) t := by simp [mix]

lemma mix_ind (s : Seed H) :
    r.mix s (fun x => ind (x ∈ H)) = (fun x => ind (x ∈ H)) := by
  simp_rw [mix_apply, run_ind, ← Finset.sum_smul, r.unit, one_smul]

lemma order (hm : ∀ x : X, M • x = 0)
    (χ : AddChar (X ⧸ H) ℂ) (x : X ⧸ H) : (χ x)^M = 1 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H x
  rw [← χ.map_nsmul_eq_pow, ← map_nsmul, hm, map_zero, χ.map_zero_eq_one]

lemma mix_div (hm : ∀ x : X, M • x = 0) (s : Seed H) {t : X → ℂ} {d : ℤ}
    (ht : ∀ x, DivBy (t x) d) (x) : DivBy (r.mix s t x) d := by
  obtain ⟨a, ha⟩ := r.int (order hm s.2 x)
  have e : r.mix s t x = t (x + s.1.val) * (a : ℂ) := by
    rw [mix_apply, Finset.sum_apply, ← ha, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [rotate, run_apply, AddChar.pow_apply, mul_left_comm (r.w j)]
  rw [e, ← add_zero d]
  exact (ht _).mul ⟨a, by simp⟩

variable [Fintype X]

lemma rotate_bij (hm : ∀ x : X, M • x = 0) (j : r.J) :
    Function.Bijective (r.rotate (H := H) j) := by
  apply Finite.injective_iff_bijective.mp
  intro s t he
  have h : s.2 ^ r.k j = t.2 ^ r.k j := congrArg Prod.snd he
  have hg : (s.2 / t.2) ^ M.gcd (r.k j) = 1 := by
    rw [pow_gcd_eq_one]
    constructor
    · ext x
      rw [AddChar.pow_apply, order hm]; rfl
    · rw [div_pow, h, div_self']
  rw [(r.cop j).gcd_eq_one, pow_one, div_eq_one] at hg
  have e := congrArg Prod.fst he
  exact Prod.ext e hg

lemma cost_mix (s : Seed H) {S : Finset Plane} {p : Profile} (hl : L.supp ⊆ S)
    (hl' : Shift L) {t : X → ℂ} {c : ℝ} (ht : Cost p L t c) :
    Cost p L (r.mix s t) (c + p.overhead S * bits r.J) := by
  rw [mix_apply]
  exact Cost.sum hl fun j => ((ht.pull (hl'.translate _)).mul_pure (hl'.pure _)).smul _

def amp := ∑ j, ‖r.w j‖

lemma amp_nonneg : 0 ≤ r.amp := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

lemma mix_bound (hm : ∀ x : X, M • x = 0)
    (t : X → ℂ) {b : ℝ} (hb : 0 ≤ b) (ht : energy t ≤ b^2 * Fintype.card H) (a : Finset X)
    (ha : ∀ x ∈ a, ∀ y ∈ a, x - y ∈ H → x = y) :
    𝔼 s : Seed H, ‖∑ x ∈ a, r.mix s t x‖ ≤ r.amp * b := by
  let f (s : Seed H) := ∑ x ∈ a, run H s t x
  have he : 𝔼 s, ‖f s‖ ≤ b := by
    refine le_of_sq_le_sq ?_ hb
    have h : (𝔼 s, ‖f s‖)^2 ≤ 𝔼 s, ‖f s‖^2 := by
      simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun s => ‖f s‖) (fun _ => 1)
    exact h.trans ((expect_sq_sum_le H t a ha).trans
      ((div_le_iff₀ (by positivity)).mpr ht))
  have hp (s : Seed H) : ‖∑ x ∈ a, r.mix s t x‖ ≤
      ∑ j, ‖r.w j‖ * ‖f (r.rotate j s)‖ := by
    simp only [mix_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_mul ..).le)
  refine (Finset.expect_le_expect (fun s _ => hp s)).trans ?_
  rw [Finset.expect_sum_comm, amp, Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← Finset.mul_expect]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (Fintype.expect_bijective _ (r.rotate_bij hm j) _ _ (fun _ => rfl)).trans_le he

/-- Given a target (support subgroup), a separating kernel and an error,
we can map through the kernel with a chosen integer mask. This keeps the
target's output unchanged and controls the image of the error. -/
lemma transfer {Y : Type} [Fintype Y] [Nonempty Y] (N : Layout Plane Y)
    (hm : ∀ x : X, M • x = 0)
    {t : X → ℂ} (ht : t = fun x => ind (x ∈ H))
    {S : Finset Plane} (hL : L.supp ⊆ S) (hl : Shift L)
    (k : X × Y → ℂ) (hk : ∀ x, k x = 0 ∨ k x = 1)
    (sep : ∀ x x' y, k (x, y) ≠ 0 → k (x', y) ≠ 0 → x - x' ∈ H → x = x')
    (e : X → ℂ) {b : ℝ} (hb : 0 ≤ b) (he : energy e ≤ b^2 * energy t) :
    ∃ f : (X → ℂ) →ₗ[ℂ] (Y → ℂ),
      (∀ y, f t y = ∑ x, t x * k (x, y)) ∧
      (∀ z d, (∀ x, DivBy (z x) d) → ∀ y, DivBy (f z y) d) ∧
      (∀ p z c d, Cost p L z c → Cost p (L.prod N) k d →
        Cost p N (f z) (c + p.overhead S * bits r.J + d)) ∧
      ∑ y, ‖f e y‖ ≤ Fintype.card Y * (r.amp * b) := by
  let f (s : Seed H) : (X → ℂ) →ₗ[ℂ] (Y → ℂ) :=
    { toFun := fun z y => ∑ x, r.mix s z x * k (x, y)
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum] }
  rw [ht, energy_ind] at he
  have hy (y) : 𝔼 s : Seed H, ‖f s e y‖ ≤ r.amp * b := by
    let a := Finset.univ.filter (fun x => k (x, y) ≠ 0)
    have eq (s : Seed H) : f s e y = ∑ x ∈ a, r.mix s e x := by
      unfold a
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases hk (x, y) with g|g <;> simp [g]
    simp_rw [eq]
    exact r.mix_bound hm _ hb he _ (fun _ hx _ hx' => sep _ _ _
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2)
  have exp : 𝔼 s : Seed H, ∑ y, ‖f s e y‖ ≤ Fintype.card Y * (r.amp * b) := by
    rw [Finset.expect_sum_comm]
    exact (Finset.sum_le_sum (fun y _ => hy y)).trans (by simp)
  obtain ⟨s, _, hs⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty exp
  refine ⟨f s, ?_, ?_, fun _ _ _ _ hx hk => (r.cost_mix s hL hl hx).act hk, hs⟩
  · intro y
    simp [ht, f, r.mix_ind]
  · intro z d h y
    change DivBy (∑ x, r.mix s z x * k (x, y)) d
    refine DivBy.sum (fun x _ => ?_)
    rcases hk (x, y) with g|g
    · rw [g, mul_zero]; exact DivBy.zero _
    · rw [g, mul_one]; exact r.mix_div hm _ h x

end Spin

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Protocol
section

/-!
# A criterion for the modular price inequality
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

variable {X : Type} [Fintype X] [AddCommGroup X]

/-- Sufficient data to deduce the modular price inequality for an indicator
Y of a subgroup on X, with a desired lower-bound rate w / tile, to
tolerance ε.

The protocol has an array of tiles I, each with its own re-siting by an
isometry, and a kernel taking the array of tiles with contents Y to a
resource of guaranteed value val (Ready at val in Flat.Upgrade, i.e.
upgradable to a robust target).

There must be a witness for low amplification of energy-small errors:
a factorization of the kernel through separation kernel queries
(queries summing over sets meeting each coset of the support subgroup at
most once), then a matrix of low ℓ¹ mass.
-/
structure Protocol (L : Layout Plane X) (Y : X → ℂ) (w ε : ℝ) where
  I : Type
  [fin : Fintype I]
  [deq : DecidableEq I]
  [ne : Nonempty I]
  pos : I → Plane → Plane
  place i : Isometry (pos i)
  A : Reso
  val : ℝ
  ready : A.Ready val (ε * Fintype.card I)
  k : (I → X) × A.X → ℂ
  int p : ∃ z : ℤ, k p = (z : ℂ)
  paid : FTP ((Layout.pi fun i => L.map (pos i)).prod A.L) k
    (val - Fintype.card I * (w - ε))
  send (y) : ∑ x, tpi (fun _ => Y) x * k (x, y) = A.T y
  B : Type
  [fB : Fintype B]
  j : (I → X) × B → ℂ
  binary p : j p = 0 ∨ j p = 1
  sep {x x' b} : j (x, b) ≠ 0 → j (x', b) ≠ 0 → (∀ i, Y (x i - x' i) ≠ 0) → x = x'
  m : B × A.X → ℂ
  factor (x y) : k (x, y) = ∑ b, j (x, b) * m (b, y)
  small : ∑ y, ∑ b, ‖m (b, y)‖ ≤ (2 : ℝ) ^ (ε * Fintype.card I)

instance fieldsch19595p0 : OAI.schProjectionType (@Protocol.fin) := @Protocol.fin
instance fieldsch19595p1 : OAI.schProjectionType (@Protocol.deq) := @Protocol.deq
instance fieldsch19595p2 : OAI.schProjectionType (@Protocol.ne) := @Protocol.ne
instance fieldsch19595p3 : OAI.schProjectionType (@Protocol.fB) := @Protocol.fB

def Sound : Prop :=
  ∀ {X : Type} [Fintype X] [AddCommGroup X]
    (L : Layout Plane X) (S : Finset Plane) (Y : X → ℂ) (w : ℝ)
    (_ : Spin.Shift L) (_ : L.supp ⊆ S)
    (H : AddSubgroup X) (_ : ∀ x, Y x = if x ∈ H then 1 else 0),
    (∀ ε : ℝ, 0 < ε → Nonempty (Protocol L Y w ε)) →
      Modular L S Y w

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

end
end
end
