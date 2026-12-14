import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Defs
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14LogData
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.
-- Adapted for the Goldbach module layout and strict checks.

-- Shared.MvPolynomial.Hasse
section
section
noncomputable section

variable {σ : Type*}

namespace Finsupp

theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm

def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose

variable (n k : σ →₀ ℕ)

theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    n.choose k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _

theorem choose_fintype [Fintype σ] : n.choose k = ∏ i, (n i).choose (k i) :=
  choose_of_support_subset _ _ (Finset.subset_univ _)

@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]

theorem choose_single (i : σ) (m : ℕ) : n.choose (single i m) = (n i).choose m := by
  rw [choose_of_support_subset _ _ support_single_subset]
  simp

variable {n k}

theorem choose_ne_zero_iff : n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi

@[simp] theorem choose_eq_zero_iff : n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)

theorem choose_symm (h : k ≤ n) : n.choose (n - k) = n.choose k := by
  rw [choose_of_support_subset _ _ support_tsub, choose_of_support_subset _ _ (support_mono h)]
  exact Finset.prod_congr rfl fun i _ => (tsub_apply n k i) ▸ Nat.choose_symm (h i)

theorem choose_symm_add : (n + k).choose n = (n + k).choose k := by
  rw [← choose_symm (show k ≤ n + k from le_add_self), add_tsub_cancel_right]

theorem choose_mul {s : σ →₀ ℕ} (hs : s ≤ k) :
    n.choose k * k.choose s = n.choose s * (n - s).choose (k - s) := by
  rw [choose_of_support_subset _ _ (Finset.Subset.refl k.support),
    choose_of_support_subset k _ (support_mono hs), choose_of_support_subset n _ (support_mono hs),
    choose_of_support_subset _ _ support_tsub, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tsub_apply, tsub_apply, Nat.choose_mul (hs i)]

variable (n k)

theorem choose_le_two_pow : n.choose k ≤ 2 ^ n.degree := by
  by_cases h : k ≤ n
  · rw [degree_apply, ← Finset.prod_pow_eq_pow_sum, choose_of_support_subset _ _ (support_mono h)]
    exact Finset.prod_le_prod fun _ _ => Nat.choose_le_two_pow _ _
  simp [choose_eq_zero_iff.mpr h]

theorem choose_add_single (i : σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm], add_apply, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]

end Finsupp

namespace MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)

def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i

@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..

@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..

def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap

@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl

@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff

theorem hasse_mul [DecidableEq σ] :
    hasse k (p * q) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, hasse ij.1 p * hasse ij.2 q := by
  rw [← coeff_hasseSeries, map_mul, coeff_mul_apply]
  rfl

theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]

theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]

theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]

theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]

theorem hasse_monomial_eq_zero {k n : σ →₀ ℕ} (h : ¬ k ≤ n) (a : R) :
    hasse k (monomial n a) = 0 := by simp [hasse_monomial, Finsupp.choose_eq_zero_iff.mpr h]

theorem coeff_hasse :
    coeff n (hasse k p) = (n + k).choose k * coeff (n + k) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h : k ≤ m
    · rw [hasse_monomial, coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm : m ≠ n + k := by rintro rfl; exact h le_add_self
    rw [ite_eq_right hm, hasse_monomial_eq_zero h, coeff_zero_apply, mul_zero]
  | add p q hp hq =>
    rw [map_add, coeff_add_apply, hp, hq, coeff_add_apply, mul_add]

@[simp] theorem constantCoeff_hasse : constantCoeff (hasse k p) = coeff k p := by
  simp [constantCoeff_eq, coeff_hasse]

@[simp] theorem hasse_zero_apply : hasse 0 p = p := by ext; simp [coeff_hasse]

theorem hasse_zero : hasse 0 = (LinearMap.id : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  LinearMap.ext hasse_zero_apply

theorem hasse_hasse :
    hasse k (hasse n p) = (k + n).choose n • hasse (k + n) p := by
  ext i
  change coeff i (hasse k (hasse n p)) = coeff i ((k + n).choose n • hasse (k + n) p)
  rw [coeff_hasse, coeff_hasse, coeff_smul_apply, coeff_hasse, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← Nat.cast_mul, ← Nat.cast_mul, add_assoc, mul_comm ((k + n).choose n),
    Finsupp.choose_mul le_add_self, ← add_assoc, add_tsub_cancel_right, add_tsub_cancel_right,
    mul_comm ((i + k).choose k)]

theorem hasse_comm : hasse k (hasse n p) = hasse n (hasse k p) := by
  rw [hasse_hasse, hasse_hasse, add_comm k n, Finsupp.choose_symm_add]

theorem hasse_map (f : R →+* S) :
    hasse k (map f p) = map f (hasse k p) := by
  ext; simp [coeff_hasse, coeff_map_apply]

theorem hasseSeries_map (f : R →+* S) :
    hasseSeries (map f p) = map (map f) (hasseSeries p) := by
  ext1 i
  change coeff i (hasseSeries (map f p)) = coeff i (map (map f) (hasseSeries p))
  rw [coeff_hasseSeries, hasse_map, coeff_map_apply, coeff_hasseSeries]

section Support
variable {k n p}

theorem mem_support_of_mem_support_hasse (h : n ∈ (hasse k p).support) :
    n + k ∈ p.support := by
  rw [mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact mem_support_iff.mpr (right_ne_zero_of_mul h)

theorem exists_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : ∃ n ∈ p.support, k ≤ n := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  exact ⟨_, mem_support_of_mem_support_hasse hn, le_add_self⟩

theorem degree_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : k.degree ≤ p.totalDegree := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  calc
    k.degree ≤ (n + k).degree := by rw [map_add]; exact le_add_self
    _ ≤ _ := le_totalDegree (mem_support_of_mem_support_hasse hn)

theorem hasse_eq_zero_of_lt (h : p.totalDegree < k.degree) : hasse k p = 0 := by
  by_contra hp
  exact h.not_ge (degree_le_of_hasse_ne_zero hp)

variable (k p)

theorem totalDegree_hasse_le :
    (hasse k p).totalDegree ≤ p.totalDegree - k.degree := by
  refine Finset.sup_le fun n hn => Nat.le_sub_of_add_le ?_
  change n.degree + _ ≤ _
  rw [← map_add]
  exact le_totalDegree (mem_support_of_mem_support_hasse hn)

theorem degreeOf_hasse_le (i : σ) :
    degreeOf i (hasse k p) ≤ degreeOf i p - k i :=
  degreeOf_le_iff.mpr fun _ h => Nat.le_sub_of_add_le
    (degreeOf_le_iff.mp le_rfl _ (mem_support_of_mem_support_hasse h))

theorem support_subset_support_hasseSeries : p.support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])

@[simp] theorem totalDegree_hasseSeries : (hasseSeries p).totalDegree = p.totalDegree := by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)

end Support

section Taylor

theorem eval₂Hom_hasseSeries (f : R →+* S) (a b : σ → S) :
    eval₂Hom (eval₂Hom f a) b (hasseSeries p) = eval₂Hom f (a + b) p := by
  have : (eval₂Hom (eval₂Hom f a) b).comp hasseSeries.toRingHom =
      eval₂Hom f (a + b) := by ext : 2 <;> simp
  exact RingHom.congr_fun this p

theorem eval₂Hom_add_vars (f : R →+* S) (a b : σ → S) :
    eval₂Hom f (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval₂Hom f a (hasse k p) * k.prod fun i n => b i ^ n := by
  rw [← eval₂Hom_hasseSeries]
  conv_lhs => rw [(hasseSeries p).as_sum, map_sum]
  simp only [eval₂Hom_monomial, coeff_hasseSeries]

theorem eval_add_vars (a b : σ → R) :
    eval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (RingHom.id R) a b

theorem aeval_add_vars [Algebra R S] (a b : σ → S) :
    aeval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, aeval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (algebraMap R S) a b

theorem bind₁_add {τ : Type*} (a b : σ → MvPolynomial τ R) :
    bind₁ (a + b) p =
      ∑ k ∈ (hasseSeries p).support, bind₁ a (hasse k p) * k.prod fun i n => b i ^ n :=
  aeval_add_vars p a b

theorem bind₁_X_add (b : σ → MvPolynomial σ R) :
    bind₁ (X + b) p =
      ∑ k ∈ (hasseSeries p).support, hasse k p * k.prod fun i n => b i ^ n := by
  rw [bind₁_add, bind₁_X_left]; rfl

end Taylor

section Translate

def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i

variable (a b : σ → R)

@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..

@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..

@[simp] theorem translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp

theorem translate_add : translate (a + b) = (translate a).comp (translate b) := by
  ext; simp [add_left_comm, add_assoc]

theorem translate_translate : translate a (translate b p) = translate (a + b) p := by
  rw [translate_add]; rfl

theorem eval₂Hom_translate (f : R →+* S) (b : σ → S) :
    eval₂Hom f b (translate a p) = eval₂Hom f (f ∘ a + b) p := by
  rw [translate, eval₂Hom_bind₁]
  simp
  rfl

theorem eval_translate : eval b (translate a p) = eval (a + b) p :=
  eval₂Hom_translate p a (RingHom.id R) b

theorem map_translate (f : R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p) := by
  simp [translate, map_bind₁, Function.comp]

theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]

@[simp] theorem constantCoeff_translate : constantCoeff (translate a p) = eval a p := by
  rw [constantCoeff_eq]
  change coeff 0 (translate a p) = eval a p
  rw [coeff_translate, hasse_zero_apply]

theorem hasse_translate : hasse k (translate a p) = translate a (hasse k p) := by
  ext n
  change coeff n (hasse k (translate a p)) = coeff n (translate a (hasse k p))
  rw [coeff_hasse, coeff_translate, coeff_translate, hasse_hasse, map_nsmul, nsmul_eq_mul]

theorem translate_eq_sum : translate a p =
    ∑ k ∈ (hasseSeries p).support, (k.prod fun i n => a i ^ n) • hasse k p := by
  rw [translate, show (fun i => C (a i) + X i) = ((C ∘ a) + X) by rfl]
  rw [add_comm, bind₁_X_add]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [smul_eq_C_mul, Finsupp.prod, map_prod, map_pow, Function.comp_apply]
    exact mul_comm ..

theorem coeff_translate_monomial (c : R) :
    coeff k (translate a (monomial n c)) =
      (n.choose k * c) * (n - k).prod fun i j => a i ^ j := by
  rw [coeff_translate, hasse_monomial, eval_monomial]

theorem support_translate_subset : (translate a p).support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])

theorem totalDegree_translate_le : (translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)

end Translate

end MvPolynomial
end
end
end

-- PadicLogarithms.PolyRep
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open scoped Matrix
open MvPolynomial

variable {I : Type}


structure Box (d : I →₀ ℕ) where
  val : I →₀ ℕ
  le : val ≤ d

namespace Box

variable {d : I →₀ ℕ}

lemma ext {x y : Box d} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simp_all

lemma val_injective : Function.Injective (val (d := d)) := fun _ _ => Box.ext

instance : Zero (Box d) := ⟨⟨0, bot_le⟩⟩

instance : Top (Box d) := ⟨⟨d, le_rfl⟩⟩

@[simp] lemma val_zero : (0 : Box d).val = 0 := rfl

@[simp] lemma val_top : (⊤ : Box d).val = d := rfl

instance : Inhabited (Box d) := ⟨0⟩

instance : DecidableEq (Box d) := Classical.typeDecidableEq _

theorem finite : Finite (Box d) := by
  classical
  let e : Set.Iic d ≃ Box d :=
    ⟨fun x => ⟨x, x.property⟩, fun x => ⟨x.val, x.le⟩, fun _ => rfl, fun _ => rfl⟩
  exact Finite.of_equiv _ e

instance : Fintype (Box d) := @Fintype.ofFinite _ finite

variable {R S : Type} [CommRing R] [CommRing S]

def pt (d : I →₀ ℕ) (x : I → R) (u : Box d) : R :=
  u.val.prod (fun i n => x i ^ n)

@[simp] lemma pt_apply_zero (x : I → R) : pt d x 0 = 1 := by simp [pt]

lemma pt_smul (c : R) (x : I → R) (u : Box d) :
    pt d (c • x) u = c ^ u.val.degree * pt d x u := by
  simp [pt, mul_pow, Finsupp.prod, Finsupp.degree_apply,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

@[simp] lemma pt_zero : pt d (0 : I → R) = Pi.single 0 1 := by
  ext u
  by_cases hu : u = 0
  · simp [hu]
  have hu' : u.val.degree ≠ 0 := fun h => hu (Box.ext ((Finsupp.degree_eq_zero_iff _).mp h))
  simpa [hu, zero_pow hu'] using pt_smul (0 : R) 0 u

def poly (v : Box d → R) : MvPolynomial I R :=
  ∑ u : Box d, monomial u.val (v u)

lemma coeff_poly (v : Box d → R) (u : Box d) : coeff u.val (poly v) = v u := by
  classical
  simp [poly, coeff_sum, coeff_monomial, val_injective.eq_iff]

lemma coeff_poly_eq_zero (v : Box d → R) {m : I →₀ ℕ} (hm : ¬ m ≤ d) : coeff m (poly v) = 0 := by
  classical
  rw [poly, coeff_sum_apply]
  exact Finset.sum_eq_zero fun u _ => by
    rw [coeff_monomial_apply, ite_eq_right]
    exact fun h => hm (h ▸ u.le)

lemma poly_coeff {f : MvPolynomial I R} (hf : ∀ m, ¬ m ≤ d → coeff m f = 0) :
    poly (fun u : Box d => coeff u.val f) = f := by
  ext m
  change coeff m (poly fun u => coeff u.val f) = coeff m f
  by_cases hm : m ≤ d
  · exact coeff_poly _ ⟨m, hm⟩
  · rw [coeff_poly_eq_zero _ hm, hf _ hm]

lemma eval₂Hom_poly (v : Box d → R) (f : R →+* S) (x : I → S) :
    eval₂Hom f x (poly v) = (fun u => f (v u)) ⬝ᵥ pt d x := by
  simp only [poly, map_sum, eval₂Hom_monomial]; rfl

lemma eval_poly (v : Box d → R) (x : I → R) :
    eval x (poly v) = v ⬝ᵥ pt d x :=
  eval₂Hom_poly _ (.id _) _

lemma poly_eq (v : Box d → R) :
    poly v = (fun u => C (v u)) ⬝ᵥ pt d X := by
  simp only [poly, monomial_eq]; rfl

lemma eq_of_pt {v w : Box d → R}
    (h : (fun u => C (v u)) ⬝ᵥ pt d X = (fun u => C (w u)) ⬝ᵥ pt d X) : v = w := by
  rw [← poly_eq, ← poly_eq] at h
  ext u
  rw [← coeff_poly v u, h, coeff_poly]

lemma matrix_ext {M N : Matrix (Box d) (Box d) R}
    (h : (M.map C) *ᵥ pt d X = (N.map C) *ᵥ pt d X) : M = N :=
  Matrix.ext fun u v => congrFun (eq_of_pt (v := M u) (w := N u) (congrFun h u)) v

def raw (d : I →₀ ℕ) (c : R) (a : I → R) : Matrix (Box d) (Box d) R :=
  .of fun u v => coeff v.val (translate a (monomial u.val 1)) * c ^ v.val.degree

lemma raw_apply (c : R) (a : I → R) (u v : Box d) :
    raw d c a u v =
      u.val.choose v.val * ((u.val - v.val).prod fun i n => a i ^ n) * c ^ v.val.degree := by
  simp [raw, coeff_translate_monomial]

lemma map_raw (f : R →+* S) (c : R) (a : I → R) :
    (raw d c a).map f = raw d (f c) (fun i => f (a i)) := by
  ext u v
  simp [raw_apply, Finsupp.prod]

lemma raw_mulVec_pt (c : R) (a x : I → R) :
    raw d c a *ᵥ pt d x = pt d (a + c • x) := by
  ext u
  let p := translate a (monomial u.val 1)
  have hp : poly (fun v : Box d => coeff v.val p) = p := by
    apply poly_coeff
    intro m hm
    have : ¬ m ≤ u.val := fun h => hm (h.trans u.le)
    simp [p, coeff_translate_monomial, Finsupp.choose_eq_zero_iff.mpr this]
  have h := congrArg (eval (c • x)) hp
  rw [eval_poly] at h
  unfold p at h
  rw [eval_translate, eval_monomial, one_mul] at h
  unfold Matrix.mulVec dotProduct
  simp only [dotProduct, pt_smul] at h
  simpa only [raw, Matrix.of_apply, mul_assoc] using! h

lemma mul_raw (c : R) (a : I → R) (c' : R) (a' : I → R) :
    raw d c a * raw d c' a' = raw d (c*c') (a + c • a') := by
  apply matrix_ext
  rw [Matrix.map_mul, map_raw, map_raw, map_raw, ← Matrix.mulVec_mulVec]
  rw [raw_mulVec_pt, raw_mulVec_pt, raw_mulVec_pt]
  congr 1
  ext
  simp [mul_assoc, add_assoc]

lemma raw_diag (c : R) :
    raw d c 0 = Matrix.diagonal (fun u => c ^ u.val.degree) := by
  classical
  ext u v
  by_cases h : u = v <;>
    simp [raw, coeff_monomial, val_injective.eq_iff, h]

@[simp] lemma raw_one : raw d (1 : R) 0 = 1 := by
  ext
  simp [raw_diag, Matrix.diagonal_apply, Matrix.one_apply]

lemma raw_const (a : I → R) (x : Box d → R) :
    raw d 0 a *ᵥ x = x 0 • pt d a := by
  rw [show raw d 0 a = raw d 0 a * raw d 0 0 by simp [mul_raw],
    ← Matrix.mulVec_mulVec]
  have h : raw d 0 0 *ᵥ x = x 0 • pt d 0 := by
    ext u
    rw [raw_diag, Matrix.mulVec_diagonal]
    by_cases hu : u = 0
    · simp [hu]
    have : u.val.degree ≠ 0 := fun h => hu (Box.ext ((Finsupp.degree_eq_zero_iff _).mp h))
    simp [hu, zero_pow this]
  rw [h, Matrix.mulVec_smul, raw_mulVec_pt, zero_smul, add_zero]

def grid (u : Box d) (i : I) : ℤ := u.val i

lemma eq_zero_of_pt [IsDomain R] [Infinite R] {v : Box d → R}
    (h : ∀ x, v ⬝ᵥ pt d x = 0) : v = 0 := by
  have hp : poly v = 0 := MvPolynomial.funext fun x => by rw [eval_poly, h, map_zero]
  ext u; rw [← coeff_poly v u, hp, coeff_zero_apply, Pi.zero_apply]

private lemma eq_zero_of_grid [Finite I] {v : Box d → ℤ}
    (h : ∀ u : Box d, v ⬝ᵥ pt d (grid u) = 0) : v = 0 := by
  have hp : poly v = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun i => Finset.Icc 0 (d i : ℤ))
    · intro i
      rw [Int.card_Icc]
      suffices degreeOf i (poly v) ≤ d i by omega
      apply degreeOf_le_iff.mpr
      intro m hm
      have : m ≤ d := by
        by_contra hmd; exact (mem_support_iff.mp hm) (coeff_poly_eq_zero _ hmd)
      exact this i
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      let m : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (x i).toNat
      have hm : m ≤ d := by
        intro i
        simpa [m] using Int.toNat_le.mpr (hx i).2
      have hg : grid (d := d) ⟨m, hm⟩ = x := by
        ext i; simpa [grid, m] using Int.toNat_of_nonneg (hx i).1
      rw [eval_poly, ← hg]
      exact h _
  ext u; rw [← coeff_poly v u, hp, coeff_zero_apply, Pi.zero_apply]

lemma probe_det [Finite I] :
    (Matrix.of fun u v : Box d => raw d 1 (grid u) ⊤ v).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, hx'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let r (v : Box d) : Box d := ⟨d - v.val, tsub_le_self⟩
  have hr : Function.Involutive r := fun v => Box.ext (tsub_tsub_cancel_of_le v.le)
  let y (v : Box d) := (d.choose (r v).val : ℤ) * x (r v)
  have hy : y = 0 := by
    apply eq_zero_of_grid
    intro u
    rw [dotProduct, ← Equiv.sum_comp (hr.toPerm r)]
    refine Eq.trans ?_ (congrFun hx' u)
    apply Finset.sum_congr rfl
    intro v _
    change ((d.choose (r (r v)).val : ℤ) * x (r (r v))) * pt d (grid u) (r v) =
      raw d 1 (grid u) ⊤ v * x v
    rw [hr, mul_right_comm, raw_apply, one_pow, mul_one]
    rfl
  apply hx
  ext v
  have hv : (d.choose v.val : ℤ) * x v = 0 := by
    simpa [y, hr v] using congrFun hy (r v)
  have : (d.choose v.val : ℤ) ≠ 0 := by
    exact_mod_cast Finsupp.choose_ne_zero_iff.mpr v.le
  exact (mul_eq_zero.mp hv).resolve_left this

variable [Finite I]

def rep (d : I →₀ ℕ) : AffRep I (Box d) where
  mat {R} _ c a := (↑(c⁻¹) : R) ^ d.degree • raw d (c : R) a
  map_mat f c a := by
    rw [← map_inv]
    change _ = (f ↑(c⁻¹)) ^ d.degree • raw d (f c) _
    rw [← map_raw f]
    ext u v
    simp
  mat_one := by simp
  mul_mat c a c' a' := by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_raw, smul_smul, mul_inv, Units.val_mul, mul_pow]
    rfl
  reader := ⊤
  read_mat c x := by
    rw [Matrix.smul_mulVec, Pi.smul_apply, raw_diag, Matrix.mulVec_diagonal,
      smul_eq_mul, val_top, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  probe := grid
  probe_det := by simpa using probe_det (d := d)

lemma mat_eq (c : Rˣ) (a : I → R) :
    (rep d).mat c a = (↑(c⁻¹) : R) ^ d.degree • raw d (c : R) a := rfl

lemma raw_eq (c : Rˣ) (a : I → R) :
    raw d (c : R) a = (c : R) ^ d.degree • (rep d).mat c a := by
  rw [mat_eq, smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]

lemma mat_mulVec_origin (c : Rˣ) (a : I → R) :
    (rep d).mat c a *ᵥ Pi.single 0 1 = (↑(c⁻¹) : R) ^ d.degree • pt d a := by
  rw [mat_eq, Matrix.smul_mulVec, ← pt_zero, raw_mulVec_pt, smul_zero, add_zero]

def cube (I : Type) [Finite I] (k : ℕ) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => k

@[simp] lemma cube_apply (k : ℕ) (i : I) : cube I k i = k := by simp [cube]

lemma poly_coeff_cube {k : ℕ} {f : MvPolynomial I R} (hf : f.totalDegree ≤ k) :
    poly (fun u : Box (cube I k) => coeff u.val f) = f := by
  apply poly_coeff
  intro m hm
  by_contra h
  apply hm
  intro i
  rw [cube_apply]
  exact (Finsupp.le_degree i m).trans ((le_totalDegree (mem_support_iff.mpr h)).trans hf)

instance {k : ℕ} [NeZero k] [Nonempty I] : Nontrivial (Box (cube I k)) := by
  refine ⟨⊤, 0, fun h => NeZero.ne k ?_⟩
  simpa using DFunLike.congr_fun (congrArg val h) (Classical.ofNonempty : I)

omit [Finite I] in
lemma map_dot_raw (f : R →+* S) (v w : Box d → R) (c : R) (a : I → R) :
    f (v ⬝ᵥ raw d c a *ᵥ w) =
      (fun i => f (v i)) ⬝ᵥ raw d (f c) (fun i => f (a i)) *ᵥ (fun i => f (w i)) := by
  rw [RingHom.map_dotProduct, ← map_raw]
  congr 1
  exact funext (f.map_mulVec _ _)

omit [Finite I] in
lemma dot_raw_eq_zero [IsDomain R] {v w : Box d → R}
    {s t : Set R} (hs : s.Infinite) (ht : t.Infinite)
    (h : ∀ c ∈ s, ∀ a, (∀ i, a i ∈ t) → v ⬝ᵥ raw d c a *ᵥ w = 0)
    (c : R) (a : I → R) : v ⬝ᵥ raw d c a *ᵥ w = 0 := by
  let p : MvPolynomial (Option I) R :=
    (fun i => C (v i)) ⬝ᵥ raw d (X none) (fun i => X (some i)) *ᵥ (fun i => C (w i))
  have he (x : Option I → R) :
      eval x p = v ⬝ᵥ raw d (x none) (fun i => x (some i)) *ᵥ w := by simp [p, map_dot_raw]
  have hp : p = 0 := by
    apply MvPolynomial.funext_set (Option.elim · s (fun _ => t)) (by rintro (_|i); exact hs; exact ht)
    intro x hx
    rw [he, map_zero]
    exact h _ (hx none (Set.mem_univ _)) _ fun i => hx (some i) (Set.mem_univ _)
  simpa only [hp, map_zero] using! (he (Option.elim · c a)).symm

end Box
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end
