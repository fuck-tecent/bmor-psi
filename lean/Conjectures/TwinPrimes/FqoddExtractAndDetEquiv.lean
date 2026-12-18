import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical
namespace ExtractAux
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def choices (B : ι → Finset K[X]) (I : Finset ι) : Finset (ι → K[X]) :=
  Fintype.piFinset (fun i => if i ∈ I then B i else {1})

lemma mem_choices {B : ι → Finset K[X]} {I : Finset ι} {p : ι → K[X]} :
    p ∈ choices B I ↔ (∀ i ∈ I, p i ∈ B i) ∧ (∀ i ∉ I, p i = 1) := by
  classical
  simp only [choices, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [hi] using h i, fun i hi => by simpa [hi] using h i⟩
  · rintro ⟨h1,h2⟩ i
    by_cases hi : i ∈ I
    · simpa [hi] using h1 i hi
    · simp [hi, h2 i hi]

lemma eq_of_prime_dvd {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (hqirr : Irreducible q) (hpnu : ¬IsUnit p) (h : p ∣ q) : p = q := by
  exact eq_of_monic_of_associated hp hq (((hqirr.dvd_iff).mp h).resolve_left hpnu).symm

variable (B : ι → Finset K[X])
variable (hB : ∀ i, ∀ p ∈ B i, p.Monic ∧ Irreducible p)
variable (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
include hB hdis

lemma band_dvd_product (I : Finset ι) (p : ι → K[X])
    (hp : ∀ i ∈ I, p i ∈ B i) {i : ι} {q : K[X]} (hq : q ∈ B i) :
    q ∣ ∏ j ∈ I, p j ↔ i ∈ I ∧ q = p i := by
  classical
  constructor
  · intro hd
    obtain ⟨j,hj,hqp⟩ := (hB i q hq).2.prime.exists_mem_finset_dvd hd
    have heq : q = p j := eq_of_prime_dvd (hB i q hq).1 (hB j _ (hp j hj)).1
      (hB j _ (hp j hj)).2 (hB i q hq).2.not_isUnit hqp
    have hij : i = j := by
      by_contra hn
      exact Finset.disjoint_left.mp (hdis i j hn) hq (heq.symm ▸ hp j hj)
    subst j
    exact ⟨hj,heq⟩
  · rintro ⟨hi,rfl⟩
    exact Finset.dvd_prod_of_mem _ hi

lemma picks_coprime (I : Finset ι) (p : ι → K[X])
    (hp : ∀ i ∈ I, p i ∈ B i) : Set.Pairwise (↑I) (fun i j => IsCoprime (p i) (p j)) := by
  intro i hi j hj hn
  rcases (hB i _ (hp i hi)).2.isCoprime_or_dvd (p j) with hc | hd
  · exact hc
  · have heq := eq_of_prime_dvd (hB i _ (hp i hi)).1 (hB j _ (hp j hj)).1
      (hB j _ (hp j hj)).2 (hB i _ (hp i hi)).2.not_isUnit hd
    exact False.elim (Finset.disjoint_left.mp (hdis i j hn) (hp i hi) (heq.symm ▸ hp j hj))

lemma picks_prod_dvd (I : Finset ι) (p : ι → K[X])
    (hp : ∀ i ∈ I, p i ∈ B i) (G : K[X]) :
    (∏ i ∈ I, p i) ∣ G ↔ ∀ i ∈ I, p i ∣ G := by
  constructor
  · intro h i hi
    exact (Finset.dvd_prod_of_mem p hi).trans h
  · exact Finset.prod_dvd_of_coprime (picks_coprime B hB hdis I p hp)

lemma picks_injective (I : Finset ι) :
    Set.InjOn (fun p : ι → K[X] => ∏ i ∈ I, p i) (choices B I) := by
  intro p hp q hq heq
  dsimp only at heq
  obtain ⟨hp,hpout⟩ := mem_choices.mp hp
  obtain ⟨hq,hqout⟩ := mem_choices.mp hq
  funext i
  by_cases hi : i ∈ I
  · have hd : p i ∣ ∏ j ∈ I, q j := by rw [← heq]; exact Finset.dvd_prod_of_mem p hi
    exact ((band_dvd_product B hB hdis I q hq (hp i hi)).mp hd).2
  · rw [hpout i hi,hqout i hi]

omit hB hdis

def value (isLam : Bool) (G : K[X]) : ℝ :=
  if isLam then (-1 : ℝ) ^ (normalizedFactors G).card
  else if Squarefree G then (-1 : ℝ) ^ (normalizedFactors G).card else 0

lemma value_eq (isLam : Bool) (G : K[X]) : value isLam G =
    (if isLam then (if (normalizedFactors G).card % 2 = 0 then 1 else -1)
    else (if ¬Squarefree G then 0 else if (normalizedFactors G).card % 2 = 0 then 1 else -1)) := by
  cases isLam <;> by_cases h : Squarefree G <;>
    simp [value, h, neg_one_pow_eq_ite, Nat.even_iff]

lemma value_mul {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : IsCoprime a b) (isLam : Bool) :
    value isLam (a*b) = value isLam a * value isLam b := by
  classical
  cases isLam <;> simp only [value, Bool.false_eq_true, ↓reduceIte]
  · rw [normalizedFactors_mul ha hb, Multiset.card_add, pow_add,
      squarefree_mul_iff, and_iff_right hcop.isRelPrime]
    split_ifs <;> simp_all
  · rw [normalizedFactors_mul ha hb, Multiset.card_add, pow_add]

lemma value_irreducible {p : K[X]} (hp : Irreducible p) (isLam : Bool) :
    value isLam p = -1 := by
  classical
  have hc : (normalizedFactors p).card = 1 := by
    rw [normalizedFactors_irreducible hp]
    simp
  cases isLam <;> simp [value, hp.squarefree, hc]

include hB hdis

lemma value_prod (I : Finset ι) (p : ι → K[X])
    (hp : ∀ i ∈ I, p i ∈ B i) (isLam : Bool) :
    value isLam (∏ i ∈ I, p i) = (-1 : ℝ)^I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => cases isLam <;> simp [value]
  | @insert i I hi ih =>
    have hpI : ∀ j ∈ I, p j ∈ B j := fun j hj => hp j (by simp [hj])
    have hpi := hB i _ (hp i (by simp))
    rw [Finset.prod_insert hi, value_mul hpi.2.ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun j hj => (hB j _ (hpI j hj)).2.ne_zero))]
    · rw [value_irreducible hpi.2, ih hpI, Finset.card_insert_of_notMem hi, pow_succ]
      ring
    · apply IsCoprime.prod_right
      intro j hj
      exact picks_coprime B hB hdis (insert i I) p hp (by simp) (by simp [hj])
        (fun he => hi (he ▸ hj))

omit hB hdis

def divisors (B : ι → Finset K[X]) (G : K[X]) (i : ι) : Finset K[X] :=
  (B i).filter (fun p => p ∣ G)

include hB hdis

lemma quotient_data (I : Finset ι) (p : ι → K[X]) (G Q : K[X])
    (hp : ∀ i ∈ I, p i ∈ B i) (hG : G ≠ 0)
    (hsq : ∀ i, ∀ q ∈ B i, ¬q^2 ∣ G)
    (hfac : (∏ i ∈ I, p i) * Q = G) :
    (∀ i ∈ I, (divisors B G i).card = 1 + (divisors B Q i).card) ∧
    (∀ i ∉ I, divisors B G i = divisors B Q i) ∧
    (∀ isLam, value isLam Q = (-1 : ℝ)^I.card * value isLam G) := by
  classical
  have hpn : ∀ i ∈ I, ¬p i ∣ Q := by
    intro i hi hd
    apply hsq i _ (hp i hi)
    rw [← hfac, pow_two]
    exact mul_dvd_mul (Finset.dvd_prod_of_mem p hi) hd
  have hdv : ∀ i (q : K[X]), q ∈ B i →
      (q ∣ G ↔ (i ∈ I ∧ q = p i) ∨ q ∣ Q) := by
    intro i q hq
    rw [← hfac, (hB i q hq).2.prime.dvd_mul,
      band_dvd_product B hB hdis I p hp hq]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have he : divisors B G i = insert (p i) (divisors B Q i) := by
      ext q
      simp only [divisors, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hq,hd⟩
        rcases (hdv i q hq).mp hd with h | h
        · exact Or.inl h.2
        · exact Or.inr ⟨hq,h⟩
      · rintro (rfl | ⟨hq,hd⟩)
        · exact ⟨hp i hi, (hdv i _ (hp i hi)).mpr (Or.inl ⟨hi,rfl⟩)⟩
        · exact ⟨hq,(hdv i _ hq).mpr (Or.inr hd)⟩
    rw [he, Finset.card_insert_of_notMem]
    · omega
    · simpa [divisors, hp i hi] using hpn i hi
  · intro i hi
    ext q
    simp only [divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hq,hd⟩
      exact ⟨hq, (hdv i q hq).mp hd |>.resolve_left (fun h => hi h.1)⟩
    · rintro ⟨hq,hd⟩
      exact ⟨hq,(hdv i q hq).mpr (Or.inr hd)⟩
  · intro isLam
    have ha : (∏ i ∈ I, p i) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr (fun i hi => (hB i _ (hp i hi)).2.ne_zero)
    have hQ : Q ≠ 0 := by intro hz; simp [hz] at hfac; exact hG hfac.symm
    have hc : IsCoprime (∏ i ∈ I, p i) Q := by
      apply IsCoprime.prod_left
      intro i hi
      exact ((hB i _ (hp i hi)).2.isCoprime_or_dvd Q).resolve_right (hpn i hi)
    have he : value isLam G = (-1 : ℝ)^I.card * value isLam Q := by
      rw [← hfac, value_mul ha hQ hc, value_prod B hB hdis I p hp]
    rw [he, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num

lemma filtered_choices (I : Finset ι) (G : K[X]) :
    (choices B I).filter (fun p => (∏ i ∈ I, p i) ∣ G) = choices (divisors B G) I := by
  classical
  ext p
  simp only [Finset.mem_filter, mem_choices]
  constructor
  · rintro ⟨⟨hp,ho⟩,hd⟩
    exact ⟨fun i hi => Finset.mem_filter.mpr ⟨hp i hi,
      (picks_prod_dvd B hB hdis I p hp G).mp hd i hi⟩,ho⟩
  · rintro ⟨hp,ho⟩
    have hpB : ∀ i ∈ I, p i ∈ B i := fun i hi => (Finset.mem_filter.mp (hp i hi)).1
    exact ⟨⟨hpB,ho⟩, (picks_prod_dvd B hB hdis I p hpB G).mpr
      (fun i hi => (Finset.mem_filter.mp (hp i hi)).2)⟩

omit hB hdis

lemma card_choices (I : Finset ι) (G : K[X]) :
    (choices (divisors B G) I).card = ∏ i ∈ I, (divisors B G i).card := by
  classical
  rw [choices, Fintype.card_piFinset]
  simp only [apply_ite (Finset.card), Finset.card_singleton]
  simp [Finset.prod_ite]

def hits (B : ι → Finset K[X]) (G : K[X]) : Finset ι :=
  Finset.univ.filter (fun i => 0 < (divisors B G i).card)

def products (B : ι → Finset K[X]) (I : Finset ι) : Finset K[X] :=
  (choices B I).image (fun p => ∏ i ∈ I, p i)

lemma products_eq (B : ι → Finset K[X]) (I : Finset ι) :
    products B I = @Finset.image (ι → K[X]) K[X] (Classical.decEq _)
      (fun p => ∏ i ∈ I, p i) (choices B I) := by
  unfold products
  congr 1
  exact Subsingleton.elim _ _

def weight (B : ι → Finset K[X]) (k : ℕ) (isLam : Bool) (I : Finset ι) (Q : K[X]) : ℝ :=
  value isLam Q / ((Nat.choose (k + (Finset.univ.filter
    (fun i => i ∉ I ∧ 0 < (divisors B Q i).card)).card) k : ℝ) *
    ∏ i ∈ I, (1 + (divisors B Q i).card : ℕ))

include hB hdis

lemma quotient_weight (I : Finset ι) (p : ι → K[X]) (G : K[X]) (k : ℕ) (isLam : Bool)
    (hp : p ∈ choices (divisors B G) I) (hG : G ≠ 0)
    (hsq : ∀ i, ∀ q ∈ B i, ¬q^2 ∣ G) (hIk : I.card = k) :
    weight B k isLam I (G / ∏ i ∈ I, p i) =
      ((-1 : ℝ)^k * value isLam G) /
        ((Nat.choose (hits B G).card k : ℝ) * ∏ i ∈ I, ((divisors B G i).card : ℝ)) := by
  classical
  obtain ⟨hp,_⟩ := mem_choices.mp hp
  have hpB : ∀ i ∈ I, p i ∈ B i := fun i hi => (Finset.mem_filter.mp (hp i hi)).1
  have hdiv : (∏ i ∈ I, p i) ∣ G := (picks_prod_dvd B hB hdis I p hpB G).mpr
    (fun i hi => (Finset.mem_filter.mp (hp i hi)).2)
  have ha : (∏ i ∈ I, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i hi => (hB i _ (hpB i hi)).2.ne_zero)
  obtain ⟨hc,ho,hval⟩ := quotient_data B hB hdis I p G (G / ∏ i ∈ I, p i)
    hpB hG hsq (EuclideanDomain.mul_div_cancel' ha hdiv)
  have hI : I ⊆ hits B G := by
    intro i hi
    simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.card_pos.mpr ⟨p i,hp i hi⟩
  have hout : (Finset.univ.filter (fun i => i ∉ I ∧
      0 < (divisors B (G / ∏ i ∈ I, p i) i).card)) = hits B G \ I := by
    ext i
    simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hi : i ∈ I
    · simp [hi]
    · rw [ho i hi]
      tauto
  have hcount : k + (hits B G \ I).card = (hits B G).card := by
    rw [Finset.card_sdiff_of_subset hI, ← hIk]
    have := Finset.card_le_card hI
    omega
  unfold weight
  rw [hout,hcount,hval,hIk]
  congr 2
  rw [Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← hc i hi]

lemma row_sum (I : Finset ι) (G : K[X]) (k : ℕ) (isLam : Bool)
    (hG : G ≠ 0) (hsq : ∀ i, ∀ q ∈ B i, ¬q^2 ∣ G) (hIk : I.card = k) :
    (∑ a ∈ (products B I).filter (fun a => a ∣ G), weight B k isLam I (G/a)) =
      if I ⊆ hits B G then ((-1 : ℝ)^k * value isLam G) /
        (Nat.choose (hits B G).card k : ℝ) else 0 := by
  classical
  have hsum : (∑ a ∈ (products B I).filter (fun a => a ∣ G), weight B k isLam I (G/a)) =
      ∑ p ∈ choices (divisors B G) I, weight B k isLam I (G / ∏ i ∈ I, p i) := by
    unfold products
    rw [Finset.filter_image, Finset.sum_image]
    · rw [filtered_choices B hB hdis]
    · intro p hp q hq he
      exact picks_injective B hB hdis I (Finset.mem_filter.mp hp).1
        (Finset.mem_filter.mp hq).1 he
  rw [hsum]
  by_cases hI : I ⊆ hits B G
  · rw [if_pos hI]
    rw [Finset.sum_congr rfl (fun p hp => quotient_weight B hB hdis I p G k isLam hp hG hsq hIk),
      Finset.sum_const, nsmul_eq_mul, card_choices]
    have hpos : (∏ i ∈ I, ((divisors B G i).card : ℝ)) ≠ 0 := by
      apply ne_of_gt
      apply Finset.prod_pos
      intro i hi
      exact_mod_cast (Finset.mem_filter.mp (hI hi)).2
    push_cast
    field_simp
  · rw [if_neg hI]
    apply Finset.sum_eq_zero
    intro p hp
    exfalso
    apply hI
    intro i hi
    simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.card_pos.mpr ⟨p i,(mem_choices.mp hp).1 i hi⟩

lemma extraction (G : K[X]) (k : ℕ) (isLam : Bool)
    (hG : G ≠ 0) (hsq : ∀ i, ∀ q ∈ B i, ¬q^2 ∣ G) (hk : k ≤ (hits B G).card) :
    value isLam G = (-1 : ℝ)^k *
      ∑ I ∈ (Finset.univ : Finset ι).powersetCard k,
        ∑ a ∈ (products B I).filter (fun a => a ∣ G), weight B k isLam I (G/a) := by
  classical
  rw [Finset.sum_congr rfl (fun I hI => row_sum B hB hdis I G k isLam hG hsq
    (Finset.mem_powersetCard.mp hI).2)]
  rw [← Finset.sum_filter]
  have hsets : ((Finset.univ : Finset ι).powersetCard k).filter (fun I => I ⊆ hits B G) =
      (hits B G).powersetCard k := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [hsets, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  have hn : (Nat.choose (hits B G).card k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  have hs : (-1 : ℝ)^k * (-1 : ℝ)^k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  field_simp
  simp [pow_two, hs]

omit hB hdis

lemma determinant_equiv (lam : K) (H a b m k r s : K[X])
    (hl : lam ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : IsCoprime a b) :
    (a ∣ C lam * (m*k-H) ∧ b ∣ C lam * (r*s-H) ∧
      (C lam * (m*k-H))/a = (C lam * (r*s-H))/b) ↔
      b*m*k-a*r*s = H*(b-a) := by
  have hlc : C lam ≠ (0 : K[X]) := by simpa using hl
  have hcross : b * (C lam * (m*k-H)) = a * (C lam * (r*s-H)) ↔
      b*m*k-a*r*s = H*(b-a) := by
    constructor
    · intro he
      have hh : C lam * (b*(m*k-H)-a*(r*s-H)) = 0 := by
        linear_combination he
      have hh' := (mul_eq_zero.mp hh).resolve_left hlc
      linear_combination hh'
    · intro he
      linear_combination C lam * he
  constructor
  · rintro ⟨h1,h2,he⟩
    apply hcross.mp
    have he' := (EuclideanDomain.div_eq_div_iff_mul_eq_mul_of_dvd ha hb h1 h2).mp he
    linear_combination he'
  · intro he
    have hh := hcross.mpr he
    have h1 : a ∣ C lam * (m*k-H) := hc.dvd_of_dvd_mul_left (by rw [hh]; exact dvd_mul_right _ _)
    have h2 : b ∣ C lam * (r*s-H) := hc.symm.dvd_of_dvd_mul_left (by rw [← hh]; exact dvd_mul_right _ _)
    refine ⟨h1,h2,(EuclideanDomain.div_eq_div_iff_mul_eq_mul_of_dvd ha hb h1 h2).mpr ?_⟩
    linear_combination hh

lemma bilinear_cs (n L : ℕ) (c : Fin L → ℝ) (g : Fin n → Fin L → ℂ) (w : Fin n → ℂ)
    (hw : ∀ j, ‖w j‖ ≤ 1) :
    ‖∑ i : Fin L, (c i : ℂ) * ∑ j : Fin n, g j i * w j‖ ^ 2 ≤
      (∑ i, c i ^ 2) * ∑ i, ∑ j₁ : Fin n, ∑ j₂ : Fin n, ‖g j₁ i‖ * ‖g j₂ i‖ := by
  have hn : ‖∑ i : Fin L, (c i : ℂ) * ∑ j : Fin n, g j i * w j‖ ≤
      ∑ i : Fin L, |c i| * ∑ j : Fin n, ‖g j i‖ := by
    calc
      _ ≤ ∑ i : Fin L, ‖(c i : ℂ) * ∑ j : Fin n, g j i * w j‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        calc
          ‖∑ j : Fin n, g j i * w j‖ ≤ ∑ j : Fin n, ‖g j i * w j‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin n, ‖g j i‖ := by
            apply Finset.sum_le_sum
            intro j _
            rw [norm_mul]
            simpa using mul_le_mul_of_nonneg_left (hw j) (norm_nonneg (g j i))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
    (fun i => |c i|) (fun i => ∑ j : Fin n, ‖g j i‖)
  have he : (∑ i : Fin L, (∑ j : Fin n, ‖g j i‖)^2) =
      ∑ i : Fin L, ∑ j₁ : Fin n, ∑ j₂ : Fin n, ‖g j₁ i‖ * ‖g j₂ i‖ := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  simp only [sq_abs, he] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hcs

end
end ExtractAux

theorem Conjectures.TwinPrimes.FqoddExtractAndDetEquiv : (by
  classical
  exact (
  (∀ (K : Type) [Field K] [DecidableEq K] (m₀ Kseg : ℕ) (B : Fin m₀ → Finset (Polynomial K))
    (G : Polynomial K) (isLam : Bool),
    1 ≤ Kseg →
    (∀ i : Fin m₀, ∀ P ∈ B i, P.Monic ∧ Irreducible P) →
    (∀ i j : Fin m₀, i ≠ j → Disjoint (B i) (B j)) →
    G.Monic → G ≠ 0 →
    (∀ i : Fin m₀, ∀ P ∈ B i, ¬(P ^ 2 ∣ G)) →
    let nu : Polynomial K → Fin m₀ → ℕ := fun L i =>
      (@Finset.filter (Polynomial K) (fun P => P ∣ L) (Classical.decPred _) (B i)).card;
    let rCount : Polynomial K → ℕ := fun L =>
      (@Finset.filter (Fin m₀) (fun i => 0 < nu L i) (Classical.decPred _) Finset.univ).card;
    let fVal : Polynomial K → ℝ := fun L =>
      if isLam then (if (UniqueFactorizationMonoid.normalizedFactors L).card % 2 = 0 then 1 else -1)
      else (if ¬Squarefree L then 0 else if (UniqueFactorizationMonoid.normalizedFactors L).card % 2 = 0 then 1 else -1);
    let gammaI : Finset (Fin m₀) → Polynomial K → ℝ := fun I L =>
      fVal L / (((Nat.choose (Kseg + (@Finset.filter (Fin m₀) (fun i => i ∉ I ∧ 0 < nu L i) (Classical.decPred _) Finset.univ).card) Kseg : ℕ) : ℝ) *
        (∏ i ∈ I, ((1 + nu L i : ℕ) : ℝ)));
    let ASet : Finset (Fin m₀) → Finset (Polynomial K) := fun I =>
      @Finset.image (∀ i : Fin m₀, Polynomial K) (Polynomial K) (Classical.decEq _)
        (fun pick => ∏ i ∈ I, pick i)
        (Fintype.piFinset (fun i : Fin m₀ => if i ∈ I then B i else {1}));
    Kseg ≤ rCount G →
    fVal G = ((-1 : ℝ) ^ Kseg) * ∑ I ∈ Finset.powersetCard Kseg (Finset.univ : Finset (Fin m₀)),
      ∑ a ∈ (@Finset.filter (Polynomial K) (fun a => a ∣ G) (Classical.decPred _) (ASet I)), gammaI I (G / a)) ∧
  (∀ (K : Type) [Field K] (lam₀ : K) (H a b m k r s : Polynomial K),
    lam₀ ≠ 0 → a ≠ 0 → b ≠ 0 → IsCoprime a b →
    let GF : Polynomial K → Polynomial K := fun F => Polynomial.C lam₀ * (F - H);
    ((a ∣ GF (m * k) ∧ b ∣ GF (r * s) ∧ GF (m * k) / a = GF (r * s) / b) ↔
     (b * m * k - a * r * s = H * (b - a)))) ∧
  (∀ (n Lc : ℕ) (c : Fin Lc → ℝ) (g : Fin n → Fin Lc → ℂ) (w : Fin n → ℂ),
    (∀ j, ‖w j‖ ≤ 1) →
    ‖∑ i : Fin Lc, (c i : ℂ) * ∑ j : Fin n, g j i * w j‖ ^ 2 ≤
      (∑ i : Fin Lc, c i ^ 2) * ∑ i : Fin Lc, ∑ j₁ : Fin n, ∑ j₂ : Fin n, ‖g j₁ i‖ * ‖g j₂ i‖)
)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ m k B G isLam _hk hB hdis _hmon hG hsq
    dsimp only
    intro hk
    have he := ExtractAux.extraction B hB hdis G k isLam hG hsq
      (by simpa [ExtractAux.hits, ExtractAux.divisors] using hk)
    simp only [ExtractAux.weight, ExtractAux.products_eq, ExtractAux.choices,
      ExtractAux.hits, ExtractAux.divisors, ExtractAux.value_eq, Nat.cast_prod] at he
    convert he using 1 <;> congr!
    all_goals
      congr 1
  · intro K _ lam H a b m k r s hl ha hb hc
    exact ExtractAux.determinant_equiv lam H a b m k r s hl ha hb hc
  · exact ExtractAux.bilinear_cs
