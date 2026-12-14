import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.FieldTheory.Finite.Basic

/-
  Formal proof of L-twin-primes-fqt-derivative-averaging-and-prop2.
  The divisor-congruence and derivative-fiber estimates follow the long-divisor
  argument in Jared Duker Lichtman, TwinGoldFqt, sections 4--5.
  The elementary polynomial support definitions and selected lemmas in the
  FqtBezoutUnitsAndProgressionAvgAux section reuse the accepted community file
  Conjectures.TwinPrimes.FqtBezoutUnitsAndProgressionAvg (commit 37ea8a2a7).
  All proof terms below are checked directly; no cohomological input is used.
-/

namespace FqtBezoutUnitsAndProgressionAvgAux

open scoped BigOperators Classical
open Polynomial Finset

/- Low-coefficient and divisor support lemmas reproduced from the verified
   Conjectures.TwinPrimes.FqtBezoutUnitsAndProgressionAvg at 17d796117,
   with narrowed imports. Original repository license and attribution apply. -/

section Fqt

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def low (d : ℕ) : Finset (Polynomial F) :=
  Finset.univ.image (fun c : Fin d → F =>
    Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val)

noncomputable def mon (d : ℕ) : Finset (Polynomial F) :=
  (low (F := F) d).image (fun f => Polynomial.X ^ d + f)

noncomputable def sel (s : Finset (Polynomial F)) (p : Polynomial F → Prop) :
    Finset (Polynomial F) :=
  @Finset.filter _ p (fun x => Classical.propDecidable (p x)) s

noncomputable def primes (f : Polynomial F) : Finset (Polynomial F) :=
  sel ((Finset.Icc 1 f.natDegree).biUnion (mon (F := F))) (fun P => Irreducible P ∧ P ∣ f)

noncomputable def Λ (f : Polynomial F) : ℝ :=
  (primes f).sum fun P =>
    @ite ℝ (∃ a : ℕ, 1 ≤ a ∧ f = P ^ a) (Classical.propDecidable _) (P.natDegree : ℝ) 0

omit [Fintype F] [DecidableEq F] in
lemma mem_sel {s : Finset (Polynomial F)} {p : Polynomial F → Prop} {x : Polynomial F} :
    x ∈ sel s p ↔ x ∈ s ∧ p x := by
  simp [sel]

omit [Fintype F] [DecidableEq F] in
lemma polyOfVec_coeff {d : ℕ} (c : Fin d → F) (j : ℕ) :
    (Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val).coeff j =
      if h : j < d then c ⟨j, h⟩ else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hj : j < d
  · simp only [hj, dite_true]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      have : j ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, dite_false]
    apply Finset.sum_eq_zero
    intro b _
    have : j ≠ b.val := fun h => hj (h ▸ b.isLt)
    simp [this]

lemma mem_low_iff {d : ℕ} {f : Polynomial F} :
    f ∈ low d ↔ ∀ j ≥ d, f.coeff j = 0 := by
  constructor
  · intro hf j hj
    rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
    rw [polyOfVec_coeff]
    exact dite_eq_right_iff.mpr (fun h => by omega)
  · intro hf
    rw [low, Finset.mem_image]
    refine ⟨fun i => f.coeff i.val, Finset.mem_univ _, ?_⟩
    ext j
    rw [polyOfVec_coeff]
    by_cases hj : j < d
    · simp [hj]
    · simp only [hj, dite_false]
      exact (hf j (by omega)).symm

lemma mem_low_iff_degree_lt {d : ℕ} {f : Polynomial F} :
    f ∈ low d ↔ f.degree < (d : WithBot ℕ) := by
  rw [mem_low_iff]
  constructor
  · intro hf
    by_cases hf0 : f = 0
    · rw [hf0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
    · rw [Polynomial.degree_eq_natDegree hf0]
      norm_cast
      by_contra h
      have hge : d ≤ f.natDegree := Nat.le_of_not_lt h
      exact Polynomial.leadingCoeff_ne_zero.mpr hf0 (hf f.natDegree hge)
  · intro hlt j hj
    exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (by exact_mod_cast hj))

lemma card_low (d : ℕ) : (low (F := F) d).card = (Fintype.card F) ^ d := by
  rw [low, Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ h
    funext i
    have hc := congr_arg (fun p => p.coeff i.val) h
    simp only [polyOfVec_coeff, i.isLt, dite_true] at hc
    exact hc

lemma mem_mon_iff {d : ℕ} {f : Polynomial F} :
    f ∈ mon d ↔ f.Monic ∧ f.natDegree = d := by
  constructor
  · intro hf
    rcases Finset.mem_image.mp hf with ⟨r, hr, rfl⟩
    have hdeg : r.degree < (Polynomial.X ^ d : Polynomial F).degree := by
      rw [Polynomial.degree_X_pow]
      exact mem_low_iff_degree_lt.mp hr
    refine ⟨?_, ?_⟩
    · exact (Polynomial.monic_X_pow d).add_of_left hdeg
    · rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]
  · rintro ⟨hm, hdeg⟩
    rw [mon, Finset.mem_image]
    refine ⟨f - Polynomial.X ^ d, ?_, by ring⟩
    rw [mem_low_iff]
    intro j hj
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    by_cases hjd : j = d
    · subst hjd
      simp [← hdeg, hm.coeff_natDegree]
    · simp only [hjd, ite_false, sub_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma card_mon (d : ℕ) : (mon (F := F) d).card = (Fintype.card F) ^ d := by
  rw [mon, Finset.card_image_of_injective]
  · exact card_low d
  · intro a b h
    exact add_left_cancel h

omit [Fintype F] [DecidableEq F] in
lemma irreducible_natDegree_pos {P : Polynomial F} (hP : Irreducible P) : 1 ≤ P.natDegree := by
  by_contra h
  have h0 : P.natDegree = 0 := by omega
  have hne : P ≠ 0 := hP.ne_zero
  have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
  have hc0 : P.coeff 0 ≠ 0 := by
    intro hc
    apply hne
    rw [hC, hc, map_zero]
  have hu : IsUnit P := by
    rw [hC]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  exact hP.not_isUnit hu

lemma mem_primes_iff {f P : Polynomial F} (hf : f ≠ 0) :
    P ∈ primes f ↔ P.Monic ∧ Irreducible P ∧ P ∣ f := by
  simp only [primes, mem_sel, Finset.mem_biUnion, Finset.mem_Icc, mem_mon_iff]
  constructor
  · rintro ⟨⟨d, ⟨_, _⟩, hPm, _⟩, hPi, hdvd⟩
    exact ⟨hPm, hPi, hdvd⟩
  · rintro ⟨hPm, hPi, hdvd⟩
    refine ⟨⟨P.natDegree, ⟨irreducible_natDegree_pos hPi, Polynomial.natDegree_le_of_dvd hdvd hf⟩,
      hPm, rfl⟩, hPi, hdvd⟩

noncomputable def vp (P f : Polynomial F) : ℕ :=
  Nat.findGreatest (fun a => P ^ a ∣ f) f.natDegree

omit [Fintype F] [DecidableEq F] in
lemma pow_dvd_iff_le_vp {P f : Polynomial F} (hPm : P.Monic) (hPi : Irreducible P) (hf : f ≠ 0)
    (a : ℕ) : P ^ a ∣ f ↔ a ≤ vp P f := by
  have hPdeg : 1 ≤ P.natDegree := irreducible_natDegree_pos hPi
  constructor
  · intro hdvd
    have hle : a ≤ f.natDegree := by
      have := Polynomial.natDegree_le_of_dvd hdvd hf
      rw [Polynomial.natDegree_pow' (by rw [hPm.leadingCoeff]; simp)] at this
      nlinarith
    exact Nat.le_findGreatest hle hdvd
  · intro hle
    have hmax : P ^ vp P f ∣ f :=
      Nat.findGreatest_spec (P := fun a => P ^ a ∣ f) (m := 0) (Nat.zero_le f.natDegree) (by simp)
    exact (pow_dvd_pow P hle).trans hmax

lemma vp_pos_of_mem_primes {P f : Polynomial F} (hf : f ≠ 0) (hP : P ∈ primes f) :
    1 ≤ vp P f := by
  rcases (mem_primes_iff hf).mp hP with ⟨hPm, hPi, hdvd⟩
  exact (pow_dvd_iff_le_vp hPm hPi hf 1).mp (by simpa using hdvd)

lemma mod_mem_low {g : Polynomial F} (hg : g.Monic) (f : Polynomial F) :
    f % g ∈ low g.natDegree := by
  rw [mem_low_iff_degree_lt]
  rw [← Polynomial.degree_eq_natDegree hg.ne_zero]
  exact Polynomial.degree_mod_lt f hg.ne_zero

lemma dvd_sub_iff_mod_eq {g : Polynomial F} (hg : g.Monic) {f b : Polynomial F}
    (hb : b ∈ low g.natDegree) : g ∣ f - b ↔ f % g = b := by
  constructor
  · intro hdvd
    have hdiv : g * (f / g) + f % g = f := EuclideanDomain.div_add_mod f g
    have hdvd2 : g ∣ f % g - b := by
      have : f % g - b = (f - b) - g * (f / g) := by linear_combination hdiv
      rw [this]
      exact dvd_sub hdvd (dvd_mul_right g _)
    by_contra hne
    have hne' : f % g - b ≠ 0 := sub_ne_zero.mpr hne
    have hle : g.degree ≤ (f % g - b).degree := Polynomial.degree_le_of_dvd hdvd2 hne'
    have hlt1 : (f % g).degree < g.degree := Polynomial.degree_mod_lt f hg.ne_zero
    have hlt2 : b.degree < g.degree := by
      rw [Polynomial.degree_eq_natDegree hg.ne_zero]
      exact mem_low_iff_degree_lt.mp hb
    have hlt : (f % g - b).degree < g.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hlt1 hlt2)
    exact not_lt_of_ge hle hlt
  · intro heq
    have hdiv : g * (f / g) + f % g = f := EuclideanDomain.div_add_mod f g
    refine ⟨f / g, ?_⟩
    rw [← heq]
    linear_combination -hdiv

end Fqt
end FqtBezoutUnitsAndProgressionAvgAux

noncomputable section
namespace DerSigns
open scoped Classical
open Finset Polynomial UniqueFactorizationMonoid FqtBezoutUnitsAndProgressionAvgAux
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
def ord (P D : F[X]) : ℕ :=
  (@Finset.filter ℕ (fun k => P ^ k ∣ D) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D.natDegree)).card

omit [Fintype F] in
lemma ord_count {P D : F[X]} (hm : P.Monic) (hi : Irreducible P) (hd : D ≠ 0) :
    ord P D = (normalizedFactors D).count P := by
  have hn := (normalize_eq_self_iff_monic hm.ne_zero).mpr hm
  have he : (normalizedFactors D).count P = vp P D := by
    apply count_normalizedFactors_eq hi hn ((pow_dvd_iff_le_vp hm hi hd _).mpr le_rfl)
    rw [pow_dvd_iff_le_vp hm hi hd]; omega
  have hle : vp P D ≤ D.natDegree := Nat.findGreatest_le _
  rw [he,ord]
  have eq : (@Finset.filter ℕ (fun k => P ^ k ∣ D) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D.natDegree)) =
      Finset.Icc 1 (vp P D) := by
    ext k
    rw [mem_filter, mem_Icc, mem_Icc, pow_dvd_iff_le_vp hm hi hd]; omega
  rw [eq, Nat.card_Icc]; omega

omit [Fintype F] in
lemma ord_spec {P D : F[X]} (hm : P.Monic) (hi : Irreducible P) (hd : D ≠ 0) (k : ℕ) :
    P^k ∣ D ↔ k ≤ ord P D := by
  rw [ord_count hm hi hd, pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hi hd,
    (normalize_eq_self_iff_monic hm.ne_zero).mpr hm, ENat.natCast_le_natCast]

omit [Fintype F] in
lemma half_pow {P a b : F[X]} {e : ℕ} (hp : Prime P) (he : 1 ≤ e)
    (h : P^(2*e-1) ∣ a*b) : P^e ∣ a ∨ P^e ∣ b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [pow_dvd_iff_le_emultiplicity,emultiplicity_mul hp,
      emultiplicity_eq_count_normalizedFactors hp.irreducible ha,
      emultiplicity_eq_count_normalizedFactors hp.irreducible hb,← Nat.cast_add, ENat.natCast_le_natCast] at h
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
      emultiplicity_eq_count_normalizedFactors hp.irreducible ha,
      emultiplicity_eq_count_normalizedFactors hp.irreducible hb,ENat.natCast_le_natCast,ENat.natCast_le_natCast]
  omega

lemma signs {Q A G R : F[X]} {a : F} (hq : Q.Monic) (hs : Squarefree (A * G)) (ha : a ≠ 0)
    {Y₀ Y : F[X]} (h₀ : Q ^ 2 ∣ C a * A * G * Y₀ ^ 2 - R)
    (hY : Q ^ 2 ∣ C a * A * G * Y ^ 2 - R) {P : F[X]} (hP : P ∈ primes Q) :
    P ^ ord P Q ∣ Y - Y₀ ∨ P ^ ord P Q ∣ Y + Y₀ := by
  obtain ⟨hm,hi,hD⟩ := (mem_primes_iff hq.ne_zero).mp hP
  have he : 1 ≤ ord P Q := (ord_spec hm hi hq.ne_zero 1).mp (by simpa using hD)
  apply half_pow hi.prime he
  have hs' : Q^2 ∣ (A*G)*((Y-Y₀)*(Y+Y₀)) := by
    have ht : Q^2 ∣ C a * ((A*G)*((Y-Y₀)*(Y+Y₀))) := by
      convert dvd_sub hY h₀ using 1
      ring
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)).dvd_mul_left.mp ht
  apply hs.pow_dvd_of_squarefree_of_pow_succ_dvd_mul_right hi.prime
  rw [show 2*ord P Q-1+1=ord P Q*2 by omega,pow_mul]
  exact (pow_dvd_pow_of_dvd ((ord_spec hm hi hq.ne_zero _).mpr le_rfl) 2).trans hs'

lemma lift_powers {Q Z : F[X]} (hq : Q.Monic)
    (h : ∀ P ∈ primes Q, P^ord P Q ∣ Z) : Q ∣ Z := by
  by_cases hz : Z=0
  · simp [hz]
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hq.ne_zero hz, Multiset.le_iff_count]
  intro P
  by_cases hP : P ∈ normalizedFactors Q
  · obtain ⟨hi,hm,hD⟩ := (Polynomial.mem_normalizedFactors_iff hq.ne_zero).mp hP
    have he := (ord_spec hm hi hz _).mp (h P ((mem_primes_iff hq.ne_zero).mpr ⟨hm,hi,hD⟩))
    simpa only [ord_count hm hi hz,ord_count hm hi hq.ne_zero] using he
  · simp [Multiset.count_eq_zero_of_notMem hP]

omit [Fintype F] [DecidableEq F] in
lemma quotient_eq {Q Y Z : F[X]} (hq : Q.Monic) (hh : Y /ₘ Q = Z /ₘ Q) (hd : Q ∣ Y-Z) :
    Y = Z := by
  by_contra he
  have hdeg := degree_le_of_dvd hd (sub_ne_zero.mpr he)
  have hs : Y-Z = Y %ₘ Q - Z %ₘ Q := by
    have hY := modByMonic_add_div Y Q
    rw [hh] at hY
    linear_combination (modByMonic_add_div Z Q) - hY
  rw [hs] at hdeg
  exact (not_lt_of_ge hdeg) (lt_of_le_of_lt (degree_sub_le _ _)
    (max_lt (degree_modByMonic_lt _ hq) (degree_modByMonic_lt _ hq)))

lemma short_quotient {Q Y : F[X]} (hq : Q.Monic) (L : ℕ)
    (hY : Y ∈ low (Q.natDegree+L+1)) : Y /ₘ Q ∈ low (L+1) := by
  apply mem_low_iff.mpr
  intro j hj
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_divByMonic Y hq]
  have he : Y.natDegree < Q.natDegree+L+1 := by
    by_cases hz : Y=0
    · simp [hz]
    · have hd := mem_low_iff_degree_lt.mp hY
      rw [degree_eq_natDegree hz] at hd
      exact_mod_cast hd
  omega

lemma signed_card {Q A G R : F[X]} {a : F} (hq : Q.Monic) (hs : Squarefree (A * G))
    (ha : a ≠ 0) (L : ℕ) :
    (sel (low (Q.natDegree+L+1)) (fun y => Q^2 ∣ C a*A*G*y^2-R)).card ≤
      2^(primes Q).card * (Fintype.card F)^(L+1) := by
  let S := sel (low (Q.natDegree+L+1)) (fun y => Q^2 ∣ C a*A*G*y^2-R)
  by_cases hx : S.Nonempty
  · obtain ⟨y₀,h₀⟩ := hx
    let bits := fun y : F[X] => sel (primes Q) (fun P => P^ord P Q ∣ y-y₀)
    let T := (primes Q).powerset ×ˢ low (F:=F) (L+1)
    have hcard : T.card = 2^(primes Q).card * (Fintype.card F)^(L+1) := by
      unfold T
      rw [card_product, card_powerset, card_low]
    rw [← hcard]
    apply Finset.card_le_card_of_injOn (fun y => (bits y,y /ₘ Q))
    · intro y hy
      rw [Finset.mem_coe,mem_product,mem_powerset]
      exact ⟨fun _ hp => (mem_sel.mp hp).1,short_quotient hq L (mem_sel.mp hy).1⟩
    · intro y hy z hz he
      have hv : bits y = bits z := congrArg Prod.fst he
      apply quotient_eq hq (congrArg Prod.snd he)
      apply lift_powers hq
      intro P hP
      have heq : P^ord P Q ∣ y-y₀ ↔ P^ord P Q ∣ z-y₀ := by
        have hs' : P ∈ bits y ↔ P ∈ bits z := by rw [hv]
        simpa only [bits, mem_sel, hP,true_and] using hs'
      by_cases h : P^ord P Q ∣ y-y₀
      · simpa using dvd_sub h (heq.mp h)
      · have h₀' := (mem_sel.mp h₀).2
        have hy' := (signs hq hs ha h₀' (mem_sel.mp hy).2 hP).resolve_left h
        have hz' := (signs hq hs ha h₀' (mem_sel.mp hz).2 hP).resolve_left (mt heq.mpr h)
        simpa using dvd_sub hy' hz'
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hx,card_empty]
    exact Nat.zero_le _

theorem signs_part {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (Q A G R : F[X]) (a : F) (L : ℕ) (hq : Q.Monic) (hs : Squarefree (A*G)) (ha : a ≠ 0) :
    let sol := fun Y : F[X] => Q ^ 2 ∣ C a * A * G * Y ^ 2 - R
    (∀ Y₀ Y, sol Y₀ → sol Y → ∀ P ∈ primes Q,
      P ^ ord P Q ∣ Y - Y₀ ∨ P ^ ord P Q ∣ Y + Y₀) ∧
    (sel (low (Q.natDegree + L + 1)) sol).card ≤ 2 ^ (primes Q).card * (Fintype.card F) ^ (L + 1) :=
  ⟨fun _ _ h0 hy _ hp => signs hq hs ha h0 hy hp, signed_card hq hs ha L⟩

end DerSigns
end

noncomputable section
namespace DerSigns
open scoped Classical
open Finset Polynomial UniqueFactorizationMonoid FqtBezoutUnitsAndProgressionAvgAux
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def radP (T S : F[X]) : F[X] :=
  (sel (primes T) (fun P => ¬ P ∣ S ∧ Odd (ord P T))).prod id

def D (Q u y : F[X]) : F[X] := Q^2 * y + Q * u.derivative - Q.derivative * u
def rad (Q u h y : F[X]) := radP (D Q u y) (Q*h)
def mass (Q u h y : F[X]) := (Fintype.card F : ℝ) ^ (-((rad Q u h y).natDegree : ℤ))
def loss (Q h : F[X]) := (2 : ℝ) ^ ((primes (Q*h)).card + (primes Q).card)
def budget (Q h : F[X]) (d : ℕ) :=
  let x := (Fintype.card F : ℝ)
  ((2 : ℝ) * ((Q.natDegree : ℝ)+d)+1)*(x-1)*x*loss Q h*x^((d:ℝ)/2)

lemma odd_part {T S Y A : F[X]} (ht : T ≠ 0) (hs : S ≠ 0)
    (he : Y^2*A=T) (ha : Squarefree A) :
    ∃ U ∈ (primes S).powerset,
      C A.leadingCoeff * (radP T S * U.prod id) = A := by
  have hn : Y^2*A ≠ 0 := by rwa [he]
  have hy := left_ne_zero_of_mul hn
  have h0 := right_ne_zero_of_mul hn
  have hnd := (squarefree_iff_nodup_normalizedFactors h0).mp ha
  let V := (normalizedFactors A).toFinset
  let p := fun P : F[X] => ¬ P ∣ S
  have hh : sel (primes T) (fun P => ¬ P ∣ S ∧ Odd (ord P T)) = V.filter p := by
    ext P
    rw [mem_sel, mem_filter, mem_primes_iff ht]
    have hv : P ∈ V ↔ P ∈ normalizedFactors A := Multiset.mem_toFinset
    have he' : P ∈ normalizedFactors A ↔ Irreducible P ∧ P.Monic ∧ P ∣ A :=
      Polynomial.mem_normalizedFactors_iff h0
    have hodd (hm : P.Monic) (hi : Irreducible P) :
        Odd (ord P T) ↔ P ∈ normalizedFactors A := by
      rw [ord_count hm hi ht, ← he, normalizedFactors_mul hy h0, normalizedFactors_pow,
        Multiset.count_add,Multiset.count_nsmul]
      by_cases hp : P ∈ normalizedFactors A
      · rw [Multiset.count_eq_one_of_mem hnd hp,iff_true_intro hp,iff_true]
        exact ⟨_,rfl⟩
      · rw [Multiset.count_eq_zero_of_notMem hp,iff_false_intro hp]
        simp
    rw [hv]
    constructor
    · rintro ⟨⟨hm,hi,_⟩,hp,ho⟩
      exact ⟨(hodd hm hi).mp ho,hp⟩
    · rintro ⟨hP,hp⟩
      obtain ⟨hi,hm,hd⟩ := he'.mp hP
      exact ⟨⟨hm,hi,hd.trans (he ▸ dvd_mul_left _ _)⟩,hp,(hodd hm hi).mpr hP⟩
  refine ⟨V.filter (fun P => ¬ p P),mem_powerset.mpr ?_,?_⟩
  · intro P hP
    obtain ⟨hv,hp⟩ := mem_filter.mp hP
    obtain ⟨hi,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff h0).mp (Multiset.mem_toFinset.mp hv)
    exact (mem_primes_iff hs).mpr ⟨hm,hi,not_not.mp hp⟩
  · rw [radP, hh, prod_filter_mul_prod_filter_not, prod_eq_multiset_prod, Multiset.map_id]
    unfold V
    rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hnd,leadingCoeff_mul_prod_normalizedFactors]

lemma split_square {T S : F[X]} (ht : T ≠ 0) (hs : S ≠ 0) :
    ∃ a : F, a ≠ 0 ∧ ∃ U ∈ (primes S).powerset, ∃ Y : F[X],
    Squarefree (radP T S * U.prod id) ∧ C a * radP T S * U.prod id * Y^2 = T := by
  obtain ⟨Y,A,he,ha⟩ := exists_sq_mul_squarefree T
  have ha0 : A ≠ 0 := right_ne_zero_of_mul (by rwa [he] : Y^2*A ≠ 0)
  obtain ⟨U,hU,hu⟩ := odd_part ht hs he ha
  refine ⟨A.leadingCoeff,leadingCoeff_ne_zero.mpr ha0,U,hU,Y,?_,?_⟩
  · exact ha.squarefree_of_dvd ⟨_,hu.symm.trans (mul_comm _ _)⟩
  · rw [mul_assoc (C A.leadingCoeff),hu,mul_comm,he]

lemma radP_monic {T : F[X]} (ht : T ≠ 0) (S : F[X]) : (radP T S).Monic := by
  apply monic_prod_of_monic
  intro P hP
  exact ((mem_primes_iff ht).mp (mem_sel.mp hP).1).1

lemma deg_bound {Q u y : F[X]} {d : ℕ} (hu : u=0 ∨ u.natDegree < Q.natDegree)
    (hy : y ∈ low d) : (D Q u y).natDegree ≤ 2*Q.natDegree+d := by
  have hu' : u.natDegree ≤ Q.natDegree := by
    rcases hu with rfl|hu
    · simp
    · omega
  have hy' : y.natDegree ≤ d := by
    by_cases hz : y=0
    · simp [hz]
    · have hd := mem_low_iff_degree_lt.mp hy
      rw [degree_eq_natDegree hz] at hd
      exact le_of_lt (by exact_mod_cast hd)
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))) (natDegree_mul_le.trans ?_))
  · rw [natDegree_pow]; omega
  · have := natDegree_derivative_le u; omega
  · have := natDegree_derivative_le Q; omega

lemma deg_halves {A Y T : F[X]} {n d : ℕ} (ht : T ≠ 0) (he : A*Y^2=T)
    (hd : T.natDegree ≤ 2*n+d) : Y ∈ low (n+d/2+1) := by
  have h0 : A*Y^2 ≠ 0 := by rwa [he]
  rw [← he, natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), natDegree_pow] at hd
  apply mem_low_iff.mpr
  intro j hj
  apply coeff_eq_zero_of_natDegree_lt
  omega

lemma deg_rad {Q u h y : F[X]} {d : ℕ} (hq : Q.Monic) (hh : h ≠ 0)
    (hu : u=0 ∨ u.natDegree < Q.natDegree) (hy : y ∈ low d) (ht : D Q u y ≠ 0) :
    (rad Q u h y).natDegree ≤ 2*(Q.natDegree+d) := by
  obtain ⟨a,_,U,_,Y,_,he⟩ := split_square ht (mul_ne_zero hq.ne_zero hh)
  have hd : rad Q u h y ∣ D Q u y := he ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  exact (natDegree_le_of_dvd hd ht).trans ((deg_bound hu hy).trans (by omega))

omit [Fintype F] [DecidableEq F] in
lemma d_inj {Q u : F[X]} (hq : Q.Monic) : Function.Injective (D Q u) := by
  intro y z he
  exact mul_left_cancel₀ (pow_ne_zero 2 hq.ne_zero) (add_right_cancel (sub_left_inj.mp he))

lemma count_A {Q u h : F[X]} {d : ℕ} (hq : Q.Monic) (hh : h ≠ 0)
    (hu : u=0 ∨ u.natDegree < Q.natDegree) (A : F[X]) :
    ((sel (low d) (fun y => D Q u y ≠ 0)).filter (fun y => rad Q u h y = A)).card ≤
    (Fintype.card F-1) * 2^(primes (Q*h)).card * (2^(primes Q).card * (Fintype.card F)^(d/2+1)) := by
  let S := (sel (low d) (fun y => D Q u y ≠ 0)).filter (fun y => rad Q u h y = A)
  let T := ((Finset.univ : Finset F).erase 0) ×ˢ (primes (Q*h)).powerset
  let r := Q * u.derivative - Q.derivative * u
  let sol := fun z : F × Finset F[X] =>
    if Squarefree (A * z.2.prod id) then (sel (low (Q.natDegree+d/2+1))
      (fun Y => Q^2 ∣ C z.1 * A * z.2.prod id * Y^2 - r)).image
        (fun Y => C z.1 * A * z.2.prod id * Y^2) else ∅
  have hc : T.card = (Fintype.card F-1) * 2^(primes (Q*h)).card := by
    simp [T,card_erase_of_mem]
  rw [← hc]
  refine le_trans (le_of_eq (card_image_of_injective S (d_inj (u:=u) hq)).symm)
    ((card_le_card (t:=T.biUnion sol) ?_).trans ((card_biUnion_le).trans ?_))
  · intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,hA⟩ := mem_filter.mp hy
    obtain ⟨hl,hne⟩ := mem_sel.mp hs
    obtain ⟨a,ha,U,hU,Y,hsq,he⟩ := split_square hne (mul_ne_zero hq.ne_zero hh)
    change radP (D Q u y) (Q*h) = A at hA
    rw [hA] at hsq he
    refine mem_biUnion.mpr ⟨(a,U),mem_product.mpr ⟨mem_erase.mpr ⟨ha,mem_univ _⟩,hU⟩,?_⟩
    dsimp only [sol]
    rw [ite_eq_left hsq]
    refine mem_image.mpr ⟨Y,mem_sel.mpr ⟨deg_halves hne he (deg_bound hu hl),?_⟩,he⟩
    rw [he]
    refine ⟨y,?_⟩
    unfold D r
    ring
  · rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    obtain ⟨ha,_⟩ := mem_erase.mp (mem_product.mp hz).1
    dsimp only [sol]
    split
    · exact card_image_le.trans (signed_card hq ‹Squarefree _› ha (d/2))
    · simp

lemma mass_bound {Q u h : F[X]} (d : ℕ) (hq : Q.Monic) (hh : h ≠ 0)
    (hu : u=0 ∨ u.natDegree < Q.natDegree) :
    (sel (low d) (fun y => D Q u y ≠ 0)).sum (mass Q u h) ≤ budget Q h d := by
  let q := Fintype.card F
  let x : ℝ := q
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hq1
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  let S := sel (low d) (fun y => D Q u y ≠ 0)
  let m := 2*(Q.natDegree+d)+1
  let T := (range m).biUnion (mon (F:=F))
  let N := (q-1)*2^(primes (Q*h)).card*(2^(primes Q).card*q^(d/2+1))
  have hmap : ∀ y ∈ S, rad Q u h y ∈ T := by
    intro y hy
    obtain ⟨hl,hn⟩ := mem_sel.mp hy
    refine mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (deg_rad (h:=h) hq hh hu hl hn)),?_⟩
    exact mem_mon_iff.mpr ⟨radP_monic hn _,rfl⟩
  have hb : ∀ A ∈ T, (∑ y ∈ S with rad Q u h y=A, mass Q u h y) ≤
      N * x^(-(A.natDegree:ℤ)) := by
    intro A _
    trans ∑ _y ∈ S with rad Q u h _y=A, x^(-(A.natDegree:ℤ))
    · apply le_of_eq
      refine sum_congr rfl fun y hy => ?_
      rw [mass,(mem_filter.mp hy).2]
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_A (d:=d) hq hh hu A)) (by positivity)
  have hpair : Set.PairwiseDisjoint (↑(range m)) (mon (F:=F)) := by
    intro i _ j _ hne
    exact disjoint_left.mpr fun a hi hj =>
      hne ((mem_mon_iff.mp hi).2.symm.trans (mem_mon_iff.mp hj).2)
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (sum_le_sum hb).trans ?_
  unfold T
  rw [sum_biUnion hpair]
  trans ∑ _i ∈ range m, (N:ℝ)
  · refine sum_le_sum fun i _ => ?_
    trans ∑ _a ∈ mon (F:=F) i, (N:ℝ)*x^(-(i:ℤ))
    · exact le_of_eq (sum_congr rfl fun a ha => by rw [(mem_mon_iff.mp ha).2])
    · rw [sum_const, nsmul_eq_mul, card_mon, Nat.cast_pow]
      change x^i * ((N:ℝ)*x^(-(i:ℤ))) ≤ (N:ℝ)
      rw [zpow_neg,zpow_natCast]
      exact le_of_eq (by field_simp)
  · rw [sum_const,nsmul_eq_mul,card_range]
    have hpow : x^(d/2) ≤ x^((d:ℝ)/2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by
        rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
        exact_mod_cast (Nat.div_mul_le_self d 2))
    have hloss : 0 ≤ loss Q h := by unfold loss; positivity
    trans (m:ℝ) * (x-1) * x * loss Q h * x^(d/2)
    · apply le_of_eq
      dsimp only [N,loss]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq1]
      push_cast
      rw [pow_succ, pow_add]
      change _ = (m:ℝ) * ((q:ℝ)-1) * (q:ℝ) * _ * (q:ℝ)^(d/2)
      ring
    · have hsub : 0 ≤ x-1 := sub_nonneg.mpr hx1
      have hm : (m:ℝ) = 2*((Q.natDegree:ℝ)+d)+1 := by dsimp [m]; push_cast; ring
      rw [hm]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)

end DerSigns
end

/-! Counting derivative fibres by retaining precisely the exponents
not divisible by the characteristic. The source coefficient lemma is
adapted from FqtBezoutUnitsAndProgressionAvgAux.polyOfVec_coeff. -/
namespace FqtGauss
open Finset Polynomial
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def low (d : ℕ) : Finset (Polynomial F) :=
  Finset.univ.image (fun c : Fin d → F =>
    Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val)

def mon (d : ℕ) : Finset (Polynomial F) :=
  (low (F := F) d).image (fun f => Polynomial.X ^ d + f)

def active (p d : ℕ) := (range d).filter fun i => ¬ p ∣ i

theorem card_active {p : ℕ} (hp : 0 < p) (d : ℕ) :
    (active p d).card = d - (d+p-1)/p := by
  have hcount : ((range d).filter fun i => p ∣ i).card = (d+p-1)/p := by
    cases d with
    | zero =>
      rw [zero_add, Nat.div_eq_of_lt (by omega : p-1 < p)]
      simp
    | succ n =>
      have he : ((range n.succ).filter fun i => p ∣ i) =
          insert 0 ((range n.succ).filter fun i => i ≠ 0 ∧ p ∣ i) := by
        ext i
        by_cases hi : i = 0
        · simp [hi]
        · simp [hi]
      rw [he, card_insert_of_notMem (by simp), Nat.card_multiples',
        show n.succ+p-1 = n+p by omega, Nat.add_div_right _ hp]
  have h := card_filter_add_card_filter_not (s:=range d) (fun i => p ∣ i)
  rw [hcount, card_range] at h
  unfold active
  omega

omit [Fintype F] [DecidableEq F] in
theorem vector_coeff {d : ℕ} (c : Fin d → F) (j : ℕ) :
    (Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val).coeff j =
      if h : j < d then c ⟨j, h⟩ else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hj : j < d
  · simp only [hj, dite_true]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      have : j ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, dite_false]
    apply Finset.sum_eq_zero
    intro b _
    have : j ≠ b.val := fun h => hj (h ▸ b.isLt)
    simp [this]

def derivVec {d : ℕ} (c : Fin d → F) : Polynomial F :=
  derivative (X^d + ∑ i : Fin d, C (c i) * X ^ i.val)

def restrict {d : ℕ} (c : Fin d → F) (i : ↥(active (ringChar F) d)) : F :=
  c ⟨i.val, mem_range.mp (mem_filter.mp i.property).1⟩

omit [Fintype F] [DecidableEq F] in
theorem derivVec_eq_iff {d : ℕ} (a b : Fin d → F) :
    derivVec a = derivVec b ↔ restrict a = restrict b := by
  have hc (c : Fin d → F) (n : ℕ) :
      (derivVec c).coeff n =
       ((X^d : Polynomial F).coeff (n+1) +
       (if h : n+1 < d then c ⟨n+1,h⟩ else 0)) * ((n+1:ℕ):F) := by
    rw [derivVec, coeff_derivative, coeff_add, vector_coeff, Nat.cast_add, Nat.cast_one]
  constructor
  · intro h
    funext i
    obtain ⟨j,hj⟩ := i
    obtain ⟨hjd,hp⟩ := mem_filter.mp hj
    have ht := mem_range.mp hjd
    have hne : (j : F) ≠ 0 := fun hz => hp ((CharP.cast_eq_zero_iff F (ringChar F) j).mp hz)
    cases j with
    | zero => exact (hne (Nat.cast_zero)).elim
    | succ n =>
      have hh := congrArg (fun f : Polynomial F => f.coeff n) h
      simp only [hc, ht, dite_true] at hh
      exact add_left_cancel (mul_right_cancel₀ hne hh)
  · intro h
    ext n
    rw [hc, hc]
    by_cases hp : ringChar F ∣ n+1
    · rw [(CharP.cast_eq_zero_iff F (ringChar F) (n+1)).mpr hp, mul_zero, mul_zero]
    by_cases ht : n+1 < d
    · have hh := congrFun h ⟨n+1, mem_filter.mpr ⟨mem_range.mpr ht, hp⟩⟩
      have he : a ⟨n+1,ht⟩ = b ⟨n+1,ht⟩ := hh
      simp only [ht, dite_true, he]
    · simp only [ht, dite_false]

variable (F) in
theorem card_fibers (d : ℕ) :
    ((mon (F := F) d).image Polynomial.derivative).card =
      Fintype.card F ^ (d - (d + ringChar F - 1) / ringChar F) := by
  let S := active (ringChar F) d
  let fill : (↥S → F) → Fin d → F :=
    fun f i => if h : i.val ∈ S then f ⟨i.val,h⟩ else 0
  have inv (f : ↥S → F) : restrict (fill f) = f := by
    funext i
    change (if h : i.val ∈ S then f ⟨i.val,h⟩ else 0) = f i
    rw [dite_eq_left i.property]
  have eq : ((mon (F:=F) d).image Polynomial.derivative) =
      (univ : Finset (↥S → F)).image (fun f => derivVec (fill f)) := by
    ext y
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      obtain ⟨c,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨restrict c, mem_univ _, (derivVec_eq_iff _ _).mpr (inv _)⟩
    · intro h
      obtain ⟨f,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨_, mem_image.mpr ⟨_, mem_image.mpr ⟨fill f, mem_univ _, rfl⟩, rfl⟩, rfl⟩
  have inj : Function.Injective (fun f : ↥S → F => derivVec (fill f)) := by
    intro a b h
    exact (inv a).symm.trans (((derivVec_eq_iff _ _).mp h).trans (inv b))
  have hp : 0 < ringChar F := (CharP.char_is_prime F (ringChar F)).pos
  rw [eq, card_image_of_injective _ inj, card_univ, Fintype.card_fun, Fintype.card_coe]
  unfold S
  rw [card_active hp]

theorem fibers_subset_low (d : ℕ) :
    ((mon (F:=F) d).image Polynomial.derivative) ⊆ low d := by
  intro y hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  obtain ⟨c,_,rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨fun i => (derivVec c).coeff i.val, mem_univ _, ?_⟩
  ext j
  rw [vector_coeff]
  by_cases hj : j < d
  · rw [dite_eq_left hj]
    rfl
  · rw [dite_eq_right hj, coeff_derivative, coeff_add, vector_coeff, coeff_X_pow]
    have hn : j+1 ≠ d := by omega
    have hnd : ¬ j+1 < d := by omega
    simp [hn, hnd]

theorem width_le {p : ℕ} (hp : 0 < p) (d : ℕ) : (d+p-1)/p ≤ d := by
  rw [Nat.div_le_iff_le_mul_add_pred hp]
  have h : d ≤ p*d := Nat.le_mul_of_pos_left d hp
  omega

end
end FqtGauss

namespace FqtGauss
open Finset Polynomial
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def sel (s : Finset (Polynomial F)) (p : Polynomial F → Prop) :
    Finset (Polynomial F) :=
  @Finset.filter _ p (fun x => Classical.propDecidable (p x)) s

omit [Fintype F] [DecidableEq F] in
theorem sel_eq (s : Finset (Polynomial F)) (p : Polynomial F → Prop) [DecidablePred p] :
    sel s p = s.filter p := by
  unfold sel
  exact congrArg (fun D : DecidablePred p => @Finset.filter _ p D s) (Subsingleton.elim _ _)

variable (F) in
theorem sum_fibers (d : ℕ) (D : Polynomial F → Polynomial F) (mass : Polynomial F → ℝ)
    (budget ε : ℝ) (hmass_nonneg : ∀ y, 0 ≤ mass y)
    (hmass : (sel (low d) (fun y => D y ≠ 0)).sum mass ≤ budget) :
    ∀ (U : Polynomial F → ℝ) (E : ℝ), 0 ≤ E →
      let x := (Fintype.card F : ℝ)
      let t := (d + ringChar F - 1) / ringChar F
      let fibers := (mon d).image Polynomial.derivative
      let total := fun y : Polynomial F => (sel (mon d) (fun W => W.derivative = y)).sum U
      (∀ y ∈ fibers, D y = 0 → total y = 0) →
      (∀ y ∈ fibers, D y ≠ 0 →
        |total y| ≤ x ^ t * (mass y + E * x ^ (-ε * (t : ℝ)))) →
      |(mon d).sum U| ≤ x ^ t * budget + E * x ^ ((d : ℝ) - ε * (t : ℝ)) := by
  intro U E hE x t fibers total hzero hbound
  have hx : 0 < x := Nat.cast_pos.mpr Fintype.card_pos
  have ht : t ≤ d := width_le (CharP.char_is_prime F (ringChar F)).pos d
  have hc : (fibers.card : ℝ) = x^(d-t) := by
    unfold fibers
    rw [card_fibers]
    exact Nat.cast_pow _ _
  have eqsum : (mon d).sum U = fibers.sum total := by
    have hmap (W : Polynomial F) (hW : W ∈ mon d) : W.derivative ∈ fibers :=
      mem_image_of_mem Polynomial.derivative hW
    have hh := sum_fiberwise_of_maps_to (g:=Polynomial.derivative) hmap U
    simp only [total, sel_eq]
    exact hh.symm
  let M (y : Polynomial F) : ℝ := if D y ≠ 0 then mass y else 0
  have hM : fibers.sum M ≤ budget := by
    have he : fibers.sum M = (sel fibers (fun y => D y ≠ 0)).sum mass := by
      rw [sel_eq, sum_filter]
    rw [he, sel_eq]
    rw [sel_eq] at hmass
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) hmass
    · intro y hy
      obtain ⟨hyf,hy0⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨fibers_subset_low d hyf, hy0⟩
    · intro y _ _
      exact hmass_nonneg y
  have single (y : Polynomial F) (hy : y ∈ fibers) :
      |total y| ≤ x^t * (M y + E * x^(-ε * (t:ℝ))) := by
    by_cases h : D y = 0
    · rw [hzero y hy h, abs_zero]
      simp only [M, h, ne_eq, not_true_eq_false, ite_false, zero_add]
      positivity
    · simpa only [M, ite_eq_left h] using hbound y hy h
  have err : x^t * ((fibers.card:ℝ) * (E * x^(-ε * (t:ℝ)))) =
      E * x^((d:ℝ)-ε*(t:ℝ)) := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_natCast, Nat.cast_sub ht]
    calc
      _ = E * ((x^(t:ℝ) * x^((d:ℝ)-(t:ℝ))) * x^(-ε*(t:ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx,
          show (t:ℝ) + ((d:ℝ)-(t:ℝ)) + -ε*(t:ℝ) = (d:ℝ)-ε*(t:ℝ) by ring]
  rw [eqsum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum single).trans ?_)
  rw [← Finset.mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_add, err]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hM (pow_nonneg hx.le _)) _

end
end FqtGauss

/-! An explicit uniform small-factor cutoff. Only distinct factors
appear; multiplicities can only increase the sum of the degrees. -/
namespace FqtGauss
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open UniqueFactorizationMonoid
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem degree_sum_le {f : F[X]} (hf : f ≠ 0) :
    (∑ P ∈ primes f, P.natDegree) ≤ f.natDegree := by
  have h : (primes f).val ≤ normalizedFactors f := by
    rw [Multiset.le_iff_subset (primes f).nodup]
    intro P hP
    obtain ⟨hm,hi,hd⟩ := (mem_primes_iff hf).mp hP
    exact (Polynomial.mem_normalizedFactors_iff hf).mpr ⟨hi,hm,hd⟩
  obtain ⟨t,ht⟩ := Multiset.le_iff_exists_add.mp h
  rw [← Polynomial.sum_natDegree_normalizedFactors f, ht, Multiset.map_add, Multiset.sum_add]
  exact Nat.le_add_right _ _

theorem omega_split {f : F[X]} (hf : f ≠ 0) (T : ℕ) :
    T * (primes f).card ≤ T * (Fintype.card F)^T + f.natDegree := by
  let A := (primes f).filter (fun P => P.natDegree < T)
  let B := (primes f).filter (fun P => ¬ P.natDegree < T)
  have hA : A ⊆ FqtBezoutUnitsAndProgressionAvgAux.low T := by
    intro P hP
    have hp := (mem_filter.mp hP).2
    rw [mem_low_iff_degree_lt]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp)
  have ha := card_le_card hA
  rw [card_low] at ha
  have hb : T * B.card ≤ f.natDegree := by
    calc
      T * B.card = ∑ _P ∈ B, T := by simp [Nat.mul_comm]
      _ ≤ ∑ P ∈ B, P.natDegree := sum_le_sum fun P hp =>
          le_of_not_gt (mem_filter.mp hp).2
      _ ≤ ∑ P ∈ primes f, P.natDegree := sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ f.natDegree := degree_sum_le hf
  have he : A.card + B.card = (primes f).card :=
    card_filter_add_card_filter_not (s:=primes f) (fun P => P.natDegree < T)
  rw [← he, Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ha) hb

theorem omega_bound {Q h : F[X]} {n : ℕ} (hQ : Q ≠ 0) (hh : h ≠ 0)
    (hk : Q.natDegree ≤ n / 2) (hn : h.natDegree < n) :
    (((primes (Q*h)).card + (primes Q).card : ℕ) : ℝ) ≤
      ((2 * (Fintype.card F)^5000 : ℕ) : ℝ) + (n:ℝ)/2500 := by
  have h₁ := omega_split (mul_ne_zero hQ hh) 5000
  have h₂ := omega_split hQ 5000
  rw [Polynomial.natDegree_mul hQ hh] at h₁
  have hnat :
      2500 * ((primes (Q*h)).card + (primes Q).card) ≤
      2500 * (2 * (Fintype.card F)^5000) + n := by omega
  have hreal :
      2500 * (((primes (Q*h)).card + (primes Q).card : ℕ) : ℝ) ≤
      2500 * ((2 * (Fintype.card F)^5000 : ℕ) : ℝ) + (n:ℝ) := by exact_mod_cast hnat
  linarith only [hreal]

theorem loss_bound {Q h : F[X]} {n : ℕ} (hQ : Q ≠ 0) (hh : h ≠ 0)
    (hk : Q.natDegree ≤ n / 2) (hn : h.natDegree < n) :
    (2:ℝ)^((primes (Q*h)).card + (primes Q).card) ≤
      (2:ℝ)^(2 * (Fintype.card F)^5000) * (Fintype.card F : ℝ)^((n:ℝ)/2500) := by
  have hf : (2:ℝ) ≤ (Fintype.card F:ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
  have he := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
    (omega_bound hQ hh hk hn)
  rw [Real.rpow_natCast, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by norm_num) hf (by positivity)) (by positivity))

end
end FqtGauss

namespace FqtGauss
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem hlo (n k : ℕ) (_hn : 1 ≤ n) (hk : k ≤ n/2) (h : F[X])
    (hh : h ≠ 0 ∧ h.natDegree < n) (Q : F[X])
    (hQ : Q ∈ FqtBezoutUnitsAndProgressionAvgAux.mon k) :
    (((primes (Q*h)).card + (primes Q).card : ℕ) : ℝ) ≤
      ((2 * (Fintype.card F)^5000 : ℕ) : ℝ) + (n:ℝ)/2400 := by
  have hm := mem_mon_iff.mp hQ
  refine (omega_bound hm.1.ne_zero hh.1 (hm.2.le.trans hk) hh.2).trans ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))

end FqtGauss

namespace FqtDerivativeTail
open Real

def width (d p : ℕ) : ℕ := (d+p-1)/p

theorem width_bounds (d p : ℕ) (hp : 3 ≤ p) :
    (d : ℝ) / (p : ℝ) ≤ (width d p : ℝ) ∧
    (width d p : ℝ) ≤ (d : ℝ) / 3 + 1 := by
  have hp0 : 0 < p := by omega
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp0
  have h₁ : width d p * p ≤ d+p-1 := Nat.div_mul_le_self _ _
  have heq : (d+p-1) % p + width d p * p = d+p-1 := by
    simpa [width, Nat.mul_comm] using Nat.mod_add_div (d+p-1) p
  have hmod : (d+p-1) % p < p := Nat.mod_lt _ hp0
  have h₃ : d ≤ width d p * p := by omega
  have h₄ : width d p * p ≤ d+p := h₁.trans (Nat.sub_le _ _)
  have h₅ : (width d p : ℝ) * (p : ℝ) ≤ (d : ℝ)+(p : ℝ) := by exact_mod_cast h₄
  constructor
  · apply (div_le_iff₀ hpR).2
    exact_mod_cast h₃
  · have h₆ : (width d p : ℝ) ≤ (d : ℝ)/(p : ℝ)+1 := by
      have ht := (le_div_iff₀ hpR).2 h₅
      simpa [add_div, div_self hpR.ne'] using ht
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have hcomp : (d : ℝ) / p ≤ (d : ℝ) / 3 := div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by norm_num) hp3
    linarith

theorem long_gap {n j k : ℕ} (hj : 101*n/200 < j) (hk : k ≤ n/2) :
    (n : ℝ)/200 ≤ ((j-k : ℕ) : ℝ) := by
  have hj' : 101*n < j*200 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 200)).1 hj
  have hk' : k*2 ≤ n := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).1 hk
  have hkj : k ≤ j := by omega
  have hn : 0 ≤ (n : ℝ) := by positivity
  have h₁ : (101 * n : ℝ) < j * 200 := by exact_mod_cast hj'
  have h₂ : (k * 2 : ℝ) ≤ n := by exact_mod_cast hk'
  rw [Nat.cast_sub hkj]
  linarith

theorem exponent_bounds {n d p : ℕ} {ε : ℝ} (hp : 3 ≤ p) (he : 0 < ε)
    (hd : (n : ℝ)/200 ≤ d) :
    (d : ℝ)/2 + width d p ≤ d - (n : ℝ)/1200 + 1 ∧
    (d : ℝ)-ε*(width d p : ℝ) ≤ d-(ε/(200*(p : ℝ)))*n := by
  constructor
  · have w := (width_bounds d p hp).2
    linarith
  · have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have h := (div_le_div_iff_of_pos_right hpR).2 hd
    have h' := h.trans (width_bounds d p hp).1
    have hi : (ε/(200*(p : ℝ)))*n ≤ ε*(width d p : ℝ) := by
      have h'' := mul_le_mul_of_nonneg_left h' he.le
      calc
        (ε/(200*(p : ℝ)))*n = ε * (((n : ℝ)/200)/(p : ℝ)) := by
          field_simp
        _ ≤ ε * (width d p : ℝ) := h''
    linarith

theorem absorb_linear (x δ : ℝ) (hx : 1 < x) (hδ : 0 < δ) (n : ℕ) :
    (n : ℝ) ≤ (δ * Real.log x)⁻¹ * x ^ (δ * (n : ℝ)) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have h := Real.log_pos hx
  have hk : 0 < δ * Real.log x := mul_pos hδ h
  have he := Real.add_one_le_exp (δ * Real.log x * (n : ℝ))
  rw [Real.rpow_def_of_pos hx0]
  have he' : δ * Real.log x * (n : ℝ) ≤ Real.exp (Real.log x * (δ * (n : ℝ))) := by
    convert (show δ * Real.log x * (n : ℝ) ≤ Real.exp (δ * Real.log x * (n : ℝ)) by linarith [he]) using 2; ring
  calc
    (n : ℝ) = (δ * Real.log x)⁻¹ * (δ * Real.log x * (n : ℝ)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left he' (inv_nonneg.mpr hk.le)

end FqtDerivativeTail

namespace FqtDerivativeTail
open Real

theorem scaled_bound {x H E ε M c : ℝ} {n d p om : ℕ}
    (hx : 2 ≤ x) (hH : 0 < H) (hE : 0 < E) (he : 0 < ε)
    (hn : 1 ≤ n) (hp : 3 ≤ p) (hd : (n : ℝ)/200 ≤ d)
    (hc₁ : 2*c ≤ 1/2400) (hc₂ : 2*c ≤ ε/(200*(p : ℝ)))
    (hm : (om : ℝ) ≤ M+(n : ℝ)/2400) :
      x ^ ((n : ℝ)-d) *
        (H * (2*(n : ℝ)+1) * (2 : ℝ)^om * x ^ ((d : ℝ)/2 + width d p) +
          E * x ^ ((d : ℝ) - ε * (width d p : ℝ))) ≤
        (3*H*x^(M+1)+E)*(n : ℝ)*x^((1-2*c)*(n : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb := exponent_bounds hp he hd
  have hc₁n := mul_le_mul_of_nonneg_right hc₁ (by positivity : 0 ≤ (n : ℝ))
  have hc₂n := mul_le_mul_of_nonneg_right hc₂ (by positivity : 0 ≤ (n : ℝ))
  have hpow : (2 : ℝ)^om ≤ x^(om : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hx om
  have hab : x ^ ((n : ℝ)-d) * ((2 : ℝ)^om * x ^ ((d : ℝ)/2 + width d p)) ≤
      x^(M+1)*x^((1-2*c)*(n : ℝ)) := by
    calc
      _ ≤ x ^ ((n : ℝ)-d) * (x^(om : ℝ) * x ^ ((d : ℝ)/2 + width d p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
      _ ≤ _ := by
        simp_rw [← Real.rpow_add hx0]
        apply Real.rpow_le_rpow_of_exponent_le hx1
        linarith [hb.1]
  have hac : x ^ ((n : ℝ)-d) * x ^ ((d : ℝ) - ε * (width d p : ℝ)) ≤
      x^((1-2*c)*(n : ℝ)) := by
    rw [← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    linarith [hb.2]
  have hHn : H * (2*(n : ℝ)+1) ≤ 3*H*n := by
    calc
      _ ≤ H * (3*(n : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hH.le
      _ = _ := by ring
  calc
    _ = H*(2*(n : ℝ)+1)*(x ^ ((n : ℝ)-d) * ((2 : ℝ)^om * x ^ ((d : ℝ)/2 + width d p))) +
          E*(x ^ ((n : ℝ)-d) * x ^ ((d : ℝ) - ε * (width d p : ℝ))) := by ring
    _ ≤ H*(2*(n : ℝ)+1)*(x^(M+1)*x^((1-2*c)*(n : ℝ))) +
          E*x^((1-2*c)*(n : ℝ)) :=
      by exact add_le_add (mul_le_mul_of_nonneg_left hab (by positivity)) (mul_le_mul_of_nonneg_left hac hE.le)
    _ ≤ (3*H*n)*(x^(M+1)*x^((1-2*c)*(n : ℝ))) +
          (E*n)*x^((1-2*c)*(n : ℝ)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hHn (by positivity)
      · exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hnR hE.le) (by positivity)
    _ = _ := by ring

theorem absorbed_bound (x c C : ℝ) (hx : 1 < x) (hc : 0 < c) (hC : 0 ≤ C) (n : ℕ) :
    C*(n : ℝ)*x^((1-2*c)*(n : ℝ)) ≤ (C*(c*Real.log x)⁻¹)*x^((1-c)*(n : ℝ)) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  calc
    _ ≤ C*((c*Real.log x)⁻¹*x^(c*(n : ℝ)))*x^((1-2*c)*(n : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (absorb_linear x c hx hc n) hC) (by positivity)
    _ = (C*(c*Real.log x)⁻¹)*(x^(c*(n : ℝ))*x^((1-2*c)*(n : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring_nf

end FqtDerivativeTail

namespace FqtDerivativeTail
open Finset
open scoped BigOperators

theorem long_sum_bound {α : Type*} (S : ℕ → Finset α) (q p : ℕ) (om : α → α → ℕ) (ok : ℕ → α → Prop)
    (hq : 2 ≤ q) (hp : 3 ≤ p) (M : ℝ)
    (hcS : ∀ k, (S k).card=q^k)
    (hlo : ∀ (n k : ℕ), 1 ≤ n → k ≤ n/2 → ∀ h : α, ok n h → ∀ Q ∈ S k, (om Q h : ℝ) ≤ M+(n : ℝ)/2400)
    (ε H E : ℝ) (he : 0 < ε) (hH : 0 < H) (hE : 0 < E) :
    let x := (q : ℝ)
    let bound := fun (n d : ℕ) (Q h : α) =>
      H * (2*(n : ℝ)+1) * (2:ℝ)^om Q h * x^((d:ℝ)/2+(width d p : ℝ)) +
        E*x^((d:ℝ)-ε*(width d p : ℝ))
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : α, ok n h →
      let long := Icc (101*n/200+1) n
      let small := Icc 0 (n/2)
      (∑ j ∈ long, ∑ k ∈ small, ∑ _B ∈ S (n-j), ∑ Q ∈ S k, (j : ℝ) * n * bound n (j-k) Q h)
        ≤ C*(n:ℝ)^4*x^((1-c)*(n:ℝ)) := by
  dsimp only
  let x := (q:ℝ)
  let c := min (1/4800 : ℝ) (ε/(400*(p:ℝ)))
  let A := 3*H*x^(M+1)+E
  let D := A*(c*Real.log x)⁻¹
  have hx : (2:ℝ) ≤ x := by dsimp [x]; exact_mod_cast hq
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hc : 0 < c := lt_min (by norm_num) (div_pos he (by positivity))
  have hA : 0 < A := by positivity
  have hD : 0 < D := mul_pos hA (inv_pos.mpr (mul_pos hc (Real.log_pos hx1)))
  have hc₁ : 2*c ≤ 1/2400 := by
    have hh : c ≤ 1/4800 := min_le_left _ _
    linarith
  have hc₂ : 2*c ≤ ε/(200*(p:ℝ)) := by
    have hh : c ≤ ε/(400*(p:ℝ)) := min_le_right _ _
    calc
      _ ≤ 2*(ε/(400*(p:ℝ))) := by linarith
      _ = _ := by ring
  refine ⟨c,4*D,hc,by positivity,?_⟩
  intro n hn h hok
  let J := Icc (101*n/200+1) n
  let K := Icc 0 (n/2)
  let bound := fun (d : ℕ) (Q : α) =>
    H*(2*(n:ℝ)+1)*(2:ℝ)^om Q h*x^((d:ℝ)/2+(width d p:ℝ)) +
      E*x^((d:ℝ)-ε*(width d p:ℝ))
  change (∑ j ∈ J, ∑ k ∈ K, ∑ B ∈ S (n-j), ∑ Q ∈ S k, (j:ℝ)*n*bound (j-k) Q)
    ≤ 4*D*(n:ℝ)^4*x^((1-c)*(n:ℝ))
  let T := D*x^((1-c)*(n:ℝ))
  have hT : 0 ≤ T := by positivity
  have hJK (j : ℕ) (hj : j ∈ J) (k : ℕ) (hk : k ∈ K) :
      (∑ B ∈ S (n-j), ∑ Q ∈ S k, (j:ℝ)*n*bound (j-k) Q) ≤ (n:ℝ)^2*T := by
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    have hjl : 101*n/200 < j := by have := (mem_Icc.mp hj).1; omega
    have hkn : k ≤ n/2 := (mem_Icc.mp hk).2
    have hkj : k ≤ j := by
      have hxj : 101*n < j*200 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 200)).1 hjl
      have hxk : k*2 ≤ n := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).1 hkn
      omega
    let d := j-k
    let z := x^((n:ℝ)-d)
    have hz : 0 < z := by positivity
    have hN : ((S (n-j)).card : ℝ)*((S k).card : ℝ) = z := by
      simp_rw [hcS, Nat.cast_pow, ← pow_add]
      change x^(n-j+k) = x^((n:ℝ)-d)
      rw [← Real.rpow_natCast]
      congr 1
      dsimp [d]
      rw [Nat.cast_add, Nat.cast_sub hjn, Nat.cast_sub hkj]
      ring
    have hB (Q : α) (hQ : Q ∈ S k) : bound d Q ≤ T/z := by
      have hh := scaled_bound hx hH hE he hn hp (long_gap hjl hkn) hc₁ hc₂
        (hlo n k hn hkn h hok Q hQ)
      have hs : z*bound d Q ≤ A*(n:ℝ)*x^((1-2*c)*(n:ℝ)) := by simpa [z,d,bound,A] using hh
      have hab := absorbed_bound x c A hx1 hc hA.le n
      have hfinal : z*bound d Q ≤ T := hs.trans hab
      exact (le_div_iff₀ hz).2 (by simpa only [mul_comm] using hfinal)
    have hJ : (j:ℝ)*n ≤ (n:ℝ)^2 := by
      have hn' : (j:ℝ) ≤ n := by exact_mod_cast hjn
      simpa [pow_two] using mul_le_mul_of_nonneg_right hn' (by positivity : (0:ℝ) ≤ n)
    calc
      _ ≤ ∑ _B ∈ S (n-j), ∑ _Q ∈ S k, (n:ℝ)^2*(T/z) := by
        refine sum_le_sum fun B hB' => sum_le_sum fun Q hQ => ?_
        exact mul_le_mul hJ (hB Q hQ) (by positivity) (by positivity)
      _ = ((S (n-j)).card : ℝ)*((S k).card : ℝ) * ((n:ℝ)^2*(T/z)) := by
        simp [nsmul_eq_mul]
        ring
      _ = _ := by rw [hN]; field_simp [hz.ne']
  have hJc : (J.card : ℝ) ≤ 2*(n:ℝ) := by
    have h : J ⊆ range (n+1) := fun j hj => by
      rw [mem_range]; exact Nat.lt_succ_of_le (mem_Icc.mp hj).2
    have hh : J.card ≤ n+1 := by simpa using card_le_card h
    exact_mod_cast (show J.card ≤ 2*n by omega)
  have hKc : (K.card : ℝ) ≤ 2*(n:ℝ) := by
    have h : K ⊆ range (n+1) := fun k hk => by
      rw [mem_range]; have hh := (mem_Icc.mp hk).2; omega
    have hh : K.card ≤ n+1 := by simpa using card_le_card h
    exact_mod_cast (show K.card ≤ 2*n by omega)
  have hN : ((n:ℝ)^2*T) ≥ 0 := by positivity
  calc
    _ ≤ ∑ _j ∈ J, ∑ _k ∈ K, (n:ℝ)^2*T := sum_le_sum fun j hj => sum_le_sum fun k hk => hJK j hj k hk
    _ = (J.card:ℝ)*(K.card:ℝ)*((n:ℝ)^2*T) := by simp [nsmul_eq_mul]; ring
    _ ≤ (2*(n:ℝ))*(2*(n:ℝ))*((n:ℝ)^2*T) := by gcongr
    _ = _ := by dsimp [T]; ring

end FqtDerivativeTail

open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped BigOperators

set_option maxHeartbeats 1200000 in
private theorem check_tail_exact : (
∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Odd (Fintype.card F) →
  let q := Fintype.card F
  let low := fun d : ℕ => Finset.univ.image (fun c : Fin d → F =>
    Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val)
  let mon := fun d : ℕ => (low d).image (fun f => Polynomial.X ^ d + f)
  let sel := fun (s : Finset (Polynomial F)) (p : Polynomial F → Prop) =>
    @Finset.filter _ p (fun x => Classical.propDecidable (p x)) s
  let primes := fun f : Polynomial F =>
    sel ((Finset.Icc 1 f.natDegree).biUnion mon) (fun P => Irreducible P ∧ P ∣ f)
  let ord := fun P D : Polynomial F =>
    (@Finset.filter ℕ (fun k => P ^ k ∣ D) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D.natDegree)).card
  let p := ringChar F
  let x := (q : ℝ)
  let ε := Real.log (Real.sqrt x / (600 * Real.exp 1 * p)) / Real.log x
  let width := fun d : ℕ => (d + p - 1) / p
  let D := fun Q u y : Polynomial F => Q ^ 2 * y + Q * u.derivative - Q.derivative * u
  let rad := fun Q u h y : Polynomial F =>
    (sel (primes (D Q u y)) (fun P => ¬ P ∣ Q * h ∧ Odd (ord P (D Q u y)))).prod id
  let _mass := fun Q u h y : Polynomial F => x ^ (-((rad Q u h y).natDegree : ℤ))
  let loss := fun Q h : Polynomial F => (2 : ℝ) ^ ((primes (Q*h)).card + (primes Q).card)
  let _budget := fun (Q h : Polynomial F) (d : ℕ) =>
    ((2 : ℝ) * ((Q.natDegree : ℝ) + d) + 1) * (x - 1) * x * loss Q h * x ^ ((d : ℝ) / 2)
  ((600 * Real.exp 1 * (p : ℝ)) ^ 2 < x →
    0 < ε ∧ ∀ H E : ℝ, 0 < H → 0 < E →
    let bound := fun (n d : ℕ) (Q h : Polynomial F) =>
      H * (2 * (n : ℝ) + 1) * loss Q h * x ^ ((d : ℝ) / 2 + (width d : ℝ)) +
      E * x ^ ((d : ℝ) - ε * (width d : ℝ))
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : Polynomial F,
      h ≠ 0 → h.natDegree < n →
      let long := Finset.Icc (101 * n / 200 + 1) n
      let small := Finset.Icc 0 (n / 2)
      ∀ w : ℕ → ℕ → Polynomial F → Polynomial F → ℝ,
      (∀ j ∈ long, ∀ k ∈ small, ∀ B ∈ mon (n-j), ∀ Q ∈ mon k,
        |w j k B Q| ≤ bound n (j-k) Q h) →
      (long.sum fun j => small.sum fun k => (mon (n-j)).sum fun B =>
        (mon k).sum fun Q => (j : ℝ) * n * |w j k B Q|) ≤
      (long.sum fun j => small.sum fun k => (mon (n-j)).sum fun _ =>
        (mon k).sum fun Q => (j : ℝ) * n * bound n (j-k) Q h) ∧
      (long.sum fun j => small.sum fun k => (mon (n-j)).sum fun _ =>
        (mon k).sum fun Q => (j : ℝ) * n * bound n (j-k) Q h) ≤
      C * (n : ℝ) ^ 4 * x ^ ((1 - c) * (n : ℝ)))
) := by
  intro F _ _ _ hOdd
  dsimp only
  intro hbig
  let x : ℝ := Fintype.card F
  let p : ℕ := ringChar F
  let ε : ℝ := Real.log (Real.sqrt x / (600*Real.exp 1 * (p:ℝ))) / Real.log x
  have hpP : p.Prime := CharP.char_is_prime F p
  have hp2 : p ≠ 2 := by
    intro h
    have h2 := (FiniteField.even_card_iff_char_two (F:=F)).mp h
    have h1 := Nat.odd_iff.mp hOdd
    omega
  have hp : 3 ≤ p := by have := hpP.two_le; omega
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hx : 1 < x := by dsimp [x]; exact_mod_cast (show 1 < Fintype.card F by omega)
  have hx0 := lt_trans zero_lt_one hx
  let b : ℝ := 600*Real.exp 1*(p:ℝ)
  have hb : 0 < b := by
    dsimp [b]
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
    positivity
  have hbig' : b^2 < x := by simpa [b,p,x] using hbig
  have hsqrt : b < Real.sqrt x := by
    nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg x]
  have he : 0 < ε := div_pos (Real.log_pos ((one_lt_div hb).2 hsqrt)) (Real.log_pos hx)
  refine ⟨he, ?_⟩
  intro H E hH hE
  obtain ⟨c,C,hc,hC,ht⟩ :=
    FqtDerivativeTail.long_sum_bound (mon (F:=F)) (Fintype.card F) p
      (fun Q h => (primes (Q*h)).card + (primes Q).card)
      (fun n h => h ≠ 0 ∧ h.natDegree < n)
      hq hp (((2*(Fintype.card F)^5000 : ℕ)) : ℝ) (card_mon (F:=F)) (FqtGauss.hlo (F:=F))
      ε H E he hH hE
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn h hne hdeg w hw
  refine ⟨?_, ?_⟩
  · refine sum_le_sum fun j hj => sum_le_sum fun k hk =>
      sum_le_sum fun B hB => sum_le_sum fun Q hQ => ?_
    exact mul_le_mul_of_nonneg_left (hw j hj k hk B hB Q hQ) (by positivity)
  · exact ht n hn h ⟨hne,hdeg⟩

theorem Conjectures.TwinPrimes.FqtDerivativeAveragingAndProp2 : (
∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Odd (Fintype.card F) →
  let q := Fintype.card F
  let low := fun d : ℕ => Finset.univ.image (fun c : Fin d → F =>
    Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val)
  let mon := fun d : ℕ => (low d).image (fun f => Polynomial.X ^ d + f)
  let sel := fun (s : Finset (Polynomial F)) (p : Polynomial F → Prop) =>
    @Finset.filter _ p (fun x => Classical.propDecidable (p x)) s
  let primes := fun f : Polynomial F =>
    sel ((Finset.Icc 1 f.natDegree).biUnion mon) (fun P => Irreducible P ∧ P ∣ f)
  let ord := fun P D : Polynomial F =>
    (@Finset.filter ℕ (fun k => P ^ k ∣ D) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D.natDegree)).card
  let p := ringChar F
  let x := (q : ℝ)
  let ε := Real.log (Real.sqrt x / (600 * Real.exp 1 * p)) / Real.log x
  let width := fun d : ℕ => (d + p - 1) / p
  let D := fun Q u y : Polynomial F => Q ^ 2 * y + Q * u.derivative - Q.derivative * u
  let rad := fun Q u h y : Polynomial F =>
    (sel (primes (D Q u y)) (fun P => ¬ P ∣ Q * h ∧ Odd (ord P (D Q u y)))).prod id
  let mass := fun Q u h y : Polynomial F => x ^ (-((rad Q u h y).natDegree : ℤ))
  let loss := fun Q h : Polynomial F => (2 : ℝ) ^ ((primes (Q*h)).card + (primes Q).card)
  let budget := fun (Q h : Polynomial F) (d : ℕ) =>
    ((2 : ℝ) * ((Q.natDegree : ℝ) + d) + 1) * (x - 1) * x * loss Q h * x ^ ((d : ℝ) / 2)
  (∀ (Q A G R : Polynomial F) (a : F) (L : ℕ), Q.Monic → Squarefree (A * G) → a ≠ 0 →
    let sol := fun Y : Polynomial F => Q ^ 2 ∣ Polynomial.C a * A * G * Y ^ 2 - R
    (∀ Y₀ Y, sol Y₀ → sol Y → ∀ P ∈ primes Q,
      P ^ ord P Q ∣ Y - Y₀ ∨ P ^ ord P Q ∣ Y + Y₀) ∧
    (sel (low (Q.natDegree + L + 1)) sol).card ≤ 2 ^ (primes Q).card * q ^ (L + 1)) ∧
  (∀ (Q u h : Polynomial F) (d : ℕ), Q.Monic → h ≠ 0 →
    (u = 0 ∨ u.natDegree < Q.natDegree) →
    (sel (low d) (fun y => D Q u y ≠ 0)).sum (mass Q u h) ≤ budget Q h d ∧
    (∀ (U : Polynomial F → ℝ) (E : ℝ), 0 ≤ E →
      let t := width d
      let fibers := (mon d).image Polynomial.derivative
      let total := fun y : Polynomial F => (sel (mon d) (fun W => W.derivative = y)).sum U
      (∀ y ∈ fibers, D Q u y = 0 → total y = 0) →
      (∀ y ∈ fibers, D Q u y ≠ 0 →
        |total y| ≤ x ^ t * (mass Q u h y + E * x ^ (-ε * (t : ℝ)))) →
      |(mon d).sum U| ≤ x ^ t * budget Q h d + E * x ^ ((d : ℝ) - ε * (t : ℝ)))) ∧
  ((600 * Real.exp 1 * (p : ℝ)) ^ 2 < x →
    0 < ε ∧ ∀ H E : ℝ, 0 < H → 0 < E →
    let bound := fun (n d : ℕ) (Q h : Polynomial F) =>
      H * (2 * (n : ℝ) + 1) * loss Q h * x ^ ((d : ℝ) / 2 + (width d : ℝ)) +
      E * x ^ ((d : ℝ) - ε * (width d : ℝ))
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : Polynomial F,
      h ≠ 0 → h.natDegree < n →
      let long := Finset.Icc (101 * n / 200 + 1) n
      let small := Finset.Icc 0 (n / 2)
      ∀ w : ℕ → ℕ → Polynomial F → Polynomial F → ℝ,
      (∀ j ∈ long, ∀ k ∈ small, ∀ B ∈ mon (n-j), ∀ Q ∈ mon k,
        |w j k B Q| ≤ bound n (j-k) Q h) →
      (long.sum fun j => small.sum fun k => (mon (n-j)).sum fun B =>
        (mon k).sum fun Q => (j : ℝ) * n * |w j k B Q|) ≤
      (long.sum fun j => small.sum fun k => (mon (n-j)).sum fun _ =>
        (mon k).sum fun Q => (j : ℝ) * n * bound n (j-k) Q h) ∧
      (long.sum fun j => small.sum fun k => (mon (n-j)).sum fun _ =>
        (mon k).sum fun Q => (j : ℝ) * n * bound n (j-k) Q h) ≤
      C * (n : ℝ) ^ 4 * x ^ ((1 - c) * (n : ℝ)))
) := by
  intro F _ _ _ hOdd
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro Q A G R a L hq hs ha
    exact DerSigns.signs_part Q A G R a L hq hs ha
  · intro Q u h d hq hh hu
    have hm := DerSigns.mass_bound d hq hh hu
    refine ⟨hm, ?_⟩
    have hx : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    exact FqtGauss.sum_fibers F d (DerSigns.D Q u) (DerSigns.mass Q u h)
      (DerSigns.budget Q h d)
      (Real.log (Real.sqrt (Fintype.card F : ℝ) / (600 * Real.exp 1 * ringChar F)) /
        Real.log (Fintype.card F : ℝ))
      (fun y => by dsimp only [DerSigns.mass]; positivity) hm
  · exact check_tail_exact F hOdd

