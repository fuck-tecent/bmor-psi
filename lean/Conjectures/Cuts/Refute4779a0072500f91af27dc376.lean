import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Refute4779Proof



open Polynomial
open scoped Classical

abbrev P2 := Polynomial (ZMod 2)

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hv : a.val < 2 := a.isLt
  match h : a.val with
  | 0 => left; exact Fin.ext h
  | 1 => right; exact Fin.ext h
  | _ + 2 => exfalso; omega

noncomputable def polyOf2 (d : ℕ) (c : Fin d → ZMod 2) : P2 :=
  X ^ d + ∑ j : Fin d, C (c j) * X ^ (j : ℕ)

private theorem two_eq_zero : (2 : P2) = 0 := by
  simpa using (CharP.cast_eq_zero P2 2)

private theorem derivative_square (a : P2) : derivative (a ^ 2) = 0 := by
  rw [pow_two, derivative_mul]
  linear_combination (a * derivative a) * two_eq_zero

private theorem derivative_form (a b : P2) :
    derivative (a ^ 2 + X * b ^ 2) = b ^ 2 := by
  simp [derivative_mul, derivative_square]

private theorem squarefree_form (a b : P2) :
    Squarefree (a ^ 2 + X * b ^ 2) ↔ IsRelPrime a b := by
  constructor
  · intro hs t hta htb
    apply hs
    have ha := pow_dvd_pow_of_dvd hta 2
    have hb := pow_dvd_pow_of_dvd htb 2
    simpa only [pow_two] using
      dvd_add ha (dvd_mul_of_dvd_right hb (X : P2))
  · intro hr t ht
    by_contra hnu
    obtain ⟨q, hq, hqt⟩ : ∃ q : P2, Irreducible q ∧ q ∣ t := by
      by_cases ht0 : t = 0
      · subst t
        exact ⟨X, Polynomial.irreducible_X, dvd_zero _⟩
      · exact WfDvdMonoid.exists_irreducible_factor hnu ht0
    have hsq : q ^ 2 ∣ a ^ 2 + X * b ^ 2 :=
      (pow_dvd_pow_of_dvd hqt 2).trans (by simpa only [pow_two] using ht)
    obtain ⟨g, hg⟩ := hsq
    have hb2 : b ^ 2 = q ^ 2 * derivative g := by
      calc
        b ^ 2 = derivative (a ^ 2 + X * b ^ 2) := (derivative_form a b).symm
        _ = derivative (q ^ 2 * g) := congrArg derivative hg
        _ = q ^ 2 * derivative g := by simp [derivative_mul, derivative_square]
    have hqb2 : q ∣ b ^ 2 := ⟨q * derivative g, by rw [hb2]; ring⟩
    have hqb : q ∣ b := hq.prime.dvd_of_dvd_pow hqb2
    have hqf : q ∣ a ^ 2 + X * b ^ 2 := ⟨q * g, by rw [hg]; ring⟩
    have hqa2 : q ∣ a ^ 2 := by
      simpa only [add_sub_cancel_right] using
        dvd_sub hqf (dvd_mul_of_dvd_right hqb2 (X : P2))
    have hqa : q ∣ a := hq.prime.dvd_of_dvd_pow hqa2
    exact hq.not_isUnit (hr hqa hqb)

private theorem remove_multiple (d b : P2) :
    IsRelPrime (d + X * b) b ↔ IsRelPrime d b := by
  constructor
  · intro h t hd hb
    exact h (dvd_add hd (dvd_mul_of_dvd_right hb X)) hb
  · intro h t hd hb
    exact h (by simpa only [add_sub_cancel_right] using dvd_sub hd (dvd_mul_of_dvd_right hb X)) hb

theorem squarefree_pair_in_coordinates (d b : P2) :
    let a := d + X * b
    let f := a ^ 2 + X * b ^ 2
    (Squarefree f ∧ Squarefree (f + (X ^ 2 + X))) ↔
      IsRelPrime d b ∧ IsRelPrime d (b + 1) := by
  dsimp only
  have he :
      (d + X * b) ^ 2 + X * b ^ 2 + (X ^ 2 + X) =
        (d + X * (b + 1)) ^ 2 + X * (b + 1) ^ 2 := by
    linear_combination -(d * X + X ^ 2 * b + X * b) * two_eq_zero
  rw [he, squarefree_form, squarefree_form, remove_multiple, remove_multiple]

theorem even_card_of_pairing {α : Type*} (f : α → α) (s : Finset α) :
    (∀ x ∈ s, f x ∈ s) →
    (∀ x ∈ s, f (f x) = x) →
    (∀ x ∈ s, f x ≠ x) →
    Even s.card := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hm hi hn
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha⟩ := hs
      let b := f a
      have hb : b ∈ s := hm a ha
      have hba : b ≠ a := hn a ha
      have hbe : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
      let t := (s.erase a).erase b
      have ht : t ⊂ s :=
        ssubset_of_subset_of_ssubset (Finset.erase_subset _ _)
          (Finset.erase_ssubset ha)
      have memt (x : α) : x ∈ t ↔ x ≠ b ∧ x ≠ a ∧ x ∈ s := by
        simp only [t, Finset.mem_erase]
      have hmt (x : α) (hx : x ∈ t) : f x ∈ t := by
        obtain ⟨hxb, hxa, hxs⟩ := (memt x).mp hx
        refine (memt _).mpr ⟨?_, ?_, hm x hxs⟩
        · intro e
          exact hxa ((hi x hxs).symm.trans ((congrArg f e).trans (hi a ha)))
        · intro e
          exact hxb ((hi x hxs).symm.trans (congrArg f e))
      obtain ⟨k, hk⟩ := ih t ht hmt
        (fun x hx => hi x ((memt x).mp hx).2.2)
        (fun x hx => hn x ((memt x).mp hx).2.2)
      have h₁ := Finset.card_erase_of_mem ha
      have h₂ : t.card = (s.erase a).card - 1 :=
        Finset.card_erase_of_mem hbe
      have hp := Finset.card_pos.mpr
        (show (s.erase a).Nonempty from ⟨b, hbe⟩)
      exact ⟨k + 1, by omega⟩
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [he]

private def bump {d : ℕ} (i : Fin d) (c : Fin d → ZMod 2)
    (k : Fin d) : ZMod 2 :=
  c k + if i = k then 1 else 0

private theorem poly_bump {d : ℕ} (i : Fin d) (c : Fin d → ZMod 2) :
    polyOf2 d (bump i c) = polyOf2 d c + X ^ (i : ℕ) := by
  classical
  have term (k : Fin d) :
      C (if i = k then (1 : ZMod 2) else 0) * X ^ (k : ℕ) =
        (if i = k then (X : P2) ^ (k : ℕ) else 0) := by
    by_cases e : i = k <;> simp [e]
  simp [polyOf2, bump, add_mul, Finset.sum_add_distrib, term, add_assoc]

private theorem neg_one_pow_mod_two (k : ℕ) :
    ((-1 : ℤ) ^ k) % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Int.mul_emod, ih]; decide

private theorem mu_mod_two (F : P2) :
    (UniqueFactorizationMonoid.moebius F : ℤ) % 2 =
      if Squarefree F then 1 else 0 := by
  classical
  by_cases h : Squarefree F
  · rw [if_pos h]
    unfold UniqueFactorizationMonoid.moebius
    rw [if_pos h]
    exact neg_one_pow_mod_two _
  · simp [h, UniqueFactorizationMonoid.moebius_of_not_squarefree]

private theorem mu_pair_mod_two (F G : P2) :
    ((UniqueFactorizationMonoid.moebius F : ℤ) *
      UniqueFactorizationMonoid.moebius G) % 2 =
      if Squarefree F ∧ Squarefree G then 1 else 0 := by
  classical
  rw [Int.mul_emod]
  simp only [mu_mod_two]
  by_cases hF : Squarefree F <;> by_cases hG : Squarefree G <;> simp [hF, hG]

private theorem sum_mod_two_card {α : Type*} (s : Finset α)
    (w : α → ℤ) (p : α → Prop) [DecidablePred p]
    (hw : ∀ a, w a % 2 = if p a then 1 else 0) :
    (∑ a ∈ s, w a) % 2 = ((s.filter p).card : ℤ) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := hw a
    have hnot : a ∉ s.filter p := by simp [ha]
    by_cases hp : p a
    · simp only [if_pos hp] at h
      simp only [Finset.sum_insert ha, Finset.filter_insert, if_pos hp,
        Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
      rw [Int.add_emod, h, ih]
      omega
    · simp only [if_neg hp] at h
      simp only [Finset.sum_insert ha, Finset.filter_insert, if_neg hp]
      rw [Int.add_emod, h, ih]
      omega

theorem chowla_half_slice (n : ℕ) (hn : 5 ≤ n) :
    let d := 2 * n
    let i : Fin d := ⟨1, by dsimp [d]; omega⟩
    let H := Finset.univ.filter (fun c : Fin d → ZMod 2 => c i = 0)
    let Q := fun c : Fin d → ZMod 2 =>
      Squarefree (polyOf2 d c) ∧ Squarefree (polyOf2 d c + (X ^ 2 + X))
    let W := fun c : Fin d → ZMod 2 =>
      (UniqueFactorizationMonoid.moebius (polyOf2 d c) : ℤ) *
        UniqueFactorizationMonoid.moebius (polyOf2 d c + (X ^ 2 + X))
    ∃ T : ℤ, (∑ c, W c) = 2 * T ∧ (Odd T ↔ Odd (H.filter Q).card) := by
  classical
  intro d i H Q W
  let j : Fin d := ⟨2, by dsimp [d]; omega⟩
  have hji : j ≠ i := by
    intro e
    have he := congrArg Fin.val e
    change (2 : ℕ) = 1 at he
    omega
  let f := fun c : Fin d → ZMod 2 => bump i (bump j c)
  have hff (c : Fin d → ZMod 2) : f (f c) = c := by
    funext k
    by_cases e₁ : i = k <;> by_cases e₂ : j = k <;>
      simp [f, bump, e₁, e₂, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]
  have hfi (c : Fin d → ZMod 2) : f c i = c i + 1 := by
    simp [f, bump, hji]
  have hpoly (c : Fin d → ZMod 2) :
      polyOf2 d (f c) = polyOf2 d c + (X ^ 2 + X) := by
    change polyOf2 d (bump i (bump j c)) = _
    rw [poly_bump, poly_bump]
    change polyOf2 d c + X ^ 2 + X ^ 1 = polyOf2 d c + (X ^ 2 + X)
    ring
  have hw (c : Fin d → ZMod 2) : W (f c) = W c := by
    dsimp only [W]
    rw [← hpoly (f c), hff, hpoly]
    exact mul_comm _ _
  let K := Finset.univ.filter (fun c : Fin d → ZMod 2 => c i ≠ 0)
  have hmem (c : Fin d → ZMod 2) : f c ∈ K ↔ c ∈ H := by
    simp only [K, H, Finset.mem_filter, Finset.mem_univ, true_and, hfi]
    exact (by decide : ∀ t : ZMod 2, t + 1 ≠ 0 ↔ t = 0) (c i)
  have hHK : (∑ c ∈ H, W c) = ∑ c ∈ K, W c := by
    apply Finset.sum_bij' (fun c _ => f c) (fun c _ => f c)
    · exact fun c hc => (hmem c).mpr hc
    · intro c hc
      exact (hmem (f c)).mp (by simpa only [hff] using hc)
    · exact fun c _ => hff c
    · exact fun c _ => hff c
    · exact fun c _ => (hw c).symm
  have hsplit : (∑ c ∈ H, W c) + (∑ c ∈ K, W c) = ∑ c, W c := by
    apply Finset.sum_filter_add_sum_filter_not
  refine ⟨∑ c ∈ H, W c, ?_, ?_⟩
  · rw [← hsplit, ← hHK, two_mul]
  · have hc := sum_mod_two_card H W Q (fun c => mu_pair_mod_two _ _)
    rw [Int.odd_iff, Nat.odd_iff]
    omega

theorem bound_lt_one (C : ℝ) (hC : 0 < C) (d : ℕ)
    (hd : 1 ≤ Real.sqrt (d : ℝ))
    (hlarge : C * 1048592 < Real.sqrt (d : ℝ)) :
    C * ((2 : ℝ) ^ 3 * (2 : ℝ) ^ (8 * 2) * Real.log (d : ℝ) +
      (2 : ℝ) ^ 3 * 2) / (d : ℝ) < 1 := by
  have hs : 0 < Real.sqrt (d : ℝ) := lt_of_lt_of_le zero_lt_one hd
  have hdpos : 0 < (d : ℝ) := Real.sqrt_pos.mp hs
  have hsq := Real.sq_sqrt hdpos.le
  have hlog : Real.log (d : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
    calc
      Real.log (d : ℝ) = Real.log ((Real.sqrt (d : ℝ)) ^ 2) :=
        congrArg Real.log hsq.symm
      _ = 2 * Real.log (Real.sqrt (d : ℝ)) := by
        rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.sqrt (d : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hs]
  apply (div_lt_iff₀ hdpos).2
  norm_num
  calc
    C * (524288 * Real.log (d : ℝ) + 16)
        ≤ C * (1048592 * Real.sqrt (d : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ = C * 1048592 * Real.sqrt (d : ℝ) := by ring
    _ < Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
      mul_lt_mul_of_pos_right hlarge hs
    _ = (d : ℝ) := by simpa only [pow_two] using hsq

-- Part B: I_{2p} is odd for every odd prime p > 2
private theorem coeff_poly (d : ℕ) (c : Fin d → ZMod 2) (k : ℕ) :
    (polyOf2 d c).coeff k =
      if h : k < d then c ⟨k, h⟩ else if d = k then 1 else 0 := by
  classical
  rw [polyOf2, coeff_add, finsetSum_coeff]
  by_cases h : k < d
  · let i : Fin d := ⟨k, h⟩
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_pow, coeff_C_mul, i, h, Nat.ne_of_lt h, Ne.symm (Nat.ne_of_lt h)]
    · intro j _ hji
      have hj : (j : ℕ) ≠ k := fun e => hji (Fin.ext e)
      simp [coeff_C_mul, coeff_X_pow, hj, Ne.symm hj]
    · simp
  · rw [Finset.sum_eq_zero]
    · rw [coeff_X_pow, dif_neg h]
      by_cases e : d = k
      · simp [e]
      · have e' : k ≠ d := fun h' => e h'.symm
        simp [e, e']
    · intro j _
      have hj : (j : ℕ) ≠ k := by have := j.isLt; omega
      simp [coeff_C_mul, coeff_X_pow, hj, Ne.symm hj]

private theorem deg_poly (d : ℕ) (c : Fin d → ZMod 2) :
    (polyOf2 d c).natDegree = d := by
  apply Nat.le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simp [coeff_poly, Nat.not_lt_of_ge hk.le, Nat.ne_of_lt hk]
  · apply le_natDegree_of_ne_zero
    simp [coeff_poly]

private theorem monic_poly (d : ℕ) (c : Fin d → ZMod 2) :
    (polyOf2 d c).Monic := by
  change (polyOf2 d c).coeff (polyOf2 d c).natDegree = 1
  simp [deg_poly, coeff_poly]

private theorem reconstruct (f : P2) (hf : f.Monic) :
    polyOf2 f.natDegree (fun i => f.coeff i) = f := by
  ext k
  rw [coeff_poly]
  split_ifs with h e
  · rfl
  · subst k; exact hf.symm
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private abbrev Idx := (d : ℕ) × (Fin d → ZMod 2)
private noncomputable def pol (i : Idx) : P2 := polyOf2 i.1 i.2

private theorem pol_inj : Function.Injective pol := by
  rintro ⟨d, c⟩ ⟨e, b⟩ h
  have he := congrArg Polynomial.natDegree h
  change (polyOf2 d c).natDegree = (polyOf2 e b).natDegree at he
  simp only [deg_poly] at he
  subst e
  have hc : c = b := by
    funext j
    have hh := congrArg (fun f : P2 => f.coeff j) h
    simpa [pol, coeff_poly, j.isLt] using hh
  cases hc; rfl

noncomputable def cs (d : ℕ) :=
  Finset.univ.filter (fun c : Fin d → ZMod 2 => Irreducible (polyOf2 d c))

private theorem pow_iter {A : Type*} [Monoid A] (y : A) {d n : ℕ}
    (h : y ^ (2 ^ d) = y) (hd : d ∣ n) : y ^ (2 ^ n) = y := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

private theorem dvd_universal (f : P2) (hf : Irreducible f) (n : ℕ)
    (hd : f.natDegree ∣ n) : f ∣ X ^ (2 ^ n) - X := by
  classical
  letI : Fact (Irreducible f) := ⟨hf⟩
  let E := AdjoinRoot f
  have hn := hf.ne_zero
  let b := AdjoinRoot.powerBasis hn
  letI : Module.Finite (ZMod 2) E := Module.Finite.of_basis b.basis
  haveI : Finite E := Module.finite_of_finite (ZMod 2)
  letI : Fintype E := Fintype.ofFinite E
  have hr : Module.finrank (ZMod 2) E = f.natDegree := by
    rw [b.finrank]; exact AdjoinRoot.powerBasis_dim hn
  have hc : Fintype.card E = 2 ^ f.natDegree := by
    have hc' := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
    simpa [hr, ZMod.card] using hc'
  let y : E := AdjoinRoot.mk f X
  have hy : y ^ (2 ^ f.natDegree) = y := by
    rw [← hc]; exact FiniteField.pow_card y
  have hy' := pow_iter y hy hd
  have hz : AdjoinRoot.mk f (X ^ (2 ^ n) - X) = 0 := by
    simpa only [map_sub, map_pow, sub_eq_zero] using
      (show (AdjoinRoot.mk f X) ^ (2 ^ n) = AdjoinRoot.mk f X from hy')
  exact AdjoinRoot.mk_eq_zero.mp hz

private theorem deg_prod {ι : Type*} (s : Finset ι) (g : ι → P2)
    (hm : ∀ i, (g i).Monic) :
    (∏ i ∈ s, g i).natDegree = ∑ i ∈ s, (g i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hn : (∏ i ∈ s, g i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => (hm i).ne_zero
    simp [ha, natDegree_mul (hm a).ne_zero hn, ih]

private theorem degree_sum (n : ℕ) (hn : n ≠ 0) (ds : Finset ℕ)
    (hds : ∀ d, d ∈ ds ↔ d ∣ n) :
    (∑ d ∈ ds, d * (cs d).card) = 2 ^ n := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : NeZero n := ⟨hn⟩
  let K := GaloisField 2 n
  letI : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 n hn
  have hr : Module.finrank (ZMod 2) K = n := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [hc, ZMod.card] at h1
    exact (Nat.pow_right_injective (by decide : 1 < 2) h1).symm
  let s : Finset Idx := ds.sigma cs
  let F : P2 := ∏ i ∈ s, pol i
  have hm (i : Idx) : (pol i).Monic := monic_poly _ _
  have hir (i : Idx) (hi : i ∈ s) : Irreducible (pol i) :=
    (Finset.mem_filter.mp (Finset.mem_sigma.mp hi).2).2
  have hdeg : F.natDegree = ∑ d ∈ ds, d * (cs d).card := by
    rw [show F.natDegree = ∑ i ∈ s, (pol i).natDegree from deg_prod s pol hm]
    simp [s, Finset.sum_sigma, pol, deg_poly, Nat.mul_comm]
  rw [← hdeg]
  apply Nat.le_antisymm
  · have pair : (↑s : Set Idx).Pairwise (fun i j => IsCoprime (pol i) (pol j)) := by
      intro i hi j hj hij
      have hi' := hir i hi
      have hj' := hir j hj
      have hna : ¬ Associated (pol i) (pol j) := by
        intro ha
        exact hij (pol_inj (Polynomial.eq_of_monic_of_associated (hm i) (hm j) ha))
      let g := EuclideanDomain.gcd (pol i) (pol j)
      have hgi : g ∣ pol i := EuclideanDomain.gcd_dvd_left _ _
      have hgj : g ∣ pol j := EuclideanDomain.gcd_dvd_right _ _
      have hgu : IsUnit g := by
        obtain ⟨c, hc⟩ := hgi
        rcases hi'.isUnit_or_isUnit hc with hu | hcu
        · exact hu
        · exfalso
          obtain ⟨u, rfl⟩ := hcu
          have h1 : pol i ∣ g := ⟨(u⁻¹ : P2ˣ), by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩
          exact hna (hi'.associated_of_dvd hj' (dvd_trans h1 hgj))
      obtain ⟨u, hu⟩ := hgu
      refine ⟨(u⁻¹ : P2ˣ) * EuclideanDomain.gcdA (pol i) (pol j),
              (u⁻¹ : P2ˣ) * EuclideanDomain.gcdB (pol i) (pol j), ?_⟩
      have hab : (u : P2) = pol i * EuclideanDomain.gcdA (pol i) (pol j) +
          pol j * EuclideanDomain.gcdB (pol i) (pol j) := by
        rw [hu]; exact EuclideanDomain.gcd_eq_gcd_ab (pol i) (pol j)
      calc
        ((u⁻¹ : P2ˣ) : P2) * EuclideanDomain.gcdA (pol i) (pol j) * pol i +
            ((u⁻¹ : P2ˣ) : P2) * EuclideanDomain.gcdB (pol i) (pol j) * pol j
          = ((u⁻¹ : P2ˣ) : P2) * (pol i * EuclideanDomain.gcdA (pol i) (pol j) +
              pol j * EuclideanDomain.gcdB (pol i) (pol j)) := by ring
        _ = ((u⁻¹ : P2ˣ) : P2) * (u : P2) := by rw [← hab]
        _ = 1 := by exact_mod_cast Units.inv_mul u
    have each (i : Idx) (hi : i ∈ s) : pol i ∣ X ^ (2 ^ n) - X := by
      apply dvd_universal _ (hir i hi)
      change (polyOf2 i.1 i.2).natDegree ∣ n
      rw [deg_poly]
      exact (hds _).mp (Finset.mem_sigma.mp hi).1
    have hd : F ∣ X ^ (2 ^ n) - X := Finset.prod_dvd_of_coprime pair each
    have hlt : 1 < 2 ^ n := Nat.one_lt_pow hn (by decide)
    have hlt' : (X : P2).natDegree < (X ^ (2 ^ n) : P2).natDegree := by simpa using hlt
    have hdg : (X ^ (2 ^ n) - X : P2).natDegree = 2 ^ n := by
      simp [natDegree_sub_eq_left_of_natDegree_lt hlt']
    have nz : (X ^ (2 ^ n) - X : P2) ≠ 0 := by
      intro e; rw [e, natDegree_zero] at hdg; omega
    simpa [hdg] using natDegree_le_of_dvd hd nz
  · have van (x : K) : aeval x F = 0 := by
      let m := minpoly (ZMod 2) x
      have hx : IsIntegral (ZMod 2) x := Algebra.IsIntegral.isIntegral x
      have mm : m.Monic := minpoly.monic hx
      let L := IntermediateField.adjoin (ZMod 2) ({x} : Set K)
      have hL : Module.finrank (ZMod 2) L = m.natDegree :=
        IntermediateField.adjoin.finrank hx
      have hd : m.natDegree ∣ n := by
        refine ⟨Module.finrank L K, ?_⟩
        rw [← hL]
        exact hr.symm.trans (Module.finrank_mul_finrank (ZMod 2) L K).symm
      let i : Idx := ⟨m.natDegree, fun j => m.coeff j⟩
      have he : pol i = m := reconstruct m mm
      have hi : i ∈ s := by
        apply Finset.mem_sigma.mpr
        refine ⟨(hds _).mpr hd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        change Irreducible (pol i)
        rw [he]; exact minpoly.irreducible hx
      have hdiv : pol i ∣ F := Finset.dvd_prod_of_mem pol hi
      rw [he] at hdiv
      obtain ⟨g, hg⟩ := hdiv
      simp [hg, m, minpoly.aeval]
    let G := F.map (algebraMap (ZMod 2) K)
    have hnF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hm i).ne_zero
    have hnG : G ≠ 0 := by simpa [G] using hnF
    have hs : (Finset.univ : Finset K) ⊆ G.roots.toFinset := by
      intro x _
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots hnG).mpr
      simpa [G, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using van x
    calc
      2 ^ n = Finset.univ.card (α := K) := by simp [hc]
      _ ≤ G.roots.toFinset.card := Finset.card_le_card hs
      _ ≤ G.roots.card := Multiset.toFinset_card_le _
      _ ≤ G.natDegree := Polynomial.card_roots' _
      _ = F.natDegree := by simp [G]

theorem card_irred_two_mul_prime_odd (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    Odd (cs (2 * p)).card := by
  classical
  have h1 := degree_sum 1 (by decide) {1} (by simp)
  have h2 := degree_sum 2 (by decide) {1, 2} (by intro d; simp [Nat.dvd_prime Nat.prime_two])
  have h3 := degree_sum p hp.ne_zero {1, p} (by intro d; simp [Nat.dvd_prime hp])
  have h4 := degree_sum (2 * p) (by omega) {1, 2, p, 2 * p} (by
    intro d
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> simp
    · intro hd
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
      rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
        rcases (Nat.dvd_prime hp).mp hb with rfl | rfl <;> simp)
  have hne : 1 ≠ p := by omega
  have hne' : 2 ≠ p := by omega
  have e1 : 1 ≠ 2 * p := by omega
  have e2 : 2 ≠ 2 * p := by omega
  have ep : p ≠ 2 * p := by omega
  simp [hne, hne', e1, e2, ep, Nat.mul_assoc] at h1 h2 h3 h4
  have four (k : ℕ) (hk : 2 ≤ k) : 4 ∣ 2 ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨2 ^ j, by simp [pow_add]⟩
  have ha := four p (by omega)
  have hb := four (2 * p) (by omega)
  have ho : Odd (p * (cs (2 * p)).card) := by
    rw [Nat.odd_iff]
    omega
  exact (Nat.odd_mul.mp ho).2


abbrev V (k : ℕ) := Fin k → ZMod 2

noncomputable def polyLe2 (d : ℕ) (c : Fin d → ZMod 2) : P2 :=
  ∑ j : Fin d, C (c j) * X ^ (j : ℕ)

namespace HalfSlice

private abbrev V (k : ℕ) := Fin k → ZMod 2

private abbrev Low (k : ℕ) (p : P2) :=
  ∀ i : ℕ, k ≤ i → p.coeff i = 0

private theorem twice (p : P2) : p + p = 0 := by
  have h : (2 : P2) = 0 := CharP.cast_eq_zero P2 2
  rw [← two_mul, h, zero_mul]

private theorem twiceF (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem vecCoeff (k : ℕ) (v : V k) (i : ℕ) :
    (polyLe2 k v).coeff i = if h : i < k then v ⟨i, h⟩ else 0 := by
  classical
  simp only [polyLe2, finsetSum_coeff]
  by_cases h : i < k
  · rw [dif_pos h, Finset.sum_eq_single (⟨i, h⟩ : Fin k)]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro j _ hj
      have hji : j.val ≠ i := fun e => hj (Fin.ext e)
      simp [coeff_C_mul, coeff_X_pow, hji, Ne.symm hji]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro j _
    have hji : j.val ≠ i := by
      have := j.isLt
      omega
    simp [coeff_C_mul, coeff_X_pow, hji, Ne.symm hji]

private theorem ofCoeff (k : ℕ) (v : V k) (i : ℕ) :
    (polyOf2 k v).coeff i =
      (X ^ k : P2).coeff i + (polyLe2 k v).coeff i := by
  unfold polyOf2 polyLe2
  exact coeff_add _ _ _

private theorem readOf (k : ℕ) (v : V k) (j : Fin k) :
    (polyOf2 k v).coeff j = v j := by
  have h := j.isLt
  simp [ofCoeff, vecCoeff, coeff_X_pow, h, Nat.ne_of_lt h,
    Ne.symm (Nat.ne_of_lt h)]

private noncomputable def T : P2 →+* P2 :=
  (Polynomial.aeval (X + 1 : P2)).toRingHom

@[simp] private theorem T_C (a : ZMod 2) : T (C a) = C a := by
  simp [T]

@[simp] private theorem T_X : T X = X + 1 := by
  simp [T]

private theorem T_twice (p : P2) : T (T p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [add_assoc, twice (1 : P2)]

private theorem T_rel {p q : P2} (h : IsRelPrime p q) :
    IsRelPrime (T p) (T q) := by
  intro a hp hq
  have hau : IsUnit (T a) := by
    apply h
    · simpa only [T_twice] using map_dvd T hp
    · simpa only [T_twice] using map_dvd T hq
  simpa only [T_twice] using hau.map T

private theorem shiftedPower (k : ℕ) :
    Low (k + 1) ((X + 1 : P2) ^ k) ∧
      ((X + 1 : P2) ^ k).coeff k = 1 := by
  induction k with
  | zero =>
    constructor
    · intro j hj
      cases j with
      | zero => omega
      | succ j => simp [Polynomial.coeff_one]
    · simp
  | succ k ih =>
    constructor
    · intro j hj
      cases j with
      | zero => omega
      | succ j =>
        have h₁ := ih.1 j (by omega)
        have h₂ := ih.1 (j + 1) (by omega)
        simp [pow_succ, mul_add, coeff_mul_X, h₁, h₂]
    · have h := ih.1 (k + 1) le_rfl
      simp [pow_succ, mul_add, coeff_mul_X, h, ih.2]

private theorem shiftedNext (k : ℕ) :
    ((X + 1 : P2) ^ (k + 1)).coeff k = ((k + 1 : ℕ) : ZMod 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (X + 1 : P2) (k + 1), mul_add, mul_one, coeff_add]
    simp only [coeff_mul_X, ih, (shiftedPower (k + 1)).2, Nat.cast_succ]

private theorem T_vec_low (k : ℕ) (v : V k) : Low k (T (polyLe2 k v)) := by
  classical
  intro i hi
  simp only [polyLe2, map_sum, map_mul, T_C, map_pow, T_X, finsetSum_coeff,
    coeff_C_mul]
  apply Finset.sum_eq_zero
  intro j _
  have hj := j.isLt
  rw [(shiftedPower j.val).1 i (by omega), mul_zero]

private theorem T_vec_last (k : ℕ) (v : V (k + 1)) :
    (T (polyLe2 (k + 1) v)).coeff k = v (Fin.last k) := by
  classical
  simp only [polyLe2, map_sum, map_mul, T_C, map_pow, T_X, finsetSum_coeff,
    coeff_C_mul]
  rw [Finset.sum_eq_single (Fin.last k)]
  · simp [(shiftedPower k).2]
  · intro j _ hne
    have hji : j.val ≠ k := fun e => hne (Fin.ext e)
    have hj := j.isLt
    rw [(shiftedPower j.val).1 k (by omega), mul_zero]
  · simp

private theorem T_of_eq (k : ℕ) (v : V k) :
    T (polyOf2 k v) = (X + 1) ^ k + T (polyLe2 k v) := by
  change T (X ^ k + polyLe2 k v) = _
  simp

private theorem encodeTOf (k : ℕ) (v : V k) :
    polyOf2 k (fun j => (T (polyOf2 k v)).coeff j) = T (polyOf2 k v) := by
  ext i
  by_cases hi : i < k
  · exact readOf k _ ⟨i, hi⟩
  · rw [ofCoeff, vecCoeff, dif_neg hi, add_zero, T_of_eq, coeff_add,
      T_vec_low k v i (by omega), add_zero]
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hi) with e | e
    · subst i
      simp [(shiftedPower k).2]
    · rw [(shiftedPower k).1 i (by omega)]
      simp [coeff_X_pow, Nat.ne_of_lt e, Ne.symm (Nat.ne_of_lt e)]

private theorem movedOf (k : ℕ) (hk : Odd k) (v : V k) :
    T (polyOf2 k v) ≠ polyOf2 k v := by
  cases k with
  | zero =>
    obtain ⟨a, ha⟩ := hk
    omega
  | succ k =>
    intro he
    have hcast : ((k + 1 : ℕ) : ZMod 2) = 1 := by
      obtain ⟨a, ha⟩ := hk
      change k + 1 = _ at ha
      rw [ha]
      simp [Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]
    have hh := congrArg (fun p : P2 => p.coeff k) he
    change (T (polyOf2 (k + 1) v)).coeff k = (polyOf2 (k + 1) v).coeff k at hh
    rw [T_of_eq, coeff_add, shiftedNext, hcast, T_vec_last] at hh
    have hr := readOf (k + 1) v (Fin.last k)
    change (polyOf2 (k + 1) v).coeff k = v (Fin.last k) at hr
    rw [hr] at hh
    have hc : (1 : ZMod 2) + v (Fin.last k) = 0 + v (Fin.last k) := by
      simpa only [zero_add] using hh
    exact one_ne_zero (add_right_cancel hc)

private noncomputable def Y (k : ℕ) (w : V k) : P2 := X * polyLe2 k w

private theorem Y_zero (k : ℕ) (w : V k) : (Y k w).coeff 0 = 0 := by
  simp [Y, mul_comm X]

private theorem Y_succ (k : ℕ) (w : V k) (i : ℕ) :
    (Y k w).coeff (i + 1) = (polyLe2 k w).coeff i := by
  simp [Y, mul_comm X, coeff_mul_X]

private noncomputable def flip (b : P2) := T b + C ((T b).coeff 0)

private theorem flip_zero (b : P2) : (flip b).coeff 0 = 0 := by
  simp [flip, twiceF]

private theorem flip_twice (b : P2) (h : b.coeff 0 = 0) :
    flip (flip b) = b := by
  simp [flip, T_twice, h, add_assoc, twice]

private theorem flip_choices (b : P2) : flip b = T b ∨ flip b = T b + 1 := by
  rcases zmod2_cases ((T b).coeff 0) with h | h
  · left
    simp [flip, h]
  · right
    simp [flip, h]

private theorem flip_rel {a b : P2} (h : IsRelPrime a b ∧ IsRelPrime a (b + 1)) :
    IsRelPrime (T a) (flip b) ∧ IsRelPrime (T a) (flip b + 1) := by
  have h₁ := T_rel h.1
  have h₂ : IsRelPrime (T a) (T b + 1) := by simpa using T_rel h.2
  rcases flip_choices b with e | e
  · rw [e]
    exact ⟨h₁, h₂⟩
  · rw [e, add_assoc, twice, add_zero]
    exact ⟨h₂, h₁⟩

private theorem encodeFlipY (k : ℕ) (w : V k) :
    Y k (fun j => (flip (Y k w)).coeff (j.val + 1)) = flip (Y k w) := by
  have bound (i : ℕ) (hi : k ≤ i) : (flip (Y k w)).coeff (i + 1) = 0 := by
    have ht : T (Y k w) = T (polyLe2 k w) * X + T (polyLe2 k w) := by
      simp [Y, mul_add, mul_comm X]
    rw [flip, coeff_add, ht, coeff_add, coeff_mul_X,
      T_vec_low k w i hi, T_vec_low k w (i + 1) (by omega)]
    simp
  ext i
  cases i with
  | zero => rw [Y_zero, flip_zero]
  | succ i =>
    rw [Y_succ, vecCoeff]
    by_cases hi : i < k
    · simp [hi]
    · rw [dif_neg hi, bound i (by omega)]

noncomputable def Case1 (n : ℕ) :=
  (Finset.univ : Finset (V n × V (n - 2))).filter fun p =>
    IsRelPrime (polyOf2 n p.1) (X * polyLe2 (n - 2) p.2) ∧
      IsRelPrime (polyOf2 n p.1) (X * polyLe2 (n - 2) p.2 + 1)

theorem case1_even (n : ℕ) (hodd : Odd n)
    (even_card_of_pairing :
      ∀ (f : V n × V (n - 2) → V n × V (n - 2)) (s : Finset (V n × V (n - 2))),
        (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f (f x) = x) →
        (∀ x ∈ s, f x ≠ x) → Even s.card) :
    Even (Case1 n).card := by
  classical
  let τ : V n × V (n - 2) → V n × V (n - 2) := fun p =>
    (fun j => (T (polyOf2 n p.1)).coeff j,
     fun j => (flip (Y (n - 2) p.2)).coeff (j.val + 1))
  have hD (p : V n × V (n - 2)) :
      polyOf2 n (τ p).1 = T (polyOf2 n p.1) := encodeTOf n p.1
  have hB (p : V n × V (n - 2)) :
      Y (n - 2) (τ p).2 = flip (Y (n - 2) p.2) := encodeFlipY (n - 2) p.2
  apply even_card_of_pairing τ
  · intro p hp
    have hh := (Finset.mem_filter.mp hp).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change IsRelPrime (polyOf2 n (τ p).1) (Y (n - 2) (τ p).2) ∧
      IsRelPrime (polyOf2 n (τ p).1) (Y (n - 2) (τ p).2 + 1)
    rw [hD, hB]
    exact flip_rel hh
  · intro p _
    apply Prod.ext
    · funext j
      change (T (polyOf2 n (τ p).1)).coeff j = p.1 j
      rw [hD, T_twice, readOf]
    · funext j
      change (flip (Y (n - 2) (τ p).2)).coeff (j.val + 1) = p.2 j
      rw [hB, flip_twice _ (Y_zero _ _), Y_succ, vecCoeff, dif_pos j.isLt]
  · intro p _ he
    apply movedOf n hodd p.1
    rw [← hD p, he]

end HalfSlice

theorem bijection_to_cases (n : ℕ) (hn : 5 ≤ n)
    (squarefree_pair_in_coordinates : ∀ d b : P2,
      (Squarefree ((d + X * b) ^ 2 + X * b ^ 2) ∧
        Squarefree ((d + X * b) ^ 2 + X * b ^ 2 + (X ^ 2 + X))) ↔
        IsRelPrime d b ∧ IsRelPrime d (b + 1)) :
    let d := 2 * n
    let i1 : Fin d := ⟨1, by omega⟩
    let H := Finset.univ.filter (fun c : Fin d → ZMod 2 => c i1 = 0)
    let Q := fun c : Fin d → ZMod 2 =>
      Squarefree (polyOf2 d c) ∧ Squarefree (polyOf2 d c + (X ^ 2 + X))
    let Case1 := (Finset.univ : Finset (V n × V (n - 2))).filter fun p =>
      IsRelPrime (polyOf2 n p.1) (X * polyLe2 (n - 2) p.2) ∧
        IsRelPrime (polyOf2 n p.1) (X * polyLe2 (n - 2) p.2 + 1)
    let Case2 := (Finset.univ : Finset (V n × V (n - 2))).filter fun p =>
      IsRelPrime (polyLe2 n p.1) (X * polyOf2 (n - 2) p.2) ∧
        IsRelPrime (polyLe2 n p.1) (X * polyOf2 (n - 2) p.2 + 1)
    (H.filter Q).card = Case1.card + Case2.card := by
  classical
  let L (k : ℕ) (v : V k) (a : ZMod 2) := C a * X ^ k + polyLe2 k v
  have l0 (k) (v : V k) : L k v 0 = polyLe2 k v := by simp [L]
  have l1 (k) (v : V k) : L k v 1 = polyOf2 k v := by simp [L, polyOf2, polyLe2]
  have lc (k) (v : V k) (a : ZMod 2) (i : ℕ) :
      (L k v a).coeff i = if h : i < k then v ⟨i,h⟩ else if i = k then a else 0 := by
    simp only [L, coeff_add, polyLe2, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases h : i < k
    · rw [dif_pos h, Finset.sum_eq_single (⟨i,h⟩ : Fin k)]
      · simp [Nat.ne_of_lt h, Ne.symm (Nat.ne_of_lt h)]
      · intro j _ hj
        have ne : j.val ≠ i := fun e => hj (Fin.ext e)
        simp [ne, Ne.symm ne]
      · simp
    · rw [dif_neg h, Finset.sum_eq_zero]
      · by_cases e : i = k <;> simp_all [eq_comm]
      · intro j _
        have ne : j.val ≠ i := by have := j.isLt; omega
        simp [ne, Ne.symm ne]
  have two : (2 : P2) = 0 := CharP.cast_eq_zero P2 2
  have sq (p : P2) (k : ℕ) :
      (p^2).coeff (2*k) = p.coeff k ∧ (p^2).coeff (2*k+1) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [add_sq, two, hp.1, hp.2, hq.1, hq.2]
    | monomial m a =>
      have ha : a*a = a := by
        rcases zmod2_cases a with rfl | rfl <;> rfl
      simp only [pow_two, monomial_mul_monomial, coeff_monomial, ha]
      grind
  let B (t : ZMod 2) (q : V (n-2)) : P2 := X * L (n-2) q t
  let D (t : ZMod 2) (p : V n × V (n-2)) := L n p.1 (1+t)
  let F (t : ZMod 2) (p : V n × V (n-2)) :=
    (D t p + X * B t p.2)^2 + X * (B t p.2)^2
  let f (t : ZMod 2) (p : V n × V (n-2)) : V (2*n) := fun j => (F t p).coeff j
  have ev (t p k) : (F t p).coeff (2*k) =
      (D t p).coeff k + (X * B t p.2).coeff k := by
    simp only [F, coeff_add, (sq _ _).1]
    cases k with
    | zero => simp
    | succ k =>
      simp [show 2*(k+1) = (2*k+1)+1 by omega, coeff_X_mul, (sq _ _).2]
  have od (t p k) : (F t p).coeff (2*k+1) = (B t p.2).coeff k := by
    simp [F, coeff_X_mul, (sq _ _).1, (sq _ _).2]
  have cancel (a b : ZMod 2) : a+b+b = a := by
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rcases zmod2_cases b with rfl | rfl
    · rw [add_zero, add_zero]
    · rw [add_assoc, h11, add_zero]
  let last : Fin (2*n) := ⟨2*n-1, by omega⟩
  have top (t p) : f t p last = t := by
    change (F t p).coeff (2*n-1) = t
    rw [show 2*n-1 = 2*((n-2)+1)+1 by omega, od]
    simp [B, coeff_X_mul, lc]
  have reconstruct (t p) : polyOf2 (2*n) (f t p) = F t p := by
    ext i
    rw [← l1, lc]
    split_ifs with h e
    · rfl
    · subst i
      rw [ev]
      simp only [D, lc, lt_irrefl, dif_neg, if_pos rfl]
      have en : n = (n-2)+1+1 := by omega
      conv_rhs => arg 2; arg 2; rw [en]
      simp [B, coeff_X_mul, lc, cancel]
    · obtain ⟨k, hk | hk⟩ : ∃ k, i = 2*k ∨ i = 2*k+1 := ⟨i/2, by omega⟩
      · subst i
        rw [ev]
        have ek : k = (k-2)+1+1 := by omega
        simp only [D, lc, dif_neg (show ¬ k < n by omega), if_neg (show k ≠ n by omega)]
        conv_rhs => arg 2; arg 2; rw [ek]
        simp [B, coeff_X_mul, lc, show ¬ k-2 < n-2 by omega, show k-2 ≠ n-2 by omega]
      · subst i
        rw [od]
        have ek : k = (k-1)+1 := by omega
        conv_rhs => arg 2; rw [ek]
        simp [B, coeff_X_mul, lc, show ¬ k-1 < n-2 by omega, show k-1 ≠ n-2 by omega]
  let S := ((Finset.univ : Finset (V (2*n))).filter fun c => c ⟨1,by omega⟩ = 0).filter
    fun c => Squarefree (polyOf2 (2*n) c) ∧ Squarefree (polyOf2 (2*n) c + (X^2+X))
  let R (t : ZMod 2) := Finset.univ.filter fun p : V n × V (n-2) =>
    IsRelPrime (D t p) (B t p.2) ∧ IsRelPrime (D t p) (B t p.2 + 1)
  have good (t p) : f t p ∈ S ↔ p ∈ R t := by
    have z : f t p ⟨1,by omega⟩ = 0 := by
      change (F t p).coeff (2*0+1) = 0
      rw [od]; simp [B]
    simp [S, R, z, reconstruct, F, squarefree_pair_in_coordinates]
  let oddPart (c : V (2*n)) : V (n-2) :=
    fun j => c ⟨2*(j.val+1)+1, by have := j.isLt; omega⟩
  let inv (t : ZMod 2) (c : V (2*n)) : V n × V (n-2) :=
    (fun j => c ⟨2*j.val, by have := j.isLt; omega⟩ + (X * B t (oddPart c)).coeff j, oddPart c)
  have left (t p) : inv t (f t p) = p := by
    have oq : oddPart (f t p) = p.2 := by
      funext j
      change (F t p).coeff (2*(j.val+1)+1) = _
      simp [od, B, coeff_X_mul, lc, j.isLt]
    apply Prod.ext _ oq
    funext j
    change (F t p).coeff (2*j.val) + (X * B t (oddPart (f t p))).coeff j = _
    rw [oq, ev]; simp [D, lc, j.isLt, cancel]
  have count (t : ZMod 2) :
      (R t).card = (S.filter fun c => c last = t).card := by
    apply Finset.card_bij (fun p _ => f t p)
    · intro p hp
      exact Finset.mem_filter.mpr ⟨(good t p).2 hp, top t p⟩
    · intro p _ q _ h
      simpa only [left] using congrArg (inv t) h
    · intro c hc
      obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hc
      have hz := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have right : f t (inv t c) = c := by
        funext j
        obtain ⟨k,hk | hk⟩ : ∃ k, j.val = 2*k ∨ j.val = 2*k+1 := ⟨j.val/2, by omega⟩
        · have h : k < n := by have := j.isLt; omega
          change (F t (inv t c)).coeff j.val = _
          rw [hk, ev]; simp only [D, lc, dif_pos h, inv, cancel]
          exact congrArg c (Fin.ext hk.symm)
        · change (F t (inv t c)).coeff j.val = _
          rw [hk, od]
          cases k with
          | zero =>
            have ej : j = ⟨1, by omega⟩ := Fin.ext (by omega)
            simpa [B, ej] using hz.symm
          | succ k =>
            by_cases h : k < n-2
            · simp only [B, coeff_X_mul, lc, dif_pos h, inv, oddPart]
              exact congrArg c (Fin.ext (by dsimp only; omega))
            · have ej : j = last := Fin.ext (by dsimp [last]; have := j.isLt; omega)
              have ek : k = n-2 := by have := j.isLt; omega
              rw [ek, ej, ht]
              simp only [B, coeff_X_mul, lc, lt_irrefl, dite_false, if_true]
      have hmem : f t (inv t c) ∈ S := by rw [right]; exact hs
      exact ⟨inv t c, (good _ _).1 hmem, right⟩
  have neg (c : V (2*n)) : c last ≠ 0 ↔ c last = 1 := by
    rcases zmod2_cases (c last) with h | h <;> simp [h]
  have split : (S.filter fun c : V (2*n) => c last = 0).card +
      (S.filter fun c : V (2*n) => c last ≠ 0).card = S.card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      Finset.sum_filter_add_sum_filter_not S (fun c : V (2*n) => c last = 0) (fun _ => (1 : ℕ))
  have hfilt1 : (S.filter fun c : V (2*n) => c last ≠ 0) =
      (S.filter fun c : V (2*n) => c last = 1) := by
    ext c
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => neg c
  rw [hfilt1, ← count 0, ← count 1] at split
  have h10 : (1 : ZMod 2) + 0 = 1 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hS_eq : S = ((Finset.univ.filter (fun c : Fin (2 * n) → ZMod 2 => c ⟨1, by omega⟩ = 0)).filter
      (fun c : Fin (2 * n) → ZMod 2 => Squarefree (polyOf2 (2 * n) c) ∧ Squarefree (polyOf2 (2 * n) c + (X ^ 2 + X)))) := by
    ext c
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hR0 : R 0 = (Finset.univ : Finset (V n × V (n - 2))).filter fun p =>
      IsRelPrime (polyOf2 n p.1) (X * polyLe2 (n - 2) p.2) ∧
        IsRelPrime (polyOf2 n p.1) (X * polyLe2 (n - 2) p.2 + 1) := by
    ext p
    simp only [R, D, B, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h10, l0, l1]
  have hR1 : R 1 = (Finset.univ : Finset (V n × V (n - 2))).filter fun p =>
      IsRelPrime (polyLe2 n p.1) (X * polyOf2 (n - 2) p.2) ∧
        IsRelPrime (polyLe2 n p.1) (X * polyOf2 (n - 2) p.2 + 1) := by
    ext p
    simp only [R, D, B, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h11, l0, l1]
  dsimp only
  rw [← hS_eq, ← hR0, ← hR1]
  exact split.symm

private theorem polyLe2_coeff (d : ℕ) (c : V d) (i : ℕ) :
    (polyLe2 d c).coeff i = if h : i < d then c ⟨i, h⟩ else 0 := by
  classical
  rw [polyLe2, finsetSum_coeff]
  by_cases h : i < d
  · rw [Finset.sum_eq_single (⟨i, h⟩ : Fin d)]
    · simp [h]
    · intro j _ hj
      have ne : j.val ≠ i := fun e => hj (Fin.ext e)
      simp [coeff_X_pow, Ne.symm ne]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j _
      have ne : j.val ≠ i := by omega
      simp [coeff_X_pow, Ne.symm ne]

private theorem case2_fiber (k : ℕ) (hk : 3 ≤ k) (D : P2) (bound : D.natDegree ≤ k + 1) :
    Odd (Finset.univ.filter (fun b : V k =>
      IsRelPrime D (X * polyOf2 k b) ∧ IsRelPrime D (X * polyOf2 k b + 1))).card ↔
      D.coeff (k + 1) = 1 ∧ Irreducible D := by
  classical
  let m := k + 1
  let A (b : V k) : P2 := X * polyOf2 k b
  let G (D F : P2) := IsRelPrime D F ∧ IsRelPrime D (F + 1)
  let B (D : P2) := Finset.univ.filter (fun b : V k => G D (A b))
  have bit (a : ZMod 2) : a = 0 ∨ a = 1 := zmod2_cases a
  have zz (a : ZMod 2) : a + a = 0 := by rcases zmod2_cases a with rfl | rfl <;> rfl
  have zp (a : P2) : a + a = 0 := by ext; simp [zz]
  have lc := polyLe2_coeff
  have ac (b : V k) (i : ℕ) :
      (A b).coeff (i+1) =
        (if i = k then 1 else 0) + (if h : i < k then b ⟨i,h⟩ else 0) := by
    change (X * (X^k + polyLe2 k b)).coeff (i+1) = _
    simp [coeff_X_mul, coeff_X_pow, lc, eq_comm]
  have az (b : V k) : (A b).coeff 0 = 0 := by simp [A]
  have atop (b : V k) : (A b).coeff m = 1 := by simp [m, ac]
  have bd (b : V k) : (A b).natDegree ≤ m := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have h : k < i := by dsimp [m] at hi; omega
    simp [ac, Nat.ne_of_gt h, Nat.not_lt_of_ge h.le]
  have const (D : P2) (hd : D.natDegree = 0) : D = 0 ∨ D = 1 := by
    have e := eq_C_of_natDegree_eq_zero hd
    rcases bit (D.coeff 0) with h | h
    · left; rw [e, h, map_zero]
    · right; rw [e, h, map_one]
  have unit1 {D : P2} (h : IsUnit D) : D = 1 :=
    (const D (natDegree_eq_zero_of_isUnit h)).resolve_left h.ne_zero
  have irrel {P F : P2} (hp : Irreducible P) :
      IsRelPrime P F ↔ ¬ P ∣ F := by
    constructor
    · exact fun h d => hp.not_isUnit (h (dvd_refl _) d)
    · intro h z hz hf
      obtain ⟨w, hw⟩ := hz
      rcases hp.isUnit_or_isUnit hw with hu | hu
      · exact hu
      · rw [unit1 hu, mul_one] at hw
        exact (h (hw.symm ▸ hf)).elim
  have factor {D : P2} (hd : D ≠ 0) (hu : ¬IsUnit D) :
      ∃ P, Irreducible P ∧ P ∣ D := by
    apply WfDvdMonoid.exists_irreducible_factor <;> assumption
  have test {D F : P2} (hd : D ≠ 0) :
      G D F ↔ ∀ P, Irreducible P → P ∣ D → ¬P ∣ F ∧ ¬P ∣ F+1 := by
    constructor
    · intro h P hp d
      exact ⟨fun a => hp.not_isUnit (h.1 d a), fun a => hp.not_isUnit (h.2 d a)⟩
    · intro h
      constructor <;> intro z dz df <;> by_contra hu
      all_goals
        have hz : z ≠ 0 := by rintro rfl; exact hd (zero_dvd_iff.mp dz)
        obtain ⟨P,hp,dp⟩ := factor hz hu
        obtain ⟨h₁,h₂⟩ := h P hp (dp.trans dz)
        first | exact h₁ (dp.trans df) | exact h₂ (dp.trans df)
  have toggle (D F : P2) : G D (F+1) ↔ G D F := by
    simp only [G, add_assoc, zp, add_zero, and_comm]
  -- A period need only be constant modulo each distinct prime factor.
  have period {D t : P2} (hd : D ≠ 0)
      (ht : ∀ P, Irreducible P → P ∣ D → P ∣ t ∨ P ∣ t+1) (F : P2) :
      G D F → G D (F+t) := by
    rw [test hd, test hd]
    intro h P hp dp
    obtain ⟨h₀,h₁⟩ := h P hp dp
    have cancel {a b : P2} (hb : P ∣ b) (hab : P ∣ a+b) : P ∣ a := by
      simpa using dvd_sub hab hb
    rcases ht P hp dp with h | h
    · exact ⟨fun e => h₀ (cancel h e),
        fun e => h₁ (cancel h (by simpa only [add_right_comm] using e))⟩
    · constructor
      · intro e
        apply h₁ (cancel h ?_)
        simpa only [add_add_add_comm F 1 t 1, zp, add_zero] using e
      · exact fun e => h₀ (cancel h (by simpa [add_assoc] using e))
  have pair {D t : P2} (low : t.natDegree < m) (nc : ∀ a, t ≠ C a)
      (per : ∀ F, G D F → G D (F+t)) : Even (B D).card := by
    let f (b : V k) : V k := fun i => b i + t.coeff (i.val+1)
    have eqn (b) : A (f b) = A b + t + C (t.coeff 0) := by
      ext i
      cases i with
      | zero => simp [az, zz]
      | succ i =>
        by_cases hi : i < k
        · simp [ac, hi, f, coeff_C, add_assoc]
        · have hz := coeff_eq_zero_of_natDegree_lt
                (lt_of_lt_of_le low (Nat.succ_le_succ (Nat.le_of_not_gt hi)))
          simp [ac, hi, hz, coeff_C]
    apply even_card_of_pairing f
    · intro b hb
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [eqn]
      rcases bit (t.coeff 0) with h | h
      · simpa [h] using per _ hb
      · simpa [h, toggle] using per _ hb
    · intro b _
      funext i
      simp [f, add_assoc, zz]
    · intro b _ h
      apply nc (t.coeff 0)
      ext i
      cases i with
      | zero => simp
      | succ i =>
        by_cases hi : i < k
        · have e : b ⟨i, hi⟩ + t.coeff (i + 1) = b ⟨i, hi⟩ := congrFun h ⟨i, hi⟩
          have ht0 : t.coeff (i + 1) = 0 := add_left_cancel (e.trans (add_zero _).symm)
          simp [coeff_C, ht0]
        · simp [coeff_C, coeff_eq_zero_of_natDegree_lt
                (lt_of_lt_of_le low (Nat.succ_le_succ (Nat.le_of_not_gt hi)))]
  have ncdeg {t : P2} (ht : 0 < t.natDegree) : ∀ a, t ≠ C a := by
    rintro a rfl
    simp at ht
  have mon {D : P2} (hd : D ≠ 0) : D.Monic :=
    (bit D.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hd)
  change Odd (B D).card ↔ D.coeff m = 1 ∧ Irreducible D
  by_cases hd : D = 0
  · subst D
    have emp : B 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      have h := (Finset.mem_filter.mp hb).2.1
      exact irreducible_X.not_isUnit
        (h (dvd_zero (X : P2)) (dvd_mul_right X (polyOf2 k b)))
    simp [emp]
  by_cases small : D.natDegree < m
  · have ev : Even (B D).card := by
      by_cases z : D.natDegree = 0
      · have e := (const D z).resolve_left hd
        subst D
        apply pair (t := X)
        · simp [m]; omega
        · apply ncdeg; simp
        · apply period one_ne_zero
          intro P hp dp
          exact (hp.not_isUnit (isUnit_of_dvd_one dp)).elim
      · apply pair small (ncdeg (by omega))
        apply period hd
        exact fun P _ dp => Or.inl dp
    simp [coeff_eq_zero_of_natDegree_lt small, Nat.not_odd_iff_even.mpr ev]
  have deg : D.natDegree = m := by omega
  have top : D.coeff m = 1 := by
    rw [← deg]; exact mon hd
  simp only [top, true_and]
  by_cases hi : Irreducible D
  · suffices Odd (B D).card by simp [hi, this]
    let b₀ : V k := fun i => D.coeff (i.val+1)
    have repr : D = A b₀ + C (D.coeff 0) := by
      ext i
      cases i with
      | zero => simp [az]
      | succ i =>
        rcases lt_trichotomy i k with h | rfl | h
        · simp [ac, b₀, h, Nat.ne_of_lt h, coeff_C]
        · simpa [ac, coeff_C] using top
        · have he : D.natDegree < i+1 := by dsimp [m] at deg; omega
          simp [ac, coeff_C, coeff_eq_zero_of_natDegree_lt he, Nat.ne_of_gt h,
            Nat.not_lt_of_ge h.le]
    have uniq {F : P2} (hf : F ≠ 0) (hf' : F.natDegree ≤ m) (dv : D ∣ F) :
        F = D := by
      obtain ⟨q,rfl⟩ := dv
      have hq : q ≠ 0 := by rintro rfl; simp at hf
      rw [natDegree_mul hd hq, deg] at hf'
      rw [(const q (by omega)).resolve_left hq, mul_one]
    have head {b : V k} {a : ZMod 2} (e : A b + C a = D) : b = b₀ := by
      funext i
      have h := congrArg (fun p : P2 => p.coeff (i.val+1)) e
      simpa [ac, b₀, i.isLt, Nat.ne_of_lt i.isLt, coeff_C] using h
    have s : B D = Finset.univ.erase b₀ := by
      ext b
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, G, irrel hi,
        Finset.mem_erase, and_true]
      constructor
      · rintro ⟨h₀,h₁⟩ rfl
        rcases bit (D.coeff 0) with h | h
        · exact h₀ (by simpa [h] using (repr ▸ dvd_refl D : D ∣ A b₀ + C (D.coeff 0)))
        · apply h₁
          rw [h, C_1] at repr
          exact dvd_of_eq repr
      · intro h
        have h0 : A b ≠ 0 := by
          intro e; simpa [e] using atop b
        have h1 : A b + 1 ≠ 0 := by
          intro e
          have := congrArg (fun p : P2 => p.coeff 0) e
          simpa [az] using this
        constructor
        · intro dv
          exact h (head (a := 0) (by simpa using uniq h0 (bd b) dv))
        · intro dv
          apply h (head (a := 1) ?_)
          simpa using uniq h1 (natDegree_add_le_of_degree_le
            (bd b) (by simp)) dv
    rw [s, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    obtain ⟨j,hj⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    rw [hj, pow_succ, Nat.odd_iff]
    have := Nat.two_pow_pos j
    omega
  · suffices Even (B D).card by simp [hi, Nat.not_odd_iff_even.mpr this]
    obtain ⟨P,hP,Q,hD⟩ := factor hd (fun u => by
      have := unit1 u
      simp_all [m])
    have hQ : Q ≠ 0 := by rintro rfl; simp_all
    have q1 : Q ≠ 1 := by rintro rfl; simp_all
    have dq : 0 < Q.natDegree := Nat.pos_of_ne_zero (fun e =>
      (const Q e).elim hQ q1)
    have dp : 0 < P.natDegree := Nat.pos_of_ne_zero (fun e =>
      (const P e).elim hP.ne_zero (fun h => hP.not_isUnit (h ▸ isUnit_one)))
    have sumdeg : P.natDegree + Q.natDegree = m := by
      simpa [hD, natDegree_mul hP.ne_zero hQ] using deg
    have split {L : P2} (hl : Irreducible L) (d : L ∣ D) : L ∣ P ∨ L ∣ Q :=
      hl.prime.dvd_mul.mp (hD ▸ d)
    by_cases dv : P ∣ Q
    · apply pair (t := Q) (by omega) (ncdeg dq) (period hd ?_)
      intro L hl d
      exact Or.inl ((split hl d).elim (fun e => e.trans dv) id)
    · have cop := (irrel hP).2 dv
      have hg : EuclideanDomain.gcd P Q = 1 := unit1
        (cop (EuclideanDomain.gcd_dvd_left ..) (EuclideanDomain.gcd_dvd_right ..))
      rw [EuclideanDomain.gcd_eq_gcd_ab] at hg
      let T := Q * EuclideanDomain.gcdB P Q
      let t := T %ₘ D
      have recn : t + D * (T /ₘ D) = T := modByMonic_add_div ..
      have dt : D ∣ T - t := ⟨T /ₘ D, by linear_combination -recn⟩
      have qt : Q ∣ t := by
        have e := dvd_sub (dvd_mul_right Q (EuclideanDomain.gcdB P Q))
          ((dvd_of_mul_left_dvd (hD ▸ dvd_refl D : P*Q ∣ D)).trans dt)
        simpa [T] using e
      have pt : P ∣ t+1 := by
        have e : P ∣ T+1 := ⟨EuclideanDomain.gcdA P Q, by
          rw [← hg]; dsimp [T]
          linear_combination zp (Q * EuclideanDomain.gcdB P Q)⟩
        have hpd : P ∣ D := ⟨Q,hD⟩
        have e' := dvd_sub e (hpd.trans dt)
        convert e' using 1 <;> ring
      have nc : ∀ a, t ≠ C a := by
        intro a eq
        rcases bit a with h | h
        · simp [eq,h] at pt
          exact hP.not_isUnit (by first | exact pt | exact isUnit_of_dvd_one pt)
        · simp [eq,h] at qt
          have hu : IsUnit Q := by first | exact qt | exact isUnit_of_dvd_one qt
          exact q1 (unit1 hu)
      have tn : t ≠ 0 := by simpa using nc 0
      have low : t.natDegree < m := by
        have lt := degree_modByMonic_lt T (mon hd)
        change t.degree < D.degree at lt
        simpa [degree_eq_natDegree tn, degree_eq_natDegree hd, deg] using lt
      apply pair low nc (period hd ?_)
      intro L hl d
      exact (split hl d).imp (fun e => e.trans pt) (fun e => e.trans qt) |>.symm

private theorem case2_parity_sum {α : Type} (s : Finset α) (f : α → ℕ) :
    Odd (∑ d ∈ s, f d) ↔ Odd (s.filter (fun d => Odd (f d))).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases h : Odd (f a)
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp [ha])]
      rw [Nat.odd_add, Nat.odd_add]
      simp [h, ← Nat.not_odd_iff_even, ih]
    · rw [if_neg h, Nat.odd_add]
      simp [h, ih]

private theorem case2_count (k : ℕ) :
    ((Finset.univ : Finset (V (k + 2) × V k)).filter fun p =>
      IsRelPrime (polyLe2 (k + 2) p.1) (X * polyOf2 k p.2) ∧
        IsRelPrime (polyLe2 (k + 2) p.1) (X * polyOf2 k p.2 + 1)).card =
    ∑ d : V (k + 2), (Finset.univ.filter fun b : V k =>
      IsRelPrime (polyLe2 (k + 2) d) (X * polyOf2 k b) ∧
        IsRelPrime (polyLe2 (k + 2) d) (X * polyOf2 k b + 1)).card := by
  classical
  simp only [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]

theorem case2_parity (n : ℕ) (hn : 5 ≤ n) :
    let Case2 := (Finset.univ : Finset (V n × V (n - 2))).filter fun p =>
      IsRelPrime (polyLe2 n p.1) (X * polyOf2 (n - 2) p.2) ∧
        IsRelPrime (polyLe2 n p.1) (X * polyOf2 (n - 2) p.2 + 1)
    let Im := (Finset.univ.filter (fun c : Fin (n - 1) → ZMod 2 => Irreducible (polyOf2 (n - 1) c))).card
    Odd Case2.card ↔ Odd Im := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  subst n
  dsimp only
  simp only [Nat.add_succ_sub_one, Nat.add_sub_cancel]
  have hk3 : 3 ≤ k := by omega
  let D (d : V (k + 2)) : P2 := polyLe2 (k + 2) d
  let f (d : V (k + 2)) : ℕ := (Finset.univ.filter fun b : V k =>
    IsRelPrime (D d) (X * polyOf2 k b) ∧ IsRelPrime (D d) (X * polyOf2 k b + 1)).card
  have hbound (d : V (k + 2)) : (D d).natDegree ≤ k + 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have h : ¬ j < k + 2 := by omega
    simp [D, polyLe2_coeff, h]
  have hfib (d : V (k + 2)) : Odd (f d) ↔ (D d).coeff (k + 1) = 1 ∧ Irreducible (D d) :=
    case2_fiber k hk3 (D d) (hbound d)
  change Odd ((Finset.univ : Finset (V (k + 2) × V k)).filter fun p =>
      IsRelPrime (polyLe2 (k + 2) p.1) (X * polyOf2 k p.2) ∧
        IsRelPrime (polyLe2 (k + 2) p.1) (X * polyOf2 k p.2 + 1)).card ↔
    Odd (Finset.univ.filter (fun c : Fin (k + 1) → ZMod 2 => Irreducible (polyOf2 (k + 1) c))).card
  rw [case2_count k, case2_parity_sum Finset.univ f]
  apply iff_of_eq
  congr 1
  let cut (d : V (k + 2)) : V (k + 1) := fun i => d ⟨i.val, by omega⟩
  have hident (d : V (k + 2)) (h : (D d).coeff (k + 1) = 1) : D d = polyOf2 (k + 1) (cut d) := by
    change polyLe2 (k + 2) d = X ^ (k + 1) + polyLe2 (k + 1) (cut d)
    ext j
    rw [coeff_add, coeff_X_pow, polyLe2_coeff, polyLe2_coeff]
    rcases lt_trichotomy j (k + 1) with e | rfl | e
    · have h' : j < k + 2 := by omega
      have hne : j ≠ k + 1 := by omega
      simp only [dif_pos h', dif_pos e, if_neg hne, zero_add, cut]
    · simp only [dif_pos (show k + 1 < k + 2 by omega), lt_irrefl, dite_false, if_true, add_zero]
      have h' : (D d).coeff (k + 1) = d ⟨k + 1, by omega⟩ := by
        rw [show D d = polyLe2 (k + 2) d from rfl, polyLe2_coeff, dif_pos (by omega)]
      rw [← h', h]
    · have h1 : ¬ j < k + 2 := by omega
      have h2 : ¬ j < k + 1 := by omega
      have h3 : j ≠ k + 1 := by omega
      simp only [dif_neg h1, dif_neg h2, if_neg h3, add_zero]
  apply Finset.card_bij (fun d _ => cut d)
  · intro d hd
    have hodd : Odd (f d) := (Finset.mem_filter.mp hd).2
    obtain ⟨h1, hirr⟩ := (hfib d).mp hodd
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hident d h1]
    exact hirr
  · intro a ha b hb e
    have h1 := ((hfib a).mp (Finset.mem_filter.mp ha).2).1
    have h2 := ((hfib b).mp (Finset.mem_filter.mp hb).2).1
    have hDeq : D a = D b := by rw [hident a h1, hident b h2, e]
    funext i
    have hi := congrArg (fun p : P2 => p.coeff i.val) hDeq
    simpa only [D, polyLe2_coeff, dif_pos i.isLt] using hi
  · intro c hc
    have hirr : Irreducible (polyOf2 (k + 1) c) := (Finset.mem_filter.mp hc).2
    let d : V (k + 2) := fun i => if h : i.val < k + 1 then c ⟨i.val, h⟩ else 1
    have hcut : cut d = c := by funext i; simp only [cut, d, dif_pos i.isLt]
    have htop : (D d).coeff (k + 1) = 1 := by
      rw [show D d = polyLe2 (k + 2) d from rfl, polyLe2_coeff, dif_pos (by omega)]
      simp only [d, lt_irrefl, dite_false]
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfib d).mpr ⟨htop, ?_⟩⟩, hcut⟩
    rw [hident d htop, hcut]
    exact hirr


end Refute4779Proof

open Polynomial Refute4779Proof
open scoped Classical

theorem Conjectures.Cuts.Refute4779a0072500f91af27dc376 : ¬ (∀ (k : ℕ) (h : Fin k → Polynomial (ZMod 2)) (H : ℕ),
      1 ≤ k → (∀ i j, i ≠ j → h i ≠ h j) → (∀ i, (h i).natDegree ≤ H) →
      ∃ (C : ℝ) (d₀ : ℕ), 0 < C ∧ ∀ d : ℕ, d₀ ≤ d →
        |((∑ c : Fin d → ZMod 2,
            ∏ i : Fin k,
              ((@UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
                (Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) +
                  h i)) : ℤ)) : ℝ)|
          ≤ C * ((k : ℝ) ^ 3 * (2 : ℝ) ^ (8 * k) * Real.log (d : ℝ) +
                  (k : ℝ) ^ 3 * (H : ℝ)) / (d : ℝ)) := by
  intro hMain
  let hfun : Fin 2 → Polynomial (ZMod 2) := ![0, Polynomial.X ^ 2 + Polynomial.X]
  have hdist : ∀ i j : Fin 2, i ≠ j → hfun i ≠ hfun j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · intro h0
      have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h0
      simp [hfun] at hc
    · intro h0
      have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h0
      simp [hfun] at hc
    · exact (hij rfl).elim
  have hdeg : ∀ i : Fin 2, (hfun i).natDegree ≤ 2 := by
    intro i
    fin_cases i
    · simp [hfun]
    · change (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)).natDegree ≤ 2
      exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  obtain ⟨C, d₀, hC, hbound⟩ := hMain 2 hfun 2 (by omega) hdist hdeg
  obtain ⟨K, hK⟩ := exists_nat_gt (C * 1048592)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (max d₀ 3) (K * K + 1))
  have hp2 : 2 < p := lt_of_lt_of_le (by omega) (le_trans (le_max_right d₀ 3) (le_trans (le_max_left _ _) hp_ge))
  have hp_d0 : d₀ ≤ p := le_trans (le_max_left d₀ 3) (le_trans (le_max_left _ _) hp_ge)
  have hp_K : K * K + 1 ≤ p := le_trans (le_max_right _ _) hp_ge
  let n : ℕ := 2 * p + 1
  let d : ℕ := 2 * n
  have hn5 : 5 ≤ n := by dsimp [n]; omega
  have hodd_n : Odd n := ⟨p, rfl⟩
  have hd_ge : d₀ ≤ d := by dsimp [d, n]; omega
  have hspec := hbound d hd_ge
  have hprod : ∀ c : Fin d → ZMod 2,
      (∏ i : Fin 2,
        ((@UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
          (Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) +
            hfun i)) : ℤ)) =
      (@UniqueFactorizationMonoid.moebius P2 _ _ (polyOf2 d c) : ℤ) *
      (@UniqueFactorizationMonoid.moebius P2 _ _ (polyOf2 d c + (X ^ 2 + X)) : ℤ) := by
    intro c
    simp [Fin.prod_univ_two, hfun, polyOf2]
  have hsum_eq : (∑ c : Fin d → ZMod 2,
      ∏ i : Fin 2,
        ((@UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
          (Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) +
            hfun i)) : ℝ)) =
      ((∑ c : Fin d → ZMod 2,
        (@UniqueFactorizationMonoid.moebius P2 _ _ (polyOf2 d c) : ℤ) *
        (@UniqueFactorizationMonoid.moebius P2 _ _ (polyOf2 d c + (X ^ 2 + X)) : ℤ)) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    have hp := congrArg (Int.cast (R := ℝ)) (hprod c)
    simpa [Fin.prod_univ_two] using hp
  rw [hsum_eq] at hspec
  obtain ⟨T, hST, hTodd⟩ := chowla_half_slice n hn5
  have hbij := bijection_to_cases n hn5 squarefree_pair_in_coordinates
  have hc1 := HalfSlice.case1_even n hodd_n (fun f s hm hi hn => even_card_of_pairing f s hm hi hn)
  have hc2 := case2_parity n hn5
  have hIm_odd : Odd (Finset.univ.filter (fun c : Fin (n - 1) → ZMod 2 => Irreducible (polyOf2 (n - 1) c))).card := by
    have heq : n - 1 = 2 * p := Nat.add_sub_cancel (2 * p) 1
    rw [heq]
    exact card_irred_two_mul_prime_odd p hp_prime hp2
  have hc2_odd : Odd ((Finset.univ : Finset (V n × V (n - 2))).filter fun p =>
      IsRelPrime (polyLe2 n p.1) (X * polyOf2 (n - 2) p.2) ∧
        IsRelPrime (polyLe2 n p.1) (X * polyOf2 (n - 2) p.2 + 1)).card :=
    hc2.mpr hIm_odd
  have hH_odd : Odd ((Finset.univ.filter (fun c : Fin d → ZMod 2 => c ⟨1, by dsimp [d]; omega⟩ = 0)).filter
      (fun c : Fin d → ZMod 2 => Squarefree (polyOf2 d c) ∧ Squarefree (polyOf2 d c + (X ^ 2 + X)))).card := by
    rw [hbij]
    exact hc1.add_odd hc2_odd
  have hT_odd : Odd T := hTodd.mpr hH_odd
  have hT_ne : T ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hT_odd
    omega
  have hST' : (∑ c : Fin d → ZMod 2,
      ((@UniqueFactorizationMonoid.moebius P2 _ _ (polyOf2 d c) : ℤ) : ℝ) *
      ((@UniqueFactorizationMonoid.moebius P2 _ _ (polyOf2 d c + (X ^ 2 + X)) : ℤ) : ℝ)) =
      2 * (T : ℝ) := by
    have h1 := congrArg (Int.cast (R := ℝ)) hST
    simpa using h1
  have hS_abs : (2 : ℝ) ≤ |((∑ c : Fin d → ZMod 2,
      (@UniqueFactorizationMonoid.moebius P2 _ _ (polyOf2 d c) : ℤ) *
      (@UniqueFactorizationMonoid.moebius P2 _ _ (polyOf2 d c + (X ^ 2 + X)) : ℤ)) : ℝ)| := by
    change (2 : ℝ) ≤ |∑ c : Fin d → ZMod 2,
      ((@UniqueFactorizationMonoid.moebius P2 _ _ (polyOf2 d c) : ℤ) : ℝ) *
      ((@UniqueFactorizationMonoid.moebius P2 _ _ (polyOf2 d c + (X ^ 2 + X)) : ℤ) : ℝ)|
    rw [hST', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : (1 : ℤ) ≤ |T| := Int.one_le_abs hT_ne
    have h1r : (1 : ℝ) ≤ |(T : ℝ)| := by exact_mod_cast h1
    linarith
  have hd_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (1 : ℕ) ≤ d := by dsimp [d, n]; omega
    exact_mod_cast this
  have hlarge : C * 1048592 < Real.sqrt (d : ℝ) := by
    have hKd : (K : ℝ) < Real.sqrt (d : ℝ) := by
      rw [Real.lt_sqrt (by positivity)]
      have hsq : K * K < d := by dsimp [d, n]; omega
      have hsq' : ((K * K : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hsq
      simpa [pow_two, Nat.cast_mul] using hsq'
    linarith
  have hlt1 := bound_lt_one C hC d hd_ge1 hlarge
  have hbound' : |((∑ c : Fin d → ZMod 2,
      (@UniqueFactorizationMonoid.moebius P2 _ _ (polyOf2 d c) : ℤ) *
      (@UniqueFactorizationMonoid.moebius P2 _ _ (polyOf2 d c + (X ^ 2 + X)) : ℤ)) : ℝ)| < 1 := by
    refine lt_of_le_of_lt ?_ hlt1
    simpa using hspec
  linarith
