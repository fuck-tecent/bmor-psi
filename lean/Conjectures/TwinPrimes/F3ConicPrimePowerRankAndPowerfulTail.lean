import Mathlib

namespace PT
open Polynomial
abbrev P := Polynomial (ZMod 3)
abbrev Vec (k : ℕ) := Fin k → ZMod 3
noncomputable def poly : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
def G1 : Prop :=
  (∀ (x₀ y₀ : Polynomial (ZMod 3)),
    let g : Polynomial (ZMod 3) := EuclideanDomain.gcd x₀ y₀;
    let V : Polynomial (ZMod 3) := x₀ ^ 3 - Polynomial.X * y₀ ^ 3;
    V ≠ 0 → g ^ 3 ∣ V ∧ Squarefree (V / g ^ 3) ∧
      ∀ q : Polynomial (ZMod 3), Irreducible q → q ^ 2 ∣ V →
        emultiplicity q V ≤ 4 * emultiplicity q g)

def G2 : Prop :=
  (∀ (M t : ℕ), 1 ≤ M → ¬(3 ∣ M) →
    let N : ℕ := M - 1;
    let sLen : ℕ := (M + 2) / 3;
    let isV : Polynomial (ZMod 3) → Prop :=
      fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
    let isA : Polynomial (ZMod 3) → Prop :=
      fun V => isV (V - Polynomial.derivative (Polynomial.X ^ M));
    let Axy : Finset ((Fin sLen → ZMod 3) × (Fin sLen → ZMod 3)) :=
      @Finset.filter ((Fin sLen → ZMod 3) × (Fin sLen → ZMod 3))
        (fun p => isA (poly sLen p.1 ^ 3 - Polynomial.X * poly sLen p.2 ^ 3))
        (Classical.decPred _) Finset.univ;
    (∀ V : Polynomial (ZMod 3), isA V →
      ∃ p ∈ Axy, V = poly sLen p.1 ^ 3 - Polynomial.X * poly sLen p.2 ^ 3) ∧
    (Axy.card = 3 ^ (M - sLen)) ∧
    (((@Finset.filter ((Fin sLen → ZMod 3) × (Fin sLen → ZMod 3))
        (fun p => t ≤ (EuclideanDomain.gcd (poly sLen p.1) (poly sLen p.2)).natDegree)
        (Classical.decPred _) Axy).card : ℝ)
      ≤ (3 / 2 : ℝ) * (Axy.card : ℝ) * (3 : ℝ) ^ (-(t : ℤ))) ∧
    ((∑ p ∈ Axy, ((EuclideanDomain.gcd (poly sLen p.1) (poly sLen p.2)).natDegree : ℝ))
      ≤ (3 / 4 : ℝ) * (Axy.card : ℝ)))

def G3 : Prop :=
  (∀ (q γ X Y : Polynomial (ZMod 3)),
    q.Monic → Irreducible q → q ∣ (γ ^ 3 - Polynomial.X) →
    emultiplicity q (X ^ 3 - Polynomial.X * Y ^ 3) =
      min (3 * emultiplicity q (X - γ * Y)) (1 + 3 * emultiplicity q Y))

def G4 : Prop :=
  (∀ (k₁ k₂ : ℕ) (Qstar U₀ B : Polynomial (ZMod 3)),
    B.Monic → B ≠ 0 → IsCoprime B Qstar →
    (∀ q : Polynomial (ZMod 3), q.Monic → Irreducible q → q ∣ B → q ^ 2 ∣ B) →
    let primes : Finset (Polynomial (ZMod 3)) := (UniqueFactorizationMonoid.normalizedFactors B).toFinset;
    let expOf : Polynomial (ZMod 3) → ℕ := fun q => (UniqueFactorizationMonoid.normalizedFactors B).count q;
    let J_B : Polynomial (ZMod 3) := ∏ q ∈ primes, q ^ ((expOf q + 2) / 3);
    J_B.natDegree ≤ min k₁ k₂ →
    2 * J_B.natDegree ≤ B.natDegree ∧
    (∀ (X X' : Fin k₁ → ZMod 3) (Y Y' : Fin k₂ → ZMod 3),
      J_B ∣ (poly k₁ X' - poly k₁ X) → J_B ∣ (poly k₂ Y' - poly k₂ Y) →
      (B ∣ (U₀ + Qstar ^ 3 * (poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3)) ↔
       B ∣ (U₀ + Qstar ^ 3 * (poly k₁ X' ^ 3 - Polynomial.X * poly k₂ Y' ^ 3)))) ∧
    ((@Finset.filter ((Fin k₁ → ZMod 3) × (Fin k₂ → ZMod 3))
        (fun xy => B ∣ (U₀ + Qstar ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3)))
        (Classical.decPred _) Finset.univ).card : ℝ) / (3 : ℝ) ^ (k₁ + k₂)
      ≤ (∏ q ∈ primes, (3 : ℝ) ^ (-((((expOf q + 1) / 3 + (expOf q + 2) / 3) * q.natDegree : ℕ) : ℤ))) ∧
    (∏ q ∈ primes, (3 : ℝ) ^ (-((((expOf q + 1) / 3 + (expOf q + 2) / 3) * q.natDegree : ℕ) : ℤ)))
      ≤ (3 : ℝ) ^ (-(3 / 5 : ℝ) * (B.natDegree : ℝ)))

def G5 : Prop :=
  (∀ s : ℕ, 2 ≤ s →
    let Qstar : Polynomial (ZMod 3) := Polynomial.X + 1;
    let V₀ : Polynomial (ZMod 3) := Polynomial.X ^ (3 * s);
    (@Finset.filter ((Fin (s - 1) → ZMod 3) × (Fin (s - 1) → ZMod 3))
      (fun xy => V₀ ∣ (V₀ + Qstar ^ 3 * (poly (s - 1) xy.1 ^ 3 - Polynomial.X * poly (s - 1) xy.2 ^ 3)))
      (Classical.decPred _) Finset.univ).card = 1 ∧
    (3 : ℝ) ^ (-(2 * (s - 1) : ℤ)) > (3 : ℝ) ^ (-(2 * s : ℤ)))

def good (M : ℕ) (V : P) : Prop :=
  let v := V - Polynomial.derivative (Polynomial.X ^ M)
  (v = 0 ∨ v.natDegree < M-1) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0

def shape (M s : ℕ) (p : Vec s × Vec s) : Prop :=
  if M % 3 = 1 then
    (poly s p.1).coeff (s-1) = 1 ∧ (poly s p.2).coeff (s-1) = 0
  else (poly s p.2).coeff (s-1) = 1

noncomputable def box (M s : ℕ) : Finset (Vec s × Vec s) :=
  @Finset.filter _ (shape M s) (Classical.decPred _) Finset.univ

end PT

namespace PT
open Polynomial Finset

lemma poly_coeff (k : ℕ) (x : Vec k) (i : ℕ) :
    (poly k x).coeff i = if h : i < k then x ⟨i,h⟩ else 0 := by
  let f : P →+ ZMod 3 := ⟨⟨fun a => a.coeff i,coeff_zero _⟩,fun a b => coeff_add _ _ _⟩
  change f (poly k x) = _
  unfold poly
  rw [map_sum]
  change (∑ j : Fin k, (C (x j) * X ^ (j:ℕ)).coeff i) = _
  by_cases hi : i < k
  · rw [dite_eq_left hi, sum_eq_single (⟨i,hi⟩ : Fin k)]
    · simp
    · intro j _ hn
      have hne : (j:ℕ) ≠ i := fun he => hn (Fin.ext he)
      simp [Ne.symm hne]
    · simp
  · rw [dite_eq_right hi]
    apply sum_eq_zero
    intro j _
    have hne : (j:ℕ) ≠ i := by omega
    simp [Ne.symm hne]

lemma poly_inj (k : ℕ) : Function.Injective (poly k) := by
  intro a b he
  funext i
  have := congrArg (fun p : P => p.coeff i) he
  simpa [poly_coeff] using this

lemma poly_small (k : ℕ) (x : Vec k) : poly k x = 0 ∨ (poly k x).natDegree < k := by
  by_cases h : poly k x = 0
  · exact Or.inl h
  right
  by_contra! hn
  have hne := leadingCoeff_ne_zero.mpr h
  rw [← coeff_natDegree, poly_coeff, dite_eq_right (not_lt.mpr hn)] at hne
  exact hne rfl

end PT

namespace PT
open Polynomial

theorem derivCube (a : P) : derivative (a ^ 3) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero (ZMod 3) 3, map_zero, zero_mul, zero_mul]

theorem derivDvd {q f : P} (h : q ^ 2 ∣ f) : q ∣ derivative f := by
  simpa using pow_sub_one_dvd_derivative_of_pow_dvd h

theorem sqFreeForm {x y : P} (h : IsCoprime x y) : Squarefree (x ^ 3 - X * y ^ 3) := by
  intro q hd
  have hy : q ∣ y ^ 3 := by
    rw [← pow_two] at hd
    simpa only [map_sub, derivCube, derivative_mul, derivative_X,
      one_mul, mul_zero, add_zero, zero_sub, dvd_neg] using derivDvd hd
  have hx := (dvd_sub_left (dvd_mul_of_dvd_right hy X)).mp ((dvd_mul_right q q).trans hd)
  exact h.pow.isUnit_of_dvd' hx hy

theorem valArith (a b : ℕ∞) (hb : b < 2) (hh : 2 ≤ 3 * a + b) :
    3 * a + b ≤ 4 * a := by
  enat_to_nat
  omega

theorem g1 : G1 := by
  intro a b g v hv
  obtain ⟨x, hx⟩ : g ∣ a := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨y, hy⟩ : g ∣ b := EuclideanDomain.gcd_dvd_right a b
  let f := x ^ 3 - X * y ^ 3
  have he : v = g ^ 3 * f := by
    unfold v f
    rw [hx, hy]
    ring
  have hg : g ≠ 0 := by
    intro h
    apply hv
    rw [he, h, zero_pow (by decide : 3 ≠ 0), zero_mul]
  have hxy : IsCoprime x y := by
    refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, mul_left_cancel₀ hg ?_⟩
    calc
      _ = g * x * EuclideanDomain.gcdA a b + g * y * EuclideanDomain.gcdB a b := by ring
      _ = g * 1 := by rw [← hx, ← hy, ← EuclideanDomain.gcd_eq_gcd_ab, mul_one]
  have hs : Squarefree f := sqFreeForm hxy
  rw [he, mul_div_cancel_left₀ _ (pow_ne_zero 3 hg)]
  refine ⟨dvd_mul_right _ _, hs, ?_⟩
  intro q hq hd
  have hm := le_emultiplicity_of_pow_dvd hd
  rw [emultiplicity_mul hq.prime, emultiplicity_pow hq.prime] at hm ⊢
  have hb : emultiplicity q f < ((2 : ℕ) : ℕ∞) := by
    apply emultiplicity_lt_iff_not_dvd.mpr
    rw [pow_two]
    exact fun H => hq.not_isUnit (hs q H)
  norm_num only [Nat.cast_ofNat] at hm hb ⊢
  exact valArith _ _ hb hm

theorem valDistinct (a b : ℕ∞) (hb : b < ⊤) : 3 * a ≠ 1 + 3 * b := by
  enat_to_nat
  omega

theorem g3 : G3 := by
  intro q γ x y _ hq hd
  have hp := hq.prime
  have h1 : emultiplicity q (γ ^ 3 - X) = 1 := by
    rw [← Nat.cast_one (R := ℕ∞)]
    refine emultiplicity_eq_of_dvd_of_not_dvd (by simpa using hd) ?_
    intro hh
    have h := derivDvd hh
    rw [map_sub, derivCube, derivative_X, zero_sub, dvd_neg] at h
    exact hq.not_isUnit (isUnit_of_dvd_one h)
  by_cases hy : y = 0
  · simp [hy, emultiplicity_pow hp, ENat.mul_top]
  have he : x ^ 3 - X * y ^ 3 = (x - γ * y) ^ 3 + (γ ^ 3 - X) * y ^ 3 := by
    rw [sub_pow_char]
    ring
  rw [he, emultiplicity_add_eq_min] <;>
    simp only [emultiplicity_mul hp, emultiplicity_pow hp, h1, Nat.cast_ofNat]
  exact valDistinct _ _ (emultiplicity_lt_top.mpr (FiniteMultiplicity.of_prime_left hp hy))

end PT

namespace PT
open Polynomial Finset

lemma ncoeff (s : ℕ) (x : Vec s) (j : ℕ) (hj : s ≤ j) :
    (poly s x).coeff j = 0 := by
  rw [poly_coeff,dite_eq_right (by omega)]

def strip (i n : ℕ) (f : P) : Vec (n-i) := fun a => f.coeff (i+a.val)

lemma strip_inj {f g D : P} {i n : ℕ}
    (hd : D.natDegree = i) (hh : D ∣ f - g)
    (hfg : ∀ j, n ≤ j → f.coeff j = g.coeff j)
    (he : strip i n f = strip i n g) : f = g := by
  by_contra hn
  have hne := sub_ne_zero.mpr hn
  have hle := Polynomial.natDegree_le_of_dvd hh hne
  rw [hd] at hle
  let j := (f-g).natDegree
  have heq : f.coeff j = g.coeff j := by
    by_cases hj : n ≤ j
    · exact hfg j hj
    · change i ≤ j at hle
      have hh' := congrFun he (⟨j-i,by omega⟩ : Fin (n-i))
      simp only [strip,Nat.add_sub_of_le hle] at hh'
      exact hh'
  have hs := leadingCoeff_ne_zero.mpr hne
  rw [← coeff_natDegree, coeff_sub] at hs
  exact hs (sub_eq_zero.mpr heq)

lemma strip_vec {k : ℕ} (x y : Vec k) (D : P) (hD : D ∣ poly k x - poly k y)
    (he : strip D.natDegree k (poly k x) = strip D.natDegree k (poly k y)) :
    x = y := by
  apply poly_inj k
  exact strip_inj rfl hD (fun j hj => (ncoeff k x j hj).trans (ncoeff k y j hj).symm) he

lemma vec_card (k : ℕ) : Fintype.card (Vec k) = 3^k := by
  simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card]

lemma same_monic {f g : P} (hf : f.Monic) (hg : g.Monic)
    (i : ℕ) (hfi : f.natDegree = i) (hgi : g.natDegree = i)
    (hs : (fun j : Fin i => f.coeff j) = (fun j : Fin i => g.coeff j)) : f = g := by
  ext j
  rcases lt_trichotomy j i with h | h | h
  · exact congrFun hs ⟨j,h⟩
  · rw [h,← hfi,coeff_natDegree,hf.leadingCoeff,hfi,← hgi,coeff_natDegree,hg.leadingCoeff]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j),
        coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < j)]

noncomputable def gcdP (s : ℕ) (p : Vec s × Vec s) : P :=
  EuclideanDomain.gcd (poly s p.1) (poly s p.2)

lemma gcd_info (M s : ℕ) (p : Vec s × Vec s) (hp : shape M s p) :
    gcdP s p ≠ 0 ∧ (gcdP s p).natDegree < s := by
  have hl {x : Vec s} (he : (poly s x).coeff (s-1) = 1) (hd : gcdP s p ∣ poly s x) :
      gcdP s p ≠ 0 ∧ (gcdP s p).natDegree < s := by
    have hne : poly s x ≠ 0 := by intro h; simp [h] at he
    exact ⟨ne_zero_of_dvd_ne_zero hne hd,
      (natDegree_le_of_dvd hd hne).trans_lt ((poly_small _ _).resolve_left hne)⟩
  unfold shape at hp
  split at hp
  · exact hl hp.1 (EuclideanDomain.gcd_dvd_left _ _)
  · exact hl hp (EuclideanDomain.gcd_dvd_right _ _)

lemma shape_high {M s : ℕ} (p q : Vec s × Vec s) (hp : shape M s p) (hq : shape M s q) :
    (∀ j, (if M % 3 = 1 then s-1 else s) ≤ j →
      (poly s p.1).coeff j = (poly s q.1).coeff j) ∧
    (∀ j, s-1 ≤ j → (poly s p.2).coeff j = (poly s q.2).coeff j) := by
  unfold shape at hp hq
  constructor
  · intro j hj
    by_cases h : s ≤ j
    · rw [ncoeff _ _ _ h,ncoeff _ _ _ h]
    split at hj
    · rename_i hh
      rw [ite_eq_left hh] at hp hq
      rw [show j = s-1 by omega,hp.1,hq.1]
    · omega
  · intro j hj
    by_cases h : s ≤ j
    · rw [ncoeff _ _ _ h,ncoeff _ _ _ h]
    rw [show j = s-1 by omega]
    by_cases hh : M % 3 = 1
    · rw [ite_eq_left hh] at hp hq
      rw [hp.2,hq.2]
    · rw [ite_eq_right hh] at hp hq
      rw [hp,hq]

lemma gcd_count (M s : ℕ) (hM : 1 ≤ M) (h3 : ¬ 3 ∣ M) (hs : s = (M+2)/3) (i : ℕ) :
    ((box M s).filter (fun p => (gcdP s p).natDegree = i)).card * 3^i ≤ 3^(M-s) := by
  classical
  let S := (box M s).filter (fun p => (gcdP s p).natDegree = i)
  change S.card * 3^i ≤ _
  have hmem (p : Vec s × Vec s) (hp : p ∈ S) :
      shape M s p ∧ (gcdP s p).natDegree = i :=
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  by_cases he : S.Nonempty
  · obtain ⟨p,hp⟩ := he
    have hsmall := (gcd_info M s p (hmem p hp).1).2
    rw [(hmem p hp).2] at hsmall
    let k := if M % 3 = 1 then s-1 else s
    let D (p : Vec s × Vec s) := normalize (gcdP s p)
    let code (p : Vec s × Vec s) : Vec i × Vec (k-i) × Vec (s-1-i) :=
      (fun j => (D p).coeff j, strip i k (poly s p.1), strip i (s-1) (poly s p.2))
    have hc : S.card ≤ (univ : Finset (Vec i × Vec (k-i) × Vec (s-1-i))).card := by
      refine card_le_card_of_injOn code (fun _ _ => mem_univ _) ?_
      intro x hx y hy hxy
      obtain ⟨hxs,hxi⟩ := hmem x hx
      obtain ⟨hys,hyi⟩ := hmem y hy
      have hdx : (D x).natDegree = i := natDegree_normalize.trans hxi
      have hdy : (D y).natDegree = i := natDegree_normalize.trans hyi
      have hD : D x = D y := same_monic (monic_normalize (gcd_info M s x hxs).1)
        (monic_normalize (gcd_info M s y hys).1) i hdx hdy (congrArg Prod.fst hxy)
      have ht := shape_high x y hxs hys
      have hf : D x ∣ poly s x.1 - poly s y.1 := by
        apply dvd_sub
        · exact normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
        · rw [hD]
          exact normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
      have hg : D x ∣ poly s x.2 - poly s y.2 := by
        apply dvd_sub
        · exact normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
        · rw [hD]
          exact normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
      have hb := congrArg Prod.snd hxy
      exact Prod.ext (poly_inj s (strip_inj hdx hf ht.1 (congrArg Prod.fst hb)))
        (poly_inj s (strip_inj hdx hg ht.2 (congrArg Prod.snd hb)))
    simp only [card_univ,Fintype.card_prod,vec_card] at hc
    apply le_trans (Nat.mul_le_mul_right _ hc)
    simp only [← pow_add]
    have hx : M % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    apply Nat.pow_le_pow_right (by decide : 0 < 3)
    unfold k
    split <;> omega
  · simp [not_nonempty_iff_eq_empty.mp he]

end PT

namespace PT
open Polynomial

private theorem cubePairCoeff (a b : P) (i : ℕ) :
    (a ^ 3 - X * b ^ 3).coeff i =
      if i % 3 = 0 then a.coeff (i / 3) else if i % 3 = 1 then -b.coeff (i / 3) else 0 := by
  rw [coeff_sub, ← ZMod.expand_card, ← ZMod.expand_card]
  cases i with
  | zero =>
    rw [coeff_X_mul_zero, sub_zero, coeff_expand (by decide), ite_eq_left (dvd_zero _), ite_eq_left rfl]
  | succ i =>
    rw [coeff_X_mul, coeff_expand (by decide), coeff_expand (by decide)]
    by_cases h : 3 ∣ i
    · rw [ite_eq_left h, ite_eq_right (show ¬3 ∣ i + 1 by omega), zero_sub,
        ite_eq_right (show (i + 1) % 3 ≠ 0 by omega), ite_eq_left (show (i + 1) % 3 = 1 by omega),
        show (i + 1) / 3 = i / 3 by omega]
    · rw [ite_eq_right h, sub_zero, ite_eq_right (show (i + 1) % 3 ≠ 1 by omega)]
      simp only [Nat.dvd_iff_mod_eq_zero]

private theorem good_coeff_iff (M : ℕ) (hM : 1 ≤ M) (h3 : ¬ 3 ∣ M) (V : P) :
    good M V ↔ V.coeff (M-1) = (M : ZMod 3) ∧
      (∀ i, M ≤ i → V.coeff i = 0) ∧ (∀ i : ℕ, i % 3 = 2 → V.coeff i = 0) := by
  have hz (v : P) : v = 0 ∨ v.natDegree < M - 1 ↔ ∀ i, M - 1 ≤ i → v.coeff i = 0 := by
    constructor
    · rintro (rfl | h) i hi
      · exact coeff_zero i
      · exact coeff_eq_zero_of_natDegree_lt (h.trans_le hi)
    · intro h
      by_cases hv : v = 0
      · exact Or.inl hv
      · exact Or.inr (lt_of_not_ge fun he => (leadingCoeff_ne_zero.mpr hv) (h _ he))
  simp only [good, hz]
  simp only [coeff_sub, derivative_X_pow, coeff_C_mul_X_pow, sub_eq_zero]
  constructor
  · rintro ⟨hi, hj⟩
    exact ⟨(hi _ le_rfl).trans (ite_eq_left rfl),
      fun i h => (hi i (by omega)).trans (ite_eq_right (by omega)),
      fun i h => (hj i h).trans (ite_eq_right (by omega))⟩
  · rintro ⟨he, hi, hj⟩
    constructor
    · intro i h
      split
      · subst i; exact he
      · exact hi i (by omega)
    · intro i h
      rw [ite_eq_right (by omega)]
      exact hj i h

theorem shape_iff (M s : ℕ) (hM : 1 ≤ M) (h3 : ¬ 3 ∣ M) (hs : s = (M+2)/3)
    (p : Vec s × Vec s) :
    good M (poly s p.1 ^ 3 - X * poly s p.2 ^ 3) ↔ shape M s p := by
  let V := poly s p.1 ^ 3 - X * poly s p.2 ^ 3
  have h0 : V.coeff (3 * (s-1)) = (poly s p.1).coeff (s-1) := by
    rw [cubePairCoeff, ite_eq_left (by omega), show 3 * (s-1) / 3 = s-1 by omega]
  have h1 : V.coeff (3 * (s-1) + 1) = -(poly s p.2).coeff (s-1) := by
    rw [cubePairCoeff, ite_eq_right (by omega), ite_eq_left (by omega),
      show (3 * (s-1) + 1) / 3 = s-1 by omega]
  have h2 (i : ℕ) (hi : i % 3 = 2) : V.coeff i = 0 := by
    rw [cubePairCoeff, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hz (i : ℕ) (hi : 3 * (s-1) + 1 < i) : V.coeff i = 0 := by
    rw [cubePairCoeff]
    split_ifs
    · rw [poly_coeff, dite_eq_right (by omega)]
    · rw [poly_coeff, dite_eq_right (by omega), neg_zero]
    · rfl
  rw [good_coeff_iff M hM h3 V, and_iff_left h2, ← ZMod.natCast_mod M 3]
  unfold shape
  split
  next hm =>
    rw [show M-1 = 3 * (s-1) by omega, h0, hm, Nat.cast_one]
    apply and_congr_right'
    constructor
    · intro h
      exact neg_eq_zero.mp (h1.symm.trans (h _ (by omega)))
    · intro hy i hi
      rcases eq_or_lt_of_le (show 3 * (s-1) + 1 ≤ i by omega) with rfl | h
      · rw [h1, hy, neg_zero]
      · exact hz i h
  next hm =>
    rw [show M-1 = 3 * (s-1) + 1 by omega, h1, show M % 3 = 2 by omega,
      show ((2 : ℕ) : ZMod 3) = -1 by decide, neg_inj, and_iff_left (fun i h => hz i (by omega))]

theorem represent (M s : ℕ) (hM : 1 ≤ M) (h3 : ¬ 3 ∣ M) (hs : s = (M+2)/3)
    (V : P) (hv : good M V) :
    ∃ p : Vec s × Vec s, V = poly s p.1 ^ 3 - X * poly s p.2 ^ 3 := by
  obtain ⟨_, hz, h2⟩ := (good_coeff_iff M hM h3 V).mp hv
  refine ⟨(fun i => V.coeff (3 * i.val), fun i => -V.coeff (3 * i.val + 1)), ?_⟩
  ext i
  rw [cubePairCoeff, poly_coeff, poly_coeff]
  by_cases hi : i / 3 < s
  · rw [dite_eq_left hi, dite_eq_left hi]
    dsimp only
    split_ifs
    · rw [show 3 * (i / 3) = i by omega]
    · rw [show 3 * (i / 3) + 1 = i by omega, neg_neg]
    · exact h2 i (by omega)
  · rw [dite_eq_right hi, dite_eq_right hi, neg_zero, hz i (by omega)]
    split_ifs <;> rfl

end PT

namespace PT
open Finset

theorem box_card (M s : ℕ) (hM : 1 ≤ M) (h3 : ¬ 3 ∣ M) (hs : s = (M+2)/3) :
    (box M s).card = 3 ^ (M-s) := by
  obtain _ | n := s
  · omega
  let A (a : ZMod 3) := univ.filter fun x : Vec (n+1) => x (Fin.last n) = a
  have cv (k : ℕ) : (univ : Finset (Vec k)).card = 3^k := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have ca (a : ZMod 3) : (A a).card = 3^n := by
    rw [← cv n]
    refine card_bij' (fun x _ => Fin.init x)
      (fun v _ => Fin.snoc (α := fun _ => ZMod 3) v a) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro v _
      exact mem_filter.mpr ⟨mem_univ _, Fin.snoc_last _ _⟩
    · intro x hx
      have ha : x (Fin.last n) = a := (mem_filter.mp hx).2
      rw [← ha]
      exact Fin.snoc_init_self x
    · intro v _
      exact Fin.init_snoc _ _
  have hc (v : Vec (n+1)) : (poly (n+1) v).coeff (n+1-1) = v (Fin.last n) := by
    rw [Nat.add_sub_cancel, poly_coeff, dite_eq_left (Nat.lt_succ_self _)]
    rfl
  by_cases hm : M % 3 = 1
  · have hb : box M (n+1) = A 1 ×ˢ A 0 := by
      ext p
      simp only [box, mem_filter, mem_univ, true_and, shape, ite_eq_left hm, hc, mem_product, A]
    rw [hb, card_product, ca, ca, ← pow_add, show M - (n+1) = n+n by omega]
  · have hb : box M (n+1) = univ ×ˢ A 1 := by
      ext p
      simp only [box, mem_filter, mem_univ, true_and, shape, ite_eq_right hm, hc, mem_product, A]
    rw [hb, card_product, cv, ca, ← pow_add, show M - (n+1) = (n+1)+n by omega]

end PT

namespace PT

theorem tail (ι : Type) (S : Finset ι) (d : ι → ℕ) (t : ℕ)
    (h : ∀ i : ℕ, ((S.filter fun p => d p = i).card : ℝ) * (3 : ℝ)^i ≤ S.card) :
    ((S.filter fun p => t ≤ d p).card : ℝ) ≤ (3/2 : ℝ) * (S.card : ℝ) * (3 : ℝ)^(-(t : ℤ)) ∧
    (∑ p ∈ S, (d p : ℝ)) ≤ (3/4 : ℝ) * (S.card : ℝ) := by
  let T (i : ℕ) := ((S.filter fun p => i ≤ d p).card : ℝ)
  let E (i : ℕ) := ∑ p ∈ S, ((d p - i : ℕ) : ℝ)
  have aux (n i : ℕ) (hi : S.sup d < i + n) :
      T i * 3^i ≤ 3/2 * S.card ∧ E i * 3^i ≤ 3/4 * S.card := by
    induction n generalizing i with
    | zero =>
      have lt (p) (hp : p ∈ S) : d p < i := lt_of_le_of_lt (Finset.le_sup hp) hi
      have ht : T i = 0 := by
        unfold T
        rw [Finset.filter_eq_empty_iff.mpr (fun p hp => (lt p hp).not_ge),
          Finset.card_empty, Nat.cast_zero]
      have he : E i = 0 := Finset.sum_eq_zero fun p hp => by
        rw [Nat.sub_eq_zero_of_le (lt p hp).le, Nat.cast_zero]
      rw [ht, he, zero_mul]
      constructor <;> positivity
    | succ n ih =>
      obtain ⟨ht, he⟩ := ih (i+1) (by omega)
      rw [pow_succ] at ht he
      have hT : T i = ((S.filter fun p => d p = i).card : ℝ) + T (i+1) := by
        unfold T
        rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs <;> norm_num1 <;> omega
      have hE : E i = T (i+1) + E (i+1) := by
        unfold E T
        rw [← Finset.sum_boole, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        split <;> norm_cast <;> omega
      rw [hT, hE, add_mul, add_mul]
      constructor
      · linarith only [ht, h i]
      · linarith only [ht, he]
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact ⟨(aux (S.sup d + 1) t (by omega)).1,
    by simpa only [E, Nat.sub_zero, pow_zero, mul_one] using (aux (S.sup d + 1) 0 (by omega)).2⟩

end PT

namespace PT
open Polynomial Finset

theorem g2 : G2 := by
  classical
  intro M t hM h3 N s isV isA Axy
  have heq : Axy = box M s := by
    ext p
    simp only [Axy,box,mem_filter,mem_univ,true_and]
    exact shape_iff M s hM h3 rfl p
  have hcard := box_card M s hM h3 rfl
  rw [heq]
  refine ⟨?_,hcard,?_⟩
  · intro V hV
    obtain ⟨p,hp⟩ := represent M s hM h3 rfl V hV
    refine ⟨p,?_,hp⟩
    simp only [box,mem_filter,mem_univ,true_and]
    apply (shape_iff M s hM h3 rfl p).mp
    rw [← hp]
    exact hV
  have hh := tail _ (box M s) (fun p => (gcdP s p).natDegree) t (by
    intro i
    rw [hcard]
    exact_mod_cast gcd_count M s hM h3 rfl i)
  have aux (f : Vec s × Vec s → ℕ) :
      @Finset.filter _ (fun p => t ≤ f p) (Classical.decPred _) (box M s) =
        (box M s).filter (fun p => t ≤ f p) := by ext; simp
  rw [aux (fun p => (EuclideanDomain.gcd (poly s p.1) (poly s p.2)).natDegree)]
  exact hh

end PT

namespace PT
open Polynomial UniqueFactorizationMonoid

noncomputable def fJ (B : P) : P :=
  ∏ q ∈ (normalizedFactors B).toFinset, q ^ (((normalizedFactors B).count q + 2) / 3)

noncomputable def fK (B : P) : P :=
  ∏ q ∈ (normalizedFactors B).toFinset, q ^ (((normalizedFactors B).count q + 1) / 3)

lemma fCube {q x : P} {e : ℕ} (hq : Irreducible q) (hd : q ^ e ∣ x ^ 3) :
    q ^ ((e + 2) / 3) ∣ x := by
  by_cases hx : x = 0
  · rw [hx]; exact dvd_zero _
  rw [(FiniteMultiplicity.of_prime_left hq.prime hx).pow_dvd_iff_le_multiplicity]
  rw [(FiniteMultiplicity.of_prime_left hq.prime (pow_ne_zero 3 hx)).pow_dvd_iff_le_multiplicity,
    multiplicity_pow hq.prime] at hd
  omega

set_option maxHeartbeats 800000 in
lemma fFacts (B : P) (hm : B.Monic)
    (hp : ∀ q : P, q.Monic → Irreducible q → q ∣ B → q ^ 2 ∣ B) :
    fJ B ≠ 0 ∧ fK B ≠ 0 ∧ B ∣ (fJ B) ^ 3 ∧
    (∀ x : P, B ∣ x ^ 3 → fJ B ∣ x) ∧ (∀ x y : P, B ∣ x ^ 3 - X * y ^ 3 → fK B ∣ y) ∧
    (fK B).natDegree ≤ (fJ B).natDegree ∧ 2 * (fJ B).natDegree ≤ B.natDegree ∧
    3 * B.natDegree ≤ 5 * ((fK B).natDegree + (fJ B).natDegree) ∧
    (fK B).natDegree + (fJ B).natDegree = ∑ q ∈ (normalizedFactors B).toFinset,
      (((normalizedFactors B).count q + 1) / 3 + ((normalizedFactors B).count q + 2) / 3)
        * q.natDegree := by
  let s := (normalizedFactors B).toFinset
  let e := fun q : P => (normalizedFactors B).count q
  let j := fun q => (e q + 2) / 3
  let k := fun q => (e q + 1) / 3
  let F := fun n : P → ℕ => ∏ q ∈ s, q ^ n q
  have hq (q : P) (h : q ∈ s) : Irreducible q ∧ q.Monic ∧ q ∣ B :=
    (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp h)
  have he (q : P) (h : q ∈ s) : 2 ≤ e q := by
    obtain ⟨hi, hmon, hd⟩ := hq q h
    have h2 := hp q hmon hi hd
    rwa [(FiniteMultiplicity.of_prime_left hi.prime hm.ne_zero).pow_dvd_iff_le_multiplicity,
      multiplicity_eq_count_normalizedFactors hi, hmon.normalize_eq_self] at h2
  have hB : F e = B := (Finset.prod_multiset_count _).symm.trans
    ((prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self)
  have hd (q : P) (h : q ∈ s) : q ^ e q ∣ B :=
    (Finset.dvd_prod_of_mem (fun r => r ^ e r) h).trans (dvd_of_eq hB)
  have hn (n : P → ℕ) (q : P) (h : q ∈ s) : q ^ n q ≠ 0 :=
    pow_ne_zero _ (hq q h).1.ne_zero
  have hdg (n : P → ℕ) : (F n).natDegree = ∑ q ∈ s, n q * q.natDegree := by
    unfold F
    rw [natDegree_prod _ _ (hn n)]
    simp only [natDegree_pow]
  have hdiv (n : P → ℕ) (x : P) (h : ∀ q ∈ s, q ^ n q ∣ x) : F n ∣ x := by
    refine Finset.prod_dvd_of_coprime ?_ h
    intro q hq' r hr hne
    obtain ⟨iq, mq, _⟩ := hq q hq'
    obtain ⟨ir, mr, _⟩ := hq r hr
    refine IsCoprime.pow (iq.coprime_iff_not_dvd.mpr fun hqr => hne ?_)
    have ha := iq.associated_of_dvd ir hqr
    exact mq.normalize_eq_self.symm.trans ((normalize_eq_normalize_iff.mpr
      (dvd_dvd_iff_associated.mpr ha)).trans mr.normalize_eq_self)
  have hJ : (fJ B).natDegree = ∑ q ∈ s, j q * q.natDegree := hdg j
  have hK : (fK B).natDegree = ∑ q ∈ s, k q * q.natDegree := hdg k
  have hD := hdg e
  rw [hB] at hD
  have hsum : (fK B).natDegree + (fJ B).natDegree = ∑ q ∈ s, (k q + j q) * q.natDegree := by
    simp only [hK, hJ, add_mul, Finset.sum_add_distrib]
  refine ⟨Finset.prod_ne_zero_iff.mpr (hn j), Finset.prod_ne_zero_iff.mpr (hn k),
    ?_, ?_, ?_, ?_, ?_, ?_, hsum⟩
  · change B ∣ (∏ q ∈ s, q ^ j q) ^ 3
    rw [← hB, ← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q _ => ?_
    rw [← pow_mul]
    exact pow_dvd_pow q (by unfold j; omega)
  · intro x hx
    exact hdiv j x fun q h => fCube (hq q h).1 ((hd q h).trans hx)
  · intro x y hxy
    apply hdiv k y
    intro q h
    have hy := pow_sub_one_dvd_derivative_of_pow_dvd ((hd q h).trans hxy)
    simp only [map_sub, derivative_mul, derivative_X, derivative_pow, CharP.cast_eq_zero (ZMod 3) 3,
      map_zero, zero_mul, one_mul, mul_zero, add_zero, zero_sub, dvd_neg] at hy
    have h₂ := he q h
    rw [show k q = (e q - 1 + 2) / 3 by unfold k; omega]
    exact fCube (hq q h).1 hy
  · rw [hK, hJ]
    exact Finset.sum_le_sum fun q _ => Nat.mul_le_mul_right _ (by unfold j k; omega)
  · rw [hJ, hD, Finset.mul_sum]
    refine Finset.sum_le_sum fun q h => ?_
    rw [← mul_assoc]
    have := he q h
    exact Nat.mul_le_mul_right _ (by unfold j; omega)
  · rw [hsum, hD, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q h => ?_
    rw [← mul_assoc, ← mul_assoc]
    have := he q h
    exact Nat.mul_le_mul_right _ (by unfold j k; omega)

end PT

namespace PT
open Polynomial UniqueFactorizationMonoid

lemma ratio (k l N : ℕ) (B : P) (hm : B.Monic)
    (hp : ∀ q : P, q.Monic → Irreducible q → q ∣ B → q ^ 2 ∣ B)
    (hk : (fJ B).natDegree ≤ min k l)
    (hc : N ≤ 3 ^ ((k - (fJ B).natDegree) + (l - (fK B).natDegree))) :
    let primes := (normalizedFactors B).toFinset
    let expOf := fun q : P => (normalizedFactors B).count q
    (N : ℝ) / (3 : ℝ) ^ (k + l)
      ≤ (∏ q ∈ primes, (3 : ℝ) ^ (-((((expOf q + 1) / 3 + (expOf q + 2) / 3) * q.natDegree : ℕ) : ℤ))) ∧
    (∏ q ∈ primes, (3 : ℝ) ^ (-((((expOf q + 1) / 3 + (expOf q + 2) / 3) * q.natDegree : ℕ) : ℤ)))
      ≤ (3 : ℝ) ^ (-(3 / 5 : ℝ) * (B.natDegree : ℝ)) := by
  obtain ⟨_, _, _, _, _, hKJ, _, h35, hs⟩ := fFacts B hm hp
  dsimp only
  simp only [zpow_neg, zpow_natCast, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← hs]
  constructor
  · rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h : N * 3 ^ ((fK B).natDegree + (fJ B).natDegree) ≤ 3 ^ (k + l) := by
      refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
      rw [← pow_add]
      congr 1
      omega
    exact_mod_cast h
  · rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : 3 * (B.natDegree : ℝ) ≤ 5 * (((fK B).natDegree + (fJ B).natDegree : ℕ) : ℝ) := by
      exact_mod_cast h35
    linarith only [h]

end PT

namespace PT
open Polynomial Finset

noncomputable def testPoly (U Q x y : P) := U + Q^3 * (x^3 - X * y^3)

lemma difference (U Q x y x' y' : P) :
    testPoly U Q x y - testPoly U Q x' y' =
      Q^3 * ((x-x')^3 - X * (y-y')^3) := by
  unfold testPoly
  rw [sub_pow_char, sub_pow_char]
  ring

lemma block_const (U Q B J x y x' y' : P) (hBJ : B ∣ J^3)
    (hx : J ∣ x'-x) (hy : J ∣ y'-y) :
    B ∣ testPoly U Q x y ↔ B ∣ testPoly U Q x' y' := by
  have h : B ∣ testPoly U Q x' y' - testPoly U Q x y := by
    rw [difference]
    exact dvd_mul_of_dvd_right (dvd_sub (hBJ.trans (pow_dvd_pow_of_dvd hx 3))
      (dvd_mul_of_dvd_right (hBJ.trans (pow_dvd_pow_of_dvd hy 3)) X)) _
  exact ⟨fun h1 => (dvd_sub_left h1).mp h,fun h2 => (dvd_sub_right h2).mp h⟩

lemma block_count (k l : ℕ) (U Q B J K : P) (hq : IsCoprime B Q)
    (hJ : ∀ x : P, B ∣ x^3 → J ∣ x)
    (hK : ∀ x y : P, B ∣ x^3 - X * y^3 → K ∣ y)
    (D : Finset (Vec k × Vec l))
    (hw : ∀ p ∈ D, B ∣ testPoly U Q (poly k p.1) (poly l p.2)) :
    D.card ≤ 3 ^ ((k - J.natDegree) + (l - K.natDegree)) := by
  let tag (p : Vec k × Vec l) : Vec (k-J.natDegree) × Vec (l-K.natDegree) :=
    (strip J.natDegree k (poly k p.1), strip K.natDegree l (poly l p.2))
  have he : D.card ≤ (univ : Finset (Vec (k-J.natDegree) × Vec (l-K.natDegree))).card := by
    refine card_le_card_of_injOn tag (fun _ _ => mem_univ _) ?_
    intro p hp r hr heq
    have h := dvd_sub (hw p hp) (hw r hr)
    rw [difference] at h
    have hs := hq.pow_right.dvd_of_dvd_mul_left h
    have hy := strip_vec p.2 r.2 K (hK _ _ hs) (congrArg Prod.snd heq)
    rw [hy,sub_self,zero_pow (by decide : 3 ≠ 0),mul_zero,sub_zero] at hs
    exact Prod.ext (strip_vec p.1 r.1 J (hJ _ hs) (congrArg Prod.fst heq)) hy
  simpa only [card_univ,Fintype.card_prod,vec_card,pow_add] using he

theorem g4 : G4 := by
  classical
  intro k l Q U B hm _ hq hp primes expOf J hk
  obtain ⟨_,_,hBJ,hJ,hK,_,h2,_,_⟩ := fFacts B hm hp
  refine ⟨h2,fun x x' y y' hx hy => block_const U Q B J _ _ _ _ hBJ hx hy,?_⟩
  let D := @Finset.filter (Vec k × Vec l)
    (fun xy => B ∣ (U + Q ^ 3 * (poly k xy.1 ^ 3 - X * poly l xy.2 ^ 3)))
    (Classical.decPred _) Finset.univ
  have hw : ∀ p ∈ D, B ∣ testPoly U Q (poly k p.1) (poly l p.2) := by
    intro p h
    simp only [D,mem_filter,mem_univ,true_and] at h
    exact h
  exact ratio k l D.card B hm hp hk (block_count k l U Q B J (fK B) hq hJ hK D hw)

end PT

namespace PT
open Polynomial Finset

theorem short_pair {s : ℕ} (hs : 2 ≤ s) (a b : Vec (s - 1))
    (hd : X ^ (3*s) ∣ poly (s-1) a ^ 3 - X * poly (s-1) b ^ 3) :
    a = 0 ∧ b = 0 := by
  have hdeg (v : Vec (s-1)) : (poly (s-1) v).natDegree < s - 1 := by
    rcases poly_small _ v with h | h
    · rw [h, natDegree_zero]
      omega
    exact h
  have he := eq_zero_of_dvd_of_natDegree_lt hd (by
    rw [natDegree_X_pow]
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [natDegree_pow]
      have := hdeg a
      omega
    · refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X, natDegree_pow]
      have := hdeg b
      omega)
  have hb : poly (s-1) b ^ 3 = 0 := by
    have h := congrArg derivative he
    simpa only [map_sub, derivCube, derivative_mul, derivative_X,
      one_mul, mul_zero, add_zero, zero_sub, map_zero, neg_eq_zero] using h
  rw [hb, mul_zero, sub_zero] at he
  have hz : poly (s-1) 0 = 0 := by simp [poly]
  exact ⟨poly_inj _ ((eq_zero_of_pow_eq_zero he).trans hz.symm),
    poly_inj _ ((eq_zero_of_pow_eq_zero hb).trans hz.symm)⟩

theorem g5 : G5 := by
  classical
  intro s hs Q V
  constructor
  · have hq : IsCoprime (X : P) (X + 1) := ⟨-1, 1, by ring⟩
    have hc : IsCoprime V (Q ^ 3) := hq.pow
    refine Finset.card_eq_one.mpr ⟨(0,0), ?_⟩
    ext ⟨a,b⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rw [dvd_add_right dvd_rfl]
    constructor
    · intro hd
      obtain ⟨ha,hb⟩ := short_pair hs a b (hc.dvd_of_dvd_mul_left hd)
      rw [ha, hb]
    · intro he
      cases he
      simp [poly]
  · exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

end PT


theorem Conjectures.TwinPrimes.F3ConicPrimePowerRankAndPowerfulTail : ((
  let poly : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  (∀ (x₀ y₀ : Polynomial (ZMod 3)),
    let g : Polynomial (ZMod 3) := EuclideanDomain.gcd x₀ y₀;
    let V : Polynomial (ZMod 3) := x₀ ^ 3 - Polynomial.X * y₀ ^ 3;
    V ≠ 0 → g ^ 3 ∣ V ∧ Squarefree (V / g ^ 3) ∧
      ∀ q : Polynomial (ZMod 3), Irreducible q → q ^ 2 ∣ V →
        emultiplicity q V ≤ 4 * emultiplicity q g) ∧
  (∀ (M t : ℕ), 1 ≤ M → ¬(3 ∣ M) →
    let N : ℕ := M - 1;
    let sLen : ℕ := (M + 2) / 3;
    let isV : Polynomial (ZMod 3) → Prop :=
      fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
    let isA : Polynomial (ZMod 3) → Prop :=
      fun V => isV (V - Polynomial.derivative (Polynomial.X ^ M));
    let Axy : Finset ((Fin sLen → ZMod 3) × (Fin sLen → ZMod 3)) :=
      @Finset.filter ((Fin sLen → ZMod 3) × (Fin sLen → ZMod 3))
        (fun p => isA (poly sLen p.1 ^ 3 - Polynomial.X * poly sLen p.2 ^ 3))
        (Classical.decPred _) Finset.univ;
    (∀ V : Polynomial (ZMod 3), isA V →
      ∃ p ∈ Axy, V = poly sLen p.1 ^ 3 - Polynomial.X * poly sLen p.2 ^ 3) ∧
    (Axy.card = 3 ^ (M - sLen)) ∧
    (((@Finset.filter ((Fin sLen → ZMod 3) × (Fin sLen → ZMod 3))
        (fun p => t ≤ (EuclideanDomain.gcd (poly sLen p.1) (poly sLen p.2)).natDegree)
        (Classical.decPred _) Axy).card : ℝ)
      ≤ (3 / 2 : ℝ) * (Axy.card : ℝ) * (3 : ℝ) ^ (-(t : ℤ))) ∧
    ((∑ p ∈ Axy, ((EuclideanDomain.gcd (poly sLen p.1) (poly sLen p.2)).natDegree : ℝ))
      ≤ (3 / 4 : ℝ) * (Axy.card : ℝ))) ∧
  (∀ (q γ X Y : Polynomial (ZMod 3)),
    q.Monic → Irreducible q → q ∣ (γ ^ 3 - Polynomial.X) →
    emultiplicity q (X ^ 3 - Polynomial.X * Y ^ 3) =
      min (3 * emultiplicity q (X - γ * Y)) (1 + 3 * emultiplicity q Y)) ∧
  (∀ (k₁ k₂ : ℕ) (Qstar U₀ B : Polynomial (ZMod 3)),
    B.Monic → B ≠ 0 → IsCoprime B Qstar →
    (∀ q : Polynomial (ZMod 3), q.Monic → Irreducible q → q ∣ B → q ^ 2 ∣ B) →
    let primes : Finset (Polynomial (ZMod 3)) := (UniqueFactorizationMonoid.normalizedFactors B).toFinset;
    let expOf : Polynomial (ZMod 3) → ℕ := fun q => (UniqueFactorizationMonoid.normalizedFactors B).count q;
    let J_B : Polynomial (ZMod 3) := ∏ q ∈ primes, q ^ ((expOf q + 2) / 3);
    J_B.natDegree ≤ min k₁ k₂ →
    2 * J_B.natDegree ≤ B.natDegree ∧
    (∀ (X X' : Fin k₁ → ZMod 3) (Y Y' : Fin k₂ → ZMod 3),
      J_B ∣ (poly k₁ X' - poly k₁ X) → J_B ∣ (poly k₂ Y' - poly k₂ Y) →
      (B ∣ (U₀ + Qstar ^ 3 * (poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3)) ↔
       B ∣ (U₀ + Qstar ^ 3 * (poly k₁ X' ^ 3 - Polynomial.X * poly k₂ Y' ^ 3)))) ∧
    ((@Finset.filter ((Fin k₁ → ZMod 3) × (Fin k₂ → ZMod 3))
        (fun xy => B ∣ (U₀ + Qstar ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3)))
        (Classical.decPred _) Finset.univ).card : ℝ) / (3 : ℝ) ^ (k₁ + k₂)
      ≤ (∏ q ∈ primes, (3 : ℝ) ^ (-((((expOf q + 1) / 3 + (expOf q + 2) / 3) * q.natDegree : ℕ) : ℤ))) ∧
    (∏ q ∈ primes, (3 : ℝ) ^ (-((((expOf q + 1) / 3 + (expOf q + 2) / 3) * q.natDegree : ℕ) : ℤ)))
      ≤ (3 : ℝ) ^ (-(3 / 5 : ℝ) * (B.natDegree : ℝ))) ∧
  (∀ s : ℕ, 2 ≤ s →
    let Qstar : Polynomial (ZMod 3) := Polynomial.X + 1;
    let V₀ : Polynomial (ZMod 3) := Polynomial.X ^ (3 * s);
    (@Finset.filter ((Fin (s - 1) → ZMod 3) × (Fin (s - 1) → ZMod 3))
      (fun xy => V₀ ∣ (V₀ + Qstar ^ 3 * (poly (s - 1) xy.1 ^ 3 - Polynomial.X * poly (s - 1) xy.2 ^ 3)))
      (Classical.decPred _) Finset.univ).card = 1 ∧
    (3 : ℝ) ^ (-(2 * (s - 1) : ℤ)) > (3 : ℝ) ^ (-(2 * s : ℤ)))
)) := by
  exact ⟨PT.g1,PT.g2,PT.g3,PT.g4,PT.g5⟩
