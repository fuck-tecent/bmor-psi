import Mathlib

section

noncomputable section
namespace EQ
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

def poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
  fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

def monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
  fun k c => Polynomial.X ^ k + poly k c

def QstarOf (K : Type) [Field K] [Fintype K] [DecidableEq K] : ℕ → Polynomial K := fun C =>
  (Finset.range (C + 1)).lcm (fun d =>
   (Finset.univ : Finset (Fin d → K)).lcm (fun c => (monicPoly d c) ^ 3))

def irrOfDeg (K : Type) [Field K] [Fintype K] [DecidableEq K] : ℕ → Finset (Polynomial K) := fun d =>
  (@Finset.filter (Fin d → K) (fun c => Irreducible (monicPoly d c))
   (Classical.decPred _) Finset.univ).image (monicPoly d)

def primesDiv : Polynomial K → Finset (Polynomial K) := fun Q =>
  Finset.biUnion (Finset.range (Q.natDegree + 1)) (fun d =>
   @Finset.filter (Polynomial K) (fun p => p ∣ Q) (Classical.decPred _) (irrOfDeg K d))

def L_Q : Polynomial K → ℝ := fun Q =>
  ∏ p ∈ primesDiv Q, (1 - ((Fintype.card K) : ℝ) ^ (-(p.natDegree : ℤ)))⁻¹

def G_Q : Polynomial K → ℕ → ℝ := fun Q w =>
  ∑ d ∈ Finset.range (w + 1),
   ∑ c : Fin d → K,
    @ite ℝ (Squarefree (monicPoly d c) ∧ IsCoprime (monicPoly d c) Q) (Classical.propDecidable _)
     (L_Q (monicPoly d c) / ((Fintype.card K) : ℝ) ^ d) 0

def H_poly : Polynomial K → ℕ → Polynomial ℝ := fun Q w =>
  (∏ p ∈ primesDiv Q,
   Polynomial.C ((1 - ((Fintype.card K) : ℝ) ^ (-(p.natDegree : ℤ)))⁻¹) *
    (1 - Polynomial.C (((Fintype.card K) : ℝ) ^ (-(p.natDegree : ℤ))) * Polynomial.X ^ p.natDegree)) *
  (∏ d ∈ Finset.range (w + 1),
   ∏ _p ∈ @Finset.filter (Polynomial K) (fun p => ¬(p ∣ Q)) (Classical.decPred _) (irrOfDeg K d),
    (1 + Polynomial.C ((((Fintype.card K) : ℝ) ^ (-(d : ℤ))) ^ 2 / (1 - ((Fintype.card K) : ℝ) ^ (-(d : ℤ)))) *
     (Polynomial.X ^ d - Polynomial.X ^ (2 * d))))

def h_Q : Polynomial K → ℕ → ℝ := fun Q j => (H_poly Q j).coeff j

def G1 (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  (∀ (Q : Polynomial K), Q ≠ 0 →
  Summable (fun j : ℕ => |h_Q Q j|) ∧
  Summable (fun j : ℕ => (j : ℝ) * |h_Q Q j|) ∧
  (∑' j : ℕ, h_Q Q j = 1) ∧
  (∀ w : ℕ, L_Q Q * G_Q Q w = ∑ j ∈ Finset.range (w + 1), ((w - j + 1 : ℕ) : ℝ) * h_Q Q j) ∧
  (∀ w : ℕ, |L_Q Q * G_Q Q w - ((w + 1 : ℕ) : ℝ)| ≤ ∑' j : ℕ, (j : ℝ) * |h_Q Q j|) ∧
  (∀ C : ℕ, (∀ p ∈ primesDiv Q, p.natDegree ≤ C) →
   ∑' j : ℕ, (j : ℝ) * |h_Q Q j| ≤ 100 * ((C : ℝ) + 1) ^ 2 * ((C : ℝ) + 3)))

def G2 (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  (∃ (Ceu : ℝ), 0 < Ceu ∧
  ∀ (n C : ℕ) (D : Polynomial K), 2 ≤ n → D.Monic → D.natDegree ≤ n →
   ((Fintype.card K) : ℝ) ^ C ≤ (n : ℝ) + 1 →
   let Q : Polynomial K := D * QstarOf K C;
   (∑' j : ℕ, (j : ℝ) * |h_Q Q j| ≤ Ceu * (1 + Real.log (n : ℝ)) ^ 3) ∧
   (∑ p ∈ primesDiv Q, (p.natDegree : ℝ) * ((Fintype.card K) : ℝ) ^ (-(p.natDegree : ℤ)) ≤
    Ceu * (1 + Real.log (n : ℝ))))

def G3 (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  (∀ (x₀ y₀ : Polynomial K),
  let g : Polynomial K := GCDMonoid.gcd x₀ y₀;
  let V : Polynomial K := x₀ ^ 3 - Polynomial.X * y₀ ^ 3;
  V ≠ 0 → g ^ 3 ∣ V ∧ Squarefree (V / g ^ 3) ∧
   ∀ qp : Polynomial K, Irreducible qp → qp ^ 2 ∣ V →
    emultiplicity qp V ≤ 4 * emultiplicity qp g)

def G4 (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  (∀ (M t : ℕ), 1 ≤ M → ¬(3 ∣ M) →
  let N : ℕ := M - 1;
  let sLen : ℕ := (M + 2) / 3;
  let isV : Polynomial K → Prop :=
   fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
  let isA : Polynomial K → Prop :=
   fun V => isV (V - Polynomial.derivative ((Polynomial.X : Polynomial K) ^ M));
  let Axy : Finset ((Fin sLen → K) × (Fin sLen → K)) :=
   @Finset.filter ((Fin sLen → K) × (Fin sLen → K))
    (fun p => isA (poly sLen p.1 ^ 3 - (Polynomial.X : Polynomial K) * poly sLen p.2 ^ 3))
    (Classical.decPred _) Finset.univ;
  (∀ V : Polynomial K, isA V →
   ∃ p ∈ Axy, V = poly sLen p.1 ^ 3 - (Polynomial.X : Polynomial K) * poly sLen p.2 ^ 3) ∧
  (Axy.card = (Fintype.card K) ^ (M - sLen)) ∧
  (((@Finset.filter ((Fin sLen → K) × (Fin sLen → K))
    (fun p => t ≤ (GCDMonoid.gcd (poly sLen p.1) (poly sLen p.2)).natDegree)
    (Classical.decPred _) Axy).card : ℝ)
   ≤ (3 / 2 : ℝ) * (Axy.card : ℝ) * ((Fintype.card K) : ℝ) ^ (-(t : ℤ))) ∧
  ((∑ p ∈ Axy, ((GCDMonoid.gcd (poly sLen p.1) (poly sLen p.2)).natDegree : ℝ))
   ≤ (3 / 4 : ℝ) * (Axy.card : ℝ)))

def G5 (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  (∀ (qp γ X Y : Polynomial K),
  qp.Monic → Irreducible qp → qp ∣ (γ ^ 3 - Polynomial.X) →
  emultiplicity qp (X ^ 3 - (Polynomial.X : Polynomial K) * Y ^ 3) =
   min (3 * emultiplicity qp (X - γ * Y)) (1 + 3 * emultiplicity qp Y))

def G6 (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  (∀ (k₁ k₂ : ℕ) (S U₀ B : Polynomial K),
  B.Monic → B ≠ 0 → IsCoprime B S →
  (∀ qp : Polynomial K, qp.Monic → Irreducible qp → qp ∣ B → qp ^ 2 ∣ B) →
  let primes : Finset (Polynomial K) := primesDiv B;
  let expOf : Polynomial K → ℕ := fun qp => (UniqueFactorizationMonoid.normalizedFactors B).count qp;
  let J_B : Polynomial K := ∏ qp ∈ primes, qp ^ ((expOf qp + 2) / 3);
  J_B.natDegree ≤ min k₁ k₂ →
  2 * J_B.natDegree ≤ B.natDegree ∧
  (∀ (X X' : Fin k₁ → K) (Y Y' : Fin k₂ → K),
   J_B ∣ (poly k₁ X' - poly k₁ X) → J_B ∣ (poly k₂ Y' - poly k₂ Y) →
   (B ∣ (U₀ + S ^ 3 * (poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3)) ↔
    B ∣ (U₀ + S ^ 3 * (poly k₁ X' ^ 3 - Polynomial.X * poly k₂ Y' ^ 3)))) ∧
  ((@Finset.filter ((Fin k₁ → K) × (Fin k₂ → K))
    (fun xy => B ∣ (U₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3)))
    (Classical.decPred _) Finset.univ).card : ℝ) / ((Fintype.card K) : ℝ) ^ (k₁ + k₂)
   ≤ (∏ qp ∈ primes, ((Fintype.card K) : ℝ) ^ (-((((expOf qp + 1) / 3 + (expOf qp + 2) / 3) * qp.natDegree : ℕ) : ℤ))) ∧
  (∏ qp ∈ primes, ((Fintype.card K) : ℝ) ^ (-((((expOf qp + 1) / 3 + (expOf qp + 2) / 3) * qp.natDegree : ℕ) : ℤ)))
   ≤ ((Fintype.card K) : ℝ) ^ (-(3 / 5 : ℝ) * (B.natDegree : ℝ)))

def G7 (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  (∃ (Ctail Cmom : ℝ), 0 < Ctail ∧ 0 < Cmom ∧
  ∀ (K_gap : ℕ), ∃ (n₀ : ℕ), ∀ (C n r k₁ k₂ : ℕ) (S V₀ : Polynomial K),
   1 ≤ C → n₀ ≤ n →
   (r = n / 10 ^ 42 ∨ r = n / 10 ^ 42 + 1) → ¬(3 ∣ n + r) →
   S.Monic → QstarOf K C ∣ S → 10 ^ 48 * S.natDegree ≤ 2 * n →
   (2 * (n + r)) / 3 ≤ k₁ + k₂ + 2 * S.natDegree + K_gap →
   k₁ ≤ k₂ + K_gap → k₂ ≤ k₁ + K_gap →
   V₀ ≠ 0 → V₀.natDegree ≤ n + r - 1 + 3 * S.natDegree →
   (∀ i : ℕ, i % 3 = 2 → V₀.coeff i = 0) →
   3 * S.natDegree + 3 * max k₁ k₂ ≤ V₀.natDegree →
   let H : ℕ := n / 10 ^ 42;
   let g₀ : Polynomial K := GCDMonoid.gcd V₀ (S ^ 3);
   let powerfulDeg : Polynomial K → ℕ := fun V =>
    ∑ qp ∈ primesDiv V,
     @ite ℕ (qp ^ 2 ∣ V) (Classical.propDecidable _)
      ((UniqueFactorizationMonoid.normalizedFactors V).count qp * qp.natDegree) 0;
   (((@Finset.filter ((Fin k₁ → K) × (Fin k₂ → K))
     (fun xy =>
      let V := V₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3);
      H < powerfulDeg V)
     (Classical.decPred _) Finset.univ).card : ℝ) / (((Fintype.card K) : ℝ) ^ (k₁ + k₂))
    ≤ Ctail * ((Fintype.card K) : ℝ) ^ (-((H : ℝ) / 8))) ∧
   ((∑ xy : (Fin k₁ → K) × (Fin k₂ → K),
     let Vtilde := (V₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3)) / g₀;
     ∑ qp ∈ primesDiv Vtilde,
      ((((UniqueFactorizationMonoid.normalizedFactors Vtilde).count qp - 1 : ℕ) : ℝ) * (qp.natDegree : ℝ))) / (((Fintype.card K) : ℝ) ^ (k₁ + k₂))
    ≤ Cmom))

def G8 (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  (∀ s : ℕ, 2 ≤ s →
  let S : Polynomial K := Polynomial.X + 1;
  let V₀ : Polynomial K := Polynomial.X ^ (3 * s);
  (@Finset.filter ((Fin (s - 1) → K) × (Fin (s - 1) → K))
   (fun xy => V₀ ∣ (V₀ + S ^ 3 * (poly (s - 1) xy.1 ^ 3 - Polynomial.X * poly (s - 1) xy.2 ^ 3)))
   (Classical.decPred _) Finset.univ).card = 1 ∧
  ((Fintype.card K) : ℝ) ^ (-(2 * (s - 1) : ℤ)) > ((Fintype.card K) : ℝ) ^ (-(2 * s : ℤ)))

end EQ
end
end

section
open Polynomial Finset UniqueFactorizationMonoid
noncomputable section
namespace EQ
section
variable {K : Type} [Field K]

theorem poly_coeff (k : ℕ) (c : Fin k → K) (i : Fin k) :
    (poly k c).coeff (i:ℕ) = c i := by
  unfold poly
  change lcoeff K (i:ℕ) _ = _
  rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow, Fin.val_inj]
  simp

theorem poly_deg (k : ℕ) (c : Fin k → K) : (poly k c).degree < ↑k := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  unfold poly
  change lcoeff K j _ = _
  rw [map_sum]
  apply sum_eq_zero
  intro i _
  rw [lcoeff_apply, coeff_C_mul_X_pow, ite_eq_right (by omega)]

theorem poly_of_deg {k : ℕ} {p : K[X]} (h : p.degree < ↑k) :
    poly k (fun i => p.coeff (i:ℕ)) = p := by
  ext i
  by_cases hi : i < k
  · exact poly_coeff k (fun i => p.coeff (i:ℕ)) ⟨i,hi⟩
  · rw [(degree_lt_iff_coeff_zero _ _).mp (poly_deg k _) i (by omega),
      (degree_lt_iff_coeff_zero _ _).mp h i (by omega)]

theorem poly_injective (k : ℕ) : Function.Injective (poly (K := K) k) := by
  intro u v h
  funext i
  rw [← poly_coeff k u i, ← poly_coeff k v i, h]

theorem monicPoly_injective (k : ℕ) : Function.Injective (monicPoly (K := K) k) := by
  intro u v h
  exact poly_injective k (add_left_cancel h)

theorem monic_pair {d : ℕ} {p : K[X]} :
    (∃ c : Fin d → K, monicPoly d c = p) ↔ p.Monic ∧ p.natDegree = d := by
  constructor
  · rintro ⟨c,rfl⟩
    have hd : (poly d c).degree < ((X:K[X])^d).degree := by
      rw [degree_X_pow]; exact poly_deg _ _
    exact ⟨(monic_X_pow d).add_of_left hd, natDegree_eq_of_degree_eq_some
      ((degree_add_eq_left_of_degree_lt hd).trans (degree_X_pow _))⟩
  · rintro ⟨hm,hdeg⟩
    have hd : p.degree = (d : WithBot ℕ) := by rw [degree_eq_natDegree hm.ne_zero,hdeg]
    have hu : (p-X^d).degree < ↑d := (degree_sub_lt_left
      (hd.trans (degree_X_pow d).symm) hm.ne_zero (hm.trans (monic_X_pow d).symm)).trans_eq hd
    exact ⟨fun i => (p-X^d).coeff (i:ℕ), by rw [monicPoly, poly_of_deg hu, add_sub_cancel]⟩

end

noncomputable def monics (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (d : ℕ) : Finset (Polynomial K) := univ.image (monicPoly d)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open scoped Classical

omit [Fintype K] [DecidableEq K] in
lemma rel_prime {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (hi : Irreducible p) (hj : Irreducible q) (hne : p ≠ q) : IsCoprime p q := by
  apply hi.coprime_iff_not_dvd.mpr
  intro hd
  exact hne (eq_of_monic_of_associated hp hq (hi.associated_of_dvd hj hd))

omit [Fintype K] [DecidableEq K] in
lemma sum_divisors (T : Finset K[X]) (f : K[X]) (hf : f ≠ 0)
    (ht : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ p ∣ f) :
    ∑ p ∈ T, p.natDegree ≤ f.natDegree := by
  have hd : (∏ p ∈ T, p) ∣ f := by
    apply prod_dvd_of_coprime _ (fun p hp => (ht p hp).2.2)
    intro p hp q hq hne
    exact rel_prime (ht p hp).1 (ht q hq).1 (ht p hp).2.1 (ht q hq).2.1 hne
  rw [← natDegree_prod_of_monic T (fun p => p) (fun p hp => (ht p hp).1)]
  exact natDegree_le_of_dvd hd hf

theorem mem_irrOfDeg {d : ℕ} {p : K[X]} :
    p ∈ irrOfDeg K d ↔ p.Monic ∧ p.natDegree = d ∧ Irreducible p := by
  unfold irrOfDeg
  rw [mem_image]
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨hm,hd⟩ := (monic_pair (p:=monicPoly d c)).mp ⟨c,rfl⟩
    exact ⟨hm,hd,(mem_filter.mp hc).2⟩
  · rintro ⟨hm,hd,hi⟩
    obtain ⟨c,hc⟩ := monic_pair.mpr ⟨hm,hd⟩
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,by rwa [hc]⟩,hc⟩

theorem mem_primesDiv {B p : K[X]} (hB : B ≠ 0) :
    p ∈ primesDiv B ↔ p.Monic ∧ Irreducible p ∧ p ∣ B := by
  unfold primesDiv
  rw [mem_biUnion]
  constructor
  · rintro ⟨d,_,hd⟩
    obtain ⟨hp,hp'⟩ := mem_filter.mp hd
    obtain ⟨hm,_,hi⟩ := mem_irrOfDeg.mp hp
    exact ⟨hm,hi,hp'⟩
  · rintro ⟨hm,hi,hp⟩
    exact ⟨p.natDegree,mem_range.mpr (Nat.lt_succ_of_le (natDegree_le_of_dvd hp hB)),
      mem_filter.mpr ⟨mem_irrOfDeg.mpr ⟨hm,rfl,hi⟩,hp⟩⟩

theorem primesDiv_eq {B : K[X]} (hB : B ≠ 0) :
    primesDiv B = (UniqueFactorizationMonoid.normalizedFactors B).toFinset := by
  ext p
  rw [mem_primesDiv hB, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hB]
  exact and_left_comm

theorem irrOfDeg_bound (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    d * (irrOfDeg K d).card ≤ Fintype.card K ^ d := by
  by_cases hd : d = 0
  · simp [hd]
  have hn : 1 < Nat.card K ^ d := Nat.one_lt_pow hd Finite.one_lt_card
  let F := (X:K[X])^(Nat.card K ^ d) - X
  have h : ∀ p ∈ irrOfDeg K d, p.Monic ∧ Irreducible p ∧ p ∣ F := by
    intro p hp
    obtain ⟨hm,hdeg,hi⟩ := mem_irrOfDeg.mp hp
    exact ⟨hm,hi,hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_of_eq hdeg)⟩
  have hh := sum_divisors _ F (X_pow_sub_X_ne_zero hn) h
  rw [show F.natDegree = Nat.card K ^ d from natDegree_X_pow_sub_X hn,
    Nat.card_eq_fintype_card, sum_congr rfl (fun p hp => (mem_irrOfDeg.mp hp).2.1),
    sum_const, smul_eq_mul, mul_comm] at hh
  exact hh

end EQ
end

end

section
open Polynomial Finset UniqueFactorizationMonoid
noncomputable section
namespace EQ
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma stable_factor (P : ℝ[X]) (d j : ℕ) (hj : j < d) (x : ℝ) :
    (P * (1 + C x * (X^d - X^(2*d)))).coeff j = P.coeff j := by
  rw [mul_add, mul_one, ← mul_assoc, mul_sub, coeff_add, coeff_sub, coeff_mul_X_pow',
    coeff_mul_X_pow', ite_eq_right (by omega : ¬ d ≤ j),
    ite_eq_right (by omega : ¬ 2*d ≤ j), sub_zero, add_zero]

lemma stable_prod {ι : Type} (s : Finset ι) (P : ℝ[X]) (d j : ℕ) (hj : j < d) (x : ℝ) :
    (P * ∏ _i ∈ s, (1 + C x * (X^d - X^(2*d)))).coeff j = P.coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, mul_comm (1 + _), ← mul_assoc, stable_factor _ _ _ hj, ih]

theorem stable (Q : Polynomial K) (n j : ℕ) (hj : j ≤ n) :
    (H_poly Q n).coeff j = h_Q Q j := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    unfold H_poly
    rw [prod_range_succ, ← mul_assoc, stable_prod _ _ _ _ (by omega)]
    exact ih

end EQ
end

end

section
open Finset Polynomial
noncomputable section
namespace EQ
namespace Bound

def Mass (P : ℝ[X]) (M E : ℝ) : Prop :=
  ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ n : ℕ,
    ∑ i ∈ range n, (a + b * (i:ℝ)) * |P.coeff i| ≤ (a + b*E) * M

def Op (P : ℝ[X]) (L T : ℝ) : Prop :=
  0 ≤ T ∧ ∀ (R : ℝ[X]) (M E : ℝ), 0 ≤ M → 0 ≤ E → Mass R M E →
    Mass (R * P) (M * Real.exp L) (E + T)

lemma mass_one : Mass 1 1 0 := by
  intro a b ha _ n
  by_cases hn : n = 0
  · simpa [hn] using ha
  simp [coeff_one, abs_ite, mul_ite, Nat.pos_of_ne_zero hn]

lemma shift_aux (f g : ℕ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n d : ℕ)
    (h : ∀ i, g i = if d ≤ i then f (i-d) else 0) :
    (∑ i ∈ range n, (a+b*i) * |g i|) ≤ ∑ i ∈ range n, ((a+b*d)+b*i) * |f i| := by
  calc
    _ ≤ ∑ i ∈ range (d+n), (a+b*i) * |g i| :=
      sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (a+b*i) * |g i|)
        (range_mono (Nat.le_add_left n d)) (fun _ _ _ => by positivity)
    _ = _ := by
      have hzero : ∑ i ∈ range d, (a+b*i) * |g i| = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [h, ite_eq_right (not_le.mpr (mem_range.mp hi)), abs_zero, mul_zero]
      rw [sum_range_add, hzero, zero_add]
      refine sum_congr rfl fun i _ => ?_
      rw [h, ite_eq_left (Nat.le_add_right d i), Nat.add_sub_cancel_left, Nat.cast_add]
      ring

lemma shift_general {P Q : ℝ[X]} {M E : ℝ} (h : Mass P M E) (d : ℕ)
    (hg : ∀ i : ℕ, Q.coeff i = if d ≤ i then P.coeff (i-d) else 0) :
    Mass Q M (E+d) := by
  intro a b ha hb n
  rw [show a + b * (E + (d:ℝ)) = (a + b * d) + b * E by ring]
  exact le_trans (shift_aux P.coeff Q.coeff a b ha hb n d hg)
    (h (a + b * d) b (add_nonneg ha (mul_nonneg hb (Nat.cast_nonneg d))) hb n)

lemma shift {P : ℝ[X]} {M E : ℝ} (h : Mass P M E) (d : ℕ) :
    Mass (P * X^d) M (E+d) :=
  shift_general (Q := P * X^d) h d (Polynomial.coeff_mul_X_pow' P d)

lemma scale {P : ℝ[X]} {M E : ℝ} (h : Mass P M E) (x : ℝ) (hx : 0 ≤ x) :
    Mass (C x * P) (M*x) E := by
  intro a b ha hb n
  simp only [coeff_C_mul, abs_mul, abs_of_nonneg hx, ← mul_assoc]
  have h' := mul_le_mul_of_nonneg_right (h a b ha hb n) hx
  rw [sum_mul] at h'
  convert h' using 1
  · exact sum_congr rfl fun i _ => by ring

lemma comb {P Q : ℝ[X]} {M N E F : ℝ} (hp : Mass P M E) (hq : Mass Q N F)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    ∑ i ∈ range n, (a + b * (i:ℝ)) * |(P - Q).coeff i| ≤ (a+b*E)*M + (a+b*F)*N := by
  apply le_trans _ (add_le_add (hp a b ha hb n) (hq a b ha hb n))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [coeff_sub, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)

lemma op_mul {P Q : ℝ[X]} {L T J S : ℝ} (hp : Op P L T) (hq : Op Q J S) :
    Op (P * Q) (L + J) (T + S) := by
  refine ⟨add_nonneg hp.1 hq.1,?_⟩
  intro R M E hm he h
  rw [← mul_assoc,Real.exp_add,← mul_assoc,← add_assoc]
  exact hq.2 _ _ _ (by positivity) (add_nonneg he hp.1) (hp.2 _ _ _ hm he h)

lemma op_prod {ι : Type} (s : Finset ι) (f : ι → ℝ[X]) (l t : ι → ℝ)
    (h : ∀ i ∈ s, Op (f i) (l i) (t i)) :
    Op (∏ i ∈ s, f i) (∑ i ∈ s, l i) (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty,sum_empty]
    refine ⟨le_rfl,?_⟩
    intro R M E _ _ hR
    simpa using hR
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, sum_insert hi]
    exact op_mul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))


lemma div_ex {x : ℝ} (_hx : 0 ≤ x) (hx' : x ≤ 1/3) :
    (1+x)*(1-x)⁻¹ ≤ Real.exp (2*x+2*x^2) := by
  have h : 0 < 1-x := by linarith
  have hlog : (1-x)⁻¹ ≤ 1 + (x + 2*x^2) := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]
  rw [show 2*x+2*x^2 = x+(x+2*x^2) by ring, Real.exp_add]
  exact mul_le_mul (by linarith [Real.add_one_le_exp x])
    (hlog.trans (by linarith [Real.add_one_le_exp (x+2*x^2)])) (by positivity) (by positivity)

lemma op_divisor (x : ℝ) (d : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1/3) :
    Op (C (1-x)⁻¹ * (1 - C x * X^d)) (2*x + 2*x^2) (d*x) := by
  have hn : 0 < 1-x := by linarith
  let y := (1-x)⁻¹
  have hy : 0 < y := by unfold y; positivity
  refine ⟨by positivity,?_⟩
  intro P M E hm he h a b ha hb n
  have heq : P * (C (1-x)⁻¹ * (1-C x*X^d)) = C y*P - C (y*x)*(P*X^d) := by
    unfold y
    rw [map_mul]
    ring
  rw [heq]
  apply le_trans (comb (scale h y hy.le) (scale (shift h d) (y*x) (by positivity)) a b ha hb n)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_ex hx hx') hm) (by positivity))
  change _ ≤ (a+b*(E+d*x))*(M*((1+x)*y))
  have hh : 0 ≤ b*d*M*y*x^2 := by positivity
  linarith only [hh]

lemma op_free (x : ℝ) (d : ℕ) (_hx : 0 ≤ x) (hx' : x ≤ 1/3) :
    Op (1 + C (x^2/(1-x)) * (X^d - X^(2*d))) (3*x^2) (9/2*d*x^2) := by
  let y := x^2/(1-x)
  have hn : 0 < 1-x := by linarith
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 3/2 * x^2 := by
    unfold y
    rw [div_le_iff₀ hn]
    nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-3*x by linarith)]
  refine ⟨by positivity,?_⟩
  intro P M E hm he h a b ha hb n
  let R := C y * (P * X^d)
  let S := C y * (P * X^(2*d))
  have heq : P * (1 + C (x^2/(1-x)) * (X^d - X^(2*d))) = P + (R-S) := by
    unfold R S y
    ring
  rw [heq]
  have he' := comb (scale (shift h d) y hy) (scale (shift h (2*d)) y hy) a b ha hb n
  apply le_trans _ (show (a+b*E)*M + ((a+b*(E+d))*(M*y) + (a+b*(E+↑(2*d:ℕ)))*(M*y))
      ≤ (a+b*(E+9/2*d*x^2))*(M*Real.exp (3*x^2)) from ?_)
  · apply le_trans _ (add_le_add (h a b ha hb n) he')
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [coeff_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
  push_cast
  have hl : 1 + 2*y ≤ Real.exp (3*x^2) := by linarith [Real.add_one_le_exp (3*x^2)]
  have hl' : 1 ≤ Real.exp (3*x^2) := Real.one_le_exp (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (a+b*E)*M)
  have h2 := mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ 3*b*d*M)
  have h3 := mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ 9/2*b*d*M*x^2)
  linarith only [h1,h2,h3]

end Bound
end EQ
end

end

section
open Finset Polynomial
noncomputable section
namespace EQ
namespace Bound

def xw (K : Type) [Fintype K] (d : ℕ) : ℝ := (Fintype.card K : ℝ)^(-(d:ℤ))

lemma xw_pos (K : Type) [Field K] [Fintype K] (d : ℕ) : 0 < xw K d := by
  unfold xw
  positivity

lemma card_three (K : Type) [Field K] [Fintype K] [CharP K 3] : 3 ≤ Fintype.card K := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let f : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
  simpa only [ZMod.card] using Fintype.card_le_of_injective f f.injective

lemma xw_bound (K : Type) [Field K] [Fintype K] [CharP K 3] (d : ℕ) (hd : 0 < d) :
    xw K d ≤ 1/3 := by
  unfold xw
  rw [zpow_neg,zpow_natCast,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact_mod_cast (card_three K).trans (Nat.le_self_pow hd.ne' _)

lemma geom (K : Type) [Field K] [Fintype K] [CharP K 3] (m : ℕ) :
    ∑ i ∈ range m, xw K (i+1) ≤ 1/2 := by
  have hle : (Fintype.card K : ℝ)⁻¹ ≤ 1/3 := by
    simpa [xw] using xw_bound K 1 (by decide)
  calc
    _ ≤ ∑ i ∈ range m, (1/3:ℝ)^(i+1) := by
      apply sum_le_sum
      intro i _
      unfold xw
      rw [zpow_neg,zpow_natCast,← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hle _
    _ ≤ _ := by
      simp only [pow_succ,← sum_mul]
      rw [geom_sum_eq (by norm_num : (1/3:ℝ) ≠ 1)]
      have hx : 0 ≤ (1/3:ℝ)^m := by positivity
      rw [show ((1/3:ℝ)^m - 1) / (1/3 - 1) * (1/3) = (1-(1/3:ℝ)^m)/2 by ring]
      linarith only [hx]

lemma harmonic_bd (m : ℕ) :
    ∑ i ∈ Icc 1 m, ((i:ℝ))⁻¹ ≤ 1 + Real.log ((m:ℝ)+1) := by
  have h := harmonic_le_one_add_log (m+1)
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact le_trans (sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.le_succ m)) (by intros; positivity)) h

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def Pr (S : Finset K[X]) : Prop := ∀ p ∈ S, p.Monic ∧ Irreducible p

lemma prime_set {Q : K[X]} (hQ : Q ≠ 0) : Pr (primesDiv Q) := by
  intro p hp
  obtain ⟨hm,hi,_⟩ := (mem_primesDiv hQ).mp hp
  exact ⟨hm,hi⟩

omit [DecidableEq K] [Fintype K] in
lemma prime_sub {S T : Finset K[X]} (hs : Pr S) (h : T ⊆ S) : Pr T :=
  fun p hp => hs p (h hp)

lemma weighted_count {d : ℕ} {S : Finset K[X]} (hs : S ⊆ irrOfDeg K d) :
    (S.card : ℝ) * d * xw K d ≤ 1 := by
  unfold xw
  rw [zpow_neg,zpow_natCast,← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul,mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left d (card_le_card hs)).trans (irrOfDeg_bound K d)

lemma weighted_sum {S : Finset K[X]} (hs : Pr S) (m : ℕ) (hm : ∀ p ∈ S, p.natDegree ≤ m)
    (f g : ℕ → ℝ) (hg : ∀ d ∈ Icc 1 m, ∀ T ⊆ irrOfDeg K d, (T.card:ℝ) * f d ≤ g d) :
    ∑ p ∈ S, f p.natDegree ≤ ∑ d ∈ Icc 1 m, g d := by
  have hp : ∀ p ∈ S, p.natDegree ∈ Icc 1 m :=
    fun p h => mem_Icc.mpr ⟨(hs p h).2.natDegree_pos, hm p h⟩
  rw [← sum_fiberwise_of_maps_to hp (fun p => f p.natDegree)]
  apply sum_le_sum
  intro d hd
  let T := S.filter fun p => p.natDegree = d
  have ht : T ⊆ irrOfDeg K d := by
    intro p h
    obtain ⟨hp',he⟩ := mem_filter.mp h
    exact mem_irrOfDeg.mpr ⟨(hs p hp').1,he,(hs p hp').2⟩
  apply le_trans _ (hg d hd T ht)
  rw [← nsmul_eq_mul,← sum_const]
  exact le_of_eq (sum_congr rfl fun p hp' => congrArg f (mem_filter.mp hp').2)

lemma first_pair {S : Finset K[X]} (hs : Pr S) (m : ℕ) (hm : ∀ p ∈ S, p.natDegree ≤ m) :
    (∑ p ∈ S, xw K p.natDegree) ≤ 1 + Real.log ((m:ℝ)+1) ∧
    (∑ p ∈ S, (p.natDegree:ℝ)*xw K p.natDegree) ≤ m := by
  constructor
  · apply le_trans _ (harmonic_bd m)
    apply weighted_sum hs m hm (xw K) (fun d => (d:ℝ)⁻¹)
    intro d hd T ht
    rw [← one_div, le_div_iff₀ (by exact_mod_cast (mem_Icc.mp hd).1 : 0 < (d:ℝ))]
    convert weighted_count ht using 1
    ring
  · have h := weighted_sum hs m hm (fun d => (d:ℝ)*xw K d) (fun _ => 1)
      (fun _ _ _ ht => by rw [← mul_assoc]; exact weighted_count ht)
    simpa [Nat.card_Icc] using h


variable [CharP K 3]

omit [CharP K 3] in
lemma deg_square {S : Finset K[X]} {d : ℕ} (hs : S ⊆ irrOfDeg K d) :
    (S.card : ℝ) * (d*xw K d^2) ≤ xw K d := by
  have hh := mul_le_mul_of_nonneg_right (weighted_count hs) (xw_pos K d).le
  convert hh using 1 <;> ring

lemma square_total {Q : K[X]} (hQ : Q ≠ 0) :
    (∑ p ∈ primesDiv Q, xw K p.natDegree ^ 2) ≤ 1/2 := by
  have hs := prime_set hQ
  have hd : ∀ p ∈ primesDiv Q, p.natDegree ≤ Q.natDegree :=
    fun _ hp => natDegree_le_of_dvd ((mem_primesDiv hQ).mp hp).2.2 hQ
  have h := weighted_sum hs _ hd (fun d => (d:ℝ)*xw K d^2) (xw K)
    (fun _ _ _ ht => deg_square ht)
  apply le_trans _ (h.trans ?_)
  · exact sum_le_sum fun p hp =>
      le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast (hs p hp).2.natDegree_pos)
  apply le_trans _ (geom K Q.natDegree)
  apply le_of_eq
  symm
  apply sum_bij (fun i _ => i+1)
  · intro i hi
    exact mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩
  · intro i hi j hj he
    omega
  · intro i hi
    have := mem_Icc.mp hi
    exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
  · intros
    rfl

def free (Q : K[X]) (d : ℕ) : Finset K[X] :=
  @Finset.filter (K[X]) (fun p => ¬(p ∣ Q)) (Classical.decPred _) (irrOfDeg K d)

omit [CharP K 3] in
lemma free_sub (Q : K[X]) (d : ℕ) : free Q d ⊆ irrOfDeg K d := by
  unfold free
  exact @Finset.filter_subset _ _ (Classical.decPred _) _

omit [CharP K 3] in
lemma free_pos {Q : K[X]} {d : ℕ} {p : K[X]} (hp : p ∈ free Q d) : 0 < d := by
  obtain ⟨_,he,hi⟩ := mem_irrOfDeg.mp (free_sub _ _ hp)
  exact he ▸ hi.natDegree_pos

lemma free_total (Q : K[X]) (w : ℕ) :
    (∑ d ∈ range (w+1), ∑ _p ∈ free Q d, (d:ℝ)* xw K d^2) ≤ 1/2 := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, sum_const_zero, add_zero]
  apply le_trans _ (geom K w)
  apply sum_le_sum
  intro i _
  rw [sum_const, nsmul_eq_mul]
  exact deg_square (free_sub _ _)

lemma free_total' (Q : K[X]) (w : ℕ) :
    (∑ d ∈ range (w+1), ∑ _p ∈ free Q d, xw K d^2) ≤ 1/2 := by
  apply le_trans _ (free_total Q w)
  exact sum_le_sum fun _ _ => sum_le_sum fun p hp =>
    le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast free_pos hp)

end Bound
end EQ
end

end

section
open Finset Polynomial
noncomputable section
namespace EQ
namespace Bound

lemma op_mono {P : ℝ[X]} {L T L' T' : ℝ} (hp : Op P L T) (hl : L ≤ L') (ht : T ≤ T') :
    Op P L' T' := by
  have ht0 := hp.1
  have ht1 := ht0.trans ht
  refine ⟨ht0.trans ht,?_⟩
  intro R M E hm he h a b ha hb n
  refine le_trans (hp.2 R M E hm he h a b ha hb n) ?_
  gcongr

lemma op_mass {P : ℝ[X]} {L T : ℝ} (hp : Op P L T) : Mass P (Real.exp L) T := by
  simpa using (hp.2 _ 1 0 zero_le_one le_rfl mass_one)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

def sumx (Q : K[X]) := ∑ p ∈ primesDiv Q, xw K p.natDegree
def sumdx (Q : K[X]) := ∑ p ∈ primesDiv Q, (p.natDegree:ℝ) * xw K p.natDegree

lemma bound_H {Q : K[X]} (hQ : Q ≠ 0) (n : ℕ) :
    Mass (H_poly Q n) (Real.exp (2*sumx Q + 5/2)) (sumdx Q + 9/4) := by
  let P := fun p : K[X] =>
    C (1 - xw K p.natDegree)⁻¹ * (1 - C (xw K p.natDegree) * X^p.natDegree)
  let R := fun d : ℕ =>
    1 + C (xw K d^2 / (1 - xw K d)) * (X^d - X^(2*d))
  have h1 : Op (∏ p ∈ primesDiv Q, P p) (2*sumx Q + 1) (sumdx Q) := by
    apply op_mono (op_prod (primesDiv Q) P
      (fun p => 2*xw K p.natDegree + 2*xw K p.natDegree^2)
      (fun p => p.natDegree*xw K p.natDegree)
      (fun p hp => op_divisor _ _ (xw_pos _ _).le
        (xw_bound K _ (prime_set hQ p hp).2.natDegree_pos))) _ le_rfl
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact add_le_add le_rfl (by linarith only [square_total hQ])
  have h2 : Op (∏ d ∈ range (n+1), ∏ _p ∈ free Q d, R d) (3/2) (9/4) := by
    apply op_mono (op_prod (range (n+1)) (fun d => ∏ _p ∈ free Q d, R d)
      (fun d => ∑ _p ∈ free Q d, 3*xw K d^2)
      (fun d => ∑ _p ∈ free Q d, 9/2*d*xw K d^2)
      (fun d _ => op_prod (free Q d) (fun _ => R d)
        (fun _ => 3*xw K d^2)
        (fun _ => 9/2*d*xw K d^2)
        (fun _ hp => op_free _ _ (xw_pos _ _).le (xw_bound K d (free_pos hp)))))
    · simp only [← Finset.mul_sum]
      linarith only [free_total' Q n]
    · simp only [mul_assoc,← Finset.mul_sum]
      have hh := free_total Q n
      simp only [← Finset.mul_sum] at hh
      linarith only [hh]
  apply op_mass
  rw [show 2*sumx Q + 5/2 = 2*sumx Q + 1 + 3/2 by ring]
  exact op_mul h1 h2

end Bound
end EQ
end

end

section
open Finset Polynomial Filter
noncomputable section
namespace EQ
namespace Bound

lemma tail_est (P : ℝ[X]) {M E : ℝ} (h : Mass P M E) (n : ℕ) (hn : 0 < n) :
    |eval 1 P - ∑ j ∈ range n, P.coeff j| ≤ E*M / n := by
  let m := n + (P.natDegree + 1)
  have hev : eval 1 P = ∑ j ∈ range m, P.coeff j := by
    rw [eval_eq_sum_range]
    simp only [one_pow, mul_one]
    apply sum_subset (range_mono (by unfold m; omega))
    intro j _ hj
    exact coeff_eq_zero_of_natDegree_lt (by simp at hj; omega)
  rw [hev,sum_range_sub_sum_range (by unfold m; omega : n ≤ m)]
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [le_div_iff₀ (by positivity),sum_mul]
  have hm : ∑ i ∈ range m, (i:ℝ)*|P.coeff i| ≤ E*M := by simpa using h 0 1 le_rfl zero_le_one m
  apply le_trans _ hm
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f:=fun i : ℕ => (i:ℝ)*|P.coeff i|) (filter_subset (fun i => n ≤ i) (range m))
    (by intros; positivity))
  apply sum_le_sum
  intro i hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_filter.mp hi).2) (abs_nonneg _)

lemma error_est (f : ℕ → ℝ) (hf : Summable f) (ht : Summable (fun j : ℕ => (j:ℝ)*|f j|))
    (hs : ∑' j, f j = 1) (w : ℕ) :
    |(∑ j ∈ range (w+1), ((w-j+1 : ℕ):ℝ)*f j) - ((w+1 : ℕ):ℝ)| ≤
      ∑' j : ℕ, (j:ℝ)*|f j| := by
  let g := fun j : ℕ => if j ≤ w then ((w-j+1 : ℕ):ℝ)*f j else 0
  let c := ((w+1 : ℕ):ℝ)
  have hg0 : ∀ j ∉ range (w+1), g j = 0 := by
    intro j hj
    exact ite_eq_right (by simp at hj; omega)
  have hg : Summable g := summable_of_ne_finset_zero hg0
  have hgg : ∑' j, g j = ∑ j ∈ range (w+1), ((w-j+1:ℕ):ℝ)*f j := by
    rw [tsum_eq_sum hg0]
    exact sum_congr rfl fun j hj => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))
  have he : (∑' j, (g j - c*f j)) =
      (∑ j ∈ range (w+1), ((w-j+1:ℕ):ℝ)*f j) - c := by
    rw [hg.tsum_sub (hf.mul_left c), hgg, hf.tsum_mul_left, hs, mul_one]
  rw [← he, ← Real.norm_eq_abs]
  have hnorm : Summable (fun j => ‖g j - c*f j‖) := (hg.sub (hf.mul_left c)).norm
  apply le_trans (norm_tsum_le_tsum_norm hnorm)
  refine hnorm.tsum_le_tsum (fun j => ?_) ht
  rw [Real.norm_eq_abs]
  unfold g c
  by_cases h : j ≤ w
  · rw [ite_eq_left h, ← sub_mul, abs_mul, Nat.cast_add, Nat.cast_sub h]
    push_cast
    rw [show (w:ℝ) - j + 1 - (w + 1) = -(j:ℝ) by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg j)]
  · rw [ite_eq_right h, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show w+1 ≤ j by omega)) (abs_nonneg _)


lemma exp_const : Real.exp (9/2) < 100 := by
  have h : Real.exp 1 < 11/4 := by linarith [Real.exp_one_lt_d9]
  have hp : Real.exp (9/2)^2 < 100^2 := by
    rw [pow_two, ← Real.exp_add, show (9:ℝ)/2 + 9/2 = (9:ℕ) * (1:ℝ) by norm_num,
      Real.exp_nat_mul]
    exact lt_trans (pow_lt_pow_left₀ h (Real.exp_pos _).le (by decide)) (by norm_num)
  nlinarith [Real.exp_pos (9/2)]

lemma exp_small (c x : ℝ) (hc : 0 ≤ c) (hx : x ≤ 1 + Real.log (c+1)) :
    Real.exp (2*x + 5/2) ≤ 100 * (c+1)^2 := by
  calc
    _ ≤ Real.exp (9/2 + 2 * Real.log (c+1)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (9/2) * (c+1)^2 := by
      rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log (by positivity), pow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_right exp_const.le (sq_nonneg _)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

lemma eval_H {Q : K[X]} (hQ : Q ≠ 0) (n : ℕ) : eval 1 (H_poly Q n) = 1 := by
  unfold H_poly
  simp only [eval_mul,eval_prod,eval_sub,eval_add,eval_one,eval_C,eval_pow,eval_X,
    one_pow,mul_one,sub_self,mul_zero,add_zero,prod_const_one]
  apply prod_eq_one
  intro p hp
  have h := xw_bound K _ (prime_set hQ p hp).2.natDegree_pos
  exact inv_mul_cancel₀ (show 1 - xw K p.natDegree ≠ 0 by linarith)

lemma sum_H {Q : K[X]} (hQ : Q ≠ 0) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    ∑ j ∈ range n, (a+b*j)*|h_Q Q j| ≤
      (a + b * (sumdx Q + 9/4)) * Real.exp (2*sumx Q + 5/2) := by
  apply le_trans _ (bound_H hQ n a b ha hb n)
  apply le_of_eq
  exact sum_congr rfl fun j hj => by rw [stable Q n j (mem_range.mp hj).le]

lemma sum_abs {Q : K[X]} (hQ : Q ≠ 0) : Summable (fun j => |h_Q Q j|) := by
  refine summable_of_sum_range_le (c := Real.exp (2*sumx Q + 5/2)) (fun _ => abs_nonneg _) ?_
  intro n
  simpa using sum_H hQ 1 0 zero_le_one le_rfl n

lemma sum_moment {Q : K[X]} (hQ : Q ≠ 0) : Summable (fun j : ℕ => (j:ℝ)*|h_Q Q j|) := by
  refine summable_of_sum_range_le
    (c := (sumdx Q + 9/4) * Real.exp (2*sumx Q + 5/2)) (fun _ => by positivity) ?_
  intro n
  simpa using sum_H hQ 0 1 le_rfl zero_le_one n

lemma moment_bound (Q : K[X]) (hQ : Q ≠ 0) :
    ∑' j : ℕ, (j:ℝ)*|h_Q Q j| ≤ (sumdx Q + 9/4) * Real.exp (2*sumx Q + 5/2) := by
  refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) ?_
  intro n
  simpa using sum_H hQ 0 1 le_rfl zero_le_one n

lemma tsum_H {Q : K[X]} (hQ : Q ≠ 0) : ∑' j, h_Q Q j = 1 := by
  have hlim := (sum_abs hQ).of_abs.hasSum.tendsto_sum_nat
  have h1 := (tendsto_const_nhds (x := (1:ℝ)) |>.sub hlim).abs
  have h2 := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop
    ((sumdx Q + 9/4) * Real.exp (2*sumx Q + 5/2))
  symm
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto h1 h2
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh := tail_est (H_poly Q n) (bound_H hQ n) n hn
  rw [eval_H hQ, sum_congr rfl (fun j hj => stable Q n j (mem_range.mp hj).le)] at hh
  exact hh


theorem g1 (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
    (hconv : ∀ Q : K[X], Q ≠ 0 → ∀ w : ℕ, L_Q Q * G_Q Q w = ∑ j ∈ Finset.range (w+1), ((w-j+1:ℕ):ℝ)*h_Q Q j) : G1 K := by
  intro Q hQ
  refine ⟨sum_abs hQ,sum_moment hQ,tsum_H hQ,hconv Q hQ,?_,?_⟩
  · intro w
    rw [hconv Q hQ w]
    exact error_est _ (sum_abs hQ).of_abs (sum_moment hQ) (tsum_H hQ) w
  · intro C hm
    obtain ⟨h1,h2⟩ := first_pair (prime_set hQ) C hm
    apply (moment_bound Q hQ).trans
    rw [mul_comm]
    refine mul_le_mul (exp_small C _ (by positivity) h1) ?_ ?_ (by positivity)
    · unfold sumdx; linarith only [h2]
    · exact add_nonneg (sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (xw_pos K _).le) (by norm_num)

end Bound
end EQ
end

end

section

-- Adapted from Conjectures.TwinPrimes.F3ConicPrimePowerRankAndPowerfulTail
-- (Goldbach sub_1cbe6d080cd5fbf15cf15400ba30627e, source 633b0312cc4).
-- Extend coefficients by the Frobenius automorphism, not the identity.
namespace EQ.Rank
open Polynomial Finset
noncomputable section

variable {𝕜 : Type} [Field 𝕜]
abbrev Vec (K : Type) (k : ℕ) := Fin k → K

lemma card3 (K : Type) [Field K] [Fintype K] [CharP K 3] : 3 ≤ Fintype.card K := by
  obtain ⟨n,_,hn⟩ := FiniteField.card K 3
  rw [hn]
  exact le_self_pow₀ (by norm_num) n.ne_zero

def good (M : ℕ) (V : (Polynomial 𝕜)) : Prop :=
  let v := V - Polynomial.derivative (Polynomial.X ^ M)
  (v = 0 ∨ v.natDegree < M-1) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0

def shape (M s : ℕ) (p : Vec 𝕜 s × Vec 𝕜 s) : Prop :=
  if M % 3 = 1 then
    (poly s p.1).coeff (s-1) = 1 ∧ (poly s p.2).coeff (s-1) = 0
  else (poly s p.2).coeff (s-1) = 1

noncomputable def box [Fintype 𝕜] (M s : ℕ) : Finset (Vec 𝕜 s × Vec 𝕜 s) :=
  @Finset.filter _ (shape M s) (Classical.decPred _) Finset.univ

open Polynomial Finset

lemma poly_coeff (k : ℕ) (x : Vec 𝕜 k) (i : ℕ) :
    (poly k x).coeff i = if h : i < k then x ⟨i,h⟩ else 0 := by
  let f : (Polynomial 𝕜) →+ 𝕜 := ⟨⟨fun a => a.coeff i,coeff_zero _⟩,fun a b => coeff_add _ _ _⟩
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

lemma poly_inj (k : ℕ) : Function.Injective (poly (K := 𝕜) k) := by
  intro a b he
  funext i
  have := congrArg (fun p : (Polynomial 𝕜) => p.coeff i) he
  simpa [poly_coeff] using this

lemma poly_small (k : ℕ) (x : Vec 𝕜 k) : poly k x = 0 ∨ (poly k x).natDegree < k := by
  by_cases h : poly k x = 0
  · exact Or.inl h
  right
  by_contra! hn
  have hne := leadingCoeff_ne_zero.mpr h
  rw [← coeff_natDegree, poly_coeff, dite_eq_right (not_lt.mpr hn)] at hne
  exact hne rfl

open Polynomial

theorem derivCube [CharP 𝕜 3] (a : (Polynomial 𝕜)) : derivative (a ^ 3) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero 𝕜 3, map_zero, zero_mul, zero_mul]

theorem derivDvd {q f : (Polynomial 𝕜)} (h : q ^ 2 ∣ f) : q ∣ derivative f := by
  simpa using pow_sub_one_dvd_derivative_of_pow_dvd h

theorem sqFreeForm [CharP 𝕜 3] {x y : (Polynomial 𝕜)} (h : IsCoprime x y) : Squarefree (x ^ 3 - X * y ^ 3) := by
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

theorem main3 [Fintype 𝕜] [DecidableEq 𝕜] [CharP 𝕜 3] : G3 𝕜 := by
  intro a b g v hv
  obtain ⟨x, hx⟩ : g ∣ a := GCDMonoid.gcd_dvd_left a b
  obtain ⟨y, hy⟩ : g ∣ b := GCDMonoid.gcd_dvd_right a b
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
    obtain ⟨z,hz⟩ : EuclideanDomain.gcd a b ∣ g :=
      GCDMonoid.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
    refine ⟨z * EuclideanDomain.gcdA a b,z * EuclideanDomain.gcdB a b,mul_left_cancel₀ hg ?_⟩
    calc
      _ = (g * x * EuclideanDomain.gcdA a b + g * y * EuclideanDomain.gcdB a b) * z := by ring
      _ = g * 1 := by rw [← hx, ← hy, ← EuclideanDomain.gcd_eq_gcd_ab, ← hz, mul_one]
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

theorem main5 [Fintype 𝕜] [DecidableEq 𝕜] [CharP 𝕜 3] : G5 𝕜 := by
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

open Polynomial Finset

lemma ncoeff (s : ℕ) (x : Vec 𝕜 s) (j : ℕ) (hj : s ≤ j) :
    (poly s x).coeff j = 0 := by
  rw [poly_coeff,dite_eq_right (by omega)]

def strip (i n : ℕ) (f : (Polynomial 𝕜)) : Vec 𝕜 (n-i) := fun a => f.coeff (i+a.val)

lemma strip_inj {f g D : (Polynomial 𝕜)} {i n : ℕ}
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

lemma strip_vec {k : ℕ} (x y : Vec 𝕜 k) (D : (Polynomial 𝕜)) (hD : D ∣ poly k x - poly k y)
    (he : strip D.natDegree k (poly k x) = strip D.natDegree k (poly k y)) :
    x = y := by
  apply poly_inj k
  exact strip_inj rfl hD (fun j hj => (ncoeff k x j hj).trans (ncoeff k y j hj).symm) he

omit [Field 𝕜] in
lemma vec_card [Fintype 𝕜] (k : ℕ) : Fintype.card (Vec 𝕜 k) = (Fintype.card 𝕜)^k := by
  simp only [Vec, Fintype.card_fun, Fintype.card_fin]

lemma same_monic {f g : (Polynomial 𝕜)} (hf : f.Monic) (hg : g.Monic)
    (i : ℕ) (hfi : f.natDegree = i) (hgi : g.natDegree = i)
    (hs : (fun j : Fin i => f.coeff j) = (fun j : Fin i => g.coeff j)) : f = g := by
  ext j
  rcases lt_trichotomy j i with h | h | h
  · exact congrFun hs ⟨j,h⟩
  · rw [h,← hfi,coeff_natDegree,hf.leadingCoeff,hfi,← hgi,coeff_natDegree,hg.leadingCoeff]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j),
        coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < j)]

noncomputable def gcdP [DecidableEq 𝕜] (s : ℕ) (p : Vec 𝕜 s × Vec 𝕜 s) : (Polynomial 𝕜) :=
  GCDMonoid.gcd (poly s p.1) (poly s p.2)

lemma gcd_info [DecidableEq 𝕜] (M s : ℕ) (p : Vec 𝕜 s × Vec 𝕜 s) (hp : shape M s p) :
    gcdP s p ≠ 0 ∧ (gcdP s p).natDegree < s := by
  have hl {x : Vec 𝕜 s} (he : (poly s x).coeff (s-1) = 1) (hd : gcdP s p ∣ poly s x) :
      gcdP s p ≠ 0 ∧ (gcdP s p).natDegree < s := by
    have hne : poly s x ≠ 0 := by intro h; simp [h] at he
    exact ⟨ne_zero_of_dvd_ne_zero hne hd,
      (natDegree_le_of_dvd hd hne).trans_lt ((poly_small _ _).resolve_left hne)⟩
  unfold shape at hp
  split at hp
  · exact hl hp.1 (GCDMonoid.gcd_dvd_left _ _)
  · exact hl hp (GCDMonoid.gcd_dvd_right _ _)

lemma shape_high {M s : ℕ} (p q : Vec 𝕜 s × Vec 𝕜 s) (hp : shape M s p) (hq : shape M s q) :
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

lemma gcd_count [Fintype 𝕜] [DecidableEq 𝕜] (M s : ℕ) (hM : 1 ≤ M) (h3 : ¬ 3 ∣ M) (hs : s = (M+2)/3) (i : ℕ) :
    ((box (𝕜 := 𝕜) M s).filter (fun p => (gcdP s p).natDegree = i)).card * (Fintype.card 𝕜)^i ≤ (Fintype.card 𝕜)^(M-s) := by
  classical
  let S := (box (𝕜 := 𝕜) M s).filter (fun p => (gcdP s p).natDegree = i)
  change S.card * (Fintype.card 𝕜)^i ≤ _
  have hmem (p : Vec 𝕜 s × Vec 𝕜 s) (hp : p ∈ S) :
      shape M s p ∧ (gcdP s p).natDegree = i :=
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  by_cases he : S.Nonempty
  · obtain ⟨p,hp⟩ := he
    have hsmall := (gcd_info M s p (hmem p hp).1).2
    rw [(hmem p hp).2] at hsmall
    let k := if M % 3 = 1 then s-1 else s
    let D (p : Vec 𝕜 s × Vec 𝕜 s) := normalize (gcdP s p)
    let code (p : Vec 𝕜 s × Vec 𝕜 s) : Vec 𝕜 i × Vec 𝕜 (k-i) × Vec 𝕜 (s-1-i) :=
      (fun j => (D p).coeff j, strip i k (poly s p.1), strip i (s-1) (poly s p.2))
    have hc : S.card ≤ (univ : Finset (Vec 𝕜 i × Vec 𝕜 (k-i) × Vec 𝕜 (s-1-i))).card := by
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
        · exact normalize_dvd_iff.mpr (GCDMonoid.gcd_dvd_left _ _)
        · rw [hD]
          exact normalize_dvd_iff.mpr (GCDMonoid.gcd_dvd_left _ _)
      have hg : D x ∣ poly s x.2 - poly s y.2 := by
        apply dvd_sub
        · exact normalize_dvd_iff.mpr (GCDMonoid.gcd_dvd_right _ _)
        · rw [hD]
          exact normalize_dvd_iff.mpr (GCDMonoid.gcd_dvd_right _ _)
      have hb := congrArg Prod.snd hxy
      exact Prod.ext (poly_inj s (strip_inj hdx hf ht.1 (congrArg Prod.fst hb)))
        (poly_inj s (strip_inj hdx hg ht.2 (congrArg Prod.snd hb)))
    simp only [card_univ,Fintype.card_prod,vec_card] at hc
    apply le_trans (Nat.mul_le_mul_right _ hc)
    simp only [← pow_add]
    have hx : M % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    apply Nat.pow_le_pow_right (Fintype.card_pos (α := 𝕜))
    unfold k
    split <;> omega
  · simp [not_nonempty_iff_eq_empty.mp he]


open Polynomial

private theorem cubePairCoeff [CharP 𝕜 3] (a b : (Polynomial 𝕜)) (i : ℕ) :
    (a ^ 3 - X * b ^ 3).coeff i =
      if i % 3 = 0 then frobenius 𝕜 3 (a.coeff (i / 3)) else if i % 3 = 1 then -frobenius 𝕜 3 (b.coeff (i / 3)) else 0 := by
  rw [coeff_sub, ← map_frobenius_expand 3 a, ← map_frobenius_expand 3 b, Polynomial.coeff_map]
  cases i with
  | zero =>
    rw [coeff_X_mul_zero, sub_zero, coeff_expand (by decide), ite_eq_left (dvd_zero _), ite_eq_left rfl]
  | succ i =>
    rw [coeff_X_mul, Polynomial.coeff_map, coeff_expand (by decide), coeff_expand (by decide)]
    by_cases h : 3 ∣ i
    · rw [ite_eq_left h, ite_eq_right (show ¬3 ∣ i + 1 by omega), map_zero, zero_sub,
        ite_eq_right (show (i + 1) % 3 ≠ 0 by omega), ite_eq_left (show (i + 1) % 3 = 1 by omega),
        show (i + 1) / 3 = i / 3 by omega]
    · rw [ite_eq_right h, map_zero, sub_zero, ite_eq_right (show (i + 1) % 3 ≠ 1 by omega)]
      simp only [Nat.dvd_iff_mod_eq_zero]
      split <;> simp

private theorem good_coeff_iff [CharP 𝕜 3] (M : ℕ) (hM : 1 ≤ M) (h3 : ¬ 3 ∣ M) (V : (Polynomial 𝕜)) :
    good M V ↔ V.coeff (M-1) = (M : 𝕜) ∧
      (∀ i, M ≤ i → V.coeff i = 0) ∧ (∀ i : ℕ, i % 3 = 2 → V.coeff i = 0) := by
  have hz (v : (Polynomial 𝕜)) : v = 0 ∨ v.natDegree < M - 1 ↔ ∀ i, M - 1 ≤ i → v.coeff i = 0 := by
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

theorem shape_iff [CharP 𝕜 3] (M s : ℕ) (hM : 1 ≤ M) (h3 : ¬ 3 ∣ M) (hs : s = (M+2)/3)
    (p : Vec 𝕜 s × Vec 𝕜 s) :
    good M (poly s p.1 ^ 3 - X * poly s p.2 ^ 3) ↔ shape M s p := by
  let V := poly s p.1 ^ 3 - X * poly s p.2 ^ 3
  have h0 : V.coeff (3 * (s-1)) = frobenius 𝕜 3 ((poly s p.1).coeff (s-1)) := by
    rw [cubePairCoeff, ite_eq_left (by omega), show 3 * (s-1) / 3 = s-1 by omega]
  have h1 : V.coeff (3 * (s-1) + 1) = -frobenius 𝕜 3 ((poly s p.2).coeff (s-1)) := by
    rw [cubePairCoeff, ite_eq_right (by omega), ite_eq_left (by omega),
      show (3 * (s-1) + 1) / 3 = s-1 by omega]
  have h2 (i : ℕ) (hi : i % 3 = 2) : V.coeff i = 0 := by
    rw [cubePairCoeff, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hz (i : ℕ) (hi : 3 * (s-1) + 1 < i) : V.coeff i = 0 := by
    rw [cubePairCoeff]
    split_ifs
    · rw [poly_coeff, dite_eq_right (by omega), map_zero]
    · rw [poly_coeff, dite_eq_right (by omega), map_zero, neg_zero]
    · rfl
  have hn : ((M % 3 : ℕ) : 𝕜) = (M:𝕜) := by
    have h := congrArg (Nat.cast : ℕ → 𝕜) (Nat.mod_add_div M 3)
    rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero 𝕜 3, zero_mul, add_zero] at h
    exact h
  have hone (c : 𝕜) : frobenius 𝕜 3 c = 1 ↔ c = 1 :=
    ⟨fun h => frobenius_inj 𝕜 3 (h.trans (map_one _).symm),fun h => by rw [h,map_one]⟩
  have htwo : ((2:ℕ):𝕜) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have h := CharP.cast_eq_zero 𝕜 3
    rw [show 3 = 2 + 1 by rfl, Nat.cast_add, Nat.cast_one] at h
    exact h
  rw [good_coeff_iff M hM h3 V, and_iff_left h2, ← hn]
  unfold shape
  split
  next hm =>
    rw [show M-1 = 3 * (s-1) by omega, h0, hm, Nat.cast_one, hone]
    apply and_congr_right'
    constructor
    · intro h
      exact frobenius_inj 𝕜 3 ((neg_eq_zero.mp (h1.symm.trans (h _ (by omega)))).trans (map_zero _).symm)
    · intro hy i hi
      rcases eq_or_lt_of_le (show 3 * (s-1) + 1 ≤ i by omega) with rfl | h
      · rw [h1, hy, map_zero, neg_zero]
      · exact hz i h
  next hm =>
    rw [show M-1 = 3 * (s-1) + 1 by omega, h1, show M % 3 = 2 by omega,
      htwo, neg_inj, hone, and_iff_left (fun i h => hz i (by omega))]

theorem represent_aux [Fintype 𝕜] [CharP 𝕜 3] (s : ℕ) (V : Polynomial 𝕜)
    (hz : ∀ i, 3*s ≤ i → V.coeff i = 0) (h2 : ∀ i : ℕ, i % 3 = 2 → V.coeff i = 0) :
    ∃ p : Vec 𝕜 s × Vec 𝕜 s, V = poly s p.1 ^ 3 - X * poly s p.2 ^ 3 := by
  have undo (x : 𝕜) : frobenius 𝕜 3 ((frobeniusEquiv 𝕜 3).symm x) = x :=
    (frobeniusEquiv 𝕜 3).apply_symm_apply x
  refine ⟨(fun i => (frobeniusEquiv 𝕜 3).symm (V.coeff (3 * i.val)),
    fun i => (frobeniusEquiv 𝕜 3).symm (-V.coeff (3 * i.val + 1))), ?_⟩
  ext i
  rw [cubePairCoeff, poly_coeff, poly_coeff]
  by_cases hi : i / 3 < s
  · rw [dite_eq_left hi, dite_eq_left hi]
    dsimp only
    split_ifs
    · rw [undo, show 3 * (i / 3) = i by omega]
    · rw [undo, show 3 * (i / 3) + 1 = i by omega, neg_neg]
    · exact h2 i (by omega)
  · rw [dite_eq_right hi, dite_eq_right hi, map_zero, neg_zero, hz i (by omega)]
    split_ifs <;> rfl

theorem represent [Fintype 𝕜] [CharP 𝕜 3] (M s : ℕ) (hM : 1 ≤ M) (h3 : ¬ 3 ∣ M) (hs : s = (M+2)/3)
    (V : (Polynomial 𝕜)) (hv : good M V) :
    ∃ p : Vec 𝕜 s × Vec 𝕜 s, V = poly s p.1 ^ 3 - X * poly s p.2 ^ 3 := by
  obtain ⟨_, hz, h2⟩ := (good_coeff_iff M hM h3 V).mp hv
  exact represent_aux s V (fun i hi => hz i (by omega)) h2

lemma represent_any [Fintype 𝕜] [CharP 𝕜 3] (V : Polynomial 𝕜)
    (h : ∀ i, i % 3 = 2 → V.coeff i = 0) :
    ∃ A B : Polynomial 𝕜, V = A ^ 3 - X * B ^ 3 := by
  obtain ⟨p,hp⟩ := represent_aux (V.natDegree + 1) V
    (fun i hi => coeff_eq_zero_of_natDegree_lt (by omega)) h
  exact ⟨_, _, hp⟩

lemma congr_count [Fintype 𝕜] (k d : ℕ) (M : Polynomial 𝕜) (_hm : M.Monic)
    (hd : M.natDegree = d) (A S : Polynomial 𝕜) (hs : IsCoprime M S) :
    (@Finset.filter (Fin k → 𝕜) (fun x => M ∣ A + S * poly k x)
      (Classical.decPred _) Finset.univ).card ≤ Fintype.card 𝕜 ^ (k-d) := by
  classical
  subst d
  rw [← vec_card, ← card_univ]
  refine card_le_card_of_injOn (fun x => strip M.natDegree k (poly k x)) (fun _ _ => mem_univ _) ?_
  intro x hx y hy hxy
  have h := dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [add_sub_add_left_eq_sub, ← mul_sub] at h
  exact strip_vec x y M (hs.dvd_of_dvd_mul_left h) hxy

open Finset

theorem box_card [Fintype 𝕜] (M s : ℕ) (hM : 1 ≤ M) (h3 : ¬ 3 ∣ M) (hs : s = (M+2)/3) :
    (box (𝕜 := 𝕜) M s).card = (Fintype.card 𝕜) ^ (M-s) := by
  classical
  obtain _ | n := s
  · omega
  let A (a : 𝕜) := univ.filter fun x : Vec 𝕜 (n+1) => x (Fin.last n) = a
  have cv (k : ℕ) : (univ : Finset (Vec 𝕜 k)).card = (Fintype.card 𝕜)^k := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
  have ca (a : 𝕜) : (A a).card = (Fintype.card 𝕜)^n := by
    rw [← cv n]
    refine card_bij' (fun x _ => Fin.init x)
      (fun v _ => Fin.snoc (α := fun _ => 𝕜) v a) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro v _
      exact mem_filter.mpr ⟨mem_univ _, Fin.snoc_last _ _⟩
    · intro x hx
      have ha : x (Fin.last n) = a := (mem_filter.mp hx).2
      rw [← ha]
      exact Fin.snoc_init_self x
    · intro v _
      exact Fin.init_snoc _ _
  have hc (v : Vec 𝕜 (n+1)) : (poly (n+1) v).coeff (n+1-1) = v (Fin.last n) := by
    rw [Nat.add_sub_cancel, poly_coeff, dite_eq_left (Nat.lt_succ_self _)]
    rfl
  by_cases hm : M % 3 = 1
  · have hb : box (𝕜 := 𝕜) M (n+1) = A 1 ×ˢ A 0 := by
      ext p
      simp only [box, mem_filter, mem_univ, true_and, shape, ite_eq_left hm, hc, mem_product, A]
    rw [hb, card_product, ca, ca, ← pow_add, show M - (n+1) = n+n by omega]
  · have hb : box (𝕜 := 𝕜) M (n+1) = univ ×ˢ A 1 := by
      ext p
      simp only [box, mem_filter, mem_univ, true_and, shape, ite_eq_right hm, hc, mem_product, A]
    rw [hb, card_product, cv, ca, ← pow_add, show M - (n+1) = (n+1)+n by omega]


end
end EQ.Rank

end

section

-- Continuing the adaptation of F3ConicPrimePowerRankAndPowerfulTail.
namespace EQ.Rank
open Finset Polynomial
noncomputable section
variable {𝕜 : Type} [Field 𝕜]


theorem tail (q : ℝ) (hq : 3 ≤ q) (ι : Type) (S : Finset ι) (d : ι → ℕ) (t : ℕ)
    (h : ∀ i : ℕ, ((S.filter fun p => d p = i).card : ℝ) * q^i ≤ S.card) :
    ((S.filter fun p => t ≤ d p).card : ℝ) ≤ (3/2 : ℝ) * (S.card : ℝ) * q^(-(t : ℤ)) ∧
    (∑ p ∈ S, (d p : ℝ)) ≤ (3/4 : ℝ) * (S.card : ℝ) := by
  have hq0 : 0 < q := by linarith
  let T (i : ℕ) := ((S.filter fun p => i ≤ d p).card : ℝ)
  let E (i : ℕ) := ∑ p ∈ S, ((d p - i : ℕ) : ℝ)
  have aux (n i : ℕ) (hi : S.sup d < i + n) :
      T i * q^i ≤ 3/2 * S.card ∧ E i * q^i ≤ 3/4 * S.card := by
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
      have ht' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq
        (show 0 ≤ q^i by positivity)) (show 0 ≤ T (i+1) by unfold T; positivity)).trans ht
      have he' := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq
        (show 0 ≤ q^i by positivity)) (show 0 ≤ E (i+1) by unfold E; positivity)).trans he
      constructor
      · linarith only [ht', h i]
      · linarith only [ht', he']
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact ⟨(aux (S.sup d + 1) t (by omega)).1,
    by simpa only [E, Nat.sub_zero, pow_zero, mul_one] using (aux (S.sup d + 1) 0 (by omega)).2⟩

open Polynomial Finset

theorem main4 [Fintype 𝕜] [DecidableEq 𝕜] [CharP 𝕜 3] : G4 𝕜 := by
  classical
  intro M t hM h3 N s isV isA Axy
  have heq : Axy = box (𝕜 := 𝕜) M s := by
    ext p
    simp only [Axy,box,mem_filter,mem_univ,true_and]
    exact shape_iff M s hM h3 rfl p
  have hcard := box_card (𝕜 := 𝕜) M s hM h3 rfl
  rw [heq]
  refine ⟨?_,hcard,?_⟩
  · intro V hV
    obtain ⟨p,hp⟩ := represent M s hM h3 rfl V hV
    refine ⟨p,?_,hp⟩
    simp only [box,mem_filter,mem_univ,true_and]
    apply (shape_iff M s hM h3 rfl p).mp
    rw [← hp]
    exact hV
  have hh := tail (Fintype.card 𝕜) (by exact_mod_cast card3 𝕜) _ (box (𝕜 := 𝕜) M s) (fun p => (gcdP s p).natDegree) t (by
    intro i
    rw [hcard]
    exact_mod_cast gcd_count (𝕜 := 𝕜) M s hM h3 rfl i)
  have aux (f : Vec 𝕜 s × Vec 𝕜 s → ℕ) :
      @Finset.filter _ (fun p => t ≤ f p) (Classical.decPred _) (box (𝕜 := 𝕜) M s) =
        (box (𝕜 := 𝕜) M s).filter (fun p => t ≤ f p) := by ext; simp
  rw [aux (fun p => (GCDMonoid.gcd (poly s p.1) (poly s p.2)).natDegree)]
  exact hh


open Polynomial UniqueFactorizationMonoid

noncomputable def fJ [DecidableEq 𝕜] (B : (Polynomial 𝕜)) : (Polynomial 𝕜) :=
  ∏ q ∈ (normalizedFactors B).toFinset, q ^ (((normalizedFactors B).count q + 2) / 3)

noncomputable def fK [DecidableEq 𝕜] (B : (Polynomial 𝕜)) : (Polynomial 𝕜) :=
  ∏ q ∈ (normalizedFactors B).toFinset, q ^ (((normalizedFactors B).count q + 1) / 3)

lemma fCube {q x : (Polynomial 𝕜)} {e : ℕ} (hq : Irreducible q) (hd : q ^ e ∣ x ^ 3) :
    q ^ ((e + 2) / 3) ∣ x := by
  by_cases hx : x = 0
  · rw [hx]; exact dvd_zero _
  rw [(FiniteMultiplicity.of_prime_left hq.prime hx).pow_dvd_iff_le_multiplicity]
  rw [(FiniteMultiplicity.of_prime_left hq.prime (pow_ne_zero 3 hx)).pow_dvd_iff_le_multiplicity,
    multiplicity_pow hq.prime] at hd
  omega

set_option maxHeartbeats 800000 in
lemma fFacts [DecidableEq 𝕜] [CharP 𝕜 3] (B : (Polynomial 𝕜)) (hm : B.Monic)
    (hp : ∀ q : (Polynomial 𝕜), q.Monic → Irreducible q → q ∣ B → q ^ 2 ∣ B) :
    fJ B ≠ 0 ∧ fK B ≠ 0 ∧ B ∣ (fJ B) ^ 3 ∧
    (∀ x : (Polynomial 𝕜), B ∣ x ^ 3 → fJ B ∣ x) ∧ (∀ x y : (Polynomial 𝕜), B ∣ x ^ 3 - X * y ^ 3 → fK B ∣ y) ∧
    (fK B).natDegree ≤ (fJ B).natDegree ∧ 2 * (fJ B).natDegree ≤ B.natDegree ∧
    3 * B.natDegree ≤ 5 * ((fK B).natDegree + (fJ B).natDegree) ∧
    (fK B).natDegree + (fJ B).natDegree = ∑ q ∈ (normalizedFactors B).toFinset,
      (((normalizedFactors B).count q + 1) / 3 + ((normalizedFactors B).count q + 2) / 3)
        * q.natDegree := by
  let s := (normalizedFactors B).toFinset
  let e := fun q : (Polynomial 𝕜) => (normalizedFactors B).count q
  let j := fun q => (e q + 2) / 3
  let k := fun q => (e q + 1) / 3
  let F := fun n : (Polynomial 𝕜) → ℕ => ∏ q ∈ s, q ^ n q
  have hq (q : (Polynomial 𝕜)) (h : q ∈ s) : Irreducible q ∧ q.Monic ∧ q ∣ B :=
    (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp h)
  have he (q : (Polynomial 𝕜)) (h : q ∈ s) : 2 ≤ e q := by
    obtain ⟨hi, hmon, hd⟩ := hq q h
    have h2 := hp q hmon hi hd
    rwa [(FiniteMultiplicity.of_prime_left hi.prime hm.ne_zero).pow_dvd_iff_le_multiplicity,
      multiplicity_eq_count_normalizedFactors hi, hmon.normalize_eq_self] at h2
  have hB : F e = B := (Finset.prod_multiset_count _).symm.trans
    ((prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self)
  have hd (q : (Polynomial 𝕜)) (h : q ∈ s) : q ^ e q ∣ B :=
    (Finset.dvd_prod_of_mem (fun r => r ^ e r) h).trans (dvd_of_eq hB)
  have hn (n : (Polynomial 𝕜) → ℕ) (q : (Polynomial 𝕜)) (h : q ∈ s) : q ^ n q ≠ 0 :=
    pow_ne_zero _ (hq q h).1.ne_zero
  have hdg (n : (Polynomial 𝕜) → ℕ) : (F n).natDegree = ∑ q ∈ s, n q * q.natDegree := by
    unfold F
    rw [natDegree_prod _ _ (hn n)]
    simp only [natDegree_pow]
  have hdiv (n : (Polynomial 𝕜) → ℕ) (x : (Polynomial 𝕜)) (h : ∀ q ∈ s, q ^ n q ∣ x) : F n ∣ x := by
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
    simp only [map_sub, derivative_mul, derivative_X, derivative_pow, CharP.cast_eq_zero 𝕜 3,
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

open Polynomial UniqueFactorizationMonoid

lemma ratio [Fintype 𝕜] [DecidableEq 𝕜] [CharP 𝕜 3] (k l N : ℕ) (B : (Polynomial 𝕜)) (hm : B.Monic)
    (hp : ∀ q : (Polynomial 𝕜), q.Monic → Irreducible q → q ∣ B → q ^ 2 ∣ B)
    (hk : (fJ B).natDegree ≤ min k l)
    (hc : N ≤ Fintype.card 𝕜 ^ ((k - (fJ B).natDegree) + (l - (fK B).natDegree))) :
    let primes := (normalizedFactors B).toFinset
    let expOf := fun q : (Polynomial 𝕜) => (normalizedFactors B).count q
    (N : ℝ) / ((Fintype.card 𝕜) : ℝ) ^ (k + l)
      ≤ (∏ q ∈ primes, ((Fintype.card 𝕜) : ℝ) ^ (-((((expOf q + 1) / 3 + (expOf q + 2) / 3) * q.natDegree : ℕ) : ℤ))) ∧
    (∏ q ∈ primes, ((Fintype.card 𝕜) : ℝ) ^ (-((((expOf q + 1) / 3 + (expOf q + 2) / 3) * q.natDegree : ℕ) : ℤ)))
      ≤ ((Fintype.card 𝕜) : ℝ) ^ (-(3 / 5 : ℝ) * (B.natDegree : ℝ)) := by
  have hcard : 3 ≤ (Fintype.card 𝕜 : ℝ) := by exact_mod_cast card3 𝕜
  have hcpos : 0 < (Fintype.card 𝕜 : ℝ) := by linarith
  obtain ⟨_, _, _, _, _, hKJ, _, h35, hs⟩ := fFacts B hm hp
  dsimp only
  simp only [zpow_neg, zpow_natCast, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← hs]
  constructor
  · rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h : N * Fintype.card 𝕜 ^ ((fK B).natDegree + (fJ B).natDegree) ≤ Fintype.card 𝕜 ^ (k + l) := by
      refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
      rw [← pow_add]
      congr 1
      omega
    exact_mod_cast h
  · rw [← Real.rpow_natCast, ← Real.rpow_neg hcpos.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have h : 3 * (B.natDegree : ℝ) ≤ 5 * (((fK B).natDegree + (fJ B).natDegree : ℕ) : ℝ) := by
      exact_mod_cast h35
    linarith only [h]

open Polynomial Finset

noncomputable def testPoly (U Q x y : (Polynomial 𝕜)) := U + Q^3 * (x^3 - X * y^3)

lemma difference [CharP 𝕜 3] (U Q x y x' y' : (Polynomial 𝕜)) :
    testPoly U Q x y - testPoly U Q x' y' =
      Q^3 * ((x-x')^3 - X * (y-y')^3) := by
  unfold testPoly
  rw [sub_pow_char, sub_pow_char]
  ring

lemma block_const [CharP 𝕜 3] (U Q B J x y x' y' : (Polynomial 𝕜)) (hBJ : B ∣ J^3)
    (hx : J ∣ x'-x) (hy : J ∣ y'-y) :
    B ∣ testPoly U Q x y ↔ B ∣ testPoly U Q x' y' := by
  have h : B ∣ testPoly U Q x' y' - testPoly U Q x y := by
    rw [difference]
    exact dvd_mul_of_dvd_right (dvd_sub (hBJ.trans (pow_dvd_pow_of_dvd hx 3))
      (dvd_mul_of_dvd_right (hBJ.trans (pow_dvd_pow_of_dvd hy 3)) X)) _
  exact ⟨fun h1 => (dvd_sub_left h1).mp h,fun h2 => (dvd_sub_right h2).mp h⟩

lemma block_count [Fintype 𝕜] [CharP 𝕜 3] (k l : ℕ) (U Q B J K : (Polynomial 𝕜)) (hq : IsCoprime B Q)
    (hJ : ∀ x : (Polynomial 𝕜), B ∣ x^3 → J ∣ x)
    (hK : ∀ x y : (Polynomial 𝕜), B ∣ x^3 - X * y^3 → K ∣ y)
    (D : Finset (Vec 𝕜 k × Vec 𝕜 l))
    (hw : ∀ p ∈ D, B ∣ testPoly U Q (poly k p.1) (poly l p.2)) :
    D.card ≤ Fintype.card 𝕜 ^ ((k - J.natDegree) + (l - K.natDegree)) := by
  let tag (p : Vec 𝕜 k × Vec 𝕜 l) : Vec 𝕜 (k-J.natDegree) × Vec 𝕜 (l-K.natDegree) :=
    (strip J.natDegree k (poly k p.1), strip K.natDegree l (poly l p.2))
  have he : D.card ≤ (univ : Finset (Vec 𝕜 (k-J.natDegree) × Vec 𝕜 (l-K.natDegree))).card := by
    refine card_le_card_of_injOn tag (fun _ _ => mem_univ _) ?_
    intro p hp r hr heq
    have h := dvd_sub (hw p hp) (hw r hr)
    rw [difference] at h
    have hs := hq.pow_right.dvd_of_dvd_mul_left h
    have hy := strip_vec p.2 r.2 K (hK _ _ hs) (congrArg Prod.snd heq)
    rw [hy,sub_self,zero_pow (by decide : 3 ≠ 0),mul_zero,sub_zero] at hs
    exact Prod.ext (strip_vec p.1 r.1 J (hJ _ hs) (congrArg Prod.fst heq)) hy
  simpa only [card_univ,Fintype.card_prod,vec_card,pow_add] using he

theorem main6 [Fintype 𝕜] [DecidableEq 𝕜] [CharP 𝕜 3] : G6 𝕜 := by
  classical
  intro k l Q U B hm _ hq hp
  rw [primesDiv_eq hm.ne_zero]
  intro primes expOf J hk
  obtain ⟨_,_,hBJ,hJ,hK,_,h2,_,_⟩ := fFacts B hm hp
  refine ⟨h2,fun x x' y y' hx hy => block_const U Q B J _ _ _ _ hBJ hx hy,?_⟩
  let D := @Finset.filter (Vec 𝕜 k × Vec 𝕜 l)
    (fun xy => B ∣ (U + Q ^ 3 * (poly k xy.1 ^ 3 - X * poly l xy.2 ^ 3)))
    (Classical.decPred _) Finset.univ
  have hw : ∀ p ∈ D, B ∣ testPoly U Q (poly k p.1) (poly l p.2) := by
    intro p h
    simp only [D,mem_filter,mem_univ,true_and] at h
    exact h
  exact ratio k l D.card B hm hp hk (block_count k l U Q B J (fK B) hq hJ hK D hw)

open Polynomial Finset

theorem short_pair [CharP 𝕜 3] {s : ℕ} (hs : 2 ≤ s) (a b : Vec 𝕜 (s - 1))
    (hd : X ^ (3*s) ∣ poly (s-1) a ^ 3 - X * poly (s-1) b ^ 3) :
    a = 0 ∧ b = 0 := by
  have hdeg (v : Vec 𝕜 (s-1)) : (poly (s-1) v).natDegree < s - 1 := by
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
  have hz : poly (K := 𝕜) (s-1) 0 = 0 := by simp [poly]
  exact ⟨poly_inj _ ((eq_zero_of_pow_eq_zero he).trans hz.symm),
    poly_inj _ ((eq_zero_of_pow_eq_zero hb).trans hz.symm)⟩

theorem main8 [Fintype 𝕜] [DecidableEq 𝕜] [CharP 𝕜 3] : G8 𝕜 := by
  classical
  intro s hs Q V
  constructor
  · have hq : IsCoprime (X : (Polynomial 𝕜)) (X + 1) := ⟨-1, 1, by ring⟩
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
  · have hcard : 3 ≤ (Fintype.card 𝕜 : ℝ) := by exact_mod_cast card3 𝕜
    exact zpow_lt_zpow_right₀ (by linarith) (by omega)


end
end EQ.Rank

namespace EQ
theorem g3 (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] : G3 K := Rank.main3

theorem g4 (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] : G4 K := Rank.main4

theorem g5 (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] : G5 K := Rank.main5

theorem g6 (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] : G6 K := Rank.main6

theorem g8 (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] : G8 K := Rank.main8

end EQ

end

section
-- A common factor of the two cube coordinates and the modulus is removed
-- before counting: one residue condition per coordinate for each possible gcd.
-- The gcd-degree fibers then have mass ≤ q^(-2d/3); bounding repeated factors
-- by G3 leaves geometric tails and a finite first moment.
noncomputable section
namespace EQ.Seven
open Polynomial UniqueFactorizationMonoid Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

omit [Fintype K] in
lemma mass_le {D : K[X]} (hD : D ≠ 0) (s : Finset K[X]) :
    ∑ p ∈ s, (normalizedFactors D).count p * p.natDegree ≤ D.natDegree := by
  let t := (normalizedFactors D).toFinset
  have hu : ∑ p ∈ t, (normalizedFactors D).count p * p.natDegree = D.natDegree := by
    have h := natDegree_multiset_prod (normalizedFactors D) (zero_notMem_normalizedFactors D)
    rw [prod_normalizedFactors_eq hD, natDegree_normalize, sum_multiset_map_count] at h
    simpa only [t, smul_eq_mul] using h.symm
  calc
    _ ≤ ∑ p ∈ t ∪ s, (normalizedFactors D).count p * p.natDegree :=
      sum_le_sum_of_subset subset_union_right
    _ = _ := by
      rw [← hu]
      symm
      refine sum_subset subset_union_left ?_
      intro p _ hp
      rw [Multiset.count_eq_zero.mpr (by simpa only [t, Multiset.mem_toFinset] using hp), zero_mul]

def heavy (V : K[X]) : ℕ :=
  ∑ p ∈ primesDiv V,
    @ite ℕ (p ^ 2 ∣ V) (Classical.propDecidable _)
      ((normalizedFactors V).count p * p.natDegree) 0

def moment (V : K[X]) : ℝ :=
  ∑ p ∈ primesDiv V, (((normalizedFactors V).count p - 1 : ℕ) : ℝ) * (p.natDegree : ℝ)

lemma heavy_le (g3 : G3 K) (A B Z : K[X]) (hV : A ^ 3 - X * B ^ 3 ≠ 0)
    (hZ : Z ∣ A ^ 3 - X * B ^ 3) :
    heavy Z ≤ 4 * (GCDMonoid.gcd A B).natDegree := by
  let D := GCDMonoid.gcd A B
  have hZ0 := ne_zero_of_dvd_ne_zero hV hZ
  have hd0 : D ≠ 0 := by
    have hd : D ^ 3 ∣ A ^ 3 - X * B ^ 3 := (g3 A B hV).1
    intro he
    rw [he, zero_pow (by decide : 3 ≠ 0), zero_dvd_iff] at hd
    exact hV hd
  refine le_trans ?_ (Nat.mul_le_mul_left 4 (mass_le hd0 (primesDiv Z)))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro p hp
  obtain ⟨hm, hi, _⟩ := (mem_primesDiv hZ0).mp hp
  split
  next hp2 =>
    have h := (emultiplicity_le_emultiplicity_of_dvd_right (a := p) hZ).trans
      ((g3 A B hV).2.2 p hi (hp2.trans hZ))
    change emultiplicity p Z ≤ 4 * emultiplicity p D at h
    rw [emultiplicity_eq_count_normalizedFactors hi hZ0,
      emultiplicity_eq_count_normalizedFactors hi hd0, hm.normalize_eq_self] at h
    have h' : (normalizedFactors Z).count p ≤ 4 * (normalizedFactors D).count p := by
      exact_mod_cast h
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ h'
  next => exact Nat.zero_le _

lemma moment_le {Z : K[X]} (hZ : Z ≠ 0) : moment Z ≤ heavy Z := by
  unfold moment heavy
  push_cast
  refine sum_le_sum ?_
  intro p hp
  obtain ⟨hm, hi, _⟩ := (mem_primesDiv hZ).mp hp
  split
  next => exact_mod_cast Nat.mul_le_mul_right p.natDegree (Nat.sub_le ((normalizedFactors Z).count p) 1)
  next hp2 =>
    rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hi hZ,
      hm.normalize_eq_self, ENat.natCast_le_natCast] at hp2
    have he : (normalizedFactors Z).count p - 1 = 0 := by omega
    simp [he]

end EQ.Seven
end

noncomputable section
namespace EQ.Seven
open Finset

lemma avg (q : ℝ) (hq : 1 < q) :
    ∃ Ctail Cmom : ℝ, 0 < Ctail ∧ 0 < Cmom ∧
    ∀ {Ω : Type} [Fintype Ω] (H : ℕ) (N : ℝ) (_ : 0 < N)
      (D : Ω → ℕ) (M : Ω → ℝ) (Bad : Ω → Prop),
    (∀ x, Bad x → H ≤ 5 * D x) →
    (∀ x, M x ≤ 4 * (D x : ℝ)) →
    (∀ d, ((univ.filter (fun x => D x = d)).card : ℝ) / N ≤ q ^ (-(2/3 : ℝ) * (d : ℝ))) →
    (((@filter _ Bad (Classical.decPred _) univ).card : ℝ) / N ≤ Ctail * q ^ (-((H : ℝ) / 8))) ∧
    ((∑ x, M x) / N ≤ Cmom) := by
  classical
  let r := q ^ (-(1/24 : ℝ))
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos hq0 _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num)
  have hs : Summable (fun d : ℕ => r ^ d) := summable_geometric_of_lt_one hr0 hr1
  have ht : Summable (fun d : ℕ => 4 * (d : ℝ) * r ^ d) := by
    have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
    simpa only [pow_one, mul_assoc] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left (4 : ℝ)
  have hc : 0 ≤ ∑' d : ℕ, r ^ d := tsum_nonneg fun _ => pow_nonneg hr0 _
  have hm : 0 ≤ ∑' d : ℕ, 4 * (d : ℝ) * r ^ d := tsum_nonneg fun _ => by positivity
  refine ⟨1 + ∑' d : ℕ, r ^ d, 1 + ∑' d : ℕ, 4 * (d : ℝ) * r ^ d,
    by positivity, by positivity, ?_⟩
  intro Ω _ H N hN D M Bad hb hM hf
  let t := univ.image D
  have hm₀ : ∀ x ∈ univ, D x ∈ t := fun x hx => mem_image_of_mem D hx
  constructor
  · let f : Ω → ℝ := fun x => @ite ℝ (Bad x) (Classical.propDecidable _) 1 0
    have he : ((@filter _ Bad (Classical.decPred _) univ).card : ℝ) = ∑ x, f x := by
      exact (@sum_boole _ ℝ _ Bad (Classical.decPred _) univ).symm
    rw [he, ← sum_fiberwise_of_maps_to hm₀, sum_div]
    calc
      _ ≤ ∑ d ∈ t, r ^ d * q ^ (-((H : ℝ) / 8)) := by
        refine sum_le_sum ?_
        intro d _
        by_cases hd : H ≤ 5 * d
        · have hc₁ : (∑ x ∈ univ.filter (fun x => D x = d), f x) ≤
              ((univ.filter (fun x => D x = d)).card : ℝ) := by
            simpa using sum_le_sum (s := univ.filter (fun x => D x = d))
              (g := fun _ => (1 : ℝ)) (f := f) (fun x _ => by unfold f; split <;> norm_num)
          refine le_trans (div_le_div_of_nonneg_right hc₁ hN.le) ((hf d).trans ?_)
          have hHd : (H : ℝ) ≤ 5 * (d : ℝ) := by exact_mod_cast hd
          unfold r
          rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0]
          exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
        · have hz : ∑ x ∈ univ.filter (fun x => D x = d), f x = 0 := by
            refine sum_eq_zero ?_
            intro x hx
            have heq := (mem_filter.mp hx).2
            have hbx : ¬ Bad x := fun hx' => hd (heq ▸ hb x hx')
            exact ite_eq_right hbx
          rw [hz, zero_div]
          positivity
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((hs.sum_le_tsum t (fun _ _ => pow_nonneg hr0 _)).trans (by linarith)) (by positivity)
  · rw [← sum_fiberwise_of_maps_to hm₀, sum_div]
    calc
      _ ≤ ∑ d ∈ t, 4 * (d : ℝ) * r ^ d := by
        refine sum_le_sum ?_
        intro d _
        have hc₂ : (∑ x ∈ univ.filter (fun x => D x = d), M x) ≤
            ((univ.filter (fun x => D x = d)).card : ℝ) * (4 * (d : ℝ)) := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine sum_le_sum ?_
          intro x hx
          rw [← (mem_filter.mp hx).2]
          exact hM x
        refine le_trans (div_le_div_of_nonneg_right hc₂ hN.le) ?_
        rw [mul_comm _ (4 * (d : ℝ)), mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (hf d).trans ?_
        unfold r
        rw [← Real.rpow_mul_natCast hq0.le]
        exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith [Nat.cast_nonneg (α := ℝ) d])
      _ ≤ _ := (ht.sum_le_tsum t (fun _ _ => by positivity)).trans (by linarith)

end EQ.Seven
end

noncomputable section
namespace EQ.Seven
open Polynomial Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma fibers {k l : ℕ} (A B M : K[X]) (D : (Fin k → K) × (Fin l → K) → K[X])
    (hD : ∀ z, (D z).Monic ∧ IsCoprime (D z) M ∧ D z ∣ A + M * poly k z.1 ∧
      D z ∣ B + M * poly l z.2 ∧ 5 * (D z).natDegree ≤ 6 * k ∧ 5 * (D z).natDegree ≤ 6 * l)
    (d : ℕ) :
    ((univ.filter (fun z => (D z).natDegree = d)).card : ℝ) / (Fintype.card K : ℝ) ^ (k + l) ≤
      (Fintype.card K : ℝ) ^ (-(2/3 : ℝ) * (d : ℝ)) := by
  classical
  let q := Fintype.card K
  let s := univ.filter (fun z => (D z).natDegree = d)
  have hq : (1 : ℝ) < q := by exact_mod_cast Fintype.one_lt_card
  have hq0 : (0 : ℝ) < q := lt_trans zero_lt_one hq
  by_cases hs : s.Nonempty
  swap
  · change (s.card : ℝ) / (q : ℝ) ^ (k + l) ≤ (q : ℝ) ^ (-(2/3 : ℝ) * (d : ℝ))
    rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero, zero_div]
    positivity
  let t := s.image D
  have hili : ∀ P ∈ t, P.Monic ∧ P.natDegree = d ∧ IsCoprime P M := by
    intro P hP
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hP
    exact ⟨(hD z).1, (mem_filter.mp hz).2, (hD z).2.1⟩
  have ht : t.card ≤ q ^ d := by
    have hu : t ⊆ univ.image (monicPoly (K := K) d) := by
      intro P hP
      obtain ⟨hp, hpd, _⟩ := hili P hP
      obtain ⟨c, hc⟩ := monic_pair.mpr ⟨hp, hpd⟩
      exact mem_image.mpr ⟨c, mem_univ _, hc⟩
    refine (card_le_card hu).trans (card_image_le.trans ?_)
    exact le_of_eq (by simp [q])
  let T := fun (k : ℕ) (A P : K[X]) =>
    @filter (Fin k → K) (fun x => P ∣ A + M * poly k x) (Classical.decPred _) univ
  have hsub : s ⊆ t.biUnion (fun P => T k A P ×ˢ T l B P) := by
    intro z hz
    refine mem_biUnion.mpr ⟨D z, mem_image_of_mem D hz, mem_product.mpr ?_⟩
    exact ⟨mem_filter.mpr ⟨mem_univ _, (hD z).2.2.1⟩,
      mem_filter.mpr ⟨mem_univ _, (hD z).2.2.2.1⟩⟩
  have hc : s.card ≤ q ^ (d + ((k - d) + (l - d))) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    rw [pow_add, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ht)
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum ?_
    intro P hP
    obtain ⟨hp, hpd, hcp⟩ := hili P hP
    rw [card_product]
    exact Nat.mul_le_mul (Rank.congr_count k d P hp hpd A M hcp)
      (Rank.congr_count l d P hp hpd B M hcp)
  obtain ⟨z, hz⟩ := hs
  have hzd : (D z).natDegree = d := (mem_filter.mp hz).2
  obtain ⟨hk, hl⟩ := (hD z).2.2.2.2
  let a := d + ((k - d) + (l - d))
  have hnum : 3 * a + 2 * d ≤ 3 * (k + l) := by unfold a; omega
  have hre : 3 * (a : ℝ) + 2 * (d : ℝ) ≤ 3 * ((k + l : ℕ) : ℝ) := by exact_mod_cast hnum
  have hcr : (s.card : ℝ) ≤ (q : ℝ) ^ a := by exact_mod_cast hc
  refine (div_le_div_of_nonneg_right hcr (by positivity : 0 ≤ (q : ℝ) ^ (k + l))).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hq0]
  exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)

end EQ.Seven
end

noncomputable section
namespace EQ.Seven
open Polynomial
variable {K : Type} [Field K] [DecidableEq K]

lemma base_change (A₀ B₀ S : K[X]) (hs : S ≠ 0) :
    ∃ T A B M : K[X], T ≠ 0 ∧ T.natDegree ≤ S.natDegree ∧ S = T * M ∧
      A₀ = T * A ∧ B₀ = T * B ∧
      ∀ x y : K[X], IsCoprime (GCDMonoid.gcd (A + M * x) (B + M * y)) M := by
  let T := GCDMonoid.gcd (GCDMonoid.gcd A₀ B₀) S
  have hts : T ∣ S := gcd_dvd_right _ _
  have ht : T ≠ 0 := ne_zero_of_dvd_ne_zero hs hts
  have htu : T ∣ GCDMonoid.gcd A₀ B₀ := gcd_dvd_left _ _
  obtain ⟨A, hA⟩ := htu.trans (gcd_dvd_left _ _)
  obtain ⟨B, hB⟩ := htu.trans (gcd_dvd_right _ _)
  obtain ⟨M, hM⟩ := hts
  refine ⟨T, A, B, M, ht, natDegree_le_of_dvd ⟨M, hM⟩ hs, hM, hA, hB, ?_⟩
  intro x y
  have hm : M ≠ 0 := fun h => hs (by rw [hM, h, mul_zero])
  apply isCoprime_of_dvd _ _ (by simp [hm])
  intro D hdu _ hdg hdm
  have hda : D ∣ A := by
    have h := dvd_sub (hdg.trans (gcd_dvd_left _ _)) (dvd_mul_of_dvd_left hdm x)
    simpa only [add_sub_cancel_right] using h
  have hdb : D ∣ B := by
    have h := dvd_sub (hdg.trans (gcd_dvd_right _ _)) (dvd_mul_of_dvd_left hdm y)
    simpa only [add_sub_cancel_right] using h
  have htd : T * D ∣ T :=
    dvd_gcd (dvd_gcd (hA.symm ▸ mul_dvd_mul_left T hda)
      (hB.symm ▸ mul_dvd_mul_left T hdb)) (hM.symm ▸ mul_dvd_mul_left T hdm)
  apply hdu
  apply isUnit_of_dvd_one
  exact (mul_dvd_mul_iff_left ht).mp (by rwa [mul_one])

omit [DecidableEq K] in
lemma degree_eq (k l : ℕ) (S V : K[X]) (hk : 3 * S.natDegree + 3 * max k l ≤ V.natDegree)
    (z : (Fin k → K) × (Fin l → K)) :
    (V + S ^ 3 * (poly k z.1 ^ 3 - X * poly l z.2 ^ 3)).natDegree = V.natDegree := by
  have ha : (V + S ^ 3 * poly k z.1 ^ 3).natDegree = V.natDegree := by
    by_cases h : poly k z.1 = 0
    · simp [h]
    have hx : (poly k z.1).natDegree < k :=
      (natDegree_lt_iff_degree_lt h).mpr (poly_deg k z.1)
    refine natDegree_add_eq_left_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_pow, natDegree_pow]
    omega
  rw [mul_sub, ← add_sub_assoc]
  by_cases h : poly l z.2 = 0
  · simpa only [h, zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero] using ha
  have hy : (poly l z.2).natDegree < l :=
    (natDegree_lt_iff_degree_lt h).mpr (poly_deg l z.2)
  refine (natDegree_sub_eq_left_of_natDegree_lt ?_).trans ha
  refine natDegree_mul_le.trans_lt ?_
  refine (Nat.add_le_add_left natDegree_mul_le _).trans_lt ?_
  rw [natDegree_pow, natDegree_X, natDegree_pow, ha]
  omega

lemma reduce_div (S V₀ T W U : K[X]) (hT : T ≠ 0) (hS : S ≠ 0) (hTS : T ∣ S)
    (hc : T ^ 3 ∣ V₀) (ht : V₀ + S ^ 3 * U = T ^ 3 * W) :
    (V₀ + S ^ 3 * U) / GCDMonoid.gcd V₀ (S ^ 3) ∣ W := by
  let g := GCDMonoid.gcd V₀ (S ^ 3)
  have hg : g ∣ S ^ 3 := gcd_dvd_right _ _
  have hg0 := ne_zero_of_dvd_ne_zero (pow_ne_zero 3 hS) hg
  have htg : T ^ 3 ∣ g := dvd_gcd hc (pow_dvd_pow_of_dvd hTS _)
  have hgv : g ∣ V₀ + S ^ 3 * U := dvd_add (gcd_dvd_left _ _) (dvd_mul_of_dvd_left hg _)
  apply (mul_dvd_mul_iff_left (pow_ne_zero 3 hT)).mp
  rw [← ht]
  exact (mul_dvd_mul_right htg _).trans (dvd_of_eq (EuclideanDomain.mul_div_cancel' hg0 hgv))

end EQ.Seven
end

noncomputable section
namespace EQ.Seven
open Polynomial

lemma numeric {n r gap s d k l : ℕ} (hn : 10 ^ 45 * (gap + 1) ≤ n)
    (hs : 10 ^ 48 * s ≤ 2 * n)
    (hk : (2 * (n + r)) / 3 ≤ k + l + 2 * s + gap)
    (hkl : k ≤ l + gap) (hlk : l ≤ k + gap) (hd : 3 * d ≤ n + r - 1 + 3 * s) :
    5 * d ≤ 6 * k ∧ 5 * d ≤ 6 * l ∧ (n / 10 ^ 42 < 4 * (s + d) → n / 10 ^ 42 ≤ 5 * d) := by
  have ha : 1000 * (gap + 1) ≤ n / 10 ^ 42 := by omega
  have hb : 100 * s ≤ n / 10 ^ 42 := by omega
  have hc : n / 10 ^ 42 ≤ n := Nat.div_le_self _ _
  omega

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

lemma bounds (g3 : G3 K) (V₀ S T A B U : K[X]) (hT : T ≠ 0) (hTS : T ∣ S)
    (hS : S ≠ 0) (hc : T ^ 3 ∣ V₀)
    (ht : V₀ + S ^ 3 * U = T ^ 3 * (A ^ 3 - X * B ^ 3)) (hv : V₀ + S ^ 3 * U ≠ 0) :
    let D := GCDMonoid.gcd A B
    let V := V₀ + S ^ 3 * U
    D.Monic ∧ 3 * D.natDegree ≤ V.natDegree ∧
      heavy V ≤ 4 * (S.natDegree + D.natDegree) ∧
      moment (V / GCDMonoid.gcd V₀ (S ^ 3)) ≤ 4 * (D.natDegree : ℝ) := by
  let D := GCDMonoid.gcd A B
  let W := A ^ 3 - X * B ^ 3
  let V := V₀ + S ^ 3 * U
  have hwv : W ∣ V := ⟨T ^ 3, ht.trans (mul_comm _ _)⟩
  have hw : W ≠ 0 := ne_zero_of_dvd_ne_zero hv hwv
  have hd : D ^ 3 ∣ V := (g3 A B hw).1.trans hwv
  have hd0 : D ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 3 ≠ 0), zero_dvd_iff] at hd
    exact hv hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [D, normalize_gcd] using monic_normalize hd0
  · simpa only [natDegree_pow] using natDegree_le_of_dvd hd hv
  · have he : V = (T * A) ^ 3 - X * (T * B) ^ 3 := ht.trans (by ring)
    have hne : (T * A) ^ 3 - X * (T * B) ^ 3 ≠ 0 := he ▸ show V ≠ 0 from hv
    refine (heavy_le g3 (T * A) (T * B) V hne (dvd_of_eq he)).trans ?_
    apply Nat.mul_le_mul_left
    rw [gcd_mul_left]
    refine natDegree_mul_le.trans (Nat.add_le_add_right ?_ _)
    rw [natDegree_normalize]
    exact natDegree_le_of_dvd hTS hS
  · have hdiv := reduce_div S V₀ T W U hT hS hTS hc ht
    refine (moment_le (ne_zero_of_dvd_ne_zero hw hdiv)).trans ?_
    exact_mod_cast heavy_le g3 A B _ hw hdiv

end EQ.Seven
end

noncomputable section
namespace EQ
open Polynomial Seven

theorem g7 (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3] (g3 : G3 K) :
    G7 K := by
  classical
  have hq : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨Ctail, Cmom, ht, hm, havg⟩ := avg _ hq
  refine ⟨Ctail, Cmom, ht, hm, fun gap => ⟨10 ^ 45 * (gap + 1), ?_⟩⟩
  intro C n r k l S V₀ _ hn _ _ hS _ hs hk hkl hlk hv₀ hdeg hv₁ hmax
  obtain ⟨A₀, B₀, he₀⟩ := Rank.represent_any V₀ hv₁
  obtain ⟨T, A, B, M, hT, _, hM, hA, hB, hcop⟩ := base_change A₀ B₀ S hS.ne_zero
  have hc : V₀ = T ^ 3 * (A ^ 3 - X * B ^ 3) := by rw [he₀, hA, hB]; ring
  have htS : T ∣ S := ⟨M, hM⟩
  let Ω := (Fin k → K) × (Fin l → K)
  let X₁ : Ω → K[X] := fun z => A + M * poly k z.1
  let X₂ : Ω → K[X] := fun z => B + M * poly l z.2
  let U : Ω → K[X] := fun z => poly k z.1 ^ 3 - X * poly l z.2 ^ 3
  let V : Ω → K[X] := fun z => V₀ + S ^ 3 * U z
  let D : Ω → K[X] := fun z => GCDMonoid.gcd (X₁ z) (X₂ z)
  let mot : Ω → ℝ := fun z => moment (V z / GCDMonoid.gcd V₀ (S ^ 3))
  have hpos : 0 < V₀.natDegree := by
    have hn' : 100 * (gap + 1) ≤ n := by omega
    omega
  have hpt : ∀ z, (D z).Monic ∧ 5 * (D z).natDegree ≤ 6 * k ∧ 5 * (D z).natDegree ≤ 6 * l ∧
      (n / 10 ^ 42 < heavy (V z) → n / 10 ^ 42 ≤ 5 * (D z).natDegree) ∧
      mot z ≤ 4 * ((D z).natDegree : ℝ) := by
    intro z
    have hV : (V z).natDegree = V₀.natDegree := degree_eq k l S V₀ hmax z
    have hv : V z ≠ 0 := by
      intro he
      rw [he, natDegree_zero] at hV
      exact hpos.ne hV
    have he : V₀ + S ^ 3 * U z = T ^ 3 * (X₁ z ^ 3 - X * X₂ z ^ 3) := by
      unfold X₁ X₂ U
      rw [hc, hM, add_pow_char, add_pow_char]
      ring
    obtain ⟨hmn, hdd, hh, hmo⟩ := bounds g3 V₀ S T (X₁ z) (X₂ z) (U z) hT htS hS.ne_zero
      ⟨_, hc⟩ he hv
    obtain ⟨h₁, h₂, h₃⟩ := numeric hn hs hk hkl hlk (hdd.trans (hV.le.trans hdeg))
    exact ⟨hmn, h₁, h₂, fun h => h₃ (h.trans_le hh), hmo⟩
  refine havg (n / 10 ^ 42) ((Fintype.card K : ℝ) ^ (k + l)) (by positivity)
    (fun z => (D z).natDegree) mot (fun z => n / 10 ^ 42 < heavy (V z))
    (fun z => (hpt z).2.2.2.1) (fun z => (hpt z).2.2.2.2) ?_
  apply fibers A B M D
  intro z
  exact ⟨(hpt z).1, hcop _ _, gcd_dvd_left _ _, gcd_dvd_right _ _,
    (hpt z).2.1, (hpt z).2.2.1⟩

end EQ
end
end

section
-- Cut at floor(log_q(n+1)). All primes above the cut divide D,
-- and their total degree is at most n, so their weighted mass is at most one.
noncomputable section
namespace EQ.Bound
open Polynomial Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma star_info (K : Type) [Field K] [Fintype K] [DecidableEq K] (C : ℕ) :
    QstarOf K C ≠ 0 ∧ ∀ p : K[X], Irreducible p → p ∣ QstarOf K C → p.natDegree ≤ C := by
  let f := fun (d : ℕ) => ∏ c : Fin d → K, (monicPoly d c) ^ 3
  have h : QstarOf K C ∣ ∏ d ∈ range (C + 1), f d := by
    apply Finset.lcm_dvd_iff.mpr
    intro d hd
    apply Finset.lcm_dvd_iff.mpr
    intro c hc
    exact (dvd_prod_of_mem (fun c : Fin d → K => monicPoly d c ^ 3) hc).trans
      (dvd_prod_of_mem f hd)
  have hm : ∀ (d : ℕ) (c : Fin d → K), (monicPoly d c).Monic ∧
      (monicPoly d c).natDegree = d := fun _ c => monic_pair.mp ⟨c, rfl⟩
  constructor
  · apply ne_zero_of_dvd_ne_zero _ h
    apply prod_ne_zero_iff.mpr
    intro d _
    exact prod_ne_zero_iff.mpr (fun c _ => pow_ne_zero 3 (hm d c).1.ne_zero)
  · intro p hp hd
    obtain ⟨d, hd', hdp⟩ := (hp.prime.dvd_finsetProd_iff f).mp (hd.trans h)
    obtain ⟨c, _, hc⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdp
    have ho := natDegree_le_of_dvd (hp.prime.dvd_of_dvd_pow hc) (hm d c).1.ne_zero
    rw [(hm d c).2] at ho
    exact ho.trans (Nat.le_of_lt_succ (mem_range.mp hd'))

lemma star_sums (n C b : ℕ) (D : K[X]) (hn : 2 ≤ n) (hd : D ≠ 0)
    (hdeg : D.natDegree ≤ n) (hcb : C ≤ b) (hb : n ≤ Fintype.card K ^ (b + 1)) :
    let Q := D * QstarOf K C
    (∑ p ∈ primesDiv Q, xw K p.natDegree) ≤ 2 + Real.log ((b : ℝ) + 1) ∧
    (∑ p ∈ primesDiv Q, (p.natDegree : ℝ) * xw K p.natDegree) ≤ (b : ℝ) + 1 := by
  let Q := D * QstarOf K C
  have hQ : Q ≠ 0 := mul_ne_zero hd (star_info K C).1
  let lo := (primesDiv Q).filter (fun p => p.natDegree ≤ b)
  let hi := (primesDiv Q).filter (fun p => ¬ p.natDegree ≤ b)
  have hlo := first_pair (prime_sub (prime_set hQ) (show lo ⊆ primesDiv Q from filter_subset _ _))
    b (fun p hp => (mem_filter.mp hp).2)
  have hiD : ∀ p ∈ hi, p.Monic ∧ Irreducible p ∧ p ∣ D := by
    intro p hp
    obtain ⟨hp', hbp⟩ := mem_filter.mp hp
    obtain ⟨hm, hi', hdiv⟩ := (mem_primesDiv hQ).mp hp'
    refine ⟨hm, hi', ?_⟩
    exact (hi'.prime.dvd_or_dvd hdiv).resolve_right fun h =>
      hbp (((star_info K C).2 p hi' h).trans hcb)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have sw : (∑ p ∈ hi, (p.natDegree : ℝ) * xw K p.natDegree) ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ hi, (p.natDegree : ℝ) * (n : ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        have hp' : ¬ p.natDegree ≤ b := (mem_filter.mp hp).2
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [xw, zpow_neg, zpow_natCast]
        apply inv_anti₀ hn0
        exact_mod_cast hb.trans (Nat.pow_le_pow_right Fintype.card_pos (by omega : b+1 ≤ p.natDegree))
      _ ≤ _ := by
        rw [← sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv, div_le_one hn0]
        exact_mod_cast (sum_divisors hi D hd hiD).trans hdeg
  have su : (∑ p ∈ hi, xw K p.natDegree) ≤ 1 := by
    refine le_trans (sum_le_sum ?_) sw
    intro p hp
    have hp' : ¬ p.natDegree ≤ b := (mem_filter.mp hp).2
    apply le_mul_of_one_le_left (xw_pos K _).le
    exact_mod_cast (by omega : 1 ≤ p.natDegree)
  constructor
  · rw [← sum_filter_add_sum_filter_not (primesDiv Q) (fun p => p.natDegree ≤ b)]
    exact (add_le_add hlo.1 su).trans (by linarith)
  · rw [← sum_filter_add_sum_filter_not (primesDiv Q) (fun p => p.natDegree ≤ b)]
    exact add_le_add hlo.2 sw

end EQ.Bound
end

noncomputable section
namespace EQ.Bound
open Polynomial Finset

lemma log_cut (n q : ℕ) (hn : 2 ≤ n) (hq : 3 ≤ q) :
    (Nat.log q (n + 1) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn₀ : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn₁
  have hq₁ : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by linarith
  have hb : 1 ≤ Real.log (q : ℝ) := (Real.le_log_iff_exp_le hq₀).mpr
    (Real.exp_one_lt_three.le.trans hq₁)
  let b := Nat.log q (n + 1)
  have hw : (q : ℝ) ^ b ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.pow_log_le_self q (by omega : n + 1 ≠ 0)
  calc
    (b : ℝ) ≤ (b : ℝ) * Real.log (q : ℝ) := le_mul_of_one_le_right (by positivity) hb
    _ = Real.log ((q : ℝ) ^ b) := (Real.log_pow _ _).symm
    _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by positivity) (by linarith)
    _ ≤ _ := by
      rw [Real.log_mul (by norm_num) hn₀.ne']
      linarith [Real.log_two_lt_d9]

lemma eu_exp (b L s t : ℝ) (hb : 0 ≤ b) (hL : 1 ≤ L) (hbl : b ≤ L)
    (hs : s ≤ 2 + Real.log (b + 1)) (ht : t ≤ b + 1) :
    (t + 9/4) * Real.exp (2*s + 5/2) ≤ (20 * Real.exp 7) * L ^ 3 := by
  have hp : 0 < b + 1 := by positivity
  have hl : 0 < L := by linarith
  have he : Real.exp (2*s + 5/2) ≤ Real.exp 7 * (b+1)^2 := by
    calc
      _ ≤ Real.exp (7 + (2 : ℕ) * Real.log (b + 1)) :=
        Real.exp_le_exp.mpr (by push_cast; linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hp]
  calc
    _ ≤ (5 * L) * (Real.exp 7 * (b+1)^2) :=
      mul_le_mul (by linarith) he (Real.exp_pos _).le (by positivity)
    _ ≤ (5 * L) * (Real.exp 7 * (2 * L)^2) := by gcongr; linarith
    _ = _ := by ring

theorem g2 (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
    (hu : ∀ Q : K[X], Q ≠ 0 →
      (∑' j : ℕ, (j:ℝ)*|h_Q Q j|) ≤
      ((∑ p ∈ primesDiv Q, (p.natDegree:ℝ) * xw K p.natDegree) + 9/4) *
        Real.exp (2*(∑ p ∈ primesDiv Q, xw K p.natDegree) + 5/2)) : G2 K := by
  refine ⟨20 * Real.exp 7, by positivity, ?_⟩
  intro n C D hn hD hdeg hc
  let b := Nat.log (Fintype.card K) (n + 1)
  have hq : 1 < Fintype.card K := lt_of_lt_of_le (by decide : 1 < 3) (card_three K)
  have hcb : C ≤ b := Nat.le_log_of_pow_le hq (by exact_mod_cast hc)
  have hb : n ≤ Fintype.card K ^ (b + 1) :=
    le_trans (Nat.le_succ n) (Nat.lt_pow_succ_log_self hq (n + 1)).le
  obtain ⟨hs, ht⟩ := star_sums n C b D hn hD.ne_zero hdeg hcb hb
  have hbl : (b : ℝ) ≤ 1 + Real.log (n : ℝ) := log_cut n _ hn (card_three K)
  have hl : 1 ≤ 1 + Real.log (n : ℝ) := le_add_of_nonneg_right
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  constructor
  · exact (hu _ (mul_ne_zero hD.ne_zero (star_info K C).1)).trans
      (eu_exp _ _ _ _ (Nat.cast_nonneg b) hl hbl hs ht)
  · apply ht.trans
    have he : 1 ≤ Real.exp 7 := Real.one_le_exp_iff.mpr (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ 1 + Real.log (n : ℝ) by linarith)]

end EQ.Bound
end
end

section
noncomputable section
namespace EQ.Conv
open Polynomial Finset

def geom (w : ℕ) : ℝ[X] := ∑ i ∈ range (w + 1), X ^ i

lemma geom_coeff (w d : ℕ) (hd : d ≤ w) : (geom w).coeff d = 1 := by
  unfold geom
  change lcoeff ℝ d _ = _
  rw [map_sum]
  simp [lcoeff_apply, coeff_X_pow, hd]

lemma sums (f : ℕ → ℝ) (w : ℕ) :
    ∑ d ∈ range (w + 1), ∑ j ∈ range (d + 1), f j =
      ∑ j ∈ range (w + 1), ((w - j + 1 : ℕ) : ℝ) * f j := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ _ (w + 1), ih, sum_range_succ f,
      sum_range_succ (fun j => (((w + 1) - j + 1 : ℕ) : ℝ) * f j)]
    rw [← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl ?_
      intro j hj
      have hj' := mem_range.mp hj
      rw [show w + 1 - j + 1 = w - j + 1 + 1 by omega]
      push_cast
      ring
    · simp

theorem finish {K : Type} [Field K] [Fintype K] [DecidableEq K] (Q : K[X]) (w : ℕ) :
    (∑ d ∈ range (w + 1), (H_poly Q w * geom w).coeff d) =
      ∑ j ∈ range (w + 1), ((w - j + 1 : ℕ) : ℝ) * h_Q Q j := by
  rw [← sums (h_Q Q) w]
  refine sum_congr rfl ?_
  intro d hd
  have hd' := mem_range.mp hd
  rw [geom, mul_sum]
  change lcoeff ℝ d _ = _
  rw [map_sum]
  simp only [lcoeff_apply]
  rw [← sum_range_reflect (h_Q Q) (d + 1)]
  symm
  refine sum_subset_zero_on_sdiff (range_mono (by omega : d + 1 ≤ w + 1)) ?_ ?_
  · intro i hi
    have hn := (mem_sdiff.mp hi).2
    rw [mem_range] at hn
    rw [coeff_mul_X_pow', ite_eq_right (by omega : ¬ i ≤ d)]
  · intro i hi
    have him := mem_range.mp hi
    rw [coeff_mul_X_pow', ite_eq_left (by omega : i ≤ d), stable _ _ _ (by omega)]
    simp

end EQ.Conv
end
end

section

-- Finite Euler identity. Compare coefficients by splitting a monic polynomial
-- according to divisibility by one prime at a time, not by taking infinite products.
open Polynomial Finset
open scoped Classical
namespace EQ.Conv
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def mass (D : K[X] → Prop) (W : K[X] → ℝ) (d : ℕ) :=
  ∑ f ∈ (monics K d).filter D, W f

lemma in_monic {d : ℕ} {f : K[X]} :
    f ∈ monics K d ↔ f.Monic ∧ f.natDegree = d := by
  simp only [monics, mem_image, mem_univ, true_and, monic_pair]

lemma split_mass {p : K[X]} (hp : p.Monic)
    (A B D : K[X] → Prop) (W : K[X] → ℝ) (u : ℝ)
    (hA : ∀ f : K[X], f.Monic → (A f ↔ B f ∧ ¬ p ∣ f))
    (hD : ∀ f : K[X], f.Monic → (B (p*f) ↔ D f))
    (hw : ∀ f : K[X], f.Monic → D f → W (p*f) = u*W f)
    (d : ℕ) :
    mass B W d = mass A W d +
      (if p.natDegree ≤ d then u * mass D W (d-p.natDegree) else 0) := by
  let T := (monics K d).filter B
  have he : (monics K d).filter A = T.filter (fun f => ¬ p ∣ f) := by
    ext f
    simp only [T, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, ((hA f (in_monic.mp h.1).1).mp h.2).1⟩,
      ((hA f (in_monic.mp h.1).1).mp h.2).2⟩,
      fun h => ⟨h.1.1, (hA f (in_monic.mp h.1.1).1).mpr ⟨h.1.2,h.2⟩⟩⟩
  unfold mass
  rw [he, add_comm, ← sum_filter_add_sum_filter_not T (fun f => p ∣ f)]
  congr 1
  split
  next h =>
    rw [mul_sum]
    symm
    refine sum_bij (fun f _ => p*f) ?_ ?_ ?_ ?_
    · intro f hf
      obtain ⟨hf,hdf⟩ := mem_filter.mp hf
      obtain ⟨hm,hd⟩ := in_monic.mp hf
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨in_monic.mpr
        ⟨hp.mul hm, by rw [hp.natDegree_mul hm, hd, Nat.add_sub_of_le h]⟩,
        (hD f hm).mpr hdf⟩, dvd_mul_right _ _⟩
    · exact fun _ _ _ _ hxy => mul_left_cancel₀ hp.ne_zero hxy
    · intro g hg
      obtain ⟨hg, f, rfl⟩ := mem_filter.mp hg
      obtain ⟨hg,hb⟩ := mem_filter.mp hg
      obtain ⟨hm,hd⟩ := in_monic.mp hg
      have hf := hp.of_mul_monic_left hm
      rw [hp.natDegree_mul hf] at hd
      exact ⟨f, mem_filter.mpr ⟨in_monic.mpr ⟨hf,by omega⟩, (hD f hf).mp hb⟩, rfl⟩
    · intro f hf
      obtain ⟨hf,hdf⟩ := mem_filter.mp hf
      exact (hw f (in_monic.mp hf).1 hdf).symm
  next h =>
    apply sum_eq_zero
    intro f hf
    obtain ⟨hf,hd⟩ := mem_filter.mp hf
    obtain ⟨hm,he⟩ := in_monic.mp (mem_filter.mp hf).1
    exact (h ((natDegree_le_of_dvd hd hm.ne_zero).trans_eq he)).elim

def z (f : K[X]) : ℝ := (Fintype.card K : ℝ) ^ (-(f.natDegree : ℤ))

def wt (f : K[X]) := L_Q f * z f

def avoid (S : Finset K[X]) (f : K[X]) : Prop := ∀ p ∈ S, ¬ p ∣ f
def eligible (S : Finset K[X]) (f : K[X]) : Prop := Squarefree f ∧ primesDiv f ⊆ S

def down (S : Finset K[X]) : ℝ[X] := ∏ p ∈ S, (1 - C (z p) * X ^ p.natDegree)
def up (S : Finset K[X]) : ℝ[X] := ∏ p ∈ S, (1 + C ((1-z p)⁻¹ * z p) * X ^ p.natDegree)
omit [DecidableEq K] in
lemma z_mul {f g : K[X]} (hf : f.Monic) (hg : g.Monic) : z (f*g) = z f * z g := by
  unfold z
  rw [hf.natDegree_mul hg, Nat.cast_add, neg_add, zpow_add₀ (by positivity)]

omit [DecidableEq K] in
lemma z_div (f : K[X]) : z f = 1 / (Fintype.card K:ℝ)^f.natDegree := by
  simp [z, zpow_neg]

lemma mass_one (A : K[X] → Prop) (W : K[X] → ℝ) (h : ∀ f : K[X], f.Monic → (A f ↔ f = 1))
    (hw : W 1 = 1) (d : ℕ) : mass A W d = (1 : ℝ[X]).coeff d := by
  have h1 : (monics K d).filter A = (monics K d).filter (fun f => f = 1) := by
    ext f
    simp only [mem_filter]
    exact and_congr_right (fun hf => h f (in_monic.mp hf).1)
  unfold mass
  rw [h1, sum_filter, sum_ite_eq', hw, coeff_one]
  simp [in_monic, eq_comm]

lemma mass_univ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    mass (avoid (∅ : Finset K[X])) z d = 1 := by
  have hc : (monics K d).card = Fintype.card K ^ d := by
    rw [monics, card_image_of_injective _ (monicPoly_injective d), card_univ,
      Fintype.card_fun, Fintype.card_fin]
  have he : (monics K d).filter (avoid ∅) = monics K d := by
    ext f
    simp [avoid]
  unfold mass
  rw [he]
  calc
    _ = ∑ _ ∈ monics K d, (1 / (Fintype.card K:ℝ)^d) := by
      refine sum_congr rfl fun f hf => ?_
      rw [z_div, (in_monic.mp hf).2]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, hc, Nat.cast_pow]
      field_simp

lemma pd_mul {p f : K[X]} (hp : p.Monic) (hi : Irreducible p) (hf : f.Monic) :
    primesDiv (p*f) = insert p (primesDiv f) := by
  ext r
  rw [mem_primesDiv (hp.mul hf).ne_zero, mem_insert, mem_primesDiv hf.ne_zero]
  constructor
  · rintro ⟨hr,hi',hd⟩
    rcases hi'.prime.dvd_mul.mp hd with h|h
    · exact Or.inl (eq_of_monic_of_associated hr hp (hi'.associated_of_dvd hi h))
    · exact Or.inr ⟨hr,hi',h⟩
  · rintro (rfl|⟨hr,hi',hd⟩)
    · exact ⟨hp,hi,dvd_mul_right _ _⟩
    · exact ⟨hr,hi',dvd_mul_of_dvd_right hd _⟩

lemma avoid_mass {p : K[X]} {S : Finset K[X]}
    (hS : ∀ r ∈ S, r.Monic ∧ Irreducible r)
    (hp : p.Monic) (hi : Irreducible p) (hs : p ∉ S) (d : ℕ) :
    mass (avoid S) z d = mass (avoid (insert p S)) z d +
      (if p.natDegree ≤ d then z p * mass (avoid S) z (d-p.natDegree) else 0) := by
  apply split_mass hp
  · intro f _
    simp only [avoid, forall_mem_insert, and_comm]
  · intro f _
    constructor
    · intro h r hr hd
      exact h r (by exact hr) (dvd_mul_of_dvd_right hd _)
    · intro h r hr hd
      obtain ⟨hrm,hri⟩ := hS r hr
      rcases hri.prime.dvd_mul.mp hd with h1|h2
      · exact hs ((eq_of_monic_of_associated hrm hp (hri.associated_of_dvd hi h1)) ▸ hr)
      · exact h r hr h2
  · exact fun _ hf _ => z_mul hp hf

lemma avoid_coeff (w : ℕ) (S : Finset K[X])
    (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p) (d : ℕ) (hd : d ≤ w) :
    (down S * geom w).coeff d = mass (avoid S) z d := by
  induction S using Finset.induction_on generalizing d with
  | empty => rw [down, prod_empty, one_mul, geom_coeff w d hd, mass_univ]
  | @insert p S hs ih =>
    obtain ⟨hp,hi⟩ := hS p (mem_insert_self _ _)
    have hS' : ∀ r ∈ S, r.Monic ∧ Irreducible r :=
      fun r hr => hS r (mem_insert_of_mem hr)
    have he : down (insert p S) = (1 - C (z p) * X ^ p.natDegree) * down S := prod_insert hs
    rw [he, mul_assoc, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_pow_mul',
      ih hS' d hd, avoid_mass hS' hp hi hs]
    split
    · rw [ih hS' _ (by omega), add_sub_cancel_right]
    · ring

lemma pd_one (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    primesDiv (1 : K[X]) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨_,hi,hd⟩ := (mem_primesDiv one_ne_zero).mp hp
  exact hi.not_isUnit (isUnit_of_dvd_one hd)

lemma eligible_empty (f : K[X]) (hf : f.Monic) : eligible ∅ f ↔ f = 1 := by
  constructor
  · intro h
    apply hf.eq_one_of_isUnit
    by_contra hn
    obtain ⟨p,hp,hi,hd⟩ := exists_monic_irreducible_factor f hn
    exact notMem_empty _ (h.2 ((mem_primesDiv hf.ne_zero).mpr ⟨hp,hi,hd⟩))
  · rintro rfl
    exact ⟨squarefree_one,by rw [pd_one]⟩

lemma eligible_insert {p : K[X]} {S : Finset K[X]} (hp : p.Monic)
    (hi : Irreducible p) (hs : p ∉ S) (f : K[X]) (hf : f.Monic) :
    eligible S f ↔ eligible (insert p S) f ∧ ¬ p ∣ f := by
  constructor
  · rintro ⟨hsq,hd⟩
    exact ⟨⟨hsq,hd.trans (subset_insert p S)⟩,
      fun h => hs (hd ((mem_primesDiv hf.ne_zero).mpr ⟨hp,hi,h⟩))⟩
  · rintro ⟨⟨hsq,hd⟩,hn⟩
    refine ⟨hsq,fun r hr => ?_⟩
    rcases mem_insert.mp (hd hr) with rfl|h
    · exact (hn ((mem_primesDiv hf.ne_zero).mp hr).2.2).elim
    · exact h

lemma eligible_mass {p : K[X]} {S : Finset K[X]}
    (hp : p.Monic) (hi : Irreducible p) (hs : p ∉ S) (d : ℕ) :
    mass (eligible (insert p S)) wt d = mass (eligible S) wt d +
      (if p.natDegree ≤ d then (1-z p)⁻¹ * z p * mass (eligible S) wt (d-p.natDegree) else 0) := by
  refine split_mass hp _ _ _ _ _ (eligible_insert hp hi hs) ?_ ?_ d
  · intro f hf
    rw [eligible_insert hp hi hs f hf]
    unfold eligible
    rw [squarefree_mul_iff, pd_mul hp hi hf, insert_subset_iff, and_iff_right (mem_insert_self _ _)]
    constructor
    · rintro ⟨⟨hr,_,hq⟩,hd⟩
      exact ⟨⟨hq,hd⟩, hi.coprime_iff_not_dvd.mp hr.isCoprime⟩
    · rintro ⟨⟨hq,hd⟩,hn⟩
      exact ⟨⟨(hi.coprime_iff_not_dvd.mpr hn).isRelPrime,hi.squarefree,hq⟩,hd⟩
  · intro f hf hsf
    have hn : p ∉ primesDiv f := fun h => hs (hsf.2 h)
    unfold wt L_Q
    rw [pd_mul hp hi hf, prod_insert hn, z_mul hp hf]
    unfold z
    ring

lemma eligible_coeff (S : Finset K[X]) (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p) (d : ℕ) :
    (up S).coeff d = mass (eligible S) wt d := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    rw [up, prod_empty]
    exact (mass_one _ _ eligible_empty (by simp [wt,L_Q,pd_one,z]) d).symm
  | @insert p S hs ih =>
    obtain ⟨hp,hi⟩ := hS p (mem_insert_self _ _)
    have hS' : ∀ r ∈ S, r.Monic ∧ Irreducible r :=
      fun r hr => hS r (mem_insert_of_mem hr)
    have he : up (insert p S) =
        (1 + C ((1-z p)⁻¹*z p) * X ^ p.natDegree) * up S := prod_insert hs
    rw [he, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul',
      ih hS' d, eligible_mass hp hi hs]
    split
    · rw [ih hS']
    · ring

def cand (Q : K[X]) (w : ℕ) :=
  (range (w+1)).biUnion (fun d => (irrOfDeg K d).filter (fun p => ¬ p ∣ Q))

lemma cand_mem {Q p : K[X]} {w : ℕ} :
    p ∈ cand Q w ↔ p.Monic ∧ Irreducible p ∧ p.natDegree ≤ w ∧ ¬ p ∣ Q := by
  simp only [cand, mem_biUnion, mem_range, mem_filter, mem_irrOfDeg]
  constructor
  · rintro ⟨d,hd,⟨hm,he,hi⟩,hn⟩
    exact ⟨hm,hi,by omega,hn⟩
  · rintro ⟨hm,hi,hd,hn⟩
    exact ⟨p.natDegree,by omega,⟨hm,rfl,hi⟩,hn⟩

lemma cand_valid (Q : K[X]) (w : ℕ) : ∀ p ∈ cand Q w, p.Monic ∧ Irreducible p :=
  fun _ hp => ⟨(cand_mem.mp hp).1,(cand_mem.mp hp).2.1⟩

lemma cand_coprime (Q : K[X]) (w : ℕ) {f : K[X]} (hf : f.Monic) (hd : f.natDegree ≤ w) :
    primesDiv f ⊆ cand Q w ↔ IsCoprime f Q := by
  constructor
  · intro hs
    apply IsRelPrime.isCoprime
    intro z hz hq
    by_contra hn
    obtain ⟨p,hp,hi,hm⟩ := exists_monic_irreducible_factor z hn
    exact (cand_mem.mp (hs ((mem_primesDiv hf.ne_zero).mpr
      ⟨hp,hi,hm.trans hz⟩))).2.2.2 (hm.trans hq)
  · intro hc p hp
    obtain ⟨hm,hi,hdiv⟩ := (mem_primesDiv hf.ne_zero).mp hp
    exact cand_mem.mpr ⟨hm,hi,(natDegree_le_of_dvd hdiv hf.ne_zero).trans hd,
      fun h => hi.not_isUnit (hc.isUnit_of_dvd' hdiv h)⟩

lemma all_valid {Q : K[X]} (hQ : Q ≠ 0) (w : ℕ) :
    ∀ p ∈ primesDiv Q ∪ cand Q w, p.Monic ∧ Irreducible p := by
  intro p hp
  rcases mem_union.mp hp with h|h
  · obtain ⟨hm,hi,_⟩ := (mem_primesDiv hQ).mp h
    exact ⟨hm,hi⟩
  · exact cand_valid _ _ _ h

lemma down_coeff {Q : K[X]} (hQ : Q ≠ 0) (w d : ℕ) (hd : d ≤ w) :
    (down (primesDiv Q ∪ cand Q w) * geom w).coeff d = (1:ℝ[X]).coeff d := by
  rw [avoid_coeff w _ (all_valid hQ w) d hd]
  have he : (monics K d).filter (avoid (primesDiv Q ∪ cand Q w)) =
      (monics K d).filter (eligible ∅) := by
    ext f
    simp only [mem_filter]
    apply and_congr_right
    intro hf
    obtain ⟨hm,he⟩ := in_monic.mp hf
    rw [eligible_empty _ hm]
    constructor
    · intro h
      apply hm.eq_one_of_isUnit
      by_contra hn
      obtain ⟨p,hp,hi,hdiv⟩ := exists_monic_irreducible_factor f hn
      apply h p _ hdiv
      by_cases ht : p ∣ Q
      · exact mem_union_left _ ((mem_primesDiv hQ).mpr ⟨hp,hi,ht⟩)
      · exact mem_union_right _ (cand_mem.mpr
          ⟨hp,hi,(natDegree_le_of_dvd hdiv hm.ne_zero).trans (he.le.trans hd),ht⟩)
    · rintro rfl p hp hdiv
      exact (all_valid hQ w p hp).2.not_isUnit (isUnit_of_dvd_one hdiv)
  have hm : mass (avoid (primesDiv Q ∪ cand Q w)) z d = mass (eligible (∅ : Finset K[X])) z d := by
    unfold mass
    rw [he]
  rw [hm]
  exact mass_one _ _ eligible_empty (by simp [z]) d

lemma local_factor {x : ℝ} (hx : x ≠ 1) (d : ℕ) :
    1 + C (x^2 / (1-x)) * (X^d - X^(2*d)) =
      (1 + C ((1-x)⁻¹*x) * X^d) * (1-C x * X^d) := by
  have hz : 1-x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1 : x^2 / (1-x) = (1-x)⁻¹*x - x := by field_simp; ring
  have h2 : x^2 / (1-x) = (1-x)⁻¹*x*x := by field_simp
  rw [mul_sub]
  rw [show 2*d = d*2 by omega, pow_mul]
  have h3 : C (x^2 / (1-x)) = C ((1-x)⁻¹*x) - C x := by rw [h1,map_sub]
  have h4 : C (x^2 / (1-x)) = C ((1-x)⁻¹*x) * C x := by rw [h2,map_mul _ ((1-x)⁻¹*x)]
  calc
    _ = 1 + ((C ((1-x)⁻¹*x) - C x) * X^d - (C ((1-x)⁻¹*x) * C x) * (X^d)^2) := by
      rw [← h3, ← h4]
    _ = _ := by ring

lemma factors {Q : K[X]} (hQ : Q ≠ 0) (w : ℕ) :
    H_poly Q w = C (L_Q Q) * up (cand Q w) * down (primesDiv Q ∪ cand Q w) := by
  have hdis : Disjoint (primesDiv Q) (cand Q w) := by
    apply disjoint_left.mpr
    intro p h1 h2
    exact (cand_mem.mp h2).2.2.2 ((mem_primesDiv hQ).mp h1).2.2
  let T (d : ℕ) := @Finset.filter (Polynomial K) (fun p => ¬ p ∣ Q) (Classical.decPred _) (irrOfDeg K d)
  have hT {d : ℕ} {p : K[X]} (h : p ∈ T d) : p ∈ irrOfDeg K d := by
    simp only [T, mem_filter] at h
    exact h.1
  have hpair : (↑(range (w+1)) : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro p h1 h2
    exact h (((mem_irrOfDeg.mp (hT h1)).2.1).symm.trans
      (mem_irrOfDeg.mp (hT h2)).2.1)
  have hpc : cand Q w = (range (w+1)).biUnion T := by
    ext p
    simp [cand,T]
  let q : ℝ := Fintype.card K
  have hnum : (∏ d ∈ range (w+1), ∏ _p ∈ T d,
      (1 + C ((q ^ (-(d:ℤ)))^2 / (1-q ^ (-(d:ℤ)))) * (X^d-X^(2*d)))) =
      up (cand Q w) * down (cand Q w) := by
    rw [up, down, ← prod_mul_distrib, hpc, prod_biUnion hpair]
    refine prod_congr rfl fun d _ => prod_congr rfl fun p hp => ?_
    obtain ⟨_,he,hi⟩ := mem_irrOfDeg.mp (hT hp)
    have hz : z p < 1 := by
      have hq : (1:ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
      rw [z_div]
      exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ hq hi.natDegree_pos.ne')
    rw [← he]
    exact local_factor hz.ne _
  have hden : (∏ p ∈ primesDiv Q, C ((1-z p)⁻¹) * (1 - C (z p) * X ^ p.natDegree)) =
      C (L_Q Q) * down (primesDiv Q) := by
    rw [prod_mul_distrib, ← map_prod]
    rfl
  have hu : down (primesDiv Q ∪ cand Q w) = down (primesDiv Q) * down (cand Q w) :=
    prod_union hdis
  unfold H_poly
  refine (congrArg₂ (· * ·) hden hnum).trans ?_
  rw [hu]
  ring

lemma cancel_coeff {Q : K[X]} (hQ : Q ≠ 0) (w d : ℕ) (hd : d ≤ w) :
    (H_poly Q w * geom w).coeff d = L_Q Q * mass (eligible (cand Q w)) wt d := by
  rw [factors hQ, mul_assoc, mul_assoc, coeff_C_mul]
  congr 1
  rw [← eligible_coeff _ (cand_valid Q w)]
  let N := up (cand Q w)
  let D := down (primesDiv Q ∪ cand Q w) * geom w
  change (N * D).coeff d = N.coeff d
  calc
    _ = (N * 1).coeff d := by
      rw [coeff_mul, coeff_mul]
      refine sum_congr rfl fun ij hij => ?_
      have he : ij.1 + ij.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [show D.coeff ij.2 = (1:ℝ[X]).coeff ij.2 from down_coeff hQ w ij.2 (by omega)]
    _ = _ := by rw [mul_one]

lemma numerator (Q : K[X]) (w : ℕ) :
    G_Q Q w = ∑ d ∈ range (w+1), mass (eligible (cand Q w)) wt d := by
  unfold G_Q
  apply sum_congr rfl
  intro d hd
  have hd' := mem_range.mp hd
  unfold mass
  rw [sum_filter, monics, sum_image (monicPoly_injective d).injOn]
  apply sum_congr rfl
  intro c _
  obtain ⟨hm,he⟩ := (monic_pair (p := monicPoly d c)).mp ⟨c,rfl⟩
  have hc := cand_coprime Q w hm (by omega)
  simp only [eligible,hc,wt,z_div,he,mul_one_div]
  split_ifs <;> rfl

end
end EQ.Conv

namespace EQ
open Conv

theorem convolution (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
    (Q : K[X]) (hQ : Q ≠ 0) (w : ℕ) :
    L_Q Q * G_Q Q w = ∑ j ∈ range (w+1), ((w-j+1:ℕ):ℝ) * h_Q Q j := by
  rw [numerator, mul_sum, ← finish Q w]
  refine sum_congr rfl fun d hd => (cancel_coeff hQ w d (Nat.le_of_lt_succ (mem_range.mp hd))).symm

end EQ

end

set_option maxHeartbeats 1200000 in
theorem Conjectures.TwinPrimes.FqChar3ConicEulerCancelAndPrimePowerRankV2 : ((
 ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3],
 let q : ℕ := Fintype.card K;
 let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
  fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
 let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
  fun k c => Polynomial.X ^ k + poly k c;
 let QstarOf : ℕ → Polynomial K := fun C =>
  (Finset.range (C + 1)).lcm (fun d =>
   (Finset.univ : Finset (Fin d → K)).lcm (fun c => (monicPoly d c) ^ 3));
 let irrOfDeg : ℕ → Finset (Polynomial K) := fun d =>
  (@Finset.filter (Fin d → K) (fun c => Irreducible (monicPoly d c))
   (Classical.decPred _) Finset.univ).image (monicPoly d);
 let primesDiv : Polynomial K → Finset (Polynomial K) := fun Q =>
  Finset.biUnion (Finset.range (Q.natDegree + 1)) (fun d =>
   @Finset.filter (Polynomial K) (fun p => p ∣ Q) (Classical.decPred _) (irrOfDeg d));
 let L_Q : Polynomial K → ℝ := fun Q =>
  ∏ p ∈ primesDiv Q, (1 - (q : ℝ) ^ (-(p.natDegree : ℤ)))⁻¹;
 let G_Q : Polynomial K → ℕ → ℝ := fun Q w =>
  ∑ d ∈ Finset.range (w + 1),
   ∑ c : Fin d → K,
    @ite ℝ (Squarefree (monicPoly d c) ∧ IsCoprime (monicPoly d c) Q) (Classical.propDecidable _)
     (L_Q (monicPoly d c) / (q : ℝ) ^ d) 0;
 let H_poly : Polynomial K → ℕ → Polynomial ℝ := fun Q w =>
  (∏ p ∈ primesDiv Q,
   Polynomial.C ((1 - (q : ℝ) ^ (-(p.natDegree : ℤ)))⁻¹) *
    (1 - Polynomial.C ((q : ℝ) ^ (-(p.natDegree : ℤ))) * Polynomial.X ^ p.natDegree)) *
  (∏ d ∈ Finset.range (w + 1),
   ∏ p ∈ @Finset.filter (Polynomial K) (fun p => ¬(p ∣ Q)) (Classical.decPred _) (irrOfDeg d),
    (1 + Polynomial.C (((q : ℝ) ^ (-(d : ℤ))) ^ 2 / (1 - (q : ℝ) ^ (-(d : ℤ)))) *
     (Polynomial.X ^ d - Polynomial.X ^ (2 * d))));
 let h_Q : Polynomial K → ℕ → ℝ := fun Q j => (H_poly Q j).coeff j;
 (∀ (Q : Polynomial K), Q ≠ 0 →
  Summable (fun j : ℕ => |h_Q Q j|) ∧
  Summable (fun j : ℕ => (j : ℝ) * |h_Q Q j|) ∧
  (∑' j : ℕ, h_Q Q j = 1) ∧
  (∀ w : ℕ, L_Q Q * G_Q Q w = ∑ j ∈ Finset.range (w + 1), ((w - j + 1 : ℕ) : ℝ) * h_Q Q j) ∧
  (∀ w : ℕ, |L_Q Q * G_Q Q w - ((w + 1 : ℕ) : ℝ)| ≤ ∑' j : ℕ, (j : ℝ) * |h_Q Q j|) ∧
  (∀ C : ℕ, (∀ p ∈ primesDiv Q, p.natDegree ≤ C) →
   ∑' j : ℕ, (j : ℝ) * |h_Q Q j| ≤ 100 * ((C : ℝ) + 1) ^ 2 * ((C : ℝ) + 3))) ∧
 (∃ (Ceu : ℝ), 0 < Ceu ∧
  ∀ (n C : ℕ) (D : Polynomial K), 2 ≤ n → D.Monic → D.natDegree ≤ n →
   (q : ℝ) ^ C ≤ (n : ℝ) + 1 →
   let Q : Polynomial K := D * QstarOf C;
   (∑' j : ℕ, (j : ℝ) * |h_Q Q j| ≤ Ceu * (1 + Real.log (n : ℝ)) ^ 3) ∧
   (∑ p ∈ primesDiv Q, (p.natDegree : ℝ) * (q : ℝ) ^ (-(p.natDegree : ℤ)) ≤
    Ceu * (1 + Real.log (n : ℝ)))) ∧
 (∀ (x₀ y₀ : Polynomial K),
  let g : Polynomial K := GCDMonoid.gcd x₀ y₀;
  let V : Polynomial K := x₀ ^ 3 - Polynomial.X * y₀ ^ 3;
  V ≠ 0 → g ^ 3 ∣ V ∧ Squarefree (V / g ^ 3) ∧
   ∀ qp : Polynomial K, Irreducible qp → qp ^ 2 ∣ V →
    emultiplicity qp V ≤ 4 * emultiplicity qp g) ∧
 (∀ (M t : ℕ), 1 ≤ M → ¬(3 ∣ M) →
  let N : ℕ := M - 1;
  let sLen : ℕ := (M + 2) / 3;
  let isV : Polynomial K → Prop :=
   fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
  let isA : Polynomial K → Prop :=
   fun V => isV (V - Polynomial.derivative ((Polynomial.X : Polynomial K) ^ M));
  let Axy : Finset ((Fin sLen → K) × (Fin sLen → K)) :=
   @Finset.filter ((Fin sLen → K) × (Fin sLen → K))
    (fun p => isA (poly sLen p.1 ^ 3 - (Polynomial.X : Polynomial K) * poly sLen p.2 ^ 3))
    (Classical.decPred _) Finset.univ;
  (∀ V : Polynomial K, isA V →
   ∃ p ∈ Axy, V = poly sLen p.1 ^ 3 - (Polynomial.X : Polynomial K) * poly sLen p.2 ^ 3) ∧
  (Axy.card = q ^ (M - sLen)) ∧
  (((@Finset.filter ((Fin sLen → K) × (Fin sLen → K))
    (fun p => t ≤ (GCDMonoid.gcd (poly sLen p.1) (poly sLen p.2)).natDegree)
    (Classical.decPred _) Axy).card : ℝ)
   ≤ (3 / 2 : ℝ) * (Axy.card : ℝ) * (q : ℝ) ^ (-(t : ℤ))) ∧
  ((∑ p ∈ Axy, ((GCDMonoid.gcd (poly sLen p.1) (poly sLen p.2)).natDegree : ℝ))
   ≤ (3 / 4 : ℝ) * (Axy.card : ℝ))) ∧
 (∀ (qp γ X Y : Polynomial K),
  qp.Monic → Irreducible qp → qp ∣ (γ ^ 3 - Polynomial.X) →
  emultiplicity qp (X ^ 3 - (Polynomial.X : Polynomial K) * Y ^ 3) =
   min (3 * emultiplicity qp (X - γ * Y)) (1 + 3 * emultiplicity qp Y)) ∧
 (∀ (k₁ k₂ : ℕ) (S U₀ B : Polynomial K),
  B.Monic → B ≠ 0 → IsCoprime B S →
  (∀ qp : Polynomial K, qp.Monic → Irreducible qp → qp ∣ B → qp ^ 2 ∣ B) →
  let primes : Finset (Polynomial K) := primesDiv B;
  let expOf : Polynomial K → ℕ := fun qp => (UniqueFactorizationMonoid.normalizedFactors B).count qp;
  let J_B : Polynomial K := ∏ qp ∈ primes, qp ^ ((expOf qp + 2) / 3);
  J_B.natDegree ≤ min k₁ k₂ →
  2 * J_B.natDegree ≤ B.natDegree ∧
  (∀ (X X' : Fin k₁ → K) (Y Y' : Fin k₂ → K),
   J_B ∣ (poly k₁ X' - poly k₁ X) → J_B ∣ (poly k₂ Y' - poly k₂ Y) →
   (B ∣ (U₀ + S ^ 3 * (poly k₁ X ^ 3 - Polynomial.X * poly k₂ Y ^ 3)) ↔
    B ∣ (U₀ + S ^ 3 * (poly k₁ X' ^ 3 - Polynomial.X * poly k₂ Y' ^ 3)))) ∧
  ((@Finset.filter ((Fin k₁ → K) × (Fin k₂ → K))
    (fun xy => B ∣ (U₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3)))
    (Classical.decPred _) Finset.univ).card : ℝ) / (q : ℝ) ^ (k₁ + k₂)
   ≤ (∏ qp ∈ primes, (q : ℝ) ^ (-((((expOf qp + 1) / 3 + (expOf qp + 2) / 3) * qp.natDegree : ℕ) : ℤ))) ∧
  (∏ qp ∈ primes, (q : ℝ) ^ (-((((expOf qp + 1) / 3 + (expOf qp + 2) / 3) * qp.natDegree : ℕ) : ℤ)))
   ≤ (q : ℝ) ^ (-(3 / 5 : ℝ) * (B.natDegree : ℝ))) ∧
 (∃ (Ctail Cmom : ℝ), 0 < Ctail ∧ 0 < Cmom ∧
  ∀ (K_gap : ℕ), ∃ (n₀ : ℕ), ∀ (C n r k₁ k₂ : ℕ) (S V₀ : Polynomial K),
   1 ≤ C → n₀ ≤ n →
   (r = n / 10 ^ 42 ∨ r = n / 10 ^ 42 + 1) → ¬(3 ∣ n + r) →
   S.Monic → QstarOf C ∣ S → 10 ^ 48 * S.natDegree ≤ 2 * n →
   (2 * (n + r)) / 3 ≤ k₁ + k₂ + 2 * S.natDegree + K_gap →
   k₁ ≤ k₂ + K_gap → k₂ ≤ k₁ + K_gap →
   V₀ ≠ 0 → V₀.natDegree ≤ n + r - 1 + 3 * S.natDegree →
   (∀ i : ℕ, i % 3 = 2 → V₀.coeff i = 0) →
   3 * S.natDegree + 3 * max k₁ k₂ ≤ V₀.natDegree →
   let H : ℕ := n / 10 ^ 42;
   let g₀ : Polynomial K := GCDMonoid.gcd V₀ (S ^ 3);
   let powerfulDeg : Polynomial K → ℕ := fun V =>
    ∑ qp ∈ primesDiv V,
     @ite ℕ (qp ^ 2 ∣ V) (Classical.propDecidable _)
      ((UniqueFactorizationMonoid.normalizedFactors V).count qp * qp.natDegree) 0;
   (((@Finset.filter ((Fin k₁ → K) × (Fin k₂ → K))
     (fun xy =>
      let V := V₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3);
      H < powerfulDeg V)
     (Classical.decPred _) Finset.univ).card : ℝ) / ((q : ℝ) ^ (k₁ + k₂))
    ≤ Ctail * (q : ℝ) ^ (-((H : ℝ) / 8))) ∧
   ((∑ xy : (Fin k₁ → K) × (Fin k₂ → K),
     let Vtilde := (V₀ + S ^ 3 * (poly k₁ xy.1 ^ 3 - Polynomial.X * poly k₂ xy.2 ^ 3)) / g₀;
     ∑ qp ∈ primesDiv Vtilde,
      ((((UniqueFactorizationMonoid.normalizedFactors Vtilde).count qp - 1 : ℕ) : ℝ) * (qp.natDegree : ℝ))) / ((q : ℝ) ^ (k₁ + k₂))
    ≤ Cmom)) ∧
 (∀ s : ℕ, 2 ≤ s →
  let S : Polynomial K := Polynomial.X + 1;
  let V₀ : Polynomial K := Polynomial.X ^ (3 * s);
  (@Finset.filter ((Fin (s - 1) → K) × (Fin (s - 1) → K))
   (fun xy => V₀ ∣ (V₀ + S ^ 3 * (poly (s - 1) xy.1 ^ 3 - Polynomial.X * poly (s - 1) xy.2 ^ 3)))
   (Classical.decPred _) Finset.univ).card = 1 ∧
  (q : ℝ) ^ (-(2 * (s - 1) : ℤ)) > (q : ℝ) ^ (-(2 * s : ℤ)))
)) := by
  intro K _ _ _ _ q poly mp qs irr primes L G H h
  exact ⟨EQ.Bound.g1 K (EQ.convolution K), EQ.Bound.g2 K (EQ.Bound.moment_bound (K:=K)),
    EQ.g3 K, EQ.g4 K, EQ.g5 K, EQ.g6 K, EQ.g7 K (EQ.g3 K), EQ.g8 K⟩
