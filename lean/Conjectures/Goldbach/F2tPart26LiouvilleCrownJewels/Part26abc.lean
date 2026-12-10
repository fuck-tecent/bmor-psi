import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part45Bridge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- Copyright (c) 2026 CappuChira. MIT License.
-- Adapted from Char2Chowla (Part26aLiouvilleSquareDivisors + Part26bLiouvilleTransport + Part26cLiouvilleWeightedIdentity) for the Goldbach proof bundle.

section Merged_Part26aLiouvilleSquareDivisors

namespace Char2Chowla.Part26

open Polynomial
open Char2Chowla.Part5 (muZMod2 split0 split1)
private theorem scalar_eq_one : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide

theorem monic_of_ne_zero {F : (ZMod 2)[X]} (hF : F ≠ 0) : F.Monic :=
  scalar_eq_one F.leadingCoeff (leadingCoeff_ne_zero.mpr hF)

private theorem unit_eq_one {F : (ZMod 2)[X]} (hF : IsUnit F) : F = 1 := by
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hF
  simp [scalar_eq_one c hc.ne_zero]

noncomputable def lambdaZMod2 (F : (ZMod 2)[X]) : ℤ :=
  if F = 0 then 0 else (-1) ^ (UniqueFactorizationMonoid.factors F).card

@[simp] theorem lambda_zero : lambdaZMod2 0 = 0 := by simp [lambdaZMod2]

theorem lambda_mul (F G : (ZMod 2)[X]) : lambdaZMod2 (F * G) = lambdaZMod2 F * lambdaZMod2 G := by
  by_cases hF : F = 0
  · simp [hF]
  by_cases hG : G = 0
  · simp [hG]
  have h := Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_mul hF hG)
  simp only [lambdaZMod2, mul_ne_zero hF hG, hF, hG, ite_false]
  rw [h, Multiset.card_add, pow_add]

theorem abs_lambda_of_ne_zero {F : (ZMod 2)[X]} (hF : F ≠ 0) : |lambdaZMod2 F| = 1 := by
  simp [lambdaZMod2, hF, abs_pow]

theorem abs_lambda_le_one (F : (ZMod 2)[X]) : |lambdaZMod2 F| ≤ 1 := by
  by_cases hF : F = 0
  · simp [hF]
  · rw [abs_lambda_of_ne_zero hF]

theorem lambda_mul_sq {D : (ZMod 2)[X]} (hD : D ≠ 0) (F : (ZMod 2)[X]) :
    lambdaZMod2 (D ^ 2 * F) = lambdaZMod2 F := by
  rw [lambda_mul, pow_two D, lambda_mul, ← pow_two (lambdaZMod2 D),
    ← sq_abs (lambdaZMod2 D), abs_lambda_of_ne_zero hD]
  simp

theorem lambda_eq_mu_of_squarefree {F : (ZMod 2)[X]} (hF : Squarefree F) :
    lambdaZMod2 F = muZMod2 F := by
  rw [lambdaZMod2, ite_eq_right hF.ne_zero, Char2Chowla.Part5.mu_eq_pow_factors _ hF]

noncomputable def frobeniusSquareRoot (F : (ZMod 2)[X]) : (ZMod 2)[X] :=
  EuclideanDomain.gcd (split0 F) (split1 F)

theorem frobeniusSquareRoot_ne_zero {F : (ZMod 2)[X]} (hF : F ≠ 0) :
    frobeniusSquareRoot F ≠ 0 := by
  intro h
  obtain ⟨h0, h1⟩ := EuclideanDomain.gcd_eq_zero_iff.mp h
  exact hF (by simpa [h0, h1] using Char2Chowla.Part5.frobenius_split_exists F)

theorem square_dvd_iff_dvd_frobeniusSquareRoot (D F : (ZMod 2)[X]) :
    D ^ 2 ∣ F ↔ D ∣ frobeniusSquareRoot F := by
  constructor
  · rintro ⟨Q, hQ⟩
    have h : (split0 F) ^ 2 + X * (split1 F) ^ 2 =
        (D * split0 Q) ^ 2 + X * (D * split1 Q) ^ 2 := by
      calc
        _ = F := (Char2Chowla.Part5.frobenius_split_exists F).symm
        _ = D ^ 2 * Q := hQ
        _ = D ^ 2 * ((split0 Q) ^ 2 + X * (split1 Q) ^ 2) :=
          congrArg (D ^ 2 * ·) (Char2Chowla.Part5.frobenius_split_exists Q)
        _ = _ := by ring
    obtain ⟨ha, hb⟩ := Char2Chowla.Part5.frobenius_split_unique (F := F) h
    exact EuclideanDomain.dvd_gcd ⟨_, ha⟩ ⟨_, hb⟩
  · intro h
    obtain ⟨a, ha⟩ := h.trans (EuclideanDomain.gcd_dvd_left (split0 F) (split1 F))
    obtain ⟨b, hb⟩ := h.trans (EuclideanDomain.gcd_dvd_right (split0 F) (split1 F))
    refine ⟨a ^ 2 + X * b ^ 2, ?_⟩
    calc
      F = (split0 F) ^ 2 + X * (split1 F) ^ 2 := Char2Chowla.Part5.frobenius_split_exists F
      _ = _ := by rw [ha, hb]; ring

theorem exists_frobenius_square_part {F : (ZMod 2)[X]} (hF : F ≠ 0) :
    ∃ a b : (ZMod 2)[X], split0 F = frobeniusSquareRoot F * a ∧
      split1 F = frobeniusSquareRoot F * b ∧ IsCoprime a b ∧
      F = frobeniusSquareRoot F ^ 2 * (a ^ 2 + X * b ^ 2) := by
  obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left (split0 F) (split1 F)
  obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right (split0 F) (split1 F)
  change split0 F = frobeniusSquareRoot F * a at ha
  change split1 F = frobeniusSquareRoot F * b at hb
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · let u := EuclideanDomain.gcdA (split0 F) (split1 F)
    let v := EuclideanDomain.gcdB (split0 F) (split1 F)
    refine ⟨u, v, mul_left_cancel₀ (frobeniusSquareRoot_ne_zero hF) ?_⟩
    calc
      frobeniusSquareRoot F * (u * a + v * b) = split0 F * u + split1 F * v := by
        rw [ha, hb]
        ring
      _ = frobeniusSquareRoot F := (EuclideanDomain.gcd_eq_gcd_ab _ _).symm
      _ = frobeniusSquareRoot F * 1 := (mul_one _).symm
  · calc
      F = (split0 F) ^ 2 + X * (split1 F) ^ 2 := Char2Chowla.Part5.frobenius_split_exists F
      _ = _ := by rw [ha, hb]; ring

theorem squarefree_frobenius_quotient {F : (ZMod 2)[X]} (hF : F ≠ 0) :
    Squarefree (F /ₘ frobeniusSquareRoot F ^ 2) := by
  obtain ⟨a, b, _, _, hab, hf⟩ := exists_frobenius_square_part hF
  have hquot : F /ₘ frobeniusSquareRoot F ^ 2 = a ^ 2 + X * b ^ 2 := by
    exact (congrArg (· /ₘ frobeniusSquareRoot F ^ 2) hf).trans
      (mul_divByMonic_cancel_left _ ((monic_of_ne_zero (frobeniusSquareRoot_ne_zero hF)).pow 2))
  rw [hquot]
  exact (Char2Chowla.Part4.char2_frobenius_split_squarefree_iff_isCoprime a b).mpr hab

theorem lambda_eq_mu_frobenius_quotient {F : (ZMod 2)[X]} (hF : F ≠ 0) :
    lambdaZMod2 F = muZMod2 (F /ₘ frobeniusSquareRoot F ^ 2) := by
  obtain ⟨a, b, _, _, hab, hf⟩ := exists_frobenius_square_part hF
  have hquot : F /ₘ frobeniusSquareRoot F ^ 2 = a ^ 2 + X * b ^ 2 := by
    exact (congrArg (· /ₘ frobeniusSquareRoot F ^ 2) hf).trans
      (mul_divByMonic_cancel_left _ ((monic_of_ne_zero (frobeniusSquareRoot_ne_zero hF)).pow 2))
  rw [hquot, ← lambda_eq_mu_of_squarefree
    ((Char2Chowla.Part4.char2_frobenius_split_squarefree_iff_isCoprime a b).mpr hab)]
  conv_lhs => rw [hf]
  exact lambda_mul_sq (frobeniusSquareRoot_ne_zero hF) _

noncomputable def squareDivisorRoots (F : (ZMod 2)[X]) : Finset (ZMod 2)[X] := by
  classical
  exact ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (F.natDegree / 2 + 1))).image
    Subtype.val).filter (fun D => D.Monic ∧ D ^ 2 ∣ F)

theorem mem_squareDivisorRoots {F D : (ZMod 2)[X]} (hF : F ≠ 0) :
    D ∈ squareDivisorRoots F ↔ D.Monic ∧ D ^ 2 ∣ F := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  have hdeg := natDegree_le_of_dvd h.2 hF
  rw [natDegree_pow] at hdeg
  have hD : D ∈ Polynomial.degreeLT (ZMod 2) (F.natDegree / 2 + 1) := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h.1.ne_zero]
    exact_mod_cast (show D.natDegree < F.natDegree / 2 + 1 by omega)
  exact Finset.mem_image.mpr ⟨⟨D, hD⟩, Finset.mem_univ _, rfl⟩

theorem squarefree_square_divisor_quotient_eq {F D : (ZMod 2)[X]} (hF : F ≠ 0)
    (hD : D.Monic) (hdiv : D ^ 2 ∣ F) (hs : Squarefree (F /ₘ D ^ 2)) :
    D = frobeniusSquareRoot F := by
  obtain ⟨K, hK⟩ := (square_dvd_iff_dvd_frobeniusSquareRoot D F).mp hdiv
  obtain ⟨a, b, _, _, _, heq⟩ := exists_frobenius_square_part hF
  have hmul : F = D ^ 2 * (K ^ 2 * (a ^ 2 + X * b ^ 2)) := by
    calc
      F = frobeniusSquareRoot F ^ 2 * (a ^ 2 + X * b ^ 2) := heq
      _ = _ := by rw [hK]; ring
  have hquot : F /ₘ D ^ 2 = K ^ 2 * (a ^ 2 + X * b ^ 2) := by
    rw [hmul, mul_divByMonic_cancel_left _ (hD.pow 2)]
  have hunit : IsUnit K := hs K ⟨_, by rw [hquot, pow_two]⟩
  have h1 : K = 1 := unit_eq_one hunit
  simp [hK, h1]

theorem lambda_eq_sum_mu_squareDivisors {F : (ZMod 2)[X]} (hF : F ≠ 0) :
    lambdaZMod2 F = ∑ D ∈ squareDivisorRoots F, muZMod2 (F /ₘ D ^ 2) := by
  classical
  have hDmem := (mem_squareDivisorRoots hF).mpr
    ⟨monic_of_ne_zero (frobeniusSquareRoot_ne_zero hF),
      (square_dvd_iff_dvd_frobeniusSquareRoot _ _).mpr dvd_rfl⟩
  rw [Finset.sum_eq_single_of_mem _ hDmem]
  · exact lambda_eq_mu_frobenius_quotient hF
  · intro D hmem hne
    obtain ⟨hDm, hdiv⟩ := (mem_squareDivisorRoots hF).mp hmem
    exact Char2Chowla.Part5.mu_of_not_squarefree _ (fun hs =>
      hne (squarefree_square_divisor_quotient_eq hF hDm hdiv hs))

theorem sum_mu_squareDivisors_cutoff {F : (ZMod 2)[X]} (hF : F ≠ 0) (R : ℕ) :
    (∑ D ∈ (squareDivisorRoots F).filter (fun D => D.natDegree ≤ R),
      muZMod2 (F /ₘ D ^ 2)) =
      if (frobeniusSquareRoot F).natDegree ≤ R then lambdaZMod2 F else 0 := by
  classical
  by_cases hR : (frobeniusSquareRoot F).natDegree ≤ R
  · rw [ite_eq_left hR]
    have hmem := (mem_squareDivisorRoots hF).mpr
      ⟨monic_of_ne_zero (frobeniusSquareRoot_ne_zero hF),
        (square_dvd_iff_dvd_frobeniusSquareRoot _ _).mpr dvd_rfl⟩
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_filter.mpr ⟨hmem, hR⟩)]
    · exact (lambda_eq_mu_frobenius_quotient hF).symm
    · intro D hD hne
      obtain ⟨hm, hd⟩ := (mem_squareDivisorRoots hF).mp (Finset.mem_filter.mp hD).1
      exact Char2Chowla.Part5.mu_of_not_squarefree _ (fun hs =>
        hne (squarefree_square_divisor_quotient_eq hF hm hd hs))
  · rw [ite_eq_right hR]
    refine Finset.sum_eq_zero fun D hD => Char2Chowla.Part5.mu_of_not_squarefree _ ?_
    intro hs
    obtain ⟨hm, hd⟩ := (mem_squareDivisorRoots hF).mp (Finset.mem_filter.mp hD).1
    have heq := squarefree_square_divisor_quotient_eq hF hm hd hs
    exact hR (heq ▸ (Finset.mem_filter.mp hD).2)

end Char2Chowla.Part26

end Merged_Part26aLiouvilleSquareDivisors

section Merged_Part26bLiouvilleTransport

namespace Char2Chowla.Part26

open Polynomial
open Char2Chowla.Part5 (muZMod2 split0 split1)
theorem prod_lambda_eq_sum_prod_mu {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → (ZMod 2)[X])
    (hF : ∀ i ∈ S, F i ≠ 0) :
    ∏ i ∈ S, lambdaZMod2 (F i) =
      ∑ d ∈ S.pi (fun i => squareDivisorRoots (F i)),
        ∏ i ∈ S.attach, muZMod2 (F i.1 /ₘ (d i.1 i.2) ^ 2) := by
  classical
  exact (Finset.prod_congr rfl (fun i hi => lambda_eq_sum_mu_squareDivisors (hF i hi))).trans
    (Finset.prod_sum S (fun i => squareDivisorRoots (F i)) (fun i D => muZMod2 (F i /ₘ D ^ 2)))

theorem forall_square_dvd_iff_lcm_square_dvd {ι : Type*} (S : Finset ι) (d : ι → (ZMod 2)[X])
    (F : (ZMod 2)[X]) : (∀ i ∈ S, d i ^ 2 ∣ F) ↔ (S.lcm d) ^ 2 ∣ F := by
  simp only [square_dvd_iff_dvd_frobeniusSquareRoot, Finset.lcm_dvd_iff]

theorem square_divisor_class_iff {ι : Type*} (S : Finset ι) (d h : ι → (ZMod 2)[X]) (r F : (ZMod 2)[X])
    (hr : ∀ i ∈ S, d i ^ 2 ∣ r + h i) :
    (∀ i ∈ S, d i ^ 2 ∣ F + h i) ↔ (S.lcm d) ^ 2 ∣ F - r := by
  rw [← forall_square_dvd_iff_lcm_square_dvd]
  constructor
  · intro hF i hi
    simpa only [add_sub_add_right_eq_sub] using dvd_sub (hF i hi) (hr i hi)
  · intro hF i hi
    have heq : F + h i = (F - r) + (r + h i) := by ring
    rw [heq]
    exact dvd_add (hF i hi) (hr i hi)

theorem quotient_on_square_divisor_class
    {D d r h : (ZMod 2)[X]} (hd : d.Monic) (hdD : d ∣ D) (hr : d ^ 2 ∣ r + h) (G : (ZMod 2)[X]) :
    (D ^ 2 * G + r + h) /ₘ d ^ 2 =
      (D /ₘ d) ^ 2 * G + (r + h) /ₘ d ^ 2 := by
  obtain ⟨c, hc⟩ := hdD
  obtain ⟨a, ha⟩ := hr
  have hDc : D /ₘ d = c :=
    (congrArg (· /ₘ d) hc).trans (mul_divByMonic_cancel_left c hd)
  have hra : (r + h) /ₘ d ^ 2 = a :=
    (congrArg (· /ₘ d ^ 2) ha).trans (mul_divByMonic_cancel_left a (hd.pow 2))
  rw [hDc, hra, add_assoc, ha, hc]
  have hmul : (d * c) ^ 2 * G + d ^ 2 * a = d ^ 2 * (c ^ 2 * G + a) := by ring
  rw [hmul, mul_divByMonic_cancel_left _ (hd.pow 2)]

theorem split_square_affine (c G a : (ZMod 2)[X]) :
    split0 (c ^ 2 * G + a) = c * split0 G + split0 a ∧
      split1 (c ^ 2 * G + a) = c * split1 G + split1 a := by
  apply Char2Chowla.Part5.frobenius_split_unique (F := c ^ 2 * G + a)
  calc
    _ = c ^ 2 * G + a := (Char2Chowla.Part5.frobenius_split_exists _).symm
    _ = c ^ 2 * ((split0 G) ^ 2 + X * (split1 G) ^ 2) +
        ((split0 a) ^ 2 + X * (split1 a) ^ 2) :=
      congrArg₂ (fun U V => c ^ 2 * U + V)
        (Char2Chowla.Part5.frobenius_split_exists G)
        (Char2Chowla.Part5.frobenius_split_exists a)
    _ = _ := by rw [CharTwo.add_sq, CharTwo.add_sq]; ring

theorem cross_mul_ne_of_ne_on_square_divisor_class
    {D d e r h k : (ZMod 2)[X]} (hD : D ≠ 0) (hd : d.Monic) (he : e.Monic)
    (hdD : d ∣ D) (heD : e ∣ D) (hhr : d ^ 2 ∣ r + h) (hkr : e ^ 2 ∣ r + k)
    (hhk : h ≠ k) :
    (D /ₘ e) ^ 2 * ((r + h) /ₘ d ^ 2) ≠
      (D /ₘ d) ^ 2 * ((r + k) /ₘ e ^ 2) := by
  obtain ⟨c, hc⟩ := hdD
  obtain ⟨c', hc'⟩ := heD
  obtain ⟨a, ha⟩ := hhr
  obtain ⟨a', ha'⟩ := hkr
  have hdQ : D /ₘ d = c :=
    (congrArg (· /ₘ d) hc).trans (mul_divByMonic_cancel_left c hd)
  have heQ : D /ₘ e = c' :=
    (congrArg (· /ₘ e) hc').trans (mul_divByMonic_cancel_left c' he)
  have hhQ : (r + h) /ₘ d ^ 2 = a :=
    (congrArg (· /ₘ d ^ 2) ha).trans (mul_divByMonic_cancel_left a (hd.pow 2))
  have hkQ : (r + k) /ₘ e ^ 2 = a' :=
    (congrArg (· /ₘ e ^ 2) ha').trans (mul_divByMonic_cancel_left a' (he.pow 2))
  rw [hdQ, heQ, hhQ, hkQ]
  intro H
  apply hhk
  apply add_left_cancel (a := r)
  apply mul_left_cancel₀ (pow_ne_zero 2 hD)
  calc
    D ^ 2 * (r + h) = (d ^ 2 * e ^ 2) * (c' ^ 2 * a) := by rw [hc', ha]; ring
    _ = (d ^ 2 * e ^ 2) * (c ^ 2 * a') := by rw [H]
    _ = D ^ 2 * (r + k) := by rw [hc, ha']; ring

private abbrev MonicPoly (n : ℕ) := {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n}

private theorem monic_affine_degree {Q r G : (ZMod 2)[X]} (hQ : Q.Monic) (hG : G.Monic)
    (hr : r.degree < Q.degree) :
    (Q * G + r).Monic ∧ (Q * G + r).natDegree = Q.natDegree + G.natDegree := by
  have hlt : r.degree < (Q * G).degree := by
    rw [degree_mul, degree_eq_natDegree hG.ne_zero]
    exact hr.trans_le (le_add_of_nonneg_right (by exact_mod_cast Nat.zero_le G.natDegree))
  exact ⟨(hQ.mul hG).add_of_left hlt,
    (natDegree_add_eq_left_of_degree_lt hlt).trans (natDegree_mul hQ.ne_zero hG.ne_zero)⟩

private theorem recompose_residue {F Q r : (ZMod 2)[X]} (h : F %ₘ Q = r) :
    Q * (F /ₘ Q) + r = F := by
  calc
    _ = F %ₘ Q + Q * (F /ₘ Q) := by rw [h, add_comm]
    _ = F := modByMonic_add_div F Q

noncomputable def monicClassEquiv {Q r : (ZMod 2)[X]} (hQ : Q.Monic)
    (hr : r.degree < Q.degree) {n : ℕ} (hn : Q.natDegree ≤ n) :
    MonicPoly (n - Q.natDegree) ≃ {F : MonicPoly n // F.1 %ₘ Q = r} where
  toFun G := by
    have h := monic_affine_degree hQ G.2.1 hr
    refine ⟨⟨Q * G.1 + r, h.1, ?_⟩, ?_⟩
    · rw [h.2, G.2.2]; omega
    · exact (div_modByMonic_unique G.1 r hQ ⟨add_comm _ _, hr⟩).2
  invFun F := by
    have heq := recompose_residue F.2
    have hnF : (F.1.1 /ₘ Q) ≠ 0 := by
      intro hz
      have hfr : r = F.1.1 := by simpa [hz] using heq
      rw [hfr, degree_eq_natDegree F.1.2.1.ne_zero, F.1.2.2,
        degree_eq_natDegree hQ.ne_zero] at hr
      exact (not_lt_of_ge (by exact_mod_cast hn)) hr
    have hu : (F.1.1 /ₘ Q).Monic := monic_of_ne_zero hnF
    refine ⟨F.1.1 /ₘ Q, hu, ?_⟩
    have h := (monic_affine_degree hQ hu hr).2
    rw [heq, F.1.2.2] at h
    omega
  left_inv G := Subtype.ext (div_modByMonic_unique G.1 r hQ ⟨add_comm _ _, hr⟩).1
  right_inv F := by
    apply Subtype.ext
    apply Subtype.ext
    change Q * (F.1.1 /ₘ Q) + r = F.1.1
    exact recompose_residue F.2

theorem card_monic_square_class {D r : (ZMod 2)[X]} (hD : D.Monic)
    (hr : r.degree < (D ^ 2).degree) {n : ℕ} (hn : 2 * D.natDegree ≤ n) :
    Nat.card {F : MonicPoly n // F.1 %ₘ D ^ 2 = r} = 2 ^ (n - 2 * D.natDegree) := by
  have heq := monicClassEquiv (hD.pow 2) hr (n := n) (by rwa [natDegree_pow])
  rw [← Nat.card_congr heq, Nat.card_eq_fintype_card,
    Char2Chowla.Part5.card_monic_deg_zmod2, natDegree_pow]

end Char2Chowla.Part26

end Merged_Part26bLiouvilleTransport

section Merged_Part26cLiouvilleWeightedIdentity

namespace Char2Chowla.Part26

open Polynomial
open Char2Chowla.Part5 (muZMod2)
private abbrev Monics (n : ℕ) := {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n}

private theorem squareQuotient_mul {F D : (ZMod 2)[X]} (hD : D.Monic) (hdiv : D ^ 2 ∣ F) :
    D ^ 2 * (F /ₘ D ^ 2) = F := by
  have h := modByMonic_add_div F (D ^ 2)
  rwa [(modByMonic_eq_zero_iff_dvd (hD.pow 2)).mpr hdiv, zero_add] at h

private theorem monicPair_heq {n k l : ℕ} (h : k = l)
    {x : Monics k × Monics (n - 2 * k)} {y : Monics l × Monics (n - 2 * l)}
    (h1 : x.1.1 = y.1.1) (h2 : x.2.1 = y.2.1) : HEq x y := by
  subst l
  exact heq_of_eq (Prod.ext (Subtype.ext h1) (Subtype.ext h2))

private noncomputable def squarePairsEquiv (n : ℕ) :
    (Σ F : Monics n, ↑(squareDivisorRoots F.1)) ≃
      (Σ k : Fin (n / 2 + 1), Monics k × Monics (n - 2 * (k : ℕ))) where
  toFun pair := by
    rcases pair with ⟨F, D⟩
    have hD := ((mem_squareDivisorRoots F.2.1.ne_zero).mp D.2).1
    let Q := F.1 /ₘ D.1 ^ 2
    have hFQ : F.1 = D.1 ^ 2 * Q :=
      (squareQuotient_mul hD ((mem_squareDivisorRoots F.2.1.ne_zero).mp D.2).2).symm
    have hQ : Q.Monic := monic_of_ne_zero (fun h => F.2.1.ne_zero (by simp [hFQ, h]))
    have hdeg : n = 2 * D.1.natDegree + Q.natDegree := by
      calc
        n = F.1.natDegree := F.2.2.symm
        _ = (D.1 ^ 2 * Q).natDegree := congrArg natDegree hFQ
        _ = _ := by rw [natDegree_mul (pow_ne_zero _ hD.ne_zero) hQ.ne_zero, natDegree_pow]
    refine ⟨⟨D.1.natDegree, by omega⟩, ⟨D.1, hD, rfl⟩, ⟨Q, hQ, ?_⟩⟩
    change Q.natDegree = n - 2 * D.1.natDegree
    omega
  invFun pair := by
    rcases pair with ⟨k, D, Q⟩
    have hM := (D.2.1.pow 2).mul Q.2.1
    refine ⟨⟨D.1 ^ 2 * Q.1, hM, ?_⟩, D.1,
      (mem_squareDivisorRoots hM.ne_zero).mpr ⟨D.2.1, dvd_mul_right _ _⟩⟩
    rw [natDegree_mul (pow_ne_zero _ D.2.1.ne_zero) Q.2.1.ne_zero, natDegree_pow, D.2.2, Q.2.2]
    have hk := k.isLt
    omega
  left_inv pair := by
    rcases pair with ⟨F, D⟩
    obtain ⟨hm, hd⟩ := (mem_squareDivisorRoots F.2.1.ne_zero).mp D.2
    have hF := squareQuotient_mul hm hd
    apply Sigma.subtype_ext
    · exact Subtype.ext hF
    · rfl
  right_inv pair := by
    rcases pair with ⟨k, D, Q⟩
    have hk : D.1.natDegree = (k : ℕ) := D.2.2
    have hk' : (⟨D.1.natDegree, by omega⟩ : Fin (n / 2 + 1)) = k := Fin.ext hk
    apply Sigma.ext hk'
    exact monicPair_heq (n := n) hk rfl (mul_divByMonic_cancel_left Q.1 (D.2.1.pow 2))

theorem weighted_lambda_sum_eq {R : Type*} [CommRing R] (n : ℕ) (w : (ZMod 2)[X] → R) :
    (∑ F : Monics n, w F.1 * (lambdaZMod2 F.1 : R)) =
      ∑ k : Fin (n / 2 + 1), ∑ D : Monics k, ∑ Q : Monics (n - 2 * (k : ℕ)),
        w (D.1 ^ 2 * Q.1) * (muZMod2 Q.1 : R) := by
  classical
  calc
    _ = ∑ F : Monics n, ∑ D : ↑(squareDivisorRoots F.1),
        w F.1 * (muZMod2 (F.1 /ₘ D.1 ^ 2) : R) := by
      apply Finset.sum_congr rfl
      intro F _
      rw [lambda_eq_sum_mu_squareDivisors F.2.1.ne_zero, Int.cast_sum, Finset.mul_sum]
      exact (Finset.sum_coe_sort _ _).symm
    _ = ∑ P : Σ F : Monics n, ↑(squareDivisorRoots F.1),
        w P.1.1 * (muZMod2 (P.1.1 /ₘ P.2.1 ^ 2) : R) := by rw [Fintype.sum_sigma]
    _ = ∑ P : Σ k : Fin (n / 2 + 1), Monics k × Monics (n - 2 * (k : ℕ)),
        w (P.2.1.1 ^ 2 * P.2.2.1) * (muZMod2 P.2.2.1 : R) := by
      symm
      refine Fintype.sum_equiv (squarePairsEquiv n).symm _ _ ?_
      rintro ⟨k, D, Q⟩
      change _ = w (D.1 ^ 2 * Q.1) * (muZMod2 ((D.1 ^ 2 * Q.1) /ₘ D.1 ^ 2) : R)
      rw [mul_divByMonic_cancel_left Q.1 (D.2.1.pow 2)]
    _ = _ := by simp only [Fintype.sum_sigma, Fintype.sum_prod_type]

private theorem geom_linear_sum (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 + 2 * (k : ℝ)) / 2 ^ k) =
      6 - (4 * (N : ℝ) + 6) / 2 ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]
    field_simp
    ring

private theorem single_degree_mu_transfer (n k : ℕ) (hk : 2 * k ≤ n) {C : ℝ}
    (hC : 0 ≤ C) (w : (ZMod 2)[X] → ℝ)
    (hmu : ∀ D : Monics k,
      |∑ Q : Monics (n - 2 * k), w (D.1 ^ 2 * Q.1) * (muZMod2 Q.1 : ℝ)| ≤
        C * (2 : ℝ) ^ (n - 2 * k) / ((n - 2 * k : ℕ) + 1 : ℝ)) :
    |∑ D : Monics k, ∑ Q : Monics (n - 2 * k), w (D.1 ^ 2 * Q.1) * (muZMod2 Q.1 : ℝ)| ≤
      (C * (2 : ℝ) ^ n / ((n : ℝ) + 1)) * ((1 + 2 * (k : ℝ)) / 2 ^ k) := by
  set m := n - 2 * k
  have hmn : m + 2 * k = n := Nat.sub_add_cancel hk
  have hmnR : (m : ℝ) + 2 * (k : ℝ) = (n : ℝ) := by exact_mod_cast hmn
  have hratio : (1 : ℝ) / ((m : ℝ) + 1) ≤ (1 + 2 * (k : ℝ)) / ((n : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) k)]
  have hpow : (2 : ℝ) ^ m * 2 ^ k * 2 ^ k = 2 ^ n := by
    rw [← pow_add, ← pow_add, show m + k + k = n by omega]
  calc
    _ ≤ ∑ D : Monics k,
        |∑ Q : Monics m, w (D.1 ^ 2 * Q.1) * (muZMod2 Q.1 : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Monics k, C * (2 : ℝ) ^ m / ((m : ℝ) + 1) := by
      refine Finset.sum_le_sum fun D _ => ?_
      simpa only [m, Nat.cast_add, Nat.cast_one] using hmu D
    _ = (2 : ℝ) ^ k * (C * (2 : ℝ) ^ m / ((m : ℝ) + 1)) := by
      simp [Finset.sum_const, Char2Chowla.Part5.card_monic_deg_zmod2, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k * (C * (2 : ℝ) ^ m * ((1 + 2 * (k : ℝ)) / ((n : ℝ) + 1))) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hratio (by positivity)) (by positivity)
    _ = _ := by
      rw [← hpow]
      field_simp

theorem weighted_lambda_reciprocal_transfer {C : ℝ} (hC : 0 ≤ C) (w : (ZMod 2)[X] → ℝ)
    (hmu : ∀ k m : ℕ, ∀ D : Monics k,
      |∑ Q : Monics m, w (D.1 ^ 2 * Q.1) * (muZMod2 Q.1 : ℝ)| ≤
        C * (2 : ℝ) ^ m / ((m : ℝ) + 1)) (n : ℕ) :
    |∑ F : Monics n, w F.1 * (lambdaZMod2 F.1 : ℝ)| ≤
      6 * C * (2 : ℝ) ^ n / ((n : ℝ) + 1) := by
  rw [weighted_lambda_sum_eq]
  calc
    _ ≤ ∑ k : Fin (n / 2 + 1),
        |∑ D : Monics k, ∑ Q : Monics (n - 2 * (k : ℕ)),
          w (D.1 ^ 2 * Q.1) * (muZMod2 Q.1 : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (n / 2 + 1),
        (C * (2 : ℝ) ^ n / ((n : ℝ) + 1)) * ((1 + 2 * ((k : ℕ) : ℝ)) / 2 ^ (k : ℕ)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hk := k.isLt
      exact single_degree_mu_transfer n k (by omega) hC w (by
        intro D
        simpa only [Nat.cast_add, Nat.cast_one] using hmu k (n - 2 * (k : ℕ)) D)
    _ = (C * (2 : ℝ) ^ n / ((n : ℝ) + 1)) *
        ∑ k ∈ Finset.range (n / 2 + 1), (1 + 2 * (k : ℝ)) / 2 ^ k := by
      rw [Finset.mul_sum]
      exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        (C * (2 : ℝ) ^ n / ((n : ℝ) + 1)) * ((1 + 2 * (k : ℝ)) / 2 ^ k)) _
    _ ≤ (C * (2 : ℝ) ^ n / ((n : ℝ) + 1)) * 6 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [geom_linear_sum]
      exact sub_le_self _ (by positivity)
    _ = _ := by ring

end Char2Chowla.Part26

end Merged_Part26cLiouvilleWeightedIdentity
