import Conjectures.Goldbach.FqMonicThreeIrreducibles
import Conjectures.TwinPrimes.FqF3tFrobeniusDiffTwoPointChowla.Monic

/-
Use characters of the residue group together with the leading coefficients. Control the
nonprincipal twists using the mixed root bound and a degree recurrence. Treat the principal
twist separately and apply Parseval.
-/

section

open Polynomial Wave151A Finset
open FqMonicThree FqMonicThree.TrueL FqMonicThree.RayApprox FqMonicThree.TracePolynomial
open FqMonicThree.Jet FqMonicThree.Twist GoldbachDesk.Hayes
open scoped Classical

namespace F3Chowla

abbrev Base := ZMod 3
abbrev U (l : ℕ) := ↥(unitsAt Base l)
abbrev Modulus := {g : Poly // g.Monic}
abbrev GroupAt (g : Modulus) (l : ℕ) := (AdjoinRoot g.val)ˣ × U l
abbrev Char (g : Modulus) (l : ℕ) := GroupAt g l →* ℂˣ

noncomputable abbrev finiteGroup (g : Modulus) (l : ℕ) : Fintype (GroupAt g l) := by
  letI := (AdjoinRoot.powerBasis g.property.ne_zero).finite
  letI := Module.finite_of_finite Base (M := AdjoinRoot g.val)
  exact Fintype.ofFinite _

theorem hayes : HasMixedRootBound Base := by
  let : IsAlgClosed (primeRowAmbient 3) := IsAlgClosure.isAlgClosed (ZMod 3)
  exact hasMixedRootBound_of_fixed_plane_rows (K := ZMod 3) (Ω := primeRowAmbient 3)
    3 (actualPrimeProjectedRows 3)

theorem md_eq (n : ℕ) : monicDegreePolys Base n = MD n := by
  ext P
  rw [mem_monicDegreePolys_iff, mem_MD]

variable {g : Modulus}

noncomputable def ray {l : ℕ} (χ : Char g l) (P : Poly) : ℂ :=
  rayWeight Base g.val l χ P

theorem ray_monic {l : ℕ} (χ : Char g l) {P : Poly} (hp : P.Monic) (hc : IsCoprime P g.val) :
    ray χ P = ↑(χ (mixedRayAt Base l g.val ⟨P,hp,hc⟩)) := by
  rw [ray, rayWeight, dite_eq_left (show P.Monic ∧ IsCoprime P g.val from ⟨hp,hc⟩)]

theorem ray_bad {l : ℕ} (χ : Char g l) {P : Poly} (hc : ¬ IsCoprime P g.val) :
    ray χ P = 0 := by
  rw [ray, rayWeight, dite_eq_right (show ¬ (P.Monic ∧ IsCoprime P g.val) from fun h => hc h.2)]

theorem ray_mul {l : ℕ} (χ : Char g l) {P Q : Poly} (hp : P.Monic) (hq : Q.Monic) :
    ray χ (P * Q) = ray χ P * ray χ Q :=
  rayWeight_mul Base g.val l χ hp hq

theorem prime_sqrt {l : ℕ} {χ : Char g l} (hχ : χ ≠ 1) {n : ℕ} (hn : 0 < n) :
    ‖∑ P ∈ MD n, (polyMangoldt Base P : ℂ) * ray χ P‖ ≤
      ((g.val.natDegree:ℝ) + l) * Real.sqrt ((3 : ℝ) ^ n) := by
  have h := hayes g.val g.property l n hn χ hχ
  rw [mixedLambda_eq_monic, md_eq, show Fintype.card Base = 3 from ZMod.card 3, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (g.val.natDegree+l) 1)
    (Real.sqrt_nonneg _))

noncomputable def weight {l : ℕ} (χ : Char g l) (P : Poly) : ℂ :=
  (liou P : ℂ) * ray χ P

theorem weight_mul {l : ℕ} (χ : Char g l) {P Q : Poly} (hp : P.Monic) (hq : Q.Monic) :
    weight χ (P * Q) = weight χ P * weight χ Q := by
  rw [weight, liou_mul hp.ne_zero hq.ne_zero, Int.cast_mul, ray_mul χ hp hq,
    mul_mul_mul_comm]
  rfl

noncomputable def S {l : ℕ} (χ : Char g l) (n : ℕ) : ℂ :=
  ∑ P ∈ MD n, weight χ P

noncomputable def T {l : ℕ} (χ : Char g l) (n : ℕ) : ℂ :=
  ∑ P ∈ MD n, (polyMangoldt Base P : ℂ) * weight χ P

theorem recurrence {l : ℕ} (χ : Char g l) (n : ℕ) :
    (n : ℂ) * S χ n = ∑ i ∈ Icc 1 n, T χ i * S χ (n - i) := by
  have h := convolution_exact Base (weight χ) (fun _ _ => weight_mul χ) n
  simp only [md_eq] at h
  exact h.symm

end F3Chowla

end

section

open Polynomial Wave151A Finset
open FqMonicThree FqMonicThree.TrueL FqMonicThree.RayApprox FqMonicThree.TracePolynomial
open FqMonicThree.Jet FqMonicThree.Twist GoldbachDesk.Hayes
open scoped Classical

namespace F3Chowla

variable {g : Modulus}

theorem norm_ray {l : ℕ} (χ : Char g l) {P : Poly} (hp : P.Monic) : ‖ray χ P‖ ≤ 1 := by
  let := finiteGroup g l
  by_cases hc : IsCoprime P g.val
  · rw [ray_monic χ hp hc, norm_eval_character]
  rw [ray_bad χ hc, norm_zero]
  exact zero_le_one

theorem norm_liou (P : Poly) : ‖(liou P : ℂ)‖ = 1 := by
  simp only [liou, Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one,
    one_pow]

theorem norm_weight {l : ℕ} (χ : Char g l) {P : Poly} (hp : P.Monic) :
    ‖weight χ P‖ ≤ 1 := by
  rw [weight, norm_mul, norm_liou, one_mul]
  exact norm_ray χ hp

theorem T_trivial {l : ℕ} (χ : Char g l) {n : ℕ} (hn : 0 < n) : ‖T χ n‖ ≤ (3 : ℝ) ^ n := by
  have h := monic_mangoldt_mass Base n hn
  rw [md_eq, Nat.card_eq_fintype_card, show Fintype.card Base = 3 from ZMod.card 3] at h
  unfold T
  apply (norm_sum_le _ _).trans
  refine le_trans (b := ∑ P ∈ MD (F:=Base) n, (polyMangoldt Base P : ℝ)) ?_ ?_
  · refine sum_le_sum fun P hp => ?_
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (norm_weight χ (mem_MD.mp hp).1)
  · exact_mod_cast h.le

theorem power_mass {n : ℕ} (hn : 0 < n) :
    (∑ P ∈ (MD (F := Base) n).filter (fun P => ¬Irreducible P), (polyMangoldt Base P : ℝ)) ≤
      (n : ℝ) * Real.sqrt ((3 : ℝ) ^ n) := by
  have h := properPower_mass_le_sum Base n hn
  rw [md_eq, Nat.card_eq_fintype_card, show Fintype.card Base = 3 from ZMod.card 3] at h
  calc
    _ ≤ ∑ d ∈ Icc 1 (n / 2), (3 : ℝ) ^ d := by exact_mod_cast h
    _ ≤ ∑ _d ∈ Icc 1 (n / 2), Real.sqrt ((3 : ℝ) ^ n) := by
      refine sum_le_sum fun d hd => ?_
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by have := mem_Icc.mp hd; omega)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
      exact mul_le_mul_of_nonneg_right (by norm_cast; omega) (Real.sqrt_nonneg _)

theorem sign_prime {P : Poly} (hp : Irreducible P) : liou P = -1 := by
  rw [liou, UniqueFactorizationMonoid.normalizedFactors_irreducible hp,
    Multiset.card_singleton, pow_one]

theorem T_error {l : ℕ} (χ : Char g l) {n : ℕ} (hn : 0 < n) :
    ‖T χ n + ∑ P ∈ MD n, (polyMangoldt Base P : ℂ) * ray χ P‖ ≤
      2 * ((n : ℝ) * Real.sqrt ((3 : ℝ) ^ n)) := by
  rw [T, ← sum_add_distrib]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (power_mass hn) (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun P hp => ?_
  have hm := (mem_MD.mp hp).1
  by_cases hi : Irreducible P
  · rw [ite_eq_right (not_not.mpr hi), weight, sign_prime hi, Int.cast_neg, Int.cast_one,
      neg_one_mul, mul_neg, neg_add_cancel, norm_zero]
  · rw [ite_eq_left hi]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_natCast, two_mul]
    exact add_le_add (mul_le_of_le_one_right (by positivity) (norm_weight χ hm))
      (mul_le_of_le_one_right (by positivity) (norm_ray χ hm))

theorem T_sqrt {l : ℕ} {χ : Char g l} (hχ : χ ≠ 1) {n : ℕ} (hn : 0 < n) :
    ‖T χ n‖ ≤ ((g.val.natDegree : ℝ) + l + 2 * n) * Real.sqrt ((3 : ℝ) ^ n) := by
  have hx := prime_sqrt hχ hn
  have hy := T_error χ hn
  generalize (∑ P ∈ MD n, (polyMangoldt Base P : ℂ) * ray χ P) = A at hx hy
  have h := norm_sub_le (T χ n + A) A
  rw [add_sub_cancel_right] at h
  rw [add_mul, mul_assoc, add_comm]
  exact h.trans (add_le_add hy hx)

end F3Chowla

end

section

open Polynomial hiding map_div
open Wave151A Finset
open FqMonicThree FqMonicThree.TrueL FqMonicThree.RayApprox FqMonicThree.TracePolynomial
open FqMonicThree.Jet FqMonicThree.Twist GoldbachDesk.Hayes
open scoped Classical

namespace F3Chowla

open scoped ComplexConjugate

noncomputable def chars (g : Modulus) (l : ℕ) : Finset (Char g l) := by
  letI := finiteGroup g l
  exact @univ _ (Fintype.ofFinite _)

theorem mem_chars {g : Modulus} {l : ℕ} (χ : Char g l) : χ ∈ chars g l := by
  let := finiteGroup g l
  exact @mem_univ _ (Fintype.ofFinite _) _

noncomputable def volume (g : Modulus) (l : ℕ) : ℝ :=
  @Fintype.card _ (finiteGroup g l)

theorem volume_ge_one (g : Modulus) (l : ℕ) : 1 ≤ volume g l := by
  let := finiteGroup g l
  unfold volume
  exact_mod_cast Fintype.card_pos (α := GroupAt g l)

theorem volume_pos (g : Modulus) (l : ℕ) : 0 < volume g l :=
  lt_of_lt_of_le zero_lt_one (volume_ge_one g l)

theorem card_ball (r : ℕ) : #(ball r) = 3 ^ r := by
  rw [ball, card_image_of_injective _ (show Function.Injective (fun P : Poly => P - X ^ r) from
    fun _ _ h => sub_left_injective h), card_monic]

theorem jet_fiber {n l : ℕ} {P Q : Poly} (hp : P ∈ MD n) (hq : Q ∈ MD n) :
    reciprocalAt Base l Q (mem_MD.mp hq).1 = reciprocalAt Base l P (mem_MD.mp hp).1 ↔
      Q - P ∈ ball (n - l) := by
  have hiff : ∀ a b : U l, a = b ↔ (a.1 : TruncAt Base l) = (b.1 : TruncAt Base l) :=
    fun _ _ => ⟨fun h => h ▸ rfl, fun h => Subtype.ext (Units.ext h)⟩
  rw [hiff, reciprocalAt_val, reciprocalAt_val, classAt, AdjoinRoot.mk_eq_mk, X_pow_dvd_iff,
    mem_ball, degree_lt_iff_coeff_zero]
  have hr (m : ℕ) (hm : m ≤ n) :
      (Q.reverse - P.reverse).coeff m = (Q - P).coeff (n - m) := by
    rw [coeff_sub, coeff_reverse, coeff_reverse, (mem_MD.mp hq).2, (mem_MD.mp hp).2,
      revAt_le hm, coeff_sub]
  have hs (m : ℕ) (hm : n < m) : (Q.reverse - P.reverse).coeff m = 0 := by
    rw [coeff_sub, coeff_reverse, coeff_reverse, (mem_MD.mp hq).2, (mem_MD.mp hp).2,
      revAt_eq_self_of_lt hm, ← coeff_sub]
    exact coeff_eq_zero_of_degree_lt ((diff_small hq hp).trans (WithBot.coe_lt_coe.mpr hm))
  constructor
  · intro h m hm
    by_cases hn : m ≤ n
    · have hw := h (n - m) (by omega)
      rwa [hr _ (Nat.sub_le _ _), Nat.sub_sub_self hn] at hw
    exact coeff_eq_zero_of_degree_lt ((diff_small hq hp).trans (WithBot.coe_lt_coe.mpr
      (show n < m by omega)))
  · intro h m hm
    by_cases hn : m ≤ n
    · rw [hr m hn]
      exact h _ (by omega)
    exact hs _ (by omega)

theorem dual_sum {g : Modulus} {l : ℕ} (a b : GroupAt g l) :
    (∑ χ ∈ chars g l, conj (χ a : ℂ) * (χ b : ℂ)) =
      if b = a then (volume g l : ℂ) else 0 := by
  let := finiteGroup g l
  have h : ∀ χ : Char g l, conj (χ a : ℂ) * (χ b : ℂ) = (χ (b / a) : ℂ) := by
    intro χ
    rw [map_div, Units.val_div_eq_div_val, div_eq_mul_inv,
      Complex.inv_eq_conj (norm_eval_character χ a), mul_comm]
  simp_rw [h]
  rw [volume,Complex.ofReal_natCast]
  simpa only [div_eq_one] using! dual_orthogonality (b / a)

theorem same_class {P Q D : Poly} (hc : IsCoprime P D) (hd : D ∣ Q - P) : IsCoprime Q D := by
  obtain ⟨u,hu⟩ := hd
  rw [show Q = P+D*u by rw [← hu,add_sub_cancel]]
  exact hc.add_mul_left_left _

theorem mixed_eq (g : Modulus) {n : ℕ} (l : ℕ) {P Q : Poly} (hp : P ∈ MD n) (hq : Q ∈ MD n)
    (hc : IsCoprime P g.val) (hd : IsCoprime Q g.val) :
    mixedRayAt Base l g.val ⟨Q,(mem_MD.mp hq).1,hd⟩ =
      mixedRayAt Base l g.val ⟨P,(mem_MD.mp hp).1,hc⟩ ↔
      g.val ∣ Q - P ∧ Q - P ∈ ball (n-l) := by
  have hu : ∀ a b : (AdjoinRoot g.val)ˣ, a = b ↔ (a : AdjoinRoot g.val) = (b : AdjoinRoot g.val) :=
    fun _ _ => ⟨fun h => h ▸ rfl, Units.ext⟩
  change (residueUnit Base Q g.val hd, reciprocalAt Base l Q (mem_MD.mp hq).1) =
    (residueUnit Base P g.val hc, reciprocalAt Base l P (mem_MD.mp hp).1) ↔ _
  rw [Prod.mk.injEq, hu, residueUnit_val,residueUnit_val,AdjoinRoot.mk_eq_mk,jet_fiber hp hq]

theorem pair_sum (g : Modulus) {n l : ℕ} {P Q : Poly} (hp : P ∈ MD n) (hq : Q ∈ MD n) :
    (∑ χ ∈ chars g l, conj (weight χ P) * weight χ Q) =
      if IsCoprime P g.val ∧ g.val ∣ Q-P ∧ Q - P ∈ ball (n - l) then
        (volume g l : ℂ) * ↑(liou P * liou Q) else 0 := by
  by_cases hc : IsCoprime P g.val
  · by_cases hd : IsCoprime Q g.val
    · have h (χ : Char g l) :
          conj (weight χ P) * weight χ Q =
            (conj (χ (mixedRayAt Base l g.val ⟨P,(mem_MD.mp hp).1,hc⟩) : ℂ) *
              (χ (mixedRayAt Base l g.val ⟨Q,(mem_MD.mp hq).1,hd⟩) : ℂ)) * ↑(liou P * liou Q) := by
        rw [weight, weight, ray_monic χ (mem_MD.mp hp).1 hc, ray_monic χ (mem_MD.mp hq).1 hd,
          map_mul, map_intCast, Int.cast_mul]
        ring
      simp_rw [h]
      rw [← sum_mul, dual_sum]
      simp only [mixed_eq g l hp hq hc hd, ite_mul, zero_mul, hc, true_and]
    have hx : ¬g.val ∣ Q - P := fun ht => hd (same_class hc ht)
    simp only [weight, ray_bad _ hd, mul_zero, sum_const_zero,hx,false_and,and_false,ite_false]
  simp only [weight, ray_bad _ hc, mul_zero, map_zero,zero_mul,sum_const_zero,hc,false_and,ite_false]

end F3Chowla

end

section

open Polynomial Wave151A Finset
open FqMonicThree FqMonicThree.TrueL FqMonicThree.RayApprox FqMonicThree.TracePolynomial
open FqMonicThree.Jet FqMonicThree.Twist GoldbachDesk.Hayes
open scoped Classical

namespace F3Chowla

open scoped ComplexConjugate

noncomputable def restricted (g : Modulus) (n r : ℕ) : ℤ :=
  ∑ P ∈ MD n, ∑ H ∈ ball r, if IsCoprime P g.val ∧ g.val ∣ H then liou P * liou (P+H) else 0

theorem fiber_row (g : Modulus) {n r : ℕ} (hr : r ≤ n) {P : Poly} (hp : P ∈ MD n) :
    (∑ Q ∈ MD n, if IsCoprime P g.val ∧ g.val ∣ Q-P ∧ Q - P ∈ ball r
      then liou P * liou Q else 0) =
      ∑ H ∈ ball r, if IsCoprime P g.val ∧ g.val ∣ H then liou P * liou (P+H) else 0 := by
  rw [← sum_filter, ← sum_filter]
  apply sum_nbij' (· - P) (P + ·)
  · intro Q hq
    have ht := (mem_filter.mp hq).2
    exact mem_filter.mpr ⟨ht.2.2,ht.1,ht.2.1⟩
  · intro H hh
    obtain ⟨hb,hc,hd⟩ := mem_filter.mp hh
    rw [mem_filter, add_sub_cancel_left]
    exact ⟨add_short hp ((mem_ball.mp hb).trans_le (WithBot.coe_le_coe.mpr hr)),hc,hd,hb⟩
  · exact fun _ _ => add_sub_cancel _ _
  · exact fun _ _ => add_sub_cancel_left _ _
  · exact fun _ _ => by rw [add_sub_cancel]

theorem spectral_row (g : Modulus) {n l : ℕ} {P : Poly} (hp : P ∈ MD n) :
    (∑ Q ∈ MD n, ∑ χ ∈ chars g l, conj (weight χ P) * weight χ Q) =
      (volume g l : ℂ) * ↑(∑ H ∈ ball (n - l),
        if IsCoprime P g.val ∧ g.val ∣ H then liou P * liou (P+H) else 0) := by
  rw [← fiber_row g (Nat.sub_le n l) hp, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun Q hq => ?_
  rw [pair_sum g hp hq, Int.cast_ite, Int.cast_zero, mul_ite, mul_zero]

theorem parseval (g : Modulus) (n l : ℕ) :
    ∑ χ ∈ chars g l, ‖S χ n‖ ^ 2 = volume g l * (restricted g n (n - l) : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
  simp only [Complex.ofReal_pow, ← Complex.conj_mul', S, map_sum, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ P : Poly,
      (∑ χ ∈ chars g l, ∑ Q ∈ MD n, conj (weight χ P) * weight χ Q) =
        ∑ Q ∈ MD n, ∑ χ ∈ chars g l, conj (weight χ P) * weight χ Q from fun _ => sum_comm]
  rw [sum_congr rfl (fun _ hp => spectral_row g (l := l) hp), ← mul_sum, ← Int.cast_sum]
  rfl

theorem liou_pair_le (P Q : Poly) : liou P * liou Q ≤ 1 := by
  have he : (liou P * liou Q) ^ 2 = 1 := by
    rw [mul_pow, sq, liou_sq, sq, liou_sq, one_mul]
  nlinarith

theorem restricted_upper (g : Modulus) (n r : ℕ) :
    restricted g n r ≤ (3 : ℤ) ^ (n + r) := by
  calc
    _ ≤ ∑ _P ∈ MD (F := Base) n, ∑ _H ∈ ball r, (1 : ℤ) := by
      refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => ?_
      split
      · exact liou_pair_le _ _
      exact zero_le_one
    _ = _ := by
      rw [sum_const, sum_const, card_ball, card_monic, nsmul_eq_mul, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_one, pow_add]

theorem spectral_upper (g : Modulus) (n l : ℕ) :
    ∑ χ ∈ chars g l, ‖S χ n‖ ^ 2 ≤ volume g l * (3 : ℝ) ^ (n + (n - l)) := by
  rw [parseval]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast restricted_upper g n (n-l)) (volume_pos g l).le

end F3Chowla

end

section

open Polynomial Wave151A Finset
open FqMonicThree FqMonicThree.TrueL FqMonicThree.RayApprox FqMonicThree.TracePolynomial
open FqMonicThree.Jet FqMonicThree.Twist GoldbachDesk.Hayes
open scoped Classical

namespace F3Chowla

noncomputable section

def cleanSum (D : Poly) (n : ℕ) : ℤ :=
  ∑ P ∈ MD n, if IsCoprime P D then liou P else 0

theorem clean_step {p D : Poly} (hp : p.Monic) (hi : Irreducible p)
    {n m : ℕ} (hn : n = m + p.natDegree) :
    cleanSum (p * D) n =
      cleanSum D n - (if IsCoprime p D then liou p * cleanSum D m else 0) := by
  have hh : (∑ P ∈ MD n with p ∣ P, if IsCoprime P D then liou P else 0) =
      if IsCoprime p D then liou p * cleanSum D m else 0 := by
    rw [sum_filter_dvd_MD_eq hn hp hp.ne_zero]
    by_cases hc : IsCoprime p D
    · rw [ite_eq_left hc, cleanSum, mul_sum]
      refine sum_congr rfl fun P hP => ?_
      have ht : IsCoprime (p * P) D ↔ IsCoprime P D :=
        ⟨IsCoprime.of_mul_left_right,hc.mul_left⟩
      simp only [ht,liou_mul hp.ne_zero (mem_MD.mp hP).1.ne_zero, mul_ite,mul_zero]
    rw [ite_eq_right hc]
    exact sum_eq_zero fun P _ => ite_eq_right (fun h => hc (IsCoprime.of_mul_left_left h))
  rw [← hh,sum_filter,cleanSum,cleanSum,← sum_sub_distrib]
  refine sum_congr rfl fun P _ => ?_
  by_cases h : p ∣ P
  · have he : ¬IsCoprime P (p*D) := fun h' =>
      hi.coprime_iff_not_dvd.mp (IsCoprime.of_mul_right_left h').symm h
    rw [ite_eq_right he,ite_eq_left h,sub_self]
  have ht : IsCoprime P (p*D) ↔ IsCoprime P D :=
    ⟨IsCoprime.of_mul_right_right,(hi.coprime_iff_not_dvd.mpr h).symm.mul_right⟩
  simp only [ht,ite_eq_right h,sub_zero]

theorem clean_one (n : ℕ) : ‖(cleanSum 1 n : ℂ)‖ ≤ Real.sqrt ((3:ℝ)^(n+1)) := by
  apply Real.le_sqrt_of_sq_le
  simp only [cleanSum, isCoprime_one_right, ite_true]
  rw [liou_total, show Fintype.card Base = 3 from ZMod.card 3, Nat.cast_ofNat]
  split
  · rw [Int.cast_pow, Int.cast_ofNat, norm_pow, Complex.norm_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [Int.cast_neg, norm_neg, Int.cast_pow, Int.cast_ofNat, norm_pow, Complex.norm_ofNat,
      ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem clean_bound {D : Poly} (hd : D.Monic) {n : ℕ} (hn : D.natDegree ≤ n) :
    ‖(cleanSum D n : ℂ)‖ ≤ 3 ^ D.natDegree * Real.sqrt ((3:ℝ)^(n+1)) := by
  generalize hm : D.natDegree = m
  induction m using Nat.strong_induction_on generalizing D n with
  | ind m ih =>
    by_cases hu : IsUnit D
    · subst m
      rw [hd.eq_one_of_isUnit hu,natDegree_one,pow_zero,one_mul]
      exact clean_one _
    obtain ⟨p,hp,hi,Q,rfl⟩ := exists_monic_irreducible_factor D hu
    have hq := hp.of_mul_monic_left hd
    have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero
      (fun h => hi.not_isUnit ((hp.natDegree_eq_zero.mp h).symm ▸ isUnit_one))
    rw [natDegree_mul hp.ne_zero hq.ne_zero] at hm hn
    have hle : Q.natDegree < m := by omega
    have h₁ := ih _ hle hq (show Q.natDegree ≤ n by omega) rfl
    have h₂ := ih _ hle hq (show Q.natDegree ≤ n-p.natDegree by omega) rfl
    rw [clean_step hp hi (show n = (n-p.natDegree)+p.natDegree by omega),Int.cast_sub]
    apply (norm_sub_le _ _).trans
    have ht : ‖((if IsCoprime p Q then liou p * cleanSum Q (n-p.natDegree) else 0 : ℤ):ℂ)‖ ≤
        3 ^ Q.natDegree * Real.sqrt ((3:ℝ)^(n+1)) := by
      split
      · rw [Int.cast_mul,norm_mul,norm_liou,one_mul]
        exact h₂.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity))
      rw [Int.cast_zero,norm_zero]
      positivity
    apply (add_le_add h₁ ht).trans
    have ha := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show Q.natDegree+1 ≤ m by omega)
    rw [pow_succ] at ha
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ (3:ℝ)^Q.natDegree by positivity])
      (Real.sqrt_nonneg _)

theorem principal (g : Modulus) {n : ℕ} (l : ℕ) (hg : g.val.natDegree ≤ n) :
    ‖S (1 : Char g l) n‖ ^ 2 ≤ (3 : ℝ) ^ (n + 1 + 2*g.val.natDegree) := by
  have h : S (1 : Char g l) n = ↑(cleanSum g.val n) := by
    rw [S,cleanSum,Int.cast_sum]
    refine sum_congr rfl fun P hp => ?_
    by_cases hc : IsCoprime P g.val
    · rw [weight,ray_monic _ (mem_MD.mp hp).1 hc,MonoidHom.one_apply,Units.val_one,
        mul_one,ite_eq_left hc]
    rw [weight,ray_bad _ hc,mul_zero,ite_eq_right hc,Int.cast_zero]
  rw [h]
  apply (pow_le_pow_left₀ (norm_nonneg _) (clean_bound g.property hg) 2).trans
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_add, mul_comm g.val.natDegree, add_comm]

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open FqMonicThree FqMonicThree.TrueL FqMonicThree.RayApprox FqMonicThree.TracePolynomial
open FqMonicThree.Jet FqMonicThree.Twist GoldbachDesk.Hayes
open scoped Classical

namespace F3Chowla

variable (g : Modulus)

theorem recurrence_sq {l n : ℕ} (χ : Char g l) (hn : 0 < n) :
    (n : ℝ) * ‖S χ n‖ ^ 2 ≤ ∑ k ∈ Icc 1 n, ‖T χ k * S χ (n - k)‖ ^ 2 := by
  have hc := sum_mul_sq_le_sq_mul_sq (Icc 1 n) (fun _ => (1 : ℝ))
    (fun k => ‖T χ k * S χ (n - k)‖)
  simp only [one_mul, one_pow, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one] at hc
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : (0 : ℝ) < n)
  rw [← mul_assoc, ← sq, ← mul_pow, ← Complex.norm_natCast n, ← norm_mul, recurrence χ,
    Complex.norm_natCast]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hc

noncomputable def nonprincipal (l : ℕ) : Finset (Char g l) :=
  (chars g l).erase 1

theorem row_bound {n l k : ℕ} (B : ℝ) (hB : ∀ χ ∈ nonprincipal g l, ‖T χ k‖ ^ 2 ≤ B) (hb : 0 ≤ B) :
    ∑ χ ∈ nonprincipal g l, ‖T χ k * S χ (n - k)‖ ^ 2 ≤
      B * (volume g l * (3 : ℝ) ^ (n - k + (n - k - l))) := by
  calc
    _ ≤ ∑ χ ∈ nonprincipal g l, B * ‖S χ (n-k)‖ ^ 2 := by
        apply sum_le_sum
        intro χ hχ
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (hB _ hχ) (sq_nonneg _)
    _ ≤ ∑ χ ∈ chars g l, B * ‖S χ (n-k)‖ ^ 2 := by
        exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ =>
          mul_nonneg hb (sq_nonneg _))
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (spectral_upper g _ _) hb

theorem small_row {n r k : ℕ} (hr : r ≤ n) (hk : 0 < k) (hkr : k ≤ r) :
    ∑ χ ∈ nonprincipal g (n-r), ‖T χ k * S χ (n-k)‖ ^ 2 ≤
      volume g (n-r) * (3 : ℝ) ^ (n+r) := by
  have hm (χ : Char g (n-r)) (_ : χ ∈ nonprincipal g (n-r)) :
      ‖T χ k‖ ^ 2 ≤ ((3 : ℝ) ^ k) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (T_trivial χ hk) 2
  apply (row_bound g _ hm (sq_nonneg _)).trans
  rw [mul_left_comm, ← pow_mul, ← pow_add, show k*2 + (n-k + (n-k - (n-r))) = n+r by omega]

theorem long_row {n r k L : ℕ} (hg : g.val.natDegree ≤ r) (hr : r ≤ n) (hk : 0 < k) (hkn : k ≤ n)
    (hl : L ≤ r) (hlk : L ≤ k) :
    (3 : ℝ) ^ L * ∑ χ ∈ nonprincipal g (n-r), ‖T χ k * S χ (n-k)‖ ^ 2 ≤
      (volume g (n-r) * 3 ^ (n+r)) * (3 * (n : ℝ)) ^ 2 := by
  have hm (χ : Char g (n-r)) (hχ : χ ∈ nonprincipal g (n-r)) :
      ‖T χ k‖ ^ 2 ≤ (3 * (n : ℝ)) ^ 2 * (3 : ℝ) ^ k := by
    have hx : (g.val.natDegree:ℝ) + ((n-r : ℕ) : ℝ) + 2 * k ≤ 3 * (n : ℝ) := by exact_mod_cast
      (show g.val.natDegree+(n-r)+2*k ≤ 3*n by omega)
    have hy := (T_sqrt (mem_erase.mp hχ).1 hk).trans
      (mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg _))
    simpa only [mul_pow, Real.sq_sqrt (show 0 ≤ (3 : ℝ)^k by positivity)] using
      pow_le_pow_left₀ (norm_nonneg _) hy 2
  have he : L+k+(n-k + (n-k-(n-r))) ≤ n+r := by omega
  apply (mul_le_mul_of_nonneg_left (row_bound g _ hm (by positivity))
    (by positivity : (0 : ℝ) ≤ 3 ^ L)).trans
  have hz := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) he)
    (mul_nonneg (volume_pos g (n-r)).le (sq_nonneg (3 * (n : ℝ))))
  rw [pow_add, pow_add] at hz
  convert hz using 1 <;> ring

theorem sum_rows {n r L : ℕ} (hg : g.val.natDegree ≤ r) (hr : r ≤ n) (hl : L ≤ r) :
    (3 : ℝ) ^ L * ∑ k ∈ Icc 1 n, ∑ χ ∈ nonprincipal g (n-r), ‖T χ k * S χ (n-k)‖ ^ 2 ≤
      (volume g (n-r) * 3 ^ (n+r)) * (L * 3 ^ L + n * (3 * (n : ℝ)) ^ 2) := by
  let A := volume g (n-r) * (3 : ℝ) ^ (n+r)
  have ha : 0 ≤ A := mul_nonneg (volume_pos g _).le (by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ Icc 1 n, ((if k ≤ L then A * 3 ^ L else 0) + A * (3 * (n : ℝ)) ^ 2) := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hk1,hkn⟩ := mem_Icc.mp hk
      by_cases h : k ≤ L
      · rw [ite_eq_left h, mul_comm A]
        exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (small_row g hr hk1 (h.trans hl))
          (by positivity)) (mul_nonneg ha (sq_nonneg _))
      · rw [ite_eq_right h, zero_add]
        exact long_row g hg hr hk1 hkn hl (by omega)
    _ = _ := by
      have hf : (Icc 1 n).filter (fun k => k ≤ L) = Icc 1 L := by
        ext k
        rw [mem_filter, mem_Icc, mem_Icc]
        omega
      rw [sum_add_distrib, ← sum_filter, hf, sum_const, sum_const, Nat.card_Icc,
        Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul]
      dsimp [A]
      ring

theorem nonprincipal_bound {n r L : ℕ} (hg : g.val.natDegree ≤ r) (hn : 0 < n) (hr : r ≤ n) (hl : L ≤ r) :
    (3 : ℝ) ^ L * (n * ∑ χ ∈ nonprincipal g (n-r), ‖S χ n‖ ^ 2) ≤
      (volume g (n-r) * 3 ^ (n+r)) * (L * 3 ^ L + n * (3 * (n : ℝ)) ^ 2) := by
  apply le_trans _ (sum_rows g hg hr hl)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum, sum_comm (s := Icc 1 n)]
  exact sum_le_sum fun χ _ => recurrence_sq g χ hn

theorem short_interval {n r L : ℕ} (hn : 0 < n) (hr : r ≤ n) (hl : L + 2*g.val.natDegree ≤ r) :
    (3 : ℝ) ^ L * (n * (restricted g n r : ℝ)) ≤
      3 ^ (n+r) * (L * 3 ^ L + n * ((3 * (n : ℝ)) ^ 2 + 3)) := by
  have hc : (3 : ℝ) ^ L * (n * ‖S (1 : Char g (n-r)) n‖ ^ 2) ≤
      (volume g (n-r) * 3 ^ (n+r)) * (n * 3) := by
    calc
      _ ≤ (3 : ℝ) ^ L * (n * 3 ^ (n+1+2*g.val.natDegree)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (principal g (n-r) (by omega)) (by positivity)) (by positivity)
      _ = 3 ^ (n + (L + 2*g.val.natDegree)) * ((n : ℝ) * 3) := by
        simp only [pow_add,pow_one]
        ring
      _ ≤ 3 ^ (n+r) * ((n : ℝ) * 3) := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
          (Nat.add_le_add_left hl _)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (volume_ge_one g _))
        (by positivity)
  have h := add_le_add (nonprincipal_bound g (L:=L) (by omega) hn hr (by omega)) hc
  rw [← mul_add, ← mul_add, nonprincipal, sum_erase_add _ _ (mem_chars 1),
    parseval, Nat.sub_sub_self hr, ← mul_add] at h
  apply le_of_mul_le_mul_left _ (volume_pos g (n-r))
  convert h using 1 <;> ring

end F3Chowla

end
