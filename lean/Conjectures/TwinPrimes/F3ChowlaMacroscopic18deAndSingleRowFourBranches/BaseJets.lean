import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Chebyshev
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseProgress
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseWeights
import Mathlib.Tactic.FinCases

/- Task02Jets -/
/- BandCauchy -/
namespace Chowla02

open Finset

variable {X Y : Type*} {S : Finset X} {B : Finset Y}

/-- Cauchy–Schwarz for the uniform mean of a complex-valued function. -/
theorem band_mean_sq (hS : S.Nonempty) (F : X → ℂ) :
    ‖(S.card : ℂ)⁻¹ * ∑ x ∈ S, F x‖ ^ 2 ≤
      (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖F x‖ ^ 2 := by
  have hs : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, sq ((S.card : ℝ)⁻¹), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hs.le)
  apply (inv_mul_le_iff₀ hs).mpr
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S F) 2).trans sq_sum_le_card_mul_sum_sq

/-- Enlarging a second moment to the full box costs the box-to-sample ratio
and the maximum multiplicity of the map into the box. -/
theorem band_cauchy_fibers [DecidableEq Y] (hS : S.Nonempty) (g : X → Y)
    (hg : Set.MapsTo g S B) (k : ℕ)
    (hk : ∀ y ∈ B, (S.filter fun x => g x = y).card ≤ k) (f : Y → ℂ) :
    ‖(S.card : ℂ)⁻¹ * ∑ x ∈ S, f (g x)‖ ^ 2 ≤
      (k : ℝ) * ((B.card : ℝ) / S.card * ((B.card : ℝ)⁻¹ * ∑ y ∈ B, ‖f y‖ ^ 2)) := by
  have hB : B.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨g x, hg hx⟩
  have hb : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hB).ne'
  have hsmall : ∑ x ∈ S, ‖f (g x)‖ ^ 2 ≤ (k : ℝ) * ∑ y ∈ B, ‖f y‖ ^ 2 := by
    have hm : ∀ x ∈ S, g x ∈ B := fun _ hx => hg hx
    rw [← sum_fiberwise_of_maps_to' hm (fun y => ‖f y‖ ^ 2), mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk y hy)) (sq_nonneg _)
  have hnorm (v : ℝ) : (B.card : ℝ) / S.card * ((B.card : ℝ)⁻¹ * v) =
      (S.card : ℝ)⁻¹ * v := by
    rw [div_eq_mul_inv, mul_comm (B.card : ℝ), mul_assoc, mul_inv_cancel_left₀ hb]
  refine (band_mean_sq hS (fun x => f (g x))).trans ?_
  rw [hnorm, mul_left_comm (k : ℝ)]
  exact mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- A parametrization injective on the chosen sample has multiplicity at most one. -/
theorem band_cauchy (hS : S.Nonempty) (g : X → Y)
    (hg : Set.MapsTo g S B) (hi : Set.InjOn g S) (f : Y → ℂ) :
    ‖(S.card : ℂ)⁻¹ * ∑ x ∈ S, f (g x)‖ ^ 2 ≤
      (B.card : ℝ) / S.card * ((B.card : ℝ)⁻¹ * ∑ y ∈ B, ‖f y‖ ^ 2) := by
  classical
  have hk (y : Y) (_hy : y ∈ B) : (S.filter fun x => g x = y).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    obtain ⟨hxs, hxg⟩ := mem_filter.mp hx
    obtain ⟨hzs, hzg⟩ := mem_filter.mp hz
    exact hi hxs hzs (hxg.trans hzg.symm)
  simpa only [Nat.cast_one, one_mul] using band_cauchy_fibers hS g hg 1 hk f

end Chowla02

/- JetRank -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {Q : R3}

/-- For a separable modulus the two simultaneous congruences are
equivalent to a single congruence modulo its square. -/
theorem jet_zero_iff_sq (hc : IsCoprime Q (derivative Q)) (f : R3) :
    Q ∣ f ∧ Q ∣ derivative f ↔ Q^2 ∣ f := by
  constructor
  · rintro ⟨⟨z, rfl⟩, hd⟩
    rw [derivative_mul] at hd
    have ht : Q ∣ derivative Q * z := by
      simpa only [add_sub_cancel_right] using dvd_sub hd (dvd_mul_right Q (derivative z))
    rw [sq]
    exact mul_dvd_mul (dvd_refl Q) (hc.dvd_of_dvd_mul_left ht)
  · rintro ⟨z, rfl⟩
    rw [sq, mul_assoc]
    refine ⟨dvd_mul_right _ _, ?_⟩
    rw [derivative_mul]
    exact dvd_add ((dvd_mul_right Q z).mul_left _) (dvd_mul_right Q _)

abbrev JetSpace (Q : R3) := V3 Q.natDegree × V3 Q.natDegree

noncomputable def oneJet (hQ : Q.Monic) : R3 →ₗ[ZMod 3] JetSpace Q :=
  (residue3 hQ).prod ((residue3 hQ).comp derivative)

theorem oneJet_zero_iff (hQ : Q.Monic) (hc : IsCoprime Q (derivative Q)) (f : R3) :
    oneJet hQ f = 0 ↔ Q^2 ∣ f := by
  change (residue3 hQ f, residue3 hQ (derivative f)) = ((0,0) : JetSpace Q) ↔ _
  rw [Prod.ext_iff, ← jet_zero_iff_sq hc f]
  exact and_congr (residue3_zero hQ _) (residue3_zero hQ _)

theorem oneJet_inj (hQ : Q.Monic) (hc : IsCoprime Q (derivative Q))
    {m : ℕ} (hm : m ≤ 2*Q.natDegree) :
    Function.Injective (fun x : V3 m => oneJet hQ x.val) := by
  intro x y he
  have hd : Q^2 ∣ x.val - y.val :=
    (oneJet_zero_iff hQ hc _).mp (by rw [map_sub, sub_eq_zero]; exact he)
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  have hlow := natDegree_le_of_dvd hd hn
  rw [natDegree_pow] at hlow
  have hhi := (natDegree_lt_iff_degree_lt hn).mpr
    (mem_degreeLT.mp ((degreeLT (ZMod 3) m).sub_mem x.property y.property))
  omega

/-- Count the annihilating frequencies in the actual four-coordinate
jet space, even when the input boxes are shorter than the modulus. -/
theorem doubleJet_annihilator [Fintype (V3 Q.natDegree)]
    (hQ : Q.Monic) (hc : IsCoprime Q (derivative Q)) (m n : ℕ)
    (S : Finset (AddChar (JetSpace Q × JetSpace Q) ℂ))
    (hs : ∀ χ ∈ S, ∀ x y : R3, x.degree < ↑m → y.degree < ↑n →
      χ (oneJet hQ x, oneJet hQ y) = 1) :
    S.card ≤ 3^((2*Q.natDegree - m) + (2*Q.natDegree - n)) := by
  let u := min m (2*Q.natDegree)
  let v := min n (2*Q.natDegree)
  let _ := boxFintype u
  let _ := boxFintype v
  let f : V3 u × V3 v → JetSpace Q × JetSpace Q :=
    fun z => (oneJet hQ z.1.val, oneJet hQ z.2.val)
  have hi : Function.Injective f := by
    intro a b he
    exact Prod.ext (oneJet_inj hQ hc (min_le_right m _) (congrArg Prod.fst he))
      (oneJet_inj hQ hc (min_le_right n _) (congrArg Prod.snd he))
  let T := univ.image f
  have htriv : ∀ χ ∈ S, ∀ x ∈ T, χ x = 1 := by
    intro χ hχ x hx
    obtain ⟨z, _, rfl⟩ := mem_image.mp hx
    exact hs χ hχ _ _ ((mem_degreeLT.mp z.1.property).trans_le
      (Nat.cast_le.mpr (min_le_left _ _))) ((mem_degreeLT.mp z.2.property).trans_le
      (Nat.cast_le.mpr (min_le_left _ _)))
  have h := annihilator_card_mul T S (univ_nonempty.image f) htriv
  unfold T at h
  rw [card_image_of_injective _ hi, card_univ] at h
  simp only [JetSpace, Fintype.card_prod, degreeLT_card_three, ← pow_add] at h
  apply (Nat.mul_le_mul_right_iff (show 0 < 3^(u+v) by positivity)).mp
  rw [← pow_add]
  convert h using 2
  unfold u v
  omega

end Chowla02

/- JetPack -/
namespace Chowla02
open Polynomial

variable {m n : ℕ} {Q : R3}

/-- Pack the three components by the characteristic-three Frobenius. -/
noncomputable def pack3Linear (m : ℕ) : (Fin 3 → V3 m) →ₗ[ZMod 3] R3 :=
  let cube : R3 →ₗ[ZMod 3] R3 :=
    (frobenius R3 3).toAddMonoidHom.toZModLinearMap 3
  let coord (i : Fin 3) : (Fin 3 → V3 m) →ₗ[ZMod 3] R3 :=
    cube.comp ((degreeLT (ZMod 3) m).subtype.comp (LinearMap.proj i))
  coord 0 + (LinearMap.mulLeft (ZMod 3) (X : R3)).comp (coord 1) +
    (LinearMap.mulLeft (ZMod 3) ((X : R3)^2)).comp (coord 2)

theorem pack3Linear_apply (b : Fin 3 → V3 m) :
    pack3Linear m b = pack3 (b 0).val (b 1).val (b 2).val := rfl

/-- Value and first Hasse derivative reduced modulo a monic polynomial. -/
noncomputable def jetPackOne (m : ℕ) (hQ : Q.Monic) :
    (Fin 3 → V3 m) →ₗ[ZMod 3] (V3 Q.natDegree × V3 Q.natDegree) :=
  ((residue3 hQ).prod ((residue3 hQ).comp (hasseDeriv 1))).comp (pack3Linear m)

theorem jetPackOne_apply (hQ : Q.Monic) (b : Fin 3 → V3 m) :
    jetPackOne m hQ b =
      let l := pack3 (b 0).val (b 1).val (b 2).val
      (residue3 hQ l, residue3 hQ (hasseDeriv 1 l)) := rfl

/-- Simultaneous first jets of the two packed polynomials. -/
noncomputable def jetPack (m n : ℕ) (hQ : Q.Monic) :
    ((Fin 3 → V3 m) × (Fin 3 → V3 n)) →ₗ[ZMod 3]
      ((V3 Q.natDegree × V3 Q.natDegree) × (V3 Q.natDegree × V3 Q.natDegree)) :=
  (jetPackOne m hQ).prodMap (jetPackOne n hQ)

theorem jetPack_apply (hQ : Q.Monic) (b : Fin 3 → V3 m) (c : Fin 3 → V3 n) :
    jetPack m n hQ (b, c) =
      let l := pack3 (b 0).val (b 1).val (b 2).val
      let k := pack3 (c 0).val (c 1).val (c 2).val
      ((residue3 hQ l, residue3 hQ (hasseDeriv 1 l)),
       (residue3 hQ k, residue3 hQ (hasseDeriv 1 k))) := rfl

theorem jetPack_domain_card (m n : ℕ) [Fintype (V3 m)] [Fintype (V3 n)] :
    Fintype.card ((Fin 3 → V3 m) × (Fin 3 → V3 n)) = 3 ^ (3*m + 3*n) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    degreeLT_card_three, degreeLT_card_three, ← pow_mul, ← pow_mul, ← pow_add,
    Nat.mul_comm m 3, Nat.mul_comm n 3]

theorem jetPack_codomain_card (d : ℕ) [Fintype (V3 d)] :
    Fintype.card ((V3 d × V3 d) × (V3 d × V3 d)) = 3 ^ (4*d) := by
  simp only [Fintype.card_prod, degreeLT_card_three, ← pow_add]
  congr 1
  omega

end Chowla02

/- PackBox -/
namespace Chowla02
open Polynomial

/-- The first two derivatives recover the third and then the second
coordinate. The remaining cube determines the first coordinate. -/
theorem pack3_injective {a b c a' b' c' : R3} (h : pack3 a b c = pack3 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have dcube (z : R3) : derivative (z ^ 3) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero (ZMod 3) 3, map_zero, zero_mul, zero_mul]
  have dx2 : derivative ((X : R3) ^ 2) = -X := by
    rw [derivative_sq, derivative_X, mul_one, show (2 : ZMod 3) = -1 by decide,
      map_neg, map_one, neg_one_mul]
  have diff (u v w : R3) : derivative (pack3 u v w) = v ^ 3 - X * w ^ 3 := by
    simp [pack3, derivative_mul, dcube, dx2, sub_eq_add_neg]
  have h₁ := congrArg derivative h
  rw [diff, diff] at h₁
  have h₂ := congrArg derivative h₁
  simp only [map_sub, dcube, derivative_mul, derivative_X, one_mul, mul_zero, add_zero,
    zero_sub, neg_inj] at h₂
  have hc : c = c' := frobenius_inj R3 3 h₂
  subst c'
  have hb : b = b' := frobenius_inj R3 3 (sub_left_inj.mp h₁)
  subst b'
  unfold pack3 at h
  exact ⟨frobenius_inj R3 3 (add_right_cancel (add_right_cancel h)), rfl, rfl⟩

theorem pack3_mem {m : ℕ} (a b c : V3 m) :
    pack3 a.val b.val c.val ∈ V3 (3*m) := by
  have hterm (i : ℕ) (hi : i < 3) (z : V3 m) :
      (X : R3) ^ i * z.val ^ 3 ∈ V3 (3*m) := by
    by_cases hz : z.val = 0
    · simp only [hz, zero_pow (by decide : 3 ≠ 0), mul_zero]
      exact (V3 _).zero_mem
    have hd : z.val.natDegree < m :=
      (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp z.property)
    apply mem_degreeLT.mpr
    apply (natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero i X_ne_zero)
      (pow_ne_zero 3 hz))).mp
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow]
    have hp : (z.val ^ 3).natDegree ≤ 3 * z.val.natDegree := natDegree_pow_le
    omega
  unfold pack3
  refine (V3 _).add_mem ((V3 _).add_mem ?_ ?_) (hterm 2 (by decide) c)
  · simpa only [pow_zero, one_mul] using hterm 0 (by decide) a
  · simpa only [pow_one] using hterm 1 (by decide) b

noncomputable def pack3_box (m : ℕ) (b : Fin 3 → V3 m) : V3 (3*m) :=
  ⟨pack3 (b 0).val (b 1).val (b 2).val, pack3_mem (b 0) (b 1) (b 2)⟩

theorem pack3_box_bijective (m : ℕ) : Function.Bijective (pack3_box m) := by
  let _ := boxFintype m
  let _ := boxFintype (3*m)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b h
    obtain ⟨h₀, h₁, h₂⟩ := pack3_injective (a := (a 0).val) (b := (a 1).val)
      (c := (a 2).val) (a' := (b 0).val) (b' := (b 1).val) (c' := (b 2).val)
      (congrArg Subtype.val h)
    funext i
    fin_cases i
    · exact Subtype.ext h₀
    · exact Subtype.ext h₁
    · exact Subtype.ext h₂
  · unfold V3
    rw [Fintype.card_fun, Fintype.card_fin, degreeLT_card_three, degreeLT_card_three,
      ← pow_mul, mul_comm m 3]

theorem pack3_box_surj (m : ℕ) (f : V3 (3*m)) :
    ∃ b : Fin 3 → V3 m, pack3 (b 0).val (b 1).val (b 2).val = f.val := by
  obtain ⟨b, hb⟩ := (pack3_box_bijective m).2 f
  exact ⟨b, congrArg Subtype.val hb⟩

end Chowla02

/- JetCompletion -/
namespace Chowla02

open Finset
open scoped Classical

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- Our normalized transform uses the positive character. The minus
sign therefore occurs in the coefficient in Fourier inversion. -/
theorem coeffHat_inverse (f : H → ℂ) (y : H) :
    f y = ∑ η : AddChar H ℂ, η y * coeffHat f (-η) := by
  have hc : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  symm
  calc
    _ = (Fintype.card H : ℂ)⁻¹ * ∑ η : AddChar H ℂ, ∑ z : H, η (y - z) * f z := by
      rw [mul_sum]
      refine sum_congr rfl fun η _ => ?_
      rw [coeffHat, mul_left_comm]
      simp only [mul_sum, sub_eq_add_neg, AddChar.neg_apply, η.map_add_eq_mul, mul_assoc]
    _ = f y := by
      rw [sum_comm]
      simp_rw [← sum_mul, AddChar.sum_apply_eq_ite, sub_eq_zero]
      rw [sum_eq_single y]
      · rw [ite_eq_left rfl, inv_mul_cancel_left₀ hc]
      · intro z _ hz
        simp [Ne.symm hz]
      · intro hy
        exact (hy (mem_univ y)).elim

/-- Finite Poisson summation on an affine image. The dual condition
automatically accounts for maps that are not surjective. -/
theorem coeffHat_affine (A : G →+ H) (f : H → ℂ) (b : H) (χ : AddChar G ℂ) :
    coeffHat (fun x => f (A x + b)) χ =
      ∑ η : AddChar H ℂ, if χ + η.compAddMonoidHom A = 0
        then η b * coeffHat f (-η) else 0 := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, ∑ η : AddChar H ℂ,
          (χ + η.compAddMonoidHom A) x * (η b * coeffHat f (-η)) := by
      rw [coeffHat]
      refine congrArg ((Fintype.card G : ℂ)⁻¹ * ·) (sum_congr rfl fun x _ => ?_)
      rw [coeffHat_inverse f (A x + b), mul_sum]
      refine sum_congr rfl fun η _ => ?_
      rw [AddChar.add_apply, AddChar.compAddMonoidHom_apply, η.map_add_eq_mul]
      simp only [mul_assoc]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun η _ => ?_
      rw [← sum_mul, AddChar.sum_eq_ite]
      split
      · rw [inv_mul_cancel_left₀ hc]
      · rw [zero_mul, mul_zero]

theorem coeffHat_comp (A : G →+ H) (f : H → ℂ) (χ : AddChar G ℂ) :
    coeffHat (fun x => f (A x)) χ =
      ∑ η : AddChar H ℂ, if χ + η.compAddMonoidHom A = 0 then coeffHat f (-η) else 0 := by
  simpa only [add_zero, AddChar.map_zero_eq_one, one_mul] using coeffHat_affine A f 0 χ

theorem norm_coeffHat_affine_le (A : G →+ H) (f : H → ℂ) (b : H) (χ : AddChar G ℂ) :
    ‖coeffHat (fun x => f (A x + b)) χ‖ ≤
      ∑ η : AddChar H ℂ with χ + η.compAddMonoidHom A = 0, ‖coeffHat f (-η)‖ := by
  rw [coeffHat_affine, ← sum_filter]
  refine (norm_sum_le _ _).trans ?_
  exact sum_le_sum fun η _ => by rw [norm_mul, η.norm_apply, one_mul]

theorem norm_coeffHat_comp_le (A : G →+ H) (f : H → ℂ) (χ : AddChar G ℂ) :
    ‖coeffHat (fun x => f (A x)) χ‖ ≤
      ∑ η : AddChar H ℂ with χ + η.compAddMonoidHom A = 0, ‖coeffHat f (-η)‖ := by
  simpa only [add_zero] using norm_coeffHat_affine_le A f 0 χ

theorem norm_coeffHat_affine_bound (A : G →+ H) (f : H → ℂ) (b : H) (χ : AddChar G ℂ)
    {B : ℝ} (hB : ∀ η : AddChar H ℂ, χ + η.compAddMonoidHom A = 0 → ‖coeffHat f (-η)‖ ≤ B) :
    ‖coeffHat (fun x => f (A x + b)) χ‖ ≤
      ((univ.filter fun η : AddChar H ℂ => χ + η.compAddMonoidHom A = 0).card : ℝ) * B := by
  refine (norm_coeffHat_affine_le A f b χ).trans ?_
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun η hη => hB η (mem_filter.mp hη).2

end Chowla02

/- JetPoisson -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {Q : R3} {m n : ℕ} [Fintype (V3 Q.natDegree)]

abbrev JetBox (m n : ℕ) := (Fin 3 → V3 m) × (Fin 3 → V3 n)
abbrev JetPair (Q : R3) := JetSpace Q × JetSpace Q

/-- Compatible frequencies form a translate of the annihilator or the empty set. -/
theorem jet_lifts_card [Fintype (V3 m)] [Fintype (V3 n)] (hQ : Q.Monic) (hc : IsCoprime Q (derivative Q))
    (χ : AddChar (JetBox m n) ℂ)
    (S : Finset (AddChar (JetPair Q) ℂ))
    (hS : ∀ η ∈ S, χ + η.compAddMonoidHom (jetPack m n hQ).toAddMonoidHom = 0) :
    S.card ≤ 3^((2*Q.natDegree - 3*m) + (2*Q.natDegree - 3*n)) := by
  rcases S.eq_empty_or_nonempty with he | ⟨η₀, h₀⟩
  · simp [he]
  let T := S.image (fun η => η - η₀)
  have hinj : Function.Injective (fun η => η - η₀) := fun _ _ h => sub_left_inj.mp h
  rw [← card_image_of_injective S hinj]
  apply doubleJet_annihilator hQ hc (3*m) (3*n) T
  intro θ hθ x y hx hy
  obtain ⟨η, hη, rfl⟩ := mem_image.mp hθ
  obtain ⟨b, hb⟩ := pack3_box_surj m ⟨x, mem_degreeLT.mpr hx⟩
  obtain ⟨c, hc'⟩ := pack3_box_surj n ⟨y, mem_degreeLT.mpr hy⟩
  have heq := DFunLike.congr_fun ((hS η hη).trans (hS η₀ h₀).symm) (b,c)
  rw [AddChar.add_apply, AddChar.add_apply] at heq
  have hne : χ (b,c) ≠ 0 := by
    intro hz
    have hno := χ.norm_apply (b,c)
    simp [hz] at hno
  have ha := mul_left_cancel₀ hne heq
  change η (jetPack m n hQ (b,c)) = η₀ (jetPack m n hQ (b,c)) at ha
  change pack3 _ _ _ = x at hb
  change pack3 _ _ _ = y at hc'
  rw [jetPack_apply] at ha
  simp only [hb, hc', hasseDeriv_one] at ha
  have he : η (oneJet hQ x, oneJet hQ y) = η₀ (oneJet hQ x, oneJet hQ y) := ha
  rw [sub_eq_add_neg, AddChar.add_apply, he, ← AddChar.add_apply, add_neg_cancel]
  rfl

/-- Complete an affine function of four jets with any input character. -/
theorem jet_poisson_bound [Fintype (V3 m)] [Fintype (V3 n)]
    (hQ : Q.Monic) (hc : IsCoprime Q (derivative Q))
    (χ : AddChar (JetBox m n) ℂ) (f : JetPair Q → ℂ) (b : JetPair Q)
    {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ η : AddChar (JetPair Q) ℂ,
      χ + η.compAddMonoidHom (jetPack m n hQ).toAddMonoidHom = 0 → ‖coeffHat f (-η)‖ ≤ B) :
    ‖coeffHat (fun x => f (jetPack m n hQ x + b)) χ‖ ≤
      (3:ℝ)^((2*Q.natDegree - 3*m) + (2*Q.natDegree - 3*n)) * B := by
  refine (norm_coeffHat_affine_bound (jetPack m n hQ).toAddMonoidHom f b χ hf).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hb
  let S := univ.filter fun η : AddChar (JetPair Q) ℂ =>
    χ + η.compAddMonoidHom (jetPack m n hQ).toAddMonoidHom = 0
  have h := jet_lifts_card hQ hc χ S (fun _ h => (mem_filter.mp h).2)
  exact_mod_cast h

end Chowla02

/- ValueMode -/
namespace Chowla02
open Finset CubicJet

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Unnormalized coefficient at a frequency supported on L alone.
Coordinates (a,b,c,d) stand for (L,K,L',K'). -/
noncomputable def valueMode (ψ : AddChar K ℂ) (z α : K) : ℂ :=
  ∑ a : K, ∑ b : K, ∑ c : K, ∑ d : K,
    if a*d-c*b ≠ 0 then ψ (z*a/(a*d-c*b)^2 + α*a) else 0

theorem nz_card_complex (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    ((nz K).card : ℂ) = Fintype.card K - (1:ℂ) := by
  have he : nz K = univ.erase (0 : K) := by ext; simp [nz]
  rw [he, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

theorem valueMode_split (ψ : AddChar K ℂ) (z α : K) :
    valueMode ψ z α = (Fintype.card K : ℂ) * (Fintype.card K - 1)^2 +
      (Fintype.card K : ℂ)^2 * ∑ u ∈ nz K, ∑ a ∈ nz K, ψ ((z/u^2 + α)*a) := by
  let q : ℂ := Fintype.card K
  let f (a b c d : K) : ℂ :=
    if a*d-c*b ≠ 0 then ψ (z*a/(a*d-c*b)^2 + α*a) else 0
  have hzero : (∑ b, ∑ c, ∑ d, f 0 b c d) = q * (q - 1)^2 := by
    have he (b c d : K) : f 0 b c d =
        (if b ≠ 0 then (1:ℂ) else 0) * (if c ≠ 0 then (1 : ℂ) else 0) := by
      by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [f, hb, hc]
    have hs : (∑ x : K, if x ≠ 0 then (1:ℂ) else 0) = q - 1 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact nz_card_complex K
    simp only [he, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul, hs]
    unfold q
    ring
  have hrow (a : K) (ha : a ∈ nz K) (b c : K) :
      ∑ d, f a b c d = ∑ u ∈ nz K, ψ ((z/u^2 + α)*a) := by
    have ha0 : a ≠ 0 := (mem_filter.mp ha).2
    let e := (Equiv.mulLeft₀ a ha0).trans (Equiv.subRight (c*b))
    rw [nz, sum_filter]
    conv_rhs => rw [← Equiv.sum_comp e]
    apply sum_congr rfl
    intro d _
    change f a b c d = if a*d-c*b ≠ 0 then ψ ((z/(a*d-c*b)^2+α)*a) else 0
    unfold f
    split
    · congr 1
      ring
    · rfl
  rw [valueMode, ← add_sum_erase _ _ (mem_univ (0:K))]
  have he : univ.erase (0 : K) = nz K := by ext; simp [nz]
  rw [he, sum_comm (f := fun u a => ψ ((z/u^2 + α)*a)), mul_sum]
  refine congrArg₂ (· + ·) hzero (sum_congr rfl fun a ha => ?_)
  change (∑ b, ∑ c, ∑ d, f a b c d) = _
  simp_rw [hrow a ha]
  rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, sq, mul_assoc]

/-- A value-only frequency can resonate with both roots of z/u² + α.
Orthogonality on the derivative fiber does not yield a linear constraint. -/
theorem valueMode_exact (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (z α : K) :
    valueMode ψ z α =
      (Fintype.card K : ℂ)^3 * ((nz K).filter fun u => z/u^2 + α = 0).card -
        (Fintype.card K : ℂ) * (Fintype.card K - 1) := by
  have he (u : K) (_ : u ∈ nz K) : (∑ a ∈ nz K, ψ ((z/u^2 + α)*a)) =
      (if z/u^2 + α = 0 then (Fintype.card K : ℂ) else 0) - 1 := by
    by_cases h : z/u^2 + α = 0
    · simp [h, nz_card_complex]
    · rw [ite_eq_right h, zero_sub]
      exact unpunct ψ hp _ (Equiv.mulLeft₀ _ h).bijective (by simp)
  rw [valueMode_split, sum_congr rfl he, sum_sub_distrib, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, nz_card_complex]
  ring

theorem valueMode_resonance (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (hK : ringChar K = 3) :
    valueMode ψ 1 (-1) =
      2 * (Fintype.card K : ℂ)^3 - Fintype.card K * ((Fintype.card K : ℂ) - 1) := by
  let _ : CharP K 3 := ringChar.of_eq hK
  have hn : (1 : K) ≠ -1 := by
    intro h
    have he : (2:K) = 0 := by linear_combination h
    have h3 := CharP.cast_eq_zero K 3
    norm_num at h3
    have hz : (1 : K) = 0 := by linear_combination h3 - he
    exact one_ne_zero hz
  have hr : ((nz K).filter fun u => 1/u^2 + -1 = 0) = {1, -1} := by
    ext u
    by_cases hu : u = 0
    · simp [hu, nz]
    simp only [mem_filter, nz, mem_univ, hu, ne_eq, not_false_eq_true,
      true_and, mem_insert, mem_singleton, ← sub_eq_add_neg, sub_eq_zero,
      div_eq_iff (pow_ne_zero 2 hu), one_mul]
    rw [eq_comm, ← one_pow 2 (M := K), sq_eq_sq_iff_eq_or_eq_neg, one_pow]
  rw [valueMode_exact ψ hp, hr, card_pair hn, Nat.cast_ofNat, mul_comm _ (2 : ℂ)]

/-- In particular the suggested 4/q² normalized bound fails even for
arbitrarily large residue fields of characteristic three. -/
theorem valueMode_large (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (hK : ringChar K = 3)
    (hq : 3 ≤ Fintype.card K) :
    4 * (Fintype.card K : ℝ)^2 < ‖valueMode ψ 1 (-1)‖ := by
  rw [valueMode_resonance ψ hp hK]
  apply lt_of_lt_of_le _ (Complex.re_le_norm _)
  let q : ℝ := Fintype.card K
  have hq' : 3 ≤ q := by unfold q; exact_mod_cast hq
  have ht : 4*q^2 < 2*q^3-q*(q-1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq') (sq_nonneg q)]
  have hcast : 2 * (Fintype.card K : ℂ)^3 - Fintype.card K * ((Fintype.card K : ℂ) - 1) =
      ((2*q^3-q*(q-1) : ℝ) : ℂ) := by unfold q; push_cast; rfl
  rw [hcast, Complex.ofReal_re]
  exact ht

end Chowla02

/- MixedJet -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {A B : R3}

abbrev MixedJet (A B : R3) := V3 A.natDegree × JetSpace B

/-- Weak local frequencies only see the value modulo A. Ordinary
local frequencies see both the value and derivative modulo B. -/
noncomputable def mixedJet (hA : A.Monic) (hB : B.Monic) :
    R3 →ₗ[ZMod 3] MixedJet A B := (residue3 hA).prod (oneJet hB)

theorem mixedJet_zero_iff (hA : A.Monic) (hB : B.Monic)
    (hab : IsCoprime A B) (hc : IsCoprime B (derivative B)) (f : R3) :
    mixedJet hA hB f = 0 ↔ A * B^2 ∣ f := by
  change (residue3 hA f, oneJet hB f) = ((0,0) : MixedJet A B) ↔ _
  rw [Prod.ext_iff]
  change residue3 hA f = 0 ∧ oneJet hB f = 0 ↔ _
  rw [residue3_zero, oneJet_zero_iff hB hc]
  have hAB : IsCoprime A (B^2) := hab.pow_right
  exact ⟨fun h => hAB.mul_dvd h.1 h.2,
    fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩

theorem mixedJet_inj (hA : A.Monic) (hB : B.Monic) (hab : IsCoprime A B)
    (hc : IsCoprime B (derivative B)) {m : ℕ} (hm : m ≤ A.natDegree + 2*B.natDegree) :
    Function.Injective (fun x : V3 m => mixedJet hA hB x.val) := by
  intro x y he
  have hd : A * B^2 ∣ x.val - y.val :=
    (mixedJet_zero_iff hA hB hab hc _).mp (by rw [map_sub, sub_eq_zero]; exact he)
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  have hlow := natDegree_le_of_dvd hd hn
  rw [natDegree_mul hA.ne_zero (pow_ne_zero 2 hB.ne_zero), natDegree_pow] at hlow
  have hhi := (natDegree_lt_iff_degree_lt hn).mpr
    (mem_degreeLT.mp ((degreeLT (ZMod 3) m).sub_mem x.property y.property))
  omega

variable [Fintype (V3 A.natDegree)] [Fintype (V3 B.natDegree)]

theorem mixedJet_annihilator (hA : A.Monic) (hB : B.Monic)
    (hab : IsCoprime A B) (hc : IsCoprime B (derivative B)) (m n : ℕ)
    (S : Finset (AddChar (MixedJet A B × MixedJet A B) ℂ))
    (hs : ∀ χ ∈ S, ∀ x y : R3, x.degree < ↑m → y.degree < ↑n →
      χ (mixedJet hA hB x, mixedJet hA hB y) = 1) :
    S.card ≤ 3^((A.natDegree + 2*B.natDegree - m) + (A.natDegree + 2*B.natDegree - n)) := by
  let u := min m (A.natDegree + 2*B.natDegree)
  let v := min n (A.natDegree + 2*B.natDegree)
  let _ := boxFintype u
  let _ := boxFintype v
  let f : V3 u × V3 v → MixedJet A B × MixedJet A B :=
    fun z => (mixedJet hA hB z.1.val, mixedJet hA hB z.2.val)
  have hi : Function.Injective f := by
    intro a b he
    exact Prod.ext (mixedJet_inj hA hB hab hc (min_le_right m _) (congrArg Prod.fst he))
      (mixedJet_inj hA hB hab hc (min_le_right n _) (congrArg Prod.snd he))
  let T := univ.image f
  have htriv : ∀ χ ∈ S, ∀ x ∈ T, χ x = 1 := by
    intro χ hχ x hx
    obtain ⟨z, _, rfl⟩ := mem_image.mp hx
    exact hs χ hχ _ _ ((mem_degreeLT.mp z.1.property).trans_le
      (Nat.cast_le.mpr (min_le_left _ _))) ((mem_degreeLT.mp z.2.property).trans_le
      (Nat.cast_le.mpr (min_le_left _ _)))
  have h := annihilator_card_mul T S (univ_nonempty.image f) htriv
  unfold T at h
  rw [card_image_of_injective _ hi, card_univ] at h
  simp only [MixedJet, JetSpace, Fintype.card_prod, degreeLT_card_three, ← pow_add] at h
  apply (Nat.mul_le_mul_right_iff (show 0 < 3^(u+v) by positivity)).mp
  rw [← pow_add]
  convert h using 2
  unfold u v
  omega


/-- The weaker saving 3^(-t) in place of 3^(-d) costs no extra
power after counting the nontrivial annihilator at level t. -/
theorem mixed_count_budget {t d m n c : ℕ} (ht : t ≤ d)
    (hc : c + 1 ≤ 3^((t-m)+(t-n))) :
    c * 3^d ≤ 3^((d-m)+(d-n)) * 3^t := by
  by_cases h : t ≤ m ∧ t ≤ n
  · rw [Nat.sub_eq_zero_of_le h.1, Nat.sub_eq_zero_of_le h.2, zero_add, pow_zero] at hc
    rw [show c = 0 by omega, zero_mul]
    exact Nat.zero_le _
  apply (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hc)).trans
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem mixedJet_budget (hA : A.Monic) (hB : B.Monic)
    (hab : IsCoprime A B) (hc : IsCoprime B (derivative B)) (m n d : ℕ)
    (hd : A.natDegree + 2*B.natDegree ≤ d)
    (S : Finset (AddChar (MixedJet A B × MixedJet A B) ℂ))
    (hz : 0 ∉ S)
    (hs : ∀ χ ∈ S, ∀ x y : R3, x.degree < ↑m → y.degree < ↑n →
      χ (mixedJet hA hB x, mixedJet hA hB y) = 1) :
    S.card * 3^d ≤ 3^((d-m)+(d-n)) * 3^(A.natDegree + 2*B.natDegree) := by
  apply mixed_count_budget hd
  rw [← card_insert_of_notMem hz]
  refine mixedJet_annihilator hA hB hab hc m n _ ?_
  intro χ hχ
  rcases mem_insert.mp hχ with rfl | h
  · exact fun _ _ _ _ => rfl
  · exact hs χ h

/-- For an untwisted box average, a loss of one factor |P| at each
value-only prime is paid for by fewer possible lifts. All modes here
must be nonzero and must annihilate the input. -/
theorem mixedJet_sum (hA : A.Monic) (hB : B.Monic)
    (hab : IsCoprime A B) (hc : IsCoprime B (derivative B)) (m n d : ℕ)
    (hd : A.natDegree + 2*B.natDegree ≤ d)
    (S : Finset (AddChar (MixedJet A B × MixedJet A B) ℂ))
    (hz : 0 ∉ S)
    (hs : ∀ χ ∈ S, ∀ x y : R3, x.degree < ↑m → y.degree < ↑n →
      χ (mixedJet hA hB x, mixedJet hA hB y) = 1)
    (f : AddChar (MixedJet A B × MixedJet A B) ℂ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ χ ∈ S, ‖f χ‖ ≤ C / 3^(A.natDegree + 2*B.natDegree)) :
    ‖∑ χ ∈ S, f χ‖ ≤ C * (3:ℝ)^((d-m)+(d-n)) / 3^d := by
  have h := mixedJet_budget hA hB hab hc m n d hd S hz hs
  have hr : (S.card:ℝ) * 3^d ≤
      (3:ℝ)^((d-m)+(d-n)) * 3^(A.natDegree + 2*B.natDegree) := by exact_mod_cast h
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul S (fun χ => ‖f χ‖) _ hf).trans ?_)
  rw [nsmul_eq_mul, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hr hC

end Chowla02

/- ValueBound -/
namespace Chowla02

/-- Compare the enlarged basis box with all degree-a monic polynomials.
The comparison with the retained prime family is a separate estimate. -/
theorem basis_box_card (a u w : ℕ) (hu : u+w = a/3)
    [Fintype (V3 (u+1))] [Fintype (V3 (w+1))] :
    Fintype.card ((Fin 3 → V3 (u+1)) × (Fin 3 → V3 (w+1))) ≤ 729 * 3^a := by
  rw [jetPack_domain_card, show 729 = 3^6 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Chowla02

namespace Chowla02
open Finset CubicJet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
/-- A uniform replacement for the failed 4/q² estimate in this direction. -/
theorem valueMode_upper (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (z α : K) (hz : z ≠ 0) :
    ‖valueMode ψ z α‖ ≤ 2 * (Fintype.card K : ℝ)^3 := by
  let E := (nz K).filter fun u => z/u^2 + α = 0
  have hc : E.card ≤ 2 := by
    rcases E.eq_empty_or_nonempty with he | ⟨v, hv⟩
    · simp [he]
    have hb (u : K) (hu : u ∈ E) : z/u^2 = -α := eq_neg_of_add_eq_zero_left (mem_filter.mp hu).2
    have hne (u : K) (hu : u ∈ E) : u ≠ 0 := (mem_filter.mp (mem_filter.mp hu).1).2
    refine (card_le_card (t := ({v,-v} : Finset K)) ?_).trans card_le_two
    intro u hu
    have hh := (div_eq_div_iff (pow_ne_zero 2 (hne u hu)) (pow_ne_zero 2 (hne v hv))).mp
      ((hb u hu).trans (hb v hv).symm)
    simpa using sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hz hh.symm)
  let q : ℝ := Fintype.card K
  have hq : 1 ≤ q := by unfold q; exact_mod_cast (Fintype.card_pos (α := K))
  have hc' : (E.card:ℝ) ≤ 2 := by exact_mod_cast hc
  have hcast : valueMode ψ z α = ((q^3 * E.card - q*(q-1) : ℝ) : ℂ) := by
    rw [valueMode_exact ψ hp]
    unfold q
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  change |q^3 * E.card - q*(q-1)| ≤ 2*q^3
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q*(q-1) ≤ q^3 := by nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg q)]
  exact abs_le.mpr ⟨by nlinarith [show 0 ≤ q^3 * E.card by positivity],
    by nlinarith [mul_le_mul_of_nonneg_left hc' (pow_nonneg hq0 3)]⟩

/-- Interchanging the two rows negates the determinant, preserving its square. -/
theorem derivativeMode_exact (ψ : AddChar K ℂ) (z α : K) :
    (∑ a : K, ∑ b : K, ∑ c : K, ∑ d : K,
      if a*d-c*b ≠ 0 then ψ (z*c/(a*d-c*b)^2 + α*c) else 0) = valueMode ψ z α := by
  let f (a b c d : K) := if a*d-c*b ≠ 0 then ψ (z*a/(a*d-c*b)^2 + α*a) else 0
  have he (a b c d : K) : (if a*d-c*b ≠ 0 then ψ (z*c/(a*d-c*b)^2 + α*c) else 0) =
      f c d a b := by
    unfold f
    rw [← neg_sub (c*b) (a*d), neg_sq]
    simp only [ne_eq, neg_eq_zero]
  simp_rw [he]
  let g (x y : K × K) := f x.1 x.2 y.1 y.2
  have h := (sum_comm (s := (univ : Finset (K × K))) (t := (univ : Finset (K × K)))
    (f := fun x y => g y x))
  simpa only [Fintype.sum_prod_type, g, f, valueMode] using h

end Chowla02

/- Task02Modes -/
/- BandGlobal -/
namespace Chowla02

open Finset

variable {X Y I : Type*} {S : Finset X} {J : Finset I}

/-- After partitioning by height, enlarge the image of each layer to its box.
Only injectivity within each layer is needed. -/
theorem band_global_sum_le (B : I → Finset Y) (k : X → I) (g : X → Y)
    (hm : ∀ x ∈ S, k x ∈ J ∧ g x ∈ B (k x))
    (hi : ∀ i ∈ J, Set.InjOn g {x | x ∈ S ∧ k x = i})
    (w : I → Y → ℝ) (hw : ∀ i ∈ J, ∀ y ∈ B i, 0 ≤ w i y) :
    ∑ x ∈ S, w (k x) (g x) ≤ ∑ i ∈ J, ∑ y ∈ B i, w i y := by
  classical
  have hk : ∀ x ∈ S, k x ∈ J := fun x hx => (hm x hx).1
  rw [← sum_fiberwise_of_maps_to hk (fun x => w (k x) (g x))]
  refine sum_le_sum fun i hJ => ?_
  let T := S.filter fun x => k x = i
  have hinj : Set.InjOn g T := by
    intro x hx z hz
    exact hi i hJ (mem_filter.mp hx) (mem_filter.mp hz)
  have hsub : T.image g ⊆ B i := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hS, he⟩ := mem_filter.mp hx
    rw [← he]
    exact (hm x hS).2
  calc
    _ = ∑ x ∈ T, w i (g x) := sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = ∑ y ∈ T.image g, w i y := (sum_image hinj).symm
    _ ≤ ∑ y ∈ B i, w i y := sum_le_sum_of_subset_of_nonneg hsub fun y hy _ => hw i hJ y hy

/-- Apply Cauchy–Schwarz once on the full sample before splitting by height.
The denominator stays global even when some layers are empty. -/
theorem band_global_cauchy (hS : S.Nonempty) (B : I → Finset Y) (k : X → I) (g : X → Y)
    (hm : ∀ x ∈ S, k x ∈ J ∧ g x ∈ B (k x))
    (hi : ∀ i ∈ J, Set.InjOn g {x | x ∈ S ∧ k x = i}) (f : I → Y → ℂ) :
    ‖(S.card : ℂ)⁻¹ * ∑ x ∈ S, f (k x) (g x)‖ ^ 2 ≤
      (S.card : ℝ)⁻¹ * ∑ i ∈ J, ∑ y ∈ B i, ‖f i y‖ ^ 2 := by
  refine (band_mean_sq hS (fun x => f (k x) (g x))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact band_global_sum_le B k g hm hi (fun i y => ‖f i y‖ ^ 2) fun _ _ _ _ => sq_nonneg _

end Chowla02

/- MixedTranslate -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {A B : R3} [Fintype (V3 A.natDegree)] [Fintype (V3 B.natDegree)]

/-- Any prescribed twist gives either no compatible frequency or a subset
of one translate of the annihilator. No character hypothesis on ψ is needed. -/
theorem mixedJet_translate_card (hA : A.Monic) (hB : B.Monic)
    (hab : IsCoprime A B) (hc : IsCoprime B (derivative B)) (m n : ℕ)
    (S : Finset (AddChar (MixedJet A B × MixedJet A B) ℂ)) (ψ : R3 → R3 → ℂ)
    (hs : ∀ χ ∈ S, ∀ x y : R3, x.degree < ↑m → y.degree < ↑n →
      χ (mixedJet hA hB x, mixedJet hA hB y) = ψ x y) :
    S.card ≤ 3^((A.natDegree + 2*B.natDegree - m) + (A.natDegree + 2*B.natDegree - n)) := by
  rcases S.eq_empty_or_nonempty with he | ⟨η₀, h₀⟩
  · simp [he]
  have hi : Function.Injective (fun η => η - η₀) := fun _ _ h => sub_left_inj.mp h
  rw [← card_image_of_injective S hi]
  apply mixedJet_annihilator hA hB hab hc m n
  intro θ hθ x y hx hy
  obtain ⟨η, hη, rfl⟩ := mem_image.mp hθ
  have he := (hs η hη x y hx hy).trans (hs η₀ h₀ x y hx hy).symm
  rw [sub_eq_add_neg, AddChar.add_apply, he, ← AddChar.add_apply, add_neg_cancel]
  rfl

/-- Once one side of the box has length at most t, the count itself
absorbs the loss from d to t, even when the trivial frequency is present. -/
theorem mixed_translate_count_budget {t d m n c : ℕ} (ht : t ≤ d) (hmin : min m n ≤ t)
    (hc : c ≤ 3^((t-m)+(t-n))) :
    c * 3^d ≤ 3^((d-m)+(d-n)) * 3^t := by
  apply (Nat.mul_le_mul_right _ hc).trans
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem mixedJet_translate_budget (hA : A.Monic) (hB : B.Monic)
    (hab : IsCoprime A B) (hc : IsCoprime B (derivative B)) (m n d : ℕ)
    (hd : A.natDegree + 2*B.natDegree ≤ d) (hmin : min m n ≤ A.natDegree + 2*B.natDegree)
    (S : Finset (AddChar (MixedJet A B × MixedJet A B) ℂ)) (ψ : R3 → R3 → ℂ)
    (hs : ∀ χ ∈ S, ∀ x y : R3, x.degree < ↑m → y.degree < ↑n →
      χ (mixedJet hA hB x, mixedJet hA hB y) = ψ x y) :
    S.card * 3^d ≤ 3^((d-m)+(d-n)) * 3^(A.natDegree + 2*B.natDegree) :=
  mixed_translate_count_budget hd hmin (mixedJet_translate_card hA hB hab hc m n S ψ hs)

theorem mixedJet_translate_sum (hA : A.Monic) (hB : B.Monic)
    (hab : IsCoprime A B) (hc : IsCoprime B (derivative B)) (m n d : ℕ)
    (hd : A.natDegree + 2*B.natDegree ≤ d) (hmin : min m n ≤ A.natDegree + 2*B.natDegree)
    (S : Finset (AddChar (MixedJet A B × MixedJet A B) ℂ)) (ψ : R3 → R3 → ℂ)
    (hs : ∀ χ ∈ S, ∀ x y : R3, x.degree < ↑m → y.degree < ↑n →
      χ (mixedJet hA hB x, mixedJet hA hB y) = ψ x y)
    (f : AddChar (MixedJet A B × MixedJet A B) ℂ → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ χ ∈ S, ‖f χ‖ ≤ C / 3^(A.natDegree + 2*B.natDegree)) :
    ‖∑ χ ∈ S, f χ‖ ≤ C * (3:ℝ)^((d-m)+(d-n)) / 3^d := by
  have h := mixedJet_translate_budget hA hB hab hc m n d hd hmin S ψ hs
  have hr : (S.card:ℝ) * 3^d ≤
      (3:ℝ)^((d-m)+(d-n)) * 3^(A.natDegree + 2*B.natDegree) := by exact_mod_cast h
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul S (fun χ => ‖f χ‖) _ hf).trans ?_)
  rw [nsmul_eq_mul, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hr hC

end Chowla02

/- DerivativeModes -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Double count a character sum. This detects losses of rank even if
the map has a large kernel. -/
theorem dual_kernel_mass {G H : Type} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (f : G →+ H) :
    (univ.filter (fun χ : AddChar H ℂ => χ.compAddMonoidHom f = 0)).card * Fintype.card G =
      (univ.filter fun x => f x = 0).card * Fintype.card H := by
  have hs : (∑ χ : AddChar H ℂ, ∑ x : G, χ (f x)) =
      (∑ x : G, ∑ χ : AddChar H ℂ, χ (f x)) := sum_comm
  have he (χ : AddChar H ℂ) : (∑ x : G, χ (f x)) =
      if χ.compAddMonoidHom f = 0 then (Fintype.card G : ℂ) else 0 := by
    simpa only [AddChar.compAddMonoidHom_apply] using AddChar.sum_eq_ite (χ.compAddMonoidHom f)
  simp_rw [he, AddChar.sum_apply_eq_ite] at hs
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hs
  exact_mod_cast hs

variable {Q : R3}

/-- Derivative component of a packed triple. -/
noncomputable def derBox (hQ : Q.Monic) (m : ℕ) :
    V3 m × V3 m →ₗ[ZMod 3] V3 Q.natDegree :=
  let cube : R3 →ₗ[ZMod 3] R3 :=
    (frobenius R3 3).toAddMonoidHom.toZModLinearMap 3
  let g := cube.comp (degreeLT (ZMod 3) m).subtype
  (residue3 hQ).comp ((g.comp (LinearMap.fst _ _ _)) -
    (LinearMap.mulLeft (ZMod 3) (X : R3)).comp (g.comp (LinearMap.snd _ _ _)))

theorem derBox_apply (hQ : Q.Monic) {m : ℕ} (x y : V3 m) :
    derBox hQ m (x,y) = residue3 hQ (x.val^3 - X*y.val^3) := rfl

/-- A family with an explicit kernel: Q = T B³ − 1. These examples are
separable because Q' = B³. No irreducibility is needed. -/
theorem derFamily_coprime (B : R3) : IsCoprime (X*B^3-1) (derivative (X*B^3-1)) := by
  rw [map_sub, derivative_mul, derivative_X, jet_derivative_cube, derivative_one]
  exact ⟨-1, X, by ring⟩

theorem derFamily_mass (hQ : Q.Monic) (B : R3) (he : Q = X*B^3-1)
    (m : ℕ) [Fintype (V3 m)] [Fintype (V3 Q.natDegree)] :
    3^(m - B.natDegree) * 3^Q.natDegree ≤
      (univ.filter fun χ : AddChar (V3 Q.natDegree) ℂ =>
        χ.compAddMonoidHom (derBox hQ m).toAddMonoidHom = 0).card * 3^(2*m) := by
  let _ := boxFintype (m - B.natDegree)
  let L := V3 (m - B.natDegree)
  have h₁ (w : V3 (m - B.natDegree)) : w.val ∈ V3 m := by
    apply mem_degreeLT.mpr
    exact (mem_degreeLT.mp w.property).trans_le (Nat.cast_le.mpr (Nat.sub_le _ _))
  have h₂ (w : V3 (m - B.natDegree)) : B*w.val ∈ V3 m := by
    by_cases hw : w.val = 0
    · rw [hw, mul_zero]
      exact Submodule.zero_mem _
    have hd : w.val.natDegree < m - B.natDegree :=
      (natDegree_lt_iff_degree_lt hw).mpr (mem_degreeLT.mp w.property)
    by_cases hb : B = 0
    · rw [show B*w.val = 0 from mul_eq_zero_of_left hb _]
      exact Submodule.zero_mem _
    rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hb hw), natDegree_mul hb hw]
    omega
  let g : L → V3 m × V3 m := fun w => (⟨w.val,h₁ w⟩,⟨B*w.val,h₂ w⟩)
  have hi : Function.Injective g := fun _ _ h =>
    Subtype.ext (congrArg (fun z : V3 m × V3 m => z.1.val) h)
  have hs : univ.image g ⊆ univ.filter (fun x => (derBox hQ m).toAddMonoidHom x = 0) := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change residue3 hQ (w.val ^ 3 - X*(B*w.val)^3) = 0
    rw [residue3_zero]
    exact ⟨-w.val^3, by rw [he]; ring⟩
  have h := (Nat.mul_le_mul_right (Fintype.card (V3 Q.natDegree)) (card_le_card hs)).trans_eq
    (dual_kernel_mass (derBox hQ m).toAddMonoidHom).symm
  rw [card_image_of_injective _ hi, card_univ, Fintype.card_prod] at h
  unfold L at h
  simpa only [degreeLT_card_three, ← pow_add, two_mul] using h

theorem derFamily_monic {B : R3} (hb : B.Monic) :
    (X*B^3-1).Monic ∧ (X*B^3-1).natDegree = 1+3*B.natDegree := by
  have he : (X*B^3).natDegree = 1+3*B.natDegree := by
    rw [natDegree_mul X_ne_zero (pow_ne_zero 3 hb.ne_zero), natDegree_X, natDegree_pow]
  have hg : (1:R3).natDegree < (X*B^3).natDegree := by rw [he, natDegree_one]; omega
  exact ⟨(monic_X.mul (hb.pow 3)).sub_of_left (degree_lt_degree hg),
    (natDegree_sub_eq_left_of_natDegree_lt hg).trans he⟩

/-- Set m=3k+2 and deg B=2k+1. The input and target both have
dimension 2m but at least 3^(k+1) characters lie in the dual kernel. -/
theorem derFamily_balanced {B : R3} (hb : B.Monic) (hQ : Q.Monic) (hB : Q = X*B^3-1) (k : ℕ) (hk : B.natDegree = 2*k+1)
    [Fintype (V3 (3*k+2))] [Fintype (V3 Q.natDegree)] :
    Q.natDegree = 2*(3*k+2) ∧
    3^(k+1) ≤ (univ.filter fun χ : AddChar (V3 Q.natDegree) ℂ =>
      χ.compAddMonoidHom (derBox hQ (3*k+2)).toAddMonoidHom = 0).card := by
  have hdeg := (derFamily_monic hb).2
  have he : Q.natDegree = 2*(3*k+2) := by rw [hB, hdeg]; omega
  refine ⟨he, ?_⟩
  have h := derFamily_mass hQ B hB (3*k+2)
  conv_lhs at h =>
    rw [he, show 3*k+2 - B.natDegree = k+1 by omega]
  exact (Nat.mul_le_mul_right_iff (by positivity : 0 < 3^(2*(3*k+2)))).mp h

end Chowla02

/- CrossMode -/
namespace Chowla02
open Finset CubicJet

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Value numerator, and arbitrary linear terms on all four entries. -/
noncomputable def jetMode (ψ : AddChar K ℂ) (z w l k α β : K) : ℂ :=
  ∑ a : K, ∑ b : K, ∑ c : K, ∑ d : K,
    if a*d-c*b ≠ 0 then ψ ((z*a+w*b)/(a*d-c*b)^2 + l*a + k*b + α*c + β*d) else 0

/-- When α is nonzero and β vanishes, the a ≠ 0 fibers vanish after
changing d to the determinant. At a = 0 exactly a torus sum remains. -/
theorem jetMode_eliminate (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z w l k α : K) (hα : α ≠ 0) :
    jetMode ψ z w l k α 0 = Fintype.card K *
      ∑ c ∈ nz K, ∑ b ∈ nz K, ψ (w/(c^2*b) + α*c + k*b) := by
  let f (a b c d : K) : ℂ := if a*d-c*b ≠ 0 then
    ψ ((z*a+w*b)/(a*d-c*b)^2 + l*a + k*b + α*c + 0*d) else 0
  have hv : ∑ c : K, ψ (α*c) = 0 := by
    classical
    have hψ : ψ ≠ 0 := hp
    exact (Equiv.sum_comp (Equiv.mulLeft₀ α hα) ψ).trans
      ((AddChar.sum_eq_ite ψ).trans (ite_eq_right hψ))
  have hrow (a : K) (ha : a ≠ 0) (b c : K) :
      ∑ d : K, f a b c d =
        ∑ u ∈ nz K, ψ ((z*a+w*b)/u^2 + l*a + k*b) * ψ (α*c) := by
    let e := (Equiv.mulLeft₀ a ha).trans (Equiv.subRight (c*b))
    rw [nz, sum_filter]
    conv_rhs => rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun d _ => ?_
    change f a b c d = if a*d-c*b ≠ 0 then
      ψ ((z*a+w*b)/(a*d-c*b)^2 + l*a + k*b) * ψ (α*c) else 0
    simp only [f, zero_mul, add_zero, ← AddChar.map_add_eq_mul]
  have hzero (a : K) (ha : a ≠ 0) : (∑ b, ∑ c, ∑ d, f a b c d) = 0 := by
    apply sum_eq_zero
    intro b _
    simp_rw [hrow a ha b]
    rw [sum_comm]
    exact sum_eq_zero fun u _ => by rw [← mul_sum, hv, mul_zero]
  change (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = _
  rw [sum_eq_single (0:K) (fun a _ ha => hzero a ha) (by simp), sum_comm, nz, sum_filter, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : c = 0
  · simp [f, hc]
  rw [ite_eq_left hc, sum_filter, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b = 0
  · simp [f, hb]
  have he : w*b/(-(c*b))^2 = w/(c^2*b) := by field_simp
  have he' : w*b/(c*b)^2 = w/(c^2*b) := by rwa [neg_sq] at he
  simp [f, hb, hc, he', add_right_comm _ (k*b) (α*c)]

theorem jetMode_pure (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z w α : K) (hα : α ≠ 0) :
    jetMode ψ z w 0 0 α 0 =
      if w = 0 then -(Fintype.card K : ℂ) * (Fintype.card K - 1)
        else (Fintype.card K : ℂ) := by
  have ha : ∑ c ∈ nz K, ψ (α*c) = -1 :=
    unpunct ψ hp (fun c => α*c) (Equiv.mulLeft₀ α hα).bijective (by simp)
  rw [jetMode_eliminate ψ hp z w 0 0 α hα]
  simp only [zero_mul, add_zero]
  by_cases hw : w = 0
  · rw [ite_eq_left hw, hw]
    simp only [zero_div, zero_add, sum_const, nsmul_eq_mul, ← mul_sum, ha, nz_card_complex]
    ring
  rw [ite_eq_right hw]
  have he (c : K) (hc : c ∈ nz K) :
      ∑ b ∈ nz K, ψ (w/(c^2*b) + α*c) = -1 * ψ (α*c) := by
    have hc0 : c ≠ 0 := (mem_filter.mp hc).2
    have hu := unpunct ψ hp (fun b => w/c^2/b)
      (scalInv _ (div_ne_zero hw (pow_ne_zero 2 hc0))) (by simp)
    simp only [← div_div, AddChar.map_add_eq_mul, ← sum_mul]
    rw [hu]
  rw [sum_congr rfl he, ← mul_sum, ha]
  ring

/-- With α ≠ 0 all value twists are allowed. -/
theorem jetMode_regular_axis [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z w l k α : K) (hα : α ≠ 0) :
    ‖jetMode ψ z w l k α 0‖ ≤ 4 * (Fintype.card K : ℝ)^2 := by
  let q : ℝ := Fintype.card K
  have hn : (0:ℝ) ≤ q := Nat.cast_nonneg _
  rw [jetMode_eliminate ψ hp z w l k α hα, norm_mul, Complex.norm_natCast]
  have hu : ‖∑ c ∈ nz K, ∑ b ∈ nz K, ψ (w/(c^2*b) + α*c + k*b)‖ ≤ 4 * q := by
    by_cases hw : w = 0
    · have ha : ∑ c ∈ nz K, ψ (α*c) = -1 :=
        unpunct ψ hp (fun c => α*c) (Equiv.mulLeft₀ α hα).bijective (by simp)
      simp only [hw, zero_div, zero_add, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul, ha,
        norm_mul, norm_neg, norm_one, one_mul]
      refine (norm_sum_le _ _).trans ?_
      simp only [ψ.norm_apply, sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((nz K).card : ℝ) ≤ q := by unfold q; exact_mod_cast card_le_univ (nz K)
      linarith
    exact torus_uniform ψ hp w α k hw
  exact (mul_le_mul_of_nonneg_left hu hn).trans_eq (by unfold q; ring)

/-- Subtract t times the second column from the first. -/
theorem jetMode_shear (ψ : AddChar K ℂ) (z w l k α β t : K) :
    jetMode ψ z w l k α β = jetMode ψ z (w-z*t) l (k-l*t) α (β-α*t) := by
  let e : (K × K × K × K) ≃ (K × K × K × K) :=
    { toFun := fun x => (x.1 - t*x.2.1, x.2.1, x.2.2.1 - t*x.2.2.2, x.2.2.2)
      invFun := fun x => (x.1 + t*x.2.1, x.2.1, x.2.2.1 + t*x.2.2.2, x.2.2.2)
      left_inv := by rintro ⟨a,b,c,d⟩; simp
      right_inv := by rintro ⟨a,b,c,d⟩; simp }
  let f (x : K × K × K × K) :=
    let a := x.1
    let b := x.2.1
    let c := x.2.2.1
    let d := x.2.2.2
    if a*d-c*b ≠ 0 then ψ ((z*a+w*b)/(a*d-c*b)^2 + l*a+k*b+α*c+β*d) else 0
  have he : jetMode ψ z w l k α β = ∑ x, f (e x) := by
    rw [Equiv.sum_comp]
    simp only [Fintype.sum_prod_type, f, jetMode]
  rw [he]
  simp only [Fintype.sum_prod_type, f, e, Equiv.coe_fn_mk, jetMode]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [show (a-t*b)*d-(c-t*d)*b = a*d-c*b by ring]
  split
  · congr 1
    ring
  · rfl

theorem jetMode_swap (ψ : AddChar K ℂ) (z w l k α β : K) :
    jetMode ψ z w l k α β = jetMode ψ w z k l β α := by
  unfold jetMode
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
  rw [show a*d-c*b = -(b*c-d*a) by ring, neg_sq]
  simp only [ne_eq, neg_eq_zero]
  split
  · congr 1
    ring
  · rfl

theorem jetMode_regular [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z w l k α β : K) (hn : α ≠ 0 ∨ β ≠ 0) :
    ‖jetMode ψ z w l k α β‖ ≤ 4 * (Fintype.card K : ℝ)^2 := by
  by_cases ha : α = 0
  · rw [jetMode_swap, ha]
    exact jetMode_regular_axis ψ hp w z k l β (hn.resolve_left (not_not.mpr ha))
  rw [jetMode_shear ψ z w l k α β (β/α), mul_div_cancel₀ _ ha, sub_self]
  exact jetMode_regular_axis ψ hp _ _ _ _ α ha

/-- Exchange b,c when w=0. A value frequency transverse to the
numerator becomes a derivative frequency under transpose. -/
theorem jetMode_transverse (ψ : AddChar K ℂ) (z l k : K) :
    jetMode ψ z 0 l k 0 0 = jetMode ψ z 0 l 0 k 0 := by
  unfold jetMode
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  simp only [zero_mul, add_zero, mul_comm c b]

theorem jetMode_value_axis [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z l k : K) (hz : z ≠ 0) :
    ‖jetMode ψ z 0 l k 0 0‖ ≤ 2 * (Fintype.card K : ℝ)^3 := by
  by_cases hk : k = 0
  · subst k
    simpa only [jetMode, valueMode, zero_mul, add_zero] using valueMode_upper ψ hp z l hz
  rw [jetMode_transverse]
  refine (jetMode_regular_axis ψ hp z 0 l 0 k hk).trans ?_
  have hq : 2 ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := K)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg (Fintype.card K : ℝ))]

theorem jetMode_value [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z w l k : K) (hn : z ≠ 0 ∨ w ≠ 0) :
    ‖jetMode ψ z w l k 0 0‖ ≤ 2 * (Fintype.card K : ℝ)^3 := by
  by_cases hz : z = 0
  · rw [jetMode_swap, hz]
    exact jetMode_value_axis ψ hp w k l (hn.resolve_left (not_not.mpr hz))
  rw [jetMode_shear ψ z w l k 0 0 (w/z), mul_div_cancel₀ _ hz, sub_self, zero_mul, sub_zero]
  exact jetMode_value_axis ψ hp z _ _ hz

/-- The dichotomy for a nonzero value numerator on the full invertible
locus. The two weights correspond to one or two degrees per prime. -/
theorem jetMode_bound [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z w l k α β : K) (hn : z ≠ 0 ∨ w ≠ 0) :
    ‖jetMode ψ z w l k α β‖ ≤
      if α = 0 ∧ β = 0 then 2 * (Fintype.card K : ℝ)^3 else 4 * (Fintype.card K : ℝ)^2 := by
  split
  · rename_i h
    rw [h.1, h.2]
    exact jetMode_value ψ hp z w l k hn
  · rename_i h
    exact jetMode_regular ψ hp z w l k α β (not_and_or.mp h)

end Chowla02

/- Task02Lines -/
/- LineMode -/
namespace Chowla02
open Polynomial Finset CubicJet

/-- The dual polynomial built from a numerator U and a denominator
Z R. In applications R may include a whole group Y of prime factors. -/
noncomputable def dualPoly (Z R U : R3) : R3 := R * W (Z*R) U

theorem dualPoly_derivative (Z R U : R3) :
    Z * dualPoly Z R U = derivative ((Z*R)^2 * U) := by
  rw [dualPoly, W, hasseDeriv_one]
  conv_rhs => rw [derivative_mul, derivative_sq, show (2:ZMod 3) = -1 by decide, map_neg, map_one]
  ring

theorem dualPoly_kernel (Z R U : R3) : hasseDeriv 2 (Z * dualPoly Z R U) = 0 := by
  rw [dualPoly_derivative, ← hasseDeriv_one]
  rw [← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply,
    show Nat.choose (2+1) 2 = 3 by decide, nsmul_eq_mul, CharP.cast_eq_zero R3 3, zero_mul]

/-- On a prime of the second group the value vanishes, while the
derivative encodes the numerator. This is conditional on the indicated
parametrization, not an identification of all surviving dual modes. -/
theorem dualPoly_residue {P R : R3} (hp : P ∣ R) (Z U : R3) :
    AdjoinRoot.mk P (dualPoly Z R U) = 0 ∧
    AdjoinRoot.mk P (derivative (dualPoly Z R U)) =
      -(AdjoinRoot.mk P (derivative R))^2 * AdjoinRoot.mk P Z * AdjoinRoot.mk P U := by
  have hz : AdjoinRoot.mk P R = 0 := AdjoinRoot.mk_eq_zero.mpr hp
  rw [dualPoly, derivative_mul, map_add, map_mul, map_mul, map_mul, hz, zero_mul, zero_mul, add_zero]
  refine ⟨rfl, ?_⟩
  simp only [W, hasseDeriv_one, derivative_mul, map_add, map_sub, map_mul, hz,
    mul_zero, zero_mul, zero_add]
  ring

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- At an invertible jet with first entry zero the determinant is −cb.
The numerator is now the derivative c, and d is free. -/
noncomputable def lineMode (ψ : AddChar K ℂ) (z k α β : K) : ℂ :=
  ∑ b ∈ nz K, ∑ c ∈ nz K, ∑ d : K, ψ (z*c/(-(c*b))^2 + k*b + α*c + β*d)

theorem lineMode_bound [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z k α β : K) (hz : z ≠ 0) :
    ‖lineMode ψ z k α β‖ ≤ 4 * (Fintype.card K : ℝ)^2 := by
  classical
  by_cases hb : β = 0
  · have he : lineMode ψ z k α β = Fintype.card K *
        ∑ b ∈ nz K, ∑ c ∈ nz K, ψ (z/(b^2*c) + k*b + α*c) := by
      rw [lineMode, mul_sum]
      refine sum_congr rfl fun b h₁ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun c h₂ => ?_
      have hbc : b ≠ 0 := (mem_filter.mp h₁).2
      have hcc : c ≠ 0 := (mem_filter.mp h₂).2
      have hd : z*c/(-(c*b))^2 = z/(b^2*c) := by field_simp
      rw [hd, hb]
      simp only [zero_mul, add_zero, sum_const, card_univ, nsmul_eq_mul]
    rw [he, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (torus_uniform ψ hp z k α hz)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have hv : ∑ d : K, ψ (β*d) = 0 := by
    have hψ : ψ ≠ 0 := hp
    exact (Equiv.sum_comp (Equiv.mulLeft₀ β hb) ψ).trans
      ((AddChar.sum_eq_ite ψ).trans (ite_eq_right hψ))
  have he : lineMode ψ z k α β = 0 := by
    unfold lineMode
    refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
    simp only [AddChar.map_add_eq_mul, ← mul_sum, hv, mul_zero]
  rw [he, norm_zero]
  positivity

end Chowla02
