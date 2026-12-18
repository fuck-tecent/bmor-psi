import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic.Group
import Mathlib.Data.FunLike.Fintype
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Basic.Real.Basic



open scoped BigOperators
open Finset

namespace EightHourEhG2

lemma normSq_sum {I : Type*} [Fintype I] (a : I → ℂ) :
    Complex.normSq (∑ i, a i) = ∑ i, ∑ j, (a i * star (a j)).re := by
  have h (z : ℂ) : Complex.normSq z = (z * star z).re := by
    simp [Complex.mul_re, Complex.normSq_apply, Complex.star_def]
  rw [h]
  simp only [Complex.star_def, map_sum, Finset.sum_mul_sum, Complex.re_sum]

lemma fiber_square {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    (one : G) (m : I → G) (f : I → ℂ) :
    (∑ ξ ∈ (Finset.univ : Finset G).erase one,
      Complex.normSq (∑ a, if m a = ξ then f a else 0)) =
    ∑ a, ∑ b, if m a = m b ∧ m a ≠ one then (f a * star (f b)).re else 0 := by
  classical
  have h (ξ : G) :
      Complex.normSq (∑ a, if m a = ξ then f a else 0) =
      ∑ a, ∑ b, if m a = ξ ∧ m b = ξ then (f a * star (f b)).re else 0 := by
    rw [normSq_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases ha : m a = ξ <;> by_cases hb : m b = ξ <;> simp [ha, hb]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : m a = m b
  · simp [hab]
  · have hn (ξ : G) : ¬ (m a = ξ ∧ m b = ξ) := by
      rintro ⟨ha, hb⟩
      exact hab (ha.trans hb.symm)
    simp [hab, hn]

lemma convolution {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (v : G → ℂ) (hv : ∀ χ, v χ⁻¹ = star (v χ)) (ξ : G) :
    (∑ χ, v (ξ * χ) * star (v χ)) =
      ∑ a, ∑ b, if a * b = ξ then v a * v b else 0 := by
  classical
  calc
    _ = ∑ b, v (ξ * b⁻¹) * v b := by
      apply Fintype.sum_equiv (Equiv.inv G)
      intro χ
      simp [hv]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      have heq (a : G) : a * b = ξ ↔ a = ξ * b⁻¹ := by
        constructor
        · intro h
          calc
            a = a * b * b⁻¹ := by group
            _ = ξ * b⁻¹ := by rw [h]
        · intro h
          rw [h]
          group
      simp [heq]

lemma gram_identity {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (v : G → ℂ) (hv : ∀ χ, v χ⁻¹ = star (v χ)) :
    (∑ ξ ∈ (Finset.univ : Finset G).erase 1,
      Complex.normSq (∑ χ, v (ξ * χ) * star (v χ))) =
      ∑ α, ∑ β, ∑ γ, ∑ δ,
        if α * β = γ * δ ∧ α * β ≠ 1 then
          (v α * v β * star (v γ * v δ)).re else 0 := by
  classical
  have h := fiber_square (I := G × G) (1 : G)
    (fun p => p.1 * p.2) (fun p => v p.1 * v p.2)
  simp only [Fintype.sum_prod_type] at h
  simpa only [convolution v hv] using h

end EightHourEhG2


open Finset
open scoped Classical
namespace EhG5Coeff

noncomputable def z (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ((∑ n ∈ Ioc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
    (if χ = 1 then (x : ℂ) else 0)) / (Real.sqrt x : ℂ)

noncomputable def b (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  z x χ.primitiveCharacter

lemma primitive_one_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  constructor
  · intro h
    rw [← χ.changeLevel_primitiveCharacter, h, map_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one

lemma b_lift (x : ℝ) {d q : ℕ} [NeZero q] (h : d ∣ q)
    (χ : DirichletCharacter ℂ d) :
    b x (DirichletCharacter.changeLevel h χ) = b x χ := by
  haveI : NeZero d := ⟨fun hd => NeZero.ne q (Nat.eq_zero_of_zero_dvd (hd ▸ h))⟩
  unfold b z
  simp only [primitive_one_iff, DirichletCharacter.changeLevel_eq_one_iff]
  congr 2
  apply sum_congr rfl
  intro n hn
  congr 1
  simpa only [Int.cast_natCast] using DirichletCharacter.primitiveCharacter_changeLevel_apply h χ (n : ℤ)

lemma primitive_value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (n : ℕ) : χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod q) := by
  have he : χ.conductor = q := hp
  by_cases hn : IsCoprime (n : ℤ) q
  · simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn
  · have h₁ := (χ.apply_eq_zero_iff (n : ℤ)).mpr hn
    have h₂ := (χ.primitiveCharacter.apply_eq_zero_iff (n : ℤ)).mpr (by simpa [he] using hn)
    simpa only [Int.cast_natCast] using h₂.trans h₁.symm

lemma b_primitive (x : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) : b x χ = z x χ := by
  unfold b z
  simp only [primitive_one_iff, primitive_value χ hp]
  split_ifs <;> rfl

lemma z_inv (x : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    z x χ⁻¹ = star (z x χ) := by
  classical
  unfold z
  simp only [Complex.star_def, map_div₀, map_sub, map_sum, map_mul, apply_ite,
    map_zero, Complex.conj_ofReal, inv_eq_one]
  simp only [← MulChar.star_apply', Complex.star_def]

lemma b_inv (x : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    b x χ⁻¹ = star (b x χ) := by
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h : χ⁻¹ = DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter⁻¹ := by
    rw [map_inv, χ.changeLevel_primitiveCharacter]
  rw [h, b_lift, b_primitive x _ χ.primitiveCharacter_isPrimitive.inv, z_inv]
  rfl

noncomputable def v (x : ℝ) (Y q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  if Y < χ.conductor ^ 3 then b x χ else 0

lemma v_lift (x : ℝ) (Y : ℕ) {d q : ℕ} [NeZero q] (h : d ∣ q)
    (χ : DirichletCharacter ℂ d) :
    v x Y q (DirichletCharacter.changeLevel h χ) = v x Y d χ := by
  simp only [v, DirichletCharacter.conductor_changeLevel, b_lift]

lemma v_inv (x : ℝ) (Y q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    v x Y q χ⁻¹ = star (v x Y q χ) := by
  by_cases h : Y < χ.conductor ^ 3 <;>
    simp [v, DirichletCharacter.conductor_inv, b_inv, h]

end EhG5Coeff

open Finset
open scoped Classical
namespace EhG5

abbrev Char (q : ℕ) := DirichletCharacter ℂ q
abbrev Quad (q : ℕ) := (Char q × Char q) × (Char q × Char q)

noncomputable def conductor {q : ℕ} (a : Quad q) : ℕ :=
  Nat.lcm (Nat.lcm a.1.1.conductor a.1.2.conductor)
    (Nat.lcm a.2.1.conductor a.2.2.conductor)

noncomputable def lift {d q : ℕ} (h : d ∣ q) (a : Quad d) : Quad q :=
  ((DirichletCharacter.changeLevel h a.1.1, DirichletCharacter.changeLevel h a.1.2),
   (DirichletCharacter.changeLevel h a.2.1, DirichletCharacter.changeLevel h a.2.2))

lemma conductor_dvd {q : ℕ} (a : Quad q) : conductor a ∣ q := by
  exact Nat.lcm_dvd (Nat.lcm_dvd a.1.1.conductor_dvd_level a.1.2.conductor_dvd_level)
    (Nat.lcm_dvd a.2.1.conductor_dvd_level a.2.2.conductor_dvd_level)

lemma conductor_ne_zero {q : ℕ} [NeZero q] (a : Quad q) : conductor a ≠ 0 := by
  intro h
  exact NeZero.ne q (Nat.eq_zero_of_zero_dvd (h ▸ conductor_dvd a))

lemma conductor_lift {d q : ℕ} [NeZero q] (h : d ∣ q) (a : Quad d) :
    conductor (lift h a) = conductor a := by
  simp only [conductor, lift, DirichletCharacter.conductor_changeLevel]

lemma lift_injective {d q : ℕ} [NeZero q] (h : d ∣ q) :
    Function.Injective (lift h) := by
  intro a b he
  have hi := DirichletCharacter.changeLevel_injective (R := ℂ) h
  exact Prod.ext (Prod.ext (hi (congrArg (fun t : Quad q => t.1.1) he))
    (hi (congrArg (fun t : Quad q => t.1.2) he)))
    (Prod.ext (hi (congrArg (fun t : Quad q => t.2.1) he))
    (hi (congrArg (fun t : Quad q => t.2.2) he)))

lemma lift_surjective {d q : ℕ} [NeZero q] (h : d ∣ q) (a : Quad q)
    (ha : conductor a = d) : ∃ b : Quad d, conductor b = d ∧ lift h b = a := by
  have hs : a.1.1.conductor ∣ d ∧ a.1.2.conductor ∣ d ∧
      a.2.1.conductor ∣ d ∧ a.2.2.conductor ∣ d := by
    rw [← ha]
    exact ⟨(Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _),
      (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _),
      (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _),
      (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)⟩
  obtain ⟨_, b₁, hb₁⟩ := (a.1.1.mem_conductorSet_iff_conductor_dvd h).mpr hs.1
  obtain ⟨_, b₂, hb₂⟩ := (a.1.2.mem_conductorSet_iff_conductor_dvd h).mpr hs.2.1
  obtain ⟨_, b₃, hb₃⟩ := (a.2.1.mem_conductorSet_iff_conductor_dvd h).mpr hs.2.2.1
  obtain ⟨_, b₄, hb₄⟩ := (a.2.2.mem_conductorSet_iff_conductor_dvd h).mpr hs.2.2.2
  let b : Quad d := ((b₁, b₂), (b₃, b₄))
  have he : lift h b = a := by
    exact Prod.ext (Prod.ext hb₁.symm hb₂.symm) (Prod.ext hb₃.symm hb₄.symm)
  exact ⟨b, by rw [← conductor_lift h b, he, ha], he⟩

noncomputable def term {q : ℕ} (v : Char q → ℂ) (a : Quad q) : ℝ :=
  if a.1.1 * a.1.2 = a.2.1 * a.2.2 ∧ a.1.1 * a.1.2 ≠ 1 then
    (v a.1.1 * v a.1.2 * star (v a.2.1 * v a.2.2)).re else 0

lemma term_lift (v : ∀ q, Char q → ℂ)
    (hv : ∀ {d q} [NeZero q] (h : d ∣ q) (χ : Char d),
      v q (DirichletCharacter.changeLevel h χ) = v d χ)
    {d q : ℕ} [NeZero q] (h : d ∣ q) (a : Quad d) :
    term (v q) (lift h a) = term (v d) a := by
  classical
  have hi := DirichletCharacter.changeLevel_injective (R := ℂ) h
  have ho (χ : Char d) : DirichletCharacter.changeLevel h χ = 1 ↔ χ = 1 :=
    map_eq_one_iff _ hi
  simp only [term, lift, ← map_mul, hi.eq_iff, ne_eq, ho, hv]

lemma sum_fiber (v : ∀ q, Char q → ℂ)
    (hv : ∀ {d q} [NeZero q] (h : d ∣ q) (χ : Char d),
      v q (DirichletCharacter.changeLevel h χ) = v d χ)
    {d q : ℕ} [NeZero q] (h : d ∣ q) :
    (∑ a : Quad q, if conductor a = d then term (v q) a else 0) =
      ∑ b : Quad d, if conductor b = d then term (v d) b else 0 := by
  classical
  rw [← sum_filter, ← sum_filter]
  symm
  apply Finset.sum_bij (fun a _ => lift h a)
  · intro a ha
    simpa only [mem_filter, mem_univ, true_and, conductor_lift] using ha
  · intro a ha b hb he
    exact lift_injective h he
  · intro a ha
    obtain ⟨b, hb, he⟩ := lift_surjective h a (mem_filter.mp ha).2
    exact ⟨b, mem_filter.mpr ⟨mem_univ _, hb⟩, he⟩
  · intro a ha
    exact (term_lift v hv h a).symm

lemma sum_divisors (v : ∀ q, Char q → ℂ)
    (hv : ∀ {d q} [NeZero q] (h : d ∣ q) (χ : Char d),
      v q (DirichletCharacter.changeLevel h χ) = v d χ)
    (q : ℕ) [NeZero q] :
    (∑ a : Quad q, term (v q) a) =
      ∑ d ∈ q.divisors, ∑ a : Quad d, if conductor a = d then term (v d) a else 0 := by
  classical
  calc
    _ = ∑ d ∈ q.divisors, ∑ a : Quad q, if conductor a = d then term (v q) a else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      simp [Nat.mem_divisors.mpr ⟨conductor_dvd a, NeZero.ne q⟩]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      exact sum_fiber v hv (Nat.mem_divisors.mp hd).1

end EhG5
namespace EhG5

noncomputable def gram (q : ℕ) (v : Char q → ℂ) : ℝ :=
  ∑ ξ ∈ (univ : Finset (Char q)).erase 1,
    Complex.normSq (∑ χ, v (ξ * χ) * star (v χ))

noncomputable def row (v : ∀ q, Char q → ℂ) (q : ℕ) : ℝ :=
  ∑ a : Quad q, if conductor a = q then term (v q) a else 0

lemma gram_eq_total {q : ℕ} [NeZero q] (v : Char q → ℂ)
    (hv : ∀ χ, v χ⁻¹ = star (v χ)) : gram q v = ∑ a : Quad q, term v a := by
  have he := EightHourEhG2.gram_identity v hv
  have he' : gram q v =
      ∑ α, ∑ β, ∑ γ, ∑ δ, if α * β = γ * δ ∧ α * β ≠ 1 then
        (v α * v β * star (v γ * v δ)).re else 0 := by
    convert he using 1
    apply Finset.sum_congr
    · ext ξ
      simp only [mem_erase, mem_univ]
    · intro ξ _
      rfl
  simpa only [Quad, Fintype.sum_prod_type, term] using he'

lemma row_expansion (v : ∀ q, Char q → ℂ) (q : ℕ) : row v q =
    ∑ α : Char q, ∑ β : Char q, ∑ γ : Char q, ∑ δ : Char q,
      if α * β = γ * δ ∧ α * β ≠ 1 ∧
        Nat.lcm (Nat.lcm α.conductor β.conductor)
          (Nat.lcm γ.conductor δ.conductor) = q then
        (v q α * v q β * star (v q γ * v q δ)).re else 0 := by
  simp only [row, Quad, Fintype.sum_prod_type, conductor, term]
  apply sum_congr rfl
  intro α _
  apply sum_congr rfl
  intro β _
  apply sum_congr rfl
  intro γ _
  apply sum_congr rfl
  intro δ _
  by_cases h₁ : α * β = γ * δ <;>
    by_cases h₂ : α * β ≠ 1 <;>
    by_cases h₃ : Nat.lcm (Nat.lcm α.conductor β.conductor)
      (Nat.lcm γ.conductor δ.conductor) = q <;>
    simp only [h₁, h₂, h₃, and_true, and_false, true_and, false_and, ite_true, ite_false]

lemma gram_divisors (x : ℝ) (Y D : ℕ) (hD : 0 < D) :
    gram D (EhG5Coeff.v x Y D) = ∑ d ∈ D.divisors, row (EhG5Coeff.v x Y) d := by
  haveI : NeZero D := ⟨hD.ne'⟩
  rw [gram_eq_total _ (EhG5Coeff.v_inv x Y D)]
  exact sum_divisors (EhG5Coeff.v x Y) (EhG5Coeff.v_lift x Y) D

end EhG5

open Finset

namespace EhG5Inversion

noncomputable def summatory (f : ℕ → ℝ) (D : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 D, f n

noncomputable def lift (f : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else f n, by simp⟩

theorem lift_pos (f : ℕ → ℝ) {n : ℕ} (hn : 0 < n) : lift f n = f n := by
  simp [lift, hn.ne']

theorem prefix_lift (f : ℕ → ℝ) (D : ℕ) : summatory (lift f) D = summatory f D := by
  apply sum_congr rfl
  intro n hn
  exact lift_pos f (by have := (mem_Icc.mp hn).1; omega)

theorem prefix_convolution (f g : ArithmeticFunction ℝ) (D : ℕ) :
    summatory (f * g : ArithmeticFunction ℝ) D =
      ∑ k ∈ Icc 1 D, f k * summatory g (D / k) := by
  have hi (t : ℕ) : Ioc 0 t = Icc 1 t := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  simpa only [hi, summatory] using ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f g D

theorem convolution_eq (row H : ℕ → ℝ)
    (h : ∀ D > 0, H D = ∑ d ∈ D.divisors, row d) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * lift row = lift H := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [ArithmeticFunction.coe_zeta_mul_apply, lift_pos H (Nat.pos_of_ne_zero hn),
      h n (Nat.pos_of_ne_zero hn)]
    apply sum_congr rfl
    intro d hd
    exact lift_pos row (Nat.pos_of_mem_divisors hd)

theorem prefix_eq_sum (row H : ℕ → ℝ)
    (h : ∀ D > 0, H D = ∑ d ∈ D.divisors, row d) (D : ℕ) :
    summatory H D = ∑ k ∈ Icc 1 D, summatory row (D / k) := by
  rw [← prefix_lift H, ← convolution_eq row H h, prefix_convolution]
  apply sum_congr rfl
  intro k hk
  have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hk0,
    prefix_lift]

theorem prefix_moebius (row H : ℕ → ℝ)
    (h : ∀ D > 0, H D = ∑ d ∈ D.divisors, row d) (D : ℕ) :
    summatory row D = ∑ k ∈ Icc 1 D,
      (ArithmeticFunction.moebius k : ℝ) * summatory H (D / k) := by
  have hinv : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * lift H =
      lift row := by
    rw [← convolution_eq row H h, ← mul_assoc,
      ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
  rw [← prefix_lift row, ← hinv, prefix_convolution]
  apply sum_congr rfl
  intro k hk
  rw [ArithmeticFunction.intCoe_apply, prefix_lift]

theorem summatory_identities (row H : ℕ → ℝ)
    (h : ∀ D > 0, H D = ∑ d ∈ D.divisors, row d) (D : ℕ) :
    (∑ q ∈ Icc 1 D, H q) =
      (∑ k ∈ Icc 1 D, ∑ q ∈ Icc 1 (D / k), row q) ∧
    (∑ q ∈ Icc 1 D, row q) =
      (∑ k ∈ Icc 1 D, (ArithmeticFunction.moebius k : ℝ) *
        ∑ q ∈ Icc 1 (D / k), H q) :=
  ⟨prefix_eq_sum row H h D, prefix_moebius row H h D⟩

end EhG5Inversion


theorem Conjectures.EhMomentFrontier.EhR4G5 : (by
  classical
  exact ∀ (x : ℝ) (Y : ℕ), 0 < x →
    let z := fun (r : ℕ) (ρ : DirichletCharacter ℂ r) =>
      ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * ρ (n : ZMod r)) -
        (if ρ = 1 then (x : ℂ) else 0)) / (Real.sqrt x : ℂ)
    let b := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      z χ.conductor χ.primitiveCharacter
    let H := fun (q : ℕ) (v : DirichletCharacter ℂ q → ℂ) =>
      ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        Complex.normSq (∑ χ : DirichletCharacter ℂ q, v (ξ * χ) * star (v χ))
    let v := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if Y < χ.conductor ^ 3 then b q χ else 0
    let row := fun q : ℕ =>
      ∑ α : DirichletCharacter ℂ q, ∑ β : DirichletCharacter ℂ q,
        ∑ γ : DirichletCharacter ℂ q, ∑ δ : DirichletCharacter ℂ q,
          if α * β = γ * δ ∧ α * β ≠ 1 ∧
            Nat.lcm (Nat.lcm α.conductor β.conductor)
              (Nat.lcm γ.conductor δ.conductor) = q then
            (v q α * v q β * star (v q γ * v q δ)).re else 0
    let A := fun t : ℕ => ∑ q ∈ Finset.Icc 1 t, row q
    let F := fun t : ℕ => ∑ q ∈ Finset.Icc 1 t, H q (v q)
    ∀ D : ℕ, 0 < D →
      H D (v D) = (∑ d ∈ D.divisors, row d) ∧
      F D = (∑ k ∈ Finset.Icc 1 D, A (D / k)) ∧
      A D = (∑ k ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius k : ℝ) * F (D / k))) := by
  classical
  intro x Y hx
  dsimp only
  intro D hD
  have h := EhG5.gram_divisors x Y D hD
  have hi := EhG5Inversion.summatory_identities (EhG5.row (EhG5Coeff.v x Y))
    (fun q => EhG5.gram q (EhG5Coeff.v x Y q)) (EhG5.gram_divisors x Y) D
  simpa only [EhG5.row_expansion, EhG5.gram, EhG5Coeff.v, EhG5Coeff.b, EhG5Coeff.z]
    using And.intro h hi
