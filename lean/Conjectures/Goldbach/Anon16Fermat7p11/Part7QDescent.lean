import Conjectures.Goldbach.Anon16Fermat7p11.Part7QBad
import Conjectures.Goldbach.Anon16Fermat7p11.Part5Selmer
import Conjectures.Goldbach.Anon16Fermat7p11.Part5Descent

noncomputable section
namespace F711.D0
open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField L := NumberField.of_module_finite K L

theorem parity_all {A V : K[X]} (ha : A.Monic) (hv : A ∣ d0-V^2)
    (v : HeightOneSpectrum O) : ∃ z : L, v.valuation L (signed A) = v.valuation L z ^ 2 := by
  by_cases hp : (154:O) ∈ v.asIdeal
  · exact parity_bad (signed_norm_square ha hv) v hp
  · exact parity_good ha hv v hp

section
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]

theorem even_principal (x : Eˣ)
    (he : ∀ v : HeightOneSpectrum (𝓞 E), ∃ z : E, v.valuation E x = v.valuation E z ^ 2) :
    push (principal E) (↑x) = 1 := by
  rw [push_mk,trivial_iff]
  have hn : FractionalIdeal.spanSingleton (𝓞 E)⁰ (x:E) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero
  obtain ⟨I,hI⟩ := Good.ideal_square hn (fun v => Good.even_count v x.ne_zero (he v))
  have hne : I ≠ 0 := by
    rintro rfl
    exact hn (by rw [← hI, zero_pow (by decide : (2:ℕ) ≠ 0)])
  exact ⟨Units.mk0 I hne, Units.ext hI⟩

variable [Module.Finite F E]

omit [NumberField E] in
theorem square_norm (x : Eˣ) (hx : IsSquare (Algebra.norm F (x : E))) :
    normSC F E (↑x) = 1 := by
  obtain ⟨a,ha⟩ := hx.exists_sq _
  have hn : a ≠ 0 := by
    intro h
    exact (Algebra.norm_ne_zero_iff.mpr x.ne_zero : Algebra.norm F (x:E) ≠ 0)
      (by rw [ha,h]; simp)
  exact (trivial_iff _).mpr ⟨Units.mk0 a hn, Units.ext ha.symm⟩

theorem global_of_valuation {x : E} (hx : x ≠ 0)
    (hn : IsSquare (Algebra.norm F x))
    (he : ∀ v : HeightOneSpectrum (𝓞 E), ∃ z : E, v.valuation E x = v.valuation E z ^ 2) :
    ∃ c : Global F E, c.val = (Descent.sc x).toMul := by
  let u := Units.mk0 x hx
  refine ⟨⟨↑u, square_norm u hn, even_principal u he⟩, ?_⟩
  rw [Descent.sc,dite_eq_right hx]
  rfl

end

theorem signed_global {A V : K[X]} (ha : A.Monic) (hc : IsCoprime d0 A) (hv : A ∣ d0-V^2) :
    ∃ c : Global K L, c.val = (Descent.sc (signed A)).toMul :=
  global_of_valuation (signed_ne hc) (signed_norm_square ha hv) (parity_all ha hv)

theorem d0_odd : Odd d0.natDegree := by rw [d0_degree]; decide

abbrev δ : Jac d0 →+ Descent.SC L := Descent.delta d0_odd

theorem kernel (P : Jac d0) : δ P = 0 ↔ ∃ Q : Jac d0, P = 2 • Q :=
  Descent.delta_kernel d0_degree d0_odd P

theorem pair_image {u v : K[X]} (hu : u.Monic) (hc : IsCoprime d0 u) (hv : u ∣ d0-v^2) :
    δ (Descent.cls (pairIdeal d0 u v)) = Descent.sc (signed u) := by
  rw [δ, Descent.delta_pair d0_odd hu hc hv]
  have he : AdjoinRoot.mk d0 (Descent.adjust d0 u) =
      signed u * (14 ^ u.natDegree : L)^2 := by
    rw [Descent.adjust, hu.leadingCoeff, one_mul, d0_leading, signed, map_mul,
      AdjoinRoot.mk_C, map_mul, map_pow, map_neg, map_ofNat, map_pow, map_neg,
      map_one, neg_eq_neg_one_mul (196:L), mul_pow, pow_right_comm (14:L) _ 2,
      show (14:L)^2 = 196 by norm_num]
    ring
  have hn : (14 ^ u.natDegree : L)^2 ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (by norm_num : (14:L) ≠ 0))
  rw [he, Descent.sc_mul (signed_ne hc) hn, Descent.sc_sq]
  exact add_zero (Descent.sc (signed u))

theorem image (P : Jac d0) :
    ∃ u v : K[X], u.Monic ∧ IsCoprime d0 u ∧ u ∣ d0-v^2 ∧
      δ P = Descent.sc (signed u) := by
  obtain ⟨u,v,hu,hc,hv,he⟩ := represent_pair Descent.d0_irreducible d0_degree P
  refine ⟨u,v,hu,hc,hv,?_⟩
  rcases he with e|e
  · rw [e, pair_image hu hc hv]
  rw [e,map_neg,pair_image hu hc hv]
  have h := Descent.sc_even (Descent.sc (signed u))
  rw [two_smul ℕ (Descent.sc (signed u))] at h
  exact (eq_neg_iff_add_eq_zero (a := Descent.sc (signed u)) (b := Descent.sc (signed u))).mpr h |>.symm

theorem image_global (P : Jac d0) : ∃ c : Global K L, c.val = (δ P).toMul := by
  obtain ⟨u,v,hu,hc,hv,he⟩ := image P
  rw [he]
  exact signed_global hu hc hv

abbrev doubles := (nsmulAddMonoidHom 2 : Jac d0 →+ Jac d0).range

theorem ker_eq : δ.ker = doubles := by
  ext P
  rw [AddMonoidHom.mem_ker, kernel]
  exact exists_congr fun Q => eq_comm

/-- The arithmetic descent gives an injection of the group modulo doubles
into the norm kernel on the classes with even finite valuations. -/
theorem mod_two_embedding : Nonempty ((Jac d0 ⧸ doubles) ↪ Global K L) := by
  classical
  choose r hr using (fun x : Jac d0 ⧸ doubles => QuotientAddGroup.mk_surjective x)
  choose c hc using (fun x => image_global (r x))
  refine ⟨⟨c, ?_⟩⟩
  intro x y h
  have he : δ (r x) = δ (r y) := by
    apply Additive.toMul.injective
    rw [← hc, ← hc, h]
  have he' : -(r x) + r y ∈ doubles := by
    rw [← ker_eq, AddMonoidHom.mem_ker, map_add, map_neg, he]
    exact neg_add_cancel (δ (r y))
  exact (hr x).symm.trans ((QuotientAddGroup.eq.mpr he').trans (hr y))

theorem weak_mordell_weil : Finite (Jac d0 ⧸ doubles) ∧
    Nat.card (Jac d0 ⧸ doubles) ≤ Nat.card (ClTwo L) * 32768 := by
  have := finite_global
  obtain ⟨e⟩ := mod_two_embedding
  exact ⟨Finite.of_injective e e.injective,
    (Nat.card_le_card_of_injective e e.injective).trans global_bound⟩

/-- A test vanishing on the local images and separating a full table of
global representatives suffices. The table may use any finite index type. -/
theorem descent_of_tests {ι B : Type} [Finite ι] [Zero B]
    (reps : ι → Global K L) (hc : Nat.card (ClTwo L) * 32768 ≤ Nat.card ι)
    (test : SC Lˣ → B) (hi : Function.Injective (fun i => test (reps i).val))
    (ht : ∀ u v : K[X], u.Monic → IsCoprime d0 u → u ∣ d0-v^2 →
      test (Descent.sc (signed u)).toMul = 0) (P : Jac d0) :
    ∃ Q : Jac d0, P = 2 • Q := by
  have hs := exhaust reps (fun _ _ h => hi (congrArg (fun c : Global K L => test c.val) h)) hc
  have hall (X : Jac d0) : test (δ X).toMul = 0 := by
    obtain ⟨u,v,hu,hco,hv,he⟩ := image X
    rw [he]
    exact ht u v hu hco hv
  obtain ⟨a,ha⟩ := image_global P
  obtain ⟨b,hb⟩ := image_global 0
  obtain ⟨i,rfl⟩ := hs a
  obtain ⟨j,rfl⟩ := hs b
  have hij : i = j := hi (by dsimp only; rw [ha,hb,hall,hall])
  rw [hij,hb,map_zero] at ha
  exact (kernel P).mp (Additive.toMul.injective ha.symm)

theorem torsion_of_tests (hfg : Module.Finite ℤ (Jac d0)) {ι B : Type} [Finite ι] [Zero B]
    (reps : ι → Global K L) (hc : Nat.card (ClTwo L) * 32768 ≤ Nat.card ι)
    (test : SC Lˣ → B) (hi : Function.Injective (fun i => test (reps i).val))
    (ht : ∀ u v : K[X], u.Monic → IsCoprime d0 u → u ∣ d0-v^2 →
      test (Descent.sc (signed u)).toMul = 0) (P : Jac d0) : Torsion P :=
  Descent.torsion_of_doubling (descent_of_tests reps hc test hi ht) P

end F711.D0
end
