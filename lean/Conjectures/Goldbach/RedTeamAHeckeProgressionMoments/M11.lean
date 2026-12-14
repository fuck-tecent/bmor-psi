import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M10

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.QuadDuality
section
noncomputable section
namespace RamanujanPetersson
structure QBasis (O : Type*) [CommRing O] where
  ω : O
  s : ℤ
  m : ℤ
  basis : ∀ z : O, ∃! uv : ℤ × ℤ, z = (uv.1 : O) + (uv.2 : O) * ω
  rel : ω ^ 2 = (s : O) * ω - (m : O)
namespace QBasis
variable {O : Type*} [CommRing O] (Q : QBasis O)
def x (z : O) : ℤ := (Q.basis z).choose.1
def y (z : O) : ℤ := (Q.basis z).choose.2
theorem eq_xy (z : O) : z = (Q.x z : O) + (Q.y z : O) * Q.ω := (Q.basis z).choose_spec.1
theorem coord_unique {z : O} {a b : ℤ} (h : z = (a : O) + (b : O) * Q.ω) :
    Q.x z = a ∧ Q.y z = b := by
  have := (Q.basis z).choose_spec.2 (a, b) h
  exact ⟨by rw [x, ← this], by rw [y, ← this]⟩
theorem x_add (a b : ℤ) : Q.x ((a : O) + (b : O) * Q.ω) = a := (Q.coord_unique rfl).1
theorem y_add (a b : ℤ) : Q.y ((a : O) + (b : O) * Q.ω) = b := (Q.coord_unique rfl).2
theorem x_add' (z w : O) : Q.x (z + w) = Q.x z + Q.x w := by
  have h : z + w = ((Q.x z + Q.x w : ℤ) : O) + ((Q.y z + Q.y w : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z, Q.eq_xy w]
    push_cast; ring
  exact (Q.coord_unique h).1
theorem y_add' (z w : O) : Q.y (z + w) = Q.y z + Q.y w := by
  have h : z + w = ((Q.x z + Q.x w : ℤ) : O) + ((Q.y z + Q.y w : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z, Q.eq_xy w]
    push_cast; ring
  exact (Q.coord_unique h).2
theorem y_mul_int (n : ℤ) (z : O) : Q.y ((n : O) * z) = n * Q.y z := by
  have h : (n : O) * z = ((n * Q.x z : ℤ) : O) + ((n * Q.y z : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z]
    push_cast; ring
  exact (Q.coord_unique h).2
theorem x_mul_int (n : ℤ) (z : O) : Q.x ((n : O) * z) = n * Q.x z := by
  have h : (n : O) * z = ((n * Q.x z : ℤ) : O) + ((n * Q.y z : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z]
    push_cast; ring
  exact (Q.coord_unique h).1
theorem eq_zero_of_coords {z : O} (hx : Q.x z = 0) (hy : Q.y z = 0) : z = 0 := by
  rw [Q.eq_xy z, hx, hy]; simp
theorem y_mul_omega (z : O) : Q.y (z * Q.ω) = Q.x z + Q.s * Q.y z := by
  have h : z * Q.ω = ((-(Q.m * Q.y z) : ℤ) : O) + ((Q.x z + Q.s * Q.y z : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z]
    push_cast
    linear_combination (Q.y z : O) * Q.rel
  exact (Q.coord_unique h).2
theorem nondeg_mod {N : ℤ} {z : O} (h1 : N ∣ Q.y z) (h2 : N ∣ Q.y (z * Q.ω)) :
    N ∣ Q.x z ∧ N ∣ Q.y z := by
  refine ⟨?_, h1⟩
  rw [Q.y_mul_omega] at h2
  have : N ∣ Q.s * Q.y z := Dvd.dvd.mul_left h1 _
  exact (dvd_add_left this).1 h2
end QBasis
open QBasis
variable {O : Type*} [CommRing O] (Q : QBasis O) (N : ℕ)
abbrev nIdeal : Ideal O := Ideal.span {(N : O)}
abbrev QuotN := O ⧸ (nIdeal N : Ideal O)
theorem mem_nIdeal_iff {z : O} : z ∈ (nIdeal N : Ideal O) ↔ (N : ℤ) ∣ Q.x z ∧ (N : ℤ) ∣ Q.y z := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, rfl⟩
    have h1 := Q.x_mul_int (N : ℤ) r
    have h2 := Q.y_mul_int (N : ℤ) r
    have e : r * (N : O) = ((N : ℤ) : O) * r := by push_cast; ring
    rw [e, h1, h2]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨(a : O) + (b : O) * Q.ω, ?_⟩
    conv_rhs => rw [Q.eq_xy z, ha, hb]
    push_cast; ring
def yN (a : QuotN N (O := O)) : ZMod N :=
  (Q.y (Ideal.Quotient.mk_surjective a).choose : ZMod N)
theorem yN_mk (z : O) : yN Q N (Ideal.Quotient.mk _ z) = (Q.y z : ZMod N) := by
  unfold yN
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (nIdeal N : Ideal O) z)).choose_spec
  set w := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (nIdeal N : Ideal O) z)).choose
  have : w - z ∈ (nIdeal N : Ideal O) := by
    rw [← Ideal.Quotient.eq]; exact h
  have hy : (N : ℤ) ∣ Q.y (w - z) := ((mem_nIdeal_iff Q N).1 this).2
  have : Q.y w - Q.y z = Q.y (w - z) := by
    have := Q.y_add' (w - z) z
    rw [sub_add_cancel] at this
    linarith
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  rw [← this] at hy
  have := dvd_neg.2 hy
  simpa using this
theorem yN_add (a b : QuotN N (O := O)) : yN Q N (a + b) = yN Q N a + yN Q N b := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_add, yN_mk, yN_mk, yN_mk, Q.y_add']
  push_cast; rfl
theorem yN_zero : yN Q N (0 : QuotN N (O := O)) = 0 := by
  have := yN_mk Q N (0 : O)
  rw [map_zero] at this
  rw [this]
  have : Q.y (0 : O) = 0 := by
    have := Q.y_add' 0 0
    simpa using this
  simp [this]
theorem yN_neg (a : QuotN N (O := O)) : yN Q N (-a) = - yN Q N a := by
  have h := yN_add Q N a (-a)
  rw [add_neg_cancel, yN_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm
theorem eq_zero_of_yN_mul_eq_zero {g : QuotN N (O := O)}
    (h : ∀ h' : QuotN N (O := O), yN Q N (g * h') = 0) : g = 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective g
  have h1 := h (Ideal.Quotient.mk _ 1)
  have h2 := h (Ideal.Quotient.mk _ Q.ω)
  rw [← map_mul, mul_one, yN_mk, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  rw [← map_mul, yN_mk, ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  obtain ⟨hx, hy⟩ := Q.nondeg_mod h1 h2
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_nIdeal_iff Q N]
  exact ⟨hx, hy⟩
variable [NeZero N]
def fN (u v : ZMod N) : QuotN N (O := O) :=
  Ideal.Quotient.mk (nIdeal N : Ideal O) ((u.val : O) + (v.val : O) * Q.ω)
include Q in
theorem fN_bijective : Function.Bijective (fun p : ZMod N × ZMod N => fN Q N p.1 p.2) := by
  constructor
  · rintro ⟨u, v⟩ ⟨u', v'⟩ h
    simp only [fN] at h
    rw [Ideal.Quotient.eq, mem_nIdeal_iff Q N] at h
    have e : ((u.val : ℕ) : O) + ((v.val : ℕ) : O) * Q.ω -
        (((u'.val : ℕ) : O) + ((v'.val : ℕ) : O) * Q.ω) =
        ((((u.val : ℤ) - u'.val : ℤ)) : O) + ((((v.val : ℤ) - v'.val : ℤ)) : O) * Q.ω := by
      push_cast; ring
    rw [e, Q.x_add, Q.y_add] at h
    obtain ⟨h1, h2⟩ := h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
    simp only [ZMod.natCast_val, Int.cast_sub, ZMod.intCast_cast, ZMod.cast_id', id_eq] at h1 h2
    exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
  · intro a
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℤ, z = (a : O) + (b : O) * Q.ω := ⟨Q.x z, Q.y z, Q.eq_xy z⟩
    refine ⟨((a : ZMod N), (b : ZMod N)), ?_⟩
    simp only [fN]
    rw [Ideal.Quotient.eq, mem_nIdeal_iff Q N]
    have this : (((a : ZMod N).val : ℕ) : O) + (((b : ZMod N).val : ℕ) : O) * Q.ω -
        ((a : O) + (b : O) * Q.ω) =
        ((((a : ZMod N).val : ℤ) - a : ℤ) : O) + ((((b : ZMod N).val : ℤ) - b : ℤ) : O) * Q.ω := by
      push_cast; ring
    rw [this, Q.x_add, Q.y_add]
    refine ⟨?_, ?_⟩ <;>
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
include Q in
theorem finite_quotN : Finite (QuotN N (O := O)) :=
  Finite.of_surjective _ (fN_bijective Q N).2
include Q in
theorem card_quotN : Nat.card (QuotN N (O := O)) = N ^ 2 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (fN_bijective Q N)), Nat.card_prod, Nat.card_zmod]
  ring
def pairΦ : Multiplicative (QuotN N (O := O)) →*
    (Multiplicative (QuotN N (O := O)) →* ℂˣ) where
  toFun g :=
    { toFun := fun h => Circle.toUnits (ZMod.toCircle (yN Q N (g.toAdd * h.toAdd)))
      map_one' := by simp [yN_zero]
      map_mul' := fun h₁ h₂ => by
        simp [mul_add, yN_add, AddChar.map_add_eq_mul] }
  map_one' := by
    ext h
    simp [yN_zero]
  map_mul' g₁ g₂ := by
    ext h
    simp [add_mul, yN_add, AddChar.map_add_eq_mul]
theorem pairΦ_apply (g h : Multiplicative (QuotN N (O := O))) :
    pairΦ Q N g h = Circle.toUnits (ZMod.toCircle (yN Q N (g.toAdd * h.toAdd))) := rfl
theorem pairΦ_eq_one_iff (g h : Multiplicative (QuotN N (O := O))) :
    pairΦ Q N g h = 1 ↔ yN Q N (g.toAdd * h.toAdd) = 0 := by
  rw [pairΦ_apply]
  constructor
  · intro hh
    have : ZMod.toCircle (yN Q N (g.toAdd * h.toAdd)) = 1 := by
      have := congrArg (fun u : ℂˣ => (u : ℂ)) hh
      simpa [Circle.ext_iff] using this
    have h0 : ZMod.toCircle (yN Q N (g.toAdd * h.toAdd)) = ZMod.toCircle (0 : ZMod N) := by
      rw [this]; simp
    exact ZMod.injective_toCircle h0
  · intro hh
    rw [hh]; simp
theorem pairΦ_injective : Function.Injective (pairΦ Q N (O := O)) := by
  intro g g' hgg
  have hd : g.toAdd + -g'.toAdd = 0 := by
    apply eq_zero_of_yN_mul_eq_zero Q N
    intro h'
    have h1 := (pairΦ_eq_one_iff Q N (g * g'⁻¹) (Multiplicative.ofAdd h')).1 (by
      rw [map_mul, map_inv, hgg]
      simp)
    simpa using h1
  have : g.toAdd = g'.toAdd := by
    have := add_neg_eq_zero.1 hd
    exact this
  exact this
theorem pairΦ_symm (g h : Multiplicative (QuotN N (O := O))) :
    pairΦ Q N g h = pairΦ Q N h g := by
  rw [pairΦ_apply, pairΦ_apply, mul_comm]
def ideSub (I : Ideal O) : Subgroup (Multiplicative (QuotN N (O := O))) :=
  ((I.map (Ideal.Quotient.mk (nIdeal N : Ideal O))).toAddSubgroup).toSubgroup
theorem mem_perp_iff (I : Ideal O) (g : Multiplicative (QuotN N (O := O))) :
    g ∈ perp (pairΦ Q N) (ideSub N I) ↔
      ∀ a ∈ I, Ideal.Quotient.mk (nIdeal N : Ideal O) a * g.toAdd = 0 := by
  constructor
  · intro hg a ha
    rw [mul_comm]
    apply eq_zero_of_yN_mul_eq_zero Q N
    intro h'
    have hm : Ideal.Quotient.mk (nIdeal N : Ideal O) a * h' ∈
        I.map (Ideal.Quotient.mk (nIdeal N : Ideal O)) :=
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
    have := (pairΦ_eq_one_iff Q N g (Multiplicative.ofAdd _)).1
      (hg (Multiplicative.ofAdd (Ideal.Quotient.mk (nIdeal N : Ideal O) a * h')) hm)
    simpa [mul_assoc] using this
  · intro hg h hh
    have hh' : h.toAdd ∈ I.map (Ideal.Quotient.mk (nIdeal N : Ideal O)) := hh
    rw [pairΦ_eq_one_iff]
    obtain ⟨a, ha, hah⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hh'
    rw [← hah, mul_comm, hg a ha]
    exact yN_zero Q N
include Q in
theorem card_ann (I : Ideal O) (hI : (N : O) ∈ I) :
    Nat.card {z : QuotN N (O := O) // ∀ a ∈ I, Ideal.Quotient.mk (nIdeal N : Ideal O) a * z = 0} =
      Nat.card (O ⧸ I) := by
  have := finite_quotN Q N
  have h1 : Nat.card {z : QuotN N (O := O) // ∀ a ∈ I,
      Ideal.Quotient.mk (nIdeal N : Ideal O) a * z = 0} =
      Nat.card (perp (pairΦ Q N) (ideSub N I)) := by
    refine Nat.card_congr
      { toFun := fun z => ⟨Multiplicative.ofAdd z.1, (mem_perp_iff Q N I _).2 z.2⟩
        invFun := fun g => ⟨g.1.toAdd, (mem_perp_iff Q N I g.1).1 g.2⟩
        left_inv := fun z => rfl
        right_inv := fun g => rfl }
  rw [h1, card_perp (pairΦ Q N) (pairΦ_injective Q N)]
  have h2 : Nat.card (Multiplicative (QuotN N (O := O)) ⧸ ideSub N I) =
      Nat.card (QuotN N (O := O) ⧸ (I.map (Ideal.Quotient.mk (nIdeal N : Ideal O)))) := by
    change (ideSub N I).index = _
    unfold ideSub
    rw [AddSubgroup.index_toSubgroup]
    rfl
  rw [h2]
  have hle : (nIdeal N : Ideal O) ≤ I := by
    rw [Ideal.span_le]; simpa using hI
  have e := (DoubleQuot.quotQuotEquivQuotSup (nIdeal N : Ideal O) I).toEquiv.trans
    (Ideal.quotEquivOfEq (sup_eq_right.2 hle)).toEquiv
  exact Nat.card_congr e
include Q in
theorem ann_ann (I : Ideal O) (x : QuotN N (O := O)) :
    (∀ z : QuotN N (O := O), (∀ a ∈ I, Ideal.Quotient.mk (nIdeal N : Ideal O) a * z = 0) →
      x * z = 0) ↔ x ∈ I.map (Ideal.Quotient.mk (nIdeal N : Ideal O)) := by
  have := finite_quotN Q N
  have key := mem_iff_forall_perp (pairΦ Q N) (pairΦ_injective Q N) (pairΦ_symm Q N)
    (ideSub N I) (Multiplicative.ofAdd x)
  have hx : Multiplicative.ofAdd x ∈ ideSub N I ↔
      x ∈ I.map (Ideal.Quotient.mk (nIdeal N : Ideal O)) :=
    Iff.rfl
  rw [← hx, key]
  constructor
  · intro h g hg
    rw [pairΦ_eq_one_iff]
    have := h g.toAdd ((mem_perp_iff Q N I g).1 hg)
    simpa using (by rw [this]; exact yN_zero Q N : yN Q N (x * g.toAdd) = 0)
  · intro h z hz
    apply eq_zero_of_yN_mul_eq_zero Q N
    intro h'
    have hz' : Multiplicative.ofAdd (z * h') ∈ perp (pairΦ Q N) (ideSub N I) := by
      rw [mem_perp_iff]
      intro a ha
      change Ideal.Quotient.mk (nIdeal N : Ideal O) a * (z * h') = 0
      rw [← mul_assoc, hz a ha, zero_mul]
    have := (pairΦ_eq_one_iff Q N _ _).1 (h _ hz')
    simpa [mul_assoc] using this
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Volcano.UpAlg
section
section
namespace RamanujanPetersson.Up
theorem exists_root_of_disc (ℓ : ℕ) (hℓ : ℓ.Prime) (s m D : ℤ)
    (hD : 4 * m - s ^ 2 = (ℓ : ℤ) ^ 2 * D) (hmod : D % 4 = 0 ∨ D % 4 = 3) :
    ∃ r : ℤ, (ℓ : ℤ) ∣ s - 2 * r ∧ (ℓ : ℤ) ^ 2 ∣ r ^ 2 - s * r + m := by
  by_cases h2 : ℓ = 2
  · subst h2
    have hs : (2 : ℤ) ∣ s := by
      have : (s ^ 2) % 2 = 0 := by push_cast at hD; omega
      rcases Int.emod_two_eq_zero_or_one s with h | h
      · exact Int.dvd_of_emod_eq_zero h
      · exfalso
        obtain ⟨k, hk⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
        subst hk
        ring_nf at this; omega
    obtain ⟨s', rfl⟩ := hs
    push_cast at hD
    have hD' : m - s' ^ 2 = D := by nlinarith
    rcases hmod with h | h
    · refine ⟨s', ⟨0, by push_cast; ring⟩, ?_⟩
      have : s' ^ 2 - 2 * s' * s' + m = D := by nlinarith
      push_cast
      rw [show s' ^ 2 - 2 * s' * s' + m = D by nlinarith]
      omega
    · refine ⟨s' + 1, ⟨-1, by ring⟩, ?_⟩
      push_cast
      have : (s' + 1) ^ 2 - 2 * s' * (s' + 1) + m = D + 1 := by nlinarith
      rw [this]
      omega
  · have hcop : IsCoprime (2 : ℤ) (ℓ : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have := (Nat.coprime_primes Nat.prime_two hℓ).2 (Ne.symm h2)
      exact_mod_cast this
    have hcop2 : IsCoprime (2 : ℤ) ((ℓ : ℤ) ^ 2) := hcop.pow_right
    obtain ⟨u, v, huv⟩ := hcop2
    refine ⟨s * u, ?_, ?_⟩
    · refine ⟨s * v * (ℓ : ℤ), ?_⟩
      have : s - 2 * (s * u) = s * (ℓ : ℤ) ^ 2 * v := by linear_combination (-s) * huv
      rw [this]; ring
    · have h4 : (4 : ℤ) * ((s * u) ^ 2 - s * (s * u) + m) =
          (2 * (s * u) - s) ^ 2 + (4 * m - s ^ 2) := by ring
      have e1 : 2 * (s * u) - s = -(s * (ℓ : ℤ) ^ 2 * v) := by linear_combination s * huv
      have hdvd : (ℓ : ℤ) ^ 2 ∣ 4 * ((s * u) ^ 2 - s * (s * u) + m) := by
        rw [h4, hD, e1]
        exact ⟨(s * v) ^ 2 * (ℓ : ℤ) ^ 2 + D, by ring⟩
      have hc4 : IsCoprime ((ℓ : ℤ) ^ 2) 4 := by
        have : IsCoprime (ℓ : ℤ) 2 := hcop.symm
        have := this.pow_left (m := 2)
        simpa using this.mul_right this
      exact hc4.dvd_of_dvd_mul_left hdvd
theorem disc_of_upcond (ℓ e : ℕ) (hℓ : 0 < ℓ) (he : 0 < e) (s m T : ℤ)
    (hdisc : (e : ℤ) ^ 2 * (4 * m - s ^ 2) = T) (h1 : ((ℓ * e : ℕ) : ℤ) ^ 2 ∣ T)
    (h2 : (T / ((ℓ * e : ℕ) : ℤ) ^ 2) % 4 = 0 ∨ (T / ((ℓ * e : ℕ) : ℤ) ^ 2) % 4 = 3) :
    ∃ D : ℤ, 4 * m - s ^ 2 = (ℓ : ℤ) ^ 2 * D ∧ (D % 4 = 0 ∨ D % 4 = 3) := by
  have he0 : ((e : ℤ) ^ 2) ≠ 0 := by positivity
  obtain ⟨k, hk⟩ := h1
  refine ⟨k, ?_, ?_⟩
  · have : (e : ℤ) ^ 2 * (4 * m - s ^ 2) = (e : ℤ) ^ 2 * ((ℓ : ℤ) ^ 2 * k) := by
      rw [hdisc, hk]; push_cast; ring
    exact mul_left_cancel₀ he0 this
  · have hq : T / ((ℓ * e : ℕ) : ℤ) ^ 2 = k := by
      rw [hk]
      have hne : ((ℓ * e : ℕ) : ℤ) ^ 2 ≠ 0 := by
        have : (ℓ * e : ℕ) ≠ 0 := (Nat.mul_pos hℓ he).ne'
        positivity
      exact Int.mul_ediv_cancel_left _ hne
    rwa [hq] at h2
theorem coord_unique {X : Type*} [AddCommGroup X] [Finite X] (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hcard : Nat.card X = ℓ ^ 4) (hkill : ∀ z : X, ((ℓ : ℤ) ^ 2) • z = 0)
    (γ : X →+ X) (P : X) (hcyc : ∀ z : X, ∃ a b : ℤ, z = a • P + b • γ P)
    (a b : ℤ) (h : a • P + b • γ P = 0) : (ℓ : ℤ) ^ 2 ∣ a ∧ (ℓ : ℤ) ^ 2 ∣ b := by
  classical
  let := Fintype.ofFinite X
  set n : ℕ := ℓ ^ 2 with hn
  have hn0 : 0 < n := by positivity
  let f : Fin n × Fin n → X := fun ij => (ij.1 : ℤ) • P + (ij.2 : ℤ) • γ P
  have hred : ∀ (k : ℤ) (z : X), k • z = (k % (n : ℤ)) • z := by
    intro k z
    conv_lhs => rw [← Int.emod_add_mul_ediv k n]
    rw [add_smul, mul_comm, mul_smul]
    have : ((n : ℤ)) • z = 0 := by rw [hn]; push_cast; exact hkill z
    rw [this]; simp
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨a, b, rfl⟩ := hcyc z
    refine ⟨(⟨(a % n).toNat, ?_⟩, ⟨(b % n).toNat, ?_⟩), ?_⟩
    · have := Int.emod_lt_of_pos a (show (0 : ℤ) < n by exact_mod_cast hn0)
      have h0 := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
      omega
    · have := Int.emod_lt_of_pos b (show (0 : ℤ) < n by exact_mod_cast hn0)
      have h0 := Int.emod_nonneg b (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
      omega
    · simp only [f]
      have h0a := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
      have h0b := Int.emod_nonneg b (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
      rw [Int.toNat_of_nonneg h0a, Int.toNat_of_nonneg h0b, ← hred, ← hred]
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨hsurj, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [← Nat.card_eq_fintype_card, hcard, hn]; ring
  have hinj := hbij.1
  have h0 : f (⟨(a % n).toNat, by
        have := Int.emod_lt_of_pos a (show (0 : ℤ) < n by exact_mod_cast hn0)
        have h0 := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
        omega⟩, ⟨(b % n).toNat, by
        have := Int.emod_lt_of_pos b (show (0 : ℤ) < n by exact_mod_cast hn0)
        have h0 := Int.emod_nonneg b (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
        omega⟩) = f (⟨0, hn0⟩, ⟨0, hn0⟩) := by
    simp only [f]
    have h0a := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
    have h0b := Int.emod_nonneg b (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
    rw [Int.toNat_of_nonneg h0a, Int.toNat_of_nonneg h0b, ← hred, ← hred, h]
    simp
  have := hinj h0
  simp only [Prod.mk.injEq, Fin.mk.injEq] at this
  obtain ⟨ha, hb⟩ := this
  have ha' : a % (n : ℤ) = 0 := by
    have h0a := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
    omega
  have hb' : b % (n : ℤ) = 0 := by
    have h0b := Int.emod_nonneg b (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
    omega
  refine ⟨?_, ?_⟩
  · have := Int.dvd_of_emod_eq_zero ha'; rw [hn] at this; exact_mod_cast this
  · have := Int.dvd_of_emod_eq_zero hb'; rw [hn] at this; exact_mod_cast this
theorem apply_comb {X : Type*} [AddCommGroup X] (ℓ : ℕ) (c d : ℤ) (γ : X →+ X)
    (hγ : ∀ z, γ (γ z) = ((ℓ : ℤ) * c) • γ z - ((ℓ : ℤ) ^ 2 * d) • z) (Q : X) (a b u v : ℤ) :
    a • (u • Q + v • γ Q) + b • γ (u • Q + v • γ Q) =
      (a * u - (ℓ : ℤ) ^ 2 * d * b * v) • Q + (a * v + b * u + (ℓ : ℤ) * c * b * v) • γ Q := by
  rw [map_add, map_zsmul, map_zsmul, hγ]
  module
theorem smul_comb_zero {T : Type*} [AddCommGroup T] (ℓ : ℕ)
    (hk : ∀ z : T, ((ℓ : ℤ) ^ 2) • z = 0) (R w : T) (a b : ℤ) (ha : (ℓ : ℤ) ^ 2 ∣ a)
    (hb : (ℓ : ℤ) ^ 2 ∣ b) : a • R + b • w = 0 := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  rw [mul_comm, mul_smul, mul_smul ((ℓ : ℤ) ^ 2) b' w, hk, hk]; simp
theorem isCoprime_sq_of_not_dvd (ℓ : ℕ) (hℓ : ℓ.Prime) (u : ℤ) (h : ¬ (ℓ : ℤ) ∣ u) :
    IsCoprime ((ℓ : ℤ) ^ 2) u := by
  have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.1 hℓ
  exact ((hp.irreducible.coprime_iff_not_dvd).2 h).pow_left
theorem dvd_of_coord {ℓ : ℕ} (hℓ : ℓ.Prime) (u v a b c d : ℤ) (hnd : ¬ (ℓ : ℤ) ∣ u)
    (h1 : (ℓ : ℤ) ^ 2 ∣ a * u - (ℓ : ℤ) ^ 2 * d * b * v)
    (h2 : (ℓ : ℤ) ^ 2 ∣ a * v + b * u + (ℓ : ℤ) * c * b * v) :
    (ℓ : ℤ) ^ 2 ∣ a ∧ (ℓ : ℤ) ^ 2 ∣ b := by
  have hcop1 := isCoprime_sq_of_not_dvd ℓ hℓ u hnd
  have ha : (ℓ : ℤ) ^ 2 ∣ a := by
    have e : a * u = (a * u - (ℓ : ℤ) ^ 2 * d * b * v) + (ℓ : ℤ) ^ 2 * (d * b * v) := by ring
    have : (ℓ : ℤ) ^ 2 ∣ a * u := by rw [e]; exact dvd_add h1 (dvd_mul_right _ _)
    exact hcop1.dvd_of_dvd_mul_right this
  refine ⟨ha, ?_⟩
  have hnd' : ¬ (ℓ : ℤ) ∣ u + (ℓ : ℤ) * c * v := by
    intro h
    apply hnd
    have e : u = (u + (ℓ : ℤ) * c * v) - (ℓ : ℤ) * (c * v) := by ring
    rw [e]; exact dvd_sub h (dvd_mul_right _ _)
  have hcop2 := isCoprime_sq_of_not_dvd ℓ hℓ _ hnd'
  have : (ℓ : ℤ) ^ 2 ∣ b * (u + (ℓ : ℤ) * c * v) := by
    obtain ⟨a', rfl⟩ := ha
    have e : b * (u + (ℓ : ℤ) * c * v) =
        ((ℓ : ℤ) ^ 2 * a' * v + b * u + (ℓ : ℤ) * c * b * v) - (ℓ : ℤ) ^ 2 * (a' * v) := by ring
    rw [e]; exact dvd_sub h2 (dvd_mul_right _ _)
  exact hcop2.dvd_of_dvd_mul_right this
theorem up_contradiction {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (c d : ℤ)
    (hcX : Nat.card X = ℓ ^ 4) (hcY : Nat.card Y = ℓ ^ 4)
    (hkX : ∀ z : X, ((ℓ : ℤ) ^ 2) • z = 0) (hkY : ∀ z : Y, ((ℓ : ℤ) ^ 2) • z = 0)
    (γx : X →+ X) (γy : Y →+ Y)
    (hγx : ∀ z, γx (γx z) = ((ℓ : ℤ) * c) • γx z - ((ℓ : ℤ) ^ 2 * d) • z)
    (hγy : ∀ z, γy (γy z) = ((ℓ : ℤ) * c) • γy z - ((ℓ : ℤ) ^ 2 * d) • z)
    (P : X) (Q : Y) (hP : ∀ z : X, ∃ a b : ℤ, z = a • P + b • γx P)
    (hQ : ∀ z : Y, ∃ a b : ℤ, z = a • Q + b • γy Q)
    (Φ : X →+ Y) (Ψ : Y →+ X) (hΦ : ∀ z, Φ (γx z) = γy (Φ z)) (hΨ : ∀ z, Ψ (γy z) = γx (Ψ z))
    (hΨΦ : ∀ z, Ψ (Φ z) = (ℓ : ℤ) • z)
    (hg : ∃ g, g ≠ 0 ∧ Φ g = 0) (hh : ∃ h, h ≠ 0 ∧ Ψ h = 0) : False := by
  have hℓ0 : 0 < ℓ := hℓ.pos
  obtain ⟨u0, v0, hu⟩ := hQ (Φ P)
  obtain ⟨u1, v1, hv⟩ := hP (Ψ Q)
  have hΦcomb : ∀ a b : ℤ, Φ (a • P + b • γx P) =
      (a * u0 - (ℓ : ℤ) ^ 2 * d * b * v0) • Q +
        (a * v0 + b * u0 + (ℓ : ℤ) * c * b * v0) • γy Q := by
    intro a b
    rw [map_add, map_zsmul, map_zsmul, hΦ, hu]
    exact apply_comb ℓ c d γy hγy Q a b u0 v0
  have hΨcomb : ∀ a b : ℤ, Ψ (a • Q + b • γy Q) =
      (a * u1 - (ℓ : ℤ) ^ 2 * d * b * v1) • P +
        (a * v1 + b * u1 + (ℓ : ℤ) * c * b * v1) • γx P := by
    intro a b
    rw [map_add, map_zsmul, map_zsmul, hΨ, hv]
    exact apply_comb ℓ c d γx hγx P a b u1 v1
  have hu0 : (ℓ : ℤ) ∣ u0 := by
    by_contra hnd
    obtain ⟨g, hg0, hΦg⟩ := hg
    obtain ⟨a, b, rfl⟩ := hP g
    rw [hΦcomb] at hΦg
    obtain ⟨h1, h2⟩ := coord_unique ℓ hℓ0 hcY hkY γy Q hQ _ _ hΦg
    obtain ⟨ha, hb⟩ := dvd_of_coord hℓ u0 v0 a b c d hnd h1 h2
    exact hg0 (smul_comb_zero ℓ hkX P _ a b ha hb)
  have hu1 : (ℓ : ℤ) ∣ u1 := by
    by_contra hnd
    obtain ⟨h, hh0, hΨh⟩ := hh
    obtain ⟨a, b, rfl⟩ := hQ h
    rw [hΨcomb] at hΨh
    obtain ⟨h1, h2⟩ := coord_unique ℓ hℓ0 hcX hkX γx P hP _ _ hΨh
    obtain ⟨ha, hb⟩ := dvd_of_coord hℓ u1 v1 a b c d hnd h1 h2
    exact hh0 (smul_comb_zero ℓ hkY Q _ a b ha hb)
  have hmain : Ψ (Φ P) = (ℓ : ℤ) • P := hΨΦ P
  rw [hu, hΨcomb] at hmain
  have hzero : (u0 * u1 - (ℓ : ℤ) ^ 2 * d * v0 * v1 - ℓ) • P +
      (u0 * v1 + v0 * u1 + (ℓ : ℤ) * c * v0 * v1) • γx P = 0 := by
    rw [sub_smul]
    have : (u0 * u1 - (ℓ : ℤ) ^ 2 * d * v0 * v1) • P +
        (u0 * v1 + v0 * u1 + (ℓ : ℤ) * c * v0 * v1) • γx P = (ℓ : ℤ) • P := hmain
    rw [← this]; abel
  obtain ⟨h1, -⟩ := coord_unique ℓ hℓ0 hcX hkX γx P hP _ _ hzero
  obtain ⟨k0, hk0⟩ := hu0
  obtain ⟨k1, hk1⟩ := hu1
  have hdv : (ℓ : ℤ) ^ 2 ∣ (ℓ : ℤ) := by
    have h2 : (ℓ : ℤ) ^ 2 ∣ u0 * u1 := ⟨k0 * k1, by rw [hk0, hk1]; ring⟩
    have h3 : (ℓ : ℤ) ^ 2 ∣ (ℓ : ℤ) ^ 2 * d * v0 * v1 := ⟨d * v0 * v1, by ring⟩
    have h4 := dvd_sub (dvd_sub h2 h3) h1
    have e : (u0 * u1 - (ℓ : ℤ) ^ 2 * d * v0 * v1) - (u0 * u1 - (ℓ : ℤ) ^ 2 * d * v0 * v1 - ℓ)
        = (ℓ : ℤ) := by ring
    rw [e] at h4; exact h4
  have hle := Int.le_of_dvd (by exact_mod_cast hℓ0) hdv
  have : (2 : ℤ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  nlinarith
end RamanujanPetersson.Up
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Volcano.UpBasis
section
section
namespace RamanujanPetersson.Up
theorem coord_eq {R : Type*} [CommRing R] (ω' : R)
    (hcoord : ∀ z : R, ∃! uv : ℤ × ℤ, z = (uv.1 : R) + (uv.2 : R) * ω') (a b a' b' : ℤ)
    (h : (a : R) + (b : R) * ω' = (a' : R) + (b' : R) * ω') : a = a' ∧ b = b' := by
  have := (hcoord ((a : R) + (b : R) * ω')).unique (y₁ := (a, b)) (y₂ := (a', b')) rfl h
  simpa [Prod.ext_iff] using this
theorem coordMap_bijective_of_disc {R : Type*} [CommRing R] [IsDomain R] (ω' B : R) (s' m' s m : ℤ)
    (hω' : ω' ^ 2 = (s' : R) * ω' - (m' : R)) (hB : B ^ 2 = (s : R) * B - (m : R))
    (hdisc : 4 * m - s ^ 2 = 4 * m' - s' ^ 2)
    (hcoord : ∀ z : R, ∃! uv : ℤ × ℤ, z = (uv.1 : R) + (uv.2 : R) * ω') (u3 v3 : ℤ)
    (hB' : B = (u3 : R) + (v3 : R) * ω') : Function.Bijective (coordMap B) := by
  have hsq : (2 * B - (s : R)) ^ 2 = (2 * ω' - (s' : R)) ^ 2 := by
    have h1 : (2 * B - (s : R)) ^ 2 = ((s ^ 2 - 4 * m : ℤ) : R) := by
      push_cast; linear_combination 4 * hB
    have h2 : (2 * ω' - (s' : R)) ^ 2 = ((s' ^ 2 - 4 * m' : ℤ) : R) := by
      push_cast; linear_combination 4 * hω'
    rw [h1, h2]
    congr 1; linarith
  have hv : v3 = 1 ∨ v3 = -1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · have h' : ((2 * u3 - s : ℤ) : R) + ((2 * v3 : ℤ) : R) * ω' =
          ((-s' : ℤ) : R) + ((2 : ℤ) : R) * ω' := by
        push_cast; rw [hB'] at h; linear_combination h
      have := (coord_eq ω' hcoord _ _ _ _ h').2
      left; omega
    · have h' : ((2 * u3 - s : ℤ) : R) + ((2 * v3 : ℤ) : R) * ω' =
          ((s' : ℤ) : R) + ((-2 : ℤ) : R) * ω' := by
        push_cast; rw [hB'] at h; linear_combination h
      have := (coord_eq ω' hcoord _ _ _ _ h').2
      right; omega
  have hv2 : v3 * v3 = 1 := by rcases hv with rfl | rfl <;> norm_num
  have hω'eq : ω' = (v3 : R) * B - ((v3 * u3 : ℤ) : R) := by
    have : ((v3 * v3 : ℤ) : R) = 1 := by rw [hv2]; simp
    push_cast at this ⊢
    rw [hB']; linear_combination (-ω') * this
  refine ⟨fun a b hab => ?_, fun z => ?_⟩
  · obtain ⟨u, v⟩ := a
    obtain ⟨u', v'⟩ := b
    simp only [coordMap] at hab
    rw [hB'] at hab
    have h' : ((u + v * u3 : ℤ) : R) + ((v * v3 : ℤ) : R) * ω' =
        ((u' + v' * u3 : ℤ) : R) + ((v' * v3 : ℤ) : R) * ω' := by
      push_cast; linear_combination hab
    obtain ⟨h1, h2⟩ := coord_eq ω' hcoord _ _ _ _ h'
    have hv0 : v3 ≠ 0 := by rintro rfl; simp at hv2
    have : v = v' := mul_right_cancel₀ hv0 h2
    subst this
    have : u = u' := by linarith
    simp [this]
  · obtain ⟨⟨a, b⟩, hz, -⟩ := hcoord z
    refine ⟨(a - b * (v3 * u3), b * v3), ?_⟩
    simp only [coordMap]
    rw [hz, hω'eq]
    push_cast
    ring
end RamanujanPetersson.Up
end
end

-- RamanujanPetersson.Modular.Deuring.Hurwitz.Forms
section
section
namespace RamanujanPetersson
open Matrix
abbrev QForm := ℤ × ℤ × ℤ
abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ
abbrev Gam := Matrix.SpecialLinearGroup (Fin 2) ℤ
namespace QForm
def eval (Q : QForm) (x y : ℤ) : ℤ := Q.1 * x ^ 2 + Q.2.1 * x * y + Q.2.2 * y ^ 2
def disc (Q : QForm) : ℤ := 4 * Q.1 * Q.2.2 - Q.2.1 ^ 2
def comp (Q : QForm) (g : M2) : QForm :=
  (Q.eval (g 0 0) (g 1 0),
   2 * Q.1 * g 0 0 * g 0 1 + Q.2.1 * (g 0 0 * g 1 1 + g 0 1 * g 1 0) + 2 * Q.2.2 * g 1 0 * g 1 1,
   Q.eval (g 0 1) (g 1 1))
def smul (m : ℤ) (Q : QForm) : QForm := (m * Q.1, m * Q.2.1, m * Q.2.2)
def Dvd (m : ℤ) (Q : QForm) : Prop := m ∣ Q.1 ∧ m ∣ Q.2.1 ∧ m ∣ Q.2.2
instance (m : ℤ) (Q : QForm) : Decidable (Dvd m Q) := by unfold Dvd; infer_instance
def div (Q : QForm) (m : ℤ) : QForm := (Q.1 / m, Q.2.1 / m, Q.2.2 / m)
theorem comp_comp (Q : QForm) (g h : M2) : (Q.comp g).comp h = Q.comp (g * h) := by
  simp only [comp, eval, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring
theorem comp_one (Q : QForm) : Q.comp 1 = Q := by
  simp [comp, eval]
theorem disc_comp (Q : QForm) (g : M2) : (Q.comp g).disc = g.det ^ 2 * Q.disc := by
  simp only [disc, comp, eval, Matrix.det_fin_two]
  ring
theorem comp_smul (Q : QForm) (m : ℤ) (g : M2) : (Q.smul m).comp g = (Q.comp g).smul m := by
  simp only [comp, smul, eval, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring
theorem comp_scalar (Q : QForm) (m : ℤ) : Q.comp (m • (1 : M2)) = Q.smul (m ^ 2) := by
  simp only [comp, eval, Fin.isValue, Matrix.smul_apply, one_apply_eq, Int.zsmul_eq_mul, mul_one,
    ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne, mul_zero, add_zero, OfNat.ofNat_ne_zero,
    zero_pow, zero_ne_one, zero_add, zero_mul, smul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring
end QForm
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Hurwitz.ReductionAux
section
section
namespace RamanujanPetersson
open Matrix
theorem isReducedForm_iff_hz (a b c : ℤ) :
    IsReducedForm a b c ↔
      0 < a ∧ -a ≤ b ∧ b ≤ a ∧ a ≤ c ∧ ((b = a ∨ b = -a ∨ a = c) → 0 ≤ b) := by
  unfold IsReducedForm
  rcases abs_cases b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> constructor
  · rintro ⟨h3, h4, h5, h6⟩
    exact ⟨h3, by omega, h4, h5, fun h => h6 (by omega)⟩
  · rintro ⟨h3, h4, h5, h6, h7⟩
    exact ⟨h3, h5, h6, fun _ => h2⟩
  · rintro ⟨h3, h4, h5, h6⟩
    exact ⟨h3, by omega, by omega, h5, fun h => h6 (by omega)⟩
  · rintro ⟨h3, h4, h5, h6, h7⟩
    exact ⟨h3, by omega, h6, fun h => h7 (by omega)⟩
theorem eval_lb {Q : QForm} (h : IsReducedForm Q.1 Q.2.1 Q.2.2) (x y : ℤ) :
    Q.1 * (x ^ 2 - |x| * |y|) + Q.2.2 * y ^ 2 ≤ Q.eval x y := by
  obtain ⟨-, hb, -, -⟩ := h
  simp only [QForm.eval]
  have h1 : -(|Q.2.1| * (|x| * |y|)) ≤ Q.2.1 * x * y := by
    have : |Q.2.1 * x * y| = |Q.2.1| * (|x| * |y|) := by rw [abs_mul, abs_mul, mul_assoc]
    rw [← this]; exact neg_abs_le _
  have h2 : |Q.2.1| * (|x| * |y|) ≤ Q.1 * (|x| * |y|) :=
    mul_le_mul_of_nonneg_right hb (by positivity)
  nlinarith
theorem aux_sq (u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) : u ≤ u ^ 2 - u * v + v ^ 2 := by
  rcases lt_or_ge v u with h | h
  · nlinarith [mul_nonneg hu (show (0 : ℤ) ≤ u - v - 1 by omega), sq_nonneg v]
  · nlinarith [Int.le_self_sq u, mul_nonneg hv (sub_nonneg.2 h)]
theorem eval_lb2 {Q : QForm} (h : IsReducedForm Q.1 Q.2.1 Q.2.2) (x y : ℤ) :
    Q.1 * |x| ≤ Q.eval x y ∧ Q.1 * |y| ≤ Q.eval x y := by
  have h1 := eval_lb h x y
  have ha := h.1
  have hac := h.2.2.1
  have hx := sq_abs x
  have hy := sq_abs y
  have k1 := aux_sq |x| |y| (abs_nonneg _) (abs_nonneg _)
  have k2 := aux_sq |y| |x| (abs_nonneg _) (abs_nonneg _)
  have k3 : Q.1 * y ^ 2 ≤ Q.2.2 * y ^ 2 := mul_le_mul_of_nonneg_right hac (sq_nonneg _)
  constructor
  · have := mul_le_mul_of_nonneg_left k1 ha.le
    nlinarith
  · have := mul_le_mul_of_nonneg_left k2 ha.le
    nlinarith
theorem comp_eval_inv1 (Q : QForm) (g : M2) :
    (Q.comp g).eval (g 1 1) (-(g 1 0)) = Q.1 * g.det ^ 2 := by
  simp only [QForm.comp, QForm.eval, det_fin_two]; ring
theorem comp_eval_inv2 (Q : QForm) (g : M2) :
    (Q.comp g).eval (-(g 0 1)) (g 0 0) = Q.2.2 * g.det ^ 2 := by
  simp only [QForm.comp, QForm.eval, det_fin_two]; ring
theorem stab_bound {R : QForm} (hR : IsReducedForm R.1 R.2.1 R.2.2) (g : M2) (hg : g.det = 1)
    (hR' : IsReducedForm (R.comp g).1 (R.comp g).2.1 (R.comp g).2.2) :
    |g 0 0| ≤ 1 ∧ |g 0 1| ≤ 2 ∧ |g 1 0| ≤ 1 ∧ |g 1 1| ≤ 1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← det_fin_two]; exact hg
  have i1 := comp_eval_inv1 R g
  have i2 := comp_eval_inv2 R g
  rw [hg, one_pow, mul_one] at i1 i2
  have e1 : (R.comp g).1 = R.eval (g 0 0) (g 1 0) := rfl
  have e3 : (R.comp g).2.2 = R.eval (g 0 1) (g 1 1) := rfl
  have hA := eval_lb2 hR (g 0 0) (g 1 0)
  have hB := eval_lb2 hR' (g 1 1) (-(g 1 0))
  rw [i1, abs_neg] at hB
  rw [← e1] at hA
  have ha := hR.1
  have ha' := hR'.1
  have k1 := eval_lb hR (g 0 1) (g 1 1)
  have k2 := eval_lb hR' (-(g 0 1)) (g 0 0)
  rw [i2, neg_sq, abs_neg] at k2
  rw [← e3] at k1
  set p := g 0 0
  set q := g 0 1
  set r := g 1 0
  set s := g 1 1
  set a := R.1
  set a' := (R.comp g).1
  have hpr : p ≠ 0 ∨ r ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet
  have hsr : s ≠ 0 ∨ r ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet
  have h1 : a ≤ a' := by
    rcases hpr with h | h
    · have := Int.one_le_abs h; nlinarith
    · have := Int.one_le_abs h; nlinarith
  have h2 : a' ≤ a := by
    rcases hsr with h | h
    · have := Int.one_le_abs h; nlinarith
    · have := Int.one_le_abs h; nlinarith
  have hp : |p| ≤ 1 := le_of_mul_le_mul_left (by nlinarith [hA.1]) ha
  have hr : |r| ≤ 1 := le_of_mul_le_mul_left (by nlinarith [hA.2]) ha
  have hs : |s| ≤ 1 := le_of_mul_le_mul_left (by nlinarith [hB.1, abs_nonneg s]) ha
  refine ⟨hp, ?_, hr, hs⟩
  rw [abs_le] at hp hr hs
  by_cases hr0 : r = 0
  · rw [hr0, mul_zero, sub_zero] at hdet
    have hps : |p| = 1 ∧ |s| = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h <;>
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨h', h''⟩ | ⟨h', h''⟩ <;>
        simp [h', h'']
    have hp2 : p ^ 2 = 1 := by rw [← sq_abs, hps.1]; norm_num
    have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hps.2]; norm_num
    rw [hps.1] at k2
    rw [hps.2] at k1
    rw [hp2] at k2
    rw [hs2] at k1
    have hq2 : q ^ 2 = |q| ^ 2 := (sq_abs q).symm
    have : a * (q ^ 2 - |q|) ≤ 0 := by
      have : a' = a := le_antisymm h2 h1
      rw [this] at k2; nlinarith
    have : |q| ^ 2 ≤ |q| := by
      by_contra hc; push Not at hc
      have : 0 < a * (q ^ 2 - |q|) := mul_pos ha (by linarith)
      linarith
    nlinarith [abs_nonneg q]
  · have hr1 : r = 1 ∨ r = -1 := by omega
    rw [abs_le]
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hs1, hs2⟩ := hs
    interval_cases p <;> interval_cases s <;> rcases hr1 with h | h <;> rw [h] at hdet <;>
      constructor <;> omega
def S6 : Finset (ℤ × ℤ × ℤ × ℤ) :=
  {(1, 0, 0, 1), (-1, 0, 0, -1), (0, -1, 1, 1), (0, 1, -1, -1), (1, 1, -1, 0), (-1, -1, 1, 0)}
def S4 : Finset (ℤ × ℤ × ℤ × ℤ) := {(1, 0, 0, 1), (-1, 0, 0, -1), (0, -1, 1, 0), (0, 1, -1, 0)}
def S2 : Finset (ℤ × ℤ × ℤ × ℤ) := {(1, 0, 0, 1), (-1, 0, 0, -1)}
def stabSet (a b c : ℤ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  if a = b ∧ b = c then S6 else if b = 0 ∧ a = c then S4 else S2
theorem stabSet_card (a b c : ℤ) : ((stabSet a b c).card : ℚ) * hurwitzWeight a b c = 2 := by
  unfold stabSet hurwitzWeight
  split_ifs <;> simp [S6, S4, S2] <;> norm_num
def tmat (t : ℤ × ℤ × ℤ × ℤ) : M2 := !![t.1, t.2.1; t.2.2.1, t.2.2.2]
theorem stabSet_spec {a b c : ℤ} {t : ℤ × ℤ × ℤ × ℤ} (ht : t ∈ stabSet a b c) :
    t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 ∧ QForm.comp (a, b, c) (tmat t) = (a, b, c) := by
  unfold stabSet at ht
  split_ifs at ht with h1 h2
  · obtain ⟨rfl, rfl⟩ := h1
    revert t
    simp only [S6, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    simp [tmat, QForm.comp, QForm.eval]
    ring_nf
    trivial
  · obtain ⟨rfl, rfl⟩ := h2
    revert t
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    simp [tmat, QForm.comp, QForm.eval]
  · revert t
    simp only [S2, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    simp [tmat, QForm.comp, QForm.eval]
theorem stab_check (a b c p q r s : ℤ) (hR : IsReducedForm a b c) (hdet : p * s - q * r = 1)
    (hp : -1 ≤ p ∧ p ≤ 1) (hq : -2 ≤ q ∧ q ≤ 2) (hr : -1 ≤ r ∧ r ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1)
    (hR' : IsReducedForm (QForm.eval (a, b, c) p r)
      (2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s) (QForm.eval (a, b, c) q s)) :
    (p, q, r, s) ∈ stabSet a b c := by
  rw [isReducedForm_iff_hz] at hR hR'
  simp only [QForm.eval] at hR'
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hs1, hs2⟩ := hs
  interval_cases p <;> interval_cases r <;> interval_cases s <;> (try omega) <;>
    interval_cases q <;> (try omega) <;> norm_num at hR' <;> unfold stabSet <;>
    split_ifs <;> simp [S6, S4, S2] <;> omega
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Hurwitz.Reduction
section
section
namespace RamanujanPetersson
noncomputable def redW (Q : QForm) : ℚ :=
  if IsReducedForm Q.1 Q.2.1 Q.2.2 then hurwitzWeight Q.1 Q.2.1 Q.2.2 else 0
open Matrix
def ent (g : Gam) : ℤ × ℤ × ℤ × ℤ := (g 0 0, g 0 1, g 1 0, g 1 1)
theorem ent_inj : Function.Injective ent := by
  intro g h hgh
  simp only [ent, Prod.mk.injEq] at hgh
  obtain ⟨h1, h2, h3, h4⟩ := hgh
  ext i j
  fin_cases i <;> fin_cases j <;> assumption
theorem coe_eq_tmat (g : Gam) : (g : M2) = tmat (ent g) := by
  simp only [tmat, ent]
  exact Matrix.eta_fin_two _
theorem ent_mem_of_redW {R : QForm} (hR : IsReducedForm R.1 R.2.1 R.2.2) {g : Gam}
    (hg : redW (R.comp (g : M2)) ≠ 0) : ent g ∈ stabSet R.1 R.2.1 R.2.2 := by
  have hR' : IsReducedForm (R.comp g).1 (R.comp g).2.1 (R.comp g).2.2 := by
    by_contra h; exact hg (by simp [redW, h])
  have hdet : (g : M2).det = 1 := g.2
  obtain ⟨hp, hq, hr, hs⟩ := stab_bound hR g hdet hR'
  rw [abs_le] at hp hq hr hs
  rw [det_fin_two] at hdet
  exact stab_check R.1 R.2.1 R.2.2 _ _ _ _ hR hdet hp hq hr hs hR'
theorem redW_of_ent_mem {R : QForm} (hR : IsReducedForm R.1 R.2.1 R.2.2) {g : Gam}
    (hg : ent g ∈ stabSet R.1 R.2.1 R.2.2) :
    redW (R.comp (g : M2)) = hurwitzWeight R.1 R.2.1 R.2.2 := by
  have := (stabSet_spec hg).2
  rw [coe_eq_tmat, this]
  simp [redW, hR]
theorem tiling_reduced (R : QForm) (hR : IsReducedForm R.1 R.2.1 R.2.2) :
    (Function.support fun γ : Gam => redW (R.comp (γ : M2))).Finite ∧
      ∑ᶠ γ : Gam, redW (R.comp (γ : M2)) = 2 := by
  classical
  set F := (stabSet R.1 R.2.1 R.2.2).preimage ent ent_inj.injOn
  have hsupp : (Function.support fun γ : Gam => redW (R.comp (γ : M2))) ⊆ ↑F := by
    intro g hg
    simp only [F, Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe]
    exact ent_mem_of_redW hR hg
  refine ⟨F.finite_toSet.subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  rw [Finset.sum_congr rfl (fun g hg => redW_of_ent_mem hR (Finset.mem_preimage.1 hg))]
  rw [Finset.sum_const, Finset.card_preimage, nsmul_eq_mul]
  rw [Finset.filter_true_of_mem]
  · exact stabSet_card _ _ _
  · intro t ht
    exact ⟨⟨tmat t, by rw [det_fin_two]; exact (stabSet_spec ht).1⟩, rfl⟩
def tGam (k : ℤ) : Gam := ⟨!![1, k; 0, 1], by simp [det_fin_two]⟩
def sGam : Gam := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩
theorem comp_tGam (a b c k : ℤ) :
    QForm.comp (a, b, c) (tGam k : M2) = (a, b + 2 * a * k, a * k ^ 2 + b * k + c) := by
  simp only [tGam, QForm.comp, QForm.eval]
  simp
  ring
theorem comp_sGam (a b c : ℤ) : QForm.comp (a, b, c) (sGam : M2) = (c, -b, a) := by
  simp [sGam, QForm.comp, QForm.eval]
theorem comp_mul (Q : QForm) (g h : Gam) : Q.comp ((g * h : Gam) : M2) = (Q.comp g).comp h := by
  rw [Matrix.SpecialLinearGroup.coe_mul, QForm.comp_comp]
theorem exists_reduced_hz : ∀ (n : ℕ) (Q : QForm), Q.1 = n → 0 < Q.1 → 0 < Q.disc →
    ∃ γ : Gam, IsReducedForm (Q.comp γ).1 (Q.comp γ).2.1 (Q.comp γ).2.2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro ⟨a, b, c⟩ hn ha hD
  simp only at hn ha
  simp only [QForm.disc] at hD
  set k := (a - b) / (2 * a)
  have hk : (a - b) % (2 * a) + 2 * a * k = a - b := by
    have := Int.mul_ediv_add_emod (a - b) (2 * a); linarith
  have hm1 : 0 ≤ (a - b) % (2 * a) := Int.emod_nonneg _ (by omega)
  have hm2 : (a - b) % (2 * a) < 2 * a := Int.emod_lt_of_pos _ (by omega)
  have hT := comp_tGam a b c k
  set b' := b + 2 * a * k with hb'
  set c' := a * k ^ 2 + b * k + c with hc'
  have hD' : 4 * a * c' - b' ^ 2 = 4 * a * c - b ^ 2 := by rw [hb', hc']; ring
  have hc0 : 0 < c' := by
    by_contra h; push Not at h
    nlinarith [sq_nonneg b', mul_nonpos_of_nonneg_of_nonpos ha.le h]
  have hb1 : -a < b' := by omega
  have hb2 : b' ≤ a := by omega
  rcases lt_or_ge c' a with hca | hca
  · obtain ⟨γ, hγ⟩ := ih c'.toNat (by omega) (c', -b', a) (by simp; omega) hc0
      (by simp only [QForm.disc]; nlinarith)
    refine ⟨tGam k * sGam * γ, ?_⟩
    rw [comp_mul, comp_mul, hT, comp_sGam]
    exact hγ
  · by_cases hred : IsReducedForm a b' c'
    · exact ⟨tGam k, by rw [hT]; exact hred⟩
    · rw [isReducedForm_iff_hz] at hred
      have hb3 : b' < 0 ∧ a = c' := by
        by_contra h
        exact hred ⟨ha, by omega, hb2, hca, fun h' => by omega⟩
      refine ⟨tGam k * sGam, ?_⟩
      rw [comp_mul, hT, comp_sGam, isReducedForm_iff_hz]
      simp only
      refine ⟨hc0, by omega, by omega, by omega, fun _ => by omega⟩
theorem tiling (Q : QForm) (ha : 0 < Q.1) (hD : 0 < Q.disc) :
    (Function.support fun γ : Gam => redW (Q.comp (γ : M2))).Finite ∧
      ∑ᶠ γ : Gam, redW (Q.comp (γ : M2)) = 2 := by
  obtain ⟨γ₀, hγ₀⟩ := exists_reduced_hz Q.1.toNat Q (by omega) ha hD
  obtain ⟨hfin, hsum⟩ := tiling_reduced _ hγ₀
  have key : ∀ δ : Gam, redW (Q.comp ((γ₀ * δ : Gam) : M2)) = redW ((Q.comp γ₀).comp δ) :=
    fun δ => by rw [comp_mul]
  refine ⟨?_, ?_⟩
  · refine (hfin.image (γ₀ * ·)).subset ?_
    intro γ hγ
    refine ⟨γ₀⁻¹ * γ, ?_, by simp⟩
    simp only [Function.mem_support] at hγ ⊢
    rwa [← key, mul_inv_cancel_left]
  · rw [← finsum_comp_equiv (Equiv.mulLeft γ₀)]
    simp only [Equiv.coe_mulLeft]
    simp only [key]
    exact hsum
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Hurwitz.RedForms
section
section
namespace RamanujanPetersson
open Finset
noncomputable def wt (Q : QForm) : ℚ := hurwitzWeight Q.1 Q.2.1 Q.2.2
def redForms_hz (D : ℤ) : Finset QForm :=
  (Finset.Icc (1 : ℤ) D ×ˢ Finset.Icc (-D) D ×ˢ Finset.Icc (1 : ℤ) D).filter
    fun x => IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = D
theorem hurwitz_eq_sum_hz (D : ℤ) (hD : 0 < D) : hurwitz D = ∑ Q ∈ redForms_hz D, wt Q := by
  unfold hurwitz redForms_hz wt
  rw [ite_eq_right hD.ne']
theorem mem_redForms_hz {D : ℤ} (hD : 0 < D) {Q : QForm} :
    Q ∈ redForms_hz D ↔ IsReducedForm Q.1 Q.2.1 Q.2.2 ∧ Q.disc = D := by
  obtain ⟨a, b, c⟩ := Q
  unfold redForms_hz QForm.disc
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨⟨ha, hb, hac, hbd⟩, h2⟩
    have hb' := abs_le.1 hb
    refine ⟨⟨⟨ha, ?_⟩, ⟨?_, ?_⟩, ⟨by omega, ?_⟩⟩, ⟨ha, hb, hac, hbd⟩, h2⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
theorem redW_eq (Q : QForm) : redW Q = if IsReducedForm Q.1 Q.2.1 Q.2.2 then wt Q else 0 := rfl
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.Setup
section
section
namespace RamanujanPetersson
structure QOrd (O : Type*) [CommRing O] where
  ω : O
  s : ℤ
  m : ℤ
  basis : ∀ z : O, ∃! uv : ℤ × ℤ, z = (uv.1 : O) + (uv.2 : O) * ω
  rel : ω ^ 2 = (s : O) * ω - (m : O)
  neg : s ^ 2 - 4 * m < 0
namespace QOrd
variable {O : Type*} [CommRing O] (Q : QOrd O)
noncomputable def x (z : O) : ℤ := (Q.basis z).choose.1
noncomputable def y (z : O) : ℤ := (Q.basis z).choose.2
theorem eq_xy (z : O) : z = (Q.x z : O) + (Q.y z : O) * Q.ω := (Q.basis z).choose_spec.1
theorem coord_unique {z : O} {a b : ℤ} (h : z = (a : O) + (b : O) * Q.ω) :
    Q.x z = a ∧ Q.y z = b := by
  have h1 := (Q.basis z).choose_spec.2 (a, b) h
  have h2 : (Q.basis z).choose = (a, b) := h1.symm
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
theorem x_add (a b : ℤ) : Q.x ((a : O) + (b : O) * Q.ω) = a := (Q.coord_unique rfl).1
theorem y_add (a b : ℤ) : Q.y ((a : O) + (b : O) * Q.ω) = b := (Q.coord_unique rfl).2
theorem lin_indep {a b : ℤ} (h : (a : O) + (b : O) * Q.ω = 0) : a = 0 ∧ b = 0 := by
  have h2 := Q.coord_unique (z := (a : O) + (b : O) * Q.ω) (a := a) (b := b) rfl
  rw [h] at h2
  have h3 := Q.coord_unique (z := (0 : O)) (a := 0) (b := 0) (by simp)
  exact ⟨h2.1.symm.trans h3.1, h2.2.symm.trans h3.2⟩
theorem cast_ne (Q : QOrd O) {n : ℤ} (hn : n ≠ 0) : (n : O) ≠ 0 := fun h =>
  hn (Q.lin_indep (a := n) (b := 0) (by simpa using h)).1
theorem ext_coord {z w : O} (h1 : Q.x z = Q.x w) (h2 : Q.y z = Q.y w) : z = w := by
  rw [Q.eq_xy z, Q.eq_xy w, h1, h2]
noncomputable def cj (z : O) : O := ((Q.x z + Q.y z * Q.s : ℤ) : O) - (Q.y z : O) * Q.ω
def nf (a b : ℤ) : ℤ := a ^ 2 + Q.s * a * b + Q.m * b ^ 2
theorem mul_cj (z : O) : z * Q.cj z = ((Q.nf (Q.x z) (Q.y z) : ℤ) : O) := by
  have hz := Q.eq_xy z
  unfold cj nf
  generalize Q.x z = a at hz ⊢
  generalize Q.y z = b at hz ⊢
  subst hz
  push_cast
  linear_combination (-(b : O) ^ 2) * Q.rel
end QOrd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.Ideals
section
section
namespace RamanujanPetersson
namespace QOrd
variable {O : Type*} [CommRing O] (Q : QOrd O)
noncomputable def Iq (a t : ℤ) : Ideal O := Ideal.span {(a : O), Q.ω - (t : O)}
variable {Q}
def NormEq (Q : QOrd O) (a t c : ℤ) : Prop := a * c = t ^ 2 - Q.s * t + Q.m
theorem NormEq.cast {a t c : ℤ} (h : Q.NormEq a t c) :
    (a : O) * c = (t : O) ^ 2 - Q.s * t + Q.m := by
  have h0 : a * c = t ^ 2 - Q.s * t + Q.m := h
  have := congrArg (Int.cast : ℤ → O) h0
  push_cast at this
  exact this
theorem omega_mul_a (a t : ℤ) :
    Q.ω * (a : O) = (t : O) * a + (a : O) * (Q.ω - t) := by ring
theorem omega_mul_u {a t c : ℤ} (h : Q.NormEq a t c) :
    Q.ω * (Q.ω - (t : O)) = -(c : O) * a + ((Q.s - t : ℤ) : O) * (Q.ω - t) := by
  have h' := h.cast
  push_cast
  linear_combination Q.rel + h'
theorem mem_Iq_iff {a t c : ℤ} (h : Q.NormEq a t c) {z : O} :
    z ∈ Q.Iq a t ↔ ∃ p q : ℤ, z = (p : O) * a + (q : O) * (Q.ω - t) := by
  constructor
  · intro hz
    rw [Iq, Ideal.mem_span_pair] at hz
    obtain ⟨r1, r2, rfl⟩ := hz
    rw [Q.eq_xy r1, Q.eq_xy r2]
    refine ⟨Q.x r1 + Q.y r1 * t - Q.y r2 * c, Q.y r1 * a + Q.x r2 + Q.y r2 * (Q.s - t), ?_⟩
    have h1 := Q.omega_mul_u h
    have h' := h.cast
    push_cast at h1 ⊢
    linear_combination (Q.y r2 : O) * h1
  · rintro ⟨p, q, rfl⟩
    rw [Iq]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
end QOrd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.Invertible
section
section
namespace RamanujanPetersson
namespace QOrd
variable {O : Type*} [CommRing O] {Q : QOrd O}
theorem NormEq.conj {a t c : ℤ} (h : Q.NormEq a t c) : Q.NormEq a (Q.s - t) c := by
  unfold NormEq at h ⊢
  rw [h]; ring
theorem gcd_comb {a b c : ℤ} (h : Int.gcd (Int.gcd a b) c = 1) :
    ∃ l n k : ℤ, l * a + n * b + k * c = 1 := by
  have h1 := Int.gcd_eq_gcd_ab (Int.gcd a b : ℤ) c
  have h2 := Int.gcd_eq_gcd_ab a b
  rw [h] at h1
  refine ⟨a.gcdA b * (((a.gcd b : ℕ) : ℤ)).gcdA c, a.gcdB b * (((a.gcd b : ℕ) : ℤ)).gcdA c,
    (((a.gcd b : ℕ) : ℤ)).gcdB c, ?_⟩
  push_cast at h1
  linear_combination (-(((a.gcd b : ℕ) : ℤ)).gcdA c) * h2 - h1
theorem u_mul_conj {a t c : ℤ} (h : Q.NormEq a t c) :
    (Q.ω - (t : O)) * (Q.ω - ((Q.s - t : ℤ) : O)) = -((a : O) * c) := by
  have h' := h.cast
  push_cast
  linear_combination Q.rel + h'
theorem Iq_mul_conj {a t c : ℤ} (h : Q.NormEq a t c)
    (hp : Int.gcd (Int.gcd a (Q.s - 2 * t)) c = 1) :
    Q.Iq a t * Q.Iq a (Q.s - t) = Ideal.span {(a : O)} := by
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro x hx y hy
    rw [Q.mem_Iq_iff h] at hx
    rw [Q.mem_Iq_iff h.conj] at hy
    obtain ⟨p, q, rfl⟩ := hx
    obtain ⟨p', q', rfl⟩ := hy
    rw [Ideal.mem_span_singleton']
    refine ⟨p * p' * a + p * q' * (Q.ω - ((Q.s - t : ℤ) : O)) + q * p' * (Q.ω - t) - q * q' * c, ?_⟩
    have := Q.u_mul_conj h
    linear_combination (-(q * q' : O)) * this
  · rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨l, n, k, hl⟩ := gcd_comb hp
    have ha1 : (a : O) ∈ Q.Iq a t := Ideal.subset_span (by simp)
    have ha2 : (a : O) ∈ Q.Iq a (Q.s - t) := Ideal.subset_span (by simp)
    have hu1 : Q.ω - (t : O) ∈ Q.Iq a t := Ideal.subset_span (by simp)
    have hu2 : Q.ω - ((Q.s - t : ℤ) : O) ∈ Q.Iq a (Q.s - t) := Ideal.subset_span (by simp)
    have e1 := Ideal.mul_mem_mul ha1 ha2
    have e2 := Ideal.mul_mem_mul ha1 hu2
    have e3 := Ideal.mul_mem_mul hu1 ha2
    have e4 := Ideal.mul_mem_mul hu1 hu2
    have hl' : (l : O) * a + n * ((Q.s - 2 * t : ℤ) : O) + k * c = 1 := by
      have := congrArg (Int.cast : ℤ → O) hl
      push_cast at this ⊢
      exact this
    have h4 := Q.u_mul_conj h
    have : (a : O) = (l : O) * (a * a) + (-(n : O)) * (a * (Q.ω - ((Q.s - t : ℤ) : O))) +
        (n : O) * ((Q.ω - t) * a) + (-(k : O)) * ((Q.ω - t) * (Q.ω - ((Q.s - t : ℤ) : O))) := by
      push_cast at hl' h4 ⊢
      linear_combination (-(a : O)) * hl' + (k : O) * h4
    rw [this]
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Ideal.mul_mem_left _ _ (by assumption)
end QOrd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.Cls
section
section
namespace RamanujanPetersson
open FractionalIdeal
variable {O : Type*} [CommRing O] [IsDomain O]
def Invt (I : Ideal O) : Prop := ∃ (J : Ideal O) (x : O), x ≠ 0 ∧ I * J = Ideal.span {x}
theorem Invt.isUnit {I : Ideal O} (h : Invt I) :
    IsUnit (I : FractionalIdeal (nonZeroDivisors O) (FractionRing O)) := by
  obtain ⟨J, x, hx, hIJ⟩ := h
  refine IsUnit.of_mul_eq_one
    (spanSingleton (nonZeroDivisors O) (algebraMap O (FractionRing O) x)⁻¹ *
      (J : FractionalIdeal (nonZeroDivisors O) (FractionRing O))) ?_
  have hx' : algebraMap O (FractionRing O) x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).2 hx
  rw [mul_left_comm, ← coeIdeal_mul, hIJ, coeIdeal_span_singleton,
    ← map_mul, inv_mul_cancel₀ hx', map_one]
noncomputable def Invt.cls {I : Ideal O} (h : Invt I) : ClassGroup O :=
  ClassGroup.mk (FractionRing O) h.isUnit.unit
theorem Invt.cls_eq_iff {I I' : Ideal O} (h : Invt I) (h' : Invt I') :
    h.cls = h'.cls ↔ ∃ x y : O, x ≠ 0 ∧ y ≠ 0 ∧ Ideal.span {x} * I = Ideal.span {y} * I' :=
  ClassGroup.mk_eq_mk_of_coe_ideal h.isUnit.unit_spec h'.isUnit.unit_spec
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.FormIdeal
section
section
namespace RamanujanPetersson
namespace QOrd
variable {O : Type*} [CommRing O] [IsDomain O] (Q : QOrd O)
structure IsPF (a b c : ℤ) : Prop where
  pos : 0 < a
  disc : 4 * a * c - b ^ 2 = 4 * Q.m - Q.s ^ 2
  prim : Int.gcd (Int.gcd a b) c = 1
def tOf (b : ℤ) : ℤ := (Q.s - b) / 2
variable {Q}
omit [IsDomain O] in
theorem parity_sb {a b c : ℤ} (h : 4 * a * c - b ^ 2 = 4 * Q.m - Q.s ^ 2) : (Q.s - b) % 2 = 0 := by
  by_contra hne
  have h1 : Odd (Q.s - b) := Int.odd_iff.2 (by omega)
  have h2 : Odd (Q.s + b) := by
    have : Q.s + b = (Q.s - b) + 2 * b := by ring
    rw [this]; exact h1.add_even (even_two_mul b)
  have h3 : Odd ((Q.s - b) * (Q.s + b)) := h1.mul h2
  have h4 : (Q.s - b) * (Q.s + b) = 4 * (Q.m - a * c) := by linear_combination h
  rw [h4] at h3
  obtain ⟨k, hk⟩ := h3
  omega
omit [IsDomain O] in
theorem IsPF.two_t {a b c : ℤ} (h : Q.IsPF a b c) : 2 * Q.tOf b = Q.s - b := by
  have := parity_sb h.disc
  unfold tOf; omega
omit [IsDomain O] in
theorem IsPF.normEq {a b c : ℤ} (h : Q.IsPF a b c) : Q.NormEq a (Q.tOf b) c := by
  have h2 := h.two_t
  have hd := h.disc
  unfold NormEq
  have : 4 * (a * c) = 4 * (Q.tOf b ^ 2 - Q.s * Q.tOf b + Q.m) := by
    have hb : b = Q.s - 2 * Q.tOf b := by omega
    rw [hb] at hd
    nlinarith
  omega
noncomputable def Iform (a b : ℤ) : Ideal O := Q.Iq a (Q.tOf b)
omit [IsDomain O] in
theorem IsPF.invt {a b c : ℤ} (h : Q.IsPF a b c) : Invt (Q.Iform a b) := by
  refine ⟨Q.Iq a (Q.s - Q.tOf b), (a : O), ?_, ?_⟩
  · exact QOrd.cast_ne Q h.pos.ne'
  · have := Q.Iq_mul_conj h.normEq (by
      have h2 := h.two_t
      have : Q.s - 2 * Q.tOf b = b := by omega
      rw [this]; exact h.prim)
    exact this
noncomputable def Phi {a b c : ℤ} (h : Q.IsPF a b c) : ClassGroup O := h.invt.cls
end QOrd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.Invariance
section
section
namespace RamanujanPetersson
namespace QOrd
variable {O : Type*} [CommRing O] [IsDomain O] {Q : QOrd O}
omit [IsDomain O] in
theorem u_sq {a b c t : ℤ} (hb : 2 * t = Q.s - b) (h : Q.NormEq a t c) :
    (Q.ω - (t : O)) ^ 2 = (b : O) * (Q.ω - t) - (a : O) * c := by
  have h' := h.cast
  have hb' : (2 : O) * t = Q.s - b := by
    have := congrArg (Int.cast : ℤ → O) hb
    push_cast at this; exact this
  have hb'' : (b : O) = Q.s - 2 * t := by linear_combination hb'
  rw [hb'']
  linear_combination Q.rel + h'
def ubar (Q : QOrd O) (t : ℤ) : O := ((Q.s - t : ℤ) : O) - Q.ω
omit [IsDomain O] in
theorem u_ubar {a b c t : ℤ} (hb : 2 * t = Q.s - b) (h : Q.NormEq a t c) :
    (Q.ω - (t : O)) + Q.ubar t = (b : O) ∧ (Q.ω - (t : O)) * Q.ubar t = (a : O) * c := by
  have hb' : (2 : O) * t = Q.s - b := by
    have := congrArg (Int.cast : ℤ → O) hb
    push_cast at this; exact this
  have hb'' : (b : O) = Q.s - 2 * t := by linear_combination hb'
  refine ⟨?_, ?_⟩
  · rw [ubar, hb'']; push_cast; ring
  · have := Q.u_mul_conj h
    rw [ubar]
    linear_combination -this
omit [IsDomain O] in
theorem key_I2 {a b c a' b' t t' p q r w : ℤ} (hb : 2 * t = Q.s - b) (hb2 : 2 * t' = Q.s - b')
    (h : Q.NormEq a t c) (hdet : p * w - q * r = 1)
    (ha' : a' = a * p ^ 2 + b * p * r + c * r ^ 2)
    (hb' : b' = 2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w) :
    (a' : O) * ((q : O) * a + (w : O) * (Q.ω - t)) =
      ((p : O) * a + (r : O) * (Q.ω - t)) * (Q.ω - t') := by
  have hsq := Q.u_sq hb h
  have hδ : t - t' = a * p * q + b * q * r + c * r * w := by
    have : 2 * (t - t') = 2 * (a * p * q + b * q * r + c * r * w) := by
      have e : (b' - b) = 2 * (a * p * q + b * q * r + c * r * w) := by
        rw [hb']; linear_combination b * hdet
      omega
    omega
  have hδ' : (t' : O) = t - (a * p * q + b * q * r + c * r * w : ℤ) := by
    have := congrArg (Int.cast : ℤ → O) hδ
    push_cast at this ⊢
    linear_combination -this
  have hdetO : (p : O) * w - q * r = 1 := by
    have := congrArg (Int.cast : ℤ → O) hdet
    push_cast at this; exact this
  rw [hδ']
  rw [ha']
  push_cast
  linear_combination (-(r : O)) * hsq + (-(a : O) * c * r + (Q.ω - t) * (a * p + b * r)) * (hdetO)
theorem cls_comp {a b c a' b' c' p q r w : ℤ} (h : Q.IsPF a b c) (h' : Q.IsPF a' b' c')
    (hdet : p * w - q * r = 1)
    (ha' : a' = a * p ^ 2 + b * p * r + c * r ^ 2)
    (hb' : b' = 2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w) :
    h'.invt.cls = h.invt.cls := by
  rw [Invt.cls_eq_iff]
  have hn := h.normEq
  have hn' := h'.normEq
  have ht := h.two_t
  have ht' := h'.two_t
  set t := Q.tOf b with htdef
  set t' := Q.tOf b' with htdef'
  obtain ⟨e1, e2⟩ := Q.u_ubar ht hn
  have ha'O : (a' : O) = a * p ^ 2 + b * p * r + c * r ^ 2 := by
    have := congrArg (Int.cast : ℤ → O) ha'
    push_cast at this; exact this
  have hI2 := Q.key_I2 ht ht' hn hdet ha' hb'
  set u : O := Q.ω - t with hu
  set u' : O := Q.ω - t' with hu'
  set ub : O := Q.ubar t with hub
  set α : O := p * a + r * u with hα
  set β : O := q * a + w * u with hβ
  set αb : O := p * a + r * ub with hαb
  have I1 : αb * α = ((a * a' : ℤ) : O) := by
    push_cast
    rw [hα, hαb, ha'O]
    linear_combination (p * r * a : O) * e1 + (r ^ 2 : O) * e2
  have hxne : ((a * a' : ℤ) : O) ≠ 0 := QOrd.cast_ne Q (mul_ne_zero h.pos.ne' h'.pos.ne')
  have hyne : (a' : O) * αb ≠ 0 := by
    intro h0
    have h1 : ((a * a' * a' : ℤ) : O) = 0 := by
      have : (a' : O) * αb * α = 0 := by rw [h0]; ring
      push_cast at I1 ⊢
      linear_combination this + (a' : O) * (-I1)
    exact QOrd.cast_ne Q (mul_ne_zero (mul_ne_zero h.pos.ne' h'.pos.ne') h'.pos.ne') h1
  have I3 : ((a' : O) * αb) * α = ((a * a' : ℤ) : O) * a' := by
    push_cast at I1 ⊢
    linear_combination (a' : O) * I1
  have I4 : ((a' : O) * αb) * β = ((a * a' : ℤ) : O) * u' := by
    push_cast at I1 ⊢
    have hI2' : (a' : O) * β = α * u' := hI2
    linear_combination αb * hI2' + u' * I1
  refine ⟨((a * a' : ℤ) : O), (a' : O) * αb, hxne, hyne, ?_⟩
  have memα : ∀ P Q' : ℤ, (P : O) * α + (Q' : O) * β ∈ Q.Iq a t := fun P Q' =>
    (Q.mem_Iq_iff hn).2 ⟨P * p + Q' * q, P * r + Q' * w, by
      rw [hα, hβ]; push_cast; ring⟩
  ext z
  rw [Ideal.mem_span_singleton_mul, Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨z', hz', rfl⟩
    rw [Iform, Q.mem_Iq_iff hn'] at hz'
    obtain ⟨P, Q', rfl⟩ := hz'
    refine ⟨(P : O) * α + (Q' : O) * β, memα P Q', ?_⟩
    linear_combination (P : O) * I3 + (Q' : O) * I4
  · rintro ⟨z', hz', rfl⟩
    rw [Iform, Q.mem_Iq_iff hn] at hz'
    obtain ⟨P, Q', rfl⟩ := hz'
    refine ⟨((P * w - Q' * q : ℤ) : O) * a' + ((-P * r + Q' * p : ℤ) : O) * u', ?_, ?_⟩
    · rw [Iform, Q.mem_Iq_iff hn']
      exact ⟨P * w - Q' * q, -P * r + Q' * p, rfl⟩
    · have hdetO : (p : O) * w - q * r = 1 := by
        have := congrArg (Int.cast : ℤ → O) hdet
        push_cast at this; exact this
      have ha_eq : (a : O) = w * α - r * β := by
        rw [hα, hβ]; linear_combination (-(a : O)) * hdetO
      have hu_eq : u = -(q : O) * α + p * β := by
        rw [hα, hβ]; linear_combination (-u) * hdetO
      push_cast
      push_cast at I3 I4
      linear_combination (-((P : O) * w - Q' * q)) * I3 + (-(-(P : O) * r + Q' * p)) * I4 +
        (-((a' : O) * αb * P)) * ha_eq + (-((a' : O) * αb * Q')) * hu_eq
end QOrd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.Injective
section
section
namespace RamanujanPetersson
namespace QOrd
variable {O : Type*} [CommRing O] [IsDomain O] {Q : QOrd O}
omit [IsDomain O] in
theorem comb_eq_zero {a t K1 K2 : ℤ} (ha : 0 < a)
    (h : (K1 : O) * a + (K2 : O) * (Q.ω - t) = 0) : K1 = 0 ∧ K2 = 0 := by
  have h1 := Q.lin_indep (a := K1 * a - K2 * t) (b := K2) (by push_cast; linear_combination h)
  refine ⟨?_, h1.2⟩
  have := h1.1
  rw [h1.2] at this
  have : K1 * a = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · omega
omit [IsDomain O] in
theorem lattice_rel {a b c a2 b2 c2 : ℤ} (h : Q.IsPF a b c) (h2 : Q.IsPF a2 b2 c2) {x y : O}
    (_hx : x ≠ 0) (_hy : y ≠ 0)
    (hI : Ideal.span {x} * Q.Iform a b = Ideal.span {y} * Q.Iform a2 b2) :
    ∃ p q r w p' q' r' w' : ℤ,
      y * a2 = x * (p * a + r * (Q.ω - (Q.tOf b : ℤ))) ∧
      y * (Q.ω - (Q.tOf b2 : ℤ)) = x * (q * a + w * (Q.ω - (Q.tOf b : ℤ))) ∧
      x * a = y * (p' * a2 + r' * (Q.ω - (Q.tOf b2 : ℤ))) ∧
      x * (Q.ω - (Q.tOf b : ℤ)) = y * (q' * a2 + w' * (Q.ω - (Q.tOf b2 : ℤ))) := by
  have hn := h.normEq
  have hn2 := h2.normEq
  have m1 : y * (a2 : O) ∈ Ideal.span {x} * Q.Iform a b := by
    rw [hI]; exact Ideal.mem_span_singleton_mul.2 ⟨a2, Ideal.subset_span (by simp), rfl⟩
  have m2 : y * (Q.ω - (Q.tOf b2 : ℤ)) ∈ Ideal.span {x} * Q.Iform a b := by
    rw [hI]; exact Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.subset_span (by simp), rfl⟩
  have m3 : x * (a : O) ∈ Ideal.span {y} * Q.Iform a2 b2 := by
    rw [← hI]; exact Ideal.mem_span_singleton_mul.2 ⟨a, Ideal.subset_span (by simp), rfl⟩
  have m4 : x * (Q.ω - (Q.tOf b : ℤ)) ∈ Ideal.span {y} * Q.Iform a2 b2 := by
    rw [← hI]; exact Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.subset_span (by simp), rfl⟩
  obtain ⟨z1, hz1, e1⟩ := Ideal.mem_span_singleton_mul.1 m1
  obtain ⟨z2, hz2, e2⟩ := Ideal.mem_span_singleton_mul.1 m2
  obtain ⟨z3, hz3, e3⟩ := Ideal.mem_span_singleton_mul.1 m3
  obtain ⟨z4, hz4, e4⟩ := Ideal.mem_span_singleton_mul.1 m4
  rw [Iform, Q.mem_Iq_iff hn] at hz1 hz2
  rw [Iform, Q.mem_Iq_iff hn2] at hz3 hz4
  obtain ⟨p, r, rfl⟩ := hz1
  obtain ⟨q, w, rfl⟩ := hz2
  obtain ⟨p', r', rfl⟩ := hz3
  obtain ⟨q', w', rfl⟩ := hz4
  exact ⟨p, q, r, w, p', q', r', w', e1.symm, e2.symm, e3.symm, e4.symm⟩
theorem eq_comp {a b c a2 b2 c2 : ℤ} (h : Q.IsPF a b c) (h2 : Q.IsPF a2 b2 c2)
    (heq : h.invt.cls = h2.invt.cls) :
    ∃ p q r w : ℤ, p * w - q * r = 1 ∧ a2 = a * p ^ 2 + b * p * r + c * r ^ 2 ∧
      b2 = 2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w ∧
      c2 = a * q ^ 2 + b * q * w + c * w ^ 2 := by
  obtain ⟨x, y, hx, hy, hI⟩ := (Invt.cls_eq_iff _ _).1 heq
  obtain ⟨p, q, r, w, p', q', r', w', e1, e2, e3, e4⟩ := lattice_rel h h2 hx hy hI
  have hn := h.normEq
  have hn2 := h2.normEq
  have ht := h.two_t
  have ht2 := h2.two_t
  set t := Q.tOf b with htdef
  set t2 := Q.tOf b2 with htdef2
  have hsq := Q.u_sq ht hn
  have k1 :
      ((p * p' + r * q' - 1 : ℤ) : O) * a2 + ((p * r' + r * w' : ℤ) : O) * (Q.ω - t2) = 0 := by
    apply mul_left_cancel₀ hy
    push_cast
    linear_combination -e1 - (p : O) * e3 - (r : O) * e4
  have k2 :
      ((q * p' + w * q' : ℤ) : O) * a2 + ((q * r' + w * w' - 1 : ℤ) : O) * (Q.ω - t2) = 0 := by
    apply mul_left_cancel₀ hy
    push_cast
    linear_combination -e2 - (q : O) * e3 - (w : O) * e4
  obtain ⟨k11, k12⟩ := comb_eq_zero h2.pos k1
  obtain ⟨k21, k22⟩ := comb_eq_zero h2.pos k2
  have hdd : (p * w - r * q) * (p' * w' - r' * q') = 1 := by
    have : (p * w - r * q) * (p' * w' - r' * q') =
        (p * p' + r * q') * (q * r' + w * w') - (p * r' + r * w') * (q * p' + w * q') := by ring
    rw [this]
    have a1 : p * p' + r * q' = 1 := by omega
    have a2' : q * r' + w * w' = 1 := by omega
    rw [a1, a2', k12, k21]; ring
  have hε : p * w - q * r = 1 ∨ p * w - q * r = -1 := by
    have : (p * w - q * r) * (p' * w' - r' * q') = 1 := by linarith [hdd]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h1 | h1
    · left; exact h1
    · right; exact h1
  have E : x * ((a2 : O) * ((q : O) * a + (w : O) * (Q.ω - t))) =
      x * (((p : O) * a + (r : O) * (Q.ω - t)) * (Q.ω - t2)) := by
    linear_combination (-(a2 : O)) * e2 + (Q.ω - t2) * e1
  have E' := mul_left_cancel₀ hx E
  have k3 : ((a2 * q - p * (t - t2) + r * c : ℤ) : O) * a +
      ((a2 * w - p * a - r * b - r * (t - t2) : ℤ) : O) * (Q.ω - t) = 0 := by
    push_cast
    linear_combination E' + (r : O) * hsq
  obtain ⟨R1, R2⟩ := comb_eq_zero h.pos k3
  have hF : a2 * (p * w - q * r) = a * p ^ 2 + b * p * r + c * r ^ 2 := by
    linear_combination (p : ℤ) * R2 - (r : ℤ) * R1
  have hδ : (t - t2) * (p * w - q * r) = a * p * q + b * q * r + c * r * w := by
    linear_combination (-(w : ℤ)) * R1 + (q : ℤ) * R2
  have hΔ : 0 < 4 * Q.m - Q.s ^ 2 := by have := Q.neg; omega
  have hFpos : 0 < a * p ^ 2 + b * p * r + c * r ^ 2 := by
    have hd := h.disc
    by_contra hneg
    push Not at hneg
    have h4 : 4 * a * (a * p ^ 2 + b * p * r + c * r ^ 2) =
        (2 * a * p + b * r) ^ 2 + (4 * a * c - b ^ 2) * r ^ 2 := by ring
    have hr : r = 0 := by
      by_contra hr0
      have : 0 < r ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * a * p + b * r), h.pos]
    subst hr
    have hp : p = 0 := by
      by_contra hp0
      have : 0 < p ^ 2 := by positivity
      nlinarith [h.pos]
    subst hp
    rcases hε with h1 | h1 <;> simp at h1
  have hε1 : p * w - q * r = 1 := by
    rcases hε with h1 | h1
    · exact h1
    · exfalso
      rw [h1] at hF
      nlinarith [h2.pos]
  have ha2 : a2 = a * p ^ 2 + b * p * r + c * r ^ 2 := by rw [hε1] at hF; linarith
  have hb2f : b2 = 2 * a * p * q + b * (p * w + q * r) + 2 * c * r * w := by
    have := h2.two_t
    have hb2 : b2 = b + 2 * (t - t2) := by omega
    rw [hε1] at hδ
    have hδ' : t - t2 = a * p * q + b * q * r + c * r * w := by linarith
    rw [hb2, hδ']
    linear_combination (-b) * hε1
  refine ⟨p, q, r, w, hε1, ha2, hb2f, ?_⟩
  have key : 4 * a2 * (a * q ^ 2 + b * q * w + c * w ^ 2) = b2 ^ 2 + (4 * a * c - b ^ 2) := by
    rw [ha2, hb2f]
    linear_combination (4 * a * c - b ^ 2) * (p * w - q * r + 1) * hε1
  have key2 : 4 * a2 * c2 = b2 ^ 2 + (4 * a * c - b ^ 2) := by
    have := h2.disc; have := h.disc; linarith
  have : (4 * a2) * c2 = (4 * a2) * (a * q ^ 2 + b * q * w + c * w ^ 2) := by
    rw [key2, ← key]
  exact mul_left_cancel₀ (by have := h2.pos; omega) this
end QOrd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.ExistsInvt
section
section
namespace RamanujanPetersson
open FractionalIdeal
variable {O : Type*} [CommRing O] [IsDomain O]
theorem exists_invt_cls (J : (FractionalIdeal (nonZeroDivisors O) (FractionRing O))ˣ) :
    ∃ (I : Ideal O) (hI : Invt I), ClassGroup.mk (FractionRing O) J = hI.cls := by
  obtain ⟨a, aI, ha, hJ⟩ := FractionalIdeal.exists_eq_spanSingleton_mul
    (J : FractionalIdeal (nonZeroDivisors O) (FractionRing O))
  have ha' : algebraMap O (FractionRing O) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).2 ha
  have hunit : IsUnit (algebraMap O (FractionRing O) a) := isUnit_iff_ne_zero.2 ha'
  set U : (FractionalIdeal (nonZeroDivisors O) (FractionRing O))ˣ :=
    J * toPrincipalIdeal O (FractionRing O) hunit.unit with hU
  have hUc : (U : FractionalIdeal (nonZeroDivisors O) (FractionRing O)) = aI := by
    rw [hU, Units.val_mul, coe_toPrincipalIdeal, hJ, mul_comm, ← mul_assoc,
      ← map_mul, hunit.unit_spec, mul_inv_cancel₀ ha', map_one,
      one_mul]
  obtain ⟨b, bI, hb, hUi⟩ := FractionalIdeal.exists_eq_spanSingleton_mul
    ((U⁻¹ : (FractionalIdeal (nonZeroDivisors O) (FractionRing O))ˣ) :
      FractionalIdeal (nonZeroDivisors O) (FractionRing O))
  have hb' : algebraMap O (FractionRing O) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).2 hb
  have hprod : aI * bI = Ideal.span {b} := by
    apply FractionalIdeal.coeIdeal_injective (K := FractionRing O)
    have h1 := U.mul_inv
    rw [hUi, hUc, mul_left_comm, ← coeIdeal_mul] at h1
    beta_reduce
    rw [coeIdeal_span_singleton]
    have h2 := congrArg (spanSingleton (nonZeroDivisors O) (algebraMap O (FractionRing O) b) * ·) h1
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hb', map_one,
      one_mul, mul_one] at h2
    exact h2
  have hI : Invt aI := ⟨bI, b, hb, hprod⟩
  refine ⟨aI, hI, ?_⟩
  have hUeq : hI.isUnit.unit = U := Units.ext (by rw [hI.isUnit.unit_spec, hUc])
  rw [Invt.cls, hUeq, ClassGroup.mk_eq_mk]
  refine ⟨hunit.unit, rfl⟩
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.Hnf
section
section
namespace RamanujanPetersson
namespace QOrd
variable {O : Type*} [CommRing O] [IsDomain O] {Q : QOrd O}
omit [IsDomain O] in
theorem x_cast (n : ℤ) : Q.x (n : O) = n := by
  have := Q.x_add n 0
  simpa using this
omit [IsDomain O] in
theorem y_cast (n : ℤ) : Q.y (n : O) = 0 := by
  have := Q.y_add n 0
  simpa using this
omit [IsDomain O] in
theorem y_add' (z w : O) : Q.y (z + w) = Q.y z + Q.y w := by
  have h : z + w = ((Q.x z + Q.x w : ℤ) : O) + ((Q.y z + Q.y w : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z, Q.eq_xy w]
    push_cast; ring
  exact (Q.coord_unique h).2
omit [IsDomain O] in
theorem y_mul_int (n : ℤ) (z : O) : Q.y ((n : O) * z) = n * Q.y z := by
  have h : (n : O) * z = ((n * Q.x z : ℤ) : O) + ((n * Q.y z : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z]
    push_cast; ring
  exact (Q.coord_unique h).2
omit [IsDomain O] in
theorem y_omega_mul (n : ℤ) : Q.y ((n : O) * Q.ω) = n := by
  have := Q.y_add 0 n
  simpa using this
def yIdeal (Q : QOrd O) (I : Ideal O) : Ideal ℤ :=
  { carrier := {n | ∃ z ∈ I, Q.y z = n}, add_mem' := by
      rintro _ _ ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
      exact ⟨z + w, I.add_mem hz hw, Q.y_add' z w⟩
    zero_mem' := ⟨0, I.zero_mem, by simpa using Q.y_cast 0⟩
    smul_mem' := by
      rintro c _ ⟨z, hz, rfl⟩
      exact ⟨(c : O) * z, I.mul_mem_left _ hz, by simpa using Q.y_mul_int c z⟩
  }
def zIdeal (I : Ideal O) : Ideal ℤ := I.comap (Int.castRingHom O)
omit [IsDomain O] in
theorem nf_pos (Q : QOrd O) {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < Q.nf a b := by
  have h4 : 4 * Q.nf a b = (2 * a + Q.s * b) ^ 2 + (4 * Q.m - Q.s ^ 2) * b ^ 2 := by
    unfold nf; ring
  have hΔ : 0 < 4 * Q.m - Q.s ^ 2 := by have := Q.neg; omega
  rcases eq_or_ne b 0 with rfl | hb
  · have ha : a ≠ 0 := by simpa using h
    have : 0 < (2 * a) ^ 2 := by positivity
    nlinarith
  · have : 0 < b ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * a + Q.s * b)]
omit [IsDomain O] in
theorem exists_int_mem (Q : QOrd O) {I : Ideal O} (hI : I ≠ ⊥) : ∃ n : ℤ, n ≠ 0 ∧ (n : O) ∈ I := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine ⟨Q.nf (Q.x z) (Q.y z), (Q.nf_pos ?_).ne', ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hz0
    rw [Q.eq_xy z, hcon.1, hcon.2]; simp
  · rw [← Q.mul_cj z]
    exact I.mul_mem_right _ hz
theorem exists_hnf (Q : QOrd O) {I : Ideal O} (hI : I ≠ ⊥) :
    ∃ g a t c : ℤ, 0 < g ∧ 0 < a ∧ Q.NormEq a t c ∧ I = Ideal.span {(g : O)} * Q.Iq a t := by
  obtain ⟨n0, hn0, hn0I⟩ := exists_int_mem Q hI
  obtain ⟨a0', ha0'⟩ := (IsPrincipalIdealRing.principal (zIdeal I)).principal
  obtain ⟨g', hg'⟩ := (IsPrincipalIdealRing.principal (yIdeal Q I)).principal
  have ha0'' : zIdeal I = Ideal.span {a0'} := ha0'
  have hg'' : yIdeal Q I = Ideal.span {g'} := hg'
  have hzI : ∀ n : ℤ, (n : O) ∈ I ↔ |a0'| ∣ n := fun n => by
    rw [abs_dvd, ← Ideal.mem_span_singleton, ← ha0'']
    simp [zIdeal]
  have hyI : ∀ n : ℤ, (∃ z ∈ I, Q.y z = n) ↔ |g'| ∣ n := fun n => by
    rw [abs_dvd, ← Ideal.mem_span_singleton, ← hg'']
    rfl
  set a0 := |a0'| with ha0def
  set g := |g'| with hgdef
  have ha0ne : a0 ≠ 0 := by
    intro h
    have := (hzI n0).1 hn0I
    rw [h] at this
    exact hn0 (zero_dvd_iff.1 this)
  have ha0pos : 0 < a0 := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ha0ne)
  have ha0I : (a0 : O) ∈ I := (hzI a0).2 dvd_rfl
  have hay : (∃ z ∈ I, Q.y z = a0) := ⟨(a0 : O) * Q.ω, I.mul_mem_right _ ha0I, Q.y_omega_mul a0⟩
  have hg_a0 : g ∣ a0 := (hyI a0).1 hay
  have hgne : g ≠ 0 := by
    intro h; rw [h] at hg_a0; exact ha0ne (zero_dvd_iff.1 hg_a0)
  have hgpos : 0 < g := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hgne)
  obtain ⟨z0, hz0I, hz0y⟩ := (hyI g).2 dvd_rfl
  set r := Q.x z0 with hr
  have hz0 : z0 = (r : O) + (g : O) * Q.ω := by rw [hr, ← hz0y]; exact Q.eq_xy z0
  have F1 : ∀ z ∈ I, ∃ k m : ℤ, z = (k : O) * z0 + (m : O) * a0 := by
    intro z hz
    obtain ⟨k, hk⟩ := (hyI (Q.y z)).1 ⟨z, hz, rfl⟩
    have hmem : z - (k : O) * z0 ∈ I := I.sub_mem hz (I.mul_mem_left _ hz0I)
    have hy0 : Q.y (z - (k : O) * z0) = 0 := by
      have e1 : z = (z - (k : O) * z0) + (k : O) * z0 := by ring
      have := Q.y_add' (z - (k : O) * z0) ((k : O) * z0)
      rw [← e1, Q.y_mul_int, hz0y, hk] at this
      linarith
    have hcast : z - (k : O) * z0 = ((Q.x (z - (k : O) * z0) : ℤ) : O) := by
      have := Q.eq_xy (z - (k : O) * z0)
      rw [hy0] at this; simpa using this
    rw [hcast] at hmem
    obtain ⟨m, hm⟩ := (hzI _).1 hmem
    refine ⟨k, m, ?_⟩
    have : z - (k : O) * z0 = ((a0 * m : ℤ) : O) := by rw [hcast, hm]
    push_cast at this
    linear_combination this
  have hωz0 : Q.ω * z0 = ((-(g * Q.m) : ℤ) : O) + ((r + g * Q.s : ℤ) : O) * Q.ω := by
    rw [hz0]; push_cast
    linear_combination (g : O) * Q.rel
  have hg_r : g ∣ r + g * Q.s := by
    apply (hyI _).1
    refine ⟨Q.ω * z0, I.mul_mem_left _ hz0I, ?_⟩
    rw [hωz0]; exact (Q.coord_unique rfl).2
  have hg_r' : g ∣ r := by
    have : g ∣ g * Q.s := dvd_mul_right _ _
    exact (dvd_add_left this).1 hg_r
  obtain ⟨a1, ha1⟩ := hg_a0
  obtain ⟨t', ht'⟩ := hg_r'
  set t := -t' with htdef
  have hz0' : z0 = (g : O) * (Q.ω - t) := by
    rw [hz0, ht']; push_cast [htdef]; ring
  have ha0' : (a0 : O) = (g : O) * a1 := by rw [ha1]; push_cast; ring
  have hgO : (g : O) ≠ 0 := QOrd.cast_ne Q hgne
  obtain ⟨k, m, hkm⟩ := F1 (Q.ω * z0) (I.mul_mem_left _ hz0I)
  have key : Q.ω * (Q.ω - (t : O)) = (k : O) * (Q.ω - t) + (m : O) * a1 := by
    apply mul_left_cancel₀ hgO
    rw [hz0', ha0'] at hkm
    linear_combination hkm
  have hrel := Q.rel
  have hk : k = Q.s - t ∧ m * a1 = k * t - Q.m := by
    have h0 : ((m * a1 - k * t + Q.m : ℤ) : O) + ((k - (Q.s - t) : ℤ) : O) * Q.ω = 0 := by
      push_cast
      linear_combination -key + hrel
    have := Q.lin_indep h0
    omega
  have ha1pos : 0 < a1 := by
    by_contra hneg
    push Not at hneg
    nlinarith
  refine ⟨g, a1, t, -m, hgpos, ha1pos, ?_, ?_⟩
  · change a1 * -m = t ^ 2 - Q.s * t + Q.m
    obtain ⟨hk1, hk2⟩ := hk
    rw [hk1] at hk2
    nlinarith
  · have hn : Q.NormEq a1 t (-m) := by
      change a1 * -m = t ^ 2 - Q.s * t + Q.m
      obtain ⟨hk1, hk2⟩ := hk
      rw [hk1] at hk2
      nlinarith
    ext z
    rw [Ideal.mem_span_singleton_mul]
    constructor
    · intro hz
      obtain ⟨k', m', hz'⟩ := F1 z hz
      refine ⟨(k' : O) * (Q.ω - t) + (m' : O) * a1, ?_, ?_⟩
      · rw [Q.mem_Iq_iff hn]
        exact ⟨m', k', by ring⟩
      · rw [hz', hz0', ha0']; ring
    · rintro ⟨w, hw, rfl⟩
      rw [Q.mem_Iq_iff hn] at hw
      obtain ⟨p, q, rfl⟩ := hw
      have : (g : O) * ((p : O) * a1 + (q : O) * (Q.ω - t)) = (p : O) * a0 + (q : O) * z0 := by
        rw [hz0', ha0']; ring
      rw [this]
      exact I.add_mem (I.mul_mem_left _ ha0I) (I.mul_mem_left _ hz0I)
end QOrd
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassGroup.Index
section
noncomputable section
namespace RamanujanPetersson
namespace QOrd
variable {O : Type*} [CommRing O] [IsDomain O] {Q : QOrd O}
omit [IsDomain O] in
theorem x_add' (z w : O) : Q.x (z + w) = Q.x z + Q.x w := by
  have h : z + w = ((Q.x z + Q.x w : ℤ) : O) + ((Q.y z + Q.y w : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z, Q.eq_xy w]
    push_cast; ring
  exact (Q.coord_unique h).1
omit [IsDomain O] in
theorem xy_mul (z w : O) :
    Q.x (z * w) = Q.x z * Q.x w - Q.m * Q.y z * Q.y w ∧
      Q.y (z * w) = Q.x z * Q.y w + Q.y z * Q.x w + Q.s * Q.y z * Q.y w := by
  have h : z * w = ((Q.x z * Q.x w - Q.m * Q.y z * Q.y w : ℤ) : O) +
      ((Q.x z * Q.y w + Q.y z * Q.x w + Q.s * Q.y z * Q.y w : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z, Q.eq_xy w]
    push_cast
    linear_combination (Q.y z : O) * Q.y w * Q.rel
  exact Q.coord_unique h
omit [IsDomain O] in
theorem x_cast' (n : ℤ) : Q.x (n : O) = n :=
  (Q.coord_unique (z := (n : O)) (a := n) (b := 0) (by simp)).1
omit [IsDomain O] in
theorem y_cast' (n : ℤ) : Q.y (n : O) = 0 :=
  (Q.coord_unique (z := (n : O)) (a := n) (b := 0) (by simp)).2
def redMod (Q : QOrd O) {a t c : ℤ} (h : Q.NormEq a t c) : O →+* ZMod a.natAbs where
  toFun z := ((Q.x z + t * Q.y z : ℤ) : ZMod a.natAbs)
  map_one' := by
    have h1 := Q.x_cast' 1
    have h2 := Q.y_cast' 1
    simp only [Int.cast_one] at h1 h2
    simp [h1, h2]
  map_zero' := by
    have h1 := Q.x_cast' 0
    have h2 := Q.y_cast' 0
    simp only [Int.cast_zero] at h1 h2
    simp [h1, h2]
  map_add' z w := by
    rw [Q.x_add', Q.y_add']
    push_cast; ring
  map_mul' z w := by
    obtain ⟨hx, hy⟩ := Q.xy_mul z w
    have hac : ((a * c : ℤ) : ZMod a.natAbs) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natAbs_dvd.2 ⟨c, rfl⟩
    have h0 : ((a * c : ℤ) : ZMod a.natAbs) = ((t ^ 2 - Q.s * t + Q.m : ℤ) : ZMod a.natAbs) := by
      rw [show a * c = t ^ 2 - Q.s * t + Q.m from h]
    rw [hx, hy]
    have : ((t ^ 2 - Q.s * t + Q.m : ℤ) : ZMod a.natAbs) = 0 := by rw [← h0]; exact hac
    push_cast at this ⊢
    linear_combination (-(Q.y z : ZMod a.natAbs)) * Q.y w * this
omit [IsDomain O] in
theorem ker_redMod {a t c : ℤ} (h : Q.NormEq a t c) : RingHom.ker (redMod Q h) = Q.Iq a t := by
  ext z
  rw [RingHom.mem_ker, Q.mem_Iq_iff h]
  change ((Q.x z + t * Q.y z : ℤ) : ZMod a.natAbs) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Q.y z, ?_⟩
    have : Q.x z = a * k - t * Q.y z := by linarith
    have hxO : (Q.x z : O) = a * k - t * Q.y z := by
      have := congrArg (Int.cast : ℤ → O) this
      push_cast at this; exact this
    calc z = (Q.x z : O) + (Q.y z : O) * Q.ω := Q.eq_xy z
      _ = (k : O) * a + (Q.y z : O) * (Q.ω - t) := by rw [hxO]; ring
  · rintro ⟨p, q, hz⟩
    have h1 : z = ((p * a - q * t : ℤ) : O) + (q : O) * Q.ω := by rw [hz]; push_cast; ring
    obtain ⟨hx, hy⟩ := Q.coord_unique h1
    exact ⟨p, by rw [hx, hy]; ring⟩
omit [IsDomain O] in
theorem natCard_quot {a t c : ℤ} (h : Q.NormEq a t c) :
    Nat.card (O ⧸ Q.Iq a t) = a.natAbs := by
  have hsurj : Function.Surjective (redMod Q h) := by
    intro u
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective u
    refine ⟨(k : O), ?_⟩
    change (((Q.x (k : O) + t * Q.y (k : O) : ℤ)) : ZMod a.natAbs) = k
    rw [Q.x_cast', Q.y_cast']; simp
  let e : (O ⧸ Q.Iq a t) ≃+* ZMod a.natAbs :=
    (Ideal.quotEquivOfEq (ker_redMod h).symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
end QOrd
end RamanujanPetersson
end
end
