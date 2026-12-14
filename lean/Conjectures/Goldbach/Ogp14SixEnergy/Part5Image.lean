import Conjectures.Goldbach.Ogp14SixEnergy.Part1Base
import Conjectures.Goldbach.Ogp14SixEnergy.Part2Lattice

open OAI.NumberTheory.Transcendence Arith
open Artin Artin.Actions ArtinLines IdealCount FiniteLevel Filter
open scoped Classical
noncomputable section
namespace SixFields

lemma multiplicity (l : Nat.Primes) [Fact l.val.Prime] :
    (mult 6 l.val : ℝ) = ((l.val:ℝ)-1)*(l.val:ℝ)^6 := by
  rw [mult,Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card_units,
    Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_mul,Nat.cast_sub l.property.one_le,
    Nat.cast_one,Nat.cast_pow]

lemma line_size {l : Nat.Primes} [Fact l.val.Prime] (L : Layer 6 l) :
    (lineTerm L).space.size = ((l.val:ℝ)+1) * (((l.val:ℝ)-1)*(l.val:ℝ)^6) := by
  have hp : (0 : ℝ) < mult 6 l.val := by
    exact_mod_cast (Nat.card_pos (α := (ZMod l.val)ˣ × (Fin 6 → ZMod l.val)))
  have h := line_mass L
  change |(mult 6 l.val : ℝ)⁻¹| * (lineTerm L).space.size = _ at h
  rw [abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div] at h
  rw [← multiplicity l]
  exact (div_eq_iff hp.ne').mp h

lemma line_lower {l : Nat.Primes} [Fact l.val.Prime] (L : Layer 6 l)
    {σ : GQ} (h : L.fails σ) :
    ((l.val:ℝ)-1)*(l.val:ℝ)^6 ≤ (lineTerm L).space.fixed σ := by
  have hp : (0 : ℝ) < mult 6 l.val := by
    exact_mod_cast (Nat.card_pos (α := (ZMod l.val)ˣ × (Fin 6 → ZMod l.val)))
  have hv := line_value L σ
  change (mult 6 l.val : ℝ)⁻¹ * (lineTerm L).space.fixed σ = _ at hv
  change deficient 6 l.val (L.g σ) (L.v σ) at h
  rw [line_count,ite_eq_left h,inv_mul_eq_div] at hv
  rw [← multiplicity l, (div_eq_iff hp.ne').mp hv]
  apply le_mul_of_one_le_left hp.le
  exact_mod_cast Nat.le_add_right 1 _

end SixFields

namespace SixFields

variable {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (D : Family P)

namespace Kummer
open SixEnergy WeierstrassCurve
variable {r : ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic]

lemma ht_mul (T : E.toAffine.Point) (n : ℕ) :
    ht (n • T) = (n : ℝ) ^ 2 * ht T := by
  rw [← pair_self, ← pair_self T]
  change pairHom (n • T) (n • T) = _
  rw [map_nsmul, nsmul_eq_mul]
  change (n : ℝ) * pair T (n • T) = _
  rw [pair_symm]
  change (n : ℝ) * pairHom T (n • T) = _
  rw [map_nsmul, nsmul_eq_mul, pow_two, mul_assoc]
  rfl

/-- All division points of combinations with reduced coefficients lie in
one bounded height set, independently of the divisor. -/
lemma finite_divisions (A : Fin r → E.toAffine.Point) :
    {T : E.toAffine.Point | ∃ n : ℕ, 0 < n ∧ ∃ a : Fin r → ℕ,
      (∀ i, a i < n) ∧ n • T = ∑ i, a i • A i}.Finite := by
  obtain ⟨K,hK⟩ := converges E
  let C := ∑ i, ∑ j, |pair (A i) (A j)|
  apply (Affine.finite_naiveHeight_le E.toAffine (2 * (C + K))).subset
  rintro T ⟨n,hn,a,ha,he⟩
  have h : (n : ℝ)^2 * ht T ≤ (n : ℝ)^2 * C := by
    rw [← ht_mul, he, show (∑ i, a i • A i) = ∑ i, (a i : ℤ) • A i by simp,
      expand A (fun i => (a i : ℤ))]
    unfold C
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Int.cast_natCast]
    change (a i : ℝ) * (a j * pair (A i) (A j)) ≤ _
    rw [← mul_assoc, pow_two]
    have hb (i) : (a i : ℝ) ≤ n := by exact_mod_cast (ha i).le
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (hb i) (hb j) (by positivity) (by positivity))
        (abs_nonneg _))
  have ht' := le_of_mul_le_mul_left h (by positivity)
  have hh := (abs_le.mp (hK T).2).2
  rw [hx_eq] at hh
  change T.naiveHeight ≤ _
  linarith

omit [(Rational W).IsElliptic] in
/-- A rational point can witness a nontrivial relation with reduced
coefficients for at most one prime. -/
lemma unique_prime {A : Fin r → (Curve W).Point} (hA : Free A)
    (T : (Curve W).Point) {n m : ℕ} (hn : n.Prime) (hm : m.Prime)
    {a b : Fin r → ℕ} (ha : ∀ i, a i < n) (ha' : a ≠ 0)
    (he : n • T = ∑ i, a i • A i) (hf : m • T = ∑ i, b i • A i) : n = m := by
  by_contra hne
  have rel : ∑ i, ((m : ℤ) * a i - (n : ℤ) * b i) • A i = 0 := by
    simp only [sub_smul, mul_smul, natCast_zsmul, Finset.sum_sub_distrib,
      ← Finset.smul_sum, ← he, ← hf, smul_comm m n T, sub_self]
  apply ha'
  funext i
  have e : m * a i = n * b i := by
    exact_mod_cast sub_eq_zero.mp (hA _ rel i)
  have hd := (hn.dvd_mul.mp (show n ∣ m * a i by rw [e]; exact dvd_mul_right ..)).resolve_left
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hn hm).mp h))
  exact Nat.eq_zero_of_dvd_of_lt hd (ha i)

theorem saturated {A : Fin r → (Curve W).Point} (hA : Free A) :
    ∃ N : ℕ, ∀ l : Nat.Primes, N ≤ l.val → ∀ (T : (Curve W).Point) (a : Fin r → ℕ),
      (∀ i, a i < l.val) → l.val • T = ∑ i, a i • A i → a = 0 := by
  let S := {T : (Curve W).Point | ∃ n : ℕ, 0 < n ∧ ∃ a : Fin r → ℕ,
    (∀ i, a i < n) ∧ n • T = ∑ i, a i • A i}
  have hS : S.Finite := finite_divisions (E := Rational W) A
  let bad (T : (Curve W).Point) := {n : ℕ | n.Prime ∧ ∃ a : Fin r → ℕ,
    (∀ i, a i < n) ∧ a ≠ 0 ∧ n • T = ∑ i, a i • A i}
  have hb (T) : (bad T).Subsingleton := by
    rintro n ⟨hn,a,ha,ha',he⟩ m ⟨hm,b,_,_,hf⟩
    exact unique_prime hA T hn hm ha ha' he hf
  have h : ∀ᶠ n : ℕ in atTop, ∀ T ∈ S, n ∉ bad T := by
    refine hS.eventually_all.mpr fun T _ => ?_
    obtain ⟨k,hk⟩ := (hb T).finite.bddAbove
    exact (eventually_gt_atTop k).mono fun _ hgt hmem => hgt.not_ge (hk hmem)
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨N, fun l hl T a ha he => ?_⟩
  by_contra hne
  exact hN _ hl T ⟨_,l.property.pos,a,ha,he⟩ ⟨l.property,a,ha,hne,he⟩

omit [(Rational W).IsElliptic] in
lemma fixed_rational (X : Geo W) (h : ∀ σ : GQ, act W σ X = X) :
    ∃ T : (Curve W).Point, liftQ W T = X := by
  cases X with
  | zero => exact ⟨0,rfl⟩
  | some x y hx =>
    have hxy (σ : GQ) : σ x = x ∧ σ y = y := by
      have hs := h σ
      simp only [act, Affine.Point.map_some, Affine.Point.some.injEq] at hs
      exact hs
    obtain ⟨u,hu⟩ := IntermediateField.mem_bot.mp
      ((InfiniteGalois.mem_bot_iff_fixed x).mpr fun σ : GQ => (hxy σ).1)
    obtain ⟨v,hv⟩ := IntermediateField.mem_bot.mp
      ((InfiniteGalois.mem_bot_iff_fixed y).mpr fun σ : GQ => (hxy σ).2)
    subst x y
    have huv := (W.toAffine.baseChange_nonsingular
      (Algebra.ofId ℚ qbar).toRingHom.toIntAlgHom.injective u v).mp hx
    exact ⟨.some u v huv, rfl⟩

end Kummer

namespace Kummer

variable {r : ℕ} {l : Nat.Primes} (L : Layer r l)

/-- The orbit condition on the linear representation alone. -/
def DualOrbit : Prop :=
  ∀ f h : Cov l.val, ∃ σ : GQ, ∀ x, f.val (L.g σ x) = h.val x

def Pure (σ : GQ) : Prop := ∀ x, L.g σ x = x

lemma same_linear {σ τ : GQ} (h : ∀ x, L.g σ x = L.g τ x) : Pure L (σ * τ⁻¹) := by
  intro x
  obtain ⟨y,rfl⟩ := (L.g τ).surjective x
  rw [← L.lin, inv_mul_cancel_right, h]

lemma one_linear : Pure L 1 := by
  simpa only [mul_inv_cancel] using same_linear L (σ := 1) (τ := 1) (fun _ => rfl)

lemma one_offset (i : Fin r) : L.v 1 i = 0 := by
  have h := L.cocycle 1 1 i
  rw [one_mul, one_linear L _] at h
  exact (add_left_cancel ((add_zero (L.v 1 i)).trans h)).symm

lemma same_offset {σ τ : GQ} (h : Pure L (σ * τ⁻¹)) (i : Fin r) :
    L.v (σ * τ⁻¹) i = L.v σ i - L.v τ i := by
  apply eq_sub_iff_add_eq.mpr
  simpa only [inv_mul_cancel_right, h (L.v τ i)] using (L.cocycle (σ * τ⁻¹) τ i).symm

variable [Fact l.val.Prime]

def projected (f : Cov l.val) : Submodule (ZMod l.val) (Fin r → ZMod l.val) :=
  AddSubgroup.toZModSubmodule l.val {
    carrier := {b | ∃ σ, Pure L σ ∧ ∀ i, f.val (L.v σ i) = b i}, add_mem' := by
      rintro b c ⟨σ,hσ,hb⟩ ⟨τ,hτ,hc⟩
      refine ⟨σ * τ,fun x => ?_,fun i => ?_⟩
      · rw [L.lin,hτ _,hσ _]
      · rw [L.cocycle,hσ _,map_add,hb,hc]; rfl
    zero_mem' := ⟨1,one_linear L,fun i => by rw [one_offset, map_zero]; rfl⟩
    neg_mem' := by
      rintro b ⟨σ,hσ,hb⟩
      have h : Pure L σ⁻¹ := by
        intro x
        rw [← hσ (L.g σ⁻¹ x), ← L.lin, mul_inv_cancel, one_linear L _]
      refine ⟨σ⁻¹,h,fun i => ?_⟩
      have e := same_offset L (σ := 1) (τ := σ) (by rwa [one_mul]) i
      rw [one_mul,one_offset,zero_sub] at e
      rw [e,map_neg,hb]; rfl }

/-- A deficit in just one projection gives a nonzero row annihilating
that projection on the kernel of the linear representation. -/
lemma separating_row (f : Cov l.val) (hp : projected L f ≠ ⊤) :
    ∃ a : Fin r → ZMod l.val, a ≠ 0 ∧
      ∀ σ, Pure L σ → f.val (∑ i, (a i).val • L.v σ i) = 0 := by
  obtain ⟨φ,hφ,hker⟩ := (projected L f).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hp)
  let B := Pi.basisFun (ZMod l.val) (Fin r)
  let a := fun i => φ (B i)
  have ev (b : Fin r → ZMod l.val) : φ b = ∑ i, a i * b i := by
    conv => lhs; rw [← B.sum_repr b, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
  refine ⟨a, ?_, fun σ hσ => ?_⟩
  · intro ha
    apply hφ
    ext b
    simp [ev,ha]
  · have hmem : (fun i => f.val (L.v σ i)) ∈ projected L f := ⟨σ,hσ,fun _ => rfl⟩
    have hz := LinearMap.mem_ker.mp (hker hmem)
    rw [map_sum]
    simp only [map_nsmul]
    simpa only [ev,nsmul_eq_mul,ZMod.natCast_zmod_val] using hz

def row (a : Fin r → ZMod l.val) (σ : GQ) := ∑ i, (a i).val • L.v σ i

lemma row_mul (a : Fin r → ZMod l.val) (σ τ : GQ) :
    row L a (σ * τ) = row L a σ + L.g σ (row L a τ) := by
  simp only [row,L.cocycle,smul_add,Finset.sum_add_distrib,map_sum,map_nsmul]

end Kummer

namespace Kummer
variable {r : ℕ} {l : Nat.Primes} [Fact l.val.Prime] (L : Layer r l)

lemma two_ne (hl : 2 < l.val) : (2 : ZMod l.val) ≠ 0 := by
  have h : (↑(2 : ℕ) : ZMod l.val) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => hl.not_ge (Nat.le_of_dvd (by decide) d)
  simpa using h

variable {A : Fin r → (Curve W).Point}
omit [(Rational W).IsElliptic] in
lemma rational_division (d : Division A l) (a : Fin r → ZMod l.val)
    {t : V l.val} (ht : ∀ σ, row d.toLayer a σ = d.g σ t - t) :
    ∃ T : (Curve W).Point, l.val • T = ∑ i, (a i).val • A i := by
  let Y := ∑ i, (a i).val • d.Q i
  have hy (σ : GQ) : act W σ Y - Y = d.t (d.g σ t - t) := by
    rw [← ht]
    simp only [row,Y,map_sum,map_nsmul,← d.onLifts,smul_sub,Finset.sum_sub_distrib]
  have hfixed (σ : GQ) : act W σ (Y - d.t t) = Y - d.t t := by
    rw [map_sub,d.onTorsion]
    have e := hy σ
    rw [map_sub] at e
    rw [sub_eq_iff_eq_add.mp e]
    abel
  obtain ⟨T,hT⟩ := fixed_rational _ hfixed
  refine ⟨T, ?_⟩
  have inj : Function.Injective (liftQ W) :=
    WeierstrassCurve.Affine.Point.map_injective (W' := W) (Algebra.ofId ℚ qbar)
  apply inj
  rw [map_nsmul,hT,smul_sub,(d.torsion _).mp ⟨t,rfl⟩,sub_zero]
  unfold Y
  rw [Finset.smul_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_comm,d.divides,map_nsmul]

end Kummer

namespace Kummer

variable {r : ℕ} {l : Nat.Primes} [Fact l.val.Prime] (L : Layer r l)

def linearPart : GQ →* (V l.val ≃ₗ[ZMod l.val] V l.val) :=
  MonoidHom.mk' (fun σ => (L.g σ).toLinearEquiv
    (fun c x => map_smul ((L.g σ).toAddMonoidHom.toZModLinearMap l.val) c x))
    (fun σ τ => LinearEquiv.ext (L.lin σ τ))

abbrev dualAction : MulAction (linearPart L).range (Cov l.val) where
  smul g f := (turn (g.val.toAddEquiv, (0 : Fin r → V l.val)) (f,0)).1
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma orbit_dvd (ho : DualOrbit L) :
    (l.val + 1) * (l.val - 1) ∣ Nat.card (linearPart L).range := by
  let _ := dualAction L
  let H := (linearPart L).range
  let f := marked (n := l.val) (none,1)
  have horb : ∀ k : Cov l.val, k ∈ MulAction.orbit H f := by
    intro k
    obtain ⟨σ,hσ⟩ := ho k f
    refine MulAction.mem_orbit_iff.mpr ⟨⟨linearPart L σ,σ,rfl⟩,Subtype.ext ?_⟩
    apply AddMonoidHom.ext
    intro x
    change f.val ((L.g σ).symm x) = k.val x
    rw [← hσ,AddEquiv.apply_symm_apply]
  have hc : Nat.card (MulAction.orbit H f) = (l.val + 1) * (l.val - 1) := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv horb),Nat.card_congr (classify l.val).symm,
      Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_option,ZMod.card_units,ZMod.card]
  rw [← Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup H f),Nat.card_prod,hc]
  exact dvd_mul_right ..

/-- In odd characteristic, a nonidentity determinant-one involution in
dimension two is minus identity. -/
lemma det_one_involution {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) K) (hd : A.det = 1) (hs : A * A = 1) (hn : A ≠ 1) :
    A = -1 := by
  have hadj : A = A.adjugate := by
    calc
      A = A * (A * A.adjugate) := by rw [Matrix.mul_adjugate,hd,one_smul,mul_one]
      _ = A.adjugate := by rw [← mul_assoc,hs,one_mul]
  rw [Matrix.adjugate_fin_two] at hadj
  have he (x : K) (h : x = -x) : x = 0 := by
    apply (mul_eq_zero.mp (show 2 * x = 0 by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h)).resolve_left h2
  have hb : A 0 1 = 0 := he _ (congrArg (fun M => M 0 1) hadj)
  have hc : A 1 0 = 0 := he _ (congrArg (fun M => M 1 0) hadj)
  have ha : A 1 1 = A 0 0 := congrArg (fun M => M 1 1) hadj
  rw [Matrix.det_fin_two,hb,zero_mul,sub_zero,ha,← pow_two] at hd
  rcases sq_eq_one_iff.mp hd with h|h
  · exfalso
    apply hn
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha,hb,hc,h]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ha,hb,hc,h]

lemma minus_identity (hl : 2 < l.val) (ho : DualOrbit L) :
    ∃ z, ∀ x, L.g z x = -x := by
  let H := (linearPart L).range
  let : Finite (V l.val ≃ₗ[ZMod l.val] V l.val) :=
    Finite.of_injective (fun e : V l.val ≃ₗ[ZMod l.val] V l.val => (e : V l.val → V l.val))
      (fun _ _ h => LinearEquiv.ext (congrFun h))
  let δ : H →* (ZMod l.val)ˣ := LinearEquiv.det.comp H.subtype
  have hdiv : l.val + 1 ∣ Nat.card δ.ker := by
    apply Nat.dvd_of_mul_dvd_mul_right (show 0 < l.val - 1 by omega)
    apply (orbit_dvd L ho).trans
    change Nat.card H ∣ _
    rw [← δ.ker.card_mul_index,Subgroup.index_ker]
    apply Nat.mul_dvd_mul_left
    simpa only [Nat.card_units,Nat.card_zmod] using δ.range.card_subgroup_dvd_card
  have h2 : 2 ∣ Nat.card δ.ker :=
    (even_iff_two_dvd.mp (l.property.odd_of_ne_two hl.ne').add_one).trans hdiv
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 2 h2
  let u := g.val.val
  let A := LinearMap.toMatrix' u.toLinearMap
  have hd : A.det = 1 := by
    unfold A
    rw [LinearMap.det_toMatrix',← LinearEquiv.coe_det]
    exact congrArg Units.val (MonoidHom.mem_ker.mp g.property)
  have hs : A * A = 1 := by
    have h : g * g = 1 := by simpa only [hg,pow_two] using pow_orderOf_eq_one g
    have hu : u * u = 1 := congrArg (fun x : δ.ker => x.val.val) h
    have hm : u.toLinearMap * u.toLinearMap = 1 := congrArg LinearEquiv.toLinearMap hu
    unfold A
    rw [← LinearMap.toMatrix'_mul,hm,LinearMap.toMatrix'_one]
  have hn : A ≠ 1 := by
    intro h
    have hm : u.toLinearMap = 1 := LinearMap.toMatrix'.injective
      (h.trans LinearMap.toMatrix'_one.symm)
    have hu : u = 1 := LinearEquiv.toLinearMap_injective hm
    have he : g = 1 := Subtype.ext (Subtype.ext hu)
    simp [he] at hg
  have he := det_one_involution (two_ne hl) A hd hs hn
  have hm : u.toLinearMap = -1 := LinearMap.toMatrix'.injective
    (he.trans (by rw [map_neg,LinearMap.toMatrix'_one]))
  obtain ⟨z,hz⟩ := g.val.property
  refine ⟨z,fun x => ?_⟩
  change linearPart L z x = _
  rw [hz]
  exact DFunLike.congr_fun hm x

end Kummer

namespace Kummer
variable {r : ℕ} {l : Nat.Primes} [Fact l.val.Prime] (L : Layer r l)

def VectorOrbit : Prop :=
  ∀ x y : V l.val, x ≠ 0 → y ≠ 0 → ∃ σ, L.g σ x = y

lemma vector_count :
    Fintype.card {x : V l.val // x ≠ 0} = (l.val + 1) * (l.val - 1) := by
  rw [Fintype.card_subtype_compl (fun x : V l.val => x = 0),Fintype.card_subtype_eq,
    Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have h := l.property.one_le
  rw [Nat.mul_sub, Nat.mul_one, add_mul, one_mul, pow_two]
  omega

lemma fiber_count (f : Cov l.val) :
    (∑ x : V l.val, if f.val x = 1 then 1 else 0 : ℕ) = l.val := by
  rw [Finset.sum_boole,Nat.cast_id,← Fintype.card_subtype,← Nat.card_eq_fintype_card]
  change Nat.card (f.val ⁻¹' ({1} : Set (ZMod l.val))) = _
  rw [Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective (onto_cov f) 1)]
  have h := f.val.ker.card_mul_index
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (onto_cov f),
    Nat.card_congr AddSubgroup.topEquiv.toEquiv,Nat.card_fun,Nat.card_zmod,
    Nat.card_fin,pow_two] at h
  exact Nat.eq_of_mul_eq_mul_right l.property.pos h

/-- For an orbit of covectors, double count incidences with value one.
The orbit size is a multiple of the number of nonzero vectors. -/
lemma dual_of_vector (ho : VectorOrbit L) : DualOrbit L := by
  intro f k
  let O := {b : Cov l.val | ∃ σ : GQ, ∀ x, f.val (L.g σ x) = b.val x}
  let : Fintype (Cov l.val) := Fintype.ofEquiv _ (classify l.val)
  have hf : f ∈ O := ⟨1,fun x => by rw [one_linear L _]⟩
  let : Nonempty O := ⟨⟨f,hf⟩⟩
  let count := fun x : V l.val => ∑ b : O, if b.val.val x = 1 then 1 else 0
  have move (σ : GQ) : ∃ e : O ≃ O, ∀ b x, (e b).val.val x = b.val.val (L.g σ x) := by
    let t (b : O) : O := ⟨⟨b.val.val.comp (L.g σ).toAddMonoidHom,by
      intro h
      apply b.val.property
      apply AddMonoidHom.ext
      intro y
      obtain ⟨x,rfl⟩ := (L.g σ).surjective y
      exact DFunLike.congr_fun h x⟩, by
        obtain ⟨τ,hτ⟩ := b.property
        exact ⟨τ * σ,fun x => by rw [L.lin,hτ]; rfl⟩⟩
    have hi : Function.Injective t := by
      intro b c h
      apply Subtype.ext
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro y
      obtain ⟨x,rfl⟩ := (L.g σ).surjective y
      exact congrArg (fun u : O => u.val.val x) h
    exact ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp hi),fun _ _ => rfl⟩
  obtain ⟨x,hx⟩ := onto_cov f 1
  have hx0 : x ≠ 0 := by intro e; simp [e] at hx
  have hc (y : V l.val) : count y = if y ≠ 0 then count x else 0 := by
    split
    next hy =>
      obtain ⟨σ,rfl⟩ := ho x y hx0 hy
      obtain ⟨e,he⟩ := move σ
      exact Fintype.sum_equiv e _ _ (fun b => by rw [he])
    next hy =>
      have : y = 0 := not_not.mp hy
      simp [count,this]
  have eq : Fintype.card O * l.val = (l.val + 1) * (l.val - 1) * count x := by
    calc
      _ = ∑ b : O, ∑ y : V l.val, if b.val.val y = 1 then 1 else 0 := by
        simp only [fiber_count,Finset.sum_const,Finset.card_univ,smul_eq_mul]
      _ = ∑ y : V l.val, count y := Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_congr rfl (fun y _ => hc y),← Finset.sum_filter,Finset.sum_const,
          smul_eq_mul,← Fintype.card_subtype,vector_count]
  have hcop : ((l.val + 1) * (l.val - 1)).Coprime l.val := by
    apply Nat.Coprime.mul_left
    · simp [Nat.coprime_self_add_left]
    · simp [Nat.coprime_self_sub_left l.property.one_le]
  have hd := hcop.dvd_of_dvd_mul_right (show _ ∣ Fintype.card O * l.val by rw [eq]; exact dvd_mul_right _ _)
  have hcard : Fintype.card O = Fintype.card (Cov l.val) := by
    apply le_antisymm (Fintype.card_subtype_le _)
    rw [Fintype.card_congr (classify l.val).symm,Fintype.card_prod,Fintype.card_option,
      ZMod.card,ZMod.card_units]
    exact Nat.le_of_dvd Fintype.card_pos hd
  obtain ⟨b,hb⟩ := ((Fintype.bijective_iff_injective_and_card
    (Subtype.val : O → Cov l.val)).mpr ⟨Subtype.val_injective,hcard⟩).surjective k
  exact (show k ∈ O by rw [← hb]; exact b.property)

end Kummer

namespace Kummer

variable {l : Nat.Primes} [Fact l.val.Prime] (L : Layer 6 l)

def NoLine : Prop :=
  ∀ U : Submodule (ZMod l.val) (V l.val),
    (∀ σ : GQ, ∀ x ∈ U, L.g σ x ∈ U) → U = ⊥ ∨ U = ⊤

open Local

def Shape (ι : EmbP l) : Prop :=
  ∃ J : Submodule (ZMod l.val) (V l.val), J ≠ ⊥ ∧
    (∀ s ∈ inertia l.val, ∀ x, L.g (resQ ι s) x - x ∈ J) ∧
    ∀ x ∈ J, ∀ y ∈ J, x ≠ 0 → y ≠ 0 → ∃ s ∈ inertia l.val, L.g (resQ ι s) x = y

end Kummer
end SixFields
