import Conjectures.Goldbach.Ogp14FirstUnion13.Part8Positive
import Conjectures.Goldbach.Ogp14FirstUnion13.Part7Shifts

open OAI.NumberTheory.Transcendence Arith
open Artin Artin.Actions ArtinLines IdealCount FiniteLevel Filter
open scoped Classical
noncomputable section
namespace SixFields

variable {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (D : Family P)

-- Adapted from Ogp14SixEnergy.Part5Image using the polarization in Part8Positive.
namespace Kummer
open SixEnergy SixEnergy.Positive.Polar WeierstrassCurve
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
    carrier := {b | ∃ σ, Pure L σ ∧ ∀ i, f.val (L.v σ i) = b i}
    zero_mem' := ⟨1,one_linear L,fun i => by rw [one_offset, map_zero]; rfl⟩, add_mem' := by
      rintro b c ⟨σ,hσ,hb⟩ ⟨τ,hτ,hc⟩
      refine ⟨σ * τ,fun x => ?_,fun i => ?_⟩
      · rw [L.lin,hτ _,hσ _]
      · rw [L.cocycle,hσ _,map_add,hb,hc]; rfl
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

lemma cov_separate (x y : V l.val) (h : ∀ f : Cov l.val, f.val x = f.val y) : x = y := by
  funext j
  let π : V l.val →+ ZMod l.val := { toFun := fun z => z j
                                     map_zero' := rfl
                                     map_add' := fun _ _ => rfl }
  have hn : π ≠ 0 := by
    intro e
    exact one_ne_zero (DFunLike.congr_fun e (fun _ => 1))
  exact h ⟨π,hn⟩

lemma row_descends (ho : DualOrbit L) {f : Cov l.val} {a : Fin r → ZMod l.val}
    (ha : ∀ σ, Pure L σ → f.val (row L a σ) = 0)
    {σ τ : GQ} (h : ∀ x, L.g σ x = L.g τ x) :
    row L a σ = row L a τ := by
  apply cov_separate
  intro k
  obtain ⟨γ,hγ⟩ := ho f k
  have hp := same_linear L (σ := γ * σ) (τ := γ * τ)
    (fun x => by rw [L.lin,L.lin,h])
  have he : row L a (γ * σ * (γ * τ)⁻¹) = row L a (γ * σ) - row L a (γ * τ) := by
    simp only [row,same_offset L hp,smul_sub,Finset.sum_sub_distrib]
  have hv := ha _ hp
  rw [he,map_sub,sub_eq_zero,row_mul,row_mul,map_add,map_add,add_right_inj,hγ,hγ] at hv
  exact hv

end Kummer

namespace Kummer
variable {r : ℕ} {l : Nat.Primes} [Fact l.val.Prime] (L : Layer r l)

lemma two_ne (hl : 2 < l.val) : (2 : ZMod l.val) ≠ 0 := by
  have h : (↑(2 : ℕ) : ZMod l.val) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => hl.not_ge (Nat.le_of_dvd (by decide) d)
  simpa using h

/-- Compare the two orders of multiplication by a lift of minus identity. -/
lemma coboundary (hl : 2 < l.val) (ho : DualOrbit L)
    {z : GQ} (hz : ∀ x, L.g z x = -x)
    {f : Cov l.val} {a : Fin r → ZMod l.val}
    (ha : ∀ σ, Pure L σ → f.val (row L a σ) = 0) :
    ∃ t : V l.val, ∀ σ, row L a σ = L.g σ t - t := by
  let t := (2 : ZMod l.val)⁻¹ • (-row L a z)
  have ht : t + t = -row L a z := by
    rw [← two_smul (ZMod l.val)]
    exact smul_inv_smul₀ (two_ne hl) _
  refine ⟨t,fun σ => ?_⟩
  have e := row_descends L ho ha (σ := σ * z) (τ := z * σ)
    (fun x => by rw [L.lin,L.lin,hz,hz,map_neg])
  rw [row_mul,row_mul,hz,← neg_eq_iff_eq_neg.mpr ht,map_neg,map_add] at e
  apply smul_right_injective (V l.val) (two_ne hl)
  dsimp only
  rw [two_smul,two_smul]
  calc
    _ = (row L a σ + -(L.g σ t + L.g σ t)) + (L.g σ t + L.g σ t) + row L a σ := by abel
    _ = _ := by rw [e]; abel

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

lemma marks_of_projected (ho : DualOrbit L) (hp : ∀ f, projected L f = ⊤) :
    let S := (lineTerm L).space
    ∀ x y : S.X, ∃ σ : GQ, S.ρ σ x = y := by
  intro S x y
  change Mark r l.val at x y
  obtain ⟨σ,hσ⟩ := ho y.1 x.1
  let w := turn (datum L σ) x
  have hw : w.1 = y.1 := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro u
    change x.1.val ((L.g σ).symm u) = y.1.val u
    rw [← hσ,AddEquiv.apply_symm_apply]
  have hb : y.2 - w.2 ∈ projected L y.1 := by rw [hp]; exact Submodule.mem_top
  obtain ⟨τ,hτ,he⟩ := hb
  refine ⟨τ * σ, ?_⟩
  change turn (datum L (τ * σ)) x = y
  rw [datum_mul,turn_mul]
  change turn (L.g τ,L.v τ) w = y
  have e : L.g τ = AddEquiv.refl _ := AddEquiv.ext hτ
  rw [e]
  refine Prod.ext hw (funext fun i => ?_)
  change w.2 i + w.1.val (L.v τ i) = y.2 i
  rw [hw,he,Pi.sub_apply,add_sub_cancel]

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
variable {r : ℕ} {l : Nat.Primes} [Fact l.val.Prime] {A : Fin r → (Curve W).Point}

omit [(Rational W).IsElliptic] in
lemma projection_full (d : Division A l) (hl : 2 < l.val)
    (hs : ∀ (T : (Curve W).Point) (a : Fin r → ℕ), (∀ i, a i < l.val) →
      l.val • T = ∑ i, a i • A i → a = 0)
    (ho : DualOrbit d.toLayer) (f : Cov l.val) : projected d.toLayer f = ⊤ := by
  by_contra hp
  obtain ⟨a,ha,hrow⟩ := separating_row d.toLayer f hp
  obtain ⟨z,hz⟩ := minus_identity d.toLayer hl ho
  obtain ⟨t,ht⟩ := coboundary d.toLayer hl ho hz (a := a) (f := f) hrow
  obtain ⟨T,hT⟩ := rational_division d a ht
  have he := hs T (fun i => (a i).val) (fun _ => ZMod.val_lt _) hT
  exact ha (funext fun i => (ZMod.val_eq_zero _).mp (congrFun he i))

lemma dual_of_marks (L : Layer r l)
    (h : let S := (lineTerm L).space
         ∀ x y : S.X, ∃ σ : GQ, S.ρ σ x = y) : DualOrbit L := by
  intro f k
  obtain ⟨σ,hσ⟩ := h (k,0) (f,0)
  change turn (datum L σ) (k,0) = (f,0) at hσ
  refine ⟨σ,fun x => ?_⟩
  have e := congrArg (fun z : Mark r l.val => z.1.val (L.g σ x)) hσ
  change k.val ((L.g σ).symm (L.g σ x)) = f.val (L.g σ x) at e
  rwa [AddEquiv.symm_apply_apply,eq_comm] at e

/-- For all sufficiently large primes, the marked action is transitive
exactly when the dual torsion action is transitive. -/
theorem marked_iff_dual (d : Family A) (hi : Free A) :
    ∃ N : ℕ, ∀ l : Nat.Primes, N ≤ l.val →
      letI : Fact l.val.Prime := ⟨l.property⟩
      let S := (lineTerm (d l).toLayer).space
      (∀ x y : S.X, ∃ σ : GQ, S.ρ σ x = y) ↔ DualOrbit (d l).toLayer := by
  obtain ⟨N,hN⟩ := saturated hi
  refine ⟨max N 3,fun l hl => ?_⟩
  let : Fact l.val.Prime := ⟨l.property⟩
  exact ⟨dual_of_marks _, fun ho => marks_of_projected _ ho
    (projection_full (d l) (by omega) (hN l (by omega)) ho)⟩

end Kummer

theorem marked_of_dual (hi : Free P)
    (h : ∃ M : ℕ, ∀ l : Nat.Primes, M ≤ l.val → Kummer.DualOrbit (D l).toLayer) :
    ∃ N : ℕ, ∀ l : Nat.Primes, N ≤ l.val →
      letI : Fact l.val.Prime := ⟨l.property⟩
      let S := (lineTerm (D l).toLayer).space
      ∀ x y : S.X, ∃ σ : GQ, S.ρ σ x = y := by
  obtain ⟨N,hN⟩ := Kummer.marked_iff_dual D hi
  obtain ⟨M,hM⟩ := h
  exact ⟨max N M,fun l hl => (hN l (le_max_left N M |>.trans hl)).mpr
    (hM l (le_max_right N M |>.trans hl))⟩

namespace Kummer

open Finset

variable {l : Nat.Primes} [Fact l.val.Prime]

lemma cov_fiber (f : Cov l.val) :
    ∑ x : V l.val, (if f.val x = 1 then 1 else 0 : ℕ) = l.val := by
  have h := Finset.card_eq_sum_card_fiberwise (f := f.val) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)
  have he (b : ZMod l.val) := AddMonoidHom.card_fiber_eq_of_mem_range f.val
    (x := b) (y := 1) (onto_cov f _) (onto_cov f _)
  simp only [he, sum_const, smul_eq_mul, card_univ, V, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, pow_two] at h
  rw [sum_boole, Nat.cast_id]
  exact (Nat.eq_of_mul_eq_mul_left l.property.pos h.symm)

/- Count incidences f(x) = 1 for a single dual orbit. Transitivity on
nonzero vectors makes the column sum constant. Each row has length l,
which is coprime to the number of nonzero vectors. -/
set_option maxHeartbeats 800000 in
lemma dual_of_vectors {r : ℕ} (L : Layer r l)
    (h : ∀ x y : V l.val, x ≠ 0 → y ≠ 0 → ∃ σ : GQ, L.g σ x = y) :
    DualOrbit L := by
  intro f k
  let _ := dualAction L
  let H := (linearPart L).range
  let : Fintype (Cov l.val) := Fintype.ofEquiv _ (classify l.val)
  let S := (MulAction.orbit H f).toFinset
  let c (x : V l.val) := ∑ b ∈ S, (if b.val x = 1 then 1 else 0 : ℕ)
  have hc (x : V l.val) (hx : x ≠ 0) : c 1 = c x := by
    obtain ⟨σ,hσ⟩ := h 1 x one_ne_zero hx
    let g : H := ⟨linearPart L σ,σ,rfl⟩
    apply sum_equiv (MulAction.toPerm g)
    · intro b
      simp only [S, Set.mem_toFinset, MulAction.mem_orbit_iff, MulAction.toPerm_apply]
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨g * u, mul_smul _ _ _⟩
      · rintro ⟨u,hu⟩
        exact ⟨g⁻¹ * u, by rw [mul_smul,hu,inv_smul_smul]⟩
    · intro b _
      have e : (MulAction.toPerm g b).val x = b.val 1 := by
        change b.val ((L.g σ).symm x) = _
        rw [← hσ, AddEquiv.symm_apply_apply]
      rw [e]
  have hd : l.val^2 - 1 ∣ S.card * l.val := by
    refine ⟨c 1, ?_⟩
    calc
      _ = ∑ b ∈ S, ∑ x : V l.val, (if b.val x = 1 then 1 else 0 : ℕ) := by
        simp only [cov_fiber (l := l), sum_const, smul_eq_mul]
      _ = ∑ x, c x := sum_comm
      _ = ∑ x ∈ univ.erase (0 : V l.val), c x := by
        rw [← add_sum_erase _ c (mem_univ 0), show c 0 = 0 by simp [c], zero_add]
      _ = _ := by
        rw [sum_congr rfl (g := fun _ => c 1) (fun x hx => (hc x (mem_erase.mp hx).1).symm),
          sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
          Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hco : (l.val^2 - 1).Coprime l.val := by
    apply Nat.Coprime.symm
    rw [l.property.coprime_iff_not_dvd, Nat.dvd_sub_iff_right
      (one_le_pow₀ l.property.one_le) (dvd_pow_self _ (by decide : 2 ≠ 0))]
    exact l.property.not_dvd_one
  have hp : 0 < S.card := card_pos.mpr ⟨f, Set.mem_toFinset.mpr (MulAction.mem_orbit_self _)⟩
  have hsize : Fintype.card (Cov l.val) = l.val^2 - 1 := by
    rw [Fintype.card_congr (classify l.val).symm, Fintype.card_prod,
      Fintype.card_option, ZMod.card, ZMod.card_units, Nat.mul_sub, Nat.mul_one, add_mul,
      one_mul, pow_two]
    omega
  have hall := eq_univ_of_card S (le_antisymm (card_le_univ _)
    (hsize.le.trans (Nat.le_of_dvd hp (hco.dvd_of_dvd_mul_right hd))))
  have hk : k ∈ S := hall.symm ▸ mem_univ k
  obtain ⟨⟨_,σ,rfl⟩,hσ⟩ := MulAction.mem_orbit_iff.mp (Set.mem_toFinset.mp hk)
  refine ⟨σ⁻¹,fun x => ?_⟩
  have e := congrArg (fun b : Cov l.val => b.val x) hσ
  change f.val ((L.g σ).symm x) = k.val x at e
  have he : L.g σ⁻¹ x = (L.g σ).symm x := by
    apply (L.g σ).injective
    rw [← L.lin,mul_inv_cancel,one_linear L _,AddEquiv.apply_symm_apply]
  exact (congrArg f.val he).trans e

end Kummer

/-- This condition on geometric torsion is independent of the chosen family,
the division lifts and the basis of the torsion subgroup. -/
def torsionOrbit (W : WeierstrassCurve ℤ) (l : Nat.Primes) : Prop :=
  ∀ X Y : Geo W, l.val • X = 0 → l.val • Y = 0 → X ≠ 0 → Y ≠ 0 →
    ∃ σ : GQ, act W σ X = Y

theorem marked_of_torsion (hi : Free P)
    (h : ∃ M : ℕ, ∀ l : Nat.Primes, M ≤ l.val → torsionOrbit W l) :
    ∃ N : ℕ, ∀ l : Nat.Primes, N ≤ l.val →
      letI : Fact l.val.Prime := ⟨l.property⟩
      let S := (lineTerm (D l).toLayer).space
      ∀ x y : S.X, ∃ σ : GQ, S.ρ σ x = y := by
  obtain ⟨M,hM⟩ := h
  apply marked_of_dual P D hi
  refine ⟨M, fun l hl => ?_⟩
  let : Fact l.val.Prime := ⟨l.property⟩
  apply Kummer.dual_of_vectors
  intro x y hx hy
  let d := D l
  obtain ⟨σ,hσ⟩ := hM l hl (d.t x) (d.t y) ((d.torsion _).mp ⟨x,rfl⟩)
    ((d.torsion _).mp ⟨y,rfl⟩) (fun e => hx (d.inj (e.trans (map_zero d.t).symm)))
      (fun e => hy (d.inj (e.trans (map_zero d.t).symm)))
  exact ⟨σ,d.inj ((d.onTorsion _ _).symm.trans hσ)⟩

-- Full image criterion adapted from Ogp14SixEnergy.Part5Image.
namespace Kummer
variable {r : ℕ} {l : Nat.Primes} [Fact l.val.Prime] (L : Layer r l)

lemma dual_of_full (h : Function.Surjective (linearPart L)) : DualOrbit L := by
  apply dual_of_vectors
  intro x y hx hy
  let a := LinearEquiv.toSpanNonzeroSingleton (ZMod l.val) _ x hx
  let b := LinearEquiv.toSpanNonzeroSingleton (ZMod l.val) _ y hy
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  have he := hg (a 1)
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at he
  obtain ⟨σ,hσ⟩ := h g
  refine ⟨σ,?_⟩
  change linearPart L σ x = y
  rw [hσ]
  simpa only [a,b,LinearEquiv.toSpanNonzeroSingleton_apply,one_smul] using he.symm

end Kummer

theorem marked_of_full (hi : Free P)
    (h : ∃ M : ℕ, ∀ l : Nat.Primes, M ≤ l.val →
      letI : Fact l.val.Prime := ⟨l.property⟩
      Function.Surjective (Kummer.linearPart (D l).toLayer)) :
    ∃ N : ℕ, ∀ l : Nat.Primes, N ≤ l.val →
      letI : Fact l.val.Prime := ⟨l.property⟩
      let S := (lineTerm (D l).toLayer).space
      ∀ x y : S.X, ∃ σ : GQ, S.ρ σ x = y := by
  apply marked_of_dual P D hi
  obtain ⟨M,hM⟩ := h
  refine ⟨M,fun l hl => ?_⟩
  let : Fact l.val.Prime := ⟨l.property⟩
  exact Kummer.dual_of_full _ (hM l hl)

namespace Kummer
open Finset
variable {l : Nat.Primes} [Fact l.val.Prime]

/- A single vector orbit meets each nonzero covector's level set
in the same number of points. Counting those incidences forces the
orbit to exhaust the nonzero vectors. -/
set_option maxHeartbeats 1200000 in
lemma vectors_of_dual {r : ℕ} (L : Layer r l) (ho : DualOrbit L)
    (x y : V l.val) (hx : x ≠ 0) (hy : y ≠ 0) : ∃ σ : GQ, L.g σ x = y := by
  let : Fintype (Cov l.val) := Fintype.ofEquiv _ (classify l.val)
  let S := univ.filter fun z => ∃ σ : GQ, L.g σ x = z
  let T := univ.erase (0 : V l.val)
  have hsub : S ⊆ T := by
    intro z hz
    obtain ⟨σ,rfl⟩ := (mem_filter.mp hz).2
    exact mem_erase.mpr ⟨fun h => hx ((L.g σ).injective (h.trans (map_zero _).symm)),mem_univ _⟩
  have hp : 0 < S.card := card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,1,rfl⟩⟩
  have hsize : Fintype.card (Cov l.val) = T.card := by
    unfold T
    rw [Fintype.card_congr (classify l.val).symm, Fintype.card_prod,
      Fintype.card_option, ZMod.card, ZMod.card_units, Nat.mul_sub, Nat.mul_one, add_mul,
      one_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun,
      Fintype.card_fin,ZMod.card,pow_two]
    omega
  let F (f : Cov l.val) (z : V l.val) := if f.val z = 1 then (1:ℕ) else 0
  let f := marked (n := l.val) (none,1)
  have hrow (k : Cov l.val) : ∑ z ∈ S, F k z = ∑ z ∈ S, F f z := by
    obtain ⟨σ,hσ⟩ := ho f k
    apply sum_equiv (L.g σ).toEquiv
    · intro z
      simp only [S,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨τ,rfl⟩
        exact ⟨σ * τ,L.lin _ _ _⟩
      · rintro ⟨τ,hτ⟩
        exact ⟨σ⁻¹ * τ,(L.g σ).injective (by rw [← L.lin, mul_inv_cancel_left,hτ]; rfl)⟩
    · intro z _
      change F k z = F f (L.g σ z)
      simp only [F,hσ]
  have hcol (z : V l.val) (hz : z ∈ T) : ∑ k, F k z = ∑ k, F k x := by
    let a := LinearEquiv.toSpanNonzeroSingleton (ZMod l.val) _ z (mem_erase.mp hz).1
    let b := LinearEquiv.toSpanNonzeroSingleton (ZMod l.val) _ x hx
    obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
    have e := hg (a 1)
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at e
    have he : g z = x := by
      simpa only [a,b,LinearEquiv.toSpanNonzeroSingleton_apply,one_smul] using e.symm
    let j : Cov l.val → Cov l.val := fun k =>
      (turn (g.toAddEquiv,(0 : Fin r → V l.val)) (k,0)).1
    have hi : Function.Injective j := by
      intro k u hu
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro w
      have hw := congrArg (fun m : Cov l.val => m.val (g w)) hu
      change k.val (g.symm (g w)) = u.val (g.symm (g w)) at hw
      simpa only [LinearEquiv.symm_apply_apply] using hw
    apply Fintype.sum_equiv (Equiv.ofBijective j ⟨hi,Finite.surjective_of_injective hi⟩)
    intro k
    change F k z = if k.val (g.symm x) = 1 then 1 else 0
    rw [← he, LinearEquiv.symm_apply_apply]
  have hv : ∑ k, F k x = l.val := by
    apply Nat.eq_of_mul_eq_mul_left (hp.trans_le (card_le_card hsub))
    rw [show T.card * (∑ k, F k x) = ∑ z ∈ T, ∑ k, F k z by
      rw [sum_congr rfl hcol,sum_const,smul_eq_mul],sum_comm]
    have hT (k : Cov l.val) : ∑ z ∈ T, F k z = l.val := by
      have e := cov_fiber k
      change ∑ z, F k z = _ at e
      rwa [← add_sum_erase _ _ (mem_univ 0),show F k 0 = 0 by simp [F],zero_add] at e
    simp only [hT,sum_const,smul_eq_mul,card_univ,hsize]
  have hd : T.card ∣ S.card * l.val := by
    refine ⟨∑ z ∈ S, F f z,?_⟩
    calc
      _ = ∑ z ∈ S, ∑ k, F k z := by
        rw [sum_congr rfl (fun z hz => (hcol z (hsub hz)).trans hv),sum_const,smul_eq_mul]
      _ = _ := by rw [sum_comm,sum_congr rfl (fun k _ => hrow k),sum_const,
        smul_eq_mul,card_univ,hsize]
  have hc : T.card.Coprime l.val := by
    unfold T
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      Nat.coprime_comm,l.property.coprime_iff_not_dvd,Nat.dvd_sub_iff_right
      (one_le_pow₀ l.property.one_le) (dvd_pow_self _ (by decide : 2 ≠ 0))]
    exact l.property.not_dvd_one
  have heq := eq_of_subset_of_card_le hsub (Nat.le_of_dvd hp (hc.dvd_of_dvd_mul_right hd))
  exact (mem_filter.mp (show y ∈ S by rw [heq]; exact mem_erase.mpr ⟨hy,mem_univ _⟩)).2
end Kummer

omit [(Rational W).IsElliptic] in
theorem torsion_of_marked {l : Nat.Primes} [Fact l.val.Prime]
    (h : let S := (lineTerm (D l).toLayer).space
         ∀ x y : S.X, ∃ σ : GQ, S.ρ σ x = y) : torsionOrbit W l := by
  intro X Y hX hY hx hy
  let d := D l
  obtain ⟨x,rfl⟩ := (d.torsion _).mpr hX
  obtain ⟨y,rfl⟩ := (d.torsion _).mpr hY
  obtain ⟨σ,hσ⟩ := Kummer.vectors_of_dual _ (Kummer.dual_of_marks d.toLayer h) x y
    (fun e => hx (by rw [e,map_zero])) (fun e => hy (by rw [e,map_zero]))
  exact ⟨σ,(d.onTorsion _ _).trans (congrArg d.t hσ)⟩

theorem marked_iff_torsion (hi : Free P) :
    (∃ N : ℕ, ∀ l : Nat.Primes, N ≤ l.val →
      letI : Fact l.val.Prime := ⟨l.property⟩
      let S := (lineTerm (D l).toLayer).space
      ∀ x y : S.X, ∃ σ : GQ, S.ρ σ x = y) ↔
    ∃ M : ℕ, ∀ l : Nat.Primes, M ≤ l.val → torsionOrbit W l := by
  refine ⟨?_,marked_of_torsion P D hi⟩
  rintro ⟨N,hN⟩
  refine ⟨N,fun l hl => ?_⟩
  let : Fact l.val.Prime := ⟨l.property⟩
  exact torsion_of_marked P D (hN l hl)

end SixFields
