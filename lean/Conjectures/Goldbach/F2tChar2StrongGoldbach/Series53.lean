import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series46
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series48
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series49

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneRetained. See entry for licenses and changes.
section Part64AxisOneRetained
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63 Part36b1b GoldbachF2tExp2CorrAux.Part29b
open scoped Classical
noncomputable section
noncomputable local instance localFinite53x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite53x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s Q h Δ g : K[X]} {J t w m δ r k l d b n z : ℕ} {Γ : Type*}

set_option maxHeartbeats 4000000 in
abbrev AxisOneLabel (Δ : K[X]) (r : ℕ) := RayLabel Δ r (degreeLT K r)

set_option maxHeartbeats 4000000 in
theorem axisOne_joint_inverse {u A : ℕ}
    (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (f : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (f Δ),
       AxisOneBandGeometry s Q h Δ.val a r k m l t Γ ((S Δ).filter fun i => f Δ i = a))
    (H : HayesSqrtRoots K)
    (hJ : 0 < J) (hn : 4*J ≤ n)
    (ht : J*J + J ≤ t) (hmJ : 9*t ≤ 2*(J*m)) (hrJ : 3*t ≤ J*r)
    (hr : 0 < r) (hd : d+r ≤ t)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hm : 2*m + d + l + r = n+1)
    (hsmall : 2*b ≤ z) (hmLower : z ≤ m) (hgap : 3*d + z ≤ l+n+r+1)
    (hu : n ≤ qK K ^ u) (htu : 2*(J*(u+1)) ≤ t) (hz : u*(6*J+5+A) ≤ z/2) :
    (∑ Δ, ∑ i ∈ S Δ, ‖axisOneJointError S f data (witnessDegree J t) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J t) (s^2 * Q))^2) ≤ 1 / (n:ℝ)^A := by
  obtain ⟨_,_,hsum,hdeg⟩ := longAxis_witnessDegrees_of_budget hJ ht hmJ hrJ
  have hρ (i : Fin J) := (hdeg i).2.1
  have hq : 2 ≤ qK K := by exact_mod_cast (qK_cast_ge_two (K := K))
  have hsize (i : Fin J) : 4 * (s^2*Q).natDegree ≤ qK K ^ witnessDegree J t i := by
    have hmin : u+2 ≤ witnessDegree J t i := by
      have hlt := htu.trans_lt (hρ i)
      exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hlt))
    have h4 : 4 ≤ qK K ^ 2 := (show 4 = (2:ℕ)^2 by decide).le.trans
      (Nat.pow_le_pow_left hq _)
    have hD' : (s^2*Q).natDegree ≤ n := by
      rw [natDegree_mul (pow_ne_zero _ (mul_ne_zero_iff.mp hs).1) (mul_ne_zero_iff.mp hs).2,
        natDegree_pow, hb]
      omega
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < qK K) hmin)
    rw [pow_add, Nat.mul_comm (qK K ^ u)]
    exact Nat.mul_le_mul h4 (hD'.trans hu)
  have hne := mul_ne_zero (pow_ne_zero 2 (mul_ne_zero_iff.mp hs).1) (mul_ne_zero_iff.mp hs).2
  have hp := compact_axis_density_lower (n := n) hne (by omega) (witnessDegree J t)
    (fun i => ⟨(hdeg i).1, by have := (hdeg i).2.2.2.1; omega, hsize i⟩)
  have hpos := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hI : 0 < Iq K r := Nat.pos_of_ne_zero (fun he => by
    have hh' := Iq_lower_bound (K := K) hr
    rw [he, Nat.mul_zero, Nat.mul_zero] at hh'
    exact (pow_pos (by omega : 0 < qK K) r).not_ge hh')
  have hbr : b+r ≤ n := by
    have hmp : 0 < m := by
      by_contra! hm'
      rw [show m = 0 by omega, Nat.mul_zero] at hmJ
      omega
    omega
  exact (axisOne_joint_saving S f data H (witnessDegree J t) hsum
    (fun i => ⟨(hdeg i).1,hρ i⟩) hr hd hs hsq hh hb hD hI hpos (n:=n+2) (by omega) hsmall hmLower (by omega)).trans
    (compact_axis_inverse_budget (by omega) hr hbr hn hp hu hz)

set_option maxHeartbeats 4000000 in
def axisOneGcd (s Q h : K[X]) (row : AxisOneRows K r k m)
    (Δ : degreeLT K r) (i : AxisOneLabel Δ.val r) : K[X] :=
  monicGcdK
    (longConductor i.1.val.1 s Q (axisOneRebasedOffset s Q h i.2.1 (2*k-r))
      (row Δ i.1 (i.2.2,0)).val)
    (s*Q*Δ.val*C (s*Q*Δ.val).leadingCoeff⁻¹)

structure AxisOneRetainedConditions (s Q h : K[X]) (row : AxisOneRows K r k m)
    (Δ : degreeLT K r) (i : AxisOneLabel Δ.val r) : Prop where
  nonzero : Δ.val ≠ 0
  prime : Irreducible i.1.val.2
  distinct : i.1.val.1 ≠ i.1.val.2
  good₁ : ¬ i.1.val.1 ∣ s^2*Q*h
  good₂ : ¬ i.1.val.2 ∣ s^2*Q*h
  cop₁ : IsCoprime i.1.val.1 i.2.1
  cop₂ : IsCoprime i.1.val.2 i.2.1
  lift : IsCoprime (s^2*Q) i.2.1
  target : IsCoprime (s^2*Q*i.2.1) h
  small : 4 * (axisOneGcd s Q h row Δ i).natDegree ≤ m

set_option maxHeartbeats 4000000 in
def axisOneRetained (s Q h : K[X]) (l : ℕ) (row : AxisOneRows K r k m)
    (Δ : degreeLT K r) : Finset (AxisOneLabel Δ.val r) :=
  letI := compactRayAxisFintype Δ.val r
  ((univ : Finset (RayAxis Δ.val r)) ×ˢ
    ((univ : Finset (MonicDegK K l)).image Subtype.val ×ˢ
      (univ : Finset (degreeLT K r)))).filter (AxisOneRetainedConditions s Q h row Δ)

set_option maxHeartbeats 4000000 in
theorem axisOneRetained_mem {row : AxisOneRows K r k m}
    {Δ : degreeLT K r} {i : AxisOneLabel Δ.val r} :
    i ∈ axisOneRetained s Q h l row Δ ↔
      IsMonicOfDegree i.2.1 l ∧ AxisOneRetainedConditions s Q h row Δ i := by
  unfold axisOneRetained
  rw [mem_filter, mem_product, mem_product]
  simp only [mem_univ, true_and, and_true]
  apply and_congr_left
  intro _
  constructor
  · intro hi
    obtain ⟨M,_,hv⟩ := mem_image.mp hi
    rw [← hv]
    exact ⟨M.property.2,M.property.1⟩
  · intro hi
    exact mem_image.mpr ⟨⟨i.2.1,hi.monic,hi.natDegree_eq⟩,mem_univ _,rfl⟩

set_option maxHeartbeats 4000000 in
def axisOnePhysicalError (s Q h : K[X]) (row : AxisOneRows K r k m)
    (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : AxisOneLabel Δ.val r) : ℂ :=
  let g := axisOneGcd s Q h row Δ i
  let R := (s*Q*Δ.val*C (s*Q*Δ.val).leadingCoeff⁻¹) /ₘ g
  let w := s.natDegree + Q.natDegree + k - g.natDegree - ∑ j, ρ j
  (∑ z : degreeLT K m, axisDivisorCount ρ (s * Q * Δ.val)
    (longConductor i.1.val.1 s Q (axisOneRebasedOffset s Q h i.2.1 (2*k-r))
      (row Δ i.1 (i.2.2,z)).val)) / (qK K : ℂ)^m -
      compactAxisPrincipal ρ (s * Q * Δ.val) R (r-Δ.val.natDegree) m w

set_option maxHeartbeats 4000000 in
theorem axisOne_retained_geometry {a : ℕ}
    (row : AxisOneRows K r k m)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hrm : r+2*m = a) (hk : r+a = 2*k)
    (ht : t + m/4 ≤ s.natDegree + Q.natDegree + k)
    (Δ : degreeLT K r) (g : K[X])
    (hg : g ∈ (axisOneRetained s Q h l row Δ).image (axisOneGcd s Q h row Δ)) :
    let S := (axisOneRetained s Q h l row Δ).filter fun i => axisOneGcd s Q h row Δ i = g
    ∃ G : AxisOneBandGeometry s Q h Δ.val g r k m l t (degreeLT K r) S,
      ∀ ρ : Fin J → ℕ, (∑ j, ρ j) = t → ∀ i ∈ S,
        G.error ρ i = axisOnePhysicalError s Q h row ρ Δ i := by
  intro S
  obtain ⟨i₀,hi₀,he⟩ := mem_image.mp hg
  have h₀ := (axisOneRetained_mem.mp hi₀).2
  have hΔ := h₀.nonzero
  have hgsmall := h₀.small
  rw [he] at hgsmall
  have spec (i) (hi : i ∈ S) := axisOneRetained_mem.mp (mem_filter.mp hi).1
  have hrowlen : 2*k-r=a := by omega
  have stats (i) (hi : i ∈ S) :=
    axisOne_rebased_lift hs hQ (spec i hi).1 (spec i hi).2.lift hh
  have hex := axisOne_geometry_of_rows (h := h) (t := t) (l := l) (g := g) (u:=a) S
    ⟨i₀,mem_filter.mpr ⟨hi₀,he⟩⟩ (row Δ) (hrow Δ hΔ)
    (fun M => (compactAxisLift (s^2*Q) h M).1+M*X^(a+1)) (fun M => axisOneRebasedOffset s Q h M a)
    hs hQ hΔ (natDegree_lt_of_mem_degreeLTK Δ.property hΔ) hk hrm (by omega)
    (fun i hi => (spec i hi).1) (fun i hi => (spec i hi).2.cop₁)
    (fun i hi => (spec i hi).2.good₁) (fun i hi => (spec i hi).2.target)
    (fun i hi => (stats i hi).1)
    (fun i hi => (stats i hi).2)
    (fun i hi => by
      have hf := (mem_filter.mp hi).2
      simpa only [axisOneGcd,hrowlen] using hf)
  obtain ⟨G,hR,he',hmod,hδ,hw⟩ := hex
  refine ⟨G,?_⟩
  intro ρ hsum i hi
  unfold AxisOneBandGeometry.error axisOnePhysicalError
  simp only [hR,he',hmod,hδ,hw,(mem_filter.mp hi).2,hsum,hrowlen]

set_option maxHeartbeats 4000000 in
theorem axisOne_retained_inverse {a u A : ℕ}
    (H : HayesSqrtRoots K)
    (hJ : 0 < J) (hn : 4*J ≤ n)
    (ht : J*J + J ≤ t) (hmJ : 9*t ≤ 2*(J*m)) (hrJ : 3*t ≤ J*r)
    (hr : 0 < r) (hd : d+r ≤ t)
    (hs : s.Monic) (hQ : Q.Monic) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hhdeg : IsMonicOfDegree h (n+2)) (hb : s.natDegree = b)
    (hD : Q.natDegree + 2*b = d)
    (ha : d+l+a = n+1) (hrm : r+2*m = a) (hk : r+a = 2*k)
    (hfit : t + m/4 + b ≤ d+k)
    (hsmall : 2*b ≤ z) (hmLower : z ≤ m) (hgap : 3*d + z ≤ l+n+r+1)
    (hu : n ≤ qK K ^ u) (htu : 2*(J*(u+1)) ≤ t) (hz : u*(6*J+5+A) ≤ z/2) :
    ∃ row : AxisOneRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K a),
          ∀ b i x y, axisD b.val.1 ((E b (i,x,y)).val+X^(a+1)) = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ axisOneRetained s Q h l row Δ,
        ‖axisOnePhysicalError s Q h row (witnessDegree J t) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J t) (s^2 * Q))^2) ≤ 1 / (n:ℝ)^A := by
  obtain ⟨row,hrow⟩ := axisOne_rows_exist (K := K) hrm hk
  refine ⟨row,hrow,?_⟩
  have hdeg' : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1) := by
    rwa [show 2*s.natDegree+Q.natDegree+l+a+1=n+2 by omega]
  have geom := axisOne_retained_geometry (J := J) (t := t) row
    (fun Δ hΔ => (hrow Δ hΔ).1) hs hQ hdeg' hrm hk (by omega)
  choose data hdata using geom
  have hsum := (longAxis_witnessDegrees_of_budget hJ ht hmJ hrJ).2.2.1
  refine (le_of_eq ?_).trans (axisOne_joint_inverse
    (axisOneRetained s Q h l row) (axisOneGcd s Q h row) data H hJ hn ht hmJ hrJ
    hr hd (hs.mul hQ).ne_zero hsq hh hb hD (by omega) hsmall hmLower hgap hu htu hz)
  apply congrArg (fun x : ℝ => x /
    ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l *
      (compactWitnessDensity (witnessDegree J t) (s^2 * Q))^2))
  refine sum_congr rfl fun Δ _ => sum_congr rfl fun i hi => ?_
  have hg := mem_image_of_mem (axisOneGcd s Q h row Δ) hi
  have href : i ∈ (axisOneRetained s Q h l row Δ).filter
      (fun j => axisOneGcd s Q h row Δ j = axisOneGcd s Q h row Δ i) :=
    mem_filter.mpr ⟨hi,rfl⟩
  rw [axisOneJointError_on _ _ data _ Δ _ hg i href,
    hdata Δ _ hg _ hsum i href]

set_option maxHeartbeats 4000000 in
theorem compact_retained_card (s Q h : K[X]) (l : ℕ) (row : AxisOneRows K r k m) :
    (∑ Δ, (axisOneRetained s Q h l row Δ).card) ≤
      (Iq K r)^2 * qK K^r * qK K^l := by
  let P := monicIrredFinsetK K r
  let V := (univ : Finset (MonicDegK K l)).image Subtype.val
  let S := (univ : Finset (degreeLT K r)).sigma (axisOneRetained s Q h l row)
  let T := (P ×ˢ P) ×ˢ (V ×ˢ (univ : Finset (degreeLT K r)))
  let f : (Σ Δ : degreeLT K r, AxisOneLabel Δ.val r) →
      (K[X] × K[X]) × K[X] × degreeLT K r := fun p => (p.2.1.val,p.2.2)
  have hinj : Function.Injective f := by
    rintro ⟨Δ,i⟩ ⟨Δ',i'⟩ he
    have hx : i.1.val = i'.1.val := (Prod.mk.inj he).1
    have hd : Δ = Δ' := by
      apply Subtype.ext
      rw [← i.1.property.2.2.2, ← i'.1.property.2.2.2, hx]
    subst Δ'
    exact congrArg (Sigma.mk Δ) (Prod.ext (Subtype.ext hx) (Prod.mk.inj he).2)
  have hmap : Set.MapsTo f S T := by
    rintro ⟨Δ,i⟩ hi
    have hmem : i ∈ axisOneRetained s Q h l row Δ := (mem_sigma.mp hi).2
    obtain ⟨hM,hi'⟩ := axisOneRetained_mem.mp hmem
    obtain ⟨hπ,hπ',hτ,_⟩ := i.1.property
    exact mem_product.mpr ⟨mem_product.mpr
      ⟨mem_monicIrredFinsetK.mpr ⟨hπ.monic,hπ.natDegree_eq,hπ'⟩,
        mem_monicIrredFinsetK.mpr ⟨hτ.monic,hτ.natDegree_eq,hi'.prime⟩⟩,
      mem_product.mpr ⟨mem_image.mpr ⟨⟨i.2.1,hM.monic,hM.natDegree_eq⟩,mem_univ _,rfl⟩,
        mem_univ _⟩⟩
  have hcard : S.card = ∑ Δ, (axisOneRetained s Q h l row Δ).card := by
    unfold S
    rw [card_sigma]
  rw [← hcard]
  refine (card_le_card_of_injOn f hmap hinj.injOn).trans_eq ?_
  unfold T V
  rw [card_product,card_product,card_product,card_image_of_injective _ Subtype.val_injective,
    card_univ,card_univ,card_monicDegK,card_degreeLTK]
  change Iq K r * Iq K r * (qK K ^ l * qK K ^ r) = _
  ring

end
end SuperPolyChar2.Part64

end Part64AxisOneRetained

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneCentered. See entry for licenses and changes.
section Part64AxisOneCentered
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63 Part36b1b GoldbachF2tExp2CorrAux.Part29b
open scoped Classical
noncomputable section
noncomputable local instance localFinite53x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite53x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r k m l a v B t w n d b z : ℕ} {s Q h M : K[X]} {ρ : Fin J → ℕ}

set_option maxHeartbeats 4000000 in
def axisOneCompactCenteredError (s Q h : K[X]) (row : AxisOneRows K r k m)
    (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : AxisOneLabel Δ.val r) : ℂ :=
  (∑ z : degreeLT K m, axisDivisorCount ρ (s * Q * Δ.val)
    (longConductor i.1.val.1 s Q (axisOneRebasedOffset s Q h i.2.1 (2*k-r))
      (row Δ i.1 (i.2.2,z)).val)) / (qK K : ℂ)^m - compactWitnessDensity ρ (s*Q*Δ.val)

set_option maxHeartbeats 4000000 in
theorem axisOneCentering {C₀ : ℝ} {row : AxisOneRows K r k m}
    {Δ : degreeLT K r} {i : AxisOneLabel Δ.val r}
    (hi : i ∈ axisOneRetained s Q h l row Δ)
    (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t)
    (hs : s.Monic) (hQ : Q.Monic) (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hkr : k = r+m) (hlarge : d+r ≤ n)
    (hfit : t+m/4+b ≤ d+k)
    (hw : ∀ c : ℕ, 4*c ≤ m → z ≤ 8*(d+k-b-c-t))
    (hτ : ∀ (R : K[X]) (w : ℕ), R.Monic → R.natDegree ≤ n → z ≤ 8*w →
      ((monicDivisorsK R).card : ℝ)^2 / (qK K : ℝ)^w ≤ C₀^2 / (qK K : ℝ)^(z/16)) :
    ‖axisOneCompactCenteredError s Q h row ρ Δ i - axisOnePhysicalError s Q h row ρ Δ i‖ ≤
      compactWitnessDensity ρ (s^2*Q) * (C₀^2 / (qK K:ℝ)^(z/16)) := by
  let g := axisOneGcd s Q h row Δ i
  let H := s*Q*Δ.val*C (s*Q*Δ.val).leadingCoeff⁻¹
  let R := H /ₘ g
  let w := s.natDegree+Q.natDegree+k-g.natDegree-t
  have hΔ := (axisOneRetained_mem.mp hi).2.nonzero
  have hsml : 4*g.natDegree ≤ m := (axisOneRetained_mem.mp hi).2.small
  have hd := natDegree_lt_of_mem_degreeLTK Δ.property hΔ
  have hH' : s*Q*Δ.val ≠ 0 := mul_ne_zero (hs.mul hQ).ne_zero hΔ
  have hH : H.Monic := monic_mul_leadingCoeff_inv hH'
  have hg : g.Monic := monicGcdK_monic _ _
  have hmul : g*R = H := by
    have hg' : g ∣ H := monicGcdK_dvd_right (Or.inr hH.ne_zero)
    obtain ⟨U,hU⟩ := hg'
    unfold R
    rw [hU, mul_divByMonic_cancel_left U hg]
  have hR := Monic.of_mul_monic_left hg (show (g*R).Monic by rwa [hmul])
  have hsum : g.natDegree+R.natDegree = s.natDegree+Q.natDegree+Δ.val.natDegree := by
    have hC : C (s*Q*Δ.val).leadingCoeff⁻¹ ≠ 0 := (mul_ne_zero_iff.mp hH.ne_zero).2
    rw [← hg.natDegree_mul hR,hmul]
    unfold H
    rw [natDegree_mul hH' hC,natDegree_C,Nat.add_zero,natDegree_mul (hs.mul hQ).ne_zero hΔ,
      hs.natDegree_mul hQ]
  have hlen : t+w = R.natDegree + m + (r-Δ.val.natDegree) := by unfold w; omega
  have hwd : z ≤ 8*w := by
    have := hw g.natDegree hsml
    unfold w
    omega
  unfold axisOneCompactCenteredError axisOnePhysicalError
  dsimp only
  rw [ht,sub_sub_sub_cancel_left]
  apply (compact_axis_principal_tau hR hlen ρ ht (s*Q*Δ.val)).trans
  rw [mul_div_assoc]
  exact mul_le_mul (compact_axis_pruned_density ρ s Q Δ.val) (hτ R w hR (by omega) hwd)
    (by positivity) (by unfold compactWitnessDensity; positivity)

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem axisOneLogDecay {C₀ : ℝ} {u A : ℕ}
    (hn : 0 < n) (hu : n ≤ qK K ^ u) (hlog : u*A ≤ z/16) :
    2*(1 / (n:ℝ)^A) + 2*(C₀^2 / (qK K:ℝ)^(z/16))^2 ≤
      (2 + 2*C₀^4) / (n:ℝ)^A := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq : 1 ≤ (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hpow : (n:ℝ)^A ≤ ((qK K:ℝ)^(z/16))^2 := by
    refine (pow_le_pow_left₀ hpos.le (by exact_mod_cast hu : (n:ℝ) ≤ (qK K:ℝ)^u) A).trans ?_
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hq (by omega)
  rw [add_div, mul_div_assoc, div_pow, ← pow_mul,show 2*2 = (4:ℕ) by decide]
  have hcc := div_le_div_of_nonneg_left (show 0 ≤ C₀^4 by positivity) (pow_pos hpos A) hpow
  rw [← mul_div_assoc, mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hcc zero_le_two) _

set_option maxHeartbeats 4000000 in
theorem axisOneCenteredInverse (H : HayesSqrtRoots K) (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {n d l z u v A : ℕ}, l ≤ d → 4*z+4+2*d ≤ n →
      16+J*J+J ≤ z → 9*n ≤ J*z → n ≤ qK K^u →
      u*(6*J+5+A) ≤ z/2 → u*A ≤ z/16 → 16*v ≤ z →
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k = r+m ∧ d+l+(n+1-d-l) = n+1 ∧
      r+2*m = n+1-d-l ∧ r+(n+1-d-l) = 2*k ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h →
      IsMonicOfDegree h (n+2) → Q.natDegree+2*s.natDegree = d → 2*s.natDegree ≤ z →
    ∃ row : AxisOneRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K (n+1-d-l)),
          ∀ b i x y, axisD b.val.1 ((E b (i,x,y)).val+X^(n+1-d-l+1)) = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ axisOneRetained s Q h l row Δ,
        ‖axisOneCompactCenteredError s Q h row (witnessDegree J (d+r+v)) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J (d+r+v)) (s^2 * Q))^2) ≤ C₁ / (n:ℝ)^A := by
  obtain ⟨C₀,hC₀,hτ⟩ := compact_axis_tau_decay K hJ
  refine ⟨2+2*C₀^4,by positivity,?_⟩
  intro n d l z u v A hl hroom hbig hJn hu hlog hlogA hv
  obtain ⟨r,k₀,m,hr,hm,hgap,ha,hrm,hk₀,hn,ht,hmJ,hrJ,htu,hfit₀,hw₀⟩ :=
    compact_axis_choose_lengths hl hroom hJ hbig hJn hlog hv
  let k := k₀+1
  have hkr : k = r+m := by unfold k; omega
  have ha' : d+l+(n+1-d-l)=n+1 := by omega
  have hrm' : r+2*m=n+1-d-l := by omega
  have hk : r+(n+1-d-l)=2*k := by omega
  have hfit (b : ℕ) (hb : 2*b≤ z) : d+r+v+m/4+b≤ d+k := by
    have hf := hfit₀ b hb
    unfold k
    omega
  have hw (b c : ℕ) (hb : 2*b≤ z) (hc : 4*c≤ m) : m≤8*(d+k-b-c-(d+r+v)) :=
    (hw₀ b c hb hc).trans (Nat.mul_le_mul_left 8 (by unfold k; omega))
  refine ⟨r,k,m,hr,hm,hkr,ha',hrm',hk,?_⟩
  intro s Q h hs hQ hsq hh hhdeg hD hsmall
  obtain ⟨row,hrow,hmain⟩ := axisOne_retained_inverse H hJ hn ht hmJ hrJ
    (by omega) (by omega) hs hQ hsq hh hhdeg rfl hD ha' hrm' hk (hfit _ hsmall)
    hsmall hm hgap hu htu hlog
  refine ⟨row,hrow,?_⟩
  let ρ := witnessDegree J (d+r+v)
  have hsum : (∑ j, ρ j) = d+r+v := (longAxis_witnessDegrees_of_budget hJ ht hmJ hrJ).2.2.1
  have hc : (∑ Δ, ((axisOneRetained s Q h l row Δ).card : ℝ)) ≤
      (Iq K r:ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l := by
    exact_mod_cast compact_retained_card s Q h l row
  have he := compact_axis_adjust (axisOneRetained s Q h l row)
    (axisOneCompactCenteredError s Q h row ρ) (axisOnePhysicalError s Q h row ρ) hc
    (p := compactWitnessDensity ρ (s^2*Q)) (E := C₀^2 / (qK K:ℝ)^(z/16))
    (fun _ _ hi => axisOneCentering hi ρ hsum hs hQ rfl hD hkr (by omega)
      (hfit _ hsmall) (fun c hc => hm.trans (hw _ _ hsmall hc))
      (fun R w hR hRn => hτ R n z w hR hRn hJn))
  exact he.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hmain (by positivity)) _).trans
    (axisOneLogDecay (C₀ := C₀) (by omega) hu hlogA))

set_option maxHeartbeats 4000000 in
theorem axisOneCenteredUniform (H : HayesSqrtRoots K) (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ d l v : ℕ, l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k = r+m ∧ d+l+(n+1-d-l) = n+1 ∧
      r+2*m = n+1-d-l ∧ r+(n+1-d-l) = 2*k ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h →
      IsMonicOfDegree h (n+2) → Q.natDegree+2*s.natDegree = d → 2*s.natDegree ≤ z →
    ∃ row : AxisOneRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K (n+1-d-l)),
          ∀ b i x y, axisD b.val.1 ((E b (i,x,y)).val+X^(n+1-d-l+1)) = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ axisOneRetained s Q h l row Δ,
        ‖axisOneCompactCenteredError s Q h row (witnessDegree J (d+r+v)) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J (d+r+v)) (s^2 * Q))^2) ≤ C₁ / (n:ℝ)^A := by
  obtain ⟨C₁,hC,h⟩ := axisOneCenteredInverse H hJ
  refine ⟨C₁,hC,fun A => ⟨(J*(16+J*J+J) + J*(16*(6*J+5+A)) + 6)^2,?_⟩⟩
  intro n hn d l v hl hd hv
  obtain ⟨hroom,hbig,hJn,hu,hlog,hlogA,hv'⟩ :=
    compact_axis_schedule (show 2 ≤ qK K from Fintype.one_lt_card) hJ hn hd hv
  exact h hl hroom hbig hJn hu hlog hlogA hv'

set_option maxHeartbeats 4000000 in
theorem axisOneGcdBadLabels (row : AxisOneRows K r k m)
    {Δ : degreeLT K r} (b : RayAxis Δ.val r)
    (hrow : ∀ i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hΔ : Δ.val ≠ 0) (hb : 8*s.natDegree ≤ m)
    (hk : m/8 ≤ k) (hM : M.Monic) (hc : IsCoprime (s^2*Q) M)
    (hsq : Squarefree Q) (hπ : IsCoprime Q b.val.1) (hh : IsCoprime Q h) :
    ((univ : Finset (degreeLT K r)).filter fun i =>
      m < 4*(axisOneGcd s Q h row Δ (b,M,i)).natDegree).card * qK K^(m/8) ≤
      (monicDivisorsK (s*Δ.val)).card * qK K^r := by
  have he₀ : M*(compactAxisLift (s^2*Q) h M).2 = s^2*Q*(compactAxisLift (s^2*Q) h M).1+h := by
    simpa only [mul_zero,add_zero,zero_add] using (compact_axis_lift_gate hM hc h 0).1.symm
  have he : M*(axisOneRebasedOffset s Q h M (2*k-r)) =
      s^2*Q*((compactAxisLift (s^2*Q) h M).1+M*X^(2*k-r+1))+h := by
    unfold axisOneRebasedOffset
    linear_combination he₀
  have hunit : IsCoprime (Part32a.axisD (b.val.1*Q) (axisOneRebasedOffset s Q h M (2*k-r))) Q := by
    simpa only [longConductor,mul_zero,zero_add] using
      (longConductor_coprime 0 he hsq hπ hh).symm
  have ht := compact_axis_gcd_bad_rows (row Δ b) hrow hs hQ hΔ hunit hb hk
  rw [card_degreeLTK] at ht
  exact ht

set_option maxHeartbeats 4000000 in
def axisOneCompactAllLabels (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r) :
    Finset (AxisOneLabel Δ.val r) :=
  ((compactTriples s Q h l Δ) ×ˢ (univ : Finset (degreeLT K r))).map
    (Equiv.prodAssoc _ _ _).toEmbedding

set_option maxHeartbeats 4000000 in
theorem axisOneCompactAllLabelsMem {Δ : degreeLT K r} {i : AxisOneLabel Δ.val r} :
    i ∈ axisOneCompactAllLabels s Q h l Δ ↔ (i.1,i.2.1) ∈ compactTriples s Q h l Δ := by
  rw [axisOneCompactAllLabels,mem_map]
  constructor
  · rintro ⟨⟨j,b⟩,hj,rfl⟩
    exact (mem_product.mp hj).1
  · intro hi
    exact ⟨((i.1,i.2.1),i.2.2),mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩

set_option maxHeartbeats 4000000 in
theorem axisOneRetainedIffSmall {Δ : degreeLT K r} {row : AxisOneRows K r k m}
    {i : AxisOneLabel Δ.val r} :
    i ∈ axisOneRetained s Q h l row Δ ↔ i ∈ axisOneCompactAllLabels s Q h l Δ ∧
      4 * (axisOneGcd s Q h row Δ i).natDegree ≤ m := by
  rw [axisOneRetained_mem,axisOneCompactAllLabelsMem,compactTriples_mem]
  constructor
  · rintro ⟨hm,hi⟩
    exact ⟨⟨hm,hi.nonzero,hi.prime,hi.distinct,hi.good₁,hi.good₂,hi.cop₁,hi.cop₂,hi.lift,
      hi.target⟩,hi.small⟩
  · rintro ⟨hi,hg⟩
    exact ⟨hi.monic,⟨hi.nonzero,hi.prime,hi.distinct,hi.good₁,hi.good₂,hi.cop₁,hi.cop₂,
      hi.lift,hi.target,hg⟩⟩

set_option maxHeartbeats 4000000 in
theorem axisOneSumAllLabels (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r)
    (f : AxisOneLabel Δ.val r → ℝ) :
    (∑ i ∈ axisOneCompactAllLabels s Q h l Δ, f i) =
      ∑ b ∈ compactTriples s Q h l Δ, ∑ j : degreeLT K r, f (b.1,b.2,j) := by
  rw [axisOneCompactAllLabels,sum_map,sum_product]
  rfl

set_option maxHeartbeats 4000000 in
def axisOneCompactRawRow (ρ : Fin J → ℕ) (D s Q c : K[X])
    (row : degreeLT K r × degreeLT K m ≃ MonicDegK K k)
    (i : degreeLT K r) : ℂ :=
  (∑ z : degreeLT K m, axisDivisorCount ρ D (s*Q*(row (i,z)).val+c)) /
    (qK K : ℂ)^m - compactWitnessDensity ρ D

set_option maxHeartbeats 4000000 in
private theorem axisOneSq (x y : ℂ) :
    ‖x-y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans
    (by nlinarith [sq_nonneg (‖x‖-‖y‖)])

set_option maxHeartbeats 4000000 in
def compactRestoreBudget (q J B r v : ℕ) : ℝ :=
  2 * ((B:ℝ)^(2*J) * r / (q:ℝ)^v) + 2 * ((J:ℝ) * r / (q:ℝ)^v)^2

set_option maxHeartbeats 4000000 in
theorem axisOneDeltaRow {Δ c : K[X]} {L : ℕ}
    (row : degreeLT K r × degreeLT K m ≃ MonicDegK K k)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hΔ : Δ ≠ 0) (hd : Δ.natDegree ≤ r) (hk : k = r + m)
    (hU : ∀ U : MonicDegK K k, IsMonicOfDegree (s*Q*U.val+c) L)
    (hB : ∀ i, L/ρ i ≤ B) :
    (∑ i, ‖axisOneCompactRawRow ρ (s^2*Q) s Q c row i - axisOneCompactRawRow ρ (s*Q*Δ) s Q c row i‖^2)
      ≤ (qK K:ℝ)^r * compactRestoreBudget (qK K) J B r v := by
  let f (U : MonicDegK K k) := axisDivisorCount ρ (s^2*Q) (s*Q*U.val+c) -
    axisDivisorCount ρ (s*Q*Δ) (s*Q*U.val+c)
  let X (i : degreeLT K r) :=
    (∑ z : degreeLT K m, f (row (i,z))) / (qK K : ℂ)^m
  let p : ℂ := (compactWitnessDensity ρ (s^2*Q) : ℂ) - compactWitnessDensity ρ (s*Q*Δ)
  have hq := qK_cast_pos (K:=K)
  have hdp : (Δ.natDegree : ℝ) ≤ r := by exact_mod_cast hd
  have hp : ‖p‖ ≤ (J:ℝ)*r/(qK K:ℝ)^v := by
    unfold p
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    refine (compact_axis_delta_density s Q
      (fun i => ⟨(hρ i).1,(hρ i).2.1⟩) hΔ).trans ?_
    gcongr
  have hX : (∑ i, ‖X i‖^2) ≤
      (qK K : ℝ)^r * ((B:ℝ)^(2*J) * r / (qK K:ℝ)^v) := by
    refine (compact_axis_row_jensen row f).trans
      ((div_le_div_of_nonneg_right (compact_axis_delta_second_restricted hρ hΔ hU hB)
          (by positivity)).trans ?_)
    rw [hk,pow_add,div_div,div_le_iff₀ (by positivity)]
    calc
      _ ≤ (qK K:ℝ)^r*(qK K:ℝ)^m*(B:ℝ)^(2*J)*r := by gcongr
      _ = _ := by field_simp
  have hpt (i) :
      ‖axisOneCompactRawRow ρ (s^2*Q) s Q c row i - axisOneCompactRawRow ρ (s*Q*Δ) s Q c row i‖^2 ≤
        2*‖X i‖^2 + 2*((J:ℝ)*r/(qK K:ℝ)^v)^2 := by
    have he : axisOneCompactRawRow ρ (s^2*Q) s Q c row i - axisOneCompactRawRow ρ (s*Q*Δ) s Q c row i =
        X i - p := by
      unfold X p f axisOneCompactRawRow
      rw [sum_sub_distrib,sub_div]
      ring
    rw [he]
    exact (axisOneSq _ _).trans (by gcongr)
  refine (sum_le_sum (fun i _ => hpt i)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow]
  unfold compactRestoreBudget
  linarith

set_option maxHeartbeats 4000000 in
theorem axisOneAllLabelsBound
    (f : ∀ Δ : degreeLT K r, AxisOneLabel Δ.val r → ℝ)
    {E : ℝ} (hE : 0 ≤ E)
    (hrow : ∀ Δ, ∀ b ∈ compactTriples s Q h l Δ,
      (∑ i : degreeLT K r, f Δ (b.1,b.2,i)) ≤ (qK K:ℝ)^r*E) :
    (∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ, f Δ i) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^r * (qK K:ℝ)^l * E := by
  have hc : (∑ Δ : degreeLT K r, ((compactTriples s Q h l Δ).card : ℝ)) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^l := by exact_mod_cast compact_triples_card s Q h l r
  calc
    _ ≤ ∑ Δ : degreeLT K r, ∑ _b ∈ compactTriples s Q h l Δ, (qK K:ℝ)^r * E := by
      refine sum_le_sum (fun Δ _ => ?_)
      rw [axisOneSumAllLabels]
      exact sum_le_sum (hrow Δ)
    _ = (∑ Δ : degreeLT K r, ((compactTriples s Q h l Δ).card : ℝ)) *
        ((qK K:ℝ)^r*E) := by simp only [sum_const,nsmul_eq_mul,sum_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 4000000 in
def axisOneCompactOriginalError (s Q h : K[X]) (row : AxisOneRows K r k m)
    (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : AxisOneLabel Δ.val r) : ℂ :=
  axisOneCompactRawRow ρ (s^2*Q) s Q
    (Part32a.axisD (i.1.val.1 * Q) (axisOneRebasedOffset s Q h i.2.1 (2*k-r)))
    (row Δ i.1) i.2.2

set_option maxHeartbeats 4000000 in
private theorem axisOneTripleConductor {Δ : degreeLT K r} {b : CompactTriple Δ.val r}
    (hb : b ∈ compactTriples s Q h l Δ)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hk : r+a = 2*k) (U : MonicDegK K k) :
    IsMonicOfDegree (s*Q*U.val +
      Part32a.axisD (b.1.val.1 * Q) (axisOneRebasedOffset s Q h b.2 (2*k-r)))
        (s.natDegree + Q.natDegree + k) := by
  have spec := compactTriples_mem.mp hb
  have he := (axisOne_rebased_lift hs hQ spec.monic spec.lift hh).2
  rw [show 2*k-r=a by omega]
  exact compact_axis_conductor_degree (a:=a+1) hs hQ b.1.property.1 U (by omega) he

set_option maxHeartbeats 4000000 in
theorem axisOneRestoreDeltaTotal (row : AxisOneRows K r k m)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hk : r+a = 2*k) (hkm : k = r + m)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B) :
    (∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ,
      ‖axisOneCompactOriginalError s Q h row ρ Δ i - axisOneCompactCenteredError s Q h row ρ Δ i‖^2) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^r * (qK K:ℝ)^l *
        compactRestoreBudget (qK K) J B r v := by
  refine axisOneAllLabelsBound _ (by unfold compactRestoreBudget; positivity) ?_
  intro Δ i hi
  have hn := (compactTriples_mem.mp hi).nonzero
  have hU := axisOneTripleConductor hi hs hQ hh hk
  have H := axisOneDeltaRow (s := s) (Q := Q)
    (c := Part32a.axisD (i.1.val.1 * Q) (axisOneRebasedOffset s Q h i.2 (2*k-r)))
    (row Δ i.1) hρ hn (natDegree_lt_of_mem_degreeLTK Δ.property hn).le hkm hU hB
  simpa only [axisOneCompactOriginalError, axisOneCompactCenteredError, axisOneCompactRawRow, longConductor] using H

set_option maxHeartbeats 4000000 in
private theorem axisOneShiftBudget {W p E x y e : ℝ}
    (hW : 0 ≤ W) (hE : 0 ≤ E) (hx : x ≤ 2*y+2*e) (he : e ≤ W*E) :
    x/(W*p^2) ≤ 2*(y/(W*p^2)) + 2*E/p^2 := by
  by_cases hw : W = 0
  · rw [hw,zero_mul,div_zero,div_zero,mul_zero,zero_add]
    positivity
  refine (div_le_div_of_nonneg_right (hx.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left he zero_le_two) _)) (by positivity)).trans_eq ?_
  rw [add_div, ← mul_div_assoc, div_mul_eq_div_div (2*(W*E)), mul_left_comm 2 W,
    mul_div_cancel_left₀ _ hw]

set_option maxHeartbeats 4000000 in
theorem axisOneRestoreDelta (row : AxisOneRows K r k m)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hk : r+a = 2*k) (hkm : k = r + m)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B) :
    let p := compactWitnessDensity ρ (s^2*Q)
    let W := (Iq K r:ℝ)^2 * (qK K:ℝ)^r * (qK K:ℝ)^l
    (∑ Δ, ∑ i ∈ axisOneRetained s Q h l row Δ,
      ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2) / (W*p^2) ≤
      2*((∑ Δ, ∑ i ∈ axisOneRetained s Q h l row Δ,
        ‖axisOneCompactCenteredError s Q h row ρ Δ i‖^2) / (W*p^2)) +
      2*compactRestoreBudget (qK K) J B r v / p^2 := by
  intro p W
  refine axisOneShiftBudget (by unfold W; positivity) (by unfold compactRestoreBudget; positivity)
    ?_ (axisOneRestoreDeltaTotal row hs hQ hh hk hkm hρ hB)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun Δ _ => ?_
  have hsub : axisOneRetained s Q h l row Δ ⊆ axisOneCompactAllLabels s Q h l Δ :=
    fun _ hi => (axisOneRetainedIffSmall.mp hi).1
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)) zero_le_two) _)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let x := axisOneCompactOriginalError s Q h row ρ Δ i
  let y := axisOneCompactCenteredError s Q h row ρ Δ i
  have hxy := axisOneSq y (y-x)
  rw [sub_sub_cancel,norm_sub_rev y] at hxy
  exact hxy

set_option maxHeartbeats 4000000 in
def axisOneCompactBadMass (s Q h : K[X]) (row : AxisOneRows K r k m)
    (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : AxisOneLabel Δ.val r) : ℝ :=
  if m < 4 * (axisOneGcd s Q h row Δ i).natDegree then
    ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2 else 0

set_option maxHeartbeats 4000000 in
theorem axisOneOriginalCap {Δ : degreeLT K r} {i : CompactTriple Δ.val r}
    (hi : i ∈ compactTriples s Q h l Δ)
    (row : AxisOneRows K r k m)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hk : r+a = 2*k) (hρ : ∀ j, 0 < ρ j)
    (hB : ∀ j, (s.natDegree + Q.natDegree + k)/ρ j ≤ B)
    (j : degreeLT K r) :
    ‖axisOneCompactOriginalError s Q h row ρ Δ (i.1,i.2,j)‖ ≤ (B:ℝ)^J+1 := by
  unfold axisOneCompactOriginalError axisOneCompactRawRow
  dsimp only
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (pow_pos (qK_cast_pos (K:=K)) _)]
    refine (norm_sum_le _ _).trans ?_
    have hu := axisOneTripleConductor hi hs hQ hh hk
    refine (sum_le_sum (s := univ) (fun z _ =>
      compact_axis_divisor_mass (hu (row Δ i.1 (j,z))) hρ hB (s^2*Q))).trans ?_
    rw [sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow,mul_comm]
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by
      unfold compactWitnessDensity; positivity)]
    exact compact_axis_density_le_one ρ _

set_option maxHeartbeats 4000000 in
theorem axisOneRestoreGcdTotal (row : AxisOneRows K r k m)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hsq : Squarefree Q) (hc : IsCoprime Q h)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hk : r+a = 2*k) (hb : 8*s.natDegree ≤ m) (hk' : m/8 ≤ k)
    (hρ : ∀ j, 0 < ρ j) (hB : ∀ j, (s.natDegree + Q.natDegree + k)/ρ j ≤ B)
    {E : ℝ} (hE : 0 ≤ E)
    (hτ : ∀ Δ : degreeLT K r, Δ.val ≠ 0 →
      ((Part36b1b.monicDivisorsK (s*Δ.val)).card : ℝ) ≤ E*(qK K:ℝ)^(m/8)) :
    (∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ, axisOneCompactBadMass s Q h row ρ Δ i) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^r * (qK K:ℝ)^l * (E*((B:ℝ)^J+1)^2) := by
  refine axisOneAllLabelsBound _ (by positivity) ?_
  intro Δ i hi
  have htr := compactTriples_mem.mp hi
  have hn := htr.nonzero
  have hπ : IsCoprime Q i.1.val.1 :=
    (i.1.property.2.1.coprime_iff_not_dvd.mpr htr.good₁).of_mul_right_left.of_mul_right_right.symm
  have hcount := axisOneGcdBadLabels row i.1 (hrow Δ hn i.1) hs hQ hn hb hk'
    htr.monic.monic htr.lift hsq hπ hc
  let T := (univ : Finset (degreeLT K r)).filter fun j =>
    m < 4 * (axisOneGcd s Q h row Δ (i.1,i.2,j)).natDegree
  have hcard : (T.card:ℝ) ≤ (qK K:ℝ)^r * E := by
    have hcount' : (T.card:ℝ) * (qK K:ℝ)^(m/8) ≤
        ((Part36b1b.monicDivisorsK (s*Δ.val)).card:ℝ) * (qK K:ℝ)^r := by
      exact_mod_cast hcount
    apply le_of_mul_le_mul_right _ (pow_pos (qK_cast_pos (K:=K)) (m/8))
    exact (hcount'.trans (mul_le_mul_of_nonneg_right (hτ Δ hn) (by positivity))).trans_eq
      (by ring)
  unfold axisOneCompactBadMass
  rw [← sum_filter]
  refine (sum_le_sum (s := T) (fun j _ => pow_le_pow_left₀ (norm_nonneg _)
    (axisOneOriginalCap hi row hs hQ hh hk hρ hB j) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

set_option maxHeartbeats 4000000 in
theorem axisOneOriginalSplit (s Q h : K[X]) (l : ℕ)
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ) (Δ : degreeLT K r) :
    (∑ i ∈ axisOneCompactAllLabels s Q h l Δ, ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2) =
      (∑ i ∈ axisOneRetained s Q h l row Δ, ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2) +
      ∑ i ∈ axisOneCompactAllLabels s Q h l Δ, axisOneCompactBadMass s Q h row ρ Δ i := by
  have he : axisOneRetained s Q h l row Δ = (axisOneCompactAllLabels s Q h l Δ).filter
      (fun i => 4 * (axisOneGcd s Q h row Δ i).natDegree ≤ m) := by
    ext i
    rw [axisOneRetainedIffSmall,mem_filter]
  rw [he,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold axisOneCompactBadMass
  by_cases hsmall : 4*(axisOneGcd s Q h row Δ i).natDegree ≤ m
  · rw [ite_eq_left hsmall,ite_eq_right (not_lt.mpr hsmall),add_zero]
  · rw [ite_eq_right hsmall,ite_eq_left (lt_of_not_ge hsmall),zero_add]

set_option maxHeartbeats 4000000 in
private theorem axisOneCostDrop {W E x p : ℝ} (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hx : x ≤ W*E) : x/(W*p^2) ≤ E/p^2 := by
  refine (div_le_div_of_nonneg_right hx (by positivity)).trans ?_
  by_cases hw : W = 0
  · rw [hw,zero_mul,zero_div]
    positivity
  rw [mul_div_mul_left _ _ hw]

set_option maxHeartbeats 4000000 in
theorem axisOneRestoreAll (row : AxisOneRows K r k m)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hsq : Squarefree Q) (hc : IsCoprime Q h)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hk : r+a = 2*k) (hb : 8*s.natDegree ≤ m) (hkm : k = r + m)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B)
    {E : ℝ} (hE : 0 ≤ E)
    (hτ : ∀ Δ : degreeLT K r, Δ.val ≠ 0 →
      ((Part36b1b.monicDivisorsK (s*Δ.val)).card : ℝ) ≤ E*(qK K:ℝ)^(m/8)) :
    let p := compactWitnessDensity ρ (s^2*Q)
    let W := (Iq K r:ℝ)^2 * (qK K:ℝ)^r * (qK K:ℝ)^l
    (∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ,
      ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2) / (W*p^2) ≤
      2*((∑ Δ, ∑ i ∈ axisOneRetained s Q h l row Δ,
        ‖axisOneCompactCenteredError s Q h row ρ Δ i‖^2) / (W*p^2)) +
      (2*compactRestoreBudget (qK K) J B r v + E*((B:ℝ)^J+1)^2)/p^2 := by
  intro p W
  simp_rw [axisOneOriginalSplit s Q h l row ρ]
  rw [sum_add_distrib,add_div, add_div _ (E*_ ^2),← add_assoc]
  exact add_le_add (axisOneRestoreDelta row hs hQ hh hk hkm hρ hB)
    (axisOneCostDrop (by unfold W; positivity) (by positivity)
      (axisOneRestoreGcdTotal row hrow hs hQ hsq hc hh hk hb (by omega)
        (fun i => (hρ i).1) hB hE hτ))

set_option maxHeartbeats 4000000 in
private theorem axisOnePolyBudget {n q z A : ℕ} {p C₀ : ℝ} (hq : 2 ≤ q)
    (hn : 1 ≤ n) (hJn : J ≤ n) (hr : r ≤ n)
    (hp : 1 ≤ p * (n:ℝ)^(2*J))
    (hpow : (n:ℝ)^(6*J+4+A) ≤ (q:ℝ)^v) (hz : v ≤ z/32) :
    (2 * compactRestoreBudget q J n r v + (C₀^2 / (q:ℝ)^(z/32))*((n:ℝ)^J+1)^2) / p^2 ≤
      (8+4*C₀^2) / (n:ℝ)^A := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnr : (r:ℝ) ≤ n := by exact_mod_cast hr
  have hnj : (J:ℝ) ≤ n := by exact_mod_cast hJn
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hqv : 1 ≤ (q:ℝ)^v := one_le_pow₀ hq'
  have hQ : 0 < (q:ℝ)^v := zero_lt_one.trans_le hqv
  have hnormal : 1/p ≤ (n:ℝ)^(2*J) := (div_le_iff₀ hp').mpr (by rwa [mul_comm _ p])
  have hD : compactRestoreBudget q J n r v ≤ 4*((n:ℝ)^(2*J+4) / (q:ℝ)^v) := by
    have h₁ : (n:ℝ)^(2*J)*r/(q:ℝ)^v ≤ (n:ℝ)^(2*J+4)/(q:ℝ)^v := by
      rw [pow_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hnr.trans (le_self_pow₀ hn' (by decide : (4:ℕ) ≠ 0))) (by positivity)) hQ.le
    have h₂ : ((J:ℝ)*r/(q:ℝ)^v)^2 ≤ (n:ℝ)^(2*J+4)/(q:ℝ)^v := by
      rw [div_pow]
      have hle : ((J:ℝ)*r)^2 ≤ (n:ℝ)^4 := by
        calc
          _ ≤ ((n:ℝ)*n)^2 := by gcongr
          _ = (n:ℝ)^4 := by ring
      exact div_le_div₀ (by positivity) (hle.trans (pow_le_pow_right₀ hn' (by omega)))
        hQ (le_self_pow₀ hqv (by decide : (2:ℕ) ≠ 0))
    unfold compactRestoreBudget
    linarith
  have hC : C₀^2/(q:ℝ)^(z/32)*((n:ℝ)^J+1)^2 ≤
      4*C₀^2*((n:ℝ)^(2*J+4)/(q:ℝ)^v) := by
    have h1 : (n:ℝ)^J+1 ≤ 2*(n:ℝ)^J := by linarith [one_le_pow₀ (n := J) hn']
    have h2 : (n:ℝ)^(J*2) ≤ (n:ℝ)^(2*J+4) := pow_le_pow_right₀ hn' (by omega)
    calc
      _ ≤ C₀^2/(q:ℝ)^v*(2*(n:ℝ)^J)^2 := by
        exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) hQ
          (pow_le_pow_right₀ hq' hz)) (pow_le_pow_left₀ (by positivity) h1 _) (by positivity)
          (by positivity)
      _ = 4*C₀^2*((n:ℝ)^(J*2)/(q:ℝ)^v) := by rw [pow_mul]; ring
      _ ≤ _ := by gcongr
  have hf : (n:ℝ)^(2*J+4) / (q:ℝ)^v * ((n:ℝ)^(2*J))^2 ≤ 1/(n:ℝ)^A := by
    have hpn := zero_lt_one.trans_le hn'
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hQ (pow_pos hpn _),one_mul,← pow_mul,← pow_add,
      ← pow_add,show 2*J+4+2*J*2+A = 6*J+4+A by omega]
    exact hpow
  rw [div_eq_mul_one_div _ (p^2),show 1/p^2 = (1/p)^2 by rw [div_pow,one_pow]]
  have hE : 0 ≤ compactRestoreBudget q J n r v := by unfold compactRestoreBudget; positivity
  refine (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hD zero_le_two) hC)
    (pow_le_pow_left₀ (by positivity) hnormal 2) (sq_nonneg _) (by positivity)).trans ?_
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hf
    (show 0 ≤ 8+4*C₀^2 by positivity)).trans_eq ?_)
  · ring
  · ring

set_option maxHeartbeats 4000000 in
private theorem axisOneRestoreNumeric {q z n A : ℕ} (hq : 2 ≤ q) (hJ : 0 < J)
    (hn : (J*(2*J+32)*(6*J+4+A)+6)^2 ≤ n) (hJn : 9*n ≤ J*z) :
    ∃ v : ℕ, v ≤ z/32 ∧ 2*(J*v) ≤ z ∧ 4*n ≤ q^v ∧ n^(6*J+4+A) ≤ q^v := by
  let u := n.sqrt
  let v := u*(6*J+4+A)
  have hl : J*(2*J+32)*(6*J+4+A)+6 ≤ u := Nat.le_sqrt'.mpr hn
  have hb : (2*J+32)*v ≤ z := by
    apply Nat.le_of_mul_le_mul_left _ hJ
    have he : J*((2*J+32)*v) = u*(J*(2*J+32)*(6*J+4+A)) := by unfold v; ring
    rw [he]
    exact (Nat.mul_le_mul_left u (show J*(2*J+32)*(6*J+4+A) ≤ u by omega)).trans
      ((Nat.sqrt_le n).trans (by omega))
  rw [Nat.add_mul, Nat.mul_assoc] at hb
  have hsq (t : ℕ) (ht : 6 ≤ t) : (t+1)^2 ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ 2 t]
      nlinarith
  have hu : n ≤ q^u :=
    (show n ≤ (u+1)^2 by simpa [u,sq] using (Nat.lt_succ_sqrt n).le).trans
      ((hsq u (by omega)).trans (Nat.pow_le_pow_left hq _))
  have hp : n^(6*J+4+A) ≤ q^v := by
    unfold v
    rw [pow_mul]
    exact Nat.pow_le_pow_left hu _
  have hn₀ : 4 ≤ n := by have : u ≤ n := Nat.sqrt_le_self n; omega
  refine ⟨v,by omega,by omega, ?_,hp⟩
  exact (Nat.mul_le_mul_right n hn₀).trans
    ((sq n).symm.le.trans ((Nat.pow_le_pow_right (by omega) (show 2 ≤ 6*J+4+A by omega)).trans hp))

set_option maxHeartbeats 4000000 in
theorem axisOneGoodUniform (H : HayesSqrtRoots K) (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ d l v : ℕ, l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k = r+m ∧ d+l+(n+1-d-l) = n+1 ∧
      r+2*m = n+1-d-l ∧ r+(n+1-d-l) = 2*k ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h →
      IsMonicOfDegree h (n+2) → Q.natDegree+2*s.natDegree = d → 8*s.natDegree ≤ z →
    ∃ row : AxisOneRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K (n+1-d-l)),
          ∀ b i x y, axisD b.val.1 ((E b (i,x,y)).val+X^(n+1-d-l+1)) = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ,
        ‖axisOneCompactOriginalError s Q h row (witnessDegree J (d+r+v)) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J (d+r+v)) (s^2 * Q))^2) ≤ C₁ / (n:ℝ)^A := by
  obtain ⟨C₁,hC,h⟩ := axisOneCenteredUniform H hJ
  obtain ⟨C₀,hC₀,hτ⟩ := compact_gcd_decay K hJ
  refine ⟨2*C₁+(8+4*C₀^2),by positivity,?_⟩
  intro A
  obtain ⟨N,hN⟩ := h A
  refine ⟨N + (J*(2*J+32)*(6*J+4+A)+6)^2 + (J*(16+J*J+J) + J*(16*(6*J+5+A)) + 6)^2,?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hpos⟩ := hN n (by omega) d l v hl hd hv
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  obtain ⟨hrm₀,hbig,hJn,_,_,_,hv'⟩ := compact_axis_schedule (A:=A) hq hJ (by omega) hd hv
  obtain ⟨v₀,hv₁,hv₂,h4,hpow⟩ := axisOneRestoreNumeric (A:=A) hq hJ (by omega) hJn
  have htn : d+r+v ≤ n := by omega
  have hmJ := Nat.mul_le_mul_left J hm
  have hrJ := Nat.mul_le_mul_left J hr
  have hdegs := (longAxis_witnessDegrees_of_budget (J:=J) (t:=d+r+v) (m:=m) (r:=r)
    hJ (by omega) (by omega) (by omega)).2.2.2
  let ρ := witnessDegree J (d+r+v)
  have hρ (i : Fin J) : 0 < ρ i ∧ v₀ ≤ ρ i ∧ ρ i ≤ k := by
    have he := hdegs i
    have hvlt := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
       (hv₂.trans_lt ((show z ≤ d+r+v by omega).trans_lt he.2.1)))
    unfold ρ
    omega
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,?_⟩
  intro s Q h hs hQ hsq hc hh hD hsmall
  obtain ⟨row,hrow,hmain⟩ := hpos s Q h hs hQ hsq hc hh hD (by omega)
  refine ⟨row,hrow,?_⟩
  have hdD : (s^2*Q).natDegree = d := by rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]; omega
  have hhh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+(n+1-d-l)+1) := by
    rwa [show 2*s.natDegree+Q.natDegree+l+(n+1-d-l)+1=n+2 by omega]
  have hB (i) : (s.natDegree + Q.natDegree + k)/ρ i ≤ n := (Nat.div_le_self _ _).trans (by omega)
  have hτ' := hτ (r:=r) hJn (by omega) hm s hs (by omega)
  have hadj := axisOneRestoreAll row (fun Δ hΔ => (hrow Δ hΔ).1) hs hQ hsq hc hhh hk
    (by omega) (by omega) hρ hB (E:=C₀^2/(qK K:ℝ)^(z/32)) (by positivity) hτ'
  have hnorm := compact_axis_density_lower ((hs.pow 2).mul hQ).ne_zero (n:=n) (by omega) ρ
    (fun i => ⟨(hρ i).1,(hρ i).2.2.trans (by omega),
      (show 4*(s^2*Q).natDegree ≤ 4*n by omega).trans (h4.trans
        (Nat.pow_le_pow_right (by omega) (hρ i).2.1))⟩)
  have hcost := axisOnePolyBudget (q:=qK K) (z:=z) (v:=v₀) (A:=A) (r:=r) (C₀:=C₀)
    hq (by omega) (by omega) (by omega) hnorm (by exact_mod_cast hpow) hv₁
  refine hadj.trans ((add_le_add (mul_le_mul_of_nonneg_left hmain zero_le_two) hcost).trans_eq ?_)
  ring

end
end SuperPolyChar2.Part64

end Part64AxisOneCentered

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneCovariance. See entry for licenses and changes.
section Part64AxisOneCovariance
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance localFinite53x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite53x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {r a m k J l : ℕ} {p t Δ s Q h : K[X]}

set_option maxHeartbeats 4000000 in
theorem axisOne_matched_rebased
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hsp : Squarefree p) (hst : Squarefree t) (hΔ : axisDet p t ≠ 0)
    (hm : r+2*m=a) (hk : r+a=2*k) :
    ∃ base : degreeLT K r → MonicDegK K a,
      ∃ e : degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K a,
      ∃ row col : degreeLT K r × degreeLT K m ≃ MonicDegK K k,
      ∀ i u v,
        axisD p ((e (i,u,v)).val+X^(a+1)) = (row (i,u)).val ∧
        axisD t ((e (i,u,v)).val+X^(a+1)) = (col (i,v)).val ∧
        (row (i,u)).val = axisD p ((base i).val+X^(a+1))+axisDet p t*u.val ∧
        (col (i,v)).val = axisD t ((base i).val+X^(a+1))+axisDet p t*v.val := by
  obtain ⟨base,e,row,col,H⟩ := axisOne_matched_projections hp ht hsp hst hΔ hm hk
  have hmono (P : K[X]) (hP : IsMonicOfDegree P r) :
      IsMonicOfDegree (axisD P (X^(a+1))) k := by
    have hN : (P*X^(a+1)).natDegree = 2*k+1 := by
      rw [hP.monic.natDegree_mul (monic_X_pow _),hP.natDegree_eq,natDegree_X_pow]
      omega
    have h' := axisD_monic_and_deg_of_odd_prod hP.monic (monic_X_pow _) hN
    exact ⟨h'.2.1,h'.1⟩
  obtain ⟨P,hP⟩ := axisOne_degreeLT_translate (hmono p hp)
  obtain ⟨T,hT⟩ := axisOne_degreeLT_translate (hmono t ht)
  refine ⟨base,e,row.trans P,col.trans T,?_⟩
  intro i u v
  simp only [Equiv.trans_apply,hP,hT,axisD_add]
  obtain ⟨_,hp',ht',hrow,hcol⟩ := H i u v
  refine ⟨by rw [hp']; ring,by rw [ht']; ring, by rw [hrow]; ring, by rw [hcol]; ring⟩

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem axis_pair_energy_normalize {I : Type*} [Fintype I]
    (R : I × degreeLT K m ≃ MonicDegK K k) (f : K[X] → ℂ) :
    (∑ i : I, ‖∑ z : degreeLT K m, f (R (i,z)).val‖^2) =
      (qK K:ℝ)^(2*m) * ∑ i : I,
        ‖(∑ z : degreeLT K m, f (R (i,z)).val) / (qK K:ℂ)^m‖^2 := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos (α := K))
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, mul_comm 2 m, pow_mul,
    mul_div_cancel₀ _ (pow_pos (pow_pos hq m) _).ne']

set_option maxHeartbeats 4000000 in
private theorem axis_pair_scalar {U V : Type*} [Fintype U] [Fintype V] (a : U → ℂ) (b : V → ℂ) :
    2 * (∑ u, ∑ v, (a u * star (b v)).re) ≤ ‖∑ u, a u‖^2 + ‖∑ v, b v‖^2 := by
  have h (z w : ℂ) : 2*(z*star w).re ≤ ‖z‖^2+‖w‖^2 := by
    have hr := Complex.re_le_norm (z*star w)
    rw [norm_mul,norm_star] at hr
    nlinarith only [hr,sq_nonneg (‖z‖-‖w‖)]
  have he : (∑ u, ∑ v, (a u*star (b v)).re) =
      ((∑ u, a u)*star (∑ v, b v)).re := by
    rw [star_sum, sum_mul_sum, Complex.re_sum]
    simp_rw [Complex.re_sum]
  rw [he]
  exact h _ _

set_option maxHeartbeats 4000000 in
theorem axisOne_pair_covariance
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hsp : Squarefree p) (hst : Squarefree t) (hΔ : axisDet p t ≠ 0)
    (hm : r+2*m = a) (hk : r+a = 2*k)
    (f g : K[X] → ℂ)
    (R S : degreeLT K r × degreeLT K m ≃ MonicDegK K k)
    (hR : ∀ i z, (R (i,z)).val = (R (i,0)).val + axisDet p t*z.val)
    (hS : ∀ i z, (S (i,z)).val = (S (i,0)).val + axisDet p t*z.val) :
    2 * (∑ F : MonicDegK K a, (f (axisD p (F.val+X^(a+1))) * star (g (axisD t (F.val+X^(a+1))))).re) ≤
      (qK K:ℝ)^(2*m) *
        ((∑ i, ‖(∑ z, f (R (i,z)).val) / (qK K:ℂ)^m‖^2) +
         (∑ i, ‖(∑ z, g (S (i,z)).val) / (qK K:ℂ)^m‖^2)) := by
  obtain ⟨base,e,row,col,he⟩ := axisOne_matched_rebased hp ht hsp hst hΔ hm hk
  have hrw : ∀ i z, (row (i,z)).val = (row (i,0)).val + axisDet p t*z.val := by
    intro i z
    rw [(he i z 0).2.2.1, (he i 0 0).2.2.1]
    simp
  have hcl : ∀ i z, (col (i,z)).val = (col (i,0)).val + axisDet p t*z.val := by
    intro i z
    rw [(he i 0 z).2.2.2, (he i 0 0).2.2.2]
    simp
  rw [mul_add, ← axis_pair_energy_normalize R f, ← axis_pair_energy_normalize S g,
    compact_axis_row_energy_eq R row hR hrw f, compact_axis_row_energy_eq S col hS hcl g,
    ← e.sum_comp (fun F => (f (axisD p (F.val+X^(a+1))) * star (g (axisD t (F.val+X^(a+1))))).re),
    Fintype.sum_prod_type, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type]
  simp_rw [fun u v => (he i u v).1, fun u v => (he i u v).2.1]
  exact axis_pair_scalar (fun z => f (row (i,z)).val) (fun z => g (col (i,z)).val)

set_option maxHeartbeats 4000000 in
private def compactReverse (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r)
    (b : CompactTriple Δ.val r) : CompactTriple Δ.val r :=
  if hi : b ∈ compactTriples s Q h l Δ then
    (⟨(b.1.val.2,b.1.val.1),b.1.property.2.2.1,(compactTriples_mem.mp hi).prime,
      b.1.property.1,(axisDet_symm _ _).trans b.1.property.2.2.2⟩,b.2)
  else b

set_option maxHeartbeats 4000000 in
private theorem compactReverse_spec {Δ : degreeLT K r} {b : CompactTriple Δ.val r}
    (hb : b ∈ compactTriples s Q h l Δ) :
    compactReverse s Q h l Δ b ∈ compactTriples s Q h l Δ ∧
      (compactReverse s Q h l Δ b).1.val = (b.1.val.2,b.1.val.1) ∧
      (compactReverse s Q h l Δ b).2 = b.2 := by
  have h' := compactTriples_mem.mp hb
  rw [compactReverse,dite_eq_left hb]
  exact ⟨compactTriples_mem.mpr ⟨h'.monic,h'.nonzero,b.1.property.2.1,
    h'.distinct.symm,h'.good₂,h'.good₁,h'.cop₂,h'.cop₁,h'.lift,h'.target⟩,rfl,rfl⟩

set_option maxHeartbeats 4000000 in
private theorem compactReverse_sum (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r)
    (f : CompactTriple Δ.val r → ℝ) :
    (∑ b ∈ compactTriples s Q h l Δ, f (compactReverse s Q h l Δ b)) =
    ∑ b ∈ compactTriples s Q h l Δ, f b := by
  have inv (b) (hb : b ∈ compactTriples s Q h l Δ) :
      compactReverse s Q h l Δ (compactReverse s Q h l Δ b) = b := by
    obtain ⟨hb',hx,hy⟩ := compactReverse_spec hb
    obtain ⟨_,hx',hy'⟩ := compactReverse_spec hb'
    exact Prod.ext (Subtype.ext (hx'.trans (by rw [hx]))) (hy'.trans hy)
  exact sum_bij' (fun b _ => compactReverse s Q h l Δ b)
    (fun b _ => compactReverse s Q h l Δ b)
    (fun _ hb => (compactReverse_spec hb).1) (fun _ hb => (compactReverse_spec hb).1)
    inv inv (fun _ _ => rfl)

set_option maxHeartbeats 4000000 in
def axisOneCenteredValue (ρ : Fin J → ℕ) (s Q h : K[X]) (a : ℕ)
    (M π U : K[X]) : ℂ :=
  axisDivisorCount ρ (s^2*Q) (longConductor π s Q (axisOneRebasedOffset s Q h M a) U) -
    compactWitnessDensity ρ (s^2*Q)

set_option maxHeartbeats 4000000 in
theorem axisOne_centered_value_eq (ρ : Fin J → ℕ) (s Q h : K[X]) (a : ℕ) (M π F : K[X]) :
    axisOneCenteredValue ρ s Q h a M π (axisD π (F+X^(a+1))) =
      compactAxisCenteredValue ρ s Q h M π (axisD π F) := by
  unfold axisOneCenteredValue compactAxisCenteredValue compactAxisValue
  rw [axisOne_rebased_conductor,longConductor_eq_axisD]

set_option maxHeartbeats 4000000 in
private theorem compact_center_transpose (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (Δ : degreeLT K r) (b : CompactTriple Δ.val r) (i : degreeLT K r) :
    (∑ z : degreeLT K m, axisOneCenteredValue ρ s Q h (2*k-r) b.2 b.1.val.1
        (row Δ b.1 (i,z)).val) / (qK K:ℂ)^m =
      axisOneCompactOriginalError s Q h row ρ Δ (b.1,b.2,i) := by
  unfold axisOneCenteredValue
  rw [sum_sub_distrib,sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow,
    sub_div,mul_div_cancel_left₀ _ (pow_ne_zero _ (by
      exact_mod_cast (Fintype.card_pos (α := K)).ne'))]
  rfl

set_option maxHeartbeats 4000000 in
def axisOneRowCost (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (s Q h : K[X]) (Δ : degreeLT K r) (b : CompactTriple Δ.val r) : ℝ :=
  ∑ i : degreeLT K r, ‖axisOneCompactOriginalError s Q h row ρ Δ (b.1,b.2,i)‖^2

set_option maxHeartbeats 4000000 in
private theorem compact_offdiag_pair
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hm : r+2*m = a) (hk : r+a = 2*k)
    {Δ : degreeLT K r} {b : CompactTriple Δ.val r}
    (hb : b ∈ compactTriples s Q h l Δ) :
    2 * compactOffDiag ρ s Q h a b.2 b.1.val.1 b.1.val.2 ≤
      (qK K:ℝ)^(2*m) * (axisOneRowCost row ρ s Q h Δ b +
        axisOneRowCost row ρ s Q h Δ (compactReverse s Q h l Δ b)) := by
  have hs := compactTriples_mem.mp hb
  obtain ⟨_,hx,hy⟩ := compactReverse_spec hb
  obtain ⟨hp,hi,ht,hΔ⟩ := b.1.property
  let c := compactReverse s Q h l Δ b
  have hπ : c.1.val.1 = b.1.val.2 := congrArg Prod.fst hx
  have hbnd := axisOne_pair_covariance hp ht hi.squarefree hs.prime.squarefree
    (hΔ.trans_ne hs.nonzero) hm hk
    (axisOneCenteredValue ρ s Q h (2*k-r) b.2 b.1.val.1)
    (axisOneCenteredValue ρ s Q h (2*k-r) b.2 b.1.val.2)
    (row Δ b.1) (row Δ c.1)
    (fun i z => by rw [hΔ]; exact hrow Δ hs.nonzero b.1 i z)
    (fun i z => by rw [hΔ]; exact hrow Δ hs.nonzero c.1 i z)
  have hL : 2*compactOffDiag ρ s Q h a b.2 b.1.val.1 b.1.val.2 =
      2*(∑ F : MonicDegK K a,
        (axisOneCenteredValue ρ s Q h (2*k-r) b.2 b.1.val.1 (axisD b.1.val.1 (F.val+X^(a+1))) *
          star (axisOneCenteredValue ρ s Q h (2*k-r) b.2 b.1.val.2 (axisD b.1.val.2 (F.val+X^(a+1))))).re) := by
    unfold compactOffDiag
    simp only [show 2*k-r=a by omega,axisOne_centered_value_eq]
  rw [hL]
  refine hbnd.trans_eq (congrArg (fun x => (qK K:ℝ)^(2*m)*x) (congrArg₂ (·+·) ?_ ?_))
  · exact sum_congr rfl fun i _ => congrArg (fun x : ℂ => ‖x‖^2)
      (compact_center_transpose row ρ Δ b i)
  · refine sum_congr rfl fun i _ => congrArg (fun x : ℂ => ‖x‖^2) ?_
    refine Eq.trans ?_ (compact_center_transpose row ρ Δ c i)
    change c.2 = b.2 at hy
    rw [hπ,hy]

set_option maxHeartbeats 4000000 in
theorem axisOne_exchange_cost
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hm : r+2*m = a) (hk : r+a = 2*k)
    (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r) :
    (∑ b ∈ compactTriples s Q h l Δ, compactOffDiag ρ s Q h a b.2 b.1.val.1 b.1.val.2) ≤
      (qK K:ℝ)^(2*m) * ∑ i ∈ axisOneCompactAllLabels s Q h l Δ,
        ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2 := by
  apply le_of_mul_le_mul_left _ zero_lt_two
  rw [mul_sum]
  refine (sum_le_sum (s:=compactTriples s Q h l Δ)
    (fun _ hb => compact_offdiag_pair row ρ hrow hm hk hb)).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,compactReverse_sum,axisOneSumAllLabels]
  unfold axisOneRowCost
  ring

set_option maxHeartbeats 4000000 in
theorem axisOne_covariance
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hr : 0 < r) (hm : r+2*m = a) (hk : r+a = 2*k)
    (s Q h : K[X]) (l : ℕ) :
    (∑ M ∈ compactShortSide (s^2*Q) h l, ∑ π ∈ compactGoodAxes (s^2*Q) h M r,
      ∑ τ ∈ (compactGoodAxes (s^2*Q) h M r).erase π, compactOffDiag ρ s Q h a M π τ) ≤
      (qK K:ℝ)^(2*m) * ∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ,
        ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2 := by
  rw [← compact_axis_exchange s Q h l hr (compactOffDiag ρ s Q h a),mul_sum]
  exact sum_le_sum fun Δ _ => axisOne_exchange_cost row ρ hrow hm hk s Q h l Δ

end
end SuperPolyChar2.Part64

end Part64AxisOneCovariance

-- Adapted for this bundle from SuperPolyChar2.Part63S86CaseOneTagged. See entry for licenses and changes.
section Part63S86CaseOneTagged
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def highSets (D : K[X]) (n z : ℕ) : Finset (Finset K[X]) :=
  (tags K n z).filter (fun T => IsCoprime D (tagPoly T))

set_option maxHeartbeats 4000000 in
def tagged (TS : Finset K[X] × Finset K[X]) : K[X] := tagPoly (TS.1 ∪ TS.2)

set_option maxHeartbeats 4000000 in
def pairs (D : K[X]) (n z : ℕ) (u : K[X] → ℝ) :=
  highSets D n z ×ˢ lowSets D z u

set_option maxHeartbeats 4000000 in
def moduli (D : K[X]) (n z : ℕ) (u : K[X] → ℝ) :=
  (pairs D n z u).image tagged

set_option maxHeartbeats 4000000 in
def recoverPair (z : ℕ) (M : K[X]) :=
  ((irredSuppK M).filter (fun P => z < P.natDegree),
    (irredSuppK M).filter (fun P => P.natDegree ≤ z))

set_option maxHeartbeats 4000000 in
def upperCoeff (D : K[X]) (z : ℕ) (u : K[X] → ℝ) (M : K[X]) : ℝ :=
  (2:ℝ)^(qK K+99) * ((2:ℝ)^202)^(recoverPair z M).1.card *
    lowCoeff D z u (recoverPair z M).2

set_option maxHeartbeats 4000000 in
theorem pair_spec {D : K[X]} {n z : ℕ} {u : K[X] → ℝ} {T S : Finset K[X]}
    (h : (T,S) ∈ pairs D n z u) :
    (∀ P ∈ T ∪ S, P.Monic ∧ Irreducible P) ∧
    (∀ P ∈ T, z < P.natDegree) ∧ (∀ P ∈ S, P.natDegree ≤ z) ∧ Disjoint T S := by
  obtain ⟨ht,hs⟩ := mem_product.mp h
  have ht' := (mem_filter.mp ht).1
  have hs' := (lowSets_spec hs).1
  have htd (P) (hp : P ∈ T) : z < P.natDegree :=
    (band_spec (mem_powerset.mp (mem_filter.mp ht').1 hp)).2.2.1
  have hsd (P) (hp : P ∈ S) : P.natDegree ≤ z := (hs' P hp).2.2.2.1
  refine ⟨?_,htd,hsd,disjoint_left.mpr (fun {P} hP hS => not_lt_of_ge (hsd P hS) (htd P hP))⟩
  intro P hp
  rcases mem_union.mp hp with hP|hP
  · exact tagMembers ht' P hP
  · exact ⟨(hs' P hP).1,(hs' P hP).2.1⟩

set_option maxHeartbeats 4000000 in
theorem pair_recover {D : K[X]} {n z : ℕ} {u : K[X] → ℝ} {TS : Finset K[X] × Finset K[X]}
    (h : TS ∈ pairs D n z u) : recoverPair z (tagged TS) = TS := by
  rcases TS with ⟨T,S⟩
  obtain ⟨hs,htd,hsd,_⟩ := pair_spec h
  have he : irredSuppK (tagged (T,S)) = (T∪S) := irredSuppK_prod_monic_primes _
    (fun P hp => ⟨(hs P hp).1,(hs P hp).2.prime⟩)
  unfold recoverPair
  rw [he]
  apply Prod.ext
  · ext P
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨ht|hs,hdeg⟩
      · exact ht
      · exact (not_lt_of_ge (hsd P hs) hdeg).elim
    · exact fun ht => ⟨Or.inl ht,htd P ht⟩
  · ext P
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨ht|hs,hdeg⟩
      · exact (not_lt_of_ge hdeg (htd P ht)).elim
      · exact hs
    · exact fun hs => ⟨Or.inr hs,hsd P hs⟩

set_option maxHeartbeats 4000000 in
theorem pair_inj (D : K[X]) (n z : ℕ) (u : K[X] → ℝ) :
    Set.InjOn (tagged (K:=K)) ↑(pairs D n z u) := by
  intro x hx y hy he
  exact (pair_recover hx).symm.trans ((congrArg (recoverPair z) he).trans (pair_recover hy))

set_option maxHeartbeats 4000000 in
theorem pair_dvd {D : K[X]} {n z : ℕ} {u : K[X] → ℝ} {T S : Finset K[X]}
    (h : (T,S) ∈ pairs D n z u) (Y : K[X]) :
    tagged (T,S) ∣ Y ↔ tagPoly T ∣ Y ∧ tagPoly S ∣ Y := by
  have hp := (pair_spec h).1
  have e := prod_monic_primes_dvd_iff_K (S:=T∪S)
    (fun P hP => (hp P hP).1) (fun P hP => (hp P hP).2.prime) Y
  have ht (P) (hP : P ∈ T) := hp P (mem_union_left S hP)
  have hs (P) (hP : P ∈ S) := hp P (mem_union_right T hP)
  change tagPoly (T ∪ S) ∣ Y ↔ _
  unfold tagPoly
  rw [e, prod_monic_primes_dvd_iff_K (fun P hP => (ht P hP).1)
    (fun P hP => (ht P hP).2.prime), prod_monic_primes_dvd_iff_K
    (fun P hP => (hs P hP).1) (fun P hP => (hs P hP).2.prime)]
  simp only [mem_union]
  grind

set_option maxHeartbeats 4000000 in
theorem modulus_spec {D M : K[X]} {n z : ℕ} {u : K[X] → ℝ}
    (hm : M ∈ moduli D n z u) :
    M.Monic ∧ IsCoprime D M ∧ M.natDegree ≤ n/100 + 12*z := by
  obtain ⟨⟨T,S⟩,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨ht,hs⟩ := mem_product.mp hp
  obtain ⟨htd,hcop⟩ := mem_filter.mp ht
  have hst := lowSets_spec hs
  have hsm : ∀ P∈ S, P.Monic := fun P hP => (hst.1 P hP).1
  have hmon : (tagPoly S).Monic := monic_prod_of_monic _ _ hsm
  have hcs : IsCoprime D (tagPoly S) := IsCoprime.prod_right (fun P hP =>
    ((hst.1 P hP).2.1.coprime_iff_not_dvd.mpr (hst.1 P hP).2.2.2.2).symm)
  have eq : tagged (T,S) = tagPoly T * tagPoly S := prod_union (pair_spec hp).2.2.2
  rw [eq]
  refine ⟨(tagPoly_monic htd).mul hmon,hcop.mul_right hcs,?_⟩
  rw [(tagPoly_monic htd).natDegree_mul hmon,tagPoly_degree htd]
  apply Nat.add_le_add (mem_filter.mp htd).2
  exact (natDegree_prod_of_monic S id hsm).le.trans hst.2

set_option maxHeartbeats 4000000 in
def tagWeight (T : Finset K[X]) : ℝ := (2:ℝ)^(qK K+99) * ((2:ℝ)^202)^T.card

set_option maxHeartbeats 4000000 in
theorem tagWeight_nonneg (T : Finset K[X]) : 0 ≤ tagWeight T := by
  unfold tagWeight
  positivity

set_option maxHeartbeats 4000000 in
theorem coeff_tag {D : K[X]} {n z : ℕ} {u : K[X] → ℝ} {T S : Finset K[X]}
    (h : (T,S) ∈ pairs D n z u) :
    upperCoeff D z u (tagged (T,S)) = tagWeight T * lowCoeff D z u S := by
  rw [upperCoeff, pair_recover h]
  rfl

set_option maxHeartbeats 4000000 in
theorem expansion_eq (D Y : K[X]) (n z : ℕ) (u : K[X] → ℝ) :
    expansion (moduli D n z u) (upperCoeff D z u) Y =
      (∑ T ∈ highSets D n z, if tagPoly T ∣ Y then tagWeight T else 0) *
        ∑ S ∈ lowSets D z u, if tagPoly S ∣ Y then lowCoeff D z u S else 0 := by
  rw [expansion,moduli,sum_image (pair_inj D n z u),pairs,sum_product,sum_mul]
  apply sum_congr rfl
  intro T ht
  rw [mul_sum]
  apply sum_congr rfl
  intro S hs
  have hp : (T,S) ∈ pairs D n z u := mem_product.mpr ⟨ht,hs⟩
  rw [pair_dvd hp,coeff_tag hp]
  by_cases hd : tagPoly T ∣ Y <;> by_cases he : tagPoly S ∣ Y <;> simp [hd,he]

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem pack_upper {D Y : K[X]} (hY : Y.Monic) (hc : IsCoprime D Y)
    (z : ℕ) {u : K[X] → ℝ} (hu : ∀ P, 0 ≤ u P) (hu2 : ∀ P, u P ≤ 2)
    (hsmall : ∀ P ∈ primeBand K 2 z, u P ≤ 1) :
    (∏ P ∈ irredSuppK Y, u P) ≤
      expansion (moduli D Y.natDegree z u) (upperCoeff D z u) Y := by
  obtain ⟨T,hT,hdiv,hdeg,ht⟩ := actual_pack_factor hY z u (B:=2) (by norm_num) hu hu2
  have H (P : K[X]) (hp : P ∈ T) : P.Monic := (band_spec (hT hp)).1
  have htag : T ∈ highSets D Y.natDegree z := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hT,?_⟩,
      hc.of_isCoprime_of_dvd_right hdiv⟩
    have e := natDegree_prod_of_monic T id H
    simp only [id_eq] at e
    rwa [← e]
  have hn (T : Finset K[X]) (_ : T ∈ highSets D Y.natDegree z) :
      0 ≤ if tagPoly T ∣ Y then tagWeight T else 0 := by
    split
    · exact tagWeight_nonneg T
    · exact le_rfl
  have hupper := single_le_sum hn htag
  rw [ite_eq_left (show tagPoly T ∣ Y from hdiv)] at hupper
  have hlo : 0 ≤ ∏ P ∈ primeBand K 2 z, divFactor u Y P := by
    apply prod_nonneg
    intro P _
    unfold divFactor
    split; exact hu P; norm_num
  rw [expansion_eq]
  exact ht.trans (mul_le_mul hupper (low_pointwise D Y z hu hsmall)
    hlo (sum_nonneg hn))

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem shifted_box_spec {h U : K[X]} {n r : ℕ} {d : Fin r → ℕ} {P : Fin r → K[X]}
    (hh : h.degree < n) (hum : U.Monic) (hc : IsCoprime h U)
    (he : U.natDegree + ∑ i, d i = n) (hp : P ∈ primeBox h d) :
    let Y := U * (∏ i, P i) + h
    Y.Monic ∧ Y.natDegree = n ∧ IsCoprime (h*U) Y := by
  have H (i) := mem_filter.mp (Fintype.mem_piFinset.mp hp i)
  have I (i) := mem_monicIrredFinsetK_iff.mp (H i).1
  have hm (i) (_ : i∈ univ) := (I i).1
  have m := monic_prod_of_monic univ P hm
  have m' := hum.mul m
  have hd : (U * ∏ i, P i).natDegree = n := by
    rw [hum.natDegree_mul m,natDegree_prod_of_monic univ P hm]
    rw [show (∑ i, (P i).natDegree) = ∑ i, d i from sum_congr rfl (fun i _ => (I i).2.2)]
    exact he
  have hlt : h.degree < (U * ∏ i, P i).degree := by
    rwa [degree_eq_natDegree m'.ne_zero,hd]
  have hcop : IsCoprime h (∏ i, P i) :=
    IsCoprime.prod_right (fun i _ => ((I i).2.1.coprime_iff_not_dvd.mpr (H i).2).symm)
  refine ⟨m'.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hd, ?_⟩
  apply IsCoprime.mul_left
  · simpa only [mul_one] using (hc.mul_right hcop).add_mul_left_right 1
  · rw [add_comm]
    exact hc.symm.add_mul_left_right _

set_option maxHeartbeats 4000000 in
theorem shifted_box_sieve {h U : K[X]} {n r : ℕ} {d : Fin r → ℕ}
    (hh : h.degree < n) (hum : U.Monic) (hc : IsCoprime h U)
    (he : U.natDegree + ∑ i, d i = n)
    (z : ℕ) {u : K[X] → ℝ} (hu : ∀ P, 0 ≤ u P) (hu2 : ∀ P, u P ≤ 2)
    (hsmall : ∀ P ∈ primeBand K 2 z, u P ≤ 1) (P) (hp : P ∈ primeBox h d) :
    let Y := U * (∏ i, P i) + h
    (∏ Q ∈ irredSuppK Y, u Q) ≤
      expansion (moduli (h*U) n z u) (upperCoeff (h*U) z u) Y := by
  obtain ⟨hm,hdeg,hcop⟩ := shifted_box_spec hh hum hc he hp
  have H := pack_upper hm hcop z hu hu2 hsmall
  rwa [hdeg] at H

end
end SuperPolyChar2.Part63.S86.CaseOne

end Part63S86CaseOneTagged

