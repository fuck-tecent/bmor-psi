import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series11
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series18
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series43
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series44

-- Adapted for this bundle from SuperPolyChar2.Part63CompactAxisGcd. See entry for licenses and changes.
section Part63CompactAxisGcd
namespace SuperPolyChar2.Part63

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open GoldbachF2tExp2CorrAux.Part27b2CS GoldbachF2tExp2CorrAux.Part29b Part36b1b
open scoped Classical
noncomputable section
noncomputable local instance localFinite46x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite46x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


variable {K : Type*} [Field K] [Fintype K] {m k v : ℕ} {s Q Δ c g : K[X]}

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem compact_axis_large_gcd_support (hs : s.Monic) (hQ : Q.Monic)
    (hΔ : Δ ≠ 0) (hc : IsCoprime c Q) (U : K[X]) :
    monicGcdK (s*Q*U+c) (s*Q*Δ*C (s*Q*Δ).leadingCoeff⁻¹) ∣ s*Δ := by
  let H := s*Q*Δ*C (s*Q*Δ).leadingCoeff⁻¹
  let G := monicGcdK (s*Q*U+c) H
  have hD : s*Q*Δ ≠ 0 := mul_ne_zero (hs.mul hQ).ne_zero hΔ
  have hH : H.Monic := monic_mul_leadingCoeff_inv hD
  have hg : G ∣ s*Q*U+c := monicGcdK_dvd_left (Or.inr hH.ne_zero)
  have hc' : IsCoprime (s*Q*U+c) Q := by
    rw [show s*Q*U+c = c+Q*(s*U) by ring]
    exact hc.add_mul_left_left (s*U)
  have hcop := hc'.of_isCoprime_of_dvd_left hg
  have hnorm : H*C (s*Q*Δ).leadingCoeff = Q*(s*Δ) := by
    unfold H
    rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hD), C_1, mul_one]
    ring
  apply hcop.dvd_of_dvd_mul_left
  rw [← hnorm]
  exact (monicGcdK_dvd_right (Or.inr hH.ne_zero)).trans (dvd_mul_right _ _)

set_option maxHeartbeats 4000000 in
theorem compact_axis_gcd_ap_bound (k : ℕ) (hs : s.Monic)
    (hg : g.Monic) (hc : IsCoprime c Q)
    (hv : s.natDegree + v ≤ g.natDegree) :
    ((univ : Finset (MonicDegK K k)).filter fun U => g ∣ s*Q*U.val+c).card ≤
      qK K ^ (k-v) := by
  let S := (univ : Finset (MonicDegK K k)).filter fun U => g ∣ s*Q*U.val+c
  by_cases hS : S.Nonempty
  · obtain ⟨U₀,hU₀⟩ := hS
    have h0 : g ∣ s*Q*U₀.val+c := (mem_filter.mp hU₀).2
    have hq : IsCoprime g Q := by
      have he : IsCoprime (s*Q*U₀.val+c) Q := by
        rw [show s*Q*U₀.val+c = c+Q*(s*U₀.val) by ring]
        exact hc.add_mul_left_left _
      exact he.of_isCoprime_of_dvd_left h0
    let t := monicGcdK g s
    let g' := g /ₘ t
    let s' := s /ₘ t
    obtain ⟨ht,hg',ha,hb,hcop⟩ := Part36b2a.coprime_quotient_by_monicGcdK (b := s) hg
    have hv' : v ≤ g'.natDegree := by
      have hd : g.natDegree = t.natDegree + g'.natDegree :=
        (congrArg natDegree ha).trans (ht.natDegree_mul hg')
      have ht' : t.natDegree ≤ s.natDegree :=
        natDegree_le_of_dvd (monicGcdK_dvd_right (Or.inr hs.ne_zero)) hs.ne_zero
      omega
    have hsub : S ⊆ ((univ : Finset (MonicDegK K k)).filter
        fun U => g' ∣ 1*U.val + (-U₀.val)) := by
      intro U hU
      have hd : g ∣ s*Q*U.val+c := (mem_filter.mp hU).2
      have hd' : g ∣ Q*(s*(U.val-U₀.val)) := by
        rw [show Q*(s*(U.val-U₀.val)) = (s*Q*U.val+c)-(s*Q*U₀.val+c) by ring]
        exact dvd_sub hd h0
      have hmul : t*g' ∣ t*(s'*(U.val-U₀.val)) := by
        rw [← mul_assoc, ← ha, ← hb]
        exact hq.dvd_of_dvd_mul_left hd'
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [one_mul, ← sub_eq_add_neg]
      exact hcop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left ht.ne_zero).mp hmul)
    refine (card_le_card hsub).trans ?_
    have hq1 : 1 ≤ qK K := Fintype.card_pos
    by_cases hlen : g'.natDegree ≤ k
    · rw [Part33a.card_monicDegK_ap_dvd hg' isCoprime_one_left hlen]
      exact Nat.pow_le_pow_right hq1 (Nat.sub_le_sub_left hv' k)
    · exact (Part33a.card_monicDegK_ap_dvd_le_one hg' isCoprime_one_left
        (le_of_not_ge hlen)).trans (Nat.one_le_pow _ _ hq1)
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hS, card_empty]
    exact Nat.zero_le _

set_option maxHeartbeats 4000000 in
def compactAxisGcdBad (s Q Δ c : K[X]) (m k : ℕ) : Finset (MonicDegK K k) :=
  univ.filter (fun U =>
    m < 4 * (monicGcdK (s*Q*U.val+c) (s*Q*Δ*C (s*Q*Δ).leadingCoeff⁻¹)).natDegree)

set_option maxHeartbeats 4000000 in
theorem compact_axis_gcd_bad_bound (k : ℕ) (hs : s.Monic) (hQ : Q.Monic)
    (hΔ : Δ ≠ 0) (hc : IsCoprime c Q) (hb : 8*s.natDegree ≤ m) :
    (compactAxisGcdBad s Q Δ c m k).card ≤
      (monicDivisorsK (s*Δ)).card * qK K ^ (k-m/8) := by
  let A := (monicDivisorsK (s*Δ)).filter fun g => m < 4*g.natDegree
  let B := fun g : K[X] => (univ : Finset (MonicDegK K k)).filter fun U => g ∣ s*Q*U.val+c
  have hS : compactAxisGcdBad s Q Δ c m k ⊆ A.biUnion B := by
    intro U hU
    let H := s*Q*Δ*C (s*Q*Δ).leadingCoeff⁻¹
    let g := monicGcdK (s*Q*U.val+c) H
    have hH : H.Monic := monic_mul_leadingCoeff_inv (mul_ne_zero (hs.mul hQ).ne_zero hΔ)
    refine mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨?_, (mem_filter.mp hU).2⟩,
      mem_filter.mpr ⟨mem_univ _,monicGcdK_dvd_left (Or.inr hH.ne_zero)⟩⟩
    exact (mem_monicDivisorsK (mul_ne_zero hs.ne_zero hΔ)).mpr
      ⟨monicGcdK_monic _ _,compact_axis_large_gcd_support hs hQ hΔ hc U.val⟩
  refine (card_le_card hS).trans (card_biUnion_le.trans ?_)
  have hB (g : K[X]) (hg : g ∈ A) : (B g).card ≤ qK K ^ (k-m/8) := by
    obtain ⟨ha,hd⟩ := mem_filter.mp hg
    have hgm := ((mem_monicDivisorsK (mul_ne_zero hs.ne_zero hΔ)).mp ha).1
    exact compact_axis_gcd_ap_bound k hs hgm hc (by omega)
  refine (sum_le_sum hB).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

set_option maxHeartbeats 4000000 in
theorem compact_axis_gcd_bad_rows {I : Type*} [Fintype I]
    (row : I × degreeLT K m ≃ MonicDegK K k)
    (hrow : ∀ i z, (row (i,z)).val = (row (i,0)).val + Δ*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hΔ : Δ ≠ 0) (hc : IsCoprime c Q)
    (hb : 8*s.natDegree ≤ m) (hk : m/8 ≤ k) :
    ((univ : Finset I).filter fun i =>
      m < 4*(monicGcdK (s*Q*(row (i,0)).val+c) (s*Q*Δ*C (s*Q*Δ).leadingCoeff⁻¹)).natDegree).card *
        qK K^(m/8) ≤ (monicDivisorsK (s*Δ)).card * Fintype.card I := by
  let H := s*Q*Δ*C (s*Q*Δ).leadingCoeff⁻¹
  have hH : H.Monic := monic_mul_leadingCoeff_inv (mul_ne_zero (hs.mul hQ).ne_zero hΔ)
  let A := (univ : Finset I).filter fun i =>
    m < 4*(monicGcdK (s*Q*(row (i,0)).val+c) H).natDegree
  have hsub : (A ×ˢ (univ : Finset (degreeLT K m))).image row ⊆
      compactAxisGcdBad s Q Δ c m k := by
    intro U hU
    obtain ⟨⟨i,z⟩,hiz,rfl⟩ := mem_image.mp hU
    let g := monicGcdK (s*Q*(row (i,0)).val+c) H
    have hg : m < 4*g.natDegree := (mem_filter.mp (mem_product.mp hiz).1).2
    have hg' : g ∣ s*Q*(row (i,z)).val+c := by
      have hbase : g ∣ s*Q*(row (i,0)).val+c := monicGcdK_dvd_left (Or.inr hH.ne_zero)
      have hdir : g ∣ s*Δ := compact_axis_large_gcd_support hs hQ hΔ hc _
      rw [hrow, show s*Q*((row (i,0)).val+Δ*z.val)+c =
          (s*Q*(row (i,0)).val+c)+(s*Δ)*(Q*z.val) by ring]
      exact dvd_add hbase (hdir.trans (dvd_mul_right _ _))
    have hd : g ∣ monicGcdK (s*Q*(row (i,z)).val+c) H :=
      dvd_monicGcdK (Or.inr hH.ne_zero) hg' (monicGcdK_dvd_right (Or.inr hH.ne_zero))
    exact mem_filter.mpr ⟨mem_univ _, hg.trans_le
      (Nat.mul_le_mul_left 4 (natDegree_le_of_dvd hd (monicGcdK_monic _ _).ne_zero))⟩
  have hcard := (card_le_card hsub).trans (compact_axis_gcd_bad_bound k hs hQ hΔ hc hb)
  rw [card_image_of_injective _ row.injective, card_product, card_univ, card_degreeLTK] at hcard
  have hr : Fintype.card I * qK K^m = qK K^k := by
    have h := Fintype.card_congr row
    rwa [Fintype.card_prod, card_degreeLTK, card_monicDegK] at h
  have h := Nat.mul_le_mul_right (qK K^(m/8)) hcard
  rw [Nat.mul_assoc (monicDivisorsK (s*Δ)).card, ← pow_add, Nat.sub_add_cancel hk,
    ← hr, ← Nat.mul_assoc (monicDivisorsK (s*Δ)).card, mul_right_comm A.card] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos (Fintype.card_pos (α := K)) _)

section Actual

variable [CharP K 2] {r : ℕ} {h M : K[X]}

set_option maxHeartbeats 4000000 in
theorem compact_axis_gcd_bad_labels (row : CompactAxisRows K r k m)
    {Δ : degreeLT K r} (b : RayAxis Δ.val r)
    (hrow : ∀ i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hΔ : Δ.val ≠ 0) (hb : 8*s.natDegree ≤ m)
    (hk : m/8 ≤ k) (hM : M.Monic) (hc : IsCoprime (s^2*Q) M)
    (hsq : Squarefree Q) (hπ : IsCoprime Q b.val.1) (hh : IsCoprime Q h) :
    ((univ : Finset (degreeLT K (r-1))).filter fun i =>
      m < 4*(compactAxisGcd s Q h row Δ (b,M,i)).natDegree).card * qK K^(m/8) ≤
      (monicDivisorsK (s*Δ.val)).card * qK K^(r-1) := by
  have he : M*(compactAxisLift (s^2*Q) h M).2 = s^2*Q*(compactAxisLift (s^2*Q) h M).1+h := by
    simpa only [mul_zero,add_zero,zero_add] using (compact_axis_lift_gate hM hc h 0).1.symm
  have hunit : IsCoprime (Part32a.axisD (b.val.1*Q) (compactAxisLift (s^2*Q) h M).2) Q := by
    simpa only [longConductor,mul_zero,zero_add] using
      (longConductor_coprime 0 he hsq hπ hh).symm
  have ht := compact_axis_gcd_bad_rows (row Δ b) hrow hs hQ hΔ hunit hb hk
  rw [card_degreeLTK] at ht
  exact ht

end Actual

set_option maxHeartbeats 4000000 in
theorem compact_axis_divisor_mass {J L B : ℕ} {ρ : Fin J → ℕ} {F : K[X]}
    (hF : IsMonicOfDegree F L) (hρ : ∀ i, 0 < ρ i)
    (hB : ∀ i, L / ρ i ≤ B) (D : K[X]) :
    ‖axisDivisorCount ρ D F‖ ≤ (B:ℝ)^J := by
  let S := (axisTuples ρ D).filter fun p => (∏ i, p i) ∣ F
  let A := fun i => (monicIrredFinsetK K (ρ i)).filter fun P => P ∣ F
  have hSA : S ⊆ Fintype.piFinset A := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_filter.mpr ⟨(mem_filter.mp (Fintype.mem_piFinset.mp h1 i)).1,
      (dvd_prod_of_mem p (mem_univ i)).trans h2⟩
  have hA (i : Fin J) : (A i).card ≤ B := by
    refine (Part33a.card_irred_dvd_le hF.monic.ne_zero (hρ i)).trans ?_
    rw [hF.natDegree_eq]
    exact hB i
  have hS : S.card ≤ B^J := by
    refine (card_le_card hSA).trans ?_
    rw [Fintype.card_piFinset]
    simpa using (Finset.prod_le_prod (s := univ) (f := fun i => (A i).card)
      (g := fun _ => B) (fun i _ => hA i))
  rw [axisDivisorCount, sum_boole, Complex.norm_natCast]
  exact_mod_cast hS

set_option maxHeartbeats 4000000 in
theorem compact_axis_density_le_one {J : ℕ} (ρ : Fin J → ℕ) (D : K[X]) :
    compactWitnessDensity ρ D ≤ 1 := by
  have hq : 0 < (qK K : ℝ) := by exact_mod_cast (Fintype.card_pos (α := K))
  have h (i : Fin J) :
      ((monicIrredFinsetK K (ρ i)).filter (fun P => ¬ P ∣ D)).card ≤ qK K^(ρ i) := by
    refine (card_filter_le _ _).trans ?_
    unfold monicIrredFinsetK
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ, card_monicDegK]
  have hd : (axisTuples ρ D).card ≤ qK K^(∑ i, ρ i) := by
    rw [axisTuples, Fintype.card_piFinset, ← prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun i _ => h i)
  rw [compactWitnessDensity, div_le_one (pow_pos hq _)]
  exact_mod_cast hd

end
end SuperPolyChar2.Part63

end Part63CompactAxisGcd

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneGeometry. See entry for licenses and changes.
section Part64AxisOneGeometry
namespace SuperPolyChar2.Part64
open Polynomial GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
noncomputable local instance localFinite46x2 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite46x3 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem axisOne_shift_mem_degreeLT {p : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (hm : r + 2*m = a) (u : degreeLT K m) :
    p * u.val^2 ∈ degreeLT K a := by
  by_cases hu : u.val = 0
  · simp [hu]
  have hlt := natDegree_lt_of_mem_degreeLTK u.property hu
  apply mem_degreeLTK_of_natDegree_lt
  rw [natDegree_mul hp.ne_zero (pow_ne_zero 2 hu), hp.natDegree_eq, natDegree_pow]
  omega

set_option maxHeartbeats 4000000 in
theorem axisOne_monic_fiber_iff {p F G : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (hs : Squarefree p)
    (hm : r + 2*m = a) (hF : IsMonicOfDegree F a) (hG : IsMonicOfDegree G a) :
    axisD p F = axisD p G ↔ ∃ u : degreeLT K m, F = G + p * u.val^2 := by
  rw [axisD_fiber_iff hs]
  constructor
  · rintro ⟨u,hu⟩
    have hmemb : u ∈ degreeLT K m := by
      by_cases h0 : u = 0
      · simp [h0]
      have he : F-G = p * u^2 := by rw [hu, add_sub_cancel_left]
      have ha : a ≠ 0 := by
        intro ha
        rw [ha] at hF hG
        rw [isMonicOfDegree_zero_iff.mp hF, isMonicOfDegree_zero_iff.mp hG,
          sub_self] at he
        exact mul_ne_zero hp.ne_zero (pow_ne_zero 2 h0) he.symm
      have hlt := hF.natDegree_sub_lt ha hG
      rw [he, natDegree_mul hp.ne_zero (pow_ne_zero 2 h0), hp.natDegree_eq,
        natDegree_pow] at hlt
      exact mem_degreeLTK_of_natDegree_lt (by omega)
    exact ⟨⟨u,hmemb⟩,hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨u.val,hu⟩

set_option maxHeartbeats 4000000 in
private theorem split_additive_box {Z W C : Type*} [AddCommGroup Z] [AddCommGroup W]
    [Fintype Z] [Fintype W] [Fintype C] (f : W →+ Z) (hf : Function.Injective f)
    (hcard : Fintype.card C * Fintype.card W = Fintype.card Z) :
    ∃ s : C → Z, ∃ e : C × W ≃ Z, ∀ c w, e (c,w) = s c + f w := by
  classical
  let H := f.range
  let q : Z →+ Z ⧸ H := QuotientAddGroup.mk' H
  have hq : Function.Surjective q := QuotientAddGroup.mk'_surjective H
  choose rep hrep using hq
  have hz (w : W) : q (f w) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (show f w ∈ H from ⟨w,rfl⟩)
  let φ : (Z ⧸ H) × W → Z := fun z => rep z.1 + f z.2
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ h
      change rep i + f u = rep j + f v at h
      have hij := congrArg q h
      rw [map_add, map_add, hrep, hrep, hz, hz, add_zero, add_zero] at hij
      subst j
      exact Prod.ext rfl (hf (add_left_cancel h))
    · intro z
      have hh : z - rep (q z) ∈ H := by
        apply (QuotientAddGroup.eq_zero_iff _).mp
        change q (z - rep (q z)) = 0
        rw [map_sub, hrep, sub_self]
      obtain ⟨w,hw⟩ := hh
      refine ⟨(q z,w), ?_⟩
      change rep (q z) + f w = z
      rw [hw, add_comm, sub_add_cancel]
  let _ : Fintype (Z ⧸ H) := Fintype.ofSurjective q (QuotientAddGroup.mk'_surjective H)
  let e₀ := Equiv.ofBijective φ hφ
  have hcount := Fintype.card_congr e₀
  rw [Fintype.card_prod] at hcount
  have hc : Fintype.card C = Fintype.card (Z ⧸ H) :=
    Nat.eq_of_mul_eq_mul_right Fintype.card_pos (hcard.trans hcount.symm)
  let k := Fintype.equivOfCardEq hc
  refine ⟨rep ∘ k, (k.prodCongr (Equiv.refl W)).trans e₀, ?_⟩
  intro c w
  rfl

set_option maxHeartbeats 4000000 in
theorem axisOne_matched_product {p t : K[X]} {r a m : ℕ}
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hΔ : axisDet p t ≠ 0) (hm : r + 2*m = a) :
    ∃ base : degreeLT K r → MonicDegK K a,
      ∃ e : degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K a,
      ∀ g u v,
        (e (g,u,v)).val = (base g).val + (t * u.val^2 + p * v.val^2) ∧
        axisD p (e (g,u,v)).val = axisD p (base g).val + axisDet p t * u.val ∧
        axisD t (e (g,u,v)).val = axisD t (base g).val + axisDet p t * v.val := by
  let _ := fintypeDegreeLTK K r
  let _ := fintypeDegreeLTK K m
  let _ := fintypeDegreeLTK K a
  let f : degreeLT K m × degreeLT K m →+ degreeLT K a := {
    toFun := fun uv => ⟨t * uv.1.val^2 + p * uv.2.val^2,
      (degreeLT K a).add_mem (axisOne_shift_mem_degreeLT ht hm uv.1)
        (axisOne_shift_mem_degreeLT hp hm uv.2)⟩
    map_zero' := by
      apply Subtype.ext
      change t * (0 : K[X])^2 + p * (0 : K[X])^2 = 0
      simp
    map_add' := by
      rintro ⟨u,v⟩ ⟨s,w⟩
      apply Subtype.ext
      change t * (u.val+s.val)^2 + p * (v.val+w.val)^2 =
        (t * u.val^2 + p * v.val^2) + (t * s.val^2 + p * w.val^2)
      rw [CharTwo.add_sq, CharTwo.add_sq]
      ring }
  have hf : Function.Injective f := by
    rintro ⟨u,v⟩ ⟨s,w⟩ huv
    have eq := congrArg Subtype.val huv
    change t * u.val^2 + p * v.val^2 = t * s.val^2 + p * w.val^2 at eq
    have h₁ := axisD_pair_translate p t 0 u.val v.val
    have h₂ := axisD_pair_translate p t 0 s.val w.val
    dsimp only at h₁ h₂
    rw [eq] at h₁
    exact Prod.ext
      (Subtype.ext (mul_left_cancel₀ hΔ (add_left_cancel (h₁.1.symm.trans h₂.1))))
      (Subtype.ext (mul_left_cancel₀ hΔ (add_left_cancel (h₁.2.symm.trans h₂.2))))
  have hc : Fintype.card (degreeLT K r) *
      Fintype.card (degreeLT K m × degreeLT K m) = Fintype.card (degreeLT K a) := by
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, card_degreeLTK,
      ← pow_add, ← pow_add, show r + (m + m) = a by omega]
  obtain ⟨s,e,he⟩ := split_additive_box f hf hc
  let ψ := degreeLTEquivMonicDegK K a
  refine ⟨ψ ∘ s, e.trans ψ, ?_⟩
  intro g u v
  simp only [Function.comp_apply, Equiv.trans_apply]
  have hrow : (ψ (e (g,(u,v)))).val = (ψ (s g)).val + (t * u.val^2 + p * v.val^2) := by
    rw [he]
    change X^a + ((s g).val + (t * u.val^2 + p * v.val^2)) = (X^a + (s g).val) + _
    rw [add_assoc]
  rw [hrow]
  exact ⟨rfl, axisD_pair_translate p t (ψ (s g)).val u.val v.val⟩

set_option maxHeartbeats 4000000 in
theorem axisOne_projection_mem {p F : K[X]} {r a k : ℕ}
    (hp : IsMonicOfDegree p r) (hF : IsMonicOfDegree F a) (hk : r+a=2*k) :
    axisD p F ∈ degreeLT K k := by
  by_cases hn : axisD p F = 0
  · simp [hn]
  have hd := degree_derivative_lt (mul_ne_zero hp.ne_zero hF.ne_zero)
  rw [derivative_eq_split1K_sq] at hd
  change ((axisD p F)^2).degree < (p*F).degree at hd
  rw [degree_eq_natDegree (pow_ne_zero 2 hn), natDegree_pow,
    degree_eq_natDegree (mul_ne_zero hp.ne_zero hF.ne_zero),
    (hp.mul hF).natDegree_eq, Nat.cast_lt] at hd
  exact mem_degreeLTK_of_natDegree_lt (by omega)

set_option maxHeartbeats 4000000 in
theorem axisOne_matched_row_equiv {p t : K[X]} {r a m k : ℕ}
    (hp : IsMonicOfDegree p r) (hs : Squarefree p)
    (hm : r + 2*m = a) (hk : r + a = 2*k)
    (base : degreeLT K r → MonicDegK K a)
    (e : degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K a)
    (he : ∀ g u v, (e (g,u,v)).val = (base g).val + (t * u.val^2 + p * v.val^2)) :
    ∃ row : degreeLT K r × degreeLT K m ≃ degreeLT K k,
      ∀ g u, (row (g,u)).val = axisD p (base g).val + axisDet p t * u.val := by
  let F (z : degreeLT K r × degreeLT K m) := e (z.1, z.2, 0)
  have hF (z) : IsMonicOfDegree (F z).val a := ⟨(F z).property.2, (F z).property.1⟩
  have hrow (z) : axisD p (F z).val ∈ degreeLT K k :=
    axisOne_projection_mem hp (hF z) hk
  let R : degreeLT K r × degreeLT K m → degreeLT K k :=
    fun z => ⟨axisD p (F z).val,hrow z⟩
  have hi : Function.Injective R := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have hD : axisD p (F (i,u)).val = axisD p (F (j,v)).val := congrArg Subtype.val h
    obtain ⟨w,hw⟩ := (axisOne_monic_fiber_iff hp hs hm (hF (i,u)) (hF (j,v))).mp hD
    have hmatch : e (i,u,0) = e (j,v,w) := by
      apply Subtype.ext
      change (e (i,u,0)).val = (e (j,v,0)).val + p * w.val^2 at hw
      rw [hw, he, he]
      simp [add_assoc]
    have hij := e.injective hmatch
    exact Prod.ext (Prod.mk.inj hij).1 (Prod.mk.inj (Prod.mk.inj hij).2).1
  have hcard : Fintype.card (degreeLT K r × degreeLT K m) =
      Fintype.card (degreeLT K k) := by
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, card_degreeLTK,
      ← pow_add, show r+m=k by omega]
  refine ⟨Equiv.ofBijective R ((Fintype.bijective_iff_injective_and_card R).mpr ⟨hi,hcard⟩), ?_⟩
  intro g u
  change axisD p (e (g,u,0)).val = _
  rw [he]
  exact (axisD_pair_translate p t (base g).val u.val (0 : degreeLT K m).val).1

set_option maxHeartbeats 4000000 in
theorem axisOne_matched_projections {p t : K[X]} {r a m k : ℕ}
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hsp : Squarefree p) (hst : Squarefree t) (hΔ : axisDet p t ≠ 0)
    (hm : r + 2*m = a) (hk : r + a = 2*k) :
    ∃ base : degreeLT K r → MonicDegK K a,
      ∃ e : degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K a,
      ∃ row col : degreeLT K r × degreeLT K m ≃ degreeLT K k,
      ∀ l u v,
        (e (l,u,v)).val = (base l).val + (t * u.val^2 + p * v.val^2) ∧
        axisD p (e (l,u,v)).val = (row (l,u)).val ∧
        axisD t (e (l,u,v)).val = (col (l,v)).val ∧
        (row (l,u)).val = axisD p (base l).val + axisDet p t * u.val ∧
        (col (l,v)).val = axisD t (base l).val + axisDet p t * v.val := by
  obtain ⟨base,e,he⟩ := axisOne_matched_product hp ht hΔ hm
  obtain ⟨row,hrow⟩ := axisOne_matched_row_equiv (t := t) hp hsp hm hk base e
    (fun l u v => (he l u v).1)
  let e' := ((Equiv.refl (degreeLT K r)).prodCongr
    (Equiv.prodComm (degreeLT K m) (degreeLT K m))).trans e
  obtain ⟨col,hcol⟩ := axisOne_matched_row_equiv (t := p) ht hst hm hk base e'
    (fun l u v => (he l v u).1.trans (congrArg ((base l).val + ·) (add_comm _ _)))
  refine ⟨base,e,row,col,?_⟩
  intro l u v
  have hx := hcol l v
  rw [axisDet_symm t p] at hx
  exact ⟨(he l u v).1, (he l u v).2.1.trans (hrow l u).symm,
    (he l u v).2.2.trans hx.symm, hrow l u, hx⟩

set_option maxHeartbeats 4000000 in
theorem axisOne_matched_card (K : Type*) [Field K] [Fintype K] {r a m : ℕ}
    (hm : r+2*m=a) :
    Fintype.card (degreeLT K r) = qK K^r ∧
      Fintype.card (degreeLT K r × degreeLT K m × degreeLT K m) = qK K^a := by
  simp only [Fintype.card_prod,card_degreeLTK]
  rw [←pow_add,←pow_add, ←hm, two_mul]
  simp

omit [Fintype K] [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem axisOne_lift_stats {D M h : K[X]} {d a e : ℕ}
    (hD : IsMonicOfDegree D d) (hM : IsMonicOfDegree M e) (hc : IsCoprime D M)
    (hh : IsMonicOfDegree h (d+e+a+1)) :
    (compactAxisLift D h M).1.degree < M.degree ∧
    M*(compactAxisLift D h M).2 = D*(compactAxisLift D h M).1+h ∧
    IsMonicOfDegree (compactAxisLift D h M).2 (d+a+1) := by
  obtain ⟨ha,hb,_⟩ := compact_axis_lift_stats (h:=h) hD.monic hM hc
    (u:=a+2) (by rw [degree_eq_natDegree hh.ne_zero,hh.natDegree_eq,hD.natDegree_eq,
      Nat.cast_lt]; omega)
  refine ⟨ha,hb,?_⟩
  let A := (compactAxisLift D h M).1
  let B := (compactAxisLift D h M).2
  have hsmall : (D*A).degree < h.degree := by
    by_cases hiz : A = 0
    · simpa only [hiz,mul_zero,degree_zero] using bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hh.ne_zero)
    have ha' : A.natDegree < e := by
      change A.degree < M.degree at ha
      rwa [degree_eq_natDegree hiz, degree_eq_natDegree hM.ne_zero, hM.natDegree_eq, Nat.cast_lt] at ha
    rw [degree_eq_natDegree (mul_ne_zero hD.ne_zero hiz), natDegree_mul hD.ne_zero hiz,
      hD.natDegree_eq, degree_eq_natDegree hh.ne_zero, hh.natDegree_eq, Nat.cast_lt]
    omega
  have hp : (D*A+h).Monic := by rw [add_comm]; exact hh.monic.add_of_left hsmall
  have hpb : (M*B).Monic := hb ▸ hp
  have hBm : B.Monic := by
    change (M*B).Monic at hpb
    rw [Monic,leadingCoeff_mul,hM.monic.leadingCoeff,one_mul] at hpb
    exact hpb
  have hd : (M*B).natDegree = d+e+a+1 := by
    rw [hb, add_comm, natDegree_add_eq_left_of_degree_lt hsmall,hh.natDegree_eq]
  have hm := hM.monic.natDegree_mul hBm
  rw [hd,hM.natDegree_eq] at hm
  change IsMonicOfDegree B _
  exact ⟨by omega,hBm⟩

set_option maxHeartbeats 4000000 in
theorem axisOne_conductor_degree {π s Q b : K[X]} {r a k : ℕ}
    (hs : s.Monic) (hQ : Q.Monic) (hπ : IsMonicOfDegree π r)
    (hb : IsMonicOfDegree b (2*s.natDegree+Q.natDegree+a+1))
    (hk : r+a=2*k) (U : degreeLT K k) :
    IsMonicOfDegree (longConductor π s Q b U.val) (s.natDegree+Q.natDegree+k) := by
  let L := s.natDegree+Q.natDegree+k
  have hπQ := hπ.monic.mul hQ
  have hd : (π*Q*b).natDegree = 2*L+1 := by
    rw [hπQ.natDegree_mul hb.monic, hπ.monic.natDegree_mul hQ,
      hπ.natDegree_eq,hb.natDegree_eq]
    unfold L
    omega
  have hv' := axisD_monic_and_deg_of_odd_prod hπQ hb.monic hd
  have hv : IsMonicOfDegree (axisD (π*Q) b) L := ⟨hv'.2.1,hv'.1⟩
  have hu : (s*Q*U.val).degree < (axisD (π*Q) b).degree := by
    by_cases hU : U.val = 0
    · simpa [hU] using bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hv.ne_zero)
    have hu₀ := natDegree_lt_of_mem_degreeLTK U.property hU
    rw [degree_eq_natDegree (mul_ne_zero (hs.mul hQ).ne_zero hU),
      natDegree_mul (hs.mul hQ).ne_zero hU, hs.natDegree_mul hQ, degree_eq_natDegree hv.ne_zero, hv.natDegree_eq, Nat.cast_lt]
    unfold L
    omega
  unfold longConductor
  rw [add_comm]
  exact ⟨(natDegree_add_eq_left_of_degree_lt hu).trans hv.natDegree_eq,
    hv.monic.add_of_left hu⟩

set_option maxHeartbeats 4000000 in
theorem axisOne_ray_length {d e a n r m k b g j : ℕ}
    (hn : d+e+a+1=n) (hm : r+2*m=a) (hk : r+a=2*k)
    (hj : j< r) (hb : 2*b≤ d) (hg : g≤ d-b+j) :
    1≤ r-j ∧ (d-b+j-g)+(r-j)+m=k+d-b-g ∧
    2*((d:ℤ)-(b:ℤ)+(r:ℤ)-(g:ℤ)-(m:ℤ)) =
      3*(d:ℤ)+(e:ℤ)-(n:ℤ)+1+3*(r:ℤ)-2*(b:ℤ)-2*(g:ℤ) := by
  omega

set_option maxHeartbeats 4000000 in
theorem axisOne_exponent_cancellation (n d e a r m b : ℤ)
    (hn : d+e+a+1=n) (hm : r+2*m=a) :
    (3*d-e-n+1-r)-2*b+2*max 0 (r+e-(d-2*b)) =
      max ((3*d-e-n+1-r)-2*b) (-2*m+2*b) := by
  by_cases h : 0 ≤ r+e-(d-2*b)
  · rw [max_eq_right h, max_eq_right (by omega)]
    omega
  · rw [max_eq_left (by omega),max_eq_left (by omega)]
    omega

set_option maxHeartbeats 4000000 in
theorem axisOne_axis_exists (n d e s : ℤ)
    (hs : 1≤ s) (hde : e≤ d) (hw : 4*s+5≤ n-2*d) :
    ∃ r m : ℤ, s≤ r ∧ n-1-d-e-r=2*m ∧ s≤ m ∧
      3*d-e-n+1-r≤-s ∧ r≤ n-1-d-e-2*s := by
  let a := n-1-d-e
  let g := max 0 (3*d-e-n+1)
  let x := g+s
  let z := (a-x) % 2
  have hz₀ : 0≤ z := Int.emod_nonneg _ (by decide)
  have hz₂ : z<2 := Int.emod_lt_of_pos _ (by decide)
  have he : a-x=2*((a-x)/2)+z := by dsimp [z]; omega
  have hg₀ : 0≤ g := le_max_left _ _
  have hg₁ : 3*d-e-n+1≤ g := le_max_right _ _
  have hg₂ : g≤ a-(4*s+2) := by
    apply max_le
    · unfold a
      omega
    · unfold a
      omega
  refine ⟨x+z,(a-x)/2,?_⟩
  dsimp [a,x] at *
  omega

set_option maxHeartbeats 4000000 in
theorem axisOne_bucket_exponent {d b e r m n z t : ℕ}
    (ht : t+2*b=d) (hm : r+2*m+d+e+1=n)
    (hb : 2*b≤ z) (hzm : z≤ m) (hgap : 3*d+z+1≤ e+n+r) :
    d+(r+e-t)+z/2≤ b+e+r+m := by
  by_cases h : t≤ r+e
  · omega
  · omega

set_option maxHeartbeats 4000000 in
theorem axisOne_conductor_rebase (π s Q b u z : K[X]) :
    longConductor π s Q (b+s^2*Q*z) (u+axisD π z) =
      longConductor π s Q b u := by
  have hz : axisD (π*Q) (s^2*Q*z) = s*Q*axisD π z := by
    simpa only [longConductor,add_zero,axisD_add,mul_zero,zero_add,show axisD (π*Q) 0 = 0 by
      simp [axisD]] using (longConductor_eq_axisD π s Q 0 z).symm
  unfold longConductor
  rw [axisD_add,hz,mul_add]
  have he := add_self_polyK (s*Q*axisD π z)
  linear_combination he

end
end SuperPolyChar2.Part64

end Part64AxisOneGeometry

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneRayVariance. See entry for licenses and changes.
section Part64AxisOneRayVariance
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part63
open scoped Classical
noncomputable local instance localFinite46x4 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite46x5 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
private theorem variance_q_pos (K : Type*) [Field K] [Fintype K] :
    0 < (qK K : ℝ) := by
  exact_mod_cast (show 0 < qK K from Fintype.card_pos)

set_option maxHeartbeats 4000000 in
theorem axisOne_bucket_scale {q C p N Y : ℝ} (d b l r m ν : ℕ)
    (hq : 0 < q) (hN : 0 < N) (hp : 0 < p)
    (hY : Y ≤ q^r *
        (C * q^(ν + d + r) / q^(b+m) * ((b+r : ℕ) : ℝ))) :
    Y / (N^2 * q^r * q^l * p^2) ≤
      ((q^r / N)^2 * ((b+r : ℕ) : ℝ) * C / p^2) * (q^(d+ν) / q^(b+l+r+m)) := by
  refine (div_le_div_of_nonneg_right hY (by positivity : 0 ≤ N^2 * q^r * q^l * p^2)).trans_eq ?_
  simp only [pow_add]
  field_simp

set_option maxHeartbeats 4000000 in
theorem axisOne_bucket_exponent_aux {d b l r m n s D : ℕ}
    (hD : D + 2*b = d) (hm : 2*m + d + l + r + 1 = n)
    (hsmall : 2*b ≤ s) (hmLower : s ≤ m) (hgap : 3*d+s+1≤ l+n+r) :
    d + (r+l-D) + s/2 ≤ b+l+r+m := by
  exact axisOne_bucket_exponent (n:=n) hD (by omega) hsmall hmLower hgap

variable [CharP K 2]

structure AxisOneRayBucket (s Q h Δ g : K[X]) (r k m l t : ℕ) (Γ : Type*)
    (S : Finset (RayLabel Δ r Γ)) (E : RayLabel Δ r Γ → ℂ) (C₀ : ℝ) where
  R : K[X]
  c : K
  δ : ℕ
  w : ℕ
  hR : R.Monic
  hg : g.Monic
  hδ : Δ.natDegree + δ = r
  hmod : g * R = s * Q * Δ * C c
  hlen : t+w = R.natDegree + m + δ
  row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k)
  hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val
  a : K[X] → K[X]
  e : K[X] → K[X]
  label : RayLabel Δ r Γ → ResidualRay R δ
  hm : ∀ i ∈ S, IsMonicOfDegree i.2.1 l
  hc : ∀ i ∈ S, IsCoprime i.1.val.1 i.2.1
  hπ : ∀ i ∈ S, IsCoprime Q i.1.val.1
  hlift : ∀ i ∈ S, i.2.1 * e i.2.1 = s^2 * Q * a i.2.1 + h
  hlabel : ∀ i ∈ S, ∃ P : MonicDegK K (t+w),
    longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val = g * P.val ∧
    axisRayData R δ P = ((label i).1.val,(label i).2)
  I : Finset (RayChar (ResidualRay R δ))
  A : RayChar (ResidualRay R δ) → ℂ
  U : ℝ
  hn : ∀ χ ∈ I, χ ≠ 1
  hA : ∀ χ ∈ I, ‖A χ‖ ≤ U
  hU : U^2 ≤ C₀ * (qK K : ℝ)^t
  hE : ∀ i ∈ S, E i =
    (∑ χ ∈ I, (A χ * residualSum w χ) * star (charVal χ (label i))) /
      ((qK K : ℂ)^m * Nat.card (ResidualRay R δ))

namespace AxisOneRayBucket
variable {s Q h Δ g : K[X]} {r k m l t d b : ℕ} {Γ : Type*}
  {S : Finset (RayLabel Δ r Γ)} {E : RayLabel Δ r Γ → ℂ} {C₀ : ℝ}

set_option maxHeartbeats 4000000 in
theorem gcd_dvd (B : AxisOneRayBucket s Q h Δ g r k m l t Γ S E C₀)
    (hsq : Squarefree Q) (hh : IsCoprime Q h) (hne : S.Nonempty) :
    g ∣ s * Δ := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨P,hP,_⟩ := B.hlabel i hi
  have hcop := longConductor_coprime (B.row i.1 (i.2.2,0)).val
    (B.hlift i hi) hsq (B.hπ i hi) hh
  rw [hP] at hcop
  have hu : IsUnit (C B.c) := by
    have hne' : s * Q * Δ * C B.c ≠ 0 := by
      rw [← B.hmod]
      exact (B.hg.mul B.hR).ne_zero
    have hc : B.c ≠ 0 := fun e => hne' (by rw [e, map_zero, mul_zero])
    exact (isUnit_iff_ne_zero.mpr hc).map C
  have hd : g ∣ s * Q * Δ * C B.c := ⟨B.R, B.hmod.symm⟩
  rw [hu.dvd_mul_right, mul_right_comm] at hd
  exact hcop.of_mul_right_left.symm.dvd_of_dvd_mul_right hd

set_option maxHeartbeats 4000000 in
theorem degree_budget (B : AxisOneRayBucket s Q h Δ g r k m l t Γ S E C₀)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d) :
    t+B.w + g.natDegree + b = d + r + m := by
  have hne : s * Q * Δ * C B.c ≠ 0 := by
    rw [← B.hmod]
    exact (B.hg.mul B.hR).ne_zero
  obtain ⟨h₀,hc⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨h₁,hΔ⟩ := mul_ne_zero_iff.mp h₀
  obtain ⟨hs,hQ⟩ := mul_ne_zero_iff.mp h₁
  have he := congrArg Polynomial.natDegree B.hmod
  rw [natDegree_mul B.hg.ne_zero B.hR.ne_zero, natDegree_mul h₀ hc,
    natDegree_mul h₁ hΔ, natDegree_mul hs hQ, natDegree_C] at he
  have hδ := B.hδ
  have hl := B.hlen
  omega

set_option maxHeartbeats 4000000 in
theorem variance (B : AxisOneRayBucket s Q h Δ g r k m l t Γ S E C₀)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d) :
    (∑ i ∈ S, ‖E i‖^2) ≤
      C₀ * (qK K : ℝ)^((r+l-Q.natDegree) + d + r) / (qK K : ℝ)^(b+m)
        * (1 / (qK K : ℝ)^g.natDegree) := by
  let := residualRayFintype B.hR B.δ
  have hsize (y : ResidualRay B.R B.δ) :
      (S.filter (fun i => B.label i = y)).card ≤ Fintype.card K ^ (r+l-Q.natDegree) := by
    let T := S.filter (fun i => B.label i = y)
    have hmemb (i : ↥T) := (mem_filter.mp i.property)
    choose Y hY using fun i : ↥T => B.hlabel i.val (hmemb i).1
    refine rayLabel_bucket_card_le B.row B.hrow B.a B.e T Y (y.1.val, y.2)
      hs B.hR.ne_zero B.hlen B.hmod hsq hh (fun i => B.hm i.val (hmemb i).1)
      (fun i => B.hc i.val (hmemb i).1) (fun i => B.hlift i.val (hmemb i).1)
      (fun i => (hY i).1) ?_
    intro i
    rw [(hY i).2, (hmemb i).2]
  have h1 := residual_bucket_normalized B.hR B.w m S B.label B.I B.hn B.A _ B.U hsize B.hA
  have hq := variance_q_pos K
  refine (le_of_eq ?_).trans (h1.trans ?_)
  · apply sum_congr rfl
    intro i hi
    rw [B.hE i hi, Nat.card_eq_fintype_card]
  rw [Nat.cast_pow]
  change ((qK K : ℝ)^(r+l-Q.natDegree) * _ * _) / _ ≤ _
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left B.hU (pow_pos hq _).le) (pow_pos hq B.w).le)
    (sq_nonneg _)).trans_eq ?_
  rw [div_mul_div_comm, mul_one]
  have hdeg := B.degree_budget hb hD
  generalize (r+l-Q.natDegree) = ν
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have he : ν+t+B.w+(b+m)+g.natDegree=ν+d+r+m+m := by omega
  calc
    _ = C₀ * (qK K : ℝ)^(ν+t+B.w+(b+m)+g.natDegree) := by simp only [pow_add]; ring
    _ = _ := by rw [he]; simp only [pow_add]; ring

end AxisOneRayBucket

section Joint
variable {s Q h : K[X]} {r k m l t d b : ℕ} {Γ : Type*} {C₀ p : ℝ}

set_option maxHeartbeats 4000000 in
theorem axisOne_joint_ray_bucket_variance
    (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (g : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (E : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → ℂ)
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (g Δ),
      AxisOneRayBucket s Q h Δ.val a r k m l t Γ
        ((S Δ).filter fun i => g Δ i = a) (E Δ) C₀)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hC : 0 ≤ C₀) (hI : 0 < Iq K r) (hp : 0 < p) :
    (∑ Δ, ∑ i ∈ S Δ, ‖E Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l * p^2) ≤
      (((qK K : ℝ)^r / Iq K r)^2 * ((b+r : ℕ) : ℝ) * C₀ / p^2) *
        ((qK K : ℝ)^(d+(r+l-Q.natDegree)) / (qK K : ℝ)^(b+l+r+m)) := by
  have hq := variance_q_pos K
  have hI' : 0 < (Iq K r : ℝ) := by exact_mod_cast hI
  refine axisOne_bucket_scale (C := C₀) d b l r m (r+l-Q.natDegree) hq hI' hp ?_
  refine joint_bucket_sum_le (b := b) S g E _ (by positivity) ?_ ?_
  · intro Δ i hi
    let B := data Δ (g Δ i) (mem_image_of_mem _ hi)
    have hd := B.gcd_dvd hsq hh ⟨i, mem_filter.mpr ⟨hi,rfl⟩⟩
    have hne : s * Q * Δ.val * C B.c ≠ 0 := by
      rw [← B.hmod]
      exact (B.hg.mul B.hR).ne_zero
    have hz := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1).2
    have hs' := (mul_ne_zero_iff.mp hs).1
    have hle := natDegree_le_of_dvd hd (mul_ne_zero hs' hz)
    rw [natDegree_mul hs' hz, hb] at hle
    exact ⟨B.hg, hle.trans_lt (Nat.add_lt_add_left
      (natDegree_lt_of_mem_degreeLTK Δ.property hz) _)⟩
  · exact fun Δ a ha => (data Δ a ha).variance hs hsq hh hb hD

set_option maxHeartbeats 4000000 in
theorem axisOne_joint_ray_bucket_variance_saving
    (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (g : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (E : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → ℂ)
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (g Δ),
      AxisOneRayBucket s Q h Δ.val a r k m l t Γ
        ((S Δ).filter fun i => g Δ i = a) (E Δ) C₀)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hC : 0 ≤ C₀) (hI : 0 < Iq K r) (hp : 0 < p)
    (n z : ℕ) (hm : 2*m + d + l + r + 1 = n)
    (hsmall : 2*b ≤ z) (hmLower : z ≤ m) (hgap : 3*d+z+1≤ l+n+r) :
    (∑ Δ, ∑ i ∈ S Δ, ‖E Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l * p^2) ≤
      (((qK K : ℝ)^r / Iq K r)^2 * ((b+r : ℕ) : ℝ) * C₀ / p^2) / (qK K : ℝ)^(z/2) := by
  refine (axisOne_joint_ray_bucket_variance S g E data hs hsq hh hb hD hC hI hp).trans ?_
  rw [div_eq_mul_one_div _ ((qK K : ℝ)^(z/2))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hq := variance_q_pos K
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  have hq1 : 1 ≤ (qK K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  exact pow_le_pow_right₀ hq1 (axisOne_bucket_exponent_aux hD hm hsmall hmLower hgap)

end Joint

end SuperPolyChar2.Part64

end Part64AxisOneRayVariance

-- Adapted for this bundle from SuperPolyChar2.Part64AxisOneBessel. See entry for licenses and changes.
section Part64AxisOneBessel
namespace SuperPolyChar2.Part64
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part32a Part63
open Part36b1b GoldbachF2tExp2CorrAux.Part29b Part53RayPrime Part53RayEuler Part53RayPolynomial Part53RaySeries
open scoped Classical
noncomputable section
noncomputable local instance localFinite46x6 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance localFinite46x7 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s Q h Δ g : K[X]} {J t w m δ r k l d b n z : ℕ} {Γ : Type*}

structure AxisOneBandGeometry (s Q h Δ g : K[X]) (r k m l t : ℕ) (Γ : Type*)
    (S : Finset (RayLabel Δ r Γ)) where
  R : K[X]
  c : K
  δ : ℕ
  w : ℕ
  hR : R.Monic
  hg : g.Monic
  hδ : Δ.natDegree + δ = r
  hmod : g * R = s * Q * Δ * C c
  hlen : t+w = R.natDegree + m + δ
  row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k)
  hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val
  a : K[X] → K[X]
  e : K[X] → K[X]
  hm : ∀ i ∈ S, IsMonicOfDegree i.2.1 l
  hc : ∀ i ∈ S, IsCoprime i.1.val.1 i.2.1
  hπ : ∀ i ∈ S, ¬ i.1.val.1 ∣ s^2 * Q * h
  hM : ∀ i ∈ S, IsCoprime (s^2 * Q * i.2.1) h
  hlift : ∀ i ∈ S, i.2.1 * e i.2.1 = s^2 * Q * a i.2.1 + h
  quotient : ∀ i ∈ S, ∃ P : ResidualMonic R (t+w),
    longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val = g * P.val.val

namespace AxisOneBandGeometry
variable {S : Finset (RayLabel Δ r Γ)}

set_option maxHeartbeats 4000000 in
def error (B : AxisOneBandGeometry s Q h Δ g r k m l t Γ S)
    (ρ : Fin J → ℕ) (i : RayLabel Δ r Γ) : ℂ :=
  (∑ z : degreeLT K m, axisDivisorCount ρ (s * Q * Δ)
    (longConductor i.1.val.1 s Q (B.e i.2.1) (B.row i.1 (i.2.2,z)).val)) /
      (qK K : ℂ)^m - compactAxisPrincipal ρ (s * Q * Δ) B.R B.δ m B.w

set_option maxHeartbeats 4000000 in
theorem hayes_budget (B : AxisOneBandGeometry s Q h Δ g r k m l t Γ S)
    (_hr : 0 < r) (hd : d+r ≤ t) (hD : Q.natDegree + 2*s.natDegree = d)
    {v : ℕ} (hv : t < 2*(J*v)) :
    (B.R.natDegree : ℝ) + B.δ + 1 + (s*Q*Δ).natDegree ≤ (4*(J:ℝ))*v := by
  have hn : s * Q * Δ * C B.c ≠ 0 := by rw [← B.hmod]; exact (B.hg.mul B.hR).ne_zero
  obtain ⟨hn',hc⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hsQ,hΔ⟩ := mul_ne_zero_iff.mp hn'
  obtain ⟨hs,hQ⟩ := mul_ne_zero_iff.mp hsQ
  have he := congrArg natDegree B.hmod
  rw [natDegree_mul B.hg.ne_zero B.hR.ne_zero, natDegree_mul hn' hc, natDegree_C] at he
  have hf : (s * Q * Δ).natDegree = s.natDegree + Q.natDegree + Δ.natDegree := by
    rw [natDegree_mul hsQ hΔ, natDegree_mul hs hQ]
  have hδ := B.hδ
  have hnum : B.R.natDegree + B.δ + 1 + (s*Q*Δ).natDegree ≤ 4*(J*v) := by omega
  rw [mul_assoc (4:ℝ) (J:ℝ) (v:ℝ)]
  exact_mod_cast hnum

set_option maxHeartbeats 4000000 in
def toAxisOneRayBucket (B : AxisOneBandGeometry s Q h Δ g r k m l t Γ S)
    (H : HayesSqrtRoots K) (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t)
    (hρ : ∀ i, 0 < ρ i ∧ t < 2*(J*ρ i))
    (hr : 0 < r) (hd : d+r ≤ t) (hD : Q.natDegree + 2*s.natDegree = d) :
    AxisOneRayBucket s Q h Δ g r k m l t Γ S (B.error ρ) (((4*(J:ℝ))^J)^2) := by
  letI := residualRayFintype B.hR B.δ
  letI := axisDualFintype (ResidualRay B.R B.δ)
  let y (i : RayLabel Δ r Γ) : ResidualRay B.R B.δ :=
    if hi : i ∈ S then residualPoint B.δ (B.quotient i hi).choose else 1
  have hl (i) (hi : i ∈ S) :
      ∃ P : MonicDegK K (t+B.w),
        longConductor i.1.val.1 s Q (B.e i.2.1) (B.row i.1 (i.2.2,0)).val = g * P.val ∧
        axisRayData B.R B.δ P = ((y i).1.val,(y i).2) := by
    refine ⟨(B.quotient i hi).choose.val, (B.quotient i hi).choose_spec, ?_⟩
    unfold y
    rw [dite_eq_left hi]
    rfl
  refine {
    R := B.R, c := B.c, δ := B.δ, w := B.w, hR := B.hR, hg := B.hg, hδ := B.hδ,
    hmod := B.hmod, hlen := B.hlen, row := B.row, hrow := B.hrow,
    a := B.a, e := B.e, label := y, hm := B.hm, hc := B.hc, hπ := ?_,
    hlift := B.hlift, hlabel := hl, I := univ.erase 1, hn := fun _ hχ => (mem_erase.mp hχ).1,
    A := hayesWitness ρ (s * Q * Δ), U := (4*(J:ℝ))^J * (Real.sqrt (qK K))^t,
    hA := ?_, hU := ?_, hE := ?_ }
  · intro i hi
    have hπ := i.1.property.2.1.coprime_iff_not_dvd.mpr (B.hπ i hi)
    exact hπ.of_mul_right_left.of_mul_right_right.symm
  · intro χ hχ
    have hn : s * Q * Δ * C B.c ≠ 0 := by rw [← B.hmod]; exact (B.hg.mul B.hR).ne_zero
    have hbound := H.witness_bound B.hR (mul_ne_zero_iff.mp hn).1 ρ
      (fun i => (hρ i).1) (fun i => B.hayes_budget hr hd hD (hρ i).2) χ
      (mem_erase.mp hχ).1
    rwa [ht] at hbound
  · rw [mul_pow, pow_right_comm (Real.sqrt (qK K)), Real.sq_sqrt (by positivity)]
  · intro i hi
    obtain ⟨P,hP,hy⟩ := hl i hi
    have hz (z : degreeLT K m) :
        longConductor i.1.val.1 s Q (B.e i.2.1) (B.row i.1 (i.2.2,z)).val =
        g * P.val + s * Q * Δ * z.val := by
      rw [B.hrow, ← hP]
      unfold longConductor
      ring
    unfold error
    simp_rw [hz]
    exact compact_axis_nonprincipal B.hR B.hg B.hmod B.hlen P (y i) hy ρ ht

end AxisOneBandGeometry

section Joint

variable (S : ∀ Δ : degreeLT K r, Finset (RayLabel Δ.val r Γ))
    (f : ∀ Δ : degreeLT K r, RayLabel Δ.val r Γ → K[X])
    (data : ∀ Δ, ∀ a ∈ (S Δ).image (f Δ),
       AxisOneBandGeometry s Q h Δ.val a r k m l t Γ ((S Δ).filter fun i => f Δ i = a))

set_option maxHeartbeats 4000000 in
def axisOneJointError (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : RayLabel Δ.val r Γ) : ℂ :=
  if hi : i ∈ S Δ then
    (data Δ (f Δ i) (mem_image_of_mem _ hi)).error ρ i else 0

set_option maxHeartbeats 4000000 in
theorem axisOneJointError_on (ρ : Fin J → ℕ) (Δ : degreeLT K r)
    (a : K[X]) (ha : a ∈ (S Δ).image (f Δ))
    (i : RayLabel Δ.val r Γ) (hi : i ∈ (S Δ).filter fun i => f Δ i = a) :
    axisOneJointError S f data ρ Δ i = (data Δ a ha).error ρ i := by
  obtain ⟨his,rfl⟩ := mem_filter.mp hi
  unfold axisOneJointError
  rw [dite_eq_left his]

set_option maxHeartbeats 4000000 in
theorem axisOne_joint_saving
    (H : HayesSqrtRoots K) (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t)
    (hρ : ∀ i, 0 < ρ i ∧ t < 2*(J*ρ i))
    (hr : 0 < r) (hd : d+r ≤ t)
    (hs : s*Q ≠ 0) (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hI : 0 < Iq K r) (hp : 0 < compactWitnessDensity ρ (s^2 * Q))
    (hm : 2*m + d + l + r + 1 = n)
    (hsmall : 2*b ≤ z) (hmLower : z ≤ m) (hgap : 3*d+z+1≤ l+n+r) :
    (∑ Δ, ∑ i ∈ S Δ, ‖axisOneJointError S f data ρ Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l *
          (compactWitnessDensity ρ (s^2 * Q))^2) ≤
      (((qK K : ℝ)^r / Iq K r)^2 * ((b+r : ℕ) : ℝ) * ((4*(J:ℝ))^J)^2 /
        (compactWitnessDensity ρ (s^2 * Q))^2) / (qK K : ℝ)^(z/2) := by
  refine axisOne_joint_ray_bucket_variance_saving (k := k) (t := t) S f
    (axisOneJointError S f data ρ) ?_ hs hsq hh hb hD (sq_nonneg _) hI hp n z hm
    hsmall hmLower hgap
  intro Δ a ha
  let B := (data Δ a ha).toAxisOneRayBucket H ρ ht hρ hr hd (by rwa [hb])
  exact { B with hE := fun i hi =>
    (axisOneJointError_on S f data ρ Δ a ha i hi).trans (B.hE i hi) }

end Joint

omit [Fintype K] [CharP K 2] in
set_option maxHeartbeats 4000000 in
private theorem compact_axis_gcd_split {F H : K[X]} (hF : F.Monic) (hH : H.Monic)
    (hx : monicGcdK F H = g) :
    g.Monic ∧ (H /ₘ g).Monic ∧ g * (H /ₘ g) = H ∧
      (F /ₘ g).Monic ∧ F = g * (F /ₘ g) ∧ IsUnit (AdjoinRoot.mk (H /ₘ g) (F /ₘ g)) := by
  subst g
  obtain ⟨hg,hA,hB,hC,hcop⟩ := Part36b2a.coprime_quotient_by_monicGcdK (b := H) hF
  exact ⟨hg, Monic.of_mul_monic_left hg (hC ▸ hH), hC.symm, hA, hB,
    (Part46l4.unit_mk_iff _ _).mpr hcop⟩

set_option maxHeartbeats 4000000 in
theorem axisOne_geometry_of_rows
    (S : Finset (RayLabel Δ r Γ)) (hne : S.Nonempty)
    (row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k))
    (hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val)
    (a e : K[X] → K[X]) (hs : s.Monic) (hQ : Q.Monic)
    (hΔ : Δ ≠ 0) (hdeg : Δ.natDegree < r)
    {u : ℕ} (hk : r+u=2*k) (hrm : r+2*m=u)
    (ht : t+g.natDegree ≤ s.natDegree + Q.natDegree + k)
    (hm : ∀ i ∈ S, IsMonicOfDegree i.2.1 l)
    (hc : ∀ i ∈ S, IsCoprime i.1.val.1 i.2.1)
    (hπ : ∀ i ∈ S, ¬ i.1.val.1 ∣ s^2 * Q * h)
    (hM : ∀ i ∈ S, IsCoprime (s^2 * Q * i.2.1) h)
    (hlift : ∀ i ∈ S, i.2.1 * e i.2.1 = s^2 * Q * a i.2.1 + h)
    (he : ∀ i ∈ S, (e i.2.1).degree <
      ((2*s.natDegree + Q.natDegree + (u+1) : ℕ) : WithBot ℕ))
    (hgcd : ∀ i ∈ S, monicGcdK
      (longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val)
      (s * Q * Δ * C (s * Q * Δ).leadingCoeff⁻¹) = g) :
    ∃ G : AxisOneBandGeometry s Q h Δ g r k m l t Γ S,
      G.row = row ∧ G.e = e ∧ G.R = (s * Q * Δ * C (s * Q * Δ).leadingCoeff⁻¹) /ₘ g ∧
      G.δ = r - Δ.natDegree ∧ G.w = s.natDegree + Q.natDegree + k - g.natDegree - t := by
  let D := s * Q * Δ
  let H := D * C D.leadingCoeff⁻¹
  let R := H /ₘ g
  let F (i : RayLabel Δ r Γ) :=
    longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val
  have hn : D ≠ 0 := mul_ne_zero (hs.mul hQ).ne_zero hΔ
  have hH : H.Monic := monic_mul_leadingCoeff_inv hn
  have hHdeg : H.natDegree = s.natDegree + Q.natDegree + Δ.natDegree := by
    have hC : C D.leadingCoeff⁻¹ ≠ 0 := (mul_ne_zero_iff.mp hH.ne_zero).2
    unfold H
    rw [natDegree_mul hn hC, natDegree_C, Nat.add_zero]
    unfold D
    rw [natDegree_mul (hs.mul hQ).ne_zero hΔ, hs.natDegree_mul hQ]
  have hf (i : RayLabel Δ r Γ) (hi : i ∈ S) :
      IsMonicOfDegree (F i) (s.natDegree + Q.natDegree + k) :=
    compact_axis_conductor_degree (a:=u+1) hs hQ i.1.property.1 (row i.1 (i.2.2,0)) (by omega) (he i hi)
  obtain ⟨i₀,hi₀⟩ := hne
  obtain ⟨hg,hR,hmod,_⟩ := compact_axis_gcd_split (hf i₀ hi₀).monic hH (hgcd i₀ hi₀)
  have hr : g.natDegree + R.natDegree = H.natDegree :=
    (hg.natDegree_mul hR).symm.trans (congrArg natDegree hmod)
  let δ := r - Δ.natDegree
  let w := s.natDegree + Q.natDegree + k - g.natDegree - t
  refine ⟨{
    R := R, c := D.leadingCoeff⁻¹, δ := δ, w := w,
    hR := hR, hg := hg, hδ := by unfold δ; omega, hmod := hmod,
    hlen := by unfold w δ; omega, row := row, hrow := hrow, a := a, e := e,
    hm := hm, hc := hc, hπ := hπ, hM := hM, hlift := hlift, quotient := ?_ },rfl,rfl,rfl,rfl,rfl⟩
  intro i hi
  obtain ⟨_,_,_,hY,heq,hu⟩ := compact_axis_gcd_split (hf i hi).monic hH (hgcd i hi)
  have hdegY : (F i /ₘ g).natDegree = t+w := by
    have hsum : g.natDegree + (F i /ₘ g).natDegree = s.natDegree + Q.natDegree + k :=
      (hg.natDegree_mul hY).symm.trans ((congrArg natDegree heq.symm).trans (hf i hi).natDegree_eq)
    unfold w
    omega
  exact ⟨⟨⟨F i /ₘ g,hY,hdegY⟩,hu⟩, heq⟩

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem axisOne_degreeLT_translate {P : K[X]} (hP : IsMonicOfDegree P k) :
    ∃ φ : degreeLT K k ≃ MonicDegK K k, ∀ u, (φ u).val=P+u.val := by
  have hu (u : degreeLT K k) : u.val.degree < P.degree := by
    rw [degree_eq_natDegree hP.ne_zero,hP.natDegree_eq]
    exact Polynomial.mem_degreeLT.mp u.property
  let f (u : degreeLT K k) : MonicDegK K k :=
    ⟨P+u.val,hP.monic.add_of_left (hu u),
      (natDegree_add_eq_left_of_degree_lt (hu u)).trans hP.natDegree_eq⟩
  have hf : Function.Injective f := fun x y he =>
    Subtype.ext (add_left_cancel (congrArg Subtype.val he))
  have hc : Fintype.card (degreeLT K k) = Fintype.card (MonicDegK K k) := by
    rw [card_degreeLTK,card_monicDegK]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩),
    fun _ => rfl⟩

set_option maxHeartbeats 4000000 in
abbrev AxisOneRows (K : Type*) [Field K] [Fintype K] [CharP K 2] (r k m : ℕ) :=
  ∀ Δ : degreeLT K r, RayAxis Δ.val r →
    (degreeLT K r × degreeLT K m ≃ MonicDegK K k)

set_option maxHeartbeats 4000000 in
theorem axisOne_rows_exist {a : ℕ} (hm : r+2*m=a) (hk : r+a=2*k) :
    ∃ row : AxisOneRows K r k m, ∀ Δ, Δ.val ≠ 0 →
      (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val+Δ.val*z.val) ∧
      ∃ E : RayAxis Δ.val r →
        (degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K a),
      ∀ b i x y,
        axisD b.val.1 ((E b (i,x,y)).val+X^(a+1)) = (row Δ b (i,x)).val := by
  have hc : Fintype.card (degreeLT K r × degreeLT K m) =
      Fintype.card (MonicDegK K k) := by
    rw [Fintype.card_prod,card_degreeLTK,card_degreeLTK,card_monicDegK,←pow_add]
    congr 1
    omega
  have hex (Δ : degreeLT K r) (hΔ : Δ.val ≠ 0) (b : RayAxis Δ.val r) :
    ∃ R : degreeLT K r × degreeLT K m ≃ MonicDegK K k,
      ∃ E : degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K a,
      (∀ i x y, axisD b.val.1 ((E (i,x,y)).val+X^(a+1)) = (R (i,x)).val) ∧
      ∀ i z, (R (i,z)).val = (R (i,0)).val+Δ.val*z.val := by
    obtain ⟨hp,hi,ht,he⟩ := b.property
    have hd := he.symm ▸ hΔ
    obtain ⟨base,E,hE⟩ := axisOne_matched_product hp ht hd hm
    obtain ⟨row,hrow⟩ := axisOne_matched_row_equiv (t:=b.val.2)
      hp hi.squarefree hm hk base E (fun i x y => (hE i x y).1)
    have hg : (b.val.1*X^(a+1)).natDegree = 2*k+1 := by
      rw [hp.monic.natDegree_mul (monic_X_pow _),hp.natDegree_eq,natDegree_X_pow]
      omega
    have hφ₁ := axisD_monic_and_deg_of_odd_prod hp.monic (monic_X_pow _) hg
    obtain ⟨φ,hφ⟩ := axisOne_degreeLT_translate (show
      IsMonicOfDegree (axisD b.val.1 (X^(a+1))) k from ⟨hφ₁.2.1,hφ₁.1⟩)
    refine ⟨row.trans φ,E,?_,?_⟩
    · intro i x y
      change _ = (φ (row (i,x))).val
      rw [axisD_add,hφ,hrow,(hE i x y).2.1]
      ring
    · intro i z
      change (φ (row (i,z))).val=(φ (row (i,0))).val+Δ.val*z.val
      rw [hφ,hφ,hrow i z,hrow i 0,he]
      simp [add_assoc]
  choose R E hR using hex
  let row : AxisOneRows K r k m := fun Δ b =>
    if hΔ : Δ.val ≠ 0 then R Δ hΔ b else Fintype.equivOfCardEq hc
  refine ⟨row,?_⟩
  intro Δ hΔ
  unfold row
  simp only [dite_eq_left hΔ]
  exact ⟨fun b => (hR Δ hΔ b).2,E Δ hΔ,fun b => (hR Δ hΔ b).1⟩

set_option maxHeartbeats 4000000 in
def axisOneRebasedOffset (s Q h M : K[X]) (a : ℕ) : K[X] :=
  (compactAxisLift (s^2*Q) h M).2+s^2*Q*X^(a+1)

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem axisOne_rebased_lift {a : ℕ} {M : K[X]}
    (hs : s.Monic) (hQ : Q.Monic) (hM : IsMonicOfDegree M l)
    (hc : IsCoprime (s^2*Q) M)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1)) :
    M*axisOneRebasedOffset s Q h M a =
      s^2*Q*((compactAxisLift (s^2*Q) h M).1+M*X^(a+1))+h ∧
    (axisOneRebasedOffset s Q h M a).degree <
      ((2*s.natDegree+Q.natDegree+(a+1):ℕ):WithBot ℕ) := by
  have hD : IsMonicOfDegree (s^2*Q) (2*s.natDegree+Q.natDegree) := by
    refine ⟨?_,(hs.pow 2).mul hQ⟩
    rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]
  obtain ⟨_,hE,hB⟩ := axisOne_lift_stats hD hM hc hh
  refine ⟨?_,?_⟩
  · unfold axisOneRebasedOffset
    linear_combination hE
  · unfold axisOneRebasedOffset
    rw [←CharTwo.sub_eq_add]
    have hP : IsMonicOfDegree (s^2*Q*X^(a+1)) (2*s.natDegree+Q.natDegree+a+1) := by
      simpa only [Nat.add_assoc] using
        (hD.mul (show IsMonicOfDegree (X^(a+1):K[X]) (a+1) from
          ⟨natDegree_X_pow _,monic_X_pow _⟩))
    by_cases hz : ((compactAxisLift (s^2*Q) h M).2-s^2*Q*X^(a+1)) = 0
    · rw [hz,degree_zero]
      exact WithBot.bot_lt_coe _
    rw [degree_eq_natDegree hz,Nat.cast_lt]
    have hlt := hB.natDegree_sub_lt (by omega :
      2*s.natDegree+Q.natDegree+a+1 ≠ 0) hP
    omega

set_option maxHeartbeats 4000000 in
theorem axisOne_rebased_conductor (π s Q h M Z : K[X]) (a : ℕ) :
    longConductor π s Q (axisOneRebasedOffset s Q h M a)
      (axisD π (Z+X^(a+1))) =
      axisD (π*Q) (s^2*Q*Z+(compactAxisLift (s^2*Q) h M).2) := by
  rw [axisOneRebasedOffset,axisD_add,axisOne_conductor_rebase,longConductor_eq_axisD]

end
end SuperPolyChar2.Part64

end Part64AxisOneBessel

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalWitnessMask. See entry for licenses and changes.
section Part63LowDiagonalWitnessMask
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A Part32a
open scoped Classical BigOperators
noncomputable section
noncomputable local instance localFinite46x8 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
theorem compactLow_axis_affine_incidence {a r : ℕ} {π L b : K[X]}
    (hp : IsMonicOfDegree π r) (hc : IsCoprime L π) (hr : r ≤ a) :
    (𝔼 Z : MonicDegK K a, if π ∣ L*Z.val+b then (1:ℝ) else 0) =
      1/(qK K:ℝ)^r := by
  have h := Part33a.card_monicDegK_ap_dvd (N := a) (C := b) hp.monic hc
    ((hp.natDegree_eq).symm ▸ hr)
  rw [hp.natDegree_eq] at h
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,h,
    card_univ,card_monicDegK]
  push_cast
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hqexp : (qK K:ℝ)^a = (qK K:ℝ)^(a-r)*(qK K:ℝ)^r := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  rw [hqexp]
  field_simp

set_option maxHeartbeats 4000000 in
theorem compactLow_axis_mask_prob {a r : ℕ} {π D M e f : K[X]}
    (hp : IsMonicOfDegree π r) (hπ : Irreducible π)
    (hDM : ¬ π ∣ D*M) (hr : r ≤ a) :
    (𝔼 Z : MonicDegK K a, if π ∣ (M*Z.val+e)*(D*Z.val+f) then (1:ℝ) else 0) ≤
      2/(qK K:ℝ)^r := by
  have h1 : IsCoprime M π := ((hπ.coprime_iff_not_dvd.mpr
    (fun hm => hDM (hm.trans (dvd_mul_left M D)))).symm)
  have h2 : IsCoprime D π := ((hπ.coprime_iff_not_dvd.mpr
    (fun hd => hDM (hd.trans (dvd_mul_right D M)))).symm)
  calc
    _ ≤ 𝔼 Z : MonicDegK K a,
        ((if π ∣ M*Z.val+e then (1:ℝ) else 0)+(if π ∣ D*Z.val+f then (1:ℝ) else 0)) := by
      apply expect_le_expect
      intro Z _
      by_cases he : π ∣ M*Z.val+e <;> by_cases hf : π ∣ D*Z.val+f
      · simp [dvd_mul_of_dvd_left he _,he,hf]
      · simp [dvd_mul_of_dvd_left he _,he,hf]
      · simp [dvd_mul_of_dvd_right hf _,he,hf]
      · have hz : ¬ π ∣ (M*Z.val+e)*(D*Z.val+f) := fun h =>
          (hπ.prime.dvd_or_dvd h).elim he hf
        simp [he,hf,hz]
    _ = _ := by
      rw [expect_add_distrib,compactLow_axis_affine_incidence hp h1 hr,
        compactLow_axis_affine_incidence hp h2 hr,← add_div]
      norm_num

set_option maxHeartbeats 4000000 in
private theorem compactLow_mask_jensen {I X : Type*} (A : Finset I) (S : Finset X)
    (hA : A.Nonempty) (bad : I → X → Prop) [DecidableRel bad]
    (f : I → X → ℝ) (p : ℝ) {B δ : ℝ}
    (hf : ∀ i ∈ A, ∀ x ∈ S, |f i x| ≤ B)
    (hb : ∀ i ∈ A, (𝔼 x ∈ S, if bad i x then (1:ℝ) else 0) ≤ δ) :
    (𝔼 x ∈ S, (axisWitness A p f x -
      axisWitness A p (fun i y => if bad i y then 0 else f i y) x)^2) ≤
      B^2 * δ / p^2 := by
  let g (i : I) (x : X) : ℝ := if bad i x then f i x else 0
  have heq (x : X) : axisWitness A p f x -
      axisWitness A p (fun i y => if bad i y then 0 else f i y) x =
      (𝔼 i ∈ A, g i x)/p := by
    simp only [axisWitness,← sub_div,← expect_sub_distrib]
    congr 1
    apply expect_congr rfl
    intro i _
    by_cases hh : bad i x <;> simp [g,hh]
  have hJ (x : X) : (𝔼 i ∈ A,g i x)^2 ≤ 𝔼 i ∈ A,(g i x)^2 := by
    simpa only [one_mul,one_pow,expect_const hA] using
      expect_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun i => g i x)
  have hg (i : I) (hi : i ∈ A) : (𝔼 x ∈ S,(g i x)^2) ≤ B^2*δ := by
    calc
      _ ≤ 𝔼 x ∈ S,B^2 * (if bad i x then (1:ℝ) else 0) := by
        apply expect_le_expect
        intro x hx
        by_cases h : bad i x
        · simp only [g,h,ite_true,mul_one]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf i hi x hx) _
        · simp [g,h]
      _ ≤ _ := by
        rw [← mul_expect]
        exact mul_le_mul_of_nonneg_left (hb i hi) (sq_nonneg _)
  simp_rw [heq,div_pow]
  calc
    _ ≤ 𝔼 x ∈ S,(𝔼 i ∈ A,(g i x)^2)/p^2 :=
      expect_le_expect fun x _ => div_le_div_of_nonneg_right (hJ x) (sq_nonneg _)
    _ = (𝔼 i ∈ A,𝔼 x ∈ S,(g i x)^2)/p^2 := by rw [← expect_div,expect_comm]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ 𝔼 _i ∈ A,B^2*δ := expect_le_expect hg
        _ = _ := expect_const hA _

set_option maxHeartbeats 4000000 in
private theorem compactLow_count_bound {ρ : ℕ} {F D M : K[X]}
    (hρ : 1 ≤ ρ) (hF : F ≠ 0) :
    |compactLowWitnessCount (compactLowWitnessPool ρ D M) F| ≤
      ((F.natDegree/ρ:ℕ):ℝ) := by
  let T := (compactLowWitnessPool ρ D M).filter (· ∣ F)
  have heq : compactLowWitnessCount (compactLowWitnessPool ρ D M) F = (T.card:ℝ) := by
    unfold compactLowWitnessCount
    rw [← sum_filter]
    simp only [T,sum_const,nsmul_eq_mul,mul_one]
  rw [heq,abs_of_nonneg (by positivity)]
  have hsub : T ⊆ (monicIrredFinsetK K ρ).filter (· ∣ F) := by
    intro P hP
    obtain ⟨hp,hd⟩ := mem_filter.mp hP
    exact mem_filter.mpr ⟨(mem_lowDiagonalWitnessSet.mp hp).1,hd⟩
  exact_mod_cast (card_le_card hsub).trans (Part33a.card_irred_dvd_le hF hρ)

set_option maxHeartbeats 4000000 in
def compactLowWitnessCap (k ρ σ : ℕ) (s₀ Q₀ s₁ Q₁ : K[X]) : ℝ :=
  (((s₀.natDegree+Q₀.natDegree+k)/ρ:ℕ):ℝ)*(((s₁.natDegree+Q₁.natDegree+k)/σ:ℕ):ℝ)

set_option maxHeartbeats 4000000 in
theorem compactLow_conductor_witness_bound [CharP K 2] {a r k ρ σ : ℕ}
    {π D M s₀ Q₀ e s₁ Q₁ f : K[X]} (hp : IsMonicOfDegree π r) (hk : r+a=2*k+1)
    (hρ : 0 < ρ) (hσ : 0 < σ)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.degree < ((2*s₁.natDegree+Q₁.natDegree+a:ℕ):WithBot ℕ))
    (Z : MonicDegK K a) :
    |compactLowConductorWitness ρ σ D M s₀ Q₀ e s₁ Q₁ f π (axisD π Z.val)| ≤
      compactLowWitnessCap k ρ σ s₀ Q₀ s₁ Q₁ := by
  have hZ : IsMonicOfDegree Z.val a := ⟨Z.property.2,Z.property.1⟩
  have hπZ := axisD_monic_and_deg_of_odd_prod hp.monic Z.property.1
    ((hp.mul hZ).natDegree_eq.trans hk)
  let U : MonicDegK K k := ⟨axisD π Z.val,hπZ.1,hπZ.2.1⟩
  have h0 := compact_axis_conductor_degree hs₀ hQ₀ hp U hk he
  have h1 := compact_axis_conductor_degree hs₁ hQ₁ hp U hk hf
  unfold compactLowConductorWitness compactLowWitnessCap
  rw [abs_mul]
  exact mul_le_mul
    ((compactLow_count_bound hρ h0.monic.ne_zero).trans_eq (by rw [h0.natDegree_eq]))
    ((compactLow_count_bound hσ h1.monic.ne_zero).trans_eq (by rw [h1.natDegree_eq]))
    (abs_nonneg _) (by positivity)

set_option maxHeartbeats 4000000 in
def compactLowRawValue [CharP K 2] {a : ℕ} (ρ σ : ℕ)
    (D M s₀ Q₀ e s₁ Q₁ f π : K[X]) (Z : MonicDegK K a) : ℝ :=
  compactLowConductorWitness ρ σ D M s₀ Q₀ e s₁ Q₁ f π (axisD π Z.val)

set_option maxHeartbeats 4000000 in
def compactLowMaskedValue [CharP K 2] {a : ℕ} (ρ σ : ℕ)
    (D M s₀ Q₀ e s₁ Q₁ f π : K[X]) (Z : MonicDegK K a) : ℝ :=
  if π ∣ (M*Z.val+e)*(D*Z.val+f) then 0 else compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f π Z

set_option maxHeartbeats 4000000 in
theorem compactLow_actual_mask_error [CharP K 2] {a r k ρ σ : ℕ}
    {D M s₀ Q₀ e s₁ Q₁ f : K[X]} (Axes : Finset K[X]) (hAxes : Axes.Nonempty)
    (hP : ∀ π ∈ Axes, IsMonicOfDegree π r ∧ Irreducible π ∧ ¬ π ∣ D*M)
    (hr : r ≤ a) (hk : r+a=2*k+1) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.degree < ((2*s₁.natDegree+Q₁.natDegree+a:ℕ):WithBot ℕ)) :
    let C := compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M
    let B := compactLowWitnessCap k ρ σ s₀ Q₀ s₁ Q₁
    (𝔼 Z : MonicDegK K a,
      (axisWitness Axes C (compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z -
      axisWitness Axes C (compactLowMaskedValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z)^2) ≤
      2*B^2/(C^2*(qK K:ℝ)^r) := by
  intro C B
  have h := compactLow_mask_jensen Axes (univ : Finset (MonicDegK K a)) hAxes
    (fun π Z => π ∣ (M*Z.val+e)*(D*Z.val+f)) (compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) C
    (B := B) (fun p hp z _ =>
      compactLow_conductor_witness_bound (hP p hp).1 hk hρ hσ hs₀ hQ₀ hs₁ hQ₁ he hf z)
    (fun p hp => compactLow_axis_mask_prob (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2 hr)
  exact h.trans_eq (by ring)

set_option maxHeartbeats 4000000 in
theorem compactLow_actual_masked_variance [CharP K 2] {a m r k ρ σ : ℕ}
    {D M s₀ Q₀ e s₁ Q₁ f : K[X]} (Axes : Finset K[X]) (hAxes : Axes.Nonempty)
    (hP : ∀ π ∈ Axes, IsMonicOfDegree π r ∧ Irreducible π ∧ ¬ π ∣ D*M)
    (hr : 0 < r) (hra : r ≤ a) (hm : r+2*m = a+1) (hk : r+a=2*k+1)
    (hρ : r ≤ ρ) (hσ : r ≤ σ) (hne : ρ ≠ σ) (hfit : ρ+σ ≤ m)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (hM : M = s₀^2*Q₀) (hD : D = s₁^2*Q₁)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.degree < ((2*s₁.natDegree+Q₁.natDegree+a:ℕ):WithBot ℕ))
    (hC : compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M ≠ 0) :
    let C := compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M
    let B := compactLowWitnessCap k ρ σ s₀ Q₀ s₁ Q₁
    (𝔼 Z : MonicDegK K a,
      (axisWitness Axes C (compactLowMaskedValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z - 1)^2) ≤
      2*(B+C)^2/((Axes.card:ℝ)*C^2) + 4*B^2/(C^2*(qK K:ℝ)^r) := by
  intro C B
  let W₀ := compactLowRawValue (a := a) ρ σ D M s₀ Q₀ e s₁ Q₁ f
  let W := compactLowMaskedValue (a := a) ρ σ D M s₀ Q₀ e s₁ Q₁ f
  let X := axisWitness Axes C W₀
  let Y := axisWitness Axes C W
  have hCard : (0:ℝ) < Axes.card := by exact_mod_cast (card_pos.mpr hAxes)
  have hC₀ : 0 ≤ C := by
    unfold C compactLowWitnessDensity
    positivity
  have hB : 0 ≤ B := by unfold B compactLowWitnessCap; positivity
  have hcne : C ≠ 0 := hC
  have hm' : (𝔼 Z : MonicDegK K a, (X Z-Y Z)^2) ≤ 2*B^2/(C^2*(qK K:ℝ)^r) :=
    compactLow_actual_mask_error Axes hAxes hP hra hk (hr.trans_le hρ) (hr.trans_le hσ)
      hs₀ hQ₀ hs₁ hQ₁ he hf
  have hdiag : (∑ π ∈ Axes, 𝔼 Z : MonicDegK K a, (W₀ π Z-C)^2) ≤
      (Axes.card:ℝ)*(B+C)^2 := by
    calc
      _ ≤ ∑ _π ∈ Axes,(B+C)^2 := by
        apply sum_le_sum
        intro π hπ
        have hAll : (univ : Finset (MonicDegK K a)).Nonempty :=
          ⟨⟨Polynomial.X^a,(monic_X (R := K)).pow _,by simp⟩,mem_univ _⟩
        rw [← expect_const hAll ((B+C)^2)]
        apply expect_le_expect
        intro Z _
        have hz : |W₀ π Z| ≤ B := compactLow_conductor_witness_bound (hP π hπ).1 hk
          (hr.trans_le hρ) (hr.trans_le hσ) hs₀ hQ₀ hs₁ hQ₁ he hf Z
        have hy : |W₀ π Z-C| ≤ B+C := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans (by rw [abs_neg,abs_of_nonneg hC₀]; exact add_le_add hz le_rfl)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hy _
      _ = _ := by simp
  have hvar : (𝔼 Z : MonicDegK K a, (X Z-1)^2) ≤ (B+C)^2/((Axes.card:ℝ)*C^2) := by
    have hEq := compactLow_unmasked_variance (ρ := ρ) (σ := σ) Axes hAxes
      (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hr hm hM hD hρ hσ hne hfit hC e f
    change (𝔼 Z : MonicDegK K a, (X Z-1)^2) =
      (∑ π ∈ Axes, 𝔼 Z : MonicDegK K a, (W₀ π Z-C)^2) / ((Axes.card:ℝ)*C)^2 at hEq
    rw [hEq]
    exact (div_le_div_of_nonneg_right hdiag (sq_nonneg _)).trans_eq (by field_simp)
  calc
    _ ≤ 𝔼 Z : MonicDegK K a, (2*(X Z-1)^2 + 2*(X Z-Y Z)^2) := by
      apply expect_le_expect
      intro z _
      change (Y z-1)^2 ≤ 2*(X z-1)^2 + 2*(X z-Y z)^2
      nlinarith only [sq_nonneg ((X z-1)+(X z-Y z))]
    _ = 2*(𝔼 Z : MonicDegK K a, (X Z-1)^2) + 2*(𝔼 Z : MonicDegK K a, (X Z-Y Z)^2) := by
      simp only [expect_add_distrib,← mul_expect]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hvar (by norm_num))
      (mul_le_mul_of_nonneg_left hm' (by norm_num))).trans_eq (by ring)

end
end SuperPolyChar2.Part63

end Part63LowDiagonalWitnessMask

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalGeometry. See entry for licenses and changes.
section Part63LowDiagonalGeometry
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem compactLow_witness_card_lower {r : ℕ} {D M : K[X]} (hDM : D*M ≠ 0)
    (hr : 0 < r) (hSize : 4*(D*M).natDegree ≤ qK K^r) :
    qK K^r ≤ 4*(r*(compactLowWitnessPool r D M).card) := by
  have hEq : compactLowWitnessPool r D M =
      (monicIrredFinsetK K r).filter (fun P => ¬ P ∣ D*M) := by
    ext P
    rw [compactLowWitnessPool_spec,mem_filter,mem_monicIrredFinsetK]
    tauto
  rw [hEq]
  exact compact_axis_layer_lower hDM hr hSize

set_option maxHeartbeats 4000000 in
theorem compactLow_witness_density_lower {r : ℕ} {D M : K[X]} (hDM : D*M ≠ 0)
    (hr : 0 < r) (hSize : 4*(D*M).natDegree ≤ qK K^r) :
    1 ≤ (4*(r:ℝ))*compactLowWitnessDensity r D M := by
  unfold compactLowWitnessDensity
  rw [← mul_div_assoc,le_div_iff₀ (pow_pos (qK_cast_pos (K := K)) _),one_mul]
  rw [mul_assoc]
  exact_mod_cast compactLow_witness_card_lower hDM hr hSize

set_option maxHeartbeats 4000000 in
theorem compactLow_axes_card_lower {r : ℕ} {D M h : K[X]} (hD : D.Monic)
    (hM : M.Monic) (hh : h ≠ 0) (hr : 0 < r)
    (hSize : 4*(D*M*h).natDegree ≤ qK K^r) :
    ∃ Axes : Finset K[X], Axes.Nonempty ∧ qK K^r ≤ 4*(r*Axes.card) ∧
      ∀ π ∈ Axes, IsMonicOfDegree π r ∧ Irreducible π ∧ IsCoprime π (D*M*h) := by
  let Axes := compactLowWitnessPool r (D*M) h
  have hCard := compactLow_witness_card_lower (mul_ne_zero (hD.mul hM).ne_zero hh) hr hSize
  have hNe : Axes.Nonempty := by
    apply card_pos.mp
    by_contra! h0
    have hp : 0 < qK K^r := pow_pos Fintype.card_pos _
    change Axes.card ≤ 0 at h0
    have H : Axes.card = 0 := by omega
    change qK K^r ≤ 4*(r*Axes.card) at hCard
    rw [H,mul_zero,mul_zero] at hCard
    exact (not_le_of_gt hp) hCard
  refine ⟨Axes,hNe,hCard,?_⟩
  intro π hp
  obtain ⟨hm,hi,hd,hnd⟩ := compactLowWitnessPool_spec.mp hp
  exact ⟨⟨hd,hm⟩,hi,hi.coprime_iff_not_dvd.mpr hnd⟩

set_option maxHeartbeats 4000000 in
theorem compactLow_geometry {n i j r : ℕ} (hn : 20000 ≤ n) (hi : 100*i ≤ 11*n)
    (hj : 100*j ≤ 11*n) (hr : 0 < r) (hrn : 500*r ≤ n)
    (hParity : (n-i-j+r) % 2=1) :
    let a := n-i-j
    let k := (a+r)/2
    let m := (a+1-r)/2
    let H := n/1000
    let u := H/3
    let ρ₀ := 12*n/100
    let ρ₁ := 13*n/100
    a+i+j=n ∧ n/1000 ≤ a ∧ 1 ≤ k ∧ 1 ≤ H ∧ r ≤ a ∧
      r+2*m=a+1 ∧ r+a=2*k+1 ∧
      i+r+6*H+2 ≤ ρ₁ ∧ j+r+6*H+2 ≤ ρ₀ ∧
      2*ρ₀+5*H+2 ≤ m ∧ ρ₁+6*H+2 ≤ m ∧ ρ₀+ρ₁ ≤ m ∧
      ρ₀ < ρ₁ ∧ ρ₁ ≤ n ∧ n/3 ≤ k ∧ n/3 ≤ m ∧ n/10 ≤ ρ₀ ∧
      3*u ≤ k ∧ 3*u ≤ H ∧ i+2*u ≤ k ∧ j+2*u ≤ k ∧
      n/5000 ≤ u-n/12000 := by
  dsimp only
  repeat' apply And.intro
  all_goals omega

end
end SuperPolyChar2.Part63

end Part63LowDiagonalGeometry

-- Adapted for this bundle from SuperPolyChar2.Part63S86SmoothCompactSplit. See entry for licenses and changes.
section Part63S86SmoothCompactSplit
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def movingSmoothDivisor (n : ℕ) (w : ℕ → ℝ) (f : K[X]) : ℝ :=
  ∑ d ∈ range (n+1), w d * movingMuRow d f

set_option maxHeartbeats 4000000 in
def movingSmoothCofactor (n : ℕ) (w : ℕ → ℝ) (f : K[X]) : ℝ :=
  ∑ d ∈ range (n+1), w d * movingMuRow (n-d) f

set_option maxHeartbeats 4000000 in
theorem movingSmoothWeight_eq_sub (n : ℕ) (w : ℕ → ℝ) (f : K[X]) :
    movingSmoothWeight n w f = movingSmoothDivisor n w f - movingSmoothCofactor n w f := by
  simp only [movingSmoothWeight, movingSmoothDivisor, movingSmoothCofactor,
    mul_sub, sum_sub_distrib]

set_option maxHeartbeats 4000000 in
theorem s86MovingCompact_four (x : ℝ) (n : ℕ) (h : K[X]) :
    let w := s86SmoothDegreeWeight x n
    s86MovingCompact x n h =
      movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n w) -
      movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothCofactor n w) -
      movingGatedBracket n h (movingSmoothCofactor n w) (movingSmoothDivisor n w) +
      movingGatedBracket n h (movingSmoothCofactor n w) (movingSmoothCofactor n w) := by
  dsimp only
  have he : movingSmoothWeight (K := K) n (s86SmoothDegreeWeight x n) = fun f =>
      movingSmoothDivisor n (s86SmoothDegreeWeight x n) f -
        movingSmoothCofactor n (s86SmoothDegreeWeight x n) f :=
    funext (movingSmoothWeight_eq_sub n _)
  unfold s86MovingCompact
  rw [he, movingBracket_sub_sub]

set_option maxHeartbeats 4000000 in
theorem s86MovingCompact_three [CharP K 2] (x : ℝ) (n : ℕ)
    {h : K[X]} (hd : h.degree < n) :
    let w := s86SmoothDegreeWeight x n
    s86MovingCompact x n h =
      movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n w) -
      2 * movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothCofactor n w) +
      movingGatedBracket n h (movingSmoothCofactor n w) (movingSmoothCofactor n w) := by
  dsimp only
  rw [s86MovingCompact_four]
  rw [movingGatedBracket_comm hd
    (movingSmoothCofactor n (s86SmoothDegreeWeight x n))
    (movingSmoothDivisor n (s86SmoothDegreeWeight x n))]
  ring

end
end SuperPolyChar2.Part63

end Part63S86SmoothCompactSplit

