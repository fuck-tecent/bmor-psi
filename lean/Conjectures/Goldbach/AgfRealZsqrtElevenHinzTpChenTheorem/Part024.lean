import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part022
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part015

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part024.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.GoldenDirectSieve
open GoldenTypeI HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ


noncomputable def lemma2L (x : ℝ) : ℝ := 1 + Real.log x

noncomputable def lemma2Level (x : ℝ) (B : ℕ) : ℝ :=
  Real.sqrt x / (lemma2L x)^B

private theorem lemma2_large_log_facts {x : ℝ} {B : ℕ}
    (hx : 1 ≤ x) (hB : 1 ≤ B) (hX : ((24:ℝ)*B)^2 ≤ lemma2L x) :
    1 ≤ lemma2L x ∧ Real.sqrt (lemma2L x) ≤ Real.log x / 6 ∧
      (lemma2L x)^B ≤ x ^ (1/6:ℝ) := by
  let L := lemma2L x
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hL : 1 ≤ L := by dsimp [L,lemma2L]; linarith [Real.log_nonneg hx]
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have h24 : (24:ℝ)*B ≤ Real.sqrt L := Real.le_sqrt_of_sq_le hX
  have hs0 := Real.sqrt_nonneg L
  have hss := Real.mul_self_sqrt hL0.le
  have h24' : (24:ℝ)*B*Real.sqrt L ≤ L := by
    calc
      _ = Real.sqrt L * ((24:ℝ)*B) := by ring
      _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_left h24 hs0
      _ = L := hss
  have hL2 : 2 ≤ L := by
    have hleft : (2:ℝ) ≤ (24*(B:ℝ))^2 := by nlinarith
    exact hleft.trans hX
  have h12 : L / 12 ≤ Real.log x / 6 := by
    dsimp [L,lemma2L] at hL2 ⊢
    linarith
  have hs : Real.sqrt L ≤ L / 12 := by
    have h12s : (12:ℝ) ≤ Real.sqrt L := by linarith
    have hh := mul_le_mul_of_nonneg_right h12s hs0
    linarith
  have hlogL : Real.log L ≤ 2*Real.sqrt L := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hL0)
    rw [Real.log_sqrt hL0.le] at h
    linarith
  have hsmall : Real.log L * (B:ℝ) ≤ Real.log x * (1/6:ℝ) := by
    have h0 := mul_le_mul_of_nonneg_right hlogL (Nat.cast_nonneg B)
    nlinarith
  have hexp := Real.exp_le_exp.mpr hsmall
  rw [←Real.rpow_def_of_pos hL0,Real.rpow_natCast,←Real.rpow_def_of_pos hx0] at hexp
  exact ⟨hL,hs.trans h12,hexp⟩


theorem lemma2_one_third_le_level {x : ℝ} {B : ℕ}
    (hx : 1 ≤ x) (hB : 1 ≤ B) (hX : ((24:ℝ)*B)^2 ≤ lemma2L x) :
    x^(1/3:ℝ) ≤ lemma2Level x B := by
  obtain ⟨hL,_,hLpow⟩ := lemma2_large_log_facts hx hB hX
  apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hL) B)).mpr
  calc
    _ ≤ x^(1/3:ℝ) * x^(1/6:ℝ) := mul_le_mul_of_nonneg_left hLpow (by positivity)
    _ = Real.sqrt x := by
      rw [←Real.rpow_add (zero_lt_one.trans_le hx),Real.sqrt_eq_rpow]
      norm_num


theorem lemma2_product_cutoff_le_level {x A₀ : ℝ} {B : ℕ} {q : Id}
    (hx : 1 ≤ x) (hB : 1 ≤ B) (hA : (B:ℝ) ≤ A₀)
    (hX : ((24:ℝ)*B)^2 ≤ lemma2L x)
    (hq : q ≠ ⊥) (hQ : normI q ≤ x^(1/3:ℝ)) :
    normI q * lemma2Cutoff x A₀ q ≤ lemma2Level x B := by
  obtain ⟨hL,ht,_⟩ := lemma2_large_log_facts hx hB hX
  let v := Real.log (Real.sqrt x / normI q)
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hN0 : 0<normI q := zero_lt_one.trans_le (normI_ge_one hq)
  have hv : Real.log x / 6 ≤ v := by
    have h := Real.log_le_log hN0 hQ
    rw [Real.log_rpow hx0] at h
    dsimp [v]
    rw [Real.log_div (Real.sqrt_pos.2 hx0).ne' hN0.ne',Real.log_sqrt hx0.le]
    linarith
  have hLv : Real.sqrt (lemma2L x) ≤ v := ht.trans hv
  have hv1 : 1 ≤ v := by
    have hv0 := Real.sqrt_le_sqrt hL
    rw [Real.sqrt_one] at hv0
    exact hv0.trans hLv
  have hLp : lemma2L x ≤ v^2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) (zero_le_one.trans hv1)).mpr hLv
    rwa [Real.sq_sqrt (zero_le_one.trans hL)] at h
  have hLp' : (lemma2L x)^B ≤ v^(2*A₀) := by
    calc
      _ ≤ (v^2)^B := pow_le_pow_left₀ (zero_le_one.trans hL) hLp B
      _ = v^((2:ℝ)*(B:ℝ)) := by
        rw [Real.rpow_mul (zero_le_one.trans hv1), Real.rpow_ofNat, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)
  rw [lemma2_product_cutoff x A₀ hq,max_le_iff]
  refine ⟨hQ.trans (lemma2_one_third_le_level hx hB hX),?_⟩
  change Real.sqrt x * v^(-(2*A₀)) ≤ Real.sqrt x / (lemma2L x)^B
  rw [Real.rpow_neg (zero_le_one.trans hv1),←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (pow_pos (zero_lt_one.trans_le hL) _) hLp'


noncomputable def lemma2PaperZ (x : ℝ) : ℝ := x ^ (1/10:ℝ)


noncomputable def lemma2PaperPrimes (ξ : GZ) (x : ℝ) : Finset Id :=
  (bounded (x^(1/3:ℝ))).filter (fun p =>
    Prime p ∧ lemma2PaperZ x < normI p ∧ normI p < x^(1/3:ℝ) ∧
      ¬p ∣ Ideal.span ({ξ}:Set GZ))

private theorem lemma2_top_norm : normI (⊤:Id) = 1 := by
  unfold normI
  rw [←Ideal.absNorm_eq_natCard,Ideal.absNorm_top,Nat.cast_one]

private theorem lemma2_paper_rows {x : ℝ} {ξ : GZ} (hx : 1 ≤ x)
    {q : Id} (hq : q ∈ insert ⊤ (lemma2PaperPrimes ξ x)) :
    q ≠ ⊥ ∧ sf q ∧ lemma2Rough q (lemma2PaperZ x) ∧ normI q ≤ x^(1/3:ℝ) := by
  rcases Finset.mem_insert.mp hq with hq | hq
  · subst q
    have hsf : sf (⊤:Id) := by
      rw [←Ideal.one_eq_top]
      unfold sf
      rw [normalizedFactors_one]
      exact Multiset.nodup_zero
    refine ⟨top_ne_bot,hsf,?_,?_⟩
    · intro p hp _ hd
      rw [←Ideal.one_eq_top] at hd
      exact hp.not_isUnit (isUnit_iff_dvd_one.mpr hd)
    · rw [lemma2_top_norm]
      exact Real.one_le_rpow hx (by norm_num)
  · obtain ⟨_,hp,hlo,hhi,_⟩ := Finset.mem_filter.mp hq
    refine ⟨hp.ne_zero,?_,?_,hhi.le⟩
    · unfold sf
      rw [normalizedFactors_irreducible hp.irreducible]
      exact Multiset.nodup_singleton _
    · intro p hp' hsmall hd
      have hd' := (hp'.dvd_prime_iff_associated hp).mp hd
      have hnorm := normI_le_of_dvd hp'.ne_zero hd'.dvd_dvd.2
      exact (not_lt_of_ge (hlo.le.trans hnorm)) hsmall


theorem lemma2_p349_R₀_log_saving {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (Iξ A₀ : ℝ) (B : ℕ)
    (hB : 4 ≤ B) (hA : (B:ℝ) ≤ A₀) (hI₀ : 0 ≤ Iξ)
    (hIx : Iξ ≤ σ r ξ * σ s ξ)
    (hX : ((24:ℝ)*B)^2 ≤ lemma2L (σ r ξ * σ s ξ))
    (hAP : DirectAPInput htr hnm ξ hr hs Iξ (lemma2Level (σ r ξ * σ s ξ) B)
      ((σ r ξ * σ s ξ)/(lemma2L (σ r ξ * σ s ξ))^20)) :
    let x := σ r ξ * σ s ξ
    lemma2R₀ htr hnm ξ hr hs Iξ A₀ (lemma2PaperZ x) ⊤ +
      (∑ p ∈ lemma2PaperPrimes ξ x, lemma2R₀ htr hnm ξ hr hs Iξ A₀ (lemma2PaperZ x) p) ≤
        lemmaOneConstant * x / (lemma2L x)^3 := by
  let x := σ r ξ * σ s ξ
  let C := lemma2Level x B
  let P := lemma2PaperPrimes ξ x
  let Q := insert ⊤ P
  let z := lemma2PaperZ x
  have hx : 1 ≤ x := by
    have hp : (0:ℝ)<((QuadraticAlgebra.norm ξ:ℤ):ℝ) := by
      rw [σ_norm htr hnm]
      exact mul_pos hr hs
    change 1≤σ r ξ*σ s ξ
    rw [←σ_norm htr hnm]
    exact_mod_cast (show (0:ℤ)<QuadraticAlgebra.norm ξ by exact_mod_cast hp)
  have hB1 : 1 ≤ B := by omega
  have hC : 1 ≤ C := (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/3)).trans
    (lemma2_one_third_le_level hx hB1 hX)
  have hQ (q : Id) (hq : q ∈ Q) : q ≠ ⊥ ∧ sf q ∧ lemma2Rough q z ∧ normI q ≤ x^(1/3:ℝ) :=
    lemma2_paper_rows hx hq
  have hcap (q : Id) (hq : q ∈ Q) : normI q * lemma2Cutoff x A₀ q ≤ C :=
    lemma2_product_cutoff_le_level hx hB1 hA hX (hQ q hq).1 (hQ q hq).2.2.2
  have h₁ := lemma2_R₀_le_lemma1_sum htr hnm ξ hr hs Iξ A₀ C (zero_le_one.trans hC) Q z
    (fun q hq => ⟨(hQ q hq).1,(hQ q hq).2.1,(hQ q hq).2.2.1⟩) hcap
  have h₂ := direct_lemma1_log_saving htr hnm hr1 ξ hr hs Iξ C hC hI₀ hIx B hB le_rfl hAP
  have h := h₁.trans h₂
  have hP : (⊤:Id) ∉ P := by
    intro hmem
    have hp := (Finset.mem_filter.mp hmem).2.1
    apply hp.not_isUnit
    rw [←Ideal.one_eq_top]
    exact isUnit_one
  change (∑ q ∈ insert ⊤ P, lemma2R₀ htr hnm ξ hr hs Iξ A₀ z q) ≤ _ at h
  rw [Finset.sum_insert hP] at h
  exact h

end Zsqrt3Chen.GoldenDirectSieve

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

abbrev Pair := Id × Id
abbrev pairIdeal (m : Pair) : Id := m.1*m.2


def paperPairCondition (_ξ : GZ) (x : ℝ) (m : Pair) : Prop :=
  Prime m.1 ∧ Prime m.2 ∧ x^(1/10:ℝ) ≤ normI m.1 ∧ normI m.1 < x^(1/3:ℝ) ∧
  x^(1/3:ℝ) ≤ normI m.2 ∧ normI m.2 < Real.sqrt (x / normI m.1)

noncomputable def paperPairs (ξ : GZ) (x : ℝ) : Finset Pair :=
  ((bounded x).product (bounded x)).filter (paperPairCondition ξ x)

private theorem pair_norm_lt_of_condition {ξ : GZ} {x : ℝ} (hx : 1 < x) {m : Pair}
    (hm : paperPairCondition ξ x m) :
    pairIdeal m ≠ ⊥ ∧ normI (pairIdeal m) < x := by
  obtain ⟨hp,hq,_,hpN,_,hqN⟩ := hm
  have hN : 0 < normI m.1 := zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
  have hpX := hpN.trans_le (show x^(1/3:ℝ) ≤ x from by
    simpa using (Real.rpow_le_rpow_of_exponent_le hx.le (show (1/3:ℝ) ≤ 1 by norm_num)))
  have hy : 1 < x / normI m.1 := (lt_div_iff₀ hN).mpr (by simpa using hpX)
  have hroot : Real.sqrt (x / normI m.1) ≤ x / normI m.1 := by
    have he := Real.sq_sqrt (zero_le_one.trans hy.le)
    nlinarith [Real.sqrt_nonneg (x / normI m.1)]
  have hmul := (lt_div_iff₀ hN).mp (hqN.trans_le hroot)
  refine ⟨mul_ne_zero hp.ne_zero hq.ne_zero,?_⟩
  simpa only [pairIdeal,normI_mul,mul_comm] using hmul


theorem mem_paperPairs {ξ : GZ} {x : ℝ} (hx : 1 < x) {m : Pair} :
    m ∈ paperPairs ξ x ↔ paperPairCondition ξ x m := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro hm
    obtain ⟨h0,hN⟩ := pair_norm_lt_of_condition hx hm
    have h1 : m.1 ∣ pairIdeal m := ⟨m.2,rfl⟩
    have h2 : m.2 ∣ pairIdeal m := ⟨m.1,mul_comm _ _⟩
    have hX := zero_le_one.trans hx.le
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(mem_bounded hX).mpr ⟨hm.1.ne_zero,(normI_le_of_dvd h0 h1).trans hN.le⟩,
      (mem_bounded hX).mpr ⟨hm.2.1.ne_zero,(normI_le_of_dvd h0 h2).trans hN.le⟩⟩,hm⟩

theorem pair_norm_lt {ξ : GZ} {x : ℝ} (hx : 1 < x) {m : Pair} (hm : m ∈ paperPairs ξ x) :
    pairIdeal m ≠ ⊥ ∧ normI (pairIdeal m) < x :=
  pair_norm_lt_of_condition hx ((mem_paperPairs hx).mp hm)

theorem pair_log_pos {ξ : GZ} {x : ℝ} (hx : 1 < x) {m : Pair} (hm : m ∈ paperPairs ξ x) :
    0 < Real.log (x / normI (pairIdeal m)) := by
  obtain ⟨hm0,hmx⟩ := pair_norm_lt hx hm
  have hN := zero_lt_one.trans_le (normI_ge_one hm0)
  exact Real.log_pos ((lt_div_iff₀ hN).mpr (by simpa using hmx))


noncomputable def strictBox {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    {W H : ℝ} (hW : 0<W) (hH : 0<H) : Finset GZ :=
  (cellPoints htr hnm 0 0 hW hH).filter (fun β => σ r β < W ∧ σ s β < H)

theorem mem_strictBox {r s W H : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (hW : 0<W) (hH : 0<H) {β : GZ} :
    β ∈ strictBox htr hnm hW hH ↔ 0<σ r β ∧ σ r β<W ∧ 0<σ s β ∧ σ s β<H := by
  rw [strictBox,Finset.mem_filter,mem_cellPoints]
  simp only [inCell,zero_add]
  exact ⟨fun ⟨⟨a,_,c,_⟩,b,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨⟨a,b.le,c,d.le⟩,b,d⟩⟩

private theorem σ_sub (r : ℝ) (a b : GZ) : σ r (a-b) = σ r a-σ r b := by
  simp [σ,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub]; ring


theorem complement_mem_strictBox {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    {ξ β : GZ} (hr : 0<σ r ξ) (hs : 0<σ s ξ) :
    ξ-β ∈ strictBox htr hnm hr hs ↔ β ∈ strictBox htr hnm hr hs := by
  rw [mem_strictBox,mem_strictBox,σ_sub,σ_sub]
  constructor
  · rintro ⟨a,b,c,d⟩; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,d⟩; exact ⟨by linarith,by linarith,by linarith,by linarith⟩


noncomputable def paperSmallPrimes (ξ : GZ) (z : ℝ) : Finset Id :=
  (lemma2SmallPrimes z).filter (fun p => ¬p ∣ prin ξ)


def siftCondition (ξ : GZ) (z : ℝ) (β : GZ) : Prop :=
  ∀ p ∈ paperSmallPrimes ξ z, ¬p ∣ prin (ξ-β)

noncomputable def switchedSet {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) : Finset GZ :=
  (strictBox htr hnm hr hs).filter (siftCondition ξ z)

theorem prime_candidate_survives {ξ β : GZ} {z : ℝ}
    (hp : Prime (prin (ξ-β))) (hN : z < normI (prin (ξ-β))) :
    siftCondition ξ z β := by
  intro p hpm hd
  obtain ⟨hp',hN'⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hpm).1).2
  have hrev := ((hp'.dvd_prime_iff_associated hp).mp hd).dvd_dvd.2
  exact (not_lt_of_ge ((normI_le_of_dvd hp'.ne_zero hrev).trans hN'.le)) hN


noncomputable def rowWeight (x : ℝ) (m : Pair) (β : GZ) : ℝ :=
  if pairIdeal m ∣ prin β then
    lambdaI (quotI (prin β) (pairIdeal m)) / Real.log (x / normI (pairIdeal m))
  else 0


noncomputable def paperA₀ (ξ : GZ) (x : ℝ) (β : GZ) : ℝ :=
  ∑ m ∈ paperPairs ξ x, rowWeight x m β

private theorem lambda_nonneg (I : Id) : 0 ≤ lambdaI I := by
  unfold lambdaI
  split_ifs with h
  · exact Real.log_nonneg (normI_ge_one h.choose_spec.1.ne_zero)
  · exact le_rfl

theorem rowWeight_nonneg {ξ : GZ} {x : ℝ} (hx : 1<x) {m : Pair} (hm : m ∈ paperPairs ξ x) (β : GZ) :
    0 ≤ rowWeight x m β := by
  unfold rowWeight
  split_ifs
  · exact div_nonneg (lambda_nonneg _) (pair_log_pos hx hm).le
  · exact le_rfl


theorem third_prime_iff {I : Id} (hI : I≠⊥) {β : GZ} :
    (∃ P : Id, Prime P ∧ prin β = I*P) ↔ I ∣ prin β ∧ Prime (quotI (prin β) I) := by
  constructor
  · rintro ⟨P,hP,he⟩
    have hd : I∣prin β := ⟨P,he⟩
    have hq : quotI (prin β) I = P := mul_left_cancel₀ hI
      ((quotI_spec (Ideal.dvd_iff_le.mp hd)).symm.trans he)
    exact ⟨hd,hq.symm ▸ hP⟩
  · rintro ⟨hd,hp⟩
    exact ⟨_,hp,quotI_spec (Ideal.dvd_iff_le.mp hd)⟩


noncomputable def retainedRows {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z δ : ℝ) (m : Pair) : Finset GZ :=
  (strictBox htr hnm hr hs).filter (fun β =>
    Prime (prin (ξ-β)) ∧ z < normI (prin (ξ-β)) ∧ pairIdeal m ∣ prin β ∧
    Prime (quotI (prin β) (pairIdeal m)) ∧
    (x / normI (pairIdeal m))^(1-δ) < normI (quotI (prin β) (pairIdeal m)))


theorem retainedRows_le_switched {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z δ : ℝ)
    (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    (1-δ) * (∑ m ∈ paperPairs ξ x, ((retainedRows htr hnm ξ hr hs x z δ m).card:ℝ)) ≤
      ∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β := by
  let x := σ r ξ*σ s ξ
  let S := switchedSet htr hnm ξ hr hs z
  let P := paperPairs ξ x
  let T := retainedRows htr hnm ξ hr hs x z δ
  change (1-δ)*(∑ m ∈ P, ((T m).card:ℝ)) ≤ ∑ β ∈ S, paperA₀ ξ x β
  have row (m : Pair) (hm : m∈P) :
      (1-δ)*((T m).card:ℝ) ≤ ∑ β ∈ S, rowWeight x m β := by
    have hsT : T m ⊆ S := by
      intro β hβ
      obtain ⟨hb,hp,hN,_,_,_⟩ := Finset.mem_filter.mp hβ
      exact Finset.mem_filter.mpr ⟨hb,prime_candidate_survives hp hN⟩
    have hlog := pair_log_pos hx hm
    obtain ⟨hm0,_⟩ := pair_norm_lt hx hm
    have hxN : 0 < x / normI (pairIdeal m) :=
      div_pos (zero_lt_one.trans hx) (zero_lt_one.trans_le (normI_ge_one hm0))
    calc
      _ = ∑ _β ∈ T m,(1-δ) := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ β ∈ T m, rowWeight x m β := by
        refine Finset.sum_le_sum (fun β hβ => ?_)
        obtain ⟨_,_,_,hd,hP,hN⟩ := Finset.mem_filter.mp hβ
        rw [rowWeight,ite_eq_left hd]
        have hw := lambdaI_power _ hP 0
        simp only [Nat.zero_add,pow_one] at hw
        rw [hw,le_div_iff₀ hlog]
        have hn := Real.log_le_log (Real.rpow_pos_of_pos hxN _) hN.le
        rwa [Real.log_rpow hxN] at hn
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsT (fun β _ _ => rowWeight_nonneg hx hm β)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ m ∈ P, ∑ β ∈ S, rowWeight x m β := Finset.sum_le_sum row
    _ = _ := Finset.sum_comm

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def pairLogCoordinate (x : ℝ) (p : Id) : ℝ :=
  Real.log (normI p)/Real.log x

theorem mem_paperPairs_log_range {ξ : GZ} {x : ℝ} (hx : 1<x) {m : Pair} :
    m∈paperPairs ξ x ↔ Prime m.1 ∧ Prime m.2 ∧
      1/10 ≤ pairLogCoordinate x m.1 ∧ pairLogCoordinate x m.1 < 1/3 ∧
      1/3 ≤ pairLogCoordinate x m.2 ∧ pairLogCoordinate x m.2 < (1-pairLogCoordinate x m.1)/2 := by
  rw [mem_paperPairs hx,paperPairCondition]
  by_cases hp : Prime m.1
  · by_cases hq : Prime m.2
    · have hx₀ := zero_lt_one.trans hx
      have hp₀ := zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
      have hq₀ := zero_lt_one.trans_le (normI_ge_one hq.ne_zero)
      have hL := Real.log_pos hx
      have hlow (a : ℝ) {p : Id} (hn : 0<normI p) : x^a≤normI p ↔ a≤pairLogCoordinate x p := by
        rw [←Real.log_le_log_iff (Real.rpow_pos_of_pos hx₀ _) hn,Real.log_rpow hx₀,
          pairLogCoordinate,le_div_iff₀ hL]
      have hu : normI m.1 < x^(1/3:ℝ) ↔ pairLogCoordinate x m.1 < 1/3 := by
        rw [←Real.log_lt_log_iff hp₀ (Real.rpow_pos_of_pos hx₀ _),Real.log_rpow hx₀,
          pairLogCoordinate,div_lt_iff₀ hL,mul_comm]
      have hlast : normI m.2 < Real.sqrt (x/normI m.1) ↔
          pairLogCoordinate x m.2 < (1-pairLogCoordinate x m.1)/2 := by
        have hY := div_pos hx₀ hp₀
        rw [←Real.log_lt_log_iff hq₀ (Real.sqrt_pos.mpr hY),Real.log_sqrt hY.le,
          Real.log_div hx₀.ne' hp₀.ne',pairLogCoordinate,div_lt_iff₀ hL,pairLogCoordinate]
        rw [show (1-Real.log (normI m.1)/Real.log x)/2*Real.log x=
          (Real.log x-Real.log (normI m.1))/2 by field_simp]
      simp only [hp,hq,true_and,hlow _ hp₀,hlow _ hq₀,hu,hlast]
    · simp [hq]
  · simp [hp]

theorem paperPairs_log_gap {ξ : GZ} {x : ℝ} (hx : 1<x) {m : Pair} (hm : m∈paperPairs ξ x) :
    (1/3:ℝ) < 1-pairLogCoordinate x m.1-pairLogCoordinate x m.2 := by
  obtain ⟨_,_,_,hu,_,hv⟩ := (mem_paperPairs_log_range hx).mp hm
  linarith

noncomputable def paperPairNormSum (ξ : GZ) (x : ℝ) : ℝ :=
  ∑ m∈paperPairs ξ x, 1/(normI m.1*normI m.2*Real.log (x/normI (pairIdeal m)))


theorem paperPairNormSum_log_eq {ξ : GZ} {x : ℝ} (hx : 1<x) :
    Real.log x * paperPairNormSum ξ x =
      ∑ m∈paperPairs ξ x, ((normI m.1)⁻¹*(normI m.2)⁻¹)*
        (1-pairLogCoordinate x m.1-pairLogCoordinate x m.2)⁻¹ := by
  unfold paperPairNormSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  obtain ⟨hp,hq,_,hu,_,hv⟩ := (mem_paperPairs_log_range hx).mp hm
  have hp₀ := zero_lt_one.trans_le (normI_ge_one hp.ne_zero)
  have hq₀ := zero_lt_one.trans_le (normI_ge_one hq.ne_zero)
  have hx₀ := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hC : 0<1-pairLogCoordinate x m.1-pairLogCoordinate x m.2 := by linarith
  have he : Real.log (x/normI (pairIdeal m)) =
      Real.log x*(1-pairLogCoordinate x m.1-pairLogCoordinate x m.2) := by
    rw [pairIdeal,normI_mul,Real.log_div hx₀.ne' (mul_ne_zero hp₀.ne' hq₀.ne'),
      Real.log_mul hp₀.ne' hq₀.ne',pairLogCoordinate,pairLogCoordinate]
    field_simp
    ring
  rw [he]
  field_simp [hp₀.ne',hq₀.ne',hL.ne',hC.ne']

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open scoped Classical BigOperators Interval
open MeasureTheory

noncomputable def abelTheta (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n

noncomputable def reciprocalLogKernel (t : ℝ) : ℝ := (t*Real.log t)⁻¹

noncomputable def abelReciprocalInterval (c : ℕ → ℝ) (A B : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, reciprocalLogKernel n * c n

private noncomputable def recLogD (t : ℝ) : ℝ := -(Real.log t+1)/(t*Real.log t)^2
private noncomputable def recLogJ (t : ℝ) : ℝ := (Real.log t+1)/(t*(Real.log t)^2)
private noncomputable def recLogPrim (t : ℝ) : ℝ := Real.log (Real.log t)-(Real.log t)⁻¹

private theorem recLog_deriv {t : ℝ} (ht : 1<t) :
    HasDerivAt reciprocalLogKernel (recLogD t) t := by
  have ht₀ := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  have hd0 : HasDerivAt (fun y : ℝ => y*Real.log y) (Real.log t+t*t⁻¹) t := by
    rw [show (fun y : ℝ => y*Real.log y)=id*Real.log from rfl]
    simpa only [one_mul,id_eq] using (hasDerivAt_id t).mul (Real.hasDerivAt_log ht₀.ne')
  have hd : HasDerivAt reciprocalLogKernel (-(Real.log t+t*t⁻¹)/(t*Real.log t)^2) t :=
    hd0.inv (mul_ne_zero ht₀.ne' hL.ne')
  convert hd using 1
  unfold recLogD
  field_simp [ht₀.ne',hL.ne']

private theorem recLog_time_deriv {t : ℝ} (ht : 1<t) :
    (deriv reciprocalLogKernel t)*t = -recLogJ t := by
  rw [(recLog_deriv ht).deriv]
  unfold recLogD recLogJ
  field_simp [(zero_lt_one.trans ht).ne',(Real.log_pos ht).ne']

private theorem recLogJ_nonneg {t : ℝ} (ht : 1<t) : 0≤recLogJ t := by
  unfold recLogJ
  have hL := Real.log_pos ht
  have ht₀ := zero_lt_one.trans ht
  positivity

private theorem recLogPrim_deriv {t : ℝ} (ht : 1<t) :
    HasDerivAt recLogPrim (recLogJ t) t := by
  have ht₀ := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  have hd := Real.hasDerivAt_log ht₀.ne'
  have he : HasDerivAt recLogPrim ((Real.log t)⁻¹*t⁻¹ - (-t⁻¹/(Real.log t)^2)) t :=
    ((Real.hasDerivAt_log hL.ne').comp t hd).sub (hd.inv hL.ne')
  convert he using 1
  unfold recLogJ
  field_simp [ht₀.ne',hL.ne']; ring

private theorem recLogD_contOn {A B : ℝ} (hA : 1<A) :
    ContinuousOn (deriv reciprocalLogKernel) (Set.Icc A B) := by
  have hC : ContinuousOn recLogD (Set.Icc A B) := by
    intro t ht
    have ht₁ := hA.trans_le ht.1
    have ht₀ := zero_lt_one.trans ht₁
    have hl := Real.continuousAt_log ht₀.ne'
    have hm : ContinuousAt (fun y => (y*Real.log y)^2) t := (continuousAt_id.mul hl).pow 2
    have hn : ContinuousAt (fun y => -(Real.log y+1)) t := (hl.add continuousAt_const).neg
    exact (hn.div hm (pow_ne_zero _ (mul_ne_zero ht₀.ne' (Real.log_pos ht₁).ne'))).continuousWithinAt
  exact hC.congr (fun t ht => (recLog_deriv (hA.trans_le ht.1)).deriv)

private theorem recLogJ_contOn {A B : ℝ} (hA : 1<A) :
    ContinuousOn recLogJ (Set.Icc A B) := by
  intro t ht
  have ht₁ := hA.trans_le ht.1
  have ht₀ := zero_lt_one.trans ht₁
  have hl := Real.continuousAt_log ht₀.ne'
  have hm : ContinuousAt (fun y => y*(Real.log y)^2) t := continuousAt_id.mul (hl.pow 2)
  have hn : ContinuousAt (fun y => Real.log y+1) t := hl.add continuousAt_const
  exact (hn.div hm (mul_ne_zero ht₀.ne'
    (pow_ne_zero _ (Real.log_pos ht₁).ne'))).continuousWithinAt

private theorem recLog_kernel_mul {t : ℝ} (ht : 1<t) :
    reciprocalLogKernel t*t = (Real.log t)⁻¹ := by
  unfold reciprocalLogKernel
  field_simp [(zero_lt_one.trans ht).ne',(Real.log_pos ht).ne']


theorem abel_reciprocal_interval_error (c : ℕ → ℝ) {A B ε : ℝ}
    (hA : 1<A) (hAB : A≤B) (_hε : 0≤ε)
    (hθ : ∀ t∈Set.Icc A B, |abelTheta c t-t|≤ε*t) :
    |abelReciprocalInterval c A B - Real.log (Real.log B/Real.log A)| ≤
      ε*(Real.log (Real.log B/Real.log A)+2/Real.log A) := by
  let F := reciprocalLogKernel
  let θ := abelTheta c
  let R (t : ℝ) := deriv F t*θ t+recLogJ t
  have hA₀ : 0<A := zero_lt_one.trans hA
  have hB := hA.trans_le hAB
  have hlA := Real.log_pos hA
  have hlB := Real.log_pos hB
  have hD : ContinuousOn (deriv F) (Set.Icc A B) := recLogD_contOn hA
  have hJ : ContinuousOn recLogJ (Set.Icc A B) := recLogJ_contOn hA
  have hDid : IntervalIntegrable (fun t => deriv F t*θ t) volume A B := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hAB).mpr
    exact integrableOn_mul_sum_Icc c hA₀.le hD.integrableOn_Icc
  have hJid : IntervalIntegrable recLogJ volume A B := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hAB).mpr
    exact hJ.integrableOn_Icc
  have hRid : IntervalIntegrable R volume A B := hDid.add hJid
  have heJ : (∫ t in A..B,recLogJ t)=recLogPrim B-recLogPrim A := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hJid
    intro t ht
    rw [Set.uIcc_of_le hAB] at ht
    exact recLogPrim_deriv (hA.trans_le ht.1)
  have hAb := sum_mul_eq_sub_sub_integral_mul (f:=F) c hA₀.le hAB
    (fun t ht => (recLog_deriv (hA.trans_le ht.1)).differentiableAt) hD.integrableOn_Icc
  rw [←intervalIntegral.integral_of_le hAB] at hAb
  change abelReciprocalInterval c A B =
      F B * θ B - F A * θ A - (∫ t in A..B, deriv F t*θ t) at hAb
  have hRe : (∫ t in A..B,R t) =
      (∫ t in A..B,deriv F t*θ t)+(∫ t in A..B,recLogJ t) :=
    intervalIntegral.integral_add hDid hJid
  let EA := F A*(θ A-A)
  let EB := F B*(θ B-B)
  have hExact : abelReciprocalInterval c A B - Real.log (Real.log B/Real.log A) =
      EB-EA-(∫ t in A..B,R t) := by
    rw [hAb,hRe,heJ,Real.log_div hlB.ne' hlA.ne']
    dsimp only [EA,EB,recLogPrim]
    linear_combination recLog_kernel_mul hB - recLog_kernel_mul hA
  have hEnd (t : ℝ) (ht : t∈Set.Icc A B) :
      |F t*(θ t-t)| ≤ ε*(Real.log t)⁻¹ := by
    have ht₁ := hA.trans_le ht.1
    have hF : 0≤F t := inv_nonneg.mpr (mul_nonneg (zero_lt_one.trans ht₁).le (Real.log_pos ht₁).le)
    rw [abs_mul,abs_of_nonneg hF]
    calc
      _ ≤ F t*(ε*t) := mul_le_mul_of_nonneg_left (hθ t ht) hF
      _ = ε*(F t*t) := by ring
      _ = _ := by rw [recLog_kernel_mul ht₁]
  have hRight : |∫ t in A..B,R t| ≤ ε*(recLogPrim B-recLogPrim A) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hAB).trans ?_
    rw [←heJ,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hAB hRid.abs (hJid.const_mul _)
    intro t ht
    have ht₁ := hA.trans_le ht.1
    have hD' : deriv F t≤0 := by
      have hD'' := (recLog_deriv ht₁).deriv
      rw [hD'']
      unfold recLogD
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.log_pos ht₁]) (sq_nonneg _)
    have hd' : deriv F t*t = -recLogJ t := recLog_time_deriv ht₁
    have hR' : R t=deriv F t*(θ t-t) := by dsimp only [R]; rw [mul_sub,hd']; ring
    rw [hR',abs_mul,abs_of_nonpos hD']
    calc
      _ ≤ -(deriv F t)*(ε*t) := mul_le_mul_of_nonneg_left (hθ t ht) (neg_nonneg.mpr hD')
      _ = ε*(-(deriv F t*t)) := by ring
      _ = _ := by rw [hd',neg_neg]
  rw [hExact]
  have htri : |EB-EA-(∫ t in A..B,R t)| ≤ |EB|+|EA|+|∫ t in A..B,R t| := by
    have h1 := norm_sub_le (EB-EA) (∫ t in A..B,R t)
    have h2 := norm_sub_le EB EA
    simp only [Real.norm_eq_abs] at h1 h2
    linarith
  refine htri.trans ?_
  calc
    _ ≤ ε*(Real.log B)⁻¹ + ε*(Real.log A)⁻¹ + ε*(recLogPrim B-recLogPrim A) :=
      ( add_le_add (add_le_add (hEnd B ⟨hAB,le_rfl⟩) (hEnd A ⟨le_rfl,hAB⟩)) hRight)
    _ = _ := by rw [Real.log_div hlB.ne' hlA.ne']; unfold recLogPrim; ring

end Zsqrt3Chen.HinzSwitch

end

section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

noncomputable def idealNatNorm (q : Id) : ℕ := Nat.card (GI ⧸ q)

private theorem ideal_natNorm_coe (q : Id) : (idealNatNorm q:ℝ) = normI q := rfl

noncomputable def primeIdealsOfNorm (n : ℕ) : Finset Id :=
  (bounded n).filter (fun p => Prime p ∧ idealNatNorm p=n)

theorem mem_primeIdealsOfNorm {n : ℕ} {p : Id} :
    p∈primeIdealsOfNorm n ↔ Prime p ∧ idealNatNorm p=n := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨hp,he⟩
    refine Finset.mem_filter.mpr ⟨(mem_bounded (Nat.cast_nonneg n)).mpr ⟨hp.ne_zero,?_⟩,hp,he⟩
    rw [←ideal_natNorm_coe,he]

noncomputable def primeThetaCoeff (n : ℕ) : ℝ :=
  ∑ p∈primeIdealsOfNorm n, Real.log (normI p)

noncomputable def primeIdealTheta (X : ℝ) : ℝ :=
  ∑ p∈bounded X with Prime p, Real.log (normI p)

noncomputable def primeIdealHarmonic (A B : ℝ) : ℝ :=
  ∑ p∈bounded B with Prime p ∧ A<normI p, (normI p)⁻¹

theorem sum_primes_grouped_by_norm {X : ℝ} (hX : 0≤X)
    (J : Finset ℕ) (hJ : ∀ n∈J,(n:ℝ)≤X) (w : Id → ℝ) :
    (∑ p∈bounded X with Prime p ∧ idealNatNorm p∈J,w p) =
      ∑ n∈J, ∑ p∈primeIdealsOfNorm n,w p := by
  let S := (bounded X).filter (fun p => Prime p ∧ idealNatNorm p∈J)
  have hmap (p : Id) (hp : p∈S) : idealNatNorm p∈J := (Finset.mem_filter.mp hp).2.2
  have hf (n : ℕ) (hn : n∈J) : S.filter (fun p=>idealNatNorm p=n) = primeIdealsOfNorm n := by
    ext p
    rw [mem_primeIdealsOfNorm]
    constructor
    · intro hp
      obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
      exact ⟨(Finset.mem_filter.mp hp).2.1,he⟩
    · rintro ⟨hp,he⟩
      have hN : normI p≤X := by rw [←ideal_natNorm_coe,he]; exact hJ n hn
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨(mem_bounded hX).mpr ⟨hp.ne_zero,hN⟩,hp,he.symm ▸ hn⟩,he⟩
  change (∑ p∈S,w p) = _
  calc
    _ = ∑ n∈J,∑ p∈S with idealNatNorm p=n,w p :=
      (Finset.sum_fiberwise_of_maps_to hmap w).symm
    _ = _ := Finset.sum_congr rfl (fun n hn => by rw [hf n hn])

theorem primeIdealTheta_grouped {X : ℝ} (hX : 0≤X) :
    primeIdealTheta X = abelTheta primeThetaCoeff X := by
  unfold primeIdealTheta abelTheta primeThetaCoeff
  have hSet : (bounded X).filter (fun p => Prime p) =
      (bounded X).filter (fun p => Prime p ∧ idealNatNorm p∈Finset.Icc 0 ⌊X⌋₊) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hb,hp⟩
      have hN : idealNatNorm p≤⌊X⌋₊ := (Nat.le_floor_iff hX).mpr
        ((ideal_natNorm_coe p).symm ▸ (mem_bounded hX).mp hb |>.2)
      exact ⟨hb,hp,Finset.mem_Icc.mpr ⟨Nat.zero_le _,hN⟩⟩
    · rintro ⟨hb,hp,_⟩
      exact ⟨hb,hp⟩
  rw [hSet]
  refine sum_primes_grouped_by_norm hX _ (fun n hn => ?_) _
  exact (Nat.le_floor_iff hX).mp (Finset.mem_Icc.mp hn).2


theorem primeIdealHarmonic_grouped {A B : ℝ} (hA : 0≤A) (hAB : A≤B) :
    primeIdealHarmonic A B = abelReciprocalInterval primeThetaCoeff A B := by
  have hB := hA.trans hAB
  let J := Finset.Ioc ⌊A⌋₊ ⌊B⌋₊
  have hSet : (bounded B).filter (fun p => Prime p ∧ A<normI p) =
      (bounded B).filter (fun p => Prime p ∧ idealNatNorm p∈J) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hb,hp,hL⟩
      have hN : idealNatNorm p≤⌊B⌋₊ := (Nat.le_floor_iff hB).mpr
        ((ideal_natNorm_coe p).symm ▸ (mem_bounded hB).mp hb |>.2)
      have hL' := (Nat.floor_lt hA).mpr (show A<(idealNatNorm p:ℝ) by rwa [ideal_natNorm_coe])
      exact ⟨hb,hp,Finset.mem_Ioc.mpr ⟨hL',hN⟩⟩
    · rintro ⟨hb,hp,hJ⟩
      have h := (Nat.floor_lt hA).mp (Finset.mem_Ioc.mp hJ).1
      exact ⟨hb,hp,ideal_natNorm_coe p ▸ h⟩
  unfold primeIdealHarmonic abelReciprocalInterval
  rw [hSet,sum_primes_grouped_by_norm hB J (fun n hn =>
    (Nat.le_floor_iff hB).mp (Finset.mem_Ioc.mp hn).2)]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  unfold primeThetaCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  obtain ⟨hp,he⟩ := mem_primeIdealsOfNorm.mp hp
  have hpos : 1<normI p := lt_of_lt_of_le (by norm_num)
    (HinzBadPrimePowers.two_le_prime_norm hp)
  have hN : normI p=(n:ℝ) := by rw [←ideal_natNorm_coe,he]
  rw [←hN]
  unfold reciprocalLogKernel
  field_simp [(zero_lt_one.trans hpos).ne',(Real.log_pos hpos).ne']

theorem prime_ideal_harmonic_interval_error {A B ε : ℝ}
    (hA : 1<A) (hAB : A≤B) (hε : 0≤ε)
    (hθ : ∀ t∈Set.Icc A B, |primeIdealTheta t-t|≤ε*t) :
    |primeIdealHarmonic A B - Real.log (Real.log B/Real.log A)| ≤
      ε*(Real.log (Real.log B/Real.log A)+2/Real.log A) := by
  have hA₀ : 0≤A := by linarith
  rw [primeIdealHarmonic_grouped hA₀ hAB]
  apply abel_reciprocal_interval_error primeThetaCoeff hA hAB hε
  intro t ht
  rw [←primeIdealTheta_grouped (hA₀.trans ht.1)]
  exact hθ t ht


def PrimeIdealThetaPNT : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ T : ℝ, 1<T ∧ ∀ t : ℝ, T≤t → |primeIdealTheta t-t|≤ε*t

theorem prime_ideal_harmonic_log_scale {x a b ε : ℝ}
    (hx : Real.exp 10 ≤ x) (ha : 1/10≤a) (hab : a≤b) (hb : b≤1/2)
    (hε : 0≤ε) (hθ : ∀ t : ℝ, x^(1/10:ℝ)≤t → |primeIdealTheta t-t|≤ε*t) :
    |primeIdealHarmonic (x^a) (x^b)-Real.log (b/a)|≤ε*(Real.log 5+2) := by
  have hx₁ : 1<x := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hx
  have hx₀ := zero_lt_one.trans hx₁
  have hL := Real.log_pos hx₁
  have hL' : 10≤Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 10) hx
    rwa [Real.log_exp] at h
  have ha₀ : 0<a := by linarith
  have hb₀ := ha₀.trans_le hab
  have hA : 1<x^a := Real.one_lt_rpow hx₁ ha₀
  have hAB := Real.rpow_le_rpow_of_exponent_le hx₁.le hab
  have hcut := Real.rpow_le_rpow_of_exponent_le hx₁.le ha
  have hABel := prime_ideal_harmonic_interval_error hA hAB hε
    (fun t ht => hθ t (hcut.trans ht.1))
  have hratio : Real.log (x^b)/Real.log (x^a)=b/a := by
    rw [Real.log_rpow hx₀,Real.log_rpow hx₀]
    field_simp [hL.ne',ha₀.ne']
  rw [hratio] at hABel
  refine hABel.trans (mul_le_mul_of_nonneg_left ?_ hε)
  have hba : b/a≤5 := (div_le_iff₀ ha₀).mpr (by linarith)
  have hLg := Real.log_le_log (div_pos hb₀ ha₀) hba
  have haL : 1≤Real.log (x^a) := by
    rw [Real.log_rpow hx₀]
    exact (show (1:ℝ)=1/10*10 by norm_num).le.trans
      (mul_le_mul ha hL' (by norm_num) ha₀.le)
  exact add_le_add hLg (div_le_self (by norm_num) haL)


theorem prime_ideal_harmonic_uniform_of_PNT (hPNT : PrimeIdealThetaPNT) :
    ∀ η>0, ∃ X : ℝ, Real.exp 10≤X ∧
      ∀ x≥X, ∀ a b : ℝ, 1/10≤a → a≤b → b≤1/2 →
        |primeIdealHarmonic (x^a) (x^b)-Real.log (b/a)|≤η := by
  intro η hη
  have hL5 : 0≤Real.log 5 := Real.log_nonneg (by norm_num)
  let C := Real.log 5+2
  have hC : 0<C := by dsimp [C]; linarith
  obtain ⟨T,hT,hθ⟩ := hPNT (η/C) (div_pos hη hC)
  let X := max (Real.exp 10) (T^(10:ℝ))
  refine ⟨X,le_max_left _ _,?_⟩
  intro x hx a b ha hab hb
  have hx' := (le_max_left (Real.exp 10) (T^(10:ℝ))).trans hx
  have hTx : T≤x^(1/10:ℝ) := by
    have hP := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hT.le) (10:ℝ))
      ((le_max_right (Real.exp 10) (T^(10:ℝ))).trans hx) (by norm_num : (0:ℝ)≤1/10)
    rw [←Real.rpow_mul (zero_le_one.trans hT.le),show (10:ℝ)*(1/10)=1 by norm_num,Real.rpow_one] at hP
    exact hP
  have h := prime_ideal_harmonic_log_scale hx' ha hab hb (div_nonneg hη.le hC.le)
    (fun t ht => hθ t (hTx.trans ht))
  change _≤η/C*C at h
  rwa [div_mul_cancel₀ _ hC.ne'] at h


noncomputable def primeIdealHarmonicIco (A B : ℝ) : ℝ :=
  ∑ p∈bounded B with Prime p ∧ A≤normI p ∧ normI p<B, (normI p)⁻¹

noncomputable def primeIdealAtom (T : ℝ) : ℝ :=
  ∑ p∈bounded T with Prime p ∧ normI p=T, (normI p)⁻¹

theorem primeIdealAtom_nonneg (T : ℝ) (hT : 0≤T) : 0≤primeIdealAtom T := by
  unfold primeIdealAtom
  exact Finset.sum_nonneg (fun p hp => inv_nonneg.mpr
    (zero_le_one.trans (normI_ge_one ((mem_bounded hT).mp (Finset.mem_filter.mp hp).1).1)))


theorem primeIdealAtom_le {T M : ℝ} (hT : 1<T) (hθ : primeIdealTheta T≤M*T) :
    primeIdealAtom T≤M/Real.log T := by
  let S := (bounded T).filter (fun p => Prime p ∧ normI p=T)
  let P := (bounded T).filter (fun p => Prime p)
  have hT₀ := zero_lt_one.trans hT
  have hlT := Real.log_pos hT
  have hs : S⊆P := fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.1⟩
  have hsum : (∑ p∈S,Real.log (normI p)) ≤ primeIdealTheta T :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => Real.log_nonneg
      (normI_ge_one ((mem_bounded hT₀.le).mp (Finset.mem_filter.mp hp).1).1))
  change (∑ p∈S,(normI p)⁻¹) ≤ _
  calc
    _ = (∑ p∈S,Real.log (normI p))*(T*Real.log T)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [(Finset.mem_filter.mp hp).2.2]
      field_simp [hT₀.ne',hlT.ne']
    _ ≤ (M*T)*(T*Real.log T)⁻¹ :=
      mul_le_mul_of_nonneg_right (hsum.trans hθ) (inv_nonneg.mpr (mul_nonneg hT₀.le hlT.le))
    _ = _ := by field_simp [hT₀.ne',hlT.ne']


theorem primeIdealHarmonicIco_eq {A B : ℝ} (hA : 0≤A) (hAB : A≤B) :
    primeIdealHarmonicIco A B - primeIdealHarmonic A B = primeIdealAtom A - primeIdealAtom B := by
  let S := (bounded B).filter (fun p => Prime p ∧ A≤normI p)
  have hB := hA.trans hAB
  have hA₁ : S.filter (fun p => A<normI p) =
      (bounded B).filter (fun p => Prime p ∧ A<normI p) := by
    ext p
    simp only [S,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hb,hp,_⟩,hl⟩; exact ⟨hb,hp,hl⟩
    · rintro ⟨hb,hp,hl⟩; exact ⟨⟨hb,hp,hl.le⟩,hl⟩
  have hA₂ : S.filter (fun p => ¬A<normI p) =
      (bounded A).filter (fun p => Prime p ∧ normI p=A) := by
    ext p
    simp only [S,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hb,hp,hL⟩,hn⟩
      have he : normI p=A := le_antisymm (le_of_not_gt hn) hL
      exact ⟨(mem_bounded hA).mpr ⟨hp.ne_zero,he.le⟩,hp,he⟩
    · rintro ⟨ha,hp,he⟩
      exact ⟨⟨(mem_bounded hB).mpr ⟨hp.ne_zero,he.le.trans hAB⟩,hp,he.ge⟩,not_lt.mpr he.le⟩
  have hB₁ : S.filter (fun p => normI p<B) =
      (bounded B).filter (fun p => Prime p ∧ A≤normI p ∧ normI p<B) := by
    ext p
    simp only [S,Finset.mem_filter,and_assoc]
  have hB₂ : S.filter (fun p => ¬normI p<B) =
      (bounded B).filter (fun p => Prime p ∧ normI p=B) := by
    ext p
    simp only [S,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hb,hp,hL⟩,hn⟩
      exact ⟨hb,hp,le_antisymm ((mem_bounded hB).mp hb).2 (le_of_not_gt hn)⟩
    · rintro ⟨hb,hp,he⟩
      exact ⟨⟨hb,hp,hAB.trans he.ge⟩,not_lt.mpr he.ge⟩
  have hh₁ := Finset.sum_filter_add_sum_filter_not S (fun p => A<normI p) (fun p=>(normI p)⁻¹)
  have hh₂ := Finset.sum_filter_add_sum_filter_not S (fun p => normI p<B) (fun p=>(normI p)⁻¹)
  rw [hA₁,hA₂] at hh₁
  rw [hB₁,hB₂] at hh₂
  change primeIdealHarmonic A B+primeIdealAtom A= _ at hh₁
  change primeIdealHarmonicIco A B+primeIdealAtom B= _ at hh₂
  linear_combination hh₂-hh₁


theorem prime_ideal_harmonic_Ico_uniform_of_PNT (hPNT : PrimeIdealThetaPNT) :
    ∀ η>0, ∃ X : ℝ, Real.exp 10≤X ∧
      ∀ x≥X, ∀ a b : ℝ, 1/10≤a → a≤b → b≤1/2 →
        |primeIdealHarmonicIco (x^a) (x^b)-Real.log (b/a)|≤η := by
  intro η hη
  obtain ⟨Y,hY,hUIoc⟩ := prime_ideal_harmonic_uniform_of_PNT hPNT (η/2) (by positivity)
  obtain ⟨T,hT,hθ⟩ := hPNT 1 zero_lt_one
  let X := max Y (max (T^(10:ℝ)) (Real.exp (80/η)))
  refine ⟨X,hY.trans (le_max_left _ _),?_⟩
  intro x hx a b ha hab hb
  have hxY := (le_max_left Y _).trans hx
  have hx' := hY.trans hxY
  have hx₁ : 1<x := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hx'
  have hx₀ := zero_lt_one.trans hx₁
  have hL := Real.log_pos hx₁
  have ha₀ : 0<a := by linarith
  have hb₀ := ha₀.trans_le hab
  have hA := Real.one_lt_rpow hx₁ ha₀
  have hB := Real.one_lt_rpow hx₁ hb₀
  have hTx : T≤x^(1/10:ℝ) := by
    have he : T^(10:ℝ)≤x := ((le_max_left _ _).trans (le_max_right Y _)).trans hx
    have hP := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hT.le) (10:ℝ))
      he (by norm_num : (0:ℝ)≤1/10)
    rw [←Real.rpow_mul (zero_le_one.trans hT.le),show (10:ℝ)*(1/10)=1 by norm_num,Real.rpow_one] at hP
    exact hP
  have hL' : 80/η≤Real.log x := by
    have he : Real.exp (80/η)≤x := ((le_max_right _ _).trans (le_max_right Y _)).trans hx
    have h := Real.log_le_log (Real.exp_pos _) he
    rwa [Real.log_exp] at h
  have hAtom (d : ℝ) (hd : 1/10≤d) : primeIdealAtom (x^d)≤η/4 := by
    have hd₀ : 0<d := by linarith
    have ht : T≤x^d := hTx.trans (Real.rpow_le_rpow_of_exponent_le hx₁.le hd)
    have hΘ : primeIdealTheta (x^d) ≤ 2*x^d := by
      have h := (le_abs_self _).trans (hθ _ ht)
      linarith
    apply (primeIdealAtom_le (Real.one_lt_rpow hx₁ hd₀) hΘ).trans
    rw [Real.log_rpow hx₀]
    apply (div_le_iff₀ (mul_pos hd₀ hL)).mpr
    have hf : 8/η ≤ d*Real.log x := by
      exact (show 8/η = (1/10)*(80/η) by ring).le.trans
        (mul_le_mul hd hL' (by positivity) hd₀.le)
    have hh := mul_le_mul_of_nonneg_left hf (show 0≤η/4 by positivity)
    have he : η/4*(8/η)=2 := by field_simp [hη.ne']; norm_num
    rwa [he] at hh
  have hΔ := primeIdealHarmonicIco_eq (zero_lt_one.trans hA).le
    (Real.rpow_le_rpow_of_exponent_le hx₁.le hab)
  have hMain := hUIoc x hxY a b ha hab hb
  have h1 := primeIdealAtom_nonneg _ (zero_lt_one.trans hA).le
  have h2 := primeIdealAtom_nonneg _ (zero_lt_one.trans hB).le
  have htri := norm_add_le
    (primeIdealHarmonicIco (x^a) (x^b)-primeIdealHarmonic (x^a) (x^b))
    (primeIdealHarmonic (x^a) (x^b)-Real.log (b/a))
  simp only [Real.norm_eq_abs,sub_add_sub_cancel] at htri
  refine htri.trans ?_
  rw [hΔ]
  have htri' := norm_sub_le (primeIdealAtom (x^a)) (primeIdealAtom (x^b))
  simp only [Real.norm_eq_abs,abs_of_nonneg h1,abs_of_nonneg h2] at htri'
  linarith only [htri',hAtom a ha,hAtom b (ha.trans hab),hMain]


end Zsqrt3Chen.HinzSwitch

end
