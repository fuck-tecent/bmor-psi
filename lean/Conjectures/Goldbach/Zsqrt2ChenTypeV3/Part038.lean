import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part030
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part040

/-! Adapted from aesisverystrong, AntQgold5HinzObstructionFreeChen
(614d6d9b1, Apache-2.0).

The charge for reciprocal totients allows a factor of two at the ramified
prime. Summing over the divisors first gives the constant 480 in CΦ. -/

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzAssociateBound HinzBadPrimePowers
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

private theorem strict_box_weak {r s W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {b : GZ} (hb : b∈strictBox htr hnm hW hH) :
    0<σ r b ∧ σ r b≤W ∧ 0<σ s b ∧ σ s b≤H := by
  obtain ⟨h1,h2,h3,h4⟩ := (mem_strictBox htr hnm hW hH).mp hb
  exact ⟨h1,h2.le,h3,h4.le⟩

private theorem strict_box_ideal_norm {r s W H : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (hW : 0<W) (hH : 0<H) {b : GZ} (hb : b∈strictBox htr hnm hW hH) :
    prin b ≠ ⊥ ∧ normI (prin b) ≤ W*H := by
  obtain ⟨h1,h2,h3,h4⟩ := strict_box_weak htr hnm hW hH hb
  have h0 : b≠0 := by rintro rfl; simp [σ] at h1
  refine ⟨prin_ne h0,?_⟩
  rw [norm_prin htr hnm h1.le h3.le]
  exact mul_le_mul h2 h4 h3.le hW.le

private theorem rowQuotient_norm_le {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    {ξ b : GZ} (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hb : b∈strictBox htr hnm hr hs) {m : Pair}
    (hI : pairIdeal m ≠ ⊥) (hd : pairIdeal m ∣ prin b) :
    let x := σ r ξ*σ s ξ
    quotI (prin b) (pairIdeal m) ≠ ⊥ ∧
    normI (quotI (prin b) (pairIdeal m)) ≤ x/normI (pairIdeal m) := by
  obtain ⟨hb0,hbN⟩ := strict_box_ideal_norm htr hnm hr hs hb
  have he := quotI_spec (Ideal.dvd_iff_le.mp hd)
  refine ⟨fun h => hb0 (he.trans (by rw [h,←Ideal.zero_eq_bot,mul_zero])),?_⟩
  apply (le_div_iff₀ (zero_lt_one.trans_le (normI_ge_one hI))).mpr
  rw [mul_comm,←normI_mul,←he]
  exact hbN

theorem rowWeight_le_one_in_box {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    {ξ b : GZ} (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) {m : Pair} (hm : m∈paperPairs ξ (σ r ξ*σ s ξ))
    (hb : b∈strictBox htr hnm hr hs) :
    rowWeight (σ r ξ*σ s ξ) m b ≤ 1 := by
  unfold rowWeight
  split_ifs with h
  · have hJ := rowQuotient_norm_le htr hnm hr hs hb (pair_norm_lt hx hm).1 h
    apply (div_le_iff₀ (pair_log_pos hx hm)).mpr
    rw [one_mul]
    apply (le_abs_self _).trans ((abs_lambdaI_le_log hJ.1).trans ?_)
    exact Real.log_le_log (zero_lt_one.trans_le (normI_ge_one hJ.1)) hJ.2
  · norm_num

private theorem ratio_gt_one {ξ : GZ} {x : ℝ} (hx : 1<x) {m : Pair}
    (hm : m∈paperPairs ξ x) : 1 < x/normI (pairIdeal m) := by
  obtain ⟨h0,hN⟩ := pair_norm_lt hx hm
  exact (lt_div_iff₀ (zero_lt_one.trans_le (normI_ge_one h0))).mpr (by simpa using hN)



theorem rowWeight_sum_box_le {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    {ξ : GZ} (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) {m : Pair} (hm : m∈paperPairs ξ (σ r ξ*σ s ξ))
    (S : Finset GZ) (hS : S ⊆ strictBox htr hnm hr hs) :
    let x := σ r ξ*σ s ξ
    (∑ b∈S, rowWeight x m b) ≤ 2*(x/normI (pairIdeal m)) := by
  let x := σ r ξ*σ s ξ
  let Y := x/normI (pairIdeal m)
  let A := S.filter (fun b => pairIdeal m ∣ prin b)
  have hY : 1≤Y := (ratio_gt_one hx hm).le
  have hcard := ideal_box_pack htr hnm hr1 hr hs (pairIdeal m) (pair_norm_lt hx hm).1 A (by
    intro b hb
    obtain ⟨hbS,hD⟩ := Finset.mem_filter.mp hb
    obtain ⟨h1,h2,h3,h4⟩ := strict_box_weak htr hnm hr hs (hS hbS)
    exact ⟨(Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hD),h1.le,h2,h3.le,h4⟩)
  have hEq : ∑ b∈A,rowWeight x m b = ∑ b∈S,rowWeight x m b :=
    Finset.sum_subset (Finset.filter_subset _ _) (by
      intro b hb hnb
      have hd : ¬pairIdeal m ∣ prin b := fun h => hnb (Finset.mem_filter.mpr ⟨hb,h⟩)
      rw [rowWeight,ite_eq_right hd])
  have hcast : (A.card:ℝ) ≤ (⌊Y⌋₊:ℝ)+1 := by exact_mod_cast hcard
  change _ ≤ 2*Y
  rw [←hEq]
  calc
    _ ≤ ∑ _b∈A,(1:ℝ) := Finset.sum_le_sum (fun b hb =>
      rowWeight_le_one_in_box htr hnm hr hs hx hm (hS (Finset.mem_filter.mp hb).1))
    _ = (A.card:ℝ) := by simp
    _ ≤ _ := by linarith [Nat.floor_le (zero_le_one.trans hY)]

private theorem prime_eq_of_dvd_prime {p q : Id} (hp : Prime p) (hq : Prime q) (h : p∣q) :
    p=q := associated_iff_eq.mp (hp.irreducible.associated_of_dvd hq.irreducible h)





theorem rowWeight_prime_dvd_le_depth {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    {ξ : GZ} (hr : 0<σ r ξ) (hs : 0<σ s ξ)
    (hx : 1<σ r ξ*σ s ξ) (K : ℕ) (hK : σ r ξ*σ s ξ<(2:ℝ)^K)
    {m : Pair} (hm : m∈paperPairs ξ (σ r ξ*σ s ξ))
    {p : Id} (hp : Prime p) (hp1 : p≠m.1) (hp2 : p≠m.2) :
    let x := σ r ξ*σ s ξ
    (∑ b∈strictBox htr hnm hr hs with p∣prin b, rowWeight x m b) ≤ (K:ℝ) := by
  let x := σ r ξ*σ s ξ
  let I := pairIdeal m
  let Y := x/normI I
  let B := (strictBox htr hnm hr hs).filter (fun b => p∣prin b)
  let L := Real.log (normI p)
  let D := Real.log Y
  let E := Finset.range ⌊D/L⌋₊
  let cost (k : ℕ) (b : GZ) : ℝ := if prin b=I*p^(k+1) then L/D else 0
  have hL : 0<L := Real.log_pos (lt_of_lt_of_le (by norm_num) (two_le_prime_norm hp))
  have hD : 0<D := pair_log_pos hx hm
  have hLD : 0≤L/D := div_nonneg hL.le hD.le
  have hcost (k : ℕ) (b : GZ) : 0≤cost k b := by
    unfold cost
    split
    · exact hLD
    · exact le_rfl
  obtain ⟨h₁,h₂,_,_,_,_⟩ := (mem_paperPairs hx).mp hm
  have hpoint (b : GZ) (hb : b∈B) : rowWeight x m b ≤ ∑ k∈E,cost k b := by
    obtain ⟨hbB,hpb⟩ := Finset.mem_filter.mp hb
    unfold rowWeight
    split_ifs with hd
    · let J := quotI (prin b) I
      have he : prin b=I*J := quotI_spec (Ideal.dvd_iff_le.mp hd)
      by_cases hpow : ∃ q : Id, Prime q ∧ ∃ k : ℕ, J=q^(k+1)
      · obtain ⟨q,hq,k,hk⟩ := hpow
        have hdJ : p∣J := by
          have hpI : ¬p∣I := by
            intro h
            obtain h|h := hp.dvd_mul.mp h
            · exact hp1 (prime_eq_of_dvd_prime hp h₁ h)
            · exact hp2 (prime_eq_of_dvd_prime hp h₂ h)
          exact (hp.dvd_mul.mp (he ▸ hpb)).resolve_left hpI
        have hpq : p=q := prime_eq_of_dvd_prime hp hq (hp.dvd_of_dvd_pow (hk ▸ hdJ))
        subst q
        have hNJ := (rowQuotient_norm_le htr hnm hr hs hbB (pair_norm_lt hx hm).1 hd).2
        change normI J ≤ Y at hNJ
        rw [hk,normI_pow] at hNJ
        have hLp := Real.log_le_log (pow_pos (zero_lt_one.trans_le (normI_ge_one hp.ne_zero)) _) hNJ
        rw [Real.log_pow] at hLp
        have hindex : k+1 ≤ ⌊D/L⌋₊ := (Nat.le_floor_iff (div_nonneg hD.le hL.le)).mpr
          ((le_div_iff₀ hL).mpr hLp)
        have hmem : k∈E := Finset.mem_range.mpr (by omega)
        have hval : cost k b = L/D := ite_eq_left (he.trans (congrArg (I*·) hk))
        have hh := Finset.single_le_sum (f:=fun j => cost j b) (fun j _ => hcost j b) hmem
        rw [hval] at hh
        change lambdaI J / D ≤ _
        rwa [hk,lambdaI_power p hp k]
      · change lambdaI J / D ≤ _
        rw [lambdaI,dite_eq_right hpow,zero_div]
        exact Finset.sum_nonneg (fun k _ => hcost k b)
    · exact Finset.sum_nonneg (fun k _ => hcost k b)
  have hrow (k : ℕ) : ∑ b∈B,cost k b ≤ (K:ℝ)*(L/D) := by
    let A := B.filter (fun b => prin b=I*p^(k+1))
    have hc := equal_ideal_box_count htr hnm hs K hK A (I*p^(k+1)) (by
      intro b hb
      obtain ⟨hbB,hbe⟩ := Finset.mem_filter.mp hb
      exact ⟨hbe,strict_box_weak htr hnm hr hs (Finset.mem_filter.mp hbB).1⟩)
    calc
      _ = ∑ _b∈A,L/D := (Finset.sum_filter _ _).symm
      _ = (A.card:ℝ)*(L/D) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hLD
  change ∑ b∈B,rowWeight x m b ≤ _
  calc
    _ ≤ ∑ b∈B,∑ k∈E,cost k b := Finset.sum_le_sum hpoint
    _ = ∑ k∈E,∑ b∈B,cost k b := Finset.sum_comm
    _ ≤ ∑ _∈E,(K:ℝ)*(L/D) := Finset.sum_le_sum (fun k _ => hrow k)
    _ = (⌊D/L⌋₊:ℝ)*((K:ℝ)*(L/D)) := by simp [E]
    _ ≤ (D/L)*((K:ℝ)*(L/D)) :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hD.le hL.le)) (by positivity)
    _ = _ := by field_simp

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

private theorem prime_ideal_eq {p q : Id} (hp : Prime p) (hq : Prime q) (h : p∣q) :
    p=q := associated_iff_eq.mp (hp.irreducible.associated_of_dvd hq.irreducible h)

theorem paperPairs_card_le {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    {ξ : GZ} {x : ℝ} (hx : 1<x) :
    ((paperPairs ξ x).card:ℝ) ≤ 3*x^(2/3:ℝ)+1 := by
  let P := paperPairs ξ x
  have hinj : Set.InjOn pairIdeal P := by
    intro a ha b hb he
    obtain ⟨ha₁,ha₂,_,haN,_,_⟩ := (mem_paperPairs hx).mp ha
    obtain ⟨hb₁,hb₂,_,_,hbN,_⟩ := (mem_paperPairs hx).mp hb
    have hd' : a.1 ∣ b.1*b.2 := by
      change a.1 ∣ pairIdeal b
      rw [←he]
      exact ⟨a.2,rfl⟩
    have h1 : a.1=b.1 := by
      obtain ha' | ha' := ha₁.dvd_mul.mp hd'
      · exact prime_ideal_eq ha₁ hb₁ ha'
      · exact False.elim ((not_lt_of_ge ((prime_ideal_eq ha₁ hb₂ ha').symm ▸ hbN)) haN)
    have h2 : a.2=b.2 :=
      mul_left_cancel₀ ha₁.ne_zero (by simpa only [pairIdeal,←h1] using he)
    exact Prod.ext h1 h2
  have hcard := card_real htr hnm hr1 (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)
    (P.image pairIdeal) (by
      intro i hi
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
      exact ⟨(pair_norm_lt hx hm).1,(pair_norm_lt_two_thirds hx hm).le⟩)
  rwa [Finset.card_image_of_injOn hinj] at hcard

noncomputable def primeSwitchedMass {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (p : Id) : ℝ :=
  ∑ β ∈ strictBox htr hnm hr hs with p∣prin β, paperA₀ ξ x β



theorem primeSwitchedMass_le {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {p : Id} (hp : Prime p) (hpN : normI p < (σ r ξ*σ s ξ)^(1/3:ℝ)) :
    let x := σ r ξ*σ s ξ
    primeSwitchedMass htr hnm ξ hr hs x p ≤ 20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ) := by
  let x := σ r ξ*σ s ξ
  let H := (3+1/Real.log 2)*(1+Real.log x)
  let B := (strictBox htr hnm hr hs).filter (fun b => p∣prin b)
  let P := paperPairs ξ x
  let F := P.filter (fun m => m.1=p)
  let G := P.filter (fun m => m.1≠p)
  let R (m : Pair) := ∑ b∈B,rowWeight x m b
  have hx₀ := zero_lt_one.trans hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxlog := Real.log_nonneg hx.le
  have hH : 0≤H := by dsimp [H]; positivity
  obtain ⟨K,hK,hK'⟩ := choose_dyadic_depth x hx.le
  have hk : (K:ℝ) ≤ H := by change (K:ℝ)+1 ≤ H at hK'; linarith
  have hP₂ {m : Pair} (hm : m∈P) : m.2∈bounded x :=
    (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).2
  have hFinj : Set.InjOn Prod.snd (F:Set Pair) := by
    intro a ha b hb he
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he
  have hHarm : (∑ m∈F,(normI m.2)⁻¹) ≤ 8*H := by
    have hsub : F.image Prod.snd ⊆ bounded x := by
      intro q hq
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hq
      exact hP₂ (Finset.mem_filter.mp hm).1
    have hm := harmonic_ideal htr hnm hr1 hx.le (bounded x) (fun q hq => (mem_bounded hx₀.le).mp hq)
    calc
      _ = ∑ a∈F.image Prod.snd,(normI a)⁻¹ := (Finset.sum_image hFinj).symm
      _ ≤ ∑ a∈bounded x,(normI a)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro q hq _
        exact inv_nonneg.mpr (zero_le_one.trans (normI_ge_one ((mem_bounded hx₀.le).mp hq).1)))
      _ ≤ _ := by dsimp [H]; linarith
  have hF : (∑ m∈F,R m) ≤ 16*H*x^(9/10:ℝ) := by
    have hrow (m) (hm : m∈F) : R m ≤ (2*x^(9/10:ℝ))*(normI m.2)⁻¹ := by
      have hm' := (Finset.mem_filter.mp hm).1
      obtain ⟨ha,hb,haN,_,_,_⟩ := (mem_paperPairs hx).mp hm'
      have hM := rowWeight_sum_box_le htr hnm hr1 hr hs hx hm' B (Finset.filter_subset _ _)
      apply hM.trans
      have hD : x/normI m.1 ≤ x^(9/10:ℝ) := calc
        _ ≤ x/(x^(1/10:ℝ)) := div_le_div_of_nonneg_left hx₀.le (Real.rpow_pos_of_pos hx₀ _) haN
        _ = _ := by rw [show (9/10:ℝ) = 1-1/10 by norm_num,Real.rpow_sub hx₀,Real.rpow_one]
      rw [pairIdeal,normI_mul,←div_div,div_eq_mul_inv (x/normI m.1),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD
        (inv_nonneg.mpr (zero_le_one.trans (normI_ge_one hb.ne_zero)))) (by norm_num)
    calc
      _ ≤ ∑ m∈F, (2*x^(9/10:ℝ))*(normI m.2)⁻¹ := Finset.sum_le_sum hrow
      _ = (2*x^(9/10:ℝ))*(∑ m∈F,(normI m.2)⁻¹) := (Finset.mul_sum ..).symm
      _ ≤ (2*x^(9/10:ℝ))*(8*H) := mul_le_mul_of_nonneg_left hHarm (by positivity)
      _ = _ := by ring
  have hG : (∑ m∈G,R m) ≤ 4*H*x^(9/10:ℝ) := by
    have hcard : (G.card:ℝ) ≤ 4*x^(9/10:ℝ) := calc
      _ ≤ (P.card:ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ ≤ 3*x^(2/3:ℝ)+1 := paperPairs_card_le htr hnm hr1 hx
      _ ≤ 4*x^(2/3:ℝ) := by linarith [Real.one_le_rpow hx.le (show (0:ℝ)≤2/3 by norm_num)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)) (by norm_num)
    calc
      _ ≤ ∑ _m∈G,(K:ℝ) := Finset.sum_le_sum (by
        intro m hm
        obtain ⟨hm',hm₁⟩ := Finset.mem_filter.mp hm
        have hm₂ := ((mem_paperPairs hx).mp hm').2.2.2.2.1
        have hne₂ : p≠m.2 := by intro he; exact (not_lt_of_ge (he.symm ▸ hm₂)) hpN
        exact rowWeight_prime_dvd_le_depth htr hnm hr hs hx K hK hm' (show Prime p from hp)
          (Ne.symm hm₁) hne₂)
      _ = (G.card:ℝ)*(K:ℝ) := by simp
      _ ≤ (4*x^(9/10:ℝ))*H := mul_le_mul hcard hk (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ = ∑ m∈P,R m := by unfold primeSwitchedMass paperA₀ R B P; exact Finset.sum_comm
    _ = (∑ m∈F,R m)+(∑ m∈G,R m) := (Finset.sum_filter_add_sum_filter_not P (fun m=>m.1=p) _).symm
    _ ≤ 20*H*x^(9/10:ℝ) := by linarith only [hF,hG]
    _ = _ := by dsimp [H]; ring



theorem selberg_big_prime_norm_lt {ξ : GZ} {q p : Id} {z : ℝ}
    (hq : q ∈ selbergBigLevel ξ z) (hp : Prime p) (hpd : p∣q) : normI p < z := by
  have hV : p∣paperPrimorial ξ z := hpd.trans (mem_selbergBigLevel.mp hq).1
  have hf : normalizedFactors (paperPrimorial ξ z) = (paperSmallPrimes ξ z).val :=
    normalizedFactors_prod_of_prime (fun p hp' => (Finset.mem_filter.mp (Finset.mem_filter.mp
      (show p ∈ paperSmallPrimes ξ z from hp')).1).2.1)
  have hmem := (Ideal.mem_normalizedFactors_iff (paperPrimorial_ne (ξ:=ξ) (z:=z))).mpr
    ⟨Ideal.isPrime_of_prime hp,Ideal.dvd_iff_le.mp hV⟩
  rw [hf] at hmem
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp
    (show p∈paperSmallPrimes ξ z from hmem)).1).2.2

noncomputable def principalNonunitMass {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (q : Id) : ℝ :=
  ∑ β ∈ strictBox htr hnm hr hs with ¬IsCoprime (prin β) q, paperA₀ ξ x β

private theorem exists_prime_of_not_ideal_coprime {q I : Id} (hQ : q≠⊥)
    (h : ¬IsCoprime I q) : ∃ p∈(normalizedFactors q).toFinset, p∣I := by
  have hs := mt Ideal.isCoprime_iff_sup_eq.mpr h
  obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal _ hs
  have hq : q≤p := le_sup_right.trans hle
  exact ⟨p,Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hQ).mpr ⟨hp.isPrime,hq⟩),
    Ideal.dvd_iff_le.mpr (le_sup_left.trans hle)⟩

theorem principalNonunitMass_le {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {z : ℝ} (hz : z≤(σ r ξ*σ s ξ)^(1/3:ℝ)) {q : Id} (hq : q∈selbergBigLevel ξ z) :
    let x := σ r ξ*σ s ξ
    principalNonunitMass htr hnm ξ hr hs x q ≤
      (20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ))*(omegaI q:ℝ) := by
  let x := σ r ξ*σ s ξ
  let B := strictBox htr hnm hr hs
  let U := (normalizedFactors q).toFinset
  let A := paperA₀ ξ x
  let C := 20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ)
  have hq' := selberg_big_squarefree hq
  have hA (b : GZ) : 0≤A b := Finset.sum_nonneg (fun m hm => rowWeight_nonneg hx hm b)
  have hpoint (b : GZ) :
      (if ¬IsCoprime (prin b) q then A b else 0) ≤
        ∑ p∈U, if p∣prin b then A b else 0 := by
    by_cases h : IsCoprime (prin b) q
    · rw [ite_eq_right (not_not_intro h)]
      exact Finset.sum_nonneg (fun p _ => by split <;> simp [hA b])
    · rw [ite_eq_left h]
      obtain ⟨p,hp,hpd⟩ := exists_prime_of_not_ideal_coprime hq'.1 h
      have hp' : p∈U := hp
      calc
        _ = (if p∣prin b then A b else 0) := (ite_eq_left hpd).symm
        _ ≤ _ := Finset.single_le_sum (f:=fun t : Id => if t∣prin b then A b else 0)
          (fun t _ => by split <;> simp [hA b]) hp'
  have hp (p : Id) (h : p∈U) : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp h)
  have hpk (p : Id) (h : p∈U) : p∣q :=
    Ideal.dvd_iff_le.mpr ((Ideal.mem_normalizedFactors_iff hq'.1).mp (Multiset.mem_toFinset.mp h)).2
  have hcard : U.card=omegaI q := Multiset.toFinset_card_of_nodup hq'.2
  change _ ≤ C*(omegaI q:ℝ)
  calc
    _ = ∑ b∈B, if ¬IsCoprime (prin b) q then A b else 0 := Finset.sum_filter _ _
    _ ≤ ∑ b∈B,∑ p∈U,if p∣prin b then A b else 0 := Finset.sum_le_sum (fun b _ => hpoint b)
    _ = ∑ p∈U,∑ b∈B,if p∣prin b then A b else 0 := Finset.sum_comm
    _ ≤ ∑ _p∈U,C := Finset.sum_le_sum (by
      intro p hpU
      rw [←Finset.sum_filter]
      exact primeSwitchedMass_le htr hnm hr1 ξ hr hs hx (hp p hpU)
        ((selberg_big_prime_norm_lt hq (hp p hpU) (hpk p hpU)).trans_le hz))
    _ = _ := by simp [hcard,mul_comm]

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzConductorMultiplicity
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzTotientCharge HinzGeneralTotient
open HinzIdealConvergence GoldenDirectSieve GoldenTypeI
open scoped Classical BigOperators
set_option maxHeartbeats 800000 in
noncomputable def CΦ : ℝ := 480*(3+1/Real.log 2)

set_option maxHeartbeats 800000 in
theorem harmonic_totient {r s Y : ℝ} (tr : r+s=2) (nm : r*s= -1) (hr : 1<r)
    (hy : 1≤Y) (S : Finset (Ideal GI)) (hS : ∀ I∈S,I≠⊥ ∧ normI I≤Y) :
    ∑ I∈S,(phi I:ℝ)⁻¹≤CΦ*(1+Real.log Y) := by
  let B:=bounded Y
  let T:=S.sigma divs
  let F (j : (i : Ideal GI) × Ideal GI):Ideal GI×Ideal GI := (j.2,quotI j.1 j.2)
  let cost (b : Ideal GI×Ideal GI):=v b.1*(normI b.2)⁻¹
  have h0 : 0≤Y := zero_le_one.trans hy
  have hb {j : (i : Ideal GI) × Ideal GI} (hj : j∈T) :
      j.1=j.2*(F j).2 ∧ j.2∈B ∧ (F j).2∈B := by
    obtain ⟨hi,hd'⟩:=Finset.mem_sigma.mp hj
    have hq:=hS j.1 hi
    have hdv:=(mem_divs hq.1).mp hd'
    have he:=quotI_spec (Ideal.dvd_iff_le.mp hdv)
    change j.1=j.2*(F j).2 at he
    have hfac (a : Ideal GI) (ha : a∣j.1) : a∈B := (mem_bounded h0).mpr ⟨by
      rintro rfl; exact hq.1 (zero_dvd_iff.mp ha),(normI_le_of_dvd hq.1 ha).trans hq.2⟩
    have hh : (F j).2∣j.1 := ⟨j.2,he.trans (mul_comm _ _)⟩
    exact ⟨he,hfac _ hdv,hfac _ hh⟩
  have hinj : Set.InjOn F T := by
    intro u hu v hv he
    have h1 : u.2=v.2:= congrArg Prod.fst he
    have ha : u.1=v.1 := (hb hu).1.trans ((congrArg (fun p : Ideal GI×Ideal GI=>p.1*p.2) he).trans (hb hv).1.symm)
    exact Sigma.ext ha (heq_of_eq h1)
  have hsub : T.image F⊆B ×ˢ B := by
    intro b hb'; obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hb'; exact Finset.mem_product.mpr (hb hj).2
  have hcost (j : (i : Ideal GI) × Ideal GI) (hj : j∈T) : w j.2/normI j.1=cost (F j) := by
    have hn:=congrArg normI (hb hj).1
    rw [normI_mul] at hn
    dsimp [cost,F,v] at hn ⊢; rw [hn]; ring
  have hrow (I) (hi : I∈S) : (phi I:ℝ)⁻¹≤2*(∑ d∈divs I,w d/normI I) := by
    rw [←Finset.sum_div,←mul_div_assoc]
    have h:=totient_charge I (hS I hi).1
    have den:=zero_lt_one.trans_le (normI_ge_one (hS I hi).1)
    apply (le_div_iff₀ den).mpr
    simpa only [div_eq_mul_inv,mul_comm] using h
  have hB (i) (h : i∈B) := (mem_bounded h0).mp h
  have hsum : (∑ i∈S,∑ d∈divs i,w d/normI i) ≤ 30*(8*(3+1/Real.log 2)*(1+Real.log Y)) := by
    calc
      _ = ∑ j∈T,w j.2/normI j.1 := (Finset.sum_sigma S divs (fun j=>w j.2/normI j.1)).symm
      _ = ∑ j∈T,cost (F j) := Finset.sum_congr rfl hcost
      _ = ∑ b∈T.image F,cost b := (Finset.sum_image hinj).symm
      _ ≤ ∑ b∈B ×ˢ B,cost b := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b hb' _=>
        mul_nonneg (v_nonneg _) (inv_nonneg.mpr (zero_le_one.trans (normI_ge_one (hB b.2 (Finset.mem_product.mp hb').2).1))))
      _ = (∑ d∈B,v d)*(∑ h∈B,(normI h)⁻¹) := by rw [Finset.sum_product,Finset.sum_mul]; exact Finset.sum_congr rfl (by intro d _; simp [cost,Finset.mul_sum])
      _ ≤ 30*(8*(3+1/Real.log 2)*(1+Real.log Y)) := mul_le_mul (sum_le_thirty tr nm hr hy B hB)
        (harmonic_ideal tr nm hr hy B hB) (Finset.sum_nonneg (fun h hh=>inv_nonneg.mpr (zero_le_one.trans (normI_ge_one (hB h hh).1)))) (by norm_num)
  calc
    _ ≤ ∑ i∈S,2*(∑ d∈divs i,w d/normI i) := Finset.sum_le_sum hrow
    _ = 2*(∑ i∈S,∑ d∈divs i,w d/normI i) := (Finset.mul_sum ..).symm
    _ ≤ 2*(30*(8*(3+1/Real.log 2)*(1+Real.log Y))) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by dsimp [CΦ]; ring



set_option maxHeartbeats 800000 in
theorem conductor_multiples {r s Q : ℝ} (tr : r+s=2) (nm : r*s= -1) (hr : 1<r)
    (hQ : 1≤Q) (d : Ideal GI) (hd : d≠⊥) (S : Finset (Ideal GI))
    (hS : ∀ q∈S,q≠⊥ ∧ normI q≤Q ∧ d∣q) :
    ∑ q∈S,(phi q:ℝ)⁻¹≤ (CΦ*(1+Real.log Q))/(phi d:ℝ) := by
  let f (q : Ideal GI):=quotI q d
  have hs (q) (hm : q∈S) : q=d*f q := quotI_spec (Ideal.dvd_iff_le.mp (hS q hm).2.2)
  have hspec (q) (hm : q∈S) : f q≠⊥ ∧ normI (f q)≤Q := by
    have hq:=hS q hm; have hdv : f q∣q := ⟨d,(hs q hm).trans (mul_comm _ _)⟩
    exact ⟨fun he=>hq.1 ((hs q hm).trans (by rw [he]; exact mul_zero d)),(normI_le_of_dvd hq.1 hdv).trans hq.2.1⟩
  have hinj : Set.InjOn f S := fun q h a ha he=>(hs q h).trans ((congrArg (d*·) he).trans (hs a ha).symm)
  have hφ : 0<(phi d:ℝ) := by exact_mod_cast phi_pos hd
  have hrow (q) (hm : q∈S) : (phi q:ℝ)⁻¹ ≤ (phi (f q):ℝ)⁻¹/(phi d:ℝ) := by
    have he:=phi_supermultiplicative hd (hspec q hm).1
    rw [←hs q hm] at he
    have hφ' : 0<(phi (f q):ℝ) := by exact_mod_cast phi_pos (hspec q hm).1
    simpa [div_eq_mul_inv,mul_comm] using inv_anti₀ (mul_pos hφ hφ') he
  calc
    _ ≤ ∑ q∈S,(phi (f q):ℝ)⁻¹/(phi d:ℝ) := Finset.sum_le_sum hrow
    _ = (∑ h∈S.image f,(phi h:ℝ)⁻¹)/(phi d:ℝ) := by rw [←Finset.sum_div,Finset.sum_image hinj]
    _ ≤ _ := div_le_div_of_nonneg_right (harmonic_totient tr nm hr hQ _ (by
      intro h hm; obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hm; exact hspec q hq)) hφ.le
end RootTwoDot.HinzConductorMultiplicity

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment GoldenDirectSieve
open HinzConductorMultiplicity UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

private theorem mem_sfBounded_of_dvd {X : ℝ} (hX : 0≤X) {d q : Id}
    (hq : q∈sfBounded X) (hd : d∣q) : d∈sfBounded X := by
  obtain ⟨hqB,hqsf⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq₀,hqN⟩ := (mem_bounded hX).mp hqB
  have hd₀ : d≠⊥ := by
    intro h
    rw [h,←Ideal.zero_eq_bot] at hd
    exact hq₀ (zero_dvd_iff.mp hd)
  have hds : sf d := Multiset.nodup_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors hd₀ hq₀).mp hd) hqsf
  exact Finset.mem_filter.mpr ⟨(mem_bounded hX).mpr ⟨hd₀,(normI_le_of_dvd hq₀ hd).trans hqN⟩,hds⟩

theorem sf_totient_color_step {r s X : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (hX : 1≤X) (m : ℕ) :
    (∑ q ∈ sfBounded X, weight (m+1) q / (phi q:ℝ)) ≤
      (CΦ*(1+Real.log X)) * (∑ q ∈ sfBounded X,weight m q / (phi q:ℝ)) := by
  let S := sfBounded X
  let A := CΦ*(1+Real.log X)
  have hX₀ := zero_le_one.trans hX
  have hS (q : Id) (hq : q∈S) : q≠⊥ ∧ normI q≤X :=
    (mem_bounded hX₀).mp (Finset.mem_filter.mp hq).1
  have hRow (q : Id) (hq : q∈S) :
      weight (m+1) q / (phi q:ℝ) =
        ∑ d∈S with d∣q, weight m d / (phi q:ℝ) := by
    rw [←sf_weight_succ (hS q hq).1 (Finset.mem_filter.mp hq).2,Finset.sum_div]
    congr 1
    ext d
    rw [mem_divs (hS q hq).1,Finset.mem_filter]
    exact ⟨fun hd => ⟨mem_sfBounded_of_dvd hX₀ hq hd,hd⟩,And.right⟩
  have hCol (d : Id) (hd : d∈S) :
      (∑ q∈S with d∣q, weight m d / (phi q:ℝ)) ≤ A*(weight m d / (phi d:ℝ)) := by
    have hh := conductor_multiples htr hnm hr1 hX d (hS d hd).1
      (S.filter (fun q=>d∣q)) (by
        intro q hq
        obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hq
        exact ⟨(hS q ha).1,(hS q ha).2,hb⟩)
    have hw : 0≤weight m d := by unfold weight; positivity
    calc
      _ = weight m d * (∑ q∈S with d∣q,(phi q:ℝ)⁻¹) := by simp only [div_eq_mul_inv,Finset.mul_sum]
      _ ≤ weight m d * (A/(phi d:ℝ)) := mul_le_mul_of_nonneg_left hh hw
      _ = _ := by ring
  change (∑ q∈S,weight (m+1) q / (phi q:ℝ)) ≤ A*(∑ q∈S,weight m q / (phi q:ℝ))
  calc
    _ = ∑ q∈S, ∑ d∈S with d∣q, weight m d / (phi q:ℝ) :=
      Finset.sum_congr rfl hRow
    _ = ∑ d∈S, ∑ q∈S with d∣q, weight m d / (phi q:ℝ) := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ ∑ d∈S,A*(weight m d / (phi d:ℝ)) := Finset.sum_le_sum hCol
    _ = _ := (Finset.mul_sum ..).symm

theorem sf_totient_color_log {r s X : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (hX : 1≤X) {m : ℕ} (hm : 1≤m) :
    (∑ q ∈ sfBounded X, weight m q / (phi q:ℝ)) ≤ (CΦ*(1+Real.log X))^m := by
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlogX := Real.log_nonneg hX
  have hA : 0≤CΦ*(1+Real.log X) := by unfold CΦ; positivity
  induction m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simpa [weight,one_div] using harmonic_totient htr hnm hr1 hX (sfBounded X)
        (fun q hq => (mem_bounded (zero_le_one.trans hX)).mp (Finset.mem_filter.mp hq).1)
    | succ n =>
      refine (sf_totient_color_step htr hnm hr1 hX _).trans ?_
      rw [pow_succ,mul_comm _ (CΦ*(1+Real.log X))]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) hA

end RootTwoDot.HinzSwitch

end

section
namespace RootTwoDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenDirectSieve UniqueFactorizationMonoid HinzConductorMultiplicity
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem squarefree_omega_log_le {q : Id} (hq : q≠⊥) (hs : sf q) :
    (omegaI q:ℝ) ≤ Real.log (normI q)/Real.log 2 := by
  let F := (normalizedFactors q).toFinset
  have hc : F.card = omegaI q := Multiset.toFinset_card_of_nodup hs
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ hlog2).mpr
  calc
    _ = ∑ _p∈F, Real.log 2 := by simp [hc]
    _ ≤ ∑ p∈F, Real.log (normI p) := Finset.sum_le_sum (by
      intro p hp
      exact Real.log_le_log (by norm_num) (HinzBadPrimePowers.two_le_prime_norm
        (prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp))))
    _ ≤ _ := HinzImprimitiveError.prime_log_sum hq


noncomputable def paperSigmaThree {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) : ℝ :=
  ∑ q∈selbergBigLevel ξ z, (muI q)^2*weight 3 q/(phi q:ℝ) *
    principalNonunitMass htr hnm ξ hr hs x q

theorem paperSigmaThree_eq {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) :
    paperSigmaThree htr hnm ξ hr hs x z =
      ∑ q∈selbergBigLevel ξ z, weight 3 q/(phi q:ℝ) *
        principalNonunitMass htr hnm ξ hr hs x q := by
  unfold paperSigmaThree
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hsq : (normalizedFactors q).Nodup := (selberg_big_squarefree hq).2
  have ha : |muI q|=1 := by simp [muI,hsq,abs_pow]
  have hs : (muI q)^2=1 := by rw [←sq_abs,ha,one_pow]
  rw [hs,one_mul]

noncomputable def paperSigmaThreeConstant : ℝ :=
  20*(3+1/Real.log 2)*CΦ^3/Real.log 2

theorem paper_sigma_three_bound {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {z : ℝ} (hz : z≤(σ r ξ*σ s ξ)^(1/3:ℝ)) (hz₂ : z^2≤σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    paperSigmaThree htr hnm ξ hr hs x z ≤
      paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 := by
  let x := σ r ξ*σ s ξ
  let B := selbergBigLevel ξ z
  let C := 20*(3+1/Real.log 2)*(1+Real.log x)*x^(9/10:ℝ)
  let W := (1+Real.log x)/Real.log 2
  let A := (CΦ*(1+Real.log x))^3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_nonneg hx.le
  have hC : 0≤C := by dsimp [C]; positivity
  have hW : 0≤W := by dsimp [W]; positivity
  have hqN (q : Id) (hq : q∈B) : normI q≤x := (mem_selbergBigLevel.mp hq).2.trans hz₂
  have hsub : B⊆sfBounded x := by
    intro q hq
    have hq' := selberg_big_squarefree hq
    exact Finset.mem_filter.mpr
      ⟨(mem_bounded (zero_le_one.trans hx.le)).mpr ⟨hq'.1,hqN q hq⟩,hq'.2⟩
  have hΩ (q : Id) (hq : q∈B) : (omegaI q:ℝ) ≤ W := by
    have hq' := selberg_big_squarefree hq
    apply (squarefree_omega_log_le hq'.1 hq'.2).trans
    apply div_le_div_of_nonneg_right _ hlog2.le
    exact (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one hq'.1)) (hqN q hq)).trans
      (by dsimp only [x]; linarith)
  have hTot : (∑ q∈B,weight 3 q / (phi q:ℝ)) ≤ A := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans
      (sf_totient_color_log htr hnm hr1 hx.le (m:=3) (by norm_num))
    intro q hq _
    unfold weight
    positivity
  change paperSigmaThree htr hnm ξ hr hs x z ≤ _
  rw [paperSigmaThree_eq]
  calc
    _ ≤ ∑ q∈B, weight 3 q/(phi q:ℝ)*(C*W) := Finset.sum_le_sum (by
      intro q hq
      have hM := principalNonunitMass_le htr hnm hr1 ξ hr hs hx hz hq
      exact mul_le_mul_of_nonneg_left (hM.trans (mul_le_mul_of_nonneg_left (hΩ q hq) hC))
        (by unfold weight; positivity))
    _ = (∑ q∈B,weight 3 q/(phi q:ℝ))*(C*W) := (Finset.sum_mul ..).symm
    _ ≤ A*(C*W) := mul_le_mul_of_nonneg_right hTot (mul_nonneg hC hW)
    _ = _ := by dsimp only [A,C,W,paperSigmaThreeConstant]; ring

end RootTwoDot.HinzSwitch

end
