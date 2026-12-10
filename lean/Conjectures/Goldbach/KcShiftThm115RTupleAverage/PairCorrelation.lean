import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SignedBrun
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.NoncoprimePairs
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.Covariance
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.MixedCutoffs

open Finset Filter KcShiftP71.TypeI KcShiftP71

namespace KcShiftTuple

private theorem abs_κS_le (z U x : ℝ) (hx : 3 ≤ x) (_hU1 : 1 ≤ U) (hU : U ≤ x) {i : ℕ ⊕ (ℕ × ℕ)} (hi : i ∈ I12 U) :
    |κS z i| ≤ Real.log x := by
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
    linarith [one_lt_log_three]
  have hμ : ∀ d : ℕ, |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    intro d
    rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> rw [h] <;> norm_num
  have hRz : ∀ m : ℕ, |Rz z m| ≤ 1 := by
    intro m
    rcases Rz_eq_zero_or_one z m with h | h <;> rw [h] <;> norm_num
  unfold I12 at hi
  rcases i with d | ⟨d, ℓ⟩
  · simp only [κS, Sum.elim_inl, nuz, abs_mul]
    calc |(ArithmeticFunction.moebius d : ℝ)| * |Rz z d|
        ≤ 1 * 1 := mul_le_mul (hμ d) (hRz d) (abs_nonneg _) zero_le_one
      _ ≤ Real.log x := by linarith
  · rw [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hi
    simp only [κS, Sum.elim_inr, abs_neg, abs_mul]
    have hℓ1 : 1 ≤ ℓ := hi.2.1
    have hℓx : (ℓ : ℝ) ≤ x :=
      le_trans (by exact_mod_cast hi.2.2) (le_trans (Nat.floor_le (by linarith)) hU)
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt ℓ := ArithmeticFunction.vonMangoldt_nonneg
    have hΛL : ArithmeticFunction.vonMangoldt ℓ ≤ Real.log x :=
      le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log (by exact_mod_cast hℓ1) hℓx)
    rw [abs_of_nonneg hΛ0]
    calc |(ArithmeticFunction.moebius d : ℝ)| * ArithmeticFunction.vonMangoldt ℓ * |Rz z (d * ℓ)|
        ≤ (1 * Real.log x) * 1 :=
          mul_le_mul (mul_le_mul (hμ d) hΛL hΛ0 zero_le_one) (hRz _) (abs_nonneg _) (by linarith)
      _ = Real.log x := by ring

private theorem ωS_bounds (U x : ℝ) (hx : 3 ≤ x) (hU1 : 1 ≤ U) {i : ℕ ⊕ (ℕ × ℕ)} (hi : i ∈ I12 U)
    {n : ℕ} (hnU : U ≤ (n : ℝ)) (hnx : (n : ℝ) ≤ x) :
    0 ≤ ωS i n ∧ ωS i n ≤ Real.log x := by
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
    linarith [one_lt_log_three]
  unfold I12 at hi
  rcases i with d | ⟨d, ℓ⟩
  · rw [Finset.inl_mem_disjSum, Finset.mem_Icc] at hi
    simp only [ωS, Sum.elim_inl]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hi.1
    have hdU : (d : ℝ) ≤ U := le_trans (by exact_mod_cast hi.2) (Nat.floor_le (by linarith))
    have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
    have hlogdn : Real.log (d : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) (le_trans hdU hnU)
    have hlognx : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hnx
    exact ⟨by linarith, by linarith⟩
  · simp only [ωS, Sum.elim_inr]
    exact ⟨zero_le_one, hL1⟩

private theorem ωS_mono (U : ℝ) (hU1 : 1 ≤ U) {i : ℕ ⊕ (ℕ × ℕ)} (_hi : i ∈ I12 U)
    {n n' : ℕ} (hnU : U ≤ (n : ℝ)) (hnn : n ≤ n') : ωS i n ≤ ωS i n' := by
  rcases i with d | ⟨d, ℓ⟩
  · simp only [ωS, Sum.elim_inl]
    have hnn' : (n : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hnn
    have := Real.log_le_log (by linarith : (0 : ℝ) < (n : ℝ)) hnn'
    linarith
  · simp only [ωS, Sum.elim_inr, le_rfl]



private abbrev Idx := ℕ ⊕ (ℕ × ℕ)

private def unitIndex : Idx := Sum.inr (1,1)

private noncomputable def secondCoeff (full : Bool) (z : ℝ) (i : Idx) : ℝ :=
  if full then κS z i else if i = unitIndex then 1 else 0

private theorem unitIndex_mem {U : ℝ} (hU : 1 ≤ U) : unitIndex ∈ I12 U :=
  inr_mem_disjSum.mpr (mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor hU⟩,mem_Icc.mpr ⟨le_rfl,Nat.le_floor hU⟩⟩)

private theorem second_expansion (full : Bool) {U z : ℝ} (hU : 1 ≤ U) (n : ℕ) :
    (∑ i ∈ I12 U, if hS i ∣ n then secondCoeff full z i*ωS i n else 0) =
      (if full then ∑ i ∈ I12 U, if hS i ∣ n then κS z i*ωS i n else 0 else 1) := by
  cases full
  · simp only [secondCoeff,Bool.false_eq_true,↓reduceIte]
    rw [sum_eq_single_of_mem unitIndex (unitIndex_mem hU)]
    · simp [unitIndex,hS,ωS]
    · intro i _ hi; simp [hi]
  · rfl

private noncomputable def selectedPairs (U z : ℝ) (full : Bool) :=
  (I12 U ×ˢ I12 U).filter (fun i => κS z i.1 ≠ 0 ∧ secondCoeff full z i.2 ≠ 0 ∧ (hS i.1).Coprime (hS i.2))

set_option maxHeartbeats 1500000 in
private theorem pair_identity {a b b' q : ℕ} {N : ℤ} (hN : N ≠ 0) (hab : a ≠ b)
    (full : Bool) (hb' : full = true → b' = b) {U z : ℝ}
    (hU : 1 ≤ U) (hz : ((max N.natAbs ((b:ℤ)-a).natAbs:ℕ):ℝ) ≤ z)
    {n m : ℕ} (hn : (n:ℤ) = (a:ℤ)*q+N) (hm : (m:ℤ) = (b:ℤ)*q+N)
    (hn0 : n ≠ 0) (hm0 : m ≠ 0) (P : ℕ) (w : ℝ)
    (hsift : Rz z n*(if full then Rz z m else Rz w m) =
      if (((a:ℤ)*q+N)*((b':ℤ)*q+N)).natAbs.Coprime P then 1 else 0) :
    Phi z U U n*(if full then Phi z U U m else Rz w m) =
    ∑ i ∈ selectedPairs U z full, κS z i.1*secondCoeff full z i.2*
      (if (hS i.1:ℤ) ∣ (a:ℤ)*q+N ∧ (hS i.2:ℤ) ∣ (b':ℤ)*q+N ∧
        (((a:ℤ)*q+N)*((b':ℤ)*q+N)).natAbs.Coprime P then ωS i.1 n*ωS i.2 m else 0) := by
  classical
  let S := I12 U
  let F := fun i : Idx => if hS i ∣ n then κS z i*ωS i n else 0
  let G := fun i : Idx => if hS i ∣ m then secondCoeff full z i*ωS i m else 0
  have e₁ : Phi z U U n = Rz z n*∑ i ∈ S,F i := phi_divisor_expansion z U hn0
  have e₂ : (if full then Phi z U U m else Rz w m) =
      (if full then Rz z m else Rz w m)*∑ j ∈ S,G j := by
    dsimp only [S,G]; rw [second_expansion full hU]
    cases full <;> simp [phi_divisor_expansion z U hm0]
  rw [e₁,e₂,mul_mul_mul_comm,hsift,sum_mul_sum,mul_sum,selectedPairs,sum_filter,sum_product]
  apply sum_congr rfl; intro i hi
  rw [mul_sum]; apply sum_congr rfl; intro j _
  have hpin₁ : (hS i:ℤ) ∣ (a:ℤ)*q+N ↔ hS i ∣ n := by rw [←hn,Int.natCast_dvd_natCast]
  by_cases hci : κS z i = 0
  · simp [F,hci]
  by_cases hcj : secondCoeff full z j = 0
  · simp [G,hcj]
  have hpin₂ : (hS j:ℤ) ∣ (b':ℤ)*q+N ↔ hS j ∣ m := by
    cases full with
    | true => rw [hb' rfl,←hm,Int.natCast_dvd_natCast]
    | false =>
      have hj : j = unitIndex := by by_contra h; simp [secondCoeff,h] at hcj
      subst j; simp [unitIndex,hS]
  have cop (hdi : hS i ∣ n) (hdj : hS j ∣ m) : (hS i).Coprime (hS j) := by
    exact coprime_pair_moduli (q:=q) hN hab ((hpin₁).mpr hdi) (hm ▸ Int.natCast_dvd_natCast.mpr hdj)
      (fun p hp hd => by exact_mod_cast hz.trans_lt ((Rz_eq_one_iff _ (hS_ne_zero U i hi)).mp (κS_rough _ _ _ hi hci) p hp hd))
  simp only [hpin₁,hpin₂,F,G,ne_eq,hci,hcj,not_false_eq_true,true_and]
  clear hsift e₁ e₂ hpin₁ hpin₂ hn hm hN hab hb' hU hz hn0 hm0 hi hci hcj
  split_ifs <;> first | (exfalso; tauto) | (solve | ring_nf)


private theorem second_main (full : Bool) {U z : ℝ} (hU : 1 ≤ U) (n : ℕ) :
    (∑ i ∈ I12 U, secondCoeff full z i*ωS i n/((hS i).totient:ℝ)) =
      if full then Bp z U n else 1 := by
  cases full
  · simp only [secondCoeff,Bool.false_eq_true,↓reduceIte]
    rw [sum_eq_single_of_mem unitIndex (unitIndex_mem hU)]
    · simp [unitIndex,hS,ωS]
    · intro i _ hi; simp [hi]
  · exact Bp_eq z U n

private theorem secondCoeff_bound {x z U : ℝ} (h3 : 3 ≤ x) (hU : 1 ≤ U) (hUx : U ≤ x)
    (full : Bool) {j : Idx} (hj : j ∈ I12 U) : |secondCoeff full z j| ≤ Real.log x := by
  have hL : 1 ≤ Real.log x := one_lt_log_three.le.trans (Real.log_le_log (by norm_num) h3)
  cases full
  · by_cases hh : j = unitIndex <;> simp [secondCoeff,hh] <;> linarith
  · exact abs_κS_le z U x h3 hU hUx hj

private theorem pair_divisor_main {x z U : ℝ} (h3 : 3 ≤ x) (hU : 1 ≤ U) (hUx : U ≤ x)
    (hz : 0 < z) (hsize : ∀ i ∈ I12 U, (hS i:ℝ) ≤ x) {n m : ℕ}
    (hn : U ≤ (n:ℝ) ∧ (n:ℝ) ≤ x) (hm : U ≤ (m:ℝ) ∧ (m:ℝ) ≤ x) (full : Bool) :
    let H := (1+Real.log ⌊U⌋₊)^2
    |(∑ i ∈ selectedPairs U z full, (κS z i.1*secondCoeff full z i.2)*
      (ωS i.1 n*ωS i.2 m)/(((hS i.1).totient:ℝ)*(hS i.2).totient)) -
      Bp z U n*(if full then Bp z U m else 1)| ≤
    ((Real.log x)^2)^2*(H+H^2)*(Real.log x/Real.log 2)*(2/z)*(H+2*H^2) := by
  classical
  intro H
  let f := fun i => κS z i*ωS i n
  let g := fun i => secondCoeff full z i*ωS i m
  have hf (i) (hi : i ∈ I12 U) : |f i| ≤ (Real.log x)^2 := by
    rw [show f i = _ from rfl,abs_mul,abs_of_nonneg (ωS_bounds U x h3 hU hi hn.1 hn.2).1,sq]
    exact mul_le_mul (abs_κS_le z U x h3 hU hUx hi) (ωS_bounds U x h3 hU hi hn.1 hn.2).2
      (ωS_bounds U x h3 hU hi hn.1 hn.2).1 (Real.log_nonneg (by linarith))
  have hg (i) (hi : i ∈ I12 U) : |g i| ≤ (Real.log x)^2 := by
    rw [show g i = _ from rfl,abs_mul,abs_of_nonneg (ωS_bounds U x h3 hU hi hm.1 hm.2).1,sq]
    exact mul_le_mul (secondCoeff_bound h3 hU hUx full hi) (ωS_bounds U x h3 hU hi hm.1 hm.2).2
      (ωS_bounds U x h3 hU hi hm.1 hm.2).1 (Real.log_nonneg (by linarith))
  have he := noncoprime_pair_error hz (sq_nonneg (Real.log x)) (by linarith : 1 ≤ x) hsize f g hf hg
    (fun i hi h => κS_rough z U i hi (fun he => h (by simp [f,he])))
  apply le_trans (le_of_eq ?_) he
  dsimp only
  rw [←Bp_eq,←second_main full hU]
  congr 2
  rw [selectedPairs,sum_filter,sum_product]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  by_cases hi : κS z i = 0
  · simp [hi,f]
  by_cases hj : secondCoeff full z j = 0
  · simp [hj,g]
  by_cases hh : (hS i).Coprime (hS j)
  · simp [hi,hj,f,g]; ring_nf
  · simp [hi,hj,hh]

/-- The actual two Vaughan weights, or a Vaughan weight and a small roughness
indicator, integrated over prime cofactors. The main term has no divisor pins. -/
theorem pair_weighted_correlation {ζ A T : ℝ} (hζ : ζ < 1) (hA : 0 < A) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, x^(9/10:ℝ) ≤ Y →
      let L := Real.log x
      let z := Real.exp (L^ζ)
      let U := x^(1/10:ℝ)
      let R := ⌈T*Real.log L⌉₊
      let H := (1+Real.log ⌊U⌋₊)^2
      ∀ (a b b' P : ℕ) (N : ℤ), N ≠ 0 → a ≠ b → 0 < a → 0 < b →
      (a:ℝ) ≤ z → (b:ℝ) ≤ z → ((max N.natAbs ((b:ℤ)-a).natAbs:ℕ):ℝ) ≤ z →
      Squarefree P → (∀ p ∈ P.primeFactors, (p:ℝ) ≤ z ∧ ¬(p:ℤ) ∣ N) →
      ∀ (lo hi : ℕ), lo ≤ hi → (hi:ℝ) ≤ Y → (∀ q ∈ Ioc lo hi, q.Prime → q.Coprime P) →
      Real.exp 2*(∑ p ∈ P.primeFactors, ((roots N ![a,b'] p).card:ℝ)/((p:ℝ)-1)) ≤ (R:ℝ)+1 →
      let Q := (Ioc lo hi).filter Nat.Prime
      let v := fun (a q : ℕ) => ((a:ℤ)*q+N).toNat
      let E := ∏ p ∈ P.primeFactors, (1-((roots N ![a,b'] p).card:ℝ)/((p:ℝ)-1))
      ∀ (full : Bool) (w : ℝ), (full = true → b'=b) →
      (∀ q ∈ Ioc lo hi, ∀ t ∈ ({a,b}:Finset ℕ), 0 < (t:ℤ)*q+N ∧ U ≤ (v t q:ℝ) ∧ (v t q:ℝ) ≤ x) →
      (∀ q ∈ Q, Rz z (v a q)*(if full then Rz z (v b q) else Rz w (v b q)) =
        if (((a:ℤ)*q+N)*((b':ℤ)*q+N)).natAbs.Coprime P then 1 else 0) →
      |(∑ q ∈ Q, Phi z U U (v a q)*(if full then Phi z U U (v b q) else Rz w (v b q))) -
       E*∑ q ∈ Q, Bp z U (v a q)*(if full then Bp z U (v b q) else 1)| ≤
       4*L^2*L^2*(C*Y*(Real.log Y)^(-A)) + 3*Real.exp (-((R:ℝ)+1))*L^2*L^2*Q.card*(H+H^2)^2 +
       |E| *Q.card*((L^2)^2*(H+H^2)*(L/Real.log 2)*(2/z)*(H+2*H^2)) := by
  classical
  obtain ⟨C,hC,hraw⟩ := signed_brun_at_scale hζ hA hT
  refine ⟨C,hC,?_⟩
  filter_upwards [hraw,eventually_ge_atTop (3:ℝ)] with x hx hx3
  intro Y hY L z U R H a b b' P N hN hab ha hb haz hbz hmax hP hpr lo hi hlo hhi hq hR Q v E full w hb' hv hs
  let J := selectedPairs U z full
  let K := fun i : Idx × Idx => κS z i.1*secondCoeff full z i.2
  let W := fun (i : Idx × Idx) (q : ℕ) => ωS i.1 (v a q)*ωS i.2 (v b q)
  let D := fun q => ∑ i ∈ J, K i*W i q/(((hS i.1).totient:ℝ)*(hS i.2).totient)
  have hJ : J ⊆ I12 U ×ˢ I12 U := filter_subset _ _
  have hx1 : 1 ≤ x := by linarith
  have hU : 1 ≤ U := Real.one_le_rpow hx1 (by norm_num)
  have hUx : U ≤ x := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/10:ℝ) ≤ 1)
  have hidx (i) (hi : i ∈ I12 U) : (hS i:ℝ) ≤ x := by
    have h := vaughan_index_bound hx1 hi
    exact h.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/5:ℝ) ≤ 1))
  have ha' (q) (hq : q ∈ Ioc lo hi) := hv q hq a (by simp)
  have hb'' (q) (hq : q ∈ Ioc lo hi) := hv q hq b (by simp)
  have hiJ {i : Idx × Idx} (h : i ∈ J) := mem_product.mp (hJ h)
  have coeff {i : Idx × Idx} (h : i ∈ J) :
      κS z i.1 ≠ 0 ∧ secondCoeff full z i.2 ≠ 0 ∧ (hS i.1).Coprime (hS i.2) := (mem_filter.mp h).2
  have bound (i : Idx × Idx) (h : i ∈ J) : |K i| ≤ L^2 := by
    rw [show K i = _ from rfl,abs_mul,sq]
    exact mul_le_mul (abs_κS_le z U x hx3 hU hUx (hiJ h).1)
      (secondCoeff_bound hx3 hU hUx full (hiJ h).2) (abs_nonneg _) (Real.log_nonneg hx1)
  have wbd (i : Idx × Idx) (h : i ∈ J) (q : ℕ) (hl : lo < q) (hu : q ≤ hi) : 0 ≤ W i q ∧ W i q ≤ L^2 := by
    have va := (ha' q (mem_Ioc.mpr ⟨hl,hu⟩)).2
    have vb := (hb'' q (mem_Ioc.mpr ⟨hl,hu⟩)).2
    have h₁ := ωS_bounds U x hx3 hU (hiJ h).1 va.1 va.2
    have h₂ := ωS_bounds U x hx3 hU (hiJ h).2 vb.1 vb.2
    exact ⟨mul_nonneg h₁.1 h₂.1,(mul_le_mul h₁.2 h₂.2 h₂.1 (Real.log_nonneg hx1)).trans_eq (sq _).symm⟩
  have mono (i : Idx × Idx) (h : i ∈ J) (q : ℕ) (hl : lo < q) (hu : q < hi) : W i q ≤ W i (q+1) := by
    have vm (t : ℕ) : v t q ≤ v t (q+1) := Int.toNat_le_toNat (by push_cast; nlinarith [Nat.cast_nonneg (α:=ℤ) t])
    have va := (ha' q (mem_Ioc.mpr ⟨hl,hu.le⟩)).2
    have vb := (hb'' q (mem_Ioc.mpr ⟨hl,hu.le⟩)).2
    have va' := (ha' (q+1) (mem_Ioc.mpr ⟨by omega,by omega⟩)).2
    exact mul_le_mul (ωS_mono U hU (hiJ h).1 va.1 (vm a)) (ωS_mono U hU (hiJ h).2 vb.1 (vm b))
      (ωS_bounds U x hx3 hU (hiJ h).2 vb.1 vb.2).1 (ωS_bounds U x hx3 hU (hiJ h).1 va'.1 va'.2).1
  have rough (i : Idx) (hi : i ∈ I12 U) (hc : κS z i ≠ 0) := (Rz_eq_one_iff z (hS_ne_zero U i hi)).mp (κS_rough z U i hi hc)
  have pins (i : Idx × Idx) (h : i ∈ J) :
      (hS i.1).Coprime (hS i.2) ∧ (hS i.1).Coprime P ∧ (hS i.2).Coprime P ∧
      a.Coprime (hS i.1) ∧ b'.Coprime (hS i.2) ∧ N.gcd (hS i.1) = 1 ∧ N.gcd (hS i.2) = 1 := by
    have one (j : Idx) (hj : j ∈ I12 U) (hc : κS z j ≠ 0) (t : ℕ) (ht : 0 < t) (htz : (t:ℝ) ≤ z) :
        (hS j).Coprime P ∧ t.Coprime (hS j) ∧ N.gcd (hS j) = 1 := by
      have rr := rough j hj hc
      have hP' : (hS j).Coprime P := Nat.coprime_of_dvd fun p hp hd hdP =>
        (rr p hp hd).not_ge (hpr p (Nat.mem_primeFactors.mpr ⟨hp,hdP,hP.ne_zero⟩)).1
      have sm {d : ℕ} (hd : 0 < d) (hz : (d:ℝ) ≤ z) : d.Coprime (hS j) := Nat.coprime_of_dvd fun p hp hpd hph =>
        (rr p hp hph).not_ge ((by exact_mod_cast Nat.le_of_dvd hd hpd : (p:ℝ) ≤ d).trans hz)
      have hzN := (show (N.natAbs:ℝ) ≤ ((max N.natAbs ((b:ℤ)-a).natAbs:ℕ):ℝ) by exact_mod_cast le_max_left _ _).trans hmax
      exact ⟨hP',sm ht htz,by simpa only [Int.gcd,Int.natAbs_natCast] using (sm (Int.natAbs_pos.mpr hN) hzN).gcd_eq_one⟩
    have left := one i.1 (hiJ h).1 (coeff h).1 a ha haz
    have right : (hS i.2).Coprime P ∧ b'.Coprime (hS i.2) ∧ N.gcd (hS i.2) = 1 := by
      cases hfull : full
      · have hj : i.2 = unitIndex := by by_contra h'; exact (coeff h).2.1 (by simp [secondCoeff,hfull,h'])
        simp [hj,unitIndex,hS]
      · rw [hb' hfull]
        exact one i.2 (hiJ h).2 (by simpa [secondCoeff,hfull] using (coeff h).2.1) b hb hbz
    exact ⟨(coeff h).2.2,left.1,right.1,left.2.1,right.2.1,left.2.2,right.2.2⟩
  have hraw' := hx Y hY J hJ a b' P N hP hpr pins lo hi hlo hhi hq hR K W (L^2) (L^2)
    (sq_nonneg _) (sq_nonneg _) bound wbd mono
  have hr (q) (hq : q ∈ Q) := pair_identity (q:=q) hN hab full hb' hU hmax
    (Int.toNat_of_nonneg (ha' q (mem_filter.mp hq).1).1.le) (Int.toNat_of_nonneg (hb'' q (mem_filter.mp hq).1).1.le)
    (by have := (ha' q (mem_filter.mp hq).1).1; omega)
    (by have := (hb'' q (mem_filter.mp hq).1).1; omega) P w (hs q hq)
  rw [sum_congr rfl hr]
  let main := fun q => Bp z U (v a q)*(if full then Bp z U (v b q) else 1)
  let err := (L^2)^2*(H+H^2)*(L/Real.log 2)*(2/z)*(H+2*H^2)
  have he : |(∑ q ∈ Q, D q)-(∑ q ∈ Q, main q)| ≤ Q.card*err := by
    rw [←sum_sub_distrib,←nsmul_eq_mul,←sum_const]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun q h => ?_))
    exact pair_divisor_main hx3 hU hUx (Real.exp_pos _) hidx (ha' q (mem_filter.mp h).1).2 (hb'' q (mem_filter.mp h).1).2 full
  apply (abs_sub_le _ (E*∑ q ∈ Q,D q) _).trans (add_le_add hraw' ?_)
  rw [←mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg E)).trans_eq (by dsimp [err]; ring)


/-- The prime-cofactor correlation at both cutoffs, with arbitrary
logarithmic accuracy and its actual finite local factors. -/
theorem pair_correlation_at_cutoffs {ζ D : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1)
    (hD : 0 < D) {N : ℤ} (hN : N ≠ 0) (hne : Even N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    let L := Real.log x
    let z := Real.exp (L^ζ)
    let U := x^(1/10:ℝ)
    let Ez := EzM z N.natAbs
    ∀ (Y w : ℝ), x^(9/10:ℝ) ≤ Y → 0 < Y → L/2 ≤ Real.log Y →
    2 ≤ w → w ≤ z → (N.natAbs:ℝ) ≤ w →
    ∀ (a b lo hi : ℕ), a ≠ b → 0 < a → 0 < b → a.Coprime N.natAbs → b.Coprime N.natAbs →
      (a:ℝ) ≤ z → (b:ℝ) ≤ z → ((max N.natAbs ((b:ℤ)-a).natAbs:ℕ):ℝ) ≤ z →
      lo ≤ hi → (hi:ℝ) ≤ Y → (∀ q ∈ Ioc lo hi, z < (q:ℝ)) →
      let S := (Ioc lo hi).filter Nat.Prime
      let v := fun t q : ℕ => ((t:ℤ)*q+N).toNat
      0 < S.card → Y ≤ 8*(S.card:ℝ)*L →
      (∀ q ∈ Ioc lo hi, ∀ t ∈ ({a,b}:Finset ℕ), 0 < (t:ℤ)*q+N ∧ U ≤ (v t q:ℝ) ∧ (v t q:ℝ) ≤ x) →
      ∀ full : Bool,
      let low := ∏ p ∈ primesTo w, (1-((roots N ![a,b] p).card:ℝ)/((p:ℝ)-1))
      let high := ∏ p ∈ primesTo z \ primesTo w,
        (1-((if full then roots N ![a,b] p else roots N ![a] p).card:ℝ)/((p:ℝ)-1))
      |(∑ q ∈ S, Phi z U U (v a q)*(if full then Phi z U U (v b q) else Rz w (v b q)))/S.card -
        (low*high)*(Ez*(if full then Ez else 1))| ≤ C*L^(-D) := by
  classical
  obtain ⟨T,hT,hmass⟩ := pair_root_mass hζ hD
  obtain ⟨A,hA,hpair⟩ := pair_weighted_correlation hζ' (show 0 < D+16 by linarith) (show 0 ≤ T by linarith)
  obtain ⟨K,hK,herr⟩ := pair_remainder_scale hζ hD A T hA.le hT
  obtain ⟨B,hB,hmain⟩ := pair_vaughan_main hζ hζ' hD hN hne
  refine ⟨K+B,by positivity,?_⟩
  filter_upwards [hpair,herr,hmain,Real.tendsto_log_atTop.eventually hmass,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hpair herr hmain hmass hL
  intro L z U Ez Y w hxY hY hlog hw hwz hNw a b lo hi hab ha hb hca hcb haz hbz hmax hlo hhi hgz S v hS hSY hv full low high
  obtain ⟨b',P,hb',hP,hsmall,hcop,hsift,he⟩ := pair_sieve_choice full a b hN hca hcb hw hwz hNw
  let E := ∏ p ∈ P.primeFactors, (1-((roots N ![a,b'] p).card:ℝ)/((p:ℝ)-1))
  let mass := Ez*(if full then Ez else 1)
  let raw := ∑ q ∈ S, Phi z U U (v a q)*(if full then Phi z U U (v b q) else Rz w (v b q))
  let mains := ∑ q ∈ S, Bp z U (v a q)*(if full then Bp z U (v b q) else 1)
  have hE : |E| ≤ 1 := prime_product_abs_le_one _ _ _
  have h₁ : |raw-E*mains| ≤ S.card*(K*L^(-D)) := by
    apply le_trans (hpair Y hxY a b b' P N hN hab ha hb haz hbz hmax hP hsmall lo hi hlo hhi
      (fun q h hp => hcop q hp (hgz q h)) (hmass N ![a,b'] P hsmall) full w hb' hv ?_)
      (herr S.card Y (Nat.cast_nonneg _) hY hSY hlog E hE)
    intro q hq
    obtain ⟨hqi,hqp⟩ := mem_filter.mp hq
    have h₁ := (hv q hqi a (by simp)).1
    have h₂ := (hv q hqi b (by simp)).1
    exact hsift q _ _ hqp (hgz q hqi) (by dsimp [v]; omega) (by dsimp [v]; omega)
      (Int.toNat_of_nonneg h₁.le) (Int.toNat_of_nonneg h₂.le)
  have arg (t : ℕ) (ht : t ∈ ({a,b}:Finset ℕ)) (q : ℕ) (hq : q ∈ S) :
      0 < v t q ∧ (v t q:ℝ) ≤ x := by
    have h := hv q (mem_filter.mp hq).1 t ht
    exact ⟨by dsimp [v]; have := h.1; omega,h.2.2⟩
  have h₂ : |mains-S.card*mass| ≤ S.card*(B*L^(-D)) := hmain S (v a) (v b) (arg _ (by simp)) (arg _ (by simp)) full
  have h₂' : |E*mains-E*(S.card*mass)| ≤ S.card*(B*L^(-D)) := by
    rw [←mul_sub,abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hE).trans h₂
  have hS0 : (0:ℝ) < S.card := by exact_mod_cast hS
  change |raw/S.card - (low*high)*mass| ≤ _
  rw [←he]
  change |raw/S.card-E*mass| ≤ _
  have alg (u e s m : ℝ) (h : s ≠ 0) : u/s-e*m = (u-e*(s*m))/s := by field_simp
  rw [alg _ _ _ _ hS0.ne',abs_div,abs_of_pos hS0,div_le_iff₀ hS0]
  have h := (abs_sub_le raw (E*mains) (E*(S.card*mass))).trans (add_le_add h₁ h₂')
  exact h.trans_eq (by ring)

end KcShiftTuple
