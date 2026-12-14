import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.DenseRegime2Aux

open Finset
open scoped Classical

namespace GoldbachDenseDivisors

noncomputable section

theorem regime2_long_iff : frozenBound regime2CountAt ↔
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      ∀ a h V W R : ℕ, rowAssumptions N a h V W R → (N : ℝ)^(1199/20000 : ℝ) < R →
        |frozenMomentRegime2 N a h V W R| ≤ C*(N : ℝ)^2/((R : ℝ)*(Real.log (N : ℝ))^52) := by
  constructor
  · rintro ⟨C,hC,N₀,h₀,h⟩
    exact ⟨C,hC,N₀,h₀,fun N hN he a h' V W R hr _ => h N hN he a h' V W R hr⟩
  · rintro ⟨C,hC,N₀,h₀,h⟩
    refine ⟨C,hC,N₀,h₀,?_⟩
    intro N hN he a h' V W R hr
    change |frozenMomentRegime2 N a h' V W R| ≤ _
    by_cases hR : (N : ℝ)^(1199/20000 : ℝ) < R
    · exact h N hN he a h' V W R hr hR
    · rw [regime2_zero_of_short_R (by omega) (le_of_not_gt hR), abs_zero]; positivity

def regime2Mask (F : MomentKernel) : MomentKernel := fun N a q t D k l R I =>
  if ⌊(N : ℝ)^(3/100 : ℝ)⌋₊ < k ∧ ⌊(N : ℝ)^(3/100 : ℝ)⌋₊ < l
    then F N a q t D k l R I else 0

theorem pairForm_cutoff (N a q t J K R G G₀ B : ℕ) (F : ℕ → ℕ → ℝ) :
    pairForm N a q t J K R G G₀ (fun k l => if B < k ∧ B < l then F k l else 0) =
      pairForm N a q t J (max K B) R G G₀ F := by
  unfold pairForm sourcePairs
  simp only [filter_filter, sum_filter, max_lt_iff]
  refine sum_congr rfl fun x _ => ?_
  by_cases hk : K < prodNat x
  · by_cases hb : B < prodNat x
    · simp only [hk,hb,true_and,ite_true]
      refine sum_congr rfl fun y _ => ?_
      by_cases hl : K < prodNat y <;> by_cases hbl : B < prodNat y <;>
        simp only [hl,hbl,and_false,and_true,true_and,false_and,ite_true,ite_false,mul_zero,
          ite_self]
    · simp only [hk,hb,true_and,false_and,ite_false,mul_zero,ite_self,sum_const_zero]
  · simp only [hk,false_and,ite_false]

private theorem pairForm_regime2Mask (F : MomentKernel) (N a q t J K R G G₀ D : ℕ) (I : Finset ℕ) :
    pairForm N a q t J K R G G₀ (fun k l => regime2Mask F N a q t D k l R I) =
      pairForm N a q t J (max K ⌊(N : ℝ)^(3/100 : ℝ)⌋₊) R G G₀ (fun k l => F N a q t D k l R I) :=
  pairForm_cutoff N a q t J K R G G₀ _ (fun k l => F N a q t D k l R I)

def principalAt : MomentKernel := fun N _a _q _t D k l R I =>
  if k.lcm l ≤ R ∧ R < k.lcm l*⌊(N : ℝ)^(1/100000 : ℝ)⌋₊ then
    ((I.filter (fun r => r.Coprime (D*(k.lcm l)))).card : ℝ)/(k.lcm l).totient
  else 0

def densityAt : MomentKernel := fun N a q t D k l R I =>
  F_AA_dens N a q t D k l R ⌊(N : ℝ)^(1/100000 : ℝ)⌋₊ I

def principalGapAt : MomentKernel := fun N a q t D k l R I =>
  principalAt N a q t D k l R I - densityAt N a q t D k l R I

theorem principalGap_entry {N a q t k l D R : ℕ} (L U : ℕ)
    (hk : 0 < k) (hl : 0 < l) (hD : 0 < D) (hc : D.Coprime (k.lcm l))
    (hkq : k.Coprime (a*q)) (hlt : l.Coprime (a*t))
    (hgap : k.gcd l ∣ max q t - min q t) :
    |principalGapAt N a q t D k l R (Ico L U)| ≤
      ((D*(k.lcm l)).divisors.card : ℝ)*((k.lcm l).divisors.card : ℝ)/(k.lcm l : ℝ) := by
  obtain ⟨b,_,hroot⟩ := crtRoots_eq_singleton (N := N) hk hl hkq hlt hgap
  unfold principalGapAt principalAt densityAt F_AA_dens
  rw [hroot, sum_singleton]
  split_ifs
  · exact principal_period_discrepancy L U hD (Nat.lcm_pos hk hl) hc
  · rw [sub_self, abs_zero]; positivity

private theorem source_rectangle {N a q J K : ℕ} :
    sourcePairs N a q J K ⊆ (Icc 1 N ×ˢ Icc 1 N).filter (fun x : ℕ × ℕ => prodNat x ≤ N) := by
  intro x hx
  obtain ⟨hp,hn,_⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨Icc_subset_Icc_left (by omega : 1 ≤ J+1) hx₁,
    Icc_subset_Icc_left (by omega : 1 ≤ J+1) hx₂⟩,hn⟩

theorem principalGap_pair {N a q t J K R G G₀ D L U : ℕ} {B : ℝ}
    (hN : 3 ≤ N) (hD : 0 < D) (hB : 0 ≤ B)
    (hX : ∀ x ∈ sourcePairs N a q J K, (prodNat x).Coprime D)
    (hY : ∀ y ∈ sourcePairs N a t J K, (prodNat y).Coprime D)
    (hτ : ∀ n ≤ D*N^2, (n.divisors.card : ℝ) ≤ B) :
    |pairForm N a q t J K R G G₀ (fun k l => principalGapAt N a q t D k l R (Ico L U))| ≤
      B^2*(1+Real.log (G₀ : ℝ))*(2*(Real.log (N : ℝ))^2)^2 := by
  apply weighted_pairs_single_g N G₀ hN (B^2) (sq_nonneg _) _ _ _ source_rectangle
    (fun _ _ => (filter_subset _ _).trans source_rectangle)
  intro x hx y hy
  obtain ⟨hy,hpair⟩ := mem_filter.mp hy
  obtain ⟨hk,hkN,hkq⟩ := prod_source hx
  obtain ⟨hl,hlN,hlt⟩ := prod_source hy
  let k := prodNat x
  let l := prodNat y
  let s := k.lcm l
  let g := k.gcd l
  have hg := Nat.gcd_pos_of_pos_left l hk
  have hs : 0 < s := Nat.lcm_pos hk hl
  have hsc : D.Coprime s := ((hX _ hx).symm.mul_right (hY _ hy).symm).coprime_dvd_right
    (Nat.lcm_dvd_mul k l)
  have hsn : s ≤ N^2 := (Nat.le_of_dvd (Nat.mul_pos hk hl) (Nat.lcm_dvd_mul k l)).trans
    ((Nat.mul_le_mul hkN hlN).trans_eq (sq N).symm)
  have hrate := principalGap_entry (N := N) (R := R) L U hk hl hD hsc hkq hlt hpair.2.2
  have hφ := hτ (D*s) (Nat.mul_le_mul_left D hsn)
  have hφ' := hτ s (hsn.trans (Nat.le_mul_of_pos_left _ hD))
  refine ⟨mem_Icc.mpr ⟨hg,hpair.2.1⟩, hrate.trans ?_⟩
  have hsl : (g : ℝ)*(s : ℝ) = (k : ℝ)*(l : ℝ) := by exact_mod_cast Nat.gcd_mul_lcm k l
  change _ ≤ B^2*((g : ℝ)/((k : ℝ)*(l : ℝ)))
  rw [← hsl]
  apply (div_le_div_of_nonneg_right (mul_le_mul hφ hφ' (Nat.cast_nonneg _) hB) (Nat.cast_nonneg s)).trans_eq
  have hgp : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  dsimp only [s]; field_simp [hgp]

private theorem mask_zero_short {F : MomentKernel} {N a h V W R : ℕ} (hN : 1 ≤ N)
    (hR : (R : ℝ) ≤ (N : ℝ)^(1199/20000 : ℝ))
    (hz : ∀ q t k l I, ¬k.lcm l ≤ R → F N a q t (h*N) k l R I = 0) :
    frozenMoment (regime2Mask F) N a h V W R = 0 := by
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hRN := hR.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1199/20000 : ℝ) ≤ 51/100))
  unfold frozenMoment
  apply (totalForm_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (F' := fun _ _ _ _ _ => 0) ?_).trans
  · unfold totalForm; simp only [mul_zero,sum_const_zero]
  · intro q t k l I _ _ hg
    unfold regime2Mask
    split_ifs with h
    · exact hz _ _ _ _ _ fun hs => hR.not_gt (regime2_real_support hN h.1 h.2 hg hs hRN).1
    · rfl

private theorem regime2_budget :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀,
      let B := (N : ℝ)^(1/1000000 : ℝ)
      1 ≤ B ∧ 3+Real.log (N : ℝ) ≤ B ∧ ∀ n ≤ N^50, (n.divisors.card : ℝ) ≤ B := by
  let e : ℝ := 1/2000000
  have he : 0 < e := by norm_num [e]
  obtain ⟨A,hA,hτ⟩ := card_divisors_le_const_rpow (e/50) (by positivity)
  have ht := ((tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (max A (3+1/e))
  obtain ⟨N₀,h₀⟩ := Filter.eventually_atTop.mp ht
  refine ⟨max 4 N₀, le_max_left .., ?_⟩
  intro N hN B
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hx
  have hle : max A (3+1/e) ≤ (N : ℝ)^e := h₀ N ((le_max_right ..).trans hN)
  have h1 := Real.one_le_rpow hx he.le
  have hB : B = (N : ℝ)^e*(N : ℝ)^e := by
    dsimp only [B]; rw [← Real.rpow_add hp]; norm_num [e]
  rw [hB]
  refine ⟨one_le_mul_of_one_le_of_one_le h1 h1, ?_, ?_⟩
  · have hh := log_le_inv_mul_rpow e he hx
    apply (le_trans _ (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hle) (by positivity)))
    nlinarith only [h1,hh]
  · intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp only [Nat.divisors_zero,card_empty,Nat.cast_zero]; positivity
    have hpow : (n : ℝ)^(e/50) ≤ (N : ℝ)^e := by
      apply (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn : (n : ℝ) ≤ (N : ℝ)^50)
        (by positivity : 0 ≤ e/50)).trans_eq
      rw [← Real.rpow_natCast (N : ℝ) 50, ← Real.rpow_mul hp.le]
      congr 1; push_cast; ring
    exact (hτ n hn').trans (mul_le_mul ((le_max_left ..).trans hle) hpow (by positivity) (by positivity))

private theorem row_parameter_caps {N a h V W R : ℕ} (hN : 4 ≤ N) (hr : rowAssumptions N a h V W R) :
    a ≤ N^42 ∧ h ≤ N^15 := by
  obtain ⟨_,_,_,_,ha,hh,_⟩ := hr
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog := Real.log_nonneg hx
  have hb : Real.log (N : ℝ) ≤ N := by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)]
  exact ⟨by exact_mod_cast ha.trans (pow_le_pow_left₀ hlog hb 42),
    by exact_mod_cast hh.trans (pow_le_pow_left₀ hlog hb 15)⟩

set_option maxHeartbeats 800000 in
theorem regime2_principal_gap_bound : frozenBound (regime2Mask principalGapAt) := by
  obtain ⟨N₀,h₀,hbudget⟩ := regime2_budget
  refine ⟨4,by norm_num,N₀,h₀,?_⟩
  intro N hN _ a h V W R hr
  have hN4 := h₀.trans hN
  have hN1 : 1 ≤ N := by omega
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hp := zero_lt_one.trans_le hx
  by_cases hshort : (R : ℝ) ≤ (N : ℝ)^(1199/20000 : ℝ)
  · rw [mask_zero_short hN1 hshort (fun q t k l I hs => by
      simp only [principalGapAt,principalAt,densityAt,F_AA_dens,hs,false_and,ite_false,sub_self]),abs_zero]
    positivity
  have hcap := (row_parameter_caps hN4 hr).2
  obtain ⟨ha,hh,hha,_,_,_,_,_,_,hR,_⟩ := hr
  let B := (N : ℝ)^(1/1000000 : ℝ)
  obtain ⟨hB,hlogB,hτ⟩ := hbudget N hN
  change 1 ≤ B at hB
  let G₀ := ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊
  have hG0 : 1 ≤ G₀ := Nat.le_floor (Real.one_le_rpow hx (by norm_num))
  have hGN : G₀ ≤ N := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hx (by norm_num))
  have hGL := Real.log_le_log (show (0 : ℝ) < G₀ by exact_mod_cast hG0)
    (by exact_mod_cast hGN : (G₀ : ℝ) ≤ N)
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hx
  have hLB : Real.log (N : ℝ) ≤ B := by dsimp only [B]; linarith
  have hG : 1+Real.log (G₀ : ℝ) ≤ B := by dsimp only [B]; linarith
  have hτ' : ∀ n ≤ h*N*N^2, (n.divisors.card : ℝ) ≤ B := by
    intro n hn
    apply hτ n (hn.trans ?_)
    calc h*N*N^2 ≤ N^15*N*N^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcap)
         _ = N^18 := by ring
         _ ≤ N^50 := Nat.pow_le_pow_right hN1 (by decide)
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  unfold frozenMoment
  apply (total_bound_of_pairs hN1 ha hR (show 0 ≤ B by linarith) (Z := 4*B^7/(R : ℝ))
    (by positivity) _ (fun n hn => hτ n (hn.trans (Nat.le_self_pow (by decide) N))) ?_).trans
  swap
  · intro q t _ _ _ _ L U _
    rw [pairForm_regime2Mask principalGapAt]
    have co (p K J : ℕ) (x : ℕ × ℕ) (hx' : x ∈ sourcePairs N a p J K) :
        (prodNat x).Coprime (h*N) := (mem_filter.mp (mem_filter.mp hx').1).2.2.coprime_dvd_right
      (Nat.mul_dvd_mul_right (hha.trans (dvd_mul_right a p)) N)
    apply (principalGap_pair (by omega : 3 ≤ N) (Nat.mul_pos hh hN1) (show 0 ≤ B by linarith)
      (co q _ _) (co t _ _) hτ').trans
    rw [div_mul_cancel₀ _ hRp.ne']
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hG (sq_nonneg B))
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLB 2)
        (by norm_num : (0 : ℝ) ≤ 2)) 2) (sq_nonneg _) (by positivity)).trans_eq
    ring
  · have hsmall : B^63 ≤ (R : ℝ) := by
      dsimp only [B]
      rw [← Real.rpow_natCast ((N : ℝ)^(1/1000000 : ℝ)) 63, ← Real.rpow_mul hp.le]
      exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/1000000 : ℝ)*↑(63 : ℕ) ≤ 1199/20000)).trans
        (le_of_not_ge hshort)
    have hD : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    rw [le_div_iff₀ (mul_pos hRp (pow_pos hD 52))]
    have hnum : B^11*(Real.log (N : ℝ))^52 ≤ (R : ℝ) := by
      apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLB 52) (by positivity)) _
      simpa only [← pow_add] using hsmall
    have haux := mul_le_mul_of_nonneg_left hnum (show 0 ≤ 4*((N : ℝ)^2/R) by positivity)
    convert haux using 1 <;> field_simp

private theorem density_floor_rate (N : ℕ) (hN : 1 ≤ N) :
    let g := ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊
    let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
    let B := (N : ℝ)^(1/1000000 : ℝ)
    B^65*((g : ℝ)/(J : ℝ))^(1/5 : ℝ) ≤ 2 := by
  intro g J B
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hx
  have hJ : 1 ≤ J := Nat.le_floor (Real.one_le_rpow hx (by norm_num))
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJp := zero_lt_one.trans_le hJ'
  have hJr : (N : ℝ)^(1/2000 : ℝ) ≤ 2*(J : ℝ) := by
    have h := Nat.lt_floor_add_one ((N : ℝ)^(1/2000 : ℝ))
    change (N : ℝ)^(1/2000 : ℝ) < (J : ℝ)+1 at h; linarith
  have hdiv : (g : ℝ)/(J : ℝ) ≤ 2*(N : ℝ)^(-(9/20000 : ℝ)) := by
    rw [div_le_iff₀ hJp]
    apply (Nat.floor_le (by positivity : 0 ≤ (N : ℝ)^(1/20000 : ℝ))).trans
    calc
      _ = (N : ℝ)^(-(9/20000 : ℝ))*(N : ℝ)^(1/2000 : ℝ) := by rw [← Real.rpow_add hp]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hJr (by positivity)
      _ = _ := by ring
  have hratio := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 1/5)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp.le] at hratio
  have h2 := Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1/5 : ℝ) ≤ 1)
  apply (mul_le_mul_of_nonneg_left (hratio.trans (mul_le_mul_of_nonneg_right h2 (by positivity)))
    (by positivity : 0 ≤ B^65)).trans
  rw [mul_left_comm]
  conv_rhs => rw [← mul_one (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  dsimp only [B]
  rw [← Real.rpow_natCast ((N : ℝ)^(1/1000000 : ℝ)) 65, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/1000000 : ℝ)*↑(65 : ℕ)+
    -(9/20000 : ℝ)*(1/5) ≤ 0)).trans_eq (Real.rpow_zero _)

set_option maxHeartbeats 800000 in
theorem regime2_density_bound {C : ℝ} (hC : 0 < C)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ C*(X : ℝ)^(4/5 : ℝ)) :
    frozenBound (regime2Mask densityAt) := by
  obtain ⟨N₀,h₀,hbudget⟩ := regime2_budget
  refine ⟨8*C,by positivity,N₀,h₀,?_⟩
  intro N hN _ a h V W R hr
  have hN4 := h₀.trans hN
  have hN1 : 1 ≤ N := by omega
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hcap := (row_parameter_caps hN4 hr).1
  obtain ⟨ha,_,_,_,_,_,_,_,_,hR,_⟩ := hr
  let B := (N : ℝ)^(1/1000000 : ℝ)
  let g := ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊
  let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
  let rat := ((g : ℝ)/(J : ℝ))^(1/5 : ℝ)
  have hrat := density_floor_rate N hN1
  change B^65*rat ≤ 2 at hrat
  obtain ⟨hB,hlogB,hτ⟩ := hbudget N hN
  change 1 ≤ B at hB
  change 3+Real.log (N : ℝ) ≤ B at hlogB
  have hB' := zero_lt_one.trans_le hB
  have hr0 : 0 ≤ rat := by dsimp [rat]; positivity
  have hL := Real.log_nonneg hx
  have hLB : Real.log (N : ℝ) ≤ B := by linarith
  have hτ' (n : ℕ) (hn : n ≤ N) := hτ n (hn.trans (Nat.le_self_pow (by decide) N))
  have huτ (q l g' u : ℕ) (hq : q ≤ N) (hl : l ≤ N) (hg : g' ∈ l.divisors) (hu : u ≤ g') :
      ((u*(a*q*N)*(l/g')).divisors.card : ℝ) ≤ B := by
    have hgn := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2)
      (Nat.dvd_of_mem_divisors hg)).trans hl
    apply hτ _ (le_trans _ (Nat.pow_le_pow_right hN1 (by decide : 46 ≤ 50)))
    calc
      _ ≤ N*(N^42*N*N)*N := Nat.mul_le_mul (Nat.mul_le_mul (hu.trans hgn)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hcap hq))) ((Nat.div_le_self _ _).trans hl)
      _ = _ := by ring
  unfold frozenMoment
  apply (total_bound_of_pairs hN1 ha hR hB'.le (Z := 8*C/B^56) (by positivity) _ hτ' ?_).trans
  swap
  · intro q t hq hqn _ _ L U hI
    rw [pairForm_regime2Mask densityAt]
    have hd := density_pair_bound hC hB hm N a q t J
      (max ⌊(N : ℝ)^(1/250 : ℝ)⌋₊ ⌊(N : ℝ)^(3/100 : ℝ)⌋₊) R _ g _ (h*N) (Ico L U) (by omega)
      ha hq (Nat.le_floor (Real.one_le_rpow hx (by norm_num))) hR
      (Nat.le_floor (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/10000)))
      (Nat.le_floor (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/100000))) hI
      (fun n _ hn => hτ' n hn) (fun l hl g' hg u _ hu => huτ q l g' u hqn hl hg hu)
    apply le_trans hd
    change (R : ℝ)*(2*C*B^4*(3+Real.log (N : ℝ))^3*rat)*(2*(Real.log (N : ℝ))^2) ≤ _
    calc
      _ ≤ (R : ℝ)*(2*C*B^4*B^3*rat)*(2*B^2) := by gcongr
      _ = (4*C*R)*(B^65*rat)/B^56 := by field_simp; ring
      _ ≤ (4*C*R)*2/B^56 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrat (by positivity)) (by positivity)
      _ = _ := by ring
  · have hLp := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1 : ℝ) < N)
    have hgoal : (Real.log (N : ℝ))^52 ≤ B^52 := pow_le_pow_left₀ hL hLB _
    rw [le_div_iff₀ (mul_pos (by exact_mod_cast hR : (0 : ℝ) < R) (pow_pos hLp _))]
    have hz := mul_le_mul_of_nonneg_left hgoal (show 0 ≤ (8*C*(N : ℝ)^2)/B^52 by positivity)
    convert hz using 1 <;> field_simp

def nonprincipalAt : MomentKernel := fun N a q t D k l R I =>
  countAt N a q t D k l R I - principalAt N a q t D k l R I

private theorem totient_lcm_gcd {k l : ℕ} (hk : 0 < k) :
    k.totient*l.totient = (k.gcd l).totient*(k.lcm l).totient := by
  have hg := Nat.gcd_pos_of_pos_left l hk
  have hd := (Nat.gcd_dvd_left k l).trans (Nat.dvd_lcm_left k l)
  have he := Nat.totient_gcd_mul_totient_mul k l
  rw [← Nat.gcd_mul_lcm k l, Nat.totient_mul_of_dvd hd] at he
  apply Nat.eq_of_mul_eq_mul_right hg
  exact he.symm.trans (by ring)

theorem nonprincipalAt_character_identity {N a q t D k l R : ℕ} (I : Finset ℕ)
    [NeZero k] [NeZero l] (hkN : N.Coprime k) (hlN : N.Coprime l)
    (hkq : k.Coprime (a*q)) (hlt : l.Coprime (a*t)) (hgap : k.gcd l ∣ max q t - min q t)
    (hs : k.lcm l ≤ R ∧ R < k.lcm l*⌊(N : ℝ)^(1/100000 : ℝ)⌋₊) :
    (k.totient : ℂ)*(l.totient : ℂ)*(nonprincipalAt N a q t D k l R I : ℂ) =
      ∑ p ∈ (univ : Finset (DirichletCharacter ℂ k × DirichletCharacter ℂ l)).filter
          (fun p => periodChar p.1 p.2 ≠ 1),
        rowChar N (a*q) p.1 * rowChar N (a*t) p.2 *
          ∑ r ∈ I.filter (fun r => r.Coprime D), p.1 (r : ZMod k)*p.2 (r : ZMod l) := by
  classical
  let w := fun p : DirichletCharacter ℂ k × DirichletCharacter ℂ l =>
    rowChar N (a*q) p.1 * rowChar N (a*t) p.2 *
      ∑ r ∈ I.filter (fun r => r.Coprime D), p.1 (r : ZMod k)*p.2 (r : ZMod l)
  let M := (I.filter (fun r => r.Coprime (D*(k.lcm l)))).card
  obtain ⟨b,hb,_⟩ := crtRoots_eq_singleton (N := N) (NeZero.pos _) (NeZero.pos _) hkq hlt hgap
  have hp : (∑ p ∈ principalPairs k l, w p) = ((k.gcd l).totient : ℂ)*(M : ℂ) :=
    principalPairs_exact I hkN hlN hb
  have ht : (∑ p, w p) = (k.totient : ℂ)*(l.totient : ℂ)*(countAt N a q t D k l R I : ℂ) := by
    rw [Fintype.sum_prod_type]; exact (countAt_character_identity I hkN hlN hs).symm
  have hsplit := sum_filter_add_sum_filter_not univ (fun p : DirichletCharacter ℂ k ×
      DirichletCharacter ℂ l => periodChar p.1 p.2 = 1) w
  change (∑ p ∈ principalPairs k l, w p)+_ = _ at hsplit
  rw [ht, hp] at hsplit
  have hφ : (k.totient : ℂ)*(l.totient : ℂ) = ((k.gcd l).totient : ℂ)*((k.lcm l).totient : ℂ) := by
    exact_mod_cast totient_lcm_gcd (l := l) (NeZero.pos k)
  have hsn := Nat.totient_pos.mpr (Nat.lcm_pos (NeZero.pos k) (NeZero.pos l))
  have hn : ((k.lcm l).totient : ℂ) ≠ 0 := by exact_mod_cast hsn.ne'
  rw [nonprincipalAt, principalAt, ite_eq_left hs, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast, mul_sub]
  change _ - ((k.totient : ℂ)*(l.totient : ℂ))*((M : ℂ)/_) = _
  rw [show (k.totient : ℂ)*(l.totient : ℂ)*((M : ℂ)/((k.lcm l).totient : ℂ)) =
      ((k.gcd l).totient : ℂ)*M by rw [hφ]; field_simp]
  exact sub_eq_of_eq_add (hsplit.symm.trans (add_comm ..))

private theorem frozen_mask_sub (F H : MomentKernel) (N a h V W R : ℕ) :
    frozenMoment (regime2Mask (fun N a q t D k l R I => F N a q t D k l R I -
        H N a q t D k l R I)) N a h V W R =
      frozenMoment (regime2Mask F) N a h V W R - frozenMoment (regime2Mask H) N a h V W R := by
  have he (N a q t D k l R : ℕ) (I : Finset ℕ) :
      regime2Mask (fun N a q t D k l R I => F N a q t D k l R I - H N a q t D k l R I)
          N a q t D k l R I = regime2Mask F N a q t D k l R I - regime2Mask H N a q t D k l R I := by
    unfold regime2Mask; split_ifs <;> simp only [sub_self]
  unfold frozenMoment totalForm
  simp only [he, mul_sub, sum_sub_distrib]

private theorem frozen_diff_iff {F H D : MomentKernel} (hH : frozenBound H)
    (hd : ∀ N a h V W R, frozenMoment D N a h V W R =
      frozenMoment F N a h V W R - frozenMoment H N a h V W R) :
    frozenBound F ↔ frozenBound D := by
  obtain ⟨A,hA,N₁,h₁,h⟩ := hH
  constructor <;> rintro ⟨C,hC,N₀,h₀,hb⟩ <;>
    refine ⟨C+A,add_pos hC hA,max N₀ N₁,h₀.trans (le_max_left ..),?_⟩ <;>
    intro N hN he a h' V W R hr
  · have hF := hb N ((le_max_left ..).trans hN) he a h' V W R hr
    have hG := h N ((le_max_right ..).trans hN) he a h' V W R hr
    rw [hd, sub_eq_add_neg]
    apply (abs_add_le ..).trans
    rw [abs_neg]
    exact (add_le_add hF hG).trans_eq (by ring)
  · have hD := hb N ((le_max_left ..).trans hN) he a h' V W R hr
    have hG := h N ((le_max_right ..).trans hN) he a h' V W R hr
    rw [eq_add_of_sub_eq (hd N a h' V W R).symm]
    exact (abs_add_le ..).trans ((add_le_add hD hG).trans_eq (by ring))

theorem regime2_principal_bound {C : ℝ} (hC : 0 < C)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ C*(X : ℝ)^(4/5 : ℝ)) :
    frozenBound (regime2Mask principalAt) :=
  (frozen_diff_iff (regime2_density_bound hC hm) (D := regime2Mask principalGapAt)
    (frozen_mask_sub principalAt densityAt)).mpr regime2_principal_gap_bound

theorem regime2_iff_nonprincipal {C : ℝ} (hC : 0 < C)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ C*(X : ℝ)^(4/5 : ℝ)) :
    frozenBound regime2CountAt ↔ frozenBound (regime2Mask nonprincipalAt) :=
  frozen_diff_iff (regime2_principal_bound hC hm) (frozen_mask_sub countAt principalAt)

theorem fixed_r_source_weight {n : ℕ} (hn : 0 < n) (S : Finset (ℕ × ℕ))
    (hs : ∀ x ∈ S, prodNat x ∣ n) :
    (∑ x ∈ S, |w_fn x|) ≤ (n.divisors.card : ℝ)*Real.log (n : ℝ) := by
  have hsub : S ⊆ n.divisors ×ˢ n.divisors := by
    intro x hx
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right x.1 x.2).trans (hs _ hx),hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left x.2 x.1).trans (hs _ hx),hn.ne'⟩⟩
  calc
    _ ≤ ∑ x ∈ S, ArithmeticFunction.vonMangoldt x.2 := by
      refine sum_le_sum fun x _ => ?_
      rw [w_fn,abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_mul_of_nonneg_right
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := x.1) :
          |(ArithmeticFunction.moebius x.1 : ℝ)| ≤ 1) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
    _ ≤ ∑ x ∈ n.divisors ×ˢ n.divisors, ArithmeticFunction.vonMangoldt x.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = _ := by rw [sum_product]; simp only [ArithmeticFunction.vonMangoldt_sum,sum_const,nsmul_eq_mul]

/-- At fixed outer indices the congruence restricts the source products to divisors
of a nonzero reflected integer. Both source sets may carry further coupled cutoffs. -/
theorem fixed_r_pair_mass {N a q t r : ℕ} (hq : a*q*r < N) (ht : a*t*r < N)
    (X : Finset (ℕ × ℕ)) (Y : ℕ × ℕ → Finset (ℕ × ℕ)) :
    (∑ x ∈ X.filter (fun x => a*q*r ≡ N [MOD prodNat x]),
      ∑ y ∈ (Y x).filter (fun y => a*t*r ≡ N [MOD prodNat y]), |w_fn x*w_fn y|) ≤
      ((N-a*q*r).divisors.card * Real.log (N-a*q*r : ℕ)) *
        ((N-a*t*r).divisors.card * Real.log (N-a*t*r : ℕ)) := by
  let Z := ((N-a*t*r).divisors.card : ℝ)*Real.log (N-a*t*r : ℕ)
  have hz : 0 ≤ Z := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  calc
    _ ≤ ∑ x ∈ X.filter (fun x => a*q*r ≡ N [MOD prodNat x]), |w_fn x| * Z := by
      refine sum_le_sum fun x _ => ?_
      simp only [abs_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (fixed_r_source_weight (by omega : 0 < N-a*t*r) _
        (fun y hy => (show a*t*r ≡ N [MOD prodNat y] from (mem_filter.mp hy).2).dvd')) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (fixed_r_source_weight (by omega : 0 < N-a*q*r) _
        (fun x hx => (show a*q*r ≡ N [MOD prodNat x] from (mem_filter.mp hx).2).dvd')) hz

private theorem multiples_card_le (X d : ℕ) (hd : 0 < d) :
    ((Icc 1 X).filter (fun t => d ∣ t)).card ≤ X/d := by
  let S := (Icc 1 X).filter (fun t => d ∣ t)
  have hsub : S.image (fun t => t/d) ⊆ Icc 1 (X/d) := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    obtain ⟨ht,hdt⟩ := mem_filter.mp ht
    obtain ⟨ht1,htX⟩ := mem_Icc.mp ht
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ht1 hdt) hd,Nat.div_le_div_right htX⟩
  have hinj : Set.InjOn (fun t => t/d) S := by
    intro t ht u hu he
    exact (Nat.mul_div_cancel' (mem_filter.mp ht).2).symm.trans
      ((congrArg (d*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hu).2))
  simpa only [card_image_of_injOn hinj,Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hsub

theorem excluded_outer_row_card {q X U H : ℕ} (hq : 0 < q) :
    ((Icc 1 X).filter (fun t => ¬(q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q)))).card ≤
      q.divisors.card*(X/(U+1))+(2*H+1) := by
  let D := q.divisors.filter (fun d => U < d)
  let A := D.biUnion (fun d => (Icc 1 X).filter (fun t => d ∣ t))
  have hsub : (Icc 1 X).filter (fun t => ¬(q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q))) ⊆
      A ∪ Icc (q-H) (q+H) := by
    intro t ht
    obtain ⟨ht,hn⟩ := mem_filter.mp ht
    by_cases h : q.gcd t ≤ U
    · exact mem_union_right _ (mem_Icc.mpr (by omega))
    · exact mem_union_left _ (mem_biUnion.mpr ⟨q.gcd t,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q t,hq.ne'⟩,by omega⟩,
        mem_filter.mpr ⟨ht,Nat.gcd_dvd_right q t⟩⟩)
  have hA : A.card ≤ q.divisors.card*(X/(U+1)) := by
    apply (card_biUnion_le ..).trans
    calc
      _ ≤ ∑ _d ∈ D, X/(U+1) := sum_le_sum fun d hd =>
        (multiples_card_le X d (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)).trans
          (Nat.div_le_div_left (mem_filter.mp hd).2 (by omega))
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]; exact Nat.mul_le_mul_right _ (card_filter_le ..)
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add hA (by rw [Nat.card_Icc]; omega)))

/-- On a common interval of the long variable the moving lower cutoff can change
only in a thin rectangle in the quotient and divisor coordinates. -/
theorem moving_quotient_cut_card (X M A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ((Icc 1 X ×ˢ Icc 1 X).filter (fun p : ℕ × ℕ => p.2 ∣ p.1 ∧
      (p.1/p.2)*A ≤ M ∧ M < (p.1/p.2)*B)).card ≤ (M/A-M/B)*(X/(M/B+1)) := by
  let S := (Icc 1 X ×ˢ Icc 1 X).filter (fun p : ℕ × ℕ => p.2 ∣ p.1 ∧
    (p.1/p.2)*A ≤ M ∧ M < (p.1/p.2)*B)
  let f := fun p : ℕ × ℕ => (p.1/p.2,p.2)
  have hsub : S.image f ⊆ Ioc (M/B) (M/A) ×ˢ Icc 1 (X/(M/B+1)) := by
    intro p hp
    obtain ⟨⟨q,v⟩,hmem,rfl⟩ := mem_image.mp hp
    obtain ⟨hs,hd,hl,hu⟩ := mem_filter.mp hmem
    obtain ⟨hq,hv⟩ := mem_product.mp hs
    have hcut : M/B < q/v := (Nat.div_lt_iff_lt_mul hB).mpr hu
    have hprod : v*(M/B+1) ≤ X := (Nat.mul_le_mul_left v hcut).trans
      ((Nat.mul_div_cancel' hd).le.trans (mem_Icc.mp hq).2)
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hcut,(Nat.le_div_iff_mul_le hA).mpr hl⟩,
      mem_Icc.mpr ⟨(mem_Icc.mp hv).1,(Nat.le_div_iff_mul_le (Nat.succ_pos (M/B))).mpr hprod⟩⟩
  have hinj : Set.InjOn f S := by
    rintro ⟨q,v⟩ hq ⟨t,z⟩ ht h
    obtain rfl : v = z := congrArg Prod.snd h
    have hm : q/v = t/v := congrArg Prod.fst h
    exact Prod.ext ((Nat.mul_div_cancel' (mem_filter.mp hq).2.1).symm.trans
      ((congrArg (v*·) hm).trans (Nat.mul_div_cancel' (mem_filter.mp ht).2.1))) rfl
  simpa only [card_image_of_injOn hinj,card_product,Nat.card_Ioc,Nat.card_Icc,Nat.add_sub_cancel]
    using card_le_card hsub

theorem moving_quotient_cut_rate {X M A B : ℕ} (hM : 0 < M) (hA : 0 < A) (hAB : A ≤ B) :
    (((Icc 1 X ×ˢ Icc 1 X).filter (fun p : ℕ × ℕ => p.2 ∣ p.1 ∧
      (p.1/p.2)*A ≤ M ∧ M < (p.1/p.2)*B)).card : ℝ) ≤
      (X : ℝ)*(((B : ℝ)-A)/A+(B : ℝ)/M) := by
  have hB := hA.trans_le hAB
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hAp : (0 : ℝ) < A := by exact_mod_cast hA
  have hBp : (0 : ℝ) < B := by exact_mod_cast hB
  have hBA : M/B ≤ M/A := Nat.div_le_div_left hAB hA
  have hd : (M : ℝ)/(B : ℝ) < ((M/B : ℕ) : ℝ)+1 := by
    rw [div_lt_iff₀ hBp]
    have h := Nat.lt_mul_div_succ M hB
    exact_mod_cast (h.trans_eq (Nat.mul_comm ..))
  have hma : ((M/A : ℕ) : ℝ) ≤ (M : ℝ)/A := by
    rw [le_div_iff₀ hAp]; exact_mod_cast Nat.div_mul_le_self M A
  have hwidth : ((M/A-M/B : ℕ) : ℝ) ≤ (M : ℝ)/A-(M : ℝ)/B+1 := by
    rw [Nat.cast_sub hBA]; linarith
  have hd' : (0 : ℝ) < ((M/B+1 : ℕ) : ℝ) := by positivity
  have hv : ((X/(M/B+1) : ℕ) : ℝ) ≤ (X : ℝ)*B/M := by
    have hle : ((X/(M/B+1) : ℕ) : ℝ) ≤ (X : ℝ)/((M/B+1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hd']; exact_mod_cast Nat.div_mul_le_self X (M/B+1)
    apply hle.trans
    have hswap : (X : ℝ)*B/M = (X : ℝ)/((M : ℝ)/B) := by field_simp
    rw [hswap]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (div_pos hMp hBp)
      ((by push_cast; exact hd.le) : (M : ℝ)/B ≤ ((M/B+1 : ℕ) : ℝ))
  apply (le_trans (by exact_mod_cast moving_quotient_cut_card X M A B hA hB : _ ≤
    ((M/A-M/B : ℕ) : ℝ)*((X/(M/B+1) : ℕ) : ℝ)) ?_)
  exact (mul_le_mul hwidth hv (by positivity) ((Nat.cast_nonneg _).trans hwidth)).trans_eq
    (by field_simp)

theorem moving_top_cut_rate {N a A B : ℕ} (X : ℕ) (hN : 0 < N) (ha : 0 < a) (hA : 0 < A)
    (hAB : A ≤ B) :
    (((Icc 1 X).filter (fun q => a*q*A < N ∧ N ≤ a*q*B)).card : ℝ) ≤
      ((N-1 : ℕ) : ℝ)*((B : ℝ)-A)/((a : ℝ)*A*B)+1 := by
  let m := N-1
  have hB := hA.trans_le hAB
  have h₁ := Nat.mul_pos ha hA
  have h₂ := Nat.mul_pos ha hB
  have hsub : (Icc 1 X).filter (fun q => a*q*A < N ∧ N ≤ a*q*B) ⊆ Ioc (m/(a*B)) (m/(a*A)) := by
    intro q hq
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hq
    rw [show a*q*A = q*(a*A) by ring] at hl
    rw [show a*q*B = q*(a*B) by ring] at hu
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul h₂).mpr (by dsimp [m]; omega),
      (Nat.le_div_iff_mul_le h₁).mpr (by dsimp [m]; omega)⟩
  have hcast : m/(a*B) ≤ m/(a*A) := Nat.div_le_div_left (Nat.mul_le_mul_left a hAB) h₁
  have hhi : ((m/(a*A) : ℕ) : ℝ) ≤ (m : ℝ)/((a*A : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast h₁)]; exact_mod_cast Nat.div_mul_le_self m (a*A)
  have hlo : (m : ℝ)/((a*B : ℕ) : ℝ) < ((m/(a*B) : ℕ) : ℝ)+1 := by
    rw [div_lt_iff₀ (by exact_mod_cast h₂)]
    exact_mod_cast (Nat.lt_mul_div_succ m h₂).trans_eq (Nat.mul_comm ..)
  apply (by exact_mod_cast card_le_card hsub :
    _ ≤ ((Ioc (m/(a*B)) (m/(a*A))).card : ℝ)).trans
  rw [Nat.card_Ioc, Nat.cast_sub hcast]
  calc
    _ ≤ (m : ℝ)/((a*A : ℕ) : ℝ)-(m : ℝ)/((a*B : ℕ) : ℝ)+1 := by linarith
    _ = _ := by change _ = (m : ℝ)*_/(_*_*(B : ℝ))+1; push_cast; field_simp

def levelCost (K : ℕ) : ℝ := ∑ e ∈ Icc 1 (2*K), 1/(e.totient : ℝ)

private theorem blockAllowance_le {M L K k : ℕ} {X T : ℝ} (c : ℕ → ℂ)
    (hK : K ≤ k) (hL : (L : ℝ) ≤ X) (hT : 0 ≤ T) (hc : ∀ n ∈ Ico M (M+L), ‖c n‖ ≤ T) :
    blockAllowance K M L c ≤ levelCost K*(2*T*Real.sqrt X)*Real.sqrt (X+(k : ℝ)^2) := by
  have hX := (Nat.cast_nonneg L (α := ℝ)).trans hL
  have hsum : (∑ n ∈ Ico M (M+L), ‖c n‖^2) ≤ X*T^2 := by
    apply (sum_le_sum (g := fun _ => T^2) (fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hc n hn) 2)).trans
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right hL (sq_nonneg _)
  have hp := mul_le_mul Real.pi_lt_four.le hL (Nat.cast_nonneg _) (by norm_num)
  have hk := pow_le_pow_left₀ (Nat.cast_nonneg K (α := ℝ)) (by exact_mod_cast hK : (K : ℝ) ≤ k) 2
  have hconst : Real.pi*L+((2*K : ℕ) : ℝ)^2 ≤ 4*(X+(k : ℝ)^2) := by
    push_cast; linarith
  have hroot := Real.sqrt_le_sqrt (mul_le_mul hconst hsum (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have he : Real.sqrt (4*(X+(k : ℝ)^2)*(X*T^2)) =
      (2*T*Real.sqrt X)*Real.sqrt (X+(k : ℝ)^2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_mul hX, Real.sqrt_sq hT]
    norm_num; ring
  unfold blockAllowance levelCost
  exact (mul_le_mul_of_nonneg_left (hroot.trans_eq he) (by positivity)).trans_eq (by ring)

/-- In a block with fixed coefficient sequences the two-sided character estimate has
a power saving even at the largest allowable dyadic endpoints. All losses from the
coefficients, the coprimality modulus and the complementary levels are explicit. -/
theorem regime2_fixed_block_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N k l D R K H M L M' L' : ℕ) (T₁ T₂ : ℝ) (c f : ℕ → ℂ)
      (A B : CharMode → CharMode → ℕ) (mask : CharMode → CharMode → ℂ),
      1 ≤ N → 0 < D → 0 < R → K ≤ k → H ≤ l → (L : ℝ) ≤ (N : ℝ)/R → (L' : ℝ) ≤ (N : ℝ)/R →
      ⌊(N : ℝ)^(3/100 : ℝ)⌋₊ < k → ⌊(N : ℝ)^(3/100 : ℝ)⌋₊ < l →
      k.gcd l ≤ ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊ → k.lcm l ≤ R → (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
      0 ≤ T₁ → 0 ≤ T₂ → (∀ n ∈ Ico M (M+L), ‖c n‖ ≤ T₁) → (∀ n ∈ Ico M' (M'+L'), ‖f n‖ ≤ T₂) →
      (∀ u ∈ allModes K, ∀ v ∈ allModes H, ‖mask u v‖ ≤ 1) →
      ‖∑ u ∈ allModes K, ∑ v ∈ allModes H, modeValue c M L u *
        modeValue f M' L' v * (mask u v * periodBlock D R A B u v)‖ ≤
        C * ((D.divisors.card : ℝ)*Real.log (2*(R : ℝ))*levelCost K*levelCost H*T₁*T₂) *
          ((N : ℝ)^2/R)*(N : ℝ)^(-(399/20000 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := full_period_block
  refine ⟨8*C,by positivity,?_⟩
  intro N k l D R K H M L M' L' T₁ T₂ c f A B mask hN hD hR hK hH hL hL' hk hl hg hs hRN hT₁ hT₂ hc hf hm
  let X := (N : ℝ)/R
  let Z := ((D.divisors.card : ℝ)*(C*Real.sqrt (R : ℝ)*Real.log (2*(R : ℝ))))
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  have hX : 0 ≤ X := (div_pos hp hRp).le
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2*R by linarith)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hlev (d : ℕ) : 0 ≤ levelCost d := by unfold levelCost; positivity
  have hK0 := hlev K
  have hH0 := hlev H
  have H₁ := blockAllowance_le c hK hL hT₁ hc
  have H₂ := blockAllowance_le f hH hL' hT₂ hf
  have hbd : 0 ≤ blockAllowance H M' L' f := by unfold blockAllowance; positivity
  have hfact := regime2_sieve_factor hN hk hl hg hs hRN
  change (X+(k : ℝ)^2)*(X+(l : ℝ)^2) ≤ 4*X^2*R*(N : ℝ)^(-(399/10000 : ℝ)) at hfact
  have hsqrt := Real.sqrt_le_sqrt hfact
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by norm_num),Real.sqrt_sq hX] at hsqrt
  have hpow : Real.sqrt ((N : ℝ)^(-(399/10000 : ℝ))) = (N : ℝ)^(-(399/20000 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]; norm_num
  rw [hpow,show Real.sqrt 4 = 2 by norm_num] at hsqrt
  let U := Z*levelCost K*levelCost H*(2*T₁)*(2*T₂)*X
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hscale : Real.sqrt (R : ℝ)*Real.sqrt (R : ℝ)*(X*X) = (N : ℝ)^2/R := by
    rw [Real.mul_self_sqrt hRp.le]
    dsimp only [X]; field_simp
  apply (h D R K H M L M' L' c f A B mask hD hR hm).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left H₁ hZ) H₂ hbd (by positivity)).trans
  calc
    _ = U*(Real.sqrt (X+(k : ℝ)^2)*Real.sqrt (X+(l : ℝ)^2)) := by
      dsimp only [U]; change Z*(_*(2*T₁*Real.sqrt X)*_)*(_*(2*T₂*Real.sqrt X)*_) = _
      linear_combination (Z*levelCost K*levelCost H*4*T₁*T₂*Real.sqrt (X+(k : ℝ)^2)*Real.sqrt (X+(l : ℝ)^2)) *
        (Real.sq_sqrt hX)
    _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt hU
    _ = (8*C)*((D.divisors.card : ℝ)*Real.log (2*(R : ℝ))*levelCost K*levelCost H*T₁*T₂)*
        (Real.sqrt (R : ℝ)*Real.sqrt (R : ℝ)*(X*X))*(N : ℝ)^(-(399/20000 : ℝ)) := by
      dsimp only [U,Z]; ring
    _ = _ := by rw [hscale]

end

end GoldbachDenseDivisors
