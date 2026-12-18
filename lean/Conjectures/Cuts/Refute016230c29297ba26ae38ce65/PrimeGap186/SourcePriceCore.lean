import Conjectures.Cuts.Refute016230c29297ba26ae38ce65.PrimeGap186.JetMarks

section
open PrimeGap186 Polynomial Finset
open scoped Polynomial.Bivariate

namespace Physical186.SourceCertificate
noncomputable section

def RankData.kernel (p : RankData) : ℕ → TwoTags :=
  withUpperProfile (renorm p.fullPalm.poly)

def RankData.coefficient (p : RankData) (e i j : ℕ) : ℝ[X] :=
  PalmSymbols.pick (taggedSeries N p.kernel e) i j

private theorem tagged_coeff (K : ℕ → TwoTags) {n r : ℕ} (hr : r < n) (e : ℕ) :
    (taggedSeries n K e).coeff r =
      K r * algebraMap ℝ TwoTags (g r ^2) * algebraMap ℝ TwoTags (t r)^e := by
  have hh (i:Fin n) : (taggedSeries n K e).coeff i.val =
      K i * algebraMap ℝ TwoTags (g i ^2) * algebraMap ℝ TwoTags (t i)^e := by
    simp only [taggedSeries,Physical186.series,finsetSum_coeff,coeff_C_mul_X_pow,
      Fin.val_inj,Fintype.sum_ite_eq]
  exact hh ⟨r,hr⟩

private theorem marked (p : RankData) (r : ℕ) {i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) :
    ((p.fullPalm.poly r).coeff i).coeff j =
      ((trialMesh:ℝ)/RankData.rawScale)*(p.fullRaw (i+2*j) r:ℝ) := by
  interval_cases i <;> interval_cases j <;>
    simp [Palm.poly,firstMark,RankData.fullPalm,RankData.numericPalm,RankData.fullRaw]

private theorem norm_palm (p : RankData) {i j r e : ℕ} (hr : r < N)
    (hi : i ≤ 1) (hj : j ≤ 1) :
    (p.coefficient e i j).coeff r = (p.fullRaw (i+2*j) r:ℝ)/RankData.rawScale*
      gUpper r^2/zLower*t r^e := by
  rw [RankData.coefficient,PalmSymbols.pick_coeff,tagged_coeff _ hr,
    RankData.kernel,profile_ideal,renorm]
  have hC (x : ℝ) : algebraMap ℝ TwoTags x = C (C x) := by
    rw [IsScalarTower.algebraMap_eq ℝ ℝ[X] TwoTags,Polynomial.algebraMap_eq,Polynomial.algebraMap_eq]
    rfl
  rw [← map_pow,hC,hC,coeff_mul_C,coeff_mul_C,coeff_mul_C,coeff_mul_C]
  simp only [AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,marked p r hi hj]
  field_simp [mesh_pos.ne',zLower_pos.ne']

theorem RankData.coefficient_agree (p : RankData) (e i j : ℕ) (hi : i≤1) (hj : j≤1) :
    Agree N (p.coefficient e i j) (p.fullFeed e (i+2*j)) := by
  intro r hr
  rw [norm_palm p hr hi hj,RankData.fullFeed,angular_coeff hr,zero_add]

end
end Physical186.SourceCertificate
end


section
open PrimeGap186 Polynomial Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
noncomputable section


set_option maxRecDepth 8192 in
def RankData.erasedDensity (p : RankData) (W : ℕ → ℝ) (k r : ℕ) : ℝ :=
  ∑ a ∈ range N, if r+a<N then W (r+a)*(p.fullRaw k a:ℝ)/RankData.rawScale else 0

set_option maxRecDepth 8192 in
def RankData.outerRadial (p : RankData) (W : ℕ → ℝ) (s : Fin 3) (σ : Multiset ℕ) (k r : ℕ) : ℝ :=
  facePrice r * p.erasedDensity W (3-k) r * faceMerged s σ r

set_option maxRecDepth 8192 in
def rankSelect (x : TwoTags) (k : ℕ) : ℝ := (x.coeff (k % 2)).coeff (k/2)

set_option maxRecDepth 8192 in
private theorem select_mul (x y : TwoTags) :
    bothTags (x*y) = ∑ k ∈ range 4, rankSelect x (3-k)*rankSelect y k := by
  change ((x*y).coeff 1).coeff 1 = _
  rw [mul_coeff_one,coeff_add,mul_coeff_one,mul_coeff_one]
  simp [rankSelect,Finset.sum_range_succ]
  ring

set_option maxRecDepth 8192 in
private theorem erasedMesh_select (p : RankData) (a : ℕ) (k : ℕ) (hk : k < 4) :
    rankSelect (erasedMesh p.fullPalm.poly a) k = (p.fullRaw k a:ℝ)/RankData.rawScale := by
  unfold rankSelect erasedMesh
  rw [AddMonoidAlgebra.coeff_smul_apply,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
  interval_cases k <;>
    simp [Palm.poly,firstMark,RankData.fullPalm,RankData.numericPalm,RankData.fullRaw] <;>
    field_simp [mesh_pos.ne']

set_option maxRecDepth 8192 in
private theorem reverse_selected {n : ℕ} (K : ℕ → TwoTags) (W : ℕ → ℝ) (k r : ℕ) :
    rankSelect (reverseSum n K W r) k =
      ∑ a : Fin n, if r+a.val<n then W (r+a.val)*rankSelect (K a) k else 0 := by
  unfold rankSelect reverseSum
  simp only [finsetSum_coeff]
  refine sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [AddMonoidAlgebra.coeff_smul_apply,AddMonoidAlgebra.coeff_smul_apply]
    rfl
  · simp

set_option maxRecDepth 8192 in
theorem RankData.reverse_select (p : RankData) (W : ℕ → ℝ) (k r : ℕ) (hk : k<4) :
    rankSelect (reverseSum N (erasedMesh p.fullPalm.poly) W r) k = p.erasedDensity W k r := by
  rw [reverse_selected,erasedDensity,← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun a _ => by rw [erasedMesh_select p a k hk,mul_div_assoc]

set_option maxRecDepth 8192 in
theorem RankData.readErased_weights (p : RankData) (W : ℕ → ℝ) (r : ℕ) (v : TwoTags) :
    erasedRead p.fullPalm.poly W bothTags r v =
      ∑ k ∈ range 4, (facePrice r * p.erasedDensity W (3-k) r) * rankSelect v k := by
  unfold erasedRead readErased
  simp only [LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
  have eqmul (x y : TwoTags) : (LinearMap.mul ℝ TwoTags x) y = x*y := rfl
  rw [eqmul]
  rw [select_mul,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have h := mem_range.mp hk
  rw [p.reverse_select W (3-k) r (by omega)]
  ring

end
end Physical186.SourceCertificate
end


section
open PrimeGap186 Polynomial Finset PrimeGap186.PhysicalIntegralBridge
open scoped BigOperators

namespace Physical186.SourceCertificate
noncomputable section

variable {b : Fin 6} {q : ℕ}

def rankMaskFirst (b : Fin 6) (d : ℕ) : ℕ :=
  (((⌊(physicalSourceGroup b).lowerRadius / trialMesh⌋ : ℤ)-d+1)).toNat

def rankMaskEnd (b : Fin 6) : ℕ :=
  min ((if b.val < 2 then 98263 else if b.val < 4 then 89524 else 89914)+1)
    (((⌊(physicalSourceGroup b).upperRadius / trialMesh⌋ : ℤ)+1).toNat)

set_option maxRecDepth 8192 in
theorem binaryMask_eq (hq : q < physicalSourceRowCount b) (hk : physicalSourceComponentKind b q ≠ 0)
    (r : ℕ) {d : ℕ} : physicalSourceRadialMask b q d r =
      if rankMaskFirst b d ≤ r ∧ r < rankMaskEnd b then 1 else 0 := by
  unfold physicalSourceRadialMask rankMaskFirst rankMaskEnd
  simp only [hk,ite_false,hq,true_and,lt_min_iff]
  congr 1
  apply propext
  constructor <;> intro H <;> omega

theorem rankMask_eq (hq : q < physicalSourceRowCount b) (hk : physicalSourceComponentKind b q = 1)
    (r : ℕ) {d : ℕ} : physicalSourceRadialMask b q d r =
      if rankMaskFirst b d ≤ r ∧ r < rankMaskEnd b then 1 else 0 :=
  binaryMask_eq hq (hk ▸ one_ne_zero) r

def maskedInnerWeight (b : Fin 6) (q : ℕ) (s : Fin 3) (u v : Basis) (stride r : ℕ) : ℝ :=
  physicalSourceRadialMask b q 39 r * stride *
    ((prefixCoeff s r u/(trialMesh:ℝ))*(prefixCoeff s r v/(trialMesh:ℝ)))

def rankInnerPair (first len lo hi cap stride : ℕ) (s : Fin 3) (u v : Basis) :=
  let a := max first lo
  let z := min (first+len) hi
  padWeight (first+len-z) lanes (rawFaceWeight a (z-a) cap stride s u v)

set_option maxRecDepth 8192 in
theorem binaryInnerPair_sound (hq : q < physicalSourceRowCount b) (hk : physicalSourceComponentKind b q ≠ 0)
    (s : Fin 3) (u v : Basis) {first len cap stride : ℕ} (hn : first+len ≤ N)
    (hc : stride*2^194 ≤ cap) (ht : stride ≤ 2^22)
    (h : max first (rankMaskFirst b 39) ≤ min (first+len) (rankMaskEnd b)) :
    WeightSound lanes 108 len (fun i => maskedInnerWeight b q s u v stride (first+i.val))
      (rankInnerPair first len (rankMaskFirst b 39) (rankMaskEnd b) cap stride s u v) := by
  let a := max first (rankMaskFirst b 39)
  let z := min (first+len) (rankMaskEnd b)
  have ha : first ≤ a := le_max_left ..
  have hz : z ≤ first+len := min_le_left ..
  have hf : a-first+(z-a)+(first+len-z)=len := by omega
  have hN : a+(z-a) ≤ N := by omega
  have padded : WeightSound lanes 108 (a-first+(z-a)+(first+len-z))
      (fun i => maskedInnerWeight b q s u v stride (first+i.val))
      (padWeight (first+len-z) lanes (rawFaceWeight a (z-a) cap stride s u v)) := by
    apply padWeight_sound (rawFaceWeight_sound s u v hN hc ht)
    · intro i
      have h₀ : rankMaskFirst b 39 ≤ first+(a-first+i.val) :=
        (le_max_right first (rankMaskFirst b 39)).trans (by omega)
      have h₁ : first+(a-first+i.val) < rankMaskEnd b :=
        (show first+(a-first+i.val) < z by have := i.isLt; omega).trans_le (min_le_right ..)
      unfold maskedInnerWeight
      rw [binaryMask_eq hq hk,ite_eq_left ⟨h₀,h₁⟩,one_mul,show first+(a-first+i.val)=a+i.val by omega]
    · intro i hi
      unfold maskedInnerWeight
      have hneg : ¬(rankMaskFirst b 39 ≤ first+i.val ∧ first+i.val < rankMaskEnd b) := by
        intro h₀
        have hi' := i.isLt
        dsimp [a,z] at hi h ha hz
        omega
      rw [binaryMask_eq hq hk,ite_eq_right hneg,zero_mul,zero_mul]
  rw [hf] at padded
  exact padded

theorem rankInnerPair_sound (hq : q < physicalSourceRowCount b) (hk : physicalSourceComponentKind b q = 1)
    (s : Fin 3) (u v : Basis) {first len cap stride : ℕ} (hn : first+len ≤ N)
    (hc : stride*2^194 ≤ cap) (ht : stride ≤ 2^22)
    (h : max first (rankMaskFirst b 39) ≤ min (first+len) (rankMaskEnd b)) :
    WeightSound lanes 108 len (fun i => maskedInnerWeight b q s u v stride (first+i.val))
      (rankInnerPair first len (rankMaskFirst b 39) (rankMaskEnd b) cap stride s u v) :=
  binaryInnerPair_sound hq (hk ▸ one_ne_zero) s u v hn hc ht h

end
end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset PrimeGap186.PhysicalIntegralBridge
open scoped BigOperators

namespace Physical186.SourceCertificate
noncomputable section

set_option maxRecDepth 8192 in
def rankRootValue (b : Fin 6) (q : ℕ) (σ : Multiset ℕ) (r : ℕ) : ℝ :=
  physicalSourceRadialMask b q 40 r*mergedWeight (outerTable r) σ

set_option maxRecDepth 8192 in
def rankRootPairWeight (b : Fin 6) (σ : Multiset ℕ) (bits first len cap : ℕ) : SignedWeight :=
  let lo := max first (rankMaskFirst b 40)
  let hi := min (first+len) (rankMaskEnd b)
  padWeight (first+len-hi) lanes (packedWeight lanes bits lo (hi-lo) cap
    (rootWeight (fun _ => 1) σ))

set_option maxRecDepth 8192 in
private theorem coefficient_bound (s : Basis) (d : Fin 7) : (trialCoefficientInteger s d).natAbs ≤ 2^63 := by
  fin_cases s <;> fin_cases d <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem arg_bound (r : ℕ) (hr : r < N) :
    |(((r:ℝ)+20)*(trialMesh:ℝ)-9/10)| ≤ 1 := by
  have h₁ : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have h₂ : (r:ℝ) ≤ 98263 := by exact_mod_cast (Nat.le_of_lt_succ hr)
  norm_num [trialMesh]
  exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂])

set_option maxRecDepth 8192 in
private theorem radialRat_bound (u : Basis) {r : ℕ} (hr : r<N) : |(radialRat u r:ℝ)| ≤ (2:ℝ)^34 := by
  rw [radialRat]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 7, (2:ℝ)^63/10000000000 := by
      refine sum_le_sum fun i _ => ?_
      have hc : |(trialCoefficientInteger u i:ℝ)| ≤ (2:ℝ)^63 := by
        rw [← Int.cast_abs,Int.abs_eq_natAbs]
        exact_mod_cast (coefficient_bound u i)
      have hp : |((↑(radialArg r):ℝ)) ^ i.val| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (by simpa [radialArg] using arg_bound r hr)
      rw [abs_mul,abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤10000000000)]
      calc
        _ ≤ ((2:ℝ)^63/10000000000)*1 := mul_le_mul
          (div_le_div_of_nonneg_right hc (by positivity)) hp (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    _ ≤ _ := by norm_num

set_option maxRecDepth 8192 in
private theorem root_bounds (σ : Multiset ℕ) {r : ℕ} (hr : r<N) :
    |(rootWeight (fun _ => 1) σ r:ℝ)| ≤ (2:ℝ)^75 := by
  unfold rootWeight
  simp only [one_mul,Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Basis × Basis, (2:ℝ)^68 := by
      refine sum_le_sum fun u _ => ?_
      split_ifs
      · rw [Rat.cast_mul,abs_mul,show (68:ℕ)=34+34 by decide,pow_add]
        exact mul_le_mul (radialRat_bound _ hr) (radialRat_bound _ hr) (abs_nonneg _) (by positivity)
      · positivity
    _ ≤ _ := by simp [Fintype.card_prod]; norm_num

set_option maxRecDepth 8192 in
theorem rounded_root_bound (bits : ℕ) (σ : Multiset ℕ) {r : ℕ} (hr : r<N) :
    positiveDigit bits (rootWeight (fun _ => 1) σ r) ≤ 2^(bits+76) ∧
    negativeDigit bits (rootWeight (fun _ => 1) σ r) ≤ 2^(bits+76) := by
  have h := abs_le.mp (root_bounds σ hr)
  let y := ((2^bits:ℕ):ℚ)*rootWeight (fun _ => 1) σ r
  let z := Int.ceil y
  have hy₁ := Int.le_ceil y
  have hy₂ := Int.ceil_lt_add_one y
  have hz₁ : (y:ℝ) ≤ (z:ℝ) := by exact_mod_cast hy₁
  have hz₂ : (z:ℝ) < (y:ℝ)+1 := by exact_mod_cast hy₂
  have hy : (y:ℝ) = (2:ℝ)^bits*(rootWeight (fun _ => 1) σ r:ℝ) := by
    unfold y
    rw [Rat.cast_mul]
    push_cast
    rfl
  have H₁ : -((2:ℝ)^(bits+75)) ≤ (y:ℝ) := by
    have hm := mul_le_mul_of_nonneg_left h.1 (by positivity : (0:ℝ)≤2^bits)
    simpa only [hy,mul_neg,← pow_add] using hm
  have H₂ : (y:ℝ) ≤ (2:ℝ)^(bits+75) := by
    have hm := mul_le_mul_of_nonneg_left h.2 (by positivity : (0:ℝ)≤2^bits)
    simpa only [hy,← pow_add] using hm
  have hpow : (1:ℝ) ≤ 2^(bits+75) := one_le_pow₀ (by norm_num)
  have hrp : (2:ℝ)^(bits+75)+1 ≤ 2^(bits+76) := by
    calc
      _ ≤ (2:ℝ)^(bits+75)+(2:ℝ)^(bits+75) := add_le_add le_rfl hpow
      _ = (2:ℝ)^(bits+75)*2 := (mul_two _).symm
      _ = _ := (pow_succ (2:ℝ) (bits+75)).symm
  have hrn : (2:ℝ)^(bits+75) ≤ 2^(bits+76) := (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1)).trans hrp
  have hQ : (y:ℝ)+1 ≤ 2^(bits+75)+1 := by linarith only [H₂]
  have hp : z ≤ (2:ℤ)^(bits+76) := by
    exact_mod_cast (show (z:ℝ) ≤ 2^(bits+76) from hz₂.le.trans (hQ.trans hrp))
  have hn : -z ≤ (2:ℤ)^(bits+76) := by
    exact_mod_cast (show -(z:ℝ) ≤ 2^(bits+76) from (neg_le_neg (H₁.trans hz₁)).trans (by simpa using hrn))
  exact ⟨Int.toNat_le.mpr (by exact_mod_cast hp),Int.toNat_le.mpr (by exact_mod_cast hn)⟩

set_option maxRecDepth 8192 in
theorem rootSmallWeight_sound (bits : ℕ) (hb : bits≤144) (σ : Multiset ℕ) {lo len : ℕ} (hn : lo+len≤N) :
    WeightSound lanes bits len (fun i => (rootWeight (fun _ => 1) σ (lo+i.val):ℝ))
      (packedWeight lanes bits lo len (2^(bits+75)) (rootWeight (fun _ => 1) σ)) := by
  have H (f : ℕ → ℕ) (h : ∀ i<len, f i ≤ 2^(bits+76)) : ∑ i ∈ range len, f i < 2^lanes-1 := by
    calc
      _ ≤ ∑ _ ∈ range len, 2^(bits+76) := sum_le_sum fun i hi => h i (mem_range.mp hi)
      _ = len*2^(bits+76) := by simp
      _ ≤ N*2^220 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      _ < _ := by decide +kernel
  apply packedWeight_sound
  · exact H _ fun i hi => (rounded_root_bound bits σ (r:=lo+(len-1-i)) (by omega)).1
  · exact H _ fun i hi => (rounded_root_bound bits σ (r:=lo+(len-1-i)) (by omega)).2
  · intro i hi
    have h := (abs_le.mp (root_bounds σ (r:=lo+i) (by omega))).2
    refine h.trans_eq ?_
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_comm, mul_div_assoc,div_self (by positivity : (2:ℝ)^bits≠0),mul_one]

set_option maxRecDepth 8192 in
theorem rankRootSmallWeight_sound (σ : Multiset ℕ) {lo len : ℕ} (hn : lo+len≤N) :
    WeightSound lanes 144 len (fun i => (rootWeight (fun _ => 1) σ (lo+i.val):ℝ))
      (packedWeight lanes 144 lo len (2^219) (rootWeight (fun _ => 1) σ)) :=
  rootSmallWeight_sound 144 le_rfl σ hn

set_option maxRecDepth 8192 in
theorem rankRootPairWeight_sound {b : Fin 6} {q : ℕ} (hq : q < physicalSourceRowCount b)
    (hk : physicalSourceComponentKind b q ≠ 0) (σ : Multiset ℕ) {bits first len cap : ℕ}
    (hl : max first (rankMaskFirst b 40) ≤ min (first+len) (rankMaskEnd b))
    (hSound :
      let lo := max first (rankMaskFirst b 40)
      let hi := min (first+len) (rankMaskEnd b)
      WeightSound lanes bits (hi-lo) (fun i => (rootWeight (fun _ => 1) σ (lo+i.val):ℝ))
        (packedWeight lanes bits lo (hi-lo) cap (rootWeight (fun _ => 1) σ))) :
    WeightSound lanes bits len (fun i => rankRootValue b q σ (first+i.val))
      (rankRootPairWeight b σ bits first len cap) := by
  let lo := max first (rankMaskFirst b 40)
  let hi := min (first+len) (rankMaskEnd b)
  have hlo : first ≤ lo := le_max_left ..
  have hhi : hi ≤ first+len := min_le_left ..
  have hstart : rankMaskFirst b 40 ≤ lo := le_max_right ..
  have hlen : lo-first+(hi-lo)+(first+len-hi)=len := by omega
  have H : WeightSound lanes bits (lo-first+(hi-lo)+(first+len-hi))
      (fun i => rankRootValue b q σ (first+i.val))
      (padWeight (first+len-hi) lanes (packedWeight lanes bits lo (hi-lo) cap (rootWeight (fun _ => 1) σ))) := by
    apply padWeight_sound hSound
    · intro i
      unfold rankRootValue
      have h₀ : rankMaskFirst b 40 ≤ first+(lo-first+i.val) := hstart.trans (by omega)
      have h₁ : first+(lo-first+i.val) < rankMaskEnd b :=
        (show first+(lo-first+i.val) < hi by have := i.isLt; omega).trans_le (min_le_right ..)
      rw [binaryMask_eq hq hk,ite_eq_left ⟨h₀,h₁⟩,one_mul,rootWeight_eq,Rat.cast_one,one_mul]
      rw [show first+(lo-first+i.val)=lo+i.val by omega]
    · intro i hi₀
      unfold rankRootValue
      have hneg : ¬(rankMaskFirst b 40≤first+i.val ∧ first+i.val<rankMaskEnd b) := by
        intro hb
        have hf := i.isLt
        dsimp [lo,hi] at hi₀ hl
        omega
      rw [binaryMask_eq hq hk,ite_eq_right hneg,zero_mul]
  rw [hlen] at H
  exact H

set_option maxRecDepth 8192 in
theorem rankRootWeight_sound {b : Fin 6} {q : ℕ} (hq : q < physicalSourceRowCount b)
    (hk : physicalSourceComponentKind b q ≠ 0) (σ : Multiset ℕ) {first len : ℕ}
    (hn : first+len≤N) (hl : max first (rankMaskFirst b 40) ≤ min (first+len) (rankMaskEnd b)) :
    WeightSound lanes 144 len (fun i => rankRootValue b q σ (first+i.val))
      (rankRootPairWeight b σ 144 first len (2^219)) := by
  apply rankRootPairWeight_sound hq hk σ hl
  exact rankRootSmallWeight_sound σ (by omega)

end
end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset Polynomial

namespace Physical186.SourceCertificate
noncomputable section

private theorem full_product_nonneg (p : RankData) {d : ℕ} (j : Fin d → ℕ) :
    0 ≤ bothTags (productAt p.fullPalm.poly j) := by
  apply palm_nonneg
  intro i
  unfold RankData.fullPalm RankData.numericPalm
  dsimp only
  have H (k : ℕ) : 0 ≤ (trialMesh:ℝ)/RankData.rawScale * (p.fullRaw k (j i):ℝ) :=
    mul_nonneg (div_nonneg mesh_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact ⟨H 0,H 1,H 2,H 3⟩

theorem rank_fast_outer {b : Fin 6} {q : ℕ} (hk : physicalSourceComponentKind b q = 1)
    {p : RankData} (hp : p.Ready (rankBand hk)) (hord : 1<p.order) :
    let W := physicalSourceRadialMask b q 40
    (outerAmounts b q).1 ≤ 40*contraction N 40 p.kernel (readWeighted W bothTags) outerTable ∧
    (outerAmounts b q).2 ≤ (40/zLower)*faceContraction N p.kernel (erasedRead p.fullPalm.poly W bothTags) b := by
  intro W
  obtain ⟨h₁,h₂⟩ := rank_outer_transfer hk (fastRank_comparison hk hp hord)
  have hn (j : Fin 40 → ℕ) (_ : total j<N) : 0 ≤ W (total j)*bothTags (productAt p.fullPalm.poly j) :=
    mul_nonneg (mask_nonneg b q 40 _) (full_product_nonneg p j)
  exact ⟨h₁.trans (root_from_upperProfile _ _ _ hn),h₂.trans (outer_from_upperProfile b _ _ _ hn)⟩

theorem rank_fast_inner {b : Fin 6} {q : ℕ} (hk : physicalSourceComponentKind b q = 1)
    {p : RankData} (hp : p.Ready (rankBand hk)) (hord : 1<p.order) :
    let W := physicalSourceRadialMask b q 39
    innerAmount b q ≤ (40/((trialMesh:ℝ)*zLower))*faceContraction N p.kernel (readWeighted W bothTags) b := by
  intro W
  have h := rank_inner_transfer hk (fastRank_comparison hk hp hord)
  have hn (j : Fin 39 → ℕ) (_ : total j<N) : 0 ≤ W (total j)*bothTags (productAt p.fullPalm.poly j) :=
    mul_nonneg (mask_nonneg b q 39 _) (full_product_nonneg p j)
  exact h.trans (inner_from_upperProfile b _ _ _ hn)

end
end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

set_option maxRecDepth 8192 in
noncomputable def RankData.packedRaw (p : RankData) (k : ℕ) : ℕ :=
  Swift.baseFast p (p.fastFields (N+1)) (min k 3) 0 N

set_option maxRecDepth 8192 in
def forwardWindow (lo hi : ℕ) : ℕ :=
  DickmanNat.rep lanes (hi-lo) <<< (lanes*lo)

set_option maxRecDepth 8192 in
noncomputable def RankData.erasedPacked (p : RankData) (k lo hi : ℕ) : ℕ :=
  correlate lanes N (forwardWindow lo hi) (revResize lanes lanes 17 N (p.packedRaw k))

set_option maxRecDepth 8192 in
private theorem rep_ones (n : ℕ) : DickmanNat.rep lanes n = pack (2^lanes) n (fun _ => 1) := by
  rw [← mul_one (DickmanNat.rep lanes n),DickmanNat.rep_eq_pack (by decide : 0<lanes),
    DickmanNat.pack_eq_packedNat]

set_option maxRecDepth 8192 in
private theorem forwardWindow_get (lo hi i : ℕ) :
    get lanes (forwardWindow lo hi) i = if lo ≤ i ∧ i < hi then 1 else 0 := by
  unfold forwardWindow
  rw [get_shifted,rep_ones]
  by_cases ha : lo ≤ i
  · rw [ite_eq_left ha]
    by_cases hb : i < hi
    · rw [ite_eq_left ⟨ha,hb⟩,get_pack (by omega) _ (fun _ _ => by decide)]
    · rw [ite_eq_right (fun hh => hb hh.2),get_eq_div_mod]
      have hs : hi-lo ≤ i-lo := by omega
      have ht : pack (2^lanes) (hi-lo) (fun _ => 1) < (2^lanes)^(i-lo) :=
        (pack_lt _ (fun _ _ => by decide)).trans_le (Nat.pow_le_pow_right (Nat.two_pow_pos _) hs)
      rw [Nat.div_eq_of_lt ht,Nat.zero_mod]
  · rw [ite_eq_right ha,ite_eq_right (fun h => ha h.1)]

set_option maxRecDepth 8192 in
private theorem forwardWindow_fits {lo hi : ℕ} (hl : lo ≤ hi) (h : hi≤N) : forwardWindow lo hi < (2^lanes)^N := by
  unfold forwardWindow
  rw [Nat.shiftLeft_eq,rep_ones]
  have hp : pack (2^lanes) (hi-lo) (fun _ => 1) < (2^lanes)^(hi-lo) := pack_lt _ fun _ _ => by decide
  refine (Nat.mul_lt_mul_of_pos_right hp (by positivity)).trans_le ?_
  rw [pow_mul,← pow_add,Nat.sub_add_cancel hl]
  exact Nat.pow_le_pow_right (Nat.two_pow_pos _) h

set_option maxRecDepth 8192 in
theorem RankData.fullRaw_le {p : RankData} {B : RankBand} (h : p.Ready B)
    (hp : 1<p.order) (k : ℕ) {j : ℕ} (hj : j<N) : p.fullRaw k j ≤ RankData.rawScale := by
  have he := p.rawPrefix_agree k (Nat.zero_le j) hj
  rw [← he,Nat.sub_zero]
  exact rankRaw_capacity h hp k 0 N (by simp) (by simpa using hj)

set_option maxRecDepth 8192 in
theorem RankData.packedRaw_eq {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1<p.order) (k : ℕ) :
    p.packedRaw k = pack (2^lanes) N (p.fullRaw k) := by
  have hb : p.bUp≤N := h.bSmall.2.trans (by decide)
  have hab : p.aDown≤p.bUp := by
    have he := h.lower.trans (h.ordered.trans h.upper)
    exact_mod_cast (le_of_mul_le_mul_right he (Rat.cast_pos.mp mesh_pos))
  have hsame (j : ℕ) : p.fullRaw (min k 3) j = p.fullRaw k j := by
    by_cases he : k≤3
    · rw [min_eq_left he]
    · rw [min_eq_right (by omega : 3≤k)]
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3≤k)
      rw [add_comm 3]
      rfl
  rw [RankData.packedRaw,Swift.baseFast_eq h hp (by omega : 0+N≤N)
    hb ((hab.trans hb).trans (by omega)) (min_le_right ..),pack,pack]
  refine sum_congr rfl fun j hj => ?_
  simp only [zero_add]
  rw [← hsame j]
  have he := p.rawPrefix_agree (min k 3) (Nat.zero_le j) (mem_range.mp hj)
  simpa only [Nat.sub_zero] using congrArg (· * (2^lanes)^j) he

set_option maxRecDepth 8192 in
theorem RankData.erasedPacked_get {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1<p.order)
    (k : ℕ) {lo hi r : ℕ} (hl : lo ≤ hi) (hh : hi≤N) (hr : r<N) :
    let W (x : ℕ) : ℝ := if lo≤x ∧ x<hi then 1 else 0
    (get lanes (p.erasedPacked k lo hi) r:ℝ)/RankData.rawScale = p.erasedDensity W k r := by
  have hd (i : ℕ) (hi : i<N) : p.fullRaw k i < 2^lanes :=
    (RankData.fullRaw_le h hp k hi).trans_lt (by decide)
  have hrev := revResize_eq (by rfl : lanes ≤ lanes) (by decide : N≤2^17)
    (x := p.packedRaw k) (fun _ _ => get_lt ..)
  have hraw (i : ℕ) (hi : i<N) : get lanes (p.packedRaw k) i = p.fullRaw k i := by
    rw [p.packedRaw_eq h hp,get_pack hi _ hd]
  have hrr (i : ℕ) (hi : i<N) : get lanes (revResize lanes lanes 17 N (p.packedRaw k)) i =
      p.fullRaw k (N-1-i) := by
    rw [hrev,mirror,get_pack hi _ (fun _ _ => get_lt ..),hraw _ (by omega)]
  have hR : ∀ i<N, get lanes (forwardWindow lo hi) i ≤ 1 := by
    intro i _
    rw [forwardWindow_get]
    split <;> decide
  unfold RankData.erasedPacked
  rw [correlate_get (by decide) hr (forwardWindow_fits hl hh)
    (by rw [hrev,mirror]; exact pack_lt _ (fun _ _ => get_lt ..))]
  · intro W
    unfold RankData.erasedDensity
    rw [Nat.cast_sum,sum_div]
    refine sum_congr rfl fun a ha => ?_
    split_ifs with h₁
    · have ha' := mem_range.mp ha
      rw [hrr _ (by omega),show N-1-(N-1-a)=a by omega]
      rw [forwardWindow_get]
      dsimp only [W]
      split_ifs <;> simp
    · simp
  · have hA : ∑ i ∈ range N, get lanes (forwardWindow lo hi) i ≤ N := by
      simpa using sum_le_sum (s := range N) fun i hi => hR i (mem_range.mp hi)
    have hB : ∑ i ∈ range N, get lanes (revResize lanes lanes 17 N (p.packedRaw k)) i ≤
        N*RankData.rawScale := by
      have h0 : ∑ i ∈ range N, get lanes (revResize lanes lanes 17 N (p.packedRaw k)) i ≤
          ∑ _ ∈ range N, RankData.rawScale := by
        refine sum_le_sum fun i hi => ?_
        have hh := mem_range.mp hi
        rw [hrr i hh]
        exact RankData.fullRaw_le h hp k (by omega)
      simpa [Nat.mul_comm] using h0
    exact (Nat.mul_le_mul hA hB).trans_lt (by decide +kernel)

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

def memoMark {α : Type*} (f : ℕ → α) (k : ℕ) :=
  if k=0 then f 0 else if k=1 then f 1 else if k=2 then f 2 else if k=3 then f 3 else f k

theorem memoMark_eq {α : Type*} (f : ℕ → α) (k : ℕ) : memoMark f k = f k := by
  unfold memoMark
  split_ifs <;> simp_all


noncomputable def RankData.outerFactor (p : RankData) (k lo hi first len : ℕ) : ℕ :=
  memoMark (fun i =>
    let v := pricedFields lanes (p.erasedPacked i lo hi)
    revResize lanes lanes (len.log2+1) len (v >>> (lanes*first))) k

noncomputable def RankData.outerPair (p : RankData) (k lo hi first len cap stride : ℕ)
    (s : Fin 3) (u v : Basis) : SignedWeight :=
  let factor := p.outerFactor (3-k) lo hi first len
  let z := rawFaceWeight first len cap stride s u v
  multiplyWeight lanes len factor (10^10*N*RankData.rawScale) z

theorem erasedPacked_bound {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1<p.order)
    (k : ℕ) {lo hi r : ℕ} (hl : lo≤hi) (hh : hi≤N) (hr : r<N) :
    get lanes (p.erasedPacked k lo hi) r ≤ N*RankData.rawScale := by
  let W (x : ℕ) : ℝ := if lo≤x ∧ x<hi then 1 else 0
  have h₀ : p.erasedDensity W k r ≤ N := by
    unfold RankData.erasedDensity
    calc
      _ ≤ ∑ _ ∈ range N, (1:ℝ) := by
        refine sum_le_sum fun a ha => ?_
        have ha' := mem_range.mp ha
        split_ifs with hi'
        · by_cases ho : lo≤r+a ∧ r+a<hi
          · rw [show W (r+a)=1 by exact ite_eq_left ho,one_mul]
            have hs : 0 < (RankData.rawScale:ℝ) := Nat.cast_pos.mpr (by decide)
            exact (div_le_one hs).mpr (Nat.cast_le.mpr (p.fullRaw_le h hp k ha'))
          · simp [W,ho]
        · exact zero_le_one
      _ = _ := by simp
  have hx := p.erasedPacked_get h hp k hl hh hr
  have hs : 0 < (RankData.rawScale:ℝ) := Nat.cast_pos.mpr (by decide)
  rw [← hx,div_le_iff₀ hs,← Nat.cast_mul] at h₀
  exact_mod_cast h₀

set_option maxRecDepth 8192 in
theorem RankData.outerFactor_get {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1<p.order)
    (k : ℕ) {lo hi first len i : ℕ} (hl : lo≤hi) (hh : hi≤N) (hN : first+len ≤ N) (hj : i<len) :
    get lanes (p.outerFactor k lo hi first len) i =
      priceNum (first+(len-1-i))*get lanes (p.erasedPacked k lo hi) (first+(len-1-i)) := by
  have hn : len ≤ 2^17 := (Nat.le_add_left len first).trans (hN.trans (by decide))
  have hfit (j : ℕ) (hj : j<N) :
      priceNum j*get lanes (p.erasedPacked k lo hi) j < 2^lanes :=
    (Nat.mul_le_mul (priceNum_le _) (erasedPacked_bound h hp k hl hh hj)).trans_lt (by decide +kernel)
  rw [RankData.outerFactor,memoMark_eq]
  dsimp only
  rw [get_revResize le_rfl (Nat.lt_log2_self.le) (fun _ _ => get_lt ..) hj,
    get_shiftRight,pricedFields_get (by omega) hfit]

set_option maxRecDepth 8192 in
theorem RankData.outerPair_sound {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1<p.order)
    (k : ℕ) (s : Fin 3) (u v : Basis) {lo hi first len cap stride : ℕ}
    (hl : lo≤hi) (hh : hi≤N) (hN : first+len≤N) (hc : stride*2^194≤cap) (ht : stride≤2^10) :
    let W (x : ℕ) : ℝ := if lo≤x ∧ x<hi then 1 else 0
    WeightSound lanes 300 len (fun i =>
      (10^10 * facePrice (first+i.val)*p.erasedDensity W (3-k) (first+i.val)) *
        (stride * ((prefixCoeff s (first+i.val) u/(trialMesh:ℝ)) * (prefixCoeff s (first+i.val) v/(trialMesh:ℝ)))))
      (p.outerPair k lo hi first len cap stride s u v) := by
  intro W
  have hn : len ≤ 2^17 := (Nat.le_add_left len first).trans (hN.trans (by decide))
  have hz := rawFaceWeight_sound s u v hN hc (ht.trans (by decide : 2^10≤2^22))
  have hroom := rawFaceWeight_room (cap := cap) s u v hN ht
  have hf (i : ℕ) (hj : i<len) : get lanes (p.outerFactor (3-k) lo hi first len) i ≤
      10^10*N*RankData.rawScale := by
    rw [p.outerFactor_get h hp _ hl hh hN hj,mul_assoc]
    exact Nat.mul_le_mul (priceNum_le _) (erasedPacked_bound h hp _ hl hh (by omega))
  have H := multiplyWeight_sound (d := 192) hz hn _ (fun i hi => (hroom i hi).1)
    (fun i hi => (hroom i hi).2) hf (by decide +kernel)
  have HR : (RankData.rawScale:ℝ) = 2^192 := by
    exact_mod_cast (show RankData.rawScale=2^192 by decide)
  have he (i : Fin len) :
      ((get lanes (p.outerFactor (3-k) lo hi first len) (len-1-i.val):ℝ)/2^192) =
        10^10*facePrice (first+i.val)*p.erasedDensity W (3-k) (first+i.val) := by
    have hj : len-1-i.val < len := by have := i.isLt;omega
    have hrev : len-1-(len-1-i.val)=i.val := by have := i.isLt;omega
    have h₀ := p.erasedPacked_get h hp (3-k) hl hh (r := first+i.val) (by have := i.isLt;omega)
    rw [p.outerFactor_get h hp _ hl hh hN hj,hrev,Nat.cast_mul,priceNum_eq,mul_div_assoc,← HR]
    rw [h₀]
  unfold RankData.outerPair
  convert H using 2
  rename_i i
  rw [he,mul_comm]

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset

namespace Physical186.SourceCertificate
open PackedNat

noncomputable def RankData.outerWeight (p : RankData) (k lo hi first len cap stride : ℕ)
    (s : Fin 3) (u v : Basis) : SignedWeight :=
  roundedWeight lanes len 136 (p.outerPair k lo hi first len cap stride s u v)

set_option maxRecDepth 8192 in
theorem RankData.outerWeight_sound {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1<p.order)
    (k : ℕ) (s : Fin 3) (u v : Basis) {lo hi first len cap stride : ℕ}
    (hl : lo≤hi) (hh : hi≤N) (hN : first+len≤N) (hc : stride*2^194≤cap) (ht : stride≤2^10)
    (hm : (p.outerPair k lo hi first len cap stride s u v).positiveMass < 2^479)
    (hn : (p.outerPair k lo hi first len cap stride s u v).negativeMass < 2^479) :
    let W (x : ℕ) : ℝ := if lo≤x ∧ x<hi then 1 else 0
    WeightSound lanes 164 len (fun i =>
      (10^10 * facePrice (first+i.val)*p.erasedDensity W (3-k) (first+i.val)) *
        (stride * ((prefixCoeff s (first+i.val) u/(trialMesh:ℝ)) * (prefixCoeff s (first+i.val) v/(trialMesh:ℝ)))))
      (p.outerWeight k lo hi first len cap stride s u v) := by
  intro W
  have z := p.outerPair_sound h hp k s u v hl hh hN hc ht
  have hlen : len ≤ 2^17 := (Nat.le_add_left len first).trans (hN.trans (by decide))
  apply roundedWeight_sound (by decide : 0<lanes) (by decide : 136≤lanes) z
  · intro i hi
    have h := ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans z.positiveMass).trans_lt hm
    refine (Nat.add_lt_add_right h _).trans_le ?_
    decide +kernel
  · exact (Nat.add_lt_add_of_lt_of_le hm hlen).trans_le (by decide +kernel)
  · exact hn.trans_le (by decide +kernel)

end Physical186.SourceCertificate
end


section
open PrimeGap186

namespace Physical186.SourceCertificate
noncomputable section

private theorem Imin_positive : 0 < Imin := by norm_num [Imin]

def rankInnerUnit (v : ℤ) : ℚ :=
  (40*(trialMesh:ℚ)*((2^208:ℕ):ℚ)*v) /
    ((zBase:ℚ)*2^(precision+108)*(23685317816:ℚ)/10^42)

def rankRootUnit (v : ℤ) : ℚ :=
  (40*(v:ℚ))/(2^(precision+144)*(23685317816:ℚ)/10^42)

def rankOuterUnit (v : ℤ) : ℚ :=
  (40*(trialMesh:ℚ)^2*((2^208:ℕ):ℚ)*v) /
    ((zBase:ℚ)*10^10*2^(precision+164)*(23685317816:ℚ)/10^42)

set_option maxRecDepth 8192 in
theorem rankInnerUnits {b : Fin 6} {q : ℕ} {p : RankData} (hk : physicalSourceComponentKind b q=1)
    (hr : p.Ready (rankBand hk)) (hp : 1<p.order) {z : ℤ} {limit : ℕ}
    (h : faceContraction N p.kernel (readWeighted (physicalSourceRadialMask b q 39) bothTags) b ≤
      (trialMesh:ℝ)^2*((z:ℝ)/2^(precision+108)))
    (hc : rankInnerUnit z ≤ limit) : innerAmount b q/Imin ≤ (limit:ℝ)/10^18 := by
  have h₀ := rank_fast_inner hk hr hp
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left h
    (div_nonneg (by norm_num) (mul_nonneg mesh_pos.le zLower_pos.le)))
  apply (div_le_div_of_nonneg_right h₁ Imin_positive.le).trans
  have hh : (rankInnerUnit z:ℝ) ≤ limit := by exact_mod_cast hc
  have hcast : ((ProfileInt.S:ℕ):ℝ) = 2^208 := by norm_num [ProfileInt.S]
  simp only [rankInnerUnit,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_pow,
    Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hh
  unfold Imin zLower
  rw [hcast]
  have he : 0 < (zBase:ℝ) := Nat.cast_pos.mpr zBase_pos
  have ht := mesh_pos.ne'
  have hEq : (40/((trialMesh:ℝ)*((zBase:ℝ)/2^208))*
      ((trialMesh:ℝ)^2*((z:ℝ)/2^(precision+108))))/(23685317816 / (10:ℝ)^24) =
      ((40*(trialMesh:ℝ)*2^208*z)/((zBase:ℝ)*2^(precision+108)*23685317816/10^42))/10^18 := by
    field_simp [he.ne',ht]
  rw [hEq]
  exact div_le_div_of_nonneg_right hh (by positivity)

set_option maxRecDepth 8192 in
theorem rankRootUnits {b : Fin 6} {q : ℕ} {p : RankData} (hk : physicalSourceComponentKind b q=1)
    (hr : p.Ready (rankBand hk)) (hp : 1<p.order) {z : ℤ} {limit : ℕ}
    (h : contraction N 40 p.kernel (readWeighted (physicalSourceRadialMask b q 40) bothTags) outerTable ≤
      (z:ℝ)/2^(precision+144))
    (hc : rankRootUnit z ≤ limit) : (outerAmounts b q).1/Imin ≤ (limit:ℝ)/10^18 := by
  have h₀ := (rank_fast_outer hk hr hp).1
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤40))
  apply (div_le_div_of_nonneg_right h₁ Imin_positive.le).trans
  have hh : (rankRootUnit z:ℝ) ≤ limit := by exact_mod_cast hc
  simp only [rankRootUnit,Rat.cast_div,Rat.cast_mul,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat] at hh
  unfold Imin
  have he : 40*((z:ℝ)/2^(precision+144))/(23685317816 / (10:ℝ)^24) =
      ((40*z)/((2:ℝ)^(precision+144)*23685317816/10^42))/10^18 := by
    field_simp
  rw [he]
  exact div_le_div_of_nonneg_right hh (by positivity)

set_option maxRecDepth 8192 in
theorem rankOuterUnits {b : Fin 6} {q : ℕ} {p : RankData} (hk : physicalSourceComponentKind b q=1)
    (hr : p.Ready (rankBand hk)) (hp : 1<p.order) {z : ℤ} {limit : ℕ}
    (h : faceContraction N p.kernel (erasedRead p.fullPalm.poly (physicalSourceRadialMask b q 40) bothTags) b ≤
      (trialMesh:ℝ)^2*((z:ℝ)/(10^10*2^(precision+164))))
    (hc : rankOuterUnit z ≤ limit) : (outerAmounts b q).2/Imin ≤ (limit:ℝ)/10^18 := by
  have h₀ := (rank_fast_outer hk hr hp).2
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left h (div_nonneg (by norm_num) zLower_pos.le))
  apply (div_le_div_of_nonneg_right h₁ Imin_positive.le).trans
  have hh : (rankOuterUnit z:ℝ) ≤ limit := by exact_mod_cast hc
  simp only [rankOuterUnit,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_pow,
    Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hh
  unfold Imin zLower
  have hcast : ((ProfileInt.S:ℕ):ℝ) = 2^208 := by norm_num [ProfileInt.S]
  rw [hcast]
  have hZ : 0 < (zBase:ℝ) := Nat.cast_pos.mpr zBase_pos
  have he : (40/((zBase:ℝ)/2^208))*
      ((trialMesh:ℝ)^2*((z:ℝ)/(10^10*2^(precision+164))))/(23685317816 / (10:ℝ)^24) =
      ((40*(trialMesh:ℝ)^2*2^208*z)/((zBase:ℝ)*10^10*2^(precision+164)*23685317816/10^42))/10^18 := by
    field_simp [hZ.ne']
  rw [he]
  exact div_le_div_of_nonneg_right hh (by positivity)

end
end Physical186.SourceCertificate
end
