import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchOuterFinish
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchGrid

section PartOuterTriangleShape

open Finset Filter Real
open scoped Topology

namespace ChenSwitch

noncomputable section

def TriangleIndex (n : ℕ) (i : PrimeTriple) : Prop :=
  i.1+i.2.1+i.2.2 = n ∧ 2*n ≤ 7*i.1 ∧ i.1 ≤ i.2.1 ∧ i.2.1 ≤ i.2.2

def triangleIndices (n : ℕ) : Finset PrimeTriple :=
  @Finset.filter _ (TriangleIndex n) (fun _ => Classical.propDecidable _)
    (range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1)))

theorem mem_triangleIndices {n : ℕ} {i : PrimeTriple} :
    i ∈ triangleIndices n ↔ TriangleIndex n i := by
  rw [triangleIndices,@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨he,_,_,_⟩ := h
  simp only [mem_product, mem_range]
  omega

def nodeExponent (n i : ℕ) : ℝ := (i:ℝ)/n

def triangleContains (n : ℕ) (i : PrimeTriple) (a b : ℝ) : Prop :=
  a ∈ Set.Icc (nodeExponent n i.1) (nodeExponent n (i.1+1)) ∧
    b ∈ Set.Icc (nodeExponent n i.2.1) (nodeExponent n (i.2.1+1))

def TriangleSieveUpper (n : ℕ) (j : PrimeTriple) (K : ℝ) : Prop :=
  ∀ (ρ η : ℝ), 1 < ρ → ρ ≤ 101/100 → 0 < η →
    ∀ᶠ X : ℕ in atTop, ∀ i : PrimeTriple, i.1 < i.2.1 → i.2.1 < i.2.2 →
      (∃ z ∈ geoBox ρ i, InWindow X 0 z ∧ triangleContains n j (exponent X z.1) (exponent X z.2.1)) →
      ((geoSelected ρ i).card : ℝ) ≤ (geoBox ρ i).card*((K+η)*(2*ChenCore.twinConst)/log X) +
        (X:ℝ)/(log X)^7

theorem nodeExponent_pos {n i : ℕ} (hn : 0 < n) (hi : 0 < i) : 0 < nodeExponent n i := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  unfold nodeExponent
  positivity

theorem nodeExponent_add_one (n i : ℕ) : nodeExponent n (i+1) = nodeExponent n i + 1/(n:ℝ) := by
  simp only [nodeExponent, Nat.cast_add, Nat.cast_one, add_div]

theorem TriangleIndex.node_bounds {n : ℕ} (hn : 0 < n) {i : PrimeTriple} (hi : TriangleIndex n i) :
    (2:ℝ)/7 ≤ nodeExponent n i.1 ∧ (2:ℝ)/7 ≤ nodeExponent n i.2.1 ∧
      (2:ℝ)/7 ≤ nodeExponent n i.2.2 ∧ nodeExponent n i.2.2 ≤ 3/7 := by
  obtain ⟨he,hI,hJ,hK⟩ := hi
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ : (2:ℝ)*n ≤ 7*i.1 := by exact_mod_cast hI
  have h₂ : (i.1:ℝ) ≤ i.2.1 := by exact_mod_cast hJ
  have h₃ : (i.2.1:ℝ) ≤ i.2.2 := by exact_mod_cast hK
  have h₄ : (i.1:ℝ)+i.2.1+i.2.2 = n := by exact_mod_cast he
  unfold nodeExponent
  exact ⟨(le_div_iff₀ hN).mpr (by linarith only [h₁]),
    (le_div_iff₀ hN).mpr (by linarith only [h₁,h₂]),
    (le_div_iff₀ hN).mpr (by linarith only [h₁,h₂,h₃]),
    (div_le_iff₀ hN).mpr (by linarith only [h₁,h₂,h₄])⟩

theorem TriangleIndex.node_sum {n : ℕ} (hn : 0 < n) {i : PrimeTriple} (hi : TriangleIndex n i) :
    nodeExponent n i.1+nodeExponent n i.2.1+nodeExponent n i.2.2 = 1 := by
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have he : (i.1:ℝ)+i.2.1+i.2.2 = n := by exact_mod_cast hi.1
  unfold nodeExponent
  rw [← add_div,← add_div,he,div_self hN.ne']

theorem triangle_cover {m : ℕ} (hm : 0 < m) {a b : ℝ}
    (ha : (2:ℝ)/7 ≤ a) (hab : a ≤ b) (htri : a+2*b ≤ 1) :
    ∃ i ∈ triangleIndices (21*m), triangleContains (21*m) i a b := by
  let n := 21*m
  have hn : 0 < n := Nat.mul_pos (by decide) hm
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have hb₀ := ha₀.trans hab
  let i := ⌊(n:ℝ)*a⌋₊
  let j := ⌊(n:ℝ)*b⌋₊
  have iLo : (i:ℝ) ≤ (n:ℝ)*a := Nat.floor_le (mul_nonneg hN.le ha₀)
  have jLo : (j:ℝ) ≤ (n:ℝ)*b := Nat.floor_le (mul_nonneg hN.le hb₀)
  have h6 : (6*m:ℕ) ≤ i := by
    apply (Nat.le_floor_iff (mul_nonneg hN.le ha₀)).mpr
    have h := mul_le_mul_of_nonneg_left ha hN.le
    have he : (n:ℝ) = 21*(m:ℝ) := by unfold n; push_cast; ring
    push_cast
    nlinarith only [h,he]
  have hij : i ≤ j := Nat.floor_mono (mul_le_mul_of_nonneg_left hab hN.le)
  have ht : i+2*j ≤ n := by
    have h := mul_le_mul_of_nonneg_left htri hN.le
    have ht' : (i:ℝ)+2*(j:ℝ) ≤ (n:ℝ) := by nlinarith only [iLo,jLo,h]
    exact_mod_cast ht'
  let k := n-i-j
  have hKey : TriangleIndex n (i,j,k) := by
    change i+j+k = n ∧ 2*n ≤ 7*i ∧ i ≤ j ∧ j ≤ k
    unfold k n at *
    omega
  have band (t : ℝ) (ht' : 0 ≤ t) : t ∈ Set.Icc
      (nodeExponent n ⌊(n:ℝ)*t⌋₊) (nodeExponent n (⌊(n:ℝ)*t⌋₊+1)) := by
    unfold nodeExponent
    constructor
    · exact (div_le_iff₀ hN).mpr (by simpa only [mul_comm] using Nat.floor_le (mul_nonneg hN.le ht'))
    · apply (le_div_iff₀ hN).mpr
      rw [Nat.cast_add,Nat.cast_one,mul_comm]
      exact (Nat.lt_floor_add_one _).le
  exact ⟨(i,j,k),mem_triangleIndices.mpr hKey,band a ha₀,band b hb₀⟩

theorem coreTriples_triangle_cover {m X Y : ℕ} (hm : 0 < m) (hX : 1 < X) {z : PrimeTriple}
    (hz : z ∈ coreTriples X Y) : ∃ i ∈ triangleIndices (21*m),
      triangleContains (21*m) i (exponent X z.1) (exponent X z.2.1) := by
  obtain ⟨hr,hs,_,hrs,_,_,hlo,hhi,_⟩ := coreTriples_spec hz
  obtain ⟨ha,ha',v,hv,hb⟩ := angle_of_switch hX hr.pos hrs hlo hhi
  have hs₀ : 0 ≤ span (exponent X z.1) := by unfold span; linarith only [ha']
  have hb₀ := mul_nonneg hv.1 hs₀
  have hb₁ := mul_le_of_le_one_left hs₀ hv.2
  unfold span at hb₁
  rw [hb]
  unfold angleB
  refine triangle_cover hm ha (by linarith only [hb₀]) ?_
  unfold span
  linarith only [hb₁]

theorem geoTriangleExponentBounds {ρ d : ℝ} (hρ : 1 < ρ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ∀ (Y n : ℕ) (i j w z : PrimeTriple),
      0 < n → TriangleIndex n j → w ∈ geoBox ρ i → InWindow X Y w →
      triangleContains n j (exponent X w.1) (exponent X w.2.1) → z ∈ geoBox ρ i →
        nodeExponent n j.1-d ≤ exponent X z.1 ∧ exponent X z.1 ≤ nodeExponent n (j.1+1)+d ∧
        nodeExponent n j.2.1-d ≤ exponent X z.2.1 ∧ exponent X z.2.1 ≤ nodeExponent n (j.2.1+1)+d ∧
        nodeExponent n j.2.2-2/(n:ℝ)-d ≤ exponent X z.2.2 ∧ exponent X z.2.2 ≤ nodeExponent n j.2.2+d := by
  have hd' : 0 < d/4 := by positivity
  have hmesh : ∀ᶠ X : ℕ in atTop, 1 < X ∧ log ρ/log (X:ℝ) ≤ d/4 := by
    filter_upwards [eventually_gt_atTop (1:ℕ),
      log_nat_tendsto.eventually (eventually_ge_atTop (log ρ/(d/4)))] with X hX hlog
    have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
    exact ⟨hX,(div_le_iff₀ hL).mpr (by nlinarith only [(div_le_iff₀ hd').mp hlog])⟩
  filter_upwards [hmesh, cutoff_log_uniform hρ hd'] with X hX hprod
  intro Y n i j w z hn hj hw hwin hang hz
  obtain ⟨r,s,t,hi⟩ := (mem_geoBox hρ).mp hw
  obtain ⟨r',s',t',hi'⟩ := (mem_geoBox hρ).mp hz
  have hEq := hi'.trans hi.symm
  obtain ⟨hEq₁,hEq₂,_⟩ := by simpa only [tripleKey, Prod.mk.injEq] using hEq
  have h₁ := abs_le.mp ((exponent_geo_close hρ hX.1 r'.pos r.pos hEq₁).trans hX.2)
  have h₂ := abs_le.mp ((exponent_geo_close hρ hX.1 s'.pos s.pos hEq₂).trans hX.2)
  obtain ⟨_,hU,hL⟩ := geoBox_window hρ hw hwin hz
  have h₃ := abs_le.mp (hprod _ hL hU).2
  change -(d/4) ≤ exponent X (tripleProduct z)-1 ∧
    exponent X (tripleProduct z)-1 ≤ d/4 at h₃
  rw [exponent_product r'.pos s'.pos t'.pos] at h₃
  have hsum := hj.node_sum hn
  have ha := hang.1
  have hb := hang.2
  rw [nodeExponent_add_one] at ha hb
  exact ⟨by linarith only [ha.1,h₁.1,hd],by rw [nodeExponent_add_one]; linarith only [ha.2,h₁.2,hd],
    by linarith only [hb.1,h₂.1,hd],by rw [nodeExponent_add_one]; linarith only [hb.2,h₂.2,hd],
    by rw [show 2/(n:ℝ) = 1/(n:ℝ)+1/(n:ℝ) by ring];
       linarith only [ha.2,hb.2,h₁.2,h₂.2,h₃.1,hsum,hd],
    by linarith only [ha.1,hb.1,h₁.1,h₂.1,h₃.2,hsum,hd]⟩

end
end ChenSwitch

end PartOuterTriangleShape

section PartOuterTriangleMass

open Filter Finset Real
open scoped Topology

namespace ChenSwitch

noncomputable section

def triangleLow (n i : ℕ) (d : ℝ) : ℝ := nodeExponent n i-d

def triangleHigh (n i : ℕ) (d : ℝ) : ℝ := nodeExponent n (i+1)+d

def triangleLastLow (n k : ℕ) (d : ℝ) : ℝ := nodeExponent n k-2/(n:ℝ)-2*d

def triangleMass (n : ℕ) (i : PrimeTriple) (d : ℝ) : ℝ :=
  let span := 1/(n:ℝ)+2*d
  ((1+d)*(span/triangleLow n i.1 d)+d) * ((1+d)*(span/triangleLow n i.2.1 d)+d) /
    triangleLastLow n i.2.2 d

def triangleCenteredMass (n : ℕ) (i : PrimeTriple) : ℝ :=
  1/((n:ℝ)^2*(nodeExponent n i.1*nodeExponent n i.2.1*nodeExponent n i.2.2))

theorem triangleMass_continuous {n : ℕ} (hn : 28 ≤ n) {i : PrimeTriple} (hi : TriangleIndex n i) :
    ContinuousAt (triangleMass n i) 0 := by
  have hn₀ : 0 < n := by omega
  have hn' : (28:ℝ) ≤ n := by exact_mod_cast hn
  have hb := hi.node_bounds hn₀
  have hnd : 2/(n:ℝ) ≤ 1/14 := (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith only [hn'])
  have h₁ : nodeExponent n i.1-(0:ℝ) ≠ 0 := by linarith only [hb.1]
  have h₂ : nodeExponent n i.2.1-(0:ℝ) ≠ 0 := by linarith only [hb.2.1]
  have h₃ : nodeExponent n i.2.2-2/(n:ℝ)-2*(0:ℝ) ≠ 0 := by linarith only [hb.2.2.1,hnd]
  unfold triangleMass triangleLow triangleLastLow
  fun_prop

theorem triangleMass_zero {n : ℕ} {i : PrimeTriple} :
    triangleMass n i 0 =
      1/((n:ℝ)^2*(nodeExponent n i.1*nodeExponent n i.2.1*(nodeExponent n i.2.2-2/(n:ℝ)))) := by
  simp only [triangleMass,triangleLow,triangleLastLow,mul_zero,add_zero,sub_zero,one_mul]
  simp only [div_eq_mul_inv,mul_inv_rev,pow_two]
  ring

theorem triangleMass_zero_le {n : ℕ} (hn : 28 ≤ n) {i : PrimeTriple} (hi : TriangleIndex n i) :
    triangleMass n i 0 ≤ (1+14/(n:ℝ))*triangleCenteredMass n i := by
  have hn' : (28:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith only [hn']
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hi.node_bounds (by omega : 0 < n)
  let a := nodeExponent n i.1
  let b := nodeExponent n i.2.1
  let c := nodeExponent n i.2.2
  have h₁' : 0 < a := (by norm_num : (0:ℝ) < 2/7).trans_le h₁
  have h₂' : 0 < b := (by norm_num : (0:ℝ) < 2/7).trans_le h₂
  have h₃' : 0 < c := (by norm_num : (0:ℝ) < 2/7).trans_le h₃
  have hnd : 2/(n:ℝ) ≤ 1/14 := (div_le_iff₀ hp).mpr (by linarith only [hn'])
  have hcd : 0 < c-2/(n:ℝ) := by change 0 < nodeExponent n i.2.2-2/(n:ℝ); linarith only [h₃,hnd]
  have hfrac : c/(c-2/(n:ℝ)) ≤ 1+14/(n:ℝ) := by
    apply (div_le_iff₀ hcd).mpr
    have h₁ := mul_le_mul_of_nonneg_left hnd (show 0 ≤ 14/(n:ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (show (2:ℝ)/7 ≤ c from h₃) (show 0 ≤ 14/(n:ℝ) by positivity)
    have he : (14/(n:ℝ))*(1/14) = 1/(n:ℝ) ∧ (14/(n:ℝ))*(2/7) = 4/(n:ℝ) := by constructor <;> ring
    calc
      c ≤ c-2/(n:ℝ)+4/(n:ℝ)-1/(n:ℝ) := by
        rw [show c-2/(n:ℝ)+4/(n:ℝ)-1/(n:ℝ) = c+1/(n:ℝ) by ring]
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ c-2/(n:ℝ)+(14/(n:ℝ))*c-(14/(n:ℝ))*(2/(n:ℝ)) :=
        sub_le_sub (add_le_add_right (he.2.symm.trans_le h₂) _) (h₁.trans_eq he.1)
      _ = _ := by ring
  rw [triangleMass_zero]
  change 1/((n:ℝ)^2*(a*b*(c-2/(n:ℝ)))) ≤ (1+14/(n:ℝ))*(1/((n:ℝ)^2*(a*b*c)))
  calc
    _ = (c/(c-2/(n:ℝ)))*(1/((n:ℝ)^2*(a*b*c))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (by positivity)

theorem triangleDomains_eventually {n : ℕ} (hn : 28 ≤ n) :
    ∀ᶠ d : ℝ in 𝓝 0, ∀ i ∈ triangleIndices n,
      0 < triangleLow n i.1 d ∧ 0 < triangleLow n i.2.1 d ∧ 0 < triangleLastLow n i.2.2 d := by
  rw [eventually_all_finset]
  intro i hi
  have hb := (mem_triangleIndices.mp hi).node_bounds (by omega : 0 < n)
  have hn' : (28:ℝ) ≤ n := by exact_mod_cast hn
  have hnd : 2/(n:ℝ) ≤ 1/14 := (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith only [hn'])
  have h₁ : 0 < triangleLow n i.1 0 := by unfold triangleLow; linarith only [hb.1]
  have h₂ : 0 < triangleLow n i.2.1 0 := by unfold triangleLow; linarith only [hb.2.1]
  have h₃ : 0 < triangleLastLow n i.2.2 0 := by unfold triangleLastLow; linarith only [hb.2.2.1,hnd]
  have co (k : ℕ) : Continuous (triangleLow n k) := by unfold triangleLow; fun_prop
  have co' : Continuous (triangleLastLow n i.2.2) := by unfold triangleLastLow; fun_prop
  filter_upwards [(co _).continuousAt.eventually (lt_mem_nhds h₁),
    (co _).continuousAt.eventually (lt_mem_nhds h₂),
    co'.continuousAt.eventually (lt_mem_nhds h₃)] with d h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

def triangleTriples (n : ℕ) (i : PrimeTriple) (d : ℝ) (X : ℕ) (A B : ℝ) : Finset PrimeTriple :=
  ((primeBand X (triangleLow n i.1 d) (triangleHigh n i.1 d)).sigma fun r =>
    (primeBand X (triangleLow n i.2.1 d) (triangleHigh n i.2.1 d)).sigma fun s =>
      primeFibre A B r s).map tripleEmbedding

theorem mem_triangleTriples {n X : ℕ} {i z : PrimeTriple} {d A B : ℝ} (hX : 1 < X) :
    z ∈ triangleTriples n i d X A B ↔ z.1.Prime ∧ z.2.1.Prime ∧ z.2.2.Prime ∧
      exponent X z.1 ∈ Set.Icc (triangleLow n i.1 d) (triangleHigh n i.1 d) ∧
      exponent X z.2.1 ∈ Set.Icc (triangleLow n i.2.1 d) (triangleHigh n i.2.1 d) ∧
      A < (tripleProduct z:ℝ) ∧ (tripleProduct z:ℝ) ≤ B := by
  rcases z with ⟨r,s,t⟩
  rw [triangleTriples,Finset.mem_map]
  constructor
  · rintro ⟨⟨r',s',t'⟩,hz,he⟩
    change (r',s',t') = (r,s,t) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    simp only [mem_sigma,mem_primeBand hX] at hz
    obtain ⟨⟨hr,hr'⟩,⟨hs,hs'⟩,ht⟩ := hz
    obtain ⟨ht',hA,hB⟩ := (mem_primeFibre hr.pos hs.pos).mp ht
    exact ⟨hr,hs,ht',hr',hs',by simpa only [tripleProduct,Nat.cast_mul] using hA,
      by simpa only [tripleProduct,Nat.cast_mul] using hB⟩
  · rintro ⟨hr,hs,ht,hr',hs',hA,hB⟩
    refine ⟨⟨r,s,t⟩,?_,rfl⟩
    simp only [mem_sigma,mem_primeBand hX,mem_primeFibre hr.pos hs.pos]
    simp only [tripleProduct,Nat.cast_mul] at hA hB
    exact ⟨⟨hr,hr'⟩,⟨hs,hs'⟩,ht,hA,hB⟩

theorem triangleTriples_upper {n : ℕ} (hn : 0 < n) {i : PrimeTriple} (hi : TriangleIndex n i)
    {d : ℝ} (hd : 0 < d) (ha : 0 < triangleLow n i.1 d) (hb : 0 < triangleLow n i.2.1 d)
    (hc : 0 < triangleLastLow n i.2.2 d) :
    ∀ᶠ X : ℕ in atTop, ∀ A B : ℝ, 0 ≤ A → A ≤ B → (X:ℝ) ≤ B →
      ((triangleTriples n i d X A B).card:ℝ) ≤ ((B-A+d*B)/log X)*triangleMass n i d := by
  let α := min (triangleLow n i.1 d) (triangleLow n i.2.1 d)
  have hα : 0 < α := lt_min ha hb
  filter_upwards [log_nat_tendsto.eventually (prime_harmonic_log_band hα hd),
    prime_fibre_uniform hc hd, eventually_gt_atTop (1:ℕ)] with X hBand hFib hX
  intro A B hA hAB hB
  let M := (B-A+d*B)/(triangleLastLow n i.2.2 d*log X)
  let P := primeBand X (triangleLow n i.1 d) (triangleHigh n i.1 d)
  let Q := primeBand X (triangleLow n i.2.1 d) (triangleHigh n i.2.1 d)
  let mass (k : ℕ) := (1+d)*((1/(n:ℝ)+2*d)/triangleLow n k d)+d
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  have hB₀ : 0 ≤ B := (Nat.cast_nonneg X).trans hB
  have hM : 0 ≤ M := div_nonneg (by linarith only [hAB,mul_nonneg hd.le hB₀]) (mul_nonneg hc.le hL.le)
  have band (k : ℕ) (hk : α ≤ triangleLow n k d) :
      (∑ p ∈ primeBand X (triangleLow n k d) (triangleHigh n k d), (p:ℝ)⁻¹) ≤ mass k := by
    have hwidth : triangleHigh n k d-triangleLow n k d = 1/(n:ℝ)+2*d := by
      simp only [triangleLow,triangleHigh,nodeExponent_add_one]
      ring
    have hOrder : triangleLow n k d ≤ triangleHigh n k d := by
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      linarith only [hwidth,one_div_pos.mpr hn',hd]
    have h := hBand _ _ hk hOrder (primeBand X (triangleLow n k d) (triangleHigh n k d)) (fun p hp => by
      have hf := (mem_primeBand hX).mp hp
      exact ⟨hf.1,(le_div_iff₀ hL).mp hf.2.1,(div_le_iff₀ hL).mp hf.2.2⟩)
    simpa only [hwidth,mass] using h
  have hP : (∑ r ∈ P, (r:ℝ)⁻¹) ≤ mass i.1 := band _ (min_le_left _ _)
  have hQ : (∑ s ∈ Q, (s:ℝ)⁻¹) ≤ mass i.2.1 := band _ (min_le_right _ _)
  have hf (r : ℕ) (hr : r ∈ P) (s : ℕ) (hs : s ∈ Q) :
      ((primeFibre A B r s).card:ℝ) ≤ (r:ℝ)⁻¹*(s:ℝ)⁻¹*M := by
    obtain ⟨hr',hr₁⟩ := (mem_primeBand hX).mp hr
    obtain ⟨hs',hs₁⟩ := (mem_primeBand hX).mp hs
    have hu := hr₁.2
    have hv := hs₁.2
    have he := hi.node_sum hn
    unfold triangleHigh at hu hv
    rw [nodeExponent_add_one] at hu hv
    have hsum : exponent X r+exponent X s ≤ 1-triangleLastLow n i.2.2 d := by
      unfold triangleLastLow
      rw [show 2/(n:ℝ) = 1/(n:ℝ)+1/(n:ℝ) by ring]
      linarith only [he,hu,hv]
    refine (hFib A B hA hAB hB r s hr'.pos hs'.pos hsum).trans_eq ?_
    unfold M
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  calc
    ((triangleTriples n i d X A B).card:ℝ) = ∑ r ∈ P, ∑ s ∈ Q, ((primeFibre A B r s).card:ℝ) := by
      simp only [triangleTriples,card_map,card_sigma,Nat.cast_sum,P,Q]
    _ ≤ ∑ r ∈ P, ∑ s ∈ Q, (r:ℝ)⁻¹*(s:ℝ)⁻¹*M := sum_le_sum fun r hr => sum_le_sum fun s hs => hf r hr s hs
    _ = ∑ r ∈ P, (r:ℝ)⁻¹*(∑ s ∈ Q, (s:ℝ)⁻¹)*M := by
      apply sum_congr rfl
      intro r _
      rw [mul_sum,sum_mul]
    _ = (∑ r ∈ P, (r:ℝ)⁻¹)*(∑ s ∈ Q, (s:ℝ)⁻¹)*M := by simp only [sum_mul]
    _ ≤ mass i.1*mass i.2.1*M := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hP hQ (sum_nonneg fun _ _ => by positivity)
        ((sum_nonneg fun _ _ => by positivity).trans hP)) hM
    _ = _ := by unfold mass M triangleMass; simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem geo_triangle_mass_subset {ρ d : ℝ} (hρ : 1 < ρ) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ∀ (Y n : ℕ) (i j w : PrimeTriple), 0 < n → TriangleIndex n j →
      w ∈ geoBox ρ i → InWindow X Y w → triangleContains n j (exponent X w.1) (exponent X w.2.1) →
        geoBox ρ i ⊆ triangleTriples n j d X (windowLower ρ Y) (windowUpper ρ X) := by
  filter_upwards [geoTriangleExponentBounds hρ hd, eventually_gt_atTop (1:ℕ)] with X hb hX
  intro Y n i j w hn hj hw hWin hwj z hz
  obtain ⟨r,s,t,_⟩ := (mem_geoBox hρ).mp hz
  obtain ⟨ha,ha',hb',hb'',_,_⟩ := hb Y n i j w z hn hj hw hWin hwj hz
  obtain ⟨hY,hU,_⟩ := geoBox_window hρ hw hWin hz
  exact (mem_triangleTriples hX).mpr ⟨r,s,t,⟨ha,ha'⟩,⟨hb',hb''⟩,hY,hU⟩

end
end ChenSwitch

end PartOuterTriangleMass

section PartOuterTriangleSymmetry

open Finset

namespace ChenSwitch

noncomputable section

def allTriangleIndices (n : ℕ) : Finset PrimeTriple :=
  (ChenTriangle.Angle.tri n).filter (fun i => 2*n ≤ 7*i.1 ∧ 2*n ≤ 7*i.2.1 ∧ 2*n ≤ 7*i.2.2)

theorem mem_allTriangleIndices {n : ℕ} {i : PrimeTriple} :
    i ∈ allTriangleIndices n ↔ i.1+i.2.1+i.2.2 = n ∧
      2*n ≤ 7*i.1 ∧ 2*n ≤ 7*i.2.1 ∧ 2*n ≤ 7*i.2.2 := by
  simp only [allTriangleIndices,mem_filter,ChenTriangle.Angle.mem_tri_iff]

def triangleStrict (n : ℕ) : Finset PrimeTriple :=
  (triangleIndices n).filter (fun i => i.1 < i.2.1 ∧ i.2.1 < i.2.2)

def triangleTies (n : ℕ) : Finset PrimeTriple :=
  (triangleIndices n).filter (fun i => i.1 = i.2.1 ∨ i.2.1 = i.2.2)

theorem mem_triangleStrict {n : ℕ} {i : PrimeTriple} :
    i ∈ triangleStrict n ↔ TriangleIndex n i ∧ i.1 < i.2.1 ∧ i.2.1 < i.2.2 := by
  rw [triangleStrict,mem_filter,mem_triangleIndices]

def anglePerm (σ : Fin 6) (u : PrimeTriple) : PrimeTriple :=
  match σ.val with
  | 0 => u
  | 1 => (u.1,u.2.2,u.2.1)
  | 2 => (u.2.1,u.1,u.2.2)
  | 3 => (u.2.1,u.2.2,u.1)
  | 4 => (u.2.2,u.1,u.2.1)
  | _ => (u.2.2,u.2.1,u.1)

private theorem anglePerm_inj (σ : Fin 6) : Function.Injective (anglePerm σ) := by
  intro u v h
  rcases u with ⟨a,b,c⟩
  rcases v with ⟨x,y,z⟩
  fin_cases σ <;> simp [anglePerm] at h ⊢ <;> tauto

private def anglePermEmbedding (σ : Fin 6) : PrimeTriple ↪ PrimeTriple :=
  ⟨anglePerm σ,anglePerm_inj σ⟩

private theorem anglePerm_mem {n : ℕ} {u : PrimeTriple} (hu : u ∈ triangleStrict n) (σ : Fin 6) :
    anglePerm σ u ∈ allTriangleIndices n := by
  obtain ⟨⟨hs,hr,hq,hp⟩,_,_⟩ := mem_triangleStrict.mp hu
  have ht : 2*n ≤ 7*u.2.1 := by omega
  have ht' : 2*n ≤ 7*u.2.2 := by omega
  rcases u with ⟨a,b,c⟩
  change a+b+c = n at hs
  change 2*n ≤ 7*a at hr
  change 2*n ≤ 7*b at ht
  change 2*n ≤ 7*c at ht'
  rw [mem_allTriangleIndices]
  fin_cases σ <;> simp [anglePerm] <;> omega

private theorem anglePerm_ne {n : ℕ} {u v : PrimeTriple}
    (hu : u ∈ triangleStrict n) (hv : v ∈ triangleStrict n)
    {σ τ : Fin 6} (h : σ ≠ τ) : anglePerm σ u ≠ anglePerm τ v := by
  obtain ⟨_,hu₁,hu₂⟩ := mem_triangleStrict.mp hu
  obtain ⟨_,hv₁,hv₂⟩ := mem_triangleStrict.mp hv
  rcases u with ⟨a,b,c⟩
  rcases v with ⟨x,y,z⟩
  fin_cases σ <;> fin_cases τ
  all_goals
    first
    | exact (h rfl).elim
    | simp only [anglePerm,Prod.fst,Prod.snd] at *
      rintro ⟨e₁,e₂,e₃⟩
      omega

def TriangleSymmetric (f : PrimeTriple → ℝ) : Prop := ∀ σ : Fin 6, ∀ u, f (anglePerm σ u) = f u

theorem triangle_sum_symmetrize {n : ℕ} (f : PrimeTriple → ℝ) (hf : TriangleSymmetric f)
    (hf₀ : ∀ u ∈ allTriangleIndices n, 0 ≤ f u) :
    (∑ u ∈ triangleStrict n, f u) ≤ (∑ u ∈ allTriangleIndices n, f u)/6 := by
  let S := triangleStrict n
  let T := fun σ : Fin 6 => S.map (anglePermEmbedding σ)
  have hD : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint T := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u,hu,he⟩ := mem_map.mp hz
    obtain ⟨v,hv,he'⟩ := mem_map.mp hz'
    have hx : anglePerm i u = anglePerm j v := he.trans he'.symm
    exact anglePerm_ne hu hv hij hx
  have hSub : (univ : Finset (Fin 6)).biUnion T ⊆ allTriangleIndices n := by
    intro z hz
    obtain ⟨σ,_,hσ⟩ := mem_biUnion.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hσ
    exact anglePerm_mem hu σ
  have hsum := sum_le_sum_of_subset_of_nonneg hSub (fun x hx _ => hf₀ x hx)
  rw [sum_biUnion hD] at hsum
  have he (σ : Fin 6) : (∑ u ∈ T σ, f u) = ∑ u ∈ S, f u := by
    simp only [T,sum_map]
    exact sum_congr rfl (fun u _ => hf σ u)
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 6)).mpr
  rw [mul_comm]
  exact hsum

private theorem triangle_ties_card_first (n : ℕ) :
    ((triangleIndices n).filter (fun i => i.1 = i.2.1)).card ≤ n+1 := by
  let S := (triangleIndices n).filter (fun i => i.1 = i.2.1)
  have hs (u : PrimeTriple) (hu : u ∈ S) : u.1+u.2.1+u.2.2 = n ∧ u.1 = u.2.1 := by
    obtain ⟨h,h'⟩ := mem_filter.mp hu
    exact ⟨(mem_triangleIndices.mp h).1,h'⟩
  have hinj : Set.InjOn Prod.fst (S : Set PrimeTriple) := by
    intro u hu v hv he
    obtain ⟨hu₁,hu₂⟩ := hs u hu
    obtain ⟨hv₁,hv₂⟩ := hs v hv
    exact Prod.ext he (Prod.ext (by omega) (by omega))
  have hm : ∀ u ∈ S, u.1 ∈ range (n+1) := by
    intro u hu
    have h := (hs u hu).1
    exact mem_range.mpr (by omega)
  rw [← card_range (n+1)]
  exact card_le_card_of_injOn Prod.fst hm hinj

private theorem triangle_ties_card_second (n : ℕ) :
    ((triangleIndices n).filter (fun i => i.2.1 = i.2.2)).card ≤ n+1 := by
  let S := (triangleIndices n).filter (fun i => i.2.1 = i.2.2)
  have hs (u : PrimeTriple) (hu : u ∈ S) : u.1+u.2.1+u.2.2 = n ∧ u.2.1 = u.2.2 := by
    obtain ⟨h,h'⟩ := mem_filter.mp hu
    exact ⟨(mem_triangleIndices.mp h).1,h'⟩
  have hinj : Set.InjOn Prod.fst (S : Set PrimeTriple) := by
    intro u hu v hv he
    obtain ⟨hu₁,hu₂⟩ := hs u hu
    obtain ⟨hv₁,hv₂⟩ := hs v hv
    exact Prod.ext he (Prod.ext (by omega) (by omega))
  have hm : ∀ u ∈ S, u.1 ∈ range (n+1) := by
    intro u hu
    have h := (hs u hu).1
    exact mem_range.mpr (by omega)
  rw [← card_range (n+1)]
  exact card_le_card_of_injOn Prod.fst hm hinj

theorem triangle_ties_card (n : ℕ) : (triangleTies n).card ≤ 2*(n+1) := by
  unfold triangleTies
  rw [← filter_union_right]
  exact (card_union_le _ _).trans (by
    have h₁ := triangle_ties_card_first n
    have h₂ := triangle_ties_card_second n
    omega)

theorem triangle_split_sum {n : ℕ} (f : PrimeTriple → ℝ) :
    (∑ i ∈ triangleIndices n,f i) = (∑ i ∈ triangleStrict n,f i)+(∑ i ∈ triangleTies n,f i) := by
  have hU : triangleStrict n ∪ triangleTies n = triangleIndices n := by
    ext i
    simp only [triangleStrict,triangleTies,mem_union,mem_filter]
    refine ⟨fun h => h.elim And.left And.left,fun h => ?_⟩
    have hm := mem_triangleIndices.mp h
    rcases lt_or_eq_of_le hm.2.2.1 with h₁ | h₁
    · rcases lt_or_eq_of_le hm.2.2.2 with h₂ | h₂
      · exact Or.inl ⟨h,h₁,h₂⟩
      · exact Or.inr ⟨h,Or.inr h₂⟩
    · exact Or.inr ⟨h,Or.inl h₁⟩
  have hD : Disjoint (triangleStrict n) (triangleTies n) := disjoint_left.mpr (by
    intro i hi hj
    obtain ⟨_,hi₁,hi₂⟩ := mem_triangleStrict.mp hi
    rcases (mem_filter.mp hj).2 with h | h
    · exact hi₁.ne h
    · exact hi₂.ne h)
  rw [← hU,sum_union hD]

def trianglePolyMass (n : ℕ) (i : PrimeTriple) : ℝ := ChenTriangle.Angle.cost n i/(n:ℝ)^2

theorem trianglePolyMass_symmetric (n : ℕ) : TriangleSymmetric (trianglePolyMass n) := by
  intro σ u
  rcases u with ⟨r,s,t⟩
  fin_cases σ <;> unfold trianglePolyMass ChenTriangle.Angle.cost ChenTriangle.Angle.major ChenTriangle.Angle.moment <;>
    simp only [anglePerm] <;> ring

private theorem triangleCenteredMass_div (n : ℕ) (i : PrimeTriple) :
    triangleCenteredMass n i = (1/(nodeExponent n i.1*nodeExponent n i.2.1*nodeExponent n i.2.2))/(n:ℝ)^2 := by
  unfold triangleCenteredMass
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]

theorem triangleCentered_le_poly {n : ℕ} (hn : 0 < n) {i : PrimeTriple} (hi : TriangleIndex n i) :
    triangleCenteredMass n i ≤ trianglePolyMass n i := by
  have h₁ := hi.2.1
  have h₂ : 2*n ≤ 7*i.2.1 := by have := hi.2.2.1; omega
  have h₃ : 2*n ≤ 7*i.2.2 := by have := hi.2.2.2; omega
  have hg := (ChenTriangle.Angle.cost_bounds hn (ChenTriangle.Angle.mem_tri_iff.mpr hi.1) h₁ h₂ h₃).2
  rw [triangleCenteredMass_div]
  unfold trianglePolyMass
  exact div_le_div_of_nonneg_right hg (sq_nonneg (n:ℝ))

theorem triangleCentered_le_const {n : ℕ} (hn : 0 < n) {i : PrimeTriple} (hi : TriangleIndex n i) :
    triangleCenteredMass n i ≤ 64/(n:ℝ)^2 := by
  obtain ⟨ha,hb,hc,_⟩ := hi.node_bounds hn
  have ha' : (1:ℝ)/4 ≤ nodeExponent n i.1 := by linarith only [ha]
  have hb' : (1:ℝ)/4 ≤ nodeExponent n i.2.1 := by linarith only [hb]
  have hc' : (1:ℝ)/4 ≤ nodeExponent n i.2.2 := by linarith only [hc]
  have h : (1:ℝ)/64 ≤ nodeExponent n i.1*nodeExponent n i.2.1*nodeExponent n i.2.2 := by
    have hxy := mul_le_mul ha' hb' (by norm_num : (0:ℝ) ≤ 1/4)
      (by linarith only [ha] : 0 ≤ nodeExponent n i.1)
    have h := mul_le_mul hxy hc' (by norm_num : (0:ℝ) ≤ 1/4)
      (mul_nonneg (by linarith only [ha]) (by linarith only [hb]))
    norm_num at h ⊢
    exact h
  have h' : 1/(nodeExponent n i.1*nodeExponent n i.2.1*nodeExponent n i.2.2) ≤ 64 := by
    have h'' := one_div_le_one_div_of_le (show (0:ℝ) < 1/64 by norm_num) h
    norm_num at h''
    simpa only [one_div,mul_inv_rev] using h''
  rw [triangleCenteredMass_div]
  exact div_le_div_of_nonneg_right h' (sq_nonneg (n:ℝ))

theorem triangle_budget_symmetrize {n : ℕ} (hn : 0 < n) (S f : PrimeTriple → ℝ) {B : ℝ}
    (hS : ∀ i ∈ triangleIndices n, 0 ≤ S i) (hB : 0 ≤ B)
    (hf : TriangleSymmetric f) (hf₀ : ∀ i ∈ allTriangleIndices n, 0 ≤ f i)
    (hstrict : ∀ i ∈ triangleStrict n, S i ≤ f i) (hties : ∀ i ∈ triangleTies n, S i ≤ B) :
    (∑ i ∈ triangleIndices n, S i*triangleCenteredMass n i) ≤
      (∑ i ∈ allTriangleIndices n, f i*trianglePolyMass n i)/6 +
        ((2*(n+1):ℕ):ℝ)*(B*(64/(n:ℝ)^2)) := by
  have hC_nonneg (i : PrimeTriple) (hi : TriangleIndex n i) : 0 ≤ triangleCenteredMass n i := by
    obtain ⟨ha,hb,hc,_⟩ := hi.node_bounds hn
    have ha' : 0 ≤ nodeExponent n i.1 := by linarith only [ha]
    have hb' : 0 ≤ nodeExponent n i.2.1 := by linarith only [hb]
    have hc' : 0 ≤ nodeExponent n i.2.2 := by linarith only [hc]
    unfold triangleCenteredMass
    positivity
  let F := fun i => f i*trianglePolyMass n i
  have hF : TriangleSymmetric F := fun σ i => by unfold F; rw [hf σ,trianglePolyMass_symmetric n σ]
  have hF₀ : ∀ i ∈ allTriangleIndices n, 0 ≤ F i := by
    intro i hi
    have hf' := hf₀ i hi
    unfold F trianglePolyMass ChenTriangle.Angle.cost ChenTriangle.Angle.major ChenTriangle.Angle.moment
    positivity
  have hstrict' : (∑ i ∈ triangleStrict n, S i*triangleCenteredMass n i) ≤
      (∑ i ∈ allTriangleIndices n, F i)/6 := by
    refine le_trans (sum_le_sum fun i hi => ?_) (triangle_sum_symmetrize F hF hF₀)
    have hi' := (mem_triangleStrict.mp hi).1
    have hS' := hS i (mem_triangleIndices.mpr hi')
    exact mul_le_mul (hstrict i hi) (triangleCentered_le_poly hn hi') (hC_nonneg i hi')
      (hS'.trans (hstrict i hi))
  have hties' : (∑ i ∈ triangleTies n, S i*triangleCenteredMass n i) ≤
      ((2*(n+1):ℕ):ℝ)*(B*(64/(n:ℝ)^2)) := by
    calc
      _ ≤ ∑ i ∈ triangleTies n, B*(64/(n:ℝ)^2) := by
        refine sum_le_sum (fun i hi => ?_)
        have h := mem_triangleIndices.mp (mem_filter.mp hi).1
        exact mul_le_mul (hties i hi) (triangleCentered_le_const hn h) (hC_nonneg i h) hB
      _ = ((triangleTies n).card:ℝ)*(B*(64/(n:ℝ)^2)) := by simp only [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (triangle_ties_card n)) (by positivity)
  rw [triangle_split_sum]
  exact add_le_add hstrict' hties'

end
end ChenSwitch

end PartOuterTriangleSymmetry
