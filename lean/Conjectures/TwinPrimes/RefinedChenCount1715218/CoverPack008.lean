import Conjectures.TwinPrimes.RefinedChenCount1715218.CoverPack003
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

section PartCoverBoxes

open Filter Finset Real ChenSwitch
open scoped Classical Topology

namespace Chen1715.Cover

noncomputable section

theorem source_count {ρ : ℝ} (hρ : 1 < ρ) (X : ℕ) (high : Bool) :
    ((sourcePrimes X high).card : ℝ) ≤
      cutoff X + ∑ i ∈ active ρ X high, ((chosen ρ i).card : ℝ) := by
  let tiny : Finset ℕ := (sourcePrimes X high).filter (fun (p : ℕ) => (p:ℝ)+2 ≤ cutoff X)
  let F := (active ρ X high).biUnion (chosen ρ)
  let counted := F.image (fun w => tripleProduct w-2)
  have hsub : sourcePrimes X high ⊆ tiny ∪ counted := by
    intro p hp
    by_cases h : (p:ℝ)+2 ≤ cutoff X
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    · obtain ⟨hpX,hpPrime,w,hw,hprod⟩ := mem_filter.mp hp
      have hw' := hw
      obtain ⟨hr,hs,ht,hrs,hst,_⟩ := hw'
      have hXp : p ≤ X := Nat.lt_succ_iff.mp (mem_range.mp hpX)
      have hprod' : tripleProduct w ≤ X+2 := hprod ▸ Nat.add_le_add_right hXp 2
      have hwin : InWindow X 0 w := by
        refine ⟨?_,hprod',?_⟩
        · rw [← hprod]
          have := hpPrime.pos
          omega
        · rw [← hprod, Nat.cast_add, Nat.cast_ofNat]
          exact lt_of_not_ge h
      have hi : tripleKey ρ w ∈ active ρ X high :=
        mem_filter.mpr ⟨tripleKey_mem_geoIndices hρ ⟨hr,hs,ht⟩ hprod',w,⟨hw,hwin⟩,rfl⟩
      have he : tripleProduct w-2 = p := by omega
      refine mem_union_right _ (mem_image.mpr ⟨w,mem_biUnion.mpr ⟨_,hi,?_⟩,he⟩)
      exact mem_filter.mpr ⟨(mem_geoBox hρ).mpr ⟨hr,hs,ht,rfl⟩,hrs.trans hst,he ▸ hpPrime⟩
  have hcut : 0 ≤ cutoff X := by
    unfold cutoff
    by_cases hX : X = 0
    · simp [hX]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (log_nonneg (by exact_mod_cast
      (show 1 ≤ X by omega))) _)
  have htiny : (tiny.card:ℝ) ≤ cutoff X := by
    have hsub' : tiny ⊆ range ⌊cutoff X⌋₊ := by
      intro p hp
      have h := (mem_filter.mp hp).2
      have h' := Nat.le_floor (a := cutoff X) (n := p+2) (by exact_mod_cast h)
      exact mem_range.mpr (by omega)
    exact (Nat.cast_le.mpr (by simpa using card_le_card hsub')).trans (Nat.floor_le hcut)
  have hcount : (counted.card:ℝ) ≤ ∑ i ∈ active ρ X high, ((chosen ρ i).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (card_image_le.trans card_biUnion_le)
  have hsum := (card_le_card hsub).trans (card_union_le tiny counted)
  exact (by exact_mod_cast hsum : ((sourcePrimes X high).card:ℝ) ≤
    (tiny.card:ℝ) + counted.card).trans (add_le_add htiny hcount)

theorem geo_prime_bounds {ρ : ℝ} (hρ : 1 < ρ) {i p : ℕ}
    (hp : p ∈ geoPrimes ρ i) :
    geoBase ρ i ≤ (p:ℝ) ∧ (p:ℝ) < ρ * geoBase ρ i := by
  obtain ⟨hP,hK⟩ := (mem_geoPrimes hρ).mp hp
  simpa only [hK] using geoKey_bounds hρ hP.pos

private theorem single_box {ρ : ℝ} (hρ : 1 < ρ) (hρ' : ρ ≤ 11/10)
    {i : ℕ} (hbig : 10 ≤ geoBase ρ i) :
    let R := endpoint (geoBase ρ i)
    let S := endpoint (ρ * geoBase ρ i)
    (9/10:ℝ) * geoBase ρ i ≤ R ∧ R ≤ S ∧ S ≤ 2*R ∧
      ∀ p ∈ geoPrimes ρ i, (p:ℝ) ≤ 2*R := by
  let u := geoBase ρ i
  let R := endpoint u
  let S := endpoint (ρ*u)
  have hu : 0 < u := exp_pos _
  have hv : 0 < ρ*u := mul_pos (by linarith) hu
  have hR := endpoint_bounds hu
  have hS := endpoint_bounds hv
  have h₁ : (9/10:ℝ)*u ≤ R := by
    change 10 ≤ u at hbig
    linarith only [hbig,hR.1]
  have h₂ : R ≤ S := Nat.sub_le_sub_right
    (Nat.ceil_mono (le_mul_of_one_le_left hu.le hρ.le)) 1
  have h₃ : ρ*u ≤ 2*R := by nlinarith only [h₁, mul_le_mul_of_nonneg_right hρ' hu.le]
  have h₄ : S ≤ 2*R := by
    exact_mod_cast hS.2.le.trans h₃
  exact ⟨h₁,h₂,h₄,fun p hp => (geo_prime_bounds hρ hp).2.le.trans h₃⟩

theorem box_parameters {ρ : ℝ} (hρ : 1 < ρ) (hρ' : ρ ≤ 11/10)
    {i w : PrimeTriple} (hw : w ∈ geoBox ρ i)
    (hrbig : 20 ≤ w.1) (hsbig : 20 ≤ w.2.1) (htbig : 20 ≤ w.2.2) :
    let N := middleLower ρ i
    let V := middleUpper ρ i
    let M := cofactorLower ρ i
    let R := smallLower ρ i
    let W := tripleProduct w
    N ≤ V ∧ V ≤ 2*N ∧
    (W:ℝ)/3 ≤ (N:ℝ)*M ∧ (N:ℝ)*M ≤ W ∧
    (w.2.1:ℝ)/2 ≤ N ∧ (N:ℝ) ≤ w.2.1 ∧ (w.1:ℝ)/2 ≤ R ∧
    (∀ t ∈ geoPrimes ρ i.2.2, (w.2.2:ℝ)/2 ≤ t) ∧
    (∀ m ∈ cofactorSet ρ i, m ∈ Icc M (2*M) ∧
      ∃ r ∈ Icc R (2*R), ∃ t ∈ geoPrimes ρ i.2.2, r.Prime ∧ m = r*t) := by
  obtain ⟨hr,hs,ht⟩ : _ ∧ _ ∧ _ := by simpa only [geoBox,mem_product] using hw
  let a := geoBase ρ i.1
  let b := geoBase ρ i.2.1
  let c := geoBase ρ i.2.2
  let N := middleLower ρ i
  let M := cofactorLower ρ i
  let R := smallLower ρ i
  have ha : 0 < a := exp_pos _
  have hb : 0 < b := exp_pos _
  have hc : 0 < c := exp_pos _
  have hρ₀ : 0 ≤ ρ := by linarith
  have ha' : a ≤ (w.1:ℝ) ∧ (w.1:ℝ) < ρ*a := geo_prime_bounds hρ hr
  have hb' : b ≤ (w.2.1:ℝ) ∧ (w.2.1:ℝ) < ρ*b := geo_prime_bounds hρ hs
  have hc' : c ≤ (w.2.2:ℝ) ∧ (w.2.2:ℝ) < ρ*c := geo_prime_bounds hρ ht
  have hbase {u : ℝ} {p : ℕ} (hu : 0 < u) (hp : (p:ℝ) < ρ*u)
      (h : 20 ≤ p) : 10 ≤ u := by
    have h' : (20:ℝ) ≤ p := by exact_mod_cast h
    nlinarith only [h',hp,mul_le_mul_of_nonneg_right hρ' hu.le]
  have haB := hbase ha ha'.2 hrbig
  have hbB := hbase hb hb'.2 hsbig
  have hcB := hbase hc hc'.2 htbig
  obtain ⟨hR,hRV,hR2,hRupper⟩ := single_box hρ hρ' (i := i.1) haB
  obtain ⟨hN,hNV,hV2,hNupper⟩ := single_box hρ hρ' (i := i.2.1) hbB
  have hM₁ : (9/10:ℝ)*(a*c) ≤ M := by
    change (9/10:ℝ)*(a*c) ≤ (⌊a*c⌋₊:ℝ)
    linarith only [Nat.sub_one_lt_floor (a*c), mul_le_mul haB hcB (by norm_num) ha.le]
  have hM₂ : (M:ℝ) ≤ a*c := Nat.floor_le (by positivity)
  have hN₂ : (N:ℝ) ≤ b := (endpoint_bounds hb).2.le
  have hWlo : (tripleProduct w:ℝ) ≤ (11/10:ℝ)^3*(a*c*b) := by
    have hbound {u v : ℝ} (hu : 0 ≤ u) (h : v < ρ*u) :
        v ≤ (11/10:ℝ)*u := h.le.trans (mul_le_mul_of_nonneg_right hρ' hu)
    simp only [tripleProduct,Nat.cast_mul]
    calc
      _ ≤ ((11/10:ℝ)*a)*((11/10:ℝ)*b)*((11/10:ℝ)*c) :=
        mul_le_mul (mul_le_mul (hbound ha.le ha'.2) (hbound hb.le hb'.2)
          (Nat.cast_nonneg _) (by positivity)) (hbound hc.le hc'.2)
          (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hWup : (N:ℝ)*M ≤ tripleProduct w := by
    simp only [tripleProduct,Nat.cast_mul]
    calc
      _ ≤ b*(a*c) := mul_le_mul hN₂ hM₂ (Nat.cast_nonneg _) hb.le
      _ = a*b*c := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul ha'.1 hb'.1 hb.le (Nat.cast_nonneg _))
        hc'.1 hc.le (by positivity)
  have hWthird : ((tripleProduct w:ℝ)/3) ≤ (N:ℝ)*M := by
    have hNM := mul_le_mul (show (9/10:ℝ)*b ≤ N from hN) hM₁
      (by positivity) (Nat.cast_nonneg N)
    linarith only [hWlo, hNM, show 0 ≤ a*c*b by positivity]
  refine ⟨hNV,hV2,hWthird,hWup,?_,hN₂.trans hb'.1,?_,?_,?_⟩
  · have h : (w.2.1:ℝ) ≤ 2*(N:ℝ) := hNupper _ hs
    change (w.2.1:ℝ)/2 ≤ N
    linarith
  · have h : (w.1:ℝ) ≤ 2*(R:ℝ) := hRupper _ hr
    change (w.1:ℝ)/2 ≤ R
    linarith
  · intro t ht'
    have hc'': c ≤ (t:ℝ) := (geo_prime_bounds hρ ht').1
    nlinarith only [hc'.2,hc'',mul_le_mul_of_nonneg_right hρ' hc.le]
  · intro m hm
    obtain ⟨⟨r,t⟩,hrt,rfl⟩ := mem_image.mp hm
    obtain ⟨hr',ht'⟩ := mem_product.mp hrt
    have hrB := geo_prime_bounds hρ hr'
    have htB := geo_prime_bounds hρ ht'
    have hmlo : M ≤ r*t := by
      exact_mod_cast hM₂.trans (mul_le_mul hrB.1 htB.1 hc.le (Nat.cast_nonneg r))
    have hmhi : r*t ≤ 2*M := by
      have h₁ : (r:ℝ) ≤ (11/10:ℝ)*a :=
        hrB.2.le.trans (mul_le_mul_of_nonneg_right hρ' ha.le)
      have h₂ : (t:ℝ) ≤ (11/10:ℝ)*c :=
        htB.2.le.trans (mul_le_mul_of_nonneg_right hρ' hc.le)
      have h₃ := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
      exact_mod_cast (show (r:ℝ)*(t:ℝ) ≤ 2*M from
        by linarith only [h₃,hM₁,show 0 ≤ a*c by positivity])
    have hr'lo : R ≤ r := by exact_mod_cast
      ((endpoint_bounds ha).2.le.trans hrB.1 : (R:ℝ) ≤ r)
    have hr'hi : r ≤ 2*R := by exact_mod_cast hRupper _ hr'
    exact ⟨mem_Icc.mpr ⟨hmlo,hmhi⟩,r,mem_Icc.mpr ⟨hr'lo,hr'hi⟩,
      t,ht',(mem_geoPrimes hρ).mp hr' |>.1,rfl⟩

end
end Chen1715.Cover

end PartCoverBoxes

section PartCoverSlabs

open Filter Finset Real ChenSwitch
open scoped Classical Topology

namespace Chen1715.Cover

noncomputable section

 
def angleDomain (high : Bool) (a b : ℝ) : Prop :=
  zCut ≤ a ∧ beta ≤ b ∧ a ≤ b ∧ a + 2*b ≤ 1 ∧
    (if high then beta ≤ a else a ≤ beta)

structure Slab where
  aLo : ℝ
  aHi : ℝ
  bLo : ℝ
  bHi : ℝ
  price : ℝ
  aLo_pos : 0 < aLo
  a_order : aLo ≤ aHi
  bLo_pos : 0 < bLo
  b_order : bLo ≤ bHi
  c_pos : 0 < 1 - bHi - aHi
  price_nonneg : 0 ≤ price

def Slab.Contains (s : Slab) (a b : ℝ) : Prop :=
  a ∈ Set.Icc s.aLo s.aHi ∧ b ∈ Set.Icc s.bLo s.bHi

def Slab.mass (s : Slab) : ℝ :=
  ((s.bHi-s.bLo)/s.bLo) *
    (log (s.aHi*(1-s.bHi-s.aLo)/(s.aLo*(1-s.bHi-s.aHi))) / (1-s.bHi))

def Slab.CoversPrice (s : Slab) : Prop :=
  ∀ b ∈ Set.Icc s.bLo s.bHi, (2:ℝ)/Triple.paidLevel b ≤ s.price

def SlabsCover {ι : Type*} (F : Finset ι) (slab : ι → Slab) (high : Bool) : Prop :=
  ∀ a b, angleDomain high a b → ∃ j ∈ F, (slab j).Contains a b

def slabTotal {ι : Type*} (F : Finset ι) (slab : ι → Slab) : ℝ :=
  ∑ j ∈ F, (slab j).price * (slab j).mass

theorem angles_project (high : Bool) {a b d : ℝ} (hd : 0 ≤ d)
    (ha : zCut ≤ a) (hb : beta ≤ b) (hab : a ≤ b) (hs : a+2*b ≤ 1+d)
    (hh : if high then beta ≤ a else a ≤ beta) :
    ∃ a' b', angleDomain high a' b' ∧ |a-a'| ≤ d ∧ |b-b'| ≤ d := by
  have hz : zCut ≤ beta := by norm_num [zCut,beta]
  have hβ : beta ≤ 1/3 := by norm_num [beta]
  let a' := min a (1/3)
  let b' := min b ((1-a')/2)
  have ha₁ : a' ≤ a := min_le_left _ _
  have ha₂ : a' ≤ 1/3 := min_le_right _ _
  have ha₃ : zCut ≤ a' := le_min ha (hz.trans hβ)
  have ha₄ : a-d ≤ a' := le_min (by linarith) (by linarith)
  have hb₁ : b' ≤ b := min_le_left _ _
  have hb₂ : b' ≤ (1-a')/2 := min_le_right _ _
  have hb₃ : beta ≤ b' := le_min hb (by linarith)
  have hb₄ : b-d ≤ b' := le_min (by linarith) (by linarith)
  have hab' : a' ≤ b' := le_min (ha₁.trans hab) (by linarith)
  have hh' : if high then beta ≤ a' else a' ≤ beta := by
    cases high
    · exact ha₁.trans hh
    · exact le_min hh hβ
  exact ⟨a',b',⟨ha₃,hb₃,hab',by linarith,hh'⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end
end Chen1715.Cover

end PartCoverSlabs

section PartCoverLocal

open Filter Finset Real ChenSwitch ChenCore
open scoped Classical Topology

namespace Chen1715.Cover

noncomputable section

def LocalRectangleUpper : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ W : ℕ in atTop, ∀ (b : ℝ) (N V M R : ℕ) (J : Finset ℕ),
      b ∈ Set.Icc (33/100:ℝ) (56/125) →
      (W:ℝ)^b/2 ≤ N → (N:ℝ) ≤ 2*(W:ℝ)^b →
      N ≤ V → V ≤ 2*N →
      (W:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(W:ℝ) →
      (W:ℝ)^(1/10:ℝ) ≤ R → J ⊆ Icc M (2*M) →
      (∀ m ∈ J, ∃ r ∈ Icc R (2*R), ∃ t : ℕ, r.Prime ∧ t.Prime ∧
        (W:ℝ)^(1/4:ℝ) ≤ t ∧ m = r*t) →
      ((rectangleSelected N V J).card:ℝ) ≤
        (((Ioc N V).filter Nat.Prime).card:ℝ) * J.card *
          (((2:ℝ)/Triple.paidLevel b + η)*(2*twinConst)/log W) +
        K*(W:ℝ)/(log W)^8

theorem tripleLevel_eq (x : ℝ) :
    Triple.tripleLevel x = max (Triple.pascadiLevel x) (Triple.liLevel x) := by
  unfold Triple.tripleLevel Triple.pascadiLevel Triple.liLevel
  split_ifs with hx
  · rw [max_eq_left]
    exact le_min ((min_le_right _ _).trans (by linarith))
      ((min_le_left _ _).trans (by linarith))
  · rw [max_eq_right]
    exact le_min ((min_le_left _ _).trans (by linarith))
      ((min_le_left _ _).trans (by linarith))

theorem paid_pos {b : ℝ} (hb : b ∈ Set.Icc (33/100:ℝ) (56/125)) :
    (1/2:ℝ) ≤ Triple.paidLevel b := by
  obtain ⟨hl,hu⟩ := hb
  unfold Triple.paidLevel
  rw [tripleLevel_eq]
  have hh : 1/2+1/100000 ≤ Triple.pascadiLevel b := by
    unfold Triple.pascadiLevel
    exact le_min (by linarith) (by linarith)
  linarith only [hh,le_max_left (Triple.pascadiLevel b) (Triple.liLevel b)]

theorem paid_shift {b b' d : ℝ} (hb : |b-b'| ≤ d) :
    Triple.paidLevel b' ≤ Triple.paidLevel b + d := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  have hd := (abs_nonneg _).trans hb
  unfold Triple.paidLevel
  rw [tripleLevel_eq,tripleLevel_eq]
  have hmin (x y X Y : ℝ) (hx : x ≤ X+d) (hy : y ≤ Y+d) :
      min x y ≤ min X Y+d := by
    rcases le_total X Y with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans hx
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hy
  have hp : Triple.pascadiLevel b' ≤ Triple.pascadiLevel b + d := by
    unfold Triple.pascadiLevel
    exact hmin _ _ _ _ (by linarith) (by linarith)
  have hl : Triple.liLevel b' ≤ Triple.liLevel b + d := by
    unfold Triple.liLevel
    exact hmin _ _ _ _ (by linarith) (by linarith)
  have h : max (Triple.pascadiLevel b') (Triple.liLevel b') ≤
      max (Triple.pascadiLevel b) (Triple.liLevel b)+d :=
    max_le (hp.trans (add_le_add (le_max_left _ _) le_rfl))
      (hl.trans (add_le_add (le_max_right _ _) le_rfl))
  linarith only [h]

theorem price_shift {b b' d : ℝ} (hb : b ∈ Set.Icc (33/100:ℝ) (56/125))
    (hb' : b' ∈ Set.Icc (33/100:ℝ) (56/125)) (h : |b-b'| ≤ d) :
    (2:ℝ)/Triple.paidLevel b ≤ 2/Triple.paidLevel b' + 8*d := by
  let x := Triple.paidLevel b
  let y := Triple.paidLevel b'
  have hx : 1/2 ≤ x := paid_pos hb
  have hy : 1/2 ≤ y := paid_pos hb'
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hd := (abs_nonneg _).trans h
  have hxy : y ≤ x+d := paid_shift h
  have hm : (1/4:ℝ) ≤ x*y := by
    nlinarith only [mul_le_mul hx hy (by norm_num : (0:ℝ) ≤ 1/2) hx'.le]
  calc
    _ = 2/y + (2*(y-x))/(x*y) := by change 2/x = _; field_simp; ring
    _ ≤ 2/y + 8*d := by
      gcongr
      apply (div_le_iff₀ (mul_pos hx' hy')).mpr
      nlinarith only [hxy,mul_le_mul_of_nonneg_right hm (show 0 ≤ 8*d by positivity)]

theorem rpow_exponent {W p : ℕ} (hW : 1 < W) (hp : 0 < p) :
    (W:ℝ)^(exponent W p) = p := by
  have hL := log_pos (show (1:ℝ) < W by exact_mod_cast hW)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  rw [rpow_def_of_pos (by positivity),exponent,mul_div_left_comm,
    div_self hL.ne',mul_one,exp_log hp']

theorem exponent_mono {W p q : ℕ} (hW : 1 < W) (hp : 0 < p) (hpq : p ≤ q) :
    exponent W p ≤ exponent W q := by
  unfold exponent
  exact div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hp)
    (by exact_mod_cast hpq)) (log_nonneg (by exact_mod_cast (show 1 ≤ W by omega)))

theorem scale_close {X W p : ℕ} (hW : 1 < W) (hp : 0 < p) (hpW : p ≤ W)
    {d : ℝ} (hWX : |exponent X W-1| ≤ d) :
    |exponent X p - exponent W p| ≤ d := by
  have hL := log_pos (show (1:ℝ) < W by exact_mod_cast hW)
  have h₁ : 0 ≤ exponent W p := div_nonneg (log_nonneg (by exact_mod_cast hp)) hL.le
  have h₂ : exponent W p ≤ 1 := (exponent_mono hW hp hpW).trans_eq (by
    unfold exponent; exact div_self hL.ne')
  have he : exponent X p = exponent W p * exponent X W := by
    unfold exponent
    field_simp
  rw [he,← mul_sub_one,abs_mul,abs_of_nonneg h₁]
  exact (mul_le_mul_of_nonneg_left hWX h₁).trans
    (mul_le_of_le_one_left ((abs_nonneg _).trans hWX) h₂)

theorem factor_le_product {w : PrimeTriple} (hr : 0 < w.1) (hs : 0 < w.2.1)
    (ht : 0 < w.2.2) :
    w.1 ≤ tripleProduct w ∧ w.2.1 ≤ tripleProduct w ∧ w.2.2 ≤ tripleProduct w := by
  unfold tripleProduct
  exact ⟨(Nat.le_mul_of_pos_right _ hs).trans (Nat.le_mul_of_pos_right _ ht),
    (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_mul_of_pos_right _ ht),
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hr hs)⟩

theorem local_ranges {ρ d : ℝ} (hρ : 1 < ρ) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (W₀ : ℕ) :
    ∀ᶠ X : ℕ in atTop, 1 < X ∧
      ∀ (high : Bool) (i w : PrimeTriple), w ∈ geoBox ρ i → live X high w →
        let W := tripleProduct w
        W₀ ≤ W ∧ 1 < W ∧ |exponent X W-1| ≤ d ∧
        |exponent X w.2.1 - exponent W w.2.1| ≤ d ∧
        exponent W w.2.1 ∈ Set.Icc (33/100:ℝ) (56/125) ∧
        20 ≤ w.1 ∧ 20 ≤ w.2.1 ∧ 20 ≤ w.2.2 ∧
        (W:ℝ)^(1/10:ℝ) ≤ (w.1:ℝ)/2 ∧ (W:ℝ)^(1/4:ℝ) ≤ (w.2.2:ℝ)/2 := by
  have hh : Tendsto (fun W : ℝ => W ^ (1/250:ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hh' : Tendsto (fun W : ℝ => W ^ (13/125:ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hh.eventually (eventually_ge_atTop (2:ℝ)))
  obtain ⟨V,hV⟩ := eventually_atTop.mp (hh'.eventually (eventually_ge_atTop (20:ℝ)))
  let T := max 2 (max (W₀:ℝ) (max U V))
  have hT : 0 < T := by
    unfold T
    exact (by norm_num : (0:ℝ) < 2).trans_le (le_max_left _ _)
  filter_upwards [cutoff_log_uniform hρ hd, eventually_gt_atTop (1:ℕ),
    log_nat_tendsto.eventually (eventually_ge_atTop (2*log T)),
    log_nat_tendsto.eventually (eventually_ge_atTop (0:ℝ))] with X hLog hX hLarge hL₀
  refine ⟨hX,?_⟩
  intro high i w hw hlive
  have hsLive := hlive.1
  obtain ⟨hr,hs,ht,hrs,hst,ha,hb,_⟩ := hsLive
  let W := tripleProduct w
  obtain ⟨_,hU',hL'⟩ := geoBox_window hρ hw hlive.2 hw
  obtain ⟨hW₀,hWX⟩ := hLog (W:ℝ) hL' hU'
  have hLX : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  have hLW : log T ≤ log (W:ℝ) := by
    have hL := (le_div_iff₀ hLX).mp (show 1-d ≤ log (W:ℝ)/log X by
      have h := (abs_le.mp hWX).1
      unfold exponent at h
      linarith)
    calc
      log T ≤ (1/2:ℝ)*log X := by linarith only [hLarge]
      _ ≤ (1-d)*log X := mul_le_mul_of_nonneg_right (by linarith only [hd']) hL₀
      _ ≤ _ := hL
  have hTW : T ≤ (W:ℝ) := (log_le_log_iff hT hW₀).mp hLW
  have hW : 1 < W := by
    have h : (2:ℝ) ≤ W := (le_max_left _ _).trans hTW
    exact (by norm_num : (1:ℝ) < 2).trans_le h |> Nat.cast_lt.mp
  have ⟨hrW,hsW,htW⟩ := factor_le_product hr.pos hs.pos ht.pos
  have har := abs_le.mp (scale_close hW hr.pos hrW hWX)
  have hsC := scale_close hW hs.pos hsW hWX
  have hbr := (abs_le.mp hsC).2
  change |exponent X w.2.1-exponent W w.2.1| ≤ d at hsC
  have har₁ : (13/125:ℝ) ≤ exponent W w.1 := by
    unfold zCut at ha
    linarith only [ha,har.2,hd']
  have hbr₁ : (33/100:ℝ) ≤ exponent W w.2.1 := by
    unfold beta at hb
    linarith only [hb,hbr,hd']
  have hct : exponent W w.2.1 ≤ exponent W w.2.2 := exponent_mono hW hs.pos hst.le
  have hsum := exponent_product (X := W) hr.pos hs.pos ht.pos
  have hWone : exponent W W = 1 := div_self (log_pos (by exact_mod_cast hW)).ne'
  change exponent W W = _ at hsum
  rw [hWone] at hsum
  have hbr₂ : exponent W w.2.1 ≤ 56/125 := by linarith only [hsum,har₁,hct]
  have h1W : (1:ℝ) ≤ W := by exact_mod_cast hW.le
  have hrr : (W:ℝ)^(13/125:ℝ) ≤ w.1 :=
    (rpow_le_rpow_of_exponent_le h1W har₁).trans_eq (rpow_exponent hW hr.pos)
  have htt : (W:ℝ)^(127/500:ℝ) ≤ w.2.2 :=
    (rpow_le_rpow_of_exponent_le h1W (show (127/500:ℝ) ≤ exponent W w.2.2 by
      linarith only [hct,hbr₁])).trans_eq (rpow_exponent hW ht.pos)
  have hU'' : 2 ≤ (W:ℝ)^(1/250:ℝ) :=
    hU _ ((le_max_left U V).trans ((le_max_right (W₀:ℝ) _).trans
      ((le_max_right (2:ℝ) _).trans hTW)))
  have hV'' : 20 ≤ (W:ℝ)^(13/125:ℝ) :=
    hV _ ((le_max_right U V).trans ((le_max_right (W₀:ℝ) _).trans
      ((le_max_right (2:ℝ) _).trans hTW)))
  have hrbig : 20 ≤ w.1 := by exact_mod_cast hV''.trans hrr
  have small {t : ℝ} {n : ℕ} (hn : (W:ℝ)^(t+1/250) ≤ n) :
      (W:ℝ)^t ≤ (n:ℝ)/2 := by
    rw [rpow_add hW₀] at hn
    nlinarith only [hn, mul_le_mul_of_nonneg_left hU'' (rpow_nonneg hW₀.le t)]
  refine ⟨?_,hW,hWX,hsC,⟨hbr₁,hbr₂⟩,hrbig,hrbig.trans hrs.le,
    hrbig.trans (hrs.le.trans hst.le),small ?_,small ?_⟩
  · exact_mod_cast ((le_max_left (W₀:ℝ) _).trans ((le_max_right (2:ℝ) _).trans hTW))
  · convert hrr using 2 <;> norm_num
  · convert htt using 2 <;> norm_num

end
end Chen1715.Cover

end PartCoverLocal

section PartCoverHarmonic

open Filter Finset Real ChenSwitch MeasureTheory
open scoped Classical Topology

namespace Chen1715.Cover

noncomputable section

def angularHarmonic (a b D : ℝ) : ℝ := log (b*(D-a)/(a*(D-b)))/D

private def density (D x : ℝ) : ℝ := 1/(x*(D-x))

private theorem density_continuous {a b D : ℝ} (ha : 0 < a) (hb : b < D) :
    ContinuousOn (density D) (Set.Icc a b) := by
  unfold density
  refine continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
  intro x hx
  exact (mul_pos (ha.trans_le hx.1) (sub_pos.mpr (hx.2.trans_lt hb))).ne'

theorem angularHarmonic_integral {a b D : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < D) :
    (∫ x in a..b, density D x) = angularHarmonic a b D := by
  have hb₀ := ha.trans_le hab
  have hDa := sub_pos.mpr (hab.trans_lt hb)
  have hDb := sub_pos.mpr hb
  have hD := hb₀.trans hb
  let f (x : ℝ) := (log x - log (D-x))/D
  have hf (x : ℝ) (hx : x ∈ Set.uIcc a b) : HasDerivAt f (density D x) x := by
    rw [Set.uIcc_of_le hab] at hx
    have hx₀ := ha.trans_le hx.1
    have hDx := sub_pos.mpr (hx.2.trans_lt hb)
    have h₁ := hasDerivAt_log hx₀.ne'
    have h₂ := (hasDerivAt_log hDx.ne').comp x
      ((hasDerivAt_const x D).sub (hasDerivAt_id x))
    have hh := (h₁.sub h₂).div_const D
    have he : (x⁻¹ + (D-x)⁻¹)/D = density D x := by
      unfold density
      field_simp
      ring
    simpa [f, Function.comp_def, he] using hh
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf
    ((density_continuous ha hb).intervalIntegrable_of_Icc hab)]
  unfold f angularHarmonic
  rw [log_div (mul_pos hb₀ hDa).ne' (mul_pos ha hDb).ne',
    log_mul hb₀.ne' hDa.ne',log_mul ha.ne' hDb.ne']
  ring

theorem angularHarmonic_nonneg {a b D : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < D) :
    0 ≤ angularHarmonic a b D := by
  rw [← angularHarmonic_integral ha hab hb]
  apply intervalIntegral.integral_nonneg hab
  intro x hx
  exact div_nonneg zero_le_one (mul_nonneg (ha.le.trans hx.1) (sub_nonneg.mpr (hx.2.trans hb.le)))

private theorem grid_covers (g : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    {x : ℝ} (h₀ : g 0 ≤ x) (h₁ : x ≤ g n) :
    ∃ i ∈ range n, g i ≤ x ∧ x ≤ g (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : g n ≤ x
    · exact ⟨n,mem_range.mpr (by omega),h,h₁⟩
    · have hpos : 0 < n := by
        by_contra! hh
        have he : n = 0 := by omega
        exact h (he ▸ h₀)
      obtain ⟨i,hi,hl,hu⟩ := ih hpos (le_of_not_ge h)
      exact ⟨i,mem_range.mpr (by have := mem_range.mp hi; omega),hl,hu⟩

theorem weighted_primeBand_upper {a b D ε : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b < D) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (∑ p ∈ primeBand X a b, (p:ℝ)⁻¹/(D-exponent X p)) ≤ angularHarmonic a b D+ε := by
  let J := angularHarmonic a b D
  have hJ := angularHarmonic_nonneg ha hab hb
  have hcon : ContinuousAt (fun e : ℝ => (1+e)^3*J) 0 := by fun_prop
  have h₀ : (1+(0:ℝ))^3*J < J+ε/2 := by simp; linarith
  have hE : ∀ᶠ e : ℝ in 𝓝[>] 0, (1+e)^3*J < J+ε/2 :=
    (hcon.eventually (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Set.Ioi 0 := self_mem_nhdsWithin
  obtain ⟨e,heJ',he'⟩ := (hE.and hPos).exists
  change 0 < e at he'
  
  let k := min a (D-b)
  have hk : 0 < k := lt_min ha (sub_pos.mpr hb)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 ((b-a)/(e*k)))
  have hnR : (0:ℝ) < n := zero_lt_one.trans ((le_max_left _ _).trans_lt hn)
  have hnN : 0 < n := by exact_mod_cast hnR
  let h := (b-a)/(n:ℝ)
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hnR.le
  have hh' : h ≤ e*k := by
    have H := (div_lt_iff₀ (mul_pos he' hk)).mp ((le_max_right _ _).trans_lt hn)
    exact (div_le_iff₀ hnR).mpr (by simpa only [mul_comm (e*k) (n:ℝ)] using H.le)
  let g (i : ℕ) := a + (i:ℝ)*h
  have hg : Monotone g := by
    intro i j hij
    exact add_le_add (le_refl a) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh)
  have hg₀ : g 0 = a := by simp [g]
  have hgn : g n = b := by
    unfold g h
    field_simp
    ring
  have hgi (i : ℕ) : g (i+1)-g i = h := by simp [g,Nat.cast_add,add_mul]
  let δ := min e (ε*(D-b)/(2*n))
  have hδ : 0 < δ := lt_min he' (by positivity)
  have hδ' : δ ≤ e := min_le_left _ _
  have hδerr : (n:ℝ)*(δ/(D-b)) ≤ ε/2 := by
    have hd := min_le_right e (ε*(D-b)/(2*n))
    have heq : (n:ℝ)*(ε*(D-b)/(2*n)/(D-b)) = ε/2 := by field_simp
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd (sub_nonneg.mpr hb.le))
      hnR.le).trans_eq heq
  filter_upwards [log_nat_tendsto.eventually (prime_harmonic_log_band ha hδ),
    eventually_gt_atTop (1:ℕ)] with X hP hX
  let C := primeBand X a b
  let own (p : ℕ) := if hp : ∃ i ∈ range n, g i ≤ exponent X p ∧ exponent X p ≤ g (i+1)
    then hp.choose else 0
  have hOwn {p : ℕ} (hp : p ∈ C) :
      own p ∈ range n ∧ g (own p) ≤ exponent X p ∧ exponent X p ≤ g (own p+1) := by
    have hexp := (mem_primeBand hX).mp hp
    have h := grid_covers g hnN (hg₀.symm ▸ hexp.2.1) (hgn.symm ▸ hexp.2.2)
    simpa only [own, dite_eq_left h] using h.choose_spec
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  let wt (p : ℕ) := (p:ℝ)⁻¹/(D-exponent X p)
  rw [← sum_fiberwise_of_maps_to (s := C) (t := range n) (g := own)
    (fun p hp => (hOwn hp).1) wt]
  have hsplit (i : ℕ) (hi : i ∈ range n) :
      (∑ p ∈ C.filter (fun p => own p = i), wt p) ≤
        (1+e)^3*(∫ x in g i..g (i+1), density D x) + δ/(D-b) := by
    let F := C.filter (fun p => own p = i)
    let l := g i
    let u := g (i+1)
    have hli : a ≤ l := hg₀ ▸ hg (Nat.zero_le i)
    have hui : u ≤ b := hgn ▸ hg (Nat.succ_le_of_lt (mem_range.mp hi))
    have hlu : l ≤ u := hg (by omega)
    have hl : 0 < l := ha.trans_le hli
    have hDu : 0 < D-u := sub_pos.mpr (hui.trans_lt hb)
    have hDl : 0 < D-l := sub_pos.mpr (hlu.trans_lt (hui.trans_lt hb))
    have hyd : 0 < D-b := sub_pos.mpr hb
    have expBand {p : ℕ} (hp : p ∈ F) :
        p.Prime ∧ l ≤ exponent X p ∧ exponent X p ≤ u := by
      obtain ⟨hC,heq⟩ := mem_filter.mp hp
      have h := (hOwn hC).2
      rw [heq] at h
      exact ⟨((mem_primeBand hX).mp hC).1,h⟩
    have hpSum := hP l u hli hlu F (fun p hp => by
      obtain ⟨hP',hp₁,hp₂⟩ := expBand hp
      exact ⟨hP',(le_div_iff₀ hL).mp hp₁,(div_le_iff₀ hL).mp hp₂⟩)
    have hstep : u-l = h := hgi i
    have hx : u ≤ (1+e)*l := by
      have hz := mul_le_mul_of_nonneg_left ((min_le_left a (D-b)).trans hli) he'.le
      linarith only [hz,hh',hstep]
    have hy : D-l ≤ (1+e)*(D-u) := by
      have hz := mul_le_mul_of_nonneg_left
        ((min_le_right a (D-b)).trans (sub_le_sub_left hui D)) he'.le
      linarith only [hz,hh',hstep]
    have hintegral : (u-l)/(u*(D-l)) ≤ ∫ x in l..u, density D x := by
      rw [show (u-l)/(u*(D-l)) = (∫ _x : ℝ in l..u, (1:ℝ)/(u*(D-l))) by
        simp [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
        ring]
      apply intervalIntegral.integral_mono_on hlu intervalIntegrable_const
        ((density_continuous hl (hui.trans_lt hb)).intervalIntegrable_of_Icc hlu)
      intro x hx'
      unfold density
      exact one_div_le_one_div_of_le (mul_pos (hl.trans_le hx'.1)
        (sub_pos.mpr (hx'.2.trans_lt (hui.trans_lt hb))))
        (mul_le_mul hx'.2 (sub_le_sub_left hx'.1 _) (by linarith only [hDu,hx'.2])
          (hl.le.trans hlu))
    have hmult : u*(D-l) ≤ ((1+e)^2)*(l*(D-u)) := by
      have hm := mul_le_mul hx hy hDl.le (show 0 ≤ (1+e)*l by positivity)
      convert hm using 1 <;> ring
    have hcomp : (u-l)/(l*(D-u)) ≤ (1+e)^2*((u-l)/(u*(D-l))) := by
      have hp : 0 < u*(D-l) := mul_pos (hl.trans_le hlu) hDl
      apply (div_le_iff₀ (mul_pos hl hDu)).mpr
      rw [show (1+e)^2*((u-l)/(u*(D-l)))*(l*(D-u)) =
        ((u-l)*((1+e)^2*(l*(D-u))))/(u*(D-l)) by ring]
      exact (le_div_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hmult (sub_nonneg.mpr hlu))
    have hmain : (1+δ)*((u-l)/(l*(D-u))) ≤ (1+e)^3*(∫ x in l..u, density D x) := by
      calc
        _ ≤ (1+e)*((1+e)^2*((u-l)/(u*(D-l)))) :=
          mul_le_mul (by linarith only [hδ']) hcomp
            (div_nonneg (sub_nonneg.mpr hlu) (mul_nonneg hl.le hDu.le))
            (by positivity)
        _ = (1+e)^3*((u-l)/(u*(D-l))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hintegral (by positivity)
    calc
      (∑ p ∈ F, wt p) ≤ ∑ p ∈ F, (p:ℝ)⁻¹/(D-u) := by
        apply sum_le_sum
        intro p hp
        exact div_le_div_of_nonneg_left (by positivity) hDu
          (sub_le_sub_left (expBand hp).2.2 D)
      _ = (∑ p ∈ F, (p:ℝ)⁻¹)/(D-u) := by simp [div_eq_mul_inv,sum_mul]
      _ ≤ ((1+δ)*((u-l)/l)+δ)/(D-u) := div_le_div_of_nonneg_right hpSum hDu.le
      _ = (1+δ)*((u-l)/(l*(D-u)))+δ/(D-u) := by rw [div_mul_eq_div_div_swap]; ring
      _ ≤ _ := add_le_add hmain (div_le_div_of_nonneg_left hδ.le hyd
        (sub_le_sub_left hui D))
  calc
    _ ≤ ∑ i ∈ range n, ((1+e)^3*(∫ x in g i..g (i+1), density D x) + δ/(D-b)) :=
      sum_le_sum hsplit
    _ = (1+e)^3*J+(n:ℝ)*(δ/(D-b)) := by
      rw [sum_add_distrib,← mul_sum, intervalIntegral.sum_integral_adjacent_intervals,
        hg₀,hgn,angularHarmonic_integral ha hab hb]
      · simp [J]
      · intro i hi
        have hlo : a ≤ g i := hg₀ ▸ hg (Nat.zero_le i)
        have hhi : g (i+1) ≤ b := hgn ▸ hg (Nat.succ_le_of_lt hi)
        exact (density_continuous (ha.trans_le hlo) (hhi.trans_lt hb)).intervalIntegrable_of_Icc
          (hg (by omega))
    _ ≤ J+ε := by linarith only [heJ', hδerr]

end
end Chen1715.Cover

end PartCoverHarmonic

section PartCoverMass

open Filter Finset Real ChenSwitch
open scoped Classical Topology

namespace Chen1715.Cover

noncomputable section

def Slab.leftA (s : Slab) (d : ℝ) : ℝ := s.aLo-2*d
def Slab.rightA (s : Slab) (d : ℝ) : ℝ := s.aHi+2*d
def Slab.leftB (s : Slab) (d : ℝ) : ℝ := s.bLo-2*d
def Slab.rightB (s : Slab) (d : ℝ) : ℝ := s.bHi+2*d

def Slab.paddedMass (s : Slab) (d : ℝ) : ℝ :=
  ((1+d)*((s.rightB d-s.leftB d)/s.leftB d)+d) *
    (angularHarmonic (s.leftA d) (s.rightA d) (1-s.rightB d)+d)

theorem Slab.paddedMass_zero (s : Slab) : s.paddedMass 0 = s.mass := by
  simp [Slab.paddedMass, Slab.leftA, Slab.rightA, Slab.leftB, Slab.rightB,
    Slab.mass, angularHarmonic]

theorem Slab.paddedMass_continuous (s : Slab) : ContinuousAt s.paddedMass 0 := by
  have hden : 0 < 1-s.bHi-s.aHi := s.c_pos
  have hhigh : 0 < s.aHi := s.aLo_pos.trans_le s.a_order
  have hD : 0 < 1-s.bHi := by linarith
  have h₂ : 0 < 1-s.bHi-s.aLo := by linarith [s.a_order]
  have hb₀ := s.bLo_pos
  have ha₀ := s.aLo_pos
  have hLog : (s.aHi*(1-s.bHi-s.aLo)/(s.aLo*(1-s.bHi-s.aHi))) ≠ 0 := by positivity
  have hb' : s.bLo ≠ 0 := hb₀.ne'
  have hD' : 1-s.bHi ≠ 0 := hD.ne'
  have hden' : s.aLo*(1-s.bHi-s.aHi) ≠ 0 := (mul_pos ha₀ hden).ne'
  unfold Slab.paddedMass Slab.leftA Slab.rightA Slab.leftB Slab.rightB angularHarmonic
  set_option maxHeartbeats 500000 in
  fun_prop (disch := (simp only [mul_zero,sub_zero,add_zero]; assumption))

theorem Slab.domains_eventually (s : Slab) :
    ∀ᶠ d : ℝ in 𝓝 0,
      0 < s.leftA d ∧ 0 < s.leftB d ∧ s.rightA d < 1-s.rightB d := by
  have h₁ : ContinuousAt s.leftA 0 := by unfold Slab.leftA; fun_prop
  have h₂ : ContinuousAt s.leftB 0 := by unfold Slab.leftB; fun_prop
  have h₃ : ContinuousAt (fun d => 1-s.rightB d-s.rightA d) 0 := by
    unfold Slab.rightA Slab.rightB
    fun_prop
  have h₁' : 0 < s.leftA 0 := by simpa [Slab.leftA] using s.aLo_pos
  have h₂' : 0 < s.leftB 0 := by simpa [Slab.leftB] using s.bLo_pos
  have h₃' : 0 < 1-s.rightB 0-s.rightA 0 := by
    simpa [Slab.rightB, Slab.rightA] using s.c_pos
  filter_upwards [h₁.eventually (lt_mem_nhds h₁'),h₂.eventually (lt_mem_nhds h₂'),
    h₃.eventually (lt_mem_nhds h₃')] with d hd₁ hd₂ hd₃
  exact ⟨hd₁,hd₂,sub_pos.mp hd₃⟩

theorem Slab.paddedMass_nonneg (s : Slab) {d : ℝ} (hd : 0 ≤ d)
    (ha : 0 < s.leftA d) (hb : 0 < s.leftB d)
    (hc : s.rightA d < 1-s.rightB d) : 0 ≤ s.paddedMass d := by
  have hA : s.leftA d ≤ s.rightA d := by
    unfold Slab.leftA Slab.rightA
    linarith only [s.a_order,hd]
  have hB : 0 ≤ s.rightB d-s.leftB d := by
    unfold Slab.leftB Slab.rightB
    linarith only [s.b_order,hd]
  have hH := angularHarmonic_nonneg ha hA hc
  unfold Slab.paddedMass
  positivity

def Slab.paddedTriples (s : Slab) (d : ℝ) (X : ℕ) (B : ℝ) : Finset PrimeTriple :=
  ((primeBand X (s.leftA d) (s.rightA d)).sigma (fun _r =>
    (primeBand X (s.leftB d) (s.rightB d)).sigma (fun _s => primeFibre 0 B _r _s))).map
      tripleEmbedding

theorem Slab.mem_paddedTriples (s : Slab) {d B : ℝ} {X : ℕ} (hX : 1 < X) {w : PrimeTriple} :
    w ∈ s.paddedTriples d X B ↔ w.1.Prime ∧ w.2.1.Prime ∧ w.2.2.Prime ∧
      exponent X w.1 ∈ Set.Icc (s.leftA d) (s.rightA d) ∧
      exponent X w.2.1 ∈ Set.Icc (s.leftB d) (s.rightB d) ∧
      (tripleProduct w:ℝ) ≤ B := by
  rcases w with ⟨r,u,t⟩
  rw [Slab.paddedTriples,Finset.mem_map]
  constructor
  · rintro ⟨⟨r',u',t'⟩,hw,he⟩
    change (r',u',t') = (r,u,t) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    simp only [mem_sigma,mem_primeBand hX] at hw
    obtain ⟨⟨hr,hr'⟩,⟨hu,hu'⟩,ht⟩ := hw
    obtain ⟨ht',_,hB⟩ := (mem_primeFibre hr.pos hu.pos).mp ht
    exact ⟨hr,hu,ht',hr',hu',by simpa only [tripleProduct,Nat.cast_mul] using hB⟩
  · rintro ⟨hr,hu,ht,hr',hu',hB⟩
    refine ⟨⟨r,u,t⟩,?_,rfl⟩
    simp only [mem_sigma,mem_primeBand hX,mem_primeFibre hr.pos hu.pos]
    exact ⟨⟨hr,hr'⟩,⟨hu,hu'⟩,ht,by
      have hR : 0 < (r:ℝ) := Nat.cast_pos.mpr hr.pos
      have hU : 0 < (u:ℝ) := Nat.cast_pos.mpr hu.pos
      have hT : 0 < (t:ℝ) := Nat.cast_pos.mpr ht.pos
      positivity, by simpa only [tripleProduct,Nat.cast_mul] using hB⟩

private theorem moving_fibres {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ X : ℕ in atTop, ∀ (B D : ℝ) (r s : ℕ),
      (X:ℝ) ≤ B → 0 < r → 0 < s → exponent X s ≤ 1-D →
      c ≤ D-exponent X r →
      ((primeFibre 0 B r s).card:ℝ) ≤
        ((1+d)*B/log X)*((r:ℝ)⁻¹/(D-exponent X r))*(s:ℝ)⁻¹ := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (prime_interval_uniform hd)
  have hbig := tendsto_exp_atTop.comp (log_nat_tendsto.const_mul_atTop hc)
  filter_upwards [hbig.eventually (eventually_ge_atTop T),
    eventually_gt_atTop (1:ℕ)] with X hXbig hX
  intro B D r s hB hr hs hD hC
  let u := (r:ℝ)*s
  have hXr : (1:ℝ) < X := by exact_mod_cast hX
  have hL := log_pos hXr
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hu : 0 < u := mul_pos hr' hs'
  have hb := (zero_lt_one.trans hXr).trans_le hB
  have logLo : (D-exponent X r)*log X ≤ log (B/u) := by
    have h₁ := (div_le_iff₀ hL).mp hD
    have h₂ : exponent X r * log X = log (r:ℝ) := by
      unfold exponent
      exact div_mul_cancel₀ _ hL.ne'
    have h₃ := log_le_log (zero_lt_one.trans hXr) hB
    rw [log_div hb.ne' hu.ne', log_mul hr'.ne' hs'.ne']
    linarith only [h₁,h₂,h₃]
  have hLc := (mul_le_mul_of_nonneg_right hC hL.le).trans logLo
  have ht := hXbig.trans ((le_log_iff_exp_le (div_pos hb hu)).mp hLc)
  have hp := (abs_le.mp (hT (B/u) ht 0 le_rfl (div_nonneg hb.le hu.le))).2
  have hcard : ((primeFibre 0 B r s).card:ℝ) * ((D-exponent X r)*log X) ≤ (1+d)*B/u := by
    have hh : ((primeFibre 0 B r s).card:ℝ) * log (B/u) ≤ (1+d)*B/u := by
      change (((primesUpTo (B/u) \ primesUpTo (0/u)).card:ℝ)) * log (B/u) ≤ _
      simp only [zero_div,sub_zero] at hp ⊢
      linarith only [hp, show (1+d)*B/u = B/u + d*(B/u) by ring]
    exact (mul_le_mul_of_nonneg_left logLo (by positivity)).trans hh
  refine ((le_div_iff₀ (mul_pos (hc.trans_le hC) hL)).mpr hcard).trans_eq ?_
  unfold u
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem Slab.paddedTriples_upper (s : Slab) {d : ℝ} (hd : 0 < d)
    (ha : 0 < s.leftA d) (hb : 0 < s.leftB d) (hc : s.rightA d < 1-s.rightB d) :
    ∀ᶠ X : ℕ in atTop, ∀ B : ℝ, (X:ℝ) ≤ B →
      ((s.paddedTriples d X B).card:ℝ) ≤ ((1+d)*B/log X)*s.paddedMass d := by
  let D := 1-s.rightB d
  let c := D-s.rightA d
  let E := ((1+d)*((s.rightB d-s.leftB d)/s.leftB d)+d)
  let F := angularHarmonic (s.leftA d) (s.rightA d) D+d
  have hA : s.leftA d ≤ s.rightA d := by
    unfold Slab.leftA Slab.rightA
    linarith only [s.a_order,hd]
  have hB : s.leftB d ≤ s.rightB d := by
    unfold Slab.leftB Slab.rightB
    linarith only [s.b_order,hd]
  have hc₀ : 0 < c := sub_pos.mpr hc
  filter_upwards [weighted_primeBand_upper ha hA hc hd,
    log_nat_tendsto.eventually (prime_harmonic_log_band hb hd), moving_fibres hc₀ hd,
    eventually_gt_atTop (1:ℕ)] with X hF hE hCount hX
  intro B hLarge
  let R := primeBand X (s.leftA d) (s.rightA d)
  let S := primeBand X (s.leftB d) (s.rightB d)
  let K := (1+d)*B/log (X:ℝ)
  have hL : 0 < log (X:ℝ) := log_pos (by exact_mod_cast hX)
  have hB' : 0 ≤ B := (Nat.cast_nonneg X).trans hLarge
  have hK : 0 ≤ K := by unfold K; positivity
  have hE' : (∑ p ∈ S, (p:ℝ)⁻¹) ≤ E :=
    hE _ _ le_rfl hB S (fun p hp => by
      obtain ⟨hP,hl,hu⟩ := (mem_primeBand hX).mp hp
      exact ⟨hP,(le_div_iff₀ hL).mp hl,(div_le_iff₀ hL).mp hu⟩)
  have hR (r : ℕ) (hr : r ∈ R) : 0 ≤ (r:ℝ)⁻¹/(D-exponent X r) := by
    have hz := ((mem_primeBand hX).mp hr).2.2
    exact div_nonneg (by positivity) (sub_nonneg.mpr (hz.trans hc.le))
  have hbound (r : ℕ) (hr : r ∈ R) (u : ℕ) (hu : u ∈ S) :
      ((primeFibre 0 B r u).card:ℝ) ≤ K*((r:ℝ)⁻¹/(D-exponent X r))*(u:ℝ)⁻¹ := by
    obtain ⟨hr',_,hru⟩ := (mem_primeBand hX).mp hr
    obtain ⟨hu',_,huu⟩ := (mem_primeBand hX).mp hu
    exact hCount B D r u hLarge hr'.pos hu'.pos (by simp [D]; exact huu)
      (sub_le_sub_left hru D)
  calc
    ((s.paddedTriples d X B).card:ℝ) = ∑ r ∈ R, ∑ u ∈ S, ((primeFibre 0 B r u).card:ℝ) := by
      simp only [Slab.paddedTriples,card_map,card_sigma,Nat.cast_sum,R,S]
    _ ≤ ∑ r ∈ R, ∑ u ∈ S, K*((r:ℝ)⁻¹/(D-exponent X r))*(u:ℝ)⁻¹ :=
      sum_le_sum fun r hr => sum_le_sum fun u hu => hbound r hr u hu
    _ = K*((∑ r ∈ R, (r:ℝ)⁻¹/(D-exponent X r))*(∑ u ∈ S, (u:ℝ)⁻¹)) := by
      calc
        _ = ∑ r ∈ R, (K*((r:ℝ)⁻¹/(D-exponent X r)))*(∑ u ∈ S, (u:ℝ)⁻¹) := by
          apply sum_congr rfl
          intro r _
          rw [mul_sum]
        _ = _ := by rw [← sum_mul, ← mul_sum, mul_assoc]
    _ ≤ K*(F*E) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hF hE' (sum_nonneg fun _ _ => by positivity)
        ((sum_nonneg fun r hr => hR r hr).trans hF)) hK
    _ = _ := by unfold K F E D Slab.paddedMass; ring

end
end Chen1715.Cover

end PartCoverMass
