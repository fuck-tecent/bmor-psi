import Conjectures.Cuts.Refute016230c29297ba26ae38ce65.PrimeGap186.JetBase
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Data.List.GetD

section
open PrimeGap186

namespace Physical186.SourceCertificate
open PackedNat

theorem fastFields_valid {p : RankData} {B : RankBand} (h : p.Ready B) :
    p.Numerical lanes (p.fastFields (N+1)) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have ht := RhoFast.bounds h.bSmall.1 h.bSmall.2 (Nat.lt_succ_of_lt hj)
    simpa only [RankData.fastFields,lanes,rankScale_eq,Nat.cast_pow,Nat.cast_ofNat,DickmanNat.endpoint] using ht.2.1
  · intro j hj
    have ht := RhoFast.bounds h.rHiSmall.1 h.rHiSmall.2 (Nat.lt_succ_of_lt hj)
    simpa only [RankData.fastFields,lanes,rankScale_eq,Nat.cast_pow,Nat.cast_ofNat,DickmanNat.endpoint] using ht.2.1
  · intro j hj
    have ht := RhoFast.bounds h.rLoSmall.1 h.rLoSmall.2 (Nat.lt_succ_iff.mpr hj)
    simpa only [RankData.fastFields,lanes,rankScale_eq,Nat.cast_pow,Nat.cast_ofNat,DickmanNat.endpoint] using ht.1

def RankData.ownerFull (p : RankData) (j : ℕ) := get lanes (p.dyadicLog rawOwner lanes 0 N) j
def RankData.sameFull (p : RankData) (j : ℕ) := get lanes (p.dyadicLog p.rawSame lanes 0 N) j

theorem fastRank_comparison {b : Fin 6} {q : ℕ} (hk : physicalSourceComponentKind b q = 1)
    {p : RankData} (h : p.Ready (rankBand hk)) (hp : 1 < p.order) :
    (rankKernel hk).EnclosesOn (p.numericPalm lanes (p.fastFields (N+1)) p.ownerFull p.sameFull) N := by
  apply numeric_rank_dominates hk h
  apply RankData.numericTable_valid h (fastFields_valid h)
  · intro j hj
    simpa only [RankData.ownerFull,zero_add] using (RankData.dyadicOwner_valid h (first := 0) hj).1
  · intro j hj
    simpa only [RankData.sameFull,zero_add] using (RankData.dyadicSame_valid h hp (first := 0) hj).1

theorem rankFast_initial {p : RankData} {B : RankBand} (h : p.Ready B) :
    get lanes (p.fastFields (N+1)).ordinary 0 = rankScale ∧
    get lanes (p.fastFields (N+1)).owner 0 = rankScale ∧
    get lanes (p.fastFields (N+1)).lower 0 = rankScale := by
  refine ⟨?_,?_,?_⟩
  · exact RhoFast.upper_zero h.bSmall.1 h.bSmall.2 (by decide : 0<N+1)
  · exact RhoFast.upper_zero h.rHiSmall.1 h.rHiSmall.2 (by decide : 0<N+1)
  · exact RhoFast.lower_zero h.rLoSmall.1 h.rLoSmall.2 (by decide : 0<N+1)

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

private theorem fastAngular_prefix {s e first len : ℕ} {x : ℕ → ℕ} (h : ∀ j<first, x j=0) :
    X^first*fastAngular s e first len x = fastAngular s e 0 (first+len) x := by
  ext r
  rw [coeff_X_pow_mul']
  have hco (a n : ℕ) (hr : r-a<n) :
      (fastAngular s e a n x).coeff (r-a) = (x (a+(r-a)):ℝ)/s * gUpper (a+(r-a))^2/zLower*t (a+(r-a))^e := by
    have he := congrFun (truncate_poly n
      (fun i : Fin n => (x (a+i.val):ℝ)/s*gUpper (a+i.val)^2/zLower*t (a+i.val)^e)) ⟨r-a,hr⟩
    exact he
  by_cases hr : r < first+len
  · have he := hco 0 (first+len) (by omega)
    rw [Nat.sub_zero,zero_add] at he
    rw [he]
    split_ifs with hh
    · rw [hco first len (by omega),Nat.add_sub_of_le hh]
    · simp [h r (by omega)]
  · have hzero {f n : ℕ} (hj : n ≤ r-f) : (fastAngular s e f n x).coeff (r-f) = 0 := by
      unfold fastAngular
      rw [finsetSum_coeff]
      apply sum_eq_zero
      intro j _
      have he : r-f ≠ (j:ℕ) := by have := j.isLt; omega
      rw [coeff_C_mul_X_pow,ite_eq_right he]
    have he : (fastAngular s e 0 (first+len) x).coeff r = 0 := by
      simpa only [Nat.sub_zero] using hzero (f := 0) (n := first+len) (by omega)
    rw [he]
    split_ifs
    · exact hzero (by omega)
    · rfl

theorem compact_fastAngular_sound {s first len : ℕ} {x : ℕ → ℕ} {a : Row}
    (ha : Sound lanes precision len (fastIdeal s first len x) a) (hN : first+len ≤ N)
    (hZ : ∀ i<first, x i=0)
    {e k off n : ℕ} (h₀ : off+n≤first+len) (he : e≤k)
    (hf : 2^k*a.massBound*(2*scale)<2^lanes) :
    Realizes lanes precision
      (restrict off n ((powers (first+len) k (shifted lanes first a)).getD e zero))
      (fastAngular s e off n x) := by
  have hh := Sound.shifted (l := first) ha
  rw [← fastAngular_zero,fastAngular_prefix hZ,fastAngular_zero] at hh
  exact fastRestrict_sound (fastPowers_sound hh hN e k he hf) h₀

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

def prefixLookup (first x : ℕ) (j : ℕ) : ℕ :=
  if j < first then 0 else get lanes x (j-first)

theorem prefixLookup_inside (first x i : ℕ) :
    prefixLookup first x (first+i) = get lanes x i := by
  simp [prefixLookup,Nat.add_sub_cancel_left]

def RankData.rawPrefix (p : RankData) (v : RankFields) (channel first len : ℕ) : ℕ → ℕ :=
  p.rawNumeric lanes v
    (prefixLookup first (p.globalLogWindow rawOwner lanes first len))
    (prefixLookup first (p.globalLogWindow p.rawSame lanes first len)) channel

theorem RankData.rawPrefix_zero {p : RankData} {v : RankFields} {ch first len : ℕ}
    (ho : if ch=0 then first=0 else if ch=2 then ((first:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order else True) :
    ∀ i<first, p.rawPrefix v ch first len i = 0 := by
  intro i hi
  unfold RankData.rawPrefix RankData.rawNumeric
  split
  · simp only [ite_true] at ho
    omega
  · simp [prefixLookup,hi]
  · have hf : 1≠(0:ℕ) := by decide
    have h₀ : ((i+1:ℕ)*trialMesh:ℚ) ≤ first*trialMesh :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hi)) (Rat.cast_nonneg.mp mesh_pos.le)
    have h₁ : ((first:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order := by simpa using ho
    exact ite_eq_left (h₀.trans h₁)
  · simp [prefixLookup,hi]

theorem RankData.prefixOwner_valid {p : RankData} {B : RankBand} (h : p.Ready B) {first len : ℕ}
    (hN : first+len ≤ N) (hZ : ((first:ℕ)*trialMesh:ℚ) ≤ p.lo) {j : ℕ} (hj : j<first+len) :
    let z := prefixLookup first (p.globalLogWindow rawOwner lanes first len) j
    feasibleLog B.lo B.hi (width (j+1)) ≤ (z:ℝ)/rankScale ∧ z ≤ rankScale := by
  dsimp only
  by_cases hi : j<first
  · have hm : ((j+1:ℕ)*trialMesh:ℚ) ≤ p.lo :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hi))
        (Rat.cast_nonneg.mp mesh_pos.le)).trans hZ
    have h' : width (j+1) ≤ B.lo := by rw [width,← h.hlo]; exact_mod_cast hm
    rw [prefixLookup,ite_eq_left hi,feasibleLog,min_eq_right
      (h'.trans (by rw [← h.hlo,← h.hhi]; exact_mod_cast h.ordered)),max_eq_left h',
      div_self B.hlo.ne',Real.log_one,Nat.cast_zero,zero_div]
    exact ⟨le_rfl,Nat.zero_le _⟩
  · obtain ⟨i,hi'⟩ : ∃ i, j=first+i := ⟨j-first,(Nat.add_sub_of_le (Nat.le_of_not_gt hi)).symm⟩
    subst j
    rw [prefixLookup_inside,RankData.globalLogWindow_get p _ (by decide) (by omega)]
    simpa only [zero_add] using RankData.dyadicOwner_valid h (first := 0) (len := N)
      (show first+i < N from by omega)

theorem RankData.prefixSame_valid {p : RankData} {B : RankBand} (h : p.Ready B)
    (hp : 1 < p.order) {first len : ℕ} (hN : first+len ≤ N)
    (hZ : p.sameCut (first-1) ≤ p.lo) {j : ℕ} (hj : j<first+len) :
    let z := prefixLookup first (p.globalLogWindow p.rawSame lanes first len) j
    feasibleLog B.lo B.hi (B.sameCut j) ≤ (z:ℝ)/rankScale ∧ z ≤ rankScale := by
  dsimp only
  by_cases hi : j<first
  · have hm : p.sameCut j ≤ p.lo := (p.sameCut_mono hp (by omega)).trans hZ
    have hh : (p.sameCut j:ℝ) = B.sameCut j := by
      simp [RankData.sameCut,RankBand.sameCut,← h.htop,← h.horder,width]
    have h' : B.sameCut j ≤ B.lo := by rw [← hh,← h.hlo]; exact_mod_cast hm
    rw [prefixLookup,ite_eq_left hi,feasibleLog,min_eq_right
      (h'.trans (by rw [← h.hlo,← h.hhi]; exact_mod_cast h.ordered)),max_eq_left h',
      div_self B.hlo.ne',Real.log_one,Nat.cast_zero,zero_div]
    exact ⟨le_rfl,Nat.zero_le _⟩
  · obtain ⟨i,hi'⟩ : ∃ i, j=first+i := ⟨j-first,(Nat.add_sub_of_le (Nat.le_of_not_gt hi)).symm⟩
    subst j
    rw [prefixLookup_inside,RankData.globalLogWindow_get p _ (by decide) (by omega)]
    simpa only [zero_add] using RankData.dyadicSame_valid h hp (first := 0) (len := N)
      (show first+i < N from by omega)

theorem RankData.directPacked_sound {p : RankData} {v : RankFields} {ch first len : ℕ}
    (h0 : 0<len) (hN : first+len ≤ N) (hb : p.bUp ≤ N) (ha : p.aDown ≤ N+1)
    (hu : get lanes v.ordinary 0 = rankScale) (ho : get lanes v.owner 0 = rankScale)
    (hl : get lanes v.lower 0 = rankScale) (hch : ch≤3)
    (hM : (∑ i ∈ range len, fastEntry RankData.rawScale (p.rawPrefix v ch first len (first+i))
      (FiberTable.G (first+i)+1)) < 2^lanes-1) :
    Sound lanes precision len (fastIdeal RankData.rawScale first len (p.rawPrefix v ch first len))
      (p.directBound v ch first len) := by
  unfold RankData.directBound
  apply rankPackedDirect_sound rfl _ hM
  interval_cases ch
  · simpa only [RankData.packedDirect,RankData.rawPrefix,RankData.rawNumeric] using
      (directOrdinary_pack (rho := v.ordinary) h0 hN)
  · simpa only [RankData.packedDirect,RankData.rawPrefix,RankData.rawNumeric,prefixLookup_inside] using
      (directOwner_pack (log := p.globalLogWindow rawOwner lanes first len) h0 hN hb ho)
  · simpa only [RankData.packedDirect,RankData.rawPrefix,RankData.rawNumeric] using
      (directOther_pack (p := p) (rho := v.ordinary) (lower := v.lower) h0 hN)
  · simpa only [RankData.packedDirect,RankData.rawPrefix,RankData.rawNumeric,prefixLookup_inside] using
      (directSame_pack (log := p.globalLogWindow p.rawSame lanes first len) h0 hN hb ha hu hl)

theorem RankData.powerRowFor_sound {p : RankData} {v : RankFields} {ch first stop k e off n : ℕ}
    (h0 : first<stop) (hN : stop ≤ N) (hb : p.bUp ≤ N) (ha : p.aDown ≤ N+1)
    (hU : get lanes v.ordinary 0 = rankScale) (hO : get lanes v.owner 0 = rankScale)
    (hL : get lanes v.lower 0 = rankScale) (hch : ch ≤ 3) (he : e ≤ k) (hn : off+n ≤ stop)
    (hZ : if ch=0 then first=0 else if ch=2 then ((first:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order else True)
    (hM : (∑ i ∈ range (stop-first), fastEntry RankData.rawScale (p.rawPrefix v ch first (stop-first) (first+i))
      (FiberTable.G (first+i)+1)) < 2^lanes-1)
    (hfit : 2^k*(p.directBound v ch first (stop-first)).massBound*(2*scale) < 2^lanes) :
    Realizes lanes precision (restrict off n ((p.powerRowFor v ch first stop k).getD e zero))
      (fastAngular RankData.rawScale e off n (p.rawPrefix v ch first (stop-first))) := by
  have ht : first+(stop-first)=stop := Nat.add_sub_of_le h0.le
  have hs := RankData.directPacked_sound (Nat.sub_pos_iff_lt.mpr h0) (by rwa [ht])
    hb ha hU hO hL hch hM
  have hh := compact_fastAngular_sound (off := off) (n := n) hs (by rwa [ht])
    (p.rawPrefix_zero hZ) (by rwa [ht]) he hfit
  simpa only [RankData.powerRowFor,ht] using hh

end Physical186.SourceCertificate
end


section
open Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat ProfileInt

theorem zLower_ge_two : 2 ≤ zLower := by
  unfold zLower
  apply (le_div_iff₀ S_real_pos).mpr
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul]
  exact_mod_cast (show 2*ProfileInt.S ≤ zBase by decide +kernel)

theorem gUpper_le_two {j : ℕ} (hj : j < N) : gUpper j ≤ 2 := by
  unfold gUpper
  have ht := FiberTable.G_le hj
  have h' : (FiberTable.G j:ℝ) ≤ (2:ℝ)^68 := by exact_mod_cast ht
  have he : (gScale:ℝ) = (2:ℝ)^68 := by norm_num [gScale]
  rw [he,div_le_iff₀ (by positivity)]
  have hs : (1:ℝ)≤2^68 := by norm_num
  linarith only [hs,h']

theorem fastEntry_uniform {s x j : ℕ} (hs : 0 < s) (hx : x ≤ 2*s) (hj : j<N)
    (hZ : 2 ≤ zLower) :
    fastEntry s x (FiberTable.G j+1) ≤ 4*scale := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hS : 0 < (scale:ℝ) := Nat.cast_pos.mpr (by decide)
  have hx' : (x:ℝ)/s ≤ 2 := (div_le_iff₀ hs').mpr (by exact_mod_cast hx)
  have hg : gUpper j^2 ≤ 4 := by
    have h := pow_le_pow_left₀ (gUpper_nonneg j) (gUpper_le_two hj) 2
    norm_num at h
    exact h
  have hfast := (fastEntry_sound (x := x) (q := FiberTable.G j+1) hs).1
  simp only [Nat.cast_add,Nat.cast_one,← gUpper.eq_def] at hfast
  have hmul := mul_le_mul hx' hg (sq_nonneg _) (by norm_num : (0:ℝ)≤2)
  have hu : (x:ℝ)/s*gUpper j^2/zLower ≤ 4 := by
    apply (div_le_iff₀ zLower_pos).mpr
    linarith only [hmul,hZ]
  have h := (div_le_iff₀ hS).mp (hfast.trans hu)
  exact_mod_cast h

theorem fastEntry_mass_uniform {s first len : ℕ} {x : ℕ → ℕ}
    (hs : 0 < s) (hN : first+len ≤ N) (hx : ∀ i<len, x (first+i) ≤ 2*s) (hZ : 2 ≤ zLower) :
    (∑ i ∈ range len, fastEntry s (x (first+i)) (FiberTable.G (first+i)+1)) ≤ 4*N*scale := by
  calc
    _ ≤ ∑ _ ∈ range len, 4*scale := sum_le_sum fun i hi => by
      have h : first+i<N := by have := mem_range.mp hi; omega
      exact fastEntry_uniform hs (hx _ (mem_range.mp hi)) h hZ
    _ ≤ 4*scale*N := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_comm (4*scale)]
      exact Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans hN)
    _ = _ := by ring

theorem pMass_safe {s first len : ℕ} {x : ℕ → ℕ}
    (hs : 0 < s) (hN : first+len ≤ N) (hx : ∀ i<len, x (first+i) ≤ 2*s) :
    (∑ i ∈ range len, fastEntry s (x (first+i)) (FiberTable.G (first+i)+1)) < 2^lanes-1 :=
  (fastEntry_mass_uniform hs hN hx zLower_ge_two).trans_lt (by decide +kernel)

theorem rankMass_bound {p : RankData} {v : RankFields} {ch first len : ℕ}
    (h0 : 0<len) (hN : first+len ≤ N) (hb : p.bUp ≤ N) (ha : p.aDown ≤ N+1)
    (hU : get lanes v.ordinary 0 = rankScale) (hO : get lanes v.owner 0 = rankScale)
    (hL : get lanes v.lower 0 = rankScale) (hc : ch≤3)
    (hz : ∀ j<len, p.rawPrefix v ch first len (first+j) ≤ 2*RankData.rawScale) :
    (p.directBound v ch first len).massBound ≤ 4*N*scale := by
  let a (i : ℕ) := fastEntry RankData.rawScale (p.rawPrefix v ch first len (first+i)) (FiberTable.G (first+i)+1)
  have hs : 0 < RankData.rawScale := by decide
  have hM := fastEntry_mass_uniform hs hN hz zLower_ge_two
  have hf := pMass_safe hs hN hz
  unfold RankData.directBound
  dsimp only
  have hp : p.packedDirect v (p.globalLogWindow rawOwner lanes first len)
      (p.globalLogWindow p.rawSame lanes first len) ch first len = pack (2^lanes) len a := by
    dsimp only [a]
    interval_cases ch
    · simpa only [RankData.packedDirect,RankData.rawPrefix,RankData.rawNumeric] using
        (directOrdinary_pack (rho := v.ordinary) h0 hN)
    · simpa only [RankData.packedDirect,RankData.rawPrefix,RankData.rawNumeric,prefixLookup_inside] using
        (directOwner_pack (log := p.globalLogWindow rawOwner lanes first len) h0 hN hb hO)
    · simpa only [RankData.packedDirect,RankData.rawPrefix,RankData.rawNumeric] using
        (directOther_pack (p := p) (rho := v.ordinary) (lower := v.lower) h0 hN)
    · simpa only [RankData.packedDirect,RankData.rawPrefix,RankData.rawNumeric,prefixLookup_inside] using
        (directSame_pack (log := p.globalLogWindow p.rawSame lanes first len) h0 hN hb ha hU hL)
  rw [hp,digitSum_pack _ hf]
  exact hM

end Physical186.SourceCertificate
end


section
open PrimeGap186

namespace Physical186.SourceCertificate
open PackedNat

theorem fastFields_upper {p : RankData} {B : RankBand} (h : p.Ready B) {j : ℕ} (hj : j<N+1) :
    get lanes (p.fastFields (N+1)).ordinary j ≤ rankScale ∧
    get lanes (p.fastFields (N+1)).owner j ≤ rankScale := by
  simpa only [RankData.fastFields,lanes,rankScale_eq] using
    And.intro (RhoFast.bounds h.bSmall.1 h.bSmall.2 hj).2.2 (RhoFast.bounds h.rHiSmall.1 h.rHiSmall.2 hj).2.2

theorem prefix_le_scale {p : RankData} {B : RankBand} (h : p.Ready B) {f : ℕ → RawRat}
    (hD : ∀ j, 0 < (f j).den) (hf : Monotone fun j => (f j).value)
    {first len j : ℕ} (hN : first+len ≤ N) (hj : j<first+len) :
    prefixLookup first (p.globalLogWindow f lanes first len) j ≤ rankScale := by
  by_cases hi : j < first
  · simp [prefixLookup,hi]
  · obtain ⟨i,hi'⟩ : ∃ i, j=first+i := ⟨j-first,(Nat.add_sub_of_le (Nat.le_of_not_gt hi)).symm⟩
    subst j
    rw [prefixLookup_inside,RankData.globalLogWindow_get p _ (by decide) (by omega)]
    exact (RankData.dyadicLogAux_sound h f hD hf (by decide : 96<lanes) 13
      (first := 0) (len := N) (show first+i<N from by omega)).2

theorem rankRaw_capacity {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1 < p.order)
    (ch first len : ℕ) (hN : first+len ≤ N) {j : ℕ} (hj : j<first+len) :
    p.rawPrefix (p.fastFields (N+1)) ch first len j ≤ RankData.rawScale := by
  have hf₁ : Monotone (fun j => (rawOwner j).value) := by
    intro a b hab
    change (rawOwner a).value ≤ (rawOwner b).value
    rw [rawOwner_value,rawOwner_value]
    exact p.ownerCut_mono hab
  have hf₂ : Monotone (fun j => (p.rawSame j).value) := by
    intro a b hab
    change (p.rawSame a).value ≤ (p.rawSame b).value
    rw [p.rawSame_value hp,p.rawSame_value hp]
    exact p.sameCut_mono hp hab
  have h₁ := prefix_le_scale h rawOwner_den_pos hf₁ hN hj
  have h₂ := prefix_le_scale h (p.rawSame_den_pos hp) hf₂ hN hj
  have hg := fastFields_upper h ((hj.trans_le hN).trans (Nat.lt_succ_self _))
  have hs := fastFields_upper h (Nat.lt_succ_of_lt ((Nat.sub_le ..).trans_lt (hj.trans_le hN)) :
    j-p.bUp<N+1)
  rw [RankData.rawScale_eq,pow_two]
  unfold RankData.rawPrefix RankData.rawNumeric
  split
  · exact Nat.mul_le_mul_left _ hg.1
  · exact Nat.mul_le_mul hs.2 h₁
  · split
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans hg.1)
  · exact Nat.mul_le_mul ((Nat.sub_le ..).trans hs.1) h₂

theorem RankData.powerRowFor_ready {p : RankData} {B : RankBand} (h : p.Ready B)
    (hp : 1 < p.order) {ch first stop k e off n : ℕ}
    (h0 : first<stop) (hN : stop ≤ N) (hb : p.bUp ≤ N) (ha : p.aDown ≤ N+1)
    (hch : ch ≤ 3) (he : e ≤ k) (hk : k ≤ 12) (hn : off+n ≤ stop)
    (hZ : if ch=0 then first=0 else if ch=2 then ((first:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order else True) :
    Realizes lanes precision
      (restrict off n ((p.powerRowFor (p.fastFields (N+1)) ch first stop k).getD e zero))
      (fastAngular RankData.rawScale e off n (p.rawPrefix (p.fastFields (N+1)) ch first (stop-first))) := by
  have ht : first+(stop-first)=stop := Nat.add_sub_of_le h0.le
  have hL (j : ℕ) (hj : j<stop-first) :
      p.rawPrefix (p.fastFields (N+1)) ch first (stop-first) (first+j) ≤ 2*RankData.rawScale := by
    exact (rankRaw_capacity h hp ch first (stop-first) (by rwa [ht]) (by omega)).trans (by omega)
  have hs : 0<RankData.rawScale := by decide
  obtain ⟨hu,ho,hl⟩ := rankFast_initial h
  have hmass := rankMass_bound (Nat.sub_pos_iff_lt.mpr h0) (by rwa [ht]) hb ha hu ho hl hch hL
  have hf := pMass_safe hs (by rwa [ht]) hL
  have hfit :
      2^k*(p.directBound (p.fastFields (N+1)) ch first (stop-first)).massBound*(2*scale) < 2^lanes :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) hmass)).trans_lt
      (by decide +kernel)
  exact RankData.powerRowFor_sound h0 hN hb ha hu ho hl hch he hn hZ hf hfit

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Swift
open PackedNat

theorem between_get (first len x : ℕ) {i : ℕ} (hi : i<len) :
    get lanes (between first len x) i = get lanes x (first+i) := by
  rw [between,get_lowField _ _ hi,get_shiftRight]

theorem between_pack (first len x : ℕ) :
    between first len x = pack (2^lanes) len (fun i => get lanes x (first+i)) := by
  rw [between,lowField_pack]
  exact congrArg (pack (2^lanes) len) (funext fun i => get_shiftRight lanes x first i)

theorem diff_pack {first second n x y : ℕ} {f g : ℕ → ℕ}
    (hx : ∀ i<n, get lanes x (first+i) = f i) (hy : ∀ i<n, get lanes y (second+i) = g i)
    (hf : ∀ i<n, f i ≤ rankScale) (hg : ∀ i<n, g i ≤ rankScale) :
    clipDiff (lanes-1) n (between first n x) (between second n y) =
      pack (2^lanes) n (fun i => f i - g i) := by
  have hA : between first n x = pack (2^lanes) n f := by
    rw [between_pack,pack,pack]
    exact sum_congr rfl (fun i hi => by rw [hx i (mem_range.mp hi)])
  have hB : between second n y = pack (2^lanes) n g := by
    rw [between_pack,pack,pack]
    exact sum_congr rfl (fun i hi => by rw [hy i (mem_range.mp hi)])
  rw [hA,hB]
  exact clipDiff_eq (b := 479) f g (fun i hi => (hf i hi).trans_lt (by decide))
    (fun i hi => (hg i hi).trans_lt (by decide))

theorem raise_pack {n : ℕ} (f : ℕ → ℕ) :
    pack (2^lanes) n f <<< 96 = pack (2^lanes) n (fun i => rankScale*f i) := by
  simp only [Nat.shiftLeft_eq,rankScale_eq,pack,sum_mul]
  exact sum_congr rfl fun i hi => by ring

theorem cutoff_pack {n l : ℕ} {f : ℕ → ℕ} (hl : l≤n)
    (hf : ∀ i<n, f i < 2^lanes) :
    pack (2^lanes) n f - lowField lanes l (pack (2^lanes) n f) =
      pack (2^lanes) n (fun i => if i<l then 0 else f i) := by
  have he : lowField lanes l (pack (2^lanes) n f) =
      pack (2^lanes) n (fun i => if i<l then f i else 0) := by
    rw [lowField_pack]
    conv_lhs => rw [pack]
    conv_rhs => rw [pack]
    rw [← sum_filter_of_ne (p := fun i => i<l) (s := range n)
      (f := fun i => (if i<l then f i else 0)*(2^lanes)^i)
      (by intro i _ h;by_contra hv;simp [hv] at h)]
    have ha : (range n).filter (fun i => i<l) = range l := by ext i;simp;omega
    rw [ha]
    exact sum_congr rfl fun i hi => by
      rw [get_pack ((mem_range.mp hi).trans_le hl) f hf,ite_eq_left (mem_range.mp hi)]
  rw [he]
  apply Nat.sub_eq_of_eq_add
  simp only [pack,← sum_add_distrib,← add_mul]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem threshold_iff (p : RankData) {first len i : ℕ} (hi : i<len) :
    i < min len (threshold p-first) ↔
      ((first+i+1:ℕ)*trialMesh : ℚ) ≤ (p.top-p.hi)/p.order := by
  have h : 0<trialMesh := by decide +kernel
  rw [← le_div_iff₀ h,← Int.cast_natCast,← Int.le_floor,threshold]
  omega

theorem fastLower {p : RankData} {B : RankBand} (h : p.Ready B) {i : ℕ} (hi : i<N+1) :
    get lanes (p.fastFields (N+1)).lower i ≤ rankScale := by
  have h₁ := (RhoFast.bounds h.rLoSmall.1 h.rLoSmall.2 hi).1
  have h₂ := h₁.trans (dickmanRho_analytic.2.2.2.2.2.1 ((i:ℝ)/p.rLo)).2
  have h₃ := (div_le_iff₀ (by positivity : (0:ℝ)<2^96)).mp h₂
  rw [one_mul] at h₃
  simp only [RankData.fastFields,lanes,rankScale_eq]
  exact_mod_cast h₃

end Physical186.SourceCertificate.Swift
end


section
open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Swift
open PackedNat

theorem on0 (x y z t : ℕ) : choose 0 x y z t = x := rfl
theorem on1 (x y z t : ℕ) : choose 1 x y z t = y := rfl
theorem on2 (x y z t : ℕ) : choose 2 x y z t = z := rfl
theorem on3 (x y z t : ℕ) : choose 3 x y z t = t := rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem baseGeneric {p : RankData} {v : RankFields}
    {first len ch : ℕ} (hN : first+len≤N) (hb : p.bUp≤N) (ha : p.aDown≤N+1)
    (hc : ch≤3)
    (hu : get lanes v.ordinary 0 = rankScale)
    (ho : get lanes v.owner 0 = rankScale)
    (hl : get lanes v.lower 0 = rankScale)
    (hupper : ∀ i<N+1, get lanes v.ordinary i ≤ rankScale ∧ get lanes v.owner i ≤ rankScale)
    (hlower : ∀ i<N+1, get lanes v.lower i ≤ rankScale)
    (hor : ∀ i<len, get lanes (p.globalLogWindow rawOwner lanes first len) i < 2^97)
    (hsa : ∀ i<len, get lanes (p.globalLogWindow p.rawSame lanes first len) i < 2^97) :
    baseFast p v ch first len =
      pack (2^lanes) len (fun i => p.rawPrefix v ch first len (first+i)) := by
  have hg (i : ℕ) (hi : i<len) : get lanes v.ordinary (first+i) ≤ rankScale :=
    (hupper _ (by omega : first+i<N+1)).1
  rcases ch with _|_|_|_|ch
  · unfold baseFast
    rw [on0,between_pack,raise_pack]
    rfl
  · let y := between first len (rankResidue lanes N p.bUp v.owner)
    have hy (i : ℕ) (hi : i<len) : get lanes y i = get lanes v.owner (first+i-p.bUp) := by
      unfold y
      rw [between_get _ _ _ hi]
      exact rankResidue_get (by decide) ho hb (by omega)
    have hy' (i : ℕ) (hi : i<len) : get lanes y i < 2^97 := by
      rw [hy i hi]
      exact (hupper _ (by omega : first+i-p.bUp<N+1)).2.trans_lt (by decide)
    unfold baseFast
    rw [on1]
    rw [mulN_eq (by decide) (by decide) le_rfl hy' hor,pack,pack]
    exact sum_congr rfl fun i hi => by
      rw [hy i (mem_range.mp hi)]
      simp only [RankData.rawPrefix,RankData.rawNumeric,prefixLookup_inside]
  · have ht (i : ℕ) (hi : i<len) :
        get lanes v.lower (first+1+i) = get lanes v.lower (first+i+1) := by
      rw [show first+1+i=first+i+1 by omega]
    have hh := diff_pack (first := first) (x := v.ordinary) (fun i _ => rfl) ht hg
      (fun i hi => hlower _ (by omega : first+i+1<N+1))
    unfold baseFast
    rw [on2]
    unfold otherFast
    dsimp only
    rw [hh,cutoff_pack (min_le_left ..)
      (fun i hi => ((Nat.sub_le ..).trans (hg i hi)).trans_lt (by decide)),raise_pack,pack,pack]
    refine sum_congr rfl fun i hi => ?_
    have hm := threshold_iff p (first := first) (mem_range.mp hi)
    simp only [RankData.rawPrefix,RankData.rawNumeric]
    rw [if_congr hm rfl rfl]
    split <;> simp
  · let f (i : ℕ) := get lanes v.ordinary (first+i-p.bUp)
    let g (i : ℕ) := get lanes v.lower (first+i+1-p.aDown)
    have hf (i : ℕ) (hi : i<len) : f i ≤ rankScale :=
      (hupper _ (by omega : first+i-p.bUp<N+1)).1
    have hgf (i : ℕ) (hi : i<len) : g i ≤ rankScale :=
      hlower _ (by omega : first+i+1-p.aDown<N+1)
    have hx (i : ℕ) (hi : i<len) :
        get lanes (rankResidue lanes N p.bUp v.ordinary) (first+i) = f i :=
      rankResidue_get (by decide) hu hb (by omega)
    have hy (i : ℕ) (hi : i<len) :
        get lanes (rankResidue lanes (N+1) p.aDown v.lower) (first+1+i) = g i := by
      rw [show first+1+i=first+i+1 by omega]
      exact rankResidue_get (by decide) hl ha (by omega)
    let z := pack (2^lanes) len (fun i => f i - g i)
    have hz (i : ℕ) (hi : i<len) : get lanes z i = f i-g i :=
      get_pack hi _ (fun i hi => ((Nat.sub_le ..).trans (hf i hi)).trans_lt (by decide))
    have hz' (i : ℕ) (hi : i<len) : get lanes z i < 2^97 := by
      rw [hz _ hi]
      exact ((Nat.sub_le ..).trans (hf i hi)).trans_lt (by decide)
    unfold baseFast
    rw [on3]
    dsimp only
    rw [diff_pack hx hy hf hgf,mulN_eq (by decide) (by decide) le_rfl hz' hsa]
    conv_lhs => rw [pack]
    conv_rhs => rw [pack]
    refine sum_congr rfl fun i hi => ?_
    rw [hz _ (mem_range.mp hi)]
    simp only [RankData.rawPrefix,RankData.rawNumeric,prefixLookup_inside,f,g]

  · omega

theorem baseFast_eq {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1<p.order)
    {first len ch : ℕ} (hN : first+len≤N) (hb : p.bUp≤N) (ha : p.aDown≤N+1)
    (hc : ch≤3) :
    baseFast p (p.fastFields (N+1)) ch first len =
      pack (2^lanes) len (fun i => p.rawPrefix (p.fastFields (N+1)) ch first len (first+i)) := by
  have hf₁ : Monotone (fun j => (rawOwner j).value) := by
    intro a b hab
    change (rawOwner a).value ≤ (rawOwner b).value
    rw [rawOwner_value,rawOwner_value]
    exact p.ownerCut_mono hab
  have hf₂ : Monotone (fun j => (p.rawSame j).value) := by
    intro a b hab
    change (p.rawSame a).value ≤ (p.rawSame b).value
    rw [p.rawSame_value hp,p.rawSame_value hp]
    exact p.sameCut_mono hp hab
  obtain ⟨hu,ho,hl⟩ := rankFast_initial h
  have hor (i : ℕ) (hi : i<len) :
      get lanes (p.globalLogWindow rawOwner lanes first len) i < 2^97 := by
    rw [← prefixLookup_inside first]
    exact (prefix_le_scale h rawOwner_den_pos hf₁ hN (by omega : first+i<first+len)).trans_lt (by decide)
  have hsa (i : ℕ) (hi : i<len) :
      get lanes (p.globalLogWindow p.rawSame lanes first len) i < 2^97 := by
    rw [← prefixLookup_inside first]
    exact (prefix_le_scale h (p.rawSame_den_pos hp) hf₂ hN (by omega : first+i<first+len)).trans_lt (by decide)
  exact baseGeneric hN hb ha hc hu ho hl (fun _ hi => fastFields_upper h hi)
    (fun _ hi => fastLower h hi) hor hsa

end Physical186.SourceCertificate.Swift
end


section
open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Swift
open PackedNat

theorem packed_eq {p : RankData} {v : RankFields} {ch first len : ℕ}
    (h0 : 0<len) (hN : first+len ≤ N) (hb : p.bUp ≤ N) (ha : p.aDown ≤ N+1)
    (hU : get lanes v.ordinary 0 = rankScale) (hO : get lanes v.owner 0 = rankScale)
    (hL : get lanes v.lower 0 = rankScale) (hc : ch≤3) :
    p.packedDirect v (p.globalLogWindow rawOwner lanes first len)
      (p.globalLogWindow p.rawSame lanes first len) ch first len =
      pack (2^lanes) len (fun i => fastEntry RankData.rawScale (p.rawPrefix v ch first len
        (first+i)) (FiberTable.G (first+i)+1)) := by
  interval_cases ch
  · simpa only [RankData.packedDirect,RankData.rawPrefix,RankData.rawNumeric] using
      (directOrdinary_pack (rho := v.ordinary) h0 hN)
  · simpa only [RankData.packedDirect,RankData.rawPrefix,RankData.rawNumeric,prefixLookup_inside] using
      (directOwner_pack (log := p.globalLogWindow rawOwner lanes first len) h0 hN hb hO)
  · simpa only [RankData.packedDirect,RankData.rawPrefix,RankData.rawNumeric] using
      (directOther_pack (p := p) (rho := v.ordinary) (lower := v.lower) h0 hN)
  · simpa only [RankData.packedDirect,RankData.rawPrefix,RankData.rawNumeric,prefixLookup_inside] using
      (directSame_pack (log := p.globalLogWindow p.rawSame lanes first len) h0 hN hb ha hU hL)

theorem direct_eq {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1<p.order)
    {first len ch : ℕ} (h0 : 0<len) (hN : first+len≤N)
    (hb : p.bUp≤N) (ha : p.aDown≤N+1) (hc : ch≤3) :
    direct p (p.fastFields (N+1)) ch first len =
      p.directBound (p.fastFields (N+1)) ch first len := by
  let v := p.fastFields (N+1)
  have hE := baseFast_eq h hp hN hb ha hc
  have hcap (i : ℕ) (hi : i<len) : p.rawPrefix v ch first len (first+i) ≤ RankData.rawScale :=
    rankRaw_capacity h hp ch first len hN (by omega)
  have hg (i : ℕ) (hi : i<len) :
      get lanes (baseFast p v ch first len) i = p.rawPrefix v ch first len (first+i) := by
    rw [hE]
    exact get_pack hi _ (fun _ hi => (hcap _ hi).trans_lt (by decide))
  have hx (i : ℕ) (hi : i<len) : get lanes (baseFast p v ch first len) i < 2^193 := by
    rw [hg i hi]
    exact (hcap i hi).trans_lt (by decide)
  have hq (i : ℕ) (hi : i<len) :
      get lanes (between first len FiberTable.directGUp) i < 2^69 := by
    rw [between_get first len _ hi,show lanes=480 by decide,FiberTable.directGUp_get (by omega)]
    exact (Nat.add_le_add_right (FiberTable.G_le (by omega : first+i<N)) 1).trans_lt (by decide)
  obtain ⟨hu,ho,hl⟩ := rankFast_initial h
  have hsame : profileFast len 193 104 (baseFast p v ch first len)
      (between first len FiberTable.directGUp) =
      p.packedDirect v (p.globalLogWindow rawOwner lanes first len)
        (p.globalLogWindow p.rawSame lanes first len) ch first len := by
    rw [profileFast_eq (by decide) (by decide) hx hq,packed_eq h0 hN hb ha hu ho hl hc]
    conv_lhs => rw [pack]
    conv_rhs => rw [pack]
    refine sum_congr rfl fun i hi => ?_
    rw [hg i (mem_range.mp hi),between_get first len _ (mem_range.mp hi),
      show lanes=480 by decide,FiberTable.directGUp_get (by have := mem_range.mp hi; omega)]
    exact congrArg (· * (2^480)^i) (rankEntry_eq _ _)
  unfold direct RankData.directBound
  dsimp only
  rw [hsame]

theorem power_eq {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1<p.order)
    {first stop ch k : ℕ} (h0 : first<stop) (hN : stop≤N)
    (hb : p.bUp≤N) (ha : p.aDown≤N+1) (hc : ch≤3) :
    power p (p.fastFields (N+1)) ch first stop k =
      p.powerRowFor (p.fastFields (N+1)) ch first stop k := by
  rw [power,shortPowers_eq h0.le hN,direct_eq h hp (Nat.sub_pos_iff_lt.mpr h0)
    (by rw [Nat.add_sub_of_le h0.le];exact hN) hb ha hc]
  rfl

end Physical186.SourceCertificate.Swift
end


section
open PrimeGap186 Polynomial

namespace Physical186.SourceCertificate
open PackedNat

def RankData.atomCheck (p : RankData) (first stop maxPower : ℕ) (a : RankAtom) : Bool :=
  decide (a.channel ≤ 3 ∧ first < stop ∧ stop ≤ N ∧ a.end ≤ stop ∧
    a.power ≤ maxPower ∧ maxPower ≤ 12 ∧
    (if a.channel=0 then first=0 else if a.channel=2
      then ((first:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order else True))

noncomputable def RankData.atomTerm (p : RankData) (first stop : ℕ) (a : RankAtom) : ℝ[X] :=
  fastAngular RankData.rawScale a.power a.offset a.length
    (p.rawPrefix (p.fastFields (N+1)) a.channel first (stop-first))

def RankData.atomLayoutCheck (p : RankData) (as : List RankAtom) : Bool :=
  as.all fun a =>
    let (f,t,e) := layout a.channel as
    p.atomCheck f t e a

theorem RankData.atom_sound {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1<p.order)
    (hb : p.bUp≤N) (ha : p.aDown≤N+1) {a : RankAtom} {f t k : ℕ}
    (hc : p.atomCheck f t k a = true) :
    Realizes lanes precision
      (restrict a.offset a.length ((Swift.power p (p.fastFields (N+1)) a.channel f t k).getD a.power zero))
      (p.atomTerm f t a) := by
  obtain ⟨hch,hft,ht,hend,he,hk,hz⟩ := of_decide_eq_true hc
  rw [Swift.power_eq h hp hft ht hb ha hch]
  exact RankData.powerRowFor_ready h hp hft ht hb ha hch he hk hend hz

theorem RankData.atomList_sound {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1<p.order)
    (hb : p.bUp≤N) (ha : p.aDown≤N+1) {as : List RankAtom} (hc : p.atomLayoutCheck as = true)
    {i : ℕ} {a : RankAtom} (hi : as[i]? = some a) :
    let (f,t,_) := layout a.channel as
    Realizes lanes precision (p.packedAtoms as i) (p.atomTerm f t a) := by
  have hmem := List.mem_of_getElem? hi
  have hAc := List.all_eq_true.mp hc a hmem
  have hch : a.channel≤3 := (of_decide_eq_true hAc).1
  have hg := RankData.atom_sound h hp hb ha hAc
  unfold RankData.packedAtoms RankData.packedAtomList
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,hi,Option.map_some,Option.getD_some]
  interval_cases hh : a.channel <;>
    simpa [hh,RankData.atomTerm,layout,List.getD_eq_getElem?_getD] using hg

end Physical186.SourceCertificate
end


section
open PrimeGap186 Polynomial

namespace Physical186.SourceCertificate

noncomputable def RankData.views (p : RankData) (as : List RankAtom) : Symbols.Table :=
  fun e ch =>
    let (first,stop,_) := layout ch as
    fastAngular RankData.rawScale e 0 stop
      (p.rawPrefix (p.fastFields (N+1)) ch first (stop-first))

noncomputable def RankData.terms (p : RankData) (as : List RankAtom) (i : ℕ) : ℝ[X] :=
  match as[i]? with
  | none => 0
  | some a =>
    let (first,stop,_) := layout a.channel as
    p.atomTerm first stop a

theorem angular_coeff {s e first len j : ℕ} {x : ℕ → ℕ} (h : j < len) :
    (fastAngular s e first len x).coeff j =
      (x (first+j):ℝ)/s*gUpper (first+j)^2/zLower*t (first+j)^e :=
  congrFun (truncate_poly len (fun i : Fin len =>
    (x (first+i.val):ℝ)/s*gUpper (first+i.val)^2/zLower*t (first+i.val)^e)) ⟨j,h⟩

theorem RankData.atom_agree {p : RankData} {as : List RankAtom} {a : RankAtom}
    (hs : p.atomLayoutCheck as=true) (ha : a ∈ as) (hmin : (layout a.channel as).1 = a.offset) :
    let (first,stop,_) := layout a.channel as
    Agree a.end (X^a.offset*p.atomTerm first stop a) (p.views as a.power a.channel) := by
  generalize hl : layout a.channel as = g
  rcases g with ⟨first,stop,k⟩
  have hc := List.all_eq_true.mp hs a ha
  rw [hl] at hc hmin
  obtain ⟨hch,hft,ht,hend,he,hk,hz⟩ := of_decide_eq_true hc
  intro i hi
  rw [RankAtom.end] at hi
  change (X^a.offset*p.atomTerm first stop a).coeff i = (p.views as a.power a.channel).coeff i
  unfold RankData.views
  rw [hl]
  dsimp only
  rw [coeff_X_pow_mul',angular_coeff (hi.trans_le hend)]
  simp only [zero_add]
  unfold RankData.atomTerm
  split_ifs with h
  · rw [angular_coeff (by omega : i-a.offset < a.length),Nat.add_sub_of_le h]
  · rw [RankData.rawPrefix_zero hz i (by omega)]
    simp

def RankData.sameStarts (as : List RankAtom) : Bool :=
  as.all (fun a => (layout a.channel as).1 == a.offset)

theorem RankData.symbolic_input {p : RankData} {as : List RankAtom}
    (hs : p.atomLayoutCheck as=true) (hstarts : RankData.sameStarts as=true) (i : ℕ) :
    Symbols.Holds (p.views as) (Symbols.input as i) (p.terms as i) := by
  cases h : as[i]? with
  | none =>
    simp only [RankData.terms,h,Symbols.input,List.getD_eq_getElem?_getD,List.getElem?_map,Option.map_none,Option.getD_none]
    exact Symbols.Holds.empty 0
  | some a =>
    have hm : a ∈ as := List.mem_of_getElem? h
    have he : (layout a.channel as).1=a.offset := beq_iff_eq.mp (List.all_eq_true.mp hstarts a hm)
    have ht := p.atom_agree hs hm he
    simp only [RankData.terms,h,Symbols.input,List.getD_eq_getElem?_getD,List.getElem?_map,Option.map_some,Option.getD_some]
    simpa only [Symbols.Holds,Symbols.start,Symbols.eval_atom,RankAtom.end] using ht

end Physical186.SourceCertificate
end


section
open PrimeGap186 Polynomial

namespace Physical186.SourceCertificate
open PackedNat
noncomputable section

def RankData.fullRaw (p : RankData) : ℕ → ℕ → ℕ :=
  p.rawNumeric lanes (p.fastFields (N+1)) p.ownerFull p.sameFull

def RankData.fullPalm (p : RankData) : Palm :=
  p.numericPalm lanes (p.fastFields (N+1)) p.ownerFull p.sameFull

def RankData.fullFeed (p : RankData) : Symbols.Table :=
  fun e ch => fastAngular RankData.rawScale e 0 N (p.fullRaw ch)

def RankData.supportOK (p : RankData) (a : RankAtom) : Bool :=
  decide (a.channel ≤ 3 ∧ (if a.channel=0 then a.offset=0 else
    if a.channel=1 then ((a.offset:ℕ)*trialMesh:ℚ) ≤ p.lo else
    if a.channel=2 then ((a.offset:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order else
    p.sameCut (a.offset-1) ≤ p.lo))

theorem RankData.fullRaw_zero {p : RankData} {B : RankBand} (h : p.Ready B) (hp : 1 < p.order)
    {a : RankAtom} (ha : p.supportOK a=true) {j : ℕ} (hj : j<a.offset) (hN : j < N) :
    p.fullRaw a.channel j = 0 := by
  obtain ⟨hc,hz⟩ := of_decide_eq_true ha
  have hmesh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hj)) (Rat.cast_nonneg.mp mesh_pos.le)
  unfold RankData.fullRaw
  interval_cases hk : a.channel
  · simp only [hk,ite_true] at hz
    omega
  · have he : (rawOwner j).value ≤ p.lo := by
      rw [rawOwner_value]
      exact hmesh.trans (by simpa [hk] using hz)
    have hm : Monotone (fun j => (rawOwner j).value) := by
      intro i k hi
      simpa only [rawOwner_value,RankData.ownerCut] using p.ownerCut_mono hi
    have ht := RankData.dyadicLog_zero rawOwner_den_pos hm (by decide : 96<lanes) 13
      (first := 0) (len := N) hN (by simpa only [zero_add] using he)
    simp only [RankData.rawNumeric,RankData.ownerFull,RankData.dyadicLog,ht,mul_zero]
  · have ht : ((j+1:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order :=
      hmesh.trans (by simpa [hk] using hz)
    simp only [RankData.rawNumeric,ite_eq_left ht]
  · have he : (p.rawSame j).value ≤ p.lo := by
      rw [p.rawSame_value hp]
      exact (p.sameCut_mono hp (by omega : j≤a.offset-1)).trans (by simpa [hk] using hz)
    have hm : Monotone (fun j => (p.rawSame j).value) := by
      intro i k hi
      simpa only [p.rawSame_value hp] using p.sameCut_mono hp hi
    have ht := RankData.dyadicLog_zero (p.rawSame_den_pos hp) hm (by decide : 96<lanes) 13
      (first := 0) (len := N) hN (by simpa only [zero_add] using he)
    simp only [RankData.rawNumeric,RankData.sameFull,RankData.dyadicLog,ht,mul_zero]

theorem RankData.rawPrefix_agree (p : RankData) (ch : ℕ) {first stop j : ℕ}
    (h₀ : first ≤ j) (h₁ : j < stop) :
    p.rawPrefix (p.fastFields (N+1)) ch first (stop-first) j = p.fullRaw ch j := by
  have he : first+(j-first)=j := Nat.add_sub_of_le h₀
  have hi : j-first < stop-first := by omega
  have hp (f : ℕ → RawRat) :
      prefixLookup first (p.globalLogWindow f lanes first (stop-first)) j =
        get lanes (p.dyadicLog f lanes 0 N) j := by
    rw [← he,prefixLookup_inside,RankData.globalLogWindow_get p _ (by decide) hi,he]
  unfold RankData.rawPrefix RankData.fullRaw RankData.ownerFull RankData.sameFull
  simp only [RankData.rawNumeric,hp]

theorem RankData.atom_support {p : RankData} {a : RankAtom}
    (hb : ∀ j<a.offset, p.fullRaw a.channel j=0)
    {as : List RankAtom} (hs : p.atomLayoutCheck as=true) (ha : a ∈ as)
    (hstarts : RankData.sameStarts as=true) :
    let (first,stop,_) := layout a.channel as
    Agree a.end (X^a.offset*p.atomTerm first stop a) (p.fullFeed a.power a.channel) := by
  have hmin := beq_iff_eq.mp (List.all_eq_true.mp hstarts a ha)
  have hl := p.atom_agree hs ha hmin
  generalize hv : layout a.channel as = g
  rcases g with ⟨first,stop,k⟩
  have hc := List.all_eq_true.mp hs a ha
  rw [hv] at hl hmin hc
  obtain ⟨_,_,hst,hend,_,_,hzero⟩ := of_decide_eq_true hc
  refine fun i hi => (hl i hi).trans ?_
  have hj : i < stop := hi.trans_le hend
  unfold RankData.views RankData.fullFeed
  rw [hv]
  dsimp only
  rw [angular_coeff hj,angular_coeff (hj.trans_le hst),zero_add]
  by_cases H : first ≤ i
  · rw [p.rawPrefix_agree a.channel H hj]
  · simp only [not_le] at H
    have hz := hb i (hmin ▸ H)
    have hp := RankData.rawPrefix_zero (p := p) (v := p.fastFields (N+1))
      (len := stop-first) hzero i H
    rw [hz,hp]

theorem RankData.full_symbolic_input {p : RankData} {B : RankBand} (h : p.Ready B)
    (hp : 1 < p.order) {as : List RankAtom} (hs : p.atomLayoutCheck as=true)
    (hstarts : RankData.sameStarts as=true) (hsup : as.all p.supportOK=true) (i : ℕ) :
    Symbols.Holds p.fullFeed (Symbols.input as i) (p.terms as i) := by
  cases hi : as[i]? with
  | none =>
    simp only [RankData.terms,hi,Symbols.input,List.getD_eq_getElem?_getD,List.getElem?_map,Option.map_none,Option.getD_none]
    exact Symbols.Holds.empty 0
  | some a =>
    have hm := List.mem_of_getElem? hi
    have ha := List.all_eq_true.mp hsup a hm
    have hc := List.all_eq_true.mp hs a hm
    generalize hl : layout a.channel as = g at hc
    rcases g with ⟨first,stop,k⟩
    obtain ⟨_,_,hN,hA,_,_,_⟩ := of_decide_eq_true hc
    have ht := RankData.atom_support (p := p) (a := a)
      (fun j hj => RankData.fullRaw_zero h hp ha hj (by
        unfold RankAtom.end at hA
        omega)) hs hm hstarts
    simp only [RankData.terms,hi,Symbols.input,List.getD_eq_getElem?_getD,List.getElem?_map,Option.map_some,Option.getD_some]
    simpa only [Symbols.Holds,Symbols.start,Symbols.eval_atom,RankAtom.end] using ht

end
end Physical186.SourceCertificate
end

section
/-! Positive angular inputs for tagged source moments. A nonzero channel
starts at its tag times the split, so the common initial segment can be omitted. -/

open PrimeGap186 Polynomial Finset
namespace Physical186.SourceCertificate.Jets
open PackedNat
noncomputable section

structure Family where
  channels : ℕ
  start : ℕ
  raw : ℕ → ℕ

def Family.Bounded (f : Family) : Prop :=
  ∀ k ≤ f.channels, (∀ i < N, get lanes (f.raw k) i ≤ 2*scale) ∧
    ∀ i < k*f.start, get lanes (f.raw k) i = 0

def highFamily (b : Fin 6) : Family := ⟨3,splitIndex b,highInput b⟩

def lowFamily (b : Fin 6) (q : ℕ) : Family :=
  ⟨1,firstBin b q,fun k => lowInput b q (if k=0 then 0 else 1)⟩

theorem high_bounded (b : Fin 6) (hc : ∀ k ≤ 3, check (highEval b k) = true) :
    (highFamily b).Bounded := by
  intro k hk
  refine ⟨(highInput_transfer b hc).2 k hk,?_⟩
  intro i hi
  exact (raw_get _ _ _).trans (ite_eq_right (not_le.mpr hi))

theorem low_bounded {b : Fin 6} {q : ℕ} (hk : physicalSourceComponentKind b q = 0)
    (hc : ∀ e, check (lowEval b q e) = true) : (lowFamily b q).Bounded := by
  intro k h
  have hh := (lowInput_transfer hk (all_low_ready b q hk) hc).2
  refine ⟨hh (if k=0 then 0 else 1),?_⟩
  intro i hi
  change k ≤ 1 at h
  change i < k * firstBin b q at hi
  interval_cases k
  · simp at hi
  · exact (raw_get _ _ _).trans (ite_eq_right (not_le.mpr hi))

private theorem direct_mass {raw first len : ℕ} (h0 : 0 < len) (hn : first+len ≤ N)
    (hx : ∀ i<N, get lanes raw i ≤ 2*scale) :
    (directProfileBound scale first len raw).massBound ≤ 4*N*scale := by
  have hlen : len ≤ 2^17 := (Nat.le_add_left ..).trans (hn.trans (by decide))
  have he (i : ℕ) (hi : i<len) : get lanes raw (first+i) ≤ 2*scale := hx _ (by omega)
  have hm := fastEntry_mass_uniform scale_pos hn he zLower_ge_two
  have hf := pMass_safe scale_pos hn he
  have heq : fastProfileFrom lanes scale first len raw FiberTable.directGUp =
      pack (2^lanes) len (fun i => fastEntry scale (get lanes raw (first+i))
        (FiberTable.G (first+i)+1)) := by
    rw [fastProfileFrom,zipFields_eq h0 hlen]
    unfold pack
    refine sum_congr rfl ?_
    intro i hi
    dsimp only
    rw [get_shiftRight,get_shiftRight,lanes,FiberTable.directGUp_get (i:=first+i) (by have := mem_range.mp hi; omega)]
  change digitSum lanes (fastProfileFrom lanes scale first len raw FiberTable.directGUp) ≤ _
  rw [heq,digitSum_pack _ hf]
  exact hm

def Family.powersFor (f : Family) (k first stop e : ℕ) :=
  powers stop e (shifted lanes first (directProfileBound scale first (stop-first) (f.raw k)))

def Family.atomTerm (f : Family) (a : RankAtom) :=
  fastAngular scale a.power a.offset a.length (get lanes (f.raw a.channel))

def Family.atomCheck (f : Family) (first stop maxPower : ℕ) (a : RankAtom) : Bool :=
  decide (a.channel ≤ f.channels ∧ first < stop ∧ stop ≤ N ∧ a.end ≤ stop ∧
    a.power ≤ maxPower ∧ maxPower ≤ 12 ∧ first ≤ a.channel*f.start)

theorem Family.atom_sound {f : Family} (h : f.Bounded) {a : RankAtom} {l r k : ℕ}
    (hc : f.atomCheck l r k a = true) :
    Realizes lanes precision
      (restrict a.offset a.length ((f.powersFor a.channel l r k).getD a.power zero))
      (f.atomTerm a) := by
  obtain ⟨hch,hlr,hr,hend,he,hk,hz⟩ := of_decide_eq_true hc
  have ha : l+(r-l) = r := Nat.add_sub_of_le hlr.le
  have h₁ := Nat.sub_pos_of_lt hlr
  have h₂ : l+(r-l) ≤ N := ha.trans_le hr
  have h₃ := (h a.channel hch).1
  have h₄ := (h a.channel hch).2
  have hh := directProfile_sound scale_pos h₁ h₂
    (pMass_safe scale_pos h₂ (fun i hi => h₃ (l+i) (by omega)))
  have hm : 2^k*(directProfileBound scale l (r-l) (f.raw a.channel)).massBound*(2*scale) <
      2^lanes :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk)
      (direct_mass h₁ h₂ h₃))).trans_lt (by decide +kernel)
  have hx := compact_fastAngular_sound hh h₂
    (fun i hi => h₄ i (hi.trans_le hz)) (off:=a.offset) (n:=a.length)
    (hend.trans ha.ge) he hm
  rw [ha] at hx
  exact hx

end
end Physical186.SourceCertificate.Jets
end

section
/-! One shared powers list per channel. Its first and last index and
largest requested power are determined directly by the atom list. -/

open PrimeGap186 Polynomial Finset
namespace Physical186.SourceCertificate.Jets
open PackedNat
noncomputable section

def Family.layoutCheck (f : Family) (as : List RankAtom) : Bool :=
  as.all fun a =>
    let (l,r,k) := layout a.channel as
    f.atomCheck l r k a && decide (a.channel ≤ 3)

def Family.atomList (f : Family) (as : List RankAtom) : List Stored :=
  let (l₀,r₀,k₀) := layout 0 as
  let (l₁,r₁,k₁) := layout 1 as
  let (l₂,r₂,k₂) := layout 2 as
  let (l₃,r₃,k₃) := layout 3 as
  let x₀ := f.powersFor 0 l₀ r₀ k₀
  let x₁ := f.powersFor 1 l₁ r₁ k₁
  let x₂ := f.powersFor 2 l₂ r₂ k₂
  let x₃ := f.powersFor 3 l₃ r₃ k₃
  as.map fun a =>
    let x := if a.channel=0 then x₀ else if a.channel=1 then x₁ else if a.channel=2 then x₂ else x₃
    restrict a.offset a.length (x.getD a.power zero)

def Family.storage (f : Family) (as : List RankAtom) (i : ℕ) :=
  (f.atomList as).getD i Stored.empty

def Family.terms (f : Family) (as : List RankAtom) (i : ℕ) :=
  (as.map f.atomTerm).getD i 0

theorem Family.storage_sound {f : Family} (h : f.Bounded) {as : List RankAtom}
    (hc : f.layoutCheck as = true) (i : ℕ) :
    Realizes lanes precision (f.storage as i) (f.terms as i) := by
  cases hi : as[i]? with
  | none =>
    have he : Realizes lanes precision Stored.empty 0 :=
      get_realizes_public (w:=lanes) (b:=precision) (s:=[]) (P:=[]) List.Forall₂.nil 0
    simpa only [Family.storage,Family.atomList,Family.terms,List.getD_eq_getElem?_getD,
      List.getElem?_map,hi,Option.map_none,Option.getD_none] using he
  | some a =>
    have h₀ := List.all_eq_true.mp hc a (List.mem_of_getElem? hi)
    simp only [Bool.and_eq_true] at h₀
    obtain ⟨h₁,h₂⟩ := h₀
    have hch : a.channel ≤ 3 := of_decide_eq_true h₂
    have ha := f.atom_sound h h₁
    simp only [Family.storage,Family.atomList,Family.terms,List.getD_eq_getElem?_getD,
      List.getElem?_map,hi,Option.map_some,Option.getD_some]
    interval_cases hh : a.channel <;>
      simpa [hh,layout,List.getD_eq_getElem?_getD] using ha

def Family.receipt (f : Family) (as : List RankAtom) (gates : List Gate)
    (k n mass loss sum : ℕ) : Bool :=
  let inputs := f.atomList as
  let (ok,values) := execute lanes precision (inputs.getD · Stored.empty) gates [] true
  let z := register values k
  ok && decide (z.length = n ∧ z.row.massBound = mass ∧ z.row.loss = loss ∧
    digitSum lanes z.row.packed = sum)

theorem Family.receipt_sound {f : Family} (h : f.Bounded) {as : List RankAtom}
    (hc : f.layoutCheck as = true) {gates : List Gate} {k n mass loss sum : ℕ}
    (hs : f.receipt as gates k n mass loss sum = true) :
    let z := evaluateRegister lanes precision (f.storage as) gates k
    Realizes lanes precision z (expressionRegister (f.terms as) gates k) ∧
    z.length = n ∧ z.row.massBound = mass ∧ z.row.loss = loss ∧
      digitSum lanes z.row.packed = sum := by
  simp only [receipt,execute_eq,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq] at hs
  exact ⟨registerRealizes (by decide) (by decide) (f.storage_sound h hc) hs.1 _,hs.2⟩

end
end Physical186.SourceCertificate.Jets
end

section
/-! The positive angular source is shared between the first and third
factorial moments. The erased coordinate keeps its original normalization. -/

open PrimeGap186 Polynomial Finset
namespace Physical186.SourceCertificate.Jets
open PackedNat
noncomputable section

def Family.mark (f : Family) := factorialMark f.channels (fun k => weight (f.raw k))
def Family.kernel (f : Family) := withUpperProfile (renorm f.mark)
def Family.read (f : Family) := lcoeff ℝ f.channels

def Family.root (f : Family) (W : ℕ → ℝ) :=
  40 * contraction N 40 f.kernel (readWeighted W f.read) outerTable

def Family.inner (f : Family) (W : ℕ → ℝ) (b : Fin 6) :=
  (40 / ((trialMesh:ℝ)*zLower)) * faceContraction N f.kernel (readWeighted W f.read) b

def Family.outer (f : Family) (W : ℕ → ℝ) (b : Fin 6) :=
  (40 / zLower) * faceContraction N f.kernel (erasedRead f.mark W f.read) b

theorem Family.nonneg (f : Family) {d : ℕ} (j : Fin d → ℕ) :
    0 ≤ f.read (productAt f.mark j) := by
  rw [Family.read,lcoeff_apply,Family.mark,factorialMark_coeff]
  exact sum_nonneg fun _ _ => prod_nonneg fun _ _ =>
    mul_nonneg (div_nonneg mesh_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem low_mark (b : Fin 6) (q : ℕ) :
    (lowFamily b q).mark = linearMark (weight (lowInput b q 0)) (weight (lowInput b q 1)) := by
  funext i
  simp [Family.mark,lowFamily,factorialMark,linearMark,sum_range_succ]

def lowW (b : Fin 6) (q d r : ℕ) := (radialWeight b q d r:ℝ)

theorem lowW_nonneg (b : Fin 6) (q d r : ℕ) : 0 ≤ lowW b q d r := by
  rw [lowW,radialWeight,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  positivity

variable {b : Fin 6} {q : ℕ}

theorem low_outer_bound (hk : physicalSourceComponentKind b q = 0) (hb : b.val < 2)
    (hc : ∀ e, check (lowEval b q e) = true) :
    (outerAmounts b q).1 ≤ (lowFamily b q).root (lowW b q 40) ∧
    (outerAmounts b q).2 ≤ (lowFamily b q).outer (lowW b q 40) b := by
  have hr := all_radial b q hk
  rw [radialTest,ite_eq_left hb] at hr
  obtain ⟨hl,hu⟩ := low_outer_transfer hk (lowInput_transfer hk (all_low_ready b q hk) hc).1
    (fun r _ => radialWeight_bound hk hr r)
  rw [← low_mark] at hl hu
  have hn (j : Fin 40 → ℕ) (_ : total j < N) :
      0 ≤ lowW b q 40 (total j) * (lowFamily b q).read (productAt (lowFamily b q).mark j) :=
    mul_nonneg (lowW_nonneg ..) (Family.nonneg _ _)
  exact ⟨hl.trans (root_from_upperProfile _ _ _ hn),hu.trans (outer_from_upperProfile _ _ _ _ hn)⟩

theorem low_inner_bound (hk : physicalSourceComponentKind b q = 0) (hb : 2 ≤ b.val)
    (hc : ∀ e, check (lowEval b q e) = true) :
    innerAmount b q ≤ (lowFamily b q).inner (lowW b q 39) b := by
  have hr := all_radial b q hk
  rw [radialTest,ite_eq_right (not_lt.mpr hb)] at hr
  have hl := low_inner_transfer hk (lowInput_transfer hk (all_low_ready b q hk) hc).1
    (fun r _ => radialWeight_bound hk hr r)
  rw [← low_mark] at hl
  exact hl.trans (inner_from_upperProfile b (lowFamily b q).mark (lowW b q 39)
    (lowFamily b q).read (fun _ _ => mul_nonneg (lowW_nonneg ..) (Family.nonneg ..)))

theorem high_outer_bound (hk : physicalSourceComponentKind b q = 2)
    (hc : ∀ k ≤ 3, check (highEval b k) = true) :
    (outerAmounts b q).1 ≤ (highFamily b).root (physicalSourceRadialMask b q 40) ∧
    (outerAmounts b q).2 ≤ (highFamily b).outer (physicalSourceRadialMask b q 40) b := by
  obtain ⟨hl,hu⟩ := high_outer_transfer hk (highInput_transfer b hc).1
  have hn (j : Fin 40 → ℕ) (_ : total j < N) :
      0 ≤ physicalSourceRadialMask b q 40 (total j) *
        (highFamily b).read (productAt (highFamily b).mark j) :=
    mul_nonneg (mask_nonneg ..) (Family.nonneg _ _)
  exact ⟨hl.trans (root_from_upperProfile _ _ _ hn),hu.trans (outer_from_upperProfile _ _ _ _ hn)⟩

theorem high_inner_bound (hk : physicalSourceComponentKind b q = 2)
    (hc : ∀ k ≤ 3, check (highEval b k) = true) :
    innerAmount b q ≤ (highFamily b).inner (physicalSourceRadialMask b q 39) b :=
  (high_inner_transfer hk (highInput_transfer b hc).1).trans
    (inner_from_upperProfile b (highFamily b).mark (physicalSourceRadialMask b q 39)
      (highFamily b).read (fun _ _ => mul_nonneg (mask_nonneg ..) (Family.nonneg ..)))

end
end Physical186.SourceCertificate.Jets
end

section
/-! Exchange the formal marking variable with the radius. The coefficient
of each marking degree is exactly the polynomial used by the packed kernels. -/

open PrimeGap186 Polynomial Finset
open scoped Polynomial.Bivariate
namespace Physical186.SourceCertificate.Jets
open PackedNat
noncomputable section

theorem swap_coeff (P : ℝ[X][Y]) (k r : ℕ) :
    ((Bivariate.swap P).coeff k).coeff r = (P.coeff r).coeff k := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial n p =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul_X_pow,coeff_monomial]
    by_cases h : n=r <;> simp [h,Ne.symm]

def Family.tag (f : Family) (n e : ℕ) := Bivariate.swap (taggedSeries n f.kernel e)
def Family.views (f : Family) (n e k : ℕ) := (f.tag n e).coeff k

theorem Family.component_views (f : Family) (n d : ℕ) (b : List ℕ) (r k : ℕ) :
    ((rawComponent n d f.kernel b).coeff r).coeff k =
      ((AngularLists.component d (f.tag n) b).coeff k).coeff r := by
  rw [← swap_coeff]
  simp only [rawComponent,AngularLists.component,map_list_prod,map_pow,map_mul,
    List.map_map,Function.comp_def,Family.tag]
  rfl

theorem Family.mark_coeff (f : Family) {k : ℕ} (hk : k ≤ f.channels) (r : ℕ) :
    (f.mark r).coeff k = weight (f.raw k) r := by
  simp only [Family.mark,factorialMark,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq]
  exact ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hk))

private theorem tagged_get (K : ℕ → ℝ[X]) {n r : ℕ} (hr : r < n) (e : ℕ) :
    (taggedSeries n K e).coeff r =
      K r * algebraMap ℝ ℝ[X] (g r ^2) * algebraMap ℝ ℝ[X] (t r)^e := by
  have hh (i:Fin n) : (taggedSeries n K e).coeff i.val =
      K i * algebraMap ℝ ℝ[X] (g i ^2) * algebraMap ℝ ℝ[X] (t i)^e := by
    simp only [taggedSeries,Physical186.series,finsetSum_coeff,coeff_C_mul_X_pow,
      Fin.val_inj,Fintype.sum_ite_eq]
  exact hh ⟨r,hr⟩

private theorem normalize_weight {m z : ℝ} (hm : 0 < m) (s : ℕ) (x g t : ℝ) :
    (m*z)⁻¹ * (m/s*x) * g * t = x/s*g/z*t := by
  simp only [div_eq_mul_inv,mul_inv]
  rw [show m⁻¹ * z⁻¹ * (m * (s:ℝ)⁻¹ * x) = (m⁻¹*m)*x*(s:ℝ)⁻¹*z⁻¹ by ac_rfl,
      inv_mul_cancel₀ hm.ne',one_mul]
  ac_rfl

theorem Family.views_get (f : Family) (e : ℕ) {k : ℕ} (hk : k ≤ f.channels)
    {n r : ℕ} (hr : r < n) :
    (f.views n e k).coeff r =
      (get lanes (f.raw k) r:ℝ)/scale*gUpper r^2/zLower*t r^e := by
  rw [Family.views,Family.tag,swap_coeff,tagged_get _ hr,Family.kernel,profile_ideal,renorm,
    Polynomial.algebraMap_eq,← map_pow,coeff_mul_C,coeff_mul_C,AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul,Family.mark_coeff f hk,weight]
  exact normalize_weight mesh_pos _ _ _ _

theorem Family.atom_coeff (f : Family) (a : RankAtom) {j : ℕ} (hj : j < a.length) :
    (f.atomTerm a).coeff j =
      (get lanes (f.raw a.channel) (a.offset+j):ℝ)/scale*gUpper (a.offset+j)^2 /
        zLower*t (a.offset+j)^a.power :=
  congrFun (truncate_poly a.length (fun i : Fin a.length =>
    (get lanes (f.raw a.channel) (a.offset+i.val):ℝ)/scale*gUpper (a.offset+i.val)^2 /
      zLower*t (a.offset+i.val)^a.power)) ⟨j,hj⟩

theorem Family.shift_atom {f : Family} (hf : f.Bounded) {a : RankAtom}
    (hc : a.channel ≤ f.channels) (ha : a.end ≤ N) (ho : a.offset ≤ a.channel*f.start) :
    Agree a.end (X^a.offset * f.atomTerm a) (f.views N a.power a.channel) := by
  intro i hi
  rw [coeff_X_pow_mul',f.views_get _ hc (hi.trans_le ha)]
  rw [RankAtom.end] at hi
  split_ifs with h
  · rw [f.atom_coeff a (by omega),Nat.add_sub_of_le h]
  · simp [(hf _ hc).2 i (by omega)]

end
end Physical186.SourceCertificate.Jets
end

section
/-! An integer register returns the exact marked component below its cutoff,
with a single rigorously bounded rounding loss. -/

open Polynomial Finset
namespace Physical186.SourceCertificate
noncomputable section

theorem Symbols.verify_sound {P : Symbols.Table} {a : List RankAtom}
    {A : ℕ → ℝ[X]} (ha : ∀ i, Symbols.Holds P (Symbols.input a i) (A i))
    {gates : List Gate} {i l n : ℕ} {t : Symbols.Poly}
    (h : Symbols.verify a gates i l n t = true)
    {w b : ℕ} {z : Stored} (hz : Realizes w b z (expressionRegister A gates i))
    (hn : z.length = n) :
    Sound w b (l+n) (Symbols.eval P t) (shifted w l z.row) := by
  have hs := Symbols.verify_agree ha h
  have ht : truncate (l+n) (X^l*expressionRegister A gates i) =
      truncate (l+n) (Symbols.eval P t) := funext fun j => hs _ j.isLt
  unfold Realizes at hz
  rw [hn] at hz
  have hu := hz.shifted (l:=l)
  exact ⟨hu.fits,by rw [←ht]; exact hu.below,hu.mass_le,by rw [←ht]; exact hu.loss_le⟩

theorem Symbols.weighted {P : Symbols.Table} {a : List RankAtom}
    {A : ℕ → ℝ[X]} (ha : ∀ i, Symbols.Holds P (Symbols.input a i) (A i))
    {gates : List Gate} {i l n : ℕ} {t : Symbols.Poly}
    (h : Symbols.verify a gates i l n t = true)
    (W : ℕ → ℝ) :
    (∑ j ∈ range (l+n), W j * (Symbols.eval P t).coeff j) =
      ∑ j : Fin n, W (l+j.val) * (expressionRegister A gates i).coeff j.val := by
  rw [← (Symbols.verify_agree ha h).sum_weighted, sum_range_add]
  have hz : (∑ j ∈ range l, W j * (X^l*expressionRegister A gates i).coeff j) = 0 :=
    sum_eq_zero fun j hj => by
      rw [coeff_X_pow_mul',ite_eq_right (not_le.mpr (mem_range.mp hj)),mul_zero]
  rw [hz,zero_add,← Fin.sum_univ_eq_sum_range]
  simp [coeff_X_pow_mul']

namespace Jets

def Family.offsets (f : Family) (as : List RankAtom) : Bool :=
  as.all fun a => decide (a.offset ≤ a.channel*f.start)

theorem Family.holds {f : Family} (h : f.Bounded) {as : List RankAtom}
    (hc : f.layoutCheck as = true) (ho : f.offsets as = true) (i : ℕ) :
    Symbols.Holds (f.views N) (Symbols.input as i) (f.terms as i) := by
  cases hi : as[i]? with
  | none =>
    simp only [Symbols.input,Family.terms,List.getD_eq_getElem?_getD,List.getElem?_map,hi,
      Option.map_none,Option.getD_none]
    exact Symbols.Holds.empty _
  | some a =>
    have hm := List.mem_of_getElem? hi
    have h₀ := List.all_eq_true.mp hc a hm
    simp only [Bool.and_eq_true] at h₀
    obtain ⟨hch,_,hr,hend,_⟩ := of_decide_eq_true h₀.1
    have hx : a.offset ≤ a.channel*f.start := of_decide_eq_true (List.all_eq_true.mp ho a hm)
    simp only [Symbols.input,Family.terms,List.getD_eq_getElem?_getD,List.getElem?_map,hi,
      Option.map_some,Option.getD_some,Symbols.Holds,Symbols.start,Symbols.eval_atom]
    exact Family.shift_atom h hch (hend.trans hr) hx

end Jets
end
end Physical186.SourceCertificate
end

section
/-! Explicit coefficients for the marked first and third factorial moments. -/

open Polynomial Finset
namespace Physical186.SourceCertificate.Jets
noncomputable section

variable {R : Type*} [CommSemiring R]

theorem mul_second (P Q : R[X]) :
    (P*Q).coeff 2 = P.coeff 0*Q.coeff 2 + P.coeff 1*Q.coeff 1 + P.coeff 2*Q.coeff 0 := by
  rw [coeff_mul, Nat.antidiagonal_eq_map]
  simp [sum_range_succ]
  rfl

theorem mul_third (P Q : R[X]) :
    (P*Q).coeff 3 = P.coeff 0*Q.coeff 3 + P.coeff 1*Q.coeff 2 +
      P.coeff 2*Q.coeff 1 + P.coeff 3*Q.coeff 0 := by
  rw [coeff_mul, Nat.antidiagonal_eq_map]
  simp [sum_range_succ]
  rfl

theorem power_zero (P : R[X]) (n : ℕ) :
    (P^n).coeff 0 = P.coeff 0 ^ n := map_pow constantCoeff P n

theorem power_first (P : R[X]) (m : ℕ) :
    (P^(m+1)).coeff 1 = ((m+1:ℕ) : R) * P.coeff 0 ^ m * P.coeff 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,mul_coeff_one,ih,power_zero]
    push_cast
    ring

theorem power_second (P : R[X]) (m : ℕ) :
    (P^(m+2)).coeff 2 =
      ((m+2:ℕ):R)*P.coeff 0^(m+1)*P.coeff 2 +
      ((m+2).choose 2:R)*P.coeff 0^m*P.coeff 1^2 := by
  induction m with
  | zero =>
    rw [pow_two,mul_second]
    norm_num
    ring
  | succ m ih =>
    rw [pow_succ,mul_second,ih,power_first P (m+1),power_zero,
      show (m.succ+2).choose 2 = (m+2).choose 1 + (m+2).choose 2 from
        Nat.choose_succ_succ (m+2) 1,Nat.choose_one_right]
    push_cast
    ring

theorem power_third (P : R[X]) (m : ℕ) :
    (P^(m+3)).coeff 3 =
      ((m+3:ℕ):R)*P.coeff 0^(m+2)*P.coeff 3 +
      (2:R)*((m+3).choose 2:R)*P.coeff 0^(m+1)*P.coeff 1*P.coeff 2 +
      ((m+3).choose 3:R)*P.coeff 0^m*P.coeff 1^3 := by
  induction m with
  | zero =>
    rw [pow_succ,pow_two,mul_third,mul_second,mul_coeff_one,mul_coeff_zero,mul_third]
    norm_num [Nat.choose]
    ring
  | succ m ih =>
    rw [pow_succ,mul_third,ih,power_second P (m+1),power_first P (m+2),power_zero,
      show (m.succ+3).choose 2 = (m+3).choose 1 + (m+3).choose 2 from
        Nat.choose_succ_succ (m+3) 1,
      show (m.succ+3).choose 3 = (m+3).choose 2 + (m+3).choose 3 from
        Nat.choose_succ_succ (m+3) 2,Nat.choose_one_right]
    push_cast
    ring

end
end Physical186.SourceCertificate.Jets
end

section
/-! Compute the exact symbolic polynomial of every marked angular block.
Only marking degrees 0 through 3 are needed. -/

open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Physical186.SourceCertificate.Symbols
open Jets

def collect : List Poly → Poly
  | [] => []
  | p::ps => add p (collect ps)

def main (n k : ℕ) : Poly :=
  let x := atom 0 0
  let y := atom 0 1
  let z := atom 0 2
  let u := atom 0 3
  match k with
  | 0 => pow x n
  | 1 => scale n (mul (pow x (n-1)) y)
  | 2 => add (scale n (mul (pow x (n-1)) z))
      (scale (n.choose 2) (mul (pow x (n-2)) (pow y 2)))
  | _+3 => add (add (scale n (mul (pow x (n-1)) u))
      (scale (2*n.choose 2) (mul (mul (pow x (n-2)) y) z)))
        (scale (n.choose 3) (mul (pow x (n-3)) (pow y 3)))

def expand (n : ℕ) : List ℕ → ℕ → Poly
  | [], k => main n k
  | e::es, k => collect ((List.range (k+1)).map fun i =>
      mul (atom e i) (expand n es (k-i)))

def signatureTerms (l : List ℕ) : List (List ℕ) :=
  (AngularLists.layouts l.length l).map (List.insertionSort (· ≤ ·))

def signature (d k : ℕ) (l : List ℕ) : Poly :=
  let L := signatureTerms l
  collect (L.dedup.map fun b => scale (L.count b * d.descFactorial b.length)
    (expand (d-b.length) b k))

noncomputable section
variable (T : Table)

theorem eval_collect (p : List Poly) :
    eval T (collect p) = (p.map (eval T)).sum := by
  induction p with
  | nil => rfl
  | cons x xs ih => rw [collect,eval_add,ih,List.map_cons,List.sum_cons]

def coeffs (P : ℕ → ℝ[X][Y]) : Table := fun e k => (P e).coeff k

variable (P : ℕ → ℝ[X][Y])

theorem eval_main {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ 3) :
    eval (coeffs P) (main n k) = (P 0 ^ n).coeff k := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hm
  subst n
  interval_cases k
  · rw [main,eval_pow,eval_atom,power_zero]; rfl
  · rw [main,eval_scale,eval_mul,eval_pow,eval_atom,eval_atom,power_first (P 0) (m+2)]
    simp only [coeffs,show m+3-1=m+2 by omega,map_natCast]
    ring
  · rw [main,eval_add,eval_scale,eval_scale,eval_mul,eval_mul,eval_pow,eval_pow,eval_pow,
      eval_atom,eval_atom,eval_atom,power_second (P 0) (m+1)]
    simp only [coeffs,show m+3-1=m+2 by omega, show m+3-2=m+1 by omega,map_natCast]
    ring
  · rw [main,eval_add,eval_add,eval_scale,eval_scale,eval_scale,eval_mul,eval_mul,eval_mul,
      eval_mul,eval_pow,eval_pow,eval_pow,eval_pow,eval_atom,eval_atom,eval_atom,eval_atom,
      power_third (P 0) m]
    simp only [coeffs,show m+3-1=m+2 by omega,show m+3-2=m+1 by omega,Nat.add_sub_cancel,
      map_natCast]
    rw [Nat.cast_mul,Nat.cast_ofNat]
    ring

theorem eval_expand {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ 3) (b : List ℕ) :
    eval (coeffs P) (expand n b k) =
      ((b.map P).prod * P 0 ^ n).coeff k := by
  induction b generalizing k with
  | nil => rw [expand,eval_main P hn hk,List.map_nil,List.prod_nil,one_mul]
  | cons e es ih =>
    rw [expand,eval_collect,List.map_map,List.map_cons,List.prod_cons,mul_assoc,coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    apply sum_congr rfl
    intro i _
    simp only [Function.comp_apply,eval_mul,eval_atom,ih (by omega : k-i ≤ 3)]
    rfl

end
end Physical186.SourceCertificate.Symbols
end

section
/-! The exact list giving one signed radial weight consists of all positive
angular terms belonging to its physical signature. -/

open Polynomial Finset
open scoped Polynomial.Bivariate
namespace Physical186.SourceCertificate.Symbols
open Jets AngularLists
noncomputable section

theorem signatureTerms_eq (σ : Multiset ℕ) :
    (signatureTerms (sorted σ) : Multiset (List ℕ)) = patterns σ := by
  rw [signatureTerms,sorted_length]
  rfl

theorem signatureTerms_count (σ : Multiset ℕ) (b : List ℕ) (d : ℕ) :
    (signatureTerms (sorted σ)).count b * d.descFactorial b.length = multiplicity d σ b := by
  rw [AngularLists.multiplicity,← signatureTerms_eq,Multiset.coe_count]
  simp only [List.count_eq_countP]
  congr 3
  funext x
  rw [Bool.eq_iff_iff,beq_iff_eq]
  exact (decide_eq_true_iff (p:=x=b)).symm

theorem eval_signature (P : ℕ → ℝ[X][Y]) {d k : ℕ} {σ : Multiset ℕ}
    (hd : σ.card+3 ≤ d) (hk : k ≤ 3) :
    eval (coeffs P) (signature d k (sorted σ)) =
      ∑ b ∈ blocks σ, (multiplicity d σ b:ℝ[X]) * (component d P b).coeff k := by
  have he : (signatureTerms (sorted σ)).toFinset = blocks σ := by
    rw [blocks,← signatureTerms_eq,List.toFinset_coe]
  rw [signature,eval_collect,List.map_map,← List.sum_toFinset _ (List.nodup_dedup _),
    List.toFinset_dedup,he]
  refine sum_congr rfl ?_
  intro b hb
  have hb' := (blocks_mem hb).1
  simp only [Function.comp_apply,eval_scale,signatureTerms_count,map_natCast,
    eval_expand P (by omega : 3 ≤ d-b.length) hk,component]
  rw [mul_comm (P 0 ^ _)]

theorem eval_signature_coeff (f : Family) (n : ℕ) {d k : ℕ} {σ : Multiset ℕ}
    (hd : σ.card+3 ≤ d) (hk : k ≤ 3) (r : ℕ) :
    (eval (f.views n) (signature d k (sorted σ))).coeff r =
      ((channel n d f.kernel σ).coeff r).coeff k := by
  have ha : f.views n = coeffs (f.tag n) := rfl
  rw [ha,eval_signature _ hd hk,channel_eq_sum _ _ _ _ (by omega)]
  simp only [signatures,finsetSum_coeff,map_natCast,
    coeff_natCast_mul,Family.component_views]

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Select a pair of marking degrees from the trivariate Palm polynomial.
The radius remains a polynomial variable. -/

open Polynomial
namespace Physical186.SourceCertificate.PalmSymbols
open Jets
noncomputable section

abbrev Triple := Polynomial TwoTags

private theorem swap_get {R : Type*} [CommSemiring R] (P : Polynomial (Polynomial R)) (k r : ℕ) :
    ((Bivariate.swap P).coeff k).coeff r = (P.coeff r).coeff k := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial n p =>
    rw [Bivariate.swap_monomial,coeff_mul_C,coeff_map,coeff_C_mul_X_pow,coeff_monomial]
    by_cases h : n=r <;> simp [h,Ne.symm]

def pick (P : Triple) (i j : ℕ) : ℝ[X] :=
  (Bivariate.swap ((Bivariate.swap P).coeff i)).coeff j

theorem pick_coeff (P : Triple) (i j r : ℕ) :
    (pick P i j).coeff r = ((P.coeff r).coeff i).coeff j := by
  rw [pick,swap_get,swap_get]

theorem pick_zero (P Q : Triple) :
    pick (P*Q) 0 0 = pick P 0 0 * pick Q 0 0 := by
  simp only [pick,map_mul,mul_coeff_zero]

theorem pick_owner (P Q : Triple) :
    pick (P*Q) 1 0 = pick P 0 0 * pick Q 1 0 + pick P 1 0 * pick Q 0 0 := by
  simp only [pick,map_mul,mul_coeff_zero,mul_coeff_one,map_add,coeff_add]

theorem pick_other (P Q : Triple) :
    pick (P*Q) 0 1 = pick P 0 0 * pick Q 0 1 + pick P 0 1 * pick Q 0 0 := by
  simp only [pick,map_mul,mul_coeff_zero,mul_coeff_one]

theorem pick_both (P Q : Triple) :
    pick (P*Q) 1 1 = pick P 0 0 * pick Q 1 1 + pick P 1 0 * pick Q 0 1 +
      pick P 0 1 * pick Q 1 0 + pick P 1 1 * pick Q 0 0 := by
  simp only [pick,map_mul,mul_coeff_one,map_add,coeff_add]
  ac_rfl

theorem plain_pow (P : Triple) (n : ℕ) :
    pick (P^n) 0 0 = pick P 0 0^n := by
  simp only [pick,map_pow,power_zero]

theorem owner_pow (P : Triple) (m : ℕ) :
    pick (P^(m+1)) 1 0 = ((m+1:ℕ):ℝ[X]) * pick P 0 0^m * pick P 1 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pick_owner,ih,plain_pow]
    push_cast
    ring

theorem other_pow (P : Triple) (m : ℕ) :
    pick (P^(m+1)) 0 1 = ((m+1:ℕ):ℝ[X]) * pick P 0 0^m * pick P 0 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pick_other,ih,plain_pow]
    push_cast
    ring

theorem both_pow (P : Triple) (m : ℕ) :
    pick (P^(m+2)) 1 1 =
      ((m+2:ℕ):ℝ[X])*pick P 0 0^(m+1)*pick P 1 1 +
      ((m+2:ℕ):ℝ[X])*((m+1:ℕ):ℝ[X])*pick P 0 0^m*pick P 1 0*pick P 0 1 := by
  induction m with
  | zero =>
    rw [pow_two,pick_both]
    norm_num
    ring
  | succ m ih =>
    rw [pow_succ,pick_both,ih,owner_pow P (m+1),other_pow P (m+1),plain_pow]
    push_cast
    ring

end
end Physical186.SourceCertificate.PalmSymbols
end

section
/-! The four Palm labels use the two ordinary first-degree extraction
rules, including the case in which both marks select the same factor. -/

open Polynomial Finset
namespace Physical186.SourceCertificate.PalmSymbols
open Symbols

def core (n i j : ℕ) : Symbols.Poly :=
  let x := Symbols.atom 0 0
  let y := Symbols.atom 0 1
  let z := Symbols.atom 0 2
  let u := Symbols.atom 0 3
  match i,j with
  | 0,0 => Symbols.pow x n
  | _+1,0 => Symbols.scale n (Symbols.mul (Symbols.pow x (n-1)) y)
  | 0,_+1 => Symbols.scale n (Symbols.mul (Symbols.pow x (n-1)) z)
  | _+1,_+1 => Symbols.add (Symbols.scale n (Symbols.mul (Symbols.pow x (n-1)) u))
      (Symbols.scale (n*(n-1)) (Symbols.mul (Symbols.mul (Symbols.pow x (n-2)) y) z))

def marked (n : ℕ) : List ℕ → ℕ → ℕ → Symbols.Poly
  | [], i, j => core n i j
  | e::es, i, j =>
    let a := marked n es 0 0
    let b := marked n es 1 0
    let c := marked n es 0 1
    let d := marked n es 1 1
    let x := Symbols.atom e 0
    let y := Symbols.atom e 1
    let z := Symbols.atom e 2
    let u := Symbols.atom e 3
    match i,j with
    | 0,0 => Symbols.mul x a
    | _+1,0 => Symbols.add (Symbols.mul x b) (Symbols.mul y a)
    | 0,_+1 => Symbols.add (Symbols.mul x c) (Symbols.mul z a)
    | _+1,_+1 => Symbols.add (Symbols.add (Symbols.add (Symbols.mul x d) (Symbols.mul y c)) (Symbols.mul z b)) (Symbols.mul u a)

def code (d i j : ℕ) (l : List ℕ) : Symbols.Poly :=
  let L := signatureTerms l
  collect (L.dedup.map fun b => Symbols.scale (L.count b * d.descFactorial b.length)
    (marked (d-b.length) b i j))

noncomputable section

def Represents (A : Symbols.Table) (P : ℕ → Triple) :=
  ∀ e i j, i ≤ 1 → j ≤ 1 → A e (i+2*j) = pick (P e) i j

variable {A : Symbols.Table} {P : ℕ → Triple}

theorem eval_core (hp : Represents A P) {n i j : ℕ} (hn : 2 ≤ n)
    (hi : i ≤ 1) (hj : j ≤ 1) :
    Symbols.eval A (core n i j) = pick (P 0 ^ n) i j := by
  have h0 : A 0 0 = pick (P 0) 0 0 := hp 0 0 0 (by decide) (by decide)
  have h1 : A 0 1 = pick (P 0) 1 0 := hp 0 1 0 (by decide) (by decide)
  have h2 : A 0 2 = pick (P 0) 0 1 := hp 0 0 1 (by decide) (by decide)
  have h3 : A 0 3 = pick (P 0) 1 1 := hp 0 1 1 (by decide) (by decide)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hm
  subst n
  interval_cases i <;> interval_cases j <;>
    simp only [core,eval_scale,eval_add,eval_mul,eval_pow,eval_atom,map_natCast,h0,h1,h2,h3,
      show m+2-1=m+1 by omega,Nat.add_sub_cancel]
  · rw [plain_pow]
  · rw [other_pow _ (m+1),mul_assoc]
  · rw [owner_pow _ (m+1),mul_assoc]
  · rw [both_pow _ m,Nat.cast_mul]
    ring

theorem eval_marked (hp : Represents A P) {n i j : ℕ} (hn : 2 ≤ n)
    (hi : i ≤ 1) (hj : j ≤ 1) (b : List ℕ) :
    Symbols.eval A (marked n b i j) = pick ((b.map P).prod * P 0 ^ n) i j := by
  induction b generalizing i j with
  | nil => rw [List.map_nil,List.prod_nil,one_mul,marked,eval_core hp hn hi hj]
  | cons e es ih =>
    have h0 : A e 0 = pick (P e) 0 0 := hp e 0 0 (by decide) (by decide)
    have h1 : A e 1 = pick (P e) 1 0 := hp e 1 0 (by decide) (by decide)
    have h2 : A e 2 = pick (P e) 0 1 := hp e 0 1 (by decide) (by decide)
    have h3 : A e 3 = pick (P e) 1 1 := hp e 1 1 (by decide) (by decide)
    rw [List.map_cons,List.prod_cons,mul_assoc]
    interval_cases i <;> interval_cases j <;>
      simp only [marked,eval_add,eval_mul,eval_atom,h0,h1,h2,h3,
        ih (i:=0) (j:=0) (by decide) (by decide),ih (i:=1) (j:=0) (by decide) (by decide),
        ih (i:=0) (j:=1) (by decide) (by decide),ih (i:=1) (j:=1) (by decide) (by decide),
        pick_both,pick_owner,pick_other,pick_zero]

end
end Physical186.SourceCertificate.PalmSymbols
end

section
/-! A Palm row is the mixed first coefficient of the two markings.
A shared initial segment per atom suffices for every component. -/

open Polynomial Finset
namespace Physical186.SourceCertificate.PalmSymbols
open AngularLists
noncomputable section

def table (A : Symbols.Table) (P : ℕ → Triple) : Symbols.Table :=
  fun e k => if k≤3 then pick (P e) (k % 2) (k/2) else A e k

theorem table_represents (A : Symbols.Table) (P : ℕ → Triple) :
    Represents (table A P) P := by
  intro e i j hi hj
  interval_cases i <;> interval_cases j <;> rfl

variable {A : Symbols.Table} {P : ℕ → Triple}

theorem table_agree {n : ℕ}
    (h : ∀ e i j, i≤1 → j≤1 → Agree n (pick (P e) i j) (A e (i+2*j))) (e k : ℕ) :
    Agree n (table A P e k) (A e k) := by
  rw [table]
  split_ifs with hk
  · have hx := h e (k % 2) (k/2) (by omega) (by omega)
    rwa [Nat.mod_add_div] at hx
  · exact Agree.refl n _

theorem eval_code (hp : Represents A P) {d i j : ℕ} {σ : Multiset ℕ}
    (hd : σ.card+2 ≤ d) (hi : i ≤ 1) (hj : j ≤ 1) :
    Symbols.eval A (code d i j (sorted σ)) =
      ∑ b ∈ blocks σ, (multiplicity d σ b:ℝ[X]) * pick (component d P b) i j := by
  have he : (Symbols.signatureTerms (sorted σ)).toFinset = blocks σ := by
    rw [blocks,← Symbols.signatureTerms_eq,List.toFinset_coe]
  rw [code,Symbols.eval_collect,List.map_map,← List.sum_toFinset _ (List.nodup_dedup _),
    List.toFinset_dedup,he]
  refine sum_congr rfl ?_
  intro b hb
  have hb' := (blocks_mem hb).1
  simp only [Function.comp_apply,Symbols.eval_scale,Symbols.signatureTerms_count,map_natCast,
    eval_marked hp (by omega : 2 ≤ d-b.length) hi hj,component]
  rw [mul_comm (P 0 ^ _)]

theorem eval_signature_coeff {K : ℕ → TwoTags} {n : ℕ}
    (h : ∀ e i j, i ≤ 1 → j ≤ 1 →
      Agree n (pick (taggedSeries n K e) i j) (A e (i+2*j)))
    {d i j : ℕ} {σ : Multiset ℕ} (hd : σ.card+2 ≤ d)
    (hi : i ≤ 1) (hj : j ≤ 1) {r : ℕ} (hr : r < n) :
    (Symbols.eval A (code d i j (sorted σ))).coeff r =
      (((channel n d K σ).coeff r).coeff i).coeff j := by
  rw [← Symbols.eval_agree (table_agree h) _ r hr,
    eval_code (table_represents _ _) hd hi hj,channel_eq_sum _ _ _ _ (by omega)]
  simp only [signatures,finsetSum_coeff,map_natCast,coeff_natCast_mul,pick_coeff,rawComponent]

end
end Physical186.SourceCertificate.PalmSymbols
end

section
/-! A symbolic schedule describes grouped positive angular contributions.
Several labels may use the same register, and a label may occur in
several independently checked circuits. -/

open Polynomial Finset
namespace Physical186.SourceCertificate.Symbols

structure Use where
  idx : ℕ
  labels : List ℕ

structure Block where
  atoms : List RankAtom
  code : List Chunk
  outs : List Use

def Block.gates (b : Block) := b.code.flatMap unpack

def Block.record (b : Block) := run b.atoms b.gates [] true
def Block.slot (b : Block) (u : Use) := pick b.record.2 u.idx

abbrev Entry := ℕ × Poly

def Block.entries (b : Block) : List Entry :=
  b.outs.flatMap fun u => u.labels.map fun k => (k,(b.slot u).support)

def Block.fits (b : Block) (stop : ℕ) : Bool :=
  b.record.1 && b.outs.all fun u =>
    let x := b.slot u
    decide (x.offset+x.length=stop ∧ 0<x.length)

def select (k : ℕ) (xs : List Entry) : Poly :=
  collect ((xs.filter (fun x => x.1 == k)).map Prod.snd)

def complete (labels : List ℕ) (target : ℕ → Poly) (entries : List Entry) : Bool :=
  entries.all (fun x => labels.contains x.1) &&
    labels.all (fun k => decide (normal (select k entries) = normal (target k)))

def validRow (stop : ℕ) (labels : List ℕ) (target : ℕ → Poly) (bs : List Block) : Bool :=
  bs.all (fun b => b.fits stop) && complete labels target (bs.flatMap Block.entries)

noncomputable section

def dot (P : Table) (stop : ℕ) (W : ℕ → ℝ) (p : Poly) :=
  ∑ r ∈ range stop, W r * (eval P p).coeff r

def contribution (P : Table) (stop : ℕ) (W : ℕ → ℕ → ℝ) (x : Entry) :=
  dot P stop (W x.1) x.2

def actual (P : Table) (stop : ℕ) (W : ℕ → ℕ → ℝ) (b : Block) :=
  (b.entries.map (contribution P stop W)).sum

def required (P : Table) (stop : ℕ) (W : ℕ → ℕ → ℝ)
    (labels : List ℕ) (target : ℕ → Poly) :=
  ∑ k ∈ labels.toFinset, dot P stop (W k) (target k)

variable (P : Table) (stop : ℕ) (W : ℕ → ℕ → ℝ)

theorem dot_add (V : ℕ → ℝ) (p q : Poly) :
    dot P stop V (add p q) = dot P stop V p + dot P stop V q := by
  simp only [dot,eval_add,coeff_add,mul_add,sum_add_distrib]

theorem select_total {labels : List ℕ} {xs : List Entry}
    (h : ∀ x ∈ xs, x.1 ∈ labels) :
    (∑ k ∈ labels.toFinset, dot P stop (W k) (select k xs)) =
      (xs.map (contribution P stop W)).sum := by
  induction xs with
  | nil => simp [select,collect,dot,eval_nil]
  | cons x xs ih =>
    have hx := List.mem_toFinset.mpr (h x (by simp))
    have ht := ih (fun y hy => h y (by simp [hy]))
    have he (k : ℕ) :
        dot P stop (W k) (select k (x::xs)) =
          (if x.1=k then contribution P stop W x else 0) + dot P stop (W k) (select k xs) := by
      by_cases hk : x.1=k
      · subst k
        simp only [select,List.filter_cons,beq_self_eq_true,ite_true,List.map_cons,collect,
          dot_add,contribution]
      · simp [select,hk]
    simp only [he,sum_add_distrib,sum_ite_eq,ite_eq_left hx,ht,List.map_cons,List.sum_cons]

theorem complete_total {labels : List ℕ} {target : ℕ → Poly} {xs : List Entry}
    (h : complete labels target xs = true) :
    required P stop W labels target = (xs.map (contribution P stop W)).sum := by
  simp only [complete,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    decide_eq_true_eq] at h
  rw [← select_total P stop W h.1]
  refine sum_congr rfl fun k hk => ?_
  have he := congrArg (eval P) (h.2 k (List.mem_toFinset.mp hk))
  rw [eval_normal,eval_normal] at he
  rw [dot,dot,he]

theorem row_total {labels : List ℕ} {target : ℕ → Poly} {bs : List Block}
    (h : validRow stop labels target bs = true) :
    required P stop W labels target = (bs.map (actual P stop W)).sum := by
  rw [complete_total P stop W (Bool.and_eq_true_iff.mp h).2]
  clear h
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    rfl

end
end Physical186.SourceCertificate.Symbols
end

section
/-! The weight for one output is the sum of its continuation weights.
A signed scalar is returned per block. -/

open Polynomial Finset
namespace Physical186.SourceCertificate.Symbols

abbrev Pack := List ℕ → ℕ → ℕ → SignedWeight

def Block.price (b : Block) (pack : Pack) (u : Use) :=
  let a := b.slot u
  pack u.labels a.offset a.length

def Block.checkUse (b : Block) (pack : Pack) (v : List Stored) (u : Use) : Bool :=
  let r := register v u.idx
  let z := b.price pack u
  decide (r.length=(b.slot u).length) && dotChecked lanes r.length r.row z

def Block.charge (b : Block) (pack : Pack) (v : List Stored) (u : Use) : ℤ :=
  let r := register v u.idx
  directedNumerator lanes r.length r.row (b.price pack u)

def Block.check (b : Block) (atom : ℕ → Stored) (pack : Pack) (bound : ℤ) : Bool :=
  let (ok,v) := execute lanes precision atom b.gates [] true
  ok && (b.outs.all (b.checkUse pack v)) && decide ((b.outs.map (b.charge pack v)).sum ≤ bound)

noncomputable section

def groupPrice (W : ℕ → ℕ → ℝ) (labels : List ℕ) (r : ℕ) :=
  (labels.map (fun k => W k r)).sum

def Block.ValidPrice (b : Block) (W : ℕ → ℕ → ℝ) (pack : Pack) (c : ℕ) :=
  ∀ u ∈ b.outs, WeightSound lanes c (b.slot u).length
    (fun j => groupPrice W u.labels ((b.slot u).offset+j.val)) (b.price pack u)

def Block.partialValue (b : Block) (P : Table) (stop : ℕ) (W : ℕ → ℕ → ℝ) (u : Use) :=
  dot P stop (groupPrice W u.labels) (b.slot u).support

private theorem group_total (P : Table) (stop : ℕ) (W : ℕ → ℕ → ℝ) (labels : List ℕ) (p : Poly) :
    ((labels.map (fun k => (k,p))).map (contribution P stop W)).sum =
      dot P stop (groupPrice W labels) p := by
  induction labels with
  | nil => simp [dot,groupPrice]
  | cons k ks ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih]
    simp only [contribution,dot,groupPrice,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]

theorem actual_eq (b : Block) (P : Table) (stop : ℕ) (W : ℕ → ℕ → ℝ) :
    actual P stop W b = (b.outs.map (b.partialValue P stop W)).sum := by
  unfold actual Block.entries
  generalize b.outs = outs
  induction outs with
  | nil => rfl
  | cons u us ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    exact congrArg (· + _) (group_total _ _ _ _ _)

variable {b : Block} {P : Table} {A : ℕ → ℝ[X]} {atom : ℕ → Stored}
  {pack : Pack} {W : ℕ → ℕ → ℝ} {c stop : ℕ}

theorem Block.matches (hf : b.fits stop = true) {u : Use} (hu : u ∈ b.outs) :
    verify b.atoms b.gates u.idx (b.slot u).offset (b.slot u).length (b.slot u).support=true ∧
    (b.slot u).offset+(b.slot u).length=stop ∧ 0<(b.slot u).length := by
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp hf
  refine ⟨?_,of_decide_eq_true (List.all_eq_true.mp h₁ u hu)⟩
  simp only [verify,matchesAt,Block.slot,Block.record] at *
  simp [h₀]

theorem Block.single_upper (hf : b.fits stop = true)
    (hs : ∀ i, Holds P (input b.atoms i) (A i))
    (hr : ∀ i, Realizes lanes precision (atom i) (A i))
    (hp : b.ValidPrice W pack c)
    (hv : valid lanes precision atom b.gates [] = true)
    {u : Use} (hu : u ∈ b.outs)
    (hc : b.checkUse pack (evaluate lanes precision atom b.gates []) u = true) :
    b.partialValue P stop W u ≤
      (b.charge pack (evaluate lanes precision atom b.gates []) u : ℝ)/2^(precision+c) := by
  obtain ⟨hok,he,hn⟩ := b.matches hf hu
  obtain ⟨hl,hd⟩ := Bool.and_eq_true_iff.mp hc
  have hl' := of_decide_eq_true hl
  have hx := registerRealizes (by decide) (by decide) hr hv u.idx
  unfold Realizes evaluateRegister at hx
  rw [hl'] at hx
  rw [partialValue,dot,← he,weighted hs hok,charge]
  rw [hl'] at hd ⊢
  exact directedContraction hn hx (hp u hu) hd

end
end Physical186.SourceCertificate.Symbols
end

section
/-! A fixed lexicographic numbering for the 53 merged angular signatures. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset
namespace Physical186.SourceCertificate.Symbols

def keys : List (List ℕ) :=
  [[],[2],[2,2],[2,2,2],[2,2,2,2],[2,2,2,2,2],[2,2,2,2,2,2],[2,2,2,2,3],[2,2,2,2,4],
    [2,2,2,3],[2,2,2,3,3],[2,2,2,4],[2,2,2,5],[2,2,2,6],[2,2,3],[2,2,3,3],[2,2,3,4],
    [2,2,4],[2,2,4,4],[2,2,5],[2,2,6],[2,3],[2,3,3],[2,3,3,3],[2,3,3,4],[2,3,4],
    [2,3,5],[2,3,6],[2,4],[2,4,4],[2,4,5],[2,4,6],[2,5],[2,6],[3],[3,3],[3,3,3],
    [3,3,3,3],[3,3,4],[3,3,5],[3,3,6],[3,4],[3,5],[3,6],[4],[4,4],[4,5],[4,6],
    [5],[5,5],[5,6],[6],[6,6]]

def key (i : ℕ) := keys.getD i []
def sig (i : ℕ) : Multiset ℕ := key i

def keyTest : Bool :=
  let ids := List.range 53
  ids.all (fun i => decide (AngularLists.sorted (sig i) = key i ∧
    (sig i).card ≤ 6 ∧ sig i ∈ trialMergedSignatures)) &&
  ids.all (fun i => ids.all fun j => decide (i = j ∨ key i ≠ key j)) &&
  decide (∀ x : Basis × Basis, Physical186.merge x ∈ (ids.map sig))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem keys_ok : keyTest = true := by decide +kernel

theorem key_props :
    (∀ i < 53, AngularLists.sorted (sig i) = key i ∧ (sig i).card ≤ 6 ∧
      sig i ∈ trialMergedSignatures) ∧
    (∀ i < 53, ∀ j < 53, i = j ∨ key i ≠ key j) ∧
    ∀ x : Basis × Basis, Physical186.merge x ∈ ((List.range 53).map sig) := by
  simpa only [keyTest,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    and_assoc] using keys_ok

theorem sig_sum (F : Multiset ℕ → ℝ) :
    (∑ i ∈ range 53, F (sig i)) = ∑ σ ∈ trialMergedSignatures, F σ := by
  apply sum_bij (fun i _ => sig i)
  · exact fun i hi => (key_props.1 i (mem_range.mp hi)).2.2
  · intro i hi j hj h
    have he := congrArg AngularLists.sorted h
    rw [(key_props.1 i (mem_range.mp hi)).1,(key_props.1 j (mem_range.mp hj)).1] at he
    exact (key_props.2.1 i (mem_range.mp hi) j (mem_range.mp hj)).resolve_right (not_not.mpr he)
  · intro σ hσ
    obtain ⟨x,_,rfl⟩ := mem_image.mp hσ
    obtain ⟨i,hi,he⟩ := List.mem_map.mp (key_props.2.2 x)
    exact ⟨i,mem_range.mpr (List.mem_range.mp hi),he⟩
  · intro _ _; rfl

def labels (chs : List ℕ) : List ℕ :=
  (List.range 53).flatMap (fun i => chs.map (fun k => 4*i+k))

def jetTarget (d y : ℕ) := signature d (y % 4) (key (y/4))
def palmTarget (d y : ℕ) := PalmSymbols.code d (y % 2) ((y % 4)/2) (key (y/4))

set_option maxRecDepth 8192 in
theorem sum_labels {chs : List ℕ} (h : ∀ k ∈ chs, k < 4) (F : ℕ → ℝ) :
    (∑ y ∈ (labels chs).toFinset, F y) =
      ∑ i ∈ range 53, ∑ k ∈ chs.toFinset, F (4*i+k) := by
  rw [← sum_product']
  symm
  apply sum_bij (fun p _ => 4*p.1+p.2)
  · rintro ⟨i,k⟩ hp
    obtain ⟨hi,hk⟩ := mem_product.mp hp
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (mem_range.mp hi),
      List.mem_map.mpr ⟨k,List.mem_toFinset.mp hk,rfl⟩⟩)
  · rintro ⟨i,k⟩ hp ⟨j,l⟩ hq he
    have hk := h k (List.mem_toFinset.mp (mem_product.mp hp).2)
    have hl := h l (List.mem_toFinset.mp (mem_product.mp hq).2)
    dsimp only at he
    exact Prod.ext (show i=j by omega) (show k=l by omega)
  · intro y hy
    obtain ⟨i,hi,hk⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hy)
    obtain ⟨k,hk2,rfl⟩ := List.mem_map.mp hk
    exact ⟨(i,k),mem_product.mpr ⟨mem_range.mpr (List.mem_range.mp hi),
      List.mem_toFinset.mpr hk2⟩,rfl⟩
  · intro _ _; rfl

end Physical186.SourceCertificate.Symbols
end

section
/-! Relative register numbers can be read in short pages. Every operation
commutes with flattening to the original circuit semantics. -/

namespace Physical186.SourceCertificate.Pages

variable {α : Type*}
abbrev File (α : Type*) := List (List α)

def push (x : α) : File α → File α
  | [] => [[x]]
  | a::s => if a.length<48 then (x::a)::s else [x]::a::s

def load (initial : α) : File α → ℕ → α
  | [], _ => initial
  | a::s, i => if i < a.length then a.getD i initial else load initial s (i-a.length)

theorem flatten_push (s : File α) (x : α) :
    (push x s).flatten = x :: s.flatten := by
  cases s with
  | nil => rfl
  | cons a s => rw [push]; split <;> rfl

theorem load_eq (d : α) (s : File α) (i : ℕ) :
    load d s i = s.flatten.getD i d := by
  induction s generalizing i with
  | nil => rfl
  | cons a s ih =>
    rw [load,List.flatten_cons]
    split_ifs with h
    · exact (List.getD_append _ _ _ _ h).symm
    · rw [ih,List.getD_append_right _ _ _ _ (le_of_not_gt h)]

open Symbols
def atSlot := load Slot.empty

def next (a : List RankAtom) (s : File Slot) : Gate → Slot
  | .input i => input a i
  | .add n i j => plus n (atSlot s i) (atSlot s j)
  | .mul n i j => times n (atSlot s i) (atSlot s j)
  | .scale c i => scal c (atSlot s i)
  | .shift l i => move l (atSlot s i)

def ok (s : File Slot) : Gate → Bool
  | .input _ => true
  | .add n i j =>
    let x := atSlot s i
    let y := atSlot s j
    decide (n ≤ x.length ∧ n ≤ y.length ∧ x.offset=y.offset)
  | .mul n i j =>
    decide (n ≤ (atSlot s i).length ∧ n ≤ (atSlot s j).length)
  | .scale _ _ => true
  | .shift l i => decide (l ≤ (atSlot s i).offset)

def play (a : List RankAtom) : List Gate → File Slot → Bool → Bool × File Slot
  | [], s, good => (good,s)
  | g::gs, s, good => play a gs (push (next a s g) s) (good && ok s g)

theorem next_eq (a : List RankAtom) (s : File Slot) (g : Gate) :
    next a s g = step a s.flatten g := by
  cases g <;> simp only [next,step,atSlot,load_eq,pick]

theorem ok_eq (s : File Slot) (g : Gate) : ok s g = Symbols.fits s.flatten g := by
  cases g <;> simp only [ok,Symbols.fits,atSlot,load_eq,pick] <;> congr 1

theorem play_eq (a : List RankAtom) (gs : List Gate) (s : File Slot) (good : Bool) :
    ((play a gs s good).1,(play a gs s good).2.flatten) = run a gs s.flatten good := by
  induction gs generalizing good s with
  | nil => rfl
  | cons g gs ih => rw [play,ih,run,flatten_push,next_eq,ok_eq]

def streamSlot (a : List RankAtom) : Bool × File Slot → Gate → Bool × File Slot
  | (good,s),g => (good && ok s g,push (next a s g) s)

theorem streamSlot_eq (a : List RankAtom) (gs : List Gate) (s : File Slot) (good : Bool) :
    gs.foldl (streamSlot a) (good,s) = play a gs s good := by
  induction gs generalizing good s with
  | nil => rfl
  | cons g gs ih => rw [List.foldl_cons,streamSlot,ih,play]

def record (b : Block) := foldCode (streamSlot b.atoms) b.code (true,[])

def get (b : Block) (u : Use) := atSlot (record b).2 u.idx

def check (b : Block) (stop : ℕ) : Bool :=
  (record b).1 && b.outs.all fun u =>
    let x := get b u
    decide (x.offset+x.length=stop ∧ 0<x.length)

def entries (b : Block) : List Entry :=
  b.outs.flatMap fun u => u.labels.map fun k => (k,(get b u).support)

theorem record_eq (b : Block) : ((record b).1,(record b).2.flatten) = b.record := by
  rw [record,foldCode_eq,streamSlot_eq]
  exact play_eq b.atoms b.gates [] true

theorem get_eq (b : Block) (u : Use) : get b u = b.slot u := by
  rw [get,atSlot,load_eq,Block.slot,← record_eq,pick]

theorem entries_eq (b : Block) : entries b = b.entries := by
  simp only [entries,Block.entries,get_eq]

theorem check_eq (b : Block) (stop : ℕ) : check b stop = b.fits stop := by
  have he : (record b).1 = b.record.1 := congrArg Prod.fst (record_eq b)
  simp only [check,Block.fits,he,get_eq]

def agree (stop : ℕ) (labels : List ℕ) (target : ℕ → Poly) (bs : List Block) : Bool :=
  bs.all (fun b => check b stop) && complete labels target (bs.flatMap entries)

theorem agree_eq (stop : ℕ) (labels : List ℕ) (target : ℕ → Poly) (bs : List Block) :
    agree stop labels target bs = validRow stop labels target bs := by
  rw [agree,validRow,show entries=Block.entries from funext entries_eq]
  simp only [check_eq]

end Physical186.SourceCertificate.Pages
end

section
namespace Physical186.PackedNat
open Finset

/-- Concatenate equal digit strings by binary doubling. -/
def tileAux (w a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, n =>
    let h := n/2
    let t := tileAux w a d h
    let v := append w h t t
    if n % 2 = 0 then v else append w (h+h) v a

theorem tileAux_pack (w a d n : ℕ) (hn : n < 2^d) :
    tileAux w a d n = pack (2^w) n (fun _ => a) := by
  induction d generalizing n with
  | zero =>
    have : n = 0 := by rw [pow_zero] at hn; omega
    simp [this,tileAux,pack]
  | succ d ih =>
    rw [pow_succ] at hn
    have hh : n/2 < 2^d := by omega
    rw [tileAux]
    rw [ih _ hh,append_pack w (n/2) (n/2) (fun _ => a)]
    split
    · congr 1
      omega
    · have ha : pack (2^w) 1 (fun _ => a) = a := by simp [pack]
      have hx := append_pack w (n/2+n/2) 1 (fun _ => a)
      rw [ha] at hx
      rw [hx,show n/2+n/2+1 = n by omega]

def tile (w a n : ℕ) := tileAux w a (n.log2+1) n

theorem tile_eq_pack (w a n : ℕ) :
    tile w a n = pack (2^w) n (fun _ => a) := tileAux_pack w a _ _ Nat.lt_log2_self

theorem tile_mask {w p n : ℕ} (hw : 0<w) :
    tile w ((1 <<< w)-(1 <<< p)) n = highMask w p n := by
  rw [tile_eq_pack,highMask_eq_pack hw]
  simp only [Nat.shiftLeft_eq,one_mul]

end Physical186.PackedNat
end

section
namespace Physical186.SourceCertificate.Trimmed
open PackedNat

def maskAt (w p : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if 0<w then tile w ((1 <<< w)-(1 <<< p)) (j+1) else highMask w p (j+1)

theorem maskAt_eq (w p n : ℕ) : maskAt w p n = highMask w p n := by
  cases n with
  | zero => simp [highMask,maskAt]
  | succ n =>
    rw [maskAt]
    split
    · exact tile_mask (by assumption)
    · rfl

def band (w n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k+1 => (((1:ℕ) <<< (w*(k+1)))-1)

theorem band_eq (w n : ℕ) : band w n = (((1:ℕ) <<< (w*n))-1) := by
  cases n with
  | zero => simp [band]
  | succ n => rfl

def cut (w n x : ℕ) : ℕ :=
  if x >>> (w*n) = 0 then x else x &&& band w n

theorem cut_eq (w n x : ℕ) : cut w n x = lowField w n x := by
  unfold cut lowField
  rw [band_eq]
  split
  · rename_i h
    rw [Nat.shiftRight_eq_div_pow] at h
    rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.mod_eq_of_lt ((Nat.div_eq_zero_iff).mp h |>.resolve_left (Nat.two_pow_pos _).ne')).symm
  · rfl

def clip (n : ℕ) (x : Row) : Row :=
  ⟨cut lanes n x.packed,x.massBound,x.loss⟩

def product (n : ℕ) (x y : Row) : Row :=
  ⟨floorPacked precision (cut lanes n x.packed * cut lanes n y.packed)
      (maskAt lanes precision n), (x.massBound*y.massBound)/2^precision,
   DickmanNat.up (x.loss*(y.massBound+y.loss)+x.massBound*y.loss) (2^precision) + n⟩

theorem clip_eq (n : ℕ) (x : Row) : clip n x = clipped lanes n x := by
  simp only [clip,clipped,cut_eq]

theorem product_eq (n : ℕ) (x y : Row) :
    product n x y = rounded lanes precision n x y := by
  simp only [product,rounded,roundedMul,maskAt_eq,cut_eq]

end Physical186.SourceCertificate.Trimmed
end

section
/-! Read offsets and lengths without expanding the angular polynomial. -/

namespace Physical186.SourceCertificate.Pages
open Symbols

def shape (s : Slot) : ℕ × ℕ := (s.offset,s.length)

def shapeLoad := load (0,0)

private def mapFile (s : File Slot) : File (ℕ × ℕ) :=
  s.map (List.map shape)

private theorem shape_push (x : Slot) (s : File Slot) :
    mapFile (push x s) = push (shape x) (mapFile s) := by
  cases s with
  | nil => rfl
  | cons a s =>
    simp only [push,mapFile,List.map_cons,List.length_map]
    split <;> rfl

private theorem shape_load (s : File Slot) (i : ℕ) :
    shapeLoad (mapFile s) i = shape (atSlot s i) := by
  induction s generalizing i with
  | nil => rfl
  | cons a s ih =>
    simp only [mapFile,List.map_cons,shapeLoad,atSlot,load,List.length_map]
    split_ifs with h
    · simp only [List.getD_eq_getElem?_getD,List.getElem?_map,shape]
      cases a[i]? <;> rfl
    · exact ih _

def nextShape (atoms : List RankAtom) (s : File (ℕ × ℕ)) : Gate → ℕ × ℕ
  | .input i => shape (input atoms i)
  | .add n i _ => ((shapeLoad s i).1,n)
  | .mul n i j => ((shapeLoad s i).1+(shapeLoad s j).1,n)
  | .scale _ i => shapeLoad s i
  | .shift n i => ((shapeLoad s i).1-n,n+(shapeLoad s i).2)

private theorem nextShape_spec (atoms : List RankAtom) (s : File Slot) (g : Gate) :
    nextShape atoms (mapFile s) g = shape (next atoms s g) := by
  cases g <;> simp only [nextShape,next,shape_load,shape,plus,times,scal,move]

def runShape (atoms : List RankAtom) : List Gate → File (ℕ × ℕ) → File (ℕ × ℕ)
  | [], s => s
  | g::gs, s => runShape atoms gs (push (nextShape atoms s g) s)

private theorem runShape_spec (atoms : List RankAtom) (gs : List Gate) (s : File Slot) (good : Bool) :
    mapFile (play atoms gs s good).2 = runShape atoms gs (mapFile s) := by
  induction gs generalizing s good with
  | nil => rfl
  | cons g gs ih =>
    rw [play,runShape,ih,shape_push,nextShape_spec]

def dimensions (b : Block) := runShape b.atoms b.gates []

theorem dimensions_spec (b : Block) (u : Use) :
    shapeLoad (dimensions b) u.idx = shape (b.slot u) := by
  change shapeLoad (runShape b.atoms b.gates (mapFile [])) u.idx = shape (b.slot u)
  rw [← runShape_spec b.atoms b.gates [] true,shape_load,← get_eq,get,record,foldCode_eq,streamSlot_eq]
  rfl

end Physical186.SourceCertificate.Pages
end

section
/-! The paged variant of the packed numerical circuit uses exactly the
same register values and checks as the list implementation. -/

namespace Physical186.SourceCertificate.Pages
open Symbols

def reg := load Stored.empty

def num (atom : ℕ → Stored) (s : File Stored) : Gate → Stored
  | .input i => atom i
  | .add n i j => ⟨n,added (Trimmed.clip n (reg s i).row) (Trimmed.clip n (reg s j).row)⟩
  | .mul n i j =>
    let (a,z) := narrowMul lanes n (reg s i).row (reg s j).row
    ⟨n,Trimmed.product n a z⟩
  | .scale c i => ⟨(reg s i).length,multiplied c (reg s i).row⟩
  | .shift l i => ⟨l+(reg s i).length,shifted lanes l (reg s i).row⟩

def safe (s : File Stored) : Gate → Bool
  | .input _ => true
  | .add n i j =>
    let a := reg s i
    let z := reg s j
    decide (n ≤ a.length ∧ n ≤ z.length ∧ a.row.massBound+z.row.massBound < 2^lanes)
  | .mul n i j =>
    let a := reg s i
    let z := reg s j
    let (u,v) := narrowMul lanes n a.row z.row
    decide (n ≤ a.length ∧ n ≤ z.length ∧ u.massBound*v.massBound < 2^lanes)
  | .scale c i => decide (c*(reg s i).row.massBound < 2^lanes)
  | .shift _ _ => true

def compute (atom : ℕ → Stored) : List Gate → File Stored → Bool → Bool × File Stored
  | [], s, good => (good,s)
  | g::gs, s, good => compute atom gs (push (num atom s g) s) (good && safe s g)

theorem num_eq (atom : ℕ → Stored) (s : File Stored) (g : Gate) :
    num atom s g = g.number lanes precision atom s.flatten := by
  cases g <;> simp only [num,Gate.number,reg,load_eq,register,Trimmed.clip_eq,Trimmed.product_eq]

theorem safe_eq (s : File Stored) (g : Gate) : safe s g = g.check lanes s.flatten := by
  cases g <;> simp only [safe,Gate.check,reg,load_eq,register] <;> congr 1

theorem compute_eq (atom : ℕ → Stored) (gs : List Gate) (s : File Stored) (good : Bool) :
    ((compute atom gs s good).1,(compute atom gs s good).2.flatten) =
      execute lanes precision atom gs s.flatten good := by
  induction gs generalizing s good with
  | nil => rfl
  | cons g gs ih => rw [compute,ih,execute,flatten_push,num_eq,safe_eq]

abbrev State := File (ℕ × ℕ) × Bool × File Stored

def advance (a : List RankAtom) (atom : ℕ → Stored) : State → Gate → State
  | (d,good,s),g =>
    (push (nextShape a d g) d,good && safe s g,push (num atom s g) s)

theorem advance_eq (a : List RankAtom) (atom : ℕ → Stored) (gs : List Gate)
    (d : File (ℕ × ℕ)) (s : File Stored) (good : Bool) :
    gs.foldl (advance a atom) (d,good,s) =
      (runShape a gs d,compute atom gs s good) := by
  induction gs generalizing d s good with
  | nil => rfl
  | cons g gs ih => rw [List.foldl_cons,advance,ih,runShape,compute]

def streaming (a : List RankAtom) (atom : ℕ → Stored) (cs : List Chunk) :=
  foldCode (advance a atom) cs ([],true,[])

theorem streaming_eq (a : List RankAtom) (atom : ℕ → Stored) (cs : List Chunk) :
    streaming a atom cs =
      (runShape a (cs.flatMap unpack) [],compute atom (cs.flatMap unpack) [] true) := by
  rw [streaming,foldCode_eq,advance_eq]

def readStream (b : Block) (atom : ℕ → Stored) :=
  streaming b.atoms atom b.code

theorem readStream_eq (b : Block) (atom : ℕ → Stored) :
    readStream b atom = (dimensions b,compute atom b.gates [] true) :=
  streaming_eq b.atoms atom b.code

def cost (b : Block) (pack : Pack) (u : Use) :=
  let x := get b u
  pack u.labels x.offset x.length

def fitsWeight (b : Block) (pack : Pack) (s : File Stored) (u : Use) : Bool :=
  let r := reg s u.idx
  let z := cost b pack u
  decide (r.length=(get b u).length) && dotChecked lanes r.length r.row z

def charge (b : Block) (pack : Pack) (s : File Stored) (u : Use) : ℤ :=
  let r := reg s u.idx
  directedNumerator lanes r.length r.row (cost b pack u)

def checked (b : Block) (atom : ℕ → Stored) (pack : Pack) (z : ℤ) : Bool :=
  let (good,s) := compute atom b.gates [] true
  good && (b.outs.all (fitsWeight b pack s)) && decide ((b.outs.map (charge b pack s)).sum≤z)

theorem checked_eq (b : Block) (atom : ℕ → Stored) (pack : Pack) (z : ℤ) :
    checked b atom pack z = b.check atom pack z := by
  have h₁ (s : File Stored) : fitsWeight b pack s = b.checkUse pack s.flatten := by
    funext u
    simp only [fitsWeight,Block.checkUse,reg,cost,Block.price,get_eq,load_eq,register]
    congr 1
  have h₂ (s : File Stored) : charge b pack s = b.charge pack s.flatten := by
    funext u
    simp only [charge,Block.charge,reg,cost,Block.price,get_eq,load_eq,register]
  have he := compute_eq atom b.gates [] true
  rw [List.flatten_nil] at he
  simp only [checked,Block.check,←he,h₁,h₂]

def indexed {α : Type*} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | j+1 => f (j+1)

theorem indexed_eq {α : Type*} (f : ℕ → α) (x : ℕ) : indexed f x = f x := by
  cases x <;> rfl

def sameWindow (pack : Pack) : Pack := fun ys first len =>
   indexed (fun a => indexed (fun b => pack ys a b) len) first

theorem sameWindow_eq (pack : Pack) : sameWindow pack = pack := by
  funext ys first len
  simp only [sameWindow,indexed_eq]

def sumCharges (pack : Pack) (dims : File (ℕ × ℕ)) (regs : File Stored) : List Use → Bool × ℤ
  | [] => (true,0)
  | u::us =>
    let (l,n) := shapeLoad dims u.idx
    let row := reg regs u.idx
    let w := sameWindow pack u.labels l n
    let (good,z) := sumCharges pack dims regs us
    let ok := decide (w.positiveMass < 2^lanes ∧ w.negativeMass < 2^lanes) &&
      (decide (row.length=n) && dotChecked lanes row.length row.row w)
    (ok && good,directedNumerator lanes row.length row.row w+z)

private theorem checkExchange (a b c d : Bool) (x : ℤ) :
    ((a && b) && (c && d),x) = ((a && c) && (b && d),x) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem sumCharges_spec (b : Block) (pack : Pack) (regs : File Stored) (us : List Use) :
    sumCharges pack (dimensions b) regs us =
      ((us.all fun u => decide ((cost b pack u).positiveMass<2^lanes ∧
          (cost b pack u).negativeMass<2^lanes)) && us.all (fitsWeight b pack regs),
        (us.map (charge b pack regs)).sum) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [sumCharges,sameWindow_eq,dimensions_spec,shape,ih,List.all_cons,List.map_cons,List.sum_cons,
      cost,fitsWeight,charge,get_eq]
    exact checkExchange _ _ _ _ _

def combinedCheck (b : Block) (atom : ℕ → Stored) (pack : Pack) (z : ℤ) : Bool :=
  let (dims,good,regs) := readStream b atom
  let (rwOK,mass) := sumCharges pack dims regs b.outs
  good && rwOK && decide (mass≤z)

end Physical186.SourceCertificate.Pages
end
