import Conjectures.Cuts.Refute016230c29297ba26ae38ce65.PrimeGap186.SourcePackedCore
import Conjectures.OptimizationConstants.SidonAutoconvolutionLower.PrimeGap186.StepIntervals

section
section



open PrimeGap186 Finset

namespace Physical186.SourceCertificate
open PackedNat FaceMatrix

def compactFace (s : Fin 3) (u : Basis) : FaceEncoding :=
  ⟨inflate (rawStrip s) u, lowerRad s u, upperRad s u⟩

def revRadius (first len x : ℕ) :=
  revResize 832 200 (len.log2+1) len (extract 832 first len x)

def compactWindow (s : Fin 3) (u : Basis) (first len : ℕ) : FaceEncoding :=
  ⟨widen 192 200 (len.log2+1) len (revCenter s u first len),
    revRadius first len (lowerRad s u), revRadius first len (upperRad s u)⟩

def compactEnd (s : Fin 3) (u : Basis) (first len : ℕ) : ℕ × ℕ :=
  let a := compactWindow s u first len
  let m := DickmanNat.rep 200 len
  let c := a.center + m*faceBias
  (c-a.below,c+m+a.above)

def endAt (c : FaceEncoding) (first len i : ℕ) : ℕ × ℕ :=
  let j := first+(len-1-i)
  let k := get 832 c.center j + faceBias
  (k-get 832 c.below j,k+1+get 832 c.above j)

def endVec (w len : ℕ) (f : ℕ → ℕ × ℕ) :=
  (pack (2^w) len (fun i => (f i).1),pack (2^w) len (fun i => (f i).2))

def goodEnd (x : ℕ) : Prop :=
  x < 2^98 ∧ x-liftedCenter < 2^97 ∧ liftedCenter-x < 2^97

def goodEnds (len : ℕ) (f : ℕ → ℕ × ℕ) : Prop :=
  ∀ i < len, goodEnd (f i).1 ∧ goodEnd (f i).2

theorem compactFits (s : Fin 3) (u : Basis) {first len : ℕ} (h : first+len ≤ N) :
    fitsFace (compactFace s u) first len := by
  intro i hi
  exact ⟨FaceMatrix.width (rawStrip_valid s u) (by omega),lowerRad_lt s u (by omega),upperRad_lt s u (by omega)⟩

theorem endAt_good {c : FaceEncoding} {first len : ℕ} (h : fitsFace c first len) :
    goodEnds len (endAt c first len) := by
  intro i hi
  have hh : len-1-i < len := by omega
  obtain ⟨h₁,h₂,h₃⟩ := h _ hh
  simp only [FiberTable.lane] at h₁ h₂ h₃
  simp only [endAt,goodEnd,faceBias,liftedCenter,FaceMatrix.center]
  omega

theorem compactEnd_eq (s : Fin 3) (u : Basis) {first len : ℕ} (h : first+len ≤ N) :
    compactEnd s u first len = endVec 200 len (endAt (compactFace s u) first len) := by
  have hn := h.trans (show N ≤ 2^17 by decide)
  have hk : len ≤ 2^(len.log2+1) := Nat.lt_log2_self.le
  have radius (x : ℕ) (hx : ∀ j < N, get 832 x j < 2^48) :
      revRadius first len x = pack (2^200) len (fun i => get 832 x (first+(len-1-i))) := by
    have he (i : ℕ) (hi : i < len) : get 832 (extract 832 first len x) i < 2^200 := by
      rw [extract_get hi]
      exact (hx _ (by omega)).trans_le (by decide)
    rw [revRadius,revResize_eq (by decide) hk he,mirror,pack,pack]
    refine sum_congr rfl fun i hi => ?_
    rw [extract_get (by have := mem_range.mp hi; omega)]
  have h₀ : widen 192 200 (len.log2+1) len (revCenter s u first len) =
      pack (2^200) len (fun i => get 832 (inflate (rawStrip s) u) (first+(len-1-i))) := by
    rw [widen_eq (by decide) (by decide) hk,pack,pack]
    exact sum_congr rfl fun i hi => by rw [revCenter_get _ _ h (mem_range.mp hi)]
  have hrep (v : ℕ) : DickmanNat.rep 200 len*v = pack (2^200) len (fun _ => v) := by
    rw [DickmanNat.rep_eq_pack (by decide),DickmanNat.pack_eq_packedNat]
  simp only [compactEnd,compactWindow,endVec,endAt,compactFace]
  rw [h₀,hrep faceBias,radius _ (fun _ hj => lowerRad_lt s u hj),
    radius _ (fun _ hj => upperRad_lt s u hj),
    show DickmanNat.rep 200 len = pack (2^200) len (fun _ => 1) by simpa using hrep 1]
  apply Prod.ext
  · dsimp only
    apply Nat.sub_eq_of_eq_add
    simp only [pack,← sum_add_distrib,← add_mul]
    refine sum_congr rfl fun i hi => ?_
    have ht := mem_range.mp hi
    have hu : get 832 (lowerRad s u) (first+(len-1-i)) < 2^48 := lowerRad_lt s u (by omega)
    rw [Nat.sub_add_cancel (by unfold faceBias; omega)]
  · simp only [pack,← sum_add_distrib,← add_mul]

def ordinaryEnd (c : FaceEncoding) (first len : ℕ) : ℕ × ℕ :=
  let a := faceEndpoints 832 first len c
  (reverseWidth 832 lanes len a.1,reverseWidth 832 lanes len a.2)

set_option maxRecDepth 8192 in
theorem ordinaryEnd_eq {c : FaceEncoding} {first len : ℕ} (hn : len ≤ 2^17)
    (h : fitsFace c first len) :
    ordinaryEnd c first len = endVec lanes len (endAt c first len) := by
  have hl (k : ℕ) (hk : k < len) : get 832 c.below (first+k) ≤ get 832 c.center (first+k)+faceBias := by
    have h₁ : get 832 c.below (first+k)<2^48 := (h k hk).2.1
    unfold faceBias
    omega
  have hr (k : ℕ) (hk : k < len) : get 832 c.center (first+k)+faceBias+1+get 832 c.above (first+k)<2^98 := by
    have h₁ : get 832 c.center (first+k)<2^96 := (h k hk).1
    have h₂ : get 832 c.above (first+k)<2^48 := (h k hk).2.2
    unfold faceBias
    omega
  have he (k : ℕ) (hk : k < len) :=
    faceEndpoints_get (by decide : 0<832) c hl (fun k hk => (hr k hk).trans_le (by decide)) hk
  have hb (k : ℕ) (hk : k < len) : get 832 (faceEndpoints 832 first len c).1 k < 2^lanes := by
    rw [(he k hk).1]
    have hh := hr k hk
    exact lt_of_lt_of_le (by omega : _ < 2^98) (by decide)
  have ht (k : ℕ) (hk : k < len) : get 832 (faceEndpoints 832 first len c).2 k < 2^lanes := by
    rw [(he k hk).2]
    exact (hr k hk).trans_le (by decide)
  simp only [ordinaryEnd,reverseWidth,endVec,endAt]
  rw [revResize_eq (by decide) hn hb,revResize_eq (by decide) hn ht,mirror,mirror]
  apply Prod.ext <;> dsimp only [pack] <;> refine sum_congr rfl fun i hi => ?_
  · rw [(he _ (by have := mem_range.mp hi;omega)).1]
  · rw [(he _ (by have := mem_range.mp hi;omega)).2]

end Physical186.SourceCertificate

end

section


namespace Physical186.SourceCertificate
open PackedNat Finset

set_option maxRecDepth 8192 in
def endSigns (w n : ℕ) (x y : ℕ × ℕ) :=
  rawFaceSigns w n x.1 x.2 y.1 y.2

set_option maxRecDepth 8192 in
def signDigits (a b : ℕ × ℕ) : ℕ × ℕ :=
  (max ((a.2-liftedCenter)*(b.2-liftedCenter)) ((liftedCenter-a.1)*(liftedCenter-b.1)),
   (a.1-liftedCenter)*(liftedCenter-b.2) + (liftedCenter-a.2)*(b.1-liftedCenter))

set_option maxRecDepth 8192 in
theorem signDigits_bound {a b : ℕ × ℕ} (ha : goodEnd a.1 ∧ goodEnd a.2)
    (hb : goodEnd b.1 ∧ goodEnd b.2) :
    (signDigits a b).1 < 2^200 ∧ (signDigits a b).2 < 2^200 := by
  have hm {x y : ℕ} (hx : x < 2^97) (hy : y < 2^97) : x*y < 2^194 :=
    (Nat.mul_lt_mul_of_lt_of_lt hx hy).trans_le (by decide)
  exact ⟨(max_lt (hm ha.2.2.1 hb.2.2.1) (hm ha.1.2.2 hb.1.2.2)).trans_le (by decide),
    (Nat.add_lt_add (hm ha.1.2.1 hb.2.2.2) (hm ha.2.2.2 hb.1.2.1)).trans_le (by decide)⟩

set_option maxRecDepth 8192 in
theorem endSigns_eq {w n : ℕ} (hw : 200 ≤ w) {f g : ℕ → ℕ × ℕ}
    (hf : goodEnds n f) (hg : goodEnds n g) :
    endSigns w n (endVec w n f) (endVec w n g) =
      endVec w n (fun i => signDigits (f i) (g i)) := by
  have spec (t : ℕ → ℕ) (ht : ∀ i < n, goodEnd (t i)) :
      pack (2^w) n t < (2^w)^n ∧
        (∀ i<n, get w (pack (2^w) n t) i < 2^(w-1) ∧
          (get w (pack (2^w) n t) i-liftedCenter < 2^97 ∧
            liftedCenter-get w (pack (2^w) n t) i < 2^97)) ∧
        (∀ i<n, get w (pack (2^w) n t) i = t i) := by
    have H (i : ℕ) (hi : i < n) : t i < 2^w :=
      (ht i hi).1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨pack_lt _ H,?_,fun i hi => get_pack hi _ H⟩
    intro i hi
    rw [get_pack hi _ H]
    exact ⟨(ht i hi).1.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),(ht i hi).2⟩
  obtain ⟨a,ha,ea⟩ := spec (fun i => (f i).1) (fun i hi => (hf i hi).1)
  obtain ⟨b,hb,eb⟩ := spec (fun i => (f i).2) (fun i hi => (hf i hi).2)
  obtain ⟨c,hc,ec⟩ := spec (fun i => (g i).1) (fun i hi => (hg i hi).1)
  obtain ⟨d,hd,ed⟩ := spec (fun i => (g i).2) (fun i hi => (hg i hi).2)
  simp only [endSigns,endVec]
  rw [rawFaceSigns_pack hw a b c d ha hb hc hd]
  apply Prod.ext <;> dsimp only [signDigits] <;> rw [pack] <;> (conv_rhs => rw [pack]) <;> refine sum_congr rfl fun i hi => ?_
  · have h := mem_range.mp hi
    rw [ea i h,eb i h,ec i h,ed i h]
  · have h := mem_range.mp hi
    rw [ea i h,eb i h,ec i h,ed i h]

set_option maxRecDepth 8192 in
def shortSigns (n : ℕ) (x y : ℕ × ℕ) :=
  let (pA,mA) := clipPair 200 n x.1
  let (pB,mB) := clipPair 200 n x.2
  let (pC,mC) := clipPair 200 n y.1
  let (pD,mD) := clipPair 200 n y.2
  let p := fastHadamard 200 n 97 pB pD
  let q := fastHadamard 200 n 97 mA mC
  let u := fastHadamard 200 n 97 pA mD
  let v := fastHadamard 200 n 97 mB pC
  (p + clipDiff 199 n q p,u+v)

set_option maxRecDepth 8192 in
theorem shortSigns_eq (n : ℕ) (x y : ℕ × ℕ) :
    shortSigns n x y = endSigns 200 n x y := by
  simp only [shortSigns,endSigns,rawFaceSigns,fastHadamard,PackedNat.hadamard,
    directProduct_eq (by decide : 97 ≤ 200) (le_refl 97), show 200-1=199 by decide]

set_option maxRecDepth 8192 in
theorem widenSigns {n : ℕ} (hn : n ≤ 2^(n.log2+1)) {f g : ℕ → ℕ × ℕ}
    (hf : goodEnds n f) (hg : goodEnds n g) :
    let z := shortSigns n (endVec 200 n f) (endVec 200 n g)
    (widen 200 lanes (n.log2+1) n z.1,widen 200 lanes (n.log2+1) n z.2) =
      endSigns lanes n (endVec lanes n f) (endVec lanes n g) := by
  dsimp only
  rw [shortSigns_eq,endSigns_eq le_rfl hf hg,endSigns_eq (by decide : 200 ≤ lanes) hf hg]
  have H (t : ℕ → ℕ) (ht : ∀ i < n, t i < 2^200) :
      widen 200 lanes (n.log2+1) n (pack (2^200) n t) = pack (2^lanes) n t := by
    rw [widen_eq (by decide) (by decide) hn,pack]
    conv_rhs => rw [pack]
    refine sum_congr rfl fun i hi => ?_
    rw [get_pack (mem_range.mp hi) _ ht]
  exact Prod.ext (H _ fun i hi => (signDigits_bound (hf i hi) (hg i hi)).1)
    (H _ fun i hi => (signDigits_bound (hf i hi) (hg i hi)).2)

end Physical186.SourceCertificate

end

section


open PrimeGap186 Finset
namespace Physical186.SourceCertificate
open PackedNat FaceMatrix

set_option maxRecDepth 8192 in
def pairWeight (cap stride : ℕ) (z : ℕ × ℕ) : SignedWeight :=
  let p := stride*z.1
  let q := stride*z.2
  ⟨p,q,digitSum lanes p,digitSum lanes q,cap⟩

set_option maxRecDepth 8192 in
def memoBasis {α : Type*} (f : Basis → α) (i : Basis) :=
  if i = 0 then f 0 else if i = 1 then f 1 else if i = 2 then f 2 else
  if i = 3 then f 3 else if i = 4 then f 4 else if i = 5 then f 5 else
  if i = 6 then f 6 else if i = 7 then f 7 else if i = 8 then f 8 else
  if i = 9 then f 9 else f 10

set_option maxRecDepth 8192 in
theorem memoBasis_eq {α : Type*} (f : Basis → α) : memoBasis f = f := by
  funext i
  fin_cases i <;> simp [memoBasis]

set_option maxRecDepth 8192 in
def rawFaceWeight (first len cap stride : ℕ) (s : Fin 3) (u v : Basis) : SignedWeight :=
  let atU := memoBasis (fun i => compactEnd s i first len)
  let z := shortSigns len (atU u) (atU v)
  pairWeight cap stride (widen 200 lanes (len.log2+1) len z.1,widen 200 lanes (len.log2+1) len z.2)

set_option maxRecDepth 8192 in
theorem rawFaceWeight_eq (s : Fin 3) (u v : Basis) {first len cap stride : ℕ}
    (h : first+len ≤ N) :
    rawFaceWeight first len cap stride s u v =
      faceBitWeight first len cap stride (compactFace s u) (compactFace s v) := by
  have hn : len ≤ 2^17 := (Nat.le_add_left _ first).trans (h.trans (by decide))
  change _ = pairWeight cap stride (endSigns lanes len
    (ordinaryEnd (compactFace s u) first len) (ordinaryEnd (compactFace s v) first len))
  rw [ordinaryEnd_eq hn (compactFits s u h),ordinaryEnd_eq hn (compactFits s v h)]
  simp only [rawFaceWeight,memoBasis_eq]
  rw [compactEnd_eq s u h,compactEnd_eq s v h]
  apply congrArg (pairWeight cap stride)
  exact widenSigns Nat.lt_log2_self.le (endAt_good (compactFits s u h)) (endAt_good (compactFits s v h))

set_option maxRecDepth 8192 in
theorem rawFaceWeight_sound (s : Fin 3) (u v : Basis) {first len cap stride : ℕ}
    (h : first+len ≤ N) (hc : stride*2^194 ≤ cap) (ht : stride ≤ 2^22) :
    WeightSound lanes 108 len (fun i => (stride:ℝ)*
      ((prefixCoeff s (first+i.val) u/(trialMesh:ℝ))*(prefixCoeff s (first+i.val) v/(trialMesh:ℝ))))
      (rawFaceWeight first len cap stride s u v) := by
  have hn : len ≤ 2^17 := (Nat.le_add_left _ first).trans (h.trans (by decide))
  rw [rawFaceWeight_eq s u v h]
  apply faceBitWeight_sound hn hc ht (compactFits s u h) (compactFits s v h)
  · intro i
    have hi : first+i.val < N := by have := i.isLt;omega
    simpa [compactFace,entry] using
      radius_from_digits (rawStrip_valid s u) (lower_checked s u) (upper_checked s u) hi
  · intro i
    have hi : first+i.val < N := by have := i.isLt;omega
    simpa [compactFace,entry] using
      radius_from_digits (rawStrip_valid s v) (lower_checked s v) (upper_checked s v) hi

set_option maxRecDepth 8192 in
theorem rawFaceWeight_room (s : Fin 3) (u v : Basis) {first len cap stride : ℕ}
    (h : first+len ≤ N) (ht : stride ≤ 2^10) (i : ℕ) (hi : i < len) :
    get lanes (rawFaceWeight first len cap stride s u v).positiveReversed i < 2^208 ∧
    get lanes (rawFaceWeight first len cap stride s u v).negativeReversed i < 2^208 := by
  have hn : len ≤ 2^17 := (Nat.le_add_left _ first).trans (h.trans (by decide))
  rw [rawFaceWeight_eq s u v h]
  exact faceBitWeight_digit_room hn ht (compactFits s u h) (compactFits s v h) i hi

end Physical186.SourceCertificate

end
end


section
open Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

private theorem get_of_far {w n x i : ℕ} (hx : x < (2^w)^n) (hi : n ≤ i) : get w x i=0 := by
  have h : (2^w:ℕ)^n ≤ (2^w)^i := Nat.pow_le_pow_right (Nat.two_pow_pos _) hi
  rw [get_eq_div_mod,Nat.div_eq_of_lt (hx.trans_le h),Nat.zero_mod]

def padWeight (right w : ℕ) (a : SignedWeight) : SignedWeight :=
  {a with positiveReversed := a.positiveReversed <<< (w*right)
          negativeReversed := a.negativeReversed <<< (w*right)}

private theorem padded_mass {w left n right x : ℕ} (hx : x < (2^w)^n) :
    (∑ i ∈ range (left+n+right), get w (x <<< (w*right)) i) = ∑ i ∈ range n, get w x i := by
  rw [show left+n+right=right+(n+left) by omega,sum_range_add]
  have hzero : (∑ i ∈ range right, get w (x <<< (w*right)) i)=0 :=
    sum_eq_zero fun i hi => by rw [get_shifted,ite_eq_right (not_le.mpr (mem_range.mp hi))]
  rw [hzero,zero_add,sum_range_add]
  simp only [get_shifted,Nat.le_add_right,ite_true,Nat.add_sub_cancel_left]
  rw [show (∑ i ∈ range left, get w x (n+i))=0 from
    sum_eq_zero fun i _ => get_of_far hx (Nat.le_add_right n i),add_zero]

set_option maxRecDepth 8192 in
theorem padWeight_sound {w c left n right : ℕ} {a : SignedWeight}
    {W : Fin (left+n+right) → ℝ} {V : Fin n → ℝ}
    (ha : WeightSound w c n V a)
    (hin : ∀ i : Fin n, W ⟨left+i.val,by omega⟩ ≤ V i)
    (hout : ∀ i, i.val < left ∨ left+n ≤ i.val → W i ≤ 0) :
    WeightSound w c (left+n+right) W (padWeight right w a) := by
  have fits {x : ℕ} (hx : x < (2^w)^n) : x <<< (w*right) < (2^w)^(left+n+right) := by
    rw [Nat.shiftLeft_eq]
    have hh := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos (w*right))
    refine hh.trans_le ?_
    rw [pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
  refine ⟨fits ha.positiveFit,fits ha.negativeFit,?_,?_,?_,?_⟩
  · change (∑ i ∈ range (left+n+right), get w (a.positiveReversed <<< (w*right)) i) ≤ _
    rw [padded_mass ha.positiveFit]
    exact ha.positiveMass
  · change (∑ i ∈ range (left+n+right), get w (a.negativeReversed <<< (w*right)) i) ≤ _
    rw [padded_mass ha.negativeFit]
    exact ha.negativeMass
  · intro i
    have hi := i.isLt
    unfold weightAt padWeight
    dsimp only
    rw [get_shifted,get_shifted]
    by_cases u : i.val < left
    · have q : right ≤ left+n+right-1-i.val := by omega
      have r : n ≤ left+n+right-1-i.val-right := by omega
      rw [ite_eq_left q,ite_eq_left q,get_of_far ha.positiveFit r,get_of_far ha.negativeFit r]
      simpa using hout i (Or.inl u)
    · by_cases v : left+n ≤ i.val
      · have q : ¬right ≤ left+n+right-1-i.val := by omega
        rw [ite_eq_right q,ite_eq_right q]
        simpa using hout i (Or.inr v)
      · have q : right ≤ left+n+right-1-i.val := by omega
        have hq : left+n+right-1-i.val-right = n-1-(i.val-left) := by omega
        let j : Fin n := ⟨i.val-left,by omega⟩
        have he : (⟨left+j.val,by omega⟩ : Fin (left+n+right)) = i := Fin.ext (by dsimp [j];omega)
        rw [ite_eq_left q,ite_eq_left q,hq]
        have hrel := hin j
        rw [he] at hrel
        exact hrel.trans (ha.above j)
  · intro i
    by_cases u : i.val < left ∨ left+n ≤ i.val
    · exact (hout i u).trans (by change 0 ≤ (a.errorWeight:ℝ)/2^c; positivity)
    · have hi := i.isLt
      let j : Fin n := ⟨i.val-left,by omega⟩
      have hrel := hin j
      rw [show (⟨left+j.val,by omega⟩ : Fin (left+n+right)) = i from Fin.ext (by dsimp [j];omega)] at hrel
      exact hrel.trans (ha.upper j)

end Physical186.SourceCertificate
end


section
open Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

def weightCapOK (w n cap : ℕ) (z : SignedWeight) : Bool :=
  clipDiff (w-1) n z.positiveReversed (DickmanNat.rep w n*cap) == 0

def capWeight (cap : ℕ) (z : SignedWeight) : SignedWeight := {z with errorWeight := cap}

theorem WeightSound.tighten {w c n cap : ℕ} {z : SignedWeight} {W : Fin n → ℝ}
    (hw : 0<w) (h : WeightSound w c n W z) (hc : cap < 2^(w-1))
    (hf : z.positiveMass < 2^(w-1)) (ht : weightCapOK w n cap z = true) :
    WeightSound w c n W (capWeight cap z) := by
  have hC : cap < 2^w := hc.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have hp : DickmanNat.rep w n*cap = pack (2^w) n (fun _ => cap) := by
    rw [DickmanNat.rep_eq_pack hw,DickmanNat.pack_eq_packedNat]
  have hg (i : ℕ) (hi : i < n) : get w (DickmanNat.rep w n*cap) i = cap := by
    rw [hp,get_pack hi _ (fun _ _ => hC)]
  have ha (i : ℕ) (hi : i < n) : get w z.positiveReversed i < 2^(w-1) :=
    ((single_le_sum (f := get w z.positiveReversed) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans
      h.positiveMass).trans_lt hf
  have he := clipDiff_digits hw h.positiveFit (show DickmanNat.rep w n*cap < (2^w)^n by
      rw [hp]; exact pack_lt _ (fun _ _ => hC)) ha (fun i hi => by rw [hg i hi]; exact hc)
  unfold weightCapOK at ht
  rw [beq_iff_eq,he] at ht
  refine ⟨h.positiveFit,h.negativeFit,h.positiveMass,h.negativeMass,h.above,?_⟩
  intro i
  have hi : n-1-i.val<n := by have := i.isLt; omega
  have hu := congrArg (fun a => get w a (n-1-i.val)) ht
  rw [get_pack hi _ (fun j _ => (Nat.sub_le ..).trans_lt (get_lt ..)),hg _ hi] at hu
  have hz : get w z.positiveReversed (n-1-i.val) ≤ cap := by
    apply Nat.sub_eq_zero_iff_le.mp
    simpa [PackedNat.get] using hu
  exact (h.above i).trans (div_le_div_of_nonneg_right
    ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hz)) (by positivity))

end Physical186.SourceCertificate
end


section
open Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

def multiplyWeight (w n factor err : ℕ) (z : SignedWeight) : SignedWeight :=
  let p := mixedHadamard w n 208 251 z.positiveReversed factor
  let q := mixedHadamard w n 208 251 z.negativeReversed factor
  ⟨p,q,digitSum w p,digitSum w q,z.errorWeight*err⟩

set_option maxRecDepth 8192 in
theorem multiplyWeight_sound {c d n : ℕ} {W : Fin n → ℝ} {z : SignedWeight}
    (hz : WeightSound lanes c n W z) (hn : n ≤ 2^17) (f : ℕ) {err : ℕ}
    (hpos : ∀ i<n, get lanes z.positiveReversed i < 2^208)
    (hneg : ∀ i<n, get lanes z.negativeReversed i < 2^208)
    (hf : ∀ i<n, get lanes f i ≤ err) (he : err < 2^251) :
    WeightSound lanes (c+d) n
      (fun i => W i * ((get lanes f (n-1-i.val):ℝ)/2^d))
      (multiplyWeight lanes n f err z) := by
  let p (i : ℕ) := get lanes z.positiveReversed i * get lanes f i
  let q (i : ℕ) := get lanes z.negativeReversed i * get lanes f i
  have hft (i : ℕ) (hi : i<n) := (hf i hi).trans_lt he
  have hp := mixedHadamard_eq (by decide : 251≤lanes) (by decide : 208≤251) hpos hft
  have hq := mixedHadamard_eq (by decide : 251≤lanes) (by decide : 208≤251) hneg hft
  have hs (x : ℕ) (hx : ∀ i<n, get lanes x i < 2^208) (i : ℕ) (hi : i<n) :
      get lanes x i * get lanes f i < 2^459 :=
    (Nat.mul_lt_mul_of_lt_of_lt (hx i hi) (hft i hi)).trans_le (by decide)
  have hP (i : ℕ) (hi : i<n) : p i < 2^lanes := (hs _ hpos _ hi).trans_le (by decide)
  have hQ (i : ℕ) (hi : i<n) : q i < 2^lanes := (hs _ hneg _ hi).trans_le (by decide)
  have hMass (x : ℕ) (hx : ∀ i<n, get lanes x i < 2^208) :
      (∑ i ∈ range n, get lanes x i * get lanes f i) < 2^lanes-1 := by
    calc
      _ ≤ ∑ _ ∈ range n, 2^459 := sum_le_sum fun i hi => (hs _ hx i (mem_range.mp hi)).le
      _ = n*2^459 := by simp
      _ ≤ 2^17*2^459 := Nat.mul_le_mul_right _ hn
      _ < _ := by decide +kernel
  unfold multiplyWeight
  dsimp only
  rw [hp,hq]
  refine ⟨pack_lt _ hP,pack_lt _ hQ,?_,?_,?_,?_⟩
  · rw [digitSum_pack _ (hMass _ hpos)]
    exact (sum_congr rfl fun i hi => get_pack (mem_range.mp hi) p hP).le
  · rw [digitSum_pack _ (hMass _ hneg)]
    exact (sum_congr rfl fun i hi => get_pack (mem_range.mp hi) q hQ).le
  · intro i
    have hi : n-1-i.val < n := by have := i.isLt; omega
    unfold weightAt
    dsimp only
    rw [get_pack hi _ hP,get_pack hi _ hQ]
    have hey := hz.above i
    unfold weightAt at hey
    simp only [p,q,Nat.cast_mul]
    have hj : 0 ≤ (get lanes f (n-1-i.val):ℝ)/2^d := by positivity
    convert mul_le_mul_of_nonneg_right hey hj using 1
    rw [pow_add]
    ring
  · intro i
    have hi : n-1-i.val < n := by have := i.isLt; omega
    have h0 : 0 ≤ (get lanes f (n-1-i.val):ℝ)/2^d := by positivity
    have h1 : (get lanes f (n-1-i.val):ℝ)/2^d ≤ (err:ℝ)/2^d :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (hf _ hi)) (by positivity)
    have hh := (mul_le_mul_of_nonneg_right (hz.upper i) h0).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (z.errorWeight:ℝ)/2^c))
    simpa only [Nat.cast_mul,pow_add,div_mul_div_comm] using hh

end Physical186.SourceCertificate
end


section
open Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

def roundedWeight (w n d : ℕ) (z : SignedWeight) : SignedWeight :=
  let rep := DickmanNat.rep w n
  let mask := highMask w d n
  let p := floorPacked d (z.positiveReversed+rep*(2^d-1)) mask
  let q := floorPacked d z.negativeReversed mask
  ⟨p,q,digitSum w p,digitSum w q,DickmanNat.up z.errorWeight (2^d)⟩

private theorem floorPacked_le (d x mask : ℕ) : floorPacked d x mask ≤ x :=
  (Nat.shiftRight_le ..).trans Nat.and_le_left

private theorem room_after {w n d x : ℕ} (h : x < (2^w)^n) :
    floorPacked d x (highMask w d n) < (2^w)^n := (floorPacked_le ..).trans_lt h

set_option maxRecDepth 8192 in
theorem roundedWeight_sound {w c n d : ℕ} {z : SignedWeight} {W : Fin n → ℝ}
    (hw : 0<w) (hd : d ≤ w) (hz : WeightSound w (c+d) n W z)
    (hcap : ∀ i<n, get w z.positiveReversed i + (2^d-1) < 2^w)
    (hp : z.positiveMass+n < 2^w-1) (hq : z.negativeMass < 2^w-1) :
    WeightSound w c n W (roundedWeight w n d z) := by
  let a (i : ℕ) := get w z.positiveReversed i + (2^d-1)
  let b (i : ℕ) := get w z.negativeReversed i
  have hA : z.positiveReversed+DickmanNat.rep w n*(2^d-1) = pack (2^w) n a := by
    rw [← (show pack (2^w) n (get w z.positiveReversed) = z.positiveReversed by
      rw [pack_get,Nat.mod_eq_of_lt hz.positiveFit]),DickmanNat.rep_eq_pack hw,
      DickmanNat.pack_eq_packedNat]
    simp only [pack,a,add_mul,sum_add_distrib]
  have ha (i : ℕ) (hi : i<n) : a i / 2^d ≤ get w z.positiveReversed i+1 := by
    have hD : 0 < 2^d := Nat.two_pow_pos _
    have h' : a i ≤ (get w z.positiveReversed i+1)*2^d := by
      unfold a
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hD) (Nat.sub_le ..)
    exact (Nat.div_le_div_right h').trans_eq (Nat.mul_div_cancel _ hD)
  have hb (i : ℕ) : b i / 2^d ≤ b i := Nat.div_le_self ..
  have hA' : ∑ i ∈ range n, a i/2^d < 2^w-1 := by
    apply lt_of_le_of_lt _ hp
    calc
      _ ≤ ∑ i ∈ range n, (get w z.positiveReversed i+1) := sum_le_sum fun i hi => ha i (mem_range.mp hi)
      _ = (∑ i ∈ range n, get w z.positiveReversed i)+n := by simp [sum_add_distrib]
      _ ≤ _ := Nat.add_le_add_right hz.positiveMass _
  have hB' : ∑ i ∈ range n, b i/2^d < 2^w-1 :=
    ((sum_le_sum fun i (_ : i ∈ range n) => hb i).trans hz.negativeMass).trans_lt hq
  let P := floorPacked d (pack (2^w) n a) (highMask w d n)
  let Q := floorPacked d z.negativeReversed (highMask w d n)
  have hpf : P < (2^w)^n := room_after (pack_lt _ hcap)
  have hqf : Q < (2^w)^n := room_after hz.negativeFit
  have hP (i : ℕ) (hi : i<n) : get w P i = a i / 2^d := by
    unfold P
    rw [get_rounded hw hd hi,get_pack hi _ hcap]
  have hQ (i : ℕ) (hi : i<n) : get w Q i = b i / 2^d := get_rounded hw hd hi
  have hmP : P = pack (2^w) n (fun i => a i/2^d) := by
    rw [← (show pack (2^w) n (get w P)=P by rw [pack_get,Nat.mod_eq_of_lt hpf])]
    exact sum_congr rfl fun i hi => by rw [hP _ (mem_range.mp hi)]
  have hmQ : Q = pack (2^w) n (fun i => b i/2^d) := by
    rw [← (show pack (2^w) n (get w Q)=Q by rw [pack_get,Nat.mod_eq_of_lt hqf])]
    exact sum_congr rfl fun i hi => by rw [hQ _ (mem_range.mp hi)]
  unfold roundedWeight
  dsimp only
  rw [hA]
  refine ⟨hpf,hqf,?_,?_,?_,?_⟩
  · change (∑ i ∈ range n, get w P i) ≤ digitSum w P
    conv_rhs => rw [hmP,digitSum_pack _ hA']
    exact (sum_congr rfl fun i hi => hP _ (mem_range.mp hi)).le
  · change (∑ i ∈ range n, get w Q i) ≤ digitSum w Q
    conv_rhs => rw [hmQ,digitSum_pack _ hB']
    exact (sum_congr rfl fun i hi => hQ _ (mem_range.mp hi)).le
  · intro i
    have hi : n-1-i.val < n := by have := i.isLt;omega
    change W i ≤ ((get w P (n-1-i.val):ℝ)-get w Q (n-1-i.val))/2^c
    rw [hP _ hi,hQ _ hi]
    refine (hz.above i).trans ?_
    unfold weightAt
    rw [pow_add,mul_comm,← div_div,sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have ho := DickmanNat.le_up (get w z.positiveReversed (n-1-i.val)) (2^d) (Nat.two_pow_pos d)
    have hd' : 1 ≤ 2^d := Nat.one_le_iff_ne_zero.mpr (Nat.two_pow_pos d).ne'
    simp only [DickmanNat.up,Nat.add_sub_assoc hd',Nat.cast_pow,Nat.cast_ofNat] at ho
    have hn : ((b (n-1-i.val)/2^d:ℕ):ℝ) ≤ (get w z.negativeReversed (n-1-i.val):ℝ)/2^d := by
      simpa only [b,Nat.cast_pow,Nat.cast_ofNat] using
        (Nat.cast_div_le (α:=ℝ) (m:=b (n-1-i.val)) (n:=2^d))
    exact sub_le_sub ho hn
  · intro i
    refine (hz.upper i).trans ?_
    rw [pow_add,mul_comm,← div_div]
    have ho := DickmanNat.le_up z.errorWeight (2^d) (Nat.two_pow_pos d)
    push_cast at ho
    exact div_le_div_of_nonneg_right ho (by positivity)

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset
namespace Physical186.SourceCertificate
open PackedNat


def priceNum (r : ℕ) : ℕ := if r ≤ 89524 then 10000000000 else if r ≤ 89914 then
  9911169774 else 8431830

theorem priceNum_eq (r : ℕ) : (priceNum r:ℝ) = (10^10:ℝ)*facePrice r := by
  unfold priceNum facePrice
  split_ifs <;> norm_num

theorem priceNum_le (r : ℕ) : priceNum r ≤ 10^10 := by
  unfold priceNum
  split_ifs <;> decide

def pricedFields (w x : ℕ) : ℕ :=
  8431830 * lowField w N x +
    (9911169774-8431830) * lowField w 89915 x +
    (10000000000-9911169774) * lowField w 89525 x

private theorem prefix_weight {w n : ℕ} (h : n≤N) (c x : ℕ) :
    c*lowField w n x = pack (2^w) N (fun i => if i<n then c*get w x i else 0) := by
  rw [lowField_pack,pack,pack,mul_sum]
  have he : ∀ i ∈ range n, c*(get w x i*(2^w)^i) =
      (if i<n then c*get w x i else 0)*(2^w)^i := by
    intro i hi
    rw [ite_eq_left (mem_range.mp hi),mul_assoc]
  rw [sum_congr rfl he]
  exact sum_subset (range_mono h) fun i _ hi => by
    rw [ite_eq_right (mt mem_range.mpr hi),zero_mul]

theorem pricedFields_eq (w x : ℕ) :
    pricedFields w x = pack (2^w) N (fun i => priceNum i*get w x i) := by
  rw [pricedFields,prefix_weight (n:=N) le_rfl,prefix_weight (by decide),prefix_weight (by decide)]
  simp only [pack,←sum_add_distrib,←add_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [ite_eq_left (mem_range.mp hi),priceNum]
  by_cases h : i≤89524
  · rw [ite_eq_left (by omega : i<89915),ite_eq_left (by omega : i<89525),ite_eq_left h]
    ring
  · rw [ite_eq_right (by omega : ¬i<89525),ite_eq_right h]
    by_cases j : i≤89914
    · rw [ite_eq_left (by omega : i<89915),ite_eq_left j]
      ring
    · rw [ite_eq_right (by omega : ¬i<89915),ite_eq_right j,add_zero,add_zero]

theorem pricedFields_get {w x i : ℕ} (hi : i<N)
    (h : ∀ j<N, priceNum j*get w x j < 2^w) :
    get w (pricedFields w x) i = priceNum i*get w x i := by
  rw [pricedFields_eq,get_pack hi _ h]

end Physical186.SourceCertificate
end

section
/-! Fixed-point arithmetic for the two positive Eulerian series.

An expression records its integer estimate and verifies the no-carry
conditions of every intermediate multiplication. All primitives use the
same 480-bit lanes and 224 fractional bits as the source contraction.
-/

open PrimeGap186 Finset Polynomial

namespace Physical186.SourceCertificate.Jets
open PackedNat ConvolutionError

structure Eval where
  row : Row
  ok : Bool

def Valid (P : ℝ[X]) (e : Eval) : Prop :=
  e.ok = true → Sound lanes precision N P e.row

def plus (a b : Eval) : Eval :=
  ⟨added a.row b.row, a.ok && b.ok && decide (a.row.massBound + b.row.massBound < 2^lanes)⟩

def times (a b : Eval) : Eval :=
  ⟨rounded lanes precision N a.row b.row,
   a.ok && b.ok && decide (a.row.massBound*b.row.massBound < 2^lanes)⟩

def integer (c : ℕ) (a : Eval) : Eval :=
  ⟨multiplied c a.row, a.ok && decide (c*a.row.massBound < 2^lanes)⟩

variable {P Q : ℝ[X]} {a b : Eval}

theorem Valid.plus (ha : Valid P a) (hb : Valid Q b) : Valid (P+Q) (plus a b) := by
  intro hc
  simp only [Jets.plus,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact (ha hc.1.1).added (hb hc.1.2) hc.2

theorem Valid.times (ha : Valid P a) (hb : Valid Q b) : Valid (P*Q) (times a b) := by
  intro hc
  simp only [Jets.times,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact (ha hc.1.1).rounded (hb hc.1.2) (by decide) (by decide) hc.2

theorem Valid.integer (c : ℕ) (ha : Valid P a) : Valid (C (c:ℝ) * P) (integer c a) := by
  intro hc
  simp only [Jets.integer,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact (ha hc.1).multiplied hc.2

theorem scale_pos : 0 < scale := Nat.two_pow_pos _
theorem scale_real : (scale:ℝ) = 2^precision := by rw [scale,Nat.cast_pow,Nat.cast_ofNat]
theorem field_room : N * scale < 2^lanes-1 := by decide +kernel

def constantRow (v : ℕ) : Eval := ⟨⟨v,digitSum lanes v,N⟩,true⟩

def Approx (x : ℝ) (y : ℕ) : Prop :=
  (y:ℝ) ≤ x * (scale:ℝ) ∧ x * (scale:ℝ) ≤ y+1

theorem Approx.zero : Approx 0 0 := by norm_num [Approx]

theorem Approx.floorDiv (z d : ℕ) (hd : 0 < d) :
    Approx ((z:ℝ)/d) (z*scale/d) := by
  unfold Approx
  rw [div_mul_eq_mul_div,← Nat.cast_mul]
  exact ProfileInt.div_loss _ _ hd


private theorem constantRow_sound {M : ℕ} (hM : M ≤ N) {v : ℕ} {f : ℕ → ℕ}
    (hpack : v = pack (2^lanes) M f)
    (hfit : ∀ i < M, f i ≤ scale)
    (happrox : ∀ i < M, Approx (P.coeff i) (f i)) :
    Sound lanes precision M P ⟨v,digitSum lanes v,M⟩ := by
  have hb : ∑ i ∈ range M, f i < 2^lanes-1 := by
    refine lt_of_le_of_lt ?_ ((Nat.mul_le_mul_right scale hM).trans_lt field_room)
    simpa only [sum_const,card_range,smul_eq_mul] using
      sum_le_sum (s := range M) (fun i hi => hfit i (mem_range.mp hi))
  have hroom : scale < 2^lanes := by decide +kernel
  have hf (i : ℕ) (hi : i < M) : f i < 2^lanes := (hfit _ hi).trans_lt hroom
  have hs := Nat.cast_pos (α:=ℝ) |>.mpr scale_pos
  subst v
  refine ⟨?_,?_,?_,?_⟩
  · change pack (2^lanes) M f < (2^lanes)^M
    exact pack_lt f hf
  · intro i
    simp only [estimate,scaled,get_pack i.isLt f hf,← scale_real,truncate]
    exact (div_le_iff₀ hs).mpr (happrox _ i.isLt).1
  · change ∑ i ∈ range M, get lanes (pack (2^lanes) M f) i ≤ digitSum lanes (pack (2^lanes) M f)
    rw [digitSum_pack f hb]
    exact (sum_congr rfl (fun i hi => get_pack (mem_range.mp hi) _ hf)).le
  · change ∑ i : Fin M, (P.coeff i.val - (get lanes (pack (2^lanes) M f) i.val:ℝ)/2^precision) ≤
      (M:ℝ)/2^precision
    rw [← scale_real]
    calc
      _ ≤ ∑ _i : Fin M, (1:ℝ)/scale := by
        refine sum_le_sum ?_
        intro i _
        rw [get_pack i.isLt _ hf,sub_le_iff_le_add,← add_div,le_div_iff₀ hs,add_comm]
        exact (happrox _ i.isLt).2
      _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]

theorem constantRow_valid {v : ℕ} {f : ℕ → ℕ}
    (hpack : v = pack (2^lanes) N f)
    (hfit : ∀ i < N, f i ≤ scale)
    (happrox : ∀ i < N, Approx (P.coeff i) (f i)) :
    Valid P (constantRow v) :=
  fun _ => constantRow_sound le_rfl hpack hfit happrox

theorem short_pack {m : ℕ} (hm : m ≤ N) {f : ℕ → ℕ} (hf : ∀ i, m ≤ i → f i = 0) :
    packTree lanes f 0 m = pack (2^lanes) N f := by
  rw [packTree_eq]
  simp only [zero_add,pack]
  exact sum_subset (range_mono hm) (fun i _ hi => by rw [hf _ (by simpa using hi),zero_mul])

def invConst (k : ℕ) : Eval := constantRow (scale/k)

theorem invConst_valid {k : ℕ} (hk : 0 < k) : Valid (C (k:ℝ)⁻¹) (invConst k) := by
  let f := fun i : ℕ => if i = 0 then scale/k else 0
  refine constantRow_valid (f := f) ?_ ?_ ?_
  · simp [f,pack,N]
  · intro i _
    unfold f
    split
    · exact Nat.div_le_self _ _
    · exact Nat.zero_le _
  · intro i _
    rw [coeff_C]
    unfold f
    split
    · simpa only [Nat.cast_one,one_div,one_mul] using Approx.floorDiv 1 k hk
    · exact Approx.zero

def identity : Eval := invConst 1

theorem identity_valid : Valid 1 identity := by
  simpa only [Nat.cast_one,inv_one,map_one,identity] using invConst_valid (k:=1) (by decide)

def empty : Eval := constantRow 0

theorem empty_valid : Valid 0 empty := by
  refine constantRow_valid (f := fun _ => 0) ?_ (fun _ _ => Nat.zero_le _) ?_
  · simp [pack]
  · simp only [coeff_zero]
    exact fun _ _ => Approx.zero

def linear : Eval := constantRow (scale + (scale <<< lanes))

theorem linear_valid : Valid (1+X) linear := by
  let f : ℕ → ℕ := fun j => if j ≤ 1 then scale else 0
  refine constantRow_valid (f:=f) ?_ ?_ ?_
  · rw [← short_pack (m := 2) (by decide) (fun i hi => ite_eq_right (by omega))]
    rw [packTree_eq,pack,sum_range_succ,sum_range_succ]
    simp [Nat.shiftLeft_eq]
  · intro i _
    unfold f
    split <;> simp
  · intro i _
    simp only [coeff_add,coeff_one,coeff_X,f]
    split_ifs <;> first | omega | norm_num [Approx]
end Physical186.SourceCertificate.Jets
end

section
/-! Directed reciprocal cells and normalized Eulerian carries. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial
namespace Physical186.SourceCertificate.Jets
open PackedNat

private theorem short {m : ℕ} (hm : m ≤ N) {f : ℕ → ℕ} (hf : ∀ i, m ≤ i → f i = 0) :
    pack (2^lanes) m f = pack (2^lanes) N f := by
  simpa only [packTree_eq,zero_add] using short_pack hm hf

def recipDigit (A B i : ℕ) : ℕ := if A ≤ i ∧ i < B then scale/i else 0

def recipRow (A B : ℕ) : Eval :=
  constantRow (mapFields 1 lanes (fun i _ => recipDigit A B i) 17 B 0 0)

theorem recip_coeff (A B j : ℕ) :
    (recipPoly A B).coeff j = if A ≤ j ∧ j < B then (j:ℝ)⁻¹ else 0 := by
  simp only [recipPoly,Mixture.reciprocal,Mixture.poly,finsetSum_coeff,
    ← C_mul_X_pow_eq_monomial,coeff_C_mul_X_pow,sum_ite_eq,mem_Ico]

theorem recipRow_valid {A B : ℕ} (ha : 0 < A) (hab : A ≤ B) (hb : B ≤ N) :
    Valid (recipPoly A B) (recipRow A B) := by
  refine constantRow_valid (f := recipDigit A B) ?_ ?_ ?_
  · rw [mapFields_eq (ha.trans_le hab) (hb.trans (by decide))]
    simp only [zero_add]
    exact short hb fun i hi => ite_eq_right (by omega)
  · intro i _
    unfold recipDigit
    split
    · exact Nat.div_le_self _ _
    · exact Nat.zero_le _
  · intro i _
    rw [recip_coeff,recipDigit]
    split
    · next hi => simpa only [Nat.cast_one,one_div,one_mul] using
        Approx.floorDiv 1 i (ha.trans_le hi.1)
    · exact Approx.zero

def eulerRow : ℕ → List ℕ
  | 0 => [1]
  | m+1 =>
    let prev := eulerRow m
    (List.range (m+1)).map (fun j => (j+1)*prev.getD j 0 +
      if j = 0 then 0 else (m+1-j)*prev.getD (j-1) 0)

theorem eulerRow_eq (m j : ℕ) : (eulerRow m).getD j 0 = eulerianNumber m j := by
  induction m generalizing j with
  | zero => cases j <;> simp [eulerRow,eulerianNumber]
  | succ m ih =>
    by_cases hj : j < m+1
    · rw [eulerRow,List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map,
        List.getElem_range,ih,ih]
      rfl
    · rw [eulerRow,List.getD_eq_default _ _ (by simpa using not_lt.mp hj),
        eulerianNumber_eq_zero m.succ j (by omega) (by omega)]

def carryDigit (m j : ℕ) : ℕ := (eulerRow m).getD j 0 * scale / m.factorial

def carryRow (m : ℕ) : Eval :=
  constantRow (mapFields 1 lanes (fun i _ => carryDigit m i) 6 m 0 0)

theorem carry_le {m : ℕ} (hm : 0 < m) (j : ℕ) : (carry m).coeff j ≤ 1 := by
  have h := (eulerianCarryPolynomial_coeff_nonneg_le m j hm).2
  have h₁ : (∑ a ∈ range m, (X:ℚ[X])^a).coeff j ≤ 1 := by
    simp only [finsetSum_coeff,coeff_X_pow,sum_ite_eq]
    split <;> norm_num
  show ((eulerianCarryPolynomial m).map (Rat.castHom ℝ)).coeff j ≤ 1
  rw [coeff_map]
  change (((eulerianCarryPolynomial m).coeff j : ℚ) : ℝ) ≤ 1
  exact_mod_cast h.trans h₁

theorem carryRow_valid {m : ℕ} (hm : 0 < m) (hmax : m ≤ 64) :
    Valid (carry m) (carryRow m) := by
  have h (i : ℕ) : Approx ((carry m).coeff i) (carryDigit m i) := by
    rw [carry_coeff hm,carryDigit,eulerRow_eq]
    exact Approx.floorDiv _ _ (Nat.factorial_pos _)
  refine constantRow_valid (f := carryDigit m) ?_ ?_ (fun i _ => h i)
  · rw [mapFields_eq hm hmax]
    simp only [zero_add]
    refine short (hmax.trans (by decide)) ?_
    intro i hi
    simp only [carryDigit,eulerRow_eq,eulerianNumber_eq_zero _ _ (hm.trans_le hi) hi,zero_mul,Nat.zero_div]
  · intro i _
    exact Nat.cast_le (α:=ℝ) |>.mp ((h i).1.trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (carry_le hm i)))

end Physical186.SourceCertificate.Jets
end

section
/-! One forward pass over the Eulerian layers suffices to evaluate each
ordinary, designated, or binomial moment. Binary squaring handles the tail. -/

open PrimeGap186 Finset Polynomial
namespace Physical186.SourceCertificate.Jets

def scaledPower (q : Eval) (n : ℕ) := times (invConst (n+1)) q

def layerStep (p : Eval) (e : Fin 2) (n : ℕ) := times p (carryRow (n+e.val+1))

def partialSum (q : Eval) (e : Fin 2) (k : ℕ) : ℕ → Eval × Eval
  | 0 => (identity,empty)
  | n+1 =>
    let p := partialSum q e k n
    (times p.1 (scaledPower q n), plus p.2 (integer (n.choose k) (layerStep p.1 e n)))

def doubled (r : Eval) : ℕ → Eval × Eval
  | 0 => (r,identity)
  | t+1 =>
    let p := doubled r t
    (times p.1 p.1, times p.2 (plus identity p.1))

def background (q : Eval) (e : Fin 2) (ℓ t : ℕ) :=
  let p := partialSum q e 0 ℓ
  let r := times (scaledPower q ℓ) linear
  plus p.2 (times (layerStep p.1 e ℓ) (doubled r t).2)

noncomputable def series (Q : ℝ[X]) (e : Fin 2) (k m : ℕ) :=
  ∑ n ∈ range m, C (n.choose k:ℝ) * bgTerm Q e n

variable {Q R : ℝ[X]} {q r : Eval}

theorem scaledPower_valid (hq : Valid Q q) (n : ℕ) :
    Valid (C ((n+1:ℕ):ℝ)⁻¹ * Q) (scaledPower q n) :=
  (invConst_valid (Nat.succ_pos n)).times hq

theorem layerStep_valid {p : Eval} {n : ℕ} (hp : Valid (factPower Q n) p) (e : Fin 2)
    (hm : n ≤ 62) : Valid (bgTerm Q e n) (layerStep p e n) :=
  hp.times (carryRow_valid (Nat.succ_pos _) (by omega))

theorem partialSum_valid (hq : Valid Q q) (e : Fin 2) (k : ℕ) {m : ℕ} (hm : m ≤ 63) :
    Valid (factPower Q m) (partialSum q e k m).1 ∧ Valid (series Q e k m) (partialSum q e k m).2 := by
  induction m with
  | zero =>
    simp only [factPower,Nat.factorial_zero,Nat.cast_one,inv_one,map_one,pow_zero,mul_one,
      series,range_zero,sum_empty,partialSum]
    exact ⟨identity_valid,empty_valid⟩
  | succ m ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    rw [partialSum,factPower_succ,series,sum_range_succ]
    exact ⟨h1.times (scaledPower_valid hq _),
      h2.plus ((layerStep_valid h1 e (by omega)).integer _)⟩

theorem doubled_valid (hr : Valid R r) (t : ℕ) :
    Valid (R ^ (2^t)) (doubled r t).1 ∧
      Valid (∏ i ∈ range t, (1 + R ^ (2^i))) (doubled r t).2 := by
  induction t with
  | zero => simpa only [pow_zero,pow_one,range_zero,prod_empty,doubled] using
      And.intro hr identity_valid
  | succ t ih =>
    rw [doubled,pow_succ,pow_mul,pow_two,prod_range_succ]
    exact ⟨ih.1.times ih.1, ih.2.times (identity_valid.plus ih.1)⟩

theorem background_valid (hq : Valid Q q) (e : Fin 2) {ℓ : ℕ} (hℓ : ℓ ≤ 62) (t : ℕ) :
    Valid (positiveBackground Q e ℓ t) (background q e ℓ t) := by
  obtain ⟨h1,h2⟩ := partialSum_valid hq e 0 (by omega : ℓ ≤ 63)
  simp only [series,Nat.choose_zero_right,Nat.cast_one,map_one,one_mul] at h2
  have hr : Valid (tailRatio Q ℓ) (times (scaledPower q ℓ) linear) :=
    (scaledPower_valid hq _).times linear_valid
  exact h2.plus ((layerStep_valid h1 e hℓ).times (doubled_valid hr t).2)

end Physical186.SourceCertificate.Jets
end

section
/-! Convert a certified lower approximation and a bound on its total error
into a fixed upper input. Clearing the initial zero support preserves sparsity.
-/

open Finset Polynomial
namespace Physical186.SourceCertificate.Jets
open PackedNat ConvolutionError

def padded (a : Eval) : ℕ := a.row.packed + DickmanNat.rep lanes N * a.row.loss

def raw (offset : ℕ) (a : Eval) : ℕ :=
  (padded a >>> (lanes*offset)) <<< (lanes*offset)

def check (a : Eval) : Bool :=
  a.ok && decide (a.row.massBound + a.row.loss ≤ 2^479) &&
    DickmanNat.comparePrefix 479 N N 1 0
      (DickmanNat.rep lanes N * (2*scale), padded a)

theorem raw_get (r : ℕ) (a : Eval) (j : ℕ) :
    get lanes (raw r a) j = if r ≤ j then get lanes (padded a) j else 0 := by
  rw [raw,get_shifted]
  split
  · next h => rw [PackedNat.get,PackedNat.get,← Nat.shiftRight_add,← Nat.mul_add,Nat.add_sub_of_le h]
  · rfl

private theorem padded_pack {m : ℕ} {P : ℝ[X]} {a : Row}
    (ha : Sound lanes precision m P a) :
    a.packed + DickmanNat.rep lanes m * a.loss =
      pack (2^lanes) m (fun i => get lanes a.packed i + a.loss) := by
  rw [DickmanNat.rep_eq_pack (by decide),DickmanNat.pack_eq_packedNat]
  conv_lhs => rw [ha.packed_eq]
  simp only [pack,add_mul,sum_add_distrib]

private theorem per_cell {m : ℕ} {P : ℝ[X]} {a : Row}
    (ha : Sound lanes precision m P a) {j : ℕ} (hj : j < m) :
    P.coeff j ≤ ((get lanes a.packed j+a.loss:ℕ):ℝ)/scale := by
  have hd : ∀ i, 0 ≤ (truncate m P - estimate lanes precision m a) i :=
    fun i => sub_nonneg.mpr (ha.below i)
  have hh := (single_le_sum (f:=truncate m P - estimate lanes precision m a)
    (fun i _ => hd i) (mem_univ (⟨j,hj⟩ : Fin m))).trans ha.loss_le
  change P.coeff j - (get lanes a.packed j:ℝ)/2^precision ≤ (a.loss:ℝ)/2^precision at hh
  rw [Nat.cast_add,add_div,scale_real,add_comm]
  exact sub_le_iff_le_add.mp hh


private theorem bounded {m : ℕ} {P : ℝ[X]} {a : Row}
    (ha : Sound lanes precision m P a) (h : a.massBound+a.loss ≤ 2^479)
    (hc : DickmanNat.comparePrefix 479 m m 1 0
      (DickmanNat.rep lanes m * (2*scale), a.packed + DickmanNat.rep lanes m * a.loss) = true)
    {j : ℕ} (hj : j < m) :
    let y := get lanes (a.packed + DickmanNat.rep lanes m * a.loss) j
    P.coeff j ≤ (y:ℝ)/scale ∧ y ≤ 2*scale := by
  have hf (i : ℕ) (hi : i < m) : get lanes a.packed i + a.loss ≤ 2^479 :=
    (Nat.add_le_add_right ((single_le_sum (f:=get lanes a.packed)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans ha.mass_le) _).trans h
  have ht (i : ℕ) (hi : i < m) : get lanes a.packed i + a.loss < 2^lanes :=
    (hf i hi).trans_lt (Nat.pow_lt_pow_right (by decide) (by decide))
  rw [padded_pack ha,DickmanNat.rep_eq_pack (by decide),DickmanNat.pack_eq_packedNat] at hc
  dsimp only
  rw [padded_pack ha,get_pack hj _ ht]
  refine ⟨per_cell ha hj,?_⟩
  have hu := DickmanNat.comparePrefix_sound (fun _ _ => by decide +kernel)
    (fun i hi => by simpa only [mul_one] using hf i hi) hc hj hj
  simpa only [add_zero,mul_one] using hu

theorem freeze {a : Eval} {P : ℝ[X]} (ha : Valid P a) (hc : check a = true)
    {r j : ℕ} (hs : j < r → P.coeff j = 0) (hj : j < N) :
    P.coeff j ≤ (get lanes (raw r a) j:ℝ)/scale ∧ get lanes (raw r a) j ≤ 2*scale := by
  rw [raw_get]
  split
  · simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact bounded (ha hc.1.1) hc.1.2 hc.2 hj
  · next h => simp [hs (not_le.mp h)]

end Physical186.SourceCertificate.Jets
end

section
/-! Work in units of one physical mesh. The normalized smooth input has
integer entries, and one factor of the mesh is restored after convolution. -/

open PrimeGap186 Finset Polynomial
namespace Physical186.SourceCertificate.Jets
open PackedNat

noncomputable def normPoly (M : ℕ) (g : ℕ → ℝ) : ℝ[X] := ∑ i ∈ range M, monomial i (g i)

theorem normPoly_coeff {M : ℕ} {g : ℕ → ℝ} {i : ℕ} (hi : i < M) : (normPoly M g).coeff i = g i := by
  simp only [normPoly,finsetSum_coeff,← C_mul_X_pow_eq_monomial,coeff_C_mul_X_pow,
    sum_ite_eq,mem_range,ite_eq_left hi]

theorem normPoly_valid {u : ℕ} {f : ℕ → ℕ} (hu : u = pack (2^lanes) N f)
    (hf : ∀ i < N, f i ≤ scale) :
    Valid (normPoly N (fun i => (f i:ℝ)/scale)) (constantRow u) := by
  refine constantRow_valid hu hf ?_
  intro i hi
  rw [normPoly_coeff hi,Approx,div_mul_cancel₀ _ (Nat.cast_pos.mpr scale_pos).ne']
  exact ⟨le_rfl,le_add_of_nonneg_right (by norm_num)⟩

theorem smooth_eq (M : ℕ) (g : ℕ → ℝ) : smoothPoly M g = C (trialMesh:ℝ) * normPoly M g := by
  simp only [smoothPoly,normPoly,← C_mul_X_pow_eq_monomial,mul_sum,map_mul,mul_assoc]

noncomputable def normLow (M A B H : ℕ) (g : ℕ → ℝ) (e : Fin 2) (ℓ t : ℕ) :=
  normPoly M g * recipPoly A B ^ e.val * positiveBackground (recipPoly A H) e ℓ t

noncomputable def normHigh (M A H : ℕ) (g : ℕ → ℝ) (k m : ℕ) :=
  normPoly M g * series (recipPoly A H) 0 k m

theorem low_eq (M A B H : ℕ) (g : ℕ → ℝ) (e : Fin 2) (ℓ t j : ℕ) :
    (lowPoly M A B H g e ℓ t).coeff j =
      (trialMesh:ℝ) * (normLow M A B H g e ℓ t).coeff j := by
  rw [lowPoly,smooth_eq,normLow,← coeff_C_mul]
  apply congrArg (fun p : ℝ[X] => p.coeff j)
  ac_rfl

theorem high_eq (M A H : ℕ) (g : ℕ → ℝ) (k m j : ℕ) :
    (jetPoly M A H H g 0 k m).coeff j =
      (trialMesh:ℝ) * (normHigh M A H g k m).coeff j := by
  rw [jetPoly,normHigh,series,← coeff_C_mul,mul_sum,mul_sum]
  apply congrArg (fun p : ℝ[X] => p.coeff j)
  apply sum_congr rfl
  intro n _
  rw [layerPoly,smooth_eq,bgTerm,factPower,map_mul]
  simp only [Fin.val_zero,pow_zero,mul_one]
  ac_rfl

theorem recip_div (A B : ℕ) : X^A ∣ recipPoly A B := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [recip_coeff,ite_eq_right (by omega)]

theorem low_support (M A B H : ℕ) (g : ℕ → ℝ) (e : Fin 2) (ℓ t : ℕ)
    {j : ℕ} (hj : j < e.val * A) : (normLow M A B H g e ℓ t).coeff j = 0 := by
  have h : X^(e.val*A) ∣ normLow M A B H g e ℓ t := by
    rw [normLow,mul_comm e.val, pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (recip_div _ _) _) _) _
  exact X_pow_dvd_iff.mp h _ hj

theorem high_support (M A H : ℕ) (g : ℕ → ℝ) (k m : ℕ) {j : ℕ} (hj : j < k*A) :
    (normHigh M A H g k m).coeff j = 0 := by
  have h : X^(k*A) ∣ normHigh M A H g k m := by
    rw [normHigh,series]
    apply dvd_mul_of_dvd_right
    refine Finset.dvd_sum ?_
    intro n _
    by_cases hn : n < k
    · simp [Nat.choose_eq_zero_of_lt hn]
    rw [bgTerm,factPower,mul_comm k,pow_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_trans (pow_dvd_pow _ (not_lt.mp hn)) (pow_dvd_pow_of_dvd (recip_div _ _) _)) _) _) _
  exact X_pow_dvd_iff.mp h _ hj

noncomputable def weight (r j : ℕ) := (trialMesh:ℝ) / scale * get lanes r j

theorem physical_bound {x : ℝ} {a : Eval} {P : ℝ[X]} {r j : ℕ}
    (hx : x ≤ (trialMesh:ℝ) * P.coeff j) (ha : Valid P a) (hc : check a = true)
    (hs : j < r → P.coeff j = 0) (hj : j < N) :
    x ≤ weight (raw r a) j ∧ get lanes (raw r a) j ≤ 2*scale := by
  obtain ⟨hb,hm⟩ := freeze ha hc hs hj
  refine ⟨hx.trans ?_,hm⟩
  rw [weight,div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb mesh_pos.le

end Physical186.SourceCertificate.Jets
end

section
/-! A finite list of coefficients carries its own residual, continuity,
and size checks. Coefficients use the scale 2^96 throughout. -/

open PrimeGap186 Finset
namespace Physical186.RhoFast
noncomputable section

def digit (m j : ℕ) := (coeff m).getD j 0

def defect (m j : ℕ) : ℕ :=
  let x := (m+1)*(j+1)*digit m (j+1)
  let y := j*digit m j + digit (m-20) j
  x-y+(y-x)

def good (m : ℕ) : Prop :=
  0 < (coeff m).length ∧ (coeff m).length ≤ 20 ∧
    ∑ i ∈ range 20, digit m i ≤ scale ∧
    if m < 20 then digit m 0 = scale else
      ∑ i ∈ range 20, digit m i = digit (m-1) 0 ∧
      ∑ i ∈ range 20, defect m i ≤ 128*m*m

instance decGood (m : ℕ) : Decidable (good m) := by unfold good; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24000000 in
theorem all_good : ∀ m : Fin 580, good m.val := by decide +kernel

theorem good_of_lt {m : ℕ} (hm : m < 580) : good m := all_good ⟨m,hm⟩

def F (m : ℕ) (t : ℝ) : ℝ := ∑ i ∈ range 20, (digit m i:ℝ)*t^i

theorem F_zero (m : ℕ) : F m 0 = digit m 0 := by
  rw [F,show 20=19+1 by rfl,sum_range_succ']
  simp

theorem F_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ F m t := by
  exact sum_nonneg (fun _ _ => by positivity)

theorem F_upper {m : ℕ} (hm : m < 580) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    F m t ≤ scale := by
  have h := (good_of_lt hm).2.2.1
  calc
    _ ≤ ∑ i ∈ range 20, (digit m i:ℝ) :=
      sum_le_sum fun i _ => mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ ht.1 ht.2)
    _ ≤ _ := by exact_mod_cast h

theorem F_init {m : ℕ} (hm : m < 20) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    F m t = scale := by
  have h := (good_of_lt (show m < 580 by omega)).2.2.2
  rw [ite_eq_left hm] at h
  refine le_antisymm (F_upper (by omega) ht) ?_
  calc
    _ = (digit m 0:ℝ)*t^0 := by rw [h,pow_zero,mul_one]
    _ ≤ _ := single_le_sum (f:=fun i => (digit m i:ℝ)*t^i)
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1 _)) (mem_range.mpr (by decide))

theorem F_join {m : ℕ} (hm : 20 ≤ m) (hu : m < 580) : F m 1 = F (m-1) 0 := by
  have h := (good_of_lt hu).2.2.2
  rw [ite_eq_right (not_lt.mpr hm)] at h
  rw [F_zero,F]
  simpa only [one_pow,mul_one, Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) h.1

end
end Physical186.RhoFast
end

section
/-! A residual inequality for the delay differential equation in the
backward variable t. Keeping the derivative multiplied by m+1-t avoids
rational division in the integer certificate. -/

open PrimeGap186 Finset
namespace Physical186.RhoFast
noncomputable section

def F' (m : ℕ) (t : ℝ) : ℝ := ∑ i ∈ range 20, (digit m i:ℝ) * (i*t^(i-1))

theorem F_deriv (m : ℕ) (t : ℝ) : HasDerivAt (F m) (F' m t) t := by
  unfold F F'
  exact HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_pow i t).const_mul _

theorem F'_shift {m : ℕ} (hu : m < 580) (t : ℝ) :
    F' m t = ∑ i ∈ range 20, ((i:ℝ)+1)*(digit m (i+1):ℝ)*t^i := by
  have hz : digit m 20 = 0 := List.getD_eq_default _ _ (good_of_lt hu).2.1
  rw [F',show 20=19+1 by rfl,sum_range_succ']
  conv_rhs => rw [sum_range_succ]
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,show 19+1=20 by rfl,hz]
  refine sum_congr rfl ?_
  intro i _
  rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  ring

theorem F'_mul (m : ℕ) (t : ℝ) :
    t*F' m t = ∑ i ∈ range 20, (i:ℝ)*(digit m i:ℝ)*t^i := by
  rw [F',mul_sum]
  refine sum_congr rfl ?_
  intro i _
  cases i with
  | zero => simp
  | succ i => rw [Nat.succ_sub_one,pow_succ]; ring

private theorem natGap (a b : ℕ) : |(a:ℝ)-b| = ((a-b+(b-a):ℕ):ℝ) := by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)),Nat.sub_eq_zero_of_le h,
      zero_add,Nat.cast_sub h,neg_sub]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),Nat.sub_eq_zero_of_le h,add_zero,
      Nat.cast_sub h]

theorem F_residual {m : ℕ} (hm : 20 ≤ m) (hu : m < 580)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |((m:ℝ)+1-t)*F' m t - F (m-20) t| ≤ 128*m*(m:ℝ) := by
  have h := (good_of_lt hu).2.2.2
  rw [ite_eq_right (not_lt.mpr hm)] at h
  rw [sub_mul,F'_mul,F'_shift hu,mul_sum,F,← sum_sub_distrib,← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ i ∈ range 20, (defect m i:ℝ) := by
      refine sum_le_sum ?_
      intro i _
      have he :
          ((m:ℝ)+1)*(((i:ℝ)+1)*digit m (i+1)*t^i) -
          i*(digit m i:ℝ)*t^i - (digit (m-20) i:ℝ)*t^i =
          ((((m+1)*(i+1)*digit m (i+1):ℕ):ℝ) -
            ((i*digit m i + digit (m-20) i:ℕ):ℝ))*t^i := by push_cast; ring
      rw [he,abs_mul,natGap,abs_of_nonneg (pow_nonneg ht.1 _)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ ht.1 ht.2)
    _ ≤ _ := by exact_mod_cast h.2
end
end Physical186.RhoFast
end

section
/-! Integrate the residual by the mean value theorem, interval by interval.
The previous interval controls the right endpoint, and the interval twenty
steps back controls the delayed value in the derivative. -/

open PrimeGap186
namespace Physical186.RhoFast
noncomputable section

def arg (m : ℕ) (t : ℝ) : ℝ := ((m:ℝ)+1-t)/20
def target (m : ℕ) (t : ℝ) := (scale:ℝ)*dickmanRho (arg m t)
def err (m : ℕ) (t : ℝ) := F m t - target m t
def slope (m : ℕ) (t : ℝ) := F' m t - target (m-20) t / ((m:ℝ)+1-t)

variable {m : ℕ} {t : ℝ}

theorem err_cont (m : ℕ) : ContinuousOn (err m) (Set.Icc 0 1) := by
  have h : Continuous (F m) :=
    continuous_iff_continuousAt.mpr (fun x => (F_deriv m x).continuousAt)
  refine h.continuousOn.sub (continuousOn_const.mul ?_)
  apply dickmanRho_analytic.2.2.1.comp (f:=arg m)
  · unfold arg; fun_prop
  intro x hx
  exact div_nonneg (sub_nonneg.mpr (hx.2.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))) (by norm_num)

theorem err_deriv (hm : 20 ≤ m) (ht : t < 1) :
    HasDerivAt (err m) (slope m t) t := by
  have h : 1 < arg m t := by
    have hm' : (20:ℝ) ≤ m := by exact_mod_cast hm
    rw [arg,lt_div_iff₀ (by norm_num : (0:ℝ)<20)]
    linarith
  have hd : HasDerivAt (arg m) (-1/20) t :=
    ((hasDerivAt_id' t).const_sub _).div_const _
  have hx := dickmanRho_analytic.2.2.2.2.1 _ h
  have hy := (hx.comp t hd).const_mul (scale:ℝ)
  have he : arg m t - 1 = arg (m-20) t := by
    rw [arg,arg,Nat.cast_sub hm]
    push_cast
    ring
  have hz : (scale:ℝ) * (-(dickmanRho (arg m t-1)/arg m t)*(-1/20)) =
      target (m-20) t / ((m:ℝ)+1-t) := by
    rw [he,target]
    unfold arg
    have hp : (m:ℝ)+1-t ≠ 0 := by linarith [Nat.cast_nonneg (α:=ℝ) m]
    field_simp
  rw [hz] at hy
  exact (F_deriv m t).sub hy

theorem slope_bound (hm : 20 ≤ m) (hu : m < 580) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hprev : |err (m-20) t| ≤ 128*(m:ℝ)^2) :
    |slope m t| ≤ 256*(m:ℝ) := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have ha : (m:ℝ) ≤ (m:ℝ)+1-t := by linarith only [ht.2]
  have hd := hp.trans_le ha
  rw [← mul_le_mul_iff_right₀ hd,← abs_of_pos hd,← abs_mul]
  rw [slope,mul_sub,mul_div_cancel₀ _ hd.ne']
  have h := F_residual hm hu ht
  have hb := abs_sub_le (((m:ℝ)+1-t)*F' m t) (F (m-20) t) (target (m-20) t)
  have hmul := mul_le_mul_of_nonneg_right ha (show 0 ≤ 256*(m:ℝ) by positivity)
  rw [abs_of_pos hd]
  unfold err at hprev
  linarith only [h,hprev,hb,hmul]

theorem err_init (hm : m < 20) (ht : t ∈ Set.Icc (0:ℝ) 1) : err m t = 0 := by
  have hx : arg m t ∈ Set.Icc (0:ℝ) 1 := by
    have h : (m:ℝ) ≤ 19 := by exact_mod_cast (by omega : m ≤ 19)
    unfold arg
    constructor <;> linarith [ht.1,ht.2,Nat.cast_nonneg (α:=ℝ) m]
  rw [err,F_init hm ht,target,dickmanRho_analytic.2.1 _ hx,mul_one,sub_self]

theorem err_join (hm : 20 ≤ m) (hu : m < 580) : err m 1 = err (m-1) 0 := by
  have he : arg m 1 = arg (m-1) 0 := by
    rw [arg,arg,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    ring
  rw [err,F_join hm hu,err,target,he,target]

theorem err_le (hu : m < 580) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |err m t| ≤ 128*((m:ℝ)+1)^2 := by
  induction m using Nat.strong_induction_on generalizing t with
  | ind m ih =>
    by_cases hm : m < 20
    · rw [err_init hm ht,abs_zero]; positivity
    have h₀ : |err m 1| ≤ 128*(m:ℝ)^2 := by
      rw [err_join (by omega) hu]
      have h := ih (m-1) (by omega) (by omega) (Set.left_mem_Icc.mpr zero_le_one)
      rwa [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,sub_add_cancel] at h
    have hdiff : |err m 1-err m t| ≤ 256*(m:ℝ) := by
      rcases ht.2.eq_or_lt with h|h
      · rw [h,sub_self,abs_zero]; positivity
      have hs : Set.Icc t 1 ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc ht.1 le_rfl
      obtain ⟨x,hx,hf⟩ := exists_hasDerivAt_eq_slope (err m) (slope m) h
        ((err_cont m).mono hs) (fun _ h' => err_deriv (by omega) h'.2)
      have hx' : x ∈ Set.Icc (0:ℝ) 1 := hs (Set.Ioo_subset_Icc_self hx)
      have hp : |err (m-20) x| ≤ 128*(m:ℝ)^2 := by
        refine (ih (m-20) (by omega) (by omega) hx').trans ?_
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast (by omega : m-20+1 ≤ m)
      have hh := slope_bound (by omega) hu hx' hp
      rw [hf,abs_div,abs_of_pos (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)] at hh
      exact hh.trans (mul_le_of_le_one_right (by positivity) (by linarith only [ht.1]))
    have ha := abs_sub_le (err m t) (err m 1) 0
    rw [sub_zero,sub_zero,abs_sub_comm (err m t)] at ha
    linarith only [ha,hdiff,h₀]
end
end Physical186.RhoFast
end

section
/-! A single rounded multiplication by a dyadic reciprocal turns the
integer Newton expansion into the desired coefficient scale. -/

open PrimeGap186 Finset
namespace Physical186.RhoFast
noncomputable section

def val (v : List ℕ) (t : ℝ) := ∑ i ∈ range v.length, (v.getD i 0:ℝ)*t^i

theorem val_cons (x : ℕ) (v : List ℕ) (t : ℝ) :
    val (x::v) t = x + t * val v t := by
  rw [val,List.length_cons,sum_range_succ',val,mul_sum,add_comm]
  simp only [List.getD_cons_zero,List.getD_cons_succ,pow_zero,mul_one]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

theorem val_eq {m : ℕ} (hm : m < 580) (t : ℝ) : val (coeff m) t = F m t := by
  unfold val F digit
  apply sum_subset (range_mono (good_of_lt hm).2.1)
  intro i hi hn
  rw [List.getD_eq_default _ _ (by simpa using hn),Nat.cast_zero,zero_mul]

theorem intEval_cast {A : ℕ} (ha : 0 < A) (z : ℕ) (v : List ℕ) :
    (intEval A z v:ℝ) = (A:ℝ)^(v.length-1) * val v ((z:ℝ)/A) := by
  induction v with
  | nil => simp [intEval,val]
  | cons x xs ih =>
    rw [intEval,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,ih,List.length_cons,
      Nat.add_sub_cancel,val_cons]
    cases xs with
    | nil => simp [val]
    | cons y ys =>
      rw [List.length_cons,Nat.add_sub_cancel,pow_succ]
      have h := Nat.cast_pos (α:=ℝ) |>.mpr ha
      field_simp

theorem intEval_div {A : ℕ} (ha : 0 < A) (z : ℕ) {m : ℕ} (hm : m < 580) :
    (intEval A z (coeff m):ℝ)/(A^((coeff m).length-1):ℕ) = F m ((z:ℝ)/A) := by
  rw [Nat.cast_pow,intEval_cast ha,val_eq hm,mul_div_cancel_left₀ _ (by positivity)]

def product (A m z : ℕ) :=
  intEval A z (coeff m)*(2^382/A^((coeff m).length-1))

def sample (A m z : ℕ) := product A m z/2^382


private theorem floor_bound {u d : ℕ} (hd : 0 < d) (hu : d ≤ 68225^19)
    (hf : (u:ℝ)/d ≤ scale) :
    let p := u*(2^382/d)
    p < 2^480 ∧ (p/2^382:ℕ) ≤ scale ∧
      |((p/2^382:ℕ):ℝ) - (u:ℝ)/d| ≤ 600000 := by
  let D : ℕ := 2^382
  have hL : 0 < D := Nat.two_pow_pos _
  have hDr := Nat.cast_pos (α:=ℝ) |>.mpr hL
  have hr := Nat.cast_pos (α:=ℝ) |>.mpr hd
  have hq := ProfileInt.div_loss D d hd
  have hs := Nat.cast_nonneg (α:=ℝ) u
  have hu' : u ≤ scale*d := by exact_mod_cast (div_le_iff₀ hr).mp hf
  have hU : u ≤ scale*68225^19 := hu'.trans (Nat.mul_le_mul_left _ hu)
  have h₁ : u*(D/d) ≤ scale*D :=
    (Nat.mul_le_mul_right _ hu').trans (by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
  refine ⟨h₁.trans_lt (by decide +kernel),Nat.div_le_of_le_mul ?_,?_⟩
  · rw [mul_comm _ scale]; exact h₁
  have hq' := ProfileInt.div_loss (u*(D/d)) D hL
  rw [Nat.cast_mul] at hq'
  have h₀ : (u:ℝ)/D ≤ 599999 := by
    rw [div_le_iff₀ hDr]
    exact_mod_cast (hU.trans (by decide +kernel : scale * 68225^19 ≤ 599999 * D))
  have hhi : (u:ℝ)*(D/d:ℕ)/D ≤ (u:ℝ)/d := by
    rw [div_le_iff₀ hDr,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hq.1 hs
  have hlo : (u:ℝ)/d ≤ (u:ℝ)*(D/d:ℕ)/D + (u:ℝ)/D := by
    rw [← add_div,le_div_iff₀ hDr,div_mul_eq_mul_div,mul_div_assoc]
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hq.2 hs
  rw [abs_of_nonpos (sub_nonpos.mpr (hq'.1.trans hhi))]
  linarith only [hlo,hq'.2,h₀]

theorem sample_bound {A m z : ℕ} (ha : 0 < A) (hu : A ≤ 68225)
    (hm : m < 580) (hz : z ≤ A) :
    product A m z < 2^480 ∧ sample A m z ≤ scale ∧
      |(sample A m z:ℝ) - F m ((z:ℝ)/A)| ≤ 600000 := by
  have hd : (coeff m).length-1 ≤ 19 := by have := (good_of_lt hm).2.1; omega
  have hd' : A^((coeff m).length-1) ≤ 68225^19 :=
    (Nat.pow_le_pow_left hu _).trans (Nat.pow_le_pow_right (by decide) hd)
  have h : (z:ℝ)/A ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (Nat.cast_pos.mpr ha)).mpr (Nat.cast_le.mpr hz)⟩
  rw [← intEval_div ha z hm]
  exact floor_bound (pow_pos ha _) hd' ((intEval_div ha z hm).le.trans (F_upper hm h))

end
end Physical186.RhoFast
end

section
/-! The evaluated reverse polynomial is an ordinary packed array on each
physical interval. The 480-bit fields include all guard bits before division. -/

open PrimeGap186 Finset
namespace Physical186.RhoFast
noncomputable section
open PackedNat


variable {A J m i j : ℕ}

theorem lo_le (A J m : ℕ) : lo A J m ≤ J := min_le_left ..

theorem lo_mono (A J : ℕ) : Monotone (lo A J) := by
  intro m k h
  exact min_le_min le_rfl
    (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _))

theorem lo_mul (A J m : ℕ) : 20*lo A J m < m*A+20 := by
  have h : 20*lo A J m ≤ 20*((m*A+19)/20) := Nat.mul_le_mul_left _ (min_le_right ..)
  exact lt_of_le_of_lt (h.trans (Nat.mul_div_le _ _)) (by omega)

theorem span_le (A J m : ℕ) : span A J m ≤ A := by
  have h : lo A J (m+1) ≤ lo A J m + A := by
    unfold lo start
    rw [Nat.succ_mul]
    omega
  unfold span
  omega

theorem below (hj : j < lo A J m) : 20*j < m*A := by
  have := lo_mul A J m
  omega

theorem above (hj : lo A J m ≤ j) (h : j < J) : m*A ≤ 20*j := by
  unfold lo start at hj
  omega

def dir (A J m i : ℕ) := (m+1)*A-20*(lo A J m+i)
def off (A J m : ℕ) := (m+1)*A-20*(lo A J (m+1)-1)

theorem dir_eq (hi : i < span A J m) :
    off A J m + 20*(span A J m-1-i) = dir A J m i := by
  have ha : 20*(lo A J (m+1)-1) < (m+1)*A := below (J:=J) (by unfold span at hi; omega)
  unfold off dir span
  unfold span at hi
  omega

theorem dir_le (hi : i < span A J m) : dir A J m i ≤ A := by
  have h₀ := lo_le A J (m+1)
  have h₁ : lo A J m+i < J := by unfold span at hi; omega
  have h := above (Nat.le_add_right (lo A J m) i) h₁
  unfold dir
  rw [Nat.succ_mul]
  omega

private theorem floor_eq {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2^480) :
    floorPacked 382 (pack (2^480) n f) (highMask 480 382 n) =
      pack (2^480) n (fun i => f i / 2^382) := by
  let x := floorPacked 382 (pack (2^480) n f) (highMask 480 382 n)
  have hx : x < (2^480)^n := by
    have hm : highMask 480 382 n < 2^(480*n) := by
      rw [highMask_eq_pack (by decide),pow_mul]
      exact pack_lt _ fun _ _ => Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    rw [← pow_mul]
    exact (Nat.shiftRight_le _ _).trans_lt (Nat.and_lt_two_pow _ hm)
  change x = _
  rw [← Nat.mod_eq_of_lt hx,← pack_get]
  unfold pack
  refine sum_congr rfl ?_
  intro i hi
  unfold x
  rw [get_rounded (by decide) (by decide) (mem_range.mp hi),get_pack (mem_range.mp hi) _ hf]

private theorem preRound (hn : span A J m ≤ 68225) (hm : m < 580) :
    mix (DickmanNat.rep 480 (span A J m)) (newton A (off A J m) (coeff m)).2 *
      ((1 <<< 382)/A^((coeff m).length-1)) =
      pack (2^480) (span A J m) (fun i => product A m (dir A J m i)) := by
  rw [newton_mix hn _ _ _ (good_of_lt hm).2.1,mirror,pack,sum_mul,pack,Nat.shiftLeft_eq,one_mul]
  refine sum_congr rfl ?_
  intro i hi
  rw [dir_eq (mem_range.mp hi),product]
  ac_rfl

theorem piece_eq (ha : 0 < A) (hu : A ≤ 68225) (hm : m < 580) (J : ℕ) :
    piece A J m = pack (2^480) (span A J m) (fun i => sample A m (dir A J m i)) := by
  rw [piece]
  split
  · next h => simp [h,pack]
  · change evalPacked A (off A J m) (span A J m) (coeff m) = _
    rw [evalPacked,preRound ((span_le ..).trans hu) hm]
    exact floor_eq (fun i hi => (sample_bound ha hu hm (dir_le hi)).1)

end
end Physical186.RhoFast
end

section
/-! Read the entire compressed Dickman profile. -/

open PrimeGap186 Finset
namespace Physical186.RhoFast
noncomputable section
open PackedNat


def value (A j : ℕ) :=
  if j < A then scale else
    let m := 20*j/A
    if m < 580 then sample A m ((m+1)*A-20*j) else 0

variable {A J m i j : ℕ}

theorem index_lo (ha : 0 < A) {m : ℕ} (h : m*A ≤ 20*j) : m ≤ 20*j/A :=
  (Nat.le_div_iff_mul_le ha).mpr h

theorem index_hi (ha : 0 < A) {m : ℕ} (h : 20*j < m*A) : 20*j/A < m :=
  (Nat.div_lt_iff_lt_mul ha).mpr h

theorem bin_eq (ha : 0 < A) (k : ℕ) (h : k < span A J m) :
    20*(lo A J m + k)/A = m := by
  have hl : lo A J m + k < lo A J (m+1) := by unfold span at h; omega
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (index_hi ha (below hl)))
    (index_lo ha (above (Nat.le_add_right _ _) (hl.trans_le (lo_le ..))))

theorem piece_value (ha : 0 < A) (hu : A ≤ 68225) (h₀ : 20 ≤ m) (hm : m < 580) (J : ℕ) :
    piece A J m = pack (2^480) (span A J m) (fun i => value A (lo A J m+i)) := by
  rw [piece_eq ha hu hm]
  unfold pack
  refine sum_congr rfl ?_
  intro i hi
  have he := bin_eq ha _ (mem_range.mp hi)
  have hl : A ≤ lo A J m+i := by
    by_contra h
    have : 20*(lo A J m+i)/A < 20 := index_hi ha (by omega)
    omega
  simp only [value,ite_eq_right (not_lt.mpr hl),he,ite_eq_left hm,dir]

theorem assemble_eq (ha : 0 < A) (hu : A ≤ 68225) (J : ℕ) {d n : ℕ} (hn : 0 < n)
    (ht : n ≤ 2^d) (h₀ : 20 ≤ m) (hm : m+n ≤ 580) :
    assemble A J d m n =
      pack (2^480) (lo A J (m+n)-lo A J m) (fun i => value A (lo A J m+i)) := by
  induction d generalizing n m with
  | zero =>
    rw [pow_zero] at ht
    rw [assemble,show n=1 by omega]
    exact piece_value ha hu h₀ (by omega) J
  | succ d ih =>
    rw [assemble]
    split
    · rw [show n=1 by omega]
      exact piece_value ha hu h₀ (by omega) J
    rw [pow_succ] at ht
    dsimp only
    rw [ih (by omega : 0<n/2) (by omega) h₀ (by omega),
      ih (by omega : 0<n-n/2) (by omega) (by omega : 20 ≤ m+n/2) (by omega)]
    rw [Nat.add_assoc m (n/2),Nat.add_sub_of_le (by omega : n/2 ≤ n)]
    have h1 := lo_mono A J (Nat.le_add_right m (n/2))
    have h2 := lo_mono A J (by omega : m+n/2 ≤ m+n)
    have he (i : ℕ) : lo A J (m+n/2)+i = lo A J m+(lo A J (m+n/2)-lo A J m+i) := by omega
    conv_lhs => rhs; arg 3; ext i; rw [he]
    rw [append_pack 480 _ _ (fun i => value A (lo A J m+i))]
    rw [show lo A J (m+n/2)-lo A J m+(lo A J (m+n)-lo A J (m+n/2)) =
      lo A J (m+n)-lo A J m by omega]

theorem raw_eq (ha : 0 < A) (hu : A ≤ 68225) (J : ℕ) :
    raw A J = pack (2^480) J (value A) := by
  have hlo : lo A J 20 = min A J := by unfold lo start; omega
  have hhi : lo A J (20+560) = min J (29*A) := by unfold lo start; omega
  have hx : DickmanNat.rep 480 (min A J)*scale = pack (2^480) (min A J) (value A) := by
    rw [DickmanNat.rep_eq_pack (by decide),DickmanNat.pack_eq_packedNat]
    unfold pack
    refine sum_congr rfl ?_
    intro i hi
    have h := mem_range.mp hi
    simp [value,show i<A by omega]
  rw [raw,hx,assemble_eq ha hu J (by decide) (by decide) (by decide) (by decide),hlo,hhi,
    append_pack 480 _ _ (value A),Nat.add_sub_of_le (by omega : min A J ≤ min J (29*A))]
  unfold pack
  apply sum_subset (range_mono (min_le_left ..))
  intro i hi hn
  have h := mem_range.mp hi
  have h₀ : ¬ i < min J (29*A) := fun hh => hn (mem_range.mpr hh)
  have he := index_lo (j:=i) ha (by omega : 580*A ≤ 20*i)
  simp [value,show ¬i<A by omega,not_lt.mpr he]

end
end Physical186.RhoFast
end

section
open PrimeGap186 Finset
namespace Physical186.RhoFast
noncomputable section

variable {A m j : ℕ}

private theorem sample_range (ha : 0 < A) (hu : A ≤ 68225)
    (hm : m < 580) (hl : m*A ≤ 20*j) (hr : 20*j < (m+1)*A) :
    let y := sample A m ((m+1)*A-20*j)
    y ≤ scale ∧ |(y:ℝ)-scale*dickmanRho ((j:ℝ)/A)| ≤ margin := by
  let z := (m+1)*A-20*j
  have hz : z ≤ A := by unfold z; rw [Nat.succ_mul]; omega
  have ht : (z:ℝ)/A ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (Nat.cast_pos.mpr ha)).mpr (Nat.cast_le.mpr hz)⟩
  have he := err_le hm ht
  have hx : arg m ((z:ℝ)/A) = (j:ℝ)/A := by
    rw [arg,show z=(m+1)*A-20*j from rfl,Nat.cast_sub hr.le]
    push_cast
    have h : 0 < (A:ℝ) := Nat.cast_pos.mpr ha
    field_simp
    ring
  rw [err,target,hx] at he
  have hb := (sample_bound ha hu hm hz).2
  have hM : (m:ℝ)+1 ≤ 580 := by exact_mod_cast hm
  have hM' := pow_le_pow_left₀ (by positivity) hM 2
  refine ⟨hb.1,(abs_sub_le _ (F m ((z:ℝ)/A)) _).trans ((add_le_add hb.2 he).trans ?_)⟩
  unfold margin
  push_cast
  linarith only [hM']

private theorem rho_tail (ha : 0 < A) (hj : 29*A ≤ j) :
    (scale:ℝ)*dickmanRho ((j:ℝ)/A) ≤ margin := by
  have hh := (renewalPrefix_antitone A ha hj).trans (renewalPrefix_factorial A ha 29)
  have h : dickmanRho ((j:ℝ)/A) ≤ ((29:ℕ).factorial:ℝ)⁻¹ := by
    refine (renewalPrefix_dickman_le A ha _).trans ?_
    simpa only [Rat.cast_inv,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ) |>.mpr hh)
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact_mod_cast (by decide +kernel : scale ≤ margin*(29:ℕ).factorial)

theorem value_bound (ha : 0 < A) (hu : A ≤ 68225) (j : ℕ) :
    value A j ≤ scale ∧ |(value A j:ℝ)-scale*dickmanRho ((j:ℝ)/A)| ≤ margin := by
  rw [value]
  split
  · next hj =>
    have he : dickmanRho ((j:ℝ)/A) = 1 :=
      dickmanRho_analytic.2.1 _ ⟨by positivity,(div_le_one (Nat.cast_pos.mpr ha)).mpr
        (Nat.cast_le.mpr hj.le)⟩
    simp [he]
  · dsimp only
    split
    · next hm =>
      exact sample_range ha hu hm (by rw [mul_comm]; exact Nat.mul_div_le _ _) ((Nat.div_lt_iff_lt_mul ha).mp
        (Nat.lt_succ_self _))
    · next hm =>
      have hj := (Nat.le_div_iff_mul_le ha).mp (not_lt.mp hm)
      rw [Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg
        (mul_nonneg (Nat.cast_nonneg _) ((dickmanRho_analytic.2.2.2.2.2.1 _).1))]
      exact ⟨Nat.zero_le _,rho_tail ha (by omega)⟩

end
end Physical186.RhoFast
end

section
/-! Directed packed values of the Dickman function at every mesh endpoint. -/

open PrimeGap186 Finset
namespace Physical186.RhoFast
noncomputable section
open PackedNat



variable {A J j : ℕ}

private theorem rep_pack (v n : ℕ) : DickmanNat.rep 480 n * v = pack (2^480) n (fun _ => v) := by
  rw [DickmanNat.rep_eq_pack (by decide),DickmanNat.pack_eq_packedNat]

private theorem width (ha : 0 < A) (hu : A ≤ 68225) (i : ℕ) :
    value A i + margin < 2^479 :=
  (Nat.add_le_add_right (value_bound ha hu i).1 _).trans_lt (by decide +kernel)

theorem lower_eq (ha : 0 < A) (hu : A ≤ 68225) (J : ℕ) :
    lower A J = pack (2^480) J (fun j => if j < A then scale else value A j - margin) := by
  rw [lower,raw_eq ha hu,rep_pack,rep_pack,clipDiff_eq (b:=479) _ _
    (fun i _ => (Nat.le_add_right _ _).trans_lt (width ha hu i)) (fun _ _ => by decide +kernel)]
  have h : pack (2^480) (min A J) (fun _ => margin) =
      pack (2^480) J (fun i => if i < A then margin else 0) := by
    unfold pack
    symm
    simp only [ite_mul,zero_mul]
    rw [← sum_filter]
    have he : (range J).filter (fun i => i < A) = range (min A J) := by
      ext i; simp [lt_min_iff,and_comm]
    rw [he]
  rw [h]
  simp only [pack,← sum_add_distrib,← add_mul]
  refine sum_congr rfl ?_
  intro i _
  split
  · next hi => simp only [value,ite_eq_left hi,Nat.sub_add_cancel (by decide +kernel : margin ≤ scale)]
  · simp

theorem upper_eq (ha : 0 < A) (hu : A ≤ 68225) (J : ℕ) :
    upper A J = pack (2^480) J (fun j => min scale (value A j + margin)) := by
  have he : raw A J + DickmanNat.rep 480 J*margin =
      pack (2^480) J (fun i => value A i + margin) := by
    rw [raw_eq ha hu,rep_pack]
    simp only [pack,add_mul,sum_add_distrib]
  rw [upper,he,rep_pack,clipDiff_eq (b:=479) _ _
    (fun _ _ => by decide +kernel) (fun i _ => width ha hu i)]
  have h : pack (2^480) J (fun _ => scale) =
      pack (2^480) J (fun i => min scale (value A i+margin)) +
        pack (2^480) J (fun i => scale-(value A i+margin)) := by
    simp only [pack,← sum_add_distrib,← add_mul]
    apply sum_congr rfl
    intro i _
    rw [show min scale (value A i+margin)+(scale-(value A i+margin)) = scale by omega]
  rw [h,Nat.add_sub_cancel]

theorem lower_get (ha : 0 < A) (hu : A ≤ 68225) (hj : j < J) :
    get 480 (lower A J) j = if j < A then scale else value A j - margin := by
  rw [lower_eq ha hu,get_pack hj]
  intro i _
  split
  · decide +kernel
  · exact ((Nat.sub_le ..).trans (value_bound ha hu i).1).trans_lt (by decide +kernel)

theorem upper_get (ha : 0 < A) (hu : A ≤ 68225) (hj : j < J) :
    get 480 (upper A J) j = min scale (value A j + margin) := by
  rw [upper_eq ha hu,get_pack hj]
  exact fun _ _ => (min_le_left ..).trans_lt (by decide +kernel)

theorem bounds (hA : 0 < A) (hu : A ≤ 68225) (hj : j < J) :
    (get 480 (lower A J) j:ℝ)/2^96 ≤ dickmanRho ((j:ℝ)/A) ∧
    dickmanRho ((j:ℝ)/A) ≤ (get 480 (upper A J) j:ℝ)/2^96 ∧
    get 480 (upper A J) j ≤ 2^96 := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hz : (scale:ℝ) = 2^96 := by norm_num [scale]
  rw [lower_get hA hu hj,upper_get hA hu hj,← hz,div_le_iff₀' hs,le_div_iff₀' hs,
    Nat.cast_min,Nat.cast_add]
  obtain ⟨hl,hr⟩ := abs_le.mp (value_bound hA hu j).2
  have hz' : scale = 2^96 := by decide +kernel
  have hy := dickmanRho_analytic.2.2.2.2.2.1 ((j:ℝ)/A)
  refine ⟨?_,
    le_min (mul_le_of_le_one_right hs.le hy.2) (by linarith only [hl]),
    (min_le_left ..).trans hz'.le⟩
  split
  · next h =>
    rw [dickmanRho_analytic.2.1 _ ⟨by positivity,(div_le_one (Nat.cast_pos.mpr hA)).mpr
      (Nat.cast_le.mpr h.le)⟩,mul_one]
  · exact DickmanNat.clip_le _ _ (mul_nonneg hs.le hy.1) (by linarith only [hr])

theorem lower_zero (hA : 0 < A) (hu : A ≤ 68225) (hJ : 0 < J) :
    get 480 (lower A J) 0 = 2^96 := by
  rw [lower_get hA hu hJ,ite_eq_left hA]
  decide +kernel

theorem upper_zero (hA : 0 < A) (hu : A ≤ 68225) (hJ : 0 < J) :
    get 480 (upper A J) 0 = 2^96 := by
  rw [upper_get hA hu hJ,value,ite_eq_left hA,min_eq_left (Nat.le_add_right ..)]
  decide +kernel

end
end Physical186.RhoFast
end

section
/-! The complete binomial moment input for a frozen split. -/

open PrimeGap186 Finset Polynomial
namespace Physical186.SourceCertificate.Jets
open PackedNat
noncomputable section

def rhoRow (M n : ℕ) := RhoFast.upper M n * 2^128

def rhoDigit (M i : ℕ) := min RhoFast.scale (RhoFast.value M i + RhoFast.margin) * 2^128

def rhoValue (M i : ℕ) := (rhoDigit M i:ℝ)/scale

theorem rhoDigit_le (M i : ℕ) : rhoDigit M i ≤ scale :=
  (Nat.mul_le_mul_right _ (min_le_left ..)).trans (by decide +kernel)

theorem rhoValue_le {M : ℕ} (hM : 0 < M) (hu : M ≤ 68225) (i : ℕ) :
    dickmanRho ((i:ℝ)/M) ≤ rhoValue M i := by
  have h := (RhoFast.bounds hM hu (Nat.lt_succ_self i)).2.1
  rw [RhoFast.upper_get hM hu (Nat.lt_succ_self _)] at h
  rw [rhoValue,rhoDigit,Nat.cast_mul,show scale = 2^96 * 2^128 by decide +kernel,
    Nat.cast_mul,mul_div_mul_right _ _ (by positivity : ((2^128:ℕ):ℝ) ≠ 0),
    Nat.cast_pow,Nat.cast_ofNat]
  exact h

theorem rhoRow_eq {M : ℕ} (hM : 0 < M) (hu : M ≤ 68225) (n : ℕ) :
    rhoRow M n = pack (2^lanes) n (rhoDigit M) := by
  rw [rhoRow,RhoFast.upper_eq hM hu]
  unfold pack rhoDigit
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem rhoRow_valid {M : ℕ} (hM : 0 < M) (hu : M ≤ 68225) :
    Valid (normPoly N (rhoValue M)) (constantRow (rhoRow M N)) :=
  normPoly_valid (rhoRow_eq hM hu N) (fun _ _ => rhoDigit_le M _)

theorem hard_small (b : Fin 6) : hardCap b ≤ 68225 := by
  fin_cases b <;> decide

def highCount (b : Fin 6) : ℕ := (N-1)/splitIndex b + 1

theorem highCount_le : ∀ b, highCount b ≤ 6 := by decide +kernel
theorem highCount_ge : ∀ b, N ≤ highCount b * splitIndex b := by decide +kernel

def highEval (b : Fin 6) (k : ℕ) :=
  let q := recipRow (splitIndex b) (hardCap b)
  let p := partialSum q 0 k (highCount b)
  times (constantRow (rhoRow (splitIndex b) N)) p.2

def highInput (b : Fin 6) (k : ℕ) := raw (k * splitIndex b) (highEval b k)

theorem highEval_valid (b : Fin 6) (k : ℕ) :
    Valid (normHigh N (splitIndex b) (hardCap b) (rhoValue (splitIndex b)) k (highCount b))
      (highEval b k) := by
  have hs := splitIndex_pos b
  have hc := splitIndex_le b
  have hu := hard_small b
  exact (rhoRow_valid hs (hc.trans hu)).times
    (partialSum_valid (recipRow_valid hs hc (hu.trans (by decide))) _ _ ((highCount_le b).trans (by decide))).2

theorem highInput_bound (b : Fin 6) (k : ℕ) (hc : check (highEval b k) = true)
    {j : ℕ} (hj : j < N) :
    highKernel b k j ≤ weight (highInput b k) j ∧ get lanes (highInput b k) j ≤ 2*scale := by
  have hu := high_to_kernel_le b k (fun i _ => rhoValue_le (splitIndex_pos b) ((splitIndex_le b).trans (hard_small b)) i)
    (highCount_ge b) hj
  rw [high_eq] at hu
  exact physical_bound hu (highEval_valid b k) hc (high_support _ _ _ _ _ _) hj

theorem highInput_transfer (b : Fin 6) (hc : ∀ k ≤ 3, check (highEval b k) = true) :
    (∀ k ≤ 3, ∀ j < N, highKernel b k j ≤ weight (highInput b k) j) ∧
    (∀ k ≤ 3, ∀ j < N, get lanes (highInput b k) j ≤ 2*scale) :=
  ⟨fun k hk _ hj => (highInput_bound b k (hc k hk) hj).1,
   fun k hk _ hj => (highInput_bound b k (hc k hk) hj).2⟩

end
end Physical186.SourceCertificate.Jets
end

section
/-! Positive dyadic enclosures for exponentials. Start at scale 2⁻⁹⁶,
use the tangent inequality for the reciprocal, then square outwards. -/

open PrimeGap186
namespace Physical186.SourceCertificate.Jets

def upMul (x y : ℕ) := DickmanNat.up (x*y) scale

theorem upMul_le {x y : ℕ} (hy : y ≤ scale) : upMul x y ≤ x := by
  rw [upMul,DickmanNat.up,Nat.div_le_iff_le_mul_add_pred scale_pos]
  rw [Nat.mul_comm scale,← Nat.add_sub_assoc scale_pos]
  exact Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hy) _) _

theorem upMul_bound (x y : ℕ) :
    ((x:ℝ)/scale)*((y:ℝ)/scale) ≤ (upMul x y:ℝ)/scale := by
  rw [div_mul_div_comm,← div_div,← Nat.cast_mul]
  exact div_le_div_of_nonneg_right (DickmanNat.le_up _ _ scale_pos) (Nat.cast_nonneg _)

def squares (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => let y := squares a n; upMul y y

theorem squares_bound {t : ℝ} {a : ℕ} (ha : Real.exp t ≤ (a:ℝ)/scale) (n : ℕ) :
    Real.exp (2^n * t) ≤ (squares a n:ℝ)/scale := by
  induction n with
  | zero => simpa [squares] using ha
  | succ n ih =>
    rw [pow_succ,mul_two,add_mul,Real.exp_add,squares]
    exact (mul_self_le_mul_self (Real.exp_pos _).le ih).trans (upMul_bound _ _)

def expBound (x : ℚ) := squares ⌈(scale:ℚ) / (1-x/2^96)⌉₊ 96

set_option maxRecDepth 8192 in
theorem expBound_le {x : ℚ} (hx : x < 2^96) :
    Real.exp (x:ℝ) ≤ (expBound x:ℝ)/scale := by
  let t := (x:ℝ) / 2^96
  have ht : 0 < 1-t := sub_pos.mpr ((div_lt_one (by norm_num : (0:ℝ)<2^96)).mpr
    (by exact_mod_cast hx))
  have hs : (0:ℝ) < scale := Nat.cast_pos.mpr scale_pos
  have hc : (scale:ℝ)/(1-t) ≤ (⌈(scale:ℚ)/(1-x/2^96)⌉₊:ℝ) := by
    have h := Rat.cast_le (K:=ℝ) |>.mpr (Nat.le_ceil ((scale:ℚ)/(1-x/2^96)))
    push_cast at h
    exact h
  have h₀ : 1-t ≤ Real.exp (-t) := by
    rw [sub_eq_add_neg,add_comm]
    exact Real.add_one_le_exp _
  have h₁ : Real.exp t ≤ (⌈(scale:ℚ)/(1-x/2^96)⌉₊:ℝ)/scale := by
    rw [le_div_iff₀ hs]
    refine le_trans ?_ hc
    have h := one_div_le_one_div_of_le ht h₀
    rw [Real.exp_neg,one_div,inv_inv,one_div] at h
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left h hs.le
  simpa only [expBound,t,mul_div_cancel₀ _ (by norm_num : (2:ℝ)^96 ≠ 0)] using squares_bound h₁ 96

def decay (x : ℚ) := min scale (expBound (-x))

theorem decay_le (x : ℚ) : decay x ≤ scale := min_le_left _ _

theorem decay_bound {x : ℚ} (hx : 0 ≤ x) :
    Real.exp (-(x:ℝ)) ≤ (decay x:ℝ)/scale := by
  rw [decay,Nat.cast_min,← min_div_div_right (Nat.cast_nonneg _),
    div_self (Nat.cast_pos.mpr scale_pos).ne']
  refine le_min (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Rat.cast_nonneg.mpr hx))) ?_
  rw [← Rat.cast_neg]
  exact expBound_le ((neg_nonpos.mpr hx).trans_lt (by norm_num))

end Physical186.SourceCertificate.Jets
end

section
/-! Apply a geometric decay to every lane in a simultaneous binary pass.
Subtract a rounded-down loss at each bit to obtain upper bounds. -/

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Jets
open PackedNat
noncomputable section

def shrink (u x : ℕ) := x - x * (scale-u) / scale

theorem squares_le {u : ℕ} (hu : u ≤ scale) (k : ℕ) : squares u k ≤ scale := by
  induction k with
  | zero => exact hu
  | succ k ih => exact (upMul_le ih).trans ih

theorem shrink_loss (u x : ℕ) : x*(scale-u)/scale ≤ x :=
  (Nat.div_le_div_right (Nat.mul_le_mul_left x (Nat.sub_le _ _))).trans_eq
    (Nat.mul_div_cancel _ scale_pos)

theorem shrink_bound {u : ℕ} (hu : u ≤ scale) (x : ℕ) :
    ((x:ℝ)/scale)*((u:ℝ)/scale) ≤ (shrink u x:ℝ)/scale := by
  rw [shrink,Nat.cast_sub (shrink_loss u x),mul_comm,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : (↑(x*(scale-u)/scale:ℕ):ℝ) ≤ (↑(x*(scale-u):ℕ):ℝ)/scale := Nat.cast_div_le
  rw [Nat.cast_mul,Nat.cast_sub hu] at h
  have hs := Nat.cast_pos (α:=ℝ) |>.mpr scale_pos
  refine le_trans ?_ (sub_le_sub_left h _)
  field_simp
  exact le_of_eq (by ring)

def binaryDecay (u x i : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 =>
    let z := binaryDecay u x i k
    if PackedNat.flag k i = 0 then z else shrink (squares u k) z

theorem binaryDecay_le (u x i k : ℕ) : binaryDecay u x i k ≤ x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [binaryDecay]
    split
    · exact ih
    · exact (Nat.sub_le ..).trans ih

theorem binaryDecay_exp {u x : ℕ} {a t : ℝ} (hx : a ≤ (x:ℝ)/scale)
    (hu : Real.exp t ≤ (u:ℝ)/scale) (ht : u ≤ scale) (i k : ℕ) :
    a*Real.exp ((i % 2^k:ℕ)*t) ≤ (binaryDecay u x i k:ℝ)/scale := by
  induction k with
  | zero => simpa [binaryDecay,Nat.mod_one] using hx
  | succ k ih =>
    have hb : PackedNat.flag k i < 2 := Nat.mod_lt _ (by decide)
    rw [binaryDecay,pow_succ (2:ℕ),Nat.mod_mul]
    change a*Real.exp (((i % 2^k + 2^k * PackedNat.flag k i:ℕ):ℝ) * t) ≤ _
    split
    · next hz => simpa only [hz,mul_zero,add_zero] using ih
    · next hz =>
      have ho : PackedNat.flag k i = 1 := by omega
      rw [ho,mul_one,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_mul,Real.exp_add,← mul_assoc]
      exact (mul_le_mul ih (squares_bound hu k) (Real.exp_pos _).le (by positivity)).trans
        (shrink_bound (squares_le ht k) _)

def shrinkPass (n k u x : ℕ) :=
  x - floorPacked precision ((x &&& stripe lanes k (17-(k+1))) * (scale-u))
    (highMask lanes precision n)

private theorem stripe_product {n : ℕ} (hn : n ≤ 2^17) (k u : ℕ) {f : ℕ → ℕ}
    (hf : ∀ i < n, f i ≤ scale) :
    (pack (2^lanes) n f &&& stripe lanes k (17-(k+1))) * (scale-u) =
      pack (2^lanes) n (fun i => PackedNat.flag k i * f i * (scale-u)) := by
  have hf' (i : ℕ) (hi : i<n) : f i < 2^lanes := (hf _ hi).trans_lt (by decide +kernel)
  have hx : pack (2^lanes) n f &&& stripe lanes k (17-(k+1)) < (2^lanes)^n :=
    Nat.and_le_left.trans_lt (pack_lt _ hf')
  rw [← Nat.mod_eq_of_lt hx,← pack_get,pack,pack,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [land_stripe (((mem_range.mp hi).trans_le hn).trans_le
    (Nat.pow_le_pow_right (by decide) (show 17 ≤ k+1+(17-(k+1)) by omega))),
    ← pack,get_pack (mem_range.mp hi) _ hf',mul_right_comm]

private theorem floor_eq {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2^lanes) :
    floorPacked precision (pack (2^lanes) n f) (highMask lanes precision n) =
      pack (2^lanes) n (fun i => f i / scale) := by
  let x := floorPacked precision (pack (2^lanes) n f) (highMask lanes precision n)
  have hx : x < (2^lanes)^n := by
    rw [← pow_mul]
    apply (Nat.shiftRight_le ..).trans_lt
    apply Nat.and_lt_two_pow
    rw [highMask_eq_pack (by decide),pow_mul]
    exact pack_lt _ fun _ _ => Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  change x = _
  rw [← Nat.mod_eq_of_lt hx,← pack_get]
  unfold pack
  refine sum_congr rfl ?_
  intro i hi
  unfold x
  rw [get_rounded (by decide) (by decide) (mem_range.mp hi),get_pack (mem_range.mp hi) _ hf]
  rfl

theorem shrinkPass_eq {n : ℕ} (hn : n ≤ 2^17) (k u : ℕ) {f : ℕ → ℕ}
    (hf : ∀ i < n, f i ≤ scale) :
    shrinkPass n k u (pack (2^lanes) n f) =
      pack (2^lanes) n (fun i => if PackedNat.flag k i = 0 then f i else shrink u (f i)) := by
  have hbit (i : ℕ) : PackedNat.flag k i ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hfit (i : ℕ) (hi : i<n) : PackedNat.flag k i * f i * (scale-u) < 2^lanes :=
    (Nat.mul_le_mul (Nat.mul_le_mul (hbit _) (hf _ hi)) (Nat.sub_le _ _)).trans_lt (by decide +kernel)
  rw [shrinkPass,stripe_product hn _ _ hf,floor_eq hfit]
  refine Nat.sub_eq_of_eq_add ?_
  rw [pack,pack,pack,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← add_mul]
  split
  · next h => simp [h]
  · next h =>
    have hb := hbit i
    rw [show PackedNat.flag k i = 1 by omega,one_mul,shrink,Nat.sub_add_cancel (shrink_loss ..)]

def stripeRun (n u x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => shrinkPass n k (squares u k) (stripeRun n u x k)

theorem stripeRun_eq {n : ℕ} (hn : n ≤ 2^17) (u k : ℕ) {f : ℕ → ℕ}
    (hf : ∀ i < n, f i ≤ scale) :
    stripeRun n u (pack (2^lanes) n f) k =
      pack (2^lanes) n (fun i => binaryDecay u (f i) i k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stripeRun,ih,shrinkPass_eq hn _ _ (fun i hi => (binaryDecay_le ..).trans (hf i hi))]
    rfl

end
end Physical186.SourceCertificate.Jets
end

section
/-! Outward-rounded smooth law. Beyond the 52nd delay interval the
factorial bound on the renewal sequence costs at most one dyadic unit. -/

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Jets
open PackedNat
noncomputable section

def tiltSize (A : ℕ) := min N (52*A)

def tiltDigit (A : ℕ) (v : ℚ) (i : ℕ) : ℕ :=
  if i < tiltSize A then binaryDecay (decay v) (rhoDigit A i) i 17 else 1

noncomputable def tiltValue (A : ℕ) (v : ℚ) (i : ℕ) := (tiltDigit A v i:ℝ)/scale

theorem tiltDigit_le (A : ℕ) (v : ℚ) (i : ℕ) : tiltDigit A v i ≤ scale := by
  rw [tiltDigit]
  split
  · exact (binaryDecay_le ..).trans (rhoDigit_le A i)
  · exact scale_pos

theorem tiny_rho {A i : ℕ} (ha : 0 < A) (hi : 52*A ≤ i) :
    dickmanRho ((i:ℝ)/A) ≤ (1:ℝ)/scale := by
  have h := (renewalPrefix_antitone A ha hi).trans (renewalPrefix_factorial A ha 52)
  have hs : scale ≤ (52:ℕ).factorial := by decide +kernel
  refine (renewalPrefix_dickman_le A ha _).trans ?_
  refine le_trans ?_ (one_div_le_one_div_of_le (Nat.cast_pos.mpr scale_pos) (Nat.cast_le.mpr hs))
  rw [one_div]
  simpa only [Rat.cast_inv,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ) |>.mpr h)

theorem tiltValue_upper {A : ℕ} {θ : ℚ} (ha : 0 < A) (huA : A ≤ 68225) (ht : 0 ≤ θ) :
    Mixture.Upper N A (θ:ℝ) (tiltValue A (θ*trialMesh)) := by
  intro i hi
  rw [tiltValue,tiltDigit]
  split
  · have hq : 0 ≤ θ * trialMesh := mul_nonneg ht (Rat.cast_nonneg (K:=ℝ) |>.mp mesh_pos.le)
    have hb : i < 2^17 := hi.trans_le (by decide)
    have hu := binaryDecay_exp (rhoValue_le ha huA i) (decay_bound hq) (decay_le _) i 17
    rw [Nat.mod_eq_of_lt hb,Rat.cast_mul,mul_neg,mul_left_comm] at hu
    exact hu
  · next h =>
    have hx : Real.exp (-((θ:ℝ) * width i)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Rat.cast_nonneg.mpr ht) (width_nonneg _)))
    have hb : 52*A ≤ i := by unfold tiltSize at h; omega
    rw [Nat.cast_one]
    exact (mul_le_of_le_one_right (rho_nonneg _) hx).trans (tiny_rho ha hb)

def tiltedRow (A : ℕ) (v : ℚ) : Eval :=
  let n := tiltSize A
  let p := stripeRun n (decay v) (rhoRow A n) 17
  constantRow (append lanes n p (DickmanNat.rep lanes (N-n)))

private theorem withTail {n m : ℕ} (hn : n ≤ m) (f : ℕ → ℕ) :
    append lanes n (pack (2^lanes) n f) (DickmanNat.rep lanes (m-n)) =
      pack (2^lanes) m (fun i => if i < n then f i else 1) := by
  have he := append_pack lanes n (m-n) (fun i => if i < n then f i else 1)
  rw [Nat.add_sub_of_le hn] at he
  have h₁ : pack (2^lanes) n (fun i => if i<n then f i else 1) = pack (2^lanes) n f := by
    unfold pack
    exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
  have h₂ : pack (2^lanes) (m-n) (fun i => if n+i < n then f (n+i) else 1) =
      DickmanNat.rep lanes (m-n) := by
    have h := DickmanNat.rep_eq_pack (show 0 < lanes by decide) (m-n) 1
    rw [DickmanNat.pack_eq_packedNat,mul_one] at h
    simp [h]
  rw [h₁,h₂] at he
  exact he

theorem tiltedRow_valid {A : ℕ} (ha : 0 < A) (hu : A ≤ 68225) (v : ℚ) :
    Valid (normPoly N (tiltValue A v)) (tiltedRow A v) := by
  have ht : tiltSize A ≤ N := min_le_left ..
  unfold tiltedRow
  dsimp only
  rw [rhoRow_eq ha hu,stripeRun_eq (ht.trans (by decide)) _ _ (fun i _ => rhoDigit_le A i)]
  exact normPoly_valid (withTail ht _) (fun i _ => tiltDigit_le A v i)

end
end Physical186.SourceCertificate.Jets
end

section
/-! Pack a sequence of powers with rounded multiplication.
At a leaf, only the current and the following integer have to be retained. -/

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Jets
open PackedNat

def powerU (u x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => upMul (powerU u x i) u

def powerRun (u : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, x => (x,upMul x u)
  | d+1, n, x =>
    if n ≤ 1 then (x,upMul x u)
    else
      let l := n/2
      let p := powerRun u d l x
      let q := powerRun u d (n-l) p.2
      (append lanes l p.1 q.1,q.2)

theorem powerU_add (u x i k : ℕ) : powerU u (powerU u x i) k = powerU u x (i+k) := by
  induction k with
  | zero => simp [powerU]
  | succ k ih => rw [powerU,Nat.add_succ,ih,powerU]

theorem powerRun_eq {d n : ℕ} (hn : 0 < n) (ht : n ≤ 2^d) (x u : ℕ) :
    powerRun u d n x = (pack (2^lanes) n (powerU u x), powerU u x n) := by
  induction d generalizing n x with
  | zero =>
    rw [pow_zero] at ht
    simp [show n=1 by omega,powerRun,pack,powerU]
  | succ d ih =>
    rw [powerRun]
    split
    · simp [show n=1 by omega,pack,powerU]
    rw [pow_succ] at ht
    dsimp only
    rw [ih (by omega : 0<n/2) (by omega),ih (by omega : 0<n-n/2) (by omega)]
    dsimp only
    have h : powerU u (powerU u x (n/2)) = fun i => powerU u x (n/2+i) :=
      funext (powerU_add u x (n/2))
    rw [h,append_pack]
    simp only [Nat.add_sub_of_le (by omega : n/2 ≤ n)]

theorem powerU_le {u : ℕ} (hu : u ≤ scale) (x i : ℕ) : powerU u x i ≤ x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (upMul_le hu).trans ih

theorem powerU_mono {u : ℕ} (hu : scale ≤ u) (x : ℕ) : Monotone (powerU u x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [powerU,upMul]
  have hs := Nat.cast_pos (α := ℝ) |>.mpr scale_pos
  have h := DickmanNat.le_up (powerU u x n*u) scale scale_pos
  rw [Nat.cast_mul] at h
  have h' : (powerU u x n : ℝ) * (scale:ℝ) ≤ (powerU u x n : ℝ) * u :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)
  exact Nat.cast_le (α := ℝ) |>.mp (((le_div_iff₀ hs).mpr h').trans h)

theorem powerU_exp {x u : ℕ} {a t : ℝ} (hx : Real.exp a ≤ (x:ℝ)/scale)
    (hu : Real.exp t ≤ (u:ℝ)/scale) (i : ℕ) :
    Real.exp (a+(i:ℝ)*t) ≤ (powerU u x i:ℝ)/scale := by
  induction i with
  | zero => simpa [powerU] using hx
  | succ i ih =>
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc,Real.exp_add,powerU]
    exact (mul_le_mul ih hu (Real.exp_pos _).le ((Real.exp_pos _).le.trans ih)).trans
      (upMul_bound _ _)

end Physical186.SourceCertificate.Jets
end

section
/-! Directed Chernoff factors on the actual, unclipped source cells. The
exponential uses the original high endpoint from the source mask. -/

open PrimeGap186
namespace Physical186.SourceCertificate.Jets
open PackedNat

def firstRadial (b : Fin 6) (q d : ℕ) : ℕ :=
  match physicalSourceLowClipping b (physicalSourceComponentEndpoints b q).2 with
  | none => 0
  | some c => (⌊c/trialMesh⌋ - (d:ℤ) + 1).toNat

def endRadial (b : Fin 6) (q : ℕ) : ℕ :=
  match physicalSourceLowClipping b (physicalSourceComponentEndpoints b q).2 with
  | none => 0
  | some _ =>
    if q < physicalSourceRowCount b then
      let top := if b.val < 2 then 98263 else if b.val < 4 then 89524 else 89914
      min (top+1) (⌊(physicalSourceGroup b).upperRadius/trialMesh⌋+1).toNat
    else 0

def radialLength (b : Fin 6) (q d : ℕ) : ℕ := endRadial b q - firstRadial b q d

def radialExponent (b : Fin 6) (q d r : ℕ) : ℚ :=
  let P := physicalSourceGroup b
  physicalSourceTheta b q * (((r:ℚ)+d)*trialMesh +
    (P.order-1)*(physicalSourceComponentEndpoints b q).2-P.threshold)

def radialStart (b : Fin 6) (q d : ℕ) := expBound (radialExponent b q d (firstRadial b q d))

def radialRatio (b : Fin 6) (q : ℕ) := expBound (physicalSourceTheta b q * trialMesh)

def radialSeries (b : Fin 6) (q d : ℕ) :=
  powerRun (radialRatio b q) 17 (radialLength b q d) (radialStart b q d)

def radialInput (b : Fin 6) (q d : ℕ) :=
  if radialLength b q d = 0 then 0 else
    (radialSeries b q d).1 <<< (lanes*firstRadial b q d)

def radialWeight (b : Fin 6) (q d r : ℕ) : ℚ :=
  (get lanes (radialInput b q d) r:ℚ)/scale

def radialCheck (b : Fin 6) (q d : ℕ) : Bool :=
  decide (radialLength b q d ≤ 2^17 ∧
    radialExponent b q d (firstRadial b q d) < 2^96 ∧
    physicalSourceTheta b q * trialMesh < 2^96 ∧
    scale ≤ radialRatio b q ∧ (radialSeries b q d).2 < 2^245)

variable {b : Fin 6} {q d r : ℕ}

theorem lowMask_eq (hk : physicalSourceComponentKind b q = 0) (d r : ℕ) :
    physicalSourceRadialMask b q d r =
      if firstRadial b q d ≤ r ∧ r < endRadial b q then 1 else 0 := by
  simp only [physicalSourceRadialMask,hk,ite_true,firstRadial,endRadial]
  cases h : physicalSourceLowClipping b (physicalSourceComponentEndpoints b q).2 with
  | none => simp
  | some c =>
    simp only
    split_ifs <;> first | rfl | omega

theorem lowRadial_eq (hk : physicalSourceComponentKind b q = 0) (d r : ℕ) :
    lowRadial b q d r =
      if firstRadial b q d ≤ r ∧ r < endRadial b q then
        Real.exp (radialExponent b q d r:ℝ) else 0 := by
  rw [lowRadial]
  simp only [lowMask_eq hk,radialExponent,rate,cutHi,Rat.cast_mul,Rat.cast_add,
    Rat.cast_natCast,Rat.cast_sub,Rat.cast_one]
  split <;> simp

private theorem pack_beyond {n w : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^w)
    {i : ℕ} (hi : n ≤ i) : PackedNat.get w (pack (2^w) n f) i = 0 := by
  rw [get_eq_div_mod,Nat.div_eq_of_lt ((pack_lt _ h).trans_le
    (Nat.pow_le_pow_right (Nat.two_pow_pos w) hi)),Nat.zero_mod]

theorem radial_get (hc : radialCheck b q d = true) (r : ℕ) :
    get lanes (radialInput b q d) r =
      if firstRadial b q d ≤ r ∧ r < endRadial b q then
        powerU (radialRatio b q) (radialStart b q d) (r-firstRadial b q d) else 0 := by
  obtain ⟨hlen,_,_,hu,hmax⟩ := of_decide_eq_true hc
  rw [radialInput]
  split
  · next h =>
    rw [radialLength] at h
    rw [ite_eq_right (by omega)]
    simp [PackedNat.get]
  · next h =>
    have he := powerRun_eq (Nat.pos_of_ne_zero h) hlen (radialStart b q d) (radialRatio b q)
    rw [radialSeries,he] at hmax
    have hf (i : ℕ) (hi : i < radialLength b q d) :
        powerU (radialRatio b q) (radialStart b q d) i < 2^lanes :=
      ((powerU_mono hu _ hi.le).trans_lt hmax).trans (Nat.pow_lt_pow_right (by decide) (by decide))
    rw [radialSeries,he,get_shifted]
    split_ifs with h₁ h₂
    · exact get_pack (by unfold radialLength; omega) _ hf
    · exact pack_beyond hf (by unfold radialLength; omega)
    · omega
    · rfl

theorem radialWeight_bound (hk : physicalSourceComponentKind b q = 0)
    (hc : radialCheck b q d = true) (r : ℕ) : lowRadial b q d r ≤ (radialWeight b q d r:ℝ) := by
  obtain ⟨_,h₀,h₁,_,_⟩ := of_decide_eq_true hc
  rw [lowRadial_eq hk,radialWeight,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,radial_get hc]
  split
  · next h =>
    have he : (radialExponent b q d r:ℝ) =
        (radialExponent b q d (firstRadial b q d):ℝ) +
        ((r-firstRadial b q d:ℕ):ℝ) * ((physicalSourceTheta b q * trialMesh:ℚ):ℝ) := by
      rw [Nat.cast_sub h.1]
      unfold radialExponent
      push_cast
      ring
    rw [he]
    exact powerU_exp (expBound_le h₀) (expBound_le h₁) _
  · simp

end Physical186.SourceCertificate.Jets
end

section
/-! Complete kernels for the tilted count and the tilted designated count. -/

open PrimeGap186 Finset Polynomial
namespace Physical186.SourceCertificate.Jets
open PackedNat
noncomputable section

def firstBin (b : Fin 6) (q : ℕ) : ℕ :=
  (⌊(physicalSourceComponentEndpoints b q).1 / trialMesh⌋:ℤ).toNat

def lastBin (b : Fin 6) (q : ℕ) : ℕ :=
  (⌈(physicalSourceComponentEndpoints b q).2 / trialMesh⌉:ℤ).toNat

def lowStep (b : Fin 6) (q : ℕ) := physicalSourceTheta b q * trialMesh

def layerCount (A : ℕ) : ℕ := (N-1)/A + 1
def exactOrder (A : ℕ) := min 32 ((N-1)/A)
def tailDepth (A : ℕ) := if (N-1)/A ≤ 32 then 0 else Nat.log2 ((N-1)/A - 32) + 1

def lowReady (b : Fin 6) (q : ℕ) : Bool :=
  let A := firstBin b q
  let B := lastBin b q
  decide (0 < A ∧ A ≤ B ∧ B ≤ hardCap b ∧
    (A:ℚ)*trialMesh ≤ (physicalSourceComponentEndpoints b q).1 ∧
    (physicalSourceComponentEndpoints b q).2 ≤ (B:ℚ)*trialMesh ∧
    N ≤ layerCount A * A ∧ layerCount A ≤ exactOrder A + 2^tailDepth A)

def markFactor (A B : ℕ) (e : Fin 2) := if e = 0 then identity else recipRow A B

def lowEval (b : Fin 6) (q : ℕ) (e : Fin 2) :=
  let A := firstBin b q
  let B := lastBin b q
  let y := tiltedRow A (lowStep b q)
  let f := background (recipRow A (hardCap b)) e (exactOrder A) (tailDepth A)
  times (times y (markFactor A B e)) f

def lowInput (b : Fin 6) (q : ℕ) (e : Fin 2) :=
  raw (e.val*firstBin b q) (lowEval b q e)

variable {b : Fin 6} {q : ℕ}

theorem markFactor_valid {A B : ℕ} (ha : 0 < A) (hab : A ≤ B) (hb : B ≤ N) (e : Fin 2) :
    Valid (recipPoly A B ^ e.val) (markFactor A B e) := by
  fin_cases e
  · simpa [markFactor] using identity_valid
  · simpa [markFactor] using recipRow_valid ha hab hb

theorem lowEval_valid (h : lowReady b q = true) (e : Fin 2) :
    let A := firstBin b q
    let B := lastBin b q
    let g := tiltValue A (lowStep b q)
    Valid (normLow N A B (hardCap b) g e (exactOrder A) (tailDepth A)) (lowEval b q e) := by
  obtain ⟨ha,hab,hb,_⟩ := of_decide_eq_true h
  have hu := hard_small b
  have hm : hardCap b ≤ N := hu.trans (by decide)
  have hy := tiltedRow_valid ha (hab.trans (hb.trans hu)) (lowStep b q)
  have hw := markFactor_valid ha hab (hb.trans hm) e
  have hf := background_valid (recipRow_valid ha (hab.trans hb) hm) e
    (show exactOrder (firstBin b q) ≤ 62 from (min_le_left ..).trans (by decide)) (tailDepth (firstBin b q))
  exact (hy.times hw).times hf

theorem aligned_low (hk : physicalSourceComponentKind b q = 0) (h : lowReady b q = true) :
    let A := firstBin b q
    let B := lastBin b q
    LowInput b q N A B (layerCount A) (tiltValue A (lowStep b q)) := by
  obtain ⟨ha,hab,hb,hx,hy,hm,_⟩ := of_decide_eq_true h
  refine ⟨ha,hab,hb,?_,?_,tiltValue_upper ha (hab.trans (hb.trans (hard_small b))) (Rat.cast_nonneg (K:=ℝ) |>.mp (low_pos hk).2),hm⟩
  · exact_mod_cast (by simpa [width,cutLo] using (Rat.cast_le (K:=ℝ) |>.mpr hx) :
      width (firstBin b q) ≤ cutLo b q)
  · simpa [width,cutHi] using (Rat.cast_le (K:=ℝ) |>.mpr hy)

theorem lowInput_bound (hk : physicalSourceComponentKind b q = 0) (h : lowReady b q = true)
    (hc : ∀ e, check (lowEval b q e) = true) {j : ℕ} (hj : j < N) :
    (lowBase b q j ≤ weight (lowInput b q 0) j ∧ lowWitness b q j ≤ weight (lowInput b q 1) j) ∧
      ∀ e, get lanes (lowInput b q e) j ≤ 2*scale := by
  obtain ⟨_,_,_,_,_,_,ht⟩ := of_decide_eq_true h
  obtain ⟨h₀,h₁⟩ := low_positive_le hk (aligned_low hk h) ht hj
  rw [low_eq] at h₀ h₁
  have h0 := physical_bound h₀ (lowEval_valid h 0) (hc 0) (low_support _ _ _ _ _ _ _ _) hj
  have h1 := physical_bound h₁ (lowEval_valid h 1) (hc 1) (low_support _ _ _ _ _ _ _ _) hj
  refine ⟨⟨h0.1,h1.1⟩,?_⟩
  intro e
  fin_cases e
  · exact h0.2
  · exact h1.2

theorem lowInput_transfer (hk : physicalSourceComponentKind b q = 0) (h : lowReady b q = true)
    (hc : ∀ e, check (lowEval b q e) = true) :
    (∀ j < N, lowBase b q j ≤ weight (lowInput b q 0) j ∧ lowWitness b q j ≤ weight (lowInput b q 1) j) ∧
    (∀ e, ∀ j < N, get lanes (lowInput b q e) j ≤ 2*scale) :=
  ⟨fun _ hj => (lowInput_bound hk h hc hj).1, fun e _ hj => (lowInput_bound hk h hc hj).2 e⟩

end
end Physical186.SourceCertificate.Jets
end

section
open PrimeGap186
namespace Physical186.SourceCertificate.Jets

set_option maxRecDepth 65536 in
set_option maxHeartbeats 9000000 in
theorem all_low_ready (b : Fin 6) (q : ℕ) (hk : physicalSourceComponentKind b q = 0) :
    lowReady b q = true := by
  have hq : q < physicalSourceLowCount b := by
    unfold physicalSourceComponentKind at hk
    split_ifs at hk
    omega
  have h : ∀ i, ∀ j : Fin (physicalSourceLowCount i), lowReady i j.val = true := by decide +kernel
  exact h b ⟨q,hq⟩

end Physical186.SourceCertificate.Jets
end

section
/-! Integer checks of the exact radial windows of all 61 low rows. -/
open PrimeGap186
namespace Physical186.SourceCertificate.Jets

def radialTest (b : Fin 6) (q : ℕ) : Bool :=
  radialCheck b q (if b.val < 2 then 40 else 39)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 9000000 in
theorem radial0 : ∀ q : Fin 10, radialTest 0 q.val = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 9000000 in
theorem radial1 : ∀ q : Fin 22, radialTest 1 q.val = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 9000000 in
theorem radial2 : ∀ q : Fin 5, radialTest 2 q.val = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 9000000 in
theorem radial3 : ∀ q : Fin 7, radialTest 3 q.val = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 9000000 in
theorem radial4 : ∀ q : Fin 6, radialTest 4 q.val = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 9000000 in
theorem radial5 : ∀ q : Fin 11, radialTest 5 q.val = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 9000000 in
theorem all_radial (b : Fin 6) (q : ℕ) (hk : physicalSourceComponentKind b q = 0) :
    radialTest b q = true := by
  have hq : q < physicalSourceLowCount b := by
    unfold physicalSourceComponentKind at hk
    split_ifs at hk
    omega
  fin_cases b
  · exact radial0 ⟨q,hq⟩
  · exact radial1 ⟨q,hq⟩
  · exact radial2 ⟨q,hq⟩
  · exact radial3 ⟨q,hq⟩
  · exact radial4 ⟨q,hq⟩
  · exact radial5 ⟨q,hq⟩

end Physical186.SourceCertificate.Jets
end

section
/-! Symbolic gate arithmetic. A monomial counts plain factors separately
and keeps a short sorted list of marked or angular factors. -/

open Polynomial
namespace Physical186.SourceCertificate.Symbols

abbrev Point := ℕ × ℕ
abbrev Word := ℕ × ℕ × List Point
abbrev Term := Word × ℕ
abbrev Poly := List Term
abbrev Table := ℕ → ℕ → ℝ[X]

def number (a : Point) : ℕ := a.1*4+a.2

def letter (e k : ℕ) : Word :=
  if e=0 ∧ k=0 then (1,1,[]) else (1 <<< (6*number (e,k)),0,[(e,k)])

def merge (x y : Word) : Word :=
  (x.1+y.1,x.2.1+y.2.1,List.insertionSort (fun a b => number a ≤ number b) (x.2.2++y.2.2))

/-- Merge equal monomials, using the additive integer key to order them.
The full word comparison also covers collisions of the keys. -/
def blend : ℕ → Poly → Poly → Poly
  | 0, p, q => p++q
  | _+1, [], q => q
  | _+1, p, [] => p
  | n+1, x::p, y::q =>
    if x.1.1 < y.1.1 then x::blend n p (y::q)
    else if y.1.1 < x.1.1 then y::blend n (x::p) q
    else if x.1 = y.1 then (x.1,x.2+y.2)::blend n p q
    else x::blend n p (y::q)

def add (p q : Poly) := blend 2048 p q

def scale (c : ℕ) (p : Poly) : Poly :=
  if c=0 then [] else p.map (fun t => (t.1,c*t.2))

def factor (m : Term) (p : Poly) : Poly :=
  p.map (fun t => (merge m.1 t.1,m.2*t.2))

def mul : Poly → Poly → Poly
  | [], _ => []
  | t::ts, b => add (factor t b) (mul ts b)

def unit : Poly := [((0,0,[]),1)]
def atom (e k : ℕ) : Poly := [(letter e k,1)]

def pow (p : Poly) : ℕ → Poly
  | 0 => unit
  | n+1 => mul p (pow p n)

def normal (p : Poly) : Poly := p

noncomputable section
variable (P : Table)

def word (x : Word) := P 0 0 ^ x.2.1 * (x.2.2.map (fun i => P i.1 i.2)).prod

def term (m : Term) := C (m.2:ℝ) * word P m.1

def eval (p : Poly) := (p.map (term P)).sum

theorem eval_nil : eval P [] = 0 := rfl
theorem eval_cons (t : Term) (p : Poly) : eval P (t::p) = term P t + eval P p := by
  simp only [eval,List.map_cons,List.sum_cons]

theorem word_merge (x y : Word) : word P (merge x y) = word P x * word P y := by
  have hp : (merge x y).2.2.Perm (x.2.2++y.2.2) := List.perm_insertionSort _ _
  rw [word,(hp.map _).prod_eq,List.map_append,List.prod_append]
  simp only [merge,pow_add,word]
  ring

theorem eval_blend (n : ℕ) (p q : Poly) :
    eval P (blend n p q) = eval P p + eval P q := by
  induction n generalizing p q with
  | zero => simp only [blend,eval,List.map_append,List.sum_append]
  | succ n ih =>
    cases p with
    | nil => rw [blend,eval_nil,zero_add]
    | cons x p =>
      cases q with
      | nil => simp [blend,eval_nil]
      | cons y q =>
        rw [blend]
        split_ifs with hx hy h
        · rw [eval_cons,ih,eval_cons _ x,add_assoc]
        · rw [eval_cons,ih,eval_cons _ y,add_left_comm]
        · rw [eval_cons,ih,eval_cons,eval_cons]
          simp only [term,h,Nat.cast_add,map_add,add_mul]
          ac_rfl
        · rw [eval_cons,ih,eval_cons _ x,add_assoc]

theorem eval_add (p q : Poly) : eval P (add p q) = eval P p + eval P q :=
  eval_blend P _ _ _

theorem eval_scale (c : ℕ) (p : Poly) :
    eval P (scale c p) = C (c:ℝ) * eval P p := by
  unfold scale
  split_ifs with h
  · simp [h,eval_nil]
  · induction p with
    | nil => simp [eval_nil]
    | cons t ts ih =>
      rw [List.map_cons,eval_cons,ih,eval_cons,mul_add]
      simp only [term,Nat.cast_mul,map_mul,mul_assoc]

theorem eval_factor (m : Term) (p : Poly) :
    eval P (factor m p) = term P m * eval P p := by
  induction p with
  | nil => simp [factor,eval_nil]
  | cons t ts ih =>
    unfold factor at *
    rw [List.map_cons,eval_cons,ih,eval_cons,mul_add]
    simp only [term,Nat.cast_mul,map_mul,word_merge]
    ring

theorem eval_mul (p q : Poly) : eval P (mul p q) = eval P p * eval P q := by
  induction p with
  | nil => rw [mul,eval_nil,zero_mul]
  | cons t ts ih => rw [mul,eval_add,eval_factor,ih,eval_cons,add_mul]

theorem eval_unit : eval P unit = 1 := by
  simp [unit,eval,term,word]

theorem eval_pow (p : Poly) (n : ℕ) : eval P (pow p n) = eval P p ^ n := by
  induction n with
  | zero => rw [pow,eval_unit,pow_zero]
  | succ n ih => rw [pow,eval_mul,ih,pow_succ']

theorem eval_atom (e k : ℕ) : eval P (atom e k) = P e k := by
  by_cases h : e=0 ∧ k=0
  · simp [h.1,h.2,atom,eval,term,word,letter]
  · simp [atom,eval,term,word,letter,h]

theorem eval_normal (p : Poly) : eval P (normal p) = eval P p := rfl

end
end Physical186.SourceCertificate.Symbols
end

section
/-! Support-aware identities preserve all coefficients even when the input
series of a product have been truncated at different upper endpoints. -/

open Polynomial Finset
namespace Physical186.SourceCertificate.Symbols

private theorem mul_agree {l r n : ℕ} {a b A B : ℝ[X]}
    (ha : Agree (l+n) (X^l*a) A) (hb : Agree (r+n) (X^r*b) B) :
    Agree (l+r+n) (X^(l+r)*(a*b)) (A*B) := by
  intro i hi
  rw [pow_add,mul_mul_mul_comm,coeff_mul,coeff_mul]
  apply sum_congr rfl
  rintro ⟨u,v⟩ huv
  have he : u+v=i := mem_antidiagonal.mp huv
  change (X^l*a).coeff u * (X^r*b).coeff v = A.coeff u * B.coeff v
  by_cases hu : l ≤ u
  · rw [← hb v (by omega)]
    by_cases hv : r ≤ v
    · rw [ha u (by omega)]
    · rw [coeff_X_pow_mul' b,ite_eq_right hv,mul_zero,mul_zero]
  · rw [← ha u (by omega),coeff_X_pow_mul' a,ite_eq_right hu,zero_mul,zero_mul]

structure Slot where
  offset : ℕ
  length : ℕ
  support : Poly
  deriving DecidableEq

def Slot.empty : Slot := ⟨0,0,[]⟩
def start (a : RankAtom) : Slot := ⟨a.offset,a.length,atom a.power a.channel⟩

def plus (n : ℕ) (s t : Slot) : Slot := ⟨s.offset,n,add s.support t.support⟩
def times (n : ℕ) (s t : Slot) : Slot :=
  ⟨s.offset+t.offset,n,mul s.support t.support⟩
def scal (c : ℕ) (s : Slot) : Slot := ⟨s.offset,s.length,scale c s.support⟩
def move (l : ℕ) (s : Slot) : Slot := ⟨s.offset-l,l+s.length,s.support⟩

def Holds (P : Table) (s : Slot) (a : ℝ[X]) :=
  Agree (s.offset+s.length) (X^s.offset*a) (eval P s.support)

variable {P : Table} {s t : Slot} {a b : ℝ[X]}

theorem Holds.empty (a : ℝ[X]) : Holds P Slot.empty a := by
  intro i hi
  simp [Slot.empty] at hi

theorem Holds.plus {n : ℕ} (ha : Holds P s a) (hb : Holds P t b)
    (hc : n ≤ s.length ∧ n ≤ t.length ∧ s.offset=t.offset) :
    Holds P (Symbols.plus n s t) (a+b) := by
  rcases hc with ⟨hn,hm,he⟩
  simp only [Holds,Symbols.plus,mul_add,eval_add]
  exact (Agree.restrict ha (Nat.add_le_add_left hn _)).add
    (by rw [he]; exact Agree.restrict hb (Nat.add_le_add_left hm _))

theorem Holds.times {n : ℕ} (ha : Holds P s a) (hb : Holds P t b)
    (hc : n ≤ s.length ∧ n ≤ t.length) :
    Holds P (Symbols.times n s t) (a*b) := by
  simp only [Holds,Symbols.times,eval_mul]
  exact mul_agree (Agree.restrict ha (Nat.add_le_add_left hc.1 _))
    (Agree.restrict hb (Nat.add_le_add_left hc.2 _))

theorem Holds.scal (ha : Holds P s a) (c : ℕ) :
    Holds P (Symbols.scal c s) (C (c:ℝ)*a) := by
  simp only [Holds,Symbols.scal,eval_scale]
  rw [mul_left_comm]
  exact Agree.scale ha _

theorem Holds.move (ha : Holds P s a) {l : ℕ} (hl : l ≤ s.offset) :
    Holds P (Symbols.move l s) (X^l*a) := by
  simp only [Holds,Symbols.move,← mul_assoc,← pow_add,← Nat.add_assoc,Nat.sub_add_cancel hl]
  exact ha

end Physical186.SourceCertificate.Symbols
end

section
/-! A small exact checker of relative references and symbolic gate labels.
All index arithmetic is intrinsic to each circuit. -/

open Polynomial Finset
namespace Physical186.SourceCertificate.Symbols

def input (a : List RankAtom) (i : ℕ) := (a.map start).getD i Slot.empty
def pick (s : List Slot) (i : ℕ) := s.getD i Slot.empty

def step (a : List RankAtom) (s : List Slot) : Gate → Slot
  | .input i => input a i
  | .add n i j => plus n (pick s i) (pick s j)
  | .mul n i j => times n (pick s i) (pick s j)
  | .scale c i => scal c (pick s i)
  | .shift l i => move l (pick s i)

def fits (s : List Slot) : Gate → Bool
  | .input _ => true
  | .add n i j =>
    let x := pick s i
    let y := pick s j
    decide (n ≤ x.length ∧ n ≤ y.length ∧ x.offset=y.offset)
  | .mul n i j =>
    decide (n ≤ (pick s i).length ∧ n ≤ (pick s j).length)
  | .scale _ _ => true
  | .shift l i => decide (l ≤ (pick s i).offset)

def run (a : List RankAtom) : List Gate → List Slot → Bool → Bool × List Slot
  | [], s, ok => (ok,s)
  | g::gs, s, ok => run a gs (step a s g::s) (ok && fits s g)

variable {P : Table} {a : List RankAtom} {A : ℕ → ℝ[X]}
  {s : List Slot} {v : List ℝ[X]} {gs : List Gate} {ok : Bool}

theorem holds_get (h : List.Forall₂ (Holds P) s v) (i : ℕ) :
    Holds P (pick s i) (v.getD i 0) := by
  induction h generalizing i with
  | nil => exact Holds.empty _
  | cons hh _ ih =>
    cases i with
    | zero => exact hh
    | succ i => exact ih i

theorem holds_step (ha : ∀ i, Holds P (input a i) (A i))
    (hs : List.Forall₂ (Holds P) s v) {g : Gate} (hg : fits s g = true) :
    Holds P (step a s g) (g.form A v) := by
  cases g with
  | input i => exact ha i
  | add n i j => exact (holds_get hs i).plus (holds_get hs j) (of_decide_eq_true hg)
  | mul n i j => exact (holds_get hs i).times (holds_get hs j) (of_decide_eq_true hg)
  | scale c i => exact (holds_get hs i).scal c
  | shift l i => exact (holds_get hs i).move (of_decide_eq_true hg)

private theorem run_ok (h : (run a gs s ok).1 = true) : ok = true := by
  induction gs generalizing s ok with
  | nil => exact h
  | cons g gs ih => exact (Bool.and_eq_true_iff.mp (ih h)).1

theorem run_holds (ha : ∀ i, Holds P (input a i) (A i))
    (hs : List.Forall₂ (Holds P) s v) (hc : (run a gs s ok).1 = true) :
    List.Forall₂ (Holds P) (run a gs s ok).2 (expressions A gs v) := by
  induction gs generalizing s v ok with
  | nil => exact hs
  | cons g gs ih =>
    rw [run] at hc
    have h := (Bool.and_eq_true_iff.mp (run_ok hc)).2
    exact ih (.cons (holds_step ha hs h) hs) hc

def matchesAt (s : List Slot) (i l n : ℕ) (t : Poly) : Bool :=
  let x := pick s i
  decide (x.offset=l ∧ x.length=n ∧ normal x.support=normal t)

def verify (a : List RankAtom) (gs : List Gate) (i l n : ℕ) (t : Poly) : Bool :=
  let (ok,s) := run a gs [] true
  ok && matchesAt s i l n t

theorem verify_agree (ha : ∀ i, Holds P (input a i) (A i)) {i l n : ℕ} {t : Poly}
    (h : verify a gs i l n t = true) :
    Agree (l+n) (X^l * expressionRegister A gs i) (eval P t) := by
  simp only [verify,Bool.and_eq_true,matchesAt,decide_eq_true_eq] at h
  obtain ⟨hc,hl,hn,he⟩ := h
  have hv := congrArg (eval P) he
  rw [eval_normal,eval_normal] at hv
  rw [← hl,← hn,← hv]
  exact holds_get (run_holds ha .nil hc) i

end Physical186.SourceCertificate.Symbols
end

section
/-! Symbol evaluation at a fixed radius only depends on that input initial segment. -/

open Polynomial
namespace Physical186.SourceCertificate
noncomputable section

theorem Agree.refl (n : ℕ) (P : ℝ[X]) : Agree n P P := fun _ _ => rfl
theorem Agree.symm {n : ℕ} {P Q : ℝ[X]} (h : Agree n P Q) : Agree n Q P :=
  fun i hi => (h i hi).symm

theorem Agree.pow {n : ℕ} {P Q : ℝ[X]} (h : Agree n P Q) (k : ℕ) :
    Agree n (P^k) (Q^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact Agree.refl n _
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul h

namespace Symbols

variable {n : ℕ} {A B : Table}

theorem word_agree (h : ∀ e k, Agree n (A e k) (B e k)) (x : Word) :
    Agree n (word A x) (word B x) := by
  apply ((h 0 0).pow x.2.1).mul
  induction x.2.2 with
  | nil => exact Agree.refl n _
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (h a.1 a.2).mul ih

theorem eval_agree (h : ∀ e k, Agree n (A e k) (B e k)) (p : Poly) :
    Agree n (eval A p) (eval B p) := by
  induction p with
  | nil => exact Agree.refl n 0
  | cons t ts ih =>
    rw [eval_cons,eval_cons]
    exact ((word_agree h t.1).scale t.2).add ih

end Symbols
end
end Physical186.SourceCertificate
end

section
/-! At most 2^17 slots, each below 2^(208+251), fit below the two
guard bits needed when the final radial weights are rounded outwards. -/

open PrimeGap186 Finset
namespace Physical186.SourceCertificate.Symbols
open PackedNat


theorem digitSum_mul_lt {x y n : ℕ} (hn : n ≤ 2^17)
    (hx : ∀ i<n, get lanes x i < 2^208) (hy : ∀ i<n, get lanes y i < 2^251) :
    digitSum lanes (mixedHadamard lanes n 208 251 x y) < 2^479 := by
  have hm : (∑ i ∈ range n, get lanes x i * get lanes y i) < 2^479 := by
    calc
      _ ≤ ∑ _ ∈ range n, 2^459 := by
        refine sum_le_sum fun i hi => ?_
        exact (Nat.mul_le_mul (hx i (mem_range.mp hi)).le
          (hy i (mem_range.mp hi)).le).trans (by decide +kernel)
      _ = n*2^459 := by simp
      _ ≤ 2^17*2^459 := Nat.mul_le_mul_right _ hn
      _ < _ := by decide +kernel
  rw [mixedHadamard_eq (by decide) (by decide) hx hy,digitSum_pack _
    (hm.trans_le (by decide +kernel : 2^479 ≤ 2^lanes-1))]
  exact hm

theorem multiplyWeight_mass {len first cap stride f : ℕ} (s : Fin 3) (u v : Basis)
    (hn : first+len ≤ N) (ht : stride ≤ 2^10) (hf : ∀ i<len, get lanes f i < 2^251)
    (err : ℕ) :
    let z := multiplyWeight lanes len f err (rawFaceWeight first len cap stride s u v)
    z.positiveMass < 2^479 ∧ z.negativeMass < 2^479 := by
  have hl : len ≤ 2^17 := (Nat.le_add_left len first).trans (hn.trans (by decide))
  have h := rawFaceWeight_room (cap:=cap) s u v hn ht
  exact ⟨digitSum_mul_lt hl (fun i hi => (h i hi).1) hf,
    digitSum_mul_lt hl (fun i hi => (h i hi).2) hf⟩

end Physical186.SourceCertificate.Symbols
end
