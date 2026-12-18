import Conjectures.Cuts.Refute016230c29297ba26ae38ce65.PrimeGap186.JetRowsCore
import Conjectures.Cuts.Refute016230c29297ba26ae38ce65.PrimeGap186.SourceArithmeticCore
import Conjectures.Cuts.Refute016230c29297ba26ae38ce65.PrimeGap186.SourcePackedCore
import Conjectures.Cuts.Refute016230c29297ba26ae38ce65.PrimeGap186.SourceReaders
import Conjectures.Cuts.Refute016230c29297ba26ae38ce65.PrimeGap186.GridCore

section
section
open Finset Polynomial
namespace Physical186.Coarse
open PackedNat SourceCertificate
noncomputable section

def weightColumn (w n : ℕ) (z : SignedWeight) : ℤ[X] :=
  finiteColumn n (fun i => (get w z.positiveReversed i:ℤ)-get w z.negativeReversed i)

def priceCoefficient (w n orig : ℕ) (z : SignedWeight) (j : ℕ) : ℤ :=
  if 16*j≤orig+n-1 then
    (weightColumn w n z*kernelNumerPoly4).coeff (orig+n-1-16*j)
  else 0

private theorem coeffMono (p : ℤ[X]) (v t : ℕ) (c : ℤ) :
    (monomial v c * p).coeff t = if v≤t then c*p.coeff (t-v) else 0 := by
  rw [←C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  split <;> simp_all

private theorem coeffColumnMul (n : ℕ) (a : ℕ → ℤ) (k : ℤ[X]) (i : ℕ) :
    (finiteColumn n a*k).coeff i =
      ∑ j ∈ range n, (if j ≤ i then a j*k.coeff (i-j) else 0) := by
  rw [finiteColumn,sum_mul,finsetSum_coeff]
  exact sum_congr rfl fun j _ => coeffMono _ _ _ _

theorem priceCoefficient_sum {n : ℕ} (hn : 0<n) (w orig : ℕ) (z : SignedWeight) (j : ℕ) :
    priceCoefficient w n orig z j =
      ∑ i ∈ range n, if 16*j≤orig+i then
        ((get w z.positiveReversed (n-1-i):ℤ)-get w z.negativeReversed (n-1-i))*
          kernelNumerPoly4.coeff (orig+i-16*j)
      else 0 := by
  unfold priceCoefficient
  split
  · rename_i hj
    rw [weightColumn,coeffColumnMul,←sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have hf : n-1-i≤orig+n-1-16*j ↔ 16*j≤orig+i := by omega
    simp only [hf,show orig+n-1-16*j-(n-1-i)=orig+i-16*j by omega]
  · rename_i hj
    symm
    refine sum_eq_zero fun i hi => ite_eq_right ?_
    have hi' := mem_range.mp hi
    omega

private theorem coeffRestore (b : ℂ[X]) (t : ℕ) :
    (C (16:ℂ)⁻¹*massKernel4*expand ℂ 16 b).coeff t =
      ∑ j ∈ b.support, if 16*j ≤ t then
        ((kernelNumerPoly4.coeff (t-16*j):ℤ):ℂ) / (2:ℂ)^300 * b.coeff j
      else 0 := by
  have hb : expand ℂ 16 b = ∑ j ∈ b.support,monomial (16*j) (b.coeff j) := by
    conv_lhs => arg 2; rw [←sum_monomial_eq b]
    simp only [sum_def,map_sum,expand_monomial,Nat.mul_comm]
  have hk : C (16:ℂ)⁻¹*massKernel4 =
      C ((2:ℂ)^300)⁻¹*kernelNumerPoly4.map (Int.castRingHom ℂ) := by
    have hs : (16:ℂ)⁻¹*((2:ℂ)⁻¹)^296 = ((2:ℂ)^300)⁻¹ := by
      rw [show (16:ℂ)=(2:ℂ)^4 by norm_num,inv_pow,←mul_inv,←pow_add]
    exact (by rw [massKernel4_eq,←mul_assoc,←map_pow,←map_mul,hs])
  rw [hb,hk,mul_sum,finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [←C_mul_X_pow_eq_monomial,←mul_assoc,coeff_mul_X_pow']
  split
  · rw [coeff_mul_C,coeff_C_mul,coeff_map]
    rw [show Int.castRingHom ℂ (kernelNumerPoly4.coeff (t-16*j)) =
      (kernelNumerPoly4.coeff (t-16*j):ℂ) from rfl]
    simp only [div_eq_mul_inv]
    ring
  · rfl

theorem pricePairWeightAt {n : ℕ} (hn : 0<n) (w c orig : ℕ)
    (z : SignedWeight) (b : ℂ[X]) :
    (∑ i : Fin n, (weightAt w c n z i:ℂ) *
      (C (16:ℂ)⁻¹*massKernel4*expand ℂ 16 b).coeff (orig+i.val)) =
      ∑ j ∈ b.support, (priceCoefficient w n orig z j:ℂ) / (2:ℂ)^(c+300) * b.coeff j := by
  simp only [coeffRestore,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [priceCoefficient_sum hn]
  push_cast
  simp only [weightAt,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_pow,
    Complex.ofReal_ofNat,sum_div,sum_mul]
  let value (i : ℕ) : ℂ :=
    (((get w z.positiveReversed (n-1-i):ℂ)-get w z.negativeReversed (n-1-i))/2^c) *
      (if 16*j≤orig+i then (kernelNumerPoly4.coeff (orig+i-16*j):ℂ)/2^300*b.coeff j else 0)
  change (∑ i : Fin n,value i.val) = _
  rw [Fin.sum_univ_eq_sum_range value]
  unfold value
  refine sum_congr rfl fun i _ => ?_
  split
  · simp only [div_eq_mul_inv,pow_add,mul_inv_rev]
    ring
  · simp only [div_eq_mul_inv,zero_mul,mul_zero]

theorem WeightSound.priceDigitsBound {w c n : ℕ} {z : SignedWeight} {W : Fin n → ℝ}
    (hz : WeightSound w c n W z) (hM : z.positiveMass+z.negativeMass≤2^334)
    (i : ℕ) (hi : i<n) :
    ((get w z.positiveReversed i:ℤ)-get w z.negativeReversed i).natAbs≤2^334 := by
  have hpos := (single_le_sum (f := fun j => get w z.positiveReversed j)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans hz.positiveMass
  have hneg := (single_le_sum (f := fun j => get w z.negativeReversed j)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans hz.negativeMass
  rw [sub_eq_add_neg]
  exact (Int.natAbs_add_le _ _).trans (by simpa only [Int.natAbs_neg,Int.natAbs_natCast]
    using (Nat.add_le_add hpos hneg).trans hM)

def quantizedPrice (w n first len : ℕ) (z : SignedWeight) : ℕ :=
  project16 w n first len z.positiveReversed z.negativeReversed

theorem quantizedPrice_get {w c n orig first len i j : ℕ} {z : SignedWeight} {W : Fin n → ℝ}
    (hw : w≤640) (hn : 0<n) (hz : WeightSound w c n W z)
    (hM : z.positiveMass+z.negativeMass≤2^334)
    (hi : i<len) (hj : first+16*i< n+1200) (ho : first+16*i+16*j=orig+n-1) :
    (get 640 (quantizedPrice w n first len z) i:ℤ)-2^339 =
      priceCoefficient w n orig z j / 2^300 := by
  rw [quantizedPrice,project16_get hw hn (WeightSound.priceDigitsBound hz hM) hi hj,
    priceCoefficient,ite_eq_left (by omega : 16*j≤orig+n-1),
    show orig+n-1-16*j=first+16*i by omega,weightColumn]

def coarsePriceFirst (orig : ℕ) : ℕ := (orig+15-1200)/16

def coarsePriceLast (n orig : ℕ) : ℕ := (orig+n-1)/16

def coarsePriceLength (n orig : ℕ) : ℕ :=
  coarsePriceLast n orig+1-coarsePriceFirst orig

def coarsePriceWord (w n orig : ℕ) (z : SignedWeight) : ℕ :=
  quantizedPrice w n ((orig+n-1) % 16) (coarsePriceLength n orig) z

theorem coarsePriceWord_digit {w n orig i : ℕ} (z : SignedWeight) (hi : i<coarsePriceLength n orig) :
    get 640 (coarsePriceWord w n orig z) i < 2^340 :=
  project16_digit_lt hi

def coarsePriceAt (w n orig : ℕ) (z : SignedWeight) (j : ℕ) : ℤ :=
  if coarsePriceFirst orig ≤ j ∧ j ≤ coarsePriceLast n orig then
    (get 640 (coarsePriceWord w n orig z) (coarsePriceLast n orig-j):ℤ)-2^339
  else 0

theorem coarsePriceAt_eq {w c n orig : ℕ} {z : SignedWeight} {W : Fin n → ℝ}
    (hw : w≤640) (hn : 0<n) (hz : WeightSound w c n W z)
    (hM : z.positiveMass+z.negativeMass≤2^334) (j : ℕ) :
    coarsePriceAt w n orig z j = priceCoefficient w n orig z j/2^300 := by
  unfold coarsePriceAt
  split
  · rename_i h
    unfold coarsePriceWord
    apply quantizedPrice_get hw hn hz hM
    all_goals simp only [coarsePriceLength,coarsePriceFirst,coarsePriceLast] at *
    all_goals omega
  · rename_i h
    unfold coarsePriceFirst coarsePriceLast at h
    unfold priceCoefficient
    split
    · rename_i hj
      have hA : (weightColumn w n z).natDegree≤n-1 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro i hi
        rw [weightColumn,finiteColumn_coeff,ite_eq_right (by omega : ¬i<n)]
      have hD := natDegree_mul_le.trans (Nat.add_le_add hA kernelNumerPoly4_degree)
      have hd : (weightColumn w n z*kernelNumerPoly4).natDegree < orig+n-1-16*j := by omega
      simp only [coeff_eq_zero_of_natDegree_lt hd,Int.zero_ediv]
    · simp

set_option maxRecDepth 4096 in
theorem coarsePriceAt_error {w c n orig : ℕ} {z : SignedWeight} {W : Fin n → ℝ}
    (hw : w≤640) (hn : 0<n) (hz : WeightSound w c n W z)
    (hM : z.positiveMass+z.negativeMass≤2^334) (j : ℕ) :
    ‖(priceCoefficient w n orig z j:ℂ)/(2:ℂ)^300-(coarsePriceAt w n orig z j:ℂ)‖ ≤ 1 := by
  have h := projectPrice_floor_error (priceCoefficient w n orig z j) (2^300) (Nat.two_pow_pos _)
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  rw [coarsePriceAt_eq hw hn hz hM]
  rw [←Complex.ofReal_intCast,←Complex.ofReal_intCast,←Complex.ofReal_ofNat,←Complex.ofReal_pow,
    ←Complex.ofReal_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (sub_nonneg.mpr h.1),
    (sub_lt_iff_lt_add'.mpr h.2).le⟩

private theorem sumPriceRange (b : ℂ[X]) (m : ℕ) (A : ℕ → ℂ)
    (ha : ∀ j≥m,A j=0) :
    (∑ j ∈ b.support,A j*b.coeff j) = ∑ j ∈ range m,A j*b.coeff j := by
  have hL : b.support ⊆ b.support ∪ range m := Finset.subset_union_left
  have hR : range m ⊆ b.support ∪ range m := Finset.subset_union_right
  calc
    _ = ∑ j ∈ b.support ∪ range m,A j*b.coeff j := by
      refine sum_subset hL fun j _ hj => ?_
      rw [notMem_support_iff.mp hj,mul_zero]
    _ = _ := by
      symm
      refine sum_subset hR fun j _ hj => ?_
      rw [ha j (by simpa using hj),zero_mul]

theorem pricePairWeightRange {n m : ℕ} (hn : 0<n) (w c orig : ℕ)
    (z : SignedWeight) (b : ℂ[X]) (hm : coarsePriceLast n orig < m) :
    (∑ i : Fin n,(weightAt w c n z i:ℂ) *
      (C (16:ℂ)⁻¹*massKernel4*expand ℂ 16 b).coeff (orig+i.val)) =
      ∑ j ∈ range m,(priceCoefficient w n orig z j:ℂ)/(2:ℂ)^(c+300)*b.coeff j := by
  rw [pricePairWeightAt hn]
  refine sumPriceRange b m _ fun j hj => ?_
  have hb : ¬16*j≤orig+n-1 := by unfold coarsePriceLast at hm; omega
  simp only [priceCoefficient,ite_eq_right hb,Int.cast_zero,zero_div]

theorem pricePairWeightApprox {w c n orig m : ℕ} {z : SignedWeight} {W : Fin n → ℝ}
    (hw : w≤640) (hn : 0<n) (hz : WeightSound w c n W z)
    (hM : z.positiveMass+z.negativeMass≤2^334) (b : ℂ[X]) (hm : coarsePriceLast n orig < m) :
    ‖(∑ i : Fin n,(weightAt w c n z i:ℂ) *
      (C (16:ℂ)⁻¹*massKernel4*expand ℂ 16 b).coeff (orig+i.val)) -
      ∑ j ∈ range m,(coarsePriceAt w n orig z j:ℂ)/(2:ℂ)^c*b.coeff j‖ ≤
        (∑ j ∈ range m, ‖b.coeff j‖)/(2:ℝ)^c := by
  rw [pricePairWeightRange hn _ _ _ _ _ hm,←sum_sub_distrib,sum_div]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [←sub_mul,pow_add,mul_comm ((2:ℂ)^c),←div_div,←sub_div,norm_mul,norm_div,norm_pow,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (coarsePriceAt_error (orig := orig) hw hn hz hM j) (by positivity))
      (norm_nonneg _)).trans_eq (by rw [one_div,mul_comm,div_eq_mul_inv])

theorem weightAt_mass {w c n : ℕ} {z : SignedWeight} {W : Fin n → ℝ}
    (hz : WeightSound w c n W z) :
    (∑ i : Fin n, |weightAt w c n z i|) ≤ (z.positiveMass+z.negativeMass:ℝ)/2^c := by
  let A (i : ℕ) := (get w z.positiveReversed (n-1-i):ℝ)
  let B (i : ℕ) := (get w z.negativeReversed (n-1-i):ℝ)
  change (∑ i : Fin n, |(A i.val-B i.val)/2^c|) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun i => |(A i-B i)/2^c|)]
  simp only [abs_div,abs_of_nonneg (show 0 ≤ (2:ℝ)^c by positivity),←sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ i ∈ range n,(A i+B i) := by
      refine sum_le_sum fun i _ => abs_le.mpr ⟨?_,?_⟩
      · linarith [show 0≤A i by unfold A; positivity]
      · linarith [show 0≤B i by unfold B; positivity]
    _ ≤ _ := by
      rw [sum_add_distrib]
      unfold A B
      rw [sum_range_reflect (fun i => (get w z.positiveReversed i:ℝ)),
        sum_range_reflect (fun i => (get w z.negativeReversed i:ℝ)),
        ←Nat.cast_sum,←Nat.cast_sum,←Nat.cast_add]
      exact_mod_cast Nat.add_le_add hz.positiveMass hz.negativeMass

theorem bounded_weighted_restore {w c n : ℕ} {W : Fin n → ℝ} {z : SignedWeight}
    {F : Fin n → ℝ} {R : Fin n → ℂ} {E : ℝ} (hz : WeightSound w c n W z)
    (hF : ∀ i, 0≤F i) (hE : 0≤E) (he : ∀ i,‖(F i:ℂ)-R i‖≤E) :
    (∑ i,W i*F i) ≤ (∑ i,(weightAt w c n z i:ℂ)*R i).re+
      ((z.positiveMass+z.negativeMass:ℝ)/2^c)*E := by
  let A := weightAt w c n z
  have herr (i : Fin n) : A i*(F i-(R i).re) ≤ |A i| * E := by
    have hh : |F i-(R i).re| ≤ E := by
      simpa only [Complex.sub_re,Complex.ofReal_re] using
        (Complex.abs_re_le_norm ((F i:ℂ)-R i)).trans (he i)
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hh (abs_nonneg _))
  calc
    _ ≤ ∑ i,A i*F i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz.above i) (hF i)
    _ ≤ ∑ i,(A i*(R i).re+|A i| * E) := by
      refine sum_le_sum fun i _ => ?_
      linarith [herr i, mul_sub (A i) (F i) (R i).re]
    _ = (∑ i,(A i:ℂ)*R i).re + (∑ i,|A i|)*E := by
      simp only [sum_add_distrib,←sum_mul,Complex.re_sum,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (weightAt_mass hz) hE) _

theorem priceCoarseUpper {w c n orig m : ℕ} {z : SignedWeight} {W F : Fin n → ℝ}
    {E : ℝ} (hw : w≤640) (hn : 0<n) (hz : WeightSound w c n W z)
    (hM : z.positiveMass+z.negativeMass≤2^334) (b : ℂ[X]) (hm : coarsePriceLast n orig < m)
    (hF : ∀ i,0≤F i) (hE : 0≤E)
    (he : ∀ i, ‖(F i:ℂ)-(C (16:ℂ)⁻¹*massKernel4*expand ℂ 16 b).coeff (orig+i.val)‖≤E) :
    (∑ i,W i*F i) ≤
      (∑ j ∈ range m,(coarsePriceAt w n orig z j:ℂ)/(2:ℂ)^c*b.coeff j).re+
      ((z.positiveMass+z.negativeMass:ℝ)/2^c)*E+
      (∑ j ∈ range m,‖b.coeff j‖)/(2:ℝ)^c := by
  have hf := bounded_weighted_restore hz hF hE he
  have hh := (Complex.abs_re_le_norm _).trans
    (pricePairWeightApprox (orig := orig) hw hn hz hM b hm)
  rw [Complex.sub_re] at hh
  linarith [le_abs_self (((∑ i : Fin n,(weightAt w c n z i:ℂ) *
    (C (16:ℂ)⁻¹*massKernel4*expand ℂ 16 b).coeff (orig+i.val))).re-
      (∑ j ∈ range m,(coarsePriceAt w n orig z j:ℂ)/(2:ℂ)^c*b.coeff j).re)]

end
end Physical186.Coarse
end

section
open Finset
namespace Physical186.Coarse
open PackedNat SourceCertificate

private def windowL1 (len x b : ℕ) : ℕ :=
  let y := DickmanNat.rep 640 len*b
  if len ≤ 2^17 then
    digitSum 640 (clipDiff 639 len (lowField 640 len x) y)+
      digitSum 640 (clipDiff 639 len y (lowField 640 len x))
  else len*2^340

def priceL1 (w n orig : ℕ) (z : SignedWeight) : ℕ :=
  windowL1 (coarsePriceLength n orig) (coarsePriceWord w n orig z) (2^339)

private theorem priceMassRange (w n orig m : ℕ) (z : SignedWeight)
    (hm : coarsePriceLast n orig < m) :
    (∑ j ∈ range m,(coarsePriceAt w n orig z j).natAbs) =
      ∑ i ∈ range (coarsePriceLength n orig),((get 640 (coarsePriceWord w n orig z) i:ℤ)-2^339).natAbs := by
  let lo := coarsePriceFirst orig
  let hi := coarsePriceLast n orig
  let len := coarsePriceLength n orig
  let f (j : ℕ) := (coarsePriceAt w n orig z j).natAbs
  have hlen : len=hi+1-lo := rfl
  have h : lo ≤ hi := by dsimp [lo,hi,coarsePriceFirst,coarsePriceLast]; omega
  have hm' : hi < m := hm
  have hmlo : lo ≤ m := by omega
  change ∑ j ∈ range m,f j = ∑ i ∈ range len,_
  calc
    _ = (∑ j ∈ range lo,f j) + ∑ j ∈ range (m-lo),f (lo+j) := by
      conv_lhs => rw [←show lo+(m-lo)=m by omega]
      exact sum_range_add f lo (m-lo)
    _ = ∑ j ∈ range (m-lo),f (lo+j) := by
      rw [sum_eq_zero (fun j hj => ?_),zero_add]
      have hh : j < lo := mem_range.mp hj
      have h' : ¬(coarsePriceFirst orig ≤ j ∧ j ≤ coarsePriceLast n orig) := by change ¬(lo ≤ j ∧ j ≤ hi); omega
      dsimp only [f]
      rw [coarsePriceAt,ite_eq_right h',Int.natAbs_zero]
    _ = ∑ j ∈ range len,f (lo+j) := by
      symm
      refine sum_subset (range_subset_range.mpr (by omega)) fun j _ hj => ?_
      have hj' : len ≤ j := Nat.le_of_not_lt (fun hj' => hj (mem_range.mpr hj'))
      have h' : ¬(coarsePriceFirst orig ≤ lo+j ∧ lo+j ≤ coarsePriceLast n orig) := by
        change ¬(lo ≤ lo+j ∧ lo+j ≤ hi)
        omega
      dsimp only [f]
      rw [coarsePriceAt,ite_eq_right h',Int.natAbs_zero]
    _ = _ := by
      rw [←sum_range_reflect (fun j => f (lo+j))]
      refine sum_congr rfl fun i hi' => ?_
      have hi'' : i < len := mem_range.mp hi'
      have hb : coarsePriceFirst orig ≤ lo+(len-1-i) ∧ lo+(len-1-i) ≤ coarsePriceLast n orig := by
        change lo ≤ lo+(len-1-i) ∧ lo+(len-1-i) ≤ hi
        omega
      dsimp only [f]
      rw [coarsePriceAt,ite_eq_left hb]
      have index : coarsePriceLast n orig-(lo+(len-1-i))=i := by change hi-(lo+(len-1-i))=i; omega
      rw [index]

private theorem absNatSub (x y : ℕ) : ((x:ℤ)-y).natAbs = (x-y)+(y-x) := by
  rw [←Int.toNat_add_toNat_neg_eq_natAbs,neg_sub,Int.toNat_sub,Int.toNat_sub]

set_option maxRecDepth 4096 in
private theorem digitTotal {len : ℕ} (h : len ≤ 2^17) {a : ℕ → ℕ}
    (ha : ∀ i < len,a i < 2^340) :
    (∑ i ∈ range len,a i) < 2^640-1 := by
  have hsum : (∑ i ∈ range len,a i) ≤ len*2^340 := by
    calc
      _ ≤ ∑ i ∈ range len,(2^340:ℕ) := sum_le_sum fun i hi => (ha i (mem_range.mp hi)).le
      _ = _ := by simp
  have hp : (2:ℕ)^17*2^340=2^357 := by rw [←pow_add]
  have hpp : (2:ℕ)^357+1 < 2^640 := by
    calc
      _ ≤ 2^357+2^357 := Nat.add_le_add_left (Nat.two_pow_pos _) _
      _ = 2^358 := by rw [pow_succ]; omega
      _ < _ := Nat.pow_lt_pow_right (by decide) (by decide)
  exact hsum.trans_lt ((Nat.mul_le_mul_right _ h).trans_lt (by rw [hp]; omega))

set_option maxRecDepth 16384 in
private theorem windowL1_bound {len x b : ℕ} (ha : ∀ i < len,get 640 x i < 2^340) (hb : b < 2^340) :
    (∑ i ∈ range len,((get 640 x i:ℤ)-b).natAbs) ≤ windowL1 len x b := by
  let a := get 640 x
  change (∑ i ∈ range len,((a i:ℤ)-b).natAbs) ≤ _
  unfold windowL1
  dsimp only
  split
  · rename_i ht
    have hb' : b < 2^639 := hb.trans (Nat.pow_lt_pow_right (by decide) (by decide))
    have ha' (i : ℕ) (hi : i < len) : a i < 2^639 :=
      (ha i hi).trans (Nat.pow_lt_pow_right (by decide) (by decide))
    rw [lowField_pack,DickmanNat.rep_eq_pack (by decide : 0 < 640),DickmanNat.pack_eq_packedNat]
    rw [clipDiff_eq a (fun _ => b) ha' (fun _ _ => hb'),
      clipDiff_eq (fun _ => b) a (fun _ _ => hb') ha',
      digitSum_pack _ (digitTotal ht (fun i hi => (Nat.sub_le ..).trans_lt (ha i hi))),
      digitSum_pack _ (digitTotal ht (fun _ _ => (Nat.sub_le ..).trans_lt hb)),←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [absNatSub]
  · have hlarge (i : ℕ) (hi : i ∈ range len) : ((a i:ℤ)-b).natAbs ≤ 2^340 := by
      rw [absNatSub]
      by_cases h : a i ≤ b
      · rw [Nat.sub_eq_zero_of_le h,zero_add]
        exact (Nat.sub_le ..).trans hb.le
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h),add_zero]
        exact (Nat.sub_le ..).trans (ha i (mem_range.mp hi)).le
    calc
      _ ≤ ∑ i ∈ range len,(2^340:ℕ) := sum_le_sum hlarge
      _ = _ := by simp

def readPriceMass (len word : ℕ) : ℕ := windowL1 len word (2^339)

theorem readPriceMass_bound {w n orig m word : ℕ} (z : SignedWeight)
    (hw : ∀ i < coarsePriceLength n orig,get 640 word i=get 640 (coarsePriceWord w n orig z) i) :
    (∑ j ∈ range m,(coarsePriceAt w n orig z j).natAbs) ≤
      readPriceMass (coarsePriceLength n orig) word := by
  let M := max m (coarsePriceLast n orig+1)
  have hM : coarsePriceLast n orig < M := by dsimp [M]; omega
  apply (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (le_max_left ..))
    (fun _ _ _ => Nat.zero_le _)).trans
  rw [priceMassRange w n orig M z hM]
  have he :
      (∑ i ∈ range (coarsePriceLength n orig),((get 640 word i:ℤ)-2^339).natAbs) =
        ∑ i ∈ range (coarsePriceLength n orig),((get 640 (coarsePriceWord w n orig z) i:ℤ)-2^339).natAbs :=
    sum_congr rfl fun i hi => by rw [hw _ (mem_range.mp hi)]
  rw [←he]
  have hCast : (((2^339:ℕ):ℤ)) = 2^339 := by rw [Nat.cast_pow,Nat.cast_ofNat]
  have hb (i : ℕ) (hi : i < coarsePriceLength n orig) : get 640 word i < 2^340 := by
    rw [hw _ hi]
    exact coarsePriceWord_digit z hi
  simpa only [hCast,readPriceMass] using (windowL1_bound (b := 2^339) hb
    (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by decide : 339 < 340)))

theorem priceL1_bound {w n orig m : ℕ} (z : SignedWeight) :
    (∑ j ∈ range m,(coarsePriceAt w n orig z j).natAbs) ≤ priceL1 w n orig z :=
  readPriceMass_bound z (fun _ _ => rfl)

end Physical186.Coarse
end

section
open Finset Polynomial
namespace Physical186.Coarse
open SourceCertificate PackedNat

def priceGap (m n orig : ℕ) : ℕ := m-1-coarsePriceLast n orig

def priceRegisterWord (m n orig word : ℕ) : ℕ :=
  let len := coarsePriceLength n orig
  let shift := blockWidth * priceGap m n orig
  let pos := resize 640 blockWidth (len.log2+1) len word <<< shift
  let bias := broadcast len (2^339) <<< shift
  (pos+regRange m-bias) &&& regMask m

def readPriceDot (n orig m word : ℕ) (x : Column) : ℤ :=
  let p := priceRegisterWord m n orig word
  (get blockWidth (p*x.packed+broadcast m half) (m-1):ℤ)-half

def priceDot (w n orig m : ℕ) (z : SignedWeight) (x : Column) : ℤ :=
  readPriceDot n orig m (coarsePriceWord w n orig z) x

private def embed (s n : ℕ) (a : ℕ → ℤ) (i : ℕ) : ℤ :=
  if s ≤ i ∧ i < s+n then a (i-s) else 0

private theorem represented_embed {s n m : ℕ} (hm : s+n ≤ m) (a : ℕ → ℤ) :
    represented m (embed s n a) = represented n a*(base:ℤ)^s := by
  have he : finiteColumn m (embed s n a) = X^s*finiteColumn n a := by
    ext i
    rw [finiteColumn_coeff,coeff_X_pow_mul',finiteColumn_coeff,embed]
    split_ifs
    all_goals try rfl
    all_goals exfalso; omega
  rw [represented_eval,represented_eval,he,eval_mul,eval_pow,eval_X,mul_comm]

private theorem shiftEncoded {m s n : ℕ} (hm : s+n ≤ m) (a : ℕ → ℕ) :
    Equivalent m (pack base n a <<< (blockWidth*s)) (embed s n fun i => a i) := by
  unfold Equivalent
  rw [represented_embed hm,Nat.shiftLeft_eq,pow_mul,←base,Nat.cast_mul,Nat.cast_pow]
  rw [show (pack base n a:ℤ)=represented n (fun i => a i) by simp only [pack,represented,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]]

private theorem priceRegister_encoded {w n orig m word : ℕ} (hm : coarsePriceLast n orig < m)
    (z : SignedWeight)
    (hw : ∀ i < coarsePriceLength n orig,get 640 word i=get 640 (coarsePriceWord w n orig z) i) :
    Equivalent m (priceRegisterWord m n orig word) (fun i => coarsePriceAt w n orig z (m-1-i)) := by
  let len := coarsePriceLength n orig
  let gap := priceGap m n orig
  let a := get 640 word
  let b : ℕ := 2^339
  let pos := pack base len a <<< (blockWidth*gap)
  let bias := pack base len (fun _ => b) <<< (blockWidth*gap)
  have hlen : len = coarsePriceLast n orig+1-coarsePriceFirst orig := rfl
  have hgap : gap = m-1-coarsePriceLast n orig := rfl
  have hl : coarsePriceFirst orig ≤ coarsePriceLast n orig := by
    unfold coarsePriceFirst coarsePriceLast
    omega
  have hsplit : gap+len ≤ m := by omega
  have hA (i : ℕ) (hi : i < len) : a i < 2^blockWidth := by
    dsimp only [a]
    rw [hw _ hi]
    exact (coarsePriceWord_digit z hi).trans (Nat.pow_lt_pow_right (by decide) (by decide))
  have hg : len ≤ 2^(len.log2+1) := Nat.lt_log2_self.le
  have he : priceRegisterWord m n orig word = (pos+regRange m-bias) &&& regMask m := by
    dsimp only [priceRegisterWord]
    rw [resize_eq (by decide : blockWidth ≤ 640) hg hA,broadcast_pack]
    rfl
  have hb : bias < regRange m := by
    dsimp only [bias]
    rw [range_eq,Nat.shiftLeft_eq,pow_mul,←base]
    have hp : pack base len (fun _ => b) < base^len :=
      pack_lt _ (fun _ _ => Nat.pow_lt_pow_right (by decide) (by decide : 339 < blockWidth))
    exact (Nat.mul_lt_mul_of_pos_right hp (by unfold base; positivity)).trans_le
      (by rw [←pow_add]; exact Nat.pow_le_pow_right (by unfold base; positivity) (by omega))
  rw [he]
  have hP : Equivalent m pos (embed gap len (fun i => a i)) := shiftEncoded hsplit a
  have hB : Equivalent m bias (embed gap len (fun _ => b)) := shiftEncoded hsplit (fun _ => b)
  have hraw : Equivalent m (pos+regRange m-bias)
      (fun i => embed gap len (fun j => a j) i-embed gap len (fun _ => b) i) := by
    unfold Equivalent
    have hnon : bias ≤ pos+regRange m := hb.le.trans (Nat.le_add_left ..)
    rw [Int.ofNat_sub hnon,Int.natCast_add]
    have hzero : (regRange m:ℤ) ≡ 0 [ZMOD (regRange m:ℤ)] := by simp [Int.ModEq]
    have hh := (Int.ModEq.add hP hzero).sub hB
    simp only [represented,sub_mul,sum_sub_distrib]
    simpa only [add_zero,represented] using hh
  refine Equivalent.congr ((mask_congr _ _).trans hraw) ?_
  intro i hi
  have hx : gap ≤ i ∧ i < gap+len ↔ coarsePriceFirst orig ≤ m-1-i ∧ m-1-i ≤ coarsePriceLast n orig := by
    omega
  simp only [embed,hx,coarsePriceAt]
  split
  · have hix : i-gap=coarsePriceLast n orig-(m-1-i) := by omega
    have hic : i-gap < len := by omega
    dsimp only [a]
    rw [hw _ hic,hix]
    simp only [b,Nat.cast_pow,Nat.cast_ofNat]
  · simp

private theorem finiteColumn_mass (n : ℕ) (a : ℕ → ℤ) :
    columnMass (finiteColumn n a) = ∑ j ∈ range n,(a j).natAbs := by
  have hs : (finiteColumn n a).support ⊆ range n := by
    intro j hj
    have hne := mem_support_iff.mp hj
    rw [finiteColumn_coeff] at hne
    exact mem_range.mpr (by split at hne <;> simp_all)
  rw [columnMass,Polynomial.sum_eq_of_subset _ (fun _ => rfl) hs]
  refine sum_congr rfl fun j hj => ?_
  rw [finiteColumn_coeff,ite_eq_left (mem_range.mp hj)]

theorem readPriceDot_eq {w n orig m L word : ℕ} {z : SignedWeight} {x : Column} {a : ℕ → ℤ}
    (hm : coarsePriceLast n orig < m) (ha : Encoding m x a)
    (hw : ∀ i < coarsePriceLength n orig,get 640 word i=get 640 (coarsePriceWord w n orig z) i)
    (hM₀ : (∑ j ∈ range m,(coarsePriceAt w n orig z j).natAbs) ≤ L)
    (hfit : L*x.mass < half) :
    readPriceDot n orig m word x = ∑ j ∈ range m,coarsePriceAt w n orig z j*a j := by
  let q (i : ℕ) := coarsePriceAt w n orig z (m-1-i)
  let P := finiteColumn m q
  let A := finiteColumn m a
  have hM (i : ℕ) : (P.coeff i).natAbs ≤ L := by
    rw [finiteColumn_coeff]
    split
    · rename_i hi
      exact (single_le_sum (f := fun j => (coarsePriceAt w n orig z j).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : m-1-i < m))).trans hM₀
    · exact Nat.zero_le _
  have ht : columnMass A ≤ x.mass := (finiteColumn_mass m a).le.trans ha.total
  have hh (i : ℕ) (_ : i < m) : ((P*A).coeff i).natAbs < half :=
    ((coeffMulBound P A hM i).trans (Nat.mul_le_mul_left _ ht)).trans_lt hfit
  rw [readPriceDot,biased_get ((priceRegister_encoded hm z hw).mul ha.encoded) hh (by omega : m-1 < m)]
  rw [add_sub_cancel_right]
  change (P*A).coeff (m-1) = _
  rw [mul_comm P A,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => A.coeff u*P.coeff v),
    show (m-1).succ=m by omega]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [finiteColumn_coeff,ite_eq_left hi',finiteColumn_coeff,ite_eq_left (by omega : m-1-i < m)]
  simp only [q,show m-1-(m-1-i)=i by omega,mul_comm]

theorem priceDot_eq {w n orig m L : ℕ} {z : SignedWeight} {x : Column} {a : ℕ → ℤ}
    (hm : coarsePriceLast n orig < m) (ha : Encoding m x a)
    (hM₀ : (∑ j ∈ range m,(coarsePriceAt w n orig z j).natAbs) ≤ L)
    (hfit : L*x.mass < half) :
    priceDot w n orig m z x = ∑ j ∈ range m,coarsePriceAt w n orig z j*a j :=
  readPriceDot_eq hm ha (fun _ _ => rfl) hM₀ hfit

end Physical186.Coarse
end

section
open PrimeGap186
namespace Physical186.Coarse
open PackedNat SourceCertificate SourceCertificate.Symbols SourceCertificate.Jets

def clippedQuote (w n orig : ℕ) (z : SignedWeight) (d : ℕ) : ℕ :=
  let first := (orig+n-1) % 16
  let len := coarsePriceLength n orig
  let zero := min len ((d+15-first)/16)
  let p := z.positiveReversed >>> (w*d)
  let q := z.negativeReversed >>> (w*d)
  let rest := project16 w (n-d) (first+16*zero-d) (len-zero) p q
  append 640 zero (DickmanNat.rep 640 zero*2^339) rest

def quotedShort (n orig : ℕ) (z : SignedWeight) : ℕ :=
  let d := Single.detect (z.positiveReversed ||| z.negativeReversed) 8 0 n
  if d<n ∧ lowField lanes d z.positiveReversed=0 ∧ lowField lanes d z.negativeReversed=0 then
    clippedQuote lanes n orig z d
  else coarsePriceWord lanes n orig z

noncomputable def cutJet (t : FaceTable) (f : Family) (b : Fin 6) (corr : ℕ → ℕ)
    (y first n d : ℕ) : SignedWeight :=
  let z := AngleSum.mergedJets t f b corr y first (n-d)
  { z with positiveReversed := z.positiveReversed <<< (lanes*d),
           negativeReversed := z.negativeReversed <<< (lanes*d) }

noncomputable def cutPalm (p : RankData) (b : Fin 6) (t : FaceTable) (corr : ℕ → ℕ)
    (y first n d : ℕ) : SignedWeight :=
  let z := cachedPalm p b t corr y first (n-d)
  { z with positiveReversed := z.positiveReversed <<< (lanes*d),
           negativeReversed := z.negativeReversed <<< (lanes*d) }

end Physical186.Coarse
end

section
open PrimeGap186 Finset Polynomial
namespace Physical186.Coarse
open PackedNat SourceCertificate SourceCertificate.Symbols

def cropWeight (w d : ℕ) (z : SignedWeight) : SignedWeight :=
  {z with positiveReversed := z.positiveReversed >>> (w*d),
          negativeReversed := z.negativeReversed >>> (w*d)}

private theorem setZero {w d x i : ℕ} (h : lowField w d x=0) (hi : i < d) :
    get w x i = 0 := by
  rw [←get_lowField w x hi,h,get_eq_div_mod,Nat.zero_div,Nat.zero_mod]

theorem cropPrice_eq {w d n orig : ℕ} (z : SignedWeight) (hn : d < n)
    (hp : lowField w d z.positiveReversed=0) (hq : lowField w d z.negativeReversed=0) (j : ℕ) :
    priceCoefficient w n orig z j = priceCoefficient w (n-d) orig (cropWeight w d z) j := by
  let f (i : ℕ) := if 16*j≤orig+i then
    ((get w z.positiveReversed (n-1-i):ℤ)-get w z.negativeReversed (n-1-i))*
      kernelNumerPoly4.coeff (orig+i-16*j)
    else 0
  calc
    _ = ∑ i ∈ range n,f i := priceCoefficient_sum (by omega) _ _ _ _
    _ = ∑ i ∈ range (n-d),f i := by
      symm
      refine sum_subset (range_subset_range.mpr (Nat.sub_le n d)) fun i hi hnot => ?_
      have hir := mem_range.mp hi
      have hi' : n-1-i < d := by
        have : ¬ i < n-d := mt mem_range.mpr hnot
        omega
      dsimp only [f]
      rw [setZero hp hi',setZero hq hi']
      simp
    _ = _ := by
      rw [priceCoefficient_sum (by omega : 0 < n-d)]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      simp only [f,cropWeight,get_shiftRight,show d+(n-d-1-i)=n-1-i by omega]

private theorem appendPrice_get {q x i : ℕ} (h : x < (2^640)^q) (y : ℕ) :
    get 640 (append 640 q x y) i = if i < q then get 640 x i else get 640 y (i-q) := by
  unfold append
  simp only [get_eq_div_mod,Nat.shiftLeft_eq,pow_mul]
  split
  · rename_i hi
    have hqi : q=i+(q-i) := by omega
    have hp : 0 < ((2:ℕ)^640)^i := pow_pos (Nat.two_pow_pos _) _
    rw [hqi,pow_add,show y*(((2:ℕ)^640)^i*((2^640)^(q-i))) =
      (y*((2^640)^(q-i)))*((2^640)^i) by ring,Nat.add_mul_div_right _ _ hp,Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (show (2:ℕ)^640 ∣ y*(2^640)^(q-i) by
        exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _),Nat.add_zero,Nat.mod_mod]
  · rename_i hi
    have hn : q ≤ i := by omega
    have ht : 0 < ((2:ℕ)^640)^q := pow_pos (Nat.two_pow_pos _) _
    rw [show i=q+(i-q) by omega,pow_add,←Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ ht,Nat.div_eq_of_lt h,Nat.zero_add]
    rw [←show i-q=(q+(i-q))-q by omega]

theorem clippedQuote_digit {w n orig d i : ℕ} {z : SignedWeight}
    (hw : w ≤ 640) (hn : d < n)
    (hc : ∀ j < n,((get w z.positiveReversed j:ℤ)-get w z.negativeReversed j).natAbs ≤ 2^334)
    (hp : lowField w d z.positiveReversed=0) (hq : lowField w d z.negativeReversed=0)
    (hi : i < coarsePriceLength n orig) :
    get 640 (clippedQuote w n orig z d) i = get 640 (coarsePriceWord w n orig z) i := by
  let first := (orig+n-1) % 16
  let len := coarsePriceLength n orig
  let zero := min len ((d+15-first)/16)
  let t := (orig+n-1)/16-i
  let q := DickmanNat.rep 640 zero*2^339
  have hfit : q < (2^640)^zero := by
    rw [show q=pack (2^640) zero (fun _ => 2^339) by
      dsimp only [q]
      rw [DickmanNat.rep_eq_pack (by decide),DickmanNat.pack_eq_packedNat]]
    exact pack_lt _ (fun _ _ => Nat.pow_lt_pow_right (by decide) (by decide : 339 < 640))
  have ht : first+16*i+16*t=orig+n-1 := by
    have hI : i ≤ coarsePriceLast n orig := by
      unfold coarsePriceLength at hi
      omega
    dsimp [t,first]
    unfold coarsePriceLast at hI
    omega
  have ha : first+16*i < n+1200 := by
    simp only [coarsePriceLength,coarsePriceFirst,coarsePriceLast] at hi
    dsimp [first]
    omega
  have horig := project16_get hw (by omega : 0 < n) hc (len := len) (first := first) hi ha
  change get 640 (append 640 zero q _) i = _
  rw [appendPrice_get hfit]
  apply Int.ofNat_inj.mp
  have heq : (get 640 (coarsePriceWord w n orig z) i:ℤ)-2^339 =
      priceCoefficient w n orig z t/2^300 := by
    rw [priceCoefficient,ite_eq_left (by omega : 16*t ≤ orig+n-1),
      show orig+n-1-16*t=first+16*i by omega]
    exact horig
  split
  · rename_i hi'
    have hlow : first+16*i < d := by dsimp [zero] at hi'; omega
    have hh : priceCoefficient w n orig z t = 0 := by
      rw [cropPrice_eq z hn hp hq,priceCoefficient,ite_eq_right (by omega : ¬16*t ≤ orig+(n-d)-1)]
    have hqval : get 640 q i=2^339 := by
      dsimp [q]
      rw [DickmanNat.rep_eq_pack (by decide),DickmanNat.pack_eq_packedNat,get_pack hi']
      exact fun _ _ => Nat.pow_lt_pow_right (by decide) (by decide)
    rw [hqval,Nat.cast_pow,Nat.cast_ofNat]
    rw [hh,Int.zero_ediv] at heq
    exact (sub_eq_zero.mp heq).symm
  · rename_i hi'
    have hpost : i-zero < len-zero := by omega
    have hd' : d ≤ first+16*zero := by
      have hlt : zero < len := by omega
      dsimp [zero] at hlt ⊢
      omega
    have hj : first+16*zero-d+16*(i-zero) < (n-d)+1200 := by omega
    have hc' (j : ℕ) (hj : j < n-d) :
        ((get w (z.positiveReversed >>> (w*d)) j:ℤ)-get w (z.negativeReversed >>> (w*d)) j).natAbs ≤ 2^334 := by
      rw [get_shiftRight,get_shiftRight]
      exact hc _ (by omega)
    have hshort := project16_get hw (by omega : 0 < n-d) hc' hpost hj
    rw [cropPrice_eq z hn hp hq,priceCoefficient,ite_eq_left (by omega : 16*t ≤ orig+(n-d)-1),
      show orig+(n-d)-1-16*t=first+16*zero-d+16*(i-zero) by omega,weightColumn] at heq
    simp only [cropWeight] at heq
    change (get 640 (project16 w (n-d) (first+16*zero-d) (len-zero)
      (z.positiveReversed >>> (w*d)) (z.negativeReversed >>> (w*d))) (i-zero):ℤ) =
      (get 640 (coarsePriceWord w n orig z) i:ℤ)
    exact sub_left_injective (hshort.trans heq.symm)

end Physical186.Coarse
end

section
open Finset Polynomial
namespace Physical186.Coarse
open PackedNat SourceCertificate

private theorem short_digit {n orig i : ℕ} {z : SignedWeight}
    (hc : ∀ j < n, ((get lanes z.positiveReversed j : ℤ)-get lanes z.negativeReversed j).natAbs ≤ 2^334)
    (hi : i < coarsePriceLength n orig) :
    get 640 (quotedShort n orig z) i = get 640 (coarsePriceWord lanes n orig z) i := by
  dsimp only [quotedShort]
  split
  · rename_i hd
    exact clippedQuote_digit (by decide) hd.1 hc hd.2.1 hd.2.2 hi
  · rfl

private theorem get_eq_zero_of_fit {w n x i : ℕ} (hx : x < (2^w)^n) (hi : n ≤ i) :
    get w x i = 0 := by
  rw [get_eq_div_mod, Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by positivity) hi)),
    Nat.zero_mod]

theorem weightColumn_trim {w n m : ℕ} {z : SignedWeight} (hm : m ≤ n)
    (hp : z.positiveReversed < (2^w)^m) (hn : z.negativeReversed < (2^w)^m) :
    weightColumn w n z = weightColumn w m z := by
  ext i
  simp only [weightColumn, finiteColumn_coeff]
  by_cases hi : i < m
  · rw [ite_eq_left hi, ite_eq_left (hi.trans_le hm)]
  · simp only [ite_eq_right hi, get_eq_zero_of_fit hp (Nat.le_of_not_lt hi),
      get_eq_zero_of_fit hn (Nat.le_of_not_lt hi), Nat.cast_zero, sub_self, ite_self]

theorem priceCoefficient_trim {w n m orig : ℕ} {z : SignedWeight} (hm : m ≤ n)
    (hp : z.positiveReversed < (2^w)^m) (hn : z.negativeReversed < (2^w)^m)
    (j : ℕ) :
    priceCoefficient w n orig z j = priceCoefficient w m (orig+n-m) z j := by
  rw [priceCoefficient, priceCoefficient, weightColumn_trim hm hp hn,
    show orig+n-m+m-1 = orig+n-1 by omega]

private theorem price_digit {w n orig i : ℕ} {z : SignedWeight}
    (hw : w ≤ 640) (hn : 0 < n)
    (hc : ∀ j < n, ((get w z.positiveReversed j : ℤ)-get w z.negativeReversed j).natAbs ≤ 2^334)
    (hi : i < coarsePriceLength n orig) :
    (get 640 (coarsePriceWord w n orig z) i : ℤ)-2^339 =
      priceCoefficient w n orig z (coarsePriceLast n orig-i)/2^300 := by
  let start := (orig+n-1) % 16
  let last := coarsePriceLast n orig
  have h₀ : i ≤ coarsePriceLast n orig := by unfold coarsePriceLength at hi; omega
  have h₁ : i ≤ last := by
    exact h₀
  have h₂ : start+16*i+16*(last-i) = orig+n-1 := by
    have he : start+16*last = orig+n-1 := by
      simp only [start,last,coarsePriceLast]
      omega
    omega
  have h₃ : start+16*i < n+1200 := by
    unfold coarsePriceLength coarsePriceLast coarsePriceFirst at hi
    dsimp only [start]
    omega
  have h₄ : 16*(last-i) ≤ orig+n-1 := by omega
  change _ = priceCoefficient w n orig z (last-i)/2^300
  rw [priceCoefficient, ite_eq_left h₄, show orig+n-1-16*(last-i)=start+16*i by omega]
  exact project16_get hw hn hc hi h₃

private theorem append_get {w n a b i : ℕ} (ha : a < (2^w)^n) :
    get w (append w n a b) i = if i<n then get w a i else get w b (i-n) := by
  unfold append
  simp only [get_eq_div_mod,Nat.shiftLeft_eq,pow_mul]
  split
  · rename_i hi
    have hqi : n=i+(n-i) := by omega
    have hp : 0 < ((2:ℕ)^w)^i := pow_pos (Nat.two_pow_pos _) _
    rw [hqi,pow_add,show b*(((2:ℕ)^w)^i*((2^w)^(n-i))) =
      (b*((2^w)^(n-i)))*((2^w)^i) by ring,Nat.add_mul_div_right _ _ hp,Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (show (2:ℕ)^w ∣ b*(2^w)^(n-i) by
        exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _),Nat.add_zero,Nat.mod_mod]
  · rename_i hi
    have hp : 0 < ((2:ℕ)^w)^n := pow_pos (Nat.two_pow_pos _) _
    rw [show i=n+(i-n) by omega,pow_add,←Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt ha,Nat.zero_add]
    rw [←show i-n=(n+(i-n))-n by omega]

private theorem fill_digit {n i : ℕ} (hi : i < n) :
    get 640 (DickmanNat.rep 640 n * 2^339) i = 2^339 := by
  have h : (2:ℕ)^339 < 2^640 :=
    Nat.pow_lt_pow_right (show 1 < (2:ℕ) from Nat.lt_succ_self 1) (by decide : 339 < 640)
  rw [DickmanNat.rep_eq_pack (by decide), DickmanNat.pack_eq_packedNat,
    get_pack hi _ (fun _ _ => h)]

/-- Evaluate the dense price on the active fine window and restore the
    zero-priced upper lanes in reversed order. -/
def leftQuote (n orig : ℕ) (z : SignedWeight) (m : ℕ) : ℕ :=
  let offset := orig+n-m
  let keep := coarsePriceLength m offset
  let pad := coarsePriceLength n orig-keep
  append 640 keep (lowField 640 keep (quotedShort m offset z)) (DickmanNat.rep 640 pad*2^339)

theorem leftQuote_digit {m n orig i : ℕ} {z : SignedWeight}
    (hm : 0 < m) (hmn : m ≤ n)
    (hp : z.positiveReversed < (2^lanes)^m) (hn : z.negativeReversed < (2^lanes)^m)
    (hc : ∀ j < n, ((get lanes z.positiveReversed j : ℤ)-get lanes z.negativeReversed j).natAbs ≤ 2^334)
    (hi : i < coarsePriceLength n orig) :
    get 640 (leftQuote n orig z m) i = get 640 (coarsePriceWord lanes n orig z) i := by
  let offset := orig+n-m
  let keep := coarsePriceLength m offset
  let pad := coarsePriceLength n orig-keep
  let a := lowField 640 keep (quotedShort m offset z)
  have ha : a < (2^640)^keep := by
    rw [show a = lowField 640 keep (quotedShort m offset z) by rfl,lowField_pack]
    exact pack_lt _ (fun _ _ => get_lt ..)
  have hlast : coarsePriceLast m offset = coarsePriceLast n orig := by
    simp only [coarsePriceLast, offset, show orig+n-m+m-1 = orig+n-1 by omega]
  have hkeep : keep ≤ coarsePriceLength n orig := by
    dsimp only [keep, coarsePriceLength]
    rw [hlast]
    unfold coarsePriceFirst offset
    omega
  have hsmall : ∀ j < m, ((get lanes z.positiveReversed j : ℤ)-get lanes z.negativeReversed j).natAbs ≤ 2^334 :=
    fun j hj => hc j (hj.trans_le hmn)
  have horig := price_digit (w:=lanes) (by decide) (hm.trans_le hmn) hc hi
  change get 640 (append 640 keep a (DickmanNat.rep 640 pad*2^339)) i = _
  rw [append_get ha]
  split
  · rename_i hleft
    rw [show a = lowField 640 keep (quotedShort m offset z) by rfl,
      get_lowField _ _ hleft, short_digit hsmall hleft]
    have hshort := price_digit (w:=lanes) (by decide) hm hsmall hleft
    rw [hlast, ← priceCoefficient_trim hmn hp hn] at hshort
    exact Int.ofNat_inj.mp (sub_left_injective (hshort.trans horig.symm))
  · rename_i hright
    have hpad : i-keep < pad := by dsimp only [pad]; omega
    have hfill := fill_digit hpad
    have hz : priceCoefficient lanes m offset z (coarsePriceLast n orig-i) = 0 := by
      unfold priceCoefficient
      split
      · rename_i hle
        have hn' : (weightColumn lanes m z).natDegree ≤ m-1 := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro k hk
          rw [weightColumn, finiteColumn_coeff, ite_eq_right (by omega : ¬ k < m)]
        have hd := natDegree_mul_le.trans (Nat.add_le_add hn' kernelNumerPoly4_degree)
        have hl : i < coarsePriceLast n orig+1 := by unfold coarsePriceLength at hi; omega
        have hj : coarsePriceLast n orig-i < coarsePriceFirst offset := by
          dsimp only [keep,coarsePriceLength] at hright
          omega
        have hb : 16*(coarsePriceLast n orig-i+1) ≤ offset+15-1200 := by
          unfold coarsePriceFirst at hj
          omega
        apply coeff_eq_zero_of_natDegree_lt
        omega
      · rfl
    rw [hfill]
    rw [priceCoefficient_trim hmn hp hn, hz, Int.zero_ediv] at horig
    apply Int.ofNat_inj.mp
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (sub_eq_zero.mp horig).symm

private def occupiedLanes (w x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if x < (1 <<< (w * mid)) then occupiedLanes w x fuel lo mid
      else occupiedLanes w x fuel (mid + 1) hi
    else hi

/-- Derive the live high-order lane count with a binary search on lane bounds. -/
def quotedWindow (n orig : ℕ) (z : SignedWeight) : ℕ :=
  let m := occupiedLanes lanes (z.positiveReversed ||| z.negativeReversed) (n.log2 + 1) 1 n
  if 0 < m ∧ m < n ∧ z.positiveReversed < (1 <<< (lanes * m)) ∧
      z.negativeReversed < (1 <<< (lanes * m)) then
    leftQuote n orig z m
  else quotedShort n orig z

theorem quotedWindow_digit {n orig i : ℕ} {z : SignedWeight}
    (hc : ∀ j < n, ((get lanes z.positiveReversed j : ℤ)-get lanes z.negativeReversed j).natAbs ≤ 2^334)
    (hi : i < coarsePriceLength n orig) :
    get 640 (quotedWindow n orig z) i = get 640 (coarsePriceWord lanes n orig z) i := by
  dsimp only [quotedWindow]
  split
  · rename_i hd
    apply leftQuote_digit hd.1 hd.2.1.le _ _ hc hi
    · simpa only [Nat.shiftLeft_eq, Nat.one_mul, pow_mul] using hd.2.2.1
    · simpa only [Nat.shiftLeft_eq, Nat.one_mul, pow_mul] using hd.2.2.2
  · exact short_digit hc hi

end Physical186.Coarse
end

section
namespace Physical186.Coarse
open Polynomial Finset SourceCertificate

def startAt (s : Shape) := 640*s.degree+600+s.first

def lagrange (s : Shape) (z : SignedWeight) :=
  DickmanNat.up (82*8^s.degree*s.variation*(z.positiveMass+z.negativeMass)*coarseScale)
    ((2^precision)^s.degree)

def upperPrice (s : Shape) (x : Column) (z : SignedWeight) (L : ℕ) (v : ℤ) : ℤ :=
  let cost : ℕ := s.loss * (min z.positiveMass z.errorWeight) * 2^32 +
    x.mass + x.loss * (L+1) + lagrange s z
  Neg.neg ((-(v+(cost:ℤ))) / (2^32))

noncomputable section
variable {P Q : ℝ[X]} {F : ℕ → ℂ[X]} {s : Shape} {w c m : ℕ} {z : SignedWeight}
  {W : Fin s.length → ℝ} {x : Column} {L : ℕ} {v : ℤ}

theorem Spec.upper_base (h : Spec precision s P Q F)
    (hz : WeightSound w c s.length W z) :
    ∑ i, W i*P.coeff i.val ≤ ∑ i, W i*Q.coeff i.val +
      ((min z.positiveMass z.errorWeight:ℕ):ℝ)/2^c * (s.loss/2^precision) := by
  have hcap := hz.massCap
  have hg (i : Fin s.length) : 0 ≤ P.coeff i.val - Q.coeff i.val :=
    sub_nonneg.mpr (h.budget.below i)
  calc
    _ = (∑ i, W i*Q.coeff i.val) + ∑ i, W i*(P.coeff i.val - Q.coeff i.val) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hcap.upper i) (hg i)))
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h.budget.gap (by positivity)

theorem mass_tracks {A : ℂ[X]} {a : ℕ → ℤ} (h : Encoding m x a)
    (hg : discrepancy m A a ≤ x.loss) :
    (∑ j ∈ range m,‖A.coeff j‖) ≤ ((x.mass:ℝ)+x.loss)/coarseScale := by
  have hS : 0 < (coarseScale:ℝ) := by unfold coarseScale frac; norm_num
  apply (le_div_iff₀' hS).mpr
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ range m, (((a j).natAbs:ℝ) +
        ‖(coarseScale:ℂ)*A.coeff j-(a j:ℂ)‖) := by
      apply sum_le_sum
      intro j _
      have hu := norm_le_norm_sub_add ((coarseScale:ℂ)*A.coeff j) (a j:ℂ)
      rw [add_comm] at hu
      simpa using hu
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply add_le_add _ hg
      exact_mod_cast h.total

def quoteAt (w : ℕ) (s : Shape) (z : SignedWeight) (i : ℕ) :=
  coarsePriceAt w s.length (startAt s) z i

theorem integer_pair_bound {a : ℕ → ℤ} {A : ℂ[X]}
    (hg : discrepancy m A a ≤ x.loss)
    (price : ℕ → ℤ) (hM : ∑ j ∈ range m, (price j).natAbs ≤ L)
    (hv : ∑ j ∈ range m, price j * a j = v) :
    (∑ j ∈ range m,(price j:ℂ)/(2:ℂ)^c*A.coeff j).re ≤
      ((v:ℝ) + (x.loss:ℝ)*L)/(coarseScale*2^c) := by
  have hp (j : ℕ) (hj : j ∈ range m) : ‖(price j:ℂ)‖ ≤ (L:ℝ) := by
    have he := (single_le_sum (f := fun j => (price j).natAbs)
      (fun i _ => Nat.zero_le _) hj).trans hM
    simpa using (show ((price j).natAbs:ℝ) ≤ (L:ℝ) by exact_mod_cast he)
  have hv' : ∑ j ∈ range m, (price j:ℂ)*(a j:ℂ) = (v:ℂ) := by exact_mod_cast hv
  have hn : ‖(∑ j ∈ range m, (price j:ℂ)*((coarseScale:ℂ)*A.coeff j))-(v:ℂ)‖ ≤
      (x.loss:ℝ)*L := by
    rw [← hv',← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg L))
    rw [discrepancy,Finset.sum_mul]
    apply sum_le_sum
    intro j hj
    rw [← mul_sub,norm_mul,mul_comm ‖(price j:ℂ)‖]
    exact mul_le_mul_of_nonneg_left (hp j hj) (norm_nonneg ((coarseScale:ℂ)*A.coeff j-(a j:ℂ)))
  have hr := (Complex.re_le_norm _).trans hn
  rw [Complex.sub_re,Complex.intCast_re] at hr
  have hS : (coarseScale:ℂ) ≠ 0 := by unfold coarseScale frac; norm_num
  have he :
      ∑ j ∈ range m, (price j:ℂ)/(2:ℂ)^c*A.coeff j =
        (∑ j ∈ range m,(price j:ℂ)*((coarseScale:ℂ)*A.coeff j)) /
          (((coarseScale:ℝ)*2^c:ℝ):ℂ) := by
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    push_cast
    field_simp
  rw [he,Complex.div_ofReal_re]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith


private theorem lagrange_bound (s : Shape) (z : SignedWeight) (c : ℕ) :
    ((z.positiveMass+z.negativeMass:ℝ)/2^c) * ((82*8^s.degree)*charge precision s)
       ≤ (lagrange s z:ℝ)/((coarseScale:ℝ)*2^c) := by
  have hs : 0 < (coarseScale:ℝ) := by unfold coarseScale; positivity
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (DickmanNat.le_up _ _ (pow_pos (Nat.two_pow_pos _) _))
  rw [charge]
  push_cast
  apply le_of_eq
  field_simp

private theorem ceiling_bound (u : ℤ) (c : ℕ) :
    (u:ℝ)/(coarseScale*2^c) ≤ (- ((-u)/(2^32):ℤ):ℝ)/2^(precision+c) := by
  have hd : 0 < (2:ℤ)^32 := by norm_num
  have h : u ≤ - ((-u)/(2^32)) * (2:ℤ)^32 := by
    have hm := Int.emod_nonneg (-u) hd.ne'
    rw [Int.emod_def] at hm
    rw [neg_mul, mul_comm]
    linarith
  rw [show (coarseScale:ℝ) = 2^32 * 2^precision by
        rw [← pow_add, coarseScale,Nat.cast_pow,Nat.cast_ofNat]; rfl,
      mul_assoc, ← pow_add, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast h

theorem Spec.paid (h : Spec precision s P Q F)
    (hd : s.degree = 39 ∨ s.degree = 40)
    (hw : w ≤ 640) (hn : 0 < s.length) (hz : WeightSound w c s.length W z)
    (hzM : z.positiveMass + z.negativeMass ≤ 2^334)
    (hm : coarsePriceLast s.length (startAt s) < m)
    (ht : Tracks m (F 4) x)
    (hL : ∑ j ∈ range m, (quoteAt w s z j).natAbs ≤ L)
    (hv : ∀ a : ℕ → ℤ, Encoding m x a → ∑ j ∈ range m, quoteAt w s z j * a j = v) :
    ∑ i, W i * P.coeff i.val ≤ ((upperPrice s x z L v:ℤ):ℝ)/2^(precision+c) := by
  obtain ⟨a,ha,hg⟩ := ht
  have he (i : Fin s.length) :
      ‖(truncate s.length Q i:ℂ) -
        (C (16:ℂ)⁻¹*massKernel4*expand ℂ 16 (F 4)).coeff (startAt s+i.val)‖ ≤
         (82*8^s.degree)*charge precision s := by
    rw [← restore_four, add_comm (startAt s)]
    exact h.coeff hd i
  have hE : 0 ≤ (82*8^s.degree)*charge precision s := by unfold charge; positivity
  have hq := priceCoarseUpper hw hn hz hzM (F 4) hm h.budget.lower hE he
  have hv' := integer_pair_bound (c := c) hg _ hL (hv a ha)
  have hϵ := lagrange_bound s z c
  have hG := mass_tracks ha hg
  apply le_trans (h.upper_base hz)
  apply le_trans (add_le_add (hq.trans (add_le_add (add_le_add hv' hϵ)
    (div_le_div_of_nonneg_right hG (by positivity)))) le_rfl)
  unfold upperPrice
  dsimp
  apply le_trans _ (ceiling_bound _ c)
  push_cast
  rw [show (coarseScale:ℝ)=2^32*2^precision by
        rw [← pow_add,coarseScale,Nat.cast_pow,Nat.cast_ofNat];rfl]
  exact le_of_eq (by ring)

end
end Physical186.Coarse
end

section
namespace Physical186.Coarse

open Polynomial Finset SourceCertificate SourceCertificate.Symbols

noncomputable section

/-- The radial weights for one symbolic output slot, in local coordinates. -/
def outputWeight (b : Block) (W : Radial) (u : Use) (i : Fin (b.slot u).length) : ℝ :=
  groupPrice W u.labels ((b.slot u).offset + i.val)

/-- The exact contribution of the polynomial in an output register. -/
def outputValue (b : Block) (A : ℕ → ℝ[X]) (W : Radial) (u : Use) : ℝ :=
  ∑ i : Fin (b.slot u).length,
    outputWeight b W u i * ((expressions A b.gates []).getD u.idx 0).coeff i.val

theorem outputValue_eq (b : Block) (A : ℕ → ℝ[X]) (W : Radial) (u : Use)
    {first length : ℕ} (hf : first = (b.slot u).offset) (hl : length = (b.slot u).length) :
    outputValue b A W u = ∑ i : Fin length,
      groupPrice W u.labels (first+i.val) * ((expressions A b.gates []).getD u.idx 0).coeff i.val := by
  subst first
  subst length
  rfl

variable {b : Block} {P : Symbols.Table} {A : ℕ → ℝ[X]} {W : Radial} {stop c : ℕ}

theorem outputWeight_sound {pack : Pack} (hp : b.ValidPrice W pack c)
    {u : Use} (hu : u ∈ b.outs) {first length : ℕ}
    (hf : first = (b.slot u).offset) (hl : length = (b.slot u).length) :
    WeightSound lanes c length (fun i => groupPrice W u.labels (first+i.val)) (b.price pack u) := by
  subst first
  subst length
  exact hp u hu

theorem partialValue_eq (hf : b.fits stop = true)
    (hs : ∀ i, Holds P (input b.atoms i) (A i)) {u : Use} (hu : u ∈ b.outs) :
    b.partialValue P stop W u = outputValue b A W u := by
  obtain ⟨hmatch, hend, _⟩ := b.matches hf hu
  change (∑ i ∈ range stop, groupPrice W u.labels i * (Symbols.eval P (b.slot u).support).coeff i) = _
  rw [← hend, weighted hs hmatch]
  rfl

/-- A block receipt follows from directed values for its output registers. -/
theorem block_upper (hf : b.fits stop = true)
    (hs : ∀ i, Holds P (input b.atoms i) (A i))
    (pay : Use → ℤ) (hpay : ∀ u ∈ b.outs, outputValue b A W u ≤ (pay u : ℝ)/2^(precision+c))
    {z : ℤ} (hz : (b.outs.map pay).sum ≤ z) :
    actual P stop W b ≤ (z : ℝ)/2^(precision+c) := by
  rw [actual_eq]
  apply le_trans (list_bound _ pay _ fun u hu => ?_)
    (div_le_div_of_nonneg_right (Int.cast_le.mpr hz) (by positivity))
  rw [partialValue_eq hf hs hu]
  exact hpay u hu

/-- Supply the certified slot weights to the directed register calculation. -/
theorem block_upper_of_price {pack : Pack} (hf : b.fits stop = true)
    (hs : ∀ i, Holds P (input b.atoms i) (A i)) (hp : b.ValidPrice W pack c)
    (pay : Use → ℤ)
    (hpay : ∀ u ∈ b.outs, WeightSound lanes c (b.slot u).length
        (outputWeight b W u) (b.price pack u) →
      outputValue b A W u ≤ (pay u : ℝ)/2^(precision+c))
    {z : ℤ} (hz : (b.outs.map pay).sum ≤ z) :
    actual P stop W b ≤ (z : ℝ)/2^(precision+c) :=
  block_upper hf hs pay (fun u hu => hpay u hu (hp u hu)) hz

end
end Physical186.Coarse
end

section
namespace Physical186.Coarse
open Polynomial Finset SourceCertificate

structure Cell where
  info : Shape
  data : Column
  ok : Bool

def Cell.missing : Cell := ⟨⟨0,0,0,0,0,0⟩,empty,false⟩

def seed (m offset : ℕ) (a : Stored) : Cell :=
  let u := exactMass lanes a.row
  let k := varFast lanes a.length a.row.packed
  ⟨Shape.input offset k ⟨a.length,u⟩,evenInput m offset a.length a.row.packed,
    decide (u.massBound ≤ 2^286 ∧ atomLength offset a.length ≤ m ∧ m ≤ 2^17)⟩

def starting (m : ℕ) (as : List RankAtom) (atom : ℕ → Stored) (i : ℕ) :=
  seed m (as[i]?.getD ⟨0,0,0,0⟩).offset (atom i)

def Cell.merge (a b : Cell) (m n : ℕ) : Cell :=
  ⟨a.info.add b.info n, plus m a.data b.data, a.ok && b.ok && decide
    (n ≤ a.info.length ∧ n ≤ b.info.length ∧ a.info.first = b.info.first ∧
     a.info.degree = b.info.degree)⟩

def Cell.prod (a b : Cell) (m n : ℕ) : Cell :=
  ⟨a.info.mul b.info n precision, times m a.data b.data, a.ok && b.ok && decide
    (n ≤ a.info.length ∧ n ≤ b.info.length ∧ a.data.mass*b.data.mass<half)⟩

def Cell.move (a : Cell) (l : ℕ) : Cell :=
  ⟨a.info.shift l,a.data,a.ok && decide (l≤a.info.first)⟩

def Cell.multiple (a : Cell) (m c : ℕ) : Cell :=
  ⟨a.info.scale c,scaled m c a.data,a.ok⟩

def Cell.accepts (a : Cell) (m : ℕ) (z : SignedWeight) :=
  a.ok && decide ((a.info.degree = 39 ∨ a.info.degree = 40) ∧ 0 < a.info.length ∧
    z.positiveMass+z.negativeMass ≤ 2^334 ∧ coarsePriceLast a.info.length (startAt a.info) < m ∧
    priceL1 lanes a.info.length (startAt a.info) z * a.data.mass < half)

def Cell.receipt (a : Cell) (m : ℕ) (z : SignedWeight) :=
  upperPrice a.info a.data z (priceL1 lanes a.info.length (startAt a.info) z)
    (priceDot lanes a.info.length (startAt a.info) m z a.data)

noncomputable section

def Valid (m : ℕ) (a : Cell) (P : ℝ[X]) : Prop :=
  a.ok = true → ∃ Q F, Spec precision a.info P Q F ∧ Tracks m (F 4) a.data

variable {m : ℕ} {a b : Cell} {P R : ℝ[X]}

theorem Valid.seed {v : Stored} (h : Realizes lanes precision v P) (m offset : ℕ) :
    Valid m (seed m offset v) P := by
  have h₀ : Sound lanes precision v.length P v.row := h
  have h₁ := h₀.exactMass
  let t : Stored := ⟨v.length,exactMass lanes v.row⟩
  have hp : t.row.packed = v.row.packed := by
    dsimp [t,exactMass]; split <;> rfl
  intro hh
  obtain ⟨hmass,hkn,hm⟩ := of_decide_eq_true hh
  have hcap : ∀ i<t.length, PackedNat.get lanes t.row.packed i ≤ 2^286 := by
    intro i hi
    exact (single_le_sum (f := PackedNat.get lanes t.row.packed)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans (h₁.mass_le.trans hmass)
  have hvar := variation_estimate_fast (offset := offset) h₁ (by decide)
    (lt_of_le_of_lt hmass (by apply Nat.pow_lt_pow_right (by decide); decide))
  have hspec := Spec.input (a := t) (w := lanes) (b := precision) (u := offset)
    (k := varFast lanes t.length t.row.packed) (P := P) h₁ hvar.le
  have ht := Tracks.evenInput (n := m) (first := offset) (len := t.length) (a := t.row) hcap hkn hm
  rw [hp] at ht hspec
  exact ⟨_,_,hspec,ht⟩

theorem Valid.merge (ha : Valid m a P) (hb : Valid m b R) (n : ℕ) :
    Valid m (a.merge b m n) (P+R) := by
  intro h
  simp only [Cell.merge,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨Q,F,hf,ht⟩ := ha h.1.1
  obtain ⟨S,G,hg,hu⟩ := hb h.1.2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.2
  exact ⟨_,_,hf.add hg h₁ h₂ h₃ h₄,ht.add hu⟩

theorem Valid.prod (ha : Valid m a P) (hb : Valid m b R) (n : ℕ) :
    Valid m (a.prod b m n) (P*R) := by
  intro h
  simp only [Cell.prod,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨Q,F,hf,ht⟩ := ha h.1.1
  obtain ⟨S,G,hg,hu⟩ := hb h.1.2
  obtain ⟨h₁,h₂,h₃⟩ := h.2
  exact ⟨_,_,hf.mul hg h₁ h₂,ht.mul hu h₃⟩

theorem Valid.move (ha : Valid m a P) (l : ℕ) : Valid m (a.move l) (X^l * P) := by
  intro h
  simp only [Cell.move,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨Q,F,hf,ht⟩ := ha h.1
  exact ⟨_,_,hf.shift h.2,ht⟩

theorem Valid.multiple (ha : Valid m a P) (c : ℕ) :
    Valid m (a.multiple m c) (C (c:ℝ)*P) := by
  intro h
  obtain ⟨Q,F,hf,ht⟩ := ha h
  exact ⟨_,_,hf.scale c,ht.scale c⟩

theorem Valid.receipt (ha : Valid m a P) {c : ℕ} {W : Fin a.info.length → ℝ}
    {z : SignedWeight} (hz : WeightSound lanes c a.info.length W z)
    (ho : a.accepts m z = true) :
    (∑ i, W i * P.coeff i.val) ≤ (a.receipt m z : ℝ)/2^(precision+c) := by
  simp only [Cell.accepts,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨Q,F,hf,ht⟩ := ha ho.1
  obtain ⟨hd,hn,hM,hm,hL⟩ := ho.2
  refine hf.paid hd (by decide) hn hz hM hm ht (priceL1_bound z) ?_
  exact fun ds hs => (priceDot_eq hm hs (priceL1_bound z) hL).symm

end
end Physical186.Coarse
end

section
namespace Physical186.Coarse
open Polynomial Finset SourceCertificate SourceCertificate.Symbols

abbrev Bank := Pages.File Cell

def read (s : Bank) (i : ℕ) : Cell := Pages.load Cell.missing s i

def applyGate (m : ℕ) (init : ℕ → Cell) (s : Bank) : Gate → Cell
  | .input i => init i
  | .add n i j => Cell.merge (read s i) (read s j) m n
  | .mul n i j => Cell.prod (read s i) (read s j) m n
  | .scale c i => Cell.multiple (read s i) m c
  | .shift l i => Cell.move (read s i) l

def advance (m : ℕ) (init : ℕ → Cell) (s : Bank) (g : Gate) :=
  Pages.push (applyGate m init s g) s

def evaluateBank (m : ℕ) (init : ℕ → Cell) (gates : List Gate) (s : Bank := []) :=
  gates.foldl (advance m init) s

def outputOK (m : ℕ) (s : Bank) (pack : Pack) (b : Block) (u : Use) :=
  let a := read s u.idx
  let z := pack u.labels a.info.first a.info.length
  decide ((a.info.first,a.info.length)=Pages.shapeLoad (Pages.dimensions b) u.idx) &&
    a.accepts m z

def outputPay (m : ℕ) (s : Bank) (pack : Pack) (u : Use) :=
  let a := read s u.idx
  let z := pack u.labels a.info.first a.info.length
  a.receipt m z

def settled (m : ℕ) (s : Bank) (pack : Pack) (b : Block) (due : ℤ) :=
  b.outs.all (outputOK m s pack b) && decide ((b.outs.map (outputPay m s pack)).sum ≤ due)

noncomputable section

variable {m c stop : ℕ} {init : ℕ → Cell} {A : ℕ → ℝ[X]} {s : Bank} {P : List ℝ[X]}
  {W : Radial} {pack : Pack} {b : Block} {Y : Symbols.Table} {due : ℤ}

theorem read_valid (h : List.Forall₂ (Valid m) s.flatten P) (i : ℕ) :
    Valid m (read s i) (P.getD i 0) := by
  rw [read,Pages.load_eq]
  generalize s.flatten = reg at *
  induction h generalizing i with
  | nil =>
    have hf : Valid m Cell.missing 0 := fun h => by cases h
    simpa [List.getD] using hf
  | cons hu _ ih =>
    cases i with
    | zero => exact hu
    | succ i => exact ih i

theorem gate_valid (hi : ∀ i, Valid m (init i) (A i))
    (hs : List.Forall₂ (Valid m) s.flatten P) (g : Gate) :
    Valid m (applyGate m init s g) (g.form A P) := by
  cases g with
  | input i => exact hi i
  | add n i j => exact (read_valid hs i).merge (read_valid hs j) n
  | mul n i j => exact (read_valid hs i).prod (read_valid hs j) n
  | scale a i => exact (read_valid hs i).multiple a
  | shift l i => exact (read_valid hs i).move l

theorem bank_valid (hi : ∀ i, Valid m (init i) (A i))
    (hs : List.Forall₂ (Valid m) s.flatten P) (g : List Gate) :
    List.Forall₂ (Valid m) (evaluateBank m init g s).flatten (expressions A g P) := by
  induction g generalizing s P with
  | nil => exact hs
  | cons g rest ih =>
    rw [expressions]
    refine ih (s := advance m init s g) ?_
    rw [advance,Pages.flatten_push]
    exact .cons (gate_valid hi hs g) hs

def Registers (m : ℕ) (b : Block) (A : ℕ → ℝ[X]) (s : Bank) :=
  List.Forall₂ (Valid m) s.flatten (expressions A b.gates [])

theorem registers {atom : ℕ → Stored} (ha : ∀ i, Realizes lanes precision (atom i) (A i)) :
    Registers m b A (evaluateBank m (starting m b.atoms atom) b.gates) :=
  bank_valid (fun i => Valid.seed (ha i) _ _) (s := []) (P := []) .nil b.gates

theorem Registers.row (hs : Registers m b A s) (hp : b.ValidPrice W pack c)
    {u : Use} (hu : u ∈ b.outs) (ho : outputOK m s pack b u = true) :
    outputValue b A W u ≤ ((outputPay m s pack u:ℤ):ℝ)/2^(precision+c) := by
  simp only [outputOK,Bool.and_eq_true,decide_eq_true_eq,Pages.dimensions_spec,Pages.shape,
    Prod.mk.injEq] at ho
  obtain ⟨⟨hf,hl⟩,ha⟩ := ho
  rw [outputValue_eq b A W u hf hl]
  have hw := outputWeight_sound hp hu hf hl
  rw [Block.price,← hf,← hl] at hw
  exact (read_valid hs u.idx).receipt hw ha

theorem Registers.upper (hr : Registers m b A s) (hf : b.fits stop = true)
    (ha : ∀ i, Holds Y (Symbols.input b.atoms i) (A i)) (hp : b.ValidPrice W pack c)
    (hok : settled m s pack b due = true) :
    actual Y stop W b ≤ (due:ℝ)/2^(precision+c) := by
  simp only [settled,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hok
  exact block_upper hf ha _ (fun u hu => hr.row hp hu (hok.1 u hu)) hok.2

end
end Physical186.Coarse
end

section
namespace Physical186.Coarse
open PrimeGap186 Polynomial Finset SourceCertificate SourceCertificate.Symbols

theorem output_dimensions {m : ℕ} {s : Bank} {pack : Pack} {b : Block} {u : Use}
    (h : outputOK m s pack b u = true) :
    (read s u.idx).info.first = (b.slot u).offset ∧ (read s u.idx).info.length = (b.slot u).length ∧
    massFits (b.price pack u) lanes := by
  simp only [outputOK,Bool.and_eq_true,decide_eq_true_eq,Pages.dimensions_spec,Pages.shape,
    Prod.mk.injEq,Cell.accepts] at h
  obtain ⟨hf,hl⟩ := h.1
  have ht := h.2.2.2.2.1
  refine ⟨hf,hl,?_⟩
  rw [Block.price,←hf,←hl]
  have hw : 2^334 < (2:ℕ)^lanes := Nat.pow_lt_pow_right (by decide) (by decide)
  exact ⟨lt_of_le_of_lt ((Nat.le_add_right _ _).trans ht) hw,
         lt_of_le_of_lt ((Nat.le_add_left _ _).trans ht) hw⟩

theorem fits_of_settled {m : ℕ} {s : Bank} {pack : Pack} {b : Block} {due : ℤ}
    (h : settled m s pack b due = true) : b.fitsPack lanes pack = true := by
  rw [Block.fitsPack,List.all_eq_true]
  intro u hu
  apply decide_eq_true
  rw [Pages.cost,Pages.get_eq]
  exact (output_dimensions (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 u hu)).2.2

noncomputable section

def ledger (m : ℕ) (atom : ℕ → Stored) (pack : Pack) (x : Piece) :=
  let b := x.1
  let s := evaluateBank m (starting m b.atoms atom) b.gates
  settled m s pack b x.2

def checkJet (f : Jets.Family) (pack : Pack) (x : Piece) :=
  let a := x.1
  f.layoutCheck a.atoms && f.offsets a.atoms &&
    ledger (coarseLen (a.atoms.foldl (fun v t => max v t.end) 0)) (f.storage a.atoms) pack x

def checkPalm (p : RankData) (pack : Pack) (x : Piece) :=
  let a := x.1
  p.atomLayoutCheck a.atoms && RankData.sameStarts a.atoms && a.atoms.all p.supportOK &&
    ledger (coarseLen (a.atoms.foldl (fun v t => max v t.end) 0)) (p.packedAtoms a.atoms) pack x

variable {stop c : ℕ} {W : Radial} {x : Piece} {pack : Pack}

theorem jetVerified {f : Jets.Family} (hf : f.Bounded)
    (hP : x.1.fits stop=true → x.1.fitsPack lanes pack=true → x.1.ValidPrice W pack c)
    (h : checkJet f pack x=true) : Symbols.Certified (f.views N) stop W c x := by
  intro hc
  simp only [checkJet,ledger,Bool.and_eq_true] at h
  refine (registers (f.storage_sound hf h.1.1)).upper hc
    (f.holds hf h.1.1 h.1.2) (hP hc (fits_of_settled h.2)) h.2

theorem palmVerified {p : RankData} {B : RankBand} (hr : p.Ready B) (ho : 1<p.order)
    (hb : p.bUp≤N) (ha : p.aDown≤N+1)
    (hP : x.1.fits stop=true → x.1.fitsPack lanes pack=true → x.1.ValidPrice W pack c)
    (h : checkPalm p pack x=true) : Symbols.Certified p.fullFeed stop W c x := by
  intro hc
  simp only [checkPalm,ledger,Bool.and_eq_true] at h
  refine (registers (rank_realizes hr ho hb ha h.1.1.1)).upper hc
    (p.full_symbolic_input hr ho h.1.1.1 h.1.1.2 h.1.2) (hP hc (fits_of_settled h.2)) h.2

end
end Physical186.Coarse
end

section
open PrimeGap186 Polynomial Finset
namespace Physical186.Coarse
open PackedNat SourceCertificate

theorem quotedShort_digit {n orig i : ℕ} {z : SignedWeight}
    (hc : ∀ j < n,((get lanes z.positiveReversed j:ℤ)-get lanes z.negativeReversed j).natAbs≤2^334)
    (hi : i < coarsePriceLength n orig) :
    get 640 (quotedShort n orig z) i = get 640 (coarsePriceWord lanes n orig z) i := by
  dsimp only [quotedShort]
  split
  · rename_i hd
    exact clippedQuote_digit (by decide) hd.1 hc hd.2.1 hd.2.2 hi
  · rfl

def Cell.quote (a : Cell) (m : ℕ) (z : SignedWeight) : Bool × ℤ :=
  let n := a.info.length
  let orig := startAt a.info
  let word := quotedWindow n orig z
  let L := readPriceMass (coarsePriceLength n orig) word
  let v := readPriceDot n orig m word a.data
  (a.ok && decide ((a.info.degree = 39 ∨ a.info.degree = 40) ∧ 0<n ∧
    z.positiveMass+z.negativeMass≤2^334 ∧ coarsePriceLast n orig < m ∧ L*a.data.mass < half),
   upperPrice a.info a.data z L v)

theorem Valid.quote {m : ℕ} {a : Cell} {P : ℝ[X]} (ha : Valid m a P)
    {c : ℕ} {W : Fin a.info.length → ℝ} {z : SignedWeight} (hz : WeightSound lanes c a.info.length W z)
    (ho : (a.quote m z).1 = true) :
    (∑ i, W i * P.coeff i.val) ≤ ((a.quote m z).2:ℝ)/2^(precision+c) := by
  simp only [Cell.quote,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨Q,F,hf,ht⟩ := ha ho.1
  obtain ⟨hd,hn,hM,hm,hL⟩ := ho.2
  let n := a.info.length
  let orig := startAt a.info
  let word := quotedWindow n orig z
  have hword (i : ℕ) (hi : i < coarsePriceLength n orig) :
      get 640 word i = get 640 (coarsePriceWord lanes n orig z) i :=
    quotedWindow_digit (WeightSound.priceDigitsBound hz hM) hi
  have hmass := readPriceMass_bound (w:=lanes) (n:=n) (orig:=orig) (m:=m) z hword
  exact hf.paid hd (by decide) hn hz hM hm ht hmass
    (fun _ hs => (readPriceDot_eq hm hs hword hmass hL).symm)

open SourceCertificate.Symbols

def outputQuote (m : ℕ) (s : Bank) (pack : Pack) (b : Block) (u : Use) : Bool × ℤ :=
  let a := read s u.idx
  let z := pack u.labels a.info.first a.info.length
  let q := a.quote m z
  (decide ((a.info.first,a.info.length)=Pages.shapeLoad (Pages.dimensions b) u.idx) && q.1, q.2)

def settledQuote (m : ℕ) (s : Bank) (pack : Pack) (b : Block) (due : ℤ) :=
  let rows := b.outs.map (outputQuote m s pack b)
  rows.all Prod.fst && decide ((rows.map Prod.snd).sum ≤ due)

noncomputable section

private theorem quoteDimensions {m : ℕ} {s : Bank} {pack : Pack} {b : Block} {u : Use}
    (h : (outputQuote m s pack b u).1 = true) :
    (read s u.idx).info.first = (b.slot u).offset ∧ (read s u.idx).info.length = (b.slot u).length ∧
    massFits (b.price pack u) lanes := by
  simp only [outputQuote,Bool.and_eq_true,decide_eq_true_eq,Pages.dimensions_spec,Pages.shape,
    Prod.mk.injEq,Cell.quote] at h
  obtain ⟨hf,hl⟩ := h.1
  have ht := h.2.2.2.2.1
  refine ⟨hf,hl,?_⟩
  rw [Block.price,←hf,←hl]
  have hw : 2^334 < (2:ℕ)^lanes := Nat.pow_lt_pow_right (by decide) (by decide)
  exact ⟨lt_of_le_of_lt ((Nat.le_add_right _ _).trans ht) hw,
         lt_of_le_of_lt ((Nat.le_add_left _ _).trans ht) hw⟩

theorem fits_of_quote {m : ℕ} {s : Bank} {pack : Pack} {b : Block} {due : ℤ}
    (h : settledQuote m s pack b due = true) : b.fitsPack lanes pack = true := by
  rw [Block.fitsPack,List.all_eq_true]
  intro u hu
  apply decide_eq_true
  rw [Pages.cost,Pages.get_eq]
  have ht := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1
  exact (quoteDimensions (ht (outputQuote m s pack b u) (List.mem_map_of_mem hu))).2.2

set_option maxRecDepth 8192 in
theorem Registers.rowQuote {m c : ℕ} {s : Bank} {pack : Pack} {b : Block} {A : ℕ → ℝ[X]} {W : Radial}
    (hs : Registers m b A s) (hp : b.ValidPrice W pack c)
    {u : Use} (hu : u ∈ b.outs) (ho : (outputQuote m s pack b u).1 = true) :
    outputValue b A W u ≤ (((outputQuote m s pack b u).2:ℤ):ℝ)/2^(precision+c) := by
  simp only [outputQuote,Bool.and_eq_true,decide_eq_true_eq,Pages.dimensions_spec,Pages.shape,
    Prod.mk.injEq] at ho
  obtain ⟨⟨hf,hl⟩,ha⟩ := ho
  rw [outputValue_eq b A W u hf hl]
  have hw := outputWeight_sound hp hu hf hl
  rw [Block.price,← hf,← hl] at hw
  exact (read_valid hs u.idx).quote hw ha

theorem Registers.upperQuote {m c stop : ℕ} {s : Bank} {pack : Pack} {b : Block} {A : ℕ → ℝ[X]}
    {W : Radial} {Y : Symbols.Table} {due : ℤ}
    (hr : Registers m b A s) (hf : b.fits stop = true)
    (ha : ∀ i, Holds Y (Symbols.input b.atoms i) (A i)) (hp : b.ValidPrice W pack c)
    (hok : settledQuote m s pack b due = true) :
    actual Y stop W b ≤ (due:ℝ)/2^(precision+c) := by
  simp only [settledQuote,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.map_map] at hok
  exact block_upper hf ha _ (fun u hu => hr.rowQuote hp hu
    (hok.1 (outputQuote m s pack b u) (List.mem_map_of_mem hu))) hok.2

def ledgerQuote (m : ℕ) (atom : ℕ → Stored) (pack : Pack) (x : Piece) :=
  let b := x.1
  let s := evaluateBank m (starting m b.atoms atom) b.gates
  settledQuote m s pack b x.2

def checkJetQuote (f : Jets.Family) (pack : Pack) (x : Piece) :=
  let a := x.1
  f.layoutCheck a.atoms && f.offsets a.atoms &&
    ledgerQuote (coarseLen (a.atoms.foldl (fun v t => max v t.end) 0)) (f.storage a.atoms) pack x

def checkPalmQuote (p : RankData) (pack : Pack) (x : Piece) :=
  let a := x.1
  p.atomLayoutCheck a.atoms && RankData.sameStarts a.atoms && a.atoms.all p.supportOK &&
    ledgerQuote (coarseLen (a.atoms.foldl (fun v t => max v t.end) 0)) (p.packedAtoms a.atoms) pack x

variable {stop c : ℕ} {W : Radial} {x : Piece} {pack : Pack}

theorem jetVerifiedQuote {f : Jets.Family} (hf : f.Bounded)
    (hP : x.1.fits stop=true → x.1.fitsPack lanes pack=true → x.1.ValidPrice W pack c)
    (h : checkJetQuote f pack x=true) : Symbols.Certified (f.views N) stop W c x := by
  intro hc
  simp only [checkJetQuote,ledgerQuote,Bool.and_eq_true] at h
  exact (registers (f.storage_sound hf h.1.1)).upperQuote hc
    (f.holds hf h.1.1 h.1.2) (hP hc (fits_of_quote h.2)) h.2

theorem palmVerifiedQuote {p : RankData} {B : RankBand} (hr : p.Ready B) (ho : 1<p.order)
    (hb : p.bUp≤N) (ha : p.aDown≤N+1)
    (hP : x.1.fits stop=true → x.1.fitsPack lanes pack=true → x.1.ValidPrice W pack c)
    (h : checkPalmQuote p pack x=true) : Symbols.Certified p.fullFeed stop W c x := by
  intro hc
  simp only [checkPalmQuote,ledgerQuote,Bool.and_eq_true] at h
  exact (registers (rank_realizes hr ho hb ha h.1.1.1)).upperQuote hc
    (p.full_symbolic_input hr ho h.1.1.1 h.1.1.2 h.1.2) (hP hc (fits_of_quote h.2)) h.2

end

end Physical186.Coarse
end

section
namespace Physical186.Coarse.Graph
open SourceCertificate

/-- Attach a row's parameters to each chunk without rewriting the gate words. -/
def instantiate (template : List (ℕ × ℕ)) (constants parameters : ℕ) : List Chunk :=
  template.map fun (count, packed) => ⟨count, packed, constants, parameters⟩

end Physical186.Coarse.Graph
end

section
namespace Physical186.Coarse.Graph
open SourceCertificate SourceCertificate.Symbols

/-- The part of a gate that contributes to its symbolic monomial. -/
inductive SupportGate where
  | input (i : ℕ)
  | add (i j : ℕ)
  | mul (i j : ℕ)
  | scale (c i : ℕ)
  | shift (i : ℕ)
  deriving DecidableEq

def supportGate : Gate → SupportGate
  | .input i => .input i
  | .add _ i j => .add i j
  | .mul _ i j => .mul i j
  | .scale c i => .scale c i
  | .shift _ i => .shift i

def supportAtom (a : RankAtom) : Poly := Symbols.atom a.power a.channel

private def supportStep (a s : List Poly) : SupportGate → Poly
  | .input i => a.getD i []
  | .add i j => Symbols.add (s.getD i []) (s.getD j [])
  | .mul i j => Symbols.mul (s.getD i []) (s.getD j [])
  | .scale c i => Symbols.scale c (s.getD i [])
  | .shift i => s.getD i []

private theorem support_get (s : List Slot) (i : ℕ) :
    (pick s i).support = (s.map Slot.support).getD i [] :=
  (List.getD_map s (d := Slot.empty) Slot.support).symm

private theorem support_step (a : List RankAtom) (s : List Slot) (g : Gate) :
    (step a s g).support = supportStep (a.map supportAtom) (s.map Slot.support) (supportGate g) := by
  cases g with
  | input i =>
    unfold step input supportStep supportGate
    rw [← List.getD_map (a.map start) (d := Slot.empty) Slot.support, List.map_map]
    rfl
  | add n i j => exact congrArg₂ Symbols.add (support_get s i) (support_get s j)
  | mul n i j => exact congrArg₂ Symbols.mul (support_get s i) (support_get s j)
  | scale c i => exact congrArg (Symbols.scale c) (support_get s i)
  | shift l i => exact support_get s i

private def supportRun (a : List Poly) : List SupportGate → List Poly → List Poly
  | [], s => s
  | g::gs, s => supportRun a gs (supportStep a s g :: s)

private theorem support_run (a : List RankAtom) (gates : List Gate)
    (s : List Slot) (ok : Bool) :
    (run a gates s ok).2.map Slot.support =
      supportRun (a.map supportAtom) (gates.map supportGate) (s.map Slot.support) := by
  induction gates generalizing s ok with
  | nil => rfl
  | cons g gs ih =>
    rw [run, ih, List.map_cons, List.map_cons, supportRun, support_step]

theorem entries_of_support {b t : Block}
    (ha : b.atoms.map supportAtom = t.atoms.map supportAtom)
    (hg : b.gates.map supportGate = t.gates.map supportGate)
    (hu : b.outs = t.outs) : b.entries = t.entries := by
  have hrec : b.record.2.map Slot.support = t.record.2.map Slot.support := by
    rw [Block.record, Block.record, support_run, support_run, ha, hg]
  unfold Block.entries
  rw [hu]
  apply congrArg (t.outs.flatMap)
  funext u
  have hs : (b.slot u).support = (t.slot u).support := by
    change (pick b.record.2 u.idx).support = (pick t.record.2 u.idx).support
    rw [support_get, support_get, hrec]
  rw [hs]

open Pages in
private def slotShape (s : File Slot) : File (ℕ × ℕ) :=
  s.map (List.map shape)

open Pages in
private theorem shape_push (x : Slot) (s : File Slot) :
    slotShape (push x s) = push (shape x) (slotShape s) := by
  cases s with
  | nil => rfl
  | cons a s =>
    simp only [push, slotShape, List.map_cons, List.length_map]
    split <;> rfl

open Pages in
private theorem shape_load (s : File Slot) (i : ℕ) :
    shapeLoad (slotShape s) i = shape (atSlot s i) := by
  induction s generalizing i with
  | nil => rfl
  | cons a s ih =>
    simp only [slotShape, List.map_cons, shapeLoad, atSlot, load, List.length_map]
    split_ifs
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, shape]
      cases a[i]? <;> rfl
    · exact ih _

open Pages in
private def fitsShape (s : File (ℕ × ℕ)) : Gate → Bool
  | .input _ => true
  | .add n i j => decide (n ≤ (shapeLoad s i).2 ∧ n ≤ (shapeLoad s j).2 ∧
      (shapeLoad s i).1 = (shapeLoad s j).1)
  | .mul n i j => decide (n ≤ (shapeLoad s i).2 ∧ n ≤ (shapeLoad s j).2)
  | .scale _ _ => true
  | .shift l i => decide (l ≤ (shapeLoad s i).1)

open Pages in
private theorem fits_shape (s : File Slot) (g : Gate) :
    fitsShape (slotShape s) g = ok s g := by
  cases g <;> simp only [fitsShape, ok, shape_load, shape]

open Pages in
private def playShape (atoms : List RankAtom) :
    List Gate → File (ℕ × ℕ) → Bool → Bool × File (ℕ × ℕ)
  | [], s, good => (good, s)
  | g::gs, s, good => playShape atoms gs (push (nextShape atoms s g) s) (good && fitsShape s g)

open Pages in
private theorem play_shape (a : List RankAtom) (gs : List Gate) (s : File Slot) (good : Bool) :
    playShape a gs (slotShape s) good = ((play a gs s good).1, slotShape (play a gs s good).2) := by
  induction gs generalizing s good with
  | nil => rfl
  | cons g gs ih =>
    have hn : nextShape a (slotShape s) g = shape (next a s g) := by
      cases g <;> simp only [nextShape, next, shape_load, shape,
        Symbols.plus, Symbols.times, Symbols.scal, Symbols.move]
    rw [play, playShape, fits_shape, hn, ← shape_push, ih]

/-- Check register dimensions without evaluating any symbolic polynomial. -/
def fastCheck (b : Block) (stop : ℕ) : Bool :=
  let r := playShape b.atoms b.gates [] true
  r.1 && b.outs.all fun u =>
    let q := Pages.shapeLoad r.2 u.idx
    decide (q.1+q.2=stop ∧ 0<q.2)

theorem play_record (b : Block) :
    ((Pages.play b.atoms b.gates [] true).1,(Pages.play b.atoms b.gates [] true).2.flatten) =
      b.record := Pages.play_eq b.atoms b.gates [] true

theorem play_slot (b : Block) (u : Use) :
    Pages.atSlot (Pages.play b.atoms b.gates [] true).2 u.idx = b.slot u := by
  rw [Pages.atSlot, Pages.load_eq, show (Pages.play b.atoms b.gates [] true).2.flatten =
    b.record.2 from congrArg Prod.snd (play_record b)]
  rfl

theorem fastCheck_eq (b : Block) (stop : ℕ) : fastCheck b stop = Pages.check b stop := by
  rw [Pages.check_eq]
  unfold fastCheck Block.fits
  rw [show playShape b.atoms b.gates [] true =
    ((Pages.play b.atoms b.gates [] true).1, slotShape (Pages.play b.atoms b.gates [] true).2)
      from play_shape b.atoms b.gates [] true]
  simp only [shape_load, play_slot, Pages.shape]
  have he : (Pages.play b.atoms b.gates [] true).1 = b.record.1 :=
    congrArg Prod.fst (play_record b)
  rw [he]

theorem fastCheck_parts (b : Block) (other : List Use) (stop : ℕ)
    (h : fastCheck {b with outs := b.outs ++ other} stop = true) :
    Pages.check b stop = true ∧ Pages.check {b with outs := other} stop = true := by
  rw [← fastCheck_eq, ← fastCheck_eq]
  simp only [fastCheck, List.all_append, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩

/-- Reuse a template's symbolic cover once the concrete block's dimensions pass. -/
theorem schedule_of_support {b t : Block} {stop : ℕ} {chs : List ℕ} {target : ℕ → Poly} {z : ℤ}
    (hf : Pages.check b stop = true)
    (ha : b.atoms.map supportAtom = t.atoms.map supportAtom)
    (hg : b.gates.map supportGate = t.gates.map supportGate)
    (hu : b.outs = t.outs)
    (ht : complete (labels chs) target (Pages.entries t) = true) :
    Schedule stop chs target [(b, z)] := by
  simpa [Schedule, blockList, Pages.agree, hf, Pages.entries_eq,
    entries_of_support ha hg hu] using ht

end Physical186.Coarse.Graph
end

section
namespace Physical186.Coarse.Graph
open SourceCertificate SourceCertificate.Symbols PackedNat

def readShape (z i : ℕ) : ℕ × ℕ :=
  let lane := get 36 z i
  (get 18 lane 0, get 18 lane 1)

private def pushShape (z : ℕ) (a : ℕ × ℕ) : ℕ :=
  (z <<< 36)+a.1+(a.2 <<< 18)

private theorem read_zero (i : ℕ) : readShape 0 i = (0,0) := by
  simp [readShape, get_eq_div_mod]

private theorem read_push_zero (z : ℕ) (a : ℕ × ℕ)
    (ha : a.1 < 2^18) (hb : a.2 < 2^18) : readShape (pushShape z a) 0 = a := by
  have hsum (u : ℕ) : u*68719476736 + a.1 + a.2*262144 =
      a.1 + a.2*262144 + u*68719476736 := by omega
  have hsmall : a.1 + a.2*262144 < 68719476736 := by omega
  have ha' : a.1 < 262144 := ha
  have hb' : a.2 < 262144 := hb
  have hdiv : (a.1 + a.2*262144) / 262144 = a.2 := by omega
  have hmod : (a.1 + a.2*262144) % 262144 = a.1 := by omega
  simp only [readShape, pushShape, get_eq_div_mod, Nat.shiftLeft_eq, pow_zero, Nat.div_one, pow_one]
  change (((z*68719476736 + a.1 + a.2*262144) % 68719476736) % 262144,
    ((z*68719476736 + a.1 + a.2*262144) % 68719476736) / 262144 % 262144) = a
  rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsmall, hdiv, hmod, Nat.mod_eq_of_lt hb']

private theorem read_push_succ (z : ℕ) (a : ℕ × ℕ) (i : ℕ)
    (ha : a.1 < 2^18) (hb : a.2 < 2^18) : readShape (pushShape z a) (i+1) = readShape z i := by
  have hd : ((z <<< 36)+a.1+(a.2 <<< 18)) / 2^36 = z := by
    simp only [Nat.shiftLeft_eq]
    change (z*68719476736+a.1+a.2*262144)/68719476736 = z
    omega
  have he : get 36 (pushShape z a) (i+1) = get 36 z i := by
    rw [get_eq_div_mod, get_eq_div_mod, pow_succ' _ i, ← Nat.div_div_eq_div_mul]
    exact congrArg (fun k => (k / (2^36)^i) % 2^36) hd
  unfold readShape
  rw [he]

private theorem read_push (z : ℕ) (a : ℕ × ℕ) (s : Pages.File Slot)
    (h : ∀ i, readShape z i = Pages.shape (Pages.atSlot s i))
    (ha : a.1 < 2^18) (hb : a.2 < 2^18) (x : Slot) (he : a = Pages.shape x) :
    ∀ i, readShape (pushShape z a) i = Pages.shape (Pages.atSlot (Pages.push x s) i) := by
  intro i
  simp only [Pages.atSlot, Pages.load_eq, Pages.flatten_push] at h ⊢
  cases i with
  | zero => exact (read_push_zero z a ha hb).trans he
  | succ i => exact (read_push_succ z a i ha hb).trans (h i)

private def packedStep (atoms : List RankAtom) (z : ℕ) (g : Gate) : Bool × (ℕ × ℕ) :=
  match g with
  | .input i => (true, Pages.shape (input atoms i))
  | .add n i j =>
    let a := readShape z i
    let b := readShape z j
    (decide (n ≤ a.2 ∧ n ≤ b.2 ∧ a.1 = b.1), (a.1, n))
  | .mul n i j =>
    let a := readShape z i
    let b := readShape z j
    (decide (n ≤ a.2 ∧ n ≤ b.2), (a.1+b.1, n))
  | .scale _ i => (true, readShape z i)
  | .shift l i =>
    let a := readShape z i
    (decide (l ≤ a.1), (a.1-l, l+a.2))

private theorem packed_step (a : List RankAtom) (s : Pages.File Slot) (z : ℕ)
    (h : ∀ i, readShape z i = Pages.shape (Pages.atSlot s i)) (g : Gate) :
    packedStep a z g = (Pages.ok s g, Pages.shape (Pages.next a s g)) := by
  cases g <;> simp only [packedStep, h, Pages.ok, Pages.shape, Pages.next,
    Symbols.plus, Symbols.times, Symbols.scal, Symbols.move]

private def packedPlay (atoms : List RankAtom) : List Gate → ℕ → Option ℕ
  | [], z => some z
  | g::gs, z =>
    let (ok, v) := packedStep atoms z g
    if ok && decide (v.1 < 2^18 ∧ v.2 < 2^18) then
      packedPlay atoms gs (pushShape z v)
    else none

private theorem packed_play (a : List RankAtom) (gates : List Gate) (s : Pages.File Slot)
    (z y : ℕ) (hb : ∀ i, readShape z i = Pages.shape (Pages.atSlot s i))
    (h : packedPlay a gates z = some y) :
    (Pages.play a gates s true).1 = true ∧
      ∀ i, readShape y i = Pages.shape (Pages.atSlot (Pages.play a gates s true).2 i) := by
  induction gates generalizing s z with
  | nil =>
    have he : z = y := by simpa [packedPlay] using h
    exact ⟨rfl, he ▸ hb⟩
  | cons g gs ih =>
    rw [packedPlay, packed_step a s z hb g] at h
    dsimp only at h
    split at h
    · rename_i hf
      have hk := Bool.and_eq_true_iff.mp hf
      have hf' := of_decide_eq_true hk.2
      obtain ⟨ha, hz⟩ := hf'
      have hi := read_push z _ s hb ha hz (Pages.next a s g) rfl
      have hout := ih _ _ hi h
      simpa only [Pages.play, hk.1, Bool.and_self] using hout
    · contradiction

private def packedAdvance (atoms : List RankAtom) (z : Option ℕ) (g : Gate) : Option ℕ :=
  match z with
  | none => none
  | some tape =>
    let (ok, a) := packedStep atoms tape g
    if ok && decide (a.1 < 2^18 ∧ a.2 < 2^18) then some (pushShape tape a) else none

private theorem packed_fold_none (atoms : List RankAtom) (gates : List Gate) :
    gates.foldl (packedAdvance atoms) none = none := by
  induction gates with
  | nil => rfl
  | cons g gs ih => exact ih

private theorem packed_fold (atoms : List RankAtom) (gates : List Gate) (z : ℕ) :
    gates.foldl (packedAdvance atoms) (some z) = packedPlay atoms gates z := by
  induction gates generalizing z with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, packedPlay]
    dsimp only [packedAdvance]
    split
    · exact ih _
    · exact packed_fold_none atoms gs

def packedDimensions (b : Block) : Option ℕ :=
  foldCode (packedAdvance b.atoms) b.code (some 0)

theorem packedDimensions_play (b : Block) :
    packedDimensions b = packedPlay b.atoms b.gates 0 := by
  rw [packedDimensions, foldCode_eq]
  exact packed_fold b.atoms b.gates 0

theorem packedDimensions_spec {b : Block} {z : ℕ} (h : packedDimensions b = some z)
    (u : Use) : readShape z u.idx = Pages.shape (b.slot u) := by
  rw [packedDimensions_play] at h
  have he : ∀ i, readShape 0 i = Pages.shape (Pages.atSlot [] i) := read_zero
  rw [← play_slot b u]
  exact (packed_play b.atoms b.gates [] 0 z he h).2 u.idx

/-- Check dimensions in a fixed-width packed register tape. -/
def packedCheck (b : Block) (stop : ℕ) : Bool :=
  match packedDimensions b with
  | none => false
  | some z =>
    b.outs.all fun u =>
      let a := readShape z u.idx
      decide (a.1+a.2=stop ∧ 0<a.2)

theorem packedCheck_sound (b : Block) (stop : ℕ) (h : packedCheck b stop = true) :
    Pages.check b stop = true := by
  unfold packedCheck at h
  split at h
  · contradiction
  · rename_i y hy
    rw [packedDimensions_play] at hy
    have he : ∀ i, readShape 0 i = Pages.shape (Pages.atSlot [] i) := read_zero
    obtain ⟨htrue, hread⟩ := packed_play b.atoms b.gates [] 0 y he hy
    have hfit : b.record.1 = true := (congrArg Prod.fst (play_record b)).symm.trans htrue
    simp only [hread, play_slot, Pages.shape] at h
    simpa only [Pages.check_eq, Block.fits, hfit, Bool.true_and] using h

theorem packedCheck_parts (b : Block) (other : List Use) (stop : ℕ)
    (h : packedCheck {b with outs := b.outs ++ other} stop = true) :
    Pages.check b stop = true ∧ Pages.check {b with outs := other} stop = true := by
  have h' := packedCheck_sound _ _ h
  exact fastCheck_parts b other stop ((fastCheck_eq _ _).symm ▸ h')

end Physical186.Coarse.Graph
end

section
open PrimeGap186
namespace Physical186.Coarse

open SourceCertificate SourceCertificate.Symbols

/-- The continuation weights use the same packed layout as the symbolic cover. -/
def outputPackedQuote (m : ℕ) (s : Bank) (pack : Pack) (shape : ℕ) (u : Use) : Bool × ℤ :=
  let a := read s u.idx
  let z := pack u.labels a.info.first a.info.length
  let q := a.quote m z
  (decide ((a.info.first,a.info.length) = Graph.readShape shape u.idx) && q.1, q.2)

theorem outputPackedQuote_eq {b : Block} {shape : ℕ}
    (h : Graph.packedDimensions b = some shape) (m : ℕ) (s : Bank) (pack : Pack) (u : Use) :
    outputPackedQuote m s pack shape u = outputQuote m s pack b u := by
  simp only [outputPackedQuote, outputQuote, Graph.packedDimensions_spec h,
    Pages.dimensions_spec]

def settledPackedQuote (m : ℕ) (s : Bank) (pack : Pack) (shape : ℕ) (x : Piece) : Bool :=
  let rows := x.1.outs.map (outputPackedQuote m s pack shape)
  rows.all Prod.fst && decide ((rows.map Prod.snd).sum ≤ x.2)

theorem settledPackedQuote_eq {shape : ℕ} (m : ℕ) (s : Bank) (pack : Pack) (x : Piece)
    (h : Graph.packedDimensions x.1 = some shape) :
    settledPackedQuote m s pack shape x = settledQuote m s pack x.1 x.2 := by
  have hfun : outputPackedQuote m s pack shape = outputQuote m s pack x.1 :=
    funext (outputPackedQuote_eq h m s pack)
  rw [settledPackedQuote, settledQuote, hfun]

/-- A second list of output payments may share the register bank and layout. -/
def jointLedgerQuote (m : ℕ) (atom : ℕ → Stored) (pack : Pack) (x : Piece)
    (other : Option (Pack × Piece)) : Bool :=
  match Graph.packedDimensions x.1 with
  | none => false
  | some shape =>
    let s := evaluateBank m (starting m x.1.atoms atom) x.1.gates
    settledPackedQuote m s pack shape x &&
      other.all (fun y => settledPackedQuote m s y.1 shape y.2)

def SharesCircuit (x : Piece) (other : Option (Pack × Piece)) : Prop :=
  ∀ y ∈ other, x.1.atoms = y.2.1.atoms ∧ x.1.gates = y.2.1.gates

theorem jointLedgerQuote_spec {m : ℕ} {atom : ℕ → Stored} {pack : Pack} {x : Piece}
    {other : Option (Pack × Piece)} (hshare : SharesCircuit x other)
    (h : jointLedgerQuote m atom pack x other = true) :
    ledgerQuote m atom pack x = true ∧ ∀ y ∈ other, ledgerQuote m atom y.1 y.2 = true := by
  unfold jointLedgerQuote at h
  split at h
  · contradiction
  · rename_i shape hshape
    have ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
    constructor
    · dsimp only [ledgerQuote]
      rw [← settledPackedQuote_eq _ _ _ _ hshape]
      exact hx
    · intro y hmem
      obtain ⟨ha, hg⟩ := hshare y hmem
      have hz : Graph.packedDimensions y.2.1 = some shape := by
        simpa only [Graph.packedDimensions_play, ha, hg] using hshape
      have hm : other = some y := by
        cases other with
        | none => simp at hmem
        | some a => exact congrArg some (Option.mem_some_iff.mp hmem)
      have he := (Option.all_eq_true _ _).mp hy y hm
      simpa only [settledPackedQuote_eq _ _ _ _ hz, ha, hg, ledgerQuote] using he

def checkJetJoint (f : Jets.Family) (pack : Pack) (x : Piece) (other : Option (Pack × Piece)) : Bool :=
  let a := x.1
  f.layoutCheck a.atoms && f.offsets a.atoms &&
    jointLedgerQuote (coarseLen (a.atoms.foldl (fun v t => max v t.end) 0)) (f.storage a.atoms) pack x other

noncomputable def checkPalmJoint (p : RankData) (pack : Pack) (x : Piece)
    (other : Option (Pack × Piece)) : Bool :=
  let a := x.1
  p.atomLayoutCheck a.atoms && RankData.sameStarts a.atoms && a.atoms.all p.supportOK &&
    jointLedgerQuote (coarseLen (a.atoms.foldl (fun v t => max v t.end) 0)) (p.packedAtoms a.atoms) pack x other

theorem jetJoint_spec {f : Jets.Family} {pack : Pack} {x : Piece} {other : Option (Pack × Piece)}
    (hshare : SharesCircuit x other) (h : checkJetJoint f pack x other = true) :
    checkJetQuote f pack x = true ∧ ∀ y ∈ other, checkJetQuote f y.1 y.2 = true := by
  simp only [checkJetJoint, Bool.and_eq_true] at h
  have hj := jointLedgerQuote_spec hshare h.2
  refine ⟨by simp only [checkJetQuote, Bool.and_eq_true]; exact ⟨h.1, hj.1⟩, ?_⟩
  intro y hy
  rw [checkJetQuote, ← (hshare y hy).1]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr h.1, hj.2 y hy⟩

theorem palmJoint_spec {p : RankData} {pack : Pack} {x : Piece} {other : Option (Pack × Piece)}
    (hshare : SharesCircuit x other) (h : checkPalmJoint p pack x other = true) :
    checkPalmQuote p pack x = true ∧ ∀ y ∈ other, checkPalmQuote p y.1 y.2 = true := by
  simp only [checkPalmJoint, Bool.and_eq_true] at h
  have hj := jointLedgerQuote_spec hshare h.2
  refine ⟨by simp only [checkPalmQuote, Bool.and_eq_true]; exact ⟨h.1, hj.1⟩, ?_⟩
  intro y hy
  rw [checkPalmQuote, ← (hshare y hy).1]
  have hi : ((p.atomLayoutCheck x.1.atoms && RankData.sameStarts x.1.atoms) &&
      x.1.atoms.all p.supportOK) = true := by
    simp only [Bool.and_eq_true]
    exact h.1
  exact Bool.and_eq_true_iff.mpr ⟨hi, hj.2 y hy⟩

theorem shares_none (x : Piece) : SharesCircuit x none := by simp [SharesCircuit]

theorem shares_some {x y : Piece} {pack : Pack}
    (ha : x.1.atoms = y.1.atoms) (hg : x.1.gates = y.1.gates) :
    SharesCircuit x (some (pack, y)) := by
  intro z hz
  rw [← Option.mem_some_iff.mp hz]
  exact ⟨ha, hg⟩

theorem jetJoint_two {f : Jets.Family} {p q : Pack} {x y : Piece}
    (hshare : SharesCircuit x (some (q, y))) (h : checkJetJoint f p x (some (q, y)) = true) :
    checkJetQuote f p x = true ∧ checkJetQuote f q y = true := by
  have hcheck := jetJoint_spec hshare h
  exact ⟨hcheck.1, hcheck.2 (q, y) (Option.mem_some_iff.mpr rfl)⟩

theorem palmJoint_two {d : RankData} {p q : Pack} {x y : Piece}
    (hshare : SharesCircuit x (some (q, y))) (h : checkPalmJoint d p x (some (q, y)) = true) :
    checkPalmQuote d p x = true ∧ checkPalmQuote d q y = true := by
  have hcheck := palmJoint_spec hshare h
  exact ⟨hcheck.1, hcheck.2 (q, y) (Option.mem_some_iff.mpr rfl)⟩

end Physical186.Coarse
end

section
namespace Physical186.Coarse.Graph
open SourceCertificate

private theorem readFixedGate_support (constants a b bits : ℕ) :
    supportGate (readFixedGate constants a bits) =
    supportGate (readFixedGate constants b bits) := by
  dsimp only [readFixedGate]
  generalize h : bits &&& 7 = tag
  have ht : tag ≤ 7 := h ▸ Nat.and_le_right
  interval_cases tag <;> rfl

private theorem fixedDecode_support (constants a b n bits : ℕ) :
    (fixedDecode constants a n bits).map supportGate =
    (fixedDecode constants b n bits).map supportGate := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    simp only [fixedDecode, List.map_cons, readFixedGate_support constants a b, ih]

theorem instantiate_support (template : List (ℕ × ℕ)) (constants a b : ℕ) :
    ((instantiate template constants a).flatMap unpack).map supportGate =
    ((instantiate template constants b).flatMap unpack).map supportGate := by
  induction template with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨n, bits⟩
    simp only [instantiate, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]
    exact congrArg (fun gs => gs ++ ((cs.map fun (count, packed) =>
      (⟨count, packed, constants, b⟩ : Chunk)).flatMap unpack).map supportGate)
      (fixedDecode_support constants a b n bits)

end Physical186.Coarse.Graph
end
end

section
namespace Physical186.Coarse.Graph
open SourceCertificate SourceCertificate.Symbols

def stamp (b : Block) (stop : ℕ) :=
  match packedDimensions b with
  | none => 0
  | some z => if b.outs.all (fun u =>
      let a := readShape z u.idx
      decide (a.1+a.2=stop ∧ 0<a.2)) then z+1 else 0

theorem stamp_spec {b : Block} {stop : ℕ} (z : {n : ℕ // n=stamp b stop})
    (h : 0 < z.val) :
    packedDimensions b = some (z.val-1) ∧ packedCheck b stop=true := by
  rw [z.property] at h ⊢
  unfold stamp packedCheck at *
  cases he : packedDimensions b with
  | none =>
    simp only [he] at h
    exact absurd h (by decide)
  | some v =>
    simp only [he] at h
    dsimp at h ⊢
    split
    · next ha => exact ⟨rfl,ha⟩
    · next ha => rw [ite_eq_right ha] at h; exact absurd h (by decide)

theorem stamp_single {b : Block} {stop : ℕ} (z : {n : ℕ // n=stamp b stop})
    (h : 0 < z.val) :
    packedDimensions b = some (z.val-1) ∧ Pages.check b stop=true :=
  ⟨(stamp_spec z h).1,packedCheck_sound b stop (stamp_spec z h).2⟩

theorem stamp_double (b : Block) (other : List Use) (stop : ℕ)
    (z : {n : ℕ // n=stamp {b with outs:=b.outs++other} stop}) (h : 0 < z.val) :
    packedDimensions b = some (z.val-1) ∧ Pages.check b stop=true ∧
    Pages.check {b with outs:=other} stop=true :=
  ⟨(stamp_spec z h).1,packedCheck_parts b other stop (stamp_spec z h).2⟩

end Physical186.Coarse.Graph
end
