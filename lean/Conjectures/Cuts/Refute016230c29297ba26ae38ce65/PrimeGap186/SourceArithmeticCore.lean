import Conjectures.EmberEdisonNumberTheory.PrimeGap186FromPhysicalIntegrals.TrialSieveMoments
import Conjectures.Cuts.Refute2aa65dafc9f6e84ce39c8520.PrimeGap186.IntegralCore
import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.PalmCore
import Conjectures.Cuts.Refute2aa65dafc9f6e84ce39c8520.PrimeGap186.FactorialCore
import Conjectures.Cuts.Refute2aa65dafc9f6e84ce39c8520.PrimeGap186.CapCore
import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.CapFiber
import Conjectures.OptimizationConstants.SidonAutoconvolutionLower.PrimeGap186.StepIntervals

section
open Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate

open PackedNat ConvolutionError


structure Row where
  packed : ℕ
  massBound : ℕ
  loss : ℕ

def rounded (w b n : ℕ) (a z : Row) : Row :=
  ⟨roundedMul w b n a.packed z.packed, (a.massBound*z.massBound)/2^b,
    DickmanNat.up (a.loss*(z.massBound+z.loss)+a.massBound*z.loss) (2^b) + n⟩

def added (a z : Row) : Row :=
  ⟨a.packed+z.packed,a.massBound+z.massBound,a.loss+z.loss⟩

def multiplied (c : ℕ) (a : Row) : Row :=
  ⟨c*a.packed,c*a.massBound,c*a.loss⟩

def zero : Row := ⟨0,0,0⟩

noncomputable def estimate (w b n : ℕ) (a : Row) := scaled w b n a.packed


structure Sound (w b n : ℕ) (P : ℝ[X]) (a : Row) : Prop where
  fits : a.packed < (2^w)^n
  below : ∀ j : Fin n, estimate w b n a j ≤ truncate n P j
  mass_le : (∑ j ∈ range n, get w a.packed j) ≤ a.massBound
  loss_le : ConvolutionError.mass (truncate n P - estimate w b n a) ≤ (a.loss:ℝ)/2^b

theorem Sound.mass_estimate {w b n : ℕ} {P : ℝ[X]} {a : Row} (ha : Sound w b n P a) :
    ConvolutionError.mass (estimate w b n a) ≤ (a.massBound:ℝ)/2^b := by
  unfold estimate
  rw [scaled_mass]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ha.mass_le) (by positivity)

theorem Sound.packed_eq {w b n : ℕ} {P : ℝ[X]} {a : Row} (ha : Sound w b n P a) :
    a.packed = pack (2^w) n (get w a.packed) := by
  rw [pack_get, Nat.mod_eq_of_lt ha.fits]

theorem rounded_fits (w b n x y : ℕ) (hw : 0 < w) : roundedMul w b n x y < (2^w)^n := by
  unfold roundedMul floorPacked
  have ha : highMask w b n < 2^(w*n) := by
    rw [highMask_eq_pack hw,pow_mul]
    exact pack_lt _ (fun _ _ => Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  rw [← pow_mul]
  exact (Nat.shiftRight_le _ _).trans_lt (Nat.and_lt_two_pow _ ha)

theorem Sound.rounded {w b n : ℕ} {P Q : ℝ[X]} {a z : Row}
    (ha : Sound w b n P a) (hz : Sound w b n Q z) (hw : 0 < w) (hb : b ≤ w)
    (hM : a.massBound*z.massBound < 2^w) : Sound w b n (P*Q) (rounded w b n a z) := by
  let f := estimate w b n a
  let g := estimate w b n z
  let f' := truncate n P - f
  let g' := truncate n Q - g
  let out := estimate w b n (SourceCertificate.rounded w b n a z)
  let S : ℝ := 2^b
  have hS : 0 < S := by dsimp [S]; positivity
  have hfit : (∑ j ∈ range n, get w a.packed j)*(∑ j ∈ range n, get w z.packed j) < 2^w :=
    (Nat.mul_le_mul ha.mass_le hz.mass_le).trans_lt hM
  have hfa (i : Fin n) : 0 ≤ f i := scaled_nonneg _ _ _ _ i
  have hga (i : Fin n) : 0 ≤ g i := scaled_nonneg _ _ _ _ i
  have hfd (i : Fin n) : 0 ≤ f' i := sub_nonneg.mpr (ha.below i)
  have hgd (i : Fin n) : 0 ≤ g' i := sub_nonneg.mpr (hz.below i)
  have hc (i : Fin n) : 0 ≤ conv f g i - out i ∧ conv f g i - out i ≤ 1/S :=
    scaled_roundedMul hw hb hfit i
  obtain ⟨hBelow,hErr⟩ := propagated_error hfa hga hfd hgd ha.mass_estimate hz.mass_estimate
    ha.loss_le hz.loss_le hc
  have hP : (fun i => f i + f' i) = truncate n P := by ext i; simp [f']
  have hQ : (fun i => g i + g' i) = truncate n Q := by ext i; simp [g']
  rw [hP,hQ,← truncate_mul] at hBelow hErr
  refine ⟨rounded_fits w b n _ _ hw,fun j => sub_nonneg.mp (hBelow j),?_,?_⟩
  · change ∑ j ∈ range n, get w (roundedMul w b n a.packed z.packed) j ≤
      a.massBound*z.massBound / 2^b
    have hd : (∑ j ∈ range n, get w (roundedMul w b n a.packed z.packed) j) =
        ∑ j ∈ range n, convolution n n (get w a.packed) (get w z.packed) j / 2^b :=
      sum_congr rfl fun j hj => get_roundedMul hw hb (mem_range.mp hj) hfit
    rw [hd]
    exact (rounded_mass_le (Nat.two_pow_pos _) (by omega) _ _).trans
      (Nat.div_le_div_right (Nat.mul_le_mul ha.mass_le hz.mass_le))
  · change ConvolutionError.mass (fun j => truncate n (P*Q) j - out j) ≤ _
    refine hErr.trans ?_
    have hup := DickmanNat.le_up (a.loss*(z.massBound+z.loss)+a.massBound*z.loss) (2^b) (Nat.two_pow_pos _)
    push_cast at hup
    change _ ≤ ((DickmanNat.up (a.loss*(z.massBound+z.loss)+a.massBound*z.loss) (2^b)+n : ℕ):ℝ)/S
    rw [Nat.cast_add]
    apply (le_div_iff₀ hS).mpr
    have he : ((a.loss:ℝ)/S * ((z.massBound:ℝ)/S) + (a.massBound:ℝ)/S * ((z.loss:ℝ)/S) +
        (a.loss:ℝ)/S * ((z.loss:ℝ)/S) + (n:ℝ)*(1/S))*S =
        (((a.loss:ℝ)*(z.massBound+z.loss)+a.massBound*z.loss)/S)+(n:ℝ) := by
      field_simp [hS.ne']
      <;> ring
    change _ * S ≤ _
    rw [he]
    exact add_le_add_left hup _

end Physical186.SourceCertificate
end


section
open Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate

open PackedNat ConvolutionError

private theorem pack_add_digits (B n : ℕ) (a z : ℕ → ℕ) :
    pack B n (fun j => a j+z j) = pack B n a + pack B n z := by
  simp only [pack,add_mul,sum_add_distrib]

private theorem pack_scale_digits (B n c : ℕ) (a : ℕ → ℕ) :
    pack B n (fun j => c*a j) = c * pack B n a := by
  simp only [pack,mul_sum,mul_assoc]

private theorem each_le_sum (n : ℕ) (a : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    a i ≤ ∑ j ∈ range n, a j :=
  single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

private theorem scaled_add {w b n : ℕ} {a z : Row} (hfit : ∀ j < n, get w a.packed j + get w z.packed j < 2^w)
    (hpack : (added a z).packed = pack (2^w) n (fun j => get w a.packed j+get w z.packed j))
    (i : Fin n) : estimate w b n (added a z) i = estimate w b n a i + estimate w b n z i := by
  simp only [estimate,scaled,hpack,get_pack i.isLt _ hfit,Nat.cast_add,add_div]

theorem Sound.added {w b n : ℕ} {P Q : ℝ[X]} {a z : Row}
    (ha : Sound w b n P a) (hz : Sound w b n Q z) (h : a.massBound+z.massBound < 2^w) :
    Sound w b n (P+Q) (SourceCertificate.added a z) := by
  have hfit (j : ℕ) (hj : j<n) : get w a.packed j+get w z.packed j < 2^w :=
    (Nat.add_le_add ((each_le_sum _ _ hj).trans ha.mass_le) ((each_le_sum _ _ hj).trans hz.mass_le)).trans_lt h
  have hpack : (SourceCertificate.added a z).packed = pack (2^w) n (fun j => get w a.packed j+get w z.packed j) := by
    rw [pack_add_digits,← ha.packed_eq,← hz.packed_eq]
    rfl
  refine ⟨hpack ▸ pack_lt _ hfit,?_,?_,?_⟩
  · intro j
    rw [truncate_add,Pi.add_apply,scaled_add hfit hpack]
    exact add_le_add (ha.below j) (hz.below j)
  · change _ ≤ a.massBound+z.massBound
    rw [hpack]
    calc
      _ = ∑ j ∈ range n, (get w a.packed j+get w z.packed j) :=
        sum_congr rfl fun _ hj => get_pack (mem_range.mp hj) _ hfit
      _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add ha.mass_le hz.mass_le
  · have he : truncate n (P+Q) - estimate w b n (SourceCertificate.added a z) =
        (truncate n P-estimate w b n a)+(truncate n Q-estimate w b n z) := by
      funext j
      simp only [truncate_add,Pi.add_apply,Pi.sub_apply,scaled_add hfit hpack]
      ring
    change _ ≤ ((a.loss+z.loss:ℕ):ℝ)/2^b
    rw [he,ConvolutionError.mass,show (∑ j, ((truncate n P-estimate w b n a)+(truncate n Q-estimate w b n z)) j) =
        ConvolutionError.mass (truncate n P-estimate w b n a)+ConvolutionError.mass (truncate n Q-estimate w b n z) by
      simp only [ConvolutionError.mass,Pi.add_apply,sum_add_distrib],Nat.cast_add,add_div]
    exact add_le_add ha.loss_le hz.loss_le

theorem Sound.multiplied {w b n c : ℕ} {P : ℝ[X]} {a : Row}
    (ha : Sound w b n P a) (h : c*a.massBound < 2^w) :
    Sound w b n (C (c:ℝ) * P) (SourceCertificate.multiplied c a) := by
  have hfit (j : ℕ) (hj : j<n) : c*get w a.packed j < 2^w :=
    (Nat.mul_le_mul_left _ ((each_le_sum _ _ hj).trans ha.mass_le)).trans_lt h
  have hpack : (SourceCertificate.multiplied c a).packed = pack (2^w) n (fun j => c*get w a.packed j) := by
    rw [pack_scale_digits,← ha.packed_eq]
    rfl
  have he (j : Fin n) : estimate w b n (SourceCertificate.multiplied c a) j = (c:ℝ)*estimate w b n a j := by
    simp only [estimate,scaled,hpack,get_pack j.isLt _ hfit,Nat.cast_mul,mul_div_assoc]
  refine ⟨hpack ▸ pack_lt _ hfit,?_,?_,?_⟩
  · intro j
    rw [he,truncate_C_mul]
    exact mul_le_mul_of_nonneg_left (ha.below j) (Nat.cast_nonneg _)
  · change _ ≤ c*a.massBound
    rw [hpack]
    calc
      _ = ∑ j ∈ range n, c*get w a.packed j := sum_congr rfl fun _ hj => get_pack (mem_range.mp hj) _ hfit
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ ha.mass_le
  · have hd : truncate n (C (c:ℝ) * P)-estimate w b n (SourceCertificate.multiplied c a) =
        fun j => (c:ℝ)*(truncate n P-estimate w b n a) j := by
      funext j
      simp only [Pi.sub_apply,truncate_C_mul,he,mul_sub]
    change _ ≤ ((c*a.loss:ℕ):ℝ)/2^b
    rw [hd,ConvolutionError.mass,← mul_sum,Nat.cast_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ha.loss_le (Nat.cast_nonneg _)

def clipped (w k : ℕ) (a : Row) : Row := { a with packed := lowField w k a.packed }

theorem Sound.clipped {w b n k : ℕ} {P : ℝ[X]} {a : Row} (ha : Sound w b n P a) (hk : k ≤ n) :
    Sound w b k P (SourceCertificate.clipped w k a) := by
  have he (i : ℕ) (hi : i<k) : get w (SourceCertificate.clipped w k a).packed i = get w a.packed i :=
    get_lowField _ _ hi
  refine ⟨?_,?_,?_,?_⟩
  · change lowField w k a.packed < _
    rw [lowField_pack]
    exact pack_lt _ (fun _ _ => get_lt ..)
  · intro i
    simpa only [truncate,estimate,scaled,he i.val i.isLt] using ha.below ⟨i.val,i.isLt.trans_le hk⟩
  · change _ ≤ a.massBound
    calc
      _ = ∑ j ∈ range k, get w a.packed j := sum_congr rfl fun j hj => he j (mem_range.mp hj)
      _ ≤ ∑ j ∈ range n, get w a.packed j := sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => Nat.zero_le _
      _ ≤ _ := ha.mass_le
  · change _ ≤ (a.loss:ℝ)/2^b
    refine le_trans ?_ ha.loss_le
    change (∑ i : Fin k, (P.coeff i.val-(get w (SourceCertificate.clipped w k a).packed i.val:ℝ)/2^b)) ≤
      ∑ i : Fin n, (P.coeff i.val-(get w a.packed i.val:ℝ)/2^b)
    rw [Fin.sum_univ_eq_sum_range (fun i => P.coeff i-(get w (SourceCertificate.clipped w k a).packed i:ℝ)/2^b),
      Fin.sum_univ_eq_sum_range (fun i => P.coeff i-(get w a.packed i:ℝ)/2^b)]
    calc
      _ = ∑ i ∈ range k, (P.coeff i-(get w a.packed i:ℝ)/2^b) := by
        exact sum_congr rfl fun i hi => by rw [he i (mem_range.mp hi)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i hi _ =>
        sub_nonneg.mpr (ha.below ⟨i,mem_range.mp hi⟩)

end Physical186.SourceCertificate
end


section
open Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat ConvolutionError

def shifted (w l : ℕ) (a : Row) : Row := { a with packed := a.packed <<< (w*l) }

theorem get_shifted (w l x i : ℕ) :
    get w (x <<< (w*l)) i = if l ≤ i then get w x (i-l) else 0 := by
  rw [get_eq_div_mod]
  by_cases h : l ≤ i
  · have he : (2:ℕ)^(w*i) = 2^(w*l)*2^(w*(i-l)) := by
      rw [← pow_add,← Nat.mul_add,Nat.add_sub_of_le h]
    have hb : 0 < (2:ℕ)^(w*l) := Nat.two_pow_pos _
    rw [ite_eq_left h,get_eq_div_mod,Nat.shiftLeft_eq,← pow_mul,he,Nat.mul_comm x,
      Nat.mul_div_mul_left _ _ hb,pow_mul]
  · have he : (2:ℕ)^(w*l) = (2^w)^i*(2^w)^(l-i) := by
      rw [← pow_add,Nat.add_sub_of_le (by omega),pow_mul]
    have hr : (2:ℕ)^w ∣ (2^w)^(l-i) := dvd_pow_self _ (by omega)
    rw [ite_eq_right h,Nat.shiftLeft_eq,he]
    rw [show x*((2^w)^i*(2^w)^(l-i)) = (x*(2^w)^(l-i))*(2^w)^i by ring,
      Nat.mul_div_cancel _ (pow_pos (Nat.two_pow_pos _) _),Nat.mod_eq_zero_of_dvd]
    exact dvd_mul_of_dvd_right hr _

private theorem pack_shifted (w l n : ℕ) {a : ℕ → ℕ} :
    pack (2^w) (l+n) (fun i => if l ≤ i then a (i-l) else 0) =
      pack (2^w) n a <<< (w*l) := by
  rw [pack_append,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm (pack (2^w) n a)]
  have hzero : pack (2^w) l (fun i => if l ≤ i then a (i-l) else 0) = 0 := by
    unfold pack
    exact sum_eq_zero fun i hi => by simp [show ¬ (l ≤ i) by have := mem_range.mp hi; omega]
  rw [hzero,zero_add]
  congr 1
  unfold pack
  apply sum_congr rfl
  intro i _
  simp

theorem Sound.shifted {w b n l : ℕ} {P : ℝ[X]} {a : Row} (ha : Sound w b n P a) :
    Sound w b (l+n) (X^l*P) (SourceCertificate.shifted w l a) := by
  let a' := SourceCertificate.shifted w l a
  have hh (i : ℕ) : get w a'.packed i = if l ≤ i then get w a.packed (i-l) else 0 :=
    get_shifted w l a.packed i
  refine ⟨?_,?_,?_,?_⟩
  · change a.packed <<< (w*l) < _
    rw [ha.packed_eq,← pack_shifted]
    exact pack_lt _ (fun i _ => by split <;> [exact get_lt ..; exact Nat.two_pow_pos _])
  · intro i
    change ((get w a'.packed i.val:ℕ):ℝ)/2^b ≤ (X^l*P).coeff i.val
    rw [hh,coeff_X_pow_mul']
    split_ifs with h
    · exact ha.below ⟨i.val-l,by have := i.isLt; omega⟩
    · simp
  · change (∑ i ∈ range (l+n), get w a'.packed i) ≤ a.massBound
    simp_rw [hh]
    rw [sum_range_add]
    have hz : (∑ i ∈ range l, if l ≤ i then get w a.packed (i-l) else 0) = 0 :=
      sum_eq_zero fun i hi => ite_eq_right (by have := mem_range.mp hi; omega)
    simpa [hz] using ha.mass_le
  · change (∑ i : Fin (l+n), ((X^l*P).coeff i.val-((get w a'.packed i.val:ℕ):ℝ)/2^b)) ≤ (a.loss:ℝ)/2^b
    have hre := Fin.sum_univ_eq_sum_range
      (fun i => ((X^l*P).coeff i-((get w a'.packed i:ℕ):ℝ)/2^b)) (l+n)
    rw [hre]
    simp_rw [hh,coeff_X_pow_mul']
    rw [sum_range_add]
    have hz : (∑ i ∈ range l,
        ((if l ≤ i then P.coeff (i-l) else 0)-((if l ≤ i then get w a.packed (i-l) else 0:ℕ):ℝ)/2^b)) = 0 :=
      sum_eq_zero fun i hi => by simp [show ¬ (l ≤ i) by have := mem_range.mp hi; omega]
    have he := ha.loss_le
    change (∑ i : Fin n, (P.coeff i.val-(get w a.packed i.val:ℝ)/2^b)) ≤ _ at he
    have heq := Fin.sum_univ_eq_sum_range (fun i => P.coeff i-(get w a.packed i:ℝ)/2^b) n
    rw [heq] at he
    rw [hz,zero_add]
    simp only [Nat.le_add_right,ite_true,Nat.add_sub_cancel_left]
    exact he

end Physical186.SourceCertificate
end


section
open Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat ConvolutionError

structure SignedWeight where
  positiveReversed : ℕ
  negativeReversed : ℕ
  positiveMass : ℕ
  negativeMass : ℕ
  errorWeight : ℕ

def middle (w n x y : ℕ) : ℕ := get w (x*y) (n-1)

def numerator (w n : ℕ) (a : Row) (z : SignedWeight) : ℤ :=
  (middle w n a.packed z.positiveReversed:ℤ) - middle w n a.packed z.negativeReversed +
    (a.loss*z.errorWeight:ℕ)

noncomputable def weightAt (w b n : ℕ) (z : SignedWeight) (i : Fin n) : ℝ :=
  ((get w z.positiveReversed (n-1-i.val):ℝ) - get w z.negativeReversed (n-1-i.val))/2^b

structure WeightSound (w b n : ℕ) (W : Fin n → ℝ) (z : SignedWeight) : Prop where
  positiveFit : z.positiveReversed < (2^w)^n
  negativeFit : z.negativeReversed < (2^w)^n
  positiveMass : (∑ i ∈ range n, get w z.positiveReversed i) ≤ z.positiveMass
  negativeMass : (∑ i ∈ range n, get w z.negativeReversed i) ≤ z.negativeMass
  above : ∀ i, W i ≤ weightAt w b n z i
  upper : ∀ i, W i ≤ (z.errorWeight:ℝ)/2^b

theorem middle_eq {w n x y : ℕ} (hn : 0 < n)
    (hx : x < (2^w)^n) (hy : y < (2^w)^n)
    (hM : (∑ i ∈ range n, get w x i)*(∑ j ∈ range n, get w y j) < 2^w) :
    middle w n x y = ∑ i ∈ range n, get w x i*get w y (n-1-i) := by
  have hxe : pack (2^w) n (get w x) = x := by rw [pack_get,Nat.mod_eq_of_lt hx]
  have hye : pack (2^w) n (get w y) = y := by rw [pack_get,Nat.mod_eq_of_lt hy]
  unfold middle
  conv_lhs => rw [← hxe,← hye,get_mul _ _ (by omega) hM]
  have h := convolution_reverse n hn (get w x) (fun i => get w y (n-1-i))
  have he : PackedNat.convolution n n (get w x) (fun j => get w y (n-1-(n-1-j))) (n-1) =
      PackedNat.convolution n n (get w x) (get w y) (n-1) := by
    unfold PackedNat.convolution
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j hj
    dsimp only
    rw [show n-1-(n-1-j)=j by have := mem_range.mp hj; omega]
  rwa [he] at h

theorem contraction_le {w b c n : ℕ} {P : ℝ[X]} {W : Fin n → ℝ} {a : Row} {z : SignedWeight}
    (hn : 0 < n) (ha : Sound w b n P a) (hz : WeightSound w c n W z)
    (hpos : a.massBound*z.positiveMass < 2^w) (hneg : a.massBound*z.negativeMass < 2^w) :
    (∑ i, W i * P.coeff i.val) ≤ (numerator w n a z:ℝ)/(2^(b+c):ℝ) := by
  have hpm := (Nat.mul_le_mul ha.mass_le hz.positiveMass).trans_lt hpos
  have hnm := (Nat.mul_le_mul ha.mass_le hz.negativeMass).trans_lt hneg
  have hA (i : Fin n) : 0 ≤ estimate w b n a i := scaled_nonneg ..
  have hE (i : Fin n) : 0 ≤ truncate n P i-estimate w b n a i := sub_nonneg.mpr (ha.below i)
  have hC : 0 ≤ (z.errorWeight:ℝ)/2^c := by positivity
  calc
    _ = (∑ i, W i*estimate w b n a i) + ∑ i, W i*(truncate n P i-estimate w b n a i) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold truncate; ring
    _ ≤ (∑ i, weightAt w c n z i*estimate w b n a i) +
        ((z.errorWeight:ℝ)/2^c)*((a.loss:ℝ)/2^b) := by
      apply add_le_add
      · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz.above i) (hA i)
      · calc
          _ ≤ ∑ i, ((z.errorWeight:ℝ)/2^c)*(truncate n P i-estimate w b n a i) :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz.upper i) (hE i)
          _ = ((z.errorWeight:ℝ)/2^c) * ConvolutionError.mass (truncate n P-estimate w b n a) := by
            rw [ConvolutionError.mass,mul_sum]
            rfl
          _ ≤ _ := mul_le_mul_of_nonneg_left ha.loss_le hC
    _ = _ := by
      unfold weightAt estimate scaled numerator
      rw [middle_eq hn ha.fits hz.positiveFit hpm,middle_eq hn ha.fits hz.negativeFit hnm]
      push_cast
      rw [← Fin.sum_univ_eq_sum_range (fun i => (get w a.packed i:ℝ)*get w z.positiveReversed (n-1-i)),
        ← Fin.sum_univ_eq_sum_range (fun i => (get w a.packed i:ℝ)*get w z.negativeReversed (n-1-i)),
        pow_add]
      simp only [← sum_sub_distrib]
      have he : (∑ i : Fin n, ((get w z.positiveReversed (n-1-i.val):ℝ) -
          get w z.negativeReversed (n-1-i.val)) / 2^c * ((get w a.packed i.val:ℝ)/2^b)) =
        (∑ i : Fin n, ((get w a.packed i.val:ℝ)*(get w z.positiveReversed (n-1-i.val))-
          (get w a.packed i.val:ℝ)*(get w z.negativeReversed (n-1-i.val)))) / (2^b*2^c) := by
        rw [sum_div]
        apply sum_congr rfl
        intro i _
        field_simp
        <;> ring
      rw [he]
      field_simp
      <;> ring

end Physical186.SourceCertificate
end


section
open Polynomial Finset
open scoped BigOperators

namespace Physical186.SourceCertificate

structure Stored where
  length : ℕ
  row : Row

def Stored.empty : Stored := ⟨0,zero⟩

inductive Gate where
  | input (index : ℕ)
  | add (length previous other : ℕ)
  | mul (length previous other : ℕ)
  | scale (factor previous : ℕ)
  | shift (offset previous : ℕ)


def register (s : List Stored) (i : ℕ) := s.getD i Stored.empty

private noncomputable def target (s : List ℝ[X]) (i : ℕ) := s.getD i 0

def exactMass (w : ℕ) (a : Row) : Row :=
  if a.massBound < 2^w-1 then {a with massBound := PackedNat.digitSum w a.packed} else a

def narrowMul (w n : ℕ) (a z : Row) : Row × Row :=
  if a.massBound*z.massBound<2^w then (a,z)
  else (exactMass w (clipped w n a),exactMass w (clipped w n z))

theorem Sound.exactMass {w b n : ℕ} {P : ℝ[X]} {a : Row} (h : Sound w b n P a) :
    Sound w b n P (SourceCertificate.exactMass w a) := by
  by_cases hc : a.massBound < 2^w-1
  · unfold SourceCertificate.exactMass
    rw [ite_eq_left hc]
    refine ⟨h.fits,h.below,?_,h.loss_le⟩
    change ∑ i ∈ range n, PackedNat.get w a.packed i ≤ PackedNat.digitSum w a.packed
    conv_rhs => rw [h.packed_eq,PackedNat.digitSum_pack _ (h.mass_le.trans_lt hc)]
  · rwa [SourceCertificate.exactMass,ite_eq_right hc]

def Gate.number (w b : ℕ) (atom : ℕ → Stored) (s : List Stored) : Gate → Stored
  | .input i => atom i
  | .add n i j => ⟨n, added (clipped w n (register s i).row) (clipped w n (register s j).row)⟩
  | .mul n i j =>
    let (a,z) := narrowMul w n (register s i).row (register s j).row
    ⟨n, rounded w b n a z⟩
  | .scale c i => ⟨(register s i).length,multiplied c (register s i).row⟩
  | .shift l i => ⟨l+(register s i).length, shifted w l (register s i).row⟩

noncomputable def Gate.form (atom : ℕ → ℝ[X]) (s : List ℝ[X]) : Gate → ℝ[X]
  | .input i => atom i
  | .add _ i j => target s i + target s j
  | .mul _ i j => target s i * target s j
  | .scale c i => C (c:ℝ) * target s i
  | .shift l i => X^l * target s i

def Gate.check (w : ℕ) (s : List Stored) : Gate → Bool
  | .input _ => true
  | .add n i j =>
    let a := register s i
    let z := register s j
    decide (n ≤ a.length ∧ n ≤ z.length ∧ a.row.massBound+z.row.massBound < 2^w)
  | .mul n i j =>
    let a := register s i
    let z := register s j
    let (u,v) := narrowMul w n a.row z.row
    decide (n ≤ a.length ∧ n ≤ z.length ∧ u.massBound*v.massBound < 2^w)
  | .scale c i => decide (c*(register s i).row.massBound < 2^w)
  | .shift _ _ => true

def Realizes (w b : ℕ) (a : Stored) (P : ℝ[X]) : Prop := Sound w b a.length P a.row

private theorem empty_realizes (w b : ℕ) : Realizes w b Stored.empty 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [Stored.empty,zero]
  · intro i
    exact Fin.elim0 i
  · simp [Stored.empty,zero]
  · have hz : ∑ i : Fin 0, (truncate 0 (0:ℝ[X])-estimate w b 0 zero) i = 0 :=
      sum_eq_zero fun i _ => Fin.elim0 i
    change (∑ i : Fin 0, (truncate 0 (0:ℝ[X])-estimate w b 0 zero) i) ≤ (0:ℝ)/2^b
    rw [hz,zero_div]

theorem get_realizes_public {w b : ℕ} {s : List Stored} {P : List ℝ[X]}
    (h : List.Forall₂ (Realizes w b) s P) (i : ℕ) : Realizes w b (register s i) (target P i) := by
  induction h generalizing i with
  | nil => exact empty_realizes w b
  | cons h₀ _ ih =>
    cases i with
    | zero => exact h₀
    | succ i => exact ih i

private theorem rounded_clipped (w b n : ℕ) (a z : Row) :
    rounded w b n (clipped w n a) (clipped w n z) = rounded w b n a z := by
  have idem (x : ℕ) : PackedNat.lowField w n (PackedNat.lowField w n x) = PackedNat.lowField w n x := by
    simp only [PackedNat.lowField,Nat.and_assoc,Nat.and_self]
  simp only [rounded,clipped,PackedNat.roundedMul,idem]

private theorem Gate.realizes {w b : ℕ} (hw : 0 < w) (hb : b ≤ w)
    {a : ℕ → Stored} {A : ℕ → ℝ[X]} (hA : ∀ i, Realizes w b (a i) (A i))
    {s : List Stored} {P : List ℝ[X]} (hs : List.Forall₂ (Realizes w b) s P)
    (g : Gate) (hc : g.check w s = true) : Realizes w b (g.number w b a s) (g.form A P) := by
  cases g with
  | input i => exact hA i
  | add n i j =>
    obtain ⟨hi,hj,h⟩ := of_decide_eq_true hc
    exact ((get_realizes_public hs i).clipped hi).added ((get_realizes_public hs j).clipped hj) h
  | mul n i j =>
    obtain ⟨hi,hj,h⟩ := of_decide_eq_true hc
    let a := (register s i).row
    let z := (register s j).row
    have ha := (get_realizes_public hs i).clipped hi
    have hz := (get_realizes_public hs j).clipped hj
    change Sound w b n _ (rounded w b n (narrowMul w n a z).1 (narrowMul w n a z).2)
    change (narrowMul w n a z).1.massBound*(narrowMul w n a z).2.massBound<2^w at h
    by_cases H : a.massBound*z.massBound<2^w
    · simp only [narrowMul,ite_eq_left H]
      rw [← rounded_clipped]
      exact ha.rounded hz hw hb H
    · simp only [narrowMul,ite_eq_right H] at h ⊢
      exact ha.exactMass.rounded hz.exactMass hw hb h
  | scale c i => exact (get_realizes_public hs i).multiplied (of_decide_eq_true hc)
  | shift l i => exact (get_realizes_public hs i).shifted

def evaluate (w b : ℕ) (atom : ℕ → Stored) : List Gate → List Stored → List Stored
  | [], s => s
  | g::tail, s => evaluate w b atom tail (g.number w b atom s::s)

noncomputable def expressions (atom : ℕ → ℝ[X]) : List Gate → List ℝ[X] → List ℝ[X]
  | [], s => s
  | g::tail, s => expressions atom tail (g.form atom s::s)

def valid (w b : ℕ) (atom : ℕ → Stored) : List Gate → List Stored → Bool
  | [], _ => true
  | g::tail, s => g.check w s && valid w b atom tail (g.number w b atom s::s)


def execute (w b : ℕ) (atom : ℕ → Stored) : List Gate → List Stored → Bool → Bool × List Stored
  | [], s, ok => (ok,s)
  | g::tail, s, ok => execute w b atom tail (g.number w b atom s::s) (ok && g.check w s)

theorem execute_eq (w b : ℕ) (atom : ℕ → Stored) (gates : List Gate)
    (s : List Stored) (ok : Bool) :
    execute w b atom gates s ok = (ok && valid w b atom gates s,evaluate w b atom gates s) := by
  induction gates generalizing s ok with
  | nil => simp [execute,valid,evaluate]
  | cons g tail ih => rw [execute,ih,valid,evaluate,Bool.and_assoc]

theorem evaluate_realizes {w b : ℕ} (hw : 0 < w) (hb : b ≤ w)
    {a : ℕ → Stored} {A : ℕ → ℝ[X]} (hA : ∀ i, Realizes w b (a i) (A i))
    (gates : List Gate) {s : List Stored} {P : List ℝ[X]}
    (hs : List.Forall₂ (Realizes w b) s P) (hc : valid w b a gates s = true) :
    List.Forall₂ (Realizes w b) (evaluate w b a gates s) (expressions A gates P) := by
  induction gates generalizing s P with
  | nil => exact hs
  | cons g tail ih =>
    rw [valid,Bool.and_eq_true] at hc
    exact ih (.cons (g.realizes hw hb hA hs hc.1) hs) hc.2

def evaluateRegister (w b : ℕ) (atom : ℕ → Stored) (gates : List Gate) (index : ℕ) : Stored :=
  register (evaluate w b atom gates []) index

noncomputable def expressionRegister (atom : ℕ → ℝ[X]) (gates : List Gate) (index : ℕ) : ℝ[X] :=
  target (expressions atom gates []) index

theorem registerRealizes {w b : ℕ} (hw : 0 < w) (hb : b ≤ w)
    {a : ℕ → Stored} {A : ℕ → ℝ[X]} (hA : ∀ i, Realizes w b (a i) (A i))
    {g : List Gate} (hc : valid w b a g [] = true) (i : ℕ) :
    Realizes w b (evaluateRegister w b a g i) (expressionRegister A g i) :=
  get_realizes_public (evaluate_realizes hw hb hA g .nil hc) i

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat ProfileInt

def precision : ℕ := 224
def scale : ℕ := 2^precision
def lanes : ℕ := 480
def zBase : ℕ := 821144523849860855755211644277004329704975432098270526569458429781

theorem zBase_eq : zBase = zFixed-N := by decide +kernel
noncomputable def zLower : ℝ := (zBase:ℝ)/ProfileInt.S

set_option maxRecDepth 4096 in
theorem zBase_pos : 0 < zBase := by decide +kernel

set_option maxRecDepth 65536 in
theorem zLower_pos : 0 < zLower := div_pos (Nat.cast_pos.mpr zBase_pos) S_real_pos

set_option maxRecDepth 65536 in
theorem zLower_range : Z/2 ≤ zLower ∧ zLower ≤ Z := by
  have h0 : N ≤ zFixed := (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp zBase_pos))
  have h₀ : (2*N:ℕ) ≤ zFixed := by decide +kernel
  rw [zLower,zBase_eq,Nat.cast_sub h0,div_le_iff₀ S_real_pos,le_div_iff₀ S_real_pos, ← zFixed_eq]
  have hc : 2*(N:ℝ) ≤ Zup := by rw [zFixed_eq]; exact_mod_cast h₀
  have ⟨hL,hU⟩ := z_bounds
  constructor
  · calc
      _ = ((ProfileInt.S:ℝ)*Z)/2 := by ring
      _ ≤ (Zup:ℝ)/2 := div_le_div_of_nonneg_right hL (by norm_num)
      _ ≤ (Zup:ℝ)-N := by
        rw [le_sub_iff_add_le]
        have h : (N:ℝ) ≤ (Zup:ℝ)/2 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_comm]; exact hc)
        calc
          _ ≤ (Zup:ℝ)/2+Zup/2 := add_le_add_right h _
          _ = _ := by ring
  · linarith only [hU]


def entryDown (s e j x : ℕ) : ℕ :=
  scale * ProfileInt.S * x * (U j)^2 * (T j)^e / (s * zBase * (V j)^2 * D^e)

noncomputable def idealEntry (s e j x : ℕ) : ℝ :=
  (x:ℝ)/s * (g j ^ 2)/zLower * t j ^ e

private theorem scale_real_pos : 0 < (scale:ℝ) := by unfold scale; positivity

theorem entryDown_encloses {s : ℕ} (hs : 0 < s) (e j x : ℕ) :
    let u := (entryDown s e j x:ℝ)/scale
    u ≤ idealEntry s e j x ∧ idealEntry s e j x - u ≤ 1/scale := by
  have hd : 0 < s * zBase * (V j)^2 * D^e := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hs zBase_pos) (pow_pos (V_pos _) _)) (pow_pos D_pos _)
  have he : idealEntry s e j x * (scale:ℝ) =
      ((scale*ProfileInt.S*x*(U j)^2*(T j)^e:ℕ):ℝ)/(s*zBase*(V j)^2*D^e:ℕ) := by
    rw [idealEntry,g_eq,t_eq,zLower]
    push_cast
    have hsp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
    have hzb : 0 < (zBase:ℝ) := Nat.cast_pos.mpr zBase_pos
    have hv : 0 < (V j:ℝ) := Nat.cast_pos.mpr (V_pos _)
    have hd' : 0 < (D:ℝ) := Nat.cast_pos.mpr D_pos
    rw [div_pow,div_pow]
    field_simp [hsp.ne',hzb.ne',hv.ne',hd'.ne',S_real_pos.ne']
  have h := div_loss (scale*ProfileInt.S*x*(U j)^2*(T j)^e) _ hd
  rw [← he] at h
  change _ / (scale:ℝ) ≤ _ ∧ _ ≤ _
  constructor
  · exact (div_le_iff₀ scale_real_pos).mpr h.1
  · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ scale_real_pos]
    simpa only [entryDown,add_comm (1:ℝ)] using h.2

noncomputable def idealSeries (s e first len : ℕ) (x : ℕ → ℕ) : ℝ[X] :=
  ∑ i : Fin len, C (idealEntry s e (first+i.val) (x (first+i.val))) * X^i.val

def inputPacked (s e first len : ℕ) (x : ℕ → ℕ) : ℕ :=
  packTree lanes (fun j => entryDown s e j (x j)) first len

def inputBound (s e first len : ℕ) (x : ℕ → ℕ) : Stored :=
  let v := inputPacked s e first len x
  ⟨len, ⟨v,digitSum lanes v,len⟩⟩

private theorem input_mass_le {s e first len : ℕ} {x : ℕ → ℕ}
    (hs : 0 < s) (hn : first+len ≤ N) (he : e ≤ 12) (hx : ∀ j < N, x j ≤ 2*s) :
    (∑ i ∈ range len, idealEntry s e (first+i) (x (first+i))) ≤ 8 := by
  have hZ : Z/zLower ≤ 2 := by
    apply (div_le_iff₀ zLower_pos).mpr
    linarith only [zLower_range.1]
  have ht : (21/20:ℝ)^e ≤ 2 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 21/20) he).trans (by norm_num)
  have hidx (i : ℕ) (hi : i ∈ range len) : first+i < N := by have := mem_range.mp hi; omega
  have hm : ∑ i ∈ range len, g (first+i)^2 ≤ Z := by
    have hh := partial_g hn
    rw [sum_range_add] at hh
    exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans hh
  calc
    _ ≤ ∑ i ∈ range len, 4*(g (first+i)^2/zLower) := by
      apply sum_le_sum
      intro i hi
      have hn' := hidx i hi
      have h : (x (first+i):ℝ)/s ≤ 2 := by
        apply (div_le_iff₀ (Nat.cast_pos.mpr hs)).mpr
        exact_mod_cast hx _ hn'
      unfold idealEntry
      calc
        _ ≤ (2*(g (first+i)^2)/zLower)*t (first+i)^e :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) zLower_pos.le)
            (pow_nonneg (t_pos _).le _)
        _ ≤ _ := by
          calc
            _ ≤ (2*(g (first+i)^2)/zLower)*2 :=
              mul_le_mul_of_nonneg_left ((t_pow hn' e).trans ht)
                (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) zLower_pos.le)
            _ = _ := by ring
    _ = 4*((∑ i ∈ range len, g (first+i)^2)/zLower) := by rw [sum_div,mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm zLower_pos.le) (by norm_num : (0:ℝ)≤4)).trans
      (by linarith only [hZ])

set_option maxRecDepth 4096 in
theorem inputBound_sound {s e first len : ℕ} {x : ℕ → ℕ}
    (hs : 0 < s) (hn : first+len ≤ N) (he : e ≤ 12) (hx : ∀ j < N, x j ≤ 2*s) :
    Realizes lanes precision (inputBound s e first len x) (idealSeries s e first len x) := by
  let a (i : ℕ) := entryDown s e (first+i) (x (first+i))
  have hmass : ∑ i ∈ range len, a i ≤ 8*scale := by
    have h := (sum_le_sum (s := range len) fun i _ => (entryDown_encloses hs e (first+i) (x (first+i))).1).trans
      (input_mass_le hs hn he hx)
    rw [← sum_div,div_le_iff₀ scale_real_pos] at h
    exact_mod_cast h
  have hroom : 8*scale < 2^lanes-1 := by decide +kernel
  have hfit (i : ℕ) (hi : i < len) : a i < 2^lanes :=
    ((single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans hmass).trans_lt
      (hroom.trans_le (Nat.sub_le _ _))
  have hpack : inputPacked s e first len x = pack (2^lanes) len a := packTree_eq ..
  have hval (i : Fin len) : estimate lanes precision len (inputBound s e first len x).row i = (a i:ℝ)/scale := by
    simp only [estimate,scaled,inputBound,hpack,get_pack i.isLt _ hfit,scale,Nat.cast_pow,Nat.cast_ofNat]
  have hf (i : Fin len) : truncate len (idealSeries s e first len x) i = idealEntry s e (first+i.val) (x (first+i.val)) := by
    rw [idealSeries,truncate_poly]
  unfold Realizes
  dsimp only [inputBound]
  refine ⟨?_,?_,?_,?_⟩
  · change inputPacked s e first len x < _
    rw [hpack]
    exact pack_lt _ hfit
  · intro i
    change estimate lanes precision len (inputBound s e first len x).row i ≤ truncate len (idealSeries s e first len x) i
    rw [hf,hval]
    exact (entryDown_encloses hs _ _ _).1
  · change (∑ i ∈ range len, get lanes (inputPacked s e first len x) i) ≤ digitSum lanes (inputPacked s e first len x)
    rw [hpack,digitSum_pack _ (hmass.trans_lt hroom)]
    exact (sum_congr rfl (fun i hi => get_pack (mem_range.mp hi) _ hfit)).le
  · have hS : (scale:ℝ) = 2^precision := by rw [scale,Nat.cast_pow,Nat.cast_ofNat]
    simp only [ConvolutionError.mass,Pi.sub_apply,hf,← hS]
    have hv (i : Fin len) : estimate lanes precision len
        ⟨inputPacked s e first len x,digitSum lanes (inputPacked s e first len x),len⟩ i = (a i:ℝ)/scale :=
      hval i
    simp only [hv]
    calc
      _ ≤ ∑ _i : Fin len, (1:ℝ)/scale := sum_le_sum fun i _ => (entryDown_encloses hs _ _ _).2
      _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]

end Physical186.SourceCertificate
end


section
namespace Physical186.DickmanNat

def runs (M S w : ℕ) : ℕ → Run × Pair
  | 0 => let next := full M S w 0; (next,next.values)
  | k+1 =>
    let previous := runs M S w k
    let next := appendRun M S w k M previous.1
    (next,join (w*((k+1)*M)) previous.2 next.values)

def endpointGrid (M S w J : ℕ) : Pair :=
  match J/M with
  | 0 => constant w J (S,S)
  | k+1 =>
    let previous := runs M S w k
    let n := J % M
    if n = 0 then previous.2 else
      let next := appendRun M S w k n previous.1
      join (w*((k+1)*M)) previous.2 next.values

private theorem runs_spec {M S w : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hw : S < 2^w) (hw0 : 0 < w) (k : ℕ) :
    runs M S w k = (assembled M S w k M,segment w ((k+1)*M) 0 (point M S)) := by
  induction k with
  | zero =>
    have he : (assembled M S w 0 M).values = segment w M 0 (point M S) := by simp [assembled]
    rw [runs,full_eq hM ht hw hw0,he]
    simp
  | succ k ih =>
    rw [runs,ih,appendRun_eq hM ht hw hM le_rfl]
    simp only [assembled, Prod.mk.injEq]
    rw [show (k+1+1)*M=(k+1)*M+M by ring, segment_add]
    simp

theorem endpointGrid_spec {M S w : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hw : S < 2^w) (hw0 : 0 < w) (J : ℕ) :
    endpointGrid M S w J = packP w J (point M S) := by
  have hq := Nat.mod_add_div J M
  have hr := Nat.mod_lt J hM
  rw [endpointGrid]
  cases hk : J/M with
  | zero =>
    rw [hk,mul_zero,add_zero] at hq
    rw [constant_eq_packP hw0]
    apply packP_congr
    intro i hi
    rw [point_initial (by omega)]
  | succ k =>
    rw [hk,Nat.mul_comm] at hq
    dsimp only
    rw [runs_spec hM ht hw hw0]
    by_cases hn : J % M=0
    · rw [ite_eq_left hn, show (k+1)*M=J by omega]
      simp [segment]
    · rw [ite_eq_right hn,appendRun_eq hM ht hw (by omega) hr.le]
      change join (w*((k+1)*M)) (segment w ((k+1)*M) 0 (point M S))
        (segment w (J % M) ((k+1)*M) (point M S)) = _
      rw [show segment w (J % M) ((k+1)*M) (point M S) =
        segment w (J % M) (0+(k+1)*M) (point M S) by rw [zero_add],← segment_add, add_comm ((k+1)*M),hq]
      simp [segment]

theorem endpointGrid_get {M S w J j : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hw : S < 2^w) (hw0 : 0 < w) (hj : j < J) :
    let a := endpointGrid M S w J
    (PackedNat.get w a.1 j, PackedNat.get w a.2 j) = point M S j := by
  change get w (endpointGrid M S w J) j = _
  rw [endpointGrid_spec hM ht hw hw0, get_packP (fun i _ => point_fits hM hw i) hj]

theorem endpointGrid_scaled {M b w J j : ℕ} (hM : 0 < M) (ht : M ≤ 68225)
    (hw : b < w) (hj : j < J) :
    let a := endpointGrid M (2^b) w J
    (PackedNat.get w a.1 j:ℝ)/2^b ≤ endpoint M j ∧ endpoint M j ≤
      (PackedNat.get w a.2 j:ℝ)/2^b ∧ PackedNat.get w a.2 j ≤ 2^b := by
  have hh := endpointGrid_get hM ht (Nat.pow_lt_pow_right (by decide) hw) (by omega) hj
    (S := 2^b)
  have hp := point_covers hM (2^b) j
  rw [← hh] at hp
  obtain ⟨hL,hU,hB⟩ := hp
  have hs : 0 < (2:ℝ)^b := by positivity
  push_cast at hL hU
  exact ⟨(div_le_iff₀ hs).mpr (by rw [mul_comm]; exact hL),
    (le_div_iff₀ hs).mpr (by rw [mul_comm]; exact hU), hB⟩

end Physical186.DickmanNat
end


section
open Finset PrimeGap186
open scoped BigOperators

namespace Physical186.SourceCertificate
open DickmanNat

def logSeries (S square : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r+1, j, v => up v (2*j+1) + logSeries S square r (j+1) (up (v*square) S)

def logUpWith (S a b terms tailBits : ℕ) : ℕ :=
  if a = 0 then 0 else
    let v := up (S*a) b
    let v₂ := up (v*v) S
    2*logSeries S v₂ terms 0 v + up S (2^tailBits)

def logUp (S a b : ℕ) : ℕ := logUpWith S a b 30 96

def logStep (S a b : ℕ) : ℕ := logUpWith S a b 3 94
def logShort (S a b : ℕ) : ℕ := logUpWith S a b 7 94

theorem up_mul {S a b : ℕ} (hS : 0 < S) :
    ((a:ℝ)/S)*((b:ℝ)/S) ≤ (up (a*b) S:ℝ)/S := by
  have h := le_up (a*b) S hS
  rw [Nat.cast_mul] at h
  rw [div_mul_div_comm, ← div_div]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

private theorem logSeries_sound {S square : ℕ} (hS : 0 < S) {x : ℝ}
    (hx : 0 ≤ x) (hy : x^2 ≤ (square:ℝ)/S) (r j v : ℕ)
    (hv : x^(2*j+1) ≤ (v:ℝ)/S) :
    (∑ k ∈ range r, x^(2*(j+k)+1)/(2*((j+k:ℕ):ℝ)+1)) ≤ (logSeries S square r j v:ℝ)/S := by
  induction r generalizing j v with
  | zero => simp [logSeries]
  | succ r ih =>
    have hn : x^(2*(j+1)+1) ≤ (up (v*square) S:ℝ)/S := by
      rw [show 2*(j+1)+1= (2*j+1)+2 by omega,pow_add]
      exact (mul_le_mul hv hy (sq_nonneg _) (by positivity)).trans (up_mul hS)
    have hterm : x^(2*j+1)/(2*(j:ℝ)+1) ≤ ((up v (2*j+1):ℕ):ℝ)/S := by
      have hh := le_up v (2*j+1) (by omega)
      push_cast at hh
      calc
        _ ≤ ((v:ℝ)/S)/(2*(j:ℝ)+1) := div_le_div_of_nonneg_right hv (by positivity)
        _ = ((v:ℝ)/(2*(j:ℝ)+1))/S := div_right_comm ..
        _ ≤ _ := div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)
    rw [logSeries,Nat.cast_add,add_div]
    calc
      _ = x^(2*j+1)/(2*(j:ℝ)+1) +
          ∑ k ∈ range r, x^(2*((j+1)+k)+1)/(2*((j+1+k:ℕ):ℝ)+1) := by
        rw [show r+1=1+r by omega,sum_range_add,sum_range_one,Nat.add_zero]
        simp only [Nat.add_assoc,Nat.add_zero]
      _ ≤ _ := add_le_add hterm (ih (j+1) _ hn)

private theorem logUpWith_sound {S a b terms tailBits : ℕ} (hS : 0 < S) (hb : 0 < b)
    (H : (a:ℝ)/b < 1)
    (htail : 2*((a:ℝ)/b)^(2*terms+1)/((2*(terms:ℝ)+1)*(1-((a:ℝ)/b)^2)) ≤ (1:ℝ)/(2:ℝ)^tailBits) :
    let x : ℝ := (a:ℝ)/b
    Real.log ((1+x)/(1-x)) ≤ (logUpWith S a b terms tailBits:ℝ)/S := by
  let x : ℝ := (a:ℝ)/b
  have hx : 0 ≤ x := by dsimp [x]; positivity
  by_cases h0 : a = 0
  · simp [h0,logUpWith]
  let v := up (S*a) b
  let v₂ := up (v*v) S
  have hv : x ≤ (v:ℝ)/S := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hS)).mpr
    rw [mul_comm,← mul_div_assoc]
    simpa [x,v,Nat.cast_mul,mul_div_assoc] using le_up (S*a) b hb
  have hv₂ : x^2 ≤ (v₂:ℝ)/S := by
    rw [pow_two]
    exact (mul_le_mul hv hv hx (by positivity)).trans (up_mul hS)
  have hseries := logSeries_sound hS hx hv₂ terms 0 v (by simpa using hv)
  have hround : (1:ℝ)/(2:ℝ)^tailBits ≤ (up S (2^tailBits):ℝ)/S := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hS)).mpr
    rw [div_mul_eq_mul_div,one_mul]
    exact_mod_cast le_up S (2^tailBits) (Nat.two_pow_pos _)
  have hlog := (PrimeGap186.PhysicalIntegralBridge.log_odd_partial_sum_enclosure x hx H terms).2
  change Real.log ((1+x)/(1-x)) ≤ _
  have hh : Real.log ((1+x)/(1-x)) ≤
      2*(∑ k ∈ range terms, x^(2*k+1)/(2*(k:ℝ)+1)) + (1:ℝ)/(2:ℝ)^tailBits := by
    linarith only [hlog,htail]
  refine hh.trans ?_
  rw [logUpWith,ite_eq_right h0,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc]
  simp only [zero_add] at hseries
  exact add_le_add (mul_le_mul_of_nonneg_left hseries (by norm_num)) hround

theorem logUp_sound {S a b : ℕ} (hS : 0 < S) (hb : 0 < b) (ha : 3*a ≤ b) :
    let x : ℝ := (a:ℝ)/b
    Real.log ((1+x)/(1-x)) ≤ (logUp S a b:ℝ)/S := by
  let x : ℝ := (a:ℝ)/b
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ht : x ≤ 1/3 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr
    have h : 3*(a:ℝ) ≤ b := by exact_mod_cast ha
    linarith
  apply logUpWith_sound hS hb (ht.trans_lt (by norm_num))
  norm_num only [Nat.cast_ofNat]
  calc
    _ ≤ 2*(1/3:ℝ)^61/(61*(1-(1/3:ℝ)^2)) := by
      apply div_le_div₀ (by positivity)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx ht _) (by positivity)
      · norm_num
      · have h := pow_le_pow_left₀ hx ht 2
        linarith only [h]
    _ ≤ _ := by norm_num

theorem logStep_sound {S a b : ℕ} (hS : 0 < S) (hb : 0 < b) (ha : 10000*a ≤ b) :
    let x : ℝ := (a:ℝ)/b
    Real.log ((1+x)/(1-x)) ≤ (logStep S a b:ℝ)/S := by
  let x : ℝ := (a:ℝ)/b
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ht : x ≤ 1/10000 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr
    have h : 10000*(a:ℝ) ≤ b := by exact_mod_cast ha
    linarith
  apply logUpWith_sound hS hb (ht.trans_lt (by norm_num))
  norm_num only [Nat.cast_ofNat]
  calc
    _ ≤ 2*(1/10000:ℝ)^7/(7*(1-(1/10000:ℝ)^2)) := by
      apply div_le_div₀ (by positivity)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx ht _) (by positivity)
      · norm_num
      · have h := pow_le_pow_left₀ hx ht 2
        linarith only [h]
    _ ≤ _ := by norm_num

theorem logShort_sound {S a b : ℕ} (hS : 0 < S) (hb : 0 < b) (ha : 200*a ≤ b) :
    let x : ℝ := (a:ℝ)/b
    Real.log ((1+x)/(1-x)) ≤ (logShort S a b:ℝ)/S := by
  let x : ℝ := (a:ℝ)/b
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ht : x ≤ 1/200 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr
    have h : 200*(a:ℝ) ≤ b := by exact_mod_cast ha
    linarith
  apply logUpWith_sound hS hb (ht.trans_lt (by norm_num))
  norm_num only [Nat.cast_ofNat]
  calc
    _ ≤ 2*(1/200:ℝ)^15/(15*(1-(1/200:ℝ)^2)) := by
      apply div_le_div₀ (by positivity)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx ht _) (by positivity)
      · norm_num
      · have h := pow_le_pow_left₀ hx ht 2
        linarith only [h]
    _ ≤ _ := by norm_num

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset

namespace Physical186.SourceCertificate
open PackedNat DickmanNat

structure RankData where
  lo : ℚ
  hi : ℚ
  top : ℚ
  order : ℚ
  aDown : ℕ
  bUp : ℕ
  rLo : ℕ
  rHi : ℕ

structure RankData.Ready (p : RankData) (B : RankBand) : Prop where
  hlo : (p.lo:ℝ) = B.lo
  hhi : (p.hi:ℝ) = B.hi
  htop : (p.top:ℝ) = B.top
  horder : (p.order:ℝ) = B.m
  pos : 0 < p.lo
  ordered : p.lo ≤ p.hi
  ratio : p.hi ≤ 2*p.lo
  lower : (p.aDown:ℚ)*trialMesh ≤ p.lo
  upper : p.hi ≤ (p.bUp:ℚ)*trialMesh
  rmin : (p.rLo:ℚ)*trialMesh ≤ (p.top-p.hi)/p.order
  rmax : (p.top-p.lo)/p.order ≤ (p.rHi:ℚ)*trialMesh
  bSmall : 0 < p.bUp ∧ p.bUp ≤ 68225
  rLoSmall : 0 < p.rLo ∧ p.rLo ≤ 68225
  rHiSmall : 0 < p.rHi ∧ p.rHi ≤ 68225

def RankData.ofRow (b : Fin 6) (q : ℕ) : RankData :=
  let P := physicalSourceGroup b
  let ab := physicalSourceComponentEndpoints b q
  ⟨ab.1,ab.2,P.threshold,P.order, (⌊ab.1/trialMesh⌋:ℤ).toNat,
    (⌈ab.2/trialMesh⌉:ℤ).toNat,
    (⌊((P.threshold-ab.2)/P.order)/trialMesh⌋:ℤ).toNat,
    (⌈((P.threshold-ab.1)/P.order)/trialMesh⌉:ℤ).toNat⟩

def rankScale : ℕ := 79228162514264337593543950336

theorem rankScale_eq : rankScale = 2^96 := by decide +kernel

def RankData.ordinaryGrid (p : RankData) : ℕ := (endpointGrid p.bUp rankScale 97 (N+1)).2

def RankData.ownerGrid (p : RankData) : ℕ := (endpointGrid p.rHi rankScale 97 (N+1)).2

def RankData.lowerGrid (p : RankData) : ℕ := (endpointGrid p.rLo rankScale 97 (N+1)).1

def RankData.logNumerator (p : RankData) (x : ℚ) : ℕ :=
  let z := max p.lo (min p.hi x)
  let v := (z-p.lo)/(z+p.lo)
  min rankScale (logUp rankScale v.num.natAbs v.den)

def RankData.ownerLog (p : RankData) (j : ℕ) : ℕ := p.logNumerator ((j+1:ℕ)*trialMesh)

def RankData.sameLog (p : RankData) (j : ℕ) : ℕ :=
  p.logNumerator ((p.order*((j+1:ℕ)*trialMesh)-p.top)/(p.order-1))

noncomputable def RankData.tableAt (p : RankData) (a u l : ℕ) (o s : ℕ → ℕ) : PalmTable :=
  ⟨p.bUp,p.aDown,p.rLo,p.rHi,
    fun j => (PackedNat.get 97 a j:ℝ)/rankScale,
    fun j => (PackedNat.get 97 u j:ℝ)/rankScale,
    fun j => (PackedNat.get 97 l j:ℝ)/rankScale,
    fun j => (o j:ℝ)/rankScale,
    fun j => (s j:ℝ)/rankScale⟩

noncomputable def RankData.table (p : RankData) : PalmTable :=
  p.tableAt p.ordinaryGrid p.ownerGrid p.lowerGrid p.ownerLog p.sameLog

private theorem rankScale_pos : 0 < rankScale := by decide

private theorem feasible_le_logNumerator {p : RankData} {B : RankBand} (hp : p.Ready B) (x : ℚ) :
    feasibleLog B.lo B.hi (x:ℝ) ≤ (p.logNumerator x:ℝ)/rankScale := by
  let z := max p.lo (min p.hi x)
  let v := (z-p.lo)/(z+p.lo)
  have hz : p.lo ≤ z ∧ z ≤ 2*p.lo := ⟨le_max_left _ _,max_le_iff.mpr
    ⟨by linarith only [hp.pos], (min_le_left _ _).trans hp.ratio⟩⟩
  have hz0 : 0 < (z:ℝ) := Rat.cast_pos.mpr (hp.pos.trans_le hz.1)
  have hlo : 0 < (p.lo:ℝ) := Rat.cast_pos.mpr hp.pos
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hz.1) (by have := hp.pos; linarith only [this,hz.1])
  have hv' : 3*v ≤ 1 := by
    dsimp only [v]
    rw [← mul_div_assoc,div_le_iff₀ (by have := hp.pos; linarith only [this,hz.1])]
    linarith only [hz.2]
  have he : (v:ℝ) = (v.num.natAbs:ℝ)/v.den := by
    have hpv : 0 ≤ v.num := Rat.num_nonneg.mpr hv
    rw [Rat.cast_def]
    exact congrArg (fun y : ℤ => (y:ℝ)/(v.den:ℝ)) (Int.natAbs_of_nonneg hpv).symm
  have harg : 3*v.num.natAbs ≤ v.den := by
    have h₁ : 3*(v:ℝ) ≤ 1 := by exact_mod_cast hv'
    rw [he, ← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr v.den_pos),one_mul] at h₁
    exact_mod_cast h₁
  have hr : (1+(v:ℝ))/(1-(v:ℝ)) = (z:ℝ)/p.lo := by
    dsimp only [v]
    push_cast
    field_simp [hlo.ne',(add_pos hz0 hlo).ne']
    <;> ring
  have ht := logUp_sound rankScale_pos v.den_pos harg
  dsimp only at ht
  rw [← he,hr] at ht
  have hf : feasibleLog B.lo B.hi (x:ℝ) = Real.log ((z:ℝ)/p.lo) := by
    simp [feasibleLog,z,← hp.hlo,← hp.hhi,Rat.cast_max,Rat.cast_min]
  rw [hf,RankData.logNumerator,Nat.cast_min]
  apply (le_div_iff₀ (Nat.cast_pos.mpr rankScale_pos)).mpr
  apply le_min
  · have hz' : (z:ℝ) ≤ 2*p.lo := by exact_mod_cast hz.2
    have hq : (z:ℝ)/p.lo ≤ 2 := (div_le_iff₀ hlo).mpr hz'
    have hbound : Real.log ((z:ℝ)/p.lo) ≤ 1 := (Real.log_le_log (div_pos hz0 hlo) hq).trans
      (by norm_num only [show (2:ℝ)-1=1 by norm_num] at *; exact
        (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans_eq (by norm_num))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg rankScale)
  · exact (le_div_iff₀ (Nat.cast_pos.mpr rankScale_pos)).mp ht

set_option maxRecDepth 4096 in
theorem RankData.table_valid {p : RankData} {B : RankBand} (h : p.Ready B) : p.table.Valid B := by
  refine ⟨?_,?_,h.rLoSmall.1,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← h.hhi,width]
    exact_mod_cast h.upper
  · rw [← h.hlo,width]
    exact_mod_cast h.lower
  · rw [RankBand.threshold,← h.htop,← h.hhi,← h.horder,width]
    exact_mod_cast h.rmin
  · rw [RankBand.threshold,← h.htop,← h.hlo,← h.horder,width]
    exact_mod_cast h.rmax
  · intro j hj
    change endpoint p.bUp j ≤ (PackedNat.get 97 p.ordinaryGrid j:ℝ)/rankScale
    simpa only [RankData.ordinaryGrid,rankScale_eq,Nat.cast_pow,Nat.cast_ofNat] using
      (endpointGrid_scaled (J := N+1) h.bSmall.1 h.bSmall.2 (by decide : 96 < 97) (Nat.lt_succ_of_lt hj)).2.1
  · intro j hj
    change endpoint p.rHi j ≤ (PackedNat.get 97 p.ownerGrid j:ℝ)/rankScale
    simpa only [RankData.ownerGrid,rankScale_eq,Nat.cast_pow,Nat.cast_ofNat] using
      (endpointGrid_scaled (J := N+1) h.rHiSmall.1 h.rHiSmall.2 (by decide : 96 < 97) (Nat.lt_succ_of_lt hj)).2.1
  · intro j hj
    change (PackedNat.get 97 p.lowerGrid j:ℝ)/rankScale ≤ endpoint p.rLo j
    simpa only [RankData.lowerGrid,rankScale_eq,Nat.cast_pow,Nat.cast_ofNat] using
      (endpointGrid_scaled (J := N+1) h.rLoSmall.1 h.rLoSmall.2 (by decide : 96 < 97) (Nat.lt_succ_iff.mpr hj)).1
  · intro j _
    simpa [table,tableAt,ownerLog,width] using feasible_le_logNumerator h ((j+1:ℕ)*trialMesh)
  · intro j _
    simpa [table,tableAt,RankData.sameLog,RankBand.sameCut,width,← h.horder,← h.htop] using
      feasible_le_logNumerator h ((p.order*((j+1:ℕ)*trialMesh)-p.top)/(p.order-1))

end Physical186.SourceCertificate
end


section
open PrimeGap186

namespace Physical186.SourceCertificate

def RankData.readyCheck (p : RankData) : Bool := decide (
  0 < p.lo ∧ p.lo ≤ p.hi ∧ p.hi ≤ 2*p.lo ∧
  (p.aDown:ℚ)*trialMesh ≤ p.lo ∧ p.hi ≤ (p.bUp:ℚ)*trialMesh ∧
  (p.rLo:ℚ)*trialMesh ≤ (p.top-p.hi)/p.order ∧ (p.top-p.lo)/p.order ≤ (p.rHi:ℚ)*trialMesh ∧
  (0 < p.bUp ∧ p.bUp ≤ 68225) ∧ (0 < p.rLo ∧ p.rLo ≤ 68225) ∧
  (0 < p.rHi ∧ p.rHi ≤ 68225))

theorem RankData.ready_ofCheck {b : Fin 6} {q : ℕ} (hk : physicalSourceComponentKind b q = 1)
    (hc : (RankData.ofRow b q).readyCheck = true) : (RankData.ofRow b q).Ready (rankBand hk) := by
  obtain ⟨hp,ho,hr,hl,hu,hl',hu',hb,hx,hy⟩ := of_decide_eq_true hc
  refine ⟨?_,?_,?_,?_,hp,ho,hr,hl,hu,hl',hu',hb,hx,hy⟩ <;> rfl

set_option maxRecDepth 8192 in
theorem rankRow57_ready : (RankData.ofRow (2:Fin 6) 5).readyCheck = true := by decide +kernel

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat


def inputPackedRaw (w s e first len raw : ℕ) : ℕ :=
  mapFields w lanes (entryDown s e) 17 len first (raw >>> (w*first))

theorem inputPackedRaw_eq {w s e first len raw : ℕ}
    (hlen : 0 < len) (hn : len ≤ 2^17) :
    inputPackedRaw w s e first len raw = inputPacked s e first len (get w raw) := by
  rw [inputPackedRaw,mapFields_eq hlen hn,inputPacked,packTree_eq]
  unfold pack
  apply sum_congr rfl
  intro i _
  simp only [PackedNat.get,Nat.shiftRight_add,Nat.mul_add]

def inputBoundRaw (w s e first len raw : ℕ) : Stored :=
  if len = 0 then Stored.empty else
    let v := inputPackedRaw w s e first len raw
    ⟨len,⟨v,digitSum lanes v,len⟩⟩

theorem inputBoundRaw_sound {w s e first len raw : ℕ}
    (hs : 0 < s) (hlen : 0 < len) (hn : first+len ≤ N) (he : e ≤ 12)
    (hx : ∀ j < N, get w raw j ≤ 2*s) :
    Realizes lanes precision (inputBoundRaw w s e first len raw)
      (idealSeries s e first len (get w raw)) := by
  have h : len ≤ 2^17 := (Nat.le_add_left ..).trans (hn.trans (by decide))
  rw [inputBoundRaw,ite_eq_right hlen.ne',inputPackedRaw_eq hlen h]
  exact inputBound_sound hs hn he hx

end Physical186.SourceCertificate
end


section
open Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat ConvolutionError ProfileInt

def midpointBits : ℕ := 224
def midpointFactor : ℕ := 143289935825076987942074995452275062330931975055429205748596930


def midpoint (n x : ℕ) := midpointMul lanes n 17 midpointFactor midpointBits x

theorem midpointFactor_floor : midpointFactor = ((2^midpointBits)*13714985)/2580469186560 := by decide +kernel

set_option maxRecDepth 8192 in
theorem midpoint_real_bounds {i : ℕ} (hi : i < N) :
    ((midpointFactor:ℝ)*(2*(i:ℝ)+1))/2^midpointBits ≤ t i ∧
      t i - ((midpointFactor:ℝ)*(2*(i:ℝ)+1))/2^midpointBits ≤ (2*(N:ℝ)+1)/2^midpointBits := by
  have h := div_loss ((2^midpointBits)*13714985) 2580469186560 (by decide)
  rw [← midpointFactor_floor] at h
  have hS : 0 < (2:ℝ)^midpointBits := by positivity
  have hi' : (i:ℝ) < N := by exact_mod_cast hi
  have ht : t i = (2*(i:ℝ)+1)*13714985/2580469186560 := by
    rw [t_eq]
    norm_num [T,D]
  have hLo : (midpointFactor:ℝ)/(2:ℝ)^midpointBits ≤ (13714985:ℝ)/2580469186560 := by
    apply (div_le_iff₀ hS).mpr
    push_cast at h
    convert h.1 using 1 <;> ring
  have hHi : (13714985:ℝ)/2580469186560 - (midpointFactor:ℝ)/(2:ℝ)^midpointBits ≤ 1/2^midpointBits := by
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hS]
    push_cast at h
    convert h.2 using 1 <;> ring
  rw [ht]
  constructor
  · rw [mul_comm (midpointFactor:ℝ),mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hLo (by positivity)
  · rw [mul_comm (midpointFactor:ℝ),mul_div_assoc,mul_div_assoc,← mul_sub]
    exact (mul_le_mul_of_nonneg_left hHi (by positivity)).trans (by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith only [hi']) hS.le)

def liftAngular (n : ℕ) (a : Row) : Row :=
  ⟨midpoint n a.packed, 2*a.massBound, 2*a.loss+(2*N+1)*a.massBound/scale+n+1⟩

noncomputable def angularStep (n : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ i : Fin n, C (t i.val * P.coeff i.val) * X^i.val

theorem angularStep_digit (n : ℕ) (P : ℝ[X]) (i : Fin n) :
    truncate n (angularStep n P) i = t i.val * P.coeff i.val := by
  rw [angularStep,truncate_poly]

private theorem midpointBound (j : ℕ) (hj : j<N) : midpointFactor*(2*j+1) ≤ 2*scale := by
  have ho := (midpoint_real_bounds hj).1.trans ((t_le hj).trans (by norm_num : (21/20:ℝ)≤2))
  rw [div_le_iff₀ (by positivity : (0:ℝ)<2^midpointBits)] at ho
  have hs : (scale:ℝ) = (2:ℝ)^midpointBits := by rw [scale,Nat.cast_pow,Nat.cast_ofNat]; rfl
  rw [← hs] at ho
  exact_mod_cast ho

set_option maxRecDepth 8192 in
theorem Sound.liftAngular {n : ℕ} {P : ℝ[X]} {a : Row} (ha : Sound lanes precision n P a)
    (hn : n ≤ N) (hM : a.massBound*(2*scale) < 2^lanes) : Sound lanes precision n (angularStep n P) (SourceCertificate.liftAngular n a) := by
  have hb : midpointBits ≤ lanes := by decide
  have hfit (i : ℕ) (hi : i<n) : get lanes a.packed i * ((2*i+1)*midpointFactor) < 2^lanes := by
    rw [mul_comm (2*i+1) midpointFactor]
    have hx := (single_le_sum (f := get lanes a.packed) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans ha.mass_le
    exact (Nat.mul_le_mul hx (midpointBound i (hi.trans_le hn))).trans_lt hM
  have hJ : n ≤ 2^17 := hn.trans (by decide)
  have hDig (i : ℕ) (hi : i<n) : get lanes (midpoint n a.packed) i =
      (get lanes a.packed i * ((2*i+1)*midpointFactor))/scale :=
    midpointMul_get hJ (by decide) hb hi hfit
  have scale_eq : (scale:ℝ) = 2^precision := by rw [scale,Nat.cast_pow,Nat.cast_ofNat]
  have hpos : 0 < (scale:ℝ) := by rw [scale_eq]; positivity
  let m (i : ℕ) : ℝ := ((midpointFactor:ℝ)*(2*(i:ℝ)+1))/scale
  let f := estimate lanes precision n a
  let z := estimate lanes precision n (SourceCertificate.liftAngular n a)
  have hv (i : Fin n) : z i ≤ (m i.val)*f i ∧ (m i.val)*f i-z i ≤ 1/scale := by
    let product := get lanes a.packed i.val * ((2*i.val+1)*midpointFactor)
    have hh := div_loss product scale (by decide)
    have hp : ((product:ℕ):ℝ)/scale/scale = m i.val*f i := by
      simp only [product,m,f,estimate,scaled,← scale_eq]
      push_cast
      rw [div_div,div_mul_div_comm]
      ring
    have hz : z i = ((product/scale:ℕ):ℝ)/scale := by
      simp only [z,estimate,scaled,SourceCertificate.liftAngular,hDig i.val i.isLt,← scale_eq,product]
    rw [hz,← hp]
    constructor
    · exact div_le_div_of_nonneg_right hh.1 hpos.le
    · rw [← sub_div]
      apply div_le_div_of_nonneg_right _ hpos.le
      linarith only [hh.2]
  have hLow (i : Fin n) : m i.val ≤ t i.val ∧ t i.val - m i.val ≤ (2*(N:ℝ)+1)/scale := by
    obtain ⟨h₁,h₂⟩ := midpoint_real_bounds (i.isLt.trans_le hn)
    simpa only [m,scale,Nat.cast_pow,Nat.cast_ofNat,show precision=midpointBits by decide] using And.intro h₁ h₂
  have hm (i : Fin n) : 0 ≤ m i.val := by dsimp [m]; positivity
  have hf (i : Fin n) : 0 ≤ f i := scaled_nonneg ..
  have he (i : Fin n) : 0 ≤ truncate n P i - f i := sub_nonneg.mpr (ha.below i)
  refine ⟨?_,?_,?_,?_⟩
  · change midpoint n a.packed < _
    unfold midpoint midpointMul floorPacked
    rw [← pow_mul]
    apply (Nat.shiftRight_le ..).trans_lt
    apply Nat.and_lt_two_pow
    rw [highMask_eq_pack (by decide),pow_mul]
    exact pack_lt _ fun _ _ => Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  · intro i
    rw [angularStep_digit]
    exact (hv i).1.trans (mul_le_mul (hLow i).1 (ha.below i) (hf i) (t_pos _).le)
  · change (∑ i ∈ range n, get lanes (midpoint n a.packed) i) ≤ 2*a.massBound
    calc
      _ ≤ ∑ i ∈ range n, 2*get lanes a.packed i := by
        apply sum_le_sum
        intro i hi
        rw [hDig i (mem_range.mp hi)]
        have h := midpointBound i ((mem_range.mp hi).trans_le hn)
        rw [mul_comm (2*i+1) midpointFactor]
        calc
          _ ≤ (get lanes a.packed i*(2*scale))/scale := Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
          _ = _ := by
            rw [show get lanes a.packed i*(2*scale)=(2*get lanes a.packed i)*scale by ring,
              Nat.mul_div_cancel _ (by decide : 0<scale)]
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ ha.mass_le
  · let Dlt : ℝ := (2*N+1:ℕ)/scale
    have ht (i : Fin n) : t i.val ≤ 2 := (t_le (i.isLt.trans_le hn)).trans (by norm_num)
    have hmul (i : Fin n) : truncate n (angularStep n P) i-z i ≤
        2*(truncate n P i-f i)+Dlt*f i+1/scale := by
      rw [angularStep_digit]
      have e := mul_le_mul_of_nonneg_right (ht i) (he i)
      have e' := mul_le_mul_of_nonneg_right (hLow i).2 (hf i)
      have e'' := (hv i).2
      dsimp only [truncate] at e ⊢
      dsimp [Dlt] at e' ⊢
      push_cast at e' ⊢
      nlinarith only [e,e',e'']
    have hsum := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hmul i)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    have hD : 0 ≤ Dlt := by dsimp [Dlt]; positivity
    have hh := (add_le_add (mul_le_mul_of_nonneg_left ha.loss_le (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left ha.mass_estimate hD))
    refine (add_le_add_left hh _).trans ?_
    have hd := (div_loss ((2*N+1)*a.massBound) scale (by decide)).2
    have hd' := (div_le_iff₀ hpos).mp hd
    simp only [Dlt,SourceCertificate.liftAngular,Nat.cast_add,Nat.cast_mul,← scale_eq]
    field_simp [hpos.ne']
    push_cast at hd'
    nlinarith only [hd']

end Physical186.SourceCertificate
end


section
namespace Physical186.SourceCertificate
open PackedNat


def powers (n : ℕ) : ℕ → Row → List Row
  | 0, a => [a]
  | k+1, a => a::powers n k (liftAngular n a)

def restrict (first len : ℕ) (a : Row) : Stored :=
  ⟨len,{a with packed := lowField lanes len (a.packed >>> (lanes*first))}⟩

end Physical186.SourceCertificate
end


section
open Finset
namespace Physical186.SourceCertificate.Swift
open PackedNat

def tightIndex (w n h x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tightIndex w n h x k + ((x &&& lowField w n (stripe w k (h-(k+1)))) <<< k)

def liftFrom (off n : ℕ) (a : Row) : Row :=
  let h := n.log2+1
  let y := lowField lanes n a.packed*(2*off+1)+(tightIndex lanes n h a.packed h <<< 1)
  let p := floorPacked 224 (y*midpointFactor) (highMask lanes 224 n)
  ⟨p,2*a.massBound,2*a.loss+(2*N+1)*a.massBound/scale+(off+n)+1⟩

def upList (off n : ℕ) : ℕ → Row → List Row
  | 0, a => [a]
  | k+1, a => a::upList off n k (liftFrom off n a)

def shortPowers (first stop k : ℕ) (a : Row) :=
  (upList first (stop-first) k a).map (shifted lanes first)

theorem tight_eq (w n h x k : ℕ) : tightIndex w n h x k = indexed w n h x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tightIndex,indexed,ih]

theorem pack_slide {f g : ℕ → ℕ} {off n : ℕ}
    (ha : ∀ i<off, f i=0) (hb : ∀ i<n, f (off+i)=g i) :
    pack (2^lanes) (off+n) f = pack (2^lanes) n g <<< (lanes*off) := by
  rw [pack_append,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm (pack (2^lanes) n g)]
  have hz : pack (2^lanes) off f = 0 := by
    unfold pack
    exact sum_eq_zero fun i hi => by rw [ha _ (mem_range.mp hi),zero_mul]
  rw [hz,zero_add]
  exact congrArg (_ * ·) (sum_congr rfl fun i hi => by dsimp only; rw [hb _ (mem_range.mp hi)])

theorem floor_as_pack (x n : ℕ) :
    floorPacked 224 x (highMask lanes 224 n) =
      pack (2^lanes) n (fun i => get lanes x i / 2^224) := by
  have hm : highMask lanes 224 n < (2^lanes)^n := by
    rw [highMask_eq_pack (by decide : 0<lanes)]
    exact pack_lt _ (fun _ _ => Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have hh : floorPacked 224 x (highMask lanes 224 n) < (2^lanes)^n :=
    (Nat.shiftRight_le _ _).trans_lt (Nat.and_le_right.trans_lt hm)
  conv_lhs => rw [← Nat.mod_eq_of_lt hh,← pack_get]
  rw [pack,pack]
  exact sum_congr rfl fun i hi => by rw [get_rounded (by decide) (by decide) (mem_range.mp hi)]

theorem slide_floor (x off n : ℕ) :
    floorPacked 224 (x <<< (lanes*off)) (highMask lanes 224 (off+n)) =
      floorPacked 224 x (highMask lanes 224 n) <<< (lanes*off) := by
  rw [floor_as_pack,floor_as_pack]
  apply pack_slide
  · intro i hi
    rw [get_shifted,ite_eq_right (by omega),Nat.zero_div]
  · intro i _
    rw [get_shifted,ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem slide_raw {off n : ℕ} (hn : off+n≤N) (x : ℕ) :
    midpointRaw lanes (off+n) 17 midpointFactor (x <<< (lanes*off)) =
      ((lowField lanes n x*(2*off+1)+(tightIndex lanes n (n.log2+1) x (n.log2+1) <<< 1))*
        midpointFactor) <<< (lanes*off) := by
  have hh : n ≤ 2^(n.log2+1) := Nat.lt_log2_self.le
  rw [midpointRaw_eq (hn.trans (by decide : N≤2^17)),tight_eq,indexed_eq hh,lowField_pack]
  trans pack (2^lanes) n (fun i => get lanes x i * ((2*(off+i)+1)*midpointFactor)) <<< (lanes*off)
  · apply pack_slide
    · intro i hi
      rw [get_shifted,ite_eq_right (by omega),zero_mul]
    · intro i _
      rw [get_shifted,ite_eq_left (by omega),Nat.add_sub_cancel_left]
  · apply congrArg (· <<< (lanes*off))
    simp only [pack,Nat.shiftLeft_eq,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hh)]; ring

theorem lift_eq {off n : ℕ} (hn : off+n≤N) (a : Row) :
    shifted lanes off (liftFrom off n a) = liftAngular (off+n) (shifted lanes off a) := by
  simp only [shifted,liftFrom,liftAngular,midpoint,midpointMul,midpointBits,slide_raw hn,slide_floor]

theorem upList_eq {off n : ℕ} (hn : off+n≤N) (k : ℕ) (a : Row) :
    (upList off n k a).map (shifted lanes off) = powers (off+n) k (shifted lanes off a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [upList,List.map_cons,ih,lift_eq hn,powers]

theorem shortPowers_eq {first stop : ℕ} (hlt : first ≤ stop) (hn : stop≤N) (k : ℕ) (a : Row) :
    shortPowers first stop k a = powers stop k (shifted lanes first a) := by
  rw [shortPowers,upList_eq (by rwa [Nat.add_sub_of_le hlt]),Nat.add_sub_of_le hlt]

end Physical186.SourceCertificate.Swift
end


section
open PrimeGap186

namespace Physical186.SourceCertificate
open PackedNat DickmanNat

structure RankFields where
  ordinary : ℕ
  owner : ℕ
  lower : ℕ

def RankData.fields (p : RankData) : RankFields := ⟨p.ordinaryGrid,p.ownerGrid,p.lowerGrid⟩
def RankData.rawScale : ℕ := 6277101735386680763835789423207666416102355444464034512896

theorem RankData.rawScale_eq : RankData.rawScale = rankScale^2 := by decide +kernel

def RankData.rawAt (p : RankData) (v : RankFields) (o s : ℕ → ℕ) (channel j : ℕ) : ℕ :=
  match channel with
  | 0 => rankScale * PackedNat.get 97 v.ordinary j
  | 1 => PackedNat.get 97 v.owner (j-p.bUp) * o j
  | 2 => if ((j+1:ℕ)*trialMesh : ℚ) ≤ (p.top-p.hi)/p.order then 0 else
      rankScale * (PackedNat.get 97 v.ordinary j-PackedNat.get 97 v.lower (j+1))
  | _ => (PackedNat.get 97 v.ordinary (j-p.bUp)-PackedNat.get 97 v.lower (j+1-p.aDown))*s j

def RankData.raw (p : RankData) (v : RankFields) : ℕ → ℕ → ℕ :=
  p.rawAt v p.ownerLog p.sameLog

noncomputable def RankData.palmAt (p : RankData) (v : RankFields) (o s : ℕ → ℕ) : Palm :=
  let h := (trialMesh:ℝ)/(RankData.rawScale:ℝ)
  ⟨fun j => h*p.rawAt v o s 0 j,fun j => h*p.rawAt v o s 1 j,
    fun j => h*p.rawAt v o s 2 j,fun j => h*p.rawAt v o s 3 j⟩

noncomputable def RankData.palm (p : RankData) : Palm := p.palmAt p.fields p.ownerLog p.sameLog

end Physical186.SourceCertificate
end


section
open PrimeGap186

namespace Physical186.SourceCertificate
open PackedNat DickmanNat

def rankLanes : ℕ := 193


set_option maxRecDepth 8192 in
theorem rankRaw_le {p : RankData} {B : RankBand} (hp : p.Ready B) (tag : ℕ) {j : ℕ} (hj : j<N) :
    p.raw p.fields tag j ≤ RankData.rawScale := by
  have ha (i : ℕ) (hi : i < N+1) : PackedNat.get 97 p.fields.ordinary i ≤ rankScale := by
    have h := (endpointGrid_scaled (M := p.bUp) (J := N+1) hp.bSmall.1 hp.bSmall.2
      (by decide : 96 < 97) hi).2.2
    simpa only [RankData.fields,RankData.ordinaryGrid,RankData.ownerGrid,rankScale_eq] using h
  have hb (i : ℕ) (hi : i < N+1) : PackedNat.get 97 p.fields.owner i ≤ rankScale := by
    have h := (endpointGrid_scaled (M := p.rHi) (J := N+1) hp.rHiSmall.1 hp.rHiSmall.2
      (by decide : 96 < 97) hi).2.2
    simpa only [RankData.fields,RankData.ordinaryGrid,RankData.ownerGrid,rankScale_eq] using h
  have hO : p.ownerLog j ≤ rankScale := min_le_left ..
  have hS : p.sameLog j ≤ rankScale := min_le_left ..
  have hJ : j < N+1 := hj.trans (Nat.lt_succ_self _)
  have hA := ha j hJ
  have hA' := ha (j-p.bUp) ((Nat.sub_le ..).trans_lt hJ)
  have hB := hb (j-p.bUp) ((Nat.sub_le ..).trans_lt hJ)
  rw [RankData.rawScale_eq]
  unfold RankData.raw RankData.rawAt
  split
  · rw [pow_two]; exact Nat.mul_le_mul_left _ hA
  · rw [pow_two]; exact Nat.mul_le_mul hB hO
  · split
    · exact Nat.zero_le _
    · rw [pow_two]
      exact Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans hA)
  · rw [pow_two]
    exact Nat.mul_le_mul ((Nat.sub_le ..).trans hA') hS

def rankPackedReference (p : RankData) (channel : ℕ) : ℕ :=
  packTree rankLanes (fun j => p.raw p.fields channel j) 0 N

theorem rankPackedReference_get {p : RankData} {B : RankBand} (hp : p.Ready B) (channel : ℕ)
    {j : ℕ} (hj : j < N) : PackedNat.get rankLanes (rankPackedReference p channel) j = p.raw p.fields channel j := by
  rw [rankPackedReference,packTree_eq]
  simp only [zero_add]
  exact get_pack hj _ fun i hi => (rankRaw_le hp channel hi).trans_lt (by decide +kernel)

end Physical186.SourceCertificate
end


section
open PrimeGap186

namespace Physical186.SourceCertificate
open PackedNat
open Physical186.DickmanNat (endpointGrid)

def zipFields (w W : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, i, x, y => f i (PackedNat.get w x 0) (PackedNat.get w y 0)
  | d+1, n, i, x, y =>
    if n = 1 then f i (PackedNat.get w x 0) (PackedNat.get w y 0)
    else
      let h := n/2
      append W h
        (zipFields w W f d h i (lowField w h x) (lowField w h y))
        (zipFields w W f d (n-h) (i+h) (x >>> (w*h)) (y >>> (w*h)))

def rankResidual (length cap raw : ℕ) : ℕ :=
  append 97 cap (DickmanNat.constant 97 cap (rankScale,rankScale)).1 (lowField 97 (length-cap) raw)

def rankGridEnd (upper : Bool) (M : ℕ) : ℕ :=
  let v := endpointGrid M rankScale 97 (N+1)
  if upper then v.2 else v.1

def RankData.ownerWith (p : RankData) (v : RankFields) (o : ℕ → ℕ) : ℕ :=
  mapFields 97 rankLanes (fun j u => u*o j) 17 N 0 (rankResidual N p.bUp v.owner)

def RankData.sameWith (p : RankData) (v : RankFields) (s : ℕ → ℕ) : ℕ :=
  zipFields 97 rankLanes (fun j u d => (u-d)*s j) 17 N 0
    (rankResidual N p.bUp v.ordinary) ((rankResidual (N+1) p.aDown v.lower) >>> 97)

def RankData.fastOwner (p : RankData) : ℕ := p.ownerWith p.fields p.ownerLog

def RankData.fastSame (p : RankData) : ℕ := p.sameWith p.fields p.sameLog

def RankData.floorRow (p : RankData) (channel : ℕ) : ℕ :=
  let v := p.fields
  if channel=1 then p.fastOwner else
  if channel=0 then mapFields 97 rankLanes (fun _ x => rankScale*x) 17 N 0 v.ordinary else
  if channel=2 then zipFields 97 rankLanes
    (fun j a b => if ((j+1:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order then 0 else rankScale*(a-b))
       17 N 0 v.ordinary (v.lower >>> 97)
  else if channel=3 then p.fastSame else rankPackedReference p channel


def rankResidue (w len cap raw : ℕ) : ℕ :=
  append w cap (DickmanNat.rep w cap * rankScale) (lowField w (len-cap) raw)

end Physical186.SourceCertificate
end


section
open PrimeGap186
namespace Physical186.SourceCertificate

def RankData.clamp (p : RankData) (x : ℚ) : ℚ := max p.lo (min p.hi x)

def ratioTop (a b : ℚ) : ℕ := (b.num*a.den-a.num*b.den).toNat
def ratioBottom (a b : ℚ) : ℕ := (b.num*a.den+a.num*b.den).toNat

def ratioLogUp (a b : ℚ) : ℕ :=
  let n := ratioTop a b
  let d := ratioBottom a b
  if 200*n ≤ d then logShort rankScale n d else logUp rankScale n d

theorem ratioLogUp_sound {a b : ℚ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2*a) :
    Real.log ((b:ℝ)/(a:ℝ)) ≤ (ratioLogUp a b:ℝ)/rankScale := by
  let z := (b-a)/(b+a)
  have ha' : 0 < (a:ℝ) := Rat.cast_pos.mpr ha
  have hb' : 0 < (b:ℝ) := Rat.cast_pos.mpr (ha.trans_le hab)
  have hsum : 0 < b+a := add_pos (ha.trans_le hab) ha
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hab) hsum.le
  have hz₁ : 3*z ≤ 1 := by
    dsimp only [z]
    rw [← mul_div_assoc,div_le_iff₀ hsum]
    linarith only [hb]
  let n := ratioTop a b
  let d := ratioBottom a b
  have hd₀ : 0 < (a.den:ℝ)*(b.den:ℝ) := mul_pos (Nat.cast_pos.mpr a.den_pos) (Nat.cast_pos.mpr b.den_pos)
  have hnum : ((b.num*(a.den:ℤ)-a.num*(b.den:ℤ):ℤ):ℝ) =
      ((b:ℝ)-(a:ℝ))*((a.den:ℝ)*(b.den:ℝ)) := by
    rw [Rat.cast_def,Rat.cast_def]
    push_cast
    field_simp [(Nat.cast_pos.mpr a.den_pos : (0:ℝ)<a.den).ne',
      (Nat.cast_pos.mpr b.den_pos : (0:ℝ)<b.den).ne'] <;> ring
  have hden : ((b.num*(a.den:ℤ)+a.num*(b.den:ℤ):ℤ):ℝ) =
      ((b:ℝ)+(a:ℝ))*((a.den:ℝ)*(b.den:ℝ)) := by
    rw [Rat.cast_def,Rat.cast_def]
    push_cast
    field_simp [(Nat.cast_pos.mpr a.den_pos : (0:ℝ)<a.den).ne',
      (Nat.cast_pos.mpr b.den_pos : (0:ℝ)<b.den).ne'] <;> ring
  have hn0 : 0 ≤ b.num*(a.den:ℤ)-a.num*(b.den:ℤ) := by
    have h : (0:ℝ) ≤ ((b.num*(a.den:ℤ)-a.num*(b.den:ℤ):ℤ):ℝ) := hnum ▸
      mul_nonneg (sub_nonneg.mpr (Rat.cast_le.mpr hab)) hd₀.le
    exact_mod_cast h
  have hd0 : 0 < b.num*(a.den:ℤ)+a.num*(b.den:ℤ) := by
    have h : (0:ℝ) < ((b.num*(a.den:ℤ)+a.num*(b.den:ℤ):ℤ):ℝ) := hden ▸
      mul_pos (add_pos hb' ha') hd₀
    exact_mod_cast h
  have hnn : (n:ℝ) = ((b:ℝ)-(a:ℝ))*((a.den:ℝ)*(b.den:ℝ)) := by
    unfold n ratioTop
    have h := congrArg (fun z : ℤ => (z:ℝ)) (Int.toNat_of_nonneg hn0)
    rw [Int.cast_natCast] at h
    exact h.trans hnum
  have hdd : (d:ℝ) = ((b:ℝ)+(a:ℝ))*((a.den:ℝ)*(b.den:ℝ)) := by
    unfold d ratioBottom
    have h := congrArg (fun z : ℤ => (z:ℝ)) (Int.toNat_of_nonneg hd0.le)
    rw [Int.cast_natCast] at h
    exact h.trans hden
  have hd : 0 < d := by
    apply (Nat.cast_pos (α := ℝ)).mp
    rw [hdd]
    exact mul_pos (add_pos hb' ha') hd₀
  have he : (z:ℝ) = (n:ℝ)/d := by
    dsimp only [z]
    push_cast
    rw [hnn,hdd,mul_div_mul_right _ _ hd₀.ne']
  have harg : 3*n ≤ d := by
    have h : 3*(z:ℝ) ≤ 1 := by exact_mod_cast hz₁
    rw [he,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hd),one_mul] at h
    exact_mod_cast h
  have hratio : (1+(z:ℝ))/(1-(z:ℝ)) = (b:ℝ)/(a:ℝ) := by
    dsimp only [z]
    push_cast
    field_simp [ha'.ne',(add_pos hb' ha').ne'] <;> ring
  have hS : 0 < rankScale := by decide
  change _ ≤ ((if 200*n ≤ d then logShort rankScale n d else logUp rankScale n d:ℕ):ℝ)/rankScale
  rw [← hratio,he]
  split_ifs with h
  · exact logShort_sound hS hd h
  · exact logUp_sound hS hd harg

def RankData.logBase (p : RankData) (f : ℕ → ℚ) (j : ℕ) :=
  ratioLogUp p.lo (p.clamp (f j))

def RankData.logBlock (p : RankData) (f : ℕ → ℚ) (start j : ℕ) (base : ℕ) : ℕ :=
  min rankScale (base+ratioLogUp (p.clamp (f start)) (p.clamp (f j)))


def RankData.logChunk (p : RankData) (f : ℕ → ℚ) (start len : ℕ) : ℕ :=
  let base := p.logBase f start
  PackedNat.packTree 97 (fun j => p.logBlock f start j base) start len

def RankData.logArrayAux (p : RankData) (f : ℕ → ℚ) : ℕ → ℕ → ℕ → ℕ
  | 0, first, number => p.logChunk f first number
  | depth+1, first, number =>
    if number ≤ 64 then p.logChunk f first number else
    let left := number/2
    PackedNat.append 97 left (p.logArrayAux f depth first left)
      (p.logArrayAux f depth (first+left) (number-left))

def RankData.logArray (p : RankData) (f : ℕ → ℚ) (first len : ℕ) : ℕ :=
  p.logArrayAux f 11 first len

def RankData.ownerCut (_p : RankData) (j : ℕ) : ℚ := (j+1:ℕ)*trialMesh

def RankData.sameCut (p : RankData) (j : ℕ) : ℚ :=
  (p.order*((j+1:ℕ)*trialMesh)-p.top)/(p.order-1)

set_option maxRecDepth 8192 in
theorem RankData.logBlock_sound {p : RankData} {B : RankBand} (h : p.Ready B)
    (f : ℕ → ℚ) (hf : Monotone f) {start j : ℕ} (hj : start ≤ j) :
    feasibleLog B.lo B.hi (f j:ℝ) ≤ (p.logBlock f start j (p.logBase f start):ℝ)/rankScale := by
  let a := p.clamp (f start)
  let b := p.clamp (f j)
  have ha : p.lo ≤ a := le_max_left ..
  have hb : b ≤ 2*p.lo := max_le_iff.mpr
    ⟨by linarith only [h.pos],(min_le_left _ _).trans h.ratio⟩
  have hab : a ≤ b := max_le_max_left _ (min_le_min_left _ (hf hj))
  have ha₀ : 0 < (a:ℝ) := Rat.cast_pos.mpr (h.pos.trans_le ha)
  have hb₀ : 0 < (b:ℝ) := Rat.cast_pos.mpr ((h.pos.trans_le ha).trans_le hab)
  have hl₀ : 0 < (p.lo:ℝ) := Rat.cast_pos.mpr h.pos
  have hal := ratioLogUp_sound h.pos ha (hab.trans hb)
  have hal' := ratioLogUp_sound (h.pos.trans_le ha) hab
    (hb.trans (mul_le_mul_of_nonneg_left ha (by norm_num)))
  have he : feasibleLog B.lo B.hi (f j:ℝ) = Real.log ((b:ℝ)/(p.lo:ℝ)) := by
    simp [feasibleLog,b,RankData.clamp,← h.hhi,← h.hlo,Rat.cast_max,Rat.cast_min]
  have hadd : Real.log ((a:ℝ)/(p.lo:ℝ)) + Real.log ((b:ℝ)/(a:ℝ)) =
      Real.log ((b:ℝ)/(p.lo:ℝ)) := by
    rw [← Real.log_mul (div_ne_zero ha₀.ne' hl₀.ne') (div_ne_zero hb₀.ne' ha₀.ne')]
    congr 1
    field_simp [ha₀.ne',hl₀.ne']
  have hS : 0 < (rankScale:ℝ) := Nat.cast_pos.mpr (by decide)
  rw [he,RankData.logBlock,Nat.cast_min,← min_div_div_right hS.le]
  apply le_min
  · rw [div_self hS.ne']
    have hb' : (b:ℝ) ≤ 2*p.lo := by exact_mod_cast hb
    have ht := (div_le_iff₀ hl₀).mpr hb'
    have hA := Real.log_le_log (div_pos hb₀ hl₀) ht
    have hB := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [hA,hB]
  · rw [Nat.cast_add,add_div,← hadd]
    exact add_le_add hal hal'

open PackedNat in
theorem RankData.logChunk_digit (p : RankData) (f : ℕ → ℚ) {first len i : ℕ} (hi : i<len) :
    get 97 (p.logChunk f first len) i = p.logBlock f first (first+i) (p.logBase f first) := by
  rw [RankData.logChunk,packTree_eq,get_pack hi]
  intro j _
  exact (min_le_left ..).trans_lt (by decide)

open PackedNat in
theorem RankData.logArrayAux_sound {p : RankData} {B : RankBand} (h : p.Ready B)
    (f : ℕ → ℚ) (hf : Monotone f) (depth : ℕ) {first len i : ℕ} (hi : i<len) :
    let z := get 97 (p.logArrayAux f depth first len) i
    feasibleLog B.lo B.hi (f (first+i):ℝ) ≤ (z:ℝ)/rankScale ∧ z ≤ rankScale := by
  have hchunk {lo n k : ℕ} (hk : k<n) :
      let z := get 97 (p.logChunk f lo n) k
      feasibleLog B.lo B.hi (f (lo+k):ℝ) ≤ (z:ℝ)/rankScale ∧ z ≤ rankScale := by
    dsimp only
    rw [p.logChunk_digit f hk]
    exact ⟨p.logBlock_sound h f hf (Nat.le_add_right ..),min_le_left ..⟩
  induction depth generalizing first len i with
  | zero => exact hchunk hi
  | succ depth ih =>
    dsimp only [RankData.logArrayAux]
    split_ifs with hn
    · exact hchunk hi
    let left := len/2
    let a := p.logArrayAux f depth first left
    let b := p.logArrayAux f depth (first+left) (len-left)
    have packed (depth first len : ℕ) : p.logArrayAux f depth first len < (2^97)^len := by
      induction depth generalizing first len with
      | zero =>
        rw [RankData.logArrayAux,RankData.logChunk,packTree_eq]
        exact pack_lt _ (fun _ _ => (min_le_left ..).trans_lt (by decide))
      | succ depth ih =>
        rw [RankData.logArrayAux]
        split_ifs with hh
        · rw [RankData.logChunk,packTree_eq]
          exact pack_lt _ (fun _ _ => (min_le_left ..).trans_lt (by decide))
        · dsimp only [append]
          rw [Nat.shiftLeft_eq,pow_mul]
          have h := ih first (len/2)
          have h' := ih (first+len/2) (len-len/2)
          have he : ((2:ℕ)^97)^len = ((2:ℕ)^97)^(len/2) * ((2:ℕ)^97)^(len-len/2) := by
            rw [← pow_add,Nat.add_sub_of_le (by omega : len/2≤len)]
          rw [he]
          exact (Nat.add_lt_add_right h _).trans_le (by
            rw [add_comm,← Nat.succ_mul,mul_comm]
            exact Nat.mul_le_mul_left _ h')
    have ha : a < (2^97)^left := packed depth first left
    have hb : b < (2^97)^(len-left) := packed depth (first+left) (len-left)
    have he (i : ℕ) (hi : i<len) :
        get 97 (append 97 left a b) i = if i<left then get 97 a i else get 97 b (i-left) := by
      have h₁ : pack (2^97) left (get 97 a) = a := by rw [pack_get,Nat.mod_eq_of_lt ha]
      have h₂ : pack (2^97) (len-left) (get 97 b) = b := by rw [pack_get,Nat.mod_eq_of_lt hb]
      have hp : pack (2^97) len (fun i => if i<left then get 97 a i else get 97 b (i-left)) =
          append 97 left a b := by
        conv_lhs => rw [← Nat.add_sub_of_le (show left≤len by dsimp [left];omega),pack_append]
        simp only [append,Nat.shiftLeft_eq,pow_mul]
        have hf : pack (2^97) left (fun i => if i<left then get 97 a i else get 97 b (i-left)) =
          pack (2^97) left (get 97 a) := by
          unfold pack
          exact Finset.sum_congr rfl fun i h => by simp [Finset.mem_range.mp h]
        have hh : pack (2^97) (len-left)
            (fun i => if left+i<left then get 97 a (left+i) else get 97 b (left+i-left)) =
              pack (2^97) (len-left) (get 97 b) := by
          unfold pack
          exact Finset.sum_congr rfl fun i _ => by simp
        rw [hf,h₁,hh,h₂,mul_comm b]
      rw [← hp,get_pack hi]
      intro j _
      split <;> exact get_lt ..
    rw [he _ hi]
    split_ifs with hh
    · exact ih hh
    · have hi' : i-left < len-left := by omega
      have hR := ih (first := first+left) hi'
      simpa only [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_not_gt hh)] using hR

end Physical186.SourceCertificate
end


section
open PrimeGap186
namespace Physical186.SourceCertificate
open PackedNat

def RankData.fastOwnerWith (p : RankData) (raw : ℕ) (first len : ℕ) : ℕ :=
  let rho := lowField 97 len ((rankResidual N p.bUp raw) >>> (97*first))
  zipFields 97 rankLanes (fun _ x y => x*y) 17 len 0 rho (p.logArray p.ownerCut first len)

def RankData.fastSameWith (p : RankData) (ordinary lower : ℕ) (first len : ℕ) : ℕ :=
  let u := (rankResidual N p.bUp ordinary) >>> (97*first)
  let d := (rankResidual (N+1) p.aDown lower) >>> (97*(first+1))
  let defects := zipFields 97 97 (fun _ x y => x-y) 17 len 0 u d
  zipFields 97 rankLanes (fun _ x y => x*y) 17 len 0 defects (p.logArray p.sameCut first len)

def RankData.fastOwnerRow (p : RankData) (first len : ℕ) : ℕ :=
  p.fastOwnerWith p.fields.owner first len

def RankData.fastSameRow (p : RankData) (first len : ℕ) : ℕ :=
  p.fastSameWith p.fields.ordinary p.fields.lower first len

def RankData.fastOrdinaryOf (w len raw : ℕ) : ℕ :=
  lowField w len raw * rankScale

def RankData.fastOtherOf (p : RankData) (w first len u d : ℕ) : ℕ :=
  zipFields w w (fun j a b =>
    if ((j+1:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order then 0 else rankScale*(a-b))
    17 len first (u >>> (w*first)) (d >>> (w*(first+1)))

def RankData.fastOwnerOf (p : RankData) (w first len u logs : ℕ) : ℕ :=
  let rho := rankResidue w N p.bUp u >>> (w*first)
  zipFields w w (fun _ x y => x*y) 17 len 0 rho logs

def RankData.fastSameOf (p : RankData) (w first len u d logs : ℕ) : ℕ :=
  let up := rankResidue w N p.bUp u >>> (w*first)
  let lo := rankResidue w (N+1) p.aDown d >>> (w*(first+1))
  let defects := zipFields w w (fun _ x y => x-y) 17 len 0 up lo
  zipFields w w (fun _ x y => x*y) 17 len 0 defects logs

end Physical186.SourceCertificate
end


section
open PrimeGap186
namespace Physical186.SourceCertificate

structure RawRat where
  num : ℤ
  den : ℕ

def RawRat.ofRat (q : ℚ) : RawRat := ⟨q.num,q.den⟩
def RawRat.value (x : RawRat) : ℚ := Rat.divInt x.num x.den
def RawRat.compareLe (x y : RawRat) : Prop := x.num*y.den ≤ y.num*x.den
instance (x y : RawRat) : Decidable (x.compareLe y) :=
  inferInstanceAs (Decidable (x.num*y.den ≤ y.num*x.den))

def RawRat.clip (lo hi x : RawRat) : RawRat :=
  if x.compareLe lo then lo else if hi.compareLe x then hi else x

def RawRat.log (a b : RawRat) : ℕ :=
  let n := (b.num*a.den-a.num*b.den).toNat
  let d := (b.num*a.den+a.num*b.den).toNat
  if 200*n ≤ d then logShort rankScale n d else logUp rankScale n d

def rawOwner (j : ℕ) : RawRat := ⟨(j+1:ℤ)*13714985,1290234593280⟩

def RankData.rawSame (p : RankData) (j : ℕ) : RawRat :=
  let n := (rawOwner j).num
  let d := (rawOwner j).den
  let m := p.order.num
  let q := p.order.den
  let T := p.top.num
  let D := p.top.den
  ⟨m*n*D-T*q*d,(m-q).toNat*d*D⟩

def RankData.rawLogChunk (p : RankData) (f : ℕ → RawRat) (first len : ℕ) : ℕ :=
  let lo := RawRat.ofRat p.lo
  let hi := RawRat.ofRat p.hi
  let a := RawRat.clip lo hi (f first)
  let k := RawRat.log lo a
  PackedNat.packTree 97 (fun j => min rankScale (k+RawRat.log a (RawRat.clip lo hi (f j)))) first len

def RankData.rawLogArrayAux (p : RankData) (f : ℕ → RawRat) : ℕ → ℕ → ℕ → ℕ
  | 0, start, len => p.rawLogChunk f start len
  | d+1, start, len =>
    if len ≤ 64 then p.rawLogChunk f start len else
    let mid := len/2
    PackedNat.append 97 mid (p.rawLogArrayAux f d start mid)
      (p.rawLogArrayAux f d (start+mid) (len-mid))

def RankData.rawLogArray (p : RankData) (f : ℕ → RawRat) (first len : ℕ) : ℕ :=
  p.rawLogArrayAux f 11 first len

end Physical186.SourceCertificate
end


section
open PrimeGap186
namespace Physical186.SourceCertificate

theorem RawRat.ofRat_value (a : ℚ) : (RawRat.ofRat a).value = a := by
  rw [RawRat.ofRat,RawRat.value]
  exact Rat.num_divInt_den a

theorem RawRat.compareLe_iff {x y : RawRat} (hx : 0 < x.den) (hy : 0 < y.den) :
    x.compareLe y ↔ x.value ≤ y.value := by
  unfold RawRat.compareLe RawRat.value
  rw [Rat.divInt_eq_div,Rat.divInt_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (Iff.rfl : x.num*(y.den:ℤ) ≤ y.num*(x.den:ℤ) ↔ _)

theorem RawRat.clip_value {lo hi x : RawRat} (hl : 0 < lo.den) (hh : 0 < hi.den) (hx : 0 < x.den)
    (h : lo.value ≤ hi.value) :
    (clip lo hi x).value = max lo.value (min hi.value x.value) := by
  unfold clip
  rw [if_congr (compareLe_iff hx hl) rfl rfl]
  split_ifs with h₁
  · rw [min_eq_right (h₁.trans h),max_eq_left h₁]
  · rename_i h₂
    rw [min_eq_left ((compareLe_iff hh hx).mp h₂),max_eq_right h]
  · rename_i h₂
    have hn : ¬ hi.value ≤ x.value := fun hh' => h₂ ((compareLe_iff hh hx).mpr hh')
    rw [min_eq_right (le_of_not_ge hn),max_eq_right (le_of_not_ge h₁)]

theorem rawOwner_value (i : ℕ) : (rawOwner i).value = (i+1:ℕ)*trialMesh := by
  unfold rawOwner RawRat.value
  push_cast
  rw [Rat.divInt_eq_div]
  norm_num [trialMesh]
  ring

theorem rawOwner_den_pos (i : ℕ) : 0 < (rawOwner i).den := by
  change 0 < 1290234593280
  decide

theorem RankData.rawSame_den_pos (p : RankData) (hp : 1 < p.order) (i : ℕ) :
    0 < (p.rawSame i).den := by
  have hm : (p.order.den:ℤ) < p.order.num := by
    have h := hp
    rw [Rat.num_divInt_den p.order |> Eq.symm,Rat.divInt_eq_div,lt_div_iff₀ (by positivity),one_mul] at h
    exact_mod_cast h
  unfold RankData.rawSame
  exact Nat.mul_pos (Nat.mul_pos (Int.pos_iff_toNat_pos.mp (sub_pos.mpr hm)) (rawOwner_den_pos _)) p.top.den_pos

theorem RankData.rawSame_value (p : RankData) (hp : 1 < p.order) (i : ℕ) :
    (p.rawSame i).value = p.sameCut i := by
  have hp' : (p.order.den:ℤ)<p.order.num := by
    have h := hp
    rw [Rat.num_divInt_den p.order |> Eq.symm,Rat.divInt_eq_div,lt_div_iff₀ (by positivity),one_mul] at h
    exact_mod_cast h
  unfold RankData.rawSame RawRat.value
  rw [Rat.divInt_eq_div,RankData.sameCut]
  have ho := rawOwner_value i
  unfold RawRat.value at ho
  rw [Rat.divInt_eq_div] at ho
  rw [← ho]
  conv_rhs =>
    rw [← Rat.num_divInt_den p.order,← Rat.num_divInt_den p.top,Rat.divInt_eq_div,Rat.divInt_eq_div]
  rw [Nat.cast_mul,Nat.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_sub,Int.cast_mul,Int.cast_mul,
    ← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hp'.le)]
  push_cast
  have hDen : ((rawOwner i).den:ℚ) ≠ 0 := by unfold rawOwner; norm_num
  have h₀ : (p.order.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.order.den_pos.ne'
  have h₁ : (p.top.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.top.den_pos.ne'
  have h₂ : (p.order.num:ℚ)-p.order.den ≠ 0 := by exact_mod_cast (sub_pos.mpr hp').ne'
  field_simp [hDen,h₀,h₁,h₂]
  <;> ring

theorem RawRat.logRatio_numeric {a b : RawRat} (haD : 0 < a.den) (hbD : 0 < b.den)
    (ha : 0 < a.value) (hab : a.value ≤ b.value) (hb : b.value ≤ 2*a.value) :
    let n := (b.num*a.den-a.num*b.den).toNat
    let d := (b.num*a.den+a.num*b.den).toNat
    0<d ∧ 3*n≤d ∧ (1+(n:ℝ)/d)/(1-(n:ℝ)/d) = (b.value:ℝ)/(a.value:ℝ) := by
  let z := (b.value-a.value)/(b.value+a.value)
  have ha' : 0 < (a.value:ℝ) := Rat.cast_pos.mpr ha
  have hb' : 0 < (b.value:ℝ) := Rat.cast_pos.mpr (ha.trans_le hab)
  have hsum : 0 < b.value+a.value := add_pos (ha.trans_le hab) ha
  have hz₁ : 3*z ≤ 1 := by
    dsimp only [z]
    rw [← mul_div_assoc,div_le_iff₀ hsum]
    linarith only [hb]
  let n := (b.num*a.den-a.num*b.den).toNat
  let d := (b.num*a.den+a.num*b.den).toNat
  have hd₀ : 0 < (a.den:ℝ)*(b.den:ℝ) := mul_pos (Nat.cast_pos.mpr haD) (Nat.cast_pos.mpr hbD)
  have hnum : ((b.num*(a.den:ℤ)-a.num*(b.den:ℤ):ℤ):ℝ) =
      ((b.value:ℝ)-(a.value:ℝ))*((a.den:ℝ)*(b.den:ℝ)) := by
    rw [RawRat.value,RawRat.value,Rat.divInt_eq_div,Rat.divInt_eq_div]
    push_cast
    field_simp [(Nat.cast_pos.mpr haD : (0:ℝ)<a.den).ne',
      (Nat.cast_pos.mpr hbD : (0:ℝ)<b.den).ne'] <;> ring
  have hden : ((b.num*(a.den:ℤ)+a.num*(b.den:ℤ):ℤ):ℝ) =
      ((b.value:ℝ)+(a.value:ℝ))*((a.den:ℝ)*(b.den:ℝ)) := by
    rw [RawRat.value,RawRat.value,Rat.divInt_eq_div,Rat.divInt_eq_div]
    push_cast
    field_simp [(Nat.cast_pos.mpr haD : (0:ℝ)<a.den).ne',
      (Nat.cast_pos.mpr hbD : (0:ℝ)<b.den).ne'] <;> ring
  have hn0 : 0 ≤ b.num*(a.den:ℤ)-a.num*(b.den:ℤ) := by
    have h : (0:ℝ) ≤ ((b.num*(a.den:ℤ)-a.num*(b.den:ℤ):ℤ):ℝ) := hnum ▸
      mul_nonneg (sub_nonneg.mpr (Rat.cast_le.mpr hab)) hd₀.le
    exact_mod_cast h
  have hd0 : 0 < b.num*(a.den:ℤ)+a.num*(b.den:ℤ) := by
    have h : (0:ℝ) < ((b.num*(a.den:ℤ)+a.num*(b.den:ℤ):ℤ):ℝ) := hden ▸
      mul_pos (add_pos hb' ha') hd₀
    exact_mod_cast h
  have hnn : (n:ℝ) = ((b.value:ℝ)-(a.value:ℝ))*((a.den:ℝ)*(b.den:ℝ)) := by
    unfold n
    have h := congrArg (fun z : ℤ => (z:ℝ)) (Int.toNat_of_nonneg hn0)
    rw [Int.cast_natCast] at h
    exact h.trans hnum
  have hdd : (d:ℝ) = ((b.value:ℝ)+(a.value:ℝ))*((a.den:ℝ)*(b.den:ℝ)) := by
    unfold d
    have h := congrArg (fun z : ℤ => (z:ℝ)) (Int.toNat_of_nonneg hd0.le)
    rw [Int.cast_natCast] at h
    exact h.trans hden
  have hd : 0 < d := by
    apply (Nat.cast_pos (α := ℝ)).mp
    rw [hdd]
    exact mul_pos (add_pos hb' ha') hd₀
  have he : (z:ℝ) = (n:ℝ)/d := by
    dsimp only [z]
    push_cast
    rw [hnn,hdd,mul_div_mul_right _ _ hd₀.ne']
  have harg : 3*n ≤ d := by
    have h : 3*(z:ℝ) ≤ 1 := by exact_mod_cast hz₁
    rw [he,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hd),one_mul] at h
    exact_mod_cast h
  have hratio : (1+(z:ℝ))/(1-(z:ℝ)) = (b.value:ℝ)/(a.value:ℝ) := by
    dsimp only [z]
    push_cast
    field_simp [ha'.ne',(add_pos hb' ha').ne'] <;> ring
  exact ⟨hd,harg,he ▸ hratio⟩

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset
namespace Physical186.SourceCertificate
open PackedNat

def dyadicLogShift (n d : ℕ) : ℕ :=
  if 10000*n ≤ d then logStep rankScale n d
  else if 200*n ≤ d then logShort rankScale n d else logUp rankScale n d

private theorem dyadicLogShift_sound {n d : ℕ} (hd : 0 < d) (hn : 3*n ≤ d) :
    Real.log ((1+(n:ℝ)/d)/(1-(n:ℝ)/d)) ≤ (dyadicLogShift n d:ℝ)/rankScale := by
  have hs : 0 < rankScale := by decide
  unfold dyadicLogShift
  split_ifs with h h'
  · exact logStep_sound hs hd h
  · exact logShort_sound hs hd h'
  · exact logUp_sound hs hd hn

def RawRat.shortLog (a b : RawRat) : ℕ :=
  let n := (b.num*a.den-a.num*b.den).toNat
  let d := (b.num*a.den+a.num*b.den).toNat
  dyadicLogShift n d

def RankData.dyadicLogChunk (p : RankData) (f : ℕ → RawRat) (w first len : ℕ) : ℕ :=
  let lo := RawRat.ofRat p.lo
  let hi := RawRat.ofRat p.hi
  let a := RawRat.clip lo hi (f first)
  let k := RawRat.shortLog lo a
  if (f (first+len-1)).compareLe lo then 0
  else if hi.compareLe (f first) then DickmanNat.rep w len * min rankScale k
  else packTree w (fun j => min rankScale (k+RawRat.shortLog a (RawRat.clip lo hi (f j)))) first len

def RankData.dyadicLogAux (p : RankData) (f : ℕ → RawRat) (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, start, len => p.dyadicLogChunk f w start len
  | d+1, start, len =>
    if len ≤ 16 ∨ (f (start+len-1)).compareLe (RawRat.ofRat p.lo) ∨
                    (RawRat.ofRat p.hi).compareLe (f start) then p.dyadicLogChunk f w start len else
    let mid := len/2
    append w mid (p.dyadicLogAux f w d start mid)
      (p.dyadicLogAux f w d (start+mid) (len-mid))

def RankData.dyadicLog (p : RankData) (f : ℕ → RawRat) (w first len : ℕ) : ℕ :=
  p.dyadicLogAux f w 13 first len

theorem RawRat.shortLog_sound {a b : RawRat} (haD : 0 < a.den) (hbD : 0 < b.den)
    (ha : 0 < a.value) (hab : a.value ≤ b.value) (hb : b.value ≤ 2*a.value) :
    Real.log ((b.value:ℝ)/(a.value:ℝ)) ≤ (a.shortLog b:ℝ)/rankScale := by
  obtain ⟨hd,hn,he⟩ := RawRat.logRatio_numeric haD hbD ha hab hb
  rw [← he]
  exact dyadicLogShift_sound hd hn

private theorem clip_positiveDen {a b x : RawRat} (ha : 0 < a.den) (hb : 0 < b.den) (hx : 0 < x.den) :
    0 < (RawRat.clip a b x).den := by
  unfold RawRat.clip
  split_ifs <;> assumption

theorem RankData.dyadicDigit_sound {p : RankData} {B : RankBand} (h : p.Ready B)
    (f : ℕ → RawRat) (hD : ∀ j, 0 < (f j).den) (hf : Monotone (fun j => (f j).value))
    {first j : ℕ} (hj : first ≤ j) :
    let lo := RawRat.ofRat p.lo
    let hi := RawRat.ofRat p.hi
    let a := RawRat.clip lo hi (f first)
    let b := RawRat.clip lo hi (f j)
    feasibleLog B.lo B.hi ((f j).value:ℝ) ≤
      ((min rankScale (lo.shortLog a + a.shortLog b):ℕ):ℝ)/rankScale := by
  let lo := RawRat.ofRat p.lo
  let hi := RawRat.ofRat p.hi
  let a := RawRat.clip lo hi (f first)
  let b := RawRat.clip lo hi (f j)
  have hlo : lo.value = p.lo := RawRat.ofRat_value _
  have hhi : hi.value = p.hi := RawRat.ofRat_value _
  have hlD : 0 < lo.den := p.lo.den_pos
  have hhD : 0 < hi.den := p.hi.den_pos
  have ht : lo.value ≤ hi.value := by rw [hlo,hhi]; exact h.ordered
  have ha : a.value = p.clamp (f first).value := by
    rw [RawRat.clip_value hlD hhD (hD _) ht,hlo,hhi,RankData.clamp]
  have hb : b.value = p.clamp (f j).value := by
    rw [RawRat.clip_value hlD hhD (hD _) ht,hlo,hhi,RankData.clamp]
  have hal : lo.value ≤ a.value := by rw [hlo,ha]; exact le_max_left ..
  have hbl : b.value ≤ 2*lo.value := by
    rw [hlo,hb,RankData.clamp]
    exact max_le_iff.mpr ⟨by linarith only [h.pos],(min_le_left _ _).trans h.ratio⟩
  have hab : a.value ≤ b.value := by
    rw [ha,hb]
    exact max_le_max_left _ (min_le_min_left _ (hf hj))
  have hlo₀ : 0 < lo.value := by rw [hlo]; exact h.pos
  have ha₀ : 0 < a.value := hlo₀.trans_le hal
  have h₁ := RawRat.shortLog_sound hlD (clip_positiveDen hlD hhD (hD _)) hlo₀ hal (hab.trans hbl)
  have h₂ := RawRat.shortLog_sound (clip_positiveDen hlD hhD (hD _)) (clip_positiveDen hlD hhD (hD _))
    ha₀ hab (hbl.trans (mul_le_mul_of_nonneg_left hal (by norm_num)))
  have hS : 0 < (rankScale:ℝ) := Nat.cast_pos.mpr (by decide)
  have ha' : 0 < (a.value:ℝ) := Rat.cast_pos.mpr ha₀
  have hl' : 0 < (lo.value:ℝ) := Rat.cast_pos.mpr hlo₀
  have hb' : 0 < (b.value:ℝ) := Rat.cast_pos.mpr (ha₀.trans_le hab)
  have he : feasibleLog B.lo B.hi ((f j).value:ℝ) = Real.log ((b.value:ℝ)/(lo.value:ℝ)) := by
    rw [hlo,hb]
    simp [feasibleLog,RankData.clamp,← h.hlo,← h.hhi,Rat.cast_max,Rat.cast_min]
  have hsum : Real.log ((a.value:ℝ)/(lo.value:ℝ)) + Real.log ((b.value:ℝ)/(a.value:ℝ)) =
      Real.log ((b.value:ℝ)/(lo.value:ℝ)) := by
    rw [← Real.log_mul (div_ne_zero ha'.ne' hl'.ne') (div_ne_zero hb'.ne' ha'.ne')]
    congr 1
    field_simp [ha'.ne',hl'.ne']
  change _ ≤ (↑(min rankScale (lo.shortLog a+a.shortLog b)):ℝ)/rankScale
  rw [he,Nat.cast_min,← min_div_div_right hS.le]
  apply le_min
  · rw [div_self hS.ne']
    have hb'' : (b.value:ℝ) ≤ 2*lo.value := by exact_mod_cast hbl
    have hlog := Real.log_le_log (div_pos hb' hl') ((div_le_iff₀ hl').mpr hb'')
    have ht' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [hlog,ht']
  · rw [Nat.cast_add,add_div,← hsum]
    exact add_le_add h₁ h₂

private theorem chunkFits {p : RankData} {f : ℕ → RawRat} {w first len : ℕ} (hw : 96 < w) :
    p.dyadicLogChunk f w first len < (2^w)^len := by
  have hcap : rankScale < (2:ℕ)^w := (show rankScale<2^97 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) hw)
  dsimp only [RankData.dyadicLogChunk]
  split_ifs
  · positivity
  · rw [DickmanNat.rep_eq_pack (by omega),DickmanNat.pack_eq_packedNat]
    exact pack_lt _ (fun _ _ => (min_le_left ..).trans_lt hcap)
  · rw [packTree_eq]
    exact pack_lt _ (fun _ _ => (min_le_left ..).trans_lt hcap)

theorem logAuxFits {p : RankData} {f : ℕ → RawRat} {w : ℕ} (hw : 96 < w)
    (depth first len : ℕ) : p.dyadicLogAux f w depth first len < (2^w)^len := by
  induction depth generalizing first len with
  | zero => exact chunkFits hw
  | succ depth ih =>
    rw [RankData.dyadicLogAux]
    split_ifs
    · exact chunkFits hw
    · dsimp only [append]
      rw [Nat.shiftLeft_eq,pow_mul]
      have h := ih first (len/2)
      have hz := ih (first+len/2) (len-len/2)
      have hx : ((2:ℕ)^w)^len = ((2:ℕ)^w)^(len/2)*((2:ℕ)^w)^(len-len/2) := by
        rw [← pow_add,Nat.add_sub_of_le (by omega : len/2≤len)]
      rw [hx]
      exact (Nat.add_lt_add_right h _).trans_le (by
        rw [add_comm,← Nat.succ_mul,mul_comm]
        exact Nat.mul_le_mul_left _ hz)

private theorem appendDigit {w left right a b i : ℕ} (ha : a < (2^w)^left)
    (hb : b < (2^w)^right) (hi : i < left+right) :
    get w (append w left a b) i = if i<left then get w a i else get w b (i-left) := by
  have h₁ : pack (2^w) left (get w a) = a := by rw [pack_get,Nat.mod_eq_of_lt ha]
  have h₂ : pack (2^w) right (get w b) = b := by rw [pack_get,Nat.mod_eq_of_lt hb]
  have hp : pack (2^w) (left+right) (fun i => if i<left then get w a i else get w b (i-left)) =
      append w left a b := by
    rw [pack_append]
    simp only [append,Nat.shiftLeft_eq,pow_mul]
    have hf : pack (2^w) left (fun i => if i<left then get w a i else get w b (i-left)) =
        pack (2^w) left (get w a) := by
      unfold pack
      exact sum_congr rfl fun i h => by simp [mem_range.mp h]
    have hh : pack (2^w) right
        (fun i => if left+i<left then get w a (left+i) else get w b (left+i-left)) =
          pack (2^w) right (get w b) := by
      unfold pack
      exact sum_congr rfl fun i _ => by simp
    rw [hf,h₁,hh,h₂,mul_comm b]
  rw [← hp,get_pack hi]
  intro j _
  split <;> exact get_lt ..

private theorem shortLog_self (a : RawRat) : a.shortLog a = 0 := by
  simp [RawRat.shortLog,dyadicLogShift,logStep,logShort,logUp,logUpWith]

theorem RankData.dyadicLog_zero {p : RankData} {f : ℕ → RawRat}
    (hD : ∀ j, 0 < (f j).den) (hf : Monotone (fun j => (f j).value))
    {w : ℕ} (hw : 96 < w) (depth : ℕ) {first len i : ℕ} (hi : i < len)
    (hz : (f (first+i)).value ≤ p.lo) :
    get w (p.dyadicLogAux f w depth first len) i = 0 := by
  have hcap : rankScale < (2:ℕ)^w := (show rankScale<2^97 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) hw)
  have hc {start num j : ℕ} (hj : j < num) (h : (f (start+j)).value ≤ p.lo) :
      get w (p.dyadicLogChunk f w start num) j = 0 := by
    let lo := RawRat.ofRat p.lo
    let hi := RawRat.ofRat p.hi
    have hstart : (f start).value ≤ p.lo := (hf (Nat.le_add_right _ _)).trans h
    have qa : (f start).compareLe lo :=
      (RawRat.compareLe_iff (hD _) p.lo.den_pos).mpr (by simpa [lo,RawRat.ofRat_value] using hstart)
    have qb : (f (start+j)).compareLe lo :=
      (RawRat.compareLe_iff (hD _) p.lo.den_pos).mpr (by simpa [lo,RawRat.ofRat_value] using h)
    unfold RankData.dyadicLogChunk
    change get w (if (f (start+num-1)).compareLe lo then 0 else
      if hi.compareLe (f start) then DickmanNat.rep w num * min rankScale
        (lo.shortLog (RawRat.clip lo hi (f start))) else
      packTree w (fun j => min rankScale (lo.shortLog (RawRat.clip lo hi (f start)) +
        (RawRat.clip lo hi (f start)).shortLog (RawRat.clip lo hi (f j)))) start num) j = 0
    rw [show RawRat.clip lo hi (f start) = lo by exact ite_eq_left qa,shortLog_self]
    split_ifs
    · simp [PackedNat.get]
    · simp [PackedNat.get]
    · rw [packTree_eq,get_pack hj]
      · rw [show RawRat.clip lo hi (f (start+j)) = lo by exact ite_eq_left qb,shortLog_self]
        simp
      · exact fun _ _ => (min_le_left ..).trans_lt hcap
  induction depth generalizing first len i with
  | zero => exact hc hi hz
  | succ depth ih =>
    dsimp only [RankData.dyadicLogAux]
    split_ifs
    · exact hc hi hz
    let m := len/2
    let a := p.dyadicLogAux f w depth first m
    let b := p.dyadicLogAux f w depth (first+m) (len-m)
    change get w (append w m a b) i = 0
    have hi' : i < m + (len-m) := by rwa [Nat.add_sub_of_le (by dsimp [m];omega)]
    rw [appendDigit (logAuxFits hw depth first m) (logAuxFits hw depth (first+m) (len-m)) hi']
    split_ifs with H
    · exact ih H hz
    · apply ih (by omega : i-m<len-m)
      simpa only [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_not_gt H)] using hz

theorem RankData.dyadicLogAux_sound {p : RankData} {B : RankBand} (h : p.Ready B)
    (f : ℕ → RawRat) (hD : ∀ j, 0 < (f j).den) (hf : Monotone (fun j => (f j).value))
    {w : ℕ} (hw : 96 < w) (depth : ℕ) {first len i : ℕ} (hi : i < len) :
    let z := get w (p.dyadicLogAux f w depth first len) i
    feasibleLog B.lo B.hi ((f (first+i)).value:ℝ) ≤ (z:ℝ)/rankScale ∧ z ≤ rankScale := by
  have hchunk {lo n k : ℕ} (hk : k<n) :
      let z := get w (p.dyadicLogChunk f w lo n) k
      feasibleLog B.lo B.hi ((f (lo+k)).value:ℝ) ≤ (z:ℝ)/rankScale ∧ z ≤ rankScale := by
    have hcap : rankScale < (2:ℕ)^w := (show rankScale<2^97 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) hw)
    dsimp only
    rw [RankData.dyadicLogChunk]
    split_ifs with hc hd
    · rw [show PackedNat.get w 0 k=0 by simp [PackedNat.get],Nat.cast_zero,zero_div]
      have ha := (RawRat.compareLe_iff (hD _) p.lo.den_pos).mp hc
      have hb := (hf (show lo+k≤lo+n-1 by omega)).trans ha
      rw [RawRat.ofRat_value] at hb
      have hb' : ((f (lo+k)).value:ℝ) ≤ B.lo := by rw [← h.hlo]; exact_mod_cast hb
      rw [feasibleLog,min_eq_right (hb'.trans (by rw [← h.hhi,← h.hlo]; exact_mod_cast h.ordered)),
        max_eq_left hb',div_self B.hlo.ne',Real.log_one]
      exact ⟨le_rfl,Nat.zero_le _⟩
    · let pLo := RawRat.ofRat p.lo
      let pHi := RawRat.ofRat p.hi
      have hf₀ := (RawRat.compareLe_iff p.hi.den_pos (hD _)).mp hd
      have hf₁ := hf₀.trans (hf (Nat.le_add_right lo k))
      have he₀ : RawRat.clip pLo pHi (f lo) = pHi := by
        unfold RawRat.clip
        split_ifs with hh
        · have hle := (RawRat.compareLe_iff (hD _) p.lo.den_pos).mp hh
          have he : p.lo=p.hi := le_antisymm h.ordered (by simpa [pLo,pHi,RawRat.ofRat_value] using hf₀.trans hle)
          dsimp only [pLo,pHi]
          rw [he]
        · rfl
      have he₁ : RawRat.clip pLo pHi (f (lo+k)) = pHi := by
        unfold RawRat.clip
        split_ifs with hh hh'
        · have hle := (RawRat.compareLe_iff (hD _) p.lo.den_pos).mp hh
          have he : p.lo=p.hi := le_antisymm h.ordered (by simpa [pLo,pHi,RawRat.ofRat_value] using hf₁.trans hle)
          dsimp only [pLo,pHi]
          rw [he]
        · rfl
        · exact (False.elim (hh' ((RawRat.compareLe_iff p.hi.den_pos (hD _)).mpr hf₁)))
      have hz : RawRat.shortLog pHi pHi=0 := by
        simp [RawRat.shortLog,dyadicLogShift,logStep,logShort,logUp,logUpWith]
      have ht := RankData.dyadicDigit_sound h f hD hf (Nat.le_add_right lo k)
      change _ ≤ (↑(min rankScale (pLo.shortLog (RawRat.clip pLo pHi (f lo))+
        (RawRat.clip pLo pHi (f lo)).shortLog (RawRat.clip pLo pHi (f (lo+k))))):ℝ)/rankScale at ht
      rw [he₀,he₁,hz,add_zero] at ht
      rw [DickmanNat.rep_eq_pack (by omega),DickmanNat.pack_eq_packedNat,get_pack hk]
      · exact ⟨by simpa only [pLo,pHi,he₀] using ht,min_le_left ..⟩
      · exact fun _ _ => (min_le_left ..).trans_lt hcap
    · rw [packTree_eq,get_pack hk]
      · exact ⟨RankData.dyadicDigit_sound h f hD hf (Nat.le_add_right ..),min_le_left ..⟩
      · exact fun _ _ => (min_le_left ..).trans_lt hcap
  induction depth generalizing first len i with
  | zero => exact hchunk hi
  | succ depth ih =>
    dsimp only [RankData.dyadicLogAux]
    split_ifs
    · exact hchunk hi
    let m := len/2
    let a := p.dyadicLogAux f w depth first m
    let b := p.dyadicLogAux f w depth (first+m) (len-m)
    change _ ≤ (get w (append w m a b) i:ℝ)/rankScale ∧ get w (append w m a b) i ≤ rankScale
    have hi' : i < m + (len-m) := by rwa [Nat.add_sub_of_le (by dsimp [m];omega)]
    rw [appendDigit (logAuxFits hw depth first m) (logAuxFits hw depth (first+m) (len-m)) hi']
    split_ifs with H
    · exact ih H
    · have hi' : i-m < len-m := by omega
      have ht := ih (first := first+m) hi'
      simpa only [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_not_gt H)] using ht

end Physical186.SourceCertificate
end


section
open Finset
namespace Physical186.SourceCertificate
open PackedNat

private theorem lowField_eq_mod (w n x : ℕ) : lowField w n x = x % 2^(w*n) := by
  rw [lowField,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]

def RankData.dyadicLogPart (p : RankData) (f : ℕ → RawRat) (w : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, start, len, take => lowField w take (p.dyadicLogChunk f w start len)
  | d+1, start, len, take =>
    if take=0 then 0 else
    if len ≤ 16 ∨ (f (start+len-1)).compareLe (RawRat.ofRat p.lo) ∨
        (RawRat.ofRat p.hi).compareLe (f start) then lowField w take (p.dyadicLogChunk f w start len) else
    let mid := len/2
    if take ≤ mid then p.dyadicLogPart f w d start mid take
    else append w mid (p.dyadicLogAux f w d start mid)
      (p.dyadicLogPart f w d (start+mid) (len-mid) (take-mid))

private theorem lowField_append_left {w a b mid take : ℕ} (hle : take ≤ mid) :
    lowField w take (append w mid a b) = lowField w take a := by
  simp only [append,lowField_eq_mod,Nat.shiftLeft_eq]
  have hdiv : 2^(w*take) ∣ (2:ℕ)^(w*mid) := pow_dvd_pow _ (Nat.mul_le_mul_left _ hle)
  rcases hdiv with ⟨k,hk⟩
  rw [hk,show b * (2^(w*take) * k) = (b*k)*2^(w*take) by ring,Nat.add_mul_mod_self_right]

private theorem lowField_append_right {w a b mid take : ℕ} (hle : mid ≤ take)
    (ha : a < (2^w)^mid) :
    lowField w take (append w mid a b) = append w mid a (lowField w (take-mid) b) := by
  have ht : a < (2:ℕ)^(w*mid) := by rwa [pow_mul]
  simp only [append,lowField_eq_mod,Nat.shiftLeft_eq]
  set W := (2:ℕ)^(w*mid)
  set V := (2:ℕ)^(w*(take-mid))
  have he : 2^(w*take) = W*V := by
    rw [← pow_add,← mul_add,Nat.add_sub_of_le hle]
  rw [he]
  have hsub : a+(b % V)*W < W*V := by
    have hv : b % V < V := Nat.mod_lt _ (Nat.two_pow_pos _)
    calc
      _ < W+(b % V)*W := Nat.add_lt_add_right ht _
      _ = (b % V+1)*W := by ring
      _ ≤ W*V := by rw [mul_comm W V]; exact Nat.mul_le_mul_right _ hv
  have hh : a+(V*(b/V)+b % V)*W = (a+(b % V)*W)+(W*V)*(b/V) := by ring
  conv_lhs => rw [← Nat.div_add_mod b V]
  rw [hh,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hsub]

theorem RankData.dyadicLogPart_eq {p : RankData} {f : ℕ → RawRat} {w : ℕ}
    (hw : 96<w) (d start len take : ℕ) :
    p.dyadicLogPart f w d start len take = lowField w take (p.dyadicLogAux f w d start len) := by
  induction d generalizing start len take with
  | zero => rfl
  | succ d ih =>
    rw [RankData.dyadicLogPart,RankData.dyadicLogAux]
    by_cases ht : take=0
    · simp [ht,lowField_eq_mod,Nat.mod_one]
    · simp only [ite_eq_right ht]
      split_ifs with h h'
      · rfl
      · rw [ih,lowField_append_left h']
      · rw [ih,lowField_append_right (by omega) (logAuxFits hw d start (len/2))]

def RankData.globalLogWindow (p : RankData) (f : ℕ → RawRat) (w first len : ℕ) : ℕ :=
  p.dyadicLogPart f w 13 0 N (first+len) >>> (w*first)

theorem RankData.globalLogWindow_get (p : RankData) (f : ℕ → RawRat) {w first len i : ℕ}
    (hw : 96 < w) (hi : i < len) :
    get w (p.globalLogWindow f w first len) i =
      get w (p.dyadicLog f w 0 N) (first+i) := by
  have h (x : ℕ) : get w (x >>> (w*first)) i = get w x (first+i) := by
    simp only [PackedNat.get,Nat.shiftRight_add,Nat.mul_add]
  rw [RankData.globalLogWindow,h,p.dyadicLogPart_eq hw,get_lowField _ _ (by omega)]
  rfl

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset

namespace Physical186.SourceCertificate
open PackedNat
open Physical186.DickmanNat (endpointGrid point_initial endpointGrid_get)

theorem get_shiftRight (w x l j : ℕ) : PackedNat.get w (x >>> (w*l)) j = PackedNat.get w x (l+j) := by
  simp only [PackedNat.get,Nat.shiftRight_add,Nat.mul_add]

theorem zipFields_eq {w W d n i x y : ℕ} (h0 : 0 < n) (hd : n ≤ 2^d) (f : ℕ → ℕ → ℕ → ℕ) :
    zipFields w W f d n i x y = pack (2^W) n (fun j => f (i+j) (PackedNat.get w x j) (PackedNat.get w y j)) := by
  induction d generalizing n i x y with
  | zero =>
    rw [pow_zero] at hd
    simp [show n=1 by omega,zipFields,pack]
  | succ d ih =>
    rw [zipFields]
    split
    · subst n; simp [pack]
    rw [pow_succ] at hd
    dsimp only
    rw [ih (by omega : 0 < n/2) (by omega),ih (by omega : 0 < n-n/2) (by omega)]
    have hl : pack (2^W) (n/2) (fun j => f (i+j) (PackedNat.get w (lowField w (n/2) x) j)
        (PackedNat.get w (lowField w (n/2) y) j)) =
        pack (2^W) (n/2) (fun j => f (i+j) (PackedNat.get w x j) (PackedNat.get w y j)) := by
      unfold pack
      exact sum_congr rfl fun _ hj => by
        dsimp only
        rw [get_lowField _ _ (mem_range.mp hj),get_lowField _ _ (mem_range.mp hj)]
    rw [hl]
    simp only [get_shiftRight,Nat.add_assoc]
    rw [append_pack W (n/2) (n-n/2) (fun j => f (i+j) (PackedNat.get w x j) (PackedNat.get w y j)),
      Nat.add_sub_of_le (by omega : n/2 ≤ n)]

theorem rankResidue_get {w length c raw j : ℕ} (hw : 96 < w)
    (h0 : PackedNat.get w raw 0 = rankScale) (hc : c ≤ length) (hj : j < length) :
    PackedNat.get w (rankResidue w length c raw) j = PackedNat.get w raw (j-c) := by
  have hs : rankScale < (2:ℕ)^w :=
    (show rankScale<2^97 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hc' : DickmanNat.rep w c * rankScale = pack (2^w) c (fun _ => rankScale) := by
    rw [DickmanNat.rep_eq_pack (by omega),DickmanNat.pack_eq_packedNat]
  unfold rankResidue
  rw [hc',lowField_pack]
  have he : append w c (pack (2^w) c (fun _ => rankScale)) (pack (2^w) (length-c) (PackedNat.get w raw)) =
      pack (2^w) length (fun i => if i < c then rankScale else PackedNat.get w raw (i-c)) := by
    have hN : c+(length-c) = length := Nat.add_sub_of_le hc
    conv_rhs => rw [← hN,pack_append]
    simp only [append,Nat.shiftLeft_eq,pow_mul]
    congr 1
    · unfold pack
      exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
    · rw [mul_comm (((2:ℕ)^w)^c)]
      congr 1
      unfold pack
      exact sum_congr rfl fun i _ => by simp
  rw [he,get_pack hj]
  · by_cases hh : j<c
    · rw [ite_eq_left hh,show j-c=0 by omega,h0]
    · rw [ite_eq_right hh]
  · intro i _
    split <;> [exact hs; exact get_lt ..]

theorem rankResidual_get {c M j length : ℕ} (upper : Bool)
    (hM : 0 < M) (hM' : M ≤ 68225)
    (hc : c ≤ length) (hj : j < length) :
    PackedNat.get 97 (rankResidual length c (rankGridEnd upper M)) j =
      PackedNat.get 97 (rankGridEnd upper M) (j-c) := by
  let W : ℕ := 2^97
  let src := rankGridEnd upper M
  have hs : rankScale < (2:ℕ)^97 := by decide +kernel
  have hcap : (DickmanNat.constant 97 c (rankScale,rankScale)).1 = pack W c (fun _ => rankScale) := by
    rw [DickmanNat.constant_eq_packP (by decide),DickmanNat.packP,DickmanNat.pack_eq_packedNat]
  unfold rankResidual
  rw [hcap,lowField_pack]
  have he : append 97 c (pack W c (fun _ => rankScale)) (pack W (length-c) (PackedNat.get 97 src)) =
      pack W length (fun i => if i < c then rankScale else PackedNat.get 97 src (i-c)) := by
    have hN : c+(length-c) = length := Nat.add_sub_of_le hc
    conv_rhs => rw [← hN,pack_append]
    simp only [append,Nat.shiftLeft_eq,pow_mul]
    congr 1
    · unfold pack
      exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
    · rw [mul_comm (((2:ℕ)^97)^c)]
      congr 1
      unfold pack
      exact sum_congr rfl fun i hi => by simp
  rw [he]
  have hfit (i : ℕ) (_ : i<length) : (if i<c then rankScale else PackedNat.get 97 src (i-c)) < W := by
    split <;> [exact hs; exact get_lt ..]
  rw [get_pack hj _ hfit]
  by_cases hi : j<c
  · rw [ite_eq_left hi,show j-c=0 by omega]
    have h := endpointGrid_get (M := M) (S := rankScale) (w := 97) (J := N+1) (j := 0)
      hM hM' hs (by decide) (by decide)
    cases upper
    · exact (congrArg Prod.fst (h.trans (point_initial (Nat.zero_le _)))).symm
    · exact (congrArg Prod.snd (h.trans (point_initial (Nat.zero_le _)))).symm
  · rw [ite_eq_right hi]


private theorem rank_ownerWith (p : RankData) (v : RankFields) (o s : ℕ → ℕ)
    (getOwner : ∀ i < N, PackedNat.get 97 (rankResidual N p.bUp v.owner) i =
      PackedNat.get 97 v.owner (i-p.bUp)) :
    p.ownerWith v o = packTree rankLanes (p.rawAt v o s 1) 0 N := by
  rw [RankData.ownerWith,mapFields_eq (by decide : 0<N) (by decide : N≤2^17),packTree_eq]
  unfold pack
  apply sum_congr rfl
  intro i hi
  dsimp only
  simp only [getOwner i (mem_range.mp hi), Nat.zero_add, RankData.rawAt]

private theorem rank_sameWith (p : RankData) (v : RankFields) (o s : ℕ → ℕ)
    (getUpper : ∀ i<N, PackedNat.get 97 (rankResidual N p.bUp v.ordinary) i =
      PackedNat.get 97 v.ordinary (i-p.bUp))
    (getLower : ∀ i<N+1, PackedNat.get 97 (rankResidual (N+1) p.aDown v.lower) i =
      PackedNat.get 97 v.lower (i-p.aDown)) :
    p.sameWith v s = packTree rankLanes (p.rawAt v o s 3) 0 N := by
  rw [RankData.sameWith,zipFields_eq (by decide : 0<N) (by decide : N≤2^17),packTree_eq]
  unfold pack
  apply sum_congr rfl
  intro i hi
  dsimp only
  have hs := get_shiftRight 97 (rankResidual (N+1) p.aDown v.lower) 1 i
  simp only [Nat.mul_one,Nat.add_comm 1 i] at hs
  simp only [hs,getUpper i (mem_range.mp hi),getLower (i+1) (Nat.succ_lt_succ (mem_range.mp hi)),
    Nat.zero_add,RankData.rawAt]

theorem rank_fastOwner_eq {p : RankData} {B : RankBand} (h : p.Ready B) (hc : p.bUp ≤ N) :
    p.fastOwner = rankPackedReference p 1 :=
  rank_ownerWith p p.fields p.ownerLog p.sameLog fun _ hi =>
    rankResidual_get true h.rHiSmall.1 h.rHiSmall.2 hc hi

theorem rank_fastSame_eq {p : RankData} {B : RankBand} (h : p.Ready B)
    (hb : p.bUp ≤ N) (ha : p.aDown ≤ N+1) :
    p.fastSame = rankPackedReference p 3 :=
  rank_sameWith p p.fields p.ownerLog p.sameLog
    (fun _ hi => rankResidual_get true h.bSmall.1 h.bSmall.2 hb hi)
    (fun _ hi => rankResidual_get false h.rLoSmall.1 h.rLoSmall.2 ha hi)

private theorem rank_floor_ordinary (a : ℕ) :
    mapFields 97 rankLanes (fun _ x => rankScale*x) 17 N 0 a =
      packTree rankLanes (fun j => rankScale*PackedNat.get 97 a j) 0 N := by
  rw [mapFields_eq (by decide : 0<N) (by decide : N≤2^17),packTree_eq]
  simp

def otherRankRaw (p : RankData) (j a b : ℕ) : ℕ :=
  if ((j+1:ℕ)*trialMesh:ℚ) ≤ (p.top-p.hi)/p.order then 0 else rankScale*(a-b)

private theorem rank_floor_other (p : RankData) (a b : ℕ) :
    zipFields 97 rankLanes (otherRankRaw p) 17 N 0 a (b >>> 97) =
      packTree rankLanes (fun j => otherRankRaw p j (PackedNat.get 97 a j) (PackedNat.get 97 b (j+1))) 0 N := by
  rw [zipFields_eq (by decide : 0<N) (by decide : N≤2^17),packTree_eq]
  unfold pack
  exact sum_congr rfl fun j _ => by
    dsimp only
    have h := get_shiftRight 97 b 1 j
    simp only [Nat.mul_one,Nat.add_comm 1 j] at h
    rw [h]
    simp

set_option maxRecDepth 8192 in
theorem rankFloorRow_eq_plain (p : RankData) (channel : ℕ) (h1 : channel ≠ 1) (h3 : channel ≠ 3) :
    p.floorRow channel = rankPackedReference p channel := by
  unfold RankData.floorRow
  rw [ite_eq_right h1]
  by_cases h0 : channel = 0
  · subst channel
    rw [ite_eq_left rfl,rank_floor_ordinary]
    rfl
  · rw [ite_eq_right h0]
    by_cases h2 : channel = 2
    · subst channel
      rw [ite_eq_left rfl]
      exact rank_floor_other p p.fields.ordinary p.fields.lower
    · rw [ite_eq_right h2,ite_eq_right h3]

set_option maxRecDepth 8192 in
theorem rankFloorRow_eq {p : RankData} {B : RankBand} (h : p.Ready B)
    (hb : p.bUp ≤ N) (ha : p.aDown ≤ N+1) (channel : ℕ) :
    p.floorRow channel = rankPackedReference p channel := by
  by_cases h1 : channel = 1
  · subst channel
    simpa only [RankData.floorRow,ite_true] using rank_fastOwner_eq h hb
  by_cases h3 : channel = 3
  · subst channel
    simpa only [RankData.floorRow, show ¬ (3:ℕ) = 1 by decide, show ¬ (3:ℕ) = 0 by decide,
      show ¬ (3:ℕ) = 2 by decide, ite_false,ite_true] using rank_fastSame_eq h hb ha
  · exact rankFloorRow_eq_plain p channel h1 h3

end Physical186.SourceCertificate
end


section
open Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat ConvolutionError ProfileInt

private theorem angularStep_ideal (s e n : ℕ) (x : ℕ → ℕ) :
    angularStep n (idealSeries s e 0 n x) = idealSeries s (e+1) 0 n x := by
  unfold angularStep idealSeries
  apply sum_congr rfl
  intro i _
  have hi := congrFun (truncate_poly n (fun j : Fin n => idealEntry s e (0+j.val) (x (0+j.val)))) i
  dsimp only [truncate] at hi
  rw [hi]
  simp only [zero_add,idealEntry,pow_succ]
  ring

theorem powers_sound {s n : ℕ} {x : ℕ → ℕ} {a : Row}
    (ha : Sound lanes precision n (idealSeries s 0 0 n x) a) (hn : n ≤ N)
    (e k : ℕ) (hek : e ≤ k) (hm : 2^k*a.massBound*(2*scale) < 2^lanes) :
    Sound lanes precision n (idealSeries s e 0 n x) ((powers n k a).getD e zero) := by
  suffices h : ∀ (e₀ : ℕ) (u : Row), Sound lanes precision n (idealSeries s e₀ 0 n x) u →
      2^k*u.massBound*(2*scale)<2^lanes →
      Sound lanes precision n (idealSeries s (e₀+e) 0 n x) ((powers n k u).getD e zero) by
    simpa only [zero_add] using h 0 a ha hm
  clear hm ha a
  induction k generalizing e with
  | zero =>
    have he : e=0 := by omega
    subst e
    intro e₀ u hu _
    simpa [powers,List.getD] using hu
  | succ k ih =>
    cases e with
    | zero =>
      intro e₀ u hu _
      simpa [powers,List.getD] using hu
    | succ e =>
      intro e₀ u hu hM
      have hroom : u.massBound*(2*scale) < 2^lanes := by
        apply lt_of_le_of_lt ?_ hM
        apply Nat.mul_le_mul_right
        simpa using Nat.mul_le_mul_right u.massBound (Nat.one_le_iff_ne_zero.mpr (Nat.two_pow_pos _).ne')
      have hh := hu.liftAngular hn hroom
      rw [angularStep_ideal] at hh
      have hk' : 2^k*(liftAngular n u).massBound*(2*scale) < 2^lanes := by
        simpa only [liftAngular,pow_succ,mul_assoc] using hM
      simpa only [powers,List.getD_cons_succ,show e₀+1+e=e₀+(e+1) by omega] using
        ih e (Nat.le_of_succ_le_succ hek) (e₀+1) (liftAngular n u) hh hk'

theorem restrict_sound {s e n first len : ℕ} {x : ℕ → ℕ} {a : Row}
    (ha : Sound lanes precision n (idealSeries s e 0 n x) a) (h : first+len ≤ n) :
    Realizes lanes precision (restrict first len a) (idealSeries s e first len x) := by
  have hd (i : ℕ) (hi : i<len) : get lanes (restrict first len a).row.packed i = get lanes a.packed (first+i) := by
    unfold restrict
    dsimp only
    rw [get_lowField _ _ hi]
    simp only [PackedNat.get,Nat.shiftRight_add,Nat.mul_add]
  have hP (i : Fin len) : truncate len (idealSeries s e first len x) i =
      truncate n (idealSeries s e 0 n x) ⟨first+i.val,by omega⟩ := by
    rw [idealSeries,idealSeries,truncate_poly,truncate_poly,zero_add]
  refine ⟨?_,?_,?_,?_⟩
  · change lowField lanes len (a.packed >>> (lanes*first)) < _
    rw [lowField_pack]
    exact pack_lt _ (fun _ _ => get_lt ..)
  · intro i
    let j : Fin len := ⟨i.val,i.isLt⟩
    have hj := hP j
    change (get lanes (restrict first len a).row.packed j.val:ℝ)/2^precision ≤
      (idealSeries s e first len x).coeff j.val
    rw [hd j.val j.isLt]
    dsimp only [truncate] at hj
    rw [hj]
    exact ha.below ⟨first+j.val,by have := j.isLt; omega⟩
  · change (∑ i ∈ range len, get lanes (restrict first len a).row.packed i) ≤ a.massBound
    rw [sum_congr rfl (fun i hi => hd i (mem_range.mp hi))]
    refine le_trans ?_ ha.mass_le
    have he := sum_range_add (fun i => get lanes a.packed i) first len
    calc
      _ ≤ _ + _ := Nat.le_add_left ..
      _ = _ := he.symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)
  · change ConvolutionError.mass (truncate len (idealSeries s e first len x) -
      estimate lanes precision len (restrict first len a).row) ≤ (a.loss:ℝ)/2^precision
    refine le_trans ?_ ha.loss_le
    let f (i : ℕ) := (idealSeries s e 0 n x).coeff i - (get lanes a.packed i:ℝ)/2^precision
    have hleft : ConvolutionError.mass (truncate len (idealSeries s e first len x) -
        estimate lanes precision len (restrict first len a).row) = ∑ i ∈ range len, f (first+i) := by
      rw [ConvolutionError.mass,← Fin.sum_univ_eq_sum_range (fun i => f (first+i)) len]
      exact sum_congr rfl (fun i _ => by
        rw [Pi.sub_apply,hP]
        simp only [f,truncate,estimate,scaled,hd i.val i.isLt])
    rw [hleft]
    change _ ≤ ∑ i : Fin n, f i.val
    rw [Fin.sum_univ_eq_sum_range]
    have hp (i : ℕ) (hi : i<n) : 0 ≤ f i := sub_nonneg.mpr (ha.below ⟨i,hi⟩)
    calc
      _ ≤ (∑ i ∈ range first, f i) + ∑ i ∈ range len, f (first+i) :=
        le_add_of_nonneg_left (sum_nonneg fun i hi => hp i ((mem_range.mp hi).trans_le (by omega)))
      _ = ∑ i ∈ range (first+len), f i := (sum_range_add ..).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i hi _ => hp i (mem_range.mp hi))

end Physical186.SourceCertificate
end


section
open PrimeGap186 Finset Polynomial
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat ProfileInt ConvolutionError

def gScale : ℕ := 295147905179352825856

def fastEntry (s x q : ℕ) : ℕ :=
  scale*ProfileInt.S*x*q^2 / (s*zBase*gScale^2)


def rankEntry (x q : ℕ) : ℕ := ((x*q^2) <<< 104) / zBase

theorem rankEntry_eq (x q : ℕ) : rankEntry x q = fastEntry RankData.rawScale x q := by
  rw [rankEntry,fastEntry,Nat.shiftLeft_eq]
  have he : RankData.rawScale*zBase*gScale^2 = zBase*2^328 := by
    rw [show RankData.rawScale = 2^192 by decide,show gScale = 2^68 by decide]
    rw [mul_comm (2^192) zBase,mul_assoc,← pow_mul,← pow_add]
  rw [he,show scale*ProfileInt.S*x*q^2 = (x*q^2*2^104)*2^328 by
    rw [show scale*ProfileInt.S = 2^104*2^328 by decide]
    ring]
  exact (Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)).symm

noncomputable def gUpper (j : ℕ) : ℝ := ((FiberTable.G j:ℝ)+1)/gScale

theorem gUpper_nonneg (j : ℕ) : 0 ≤ gUpper j := by unfold gUpper; positivity

theorem gUpper_sound (j : ℕ) : g j ≤ gUpper j := by
  unfold gUpper
  rw [show (gScale:ℝ) = 2^68 by norm_num [gScale]]
  exact (FiberTable.G_bounds j).2

noncomputable def fastIdeal (s first len : ℕ) (x : ℕ → ℕ) : ℝ[X] :=
  ∑ i : Fin len, C ((x (first+i.val):ℝ)/s * gUpper (first+i.val)^2/zLower) * X^i.val

def fastProfileFrom (w s first len raw profile : ℕ) : ℕ :=
  zipFields w lanes (fun _ x y => fastEntry s x y) 17 len first
    (raw >>> (w*first)) (profile >>> (w*first))

def fastProfileBoundFrom (w s first len raw profile : ℕ) : Row :=
  let a := fastProfileFrom w s first len raw profile
  ⟨a,digitSum lanes a,len⟩

def fastProfileBound (w s first len raw : ℕ) : Row :=
  fastProfileBoundFrom w s first len raw (FiberTable.forwardGUp w)

theorem fastEntry_sound {s x q : ℕ} (hs : 0 < s) :
    let u := (fastEntry s x q:ℝ)/scale
    let v := (x:ℝ)/s*((q:ℝ)/gScale)^2/zLower
    u ≤ v ∧ v-u ≤ 1/scale := by
  have hden : 0 < s*zBase*gScale^2 := by
    exact Nat.mul_pos (Nat.mul_pos hs zBase_pos) (by decide)
  have h := div_loss (scale*ProfileInt.S*x*q^2) _ hden
  have hS : 0 < (scale:ℝ) := by unfold scale; positivity
  have hq : (x:ℝ)/s*((q:ℝ)/gScale)^2/zLower*scale =
      ((scale*ProfileInt.S*x*q^2:ℕ):ℝ)/(s*zBase*gScale^2:ℕ) := by
    rw [zLower,div_pow]
    push_cast
    field_simp [S_real_pos.ne',Nat.cast_ne_zero.mpr hs.ne',Nat.cast_ne_zero.mpr zBase_pos.ne',
      Nat.cast_ne_zero.mpr (by decide : gScale ≠ 0)]
  rw [← hq] at h
  constructor
  · exact (div_le_iff₀ hS).mpr h.1
  · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hS]
    simpa only [fastEntry,add_comm (1:ℝ)] using h.2

set_option maxRecDepth 4096 in
theorem fastProfileFrom_sound {w s first len raw profile : ℕ}
    (hp : ∀ j < N, get w profile j = FiberTable.G j+1) (hs : 0 < s) (hn : 0 < len) (hN : first+len ≤ N)
    (hM : (∑ i ∈ range len, fastEntry s (get w raw (first+i))
      (FiberTable.G (first+i)+1)) < 2^lanes-1) :
    Sound lanes precision len (fastIdeal s first len (get w raw)) (fastProfileBoundFrom w s first len raw profile) := by
  let f (i : ℕ) := fastEntry s (get w raw (first+i)) (FiberTable.G (first+i)+1)
  have hfit (i : ℕ) (hi : i < len) : f i < 2^lanes :=
    (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans_lt
      (hM.trans_le (Nat.sub_le _ _))
  have hlen : len ≤ 2^17 := (Nat.le_add_left ..).trans (hN.trans (by decide))
  have ha : fastProfileFrom w s first len raw profile = pack (2^lanes) len f := by
    unfold fastProfileFrom
    rw [zipFields_eq hn hlen]
    unfold pack
    apply sum_congr rfl
    intro j hj
    dsimp only [f]
    rw [get_shiftRight,get_shiftRight,hp _ (by have := mem_range.mp hj; omega)]
  have hf (i : Fin len) : truncate len (fastIdeal s first len (get w raw)) i =
      (get w raw (first+i.val):ℝ)/s*gUpper (first+i.val)^2/zLower := by
    rw [fastIdeal,truncate_poly]
  have hs' : (scale:ℝ) = 2^precision := by rw [scale,Nat.cast_pow,Nat.cast_ofNat]
  have hd (i : Fin len) : estimate lanes precision len (fastProfileBoundFrom w s first len raw profile) i =
      (f i.val:ℝ)/scale := by
    simp only [fastProfileBoundFrom,ha,estimate,scaled,get_pack i.isLt f hfit,hs']
  have hcol (i : Fin len) := fastEntry_sound (x := get w raw (first+i.val))
    (q := FiberTable.G (first+i.val)+1) hs
  simp only [Nat.cast_add,Nat.cast_one,← gUpper.eq_def] at hcol
  refine ⟨?_,?_,?_,?_⟩
  · change fastProfileFrom w s first len raw profile < _
    rw [ha]
    exact pack_lt _ hfit
  · intro i
    rw [hd i,hf]
    exact (hcol i).1
  · change ∑ i ∈ range len, get lanes (fastProfileFrom w s first len raw profile) i ≤ digitSum lanes (fastProfileFrom w s first len raw profile)
    rw [ha,digitSum_pack _ hM]
    exact (sum_congr rfl (fun i hi => get_pack (mem_range.mp hi) f hfit)).le
  · change ∑ i : Fin len, (truncate len (fastIdeal s first len (get w raw)) i -
      estimate lanes precision len (fastProfileBoundFrom w s first len raw profile) i) ≤ (len:ℝ)/2^precision
    rw [← hs']
    simp only [hf,hd]
    calc
      _ ≤ ∑ _i : Fin len, (1:ℝ)/scale := sum_le_sum (fun i _ => (hcol i).2)
      _ = _ := by simp [fastProfileBoundFrom,nsmul_eq_mul,div_eq_mul_inv]


theorem fastProfile_sound {w s first len raw : ℕ} (hw : 69 ≤ w)
    (hs : 0 < s) (hn : 0 < len) (hN : first+len ≤ N)
    (hM : (∑ i ∈ range len, fastEntry s (get w raw (first+i))
      (FiberTable.G (first+i)+1)) < 2^lanes-1) :
    Sound lanes precision len (fastIdeal s first len (get w raw)) (fastProfileBound w s first len raw) :=
  fastProfileFrom_sound (fun _ hi => FiberTable.forwardGUp_get hw hi) hs hn hN hM

end Physical186.SourceCertificate
end


section
namespace Physical186.SourceCertificate
open PackedNat

def directProfileBound (s first len raw : ℕ) : Row :=
  fastProfileBoundFrom lanes s first len raw FiberTable.directGUp

theorem directProfile_sound {s first len raw : ℕ}
    (hs : 0 < s) (hn : 0 < len) (hN : first+len ≤ N)
    (hM : (∑ i ∈ Finset.range len, fastEntry s (get lanes raw (first+i))
      (FiberTable.G (first+i)+1)) < 2^lanes-1) :
    Sound lanes precision len (fastIdeal s first len (get lanes raw)) (directProfileBound s first len raw) :=
  fastProfileFrom_sound (fun _ hi => FiberTable.directGUp_get hi) hs hn hN hM

end Physical186.SourceCertificate
end


section
open Finset
open scoped BigOperators

namespace Physical186.SourceCertificate
open PackedNat

def zipFour (w W : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, j, a,b,c,d => f j (get w a 0) (get w b 0) (get w c 0) (get w d 0)
  | k+1, n, j, a,b,c,d =>
    if n = 1 then f j (get w a 0) (get w b 0) (get w c 0) (get w d 0) else
    let m := n/2
    append W m
      (zipFour w W f k m j (lowField w m a) (lowField w m b) (lowField w m c) (lowField w m d))
      (zipFour w W f k (n-m) (j+m) (a >>> (w*m)) (b >>> (w*m)) (c >>> (w*m)) (d >>> (w*m)))

theorem zipFour_eq {w W k n j a b c d : ℕ} (hn : 0 < n) (hd : n ≤ 2^k)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    zipFour w W f k n j a b c d =
      pack (2^W) n (fun i => f (j+i) (get w a i) (get w b i) (get w c i) (get w d i)) := by
  induction k generalizing n j a b c d with
  | zero =>
    rw [pow_zero] at hd
    simp [show n=1 by omega,zipFour,pack]
  | succ k ih =>
    rw [zipFour]
    split
    · subst n
      simp [pack]
    rw [pow_succ] at hd
    dsimp only
    rw [ih (by omega : 0<n/2) (by omega), ih (by omega : 0<n-n/2) (by omega)]
    have hl : pack (2^W) (n/2) (fun i =>
          f (j+i) (get w (lowField w (n/2) a) i) (get w (lowField w (n/2) b) i)
            (get w (lowField w (n/2) c) i) (get w (lowField w (n/2) d) i)) =
        pack (2^W) (n/2) (fun i => f (j+i) (get w a i) (get w b i) (get w c i) (get w d i)) := by
      unfold pack
      exact sum_congr rfl fun i hi => by
        dsimp only
        simp only [get_lowField _ _ (mem_range.mp hi)]
    rw [hl]
    simp only [get_shiftRight,Nat.add_assoc]
    rw [append_pack W (n/2) (n-n/2) (fun i => f (j+i) (get w a i) (get w b i) (get w c i) (get w d i)),
      Nat.add_sub_of_le (by omega : n/2 ≤ n)]

end Physical186.SourceCertificate
end
