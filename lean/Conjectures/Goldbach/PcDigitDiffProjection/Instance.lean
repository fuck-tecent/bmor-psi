import Conjectures.Goldbach.PcDigitDiffProjection.Legacy

namespace DigitCover.Rim.Spec
open Finset Abacus
variable {s : Spec} {r a b t l L m : ℕ}

def radix := 2^1200
def mass (s : Spec) (r L : ℕ) := (s.total r L 1)^25
def fee (s : Spec) (r L a : ℕ) :=
  charge radix ((s.mid+s.mid)*25) (s.mass r L) ((s.total r L radix)^25) a

def Receipt (s : Spec) (r L a t : ℕ) :=
  s.mass r L < radix-1 ∧ (a^25*s.fee r L a)^29*t^15 ≤ ((a-2*s.gap)*(L*s.den))^725

theorem apply_receipt (h : s.Receipt r L a t) (hl : a ≤ b) (hb : 0 < b)
    (hr : r ≤ 1) (hL : 0 < L) :
    ((L*s.den:ℕ):ℝ)^25 * (∑ i ∈ range b, (s.price r L (root b i))^25) ≤ b*(s.fee r L a:ℝ) := by
  have h₁ := tally hb hl ((s.total_ok hr hL radix).pow 25) h.1
  simp only [← Complex.ofReal_pow,← Complex.ofReal_sum,Complex.ofReal_re,mul_pow,← mul_sum] at h₁
  exact h₁

open Real
theorem cross {A B X P Y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hX : 0 ≤ X) (hP : 0 ≤ P) (hY : 0 ≤ Y)
    (ha : A ≤ B) (ht : B ≤ X) (h : (A^25*P)^29*X^15 ≤ Y^725) :
    (B/A)^25 * (A^25*P) * B^(15/29:ℝ) ≤ ((B/A)*Y)^25 := by
  rw [mul_assoc (a:=(B/A)^25),mul_pow (B/A) Y]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 29 ≠ 0)).mp
  rw [mul_pow,← rpow_mul_natCast hB.le,show (15/29:ℝ)*↑(29:ℕ)=↑(15:ℕ) by norm_num,
    rpow_natCast,← pow_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le ht 15) (by positivity)) h

theorem endpoint (h : s.Receipt r L a t) (h₀ : 0 < a) (hl : a ≤ b)
    (ht : b ≤ t) (hm : m+2*s.gap=b) :
    (b:ℝ)^25 * (b*s.fee r L a:ℝ) ≤
      (m:ℝ)^25 * (b:ℝ)^(14/29:ℝ) * ((L*s.den:ℕ):ℝ)^25 := by
  have hb := h₀.trans_le hl
  have hb' : 0 < (b:ℝ) := by positivity
  have he : ((a:ℝ)^25*s.fee r L a)^29 * (t:ℝ)^15 ≤
      (((a-2*s.gap:ℕ):ℝ)*((L*s.den:ℕ):ℝ))^725 := by exact_mod_cast h.2
  have hh := cross (by positivity : (0:ℝ)<a) hb' (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast hl) (by exact_mod_cast ht) he
  have hv : (b:ℝ)/a * ((a-2*s.gap:ℕ):ℝ) ≤ m := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hn : b*(a-2*s.gap) ≤ m*a := by
      by_cases hge : 2*s.gap ≤ a
      · have hd := Nat.mul_le_mul_right (2*s.gap) hl
        rw [Nat.mul_sub]
        apply Nat.sub_le_of_le_add
        rw [← hm] at hl ⊢ hd
        nlinarith only [hd]
      rw [Nat.sub_eq_zero_of_le (by omega),mul_zero]
      omega
    exact_mod_cast hn
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ (by positivity : (a:ℝ) ≠ 0),← mul_assoc
    ((b:ℝ)/a) _ _] at hh
  have hx := hh.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (L*s.den))) _)
  have hh' := mul_le_mul_of_nonneg_right hx (rpow_nonneg hb'.le (14/29:ℝ))
  rw [mul_assoc _ ((b:ℝ)^(15/29:ℝ)),← rpow_add hb',show (15/29:ℝ)+14/29=1 by norm_num,
    rpow_one,mul_pow] at hh'
  exact le_trans (le_of_eq (by ring)) (hh'.trans_eq (by ring))

theorem sum_bound (h : s.Receipt r L a t) (h₀ : 0 < a) (hl : a ≤ b)
    (ht : b ≤ t) (hm : m+2*s.gap=b) (hr : r ≤ 1) (hL : 0 < L) :
    (b:ℝ)^25 * (∑ i ∈ range b, (s.price r L (root b i))^25) ≤
      (m:ℝ)^25 * (b:ℝ)^(14/29:ℝ) := by
  have hd := s.den_pos
  apply le_of_mul_le_mul_right _ (pow_pos (by positivity : 0 < ((L*s.den:ℕ):ℝ)) 25)
  rw [mul_assoc,mul_comm _ (((L*s.den:ℕ):ℝ)^25)]
  exact le_trans (mul_le_mul_of_nonneg_left (apply_receipt h hl (h₀.trans_le hl) hr hL)
    (by positivity)) (endpoint h h₀ hl ht hm)

end DigitCover.Rim.Spec

namespace DigitCover.Rim
open Finset Strip

def specOf (g : ℕ) (v : List ℕ) : Spec := ⟨v.length,g,fun i => v[i]?.getD 0⟩

structure RangeOK (s : Spec) (r L a t : ℕ) : Prop where
  cert : s.Receipt r L a t
  fit : s.Fit L
  pos : 0 < L
  size : 0 < a

structure Chosen (s : Spec) (r b m : ℕ) : Prop where
  fit : s.Fit (len 2 r m)
  gap : m+2*s.gap=b
  bound : (b:ℝ)^25 * (∑ i ∈ range b, (s.price r (len 2 r m) (Abacus.root b i))^25) ≤
      (m:ℝ)^25 * (b:ℝ)^(14/29:ℝ)

theorem select {s : Spec} {r b m L a t : ℕ} (h : RangeOK s r L a t)
    (hr : r ≤ 1) (hl : a ≤ b) (ht : b ≤ t) (hm : m+2*s.gap=b) (hw : L ≤ len 2 r m) :
    ∃ s : Spec, Chosen s r b m := by
  have hf : s.Fit (len 2 r m) := ⟨h.fit.1,h.fit.2.trans hw⟩
  refine ⟨s,hf,hm,le_trans ?_ (Spec.sum_bound h.cert h.size hl ht hm hr h.pos)⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro i _
  exact (by norm_num : Odd 25).pow_le_pow.mpr
    (Spec.price_decr hf (show ‖Abacus.root b i‖ = 1 from e_norm' _) _ h.pos h.fit.2 hw)

def bid1650 := specOf 1 [44,20,13,10,8,7,6,5,5,4,4,4,4,4,3,8]
theorem bid1650_ok : RangeOK bid1650 0 81 165 165 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid1651 := specOf 1 [44,20,13,10,8,7,6,5,5,5,4,4,4,4,4,7]
theorem bid1651_ok : RangeOK bid1651 1 81 165 165 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid1670 := specOf 1 [44,20,13,10,8,7,6,5,5,4,4,4,4,4,3,8]
theorem bid1670_ok : RangeOK bid1670 0 82 167 171 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid1671 := specOf 1 [44,20,13,10,8,7,6,5,5,5,4,4,4,4,4,8]
theorem bid1671_ok : RangeOK bid1671 1 82 167 171 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid1730 := specOf 1 [44,20,13,10,8,7,6,5,5,4,4,4,4,4,3,10]
theorem bid1730_ok : RangeOK bid1730 0 85 173 185 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid1731 := specOf 1 [43,20,13,10,8,7,6,5,5,4,4,4,4,4,3,10]
theorem bid1731_ok : RangeOK bid1731 1 85 173 185 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid1870 := specOf 1 [43,20,13,10,8,7,6,5,5,4,4,4,4,4,3,14]
theorem bid1870_ok : RangeOK bid1870 0 92 187 221 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid1871 := specOf 1 [43,20,13,10,8,7,6,5,5,4,4,4,4,4,3,14]
theorem bid1871_ok : RangeOK bid1871 1 92 187 221 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid2230 := specOf 1 [42,20,13,10,8,7,6,5,5,4,4,4,4,4,4,22]
theorem bid2230_ok : RangeOK bid2230 0 110 223 259 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid2231 := specOf 1 [42,20,13,10,8,7,6,5,5,4,4,4,4,4,4,22]
theorem bid2231_ok : RangeOK bid2231 1 110 223 259 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid1010 := specOf 0 [38,20,13,10,8,7,6,6,5,5,4,0,0]
theorem bid1010_ok : RangeOK bid1010 0 50 101 113 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid1011 := specOf 0 [38,20,13,10,8,7,6,6,6,5,3,0,0]
theorem bid1011_ok : RangeOK bid1011 1 50 101 115 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid1150 := specOf 0 [37,20,13,10,8,7,6,5,5,5,5,4,1]
theorem bid1150_ok : RangeOK bid1150 0 57 115 143 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid1151 := specOf 0 [37,20,13,10,8,7,6,6,5,5,5,4,0]
theorem bid1151_ok : RangeOK bid1151 1 57 115 145 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid1450 := specOf 0 [37,20,13,10,8,7,6,5,5,4,4,5,12]
theorem bid1450_ok : RangeOK bid1450 0 72 145 217 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid1451 := specOf 0 [37,20,13,10,8,7,6,5,5,5,4,5,11]
theorem bid1451_ok : RangeOK bid1451 1 72 145 219 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid2190 := specOf 0 [34,20,13,10,8,7,6,5,5,5,5,8,26]
theorem bid2190_ok : RangeOK bid2190 0 109 219 259 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

def bid2191 := specOf 0 [34,20,13,10,8,7,6,5,5,5,5,8,26]
theorem bid2191_ok : RangeOK bid2191 1 109 219 259 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · unfold Spec.Receipt
    decide +kernel
  unfold Spec.Fit
  decide +kernel

theorem cover0 {b m r : ℕ} (hr : r < 2) (ho : Odd b) (hl : 101 ≤ b)
    (ht : b ≤ 259) (hm : m+2*0=b) : ∃ s : Spec, Chosen s r b m := by
  obtain ⟨k,hk⟩ := ho
  by_cases h113 : b ≤ 113
  · rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact select bid1010_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
    · exact select bid1011_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
  by_cases h143 : b ≤ 143
  · rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact select bid1150_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
    · exact select bid1151_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
  by_cases h217 : b ≤ 217
  · rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact select bid1450_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
    · exact select bid1451_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · exact select bid2190_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
  · exact select bid2191_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)

theorem cover1 {b m r : ℕ} (hr : r < 2) (ho : Odd b) (hl : 165 ≤ b)
    (ht : b ≤ 259) (hm : m+2*1=b) : ∃ s : Spec, Chosen s r b m := by
  obtain ⟨k,hk⟩ := ho
  by_cases h165 : b ≤ 165
  · rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact select bid1650_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
    · exact select bid1651_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
  by_cases h171 : b ≤ 171
  · rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact select bid1670_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
    · exact select bid1671_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
  by_cases h185 : b ≤ 185
  · rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact select bid1730_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
    · exact select bid1731_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
  by_cases h221 : b ≤ 221
  · rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact select bid1870_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
    · exact select bid1871_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · exact select bid2230_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)
  · exact select bid2231_ok (by decide) (by omega) (by omega) hm (by unfold len; omega)

end DigitCover.Rim

namespace DigitCover.Rim
noncomputable section
open Finset Frame
open scoped ComplexConjugate
variable {α β ι : Type} {b q d : ℕ} {p : Site}

theorem moments (hb : 0 < b) (hq : 0 < q) (s t : Stage α β)
    (hi : s.inputs = t.inputs) (hc : s.charge = t.charge)
    (ha : ∀ r ∈ s.inputs ×ˢ s.inputs, ‖gram s.outputs s.coef r‖ ≤ ‖gram t.outputs t.coef r‖)
    (I : Finset ι) (F : α → ι → ℂ) :
    ∑ i ∈ range b, (quad b s I F i)^q ≤
    ∑ x ∈ s.inputs, allocation b q t x * (rowMass I F x)^q := by
  have hh : 0 ≤ ∑ i ∈ range b, (quad b s I F i)^q := by unfold quad; positivity
  rw [hi, allocation_apply b q t (fun x => rowMass I F x ^ q),← Real.norm_of_nonneg hh,
    ← Complex.norm_real]
  have he : trials t q = trials s q := by simp only [trials,hi]
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,moment_expand]
  rw [sum_comm,he]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro r hr
  rw [← sum_mul,← mul_sum,tone_total hb,norm_mul,norm_mul,norm_prod,norm_prod,hc]
  apply mul_le_mul _ (gram_prod hq I F r) (by positivity) (weight_nonneg ..)
  unfold weight
  rw [apply_ite norm,Complex.norm_natCast,norm_zero]
  apply mul_le_mul_of_nonneg_right _ (by split <;> positivity)
  exact prod_le_prod₀ (by intros; positivity) fun j _ => ha _ (Fintype.mem_piFinset.mp hr j)

theorem transfer (hb : 0 < b) (hq : 0 < q) (hp : p.Good b) (hn : p.pin ≠ true)
    (s t : Stage ℕ β) (hr : s.inputs = p.right) (hu : s.charge = fun y : ℕ => (y:ℤ))
    (hi : s.inputs = t.inputs) (hc : s.charge = t.charge)
    (ha : ∀ r ∈ s.inputs ×ˢ s.inputs, ‖gram s.outputs s.coef r‖ ≤ ‖gram t.outputs t.coef r‖)
    (hs : full s) (hg : positiveGram t)
    (hctl : ∀ j ∈ range b, controls s p d (group p b d j))
    (ht : (b:ℝ)^q * testPrice b q t ≤ ((p.left.card:ℝ)*p.right.card)^q *
      (b:ℝ)^(14/29:ℝ)) :
    ∃ c : Channel β, c.Admissible p b d q ∧ Fine.tariff b q c p := by
  obtain ⟨B,he⟩ := make_exact s hs p d
  let c := {build s B with μ := allocation b q t}
  have hw : c.pointStage p = {s with fee := allocation b q t} := by
    simp only [c,Channel.pointStage,build,← hr,← hu]
  refine ⟨c,⟨?_,key_sound hb hp hn hr he hctl,?_⟩,?_⟩
  · intro z _ y hy
    exact recover he z y (by rwa [hr])
  · rw [hw]
    exact ⟨fun x _ => allocation_nonneg b q t x,fun _ I F => moments hb hq s t hi hc ha I F⟩
  have hh : expense c p = testPrice b q t := by
    rw [expense,← hr,hi]
    exact allocation_total hb hq t hg
  rwa [Fine.tariff,hh,ite_eq_right hn,mul_one]

end
end DigitCover.Rim

namespace DigitCover.Rim
noncomputable section
open Finset Strip Abacus
open scoped ComplexConjugate
variable {s : Spec} {p : Site} {b r l : ℕ}

structure Layer where
  slots : ℕ
  col : ℕ → ℕ → ℂ

def Layer.cost (A : Layer) (l : ℕ) (f : ℕ → ℂ) :=
  ∑ k ∈ range A.slots, ‖∑ i ∈ range l, f i * A.col i k‖^2

def Layer.entry (A : Layer) (x y : ℕ) := gram (range A.slots) A.col (x,y)

structure Works (A B : Layer) (p : Site) (b r : ℕ) : Prop where
  full : ∀ f : ℕ → ℂ,
    (∀ k ∈ range A.slots, (∑ i ∈ range (len 2 r p.m), f i * A.col i k) = 0) →
    ∀ i ∈ range (len 2 r p.m), f i = 0
  abs : ∀ i ∈ range (len 2 r p.m), ∀ j ∈ range (len 2 r p.m),
    ‖A.entry i j‖ ≤ ‖B.entry i j‖
  pos : ∀ i ∈ range (len 2 r p.m), ∀ j ∈ range (len 2 r p.m),
    B.entry i j = (‖B.entry i j‖:ℂ)
  ctl : ∀ j (f : ℕ → ℂ), Path.cut (len 2 r p.m) (lo p.m 2 r j) (hi p.m b 2 r j) f ≤
      A.cost (len 2 r p.m) f
  price : (b:ℝ)^25 *
      (∑ i ∈ range b, (B.cost (len 2 r p.m) (series p b 2 i r) / (len 2 r p.m:ℝ))^25) ≤
        (p.m:ℝ)^25 * (b:ℝ)^(14/29:ℝ)

theorem root_geom (hb : 0 < b) (p : Site) (i r : ℕ) :
    Path.Geometric (series p b 2 i r) ((root b i)^2) := by
  have he : root b i^2 = e (-((ix b 2 i:ℝ)/b)) := by
    rw [← phase_red hb,root,e,e,← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  exact is_geom hb _ _ _ _

theorem root_order (hb : 0 < b) (i : ℕ) : root b i^b = 1 := by
  have he := test_root b i b 0
  simp only [pow_zero,map_one,mul_one,Nat.cast_zero,sub_zero] at he
  rw [he,tone]
  apply (dft_unit _).mpr
  refine ⟨-(i:ℤ),?_⟩
  push_cast
  field_simp

theorem branch_cost (hp : Regular p b 2) (hr : r ∈ range 2) (ho : Odd b)
    (hs : Chosen s r b p.m) (i : ℕ) :
    form (len 2 r p.m)
      (cover (len 2 r p.m) s.C (s.D (len 2 r p.m)) (s.edges (len 2 r p.m) 1))
      (series p b 2 i r) ≤
    (len 2 r p.m:ℝ) * s.price r (len 2 r p.m) (root b i) := by
  have hb : 0 < b := lt_of_lt_of_le (by decide) hp.size
  have hl : 0 < len 2 r p.m := lt_of_lt_of_le (by decide) (len_lo hp hr)
  apply Spec.price_box hs.fit hl (root_geom hb p i r) _ (show ‖root b i‖ = 1 from e_norm' _)
    (root_order hb i)
  obtain ⟨k,hk⟩ := ho
  have := hs.gap
  rw [mem_range] at hr
  unfold len
  omega

def wrap {M : Kernel} (A : Rows l M) : Layer := ⟨A.count,A.col⟩

theorem make (hp : Regular p b 2) (hr : r ∈ range 2) (ho : Odd b)
    (hs : Chosen s r b p.m) : ∃ A B, Works A B p b r := by
  have hh := Spec.ready hs.fit
  refine ⟨wrap hh.rows,wrap hh.right.rows,hh.ranked,?_,?_,?_,?_⟩
  · intro i hi j hj
    simp only [Layer.entry,wrap,hh.rows.eq i hi j hj,hh.right.rows.eq i hi j hj,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hh.cover_nn i j)]
    exact hh.cover_abs i j
  · intro i hi j hj
    simp only [Layer.entry,wrap,hh.right.rows.eq i hi j hj,Complex.norm_real,
      Real.norm_of_nonneg (hh.cover_nn i j)]
  · intro j f
    obtain ⟨ht,hu,_⟩ := bounds hp hr j
    rw [Layer.cost,wrap,hh.rows.total]
    apply Spec.cut hs.fit ht hu
    have := hs.gap
    rw [mem_range] at hr
    unfold lo hi len
    omega
  apply le_trans _ hs.bound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro i _
  apply (by norm_num : Odd 25).pow_le_pow.mpr
  have hl : 0 < len 2 r p.m := lt_of_lt_of_le (by decide) (len_lo hp hr)
  rw [div_le_iff₀ (by positivity),mul_comm,Layer.cost,wrap,hh.right.rows.total]
  exact branch_cost hp hr ho hs i

theorem both (hp : Regular p b 2) (ho : Odd b) (hl : 101 ≤ b) (ht : b ≤ 259)
    (hm : p.m = b ∨ p.m = b-2 ∧ 165 ≤ b) :
    ∃ A B : ℕ → Layer, ∀ r ∈ range 2, Works (A r) (B r) p b r := by
  have he (r : ℕ) : ∃ A B, r ∈ range 2 → Works A B p b r := by
    by_cases hr : r ∈ range 2
    · obtain ⟨s,hs⟩ : ∃ s, Chosen s r b p.m := by
        rcases hm with hm|⟨hm,hb⟩
        · exact cover0 (mem_range.mp hr) ho hl ht (by omega)
        exact cover1 (mem_range.mp hr) ho hb ht (by omega)
      obtain ⟨A,B,h⟩ := make hp hr ho hs
      exact ⟨A,B,fun _ => h⟩
    exact ⟨⟨0,0⟩,⟨0,0⟩,fun h => (hr h).elim⟩
  choose A B h using he
  exact ⟨A,B,h⟩

end
end DigitCover.Rim

namespace DigitCover.Rim
noncomputable section
open Finset Strip
variable {p : Site} {b r x y : ℕ} {A B : ℕ → Layer}

abbrev Slot := Σ _ : ℕ, ℕ
def bank (p : Site) (A : ℕ → Layer) : Stage ℕ Slot where
  inputs := p.right
  outputs := (range 2).sigma fun r => range (A r).slots
  charge y := y
  coef y k := if which p 2 y = k.1 then (A k.1).col (pos p 2 y) k.2 else 0
  fee _ := 0

def valid (A B : ℕ → Layer) (p : Site) (b : ℕ) :=
  ∀ r ∈ range 2, Works (A r) (B r) p b r

theorem bank_row (hp : Regular p b 2) (A : ℕ → Layer) (f : ℕ → ℂ) (hr : r ∈ range 2)
    (k : ℕ) :
    Frame.row (bank p A) f ⟨r,k⟩ =
      ∑ i ∈ range (len 2 r p.m), f (pt p 2 r i) * (A r).col i k := by
  rw [Frame.row,show (bank p A).inputs = p.right from rfl,expand hp,sum_eq_single_of_mem _ hr]
  · apply sum_congr rfl
    intro i _
    have hh := pt_pos p hp.step hr i
    simp only [bank,hh.1,hh.2,ite_true]
  intro u hu hne
  apply sum_eq_zero
  intro i _
  simp only [bank,(pt_pos p hp.step hu i).1,ite_eq_right hne,mul_zero]

theorem bank_total (hp : Regular p b 2) (A : ℕ → Layer) (f : ℕ → ℂ) :
    ∑ k ∈ (bank p A).outputs, ‖Frame.row (bank p A) f k‖^2 =
      ∑ r ∈ range 2, (A r).cost (len 2 r p.m) (fun i => f (pt p 2 r i)) := by
  rw [show (bank p A).outputs =
    (range 2).sigma (fun r => range (A r).slots) from rfl,sum_sigma]
  apply sum_congr rfl
  intro r hr
  simp only [Layer.cost,bank_row hp A f hr]

theorem bank_full (hp : Regular p b 2) (hs : valid A B p b) : Frame.full (bank p A) := by
  intro f hf y hy
  obtain ⟨hr,hi,he⟩ := coord hp hy
  have hu := (hs _ hr).full (fun j => f (pt p 2 (which p 2 y) j))
    (fun k hk => (bank_row hp A f hr k).symm.trans
      (hf ⟨_,k⟩ (mem_sigma.mpr ⟨hr,hk⟩))) (pos p 2 y) hi
  rwa [he] at hu

theorem bank_entry (hp : Regular p b 2) (A : ℕ → Layer) (hx : x ∈ p.right) (y : ℕ) :
    gram (bank p A).outputs (bank p A).coef (x,y) =
      if which p 2 y = which p 2 x then (A (which p 2 x)).entry (pos p 2 x) (pos p 2 y)
      else 0 := by
  have hr := (coord hp hx).1
  rw [gram,show (bank p A).outputs =
    (range 2).sigma (fun r => range (A r).slots) from rfl,
    sum_sigma,sum_eq_single_of_mem _ hr]
  · split <;> simp_all only [bank,Layer.entry,gram,ite_true,ite_false,map_zero,mul_zero,sum_const_zero]
  intro r _ hn
  simp [bank,Ne.symm hn]

theorem bank_gram (hp : Regular p b 2) (hs : valid A B p b) : positiveGram (bank p B) := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  rw [bank_entry hp B hx]
  split
  · rename_i he
    have hy' := (coord hp hy).2.1
    rw [he] at hy'
    exact (hs _ (coord hp hx).1).pos _ (coord hp hx).2.1 _ hy'
  simp

theorem bank_abs (hp : Regular p b 2) (hs : valid A B p b) :
    ∀ t ∈ p.right ×ˢ p.right, ‖gram (bank p A).outputs (bank p A).coef t‖ ≤
      ‖gram (bank p B).outputs (bank p B).coef t‖ := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  rw [bank_entry hp A hx,bank_entry hp B hx]
  split
  · rename_i he
    have hy' := (coord hp hy).2.1
    rw [he] at hy'
    exact (hs _ (coord hp hx).1).abs _ (coord hp hx).2.1 _ hy'
  exact le_rfl

theorem bank_control (hp : Regular p b 2) (hs : valid A B p b) (j : ℕ) :
    Frame.controls (bank p A) p 2 (Frame.group p b 2 j) := by
  intro f
  apply le_trans (b:=∑ t ∈ range 2 ×ˢ (univ : Finset Bool), score p b 2 j f t)
  · apply sum_le_sum_of_injOn (index p 2) (index_inj hp j)
    · exact image_subset_iff.mpr fun z hz => mem_product.mpr
        ⟨sid_mem hp (mem_filter.mp hz).1,mem_univ _⟩
    · exact fun z hz => (cell_eq hp hz f).le
    · intro t _ _
      unfold score Path.cell
      positivity
  rw [bank_total hp,sum_product]
  apply sum_le_sum
  intro r hr
  simpa only [Fintype.sum_bool,score,sector,ite_true,Bool.false_eq_true,ite_false,
    Path.cut,add_comm] using (hs r hr).ctl j (fun i => f (pt p 2 r i))

def amount (p : Site) (b : ℕ) (B : ℕ → Layer) (r i : ℕ) :=
  (B r).cost (len 2 r p.m) (series p b 2 i r)/(len 2 r p.m:ℝ)

theorem bank_line (hp : Regular p b 2) (B : ℕ → Layer) (i : ℕ) :
    (∑ k ∈ (bank p B).outputs, ‖∑ y ∈ p.right, tone b i y * (bank p B).coef y k‖^2)^25 ≤
      (p.m:ℝ)^24 * ∑ r ∈ range 2, (len 2 r p.m:ℝ) * (amount p b B r i)^25 := by
  change (∑ k ∈ (bank p B).outputs, ‖Frame.row (bank p B) (fun y => tone b i y) k‖^2)^25 ≤ _
  rw [bank_total hp]
  have he (r : ℕ) (hr : r ∈ range 2) :
      (B r).cost (len 2 r p.m) (series p b 2 i r) = (len 2 r p.m:ℝ) * amount p b B r i := by
    have hl : 0 < len 2 r p.m := lt_of_lt_of_le (by decide) (len_lo hp hr)
    rw [amount,mul_div_cancel₀ _ (by positivity : (len 2 r p.m:ℝ) ≠ 0)]
  have hh := mean_pow_bound (range 2) (fun r => (len 2 r p.m:ℝ)) (fun r => amount p b B r i)
    (by intros; positivity) (by intros; unfold amount Layer.cost; positivity) 24
  rw [← Nat.cast_sum,Strip.widths hp] at hh
  rw [← sum_congr rfl he] at hh
  exact hh

theorem bank_price (hp : Regular p b 2) (hs : valid A B p b) :
    (b:ℝ)^25 * testPrice b 25 (bank p B) ≤
      ((p.left.card:ℝ)*p.right.card)^25 * (b:ℝ)^(14/29:ℝ) := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=range b) fun i _ => bank_line hp B i) (by positivity : (0:ℝ) ≤ (b:ℝ)^25))
  rw [← mul_sum,sum_comm,mul_left_comm]
  apply le_trans (b:=(p.m:ℝ)^24 * ∑ r ∈ range 2, (len 2 r p.m:ℝ) *
      ((p.m:ℝ)^25 * (b:ℝ)^(14/29:ℝ)))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hs r hr).price (by positivity)
  simp only [Site.left,Site.right,ite_eq_right hp.free,Nat.card_Ico,Nat.add_sub_cancel_left]
  rw [← sum_mul,← Nat.cast_sum,Strip.widths hp]
  exact le_of_eq (by ring)

theorem get (hp : Regular p b 2) (ho : Odd b) (hl : 101 ≤ b) (ht : b ≤ 259)
    (hm : p.m = b ∨ p.m = b-2 ∧ 165 ≤ b) :
    ∃ c : Channel Slot, c.Admissible p b 2 25 ∧ Fine.tariff b 25 c p := by
  obtain ⟨A,B,hs⟩ := both hp ho hl ht hm
  exact transfer (by omega) (by decide) hp.good hp.free (bank p A) (bank p B) rfl rfl
    rfl rfl (bank_abs hp hs) (bank_full hp hs) (bank_gram hp hs)
    (fun j _ => bank_control hp hs j) (bank_price hp hs)

end
end DigitCover.Rim

namespace DigitCover
noncomputable section
open Finset Real
variable {h b d k : ℕ} {p : Board h}

def legal (b d s m : ℕ) :=
  s+m ≤ b ∧
    ((d = 1 ∧ (m = b - 2 ∨ m = b - 1 ∨ m = b)) ∨
     (d = 2 ∧ ((Odd b ∧ (m = b - 2 ∨ m = b)) ∨
       (4001 ≤ b ∧ Odd b ∧ Odd m ∧ b - 2 * (b / 50) ≤ m ∧ m ≤ b))))

theorem legal_half {s m : ℕ} (hb : 100 ≤ b) (hl : legal b d s m) :
    s+m ≤ b ∧ b ≤ 2*m := by
  unfold legal at hl
  omega

theorem sufficient (hb : 100 ≤ b) (hd : d = 1 ∨ d = 2)
    (hcop : b.Coprime d)
    {B : ℝ} (hB : 0 < B) (U : Finset (Fin h))
    (hf : ∀ j, (p j).pin = true ↔ j ∈ U)
    (hpin : ∀ j ∈ U, (p j).a < b ∧ (p j).a' < b)
    (hfree : ∀ j ∉ U, legal b d (p j).s (p j).m)
    (hu : U.card ≤ h/20000)
    {F G : ℕ → ℂ}
    (hm : ∀ i ∈ range (b^h), ‖ft (b^h) F i‖ ≤ ((b^h:ℕ):ℝ)^(-(243/1000:ℝ)))
    (h₂ : ((b^h:ℕ):ℝ)⁻¹ * ∑ x ∈ range (b^h), ‖F x‖^2 ≤ B * ((b^h:ℕ):ℝ)^(1/50000:ℝ))
    (hg : ∀ i ∈ range (b^h), ‖G i‖ ≤ B * ((b^h:ℕ):ℝ)^(1/50000:ℝ))
    (hcase : d = 2 → b < 165 → output p b d F G ≤ (1+B)^3 * exp (-(1/20000:ℝ)*h)) :
    output p b d F G ≤ (1+B)^3 * exp (-(1/20000:ℝ)*h) := by
  have hp (j : Fin h) : (p j).Good b := by
    simp only [Site.Good,hf]
    split
    · exact hpin j ‹_›
    · exact legal_half hb (hfree j ‹_›)
  rcases lt_or_ge b 1400 with hl|hl
  · by_cases hwide : d = 1 ∨ 333 ≤ b
    · have hw (j : Fin h) : ∃ c : Channel Abacus.Slot,
          c.Admissible (p j) b d 15 ∧ tariff b 15 c (p j) := by
        by_cases hh : (p j).pin = true
        · exact ⟨_,pin_ok default hh b d 15,pin_tariff _ hb hh 15⟩
        have hl' := hfree j ((hf j).not.mp hh)
        unfold legal at hl'
        have hs : Strip.Regular (p j) b d := ⟨hh,hb,by omega,hl'.1,hd,by intro; omega⟩
        exact Abacus.get hs hcop hl hwide (by intro; omega)
      choose c hc ht using hw
      exact channel_bound (k:=14) hB hb (by decide) hp hc ht U hf hu hm h₂ hg
    have hd₂ := hd.resolve_left (not_or.mp hwide).1
    have hu₂ := lt_of_not_ge (not_or.mp hwide).2
    by_cases hsmall : 259 ≤ b
    · subst d
      have hw (j : Fin h) : ∃ c : Channel Abacus.Slot,
          c.Admissible (p j) b 2 25 ∧ Fine.tariff b 25 c (p j) := by
        by_cases hh : (p j).pin = true
        · exact ⟨_,pin_ok default hh b 2 25,Fine.pin_tariff _ hb hh 25⟩
        have hl' := hfree j ((hf j).not.mp hh)
        unfold legal at hl'
        have hs : Strip.Regular (p j) b 2 := ⟨hh,hb,by omega,hl'.1,hd,by intro; omega⟩
        exact Abacus.Precise.get hs hcop hsmall hu₂.le (by omega)
      choose c hc ht using hw
      exact Fine.channel_bound (k:=24) hB hb (by decide) hp hc ht U hf hu hm h₂ hg
    by_cases hrim : 165 ≤ b
    · subst d
      have hw (j : Fin h) : ∃ c : Channel Rim.Slot,
          c.Admissible (p j) b 2 25 ∧ Fine.tariff b 25 c (p j) := by
        by_cases hh : (p j).pin = true
        · exact ⟨_,pin_ok default hh b 2 25,Fine.pin_tariff _ hb hh 25⟩
        have hl' := hfree j ((hf j).not.mp hh)
        unfold legal at hl'
        have hs : Strip.Regular (p j) b 2 := ⟨hh,hb,by omega,hl'.1,hd,by intro; omega⟩
        have ho : Odd b := by
          rcases hl'.2 with h|⟨_,hh'⟩
          · omega
          exact hh'.elim (fun h => h.1) (fun h => h.2.1)
        exact Rim.get hs ho (by omega) (by omega) (by omega)
      choose c hc ht using hw
      exact Fine.channel_bound (k:=24) hB hb (by decide) hp hc ht U hf hu hm h₂ hg
    exact hcase hd₂ (lt_of_not_ge hrim)
  rcases lt_or_ge b (2^21) with ht|ht
  · have hw (j : Fin h) : ∃ c : Channel Strip.Slot,
        c.Admissible (p j) b d 14 ∧ tariff b 14 c (p j) := by
      by_cases hh : (p j).pin = true
      · exact ⟨_,pin_ok default hh b d 14,pin_tariff _ hb hh 14⟩
      have hl' := hfree j ((hf j).not.mp hh)
      unfold legal at hl'
      have hs : Strip.Regular (p j) b d := ⟨hh,hb,by omega,hl'.1,hd,by intro; omega⟩
      exact Frame.admissible (by omega) (by decide) (hp j) hh rfl rfl
        (Strip.full hs) (Strip.pos_gram hs) (fun i _ => Strip.control hs i)
        (Strip.tariff hs hl hcop ht.le (by intro; omega))
    choose c hc ht' using hw
    exact channel_bound (k:=13) hB hb (by decide) hp hc ht' U hf hu hm h₂ hg
  have hw (j : Fin h) : ∃ c : Channel Central.Slot,
      c.Admissible (p j) b d 1 ∧ tariff b 1 c (p j) := by
    by_cases hh : (p j).pin = true
    · exact ⟨_,pin_ok default hh b d 1,pin_tariff _ hb hh 1⟩
    have hl' := hfree j ((hf j).not.mp hh)
    have hsize : 24*b ≤ 25*(p j).m := by unfold legal at hl'; omega
    exact ⟨_,Central.valid (by omega) (hp j) hd, Central.price ht hh hsize⟩
  choose c hc ht using hw
  exact channel_bound (k:=0) hB hb (by decide) hp hc ht U hf hu hm h₂ hg

end
end DigitCover
