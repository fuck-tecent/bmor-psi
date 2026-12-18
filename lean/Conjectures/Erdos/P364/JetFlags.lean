import Conjectures.Erdos.Oai14Beal.TranscendencePart01
import Conjectures.Erdos.P364.JetBounds
import Conjectures.Erdos.P364.Weights

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- RootDistance.lean -/
section
namespace BealWork.Cover
open OAI.NumberTheory.Beal
noncomputable section

def plainX {K : Type*} [Field K] (z : K) := z+1
def plainY {K : Type*} [Field K] (s i z : K) := phase s i*z+phase s (-i)
def diff {K : Type*} [Field K] (s i z : K) (j : ℕ) :=
  cross (flag s j) (plainX z) (plainY s i z)
def lead {K : Type*} [Field K] (s i z : K) (j : ℕ) :=
  pivot (flag s j) (plainX z) (plainY s i z)
def factor {K : Type*} [Field K] (s i : K) (j : ℕ) :=
  (flag s j).x * phase s i - (flag s j).y

section
variable {K : Type*} [Field K] [CharZero K] {s i : K}

lemma diff_eq (a : Axis s i) (z : K) (j : ℕ) :
    diff s i z j = factor s i j * (z-phase s i^j) := by
  have hr := a.flag_rep j
  unfold Represents at hr
  unfold diff cross plainX plainY factor
  linear_combination -hr

lemma factor_mul (a : Axis s i) (j : ℕ) :
    factor s i j * factor s (-i) j = (flag s j).form s := by
  unfold factor BasisRow.form
  linear_combination (flag s j).x ^ 2 * a.phase_pair -
    ((flag s j).x * (flag s j).y) * a.phase_sum

omit [CharZero K] in
lemma fourth_flag (hs : s^2 = 3) :
    flag s 4 = (⟨1,0,s,1⟩ : BasisRow K) := by
  simp only [flag]
  unfold BasisRow.rotate
  simp only [← sq,hs]
  norm_num
  constructor
  · ring
  linear_combination hs

omit [CharZero K] in
lemma sixth_flag (hs : s^2 = 3) :
    flag s 6 = (⟨0,-1,1,0⟩ : BasisRow K) := by
  rw [show 6=4+2 from rfl,flag,fourth_flag hs]
  simp [BasisRow.rotate]

end

variable {p : ℕ} [Fact p.Prime] {s i z : PadicAlgCl p} {n : ℕ}
variable {J : Jet p}

def trivialJet (p : ℕ) [Fact p.Prime] : Jet p where
  D := fun _ => 0
  add := by intro x y; simp
  mul := by intro x y; simp; positivity

lemma trivial_guard (hs : s^2 = 3) : Guard (trivialJet p) s 0 0 :=
  axis_guard hs (by change VBound p (0:ℂ_[p]) 0; exact VBound.zero)

lemma guard_flag (hJ : Guard J s 0 0) : ∀ j,
    Guard J (flag s j).x 0 0 ∧ Guard J (flag s j).y 0 0 ∧
    Guard J (flag s j).u 0 0 ∧ Guard J (flag s j).v 0 0
  | 0 => by
    have h2 : Guard J (2:PadicAlgCl p) 0 0 := by simpa using Guard.nat (J := J) 2
    exact ⟨h2,hJ,hJ,h2⟩
  | 1 => ⟨Guard.one,hJ.sub Guard.one,Guard.zero,Guard.one⟩
  | j+2 => by
    obtain ⟨hx,hy,hu,hv⟩ := guard_flag hJ j
    exact ⟨hy,(hJ.mul_zero hy).sub hx,hv,(hJ.mul_zero hv).sub hu⟩

lemma guard_factor (a : Axis s i) (hJ : Guard J s 0 0) (j : ℕ) :
    Guard J (factor s i j) 0 0 := by
  obtain ⟨hx,hy,_⟩ := guard_flag hJ j
  exact (hx.mul_zero (phase_guard a hJ)).sub hy

lemma unit_left {x y : PadicAlgCl p} (hx : VBound p x 0) (hy : VBound p y 0) (he : x*y = 1) :
    VExact p x 0 := by
  have hh : y ≠ 0 := right_ne_zero_of_mul (he.symm ▸ one_ne_zero)
  obtain ⟨a,ha⟩ := VExact.exists (p := p) hh
  have hp := ha.bound_iff.mp hy
  have hv : VExact p x (-a) := (eq_inv_of_mul_eq_one_left he).symm ▸ ha.inv
  rwa [show (0:ℝ) = -a by linarith [hv.bound_iff.mp hx]]

lemma factor_unit (a : Axis s i) (j : ℕ) : VExact p (factor s i j) 0 := by
  have hs := trivial_guard a.real_sq
  have hu := (guard_factor a hs j).val
  have hv := (guard_factor (i := -i) ⟨a.real_sq,by rw [neg_sq,a.imag_sq]⟩ hs j).val
  rcases flag_form a.real_sq j with h|h
  · exact unit_left hu hv ((factor_mul a j).trans h)
  have h2 : Guard (trivialJet p) (2:PadicAlgCl p) 0 0 := by simpa using Guard.nat (J := trivialJet p) 2
  apply unit_left hu (y := factor s (-i) j * (2+s))
  · simpa using hv.mul (h2.add hs).val
  rw [← mul_assoc,factor_mul a,h]
  linear_combination -a.real_sq

lemma diff_norm (a : Axis s i) (z : PadicAlgCl p) (j : ℕ) :
    ‖diff s i z j‖ = ‖z-phase s i^j‖ := by
  have he : ‖factor s i j‖ = 1 := by simpa [VExact] using factor_unit a j
  rw [diff_eq a,norm_mul,he,one_mul]

end
end BealWork.Cover
end

/- Pivot.lean -/
section
namespace BealWork.Cover
open OAI.NumberTheory.Beal BealWork.Triples
noncomputable section

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma lin_max {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (u v : K) :
    ‖x*u + y*v‖ ≤ max ‖u‖ ‖v‖ := by
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_mul,norm_mul]
  exact max_le ((mul_le_of_le_one_left (norm_nonneg _) hx).trans (le_max_left _ _))
    ((mul_le_of_le_one_left (norm_nonneg _) hy).trans (le_max_right _ _))

lemma flag_max (b : BasisRow K) (hb : b.det = 1)
    (hx : ‖b.x‖ ≤ 1) (hy : ‖b.y‖ ≤ 1) (hu : ‖b.u‖ ≤ 1) (hv : ‖b.v‖ ≤ 1) (x y : K) :
    max ‖pivot b x y‖ ‖cross b x y‖ = max ‖x‖ ‖y‖ := by
  unfold BasisRow.det at hb
  apply le_antisymm <;> apply max_le
  · convert lin_max hv (by rwa [norm_neg] : ‖-b.u‖ ≤ 1) x y using 2
    unfold pivot; ring
  · convert lin_max (by rwa [norm_neg] : ‖-b.y‖ ≤ 1) hx x y using 2
    unfold cross; ring
  · convert lin_max hx hu (pivot b x y) (cross b x y) using 2
    unfold pivot cross
    linear_combination -x*hb
  · convert lin_max hy hv (pivot b x y) (cross b x y) using 2
    unfold pivot cross
    linear_combination -y*hb
end

variable {p : ℕ} [Fact p.Prime] {s i z : PadicAlgCl p} {n : ℕ} {J : Jet p}
variable {d : ℝ}

lemma guard_plain (a : Axis s i) (hJ : Guard J s 0 0) (hz : Guard J z 0 d)
    (hd : d ≤ 0) : Guard J (plainX z) 0 d ∧ Guard J (plainY s i z) 0 d :=
  ⟨hz.add (Guard.one.mono le_rfl hd) hd,
    (hz.mul_left (phase_guard a hJ) hd).add ((phase_bar_guard a hJ).mono le_rfl hd) hd⟩

lemma guard_coords (a : Axis s i) (hJ : Guard J s 0 0) (hz : Guard J z 0 d)
    (hd : d ≤ 0) (j : ℕ) : Guard J (lead s i z j) 0 d ∧ Guard J (diff s i z j) 0 d := by
  obtain ⟨hx,hy⟩ := guard_plain a hJ hz hd
  obtain ⟨hr,ht,hu,hv⟩ := guard_flag hJ j
  exact ⟨(hx.mul_right hv hd).sub (hy.mul_right hu hd) hd,
    (hy.mul_left hr hd).sub (hx.mul_left ht hd) hd⟩

lemma plain_max (a : Axis s i) (h : Point i n z) :
    max ‖plainX z‖ ‖plainY s i z‖ = 1 := by
  have hJ := trivial_guard a.real_sq
  have hz : Guard (trivialJet p) z 0 0 :=
    ⟨h.exact_unit.bound,by change VBound p (0:ℂ_[p]) 0; exact VBound.zero⟩
  obtain ⟨hx,hy⟩ := guard_plain a hJ hz le_rfl
  refine le_antisymm (max_le (by simpa [VBound] using hx.val) (by simpa [VBound] using hy.val)) ?_
  have hu : ‖phase s i‖ ≤ 1 := by simpa [VBound] using (phase_guard a hJ).val
  have hh := lin_max hu (by simp : ‖(-1:PadicAlgCl p)‖ ≤ 1) (plainX z) (plainY s i z)
  have hi : ‖i‖ = 1 := by simpa [VExact] using imag_exact a.imag_sq
  rw [show phase s i * plainX z + -1 * plainY s i z = i by unfold plainX plainY phase; ring,hi] at hh
  exact hh

lemma lead_max (a : Axis s i) (h : Point i n z) (j : ℕ) :
    max ‖lead s i z j‖ ‖diff s i z j‖ = 1 := by
  obtain ⟨hx,hy,hu,hv⟩ := guard_flag (trivial_guard a.real_sq) j
  rw [lead,diff,flag_max _ (flag_det a.real_sq j),plain_max a h]
  · simpa [VBound] using hx.val
  · simpa [VBound] using hy.val
  · simpa [VBound] using hu.val
  simpa [VBound] using hv.val

lemma pivot_of_small (a : Axis s i) (h : Point i n z) {j : ℕ} (hc : ‖diff s i z j‖ < 1) :
    VExact p (lead s i z j) 0 := by
  have hr := lead_max a h j
  have hv : ‖lead s i z j‖ = 1 := by grind
  simpa [VExact] using hv

lemma pivot_exists (a : Axis s i) (h : Point i n z) :
    ∃ j : ℕ, j < 12 ∧ VExact p (lead s i z j) 0 := by
  have hv : ‖plainY s i z‖ ≤ 1 := (le_max_right _ _).trans_eq (plain_max a h)
  rcases hv.eq_or_lt with he|he
  · refine ⟨6,by decide,?_⟩
    simpa [VExact,lead,pivot,sixth_flag a.real_sq] using he
  exact ⟨4,by decide,pivot_of_small a h (by simpa [diff,cross,fourth_flag a.real_sq] using he)⟩

end
end BealWork.Cover
end

/- LocalFlags.lean -/
section
namespace BealWork.Cover
open OAI.NumberTheory.Beal BealWork.Triples
noncomputable section

variable {p : ℕ} [Fact p.Prime] {s i z : PadicAlgCl p} {J : Jet p} {n j : ℕ}

def proxAt (p n : ℕ) := proximity p (n.factorization p)
def slopeAt (p n : ℕ) := BealWork.Triples.slope p (n.factorization p) (rVal p n)
def ratioLocal (s i z : PadicAlgCl p) (j : ℕ) := diff s i z j / lead s i z j
def Ordinary (s i z : PadicAlgCl p) (n j : ℕ) :=
  lead s i z j ≠ 0 ∧ VBound p (ratioLocal s i z j) (proxAt p n)

lemma good_pivot (a : Axis s i) (h : Point i n z) (he : Ordinary s i z n j) :
    VExact p (lead s i z j) 0 ∧ VBound p (diff s i z j) (proxAt p n) := by
  have hv := he.2.mono (prox_value_bounds p (n.factorization p)).1
  have hp : 0 < ‖lead s i z j‖ := norm_pos_iff.mpr he.1
  have hw : ‖diff s i z j‖ ≤ ‖lead s i z j‖ := by
    simpa [VBound,ratioLocal,norm_div,div_le_iff₀ hp] using hv
  have ht := lead_max a h j
  rw [max_eq_left hw] at ht
  exact ⟨by simpa [VExact] using ht,by simpa [VBound,ratioLocal,norm_div,ht] using he.2⟩

theorem ordinary_exists (a : Axis s i) (h : Point i n z) :
    ∃ j : ℕ, j < 12 ∧ Ordinary s i z n j := by
  by_cases hm : 2 ≤ n.factorization p
  · obtain ⟨j,hj,hv⟩ := active_proximity a h hm
    have hd : VBound p (diff s i z j) (proxAt p n) := by rwa [VBound,diff_norm a]
    have hs := VExact.one.norm_lt hd (by exact (prox_active p 0 hm).1)
    rw [norm_one] at hs
    have hp := pivot_of_small a h hs
    exact ⟨j,hj,hp.ne,by simpa [ratioLocal] using hd.div hp⟩
  obtain ⟨j,hj,hp⟩ := pivot_exists a h
  have hd : VBound p (diff s i z j) 0 := by
    simpa [VBound] using (le_max_right _ _).trans_eq (lead_max a h j)
  exact ⟨j,hj,hp.ne,by simpa [ratioLocal,proxAt,proximity,hm] using hd.div hp⟩

theorem slope_guard (a : Axis s i) (hJ : Guard J s 0 0) (h : Point i n z)
    (hd : 4 ∣ n) (he : Ordinary s i z n j) :
    Guard J (ratioLocal s i z j) (proxAt p n) (slopeAt p n) := by
  obtain ⟨hu,hv⟩ := good_pivot a h he
  by_cases hm : 2 ≤ n.factorization p
  · have hc : 0 ≤ proxAt p n := (prox_value_bounds _ _).1
    have hq : 0 ≤ slopeAt p n := by
      unfold slopeAt
      have ht := prox_active p (rVal p n) hm
      linarith [ht.1,ht.2.1]
    have hs : slopeAt p n ≤ proxAt p n := slope_upper _ _ _
    have hx : VBound p (z-phase s i^j) (proxAt p n) := by
      rwa [VBound,diff_norm a] at hv
    have hk := active_root_guard a hJ h hm j (rVal p n) hx
    have hz : Guard J z 0 0 := by
      simpa using (hk.mono hc hq).add ((phase_guard a hJ).pow_unit j)
    have hp := (guard_coords a hJ hz le_rfl j).1
    have hf : Guard J (diff s i z j) (proxAt p n) (slopeAt p n) := by
      rw [diff_eq a]
      exact hk.mul_left (guard_factor a hJ j) hs
    exact hf.div_unit hp hu hs le_rfl (by simpa using hs)
  have hc : proxAt p n = 0 := by simp [proxAt,proximity,hm]
  have hs : slopeAt p n ≤ 0 := (slope_upper _ _ _).trans_eq hc
  have hz := inactive_guard a hJ h hd hm
  obtain ⟨hx,hy⟩ := guard_coords a hJ hz hs j
  rw [hc]
  exact hy.div_unit hx hu hs hs (by simp)

end
end BealWork.Cover
end

/- ChartLocal.lean -/
section
namespace BealWork.Cover
open OAI.NumberTheory.Beal
noncomputable section

def chartEntry (s i z : Ω) := (realEntry s i z + coordEntry s i z)/2
def baseLead (s i z : Ω) (j : ℕ) := pivot (flag (realEntry s i z) j) 1 (chartEntry s i z)
def baseDiff (s i z : Ω) (j : ℕ) := cross (flag (realEntry s i z) j) 1 (chartEntry s i z)
def baseSlope (s i z : Ω) (j : ℕ) := baseDiff s i z j / baseLead s i z j

variable {s i z : Ω} {n : ℕ}
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

lemma chart_image (a : Axis s i) (h : Point i n z) (σ : pointField s i z →+* K) :
    ∃ v w : K, Axis (σ (realEntry s i z)) v ∧ Point v n w ∧
      σ (chartEntry s i z) * plainX w = plainY (σ (realEntry s i z)) v w := by
  obtain ⟨τ,ht⟩ := extend_embedding _ σ
  have hs : τ s = σ (realEntry s i z) := ht (realEntry s i z)
  have hr : τ (cayley i z) = σ (coordEntry s i z) := ht (coordEntry s i z)
  refine ⟨τ i,τ z,hs ▸ a.map τ,h.map τ,?_⟩
  rw [chartEntry,map_div₀,map_add,map_ofNat,← hs,← hr,cayley_map,← (h.map τ).chart_eq,chart,plainX,plainY]
  exact div_mul_cancel₀ _ (h.map τ).add_one_ne

omit [IsAlgClosed K] in
lemma base_transport (σ : pointField s i z →+* K) {v w : K}
    (hc : σ (chartEntry s i z) * plainX w = plainY (σ (realEntry s i z)) v w) (j : ℕ) :
    σ (baseLead s i z j)*plainX w = lead (σ (realEntry s i z)) v w j ∧
    σ (baseDiff s i z j)*plainX w = diff (σ (realEntry s i z)) v w j := by
  unfold baseLead baseDiff lead diff pivot cross
  rw [← hc,← map_flag]
  simp only [BasisRow.map,map_sub,map_mul,map_one]
  constructor <;> ring

variable {p : ℕ} [Fact p.Prime]

lemma base_ratio (σ : pointField s i z →+* PadicAlgCl p) {v w : PadicAlgCl p}
    (hw : Point v n w)
    (hc : σ (chartEntry s i z) * plainX w = plainY (σ (realEntry s i z)) v w) (j : ℕ) :
    σ (baseSlope s i z j) = ratioLocal (σ (realEntry s i z)) v w j := by
  obtain ⟨hl,hd⟩ := base_transport σ hc j
  rw [baseSlope,map_div₀,ratioLocal,← hl,← hd,mul_div_mul_right _ _ (show plainX w ≠ 0 from hw.add_one_ne)]

lemma fit_transport (σ : pointField s i z →+* PadicAlgCl p) {v w : PadicAlgCl p}
    (hw : Point v n w)
    (hc : σ (chartEntry s i z) * plainX w = plainY (σ (realEntry s i z)) v w) (j : ℕ) :
    (baseLead s i z j ≠ 0 ∧ VBound p (σ (baseSlope s i z j)) (proxAt p n)) ↔
      Ordinary (σ (realEntry s i z)) v w n j := by
  rw [base_ratio σ hw hc,Ordinary,← (base_transport σ hc j).1,mul_ne_zero_iff,
    map_ne_zero_iff σ σ.injective,and_iff_left (show plainX w ≠ 0 from hw.add_one_ne)]

theorem fit_exists (a : Axis s i) (h : Point i n z) (σ : pointField s i z →+* PadicAlgCl p) :
    ∃ j : ℕ, j < 12 ∧ baseLead s i z j ≠ 0 ∧
      VBound p (σ (baseSlope s i z j)) (proxAt p n) := by
  obtain ⟨v,w,ha,hw,hc⟩ := chart_image a h σ
  obtain ⟨j,hj,he⟩ := ordinary_exists ha hw
  exact ⟨j,hj,(fit_transport σ hw hc j).mpr he⟩

theorem fit_derivative (a : Axis s i) (h : Point i n z) (hd : 4 ∣ n)
    (σ : pointField s i z →+* PadicAlgCl p) {j : ℕ}
    (hl : baseLead s i z j ≠ 0) (hc : VBound p (σ (baseSlope s i z j)) (proxAt p n))
    (J : Jet p) (hJ : VBound p (J.D (σ (realEntry s i z))) 0) :
    Guard J (σ (baseSlope s i z j)) (proxAt p n) (slopeAt p n) := by
  obtain ⟨v,w,ha,hw,he⟩ := chart_image a h σ
  have hg := (fit_transport σ hw he j).mp ⟨hl,hc⟩
  rw [base_ratio σ hw he]
  exact slope_guard ha (axis_guard ha.real_sq hJ) hw hd hg

end
end BealWork.Cover
end

/- RelativeFlags.lean -/
section
namespace BealWork.Cover
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real BealWork.Triples
noncomputable section

variable {s i z : Ω} {n : ℕ}

def AtPrime (s i z : Ω) (n : ℕ) (v : FinPlace (pointField s i z)) (j : ℕ) : Prop :=
  baseLead s i z j ≠ 0 ∧
  v.abv (baseSlope s i z j) ≤ (v.resPrime.val:ℝ)^(-proxAt v.resPrime.val n)

def LocalJet (s i z : Ω) (n : ℕ) (v : FinPlace (pointField s i z)) (j : ℕ) : Prop :=
  ∀ σ : pointField s i z →+* PadicAlgCl v.resPrime.val, (∀ x, ‖σ x‖ = v.abv x) →
    ∀ J : Jet v.resPrime.val, VBound v.resPrime.val (J.D (σ (realEntry s i z))) 0 →
      Guard J (σ (baseSlope s i z j)) (proxAt v.resPrime.val n) (slopeAt v.resPrime.val n)

theorem fixed_flags (a : Axis s i) (h : Point i n z) (hd : 4 ∣ n) :
    ∃ l : FinPlace (pointField s i z) → ℕ,
      (∀ v, l v < 12) ∧ (∀ v, AtPrime s i z n v (l v)) ∧ (∀ v, LocalJet s i z n v (l v)) := by
  have hv (v : FinPlace (pointField s i z)) : ∃ j, j < 12 ∧ AtPrime s i z n v j := by
    obtain ⟨j,hj,hl,hv⟩ := fit_exists a h v.embedding
    rw [VBound,FinPlace.norm_embedding] at hv
    exact ⟨j,hj,hl,hv⟩
  choose l hl ha using hv
  refine ⟨l,hl,ha,?_⟩
  intro v σ he J hJ
  apply fit_derivative a h hd σ (ha v).1 _ J hJ
  rw [VBound,he]
  exact (ha v).2

def rowLead (s i z : Ω) (m j : ℕ) :=
  pivot (flag (realEntry s i z) j) (reprX s i z m) (reprY s i z m)

lemma rowLead_eq (s i z : Ω) (m j : ℕ) :
    rowLead s i z m j = reprX s i z m * baseLead s i z j := by
  rw [rowLead,baseLead,pivot,pivot,reprY_eq,chartEntry]
  ring

lemma wedge_eq (s i z : Ω) (m j : ℕ) :
    wedge s i z m j = reprX s i z m * baseDiff s i z j := by
  rw [wedge,baseDiff,cross,reprY_eq,chartEntry]
  ring

lemma wedge_factored {j : ℕ} (hl : baseLead s i z j ≠ 0) (m : ℕ) :
    wedge s i z m j = rowLead s i z m j * baseSlope s i z j := by
  rw [wedge_eq,rowLead_eq,baseSlope,mul_assoc,mul_div_cancel₀ _ hl]

lemma row_decomposition {j : ℕ} (a : Axis s i) (hl : baseLead s i z j ≠ 0) (m : ℕ) :
    let b := flag (realEntry s i z) j
    let r := rowLead s i z m j
    let t := baseSlope s i z j
    reprX s i z m = r*(b.x + t*b.u) ∧ reprY s i z m = r*(b.y + t*b.v) := by
  dsimp only
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc,← wedge_factored hl]
  have ht := flag_det (entry_sq a z) j
  unfold BasisRow.det at ht
  unfold rowLead pivot wedge
  constructor
  · linear_combination -reprX s i z m * ht
  linear_combination -reprY s i z m * ht

lemma lead_le (a : Axis s i) (m j : ℕ) (v : FinPlace (pointField s i z)) :
    v.abv (rowLead s i z m j) ≤ max (v.abv (reprX s i z m)) (v.abv (reprY s i z m)) := by
  obtain ⟨_,_,hu,hv⟩ := integral_flag (int_sqrt (entry_sq a z)) j
  rw [rowLead,pivot,sub_eq_add_neg]
  apply (v.isNonarchimedean _ _).trans
  rw [v.abv.map_neg,map_mul,map_mul]
  exact max_le ((mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one ⟨_,hv⟩)).trans (le_max_left _ _))
    ((mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one ⟨_,hu⟩)).trans (le_max_right _ _))

theorem improved_all (a : Axis s i) (h : Point i n z)
    {l : FinPlace (pointField s i z) → ℕ} (hf : ∀ v, AtPrime s i z n v (l v)) (m : ℕ) :
    Improved s i z n m l := by
  intro v
  have hp : 0 < (v.resPrime.val:ℝ) := by exact_mod_cast v.resPrime.property.pos
  have hx : 0 < max (v.abv (reprX s i z m)) (v.abv (reprY s i z m)) :=
    lt_of_lt_of_le (v.abv.pos (reprX_ne h m s)) (le_max_left _ _)
  have hw := v.abv.pos (wedge_ne a h m (l v))
  have he : v.abv (wedge s i z m (l v)) ≤
      max (v.abv (reprX s i z m)) (v.abv (reprY s i z m)) *
        (v.resPrime.val:ℝ)^(-proxAt v.resPrime.val n) := by
    rw [wedge_factored (hf v).1,map_mul]
    exact mul_le_mul (lead_le a _ _ _) (hf v).2 (v.abv.nonneg _) hx.le
  apply (Real.log_le_log hw he).trans
  rw [Real.log_mul hx.ne' (by positivity),log_rpow hp,delta,neg_neg,neg_mul,sub_eq_add_neg]
  exact le_rfl

end
end BealWork.Cover
end
