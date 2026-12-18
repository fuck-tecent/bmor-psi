import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Patterns
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Disk

/-! Prime coordinates and element weights. Digits 1 through 22 are the
marked labels. Higher digits retain their classes for the source measure,
but do not occur in a coefficient. All factor multisets include repetitions. -/
open Finset Filter Topology Real
open scoped Classical
noncomputable section
namespace Disc35
open Grid UniqueFactorizationMonoid

def massN (I : Idl) : ℝ := I.absNorm
def ell (I : Idl) := log (massN I)
def logScale (X : ℕ) := log X / 64
def coord (X : ℕ) (I : Idl) := ell I / logScale X
def Rough (X : ℕ) (I : Idl) :=
  I ≠ 0 ∧ ∀ p : Idl, Prime p → p ∣ I → 3 < coord X p

theorem logScale_pos {X : ℕ} (hX : 1 < X) : 0 < logScale X :=
  div_pos (log_pos (by exact_mod_cast hX)) (by norm_num)

theorem logScale_top : Tendsto logScale atTop atTop :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0:ℝ) < 64)

theorem massN_pos {I : Idl} (h : I ≠ 0) : 0 < massN I := Nat.cast_pos.mpr (norm_pos h)

@[simp] theorem massN_one : massN 1 = 1 := by simp [massN]
@[simp] theorem massN_mul (I J : Idl) : massN (I*J) = massN I * massN J := by simp [massN]

theorem ell_pos {p : Idl} (hp : Prime p) : 0 < ell p :=
  log_pos (by unfold massN; exact_mod_cast prime_norm hp)

theorem coord_mul (X : ℕ) {I J : Idl} (hi : I ≠ 0) (hj : J ≠ 0) :
    coord X (I*J) = coord X I + coord X J := by
  rw [coord,ell,massN_mul,log_mul (massN_pos hi).ne' (massN_pos hj).ne',add_div]; rfl

theorem rough_iff {X : ℕ} {I : Idl} (hi : I ≠ 0) :
    Rough X I ↔ ∀ p ∈ normalizedFactors I, 3 < coord X p := by
  rw [Rough,and_iff_right hi]
  simp only [mem_normalizedFactors_iff hi,and_imp]

theorem coord_gt_iff {X : ℕ} (hX : 1 < X) {I : Idl} (hi : I ≠ 0) (a : ℝ) :
    a < coord X I ↔ exp (a*logScale X) < massN I := by
  rw [coord,lt_div_iff₀ (logScale_pos hX),ell,lt_log_iff_exp_lt (massN_pos hi)]

theorem coord_le_iff {X : ℕ} (hX : 1 < X) {I : Idl} (hi : I ≠ 0) (a : ℝ) :
    coord X I ≤ a ↔ massN I ≤ exp (a*logScale X) :=
  le_iff_le_iff_lt_iff_lt.mpr (coord_gt_iff hX hi a)

theorem cutoff_eq (X : ℕ) (hX : 1 < X) (a : ℝ) :
    exp (a*logScale X) = (X:ℝ)^(a/64) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < X by omega) : (0:ℝ) < X),logScale]
  congr 1; ring

def InBin (i : ℕ) (x : ℝ) : Prop := (left i:ℝ) < x ∧ x ≤ (right i:ℝ)

theorem bin_bounds (i : ℕ) : 3 ≤ left i ∧ right i ≤ 65 ∧ (i < 11 → right i ≤ 25) := by
  unfold right left width
  split_ifs <;> omega

theorem bin_order {i j : ℕ} (h : i < j) (hj : j < 14) : right i ≤ left j := by
  unfold right left width
  split_ifs <;> omega

theorem bin_cover {x : ℝ} (h : 3 < x) (hu : x ≤ 65) :
    ∃ i, i < 14 ∧ InBin i x := by
  have hs (n : ℕ) (hn : n < 14) (hx : x ≤ right n) : ∃ i, i < 14 ∧ InBin i x := by
    induction n with
    | zero => exact ⟨0,hn,by exact_mod_cast h,hx⟩
    | succ i ih =>
      by_cases hl : (left (i+1):ℝ) < x
      · exact ⟨_,hn,hl,hx⟩
      have eq : right i = left (i+1) := by unfold right left width; split_ifs <;> omega
      exact ih (by omega) (by rw [eq]; exact le_of_not_gt hl)
  exact hs 13 (by decide) (by norm_num [right,width,left]; exact hu)

def binOf (x : ℝ) := if h : ∃ i, i < 14 ∧ InBin i x then h.choose else 14

theorem binOf_eq {x : ℝ} {i : ℕ} (hi : i < 14) : binOf x = i ↔ InBin i x := by
  unfold binOf
  split
  · rename_i h
    obtain ⟨hj,h₁,h₂⟩ := h.choose_spec
    constructor
    · rintro rfl; exact ⟨h₁,h₂⟩
    rintro ⟨h₃,h₄⟩
    rcases lt_trichotomy h.choose i with ht|ht|ht
    · exact False.elim (h₃.not_ge (h₂.trans (Nat.cast_le.mpr (bin_order ht hi))))
    · exact ht
    exact False.elim (h₁.not_ge (h₄.trans (Nat.cast_le.mpr (bin_order ht hj))))
  rename_i h
  exact iff_of_false (by omega) fun h' => h ⟨i,hi,h'⟩

theorem binOf_lt {x : ℝ} (h : 3 < x) (hu : x ≤ 65) : binOf x < 14 := by
  obtain ⟨i,hi,he⟩ := bin_cover h hu
  rwa [(binOf_eq hi).mpr he]

def oddClass (p : Idl) : Bool := decide (cl p ≠ 1)
def label (X : ℕ) (p : Idl) := digit (binOf (coord X p)) (oddClass p)
def oddDigit (j : ℕ) : Bool := decide (j % 2 = 0)
def digitClass (j : ℕ) : Cl := if oddDigit j then cl ram else 1

@[simp] theorem forget_digit (i : ℕ) (o : Bool) : forget (digit i o) = i := by
  cases o <;> simp [forget,digit]
  omega

@[simp] theorem odd_digit (i : ℕ) (o : Bool) : oddDigit (digit i o) = o := by
  cases o
  · exact decide_eq_false (by unfold digit; rw [Bool.toNat_false]; omega)
  exact decide_eq_true (by unfold digit; rw [Bool.toNat_true]; omega)

theorem digit_expansion {j : ℕ} (hj : 0 < j) : digit (forget j) (oddDigit j) = j := by
  unfold digit forget oddDigit
  by_cases h : j % 2 = 0 <;> simp [h] <;> omega

@[simp] theorem label_class (X : ℕ) (p : Idl) : digitClass (label X p) = cl p := by
  simp only [digitClass,label,odd_digit,oddClass,decide_eq_true_eq]
  split
  · rename_i h; exact ((class_cases _).resolve_left h).symm
  · rename_i h; exact (not_not.mp h).symm

@[simp] theorem label_bin (X : ℕ) (p : Idl) : forget (label X p) = binOf (coord X p) :=
  forget_digit _ _

theorem label_pos (X : ℕ) (p : Idl) : 0 < label X p := Nat.succ_pos _

theorem label_eq_iff {X j : ℕ} {p : Idl} (hj : 0 < j) (hi : forget j < 14) :
    label X p = j ↔ InBin (forget j) (coord X p) ∧ cl p = digitClass j := by
  rw [← binOf_eq hi,← label_bin]
  refine ⟨fun h => ⟨congrArg forget h,(label_class X p).symm.trans (congrArg digitClass h)⟩,?_⟩
  rintro ⟨he,hc⟩
  have hd : oddClass p = oddDigit j := by
    rw [oddClass,hc,digitClass]; cases oddDigit j <;> simp [ram_nonprincipal]
  rw [label_bin] at he
  rw [label,he,hd,digit_expansion hj]

def countsOf (X : ℕ) (I : Idl) (j : ℕ) := ((normalizedFactors I).map (label X)).count j

namespace Weights

def part (s : Bool) (c : ℕ → ℕ) :=
  (Cert.terms.map fun r => if r.pos = s then r.weight * pattern c (decode r.code) else 0).sum

def cost (j : ℕ) := (Cert.auxiliary[j]?.getD (0,0)).1

def aux (c : ℕ → ℕ) := 1199 + ∑ i ∈ range 22, c (i+1) * cost (i+1)

def value (c : ℕ → ℕ) := ((part true c:ℝ) - part false c) / Cert.unit

def splitData (g : Prop) (w v : ℝ) (hp : 0 < v) : Signed.Data :=
  let n := max (-w) 0
  ⟨if g then max w 0 else 0, if g then 0 else max w 0,n,v,n^2/v,
    by split <;> simp,by split <;> simp,le_max_right _ _,hp.le,by positivity,
    (div_mul_cancel₀ _ hp.ne').symm⟩

theorem aux_pos (c : ℕ → ℕ) : 0 < aux c := Nat.add_pos_left (by decide : 0 < 1199) _

def vector (g : Prop) (c : ℕ → ℕ) : Signed.Data :=
  splitData g (value c) ((aux c:ℝ) / Cert.unit)
    (div_pos (Nat.cast_pos.mpr (aux_pos c)) (by norm_num [Cert.unit]))

def zero : Signed.Data :=
  ⟨0,0,0,0,0,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,by norm_num⟩

@[simp] theorem vector_W (g : Prop) (c : ℕ → ℕ) : (vector g c).W = value c := by
  simp only [Signed.Data.W,vector,splitData]
  split_ifs <;> simp only [zero_add, add_zero] <;> grind

@[simp] theorem vector_V (g : Prop) (c : ℕ → ℕ) :
    (vector g c).V = (aux c:ℝ) / Cert.unit := rfl

theorem term_digits {r : Cert.Term} (hr : r ∈ Cert.terms) :
    ∀ j ∈ decode r.code, 1 ≤ j ∧ j ≤ 22 := by
  have h : Cert.terms.all (fun r => (decode r.code).all fun j =>
    decide (1 ≤ j ∧ j ≤ 22)) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using List.all_eq_true.mp h r hr

theorem part_congr (s : Bool) {c d : ℕ → ℕ} (he : ∀ i, 1 ≤ i → i ≤ 22 → c i = d i) :
    part s c = part s d := by
  unfold part
  congr 1
  refine List.map_congr_left ?_
  intro r hr
  rw [pattern_congr (c:=c) (d:=d) (a:=decode r.code)
    (fun j hj => he j (term_digits hr j hj).1 (term_digits hr j hj).2)]

theorem vector_congr {g h : Prop} {c d : ℕ → ℕ} (hg : g ↔ h)
    (he : ∀ i, 1 ≤ i → i ≤ 22 → c i = d i) : vector g c = vector h d := by
  have hv : aux c = aux d := by
    unfold aux
    apply congrArg (1199 + ·)
    refine sum_congr rfl fun i hi => ?_
    rw [he (i+1) (by omega) (mem_range.mp hi)]
  have hw : value c = value d := by rw [value,value,part_congr true he,part_congr false he]
  simp only [vector,hv,hw,propext hg]

end Weights

/-- On a rough element take the positive part of W in the good or the
bad channel. The entire negative part is charged to N. The good support
lemma below the annular cutoff will show that it vanishes there. -/
def data_of_element (X : ℕ) (a : R) : Signed.Data :=
  if Rough X (prin a) then Weights.vector (Irreducible a) (countsOf X (prin a)) else Weights.zero

theorem element_W (X : ℕ) (a : R) :
    (data_of_element X a).W =
      if Rough X (prin a) then Weights.value (countsOf X (prin a)) else 0 := by
  unfold data_of_element
  split
  · exact Weights.vector_W _ _
  simp [Signed.Data.W,Weights.zero]

theorem element_V (X : ℕ) (a : R) :
    (data_of_element X a).V =
      if Rough X (prin a) then (Weights.aux (countsOf X (prin a)):ℝ) / Cert.unit else 0 := by
  unfold data_of_element
  split <;> rfl

end Disc35
end
