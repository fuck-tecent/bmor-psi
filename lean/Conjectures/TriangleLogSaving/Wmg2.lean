import Mathlib

-- The sequence is the first difference of a sum of localized profiles.
-- A narrow even tent is paired with an odd profile that is linear near zero.
noncomputable section
namespace TH
open Finset
open scoped Classical

abbrev Seq := ℕ → ℝ
def D (a : Seq) (N h x : ℕ) : ℝ :=
  ∑ j ∈ Ioc (x-h) (min x N), a j
def Energy (a : Seq) (N : ℕ) (B : ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
def Good (a : Seq) (N : ℕ) (B : ℝ) : Prop :=
  Energy a N B ∧ (∀ i ∈ Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Icc 1 N, a i) = 0
def A (a : Seq) (N h t : ℕ) : ℝ :=
  (∑ x ∈ Ico 1 t, D a N h x * D a N h (t-x)) / ((h:ℝ)*N)

def bump (d z : ℝ) : ℝ := max 0 (d/8 - |z|)
def ramp (d z : ℝ) : ℝ := max 0 (min z (5*d-3*z)) - max 0 (min (-z) (5*d+3*z))
structure Pulse where
  c : ℕ
  d : ℕ
  a : ℝ
  side : Bool

def ht (p : Pulse) (x : ℕ) : ℝ :=
  p.a * (if p.side then ramp (p.d:ℝ) ((x:ℝ)-p.c) else bump (p.d:ℝ) ((x:ℝ)-p.c))
def live (p : Pulse) (x : ℕ) : Prop := p.c < x + 2*p.d ∧ x ≤ p.c + 2*p.d
def slope (p : Pulse) (x : ℕ) : ℝ := ht p x - ht p (x-1)
def inc (p : Pulse) (h x : ℕ) : ℝ := ht p x - ht p (x-h)
def cv (f g : Seq) (t : ℕ) : ℝ := ∑ x ∈ Ico 1 t, f x * g (t-x)
def sheet {ι : Type} (s : Finset ι) (p : ι → Pulse) (x : ℕ) : ℝ := ∑ b ∈ s, slope (p b) x
def roof {ι : Type} (s : Finset ι) (p : ι → Pulse) (x : ℕ) : ℝ := ∑ b ∈ s, ht (p b) x

structure Layout {ι : Type} (N : ℕ) (s : Finset ι) (p : ι → Pulse) : Prop where
  box : ∀ b ∈ s, N/4 + 2*(p b).d ≤ (p b).c ∧ (p b).c + 2*(p b).d ≤ 3*N/4
  amp : ∀ b ∈ s, 6 * |(p b).a| ≤ 1
  sep : ∀ b ∈ s, ∀ b' ∈ s, ∀ x, live (p b) x → live (p b') x → b = b'

end TH
end

-- Support, height and Lipschitz estimates for the two profiles.
noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem clip_lip (d x y : ℝ) :
    |max 0 (min x (5*d-3*x)) - max 0 (min y (5*d-3*y))| ≤ 3*|x-y| := by
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  rw [sub_self,abs_zero]
  refine max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_))
  · linarith [abs_nonneg (x-y)]
  · rw [show 5*d-3*x-(5*d-3*y) = -(3*(x-y)) by ring,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]

private theorem ramp_lip (d x y : ℝ) :
    |ramp d x - ramp d y| ≤ 6*|x-y| := by
  have h₁ := clip_lip d x y
  have h₂ := clip_lip d (-x) (-y)
  rw [show -x- -y = -(x-y) by ring,abs_neg,mul_neg,mul_neg,sub_neg_eq_add,sub_neg_eq_add] at h₂
  rw [abs_le] at h₁ h₂
  unfold ramp
  rw [abs_le]
  constructor <;> linarith

private theorem bump_lip (d x y : ℝ) :
    |bump d x - bump d y| ≤ 6*|x-y| := by
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  rw [sub_self,abs_zero,sub_sub_sub_cancel_left]
  refine max_le (by positivity) ?_
  rw [abs_sub_comm]
  exact (abs_abs_sub_abs_le_abs_sub x y).trans (by linarith [abs_nonneg (x-y)])

private theorem clip_range {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    0 ≤ max 0 (min x (5*d-3*x)) ∧ max 0 (min x (5*d-3*x)) ≤ 2*d := by
  refine ⟨le_max_left _ _,max_le (by positivity) ?_⟩
  by_cases h : x ≤ 2*d
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

private theorem shapes {d : ℝ} (hd : 0 ≤ d) (x : ℝ) (b : Bool) :
    |if b then ramp d x else bump d x| ≤ 2*d := by
  have h₁ := clip_range hd x
  have h₂ := clip_range hd (-x)
  rw [mul_neg,sub_neg_eq_add] at h₂
  cases b
  · simp only [Bool.false_eq_true, ite_false,bump]
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by positivity) (by linarith [abs_nonneg x])
  · simp only [ite_true,ramp]
    rw [abs_le]
    constructor <;> linarith

private theorem vanish {d x : ℝ} (hd : 0 ≤ d) (h : x ≤ -2*d ∨ 2*d ≤ x) :
    bump d x = 0 ∧ ramp d x = 0 := by
  obtain ⟨h₁,h₂⟩ : min x (5*d-3*x) ≤ 0 ∧ min (-x) (5*d+3*x) ≤ 0 := by
    rcases h with h|h
    · exact ⟨(min_le_left _ _).trans (by linarith), (min_le_right _ _).trans (by linarith)⟩
    · exact ⟨(min_le_right _ _).trans (by linarith), (min_le_left _ _).trans (by linarith)⟩
  have hb : d/8 - |x| ≤ 0 := by
    rcases h with h|h <;> linarith [neg_le_abs x,le_abs_self x]
  simp [bump,ramp,max_eq_left hb,max_eq_left h₁,max_eq_left h₂]

theorem inside_ht {p : Pulse} {x : ℕ} (h : ht p x ≠ 0) :
    p.c < x + 2*p.d ∧ x < p.c + 2*p.d := by
  by_contra! hn
  have ho : (x:ℝ)-p.c ≤ -2*(p.d:ℝ) ∨ 2*(p.d:ℝ) ≤ (x:ℝ)-p.c := by
    by_cases he : p.c < x + 2*p.d
    · right
      have hc : (p.c:ℝ)+2*p.d ≤ x := by exact_mod_cast hn he
      linarith
    · left
      have hc : (x:ℝ)+2*p.d ≤ p.c := by exact_mod_cast not_lt.mp he
      linarith
  obtain ⟨ha,hb⟩ := vanish (Nat.cast_nonneg _) ho
  exact h (by simp [ht,ha,hb])

theorem live_ht {p : Pulse} {x : ℕ} (h : ht p x ≠ 0) : live p x :=
  ⟨(inside_ht h).1,(inside_ht h).2.le⟩

theorem live_slope {p : Pulse} {x : ℕ} (h : slope p x ≠ 0) : live p x := by
  by_cases ha : ht p x = 0
  · have hb := inside_ht (p:=p) (x:=x-1) (fun hz => h (by simp [slope,ha,hz]))
    unfold live
    omega
  exact live_ht ha

theorem inc_bound (p : Pulse) (h x : ℕ) :
    |inc p h x| ≤ 6*|p.a| * min (h:ℝ) p.d := by
  let F := fun z : ℝ => if p.side then ramp (p.d:ℝ) z else bump (p.d:ℝ) z
  let u := (x:ℝ)-p.c
  let v := ((x-h:ℕ):ℝ)-p.c
  have hu : |u-v| ≤ (h:ℝ) := by
    have h₁ : (x:ℝ) ≤ ((x-h:ℕ):ℝ) + h := by exact_mod_cast (show x ≤ x-h+h by omega)
    have h₂ : ((x-h:ℕ):ℝ) ≤ (x:ℝ) := by exact_mod_cast Nat.sub_le x h
    unfold u v
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) h]
  change |p.a * F u - p.a * F v| ≤ _
  rw [← mul_sub,abs_mul,mul_comm 6,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases le_total (h:ℝ) p.d with he|he
  · rw [min_eq_left he]
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 6))
    unfold F
    split <;> [exact ramp_lip _ _ _; exact bump_lip _ _ _]
  · rw [min_eq_right he]
    apply (abs_sub _ _).trans
    apply (add_le_add (shapes (Nat.cast_nonneg p.d) u p.side) (shapes (Nat.cast_nonneg p.d) v p.side)).trans
    linarith [Nat.cast_nonneg (α:=ℝ) p.d]

end TH
end

-- Interval sums telescope to differences of heights.
noncomputable section
namespace TH
open Finset
open scoped Classical

variable {ι : Type} {s : Finset ι} {p : ι → Pulse} {N : ℕ}

theorem sheet_eq (s : Finset ι) (p : ι → Pulse) (x : ℕ) :
    sheet s p x = roof s p x - roof s p (x-1) := by
  simp only [sheet,roof,slope,sum_sub_distrib]

theorem roof_zero (L : Layout N s p) : roof s p 0 = 0 := by
  apply sum_eq_zero
  intro b hb
  by_contra hn
  have hh := inside_ht hn
  have he := L.box b hb
  omega

theorem roof_end (L : Layout N s p) {x : ℕ} (hx : N ≤ x) : roof s p x = 0 := by
  apply sum_eq_zero
  intro b hb
  by_contra hn
  have hh := inside_ht hn
  have he := L.box b hb
  omega

theorem sheet_sum (L : Layout N s p) (t : ℕ) :
    (∑ j ∈ Icc 1 t, sheet s p j) = roof s p t := by
  induction t with
  | zero => simp [roof_zero L]
  | succ t ih =>
    have he : Icc 1 (t+1) = insert (t+1) (Icc 1 t) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by simp),ih,sheet_eq,Nat.add_sub_cancel]
    ring

theorem prefix_sheet (L : Layout N s p) (t : ℕ) :
    (∑ j ∈ Icc 1 (min N t), sheet s p j) = roof s p t := by
  rw [sheet_sum L]
  rcases le_total t N with h|h
  · rw [min_eq_right h]
  · rw [min_eq_left h, roof_end L le_rfl,roof_end L h]

theorem D_sheet (L : Layout N s p) (h x : ℕ) :
    D (sheet s p) N h x = roof s p x - roof s p (x-h) := by
  by_cases hle : x-h ≤ N
  · have hu : Icc 1 (min N x) = (Icc 1 (x-h)) ∪ (Ioc (x-h) (min x N)) := by
      ext i
      simp only [mem_Icc,mem_union,mem_Ioc]
      omega
    have hd : Disjoint (Icc 1 (x-h)) (Ioc (x-h) (min x N)) := by
      rw [disjoint_left]
      intro j hj hj'
      exact (not_lt_of_ge (mem_Icc.mp hj).2) (mem_Ioc.mp hj').1
    have hf := prefix_sheet L x
    rw [hu, sum_union hd, sheet_sum L] at hf
    unfold D
    exact eq_sub_of_add_eq' hf
  · rw [roof_end L (by omega : N ≤ x), roof_end L (by omega : N ≤ x-h), sub_self,D,
      Ioc_eq_empty_of_le (by omega),sum_empty]

theorem bounded_sheet (L : Layout N s p) {x : ℕ} (_hx : 1 ≤ x) :
    |sheet s p x| ≤ 1 := by
  by_cases h : ∃ b ∈ s, slope (p b) x ≠ 0
  · obtain ⟨b,hb,hx'⟩ := h
    have hl := live_slope hx'
    have ht' : sheet s p x = slope (p b) x := by
      apply sum_eq_single_of_mem b hb
      intro y hy hne
      by_contra hny
      exact hne (L.sep y hy b hb x (live_slope hny) hl)
    rw [ht']
    change |inc (p b) 1 x| ≤ _
    apply (inc_bound _ _ _).trans
    apply le_trans (mul_le_mul_of_nonneg_right (L.amp b hb) (by positivity))
    rw [one_mul,Nat.cast_one]
    exact min_le_left _ _
  · push Not at h
    unfold sheet
    rw [sum_eq_zero h]
    norm_num

theorem sheet_support (L : Layout N s p) {x : ℕ} (hx : x < N/4 ∨ 3*N/4 < x) :
    sheet s p x = 0 := by
  apply sum_eq_zero
  intro b hb
  by_contra hn
  have hh := live_slope hn
  have he := L.box b hb
  unfold live at hh
  omega

end TH
end

-- At most two profiles contribute to an interval sum.
noncomputable section
namespace TH
open Finset
open scoped Classical

def band (p : Pulse) (h : ℕ) : Finset ℕ :=
  Ioc (p.c-2*p.d) (p.c+2*p.d) ∪ Ioc (p.c-2*p.d+h) (p.c+2*p.d+h)

theorem band_card (p : Pulse) (h : ℕ) : (band p h).card ≤ 8*p.d := by
  apply (card_union_le _ _).trans
  rw [Nat.card_Ioc,Nat.card_Ioc]
  omega

theorem inc_in_band {p : Pulse} (hp : 2*p.d ≤ p.c) {h x : ℕ}
    (hh : inc p h x ≠ 0) : x ∈ band p h := by
  simp only [band,mem_union,mem_Ioc]
  by_cases he : ht p x = 0
  · have hn : ht p (x-h) ≠ 0 := fun hz => hh (by simp [inc,he,hz])
    have hl := live_ht hn
    unfold live at hl
    omega
  have hl := live_ht he
  unfold live at hl
  omega

theorem inc_energy {p : Pulse} (hp : 2*p.d ≤ p.c) (h : ℕ) (T : Finset ℕ) :
    (∑ x ∈ T, inc p h x ^ 2) ≤ 8 * (p.d:ℝ) * (6*|p.a| * min (h:ℝ) p.d)^2 := by
  calc
    _ = ∑ x ∈ T ∩ band p h, inc p h x ^ 2 := by
      symm
      apply sum_subset inter_subset_left
      intro x hx hb
      have hz : inc p h x = 0 := by
        by_contra hne
        exact hb (mem_inter.mpr ⟨hx,inc_in_band hp hne⟩)
      simp [hz]
    _ ≤ ∑ _x ∈ T ∩ band p h, (6*|p.a| * min (h:ℝ) p.d)^2 := by
      apply sum_le_sum
      intro x _
      exact sq_le_sq.mpr ((inc_bound p h x).trans (le_abs_self _))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (card_le_card inter_subset_right).trans (band_card p h)

variable {ι : Type} {s : Finset ι} {p : ι → Pulse} {N : ℕ}

theorem D_expand (L : Layout N s p) (h x : ℕ) :
    D (sheet s p) N h x = ∑ b ∈ s, inc (p b) h x := by
  simp only [D_sheet L, roof, inc, sum_sub_distrib]

theorem D_local_sq (L : Layout N s p) (h x : ℕ) :
    (D (sheet s p) N h x)^2 ≤ 2 * ∑ b ∈ s, inc (p b) h x ^ 2 := by
  let T := s.filter fun b => inc (p b) h x ≠ 0
  let B := fun y => s.filter fun b => ht (p b) y ≠ 0
  have hb (y : ℕ) : (B y).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    obtain ⟨hj,h₂⟩ := mem_filter.mp hj
    exact L.sep i hi j hj _ (live_ht h₁) (live_ht h₂)
  have hT : T ⊆ B x ∪ B (x-h) := by
    intro b hbt
    obtain ⟨hbs,hne⟩ := mem_filter.mp hbt
    simp only [mem_union,B,mem_filter,hbs,true_and]
    by_contra! hz
    exact hne (by simp [inc,hz.1,hz.2])
  have hc : (T.card : ℝ) ≤ 2 := by
    have ht' := (card_le_card hT).trans ((card_union_le _ _).trans (Nat.add_le_add (hb x) (hb (x-h))))
    exact_mod_cast ht'
  rw [D_expand L]
  calc
    _ = (∑ b ∈ T, inc (p b) h x)^2 := by
      congr 1
      symm
      apply sum_subset (filter_subset _ _)
      intro b hb' ht'
      by_contra hn
      exact ht' (mem_filter.mpr ⟨hb',hn⟩)
    _ ≤ (T.card : ℝ) * ∑ b ∈ T, inc (p b) h x ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      apply mul_le_mul hc _ (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

theorem D_energy (L : Layout N s p) (h : ℕ) :
    (∑ x ∈ Icc 1 (2*N), (D (sheet s p) N h x)^2) ≤
      ∑ b ∈ s, 16 * ((p b).d:ℝ) * (6*|(p b).a| * min (h:ℝ) (p b).d)^2 := by
  apply (sum_le_sum (s:=Icc 1 (2*N)) (fun x _ => D_local_sq L h x)).trans
  rw [← mul_sum,sum_comm,mul_sum]
  apply sum_le_sum
  intro b hb
  have hp := L.box b hb
  have ht' := inc_energy (p:=p b) (by omega) h (Icc 1 (2*N))
  exact (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end TH
end

-- A telescoping estimate for the sum over widths.
noncomputable section
namespace TH
open Finset
open scoped Classical

def harmonic (h d : ℝ) : ℝ := h*d/(h+d)

theorem harmonic_step {h d : ℝ} (hh : 0 < h) (hd : 0 < d) :
    (min h d)^2 / d ≤ 6 * (harmonic h (2*d) - harmonic h d) := by
  have he : harmonic h (2*d) - harmonic h d = d*h^2/((h+d)*(h+2*d)) := by
    unfold harmonic
    field_simp
    ring
  rw [he, ← mul_div_assoc,div_le_div_iff₀ hd (by positivity)]
  rcases le_total h d with hle|hle
  · rw [min_eq_left hle]
    calc
      _ ≤ h^2 * ((d+d)*(d+2*d)) := by gcongr
      _ = _ := by ring
  · rw [min_eq_right hle]
    calc
      _ ≤ d^2 * ((h+h)*(h+2*h)) := by gcongr
      _ = _ := by ring

theorem harmonic_le {h d : ℝ} (hh : 0 < h) (hd : 0 < d) :
    harmonic h d ≤ min h d := by
  rw [harmonic,le_min_iff,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> nlinarith [sq_nonneg d,sq_nonneg h]

theorem dyadic_sum {w : ℕ → ℕ} (m : ℕ) (hw : ∀ i, 0 < w i)
    (hw' : ∀ i, w (i+1) = 2*w i) {h : ℝ} (hh : 0 < h) :
    (∑ i ∈ range m, (min h (w i:ℝ))^2 / (w i:ℝ)) ≤ 6 * min h (w m:ℝ) := by
  let f := fun i : ℕ => harmonic h (w i)
  have hp (i : ℕ) : 0 < (w i:ℝ) := by exact_mod_cast hw i
  calc
    _ ≤ ∑ i ∈ range m, 6 * (f (i+1) - f i) := by
      apply sum_le_sum
      intro i _
      simp only [f, hw' i,Nat.cast_mul,Nat.cast_ofNat]
      exact harmonic_step hh (hp _)
    _ = 6*(f m-f 0) := by rw [← mul_sum,sum_range_sub]
    _ ≤ _ := by
      have hz : 0 ≤ f 0 := by
        have := hp 0
        unfold f harmonic
        positivity
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ hz).trans
        (harmonic_le hh (hp m))) (by norm_num)

end TH
end

-- One left profile per scale. Each location has its own signed right profiles
-- with amplitudes reduced by the square root of the number of locations.
noncomputable section
namespace TH
open Finset
open scoped Classical

def len (m : ℕ) : ℕ := 2^(12*m)
def width (m i : ℕ) : ℕ := 2^(8*m+i)
def unitW (m : ℕ) : ℕ := 2^(9*m)
def Z (m : ℕ) : ℝ := m * 2^(6*m)
def sign (b : Bool) : ℝ := if b then 1 else -1
def gap (m : ℕ) : ℕ := 128 * ((m+1) * unitW m)
def target (m r j : ℕ) : ℕ := len m + j*len m / (8*r)
def pos (m i : ℕ) : ℕ := 3*len m/8 + 32 * ((i+1)*unitW m)
def scale (m i : ℕ) : ℝ := Z m / (width m i : ℝ)
abbrev Signs := ℕ → ℕ → Bool
abbrev Addr := ℕ × ℕ
def places (m r : ℕ) : Finset Addr := range m ×ˢ range (r+1)
def waves (m r : ℕ) (s : Signs) (b : Addr) : Pulse :=
  if b.2 = 0 then ⟨pos m b.1,width m b.1,scale m b.1,false⟩
  else ⟨target m r (b.2-1) - pos m b.1,width m b.1,
    sign (s (b.2-1) b.1) * scale m b.1 / Real.sqrt r,true⟩

variable {m r i j : ℕ}

theorem len_pos (m : ℕ) : 0 < len m := by unfold len; positivity
theorem u_pos (m : ℕ) : 0 < unitW m := by unfold unitW; positivity
theorem width_pos (m i : ℕ) : 0 < width m i := by unfold width; positivity
theorem width_real (m i : ℕ) : (0:ℝ) < width m i := by exact_mod_cast width_pos m i
theorem width_succ (m i : ℕ) : width m (i+1) = 2*width m i := by
  rw [width,width,← Nat.add_assoc,pow_succ']
theorem width_top (hi : i < m) : width m i ≤ unitW m :=
  Nat.pow_le_pow_right (by decide) (show 8*m+i ≤ 9*m by omega)
theorem width_div (hm : 16 ≤ m) (i : ℕ) : 8 ∣ width m i :=
  pow_dvd_pow 2 (show 3 ≤ 8*m+i by omega)
theorem width_lt (hi : i < j) : 2*width m i ≤ width m j := by
  rw [← width_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)
theorem width_last (m : ℕ) : width m m = unitW m := by
  rw [width,unitW,show 8*m+m=9*m by omega]

theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
theorem Z_sq (m : ℕ) : Z m ^ 2 = (m:ℝ)^2 * len m := by
  rw [Z,mul_pow,← pow_mul,len,Nat.cast_pow,Nat.cast_ofNat,show 6*m*2=12*m by omega]

theorem room (hm : 16 ≤ m) (hr : r ≤ m) :
    gap m * (8*r) ≤ len m := by
  have h₁ : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have h₂ : r ≤ 2^m := by omega
  unfold gap unitW len
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 128 (Nat.mul_le_mul_right (2^(9*m)) h₁))
    (Nat.mul_le_mul_left 8 h₂)).trans
  calc
    _ = 2^10 * (2^m * 2^(9*m) * 2^m) := by ring
    _ ≤ _ := by
      rw [← pow_add,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem scale_small (hm : 16 ≤ m) (i : ℕ) : 6 * |scale m i| ≤ 1 := by
  have ha : 6*m*2^(6*m) ≤ width m i := by
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 6 ≤ 2^3 by norm_num)
      (Nat.lt_two_pow_self (n:=m)).le)).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (show 3+m+6*m ≤ 8*m+i by omega)
  have hp := width_real m i
  unfold scale Z
  rw [abs_of_nonneg (by positivity), ← mul_div_assoc, div_le_one hp, ← mul_assoc]
  exact_mod_cast ha

theorem waves_amp (hm : 16 ≤ m) (hr : 1 ≤ r) (s : Signs) (b : Addr) :
    6 * |(waves m r s b).a| ≤ 1 := by
  unfold waves
  split
  · exact scale_small hm _
  · simp only [abs_div,abs_mul,sign_abs,one_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hr' : (1:ℝ) ≤ Real.sqrt r := by
      rw [Real.le_sqrt (by norm_num) (by positivity),one_pow]
      exact_mod_cast hr
    rw [← mul_div_assoc,div_le_one (by linarith)]
    exact (scale_small hm _).trans hr'

theorem waves_width (m r : ℕ) (s : Signs) (b : Addr) :
    (waves m r s b).d = width m b.1 := by unfold waves; split <;> rfl

end TH
end

-- Distinct locations are separated by more than the span of a whole group.
noncomputable section
namespace TH
open Finset
open scoped Classical

variable {m r i j k l : ℕ}

theorem gap_small (hm : 16 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m) :
    8*gap m ≤ len m := by
  have ht := room hm hrm
  rw [mul_comm] at ht
  exact (Nat.mul_le_mul_right (gap m) (by omega : 8 ≤ 8*r)).trans ht

theorem target_bounds (hj : j < r) :
    len m ≤ target m r j ∧ 8 * target m r j ≤ 9 * len m := by
  have h := Nat.div_mul_le_self (j*len m) (8*r)
  have h₁ := h.trans (Nat.mul_le_mul_right _ hj.le)
  rw [← Nat.mul_assoc, mul_comm r] at h₁
  have h₂ := Nat.le_of_mul_le_mul_right h₁ (show 0 < r by omega)
  unfold target
  omega

theorem target_sep (hm : 16 ≤ m) (hr : r ≤ m) (hj : j < k) (hk : k < r) :
    target m r j + gap m ≤ target m r k := by
  unfold target
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 8*r),Nat.add_mul]
  apply (Nat.add_le_add (Nat.div_mul_le_self _ _) (room hm hr)).trans
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hj

theorem eq_target (hm : 16 ≤ m) (hr : r ≤ m) (hj : j < r) (hk : k < r)
    (h₁ : target m r j < target m r k + gap m) (h₂ : target m r k < target m r j + gap m) :
    j = k := by
  rcases lt_trichotomy j k with h|h|h
  · exact (not_lt_of_ge (target_sep hm hr h hk) h₂).elim
  · exact h
  · exact (not_lt_of_ge (target_sep hm hr h hj) h₁).elim

theorem pos_bounds (hi : i < m) :
    3*len m/8 + 32 * unitW m ≤ pos m i ∧
    4 * pos m i ≤ 4 * (3*len m/8) + gap m := by
  have h₁ := Nat.mul_le_mul_right (unitW m) (by omega : 1 ≤ i+1)
  have h₂ := Nat.mul_le_mul_right (unitW m) (by omega : i+1 ≤ m+1)
  rw [one_mul] at h₁
  unfold pos gap
  omega

theorem pos_sep (h : i < k) : pos m i + 32 * unitW m ≤ pos m k := by
  have he := Nat.mul_le_mul_right (unitW m) (show i+1+1 ≤ k+1 by omega)
  rw [Nat.succ_mul] at he
  unfold pos
  omega

theorem pos_eq (h₁ : pos m i < pos m k + 32*unitW m)
    (h₂ : pos m k < pos m i + 32*unitW m) : i = k := by
  rcases lt_trichotomy i k with h|h|h
  · exact (not_lt_of_ge (pos_sep h) h₂).elim
  · exact h
  · exact (not_lt_of_ge (pos_sep h) h₁).elim

theorem location_bounds (hm : 16 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m) (hi : i < m) :
    len m/4 + 2 * unitW m ≤ pos m i ∧
    2 * pos m i + 8 * unitW m < len m ∧
    (∀ j < r, len m < 2 * (target m r j - pos m i) - 8 * unitW m ∧
      target m r j - pos m i + 2 * unitW m ≤ 3 * len m / 4) := by
  have ht := gap_small hm hr hrm
  have hu := u_pos m
  have hp := pos_bounds hi
  refine ⟨by omega,by omega,?_⟩
  intro j hj
  have h := target_bounds (m:=m) hj
  omega

theorem waves_layout (hm : 16 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m) (s : Signs) :
    Layout (len m) (places m r) (waves m r s) := by
  constructor
  · rintro ⟨i,k⟩ hb
    simp [places] at hb
    have hp := location_bounds hm hr hrm hb.1
    have hw := width_top hb.1
    cases k with
    | zero => simp [waves]; omega
    | succ j =>
      have ht := hp.2.2 j (by omega)
      simp [waves]
      omega
  · exact fun b _ => waves_amp hm hr s b
  · rintro ⟨i,j⟩ hb ⟨k,l⟩ hc x hx hy
    simp [places] at hb hc
    have hp := location_bounds hm hr hrm hb.1
    have hq := location_bounds hm hr hrm hc.1
    have ha := width_top hb.1
    have hb' := width_top hc.1
    have hi := pos_bounds hb.1
    have hk := pos_bounds hc.1
    have hu := u_pos m
    cases j <;> cases l <;> simp [waves,live] at hx hy ⊢
    · exact pos_eq (m:=m) (by omega) (by omega)
    · rename_i l
      have := hq.2.2 l (by omega)
      omega
    · rename_i j
      have := hp.2.2 j (by omega)
      omega
    · rename_i j l
      have hj := hp.2.2 j (by omega)
      have hl := hq.2.2 l (by omega)
      have he := eq_target hm hrm (by omega : j < r) (by omega : l < r)
        (by omega) (by omega)
      subst l
      exact ⟨pos_eq (m:=m) (by omega) (by omega),rfl⟩

end TH
end

-- A single matched pair gives a linear function of the shift up to the scale
-- and vanishes when the shift is at least twice the scale.
noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem sum_centered (c w : ℕ) (h : ℝ) (hc : w ≤ c) :
    (∑ x ∈ Icc (c-w) (c+w), ((c:ℝ)-x-h)) = -(2*(w:ℝ)+1)*h := by
  let I := Icc (c-w) (c+w)
  have he : (∑ x ∈ I, ((c:ℝ)-x-h)) = ∑ x ∈ I, ((x:ℝ)-c-h) := by
    apply sum_bij (fun x _ => 2*c-x)
    · intro x hx
      have := mem_Icc.mp hx
      exact mem_Icc.mpr (by omega)
    · intro x hx y hy hxy
      have h₁ := mem_Icc.mp hx
      have h₂ := mem_Icc.mp hy
      omega
    · intro x hx
      have := mem_Icc.mp hx
      exact ⟨2*c-x,mem_Icc.mpr (by omega),by omega⟩
    · intro x hx
      have := mem_Icc.mp hx
      rw [Nat.cast_sub (by omega : x ≤ 2*c),Nat.cast_mul,Nat.cast_ofNat]
      ring
  have hb : (∑ x ∈ I, ((c:ℝ)-x-h)) + (∑ x ∈ I, ((x:ℝ)-c-h)) =
      (2*(w:ℝ)+1)*(-2*h) := by
    rw [← sum_add_distrib]
    have hc' : I.card = 2*w+1 := by rw [Nat.card_Icc]; omega
    calc
      _ = ∑ _x ∈ I, -2*h := by apply sum_congr rfl; intros; ring
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,hc',Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  change (∑ x ∈ I, ((c:ℝ)-x-h)) = _
  linarith

private theorem tent_moment (c w : ℕ) (h : ℝ) (hc : w ≤ c) :
    (∑ x ∈ Icc (c-w) (c+w), ((w:ℝ)-|(x:ℝ)-c|)*((c:ℝ)-x-h)) = -(w:ℝ)^2*h := by
  induction w with
  | zero => simp
  | succ w ih =>
    let F (x : ℕ) := (((w+1:ℕ):ℝ)-|(x:ℝ)-c|)*((c:ℝ)-x-h)
    have hs : (∑ x ∈ Icc (c-w) (c+w), F x) = ∑ x ∈ Icc (c-(w+1)) (c+(w+1)), F x := by
      apply sum_subset
      · intro x hx
        have := mem_Icc.mp hx
        exact mem_Icc.mpr (by omega)
      intro x hx hn
      simp only [mem_Icc] at hx hn
      have he : |(x:ℝ)-c| = ((w+1:ℕ):ℝ) := by
        rcases (show x+(w+1) = c ∨ c+(w+1) = x by omega) with h1|h2
        · have h1' : (x:ℝ) + ((w+1:ℕ):ℝ) = c := by exact_mod_cast h1
          rw [abs_of_nonpos (by linarith : (x:ℝ) - c ≤ 0)]
          linarith
        · have h2' : (c:ℝ) + ((w+1:ℕ):ℝ) = x := by exact_mod_cast h2
          rw [abs_of_nonneg (by linarith : 0 ≤ (x:ℝ) - c)]
          linarith
      simp [F,he]
    change (∑ x ∈ Icc (c-(w+1)) (c+(w+1)), F x) = _
    rw [← hs]
    have hw : w ≤ c := by omega
    calc
      _ = (∑ x ∈ Icc (c-w) (c+w), ((w:ℝ)-|(x:ℝ)-c|)*((c:ℝ)-x-h)) +
          ∑ x ∈ Icc (c-w) (c+w), ((c:ℝ)-x-h) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        unfold F
        rw [Nat.cast_add,Nat.cast_one]
        ring
      _ = _ := by rw [ih hw, sum_centered c w h hw,Nat.cast_add,Nat.cast_one]; ring

private theorem ramp_linear {d u : ℝ} (h₁ : -5*d ≤ 4*u) (h₂ : 4*u ≤ 5*d) :
    ramp d u = u := by
  rw [ramp,min_eq_left (show u ≤ 5*d-3*u by linarith),
    min_eq_left (show -u ≤ 5*d+3*u by linarith)]
  rcases le_total 0 u with hu|hu
  · rw [max_eq_right hu,max_eq_left (neg_nonpos.mpr hu),sub_zero]
  · rw [max_eq_left hu,max_eq_right (neg_nonneg.mpr hu),zero_sub,neg_neg]

private theorem ramp_left_zero {d u : ℝ} (h₁ : u ≤ 0) (h₂ : 5*d+3*u ≤ 0) :
    ramp d u = 0 := by
  rw [ramp,max_eq_left ((min_le_left _ _).trans h₁),
    max_eq_left ((min_le_right _ _).trans h₂),sub_self]

private theorem pair_arg {c b h x : ℕ} (hx : x < c+b-h) :
    ((c+b-h-x:ℕ):ℝ) - b = (c:ℝ) - x - h := by
  rw [Nat.cast_sub hx.le,Nat.cast_sub (show h ≤ c+b by omega),Nat.cast_add]
  ring

private theorem pair_window {c w x : ℕ} :
    |(x:ℝ)-c| ≤ w ↔ x ∈ Icc (c-w) (c+w) := by
  rw [abs_le,mem_Icc]
  constructor
  · intro h
    have h1 : c ≤ x + w := by exact_mod_cast (show (c:ℝ) ≤ x + (w:ℝ) by linarith)
    have h2 : x ≤ c + w := by exact_mod_cast (show (x:ℝ) ≤ c + (w:ℝ) by linarith)
    omega
  · intro h
    have h1 : (c:ℝ) ≤ x + (w:ℝ) := by exact_mod_cast (show c ≤ x+w by omega)
    have h2 : (x:ℝ) ≤ c + (w:ℝ) := by exact_mod_cast h.2
    constructor <;> linarith

theorem cv_pair {c b d h : ℕ} {a z : ℝ} (hw : 8 ∣ d) (hc : 2*d ≤ c) (hb : 2*d ≤ b)
    (hh : h ≤ d ∨ 2*d ≤ h) :
    cv (ht ⟨c,d,a,false⟩) (ht ⟨b,d,z,true⟩) (c+b-h) =
      if h ≤ d then -(a*z) * ((d:ℝ)/8)^2 * h else 0 := by
  obtain ⟨w,hw⟩ := hw
  have hd : (d:ℝ) = 8*w := by exact_mod_cast hw
  have hw' : (d:ℝ)/8 = w := by linarith
  simp only [cv,ht,Bool.false_eq_true,↓reduceIte,bump,hw']
  by_cases h0 : d = 0
  · have hw0 : w = 0 := by omega
    simp [hw0]
  by_cases hs : h ≤ d
  · rw [ite_eq_left hs]
    have hs' : (h:ℝ) ≤ d := by exact_mod_cast hs
    have hi : Icc (c-w) (c+w) ⊆ Ico 1 (c+b-h) := by
      intro x hx
      have := mem_Icc.mp hx
      exact mem_Ico.mpr (by omega)
    let f (x : ℕ) := a * max 0 ((w:ℝ)-|(x:ℝ)-c|) *
      (z * ramp d (((c+b-h-x:ℕ):ℝ)-b))
    have he : (∑ x ∈ Icc (c-w) (c+w), f x) = ∑ x ∈ Ico 1 (c+b-h), f x := by
      apply sum_subset hi
      intro x _ hn
      have hl : (w:ℝ) < |(x:ℝ)-c| := lt_of_not_ge (mt pair_window.mp hn)
      simp only [f,max_eq_left (sub_nonpos.mpr hl.le),mul_zero,zero_mul]
    change (∑ x ∈ Ico 1 (c+b-h), f x) = _
    rw [← he]
    calc
      _ = (a*z) * ∑ x ∈ Icc (c-w) (c+w), ((w:ℝ)-|(x:ℝ)-c|)*((c:ℝ)-x-h) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x hx
        have hx' := pair_window.mpr hx
        have hlt := (mem_Ico.mp (hi hx)).2
        obtain ⟨hl,hu⟩ := abs_le.mp hx'
        unfold f
        rw [max_eq_right (sub_nonneg.mpr hx'),pair_arg hlt,
          ramp_linear (by linarith) (by linarith)]
        ring
      _ = _ := by rw [tent_moment c w h (by omega)]; ring
  · rw [ite_eq_right hs]
    have hs' : 2*(d:ℝ) ≤ h := by exact_mod_cast hh.resolve_left hs
    apply sum_eq_zero
    intro x hx
    rcases le_total |(x:ℝ)-c| (w:ℝ) with hwx|hwx
    · obtain ⟨hl,hu⟩ := abs_le.mp hwx
      rw [pair_arg (mem_Ico.mp hx).2,ramp_left_zero (by linarith) (by linarith),
        mul_zero,mul_zero]
    · rw [max_eq_left (sub_nonpos.mpr hwx),mul_zero,zero_mul]

end TH
end

-- Convolving first differences yields a second difference of the convolution.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem cv_comm (f g : Seq) (t : ℕ) : cv f g t = cv g f t := by
  unfold cv
  apply sum_bij (fun x _ => t-x)
  · intro x hx
    have := mem_Ico.mp hx
    exact mem_Ico.mpr (by omega)
  · intro x hx y hy he
    have h₁ := mem_Ico.mp hx
    have h₂ := mem_Ico.mp hy
    omega
  · intro y hy
    have := mem_Ico.mp hy
    exact ⟨t-y,mem_Ico.mpr (by omega),by omega⟩
  · intro x hx
    have := mem_Ico.mp hx
    rw [show t-(t-x) = x by omega,mul_comm]

private theorem cv_shift_right (f : Seq) {g : Seq} (hg : g 0 = 0) (h t : ℕ) :
    cv f (fun x => g (x-h)) t = cv f g (t-h) := by
  unfold cv
  have he (x : ℕ) : t-x-h = t-h-x := by omega
  simp only [he]
  symm
  apply sum_subset
  · intro x hx
    have := mem_Ico.mp hx
    exact mem_Ico.mpr (by omega)
  · intro x hx hn
    rw [mem_Ico] at hx hn
    rw [show t-h-x = 0 by omega,hg,mul_zero]

theorem cv_diff {f : Seq} (hf : f 0 = 0) (h t : ℕ) :
    cv (fun x => f x - f (x-h)) (fun x => f x - f (x-h)) t =
      cv f f t - 2 * cv f f (t-h) + cv f f (t-2*h) := by
  let g : Seq := fun x => f (x-h)
  have hs (u : ℕ) : cv f g u = cv f f (u-h) := cv_shift_right f hf h u
  have he : cv g g t = cv f f (t-2*h) := by
    have hg : cv g g t = cv g f (t-h) := cv_shift_right g hf h t
    rw [hg,cv_comm g f,hs,show t-h-h = t-2*h by omega]
  calc
    _ = (cv f f t - cv g f t) - (cv f g t - cv g g t) := by
      simp only [cv,g,sub_mul,mul_sub,sum_sub_distrib]
    _ = _ := by rw [cv_comm g f,hs,he]; ring

end TH
end

-- Near the designated locations only the matching scale and location survive.
noncomputable section
namespace TH
open Finset
open scoped Classical
variable {m r i j k l h : ℕ}

theorem cv_contact {p q : Pulse} {t : ℕ} (hc : cv (ht p) (ht q) t ≠ 0) :
    ∃ x y : ℕ, x+y=t ∧ live p x ∧ live q y := by
  obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_sum_ne_zero hc
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hne
  exact ⟨x,t-x,Nat.add_sub_of_le (mem_Ico.mp hx).2.le,live_ht h₁,live_ht h₂⟩

theorem left_left (hm : 16 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m) (hi : i < m) (hk : k < m)
    (hh : h ≤ 2 * unitW m) (s : Signs) (j : ℕ) :
    cv (ht (waves m r s (i,0))) (ht (waves m r s (k,0))) (target m r j - h) = 0 := by
  by_contra hn
  obtain ⟨x,y,he,hx,hy⟩ := cv_contact hn
  have hp := (location_bounds hm hr hrm hi).2.1
  have hq := (location_bounds hm hr hrm hk).2.1
  have ha := width_top hi
  have hb := width_top hk
  simp [live,waves] at hx hy
  have hlow : len m ≤ target m r j := Nat.le_add_right _ _
  omega

theorem right_right (hm : 16 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m) (hi : i < m) (hk : k < m)
    {a b : ℕ} (ha : a < r) (hb : b < r) (hj : j < r) (s : Signs) :
    cv (ht (waves m r s (i,a+1))) (ht (waves m r s (k,b+1))) (target m r j - h) = 0 := by
  by_contra hn
  obtain ⟨x,y,he,hx,hy⟩ := cv_contact hn
  have hp := pos_bounds hi
  have hq := pos_bounds hk
  have hu := gap_small hm hr hrm
  have ha' := (target_bounds (m:=m) ha).1
  have hb' := (target_bounds (m:=m) hb).1
  have hj' := (target_bounds (m:=m) hj).2
  have hi' := width_top hi
  have hk' := width_top hk
  simp [live,waves] at hx hy
  omega

theorem cross_unique (hm : 16 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m) (hi : i < m) (hk : k < m)
    (hl : l < r) (hj : j < r) (hh : h ≤ 2 * unitW m) (s : Signs)
    (hn : cv (ht (waves m r s (i,0))) (ht (waves m r s (k,l+1))) (target m r j - h) ≠ 0) :
    i = k ∧ j = l := by
  obtain ⟨x,y,he,hx,hy⟩ := cv_contact hn
  have hp := pos_bounds hi
  have hq := pos_bounds hk
  have hu := gap_small hm hr hrm
  have hl' := (target_bounds (m:=m) hl).1
  have hj' := (target_bounds (m:=m) hj).1
  have hi' := width_top hi
  have hk' := width_top hk
  have hw := u_pos m
  simp [live,waves] at hx hy
  have ht := eq_target hm hrm hj hl (by omega) (by omega)
  subst l
  exact ⟨pos_eq (m:=m) (by omega) (by omega), rfl⟩

theorem cross_value (hm : 16 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m) (hi : i < m)
    (hj : j < r) (hstep : h ≤ width m i ∨ 2 * width m i ≤ h) (s : Signs) :
    cv (ht (waves m r s (i,0))) (ht (waves m r s (i,j+1))) (target m r j - h) =
      if h ≤ width m i then
        -(scale m i * (sign (s j i) * scale m i / Real.sqrt r)) *
          ((width m i:ℝ)/8)^2 * h else 0 := by
  have hp := location_bounds hm hr hrm hi
  have hq := hp.2.2 j hj
  have hu := width_top hi
  have ht := (target_bounds (m:=m) hj).1
  have he : pos m i + (target m r j - pos m i) = target m r j := by omega
  have ha := cv_pair (a:=scale m i) (z:=sign (s j i) * scale m i / Real.sqrt r)
    (width_div hm i) (by omega : 2*width m i ≤ pos m i)
    (by omega : 2*width m i ≤ target m r j - pos m i) hstep
  rw [he] at ha
  simpa only [waves,↓reduceIte,Nat.succ_ne_zero,Nat.add_sub_cancel] using ha

end TH
end

-- The second difference isolates exactly one scale. Its signed value is
-- m squared divided by sixteen times the square root of the number of locations.
noncomputable section
namespace TH
open Finset
open scoped Classical

def response (m r : ℕ) (s : Signs) (j h : ℕ) : ℝ :=
  2 * ∑ k ∈ range m, if h ≤ width m k then
    -(scale m k * (sign (s j k) * scale m k / Real.sqrt r)) *
      ((width m k:ℝ)/8)^2 * h else 0

private theorem response_exact {m r i : ℕ} (hr : 1 ≤ r) (hi : i < m)
    (s : Signs) (j : ℕ) :
    sign (s j i) * ((response m r s j 0 - 2 * response m r s j (width m i) +
      response m r s j (2*width m i)) / ((width m i:ℝ)*len m)) =
      (m:ℝ)^2 / 16 / Real.sqrt r := by
  let f (h k : ℕ) : ℝ := if h ≤ width m k then
    -(scale m k * (sign (s j k) * scale m k / Real.sqrt r)) *
      ((width m k:ℝ)/8)^2 * h else 0
  have h0 : response m r s j 0 = 0 := by simp [response]
  have hterm (k : ℕ) (_ : k ∈ range m) (hne : k ≠ i) :
      f (2*width m i) k - 2 * f (width m i) k = 0 := by
    rcases lt_or_gt_of_ne hne with hk|hk
    · have := width_lt (m := m) hk
      have hp := width_pos m k
      simp [f,show ¬ 2*width m i ≤ width m k by omega,show ¬ width m i ≤ width m k by omega]
    · have hh := width_lt (m := m) hk
      simp only [f,ite_eq_left hh,ite_eq_left (show width m i ≤ width m k by omega),
        Nat.cast_mul,Nat.cast_ofNat]
      ring
  have hsum : response m r s j 0 - 2 * response m r s j (width m i) +
      response m r s j (2*width m i) =
      2 * ∑ k ∈ range m, (f (2*width m i) k - 2 * f (width m i) k) := by
    rw [h0,sum_sub_distrib,← mul_sum]
    unfold response f
    ring
  rw [hsum,sum_eq_single_of_mem i (mem_range.mpr hi) hterm]
  have hw := width_pos m i
  have hw' := width_real m i
  have hL : (0:ℝ) < len m := by exact_mod_cast len_pos m
  have hr' : (0:ℝ) < Real.sqrt r := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  simp only [f,ite_eq_right (show ¬ 2*width m i ≤ width m i by omega),
    ite_eq_left (le_refl _),scale]
  field_simp
  ring_nf
  rw [sign_sq,Z_sq]
  ring

theorem response_estimate {m r i : ℕ} (hm : 16 ≤ m) (hr : 1 ≤ r)
    (hi : i < m) (s : Signs) (j : ℕ) :
    1/2304*Real.log (len m)^2 / Real.sqrt r ≤
      sign (s j i) * ((response m r s j 0 - 2 * response m r s j (width m i) +
        response m r s j (2*width m i)) / ((width m i:ℝ)*len m)) := by
  rw [response_exact hr hi s j]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl : 0 ≤ Real.log (len m) :=
    Real.log_nonneg (by exact_mod_cast (len_pos m))
  have hu : Real.log (len m) ≤ 12*(m:ℝ) := by
    rw [len,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
    have h₂ : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      linarith
    exact mul_le_of_le_one_right (by positivity) h₂
  nlinarith only [pow_le_pow_left₀ hl hu 2]

end TH
end

-- Expand the convolution. Each surviving match occurs in both orders.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem expand_cv {ι : Type} (s : Finset ι) (p : ι → Pulse) (t : ℕ) :
    cv (roof s p) (roof s p) t = ∑ b ∈ s, ∑ c ∈ s, cv (ht (p b)) (ht (p c)) t := by
  simp only [cv,roof,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]

private theorem split_places (m r : ℕ) (F : Addr → ℝ) :
    ∑ b ∈ places m r, F b = (∑ i ∈ range m, F (i,0)) +
      ∑ k ∈ range m, ∑ l ∈ range r, F (k,l+1) := by
  rw [places,sum_product,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [sum_range_succ', add_comm]

private theorem matched {m r j : ℕ} (F : Addr → Addr → ℝ) (hj : j < r)
    (symm : ∀ a b, F a b = F b a)
    (hl : ∀ i < m, ∀ k < m, F (i,0) (k,0) = 0)
    (hr : ∀ i < m, ∀ k < m, ∀ a < r, ∀ b < r, F (i,a+1) (k,b+1) = 0)
    (hc : ∀ i < m, ∀ k < m, ∀ l < r, F (i,0) (k,l+1) ≠ 0 → i = k ∧ j = l) :
    (∑ a ∈ places m r, ∑ b ∈ places m r, F a b) =
      2 * ∑ i ∈ range m, F (i,0) (i,j+1) := by
  have hcross (i : ℕ) (hi : i ∈ range m) :
      (∑ k ∈ range m, ∑ l ∈ range r, F (i,0) (k,l+1)) = F (i,0) (i,j+1) := by
    rw [sum_eq_single_of_mem i hi]
    · apply sum_eq_single_of_mem j (mem_range.mpr hj)
      intro l hl' hne
      by_contra hn
      exact hne (hc i (mem_range.mp hi) i (mem_range.mp hi) l (mem_range.mp hl') hn).2.symm
    · intro k hk hne
      apply sum_eq_zero
      intro l hl'
      by_contra hn
      exact hne (hc i (mem_range.mp hi) k (mem_range.mp hk) l (mem_range.mp hl') hn).1.symm
  rw [split_places,two_mul]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [split_places,hcross i hi,
      sum_eq_zero (s:=range m) (f:=fun k => F (i,0) (k,0))
        (fun k hk => hl _ (mem_range.mp hi) k (mem_range.mp hk)),zero_add]
  calc
    _ = ∑ k ∈ range m, ∑ i ∈ range m, ∑ l ∈ range r, F (i,0) (k,l+1) := by
      apply sum_congr rfl
      intro k hk
      rw [sum_comm (s:=range m) (t:=range r)]
      apply sum_congr rfl
      intro l hl'
      rw [split_places]
      have hz : (∑ a ∈ range m, ∑ b ∈ range r, F (k,l+1) (a,b+1)) = 0 :=
        sum_eq_zero fun a ha => sum_eq_zero fun b hb =>
          hr k (mem_range.mp hk) a (mem_range.mp ha) l (mem_range.mp hl') b (mem_range.mp hb)
      rw [hz,add_zero]
      exact sum_congr rfl fun _ _ => symm _ _
    _ = _ := by rw [sum_comm]; exact sum_congr rfl hcross

theorem roof_value {m r j h : ℕ} (hm : 16 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m)
    (hj : j < r) (hh : h ≤ 2 * unitW m)
    (hstep : ∀ i < m, h ≤ width m i ∨ 2 * width m i ≤ h) (s : Signs) :
    cv (roof (places m r) (waves m r s)) (roof (places m r) (waves m r s)) (target m r j - h) =
      response m r s j h := by
  rw [expand_cv]
  let F := fun a b => cv (ht (waves m r s a)) (ht (waves m r s b)) (target m r j - h)
  have he := matched (m:=m) F hj (fun _ _ => cv_comm _ _ _)
    (fun _ hi _ hk => left_left hm hr hrm hi hk hh s j)
    (fun _ hi _ hk _ ha _ hb => right_right hm hr hrm hi hk ha hb hj s)
    (fun _ hi _ hk _ hl => cross_unique hm hr hrm hi hk hl hj hh s)
  exact he.trans (congrArg (fun z : ℝ => 2*z) (sum_congr rfl fun i hi =>
    cross_value hm hr hrm (mem_range.mp hi) hj (hstep i (mem_range.mp hi)) s))

end TH
end

-- The sum of the squared amplitudes on the right equals that on the left.
noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem wave_squares {r : ℕ} (hr : 1 ≤ r) (s : Signs) (m i : ℕ) :
    (∑ k ∈ range (r+1), (waves m r s (i,k)).a ^ 2) = 2 * (scale m i)^2 := by
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  have he (j : ℕ) : (waves m r s (i,j+1)).a^2 = (scale m i)^2 / r := by
    simp only [waves, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, div_pow, mul_pow,
      sign_sq, one_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [sum_range_succ']
  simp only [he,sum_const,card_range,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hr']
  simp only [waves, ↓reduceIte]
  ring

private theorem wave_fiber {r : ℕ} (hr : 1 ≤ r) (s : Signs) (m i h : ℕ) :
    (∑ k ∈ range (r+1), 16 * ((waves m r s (i,k)).d:ℝ) *
      (6*|(waves m r s (i,k)).a| * min (h:ℝ) (waves m r s (i,k)).d)^2) =
    1152 * Z m^2 * ((min (h:ℝ) (width m i))^2 / (width m i:ℝ)) := by
  simp only [waves_width, mul_pow, sq_abs]
  rw [← mul_sum, ← sum_mul, ← mul_sum, wave_squares hr, scale]
  have hp := width_real m i
  field_simp
  ring

private theorem wave_raw {m r h : ℕ} (hr : 1 ≤ r) (s : Signs)
    (L : Layout (len m) (places m r) (waves m r s)) (hh : 1 ≤ h) :
    (∑ x ∈ Icc 1 (2*len m), (D (sheet (places m r) (waves m r s)) (len m) h x)^2) ≤
      6912 * (len m:ℝ) * ((m:ℝ)^2 * min (h:ℝ) (unitW m)) := by
  have hh' : (0:ℝ) < h := by exact_mod_cast Nat.lt_of_succ_le hh
  have hd := dyadic_sum m (width_pos m) (width_succ m) hh'
  rw [width_last] at hd
  refine (D_energy L h).trans ?_
  rw [places, sum_product]
  simp_rw [wave_fiber hr]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1152 * Z m^2)).trans_eq ?_
  rw [Z_sq]
  ring

private theorem wave_size {m : ℕ} (hm : 16 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    nlinarith [Nat.mul_le_mul_right n hn]

private theorem wave_log2 : 1/2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  linarith

private theorem wave_absorb {m h : ℕ} (hm : 16 ≤ m) (hh : 1 ≤ h) (hn : h ≤ len m) :
    (m:ℝ)^2 * min (h:ℝ) (unitW m) ≤ 4*h*Real.log (2*(len m:ℝ)/h)^2 := by
  have hh' : (0:ℝ) < h := by exact_mod_cast Nat.lt_of_succ_le hh
  by_cases hsmall : h ≤ 2^(10*m)
  · have ha : 2^(2*m)*h ≤ 2*len m := by
      apply (Nat.mul_le_mul_left _ hsmall).trans
      rw [← pow_add,show 2*m+10*m=12*m by omega]
      unfold len
      omega
    have hb := Real.log_le_log (by positivity : (0:ℝ) < 2^(2*m))
      ((le_div_iff₀ hh').mpr (show (2:ℝ)^(2*m) * h ≤ 2*len m by exact_mod_cast ha))
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hb
    have hc : (m:ℝ) ≤ Real.log (2*(len m:ℝ)/h) := by
      apply le_trans _ hb
      nlinarith [wave_log2, (Nat.cast_nonneg (α:=ℝ) m)]
    rw [mul_right_comm (4:ℝ)]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hc 2).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (min_le_left _ _)
      (by positivity) (by positivity)
  · have ha : (m:ℝ)^2 * unitW m ≤ h := by
      have hx : m^2 * unitW m ≤ h := by
        apply le_trans _ (not_le.mp hsmall).le
        apply (Nat.mul_le_mul_right _ (wave_size hm)).trans
        rw [unitW,← pow_add,show m+9*m=10*m by omega]
      exact_mod_cast hx
    have hb : (2:ℝ) ≤ 2*(len m:ℝ)/h := by
      rw [le_div_iff₀ hh']
      exact_mod_cast Nat.mul_le_mul_left 2 hn
    have hc := wave_log2.trans (Real.log_le_log (by norm_num) hb)
    calc
      _ ≤ (m:ℝ)^2 * unitW m :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
      _ ≤ h := ha
      _ = 4*h*((1:ℝ)/2)^2 := by ring
      _ ≤ _ := by gcongr

theorem waves_energy {m r : ℕ} (hm : 16 ≤ m) (hr : 1 ≤ r) (s : Signs)
    (L : Layout (len m) (places m r) (waves m r s)) :
    Energy (sheet (places m r) (waves m r s)) (len m) 100000 := by
  intro h hh hn
  refine (wave_raw hr s L hh).trans ?_
  calc
    _ ≤ 6912*(len m:ℝ)*(4*h*Real.log (2*(len m:ℝ)/h)^2) :=
      mul_le_mul_of_nonneg_left (wave_absorb hm hh hn) (by positivity)
    _ = 27648*h*(len m:ℝ)*Real.log (2*(len m:ℝ)/h)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

end TH
end

-- The same sequence realizes every prescribed sign simultaneously.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem realize {m r i j : ℕ} (hm : 16 ≤ m) (hr : 1 ≤ r) (hrm : r ≤ m)
    (hi : i < m) (hj : j < r) (s : Signs) :
    1/2304*Real.log (len m)^2 / Real.sqrt r ≤
      sign (s j i) * A (sheet (places m r) (waves m r s)) (len m) (width m i) (target m r j) := by
  have L := waves_layout hm hr hrm s
  have he := cv_diff (roof_zero L) (width m i) (target m r j)
  have h₁ : ∀ k < m, width m i ≤ width m k ∨ 2*width m k ≤ width m i := by
    intro k _
    rcases lt_trichotomy i k with h|h|h
    · have := width_lt (m:=m) h
      omega
    · rw [h]; exact Or.inl le_rfl
    · exact Or.inr (width_lt h)
  have h₂ : ∀ k < m, 2*width m i ≤ width m k ∨ 2*width m k ≤ 2*width m i := by
    intro k _
    rcases lt_trichotomy i k with h|h|h
    · exact Or.inl (width_lt h)
    · rw [h]; exact Or.inr le_rfl
    · have := width_lt (m:=m) h
      omega
  have hu := width_top hi
  have h₀ := roof_value hm hr hrm hj (h:=0) (by omega) (fun _ _ => Or.inl (by omega)) s
  rw [Nat.sub_zero] at h₀
  rw [h₀,roof_value hm hr hrm hj (by omega) h₁ s,roof_value hm hr hrm hj (by omega) h₂ s] at he
  have hd : D (sheet (places m r) (waves m r s)) (len m) (width m i) =
      fun x => roof (places m r) (waves m r s) x - roof (places m r) (waves m r s) (x-width m i) :=
    funext (D_sheet L (width m i))
  unfold A
  rw [hd]
  unfold cv at he
  rw [he]
  exact response_estimate hm hr hi s j

theorem prescribe :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
    let N : ℕ := 2^(12*m)
    ∀ l : ℕ, let r : ℕ := 2^l
    r ≤ m → ∀ s : Signs, ∃ a : Seq, Good a N B ∧
      (∀ i ∈ Icc 1 N, i < N/4 ∨ 3*N/4 < i → a i = 0) ∧
      ∀ j < r, ∀ i < m, c*Real.log N^2/Real.sqrt r ≤
        (if s j i then (1:ℝ) else -1)*A a N (2^(8*m+i)) (N+j*N/(8*r)) := by
  refine ⟨100000,1/2304,by norm_num,by norm_num,16,by norm_num,?_⟩
  intro m hm N l r hrm s
  have hr : 1 ≤ r := Nat.one_le_pow _ _ (by decide)
  have L := waves_layout hm hr hrm s
  refine ⟨sheet (places m r) (waves m r s),
    ⟨waves_energy hm hr s L,fun _ hi => bounded_sheet L (mem_Icc.mp hi).1,?_⟩,
    fun _ _ hi => sheet_support L hi, fun j hj i hi => realize hm hr hrm hi hj s⟩
  exact (sheet_sum L N).trans (roof_end L (le_refl N))

end TH
end

theorem Conjectures.TriangleLogSaving.Wmg2 : (open scoped Classical in
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let Good := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  Energy a N B ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0
let A := fun (a : ℕ → ℝ) (N h t : ℕ) =>
  (∑ x ∈ Finset.Ico 1 t, D a N h x * D a N h (t-x)) / ((h:ℝ)*N)
∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
let N : ℕ := 2^(12*m)
∀ l : ℕ, let r : ℕ := 2^l
r ≤ m → ∀ s : ℕ → ℕ → Bool, ∃ a : ℕ → ℝ, Good a N B ∧
 (∀ i ∈ Finset.Icc 1 N, i < N/4 ∨ 3*N/4 < i → a i = 0) ∧
 ∀ j < r, ∀ i < m, c*Real.log N^2/Real.sqrt r ≤
 (if s j i then (1:ℝ) else -1)*A a N (2^(8*m+i)) (N+j*N/(8*r))) := by
  exact TH.prescribe
