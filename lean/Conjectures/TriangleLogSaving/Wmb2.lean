import Mathlib

-- First differences of tents give a bounded profile with a large triangular sum.
-- We use first differences of triangular tents at several dyadic widths.
noncomputable section
namespace TH
open Finset
open scoped Classical

abbrev Seq := ℕ → ℝ
def S (a : Seq) (N t : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 (min N t), a i * ∑ j ∈ Icc 1 (min N (t-i)), a j
def D (a : Seq) (N h x : ℕ) : ℝ :=
  ∑ j ∈ Ioc (x-h) (min x N), a j
def Energy (a : Seq) (N : ℕ) (B : ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
def Good (a : Seq) (N : ℕ) (B : ℝ) : Prop :=
  Energy a N B ∧ (∀ i ∈ Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Icc 1 N, a i) = 0

def z (q : ℝ) (U : Finset ℕ) (i : ℕ) : ℝ := if i ∈ U then q-1 else -1
def size (q : ℕ) := q * ⌈Real.exp q / q⌉₊
def mass (a : Seq) (t : ℕ) := ∑ i ∈ Icc 1 t, a i
end TH
end

-- Choose the legal length by rounding the logarithm of the desired size up.
noncomputable section
namespace TH
open Finset
open scoped Classical

structure Pulse where
  c : ℕ
  w : ℕ
  a : ℝ

def ht (p : Pulse) (x : ℕ) : ℝ := p.a * ((p.w - Nat.dist p.c x : ℕ) : ℝ)
def slope (p : Pulse) (x : ℕ) : ℝ := ht p x - ht p (x-1)
def live (p : Pulse) (x : ℕ) : Prop := p.c < x + p.w ∧ x ≤ p.c + p.w

def sheet {ι : Type} (s : Finset ι) (p : ι → Pulse) (x : ℕ) : ℝ :=
  ∑ b ∈ s, slope (p b) x
def roof {ι : Type} (s : Finset ι) (p : ι → Pulse) (x : ℕ) : ℝ :=
  ∑ b ∈ s, ht (p b) x
structure Layout {ι : Type} (N : ℕ) (s : Finset ι) (p : ι → Pulse) : Prop where
  box : ∀ b ∈ s, (p b).w ≤ (p b).c ∧ (p b).c + (p b).w ≤ N
  amp : ∀ b ∈ s, 0 ≤ (p b).a ∧ (p b).a ≤ 1
  sep : ∀ b ∈ s, ∀ b' ∈ s, ∀ x, live (p b) x → live (p b') x → b = b'

end TH
end

-- Telescoping and pointwise control for disjoint tents.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem live_ht {p : Pulse} {x : ℕ} (h : ht p x ≠ 0) : live p x := by
  have h' : p.w - Nat.dist p.c x ≠ 0 := fun h0 => h (by simp [ht,h0])
  unfold Nat.dist at h'
  unfold live
  omega

theorem live_slope {p : Pulse} {x : ℕ} (h : slope p x ≠ 0) : live p x := by
  by_contra hn
  have ha : p.w - Nat.dist p.c x = 0 := by unfold live at hn; unfold Nat.dist; omega
  have hb : p.w - Nat.dist p.c (x-1) = 0 := by unfold live at hn; unfold Nat.dist; omega
  exact h (by simp [slope,ht,ha,hb])

theorem slope_up {p : Pulse} {x : ℕ} (hx : 1 ≤ x)
    (h1 : p.c < x+p.w) (h2 : x ≤ p.c) : slope p x = p.a := by
  have he : p.w - Nat.dist p.c x = p.w - Nat.dist p.c (x-1) + 1 := by
    unfold Nat.dist
    omega
  rw [slope,ht,ht,he,Nat.cast_add,Nat.cast_one]
  ring

theorem slope_down {p : Pulse} {x : ℕ}
    (h1 : p.c < x) (h2 : x ≤ p.c+p.w) : slope p x = -p.a := by
  have he : p.w - Nat.dist p.c (x-1) = p.w - Nat.dist p.c x + 1 := by
    unfold Nat.dist
    omega
  rw [slope,ht,ht,he,Nat.cast_add,Nat.cast_one]
  ring

variable {ι : Type} {s : Finset ι} {p : ι → Pulse} {N : ℕ}

theorem sheet_eq (s : Finset ι) (p : ι → Pulse) (x : ℕ) :
    sheet s p x = roof s p x - roof s p (x-1) := by
  simp only [sheet,roof,slope,sum_sub_distrib]

theorem roof_zero (L : Layout N s p) : roof s p 0 = 0 := by
  apply sum_eq_zero
  intro b hb
  simp [ht,Nat.dist_zero_right,Nat.sub_eq_zero_of_le (L.box b hb).1]

theorem roof_end (L : Layout N s p) {x : ℕ} (hx : N ≤ x) : roof s p x = 0 := by
  apply sum_eq_zero
  intro b hb
  have hb' := (L.box b hb).2
  have hz : (p b).w - Nat.dist (p b).c x = 0 := by unfold Nat.dist; omega
  simp [ht,hz]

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

theorem bounded_sheet (L : Layout N s p) {x : ℕ} (hx : 1 ≤ x) :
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
    have hm := L.amp b hb
    rcases le_or_gt x (p b).c with hc|hc
    · rw [slope_up hx hl.1 hc, abs_of_nonneg hm.1]
      exact hm.2
    · rw [slope_down hc hl.2, abs_neg, abs_of_nonneg hm.1]
      exact hm.2
  · push Not at h
    unfold sheet
    rw [sum_eq_zero h]
    norm_num

end TH
end

-- At most two tents can affect a given interval sum.
noncomputable section
namespace TH
open Finset
open scoped Classical

def band (p : Pulse) (h : ℕ) : Finset ℕ :=
  Ioc (p.c-p.w) (p.c+p.w) ∪ Ioc (p.c-p.w+h) (p.c+p.w+h)

theorem band_card (p : Pulse) (h : ℕ) : (band p h).card ≤ 4*p.w := by
  apply (card_union_le _ _).trans
  rw [Nat.card_Ioc,Nat.card_Ioc]
  omega

def inc (p : Pulse) (h x : ℕ) := ht p x - ht p (x-h)

theorem inc_in_band {p : Pulse} (hp : p.w ≤ p.c) {h x : ℕ}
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

theorem inc_bound {p : Pulse} (ha : 0 ≤ p.a) (h x : ℕ) :
    |inc p h x| ≤ p.a * (min (h:ℝ) p.w) := by
  let u := p.w - Nat.dist p.c x
  let v := p.w - Nat.dist p.c (x-h)
  have he : inc p h x = p.a * ((u:ℝ)-(v:ℝ)) := by
    rw [mul_sub]
    rfl
  rw [he,abs_mul,abs_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  have h₁ : u ≤ h+v := by unfold u v Nat.dist; omega
  have h₂ : v ≤ h+u := by unfold u v Nat.dist; omega
  have h₃ : u ≤ p.w := Nat.sub_le _ _
  have h₄ : v ≤ p.w := Nat.sub_le _ _
  have a₁ : (u:ℝ) ≤ h+(v:ℝ) := by exact_mod_cast h₁
  have a₂ : (v:ℝ) ≤ h+(u:ℝ) := by exact_mod_cast h₂
  have a₃ : (u:ℝ) ≤ p.w := by exact_mod_cast h₃
  have a₄ : (v:ℝ) ≤ p.w := by exact_mod_cast h₄
  have h₅ : 0 ≤ (u:ℝ) := Nat.cast_nonneg _
  have h₆ : 0 ≤ (v:ℝ) := Nat.cast_nonneg _
  rw [le_min_iff,abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem inc_energy {p : Pulse} (hp : p.w ≤ p.c) (ha : 0 ≤ p.a) (h : ℕ) (T : Finset ℕ) :
    (∑ x ∈ T, inc p h x ^ 2) ≤ 4 * (p.w:ℝ) * (p.a * min (h:ℝ) p.w)^2 := by
  calc
    _ = ∑ x ∈ T ∩ band p h, inc p h x ^ 2 := by
      symm
      apply sum_subset inter_subset_left
      intro x hx hb
      have hz : inc p h x = 0 := by
        by_contra hne
        exact hb (mem_inter.mpr ⟨hx,inc_in_band hp hne⟩)
      simp [hz]
    _ ≤ ∑ _x ∈ T ∩ band p h, (p.a * min (h:ℝ) p.w)^2 := by
      apply sum_le_sum
      intro x _
      exact sq_le_sq.mpr ((inc_bound ha h x).trans (le_abs_self _))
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
      ∑ b ∈ s, 8 * ((p b).w:ℝ) * ((p b).a * min (h:ℝ) (p b).w)^2 := by
  apply (sum_le_sum (s:=Icc 1 (2*N)) (fun x _ => D_local_sq L h x)).trans
  rw [← mul_sum,sum_comm,mul_sum]
  apply sum_le_sum
  intro b hb
  have ht' := inc_energy (L.box b hb).1 (L.amp b hb).1 h (Icc 1 (2*N))
  exact (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end TH
end

-- Telescope over dyadic widths using h*d/(h+d).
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

-- Each scale occupies a fixed length before reflection. The number of copies
-- times their width is constant. The squared slope times the width is m^4.
noncomputable section
namespace TH
open Finset
open scoped Classical

def period (m : ℕ) : ℕ := 2^(12*m)
def rawLen (m : ℕ) := 32*m^2*period m
def den (m : ℕ) := ⌈Real.log (rawLen m)⌉₊
def lengthN (m : ℕ) := size (den m)

theorem size_range {q : ℕ} (hq : 0 < q) :
    Real.exp q ≤ (size q:ℝ) ∧ (size q:ℝ) ≤ Real.exp q + q := by
  have h : 0 < (q:ℝ) := by exact_mod_cast hq
  unfold size
  rw [Nat.cast_mul]
  have h₁ := Nat.le_ceil (Real.exp q / q)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ Real.exp q / q by positivity)
  have h₃ := (div_le_iff₀ h).mp h₁
  have h₄ := (lt_div_iff₀ h).mp (show (⌈Real.exp q / q⌉₊:ℝ)-1 < Real.exp q / q by linarith)
  constructor <;> linarith

theorem den_bounds {m : ℕ} (hm : 1 ≤ m) : 1 ≤ den m ∧
    rawLen m ≤ lengthN m ∧ lengthN m ≤ 4 * rawLen m := by
  have h : (1:ℝ) < rawLen m := by
    have hp : 1 ≤ period m := Nat.one_le_iff_ne_zero.mpr (by unfold period; positivity)
    have hm' : 1 ≤ m^2 := by exact Nat.one_le_pow 2 m hm
    exact_mod_cast (show 1 < rawLen m by unfold rawLen; nlinarith)
  have hx := Real.log_pos h
  have hd : Real.log (rawLen m) ≤ den m := Nat.le_ceil _
  have hd' : (den m:ℝ) < Real.log (rawLen m) + 1 := Nat.ceil_lt_add_one hx.le
  have hp : 0 < den m := by exact_mod_cast hx.trans_le hd
  have ht : (den m:ℝ) ≤ rawLen m := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < rawLen m)]
  obtain ⟨h₁,h₂⟩ := size_range hp
  have hb := Real.exp_le_exp.mpr hd
  rw [Real.exp_log (by linarith : (0:ℝ) < rawLen m)] at hb
  have hc := Real.exp_lt_exp.mpr hd'
  rw [Real.exp_add,Real.exp_log (by linarith : (0:ℝ) < rawLen m)] at hc
  have hf : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  refine ⟨hp,?_,?_⟩
  · exact_mod_cast hb.trans h₁
  · unfold lengthN
    exact_mod_cast (show (size (den m):ℝ) ≤ 4*(rawLen m:ℝ) by
      nlinarith [Nat.cast_nonneg (α:=ℝ) (rawLen m)])
def width (m i : ℕ) : ℕ := 2^(7*m+i)
def repeats (m i : ℕ) : ℕ := 2^(5*m-i)
def amp (m i : ℕ) : ℝ := (m:ℝ)^2 / Real.sqrt (width m i)

abbrev Slot := Σ _i : ℕ, ℕ
abbrev Addr := Slot × Bool
def slots (m : ℕ) : Finset Slot := (range m).sigma fun i => range (repeats m i)
def allAddr (m : ℕ) : Finset Addr := slots m ×ˢ univ
def pos (m : ℕ) (s : Slot) : ℕ :=
  8 * (s.1 * period m + s.2 * width m s.1) + 4 * width m s.1
def tents (m : ℕ) (b : Addr) : Pulse :=
  ⟨if b.2 then lengthN m - pos m b.1 + width m b.1.1 else pos m b.1,
   width m b.1.1, amp m b.1.1⟩

theorem width_pos (m i : ℕ) : 0 < width m i := by unfold width; positivity
theorem width_succ (m i : ℕ) : width m (i+1) = 2*width m i := by
  rw [width, width, ← Nat.add_assoc,pow_succ']
theorem width_min (m i : ℕ) : width m 0 ≤ width m i :=
  Nat.pow_le_pow_right (by decide) (by omega)
theorem width_two {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : 2 ≤ width m i :=
  Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ 7*m+i by omega)
theorem period_pos (m : ℕ) : 0 < period m := by unfold period; positivity
theorem period_eq {m i : ℕ} (hi : i < m) : repeats m i * width m i = period m := by
  rw [repeats,width,← pow_add,show 5*m-i+(7*m+i)=12*m by omega,period]
theorem amp_sq (m i : ℕ) : (amp m i)^2 * (width m i:ℝ) = ((m:ℝ)^2)^2 := by
  have hp : 0 < (width m i:ℝ) := by exact_mod_cast width_pos m i
  rw [amp,div_pow,Real.sq_sqrt hp.le,div_mul_cancel₀ _ hp.ne']
theorem amp_bound (m i : ℕ) : 0 ≤ amp m i ∧ amp m i ≤ 1 := by
  have hp : 0 < (width m i:ℝ) := by exact_mod_cast width_pos m i
  have hn : m^(2^2) ≤ width m i := by
    apply (Nat.pow_le_pow_left m.lt_two_pow_self.le (2^2)).trans
    rw [← pow_mul,width]
    exact Nat.pow_le_pow_right (by decide) (by norm_num; omega)
  unfold amp
  constructor
  · positivity
  rw [div_le_one (Real.sqrt_pos.2 hp),Real.le_sqrt (by positivity) hp.le]
  rw [← pow_mul]
  exact_mod_cast hn

theorem addr_sum (m : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ allAddr m, f b.1.1) = ∑ i ∈ range m, 2 * (repeats m i:ℝ) * f i := by
  rw [allAddr, sum_product,slots,sum_sigma]
  apply sum_congr rfl
  intro i _
  simp [sum_const,nsmul_eq_mul]
  ring

end TH
end

-- Reflect the tents at this exact length. Bound sums over intervals.
-- Pair each slot with a reflected slot shifted by its own width.
-- Every nonzero interaction at the chosen peak hits a rising slope.
noncomputable section
namespace TH
open Finset
open scoped Classical
variable {m : ℕ}

private theorem slot_limits {s : Slot} (hs : s ∈ slots m) :
    4 * width m s.1 ≤ pos m s ∧
    pos m s + 4 * width m s.1 ≤ 8 * m * period m := by
  rcases s with ⟨i,j⟩
  simp [slots] at hs
  have hl := Nat.mul_le_mul_right (period m) (show i+1 ≤ m from hs.1)
  have hu := Nat.mul_le_mul_right (width m i) (show j+1 ≤ repeats m i from hs.2)
  rw [Nat.add_mul,one_mul] at hl
  rw [Nat.add_mul,one_mul,period_eq hs.1] at hu
  simp only [pos, Nat.mul_assoc]
  omega

private theorem slot_early {i j k : ℕ} (hi : i < m) (hj : j < repeats m i) (hk : i < k) :
    i*period m + j*width m i + width m i ≤ k*period m := by
  have hl := Nat.mul_le_mul_right (period m) (show i+1 ≤ k from hk)
  have hu := Nat.mul_le_mul_right (width m i) (show j+1 ≤ repeats m i from hj)
  rw [Nat.add_mul,one_mul] at hl
  rw [Nat.add_mul,one_mul,period_eq hi] at hu
  omega

private theorem slot_unique {s t : Slot} (hs : s ∈ slots m) (ht : t ∈ slots m)
    (h₁ : pos m s < pos m t + 4 * width m s.1 + 4 * width m t.1)
    (h₂ : pos m t < pos m s + 4 * width m s.1 + 4 * width m t.1) : s = t := by
  rcases s with ⟨i,j⟩
  rcases t with ⟨k,l⟩
  simp [slots] at hs ht
  simp only [pos] at h₁ h₂
  rcases lt_trichotomy i k with hi|hi|hi
  · have := slot_early hs.1 hs.2 hi
    omega
  · subst k
    rcases lt_trichotomy j l with hj|hj|hj
    · have := Nat.mul_le_mul_right (width m i) (show j+1 ≤ l from hj)
      rw [Nat.add_mul,one_mul] at this
      omega
    · rw [hj]
    · have := Nat.mul_le_mul_right (width m i) (show l+1 ≤ j from hj)
      rw [Nat.add_mul,one_mul] at this
      omega
  · have := slot_early ht.1 ht.2 hi
    omega

private theorem room_half (hm : 1 ≤ m) : 16*m*period m ≤ lengthN m := by
  apply le_trans _ (den_bounds hm).2.1
  unfold rawLen
  apply Nat.mul_le_mul_right
  nlinarith

theorem tents_layout (hm : 1 ≤ m) : Layout (lengthN m) (allAddr m) (tents m) := by
  have hN := room_half hm
  rw [Nat.mul_assoc] at hN
  constructor
  · rintro ⟨s,b⟩ hb
    have hs := slot_limits (s:=s) (mem_product.mp hb).1
    rw [Nat.mul_assoc] at hs
    cases b <;> simp [tents] <;> omega
  · intro b _
    exact amp_bound _ _
  · rintro ⟨s,b⟩ hb ⟨t,c⟩ hc x hx hy
    have hs := slot_limits (s:=s) (mem_product.mp hb).1
    have ht := slot_limits (s:=t) (mem_product.mp hc).1
    rw [Nat.mul_assoc] at hs ht
    have hsp := width_pos m s.1
    have htp := width_pos m t.1
    have hu := @slot_unique m s t (mem_product.mp hb).1 (mem_product.mp hc).1
    cases b <;> cases c <;> simp [tents,live] at hx hy ⊢
    · exact hu (by omega) (by omega)
    · omega
    · omega
    · exact hu (by omega) (by omega)

theorem tents_meet (hm : 1 ≤ m) {b c : Addr} (hb : b ∈ allAddr m) (hc : c ∈ allAddr m)
    {x y : ℕ} (he : x+y=lengthN m) (hx : live (tents m b) x)
    (hy : live (tents m c) y) : x ≤ (tents m b).c := by
  have hN := room_half hm
  rw [Nat.mul_assoc] at hN
  rcases b with ⟨s,b⟩
  rcases c with ⟨t,c⟩
  have hs := slot_limits (s:=s) (mem_product.mp hb).1
  have ht := slot_limits (s:=t) (mem_product.mp hc).1
  rw [Nat.mul_assoc] at hs ht
  have hsp := width_pos m s.1
  have htp := width_pos m t.1
  have hu := @slot_unique m s t (mem_product.mp hb).1 (mem_product.mp hc).1
  cases b <;> cases c <;> simp [tents,live] at hx hy ⊢
  · omega
  · have hv := hu (by omega) (by omega)
    subst t
    omega
  · have hv := hu (by omega) (by omega)
    subst t
    omega
  · omega

theorem mirror_tents (hm : 1 ≤ m) {b : Addr} (hb : b ∈ allAddr m) :
    ∃ c ∈ allAddr m, (tents m b).c + (tents m c).c = lengthN m + (tents m b).w ∧
      (tents m c).w = (tents m b).w ∧ (tents m c).a = (tents m b).a := by
  rcases b with ⟨s,b⟩
  have hs := (mem_product.mp hb).1
  have h := slot_limits (s:=s) hs
  have hN := room_half hm
  rw [Nat.mul_assoc] at h hN
  refine ⟨(s,!b),mem_product.mpr ⟨hs,mem_univ _⟩,?_,rfl,rfl⟩
  cases b <;> simp [tents] <;> omega
end TH
end

-- Uniform estimates for all steps with d^2 at most N and for all interval lengths.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem N_lower {m : ℕ} (hm : 1 ≤ m) : period m ≤ lengthN m := by
  apply le_trans _ (den_bounds hm).2.1
  unfold rawLen
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem eight_pow {m : ℕ} (hm : 8 ≤ m) : 16*m ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem N_upper {m : ℕ} (hm : 8 ≤ m) : lengthN m ≤ 2^(14*m) := by
  have hb := Nat.pow_le_pow_left (eight_pow hm) 2
  rw [mul_pow,← pow_mul] at hb
  apply (den_bounds (show 1 ≤ m by omega)).2.2.trans
  unfold rawLen period
  rw [← mul_assoc, ← mul_assoc]
  apply (Nat.mul_le_mul_right _ (show 4*32*m^2 ≤ 2^(m*2) by norm_num at hb; omega)).trans
  rw [← pow_add,show m*2+12*m=14*m by omega]

theorem d_window {m d : ℕ} (hm : 8 ≤ m) (hd : d^2 ≤ lengthN m) :
    lengthN m*d ≤ width m 0 ^ 3 := by
  have he : lengthN m ≤ width m 0 ^ 2 := by
    rw [width,Nat.add_zero,← pow_mul,show 7*m*2=14*m by omega]
    exact N_upper hm
  have hd' : d ≤ width m 0 := by
    by_contra! h
    exact (not_lt_of_ge (hd.trans he)) (Nat.pow_lt_pow_left h (by decide))
  rw [show (3:ℕ)=2+1 by rfl,pow_succ]
  exact Nat.mul_le_mul he hd'

theorem lo_log2 : 1/2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at this
  linarith

theorem hi_log2 : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem log_bounds {m : ℕ} (hm : 8 ≤ m) :
    (m:ℝ) ≤ Real.log (lengthN m) ∧ Real.log (lengthN m) ≤ 14*(m:ℝ) := by
  have hp := N_lower (show 1 ≤ m by omega)
  have hN : 0 < (lengthN m:ℝ) := by exact_mod_cast (period_pos m).trans_le hp
  have he := Real.log_le_log hN
    (show (lengthN m:ℝ) ≤ 2^(14*m) by exact_mod_cast N_upper hm)
  have hf := Real.log_le_log (by positivity : (0:ℝ)<2^(12*m))
    (show (2:ℝ)^(12*m) ≤ lengthN m by exact_mod_cast hp)
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at he hf
  refine ⟨le_trans ?_ hf,he.trans (mul_le_of_le_one_right (by positivity) hi_log2)⟩
  nlinarith [lo_log2, Nat.cast_nonneg (α:=ℝ) m]

theorem absorb {m N h : ℕ} (hN : period m ≤ N) (hh : 1 ≤ h) (hn : h ≤ N) :
    (m:ℝ)^2 * min (h:ℝ) (width m m:ℝ) ≤ 4*h*Real.log (2*(N:ℝ)/h)^2 := by
  have hh' : (0:ℝ) < h := by exact_mod_cast Nat.lt_of_succ_le hh
  by_cases he : h ≤ 2^(10*m)
  · have ha : 2^(2*m) * h ≤ 2*N := by
      apply (Nat.mul_le_mul_left _ he).trans
      rw [← pow_add,show 2*m+10*m=12*m by omega]
      exact hN.trans (by omega)
    have hb := Real.log_le_log (by positivity : (0:ℝ)<2^(2*m))
      ((le_div_iff₀ hh').mpr (show (2:ℝ)^(2*m) * h ≤ 2*N by exact_mod_cast ha))
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hb
    have hc : (m:ℝ) ≤ Real.log (2*(N:ℝ)/h) := by
      apply le_trans _ hb
      nlinarith [lo_log2, (Nat.cast_nonneg (α:=ℝ) m)]
    rw [mul_right_comm (4:ℝ)]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hc 2).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (min_le_left _ _)
      (by positivity) (by positivity)
  · have ha : (m:ℝ)^2 * width m m ≤ h := by
      have hx : m^2 * width m m ≤ h := by
        apply le_trans _ (not_le.mp he).le
        apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left m.lt_two_pow_self.le 2)).trans
        rw [width,← pow_mul,← pow_add,show m*2+(7*m+m)=10*m by omega]
      exact_mod_cast hx
    have hb : (2:ℝ) ≤ 2*(N:ℝ)/h := by
      rw [le_div_iff₀ hh']
      exact_mod_cast Nat.mul_le_mul_left 2 hn
    have hc := lo_log2.trans (Real.log_le_log (by norm_num) hb)
    calc
      _ ≤ (m:ℝ)^2 * width m m := mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
      _ ≤ h := ha
      _ = 4*h*((1:ℝ)/2)^2 := by ring
      _ ≤ _ := by gcongr

end TH
end

-- Sum the square estimates over the scales before converting to logarithms.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem repeated_energy {m : ℕ} (hm : 8 ≤ m) (L : Layout (lengthN m) (allAddr m) (tents m)) :
    Energy (sheet (allAddr m) (tents m)) (lengthN m) 16 := by
  intro h hh hn
  let f (i : ℕ) := 8 * (width m i:ℝ) * (amp m i * min (h:ℝ) (width m i))^2
  apply (D_energy L h).trans
  change (∑ b ∈ allAddr m, f b.1.1) ≤ _
  rw [addr_sum]
  calc
    _ = ∑ i ∈ range m, (16 * (period m:ℝ) * (m:ℝ)^4) *
        ((min (h:ℝ) (width m i))^2 / (width m i:ℝ)) := by
      apply sum_congr rfl
      intro i hi
      have hw : 0 < (width m i:ℝ) := by exact_mod_cast width_pos m i
      have hc : (period m:ℝ) = (repeats m i:ℝ)*width m i := by
        exact_mod_cast (period_eq (mem_range.mp hi)).symm
      rw [hc,show (m:ℝ)^4 = ((m:ℝ)^2)^2 by ring,← amp_sq m i]
      unfold f
      field_simp
      ring
    _ ≤ 16 * (period m:ℝ) * (m:ℝ)^4 * (6 * min (h:ℝ) (width m m)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (dyadic_sum m (width_pos m) (width_succ m) (show 0 < (h:ℝ) by
          exact_mod_cast Nat.lt_of_succ_le hh)) (by positivity)
    _ = 3 * (rawLen m:ℝ) * ((m:ℝ)^2 * min (h:ℝ) (width m m)) := by
      rw [rawLen]
      push_cast
      ring
    _ ≤ 3 * (lengthN m:ℝ) * ((m:ℝ)^2 * min (h:ℝ) (width m m)) := by
      gcongr
      exact (den_bounds (by omega : 1 ≤ m)).2.1
    _ ≤ 3 * (lengthN m:ℝ) * (4*h*Real.log (2*(lengthN m:ℝ)/h)^2) :=
      mul_le_mul_of_nonneg_left (absorb (N_lower (by omega)) hh hn) (by positivity)
    _ = 12*h*lengthN m*Real.log (2*(lengthN m:ℝ)/h)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

end TH
end

-- Count the positive contribution of every reflected pair.
noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem rising_sum {p q : Pulse} {t : ℕ} {f : ℕ → ℝ}
    (hw : 2 ≤ p.w) (hp : p.w ≤ p.c) (hc : p.c ≤ t)
    (he : p.c + q.c = t + p.w) (hq : q.w = p.w) (ha : q.a = p.a)
    (hf : ∀ x ∈ Icc 1 t, 0 ≤ f x)
    (hl : ∀ x ∈ Icc 1 t, slope p x * ht q (t-x) ≤ f x) :
    (p.a * p.w)^2 / 8 ≤ ∑ x ∈ Icc 1 t, f x := by
  let D := Ioc (p.c-p.w) (p.c-(p.w+1)/2)
  have hd : D ⊆ Icc 1 t := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_Ioc.mp hx
    exact mem_Icc.mpr (by omega)
  have hcard : (p.w : ℝ) ≤ 4*D.card := by
    have : p.w ≤ 4*D.card := by rw [Nat.card_Ioc]; omega
    exact_mod_cast this
  calc
    _ ≤ (D.card : ℝ) * (p.a^2 * p.w / 2) := by
      nlinarith only [mul_le_mul_of_nonneg_right hcard (show 0 ≤ p.a^2 * p.w by positivity)]
    _ = ∑ _x ∈ D, p.a^2 * p.w / 2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ D, f x := by
      apply sum_le_sum
      intro x hx
      apply le_trans _ (hl x (hd hx))
      obtain ⟨hx1,hx2⟩ := mem_Ioc.mp hx
      have hl' : p.w - Nat.dist q.c (t-x) = p.c-x := by
        unfold Nat.dist
        omega
      rw [slope_up (by omega) (by omega) (by omega), ht, hq, ha, hl']
      have hxw : (p.w : ℝ) ≤ 2 * ((p.c-x : ℕ) : ℝ) := by
        exact_mod_cast (show p.w ≤ 2*(p.c-x) by omega)
      nlinarith only [mul_le_mul_of_nonneg_left hxw (sq_nonneg p.a)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hd fun x hx _ => hf x hx

private theorem term_sign {m x : ℕ} (hm : 1 ≤ m)
    {b c : Addr} (hb : b ∈ allAddr m) (hc : c ∈ allAddr m)
    (hx : x ∈ Icc 1 (lengthN m)) :
    0 ≤ slope (tents m b) x * ht (tents m c) (lengthN m-x) := by
  by_cases hs : slope (tents m b) x = 0
  · simp [hs]
  by_cases hh : ht (tents m c) (lengthN m-x) = 0
  · simp [hh]
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
  have he := tents_meet hm hb hc (Nat.add_sub_of_le hx2) (live_slope hs) (live_ht hh)
  rw [slope_up hx1 (live_slope hs).1 he, ht]
  have L := tents_layout hm
  exact mul_nonneg (L.amp _ hb).1 (mul_nonneg (L.amp _ hc).1 (Nat.cast_nonneg _))

theorem repeated_peak {m : ℕ} (hm : 1 ≤ m) :
    (m:ℝ)^3 * lengthN m / 512 ≤
      S (sheet (allAddr m) (tents m)) (lengthN m) (lengthN m) := by
  let f (b : Addr) (x : ℕ) := slope (tents m b) x *
    roof (allAddr m) (tents m) (lengthN m-x)
  have L := tents_layout hm
  have he : S (sheet (allAddr m) (tents m)) (lengthN m) (lengthN m) =
      ∑ b ∈ allAddr m, ∑ x ∈ Icc 1 (lengthN m), f b x := by
    rw [S,min_self]
    simp_rw [prefix_sheet L]
    simp only [sheet,sum_mul]
    exact sum_comm
  rw [he]
  let g (i : ℕ) := (amp m i * (width m i:ℝ))^2 / 8
  calc
    _ ≤ (m:ℝ)^3 * ((4 * rawLen m:ℕ):ℝ) / 512 := by
      gcongr
      exact (den_bounds hm).2.2
    _ = ∑ _ ∈ range m, (m:ℝ)^4 * period m / 4 := by
      rw [sum_const,card_range,nsmul_eq_mul,rawLen]
      push_cast
      ring
    _ = ∑ b ∈ allAddr m, g b.1.1 := by
      rw [addr_sum]
      apply sum_congr rfl
      intro i hi
      have hc : (period m:ℝ) = (repeats m i:ℝ)*width m i := by
        exact_mod_cast (period_eq (mem_range.mp hi)).symm
      rw [hc,show (m:ℝ)^4 = ((m:ℝ)^2)^2 by ring,← amp_sq m i]
      unfold g
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro b hb
      obtain ⟨c,hc,hc',hw,ha⟩ := mirror_tents hm hb
      have hm' := (L.box b hb).2
      apply rising_sum (p:=tents m b) (q:=tents m c) (width_two hm _) (L.box b hb).1
        (by omega) hc' hw ha
      · intro x hx
        simp only [f,roof,mul_sum]
        exact sum_nonneg fun _ hd => term_sign hm hb hd hx
      · intro x hx
        simp only [f,roof,mul_sum]
        exact single_le_sum (fun _ hd => term_sign hm hb hd hx) hc

end TH
end

-- Complete tents cancel on each residue class up to a bounded counting error.
-- At most two tents can be cut by the endpoints of the interval.
noncomputable section
namespace TH
open Finset
open scoped Classical

private def ap (d r : ℕ) (J : Finset ℕ) := J.filter (fun j => j % d = r)

private theorem ap_prefix {d r : ℕ} (hr : r < d) (n : ℕ) :
    (ap d r (range (n+1))).card = (n + (d-r))/d := by
  have hd : 0 < d := by omega
  symm
  rw [← card_range ((n+(d-r))/d)]
  apply card_bij (fun i _ => r+i*d)
  · intro i hi
    have he := (Nat.le_div_iff_mul_le hd).mp
      (show i+1 ≤ (n+(d-r))/d from mem_range.mp hi)
    rw [Nat.succ_mul] at he
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [Nat.mod_eq_of_lt hr]⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  · intro x hx
    obtain ⟨hx,hxr⟩ := mem_filter.mp hx
    have h1 := mem_range.mp hx
    have h2 := Nat.mod_add_div x d
    rw [hxr,Nat.mul_comm] at h2
    refine ⟨x/d,mem_range.mpr ?_,h2⟩
    change x/d+1 ≤ _
    rw [Nat.le_div_iff_mul_le hd,Nat.succ_mul]
    omega

private theorem ap_count {d r : ℕ} (hr : r < d) {l v : ℕ} (hv : l ≤ v) :
    let c := (ap d r (Ioc l v)).card
    c*d ≤ v-l+d ∧ v-l ≤ c*d+d := by
  have hU : ap d r (range (l+1)) ∪ ap d r (Ioc l v) = ap d r (range (v+1)) := by
    ext x
    simp only [ap,mem_union,mem_filter,mem_range,mem_Ioc]
    omega
  have hD : Disjoint (ap d r (range (l+1))) (ap d r (Ioc l v)) := by
    rw [disjoint_left]
    intro x hx hy
    simp only [ap,mem_filter,mem_range,mem_Ioc] at hx hy
    omega
  have hc := (card_union_of_disjoint hD).symm.trans (congrArg card hU)
  rw [ap_prefix hr,ap_prefix hr] at hc
  have hm := congrArg (· * d) hc
  dsimp only at hm ⊢
  rw [Nat.add_mul] at hm
  have ha (n : ℕ) : n+(d-r) < (n+(d-r))/d*d + d ∧ (n+(d-r))/d*d ≤ n+(d-r) := by
    have he := Nat.mod_add_div (n+(d-r)) d
    rw [Nat.mul_comm] at he
    have := Nat.mod_lt (n+(d-r)) (by omega : 0 < d)
    omega
  have h1 := ha l
  have h2 := ha v
  omega

private theorem ap_close {d r : ℕ} (hr : r < d) {l c v : ℕ}
    (h₁ : l ≤ c) (h₂ : c ≤ v) (he : c-l = v-c) :
    |((ap d r (Ioc l c)).card : ℝ) - (ap d r (Ioc c v)).card| ≤ 2 := by
  have hl := ap_count hr h₁
  have hu := ap_count hr h₂
  dsimp only at hl hu
  have hd : 0 < d := by omega
  have ha : (ap d r (Ioc l c)).card ≤ (ap d r (Ioc c v)).card + 2 := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [Nat.add_mul,Nat.two_mul]
    omega
  have hb : (ap d r (Ioc c v)).card ≤ (ap d r (Ioc l c)).card + 2 := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [Nat.add_mul,Nat.two_mul]
    omega
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast hb
  · rw [sub_le_iff_le_add']
    exact_mod_cast ha

private def spanAP (p : Pulse) := Ioc (p.c-p.w) (p.c+p.w)

private theorem ap_live {p : Pulse} (hp : p.w ≤ p.c) {x : ℕ} :
    x ∈ spanAP p ↔ live p x := by
  simp only [spanAP,mem_Ioc,live]
  omega

private theorem ap_whole {d r : ℕ} (hr : r < d)
    {p : Pulse} (hp : p.w ≤ p.c) (ha : 0 ≤ p.a)
    {J : Finset ℕ} (hJ : spanAP p ⊆ J) :
    |∑ x ∈ ap d r J, slope p x| ≤ 2*p.a := by
  let L := ap d r (Ioc (p.c-p.w) p.c)
  let R := ap d r (Ioc p.c (p.c+p.w))
  have he : L ∪ R = ap d r (spanAP p) := by
    ext x
    simp only [L,R,ap,spanAP,mem_union,mem_filter,mem_Ioc]
    omega
  have hd : Disjoint L R := by
    rw [disjoint_left]
    intro x hx hy
    simp only [L,R,ap,mem_filter,mem_Ioc] at hx hy
    omega
  have hrw : (∑ x ∈ ap d r J, slope p x) = ∑ x ∈ ap d r (spanAP p), slope p x := by
    symm
    apply sum_subset (filter_subset_filter _ hJ)
    intro x hx hn
    by_contra hne
    exact hn (mem_filter.mpr ⟨(ap_live hp).mpr (live_slope hne),(mem_filter.mp hx).2⟩)
  have hL : (∑ x ∈ L, slope p x) = ∑ _x ∈ L, p.a := by
    apply sum_congr rfl
    intro x hx
    have := mem_Ioc.mp (mem_filter.mp hx).1
    exact slope_up (by omega) (by omega) (by omega)
  have hR : (∑ x ∈ R, slope p x) = ∑ _x ∈ R, -p.a := by
    apply sum_congr rfl
    intro x hx
    have := mem_Ioc.mp (mem_filter.mp hx).1
    exact slope_down (by omega) (by omega)
  have hcount : |(L.card:ℝ) - R.card| ≤ 2 :=
    ap_close hr (Nat.sub_le _ _) (Nat.le_add_right _ _) (by omega)
  rw [hrw, ← he, sum_union hd,hL,hR,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_neg,← sub_eq_add_neg,← sub_mul,abs_mul,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_right hcount ha

private theorem ap_part {d r l v : ℕ} (hr : r < d) (hl : 1 ≤ l) (hv : l ≤ v)
    {p : Pulse} (hp : p.w ≤ p.c) (ha : 0 ≤ p.a) {M : ℝ} (hM : 0 ≤ M)
    (hw : p.a ^ 2 * (p.w : ℝ) ≤ M^2) :
    |∑ x ∈ ap d r (Icc l v), slope p x| ≤
      2 * Real.sqrt (1 + ((Icc l v).card:ℝ)/d) * M := by
  let D := ap d r (Icc l v) ∩ spanAP p
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn : D.card*d ≤ (Icc l v).card + d := by
    have hJ : Icc l v = Ioc (l-1) v := by
      ext x
      simp only [mem_Icc,mem_Ioc]
      omega
    refine (Nat.mul_le_mul_right d (card_le_card inter_subset_left)).trans ?_
    rw [hJ,Nat.card_Ioc]
    exact (ap_count hr (show l-1 ≤ v by omega)).1
  have hD : (D.card:ℝ) ≤ 1 + ((Icc l v).card:ℝ)/d := by
    rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hd, sub_mul, one_mul, sub_le_iff_le_add]
    exact_mod_cast hn
  have hC : (D.card:ℝ) ≤ 2*p.w := by
    have hspan : (spanAP p).card ≤ 2*p.w := by rw [spanAP,Nat.card_Ioc]; omega
    exact_mod_cast (card_le_card inter_subset_right).trans hspan
  have he : (∑ x ∈ ap d r (Icc l v), slope p x) = ∑ x ∈ D, slope p x := by
    symm
    apply sum_subset inter_subset_left
    intro x hx hn
    by_contra hne
    exact hn (mem_inter.mpr ⟨hx,(ap_live hp).mpr (live_slope hne)⟩)
  rw [he]
  calc
    _ ≤ ∑ _x ∈ D, p.a := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro x hx
      have hlive := (ap_live hp).mp (mem_inter.mp hx).2
      have hx1 := (mem_Icc.mp (mem_filter.mp (mem_inter.mp hx).1).1).1
      rcases le_or_gt x p.c with h|h
      · rw [slope_up (hl.trans hx1) hlive.1 h,abs_of_nonneg ha]
      · rw [slope_down h hlive.2,abs_neg,abs_of_nonneg ha]
    _ = (D.card:ℝ)*p.a := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      let R := 1 + ((Icc l v).card:ℝ)/d
      have hR : 0 ≤ R := by unfold R; positivity
      apply le_of_sq_le_sq _ (by positivity)
      change _ ≤ (2 * Real.sqrt R * M)^2
      calc
        _ = D.card * (D.card:ℝ) * p.a^2 := by ring
        _ ≤ R * (2 * p.w) * p.a^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hD hC (Nat.cast_nonneg _) hR) (sq_nonneg _)
        _ = 2 * R * (p.a^2 * p.w) := by ring
        _ ≤ 2 * R * M^2 := mul_le_mul_of_nonneg_left hw (by positivity)
        _ ≤ _ := by
          rw [mul_pow,mul_pow,Real.sq_sqrt hR]
          nlinarith [show 0 ≤ R * M^2 by positivity]

private theorem ap_ratio {k w n d : ℝ} (hk : 0 ≤ k) (hw : 0 < w) (hd : 0 < d)
    (hn : 0 ≤ n) (h1 : k*w ≤ n) (h2 : n*d ≤ w^3) :
    k / Real.sqrt w ≤ Real.sqrt (1+n/d) := by
  have hb : k^2*d ≤ n*w := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hw)
    calc
      _ = (k*w)^2*d := by ring
      _ ≤ n^2*d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 _) hd.le
      _ = n*(n*d) := by ring
      _ ≤ n*w^3 := mul_le_mul_of_nonneg_left h2 hn
      _ = _ := by ring
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [div_pow,Real.sq_sqrt hw.le,Real.sq_sqrt (by positivity)]
  apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  exact (div_le_div_iff₀ hw hd).mpr hb

private theorem ap_full_bound {ι : Type} {s T : Finset ι} {p : ι → Pulse}
    {N W : ℕ} {M : ℝ} (L : Layout N s p) (hW : 1 ≤ W) (hM : 0 ≤ M)
    (hw : ∀ b ∈ s, W ≤ (p b).w)
    (ha : ∀ b ∈ s, (p b).a ^ 2 * ((p b).w : ℝ) ≤ M^2)
    {d r : ℕ} (hd : 1 ≤ d) (hb : N*d ≤ W^3) (hr : r < d)
    {J : Finset ℕ} (hJ : J.card ≤ N)
    (hT : T ⊆ s) (hfull : ∀ b ∈ T, spanAP (p b) ⊆ J) :
    (∑ b ∈ T, |∑ x ∈ ap d r J, slope (p b) x|) ≤
      2 * Real.sqrt (1+(J.card:ℝ)/d) * M := by
  have hsep : Set.PairwiseDisjoint (↑T : Set ι) (fun b => spanAP (p b)) := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro x hx hy
    exact hne (L.sep _ (hT hi) _ (hT hj) _
      ((ap_live (L.box _ (hT hi)).1).mp hx) ((ap_live (L.box _ (hT hj)).1).mp hy))
  have hcount : T.card * W ≤ J.card := by
    calc
      _ = ∑ _b ∈ T, W := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ b ∈ T, (spanAP (p b)).card := by
        apply sum_le_sum
        intro b hbt
        have hle := hw b (hT hbt)
        rw [spanAP,Nat.card_Ioc]
        omega
      _ = (T.biUnion fun b => spanAP (p b)).card := (card_biUnion hsep).symm
      _ ≤ _ := card_le_card (by
        intro x hx
        obtain ⟨b,hbt,hy⟩ := mem_biUnion.mp hx
        exact hfull b hbt hy)
  have hw' : (0 : ℝ) < W := by exact_mod_cast hW
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hmul : J.card*d ≤ W^3 := (Nat.mul_le_mul_right d hJ).trans hb
  have hr' : (T.card:ℝ) / Real.sqrt W ≤ Real.sqrt (1+(J.card:ℝ)/d) :=
    ap_ratio (Nat.cast_nonneg _) hw' hd' (Nat.cast_nonneg _)
      (by exact_mod_cast hcount) (by exact_mod_cast hmul)
  calc
    _ ≤ ∑ _b ∈ T, 2 * (M / Real.sqrt W) := by
      apply sum_le_sum
      intro b hb'
      have hbs := hT hb'
      refine (ap_whole hr (L.box _ hbs).1 (L.amp _ hbs).1 (hfull _ hb')).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (le_div_iff₀ (Real.sqrt_pos.mpr hw')).mpr
      apply le_of_sq_le_sq _ hM
      rw [mul_pow,Real.sq_sqrt hw'.le]
      apply le_trans _ (ha b hbs)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hw b hbs) (sq_nonneg _)
    _ = 2 * ((T.card:ℝ) / Real.sqrt W) * M := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by norm_num)) hM

theorem ap_bound {ι : Type} {s : Finset ι} {p : ι → Pulse} {N W : ℕ} {M : ℝ}
    (L : Layout N s p) (hW : 1 ≤ W) (hM : 0 ≤ M) (hw : ∀ b ∈ s, W ≤ (p b).w)
    (ha : ∀ b ∈ s, (p b).a ^ 2 * ((p b).w : ℝ) ≤ M^2) {d r l v : ℕ}
    (hd : 1 ≤ d) (hb : N*d ≤ W^3) (hr : r < d)
    (hl : 1 ≤ l) (hv : l ≤ v) (hn : v ≤ N) :
    let J := Finset.Icc l v
    |∑ j ∈ J.filter (fun j => j % d = r), sheet s p j| ≤
      16 * Real.sqrt (1+(J.card:ℝ)/d) * M := by
  intro J
  let T := s.filter fun b => spanAP (p b) ⊆ J
  let E (x : ℕ) := s.filter fun b => live (p b) x
  let B := (E l ∪ E v) \ T
  let F (b : ι) := ∑ x ∈ ap d r J, slope (p b) x
  let R := Real.sqrt (1 + (J.card:ℝ)/d)
  have ht : T ⊆ s := filter_subset _ _
  have he (x : ℕ) : (E x).card ≤ 1 := by
    rw [card_le_one]
    intro b h₁ c h₂
    obtain ⟨hb',h₁'⟩ := mem_filter.mp h₁
    obtain ⟨hc',h₂'⟩ := mem_filter.mp h₂
    exact L.sep b hb' c hc' x h₁' h₂'
  have hB : B ⊆ s :=
    sdiff_subset.trans (union_subset (filter_subset _ _) (filter_subset _ _))
  have hBc : B.card ≤ 2 :=
    (card_le_card sdiff_subset).trans ((card_union_le _ _).trans (Nat.add_le_add (he l) (he v)))
  have hrestrict : (∑ b ∈ s, |F b|) = ∑ b ∈ T ∪ B, |F b| := by
    symm
    apply sum_subset (union_subset ht hB)
    intro b hbs hn'
    apply abs_eq_zero.mpr
    apply sum_eq_zero
    intro x hx
    by_contra hx'
    have hxJ := mem_Icc.mp (mem_filter.mp hx).1
    have hlive := live_slope hx'
    apply hn'
    by_cases hfull : b ∈ T
    · exact mem_union.mpr (.inl hfull)
    refine mem_union.mpr (.inr (mem_sdiff.mpr ⟨?_,hfull⟩))
    have he' : live (p b) l ∨ live (p b) v := by
      by_contra! hneg
      apply hfull
      refine mem_filter.mpr ⟨hbs,?_⟩
      intro y hy
      have hy' := (ap_live (L.box b hbs).1).mp hy
      unfold live at hlive hy' hneg
      exact mem_Icc.mpr (by omega)
    exact mem_union.mpr (he'.imp (fun h => mem_filter.mpr ⟨hbs,h⟩)
      (fun h => mem_filter.mpr ⟨hbs,h⟩))
  have hTsum : (∑ b ∈ T, |F b|) ≤ 2*R*M :=
    ap_full_bound L hW hM hw ha hd hb hr (J:=J) (by rw [Nat.card_Icc]; omega)
      ht (fun b hbt => (mem_filter.mp hbt).2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hBsum : (∑ b ∈ B, |F b|) ≤ 2*(2*R*M) := by
    calc
      _ ≤ ∑ _b ∈ B, 2*R*M := by
        apply sum_le_sum
        intro b hbb
        have hbs := hB hbb
        exact ap_part hr hl hv (L.box b hbs).1 (L.amp b hbs).1 hM (ha b hbs)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBc) (by positivity)
  unfold sheet
  rw [sum_comm]
  change |∑ b ∈ s, F b| ≤ 16*R*M
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [hrestrict,sum_union (show Disjoint T B from disjoint_sdiff_self_right)]
  nlinarith only [hTsum,hBsum, mul_nonneg hR hM]

end TH
end

-- One choice of constants works at arbitrarily large lengths.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem build_wave {m : ℕ} (hm6 : 8 ≤ m) :
    ∃ a : Seq, Good a (lengthN m) 16 ∧
      1/1404928 * lengthN m * Real.log (lengthN m)^3 ≤ |S a (lengthN m) (lengthN m)| ∧
      ∀ l v : ℕ, 1 ≤ l → l ≤ v → v ≤ lengthN m →
      |∑ j ∈ Icc l v, a j| ≤ 16*Real.sqrt (1+((Icc l v).card:ℝ))*Real.log (lengthN m)^2 := by
  have hm1 : 1 ≤ m := by omega
  have L := tents_layout hm1
  obtain ⟨h₁,h₂⟩ := log_bounds hm6
  refine ⟨sheet (allAddr m) (tents m),
    ⟨repeated_energy hm6 L,fun _ hi => bounded_sheet L (mem_Icc.mp hi).1,?_⟩,?_,?_⟩
  · rw [sheet_sum L,roof_end L le_rfl]
  · calc
      _ ≤ 1/1404928 * (lengthN m:ℝ) * (14*(m:ℝ))^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((Nat.cast_nonneg _).trans h₁) h₂ 3)
          (by positivity)
      _ = (m:ℝ)^3 * lengthN m / 512 := by ring
      _ ≤ _ := (repeated_peak hm1).trans (le_abs_self _)
  · intro l v hl hv hn
    have hap := ap_bound L (W:=width m 0) (width_pos m 0) (sq_nonneg (m:ℝ))
      (fun b _ => width_min m b.1.1) (fun b _ => (amp_sq m b.1.1).le)
      (d:=1) (r:=0) le_rfl (d_window hm6 (by
        simpa using (show 1 ≤ lengthN m from (period_pos m).trans_le (N_lower hm1)))) (by decide) hl hv hn
    have e : (Icc l v).filter (fun j => j % 1 = 0) = Icc l v :=
      filter_true_of_mem (fun i _ => Nat.mod_one i)
    simp only [e,Nat.cast_one,div_one] at hap
    exact le_trans hap
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2) (by positivity))

end TH
end

-- The wheel is small enough to move every selected point into its assigned residue.
noncomputable section
namespace TH
open Finset
open scoped Classical

def wheel (L : ℝ) := ∏ p ∈ (Icc 2 ⌊Real.log L⌋₊).filter Nat.Prime, p
theorem wheel_eq (L : ℝ) : wheel L = primorial ⌊Real.log L⌋₊ := by
  unfold wheel primorial
  apply prod_congr _ fun _ _ => rfl
  ext i
  simp only [mem_filter,mem_Icc,mem_range]
  exact ⟨fun h => ⟨Nat.lt_succ_of_le h.1.2,h.2⟩,
    fun h => ⟨⟨h.2.two_le,Nat.le_of_lt_succ h.1⟩,h.2⟩⟩

theorem wheel_phi {n : ℕ} (hn : 1 ≤ n) : primorial n ≤ n*(primorial n).totient := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h : primorial (n+1) = primorial n * (if (n+1).Prime then n+1 else 1) := by
      simp only [primorial,prod_filter,prod_range_succ]
    rw [h]
    split_ifs with hp
    · rw [mul_comm (primorial n)]
      apply (Nat.mul_le_mul_left (n+1) ih).trans
      apply Nat.mul_le_mul_left
      by_cases hd : n + 1 ∣ primorial n
      · rw [Nat.totient_mul_of_dvd hd]
        gcongr
        omega
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd,Nat.add_sub_cancel]
    · rw [mul_one]
      exact ih.trans (Nat.mul_le_mul_right _ (by omega))

structure Geometry (q K Q N : ℕ) : Prop where
  count : q*K = N
  qpos : 1 ≤ q
  Qpos : 1 ≤ Q
  fit : Q ≤ N
  qbound : (q:ℝ) ≤ Real.log N
  Qbound : (Q:ℝ) ≤ Real.log N ^ 2
  room : 10*Q < q*Q.totient

theorem log_small {N : ℕ} (hN : 0 < N) (hL : 1000000 ≤ Real.log N) :
    Real.log N ^ 8 ≤ (N:ℝ) := by
  have hn := Real.pow_div_factorial_le_exp _ (by linarith : 0 ≤ Real.log N) 9
  rw [Real.exp_log (by exact_mod_cast hN : (0:ℝ) < N)] at hn
  norm_num [Nat.factorial] at hn
  have h := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ Real.log N ^ 8)
  linarith

theorem geometry {q N : ℕ} (hq : 1 ≤ q) (hen : size q = N) (hN : 0 < N)
    (hL : 1000000 ≤ Real.log N) :
    Geometry q ⌈Real.exp q / q⌉₊ (wheel (Real.log N)) N ∧ Real.log N ≤ q + 1 := by
  let L := Real.log N
  let n := ⌊Real.log L⌋₊
  have hℓ : 1000000 ≤ L := hL
  have hq' : Real.exp q ≤ (N:ℝ) ∧ (N:ℝ) ≤ Real.exp q + q := by
    simpa [hen] using size_range hq
  have hqn := Real.log_le_log (Real.exp_pos _) hq'.1
  rw [Real.log_exp] at hqn
  have hnl : L ≤ q + 1 := by
    have he : (N:ℝ) ≤ 2 * Real.exp q := by linarith [Real.add_one_le_exp (q:ℝ), hq'.2]
    have hh := Real.log_le_log (by positivity : (0:ℝ)<N) he
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_exp] at hh
    unfold L
    linarith [Real.log_two_lt_d9]
  have hln : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hn : 1 ≤ n := Nat.le_floor (by norm_num; exact hln)
  have hn' : (n:ℝ) ≤ Real.log L := Nat.floor_le (by linarith)
  have hlo : (10:ℕ) * n < q := by
    have hs := Real.pow_div_factorial_le_exp _ (by linarith : 0 ≤ Real.log L) 2
    rw [Real.exp_log (by linarith)] at hs
    norm_num [Nat.factorial] at hs
    exact_mod_cast (show (10:ℝ)*n < q by nlinarith [sq_nonneg (Real.log L-20)])
  have hp : 0 < primorial n := primorial_pos n
  have hb : (primorial n:ℝ) ≤ L^2 := by
    apply le_trans (show (primorial n:ℝ) ≤ (4:ℝ)^n by exact_mod_cast primorial_le_four_pow n)
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    norm_num
    have hl : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hfit : primorial n ≤ N := by
    have ht := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 2 ≤ 8)
    exact_mod_cast hb.trans (ht.trans (log_small hN hL))
  rw [wheel_eq]
  refine ⟨⟨hen,hq,hp,hfit,hqn,hb,?_⟩,hnl⟩
  exact (Nat.mul_le_mul_left 10 (wheel_phi hn)).trans_lt (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hlo (Nat.totient_pos.mpr hp))

end TH
end

-- Put a point whenever the cumulative mass first reaches a new multiple of q.
noncomputable section
namespace TH
open Finset
open scoped Classical
variable {a : Seq} {N q K : ℕ}

def target (a : Seq) (x : ℕ) := (x:ℝ) + mass a x

@[simp] theorem target_zero (a : Seq) : target a 0 = 0 := by
  simp [target,mass]

theorem target_end (h : Good a N 16) : target a N = N := by
  simp [target,mass,h.2.2]

theorem target_inc (h : Good a N 16) {x y : ℕ} (hx : x ≤ y) (hy : y ≤ N) :
    target a x ≤ target a y ∧ target a y ≤ target a x + 2*((y:ℝ) - x) := by
  induction y, hx using Nat.le_induction with
  | base => simp
  | succ y hyx ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have hs : target a (y+1) = target a y + 1 + a (y+1) := by
      have he : Icc 1 (y+1) = insert (y+1) (Icc 1 y) := by
        ext i
        simp only [mem_insert,mem_Icc]
        omega
      simp only [target,mass,he,sum_insert (by simp : y+1 ∉ Icc 1 y)]
      push_cast
      ring
    obtain ⟨h₃,h₄⟩ := abs_le.mp (h.2.1 (y+1) (mem_Icc.mpr ⟨by omega,hy⟩))
    rw [hs]
    push_cast
    constructor <;> linarith

def rankAt (a : Seq) (q x : ℕ) := ⌊target a x / q⌋₊

theorem rank_close (ha : Good a N 16) (hq : 0 < q) {x : ℕ} (hx : x ≤ N) :
    (q:ℝ) * rankAt a q x ≤ target a x ∧
      target a x ≤ (q:ℝ) * rankAt a q x + q := by
  have hn := (target_inc ha (Nat.zero_le _) hx).1
  rw [target_zero] at hn
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  unfold rankAt
  have hf := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity : 0 ≤ target a x / q))
  have hm := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (target a x / q))
  constructor <;> linarith

theorem rank_cap (ha : Good a N 16) (hq : 0 < q) (hK : q*K=N) {x : ℕ} (hx : x ≤ N) :
    rankAt a q x ≤ K := by
  have hh := (rank_close ha hq hx).1.trans (target_inc ha hx le_rfl).1
  rw [target_end ha,← hK] at hh
  exact Nat.le_of_mul_le_mul_left (by exact_mod_cast hh) hq

theorem rank_iff (hq : 0 < q) {x i : ℕ} (hi : 1 ≤ i) :
    i ≤ rankAt a q x ↔ (q:ℝ) * i ≤ target a x := by
  unfold rankAt
  rw [Nat.le_floor_iff' (by omega : i ≠ 0), le_div_iff₀ (by positivity : (0:ℝ) < q),mul_comm]

theorem quantiles (ha : Good a N 16) (hq : 0 < q) (hK : q*K=N) :
    ∃ s : ℕ → ℕ, (∀ i ∈ Icc 1 K, 1 ≤ s i ∧ s i ≤ N) ∧
    (∀ i ∈ Icc 1 K, ∀ j ∈ Icc 1 K, i < j → q * j ≤ q * i + 2 * (s j - s i) + 2) ∧
    ∀ i ∈ Icc 1 K, ∀ x ≤ N, s i ≤ x ↔ i ≤ rankAt a q x := by
  have ht (i : ℕ) (hi : i ∈ Icc 1 K) : ∃ x, (q:ℝ) * i ≤ target a x := by
    refine ⟨N,?_⟩
    rw [target_end ha,← hK]
    exact_mod_cast Nat.mul_le_mul_left q (mem_Icc.mp hi).2
  let s (i : ℕ) := if hi : i ∈ Icc 1 K then Nat.find (ht i hi) else 0
  have hspec (i) (hi : i ∈ Icc 1 K) : (q:ℝ) * i ≤ target a (s i) := by
    simp only [s,dite_eq_left hi]
    exact Nat.find_spec (ht i hi)
  have hmin (i) (hi : i ∈ Icc 1 K) (x) (h : (q:ℝ) * i ≤ target a x) : s i ≤ x := by
    simp only [s,dite_eq_left hi]
    exact Nat.find_min' (ht i hi) h
  have hbox (i) (hi : i ∈ Icc 1 K) : 1 ≤ s i ∧ s i ≤ N := by
    constructor
    · by_contra! hf
      have hh := hspec i hi
      rw [show s i = 0 by omega,target_zero] at hh
      have hp := (mem_Icc.mp hi).1
      exact not_lt_of_ge hh (by positivity)
    · apply hmin i hi
      rw [target_end ha,← hK]
      exact_mod_cast Nat.mul_le_mul_left q (mem_Icc.mp hi).2
  refine ⟨s,hbox,?_,?_⟩
  · intro i hi j hj hij
    have hi' := hbox i hi
    have hj' := hbox j hj
    have h₁ := hspec j hj
    have h₂ : target a (s i - 1) < (q:ℝ) * i :=
      lt_of_not_ge fun e => by have := hmin i hi (s i-1) e; omega
    have h₃ := (target_inc ha (Nat.sub_le (s i) 1) hi'.2).2
    have hs : s i ≤ s j := hmin i hi (s j) (le_trans (by gcongr) h₁)
    have h₄ := (target_inc ha hs hj'.2).2
    have h₅ : (q:ℝ) * j ≤ q * (i:ℝ) + 2 * ((s j:ℝ)-s i) + 2 := by
      rw [Nat.cast_sub hi'.1, Nat.cast_one] at h₃
      linarith
    rw [← Nat.cast_sub hs] at h₅
    exact_mod_cast h₅
  · intro i hi x hx
    rw [rank_iff hq (mem_Icc.mp hi).1]
    exact ⟨fun h => (hspec i hi).trans (target_inc ha h hx).1, hmin i hi x⟩

end TH
end

-- Run through the units in complete cycles. Every projection has equal fibers.
noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem kc_fiber {G H : Type} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq H]
    (f : G →* H) (hf : Function.Surjective f) (v : H) :
    Fintype.card H * (univ.filter (fun x => f x = v)).card = Fintype.card G := by
  calc
    _ = ∑ _y : H, (univ.filter (fun x => f x = v)).card := by simp
    _ = ∑ y : H, (univ.filter (fun x => f x = y)).card :=
      sum_congr rfl fun y _ => MonoidHom.card_fiber_eq_of_mem_range f (hf v) (hf y)
    _ = _ := by rw [sum_card_fiberwise_eq_card_filter]; simp

private theorem kc_bound {L D : ℕ} (hL : 0 < L) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ s : ℕ, D * ((Icc (s+1) (s+L)).filter p).card = L)
    (t : ℕ) :
    |(D:ℝ) * (((Icc 1 t).filter p).card:ℝ) - t| ≤ L := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < L
    · have hsub : (Icc 1 t).filter p ⊆ (Icc (0+1) (0+L)).filter p := by
        intro i hi
        simp only [mem_filter,mem_Icc] at hi ⊢
        exact ⟨by omega, hi.2⟩
      have hc : (D:ℝ) * (((Icc 1 t).filter p).card:ℝ) ≤ L := by
        exact_mod_cast (Nat.mul_le_mul_left D (card_le_card hsub)).trans_eq (hp 0)
      have ht' : (t:ℝ) ≤ L := by exact_mod_cast ht.le
      rw [abs_le]
      constructor
      · linarith [show 0 ≤ (D:ℝ) * (((Icc 1 t).filter p).card:ℝ) by positivity]
      · linarith [Nat.cast_nonneg (α:=ℝ) t]
    · let s := t-L
      have he : t = s+L := by unfold s; omega
      have hs : s < t := by omega
      have hu : (Icc 1 t).filter p =
          (Icc 1 s).filter p ∪ (Icc (s+1) (s+L)).filter p := by
        ext i
        simp only [mem_filter,mem_union,mem_Icc]
        grind
      have hd : Disjoint ((Icc 1 s).filter p) ((Icc (s+1) (s+L)).filter p) := by
        rw [disjoint_left]
        intro i h₁ h₂
        simp only [mem_filter,mem_Icc] at h₁ h₂
        omega
      have hcard : (D:ℝ) * (((Icc (s+1) (s+L)).filter p).card:ℝ) = L := by
        exact_mod_cast hp s
      rw [hu, card_union_of_disjoint hd, Nat.cast_add, mul_add, hcard, he,
        Nat.cast_add, add_sub_add_right_eq_sub]
      exact ih s hs

theorem residue_cycle {Q : ℕ} (hQ : 0 < Q) :
    ∃ c : ℕ → ℕ, (∀ n, 1 ≤ c n ∧ c n ≤ Q ∧ (c n).Coprime Q) ∧
      (∀ i j, c i = c j → i < j → i + Q.totient ≤ j) ∧
      ∀ d : ℕ, d ∣ Q → ∀ r < d, Nat.Coprime r d → ∀ t : ℕ,
        |(d.totient:ℝ) * (((Icc 1 t).filter (fun n => c n % d = r)).card:ℝ) - t| ≤ Q := by
  let : NeZero Q := ⟨hQ.ne'⟩
  have hL := Nat.totient_pos.mpr hQ
  let e := (Fintype.equivFinOfCardEq (ZMod.card_units_eq_totient Q)).symm
  let u := fun n : ℕ => e ⟨n % Q.totient, Nat.mod_lt _ hL⟩
  let c := fun n : ℕ => ((u n : ZMod Q) - 1).val + 1
  have hcast (n : ℕ) : (c n : ZMod Q) = u n := by
    unfold c
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, sub_add_cancel]
  have hgap (i j : ℕ) (he : u i = u j) (hij : i < j) : i + Q.totient ≤ j := by
    have hmod : i ≡ j [MOD Q.totient] := congrArg Fin.val (e.injective he)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hmod.dvd'
    omega
  refine ⟨c, ?_, ?_, ?_⟩
  · intro n
    have h := ZMod.val_lt ((u n : ZMod Q) - 1)
    refine ⟨by unfold c; omega, by unfold c; omega, ?_⟩
    rw [← ZMod.isUnit_iff_coprime, hcast]
    exact (u n).isUnit
  · intro i j he
    apply hgap
    apply Units.ext
    rw [← hcast, ← hcast, he]
  · intro d hd r hr hr' t
    let : NeZero d := ⟨by omega⟩
    let f := ZMod.unitsMap hd
    let v := ZMod.unitOfCoprime r hr'
    have htest (n : ℕ) : c n % d = r ↔ f (u n) = v := by
      have hu : (f (u n) : ZMod d) = (c n : ZMod d) := by
        change ZMod.castHom hd (ZMod d) (u n : ZMod Q) = _
        rw [← hcast, map_natCast]
      rw [Units.ext_iff, hu, ZMod.coe_unitOfCoprime, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt hr]
    apply le_trans _ (Nat.cast_le.mpr (Nat.totient_le Q))
    apply kc_bound hL
    intro s
    let S := Icc (s+1) (s+Q.totient)
    have hin : Set.InjOn u S := by
      intro i hi j hj he
      have hi' := mem_Icc.mp hi
      have hj' := mem_Icc.mp hj
      rcases lt_trichotomy i j with h|h|h
      · have := hgap i j he h
        omega
      · exact h
      · have := hgap j i he.symm h
        omega
    have hall : S.image u = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_of_injOn hin, card_univ, ZMod.card_units_eq_totient, Nat.card_Icc]
      omega
    have him : (S.filter (fun n => c n % d = r)).image u =
        univ.filter (fun x => f x = v) := by
      rw [← hall, filter_image]
      simp only [htest]
    have hcard := kc_fiber f (ZMod.unitsMap_surjective hd) v
    rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, ← him,
      card_image_of_injOn (hin.mono (filter_subset _ _))] at hcard
    exact hcard

end TH
end

-- Assign the required residue inside a full block. Repeated residues are too
-- far apart to collide, even when the last block is incomplete.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem place {Q q N : ℕ} {c s : ℕ → ℕ}
    (hQ : 0 < Q) (hN : Q ≤ N) (hroom : 10*Q < q*Q.totient)
    (hc : ∀ n, 1 ≤ c n ∧ c n ≤ Q ∧ (c n).Coprime Q)
    (hsep : ∀ i j, c i = c j → i < j → i + Q.totient ≤ j)
    (I : Finset ℕ) (hs : ∀ i ∈ I, 1 ≤ s i ∧ s i ≤ N)
    (hgap : ∀ i ∈ I, ∀ j ∈ I, i < j → q * j ≤ q * i + 2 * (s j - s i) + 2) :
    ∃ p : ℕ → ℕ, Set.InjOn p (↑I : Set ℕ) ∧ ∀ i ∈ I,
      1 ≤ p i ∧ p i ≤ N ∧ (p i).Coprime Q ∧
        (∀ d : ℕ, d ∣ Q → p i % d = c i % d) ∧
        p i ≤ s i + 2*Q ∧ s i ≤ p i + 2*Q := by
  let b := fun i => min ((s i - 1)/Q) (N/Q - 1)
  let p := fun i => c i + b i * Q
  have hblk (i : ℕ) (hi : i ∈ I) :
      b i * Q < s i ∧ b i * Q + Q ≤ N ∧ s i ≤ b i * Q + 2*Q := by
    have h₁ := hs i hi
    have h₂ := Nat.div_add_mod' (s i - 1) Q
    have h₃ := Nat.mod_lt (s i - 1) hQ
    have h₄ := Nat.div_add_mod' N Q
    have h₅ := Nat.mod_lt N hQ
    have h₆ : 0 < N/Q := Nat.div_pos hN hQ
    have h₇ : (N/Q - 1)*Q + Q = (N/Q)*Q := by
      rw [← Nat.succ_mul, show (N/Q - 1).succ = N/Q by omega]
    have h₈ : b i * Q ≤ (N/Q - 1)*Q := Nat.mul_le_mul_right _ (min_le_right _ _)
    have h₉ : b i * Q ≤ ((s i - 1)/Q)*Q := Nat.mul_le_mul_right _ (min_le_left _ _)
    refine ⟨by omega, by omega, ?_⟩
    unfold b
    rcases le_total ((s i - 1)/Q) (N/Q - 1) with h|h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega
  have hne (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) (hij : i < j) :
      p i ≠ p j := by
    intro he
    unfold p at he
    have hi' := hc i
    have hj' := hc j
    have heq : b i = b j := by
      rcases lt_trichotomy (b i) (b j) with h|h|h
      · have h' := Nat.mul_le_mul_right Q h
        rw [Nat.succ_mul] at h'
        omega
      · exact h
      · have h' := Nat.mul_le_mul_right Q h
        rw [Nat.succ_mul] at h'
        omega
    rw [heq] at he
    have h₁ := Nat.mul_le_mul_left q (hsep i j (Nat.add_right_cancel he) hij)
    rw [Nat.mul_add] at h₁
    have h₂ := hgap i hi j hj hij
    have h₃ := (hblk i hi).1
    rw [heq] at h₃
    have h₄ := (hblk j hj).2.2
    omega
  refine ⟨p, ?_, ?_⟩
  · intro i hi j hj he
    exact le_antisymm (le_of_not_gt fun h => hne j hj i hi h he.symm)
      (le_of_not_gt fun h => hne i hi j hj h he)
  · intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := hblk i hi
    obtain ⟨h₄,h₅,h₆⟩ := hc i
    unfold p
    refine ⟨by omega,by omega,(Nat.coprime_add_mul_right_left _ _ _).mpr h₆,
      ?_,by omega,by omega⟩
    intro d hd
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right hd (b i))

end TH
end

-- Bracket the displaced points by the original ranks at two nearby endpoints.
noncomputable section
namespace TH
open Finset
open scoped Classical

variable {N q K Q : ℕ} {a : Seq} {p s : ℕ → ℕ}

theorem moved_count (g : Geometry q K Q N) (ha : Good a N 16)
    (hs : ∀ i ∈ Icc 1 K, 1 ≤ s i ∧ s i ≤ N)
    (hw : ∀ i ∈ Icc 1 K, ∀ x ≤ N, s i ≤ x ↔ i ≤ rankAt a q x)
    (hinj : Set.InjOn p (↑(Icc 1 K) : Set ℕ))
    (hp : ∀ i ∈ Icc 1 K, p i ≤ s i + 2*Q ∧ s i ≤ p i + 2*Q)
    (P : ℕ → Prop) [DecidablePred P] {D E : ℝ} (hd : 0 ≤ D)
    (hc : ∀ r ≤ K, |D * (((Icc 1 r).filter (fun n => P (p n))).card:ℝ) - r| ≤ E)
    {t : ℕ} (ht : t ≤ N) :
    |(q:ℝ)*D*((((Icc 1 K).image p).filter (fun j => j ≤ t ∧ P j)).card:ℝ) -
      target a t| ≤ (q:ℝ)*E + 4*Q + q := by
  let M (x : ℕ) := (Icc 1 (rankAt a q x)).filter (fun i => P (p i))
  let T := (Icc 1 K).filter (fun i => p i ≤ t ∧ P (p i))
  have heq : (((Icc 1 K).image p).filter (fun j => j ≤ t ∧ P j)).card = T.card := by
    rw [filter_image]
    exact card_image_of_injOn (hinj.mono (by exact_mod_cast filter_subset _ _))
  rw [heq]
  have hk (x : ℕ) (hx : x ≤ N) := rank_cap ha g.qpos g.count hx
  have h₁ : M (t-2*Q) ⊆ T := by
    intro i hi
    obtain ⟨hi,hpi⟩ := mem_filter.mp hi
    obtain ⟨hi1,hix⟩ := mem_Icc.mp hi
    have hx : t-2*Q ≤ N := by omega
    have hiK := mem_Icc.mpr ⟨hi1,hix.trans (hk _ hx)⟩
    have hu := (hw i hiK _ hx).mpr hix
    have hs' := (hs i hiK).1
    have hp' := (hp i hiK).1
    exact mem_filter.mpr ⟨hiK,by omega,hpi⟩
  have h₂ : T ⊆ M (min N (t+2*Q)) := by
    intro i hi
    obtain ⟨hi,hpt,hpi⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,?_⟩,hpi⟩
    apply (hw i hi _ (min_le_left _ _)).mp
    have hs' := (hs i hi).2
    have hp' := (hp i hi).2
    omega
  have hm (x : ℕ) (hx : x ≤ N) :
      |(q:ℝ) * D * (M x).card - target a x| ≤ q*E + q := by
    have ha₁ := abs_le.mp (hc _ (hk x hx))
    have he := rank_close ha g.qpos hx
    have hq := Nat.cast_nonneg (α:=ℝ) q
    unfold M
    apply abs_le.mpr
    constructor <;> linarith [mul_le_mul_of_nonneg_left ha₁.1 hq,
      mul_le_mul_of_nonneg_left ha₁.2 hq]
  have hqd : 0 ≤ (q:ℝ)*D := by positivity
  apply abs_le.mpr
  constructor
  · have he := (abs_le.mp (hm (t-2*Q) (by omega))).1
    have hlt := (target_inc ha (Nat.sub_le t (2*Q)) ht).2
    have hb : (t:ℝ) ≤ ((t-2*Q:ℕ):ℝ)+2*Q := by
      exact_mod_cast (show t ≤ t-2*Q+2*Q by omega)
    have hf : ((M (t-2*Q)).card:ℝ) ≤ T.card := by exact_mod_cast card_le_card h₁
    linarith [mul_le_mul_of_nonneg_left hf hqd]
  · have he := (abs_le.mp (hm (min N (t+2*Q)) (min_le_left _ _))).2
    have hgt := (target_inc ha (show t ≤ min N (t+2*Q) by omega) (min_le_left _ _)).2
    have hb : ((min N (t+2*Q):ℕ):ℝ) ≤ t+2*(Q:ℝ) := by
      exact_mod_cast (show min N (t+2*Q) ≤ t+2*Q by omega)
    have hf : (T.card:ℝ) ≤ (M (min N (t+2*Q))).card := by exact_mod_cast card_le_card h₂
    linarith [mul_le_mul_of_nonneg_left hf hqd]

end TH
end

-- Total variation and cumulative mass of the resulting signed indicator.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem sum_selector (q : ℕ) {A : Finset ℕ} (hp : ∀ i ∈ A, 1 ≤ i) (t : ℕ) :
    (∑ i ∈ Icc 1 t, if i ∈ A then (q:ℝ) else 0) =
     q * ((A.filter (fun i => i ≤ t)).card:ℝ) := by
  have he : ((Icc 1 t).filter (fun i => i ∈ A)) = A.filter (fun i => i ≤ t) := by
    ext i
    simp only [mem_filter,mem_Icc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hp i h.1,h.2⟩,h.1⟩⟩
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]

theorem mass_z (q : ℕ) {A : Finset ℕ} (hp : ∀ i ∈ A, 1 ≤ i) (t : ℕ) :
    mass (z q A) t = (q:ℝ)*((A.filter (fun i => i ≤ t)).card:ℝ) - t := by
  have hz (i) : z q A i = (if i ∈ A then (q:ℝ) else 0) - 1 := by
    by_cases h : i ∈ A <;> simp [z,h]
  unfold mass
  simp_rw [hz]
  rw [sum_sub_distrib,sum_selector q hp]
  simp

theorem total_z {q N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hN : q*A.card=N) :
    ∑ i ∈ Icc 1 N, |z q A i| ≤ 2*(N:ℝ) := by
  have hz (i) : |z q A i| ≤ (if i ∈ A then (q:ℝ) else 0) + 1 := by
    by_cases h : i ∈ A
    · simp only [z,ite_eq_left h]
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) q], by linarith⟩
    · simp [z,h]
  have he : A.filter (fun i => i ≤ N) = A := filter_true_of_mem fun i hi => (mem_Icc.mp (hA hi)).2
  apply le_trans (sum_le_sum (s:=Icc 1 N) (fun i _ => hz i))
  rw [sum_add_distrib,sum_selector q (fun i hi => (mem_Icc.mp (hA hi)).1),he,
    ← Nat.cast_mul,hN]
  simp
  linarith

end TH
end

-- Apply the rank bound once without a residue condition, then for each class.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem realize {N q K Q : ℕ} {a : Seq} (g : Geometry q K Q N) (ha : Good a N 16) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ q*A.card = N ∧ (∀ i ∈ A, i.Coprime Q) ∧
    (∀ t : ℕ, t ≤ N → |mass (z q A) t - mass a t| ≤ 20*Real.log N ^ 2) ∧
    ∀ d : ℕ, d ∣ Q → ∀ r < d, Nat.Coprime r d → ∀ t : ℕ, t ≤ N →
      |(q:ℝ)*d.totient*((A.filter (fun j => j ≤ t ∧ j % d = r)).card:ℝ) -
        ((t:ℝ) + mass a t)| ≤ 20*Real.log N ^ 3 := by
  obtain ⟨c,hc,hsep,hcycle⟩ := residue_cycle g.Qpos
  obtain ⟨s,hs,hgap,hw⟩ := quantiles ha g.qpos g.count
  obtain ⟨p,hinj,hp⟩ := place g.Qpos g.fit g.room hc hsep (Icc 1 K) hs hgap
  let A := (Icc 1 K).image p
  have hA : A ⊆ Icc 1 N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨(hp j hj).1,(hp j hj).2.1⟩
  have hm (i) (hi : i ∈ Icc 1 K) := (hp i hi).2.2.2.2
  have hq := g.qbound
  have hL : 1 ≤ Real.log N := le_trans (by exact_mod_cast g.qpos) hq
  have hq2 : (q:ℝ) ≤ Real.log N ^ 2 := by nlinarith
  refine ⟨A,hA,?_,?_,?_,?_⟩
  · unfold A
    rw [card_image_of_injOn hinj]
    simpa using g.count
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (hp j hj).2.2.1
  · intro t ht
    have hb := moved_count g ha hs hw hinj hm (fun _ => True) (D:=1) (E:=0)
      (by norm_num) (fun r _ => by simp) ht
    have he : (A.filter (fun j => j ≤ t ∧ True)) = A.filter (fun j => j ≤ t) := by simp
    rw [mass_z q (fun i hi => (mem_Icc.mp (hA hi)).1)]
    rw [sub_sub]
    change |(q:ℝ) * ((A.filter _).card:ℝ) - target a t| ≤ _
    change |(q:ℝ) * 1 * ((A.filter (fun j => j ≤ t ∧ True)).card:ℝ) - target a t| ≤ _ at hb
    rw [he,mul_one] at hb
    linarith [g.Qbound, sq_nonneg (Real.log N)]
  · intro d hd r hr hcop t ht
    have hcnt (u : ℕ) (hu : u ≤ K) :
        |(d.totient:ℝ) * (((Icc 1 u).filter (fun i => p i % d = r)).card:ℝ) - u| ≤ Q := by
      have he : (Icc 1 u).filter (fun i => p i % d = r) =
          (Icc 1 u).filter (fun i => c i % d = r) := by
        apply filter_congr
        intro i hi
        have hi' := mem_Icc.mp hi
        rw [(hp i (mem_Icc.mpr ⟨hi'.1,hi'.2.trans hu⟩)).2.2.2.1 d hd]
      rw [he]
      exact hcycle d hd r hr hcop u
    apply (moved_count g ha hs hw hinj hm (fun j => j % d = r)
      (Nat.cast_nonneg _) hcnt ht).trans
    have h₁ : (q:ℝ)*Q ≤ Real.log N ^ 3 := by
      rw [show Real.log N ^ 3 = Real.log N * Real.log N ^ 2 by ring]
      exact mul_le_mul hq g.Qbound (by positivity) (by linarith)
    have h₂ : Real.log N ^ 2 ≤ Real.log N ^ 3 := pow_le_pow_right₀ hL (by decide)
    linarith [g.Qbound, sq_nonneg (Real.log N)]

end TH
end

-- Control the short windows by an absolute sum estimate, and the long ones
-- by the uniform bound on the cumulative error. Swap sums for the peak estimate.
noncomputable section
namespace TH
open Finset
open scoped Classical

namespace KS

variable {N : ℕ} {a b : Seq}

theorem a_mass (ha : Good a N 16) : (∑ i ∈ Icc 1 N, |a i|) ≤ (N:ℝ) := by
  apply (sum_le_sum (s:=Icc 1 N) (f:=fun i => |a i|) (g:=fun _ => (1:ℝ)) ha.2.1).trans
  simp [Nat.card_Icc]

theorem tri (a b : Seq) (N : ℕ) :
    (∑ i ∈ Icc 1 N, a i * mass b (N-i)) =
      ∑ j ∈ Icc 1 N, ∑ i ∈ Icc 1 N, if i+j ≤ N then a i * b j else 0 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hi' := (mem_Icc.mp hi).2
  have he : (Icc 1 N).filter (fun j => i+j ≤ N) = Icc 1 (N-i) := by
    ext j
    simp only [mem_filter,mem_Icc]
    omega
  rw [← sum_filter,he,mass,mul_sum]

theorem tri_swap (a b : Seq) (N : ℕ) :
    (∑ i ∈ Icc 1 N, a i * mass b (N-i)) = ∑ i ∈ Icc 1 N, b i * mass a (N-i) := by
  rw [tri,tri,sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [add_comm, mul_comm]

theorem tri_err (f : Seq)
    (h : ∀ t : ℕ, t ≤ N → |mass b t - mass a t| ≤ 20*Real.log N^2) :
    |(∑ i ∈ Icc 1 N, f i * mass b (N-i)) - (∑ i ∈ Icc 1 N, f i * mass a (N-i))| ≤
      (∑ i ∈ Icc 1 N, |f i|) * (20*Real.log N^2) := by
  rw [← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ (Nat.sub_le _ _)) (abs_nonneg _)

theorem tri_self (a : Seq) (N : ℕ) :
    S a N N = ∑ i ∈ Icc 1 N, a i * mass a (N-i) := by
  simp only [S,min_self,mass,min_eq_right (Nat.sub_le _ _)]

theorem tri_bound (ha : Good a N 16) (hb : (∑ i ∈ Icc 1 N, |b i|) ≤ 2*(N:ℝ))
    (h : ∀ t : ℕ, t ≤ N → |mass b t - mass a t| ≤ 20*Real.log N^2) :
    |S b N N - S a N N| ≤ 100*N*Real.log N^2 := by
  rw [tri_self,tri_self]
  have hb' := tri_err b h
  have ha' := tri_err a h
  rw [tri_swap b a] at hb'
  apply (abs_sub_le _ (∑ i ∈ Icc 1 N, a i * mass b (N-i)) _).trans
  apply (add_le_add hb' ha').trans
  have h₁ := mul_le_mul_of_nonneg_right (a_mass ha) (by positivity : 0 ≤ 20*Real.log N^2)
  have h₂ := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 20*Real.log N^2)
  linarith only [h₁,h₂,(by positivity : 0 ≤ (N:ℝ)*Real.log N^2)]

theorem wm (a : Seq) (N d x : ℕ) :
    D a N d x = mass a (min x N) - mass a (min (x-d) N) := by
  unfold mass D
  have hu : Icc 1 (min x N) = Icc 1 (min (x-d) N) ∪ Ioc (x-d) (min x N) := by
    ext i
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 (min (x-d) N)) (Ioc (x-d) (min x N)) := by
    rw [disjoint_left]
    simp only [mem_Icc,mem_Ioc]
    intros
    omega
  rw [hu,sum_union hd]
  ring

theorem window_bound (d x : ℕ)
    (h : ∀ t : ℕ, t ≤ N → |mass b t - mass a t| ≤ 20*Real.log N^2) :
    |D b N d x - D a N d x| ≤ 40*Real.log N^2 := by
  rw [wm,wm,abs_le]
  have h₁ := abs_le.mp (h _ (min_le_right x N))
  have h₂ := abs_le.mp (h _ (min_le_right (x-d) N))
  constructor <;> linarith

theorem sum_window (a : Seq) (N d : ℕ) :
    (∑ x ∈ Icc 1 (2*N), |D a N d x|) ≤ (d:ℝ) * ∑ i ∈ Icc 1 N, |a i| := by
  calc
    _ ≤ ∑ x ∈ Icc 1 (2*N), ∑ i ∈ Icc 1 N, if i ≤ x ∧ x < i+d then |a i| else 0 := by
      apply sum_le_sum
      intro x _
      have he : (Icc 1 N).filter (fun i => i ≤ x ∧ x < i+d) = Ioc (x-d) (min x N) := by
        ext i
        simp only [mem_filter,mem_Icc,mem_Ioc]
        omega
      rw [← sum_filter,he,D]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro i _
      rw [← sum_filter]
      have hs : (Icc 1 (2*N)).filter (fun x => i ≤ x ∧ x < i+d) ⊆ Ico i (i+d) :=
        fun _ hx => mem_Ico.mpr (mem_filter.mp hx).2
      apply (sum_le_sum_of_subset_of_nonneg hs (f:=fun _ => |a i|) fun _ _ _ => abs_nonneg _).trans
      simp [Nat.card_Ico]

theorem sum_err (d : ℕ) (ha : Good a N 16) (hb : (∑ i ∈ Icc 1 N, |b i|) ≤ 2*(N:ℝ)) :
    (∑ x ∈ Icc 1 (2*N), |D b N d x - D a N d x|) ≤ 3*d*(N:ℝ) := by
  apply (sum_le_sum (s:=Icc 1 (2*N)) (fun x _ => abs_sub _ _ :
    ∀ x ∈ Icc 1 (2*N), |D b N d x - D a N d x| ≤ |D b N d x| + |D a N d x|)).trans
  rw [sum_add_distrib]
  apply (add_le_add (sum_window b N d) (sum_window a N d)).trans
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left (a_mass ha) (Nat.cast_nonneg (α:=ℝ) d)]


theorem low_log {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ N) :
    1/2 ≤ Real.log (2*(N:ℝ)/d) := by
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  refine h₂.trans (Real.log_le_log (by norm_num) ?_)
  rw [le_div_iff₀ (by positivity)]
  gcongr

theorem short_log (hN : 16 ≤ N) {d : ℕ} (hd : 1 ≤ d) (hs : d^2 ≤ N) :
    Real.log (N:ℝ)^2 ≤ 4 * Real.log (2*(N:ℝ)/d)^2 := by
  have h₁ : (d:ℝ)^2 ≤ N := by exact_mod_cast hs
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow] at h₂
  push_cast at h₂
  have h₃ := Real.log_le_log (by positivity : (0:ℝ) < (N:ℝ)/d)
    (show (N:ℝ)/d ≤ 2*N/d from div_le_div_of_nonneg_right (by linarith) (by positivity))
  rw [Real.log_div (by positivity) (by positivity)] at h₃
  have h₄ : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have h₅ : Real.log N ≤ 2 * Real.log (2*(N:ℝ)/d) := by linarith
  apply (pow_le_pow_left₀ h₄ h₅ 2).trans_eq
  ring

theorem err_square (hN : 16 ≤ N) (hbig : Real.log N^8 ≤ (N:ℝ))
    (ha : Good a N 16) (hb : (∑ i ∈ Icc 1 N, |b i|) ≤ 2*(N:ℝ))
    (h : ∀ t : ℕ, t ≤ N → |mass b t - mass a t| ≤ 20*Real.log N^2)
    {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ N) :
    (∑ x ∈ Icc 1 (2*N), (D b N d x - D a N d x)^2) ≤
      12800*d*N*Real.log (2*(N:ℝ)/d)^2 := by
  rcases le_total (d^2) N with hs|hs
  · calc
      _ ≤ ∑ x ∈ Icc 1 (2*N), (40*Real.log N^2) * |D b N d x - D a N d x| := by
        apply sum_le_sum
        intro x _
        rw [← sq_abs,sq]
        exact mul_le_mul_of_nonneg_right (window_bound d x h) (abs_nonneg _)
      _ ≤ (40*(4*Real.log (2*(N:ℝ)/d)^2)) * (3*d*(N:ℝ)) := by
        rw [← mul_sum]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (short_log hN hd hs) (by norm_num))
          (sum_err d ha hb) (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
      _ ≤ _ := by
        have hp : 0 ≤ (d:ℝ)*N*Real.log (2*(N:ℝ)/d)^2 := by positivity
        linarith only [hp]
  · have h₁ : (N:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hs
    have h₂ : Real.log N^4 ≤ (d:ℝ) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [← pow_mul]
      exact hbig.trans h₁
    have h₃ : (1:ℝ)/4 ≤ Real.log (2*(N:ℝ)/d)^2 := by
      have ht := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/2 by norm_num) (low_log hd hd') 2
      linarith only [ht]
    calc
      _ ≤ ∑ _x ∈ Icc 1 (2*N), (40*Real.log N^2)^2 := by
        apply sum_le_sum
        intro x _
        exact sq_le_sq.mpr ((window_bound d x h).trans (le_abs_self _))
      _ = 3200 * N * Real.log (N:ℝ)^4 := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
        push_cast
        ring
      _ ≤ 3200 * N * (d:ℝ) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = 12800*d*N*((1:ℝ)/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)

end KS

theorem stable {a b : Seq} {N : ℕ} (hN : 16 ≤ N) (hbig : Real.log N ^ 8 ≤ (N:ℝ))
    (ha : Good a N 16) (hb : ∑ i ∈ Icc 1 N, |b i| ≤ 2*(N:ℝ))
    (h : ∀ t : ℕ, t ≤ N → |mass b t - mass a t| ≤ 20*Real.log N ^ 2) :
    Energy b N 100000 ∧ |S b N N - S a N N| ≤ 100*N*Real.log N ^ 2 := by
  refine ⟨?_,KS.tri_bound ha hb h⟩
  intro d hd hd'
  calc
    _ ≤ ∑ x ∈ Icc 1 (2*N), 2 * (D a N d x ^ 2 + (D b N d x - D a N d x)^2) := by
      apply sum_le_sum
      intro x _
      linarith only [sq_nonneg (D b N d x - 2*D a N d x)]
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      have hp : 0 ≤ (d:ℝ)*N*Real.log (2*(N:ℝ)/d)^2 := by positivity
      linarith only [ha.1 d hd hd',KS.err_square hN hbig ha hb h hd hd',hp]

end TH
end

-- Use the count bound for short intervals and the discrepancy bound for long ones.
noncomputable section
namespace TH
open Finset
open scoped Classical
namespace KAP

theorem count_bound {d r l u : ℕ} {A : Finset ℕ}
    (hd : 0 < d) (hr : r < d) (hu : l ≤ u) :
    (((A ∩ Icc l u).filter fun j => j % d = r).card:ℝ) ≤
      1 + ((Icc l u).card:ℝ)/d.totient := by
  let L := (l+d-(r+1))/d
  let U := (u-r)/d
  let W := (A ∩ Icc l u).filter fun j => j % d = r
  have hh (i : ℕ) (hi : i ∈ W) : l ≤ i ∧ i ≤ u ∧ i = i/d*d+r := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    obtain ⟨h₃,h₄⟩ := mem_Icc.mp (mem_inter.mp h₁).2
    have he := Nat.mod_add_div i d
    rw [h₂,mul_comm] at he
    exact ⟨h₃,h₄,by omega⟩
  have hw : W.card ≤ (Icc L U).card := by
    apply card_le_card_of_injOn (fun i => i/d)
    · intro i hi
      have hx := hh i hi
      change i/d ∈ Icc L U
      refine mem_Icc.mpr ⟨Nat.le_of_lt_succ ?_,?_⟩
      · unfold L
        rw [Nat.div_lt_iff_lt_mul hd,Nat.succ_mul]
        omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
    · intro i hi j hj he
      have hx := hh i hi
      have hy := hh j hj
      dsimp at he
      rw [he] at hx
      omega
  have hc : W.card*d ≤ d + (Icc l u).card := by
    apply (Nat.mul_le_mul_right d hw).trans
    rw [Nat.card_Icc,Nat.card_Icc]
    by_cases h₁ : U < L
    · rw [Nat.sub_eq_zero_of_le h₁,zero_mul]
      omega
    by_cases h₂ : u < r
    · have he : U = 0 := by simp [U,Nat.sub_eq_zero_of_le h₂.le]
      have h₃ : L = 0 := le_antisymm ((not_lt.mp h₁).trans_eq he) (Nat.zero_le _)
      rw [he,h₃]
      simp
    have hl : l+d-(r+1) < (L+1)*d :=
      (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self L)
    have hm : U*d ≤ u-r := Nat.div_mul_le_self _ _
    rw [Nat.succ_mul] at hl
    rw [Nat.sub_mul,Nat.succ_mul]
    omega
  have ht : (0:ℝ) < d.totient := by exact_mod_cast (Nat.totient_pos.mpr hd)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  calc
    _ ≤ 1 + ((Icc l u).card:ℝ)/d := by
      rw [← mul_div_cancel_right₀ (1:ℝ) hd'.ne',← add_div,le_div_iff₀ hd',one_mul]
      exact_mod_cast hc
    _ ≤ _ := by
      gcongr
      exact Nat.totient_le d

theorem extract {q N d r : ℕ} {a : Seq} {A : Finset ℕ}
    (ha : ∀ l v : ℕ, 1 ≤ l → l ≤ v → v ≤ N →
      |∑ j ∈ Icc l v, a j| ≤ 16*Real.sqrt (1+((Icc l v).card:ℝ))*Real.log N ^ 2)
    (hb : ∀ t : ℕ, t ≤ N →
      |(q:ℝ)*d.totient*((A.filter (fun j => j ≤ t ∧ j % d = r)).card:ℝ) -
        ((t:ℝ) + mass a t)| ≤ 20*Real.log N ^ 3)
    (l u : ℕ) (hl : 1 ≤ l) (hu : l ≤ u) (hun : u ≤ N) :
    |(q:ℝ)*d.totient*((A ∩ Icc l u).filter fun j => j % d = r).card - (Icc l u).card| ≤
      40*Real.log N ^ 3 + 16*Real.sqrt (1+((Icc l u).card:ℝ))*Real.log N ^ 2 := by
  let W := (A ∩ Icc l u).filter fun j => j % d = r
  let C (t : ℕ) := A.filter (fun j => j ≤ t ∧ j % d = r)
  have he₁ : C (l-1) ∪ W = C u := by
    ext j
    by_cases hj : j ∈ A
    · simp [C,W,hj]
      by_cases hk : j % d = r <;> simp [hk]
      omega
    · simp [C,W,hj]
  have hd₁ : Disjoint (C (l-1)) W := by
    rw [disjoint_left]
    intro j hj hk
    simp only [C,W,mem_filter,mem_inter,mem_Icc] at hj hk
    omega
  have he₂ : Icc 1 (l-1) ∪ Icc l u = Icc 1 u := by
    ext j
    simp only [mem_union,mem_Icc]
    omega
  have hd₂ : Disjoint (Icc 1 (l-1)) (Icc l u) := by
    rw [disjoint_left]
    intro j hj hk
    simp only [mem_Icc] at hj hk
    omega
  have h₁ : ((C u).card:ℝ) = (C (l-1)).card + (W.card:ℝ) := by
    rw [← he₁,card_union_of_disjoint hd₁,Nat.cast_add]
  have h₂ : mass a u = mass a (l-1) + ∑ j ∈ Icc l u, a j := by
    rw [mass,← he₂,sum_union hd₂,mass]
  have h₃ : (u:ℝ) = (↑(l-1:ℕ):ℝ) + (Icc l u).card := by
    exact_mod_cast (show u = l-1+(Icc l u).card by rw [Nat.card_Icc];omega)
  have hx := hb u hun
  change |(q:ℝ)*d.totient*((C u).card:ℝ) - _| ≤ _ at hx
  rw [h₁,h₂,h₃] at hx
  have hy := hb (l-1) (by omega)
  have hz := ha l u hl hu hun
  unfold C W at hx
  rw [abs_le] at hx hy hz ⊢
  constructor <;> linarith only [hx,hy,hz]


theorem numeric {x y c L Q : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) (hc : 0 ≤ c)
    (hL : 1 ≤ L) (hq : 0 ≤ Q) (hQ : Q ≤ L) (h₀ : c ≤ 1+x/y)
    (he : |Q*y*c-x| ≤ 40*L^3 + 16*Real.sqrt (1+x)*L^2) :
    |Q*c-x/y| ≤ 100000*L^2*Real.sqrt (1+x/y) := by
  have hy' : 0 < y := by linarith
  have hL' : 0 < L := by linarith
  let s := Real.sqrt (1+x/y)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs' : s^2 = 1+x/y := Real.sq_sqrt (by positivity)
  have hm : 0 ≤ x/y := by positivity
  change _ ≤ 100000*L^2*s
  rcases le_total s L with ht|ht
  · have hh : Q*c ≤ L^2*s := by
      calc
        _ ≤ L*(1+x/y) := mul_le_mul hQ h₀ hc hL'.le
        _ = L*s*s := by rw [← hs'];ring
        _ ≤ L*L*s := by gcongr
        _ = _ := by ring
    have h₂ : x/y ≤ L^2*s := by
      calc
        _ ≤ s*s := by rw [← sq,hs'];linarith
        _ ≤ L^2*s := mul_le_mul_of_nonneg_right (ht.trans (by nlinarith)) hs
    rw [abs_le]
    constructor <;> linarith only [hh,h₂,hm,mul_nonneg hq hc]
  · have hv : Real.sqrt (1+x) ≤ y*s := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨mul_nonneg hy'.le hs,?_⟩
      rw [mul_pow,hs']
      calc
        _ ≤ y+x := by linarith
        _ = y*(1+x/y) := by rw [mul_add,mul_one,mul_div_cancel₀ _ hy'.ne']
        _ ≤ y^2*(1+x/y) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h₁ : L ≤ y*s := ht.trans (le_mul_of_one_le_left hs hy)
    apply le_of_mul_le_mul_left _ hy'
    rw [← abs_of_pos hy',← abs_mul,abs_of_pos hy',mul_sub,mul_div_cancel₀ _ hy'.ne',
      show y*(Q*c) = Q*y*c by ring]
    apply he.trans
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg L)
    have h₃ := mul_le_mul_of_nonneg_right hv (sq_nonneg L)
    linarith only [h₂,h₃,mul_nonneg (mul_nonneg hy'.le hs) (sq_nonneg L)]

end KAP

theorem interval_ap {q N d r : ℕ} {a : Seq} {A : Finset ℕ}
    (hd : 0 < d) (hr : r < d) (hL : 1 ≤ Real.log N) (hq : (q:ℝ) ≤ Real.log N)
    (ha : ∀ l v : ℕ, 1 ≤ l → l ≤ v → v ≤ N →
      |∑ j ∈ Icc l v, a j| ≤ 16*Real.sqrt (1+((Icc l v).card:ℝ))*Real.log N ^ 2)
    (hb : ∀ t : ℕ, t ≤ N →
      |(q:ℝ)*d.totient*((A.filter (fun j => j ≤ t ∧ j % d = r)).card:ℝ) -
        ((t:ℝ) + mass a t)| ≤ 20*Real.log N ^ 3)
    (l u : ℕ) (hl : 1 ≤ l) (hu : l ≤ u) (hun : u ≤ N) :
    let J := Icc l u
    let m := (J.card:ℝ)/d.totient
    |(q:ℝ)*((A ∩ J).filter fun j => j % d = r).card-m| ≤
      100000*Real.log N ^ 2*Real.sqrt (1+m) := by
  have ht : (1:ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  exact KAP.numeric (Nat.cast_nonneg _) ht (Nat.cast_nonneg _) hL (Nat.cast_nonneg _) hq
    (KAP.count_bound hd hr hu) (KAP.extract ha hb l u hl hu hun)

end TH
end

-- Take the scale large enough that the loss of two logarithms per unit
-- length is absorbed by the main term with three logarithms.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem conclusion :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ X : ℕ, ∃ q ≥ max 3 X,
    let N := size q
    let L := Real.log N
    let Q := wheel L
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ q*A.card = N ∧ (∀ i ∈ A, i.Coprime Q) ∧
     Energy (z q A) N B ∧ c*N*L^3 ≤ |S (z q A) N N| ∧
     ∀ d : ℕ, d ∣ Q → ∀ r < d, Nat.Coprime r d → ∀ l u : ℕ, 1 ≤ l → l ≤ u → u ≤ N →
     let J := Icc l u
     let m := (J.card:ℝ)/d.totient
     |(q:ℝ)*((A ∩ J).filter fun j => j % d = r).card-m| ≤ B*L^2*Real.sqrt (1+m) := by
  refine ⟨100000,1/2809856,by norm_num,by norm_num,?_⟩
  intro X
  let m := X+1000000000
  have hm : 8 ≤ m := by unfold m; omega
  have hm' : 1 ≤ m := by omega
  have hmn : 12*m < lengthN m := Nat.lt_two_pow_self.trans_le (N_lower hm')
  have hN : 16 ≤ lengthN m := by omega
  have hL := (log_bounds hm).1
  have hlarge : 1000000000 ≤ Real.log (lengthN m) :=
    le_trans (by exact_mod_cast (show 1000000000 ≤ m by unfold m; omega)) hL
  have hsmall := log_small (show 0 < lengthN m by omega) (by linarith)
  obtain ⟨g,hd⟩ := geometry (den_bounds hm').1 (show size (den m) = lengthN m from rfl)
    (by omega) (by linarith)
  have hX : max 3 X ≤ den m := by
    have hv : (m:ℝ) = X + 1000000000 := by simp [m]
    have hx : (X:ℝ) + 3 ≤ den m := by linarith
    have hn : X + 3 ≤ den m := by exact_mod_cast hx
    omega
  obtain ⟨a,ha,hpeak,hap⟩ := build_wave hm
  obtain ⟨A,hA,hcard,hcop,hmass,hcount⟩ := realize g ha
  obtain ⟨henergy,htri⟩ := stable hN hsmall ha (total_z hA hcard) hmass
  refine ⟨den m,hX,A,hA,hcard,hcop,henergy,?_,?_⟩
  · have he := abs_sub_abs_le_abs_sub (S a (lengthN m) (lengthN m))
      (S (z (den m) A) (lengthN m) (lengthN m))
    rw [abs_sub_comm] at he
    have hc : 280985600 ≤ Real.log (lengthN m) := by linarith
    have hu := mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ (lengthN m:ℝ)*Real.log (lengthN m)^2)
    change 1/2809856 * (lengthN m:ℝ) * Real.log (lengthN m)^3 ≤
      |S (z (den m) A) (lengthN m) (lengthN m)|
    linarith only [hu,hpeak,he,htri]
  · intro d hd' r hr hr' l u hl hu hun
    exact interval_ap (Nat.pos_of_dvd_of_pos hd' g.Qpos) hr (by linarith) g.qbound
      hap (hcount d hd' r hr hr') l u hl hu hun

end TH
end

theorem Conjectures.TriangleLogSaving.Wmb2 : (open scoped Classical in
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let z := fun (q : ℝ) (U : Finset ℕ) (i : ℕ) => if i ∈ U then q-1 else -1
let size := fun q : ℕ => q * ⌈Real.exp q / q⌉₊
∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ X : ℕ, ∃ q ≥ max 3 X,
let N := size q
let L := Real.log N
let Q := ∏ p ∈ (Finset.Icc 2 ⌊Real.log L⌋₊).filter Nat.Prime, p
∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ q*A.card = N ∧ (∀ i ∈ A, i.Coprime Q) ∧
 Energy (z q A) N B ∧ c*N*L^3 ≤ |S (z q A) N N| ∧
 ∀ d : ℕ, d ∣ Q → ∀ r < d, Nat.Coprime r d → ∀ l u : ℕ, 1 ≤ l → l ≤ u → u ≤ N →
 let J := Finset.Icc l u
 let m := (J.card:ℝ)/d.totient
 |(q:ℝ)*((A ∩ J).filter fun j => j % d = r).card-m| ≤ B*L^2*Real.sqrt (1+m)) := by
  exact TH.conclusion
