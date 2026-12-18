import Mathlib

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
def lengthN (m : ℕ) : ℕ := 32*m^2*period m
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
  unfold lengthN
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem eight_pow {m : ℕ} (hm : 6 ≤ m) : 8*m ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem N_upper {m : ℕ} (hm : 6 ≤ m) : lengthN m ≤ 2^(14*m) := by
  have hb := Nat.pow_le_pow_left (eight_pow hm) 2
  rw [mul_pow,← pow_mul] at hb
  unfold lengthN period
  apply (Nat.mul_le_mul_right _ (show 32*m^2 ≤ 2^(m*2) by norm_num at hb; omega)).trans
  rw [← pow_add,show m*2+12*m=14*m by omega]

theorem d_window {m d : ℕ} (hm : 6 ≤ m) (hd : d^2 ≤ lengthN m) :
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

theorem log_bounds {m : ℕ} (hm : 6 ≤ m) :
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

theorem repeated_energy {m : ℕ} (hm : 6 ≤ m) (L : Layout (lengthN m) (allAddr m) (tents m)) :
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
    _ = 3 * (lengthN m:ℝ) * ((m:ℝ)^2 * min (h:ℝ) (width m m)) := by
      rw [lengthN]
      push_cast
      ring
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
    (m:ℝ)^3 * lengthN m / 128 ≤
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
    _ = ∑ _ ∈ range m, (m:ℝ)^4 * period m / 4 := by
      rw [sum_const,card_range,nsmul_eq_mul,lengthN]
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

theorem construct :
    ∃ B u : ℝ, 0 < B ∧ 0 < u ∧
    ∀ X : ℕ, ∃ N : ℕ, 16 ≤ N ∧ X ≤ N ∧
    ∃ a : Seq, Good a N B ∧ u*N*Real.log N^3 ≤ |S a N N| ∧
    ∀ d r l v : ℕ, 1 ≤ d → d^2 ≤ N → r < d → 1 ≤ l → l ≤ v → v ≤ N →
    let J := Icc l v
    |∑ j ∈ J.filter (fun j => j % d = r), a j| ≤
      B*Real.sqrt (1+(J.card:ℝ)/d)*Real.log N^2 := by
  refine ⟨16,1/351232,by norm_num,by norm_num,?_⟩
  intro X
  obtain ⟨m,hm⟩ : ∃ m, 16+X ≤ m := ⟨_,le_rfl⟩
  have hm6 : 6 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hx : 12*m < lengthN m := Nat.lt_two_pow_self.trans_le (N_lower hm1)
  have L := tents_layout hm1
  obtain ⟨h₁,h₂⟩ := log_bounds hm6
  refine ⟨lengthN m,by omega,by omega,sheet (allAddr m) (tents m),
    ⟨repeated_energy hm6 L,fun _ hi => bounded_sheet L (mem_Icc.mp hi).1,?_⟩,?_,?_⟩
  · rw [sheet_sum L,roof_end L le_rfl]
  · calc
      _ ≤ 1/351232 * (lengthN m:ℝ) * (14*(m:ℝ))^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((Nat.cast_nonneg _).trans h₁) h₂ 3)
          (by positivity)
      _ = (m:ℝ)^3 * lengthN m / 128 := by ring
      _ ≤ _ := (repeated_peak hm1).trans (le_abs_self _)
  · intro d r l v hd hb hr hl hv hn J
    have hap := ap_bound L (W:=width m 0) (width_pos m 0) (sq_nonneg (m:ℝ))
      (fun b _ => width_min m b.1.1) (fun b _ => (amp_sq m b.1.1).le)
      hd (d_window hm6 hb) hr hl hv hn
    exact le_trans hap
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2) (by positivity))

end TH
end

theorem Conjectures.TriangleLogSaving.H12 : (open scoped Classical in
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let Good := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  Energy a N B ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0
∃ B u : ℝ, 0 < B ∧ 0 < u ∧
∀ X : ℕ, ∃ N : ℕ, 16 ≤ N ∧ X ≤ N ∧
∃ a : ℕ → ℝ, Good a N B ∧ u*N*Real.log N^3 ≤ |S a N N| ∧
∀ d r l v : ℕ, 1 ≤ d → d^2 ≤ N → r < d → 1 ≤ l → l ≤ v → v ≤ N →
let J := Finset.Icc l v
|∑ j ∈ J.filter (fun j => j % d = r), a j| ≤
  B*Real.sqrt (1+(J.card:ℝ)/d)*Real.log N^2) := by
  exact TH.construct
