import Mathlib

-- Moving sums and triangular pulses.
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
def A (a : Seq) (N h t : ℕ) : ℝ :=
  (∑ x ∈ Ico 1 t, D a N h x * D a N h (t-x)) / ((h:ℝ)*N)
def I (N : ℕ) : Finset ℕ := (range N).filter fun i =>
  4*2^i ≤ N ∧ Real.log N ≤ (2:ℝ)^i ∧ (2:ℝ)^i*Real.log N^2 ≤ N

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

abbrev Key := ℕ × ℕ × Bool
def keys (m : ℕ) : Finset Key := range (2*m) ×ˢ (range m ×ˢ univ)
def blocks (P U : ℕ) (w : ℕ → ℕ) (a : Seq) (b : Key) : Pulse :=
  let r := b.1
  let i := b.2.1
  let z := 8 * (i+1) * U
  ⟨if b.2.2 then (r+1)*P - z + w i else r*P + z, w i, a i⟩

end TH
end

-- Cumulative sums of slopes and support estimates.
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

-- Each moving sum involves at most two nonzero endpoints.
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

theorem D_count (L : Layout N s p) (h : ℕ) :
    ((Icc 1 (2*N)).filter fun x => D (sheet s p) N h x ≠ 0).card ≤
      ∑ b ∈ s, 4*(p b).w := by
  calc
    _ ≤ (s.biUnion fun b => band (p b) h).card := by
      apply card_le_card
      intro x hx
      have hz := (mem_filter.mp hx).2
      rw [D_expand L] at hz
      obtain ⟨b,hb,hn⟩ := exists_ne_zero_of_sum_ne_zero hz
      exact mem_biUnion.mpr ⟨b,hb,inc_in_band (L.box b hb).1 hn⟩
    _ ≤ _ := card_biUnion_le.trans (sum_le_sum fun _ _ => band_card _ _)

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

-- Sum the scale budgets by telescoping a rational function.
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

theorem keys_sum (m : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ keys m, f b.2.1) = 4*(m:ℝ)*∑ i ∈ range m, f i := by
  simp only [keys, sum_product]
  simp [sum_const,nsmul_eq_mul, ← mul_sum]
  ring

theorem keys_support {m N P U : ℕ} {w : ℕ → ℕ} {a : Seq}
    (L : Layout N (keys m) (blocks P U w a)) (hw : ∀ i < m, w i ≤ U) (h : ℕ) :
    (((Icc 1 (2*N)).filter fun x => D (sheet (keys m) (blocks P U w a)) N h x ≠ 0).card : ℝ) ≤
      16 * (m:ℝ)^2 * U := by
  have ht' : (∑ b ∈ keys m, 4 * (blocks P U w a b).w) ≤ ∑ _b ∈ keys m, 4 * U := by
    apply sum_le_sum
    intro b hb
    exact Nat.mul_le_mul_left 4 (hw _ (mem_range.mp (mem_product.mp (mem_product.mp hb).2).1))
  have hc : (keys m).card = 4*m^2 := by
    simp [keys]
    ring
  rw [sum_const,smul_eq_mul,hc] at ht'
  have he : 4*m^2*(4*U)=16*m^2*U := by ring
  exact_mod_cast ((D_count L h).trans ht').trans_eq he

theorem keys_energy {m N P U : ℕ} {w : ℕ → ℕ} {a : Seq} {Z : ℝ}
    (L : Layout N (keys m) (blocks P U w a))
    (hw : ∀ i, 0 < w i) (hw' : ∀ i, w (i+1) = 2*w i)
    (ha : ∀ i, a i * (w i:ℝ) = Z) {h : ℕ} (hh : 1 ≤ h) :
    (∑ x ∈ Icc 1 (2*N), (D (sheet (keys m) (blocks P U w a)) N h x)^2) ≤
      192 * (m:ℝ) * Z^2 * min (h:ℝ) (w m:ℝ) := by
  apply (D_energy L h).trans
  let f := fun i : ℕ => 8 * (w i:ℝ) * (a i * min (h:ℝ) (w i:ℝ))^2
  change (∑ b ∈ keys m, f b.2.1) ≤ _
  rw [keys_sum]
  have he (i : ℕ) : f i = 8 * Z^2 * ((min (h:ℝ) (w i:ℝ))^2 / (w i:ℝ)) := by
    have hp : 0 < (w i:ℝ) := by exact_mod_cast hw i
    unfold f
    rw [← ha i]
    field_simp
  simp_rw [he]
  rw [← mul_sum]
  have ht' := dyadic_sum m hw hw' (show 0 < (h:ℝ) by exact_mod_cast Nat.lt_of_succ_le hh)
  calc
    _ ≤ 4*(m:ℝ) * (8*Z^2*(6 * min (h:ℝ) (w m:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left ht' (by positivity)
    _ = _ := by ring

end TH
end

-- The active lengths are M = 2^(64 m). A pulse of width w has height Z,
-- with Z squared equal to M. Each width has m squared reflected pairs.
-- Put the centers of a matched pair at sum M minus 16w, and multiply
-- widths by four. This leaves room for the two adjacent scales 8w, 16w.
noncomputable section
namespace TH
open Finset
open scoped Classical

def cv (f g : Seq) (t : ℕ) : ℝ := ∑ x ∈ Ico 1 t, f x * g (t-x)

namespace J
def M (m : ℕ) : ℕ := 2^(64*m)
def Z (m : ℕ) : ℕ := 2^(32*m)
def w (m i : ℕ) : ℕ := 2^(32*m+2*i)
def U (m : ℕ) : ℕ := 2^(34*m)
def T (m : ℕ) : ℕ := 2^(38*m)
def ix (m i : ℕ) : ℕ := 32*m+2*i+3

abbrev Slot := ℕ × ℕ
abbrev Addr := Slot × Bool

def slots (m : ℕ) := range m ×ˢ range (m^2)
def allA (m : ℕ) := slots m ×ˢ (univ : Finset Bool)
def code (m : ℕ) (b : Slot) : ℕ := b.1 * m^2 + b.2
def tag (m : ℕ) (v : ℕ) : ℕ := 4*m^6*v+v^2
def pos (m : ℕ) (b : Slot) : ℕ := 3*(M m / 8) + 64*T m*tag m (code m b)
def amp (m i : ℕ) : ℝ := (Z m:ℝ) / (w m i:ℝ)
def p (m : ℕ) (b : Addr) : Pulse :=
  ⟨if b.2 then M m - pos m b.1 - 16*w m b.1.1 else pos m b.1,
     w m b.1.1, amp m b.1.1⟩
def F (m : ℕ) : Seq := roof (allA m) (p m)
def stage (m : ℕ) : Seq := sheet (allA m) (p m)
def pairA (b c : Addr) : Prop := b.1 = c.1 ∧ b.2 ≠ c.2
def model (m : ℕ) (g : Seq) (i : ℕ) : ℝ := ∑ j ∈ range m,
  if i = ix m j then g j else if i = ix m j + 1 then -g j else 0

theorem M_pos (m : ℕ) : 0 < M m := by unfold M; positivity
theorem T_pos (m : ℕ) : 0 < T m := by unfold T; positivity
theorem Z_pos (m : ℕ) : 0 < Z m := by unfold Z; positivity
theorem w_pos (m i : ℕ) : 0 < w m i := by unfold w; positivity
theorem w_upper {m i : ℕ} (h : i ≤ m) : w m i ≤ U m :=
  Nat.pow_le_pow_right (by decide) (by omega : 32*m+2*i ≤ 34*m)
theorem w_next (m i : ℕ) : w m (i+1) = 4*w m i := by
  rw [w,w,show 32*m+2*(i+1)=2+(32*m+2*i) by omega,pow_add]
  rfl
theorem Z_sq (m : ℕ) : Z m ^ 2 = M m := by
  rw [Z,M,← pow_mul,show 32*m*2=64*m by ring]
theorem w_ix (m i : ℕ) : 2^ix m i = 8*w m i := by
  rw [ix,w,pow_add _ _ 3,mul_comm _ ((2:ℕ)^3)]
  rfl
theorem w_ix' (m i : ℕ) : 2^(ix m i+1) = 16*w m i := by
  rw [pow_succ,w_ix];ring

end J
end TH
end

-- All the paired exponents are admissible near the chosen cutoff.
noncomputable section
namespace TH.J
open Finset
open scoped Classical

theorem twopow_mono {a b : ℕ} (h : a ≤ b) : 2^a ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) h

theorem l2lo : 1/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

theorem l2hi : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_exp (a : ℕ) :
    (a:ℝ)/2 ≤ Real.log ((2^a:ℕ):ℝ) ∧ Real.log ((2^a:ℕ):ℝ) ≤ (a:ℝ) := by
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l2lo (Nat.cast_nonneg (α:=ℝ) a)]
  · linarith only [mul_le_mul_of_nonneg_left l2hi (Nat.cast_nonneg (α:=ℝ) a)]

variable {m N i : ℕ}

theorem mlow (hm : 16 ≤ m) : 2^(60*m) * 4 ≤ M m := by
  rw [show (4:ℕ)=2^2 by rfl,← pow_add]
  exact twopow_mono (by omega : 60*m+2 ≤ 64*m)

theorem mlog (hm : 16 ≤ m) (hn : M m ≤ 4*N) : (m:ℝ) ≤ Real.log N := by
  have h : 2^(60*m) ≤ N := by have := mlow hm;omega
  have h₁ := Real.log_le_log (by positivity : (0:ℝ) < ((2^(60*m):ℕ):ℝ))
    (show ((2^(60*m):ℕ):ℝ) ≤ N by exact_mod_cast h)
  have h₂ := (log_exp (60*m)).1
  push_cast at h₂ h₁
  linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem loghigh (hm : 16 ≤ m) (hn : N ≤ 2*M m) (hp : 0 < N) :
    Real.log N ≤ 65*(m:ℝ) := by
  have h : N ≤ 2^(65*m) := by
    apply hn.trans
    rw [M,← pow_succ']
    exact twopow_mono (by omega)
  have h₁ := Real.log_le_log (by positivity : (0:ℝ) < N)
    (show (N:ℝ) ≤ ((2^(65*m):ℕ):ℝ) by exact_mod_cast h)
  exact (h₁.trans (log_exp (65*m)).2).trans_eq (by push_cast;rfl)

theorem mspace (hm : 16 ≤ m) : 64*U m ≤ T m ∧ m^2*U m ≤ T m ∧
    8*T m ≤ M m ∧ 2^(2*m)*T m ≤ 2^(60*m) := by
  unfold U T M
  refine ⟨?_,?_,?_,?_⟩
  · rw [show (64:ℕ) = 2^6 by rfl,← pow_add]
    exact twopow_mono (by omega)
  · apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left m.lt_two_pow_self.le 2))
    rw [← pow_mul,← pow_add]
    exact twopow_mono (by omega)
  · rw [show (8:ℕ) = 2^3 by rfl,← pow_add]
    exact twopow_mono (by omega)
  · rw [← pow_add]
    exact twopow_mono (by omega)

theorem scale_room (hm : 16 ≤ m) (hi : i < m) (hN : M m ≤ 4*N) (hn : N ≤ 2*M m) :
    ix m i ∈ I N ∧ ix m i + 1 ∈ I N := by
  have hN' : 2^(60*m) ≤ N := by have := mlow hm;omega
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hN'
  have hlo := mlog hm hN
  have hhi := loghigh hm hn hp
  have h₀ : 65*m ≤ 2^(2*m) := by
    have h : 65 ≤ 2^m := (show 65 ≤ (2:ℕ)^7 by decide).trans (twopow_mono (by omega))
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul h m.lt_two_pow_self.le
  suffices ∀ j : ℕ, 2*m ≤ j → j ≤ 36*m → j ∈ I N by
    unfold ix
    exact ⟨this _ (by omega) (by omega),this _ (by omega) (by omega)⟩
  intro j hj htop
  have hsmall : 4*2^j ≤ N := by
    rw [show (4:ℕ)=2^2 by rfl,← pow_add]
    exact (twopow_mono (by omega)).trans hN'
  have hpow : 2^j*(65*m)^2 ≤ N := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₀ 2))
    rw [← pow_mul,← pow_add]
    exact (twopow_mono (by omega)).trans hN'
  refine mem_filter.mpr ⟨mem_range.mpr (by have := j.lt_two_pow_self;omega),hsmall,?_,?_⟩
  · exact hhi.trans (by exact_mod_cast h₀.trans (twopow_mono hj))
  · apply le_trans _ (show (2:ℝ)^j * (65*(m:ℝ))^2 ≤ N by exact_mod_cast hpow)
    have hlog : 0 ≤ Real.log N := (Nat.cast_nonneg _).trans hlo
    gcongr

theorem index_count (hN : 16 ≤ N) : ((I N).card:ℝ) ≤ 3 * Real.log N := by
  have hn : 1 ≤ Real.log N := by
    have hb := Real.log_le_log (by norm_num : (0:ℝ)<((2^4:ℕ):ℝ))
      (show ((2^4:ℕ):ℝ) ≤ N by exact_mod_cast hN)
    exact le_trans (by norm_num) ((log_exp 4).1.trans hb)
  have hs : I N ⊆ range (⌊2 * Real.log N⌋₊ + 1) := by
    intro j hj
    have h : 2^j ≤ N := by have := (mem_filter.mp hj).2.1;omega
    have h₁ := Real.log_le_log (by positivity : (0:ℝ) < ((2^j:ℕ):ℝ))
      (show ((2^j:ℕ):ℝ) ≤ N by exact_mod_cast h)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by linarith [(log_exp j).1])))
  have hc := card_le_card hs
  rw [card_range] at hc
  have h₁ : ((I N).card:ℝ) ≤ ⌊2*Real.log N⌋₊ + (1:ℝ) := by exact_mod_cast hc
  linarith [Nat.floor_le (show (0:ℝ) ≤ 2 * Real.log N by linarith)]

end TH.J
end

-- A moving sum convolution is a second difference of a height convolution.
noncomputable section
namespace TH
open Finset
open scoped Classical

def delta (f : Seq) (h x : ℕ) : ℝ := f x - f (x-h)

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

theorem cv_expand {ι : Type} (s : Finset ι) (p : ι → Seq) (t : ℕ) :
    cv (fun x => ∑ b ∈ s, p b x) (fun x => ∑ b ∈ s, p b x) t =
    ∑ b ∈ s, ∑ c ∈ s, cv (p b) (p c) t := by
  simp only [cv,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact cv_comm (p j) (p i) t

theorem cv_le (f g : Seq) (t : ℕ) :
    |cv f g t| ≤ ((∑ x ∈ Ico 1 t, (f x)^2) + (∑ x ∈ Ico 1 t, (g x)^2))/2 := by
  have he : (∑ x ∈ Ico 1 t, (g (t-x))^2) = ∑ x ∈ Ico 1 t, (g x)^2 := by
    apply sum_nbij' (fun x => t-x) (fun x => t-x) <;>
      simp only [mem_Ico] <;> intros <;> first | omega | trivial
  rw [← he,← sum_add_distrib,div_eq_mul_inv,sum_mul,cv]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro x _
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (f x + g (t-x)),sq_nonneg (f x - g (t-x))]

end TH
end

-- A bound for a single stage, valid on every finite set of positions.
noncomputable section
namespace TH.J
open Finset
open scoped Classical
variable {m h : ℕ}

theorem sumA (m : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ allA m, f b.1.1) = 2*(m:ℝ)^2 * ∑ i ∈ range m, f i := by
  simp only [allA,slots,sum_product]
  simp [sum_const,nsmul_eq_mul,← mul_sum]
  ring

theorem w_sum (m : ℕ) {h : ℝ} (hh : 0 < h) :
    (∑ i ∈ range m, (min h (w m i:ℝ))^2 / (w m i:ℝ)) ≤ 6*min h (U m:ℝ) := by
  let d (i : ℕ) := (2:ℕ)^(32*m+i)
  have h₁ := dyadic_sum (w:=d) (2*m) (fun i => by unfold d; positivity)
    (fun i => by unfold d; rw [← Nat.add_assoc,pow_succ']) hh
  rw [show d (2*m) = U m by unfold d U;rw [show 32*m+2*m=34*m by ring]] at h₁
  apply le_trans _ h₁
  let J := (range m).image (fun i => 2*i)
  have hinj : Set.InjOn (fun i : ℕ => 2*i) (↑(range m)) := by
    intro i _ j _ he
    dsimp at he
    omega
  have hs : J ⊆ range (2*m) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by have := mem_range.mp hj;omega)
  have he := sum_le_sum_of_subset_of_nonneg
    (f:=fun i => (min h (d i:ℝ))^2 / (d i:ℝ)) hs (fun i _ _ => by positivity)
  unfold J at he
  rw [sum_image hinj] at he
  exact he

theorem p_w (m : ℕ) (b : Addr) : (p m b).w = w m b.1.1 := rfl
theorem amp_ht (m i : ℕ) : amp m i * (w m i:ℝ) = Z m := by
  have hp : (0:ℝ) < w m i := by exact_mod_cast w_pos m i
  exact div_mul_cancel₀ _ hp.ne'

theorem pZ (m i : ℕ) (y : ℝ) :
    (w m i:ℝ) * (amp m i * y)^2 = (M m:ℝ) * (y^2/(w m i:ℝ)) := by
  have hp : (0:ℝ) < w m i := by exact_mod_cast w_pos m i
  rw [← Z_sq,Nat.cast_pow,amp]
  field_simp

theorem height_bound (L : Layout (M m) (allA m) (p m)) (x : ℕ) :
    |F m x| ≤ Z m := by
  by_cases h : ∃ b ∈ allA m, ht (p m b) x ≠ 0
  · obtain ⟨b,hb,hx⟩ := h
    have he : F m x = ht (p m b) x := by
      apply sum_eq_single_of_mem b hb
      intro c hc hne
      by_contra hn
      exact hne (L.sep c hc b hb x (live_ht hn) (live_ht hx))
    rw [he,ht,abs_of_nonneg (mul_nonneg (L.amp _ hb).1 (Nat.cast_nonneg _))]
    exact (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.sub_le _ _)) (L.amp b hb).1).trans_eq (amp_ht m _)
  · push Not at h
    unfold F roof
    rw [sum_eq_zero h,abs_zero]
    exact Nat.cast_nonneg _

theorem squares (L : Layout (M m) (allA m) (p m)) (hh : 1 ≤ h) (R : Finset ℕ) :
    (∑ x ∈ R, delta (F m) h x ^ 2) ≤
    96 * (m:ℝ)^2 * M m * min (h:ℝ) (U m:ℝ) := by
  have he (x : ℕ) : delta (F m) h x = D (stage m) (M m) h x := (D_sheet L h x).symm
  simp only [he,stage]
  apply (sum_le_sum fun x _ => D_local_sq L h x).trans
  rw [← mul_sum,sum_comm]
  let f (i : ℕ) := (min (h:ℝ) (w m i:ℝ))^2 / (w m i:ℝ)
  calc
    _ ≤ 2 * ∑ b ∈ allA m, 4 * (M m:ℝ) * f b.1.1 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro b hb
      apply (inc_energy (L.box b hb).1 (L.amp b hb).1 h R).trans_eq
      change 4 * (w m b.1.1:ℝ) * (amp m b.1.1 * min (h:ℝ) (w m b.1.1:ℝ))^2 = _
      rw [mul_assoc,pZ]
      unfold f
      ring
    _ = 2 * (4 * (M m:ℝ) * (2*(m:ℝ)^2 * ∑ i ∈ range m, f i)) := by
      rw [← mul_sum,sumA]
    _ ≤ _ := by
      have hd : (∑ i ∈ range m, f i) ≤ 6 * min (h:ℝ) (U m:ℝ) :=
        w_sum m (by positivity)
      apply le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity))
          (by positivity)) (by norm_num))
      exact le_of_eq (by ring)

def q (m N h : ℕ) : ℝ := cv (delta (F m) h) (delta (F m) h) N / ((h:ℝ)*N)

theorem q_raw (L : Layout (M m) (allA m) (p m)) (hh : 1 ≤ h) (N : ℕ) :
    |cv (delta (F m) h) (delta (F m) h) N| ≤
      96 * (m:ℝ)^2 * M m * min (h:ℝ) (U m:ℝ) := by
  apply (cv_le _ _ N).trans
  linarith only [squares L hh (Ico 1 N)]

end TH.J
end

-- Sidon labels separate all unintended sums of centers. Only matched
-- pairs meet near M. Away from M at most one unordered pair meets.
noncomputable section
namespace TH.J
open Finset

namespace Geo
variable {m : ℕ} {b c d e : Slot}

theorem split_eq {k x y : ℕ} (h₁ : k*x < k*y+k) (h₂ : k*y < k*x+k) : x = y := by
  rw [← Nat.mul_succ] at h₁ h₂
  exact le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h₁))
    (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h₂))

theorem small (hb : b ∈ slots m) : code m b < m^3 := by
  simp only [slots,mem_product,mem_range] at hb
  have h := Nat.mul_le_mul_right (m^2) (show b.1+1 ≤ m from hb.1)
  rw [Nat.succ_mul,show m*m^2 = m^3 by ring] at h
  unfold code
  omega

theorem unique (hb : b ∈ slots m) (hc : c ∈ slots m) (h : code m b = code m c) : b = c := by
  simp only [slots,mem_product,mem_range] at hb hc
  rw [code,code,mul_comm b.1,mul_comm c.1] at h
  have he := split_eq (k:=m^2) (x:=b.1) (y:=c.1) (by omega) (by omega)
  rw [he] at h
  exact Prod.ext he (by omega)

theorem tag_eq {x y z v : ℕ} (hx : x < m^3) (hy : y < m^3) (hz : z < m^3)
    (hv : v < m^3) (h : tag m x + tag m y = tag m z + tag m v) :
    (x = z ∧ y = v) ∨ (x = v ∧ y = z) := by
  have hq {u : ℕ} (hu : u < m^3) : u^2 < m^6 := by
    rw [show m^6 = (m^3)^2 by ring]
    exact Nat.pow_lt_pow_left hu (by decide)
  have hr : x^2 + y^2 < 4*m^6 := by have := hq hx; have := hq hy; omega
  have hs : z^2 + v^2 < 4*m^6 := by have := hq hz; have := hq hv; omega
  unfold tag at h
  have hu : x+y = z+v := by
    apply split_eq (k:=4*m^6) <;> rw [mul_add,mul_add] <;> omega
  have hw : x^2+y^2 = z^2+v^2 := by
    have he := congrArg (fun u => 4*m^6*u) hu
    simp only [mul_add] at he
    omega
  have he : (x:ℤ)+y = z+v := by exact_mod_cast hu
  have hf : (x:ℤ)^2+y^2 = z^2+v^2 := by exact_mod_cast hw
  have hp : ((x:ℤ)-z)*(x-v) = 0 := by
    have hh : (y:ℤ) = z+v-x := by omega
    rw [hh] at hf
    linarith only [hf]
  rcases mul_eq_zero.mp hp with h'|h' <;> omega

theorem sidon (hb : b ∈ slots m) (hc : c ∈ slots m) (hd : d ∈ slots m) (he : e ∈ slots m)
    (h : Nat.dist (pos m b + pos m c) (pos m d + pos m e) ≤ 16*T m) :
    (b=d ∧ c=e) ∨ (b=e ∧ c=d) := by
  have ht := T_pos m
  unfold Nat.dist pos at h
  have hs : tag m (code m b) + tag m (code m c) = tag m (code m d) + tag m (code m e) := by
    apply split_eq (k:=64*T m) <;> rw [mul_add,mul_add] <;> omega
  rcases tag_eq (small hb) (small hc) (small hd) (small he) hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ⟨unique hb hd h₁,unique hc he h₂⟩
  · exact Or.inr ⟨unique hb he h₁,unique hc hd h₂⟩

theorem pos_eq (hb : b ∈ slots m) (hc : c ∈ slots m)
    (h : Nat.dist (pos m b) (pos m c) ≤ 16*T m) : b = c := by
  have hs := sidon hb hb hc hb (by unfold Nat.dist at *;omega)
  exact hs.elim And.left And.right

theorem room (hm : 16 ≤ m) : 32768*T m*m^9 ≤ M m := by
  have h : m ≤ 2^m := (Nat.lt_two_pow_self).le
  calc
    _ ≤ 2^15*2^(38*m)*(2^m)^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 9)
    _ = 2^(15+38*m+m*9) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega : 15+38*m+m*9 ≤ 64*m)

theorem size (hm : 16 ≤ m) (hb : b ∈ slots m) :
    1024*T m ≤ M m ∧ 23*M m ≤ 64*pos m b ∧ 64*pos m b ≤ 25*M m ∧
    32*w m b.1 ≤ T m := by
  have hm9 : 1 ≤ m^9 := Nat.one_le_pow _ _ (by omega)
  have hM : 1024*T m ≤ M m := by
    have h := Nat.mul_le_mul_left (32768*T m) hm9
    rw [mul_one] at h
    have := room hm
    omega
  have ht := T_pos m
  have ht' : tag m (code m b) ≤ 5*m^9 := by
    have h₁ := (small hb).le
    have h₂ := Nat.mul_le_mul_left (4*m^6) h₁
    have h₃ := Nat.pow_le_pow_left h₁ 2
    rw [show (m^3)^2 = m^6 by ring] at h₃
    have h₄ := Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 6 ≤ 9)
    rw [show 4*m^6*m^3=4*m^9 by ring] at h₂
    unfold tag
    omega
  have hs : 64 * (64*T m*tag m (code m b)) ≤ M m := by
    calc
      _ ≤ 64*(64*T m*(5*m^9)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht')
      _ = 20480*T m*m^9 := by ring
      _ ≤ 32768*T m*m^9 := by gcongr;norm_num
      _ ≤ _ := room hm
  unfold pos
  refine ⟨hM,by omega,by omega,?_⟩
  have hi := (mem_range.mp (mem_product.mp hb).1).le
  apply (Nat.mul_le_mul_left 32 (w_upper hi)).trans
  change 2^5*2^(34*m) ≤ 2^(38*m)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Geo

variable {m N : ℕ}

theorem bounds (hm : 16 ≤ m) {b : Addr} (hb : b ∈ allA m) :
    M m / 4 + (p m b).w ≤ (p m b).c ∧ (p m b).c + (p m b).w ≤ 3*M m/4 := by
  rcases b with ⟨b,k⟩
  have hp := Geo.size hm (b:=b) (mem_product.mp hb).1
  cases k <;> simp [p] <;> omega

theorem layout (hm : 16 ≤ m) : Layout (M m) (allA m) (p m) := by
  constructor
  · intro b hb
    have := bounds hm hb
    omega
  · intro b _
    have hw : (Z m:ℝ) ≤ w m b.1.1 := by
      exact_mod_cast (show Z m ≤ w m b.1.1 from
        Nat.pow_le_pow_right (by decide) (by omega : 32*m ≤ 32*m+2*b.1.1))
    exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ hw (Nat.cast_nonneg _)⟩
  · rintro ⟨b,k⟩ hb ⟨c,l⟩ hc x h₁ h₂
    have hb' : b ∈ slots m := (mem_product.mp hb).1
    have hc' : c ∈ slots m := (mem_product.mp hc).1
    have hp := Geo.size hm hb'
    have hq := Geo.size hm hc'
    have ht := T_pos m
    cases k <;> cases l <;> simp [live,p] at h₁ h₂ ⊢
    · exact Geo.pos_eq hb' hc' (by unfold Nat.dist;omega)
    · omega
    · omega
    · exact Geo.pos_eq hb' hc' (by unfold Nat.dist;omega)

theorem center (hm : 16 ≤ m) {b c : Addr} (hb : b ∈ allA m) (hc : c ∈ allA m)
    (he : pairA b c) : (p m b).c + (p m c).c + 16*w m b.1.1 = M m := by
  rcases b with ⟨b,k⟩
  rcases c with ⟨c,l⟩
  obtain ⟨rfl,hne⟩ : b = c ∧ k ≠ l := he
  have hp := Geo.size hm (b:=b) (mem_product.mp hb).1
  cases k <;> cases l <;> simp [p] at hne ⊢ <;> omega

theorem near (hm : 16 ≤ m) (hn : Nat.dist N (M m) ≤ 4*T m) {b c : Addr}
    (hb : b ∈ allA m) (hc : c ∈ allA m)
    (he : Nat.dist N ((p m b).c + (p m c).c) ≤ 3*T m) : pairA b c := by
  rcases b with ⟨b,k⟩
  rcases c with ⟨c,l⟩
  have hb' : b ∈ slots m := (mem_product.mp hb).1
  have hc' : c ∈ slots m := (mem_product.mp hc).1
  have hp := Geo.size hm hb'
  have hq := Geo.size hm hc'
  have ht := T_pos m
  unfold Nat.dist at he hn
  cases k <;> cases l <;> simp [pairA,p] at he ⊢
  · omega
  · exact Geo.pos_eq hb' hc' (by unfold Nat.dist;omega)
  · exact Geo.pos_eq hb' hc' (by unfold Nat.dist;omega)
  · omega


namespace Geo

def side (k l : Bool) : ℕ := if k = l then (if k then 2 else 0) else 1

theorem classify (hm : 16 ≤ m) {b c : Addr}
    (hb : b ∈ allA m) (hc : c ∈ allA m)
    (h : Nat.dist N ((p m b).c + (p m c).c) ≤ 3*T m) :
    side b.2 c.2 = if 8*N < 7*M m then 0 else if 9*M m < 8*N then 2 else 1 := by
  rcases b with ⟨b,k⟩
  rcases c with ⟨c,l⟩
  have hp := size hm (b:=b) (mem_product.mp hb).1
  have hq := size hm (b:=c) (mem_product.mp hc).1
  have ht := T_pos m
  unfold Nat.dist at h
  cases k <;> cases l <;> simp [p,side] at h ⊢ <;> split_ifs <;> omega

theorem order {i j k l : Bool} (h : side i j = side k l) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  cases i <;> cases j <;> cases k <;> cases l <;> simp [side] at h ⊢

theorem aligned (hm : 16 ≤ m) {b c d e : Addr}
    (hb : b ∈ allA m) (hc : c ∈ allA m) (hd : d ∈ allA m) (he : e ∈ allA m)
    (hn : ¬ pairA b c) (h₁ : b.2 = d.2) (h₂ : c.2 = e.2)
    (h : Nat.dist ((p m b).c+(p m c).c) ((p m d).c+(p m e).c) ≤ 6*T m) :
    (b=d ∧ c=e) ∨ (b=e ∧ c=d) := by
  rcases b with ⟨b,k⟩
  rcases c with ⟨c,l⟩
  rcases d with ⟨d,i⟩
  rcases e with ⟨e,j⟩
  change k = i at h₁
  change l = j at h₂
  subst i j
  have hb' : b ∈ slots m := (mem_product.mp hb).1
  have hc' : c ∈ slots m := (mem_product.mp hc).1
  have hd' : d ∈ slots m := (mem_product.mp hd).1
  have he' : e ∈ slots m := (mem_product.mp he).1
  have hp := size hm hb'
  have hq := size hm hc'
  have hr := size hm hd'
  have hs := size hm he'
  unfold Nat.dist at h
  cases k <;> cases l <;> simp [p,pairA] at hn h ⊢
  · exact sidon hb' hc' hd' he' (by unfold Nat.dist;omega)
  · exact (sidon hb' he' hd' hc' (by unfold Nat.dist;omega)).elim
      (fun h' => ⟨h'.1,h'.2.symm⟩) (fun h' => (hn h'.1).elim)
  · exact (sidon hb' he' hd' hc' (by unfold Nat.dist;omega)).elim
      (fun h' => ⟨h'.1,h'.2.symm⟩) (fun h' => (hn h'.1).elim)
  · exact sidon hb' hc' hd' he' (by unfold Nat.dist;omega)

end Geo

theorem far (hm : 16 ≤ m) (hn : 4*T m < Nat.dist N (M m))
    {b c d e : Addr} (hb : b ∈ allA m) (hc : c ∈ allA m) (hd : d ∈ allA m) (he : e ∈ allA m)
    (h₁ : Nat.dist N ((p m b).c + (p m c).c) ≤ 3*T m)
    (h₂ : Nat.dist N ((p m d).c + (p m e).c) ≤ 3*T m) :
    (b=d ∧ c=e) ∨ (b=e ∧ c=d) := by
  have h : ¬ pairA b c := by
    intro ha
    have hp := Geo.size hm (b:=b.1) (mem_product.mp hb).1
    have hx := center hm hb hc ha
    unfold Nat.dist at h₁ hn
    omega
  have hs := (Geo.classify hm hb hc h₁).trans (Geo.classify hm hd he h₂).symm
  have ht : Nat.dist ((p m b).c+(p m c).c) ((p m d).c+(p m e).c) ≤ 6*T m := by
    unfold Nat.dist at h₁ h₂ ⊢
    omega
  rcases Geo.order hs with ⟨hk,hl⟩|⟨hk,hl⟩
  · exact Geo.aligned hm hb hc hd he h hk hl ht
  · rw [add_comm (p m d).c] at ht
    exact (Geo.aligned hm hb hc he hd h hk hl ht).symm

end TH.J
end

-- On the matched diagonal the central half of a tent gives a lower bound.
noncomputable section
namespace TH.J
open Finset

namespace Geo

theorem ht_nn {m : ℕ} (b : Addr) (x : ℕ) : 0 ≤ ht (p m b) x := by
  change 0 ≤ amp m _ * _
  unfold amp
  positivity

theorem cv_nn {m : ℕ} (b c : Addr) (t : ℕ) :
    0 ≤ cv (ht (p m b)) (ht (p m c)) t :=
  sum_nonneg fun x _ => mul_nonneg (ht_nn b x) (ht_nn c (t-x))

theorem half_ht {m x : ℕ} {b : Addr} (hx : 2*Nat.dist (p m b).c x ≤ w m b.1.1) :
    (Z m:ℝ)/2 ≤ ht (p m b) x := by
  have hs : (w m b.1.1:ℝ) ≤ 2*((w m b.1.1 - Nat.dist (p m b).c x:ℕ):ℝ) := by
    exact_mod_cast (show w m b.1.1 ≤ 2*(w m b.1.1 - Nat.dist (p m b).c x) by omega)
  change _ ≤ amp m b.1.1 * ((w m b.1.1 - Nat.dist (p m b).c x:ℕ):ℝ)
  rw [← amp_ht m b.1.1,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hs]) (by unfold amp; positivity)

theorem matched {m i j : ℕ} (hm : 16 ≤ m) (hi : i < m) (hj : j < m^2) :
    (M m:ℝ)*w m i/16 ≤ cv (ht (p m ((i,j),false))) (ht (p m ((i,j),true)))
      (M m - 16*w m i) := by
  let b : Addr := ((i,j),false)
  let c : Addr := ((i,j),true)
  let t := M m - 16*w m i
  have hb : b ∈ allA m := by simp [b,allA,slots,hi,hj]
  have hc : c ∈ allA m := by simp [c,allA,slots,hi,hj]
  have htime : (p m b).c + (p m c).c = t := by
    have he : (p m b).c + (p m c).c + 16*w m i = M m :=
      center hm hb hc (by simp [b,c,pairA])
    unfold t
    omega
  have hw₁ : w m i ≤ (p m b).c := ((layout hm).box b hb).1
  have hw₂ : w m i ≤ (p m c).c := ((layout hm).box c hc).1
  have hw := w_pos m i
  let U := Icc (p m b).c ((p m b).c + w m i/2)
  have hU : U ⊆ Ico 1 t := by
    intro x hx
    have := mem_Icc.mp hx
    exact mem_Ico.mpr (by omega)
  have hcard : (w m i:ℝ) ≤ 2*(U.card:ℝ) := by
    have h : w m i ≤ 2*U.card := by unfold U;rw [Nat.card_Icc];omega
    exact_mod_cast h
  calc
    _ ≤ ∑ _x ∈ U, ((Z m:ℝ)/2) * ((Z m:ℝ)/2) := by
      rw [sum_const,nsmul_eq_mul,← Z_sq,Nat.cast_pow]
      have he := mul_le_mul_of_nonneg_left hcard (sq_nonneg (Z m:ℝ))
      nlinarith only [he,mul_nonneg (sq_nonneg (Z m:ℝ)) (Nat.cast_nonneg (w m i) : (0:ℝ) ≤ _)]
    _ ≤ ∑ x ∈ U, ht (p m b) x * ht (p m c) (t-x) := by
      apply sum_le_sum
      intro x hx
      have := mem_Icc.mp hx
      apply mul_le_mul _ _ (by positivity) (ht_nn b x)
      · apply half_ht
        change 2*Nat.dist (p m b).c x ≤ w m i
        unfold Nat.dist
        omega
      · apply half_ht
        change 2*Nat.dist (p m c).c (t-x) ≤ w m i
        unfold Nat.dist
        omega
    _ ≤ ∑ x ∈ Ico 1 t, ht (p m b) x * ht (p m c) (t-x) :=
      sum_le_sum_of_subset_of_nonneg hU (fun x _ _ => mul_nonneg (ht_nn b x) (ht_nn c (t-x)))

end Geo

theorem central_peak {m i : ℕ} (hm : 16 ≤ m) (hi : i < m) :
    (m:ℝ)^2 * (M m:ℝ) * (w m i:ℝ) / 16 ≤ cv (F m) (F m) (M m - 16*w m i) := by
  let t := M m - 16*w m i
  let f (b : Addr) := ∑ c ∈ allA m, cv (ht (p m b)) (ht (p m c)) t
  let B : ℕ → Addr := fun j => ((i,j),false)
  have hB : (range (m^2)).image B ⊆ allA m := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    simp [B,allA,slots,hi,mem_range.mp hj]
  have hinj : Set.InjOn B (↑(range (m^2))) := by
    intro j _ k _ h
    exact congrArg (fun b : Addr => b.1.2) h
  calc
    _ = ∑ _j ∈ range (m^2), (M m:ℝ)*w m i/16 := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_pow]
      ring
    _ ≤ ∑ j ∈ range (m^2), f (B j) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have hc : ((i,j),true) ∈ allA m := by simp [allA,slots,hi,hj']
      apply (Geo.matched hm hi hj').trans
      exact single_le_sum (f:=fun c => cv (ht (p m (B j))) (ht (p m c)) t)
        (fun c _ => Geo.cv_nn (B j) c t) hc
    _ = ∑ b ∈ (range (m^2)).image B, f b := by rw [sum_image hinj]
    _ ≤ ∑ b ∈ allA m, f b := sum_le_sum_of_subset_of_nonneg hB
      (fun b _ _ => sum_nonneg (fun c _ => Geo.cv_nn b c t))
    _ = _ := (cv_expand (allA m) (fun b => ht (p m b)) t).symm

end TH.J
end

-- Each occupied pair of levels has opposite model values.
noncomputable section
namespace TH.J
open Finset
open scoped Classical

theorem model_left {m j : ℕ} (hj : j < m) (g : Seq) :
    model m g (ix m j) = g j := by
  unfold model
  rw [sum_eq_single_of_mem j (mem_range.mpr hj), ite_eq_left rfl]
  intro b _ hb
  rw [ite_eq_right, ite_eq_right] <;> unfold ix <;> omega

theorem model_right {m j : ℕ} (hj : j < m) (g : Seq) :
    model m g (ix m j + 1) = -g j := by
  unfold model
  rw [sum_eq_single_of_mem j (mem_range.mpr hj), ite_eq_right (by omega), ite_eq_left rfl]
  intro b _ hb
  rw [ite_eq_right, ite_eq_right] <;> unfold ix <;> omega

theorem model_zero {m i : ℕ} (g : Seq)
    (h : ∀ j < m, g j ≠ 0 → i ≠ ix m j ∧ i ≠ ix m j + 1) :
    model m g i = 0 := by
  apply sum_eq_zero
  intro j hj
  by_cases hg : g j = 0
  · simp [hg]
  · obtain ⟨hl, hr⟩ := h j (mem_range.mp hj) hg
    rw [ite_eq_right hl, ite_eq_right hr]

end TH.J
end

-- Swap these levels. Conversely, a large alternating sum forces large
-- absolute lag correlations by expanding its square.
noncomputable section
namespace TH.J
open Finset
open scoped Classical

theorem match_model {m N : ℕ} {g : Seq}
    (hi : ∀ j < m, g j ≠ 0 → ix m j ∈ I N ∧ ix m j+1 ∈ I N) (u : Seq) :
    ∃ σ : ℕ → ℕ, Set.BijOn σ (↑(I N) : Set ℕ) (↑(I N) : Set ℕ) ∧
      (∑ i ∈ I N, |u i + u (σ i)|) ≤ 2 * (∑ i ∈ I N, |u i - model m g i|) := by
  let L : ℕ → Prop := fun i => ∃ j < m, g j ≠ 0 ∧ i = ix m j
  let R : ℕ → Prop := fun i => ∃ j < m, g j ≠ 0 ∧ i = ix m j+1
  let σ : ℕ → ℕ := fun i => if L i then i+1 else if R i then i-1 else i
  have sw (j : ℕ) (hj : j < m) (hg : g j ≠ 0) :
      σ (ix m j) = ix m j+1 ∧ σ (ix m j+1) = ix m j := by
    have hl : L (ix m j) := ⟨j,hj,hg,rfl⟩
    have hr : R (ix m j+1) := ⟨j,hj,hg,rfl⟩
    have hd : ¬L (ix m j+1) := by
      rintro ⟨k,_,_,h⟩
      unfold ix at h
      omega
    simp [σ, hl, hr, hd]
  have hs (i : ℕ) (hi' : i ∈ I N) :
      σ i ∈ I N ∧ σ (σ i) = i ∧ model m g i + model m g (σ i) = 0 := by
    by_cases hl : L i
    · obtain ⟨j,hj,hg,rfl⟩ := hl
      obtain ⟨ha,hb⟩ := sw j hj hg
      rw [ha, hb, model_left hj, model_right hj]
      exact ⟨(hi j hj hg).2, rfl, add_neg_cancel _⟩
    by_cases hr : R i
    · obtain ⟨j,hj,hg,rfl⟩ := hr
      obtain ⟨ha,hb⟩ := sw j hj hg
      rw [hb, ha, model_right hj, model_left hj]
      exact ⟨(hi j hj hg).1, rfl, neg_add_cancel _⟩
    have hz : model m g i = 0 :=
      model_zero g (fun j hj hg =>
        ⟨fun h => hl ⟨j,hj,hg,h⟩, fun h => hr ⟨j,hj,hg,h⟩⟩)
    simp [σ, hl, hr, hz, hi']
  have hb : Set.BijOn σ (↑(I N) : Set ℕ) (↑(I N) : Set ℕ) := by
    refine ⟨fun i h => (hs i h).1, ?_, fun i h => ⟨σ i,(hs i h).1,(hs i h).2.1⟩⟩
    intro i h j h' he
    exact (hs i h).2.1.symm.trans ((congrArg σ he).trans (hs j h').2.1)
  refine ⟨σ,hb,?_⟩
  let E := fun i => |u i - model m g i|
  have he : ∑ i ∈ I N, E (σ i) = ∑ i ∈ I N, E i :=
    sum_nbij σ (fun i h => (hs i h).1) hb.injOn hb.surjOn (fun _ _ => rfl)
  calc
    _ ≤ ∑ i ∈ I N, (E i + E (σ i)) := by
      apply sum_le_sum
      intro i h
      rw [show u i + u (σ i) = (u i - model m g i) + (u (σ i) - model m g (σ i)) by
        linarith [(hs i h).2.2]]
      exact abs_add_le _ _
    _ = _ := by rw [sum_add_distrib, he, two_mul]

private def Jalt (i : ℕ) : ℝ := (-1:ℝ)^(i+1)

private theorem Jalt_abs (i : ℕ) : |Jalt i| = 1 := by
  simp [Jalt, abs_pow]

private theorem Jalt_ix (m j : ℕ) : Jalt (ix m j) = 1 ∧ Jalt (ix m j+1) = -1 := by
  have hh : (-1 : ℝ)^(ix m j + 1) = 1 := by
    rw [show ix m j + 1 = 2*(16*m+j+2) by unfold ix; omega, pow_mul]
    norm_num
  exact ⟨hh, by unfold Jalt; rw [pow_succ, hh, one_mul]⟩

private theorem Jalt_model {m N : ℕ} {g : Seq}
    (hi : ∀ j < m, ix m j ∈ I N ∧ ix m j+1 ∈ I N) :
    (∑ i ∈ I N, Jalt i * model m g i) = 2 * ∑ j ∈ range m, g j := by
  simp_rw [model, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hl, hr⟩ := hi j (mem_range.mp hj)
  calc
    _ = ∑ i ∈ I N, ((if i = ix m j then Jalt i * g j else 0) +
                     (if i = ix m j+1 then Jalt i * (-g j) else 0)) := by
      apply sum_congr rfl
      intro i _
      by_cases h : i = ix m j
      · simp [h]
      · simp [h, mul_ite]
    _ = 2 * g j := by
      rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left hl, ite_eq_left hr,
        (Jalt_ix m j).1, (Jalt_ix m j).2]
      ring

private theorem Jalt_tail {N : ℕ} {v : Seq} (hv : ∀ i, i ∉ I N → v i = 0)
    (i : ℕ) :
    (∑ j ∈ I N, if i ≤ j then v i * v j else 0) =
    ∑ r ∈ range N, v i * v (i+r) := by
  rw [← sum_filter]
  calc
    _ = ∑ r ∈ (range N).filter (fun r => i+r ∈ I N), v i * v (i+r) := by
      refine sum_nbij' (fun j => j-i) (fun r => i+r) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨h,he⟩ := mem_filter.mp hj
        have hjN := mem_range.mp (mem_filter.mp h).1
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.add_sub_of_le he]⟩
      · intro r hr
        exact mem_filter.mpr ⟨(mem_filter.mp hr).2, by omega⟩
      · intro j hj
        exact Nat.add_sub_of_le (mem_filter.mp hj).2
      · intro r _
        exact Nat.add_sub_cancel_left i r
      · intro j hj
        rw [Nat.add_sub_of_le (mem_filter.mp hj).2]
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro r hr h
      rw [hv (i+r) (fun hi => h (mem_filter.mpr ⟨hr,hi⟩)), mul_zero]

private theorem Jalt_triangle {N : ℕ} {v : Seq} (hv : ∀ i, i ∉ I N → v i = 0) :
    (∑ i ∈ I N, v i)^2 ≤ 2 * (∑ r ∈ range N, ∑ i ∈ I N, v i * v (i+r)) := by
  let f (i j : ℕ) := if i ≤ j then v i * v j else 0
  calc
    _ = ∑ i ∈ I N, ∑ j ∈ I N, v i * v j := by
      rw [sq, sum_mul]
      simp_rw [mul_sum]
    _ ≤ ∑ i ∈ I N, ∑ j ∈ I N, (f i j + f j i) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rcases lt_trichotomy i j with h | h | h
      · simp [f, h.le, not_le.mpr h]
      · subst j
        simp [f, mul_self_nonneg]
      · simp [f, h.le, not_le.mpr h, mul_comm]
    _ = 2 * (∑ i ∈ I N, ∑ j ∈ I N, f i j) := by
      simp_rw [sum_add_distrib]
      rw [two_mul, sum_comm (f := fun i j => f j i)]
    _ = _ := by
      rw [sum_comm (s := range N)]
      simp_rw [f, Jalt_tail hv]

private theorem Jalt_bound {N : ℕ} {u : Seq} (hu : ∀ i, i ∉ I N → u i = 0) :
    (∑ i ∈ I N, Jalt i * u i) ≤
    Real.sqrt (2 * ∑ r ∈ range N, |∑ i ∈ I N, u i * u (i+r)|) := by
  let v := fun i => Jalt i * u i
  have hv : ∀ i, i ∉ I N → v i = 0 := fun i h => by simp [v, hu i h]
  apply Real.le_sqrt_of_sq_le
  apply le_trans (Jalt_triangle hv)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro r _
  have hh (i : ℕ) : v i * v (i+r) = (-1:ℝ)^r * (u i * u (i+r)) := by
    have he : Jalt (i+r) = Jalt i * (-1:ℝ)^r := by
      unfold Jalt
      rw [show i+r+1 = i+1+r by omega, pow_add]
    have hs : Jalt i ^ 2 = 1 := by rw [← sq_abs, Jalt_abs, one_pow]
    unfold v
    rw [he]
    calc
      _ = Jalt i ^ 2 * ((-1:ℝ)^r * (u i * u (i+r))) := by ring
      _ = _ := by rw [hs, one_mul]
  simp_rw [hh, ← mul_sum]
  apply le_trans (le_abs_self _)
  simp [abs_mul, abs_pow]

theorem lag_lower {m N : ℕ} {g u : Seq}
    (hi : ∀ j < m, ix m j ∈ I N ∧ ix m j+1 ∈ I N)
    (hu : ∀ i, i ∉ I N → u i = 0) :
    2*(∑ j ∈ range m, g j) ≤ (∑ i ∈ I N, |u i - model m g i|) +
      Real.sqrt (2 * ∑ r ∈ range N, |∑ i ∈ I N, u i * u (i+r)|) := by
  rw [← Jalt_model (g := g) hi]
  apply le_trans _ (add_le_add_right (Jalt_bound hu) _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h : Jalt i * (model m g i - u i) ≤ |u i - model m g i| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul, Jalt_abs, one_mul, abs_sub_comm]
  linarith

end TH.J
end

-- Join stages with parameters growing by a factor of four. Earlier
-- stages have short support and the later ones vanish on the initial interval.
noncomputable section
namespace TH.J
open Finset
open scoped Classical

def P (m : ℕ) := (2 : ℕ)^(16*m)

def Close (f : Seq) (m N : ℕ) : Prop :=
  ∀ x ≤ N, |f x - F m x| ≤ P m ∧ (P m < x → f x = F m x)

theorem P_sq (m : ℕ) : P m ^ 2 = Z m := by
  rw [P, Z, ← pow_mul, show 16*m*2 = 32*m by ring]

private def Jlevel (m : ℕ) : Prop := 16 ≤ m ∧ ∃ k : ℕ, m = 4^k

private theorem Jlevel_gap {m n : ℕ} (hm : Jlevel m) (hn : Jlevel n) (h : m < n) :
    4*m ≤ n := by
  obtain ⟨_, i, rfl⟩ := hm
  obtain ⟨_, j, rfl⟩ := hn
  have hij : i < j := by
    by_contra! hji
    exact h.not_ge (Nat.pow_le_pow_right (by decide) hji)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) hij

private theorem Jlevel_sep {m n : ℕ} (h : m < n) : 4*M m ≤ M n := by
  rw [M, M, show (4:ℕ) = 2^2 by rfl, ← pow_add]
  exact twopow_mono (by omega)

private theorem Jlevel_unique {m n x y : ℕ}
    (hx : M m < 4*x ∧ x < M m) (hy : M n < 4*y ∧ y < M n)
    (hxy : x ≤ y+1) (hyx : y ≤ x+1) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · have := Jlevel_sep h
    omega
  · exact h
  · have := Jlevel_sep h
    omega

theorem infinite_build
    (hz : ∀ m, 16 ≤ m → ∀ x : ℕ, (4*x ≤ M m ∨ M m ≤ x) → F m x = 0)
    (hb : ∀ m, 16 ≤ m → ∀ x, |F m x| ≤ Z m)
    (hl : ∀ m, 16 ≤ m → ∀ x, 1 ≤ x → |delta (F m) 1 x| ≤ 1) :
    ∃ f : Seq, f 0 = 0 ∧ (∀ x, 1 ≤ x → |delta f 1 x| ≤ 1) ∧
      (∀ N : ℕ, (∀ x ≤ N, f x = 0) ∨ ∃ m, 16 ≤ m ∧ M m ≤ 4*N ∧ Close f m N) ∧
      (∀ X : ℕ, ∃ m, 16 ≤ m ∧ X ≤ m ∧ Close f m (M m)) := by
  have support {m x : ℕ} (hm : Jlevel m) (hne : F m x ≠ 0) : M m < 4*x ∧ x < M m :=
    ⟨lt_of_not_ge (fun h => hne (hz _ hm.1 _ (.inl h))),
     lt_of_not_ge (fun h => hne (hz _ hm.1 _ (.inr h)))⟩
  have point (x : ℕ) : ∃ y : ℝ, (y ≠ 0 → ∃ m, Jlevel m ∧ y = F m x) ∧
      (∀ m, Jlevel m → F m x ≠ 0 → y = F m x) := by
    by_cases h : ∃ m, Jlevel m ∧ F m x ≠ 0
    · obtain ⟨m,hm,he⟩ := h
      refine ⟨F m x, fun _ => ⟨m,hm,rfl⟩, ?_⟩
      intro n hn hne
      rw [Jlevel_unique (support hm he) (support hn hne) (by omega) (by omega)]
    · exact ⟨0,fun h' => (h' rfl).elim, fun m hm he => (h ⟨m,hm,he⟩).elim⟩
  choose f hf using point
  have active {x : ℕ} (hne : f x ≠ 0) :
      ∃ m, Jlevel m ∧ f x = F m x ∧ M m < 4*x ∧ x < M m := by
    obtain ⟨m,hm,he⟩ := (hf x).1 hne
    exact ⟨m,hm,he,support hm (he ▸ hne)⟩
  have agree {m x y : ℕ} (hm : Jlevel m) (hx : M m < 4*x ∧ x < M m)
      (hxy : x ≤ y+1) (hyx : y ≤ x+1) : f y = F m y := by
    by_cases h : f y = 0
    · by_cases he : F m y = 0
      · exact h.trans he.symm
      · exact (hf y).2 m hm he
    obtain ⟨n,_,he,hy⟩ := active h
    rwa [Jlevel_unique hx hy hxy hyx]
  have approx {m N : ℕ} (hm : Jlevel m)
      (hmax : ∀ n, Jlevel n → M n < 4*N → n ≤ m) : Close f m N := by
    intro x hx
    by_cases he : f x = F m x
    · simp [he]
    have h0 : F m x = 0 := by
      by_contra h
      exact he ((hf x).2 m hm h)
    obtain ⟨n,hn,hen,hnx,hxn⟩ := active (show f x ≠ 0 by rwa [h0] at he)
    have hnm : n < m := lt_of_le_of_ne (hmax n hn (by omega))
      (by rintro rfl; exact he hen)
    have hgap := Jlevel_gap hn hm hnm
    have hM : M n ≤ P m := twopow_mono (by omega : 64*n ≤ 16*m)
    have hZ : Z n ≤ P m := twopow_mono (by omega : 32*n ≤ 16*m)
    rw [hen, h0, sub_zero]
    exact ⟨(hb n hn.1 x).trans (by exact_mod_cast hZ), by omega⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · by_contra h
    obtain ⟨m,_,_,hm,_⟩ := active h
    omega
  · intro x hx
    by_cases h : f x ≠ 0
    · obtain ⟨m,hm,he,hs⟩ := active h
      unfold delta
      rw [he, agree (y := x-1) hm hs (by omega) (by omega)]
      exact hl m hm.1 x hx
    by_cases h' : f (x-1) ≠ 0
    · obtain ⟨m,hm,he,hs⟩ := active h'
      unfold delta
      rw [he, agree (y := x) hm hs (by omega) (by omega)]
      exact hl m hm.1 x hx
    simp [delta, not_ne_iff.mp h, not_ne_iff.mp h']
  · intro N
    let B := (range (4*N)).filter (fun n => Jlevel n ∧ M n < 4*N)
    have hB (n : ℕ) (hn : Jlevel n) (h : M n < 4*N) : n ∈ B := by
      have hnM : n < M n :=
        lt_of_lt_of_le n.lt_two_pow_self (twopow_mono (by omega : n ≤ 64*n))
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hn,h⟩
    by_cases h : B.Nonempty
    · obtain ⟨hm,he⟩ := (mem_filter.mp (max'_mem B h)).2
      exact .inr ⟨B.max' h,hm.1,he.le,approx hm
        (fun n hn h' => le_max' B n (hB n hn h'))⟩
    left
    intro x hx
    by_contra hne
    obtain ⟨n,hn,_,he,_⟩ := active hne
    exact h ⟨n,hB n hn (by omega)⟩
  · intro X
    let m := 4^(16+X)
    have h : 16+X < m := lt_of_lt_of_le (16+X).lt_two_pow_self
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) (16+X))
    have hm : Jlevel m := ⟨by omega, 16+X, rfl⟩
    refine ⟨m,hm.1,by omega,approx hm ?_⟩
    intro n _ hn
    exact le_of_not_gt (fun h' => hn.not_ge (Jlevel_sep h'))

end TH.J
end

-- Prior stages change each normalized convolution by a bounded amount.
noncomputable section
namespace TH.J
open Finset
open scoped Classical

theorem diff_sum {f : Seq} (hf : f 0 = 0) (N h x : ℕ) :
    D (delta f 1) N h x = f (min N x) - f (min N (x-h)) := by
  have jpref (t : ℕ) : (∑ i ∈ Icc 1 t, delta f 1 i) = f t := by
    induction t with
    | zero => simp [hf]
    | succ t ih =>
      have hi : Icc 1 (t+1) = insert (t+1) (Icc 1 t) := by
        ext i
        simp only [mem_Icc, mem_insert]
        omega
      rw [hi, sum_insert (by simp), ih, delta, Nat.add_sub_cancel]
      ring
  have splitI : Icc 1 (min N x) = Icc 1 (min N (x-h)) ∪ Ioc (x-h) (min x N) := by
    ext i
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have dis : Disjoint (Icc 1 (min N (x-h))) (Ioc (x-h) (min x N)) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_Icc, mem_Ioc] at hi hj
    omega
  have hp := jpref (min N x)
  rw [splitI, sum_union dis, jpref] at hp
  exact eq_sub_of_add_eq' hp

private theorem Jtransfer_cv (a b : Seq) (N : ℕ) :
    cv a a N - cv b b N = cv (fun x => a x - b x) (fun x => a x + b x) N := by
  have e : cv (fun x => a x - b x) (fun x => a x + b x) N =
      (cv a a N + cv a b N) - (cv b a N + cv b b N) := by
    simp only [cv, sub_mul, mul_add, sum_add_distrib, sum_sub_distrib]
    ring
  rw [e, cv_comm a b]
  ring

private theorem Jtransfer_clip {N B : ℕ} {a b : Seq} {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ x ≤ N, B < x → a x = 0)
    (hb : ∀ x ≤ N, |a x * b (N-x)| ≤ C) : |cv a b N| ≤ B*C := by
  let T := (Ico 1 N).filter (fun x => x ≤ B)
  have hs : T ⊆ Icc 1 B := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨(mem_Ico.mp hx).1,hx'⟩
  have hcard : T.card ≤ B := by simpa using card_le_card hs
  have hsum : (∑ x ∈ T, a x * b (N-x)) = cv a b N := by
    apply sum_subset (filter_subset _ _)
    intro x hx hx'
    rw [he x (mem_Ico.mp hx).2.le (lt_of_not_ge (fun h => hx' (mem_filter.mpr ⟨hx,h⟩))), zero_mul]
  rw [← hsum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ ∈ T, C := sum_le_sum (fun x hx => hb x (mem_Ico.mp (mem_filter.mp hx).1).2.le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC

private theorem Jtransfer_num {m h N : ℕ} (hm : 16 ≤ m)
    (hN : M m ≤ 4*N) (hh : 1 ≤ h) :
    (((h+P m : ℕ):ℝ)) * (2*(P m:ℝ) * (6*(Z m:ℝ))) ≤ 128 * ((h:ℝ)*N) := by
  have hP : 1 ≤ P m := twopow_mono (by omega : 0 ≤ 16*m)
  have hg : ((h+P m : ℕ):ℝ) ≤ 2*(h:ℝ)*P m := by
    have hp : h+P m ≤ 2*h*P m := by
      have h₁ := Nat.mul_le_mul_left h hP
      have h₂ := Nat.mul_le_mul_right (P m) hh
      rw [two_mul,add_mul]
      omega
    exact_mod_cast hp
  have hsz : (P m:ℝ)^2 = Z m := by exact_mod_cast P_sq m
  have hsm : (Z m:ℝ)^2 = M m := by exact_mod_cast Z_sq m
  calc
    _ ≤ 2*(h:ℝ)*P m * (2*(P m:ℝ) * (6*(Z m:ℝ))) :=
      mul_le_mul_of_nonneg_right hg (by positivity)
    _ = 24*(h:ℝ)*((P m:ℝ)^2*(Z m:ℝ)) := by ring
    _ = 24*(h:ℝ)*M m := by rw [hsz, ← sq, hsm]
    _ ≤ 24*(h:ℝ)*(4*(N:ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hN) (by positivity)
    _ ≤ _ := by linarith [show 0 ≤ (h:ℝ)*N by positivity]

theorem old_error {m N h : ℕ} {f : Seq} (hm : 16 ≤ m) (hN : M m ≤ 4*N)
    (hh : 1 ≤ h) (hc : Close f m N) (hf : f 0 = 0) (hb : ∀ x, |F m x| ≤ Z m) :
    |A (delta f 1) N h N - q m N h| ≤ 128 := by
  let a := delta f h
  let b := delta (F m) h
  have ht (x : ℕ) (hx : x ≤ N) : D (delta f 1) N h x = a x := by
    rw [diff_sum hf, min_eq_right hx, min_eq_right (show x - h ≤ N by omega)]
    rfl
  have hA : A (delta f 1) N h N = cv a a N / ((h:ℝ)*N) := by
    unfold A cv
    congr 1
    apply sum_congr rfl
    intro x hx
    rw [ht x (mem_Ico.mp hx).2.le, ht (N-x) (by omega)]
  have hdiff (x : ℕ) (hx : x ≤ N) : |a x - b x| ≤ 2*(P m:ℝ) := by
    have h₁ := (hc x hx).1
    have h₂ := (hc (x-h) (by omega)).1
    unfold a b delta
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  have hsum (x : ℕ) (hx : x ≤ N) : |a x + b x| ≤ 6*(Z m:ℝ) := by
    have h₁ := abs_le.mp (hdiff x hx)
    have h₂ := abs_le.mp (hb x)
    have h₃ := abs_le.mp (hb (x-h))
    have h₄ : (P m:ℝ) ≤ Z m := by
      exact_mod_cast (twopow_mono (by omega : 16*m ≤ 32*m))
    unfold b at h₁ ⊢
    unfold delta at h₁ ⊢
    rw [abs_le]
    constructor <;> linarith
  have hs (x : ℕ) (hx : x ≤ N) (h' : h+P m < x) : a x - b x = 0 := by
    unfold a b delta
    rw [(hc x hx).2 (by omega), (hc (x-h) (by omega)).2 (by omega), sub_self]
  have hp : 0 < N := by have := M_pos m; omega
  have hd : 0 < (h:ℝ)*N := by positivity
  rw [hA, q, ← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd, Jtransfer_cv]
  apply le_trans _ (Jtransfer_num hm hN hh)
  apply Jtransfer_clip (by positivity) hs
  intro x hx
  rw [abs_mul]
  exact mul_le_mul (hdiff x hx) (hsum (N-x) (by omega)) (abs_nonneg _) (by positivity)

end TH.J
end

-- Check the energy including windows cut by the right endpoint.
noncomputable section
namespace TH.J
open Finset
open scoped Classical

private def Jband (a b : ℕ) (C : ℝ) (x : ℕ) :=
  if a < x ∧ x ≤ a+b then C else 0

private theorem Jband_sum (a b : ℕ) {C : ℝ} (hc : 0 ≤ C) (s : Finset ℕ) :
    (∑ x ∈ s, Jband a b C x) ≤ b*C := by
  have h : s.filter (fun x => a < x ∧ x ≤ a+b) ⊆ Ioc a (a+b) :=
    fun _ hx => mem_Ioc.mpr (mem_filter.mp hx).2
  have hc' : (s.filter (fun x => a < x ∧ x ≤ a+b)).card ≤ b := by
    simpa using card_le_card h
  unfold Jband
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') hc

private theorem Jenergy_point {m N h x : ℕ} {f : Seq}
    (hm : 16 ≤ m) (hc : Close f m N) (hf : f 0 = 0) (hx : 1 ≤ x) :
    D (delta f 1) N h x ^ 2 ≤ 2 * delta (F m) h x ^ 2 +
      Jband 0 (h+P m) (8*(P m:ℝ)^2) x + Jband N h (16*(Z m:ℝ)^2) x := by
  rw [diff_sum hf]
  have ha : 0 ≤ Jband 0 (h+P m) (8*(P m:ℝ)^2) x := by
    unfold Jband
    split <;> positivity
  have hb : 0 ≤ Jband N h (16*(Z m:ℝ)^2) x := by
    unfold Jband
    split <;> positivity
  by_cases hxN : x ≤ N
  · apply le_trans _ (le_add_of_nonneg_right hb)
    rw [min_eq_right hxN, min_eq_right (by omega : x-h ≤ N)]
    by_cases hs : x ≤ h+P m
    · rw [Jband, ite_eq_left (show 0 < x ∧ x ≤ 0 + (h+P m) by omega)]
      have h₁ := abs_le.mp (hc x hxN).1
      have h₂ := abs_le.mp (hc (x-h) (by omega)).1
      let d := f x - f (x-h)
      let v := delta (F m) h x
      have he : |d-v| ≤ 2*(P m:ℝ) := by
        unfold d v delta
        rw [abs_le]
        constructor <;> linarith
      have he' := pow_le_pow_left₀ (abs_nonneg _) he 2
      rw [sq_abs] at he'
      change d^2 ≤ 2*v^2 + _
      nlinarith only [he',sq_nonneg (d-2*v)]
    · rw [(hc x hxN).2 (by omega), (hc (x-h) (by omega)).2 (by omega)]
      apply le_trans _ (le_add_of_nonneg_right ha)
      unfold delta
      linarith [sq_nonneg (F m x - F m (x-h))]
  by_cases hs : x ≤ N+h
  · have hc' (y : ℕ) (hy : y ≤ N) : |f y| ≤ 2*(Z m:ℝ) := by
      have hp : (P m:ℝ) ≤ Z m := by
        exact_mod_cast (twopow_mono (by omega : 16*m ≤ 32*m))
      have h₁ := abs_le.mp (hc y hy).1
      have h₂ := abs_le.mp (height_bound (layout hm) y)
      rw [abs_le]
      constructor <;> linarith
    have he : |f (min N x) - f (min N (x-h))| ≤ 4*(Z m:ℝ) := by
      have h₁ := abs_le.mp (hc' (min N x) (min_le_left _ _))
      have h₂ := abs_le.mp (hc' (min N (x-h)) (min_le_left _ _))
      rw [abs_le]
      constructor <;> linarith
    apply le_trans _ (le_add_of_nonneg_left (add_nonneg (by positivity) ha))
    rw [Jband, ite_eq_left (show N < x ∧ x ≤ N+h by omega)]
    have he' := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at he'
    exact he'.trans_eq (by ring)
  · rw [min_eq_left (by omega : N ≤ x), min_eq_left (by omega : N ≤ x-h), sub_self]
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact add_nonneg (add_nonneg (by positivity) ha) hb

private theorem Jenergy_tail {m h : ℕ} (hh : 1 ≤ h) :
    (((h+P m:ℕ):ℝ)) * (8*(P m:ℝ)^2) + (h:ℝ) * (16*(Z m:ℝ)^2) ≤
      32*(M m:ℝ)*h := by
  have hp : 1 ≤ P m := twopow_mono (by omega : 0 ≤ 16*m)
  have hp' : P m ≤ Z m := twopow_mono (by omega : 16*m ≤ 32*m)
  have hg : ((h+P m:ℕ):ℝ) ≤ 2*(h:ℝ)*Z m := by
    have hx : h+P m ≤ 2*h*Z m := by
      have := Nat.mul_le_mul_left h (hp.trans hp')
      have := Nat.mul_le_mul_right (Z m) hh
      rw [two_mul,add_mul]
      omega
    exact_mod_cast hx
  have hs : (P m:ℝ)^2 = Z m := by exact_mod_cast P_sq m
  have hz : (Z m:ℝ)^2 = M m := by exact_mod_cast Z_sq m
  rw [hs, ← hz]
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_right hg (by positivity)) _)
  exact le_of_eq (by ring)

private theorem Jenergy_absorb {m h N : ℕ} (hm : 16 ≤ m) (hN : M m ≤ 4*N)
    (hh : 1 ≤ h) (hn : h ≤ N) :
    (m:ℝ)^2 * min (h:ℝ) (U m) ≤ 4*h*Real.log (2*(N:ℝ)/h)^2 ∧
    (h:ℝ) ≤ 4*h*Real.log (2*(N:ℝ)/h)^2 := by
  have hh' : (0:ℝ) < h := by exact_mod_cast Nat.lt_of_succ_le hh
  have hl : (1:ℝ)/2 ≤ Real.log (2*(N:ℝ)/h) := by
    apply l2lo.trans (Real.log_le_log (by norm_num) _)
    rw [le_div_iff₀ hh']
    exact_mod_cast Nat.mul_le_mul_left 2 hn
  have hb : (h:ℝ) ≤ 4*h*Real.log (2*(N:ℝ)/h)^2 := by
    calc
      _ = 4*h*((1:ℝ)/2)^2 := by ring
      _ ≤ _ := by gcongr
  refine ⟨?_,hb⟩
  by_cases hsmall : h ≤ T m
  · have ha : 2^(2*m)*h ≤ 2*N := by
      apply (Nat.mul_le_mul_left _ hsmall).trans
      apply (mspace hm).2.2.2.trans
      have := mlow hm
      omega
    have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^(2*m))
      ((le_div_iff₀ hh').mpr (show (2:ℝ)^(2*m) * h ≤ 2*N by exact_mod_cast ha))
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hlog
    have hc : (m:ℝ) ≤ Real.log (2*(N:ℝ)/h) := by
      apply le_trans _ hlog
      nlinarith [l2lo, (Nat.cast_nonneg (α:=ℝ) m)]
    rw [mul_right_comm (4:ℝ)]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hc 2).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (min_le_left _ _)
      (by positivity) (by positivity)
  · apply le_trans _ hb
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
    exact_mod_cast ((mspace hm).2.1.trans (not_le.mp hsmall).le)

theorem energy_close {m N : ℕ} {f : Seq} (hm : 16 ≤ m)
    (hN : M m ≤ 4*N) (hc : Close f m N) (hf : f 0 = 0) :
    Energy (delta f 1) N 100000 := by
  intro h hh hn
  let s := Icc 1 (2*N)
  obtain ⟨h₁,h₂⟩ := Jenergy_absorb hm hN hh hn
  have h₃ : (M m:ℝ) ≤ 4*N := by exact_mod_cast hN
  calc
    _ ≤ ∑ x ∈ s, (2 * delta (F m) h x ^ 2 +
        Jband 0 (h+P m) (8*(P m:ℝ)^2) x + Jband N h (16*(Z m:ℝ)^2) x) :=
      sum_le_sum (fun _ hx => Jenergy_point hm hc hf (mem_Icc.mp hx).1)
    _ ≤ 2 * (96 * (m:ℝ)^2 * M m * min (h:ℝ) (U m)) + 32*(M m:ℝ)*h := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, add_assoc]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (squares (layout hm) hh s) (by norm_num)
      · apply le_trans _ (Jenergy_tail hh)
        exact add_le_add (Jband_sum _ _ (by positivity) _) (Jband_sum _ _ (by positivity) _)
    _ = 192*(M m:ℝ)*((m:ℝ)^2*min (h:ℝ) (U m)) + 32*(M m:ℝ)*h := by ring
    _ ≤ 192*(4*(N:ℝ))*(4*h*Real.log (2*(N:ℝ)/h)^2) +
        32*(4*(N:ℝ))*(4*h*Real.log (2*(N:ℝ)/h)^2) := by
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by norm_num)) h₁ (by positivity) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by norm_num)) h₂ (by positivity) (by positivity))
    _ = 3584*(h:ℝ)*N*Real.log (2*(N:ℝ)/h)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

end TH.J
end

-- Bound the contribution from a single unintended pair.
noncomputable section
namespace TH.J
open Finset
open scoped Classical

theorem expand_delta (m N h : ℕ) :
    cv (delta (F m) h) (delta (F m) h) N =
      ∑ b ∈ allA m, ∑ c ∈ allA m, cv (inc (p m b) h) (inc (p m c) h) N := by
  have he : delta (F m) h = fun x => ∑ b ∈ allA m, inc (p m b) h x := by
    funext x
    simp only [delta,F,roof,inc,sum_sub_distrib]
  rw [he]
  exact cv_expand (allA m) (fun b => inc (p m b) h) N

theorem inc_touch {m N h : ℕ} (hm : 16 ≤ m) {b c : Addr}
    (hb : b ∈ allA m) (hc : c ∈ allA m)
    (hne : cv (inc (p m b) h) (inc (p m c) h) N ≠ 0) :
    Nat.dist N ((p m b).c + (p m c).c) ≤ 2*h + (p m b).w + (p m c).w := by
  unfold cv at hne
  obtain ⟨x,hx,hp⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hx' := mem_Ico.mp hx
  have hb' := inc_in_band ((layout hm).box b hb).1 (left_ne_zero_of_mul hp)
  have hc' := inc_in_band ((layout hm).box c hc).1 (right_ne_zero_of_mul hp)
  simp only [band,mem_union,mem_Ioc] at hb' hc'
  unfold Nat.dist
  omega

namespace Geo

variable {m N h : ℕ} {b c : Addr}

theorem small_touch (hm : 16 ≤ m) (hs : h ≤ T m) (hb : b ∈ allA m) (hc : c ∈ allA m)
    (hne : cv (inc (p m b) h) (inc (p m c) h) N ≠ 0) :
    Nat.dist N ((p m b).c + (p m c).c) ≤ 3*T m := by
  have h₁ := (size hm (b:=b.1) (mem_product.mp hb).1).2.2.2
  have h₂ := (size hm (b:=c.1) (mem_product.mp hc).1).2.2.2
  apply (inc_touch hm hb hc hne).trans
  rw [p_w,p_w]
  omega

theorem local_energy (hm : 16 ≤ m) (hb : b ∈ allA m) (h : ℕ) (R : Finset ℕ) :
    (∑ x ∈ R, inc (p m b) h x ^ 2) ≤ 4*(M m:ℝ)*h := by
  apply (inc_energy ((layout hm).box b hb).1 ((layout hm).amp b hb).1 h R).trans
  change 4 * (w m b.1.1:ℝ) * (amp m b.1.1 * min (h:ℝ) (w m b.1.1:ℝ))^2 ≤ _
  rw [mul_assoc,pZ,← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ (by exact_mod_cast w_pos m b.1.1),sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) (by positivity)

theorem pair_bound (hm : 16 ≤ m) (hb : b ∈ allA m) (hc : c ∈ allA m) (N h : ℕ) :
    |cv (inc (p m b) h) (inc (p m c) h) N| ≤ 4*(M m:ℝ)*h := by
  apply (cv_le _ _ _).trans
  linarith only [local_energy hm hb h (Ico 1 N),local_energy hm hc h (Ico 1 N)]

end Geo


theorem far_est {m N h : ℕ} (hm : 16 ≤ m) (hN : M m ≤ 4*N)
    (hn : 4*T m < Nat.dist N (M m)) (hh : 1 ≤ h) (hs : h ≤ T m) :
    |q m N h| ≤ 32 := by
  let f (t : Addr × Addr) := cv (inc (p m t.1) h) (inc (p m t.2) h) N
  let s := allA m ×ˢ allA m
  let U := s.filter fun t => f t ≠ 0
  have hU : U.card ≤ 2 := by
    rcases U.eq_empty_or_nonempty with hu|⟨⟨b,c⟩,hu⟩
    · simp [hu]
    obtain ⟨hbc,hne⟩ := mem_filter.mp hu
    obtain ⟨hb,hc⟩ := mem_product.mp hbc
    have hsub : U ⊆ {(b,c),(c,b)} := by
      rintro ⟨d,e⟩ hde
      obtain ⟨hh',hne'⟩ := mem_filter.mp hde
      obtain ⟨hd,he⟩ := mem_product.mp hh'
      have h₁ := Geo.small_touch hm hs hb hc hne
      have h₂ := Geo.small_touch hm hs hd he hne'
      rcases far hm hn hb hc hd he h₁ h₂ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    apply (card_le_card hsub).trans
    exact (card_insert_le _ _).trans (by simp)
  have he : cv (delta (F m) h) (delta (F m) h) N = ∑ t ∈ U, f t := by
    rw [expand_delta]
    calc
      _ = ∑ t ∈ s, f t := (sum_product _ _ f).symm
      _ = _ := by
        symm
        apply sum_subset (filter_subset _ _)
        intro t ht hn'
        by_contra he'
        exact hn' (mem_filter.mpr ⟨ht,he'⟩)
  have hp : 0 < N := by have := M_pos m;omega
  rw [q, he, abs_div, abs_of_pos (by positivity : (0:ℝ) < (h:ℝ)*N),
    div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _t ∈ U, 4*(M m:ℝ)*h := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hb,hc⟩ := mem_product.mp (mem_filter.mp ht).1
      exact Geo.pair_bound hm hb hc N h
    _ ≤ 2 * (4 * (4*(N:ℝ))*h) := by
      rw [sum_const,nsmul_eq_mul]
      have hN' : (M m:ℝ) ≤ 4*N := by exact_mod_cast hN
      have hU' : (U.card:ℝ) ≤ 2 := by exact_mod_cast hU
      gcongr
    _ = _ := by ring

end TH.J
end

-- Near the target, contact away from the central band requires the
-- corresponding even power of two. The neighboring odd powers miss.
noncomputable section
namespace TH.J
open Finset
open scoped Classical
variable {m N h i : ℕ}

def B (m N : ℕ) := cv (F m) (F m) N
def R (m N : ℕ) := Nat.dist N (M m)

theorem addr_small {b : Addr} (hb : b ∈ allA m) : b.1.1 < m :=
  mem_range.mp (mem_product.mp (mem_product.mp hb).1).1

theorem addr_w {b : Addr} (hb : b ∈ allA m) : (p m b).w ≤ U m :=
  w_upper (addr_small hb).le

theorem fzero (hm : 16 ≤ m) (x : ℕ) (hx : 4*x ≤ M m ∨ M m ≤ x) : F m x = 0 := by
  apply sum_eq_zero
  intro b hb
  by_contra hn
  have ht := live_ht hn
  have he := bounds hm hb
  unfold live at ht
  omega

theorem qeq (hm : 16 ≤ m) (N h : ℕ) :
    q m N h = (B m N - 2*B m (N-h) + B m (N-2*h)) / ((h:ℝ)*N) := by
  unfold q delta B
  rw [cv_diff (fzero hm 0 (Or.inl (by omega)))]

theorem touch_ht (hm : 16 ≤ m) (hn : R m N ≤ 4*T m)
    {r : ℕ} (hr : r ≤ 2*T m) {b c : Addr} (hb : b ∈ allA m) (hc : c ∈ allA m)
    (he : cv (ht (p m b)) (ht (p m c)) (N-r) ≠ 0) :
    pairA b c ∧ Nat.dist r (16*w m b.1.1) ≤ R m N + 2*w m b.1.1 := by
  obtain ⟨x,hx,hp⟩ := exists_ne_zero_of_sum_ne_zero he
  have h₁ := live_ht (left_ne_zero_of_mul hp)
  have h₂ := live_ht (right_ne_zero_of_mul hp)
  rw [mem_Ico] at hx
  unfold live at h₁ h₂
  have hs := (mspace hm).1
  have h₃ := addr_w hb
  have h₄ := addr_w hc
  have h₅ : Nat.dist N ((p m b).c + (p m c).c) ≤ 3*T m := by
    unfold Nat.dist
    omega
  have hbc := near hm hn hb hc h₅
  have h₆ := center hm hb hc hbc
  have hw : (p m c).w = w m b.1.1 := by rw [p_w,hbc.1]
  rw [p_w] at h₁
  rw [hw] at h₂
  exact ⟨hbc,by unfold R Nat.dist;omega⟩

theorem support (hm : 16 ≤ m) (hn : R m N ≤ 4*T m)
    {r : ℕ} (hr : r ≤ 2*T m) (he : B m (N-r) ≠ 0) :
    ∃ j < m, Nat.dist r (16*w m j) ≤ R m N + 2*w m j := by
  have h : B m (N-r) = ∑ b ∈ allA m, ∑ c ∈ allA m,
      cv (ht (p m b)) (ht (p m c)) (N-r) :=
    cv_expand (allA m) (fun b => ht (p m b)) _
  rw [h] at he
  obtain ⟨b,hb,hnz⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨c,hc,hc'⟩ := exists_ne_zero_of_sum_ne_zero hnz
  exact ⟨b.1.1,addr_small hb,(touch_ht hm hn hr hb hc hc').2⟩

theorem octave {a b : ℕ} (h : Nat.dist (2^a) (2^b) ≤ (2^a:ℕ)/4 + (2^b:ℕ)/4) : a = b := by
  unfold Nat.dist at h
  rcases lt_trichotomy a b with he|he|he
  · have ha := twopow_mono (show a+1 ≤ b from he)
    rw [pow_succ] at ha
    have := (show 0 < (2:ℕ)^a by positivity)
    omega
  · exact he
  · have hb := twopow_mono (show b+1 ≤ a from he)
    rw [pow_succ] at hb
    have := (show 0 < (2:ℕ)^b by positivity)
    omega

theorem hit (hm : 16 ≤ m) (hn : R m N ≤ 4*T m) (hi : 2^i ≤ 2*T m)
    (hR : 4*R m N ≤ 2^i) (hz : B m (N-2^i) ≠ 0) : ∃ j < m, i = ix m j+1 := by
  obtain ⟨j,hj,hh⟩ := support hm hn hi hz
  refine ⟨j,hj,octave ?_⟩
  rw [w_ix']
  omega

theorem odd_vanish (hm : 16 ≤ m) (hn : R m N ≤ 4*T m)
    (ho : i % 2 = 1) (hi : 2^i ≤ 2*T m) (hR : 4*R m N ≤ 2^i) :
    B m (N-2^i) = 0 := by
  by_contra he
  obtain ⟨j,_,hj⟩ := hit hm hn hi hR he
  unfold ix at hj
  omega

theorem shifted_zero (hm : 16 ≤ m) (hn : R m N ≤ 4*T m)
    (hi : i < m) (hR : R m N ≤ w m i) :
    B m (N-8*w m i) = 0 ∧ B m (N-32*w m i) = 0 := by
  have h₁ := (mspace hm).1
  have h₂ := w_upper hi.le
  have h₃ : (2:ℕ)^(ix m i+2) = 32*w m i := by rw [pow_succ,w_ix'];ring
  constructor
  · rw [← w_ix]
    apply odd_vanish hm hn (by unfold ix;omega) <;> rw [w_ix] <;> omega
  · rw [← h₃]
    apply odd_vanish hm hn (by unfold ix;omega) <;> rw [h₃] <;> omega

end TH.J
end

-- Local estimates summed over the matching relation.
noncomputable section
namespace TH.J
open Finset
open scoped Classical

variable {m N h : ℕ}

theorem paired_est (hm : 16 ≤ m) {a : ℕ} (ha : 0 < a) {A : ℝ}
    (H : Addr → Addr → ℝ)
    (hs : ∀ b ∈ allA m, ∀ c ∈ allA m, H b c ≠ 0 →
      pairA b c ∧ H b c = cv (inc (p m b) h) (inc (p m c) h) N ∧
      min (h:ℝ) (w m b.1.1:ℝ) ≤ A * min (a:ℝ) (w m b.1.1:ℝ)) :
    |∑ b ∈ allA m, ∑ c ∈ allA m, H b c| ≤ 48*(m:ℝ)^2*M m*A^2*a := by
  let V (j : ℕ) := (min (a:ℝ) (w m j:ℝ))^2 / (w m j:ℝ)
  have L := layout hm
  have he (j : ℕ) : 0 ≤ V j := by unfold V; positivity
  have hrow (b : Addr) (hb : b ∈ allA m) :
      |∑ c ∈ allA m, H b c| ≤ 4*(M m:ℝ)*A^2 * V b.1.1 := by
    by_cases hex : ∃ c ∈ allA m, H b c ≠ 0
    · obtain ⟨c,hc,hn⟩ := hex
      obtain ⟨hbc,hcv,hbound⟩ := hs b hb c hc hn
      have heq : (∑ c ∈ allA m, H b c) = H b c := by
        apply sum_eq_single_of_mem c hc
        intro d hd hd'
        by_contra hne
        have hbd := (hs b hb d hd hne).1
        apply hd'
        refine Prod.ext (hbd.1.symm.trans hbc.1) ?_
        have hd₂ := hbd.2
        have hc₂ := hbc.2
        revert hd₂ hc₂
        generalize b.2 = x
        generalize d.2 = y
        generalize c.2 = z
        cases x <;> cases y <;> cases z <;> decide
      rw [heq,hcv]
      have h₁ := inc_energy (L.box b hb).1 (L.amp b hb).1 h (Ico 1 N)
      have h₂ := inc_energy (L.box c hc).1 (L.amp c hc).1 h (Ico 1 N)
      have hw : (p m c).w = (p m b).w := by rw [p_w,p_w,hbc.1]
      have hv : (p m c).a = (p m b).a := by
        change amp m c.1.1 = amp m b.1.1
        rw [hbc.1]
      rw [hw,hv] at h₂
      apply (cv_le _ _ _).trans
      apply le_trans (b:=4 * ((p m b).w:ℝ) * ((p m b).a * min (h:ℝ) (p m b).w)^2)
      · linarith only [h₁,h₂]
      change 4*(w m b.1.1:ℝ)*(amp m b.1.1 * min (h:ℝ) (w m b.1.1))^2 ≤ _
      rw [mul_assoc,pZ]
      calc
        _ ≤ 4 * ((M m:ℝ) * ((A * min (a:ℝ) (w m b.1.1:ℝ))^2/(w m b.1.1:ℝ))) := by gcongr
        _ = _ := by unfold V;ring
    · push Not at hex
      rw [sum_eq_zero hex,abs_zero]
      exact mul_nonneg (by positivity) (he _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hrow).trans
  rw [← mul_sum,sumA]
  have hv : (∑ i ∈ range m, V i) ≤ 6*(a:ℝ) :=
    (w_sum m (by positivity : 0 < (a:ℝ))).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity))
    (by positivity)).trans_eq (by ring)

theorem zeroB (hm : 16 ≤ m) : B m (M m) = 0 := by
  by_contra hh
  have hz : R m (M m) = 0 := by simp [R]
  obtain ⟨i,_,hi⟩ := support hm (by omega : R m (M m) ≤ 4*T m) (r:=0) (by omega)
    (by simpa using hh)
  have := w_pos m i
  unfold Nat.dist at hi
  omega

theorem self_est (hm : 16 ≤ m) (hn : R m N ≤ 4*T m) :
    |B m N| ≤ 48*(m:ℝ)^2*M m*R m N := by
  by_cases h : 0 < R m N
  · have L := layout hm
    let H (b c : Addr) := cv (ht (p m b)) (ht (p m c)) N
    have hb : B m N = ∑ b ∈ allA m, ∑ c ∈ allA m, H b c :=
      cv_expand (allA m) (fun b => ht (p m b)) _
    rw [hb]
    have hz (b : Addr) (hb : b ∈ allA m) (x : ℕ) (hx : x ≤ N) :
        inc (p m b) N x = ht (p m b) x := by
      simp [inc,Nat.sub_eq_zero_of_le hx,ht,Nat.dist_zero_right,
        Nat.sub_eq_zero_of_le (L.box b hb).1]
    apply le_trans (paired_est (N:=N) (h:=N) (A:=1) hm h H ?_) (le_of_eq (by ring))
    intro b hb c hc hh
    obtain ⟨hp,hw⟩ := touch_ht hm hn (r:=0) (by omega) hb hc (by simpa [H] using hh)
    refine ⟨hp,?_,?_⟩
    · unfold H cv
      apply sum_congr rfl
      intro x hx
      rw [hz b hb x (mem_Ico.mp hx).2.le,hz c hc _ (Nat.sub_le _ _)]
    · unfold Nat.dist at hw
      have hw' : (w m b.1.1:ℝ) ≤ R m N := by exact_mod_cast (show w m b.1.1 ≤ R m N by omega)
      rw [one_mul,min_eq_right hw']
      exact min_le_right _ _
  · have he : N = M m := by unfold R Nat.dist at h;omega
    subst N
    rw [zeroB hm,abs_zero]
    positivity

end TH.J
end

-- For windows short compared to the displacement from M, contributing
-- tent widths are bounded below by a multiple of the displacement.
noncomputable section
namespace TH.J
open Finset
open scoped Classical
variable {m N h i : ℕ}

def pick (m N j : ℕ) : ℝ :=
  if R m N ≤ w m j then q m N (8*w m j) else 0

theorem pick_live {j : ℕ} (h : pick m N j ≠ 0) : R m N ≤ w m j := by
  by_contra hn
  exact h (by simp [pick,hn])

theorem pick_in (hm : 16 ≤ m) (hN : M m ≤ 4*N) {j : ℕ}
    (hj : j < m) (he : pick m N j ≠ 0) : ix m j ∈ I N ∧ ix m j+1 ∈ I N := by
  have h := pick_live he
  have h₀ := w_upper hj.le
  have h₁ := mspace hm
  unfold R Nat.dist at h
  exact scale_room hm hj hN (by omega)

theorem q_abs (hm : 16 ≤ m) (hN : M m ≤ 4*N) (hh : 1 ≤ h) :
    |q m N h| ≤ 384*(m:ℝ)^2 := by
  have hN' : 0 < N := by have := M_pos m;omega
  have hn : (M m:ℝ) ≤ 4*N := by exact_mod_cast hN
  rw [q,abs_div,abs_of_pos (by positivity : (0:ℝ)< (h:ℝ)*N),div_le_iff₀ (by positivity)]
  apply (q_raw (layout hm) hh N).trans
  calc
    _ ≤ 96*(m:ℝ)^2*(4*N)*(h:ℝ) := by gcongr; exact min_le_left _ _
    _ = _ := by ring

theorem q_long (hm : 16 ≤ m) (hN : M m ≤ 4*N) (hh : 1 ≤ h) (ht : T m ≤ h) :
    |q m N h| ≤ 384 := by
  have hN' : 0 < N := by have := M_pos m;omega
  have hn : (M m:ℝ) ≤ 4*N := by exact_mod_cast hN
  have hu : (m:ℝ)^2 * U m ≤ h := by exact_mod_cast (mspace hm).2.1.trans ht
  rw [q,abs_div,abs_of_pos (by positivity : (0:ℝ)< (h:ℝ)*N),div_le_iff₀ (by positivity)]
  apply (q_raw (layout hm) hh N).trans
  calc
    _ ≤ 96*(m:ℝ)^2*(4*N)*(U m:ℝ) := by gcongr; exact min_le_right _ _
    _ = 384*(N:ℝ)*((m:ℝ)^2*U m) := by ring
    _ ≤ _ := by rw [mul_assoc,mul_comm (h:ℝ)]; gcongr

theorem model_abs (hm : 16 ≤ m) (hN : M m ≤ 4*N) (i : ℕ) :
    |model m (pick m N) i| ≤ 384*(m:ℝ)^2 := by
  by_cases h : ∃ j < m, pick m N j ≠ 0 ∧ (i=ix m j ∨ i=ix m j+1)
  · obtain ⟨j,hj,hp,he⟩ := h
    have hq : |pick m N j| ≤ 384*(m:ℝ)^2 := by
      rw [pick,ite_eq_left (pick_live hp)]
      have := w_pos m j
      exact q_abs hm hN (by omega)
    rcases he with rfl|rfl
    · rwa [model_left hj]
    · rwa [model_right hj,abs_neg]
  · rw [model_zero _ (by push Not at h;exact h)]
    rw [abs_zero]
    positivity

theorem tiny (hm : 16 ≤ m) (hN : M m ≤ 4*N) (hn : R m N ≤ 4*T m)
    (hh : 1 ≤ h) (hr : 8*h < R m N) :
    |q m N h| ≤ 196608 * (m:ℝ)^2 * (h:ℝ) / R m N := by
  have hs : h ≤ T m := by omega
  have hN' : 0 < N := by have := M_pos m;omega
  have hb : (M m:ℝ) ≤ 4*N := by exact_mod_cast hN
  have hr' : (0:ℝ) < R m N := by exact_mod_cast (show 0 < R m N by omega)
  let A := 32*(h:ℝ)/R m N
  rw [q,abs_div,abs_of_pos (by positivity : (0:ℝ)< (h:ℝ)*N),div_le_iff₀ (by positivity),
    expand_delta]
  apply le_trans (paired_est (h:=h) (N:=N) (A:=A) hm (by omega : 0 < R m N)
    (fun b c => cv (inc (p m b) h) (inc (p m c) h) N) ?_)
  · calc
      _ ≤ 48*(m:ℝ)^2*(4*N)*A^2*R m N := by gcongr
      _ = _ := by unfold A;field_simp;ring
  · intro b h₁ c h₂ h₃
    have he := near hm hn h₁ h₂ (Geo.small_touch hm hs h₁ h₂ h₃)
    have hdist := inc_touch hm h₁ h₂ h₃
    have hc := center hm h₁ h₂ he
    rw [p_w,p_w,← he.1] at hdist
    have hw : R m N ≤ 32 * w m b.1.1 := by
      unfold R at hr ⊢
      unfold Nat.dist at hr hdist ⊢
      omega
    refine ⟨he,rfl,?_⟩
    apply (min_le_left _ _).trans
    have ht : (R m N:ℝ) ≤ 32 * min (R m N:ℝ) (w m b.1.1:ℝ) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 32),le_min_iff]
      exact ⟨by linarith,by exact_mod_cast hw⟩
    unfold A
    rw [div_mul_eq_mul_div,le_div_iff₀ hr']
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) h)]

end TH.J
end

-- For longer windows the two responses cancel except for the value
-- of the height convolution at the cutoff itself.
noncomputable section
namespace TH.J
open Finset
open scoped Classical

variable {m N i j : ℕ}

theorem double_val (hm : 16 ≤ m) (hn : R m N ≤ 4*T m)
    (hj : j < m) (hr : R m N ≤ w m j) :
    q m N (16*w m j) + q m N (8*w m j) =
      3*B m N / (((16*w m j:ℕ):ℝ)*N) := by
  obtain ⟨h₁,h₂⟩ := shifted_zero hm hn hj hr
  rw [qeq hm,qeq hm,show 2*(8*w m j) = 16*w m j by ring,
    show 2*(16*w m j) = 32*w m j by ring,h₁,h₂]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem high (hm : 16 ≤ m) (hn : R m N ≤ 4*T m)
    (ht : 2^i ≤ T m) (hr : 16*R m N ≤ 2^i) :
    |q m N (2^i) - model m (pick m N) i| ≤ 3*|B m N|/(((2^i:ℕ):ℝ)*N) := by
  by_cases he : ∃ j < m, R m N ≤ w m j ∧ (i=ix m j ∨ i=ix m j+1)
  · obtain ⟨j,hj,hw,h⟩ := he
    rcases h with rfl|rfl
    · rw [model_left hj,pick,ite_eq_left hw,w_ix,sub_self,abs_zero]
      positivity
    · rw [model_right hj,pick,ite_eq_left hw,w_ix',sub_neg_eq_add,
        double_val hm hn hj hw,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ ((16*w m j:ℕ):ℝ)*N)]
  · have hd (j : ℕ) (hj : j < m) (hj' : R m N ≤ w m j) :
        i ≠ ix m j ∧ i ≠ ix m j + 1 :=
      not_or.mp (fun h => he ⟨j,hj,hj',h⟩)
    have h₁ : B m (N-2^i) = 0 := by
      by_contra h
      obtain ⟨j,hj,heq⟩ := hit hm hn (by omega) (by omega) h
      have hpow : 2^i = 16*w m j := by rw [heq,w_ix']
      exact (hd j hj (by omega)).2 heq
    have h₂ : B m (N-2*2^i) = 0 := by
      rw [← pow_succ']
      by_contra h
      have hp : 2^(i+1) = 2*2^i := pow_succ' _ _
      obtain ⟨j,hj,heq⟩ := hit hm hn (by omega) (by omega) h
      have hpow : 2^(i+1) = 16*w m j := by rw [heq,w_ix']
      exact (hd j hj (by omega)).1 (by omega)
    rw [model_zero _ (fun j hj h => hd j hj (pick_live h)),sub_zero,qeq hm,h₁,h₂,
      mul_zero,sub_zero,add_zero,abs_div,abs_of_nonneg (by positivity :
        (0:ℝ) ≤ ((2^i:ℕ):ℝ)*N)]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg (B m N)]) (by positivity)

theorem in_pair (hm : 16 ≤ m) (he : model m (pick m N) i ≠ 0) :
    R m N ≤ U m ∧ 8*R m N ≤ 2^i ∧ 2^i < T m := by
  by_contra hnot
  apply he
  apply model_zero
  intro j hj hp
  have h₁ := pick_live hp
  have h₂ := w_upper hj.le
  have h₃ := (mspace hm).1
  have h₄ := w_pos m j
  constructor <;> intro heq <;> apply hnot <;> rw [heq] <;>
    first | (rw [w_ix];omega) | (rw [w_ix'];omega)

end TH.J
end

-- The error has a summable dyadic majorant on both sides of the
-- displacement scale, and is bounded at each remaining scale.
noncomputable section
namespace TH.J
open Finset
open scoped Classical

def cost (r h : ℕ) : ℝ := (min (r:ℝ) h)^2/h/r

variable {m N h i r : ℕ}

theorem cost_pos (r h : ℕ) : 0 ≤ cost r h := by
  unfold cost
  positivity

theorem cost_hi (hr : r ≤ h) : cost r h = (r:ℝ)/h := by
  rw [cost,min_eq_left (by exact_mod_cast hr : (r:ℝ) ≤ h)]
  by_cases hz : r = 0
  · simp [hz]
  rw [sq,div_right_comm,mul_div_cancel_left₀ _ (by positivity)]

theorem cost_lo (hr : h ≤ r) (hh : 0 < h) : cost r h = (h:ℝ)/r := by
  rw [cost,min_eq_right (by exact_mod_cast hr : (h:ℝ) ≤ r),sq,
    mul_div_cancel_left₀ _ (by positivity)]

theorem cost_mid (hh : 0 < h) (hl : r ≤ 8*h) (hu : h < 16*r) : 1 ≤ 16*cost r h := by
  have hr : 0 < r := by omega
  rcases le_total r h with h₁|h₁
  · rw [cost_hi h₁,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hu.le
  · rw [cost_lo h₁ hh,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show r ≤ 16*h by omega)

theorem cost_sum (r N : ℕ) : (∑ i ∈ I N, cost r (2^i)) ≤ 6 := by
  by_cases hr : 0 < r
  · have h := dyadic_sum (w:=fun i => 2^i) N (fun i => by positivity)
      (fun i => pow_succ' _ _) (Nat.cast_pos.mpr hr : (0:ℝ) < r)
    apply le_trans (sum_le_sum_of_subset_of_nonneg (show I N ⊆ range N from filter_subset _ _)
      (fun i _ _ => cost_pos r (2^i)))
    unfold cost
    simp only [div_eq_mul_inv _ (r:ℝ),← sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  · simp [cost,show r = 0 by omega]

theorem cost_single (hm : 16 ≤ m) (hN : M m ≤ 4*N) (i : ℕ) :
    |q m N (2^i) - model m (pick m N) i| ≤
    384 + 196608 * (m:ℝ)^2 * cost (R m N) (2^i) := by
  have hh : 1 ≤ 2^i := Nat.one_le_two_pow
  have hp := cost_pos (R m N) (2^i)
  have h₀ : 0 ≤ 196608 * (m:ℝ)^2 * cost (R m N) (2^i) := by positivity
  by_cases ht : T m ≤ 2^i
  · have hz : model m (pick m N) i = 0 := by
      by_contra he
      exact (not_lt_of_ge ht) (in_pair hm he).2.2
    rw [hz,sub_zero]
    exact (q_long hm hN hh ht).trans (le_add_of_nonneg_right h₀)
  by_cases hn : R m N ≤ 4*T m
  · apply le_add_of_nonneg_of_le (by norm_num : (0:ℝ) ≤ 384)
    by_cases hs : 8*2^i < R m N
    · have hz : model m (pick m N) i = 0 := by
        by_contra he
        have := (in_pair hm he).2.1
        omega
      rw [hz,sub_zero,cost_lo (by omega : 2^i ≤ R m N) hh,← mul_div_assoc]
      exact tiny hm hN hn hh hs
    by_cases hu : 16*R m N ≤ 2^i
    · apply (high hm hn (by omega : 2^i ≤ T m) hu).trans
      rw [cost_hi (by omega : R m N ≤ 2^i)]
      have hr : (M m:ℝ) ≤ 4*N := by exact_mod_cast hN
      have hN' : 0 < N := by have := M_pos m;omega
      have he := self_est hm hn
      calc
        _ ≤ 3 * (48*(m:ℝ)^2 * (4*N) * R m N) / (((2^i:ℕ):ℝ)*N) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply he.trans
          gcongr
        _ = 576*(m:ℝ)^2*((R m N:ℝ)/((2^i:ℕ):ℝ)) := by field_simp;ring
        _ ≤ _ := by gcongr;norm_num
    have hc := cost_mid (r:=R m N) (h:=2^i) hh (by omega) (by omega)
    apply (abs_sub _ _).trans
    apply (add_le_add (q_abs hm hN hh) (model_abs hm hN i)).trans
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (m:ℝ)),sq_nonneg (m:ℝ)]
  · have hz : model m (pick m N) i = 0 := by
      by_contra he
      have h₁ := (in_pair hm he).1
      have h₂ := (mspace hm).1
      omega
    rw [hz,sub_zero]
    exact (far_est hm hN (lt_of_not_ge hn) hh (by omega)).trans
      (by linarith)

end TH.J
end

-- At N equal to M the alternating signal has order m cubed.
noncomputable section
namespace TH.J
open Finset
open scoped Classical

theorem base_gain {m j : ℕ} (hm : 16 ≤ m) (hj : j < m) :
    (m:ℝ)^2/128 ≤ pick m (M m) j := by
  have hr : R m (M m) = 0 := by simp [R]
  have hz := (shifted_zero (N:=M m) hm (by omega) hj (by omega)).1
  have hw := w_pos m j
  have hp := M_pos m
  rw [pick,ite_eq_left (by omega),qeq hm,zeroB hm,hz,mul_zero,sub_zero,zero_add,
    show 2*(8*w m j) = 16*w m j by omega,le_div_iff₀ (by positivity)]
  apply le_trans _ (central_peak hm hj)
  push_cast
  exact le_of_eq (by ring)

theorem gain {m : ℕ} (hm : 100000000000000 ≤ m) (u : Seq)
    (hu : ∀ i, i ∉ I (M m) → u i = 0)
    (he : (∑ i ∈ I (M m), |u i - model m (pick m (M m)) i|) ≤
      2000000 * Real.log (M m)^2) :
    (1/(2*128^2*65^6):ℝ) * Real.log (M m)^6 ≤
      ∑ r ∈ range (M m), |∑ i ∈ I (M m), u i * u (i+r)| := by
  have hm' : 16 ≤ m := by omega
  have hp := M_pos m
  have h₀ : (0:ℝ) ≤ Real.log (M m) := Real.log_nonneg (by exact_mod_cast hp)
  have hlog := loghigh (N:=M m) hm' (by omega) hp
  have hl := lag_lower (m:=m) (g:=pick m (M m))
    (fun j hj => scale_room hm' hj (by omega) (by omega)) hu
  have hs : (m:ℝ)^3/128 ≤ ∑ j ∈ range m, pick m (M m) j := by
    have hh := sum_le_sum (s:=range m) (fun j hj => base_gain hm' (mem_range.mp hj))
    rw [sum_const,card_range,nsmul_eq_mul] at hh
    exact le_trans (le_of_eq (by ring)) hh
  have hb : 2000000*Real.log (M m)^2 ≤ (m:ℝ)^3/128 := by
    have hm'' : (100000000000000:ℝ) ≤ m := by exact_mod_cast hm
    calc
      _ ≤ 2000000 * (65*(m:ℝ))^2 := by gcongr
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hm'' (sq_nonneg (m:ℝ)),sq_nonneg (m:ℝ)]
  let Q := ∑ r ∈ range (M m), |∑ i ∈ I (M m), u i * u (i+r)|
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => abs_nonneg _
  have h₁ : (m:ℝ)^3/128 ≤ Real.sqrt (2*Q) := by
    unfold Q
    linarith only [hs,hb,hl,he]
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [Real.sq_sqrt (by positivity)] at h₂
  calc
    _ ≤ (1/(2*128^2*65^6):ℝ)*(65*(m:ℝ))^6 := by gcongr
    _ = ((m:ℝ)^3/128)^2/2 := by ring
    _ ≤ Q := by linarith only [h₂]

end TH.J
end

-- One infinite sequence satisfies both requirements.
noncomputable section
namespace TH.J
open Finset
open scoped Classical
variable {m N : ℕ} {f : Seq}

def u (a : Seq) (N i : ℕ) : ℝ := if i ∈ I N then A a N (2^i) N else 0

theorem combined (hf : f 0 = 0) (h₁ : 16 ≤ N) (hm : 16 ≤ m)
    (hN : M m ≤ 4*N) (hc : Close f m N) :
    (∑ i ∈ I N, |u (delta f 1) N i - model m (pick m N) i|) ≤
      2000000*Real.log N^2 := by
  have he (i : ℕ) (hi : i ∈ I N) :
      |u (delta f 1) N i - model m (pick m N) i| ≤
      512 + 196608 * (m:ℝ)^2 * cost (R m N) (2^i) := by
    rw [u,ite_eq_left hi]
    apply (abs_sub_le _ (q m N (2^i)) _).trans
    have ht := old_error hm hN (show 1 ≤ 2^i from Nat.one_le_two_pow) hc hf
      (height_bound (layout hm))
    linarith only [ht,cost_single hm hN i]
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have hlog := mlog hm hN
  have hml : (16:ℝ) ≤ m := by exact_mod_cast hm
  have hhi : 1 ≤ Real.log N := by linarith
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) hlog 2
  have h₃ := mul_le_mul_of_nonneg_left (cost_sum (R m N) N)
    (show 0 ≤ 196608*(m:ℝ)^2 by positivity)
  nlinarith only [h₂,h₃,index_count h₁,hhi,sq_nonneg (Real.log N)]

theorem conclusion :
    ∃ a : Seq, ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ (∀ i, 1 ≤ i → |a i| ≤ 1) ∧
    (∀ N : ℕ, 16 ≤ N → Energy a N B ∧
      ∃ σ : ℕ → ℕ, Set.BijOn σ (↑(I N) : Set ℕ) (↑(I N) : Set ℕ) ∧
      (∑ i ∈ I N, |u a N i + u a N (σ i)|) ≤ B*Real.log N^2) ∧
    ∀ X : ℕ, ∃ N ≥ max 16 X, c*Real.log N^6 ≤
      ∑ r ∈ range N, |∑ i ∈ I N, u a N i * u a N (i+r)| := by
  have hl (m : ℕ) (hm : 16 ≤ m) (x : ℕ) (hx : 1 ≤ x) : |delta (F m) 1 x| ≤ 1 := by
    have h := bounded_sheet (layout hm) hx
    rw [sheet_eq] at h
    exact h
  obtain ⟨f,hf,hf',hs,ht⟩ := infinite_build (fun _ h => fzero h)
    (fun _ h => height_bound (layout h)) hl
  refine ⟨delta f 1,4000000,1/(2*128^2*65^6),by norm_num,by norm_num,hf',?_,?_⟩
  · intro N h₁
    rcases hs N with h|⟨m,hm,hN,hc⟩
    · have hz (k x : ℕ) : D (delta f 1) N k x = 0 := by
        rw [diff_sum hf,h _ (min_le_left _ _),h _ (min_le_left _ _),sub_self]
      constructor
      · intro k _ _
        simp only [hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero]
        positivity
      · refine ⟨id,Set.bijOn_id _,?_⟩
        have hu (i : ℕ) : u (delta f 1) N i = 0 := by simp [u,A,hz]
        simp only [hu,add_zero,abs_zero,sum_const_zero]
        positivity
    · constructor
      · intro k hk hk'
        exact (energy_close hm hN hc hf k hk hk').trans (by gcongr;norm_num)
      · obtain ⟨σ,hσ,h⟩ := match_model (g:=pick m N) (fun _ => pick_in hm hN) (u (delta f 1) N)
        refine ⟨σ,hσ,h.trans ?_⟩
        linarith only [combined hf h₁ hm hN hc]
  · intro X
    obtain ⟨m,hm,hx,hc⟩ := ht (max X 100000000000000)
    have hN : 64*m < M m := Nat.lt_two_pow_self
    refine ⟨M m,by omega,gain (by omega) _ (fun i hi => by simp [u,hi]) ?_⟩
    exact combined hf (by omega) hm (by omega) hc

end TH.J
end

theorem Conjectures.TriangleLogSaving.Wmj3 : (open scoped Classical in
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let A := fun (a : ℕ → ℝ) (N h t : ℕ) =>
  (∑ x ∈ Finset.Ico 1 t, D a N h x * D a N h (t-x)) / ((h:ℝ)*N)
let I := fun N : ℕ => (Finset.range N).filter fun i =>
  4*2^i ≤ N ∧ Real.log N ≤ (2:ℝ)^i ∧ (2:ℝ)^i*Real.log N^2 ≤ N
∃ a : ℕ → ℝ, ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ (∀ i : ℕ, 1 ≤ i → |a i| ≤ 1) ∧
 let u := fun N i : ℕ => if i ∈ I N then A a N (2^i) N else 0
 (∀ N : ℕ, 16 ≤ N → Energy a N B ∧
   ∃ σ : ℕ → ℕ, Set.BijOn σ (↑(I N) : Set ℕ) (↑(I N) : Set ℕ) ∧
   (∑ i ∈ I N, |u N i+u N (σ i)|) ≤ B*Real.log N^2) ∧
 ∀ X : ℕ, ∃ N ≥ max 16 X, c*Real.log N^6 ≤
  ∑ r ∈ Finset.range N, |∑ i ∈ I N, u N i*u N (i+r)|) := by
  exact TH.J.conclusion
