import Mathlib

-- A balanced sequence with square budgets and a large triangular sum.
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

-- The summands are the discrete slopes of disjoint triangular pulses.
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

-- At most two pulses contribute to any moving sum.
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

-- A dyadic sum over widths.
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

-- Place reflected pairs of pulses at many scales.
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

-- Verify disjointness and the end conditions.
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

-- The reflection places the rising slopes at a positive height.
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

-- Exponential scales.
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

-- The single block obeys all the required square budgets.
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

-- Concatenate a weighted row of identical balanced blocks.
noncomputable section
namespace TH
open Finset
open scoped Classical

def tile (L : ℕ) (c a : Seq) (x : ℕ) : ℝ := c ((x-1)/L) * a ((x-1) % L+1)

theorem tile_apply {i L : ℕ} (hi : i ∈ Icc 1 L) (c a : Seq) (j : ℕ) :
    tile L c a (j*L+i) = c j * a i := by
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  have hi' : i-1 < L := by omega
  rw [tile, show j*L+i-1 = (i-1) + L*j by rw [mul_comm L j];omega,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi',zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi', Nat.sub_add_cancel hi₁]

theorem tile_sum (M L : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ Icc 1 (M*L), f x) = ∑ j ∈ range M, ∑ i ∈ Icc 1 L, f (j*L+i) := by
  simp only [show ∀ n : ℕ, Icc 1 n = Ioc 0 n by
    intro n;ext i;simp only [mem_Icc,mem_Ioc];omega]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ,← ih, Nat.succ_mul, ← sum_Ioc_consecutive f (Nat.zero_le (M*L)) (by omega)]
    congr 1
    symm
    apply sum_nbij' (fun i => M*L+i) (fun x => x-M*L) <;>
      simp only [mem_Ioc] <;> intros <;> first | omega | trivial

end TH
end

-- The triangular sum detects the products on the reverse diagonal.
noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem peak_tile_prefix {L : ℕ} {a : Seq}
    (ha : ∑ i ∈ Icc 1 L, a i = 0) (c : Seq) (j r : ℕ) (hr : r ≤ L) :
    (∑ i ∈ Icc 1 (j*L+r), tile L c a i) = c j * ∑ i ∈ Icc 1 r, a i := by
  have hz : (∑ i ∈ Icc 1 (j*L), tile L c a i) = 0 := by
    rw [tile_sum]
    apply sum_eq_zero
    intro b _
    rw [sum_congr rfl (fun i hi => tile_apply hi c a b),← mul_sum,ha,mul_zero]
  have he : Icc 1 (j*L+r) = Icc 1 (j*L) ∪ Ioc (j*L) (j*L+r) := by
    ext i
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 (j*L)) (Ioc (j*L) (j*L+r)) := by
    rw [disjoint_left]
    intro i hi hj
    exact (not_lt_of_ge (mem_Icc.mp hi).2) (mem_Ioc.mp hj).1
  rw [he,sum_union hd,hz,zero_add,mul_sum]
  symm
  apply sum_bij (fun i _ => j*L+i)
  · intro i hi
    have := mem_Icc.mp hi
    exact mem_Ioc.mpr (by omega)
  · intro i _ k _ h
    omega
  · intro i hi
    have := mem_Ioc.mp hi
    exact ⟨i-j*L,mem_Icc.mpr (by omega),by omega⟩
  · intro i hi
    have := mem_Icc.mp hi
    exact (tile_apply (mem_Icc.mpr (by omega)) c a j).symm

theorem tile_S {L M : ℕ} {a : Seq} (hl : 1 ≤ L)
    (ha : ∑ i ∈ Icc 1 L, a i = 0) (c : Seq) :
    S (tile L c a) (M*L) (M*L) =
      (∑ j ∈ range M, c j * c (M-1-j)) * S a L L := by
  simp only [S,min_self,min_eq_right (Nat.sub_le _ _)]
  rw [tile_sum,sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hj' := mem_range.mp hj
  have hi' := (mem_Icc.mp hi).2
  have hm : M*L = j*L + (M-1-j)*L + L := by
    rw [← Nat.add_mul,← Nat.succ_mul,show (j+(M-1-j)).succ=M by omega]
  have he : M*L-(j*L+i) = (M-1-j)*L+(L-i) := by
    rw [hm]
    omega
  have hr : L-i < L := Nat.sub_lt hl (mem_Icc.mp hi).1
  rw [he,tile_apply hi,peak_tile_prefix ha c _ _ hr.le]
  ring

end TH
end

-- Even long windows have at most two contributing blocks.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem tile_D {a : Seq} {N h x : ℕ} :
    (∑ j ∈ range h, if x-j ∈ Icc 1 N then a (x-j) else 0) = D a N h x := by
  rw [← sum_filter,D]
  apply sum_nbij' (fun j => x-j) (fun i => x-i) <;>
    simp only [mem_filter,mem_range,mem_Icc,mem_Ioc] <;> intros <;> first | omega | trivial

private theorem re_window (a : Seq) (N h x : ℕ) :
    D a N h x = ∑ i ∈ Icc 1 N, if x-h < i ∧ i ≤ x then a i else 0 := by
  rw [← sum_filter,D]
  congr 1
  ext i
  simp only [mem_filter,mem_Icc,mem_Ioc]
  omega

private theorem re_expand (a c : Seq) (M L h x : ℕ) :
    D (tile L c a) (M*L) h x = ∑ j ∈ range M, c j * D a L h (x-j*L) := by
  rw [re_window, tile_sum]
  apply sum_congr rfl
  intro j _
  rw [re_window, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_Icc.mp hi
  rw [tile_apply hi, mul_ite, mul_zero]
  congr 1
  apply propext
  omega

private def rePref (a : Seq) (L y : ℕ) := ∑ i ∈ Icc 1 (min y L), a i

private theorem re_diff (a : Seq) (L h y : ℕ) :
    D a L h y = rePref a L y - rePref a L (y-h) := by
  unfold rePref D
  have hu : Icc 1 (min y L) = Icc 1 (min (y-h) L) ∪ Ioc (y-h) (min y L) := by
    ext i
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 (min (y-h) L)) (Ioc (y-h) (min y L)) := by
    rw [disjoint_left]
    simp only [mem_Icc,mem_Ioc]
    intros
    omega
  rw [hu,sum_union hd]
  ring

variable {L M : ℕ} {a c : Seq}

private theorem re_live (ha : Good a L 16) {x : ℕ}
    (h : rePref a L x ≠ 0) : 1 ≤ x ∧ x < L := by
  have hx : x ≠ 0 := fun h0 => h (by simp [rePref,h0])
  have hx' : ¬ L ≤ x := fun hL => h (by rw [rePref,min_eq_right hL,ha.2.2])
  omega

private theorem re_point (ha : Good a L 16) (hc : ∀ j < M, |c j| ≤ 1) (h x : ℕ) :
    D (tile L c a) (M*L) h x ^ 2 ≤ 2 * ∑ j ∈ range M, D a L h (x-j*L) ^ 2 := by
  let T := (range M).filter fun j => D a L h (x-j*L) ≠ 0
  let B := fun y => (range M).filter fun j => rePref a L (y-j*L) ≠ 0
  have hb (y : ℕ) : (B y).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    have h1 := re_live ha (mem_filter.mp hi).2
    have h2 := re_live ha (mem_filter.mp hj).2
    rcases lt_trichotomy i j with hij|hij|hij
    · have hi' := Nat.mul_le_mul_right L hij
      rw [Nat.succ_mul] at hi'
      omega
    · exact hij
    · have hj' := Nat.mul_le_mul_right L hij
      rw [Nat.succ_mul] at hj'
      omega
  have hT : T ⊆ B x ∪ B (x-h) := by
    intro j hj
    obtain ⟨hj,hne⟩ := mem_filter.mp hj
    simp only [mem_union,B,mem_filter,hj,true_and]
    by_contra! hz
    exact hne (by rw [re_diff, show x-j*L-h = x-h-j*L by omega,hz.1,hz.2,sub_self])
  have ht : (T.card : ℝ) ≤ 2 := by
    have ht' := (card_le_card hT).trans ((card_union_le _ _).trans (Nat.add_le_add (hb x) (hb (x-h))))
    exact_mod_cast ht'
  rw [re_expand]
  calc
    _ = (∑ j ∈ T, c j * D a L h (x-j*L))^2 := by
      congr 1
      symm
      apply sum_subset (filter_subset _ _)
      intro j hj ht'
      have he : D a L h (x-j*L) = 0 := by
        by_contra hne
        exact ht' (mem_filter.mpr ⟨hj,hne⟩)
      simp [he]
    _ ≤ (T.card : ℝ) * ∑ j ∈ T, (c j * D a L h (x-j*L))^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      apply mul_le_mul ht _ (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show T ⊆ range M from filter_subset _ _) fun _ _ _ => sq_nonneg _)
      apply sum_le_sum
      intro j hj
      rw [sq_le_sq,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hc j (mem_range.mp (mem_filter.mp hj).1))


private theorem re_shift (f g : Seq)
    (hf : ∀ x, f x ≠ 0 → x ∈ Icc 1 (2*L) ∧ f x ^ 2 ≤ g x ^ 2)
    (T : Finset ℕ) (k : ℕ) :
    (∑ x ∈ T, f (x-k) ^ 2) ≤ ∑ y ∈ Icc 1 (2*L), g y ^ 2 := by
  let U := T.filter fun x => f (x-k) ≠ 0
  have hi : Set.InjOn (fun x : ℕ => x-k) U := by
    intro x hx y hy he
    have h1 := mem_Icc.mp (hf _ (mem_filter.mp hx).2).1
    have h2 := mem_Icc.mp (hf _ (mem_filter.mp hy).2).1
    dsimp at he
    omega
  have hs : U.image (fun x => x-k) ⊆ Icc 1 (2*L) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hf _ (mem_filter.mp hx).2).1
  calc
    _ = ∑ x ∈ U, f (x-k) ^ 2 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro x hx hn
      have he : f (x-k) = 0 := by
        by_contra hne
        exact hn (mem_filter.mpr ⟨hx,hne⟩)
      simp [he]
    _ ≤ ∑ x ∈ U, g (x-k) ^ 2 := sum_le_sum fun _ hx => (hf _ (mem_filter.mp hx).2).2
    _ = ∑ y ∈ U.image (fun x => x-k), g y ^ 2 := by rw [sum_image hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _

private theorem re_long (ha : Good a L 16) (T : Finset ℕ) (h k : ℕ) :
    (∑ x ∈ T, D a L h (x-k) ^ 2) ≤ 4 * ∑ y ∈ Icc 1 (2*L), D a L L y ^ 2 := by
  have hs (w : ℕ) := re_shift (L:=L) (rePref a L) (D a L L) (by
    intro x hx
    have hh := re_live ha hx
    refine ⟨mem_Icc.mpr ⟨hh.1,by omega⟩,?_⟩
    rw [re_diff, Nat.sub_eq_zero_of_le hh.2.le]
    simp [rePref]) T w
  calc
    _ ≤ ∑ x ∈ T, 2 * (rePref a L (x-k)^2 + rePref a L (x-(k+h))^2) := by
      apply sum_le_sum
      intro x _
      rw [re_diff, Nat.sub_sub]
      nlinarith only [sq_nonneg (rePref a L (x-k)+rePref a L (x-(k+h)))]
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      linarith only [hs k,hs (k+h)]

private theorem re_any (hl : 1 ≤ L) (ha : Good a L 16)
    (T : Finset ℕ) (h k : ℕ) (hh : 1 ≤ h) :
    (∑ x ∈ T, D a L h (x-k) ^ 2) ≤
      64*(h:ℝ)*L*Real.log (2*(L:ℝ)/(min h L : ℕ))^2 := by
  rcases le_total h L with h1|h1
  · rw [min_eq_left h1]
    have hs := re_shift (L:=L) (D a L h) (D a L h) (by
      intro x hx
      refine ⟨mem_Icc.mpr ?_, le_rfl⟩
      rw [re_diff] at hx
      by_cases h0 : rePref a L x = 0
      · have hx' := re_live ha (x:=x-h) (fun hz => hx (by rw [h0,hz,sub_self]))
        omega
      have hx' := re_live ha h0
      omega) T k
    exact (hs.trans (ha.1 h hh h1)).trans (by gcongr;norm_num)
  · rw [min_eq_right h1]
    apply (re_long ha T h k).trans
    apply (mul_le_mul_of_nonneg_left (ha.1 L hl le_rfl) (by norm_num : (0:ℝ) ≤ 4)).trans
    rw [← mul_assoc,← mul_assoc,← mul_assoc, show (4:ℝ)*16 = 64 by norm_num]
    gcongr


private theorem re_log (hl : 1 ≤ L) (hm : 1 ≤ M)
    {h : ℕ} (hh : 1 ≤ h) (hh' : h ≤ M*L) :
    Real.log (2*(L:ℝ)/(min h L : ℕ))^2 ≤ Real.log (2*((M*L:ℕ):ℝ)/h)^2 := by
  have hL : (L:ℝ) ≤ ((M*L:ℕ):ℝ) := by
    exact_mod_cast (show L ≤ M*L by simpa using Nat.mul_le_mul_right L hm)
  have hH : (h:ℝ) ≤ ((M*L:ℕ):ℝ) := by exact_mod_cast hh'
  have hmin : ((min h L : ℕ):ℝ) ≤ L := by exact_mod_cast min_le_right h L
  have h1 : (1:ℝ) ≤ 2*(L:ℝ)/(min h L : ℕ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have h2 : 2*(L:ℝ)/(min h L : ℕ) ≤ 2*((M*L:ℕ):ℝ)/h := by
    rcases le_total h L with he|he
    · rw [min_eq_left he]
      gcongr
    · rw [min_eq_right he,mul_div_cancel_right₀ _ (by positivity)]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact pow_le_pow_left₀ (Real.log_nonneg h1) (Real.log_le_log (by positivity) h2) _

theorem tile_good (hl : 1 ≤ L) (hm : 1 ≤ M)
    (ha : Good a L 16) (hc : ∀ j < M, |c j| ≤ 1) : Good (tile L c a) (M*L) 256 := by
  refine ⟨?_,?_,?_⟩
  · intro h hh hh'
    let T := Icc 1 (2*(M*L))
    apply (sum_le_sum (s:=T) (fun x _ => re_point ha hc h x)).trans
    rw [← mul_sum,sum_comm]
    apply (mul_le_mul_of_nonneg_left
      (sum_le_sum (s:=range M) fun j _ => re_any hl ha T h (j*L) hh) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [sum_const,card_range,nsmul_eq_mul]
    calc
      _ = 128*(h:ℝ)*((M*L:ℕ):ℝ)*Real.log (2*(L:ℝ)/(min h L : ℕ))^2 := by
        push_cast
        ring
      _ ≤ _ := by
        apply mul_le_mul _ (re_log hl hm hh hh') (sq_nonneg _) (by positivity)
        gcongr
        norm_num
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    rw [tile, abs_mul]
    have hj : (i-1)/L < M := (Nat.div_lt_iff_lt_mul hl).mpr (by omega)
    have hi' : (i-1) % L + 1 ∈ Icc 1 L :=
      mem_Icc.mpr ⟨by omega, Nat.mod_lt _ hl⟩
    exact (mul_le_mul (hc _ hj) (ha.2.1 _ hi') (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [tile_sum]
    apply sum_eq_zero
    intro j _
    rw [sum_congr (s₂:=Icc 1 L) rfl (fun i hi => tile_apply hi c a j), ← mul_sum,ha.2.2,mul_zero]

end TH
end

-- Within each residue class the weighted correlation is a polynomially
-- weighted correlation of the block coefficients.
noncomputable section
namespace TH
open Finset

def RC (a : Seq) (N s k : ℕ) : ℝ :=
  (∑ i ∈ Icc 1 (N-k), ((2*(i:ℝ)+k)/(2*N))^s * a i * a (i+k))/(N:ℝ)

theorem tile_RC {L M : ℕ} {a c : Seq} (hl : 1 ≤ L) (hc : ∀ j, M ≤ j → c j = 0)
    (s k : ℕ) : RC (tile L c a) (M*L) s k =
      (∑ i ∈ Icc 1 L, (∑ j ∈ range M,
        ((2*((j*L+i:ℕ):ℝ)+k)/(2*((M*L:ℕ):ℝ)))^s * (c j * c (j+((i+k-1)/L)))) *
        (a i * a ((i+k-1) % L+1))) / ((M*L:ℕ):ℝ) := by
  unfold RC
  congr 1
  let f (i : ℕ) := ((2*(i:ℝ)+k)/(2*((M*L:ℕ):ℝ)))^s * tile L c a i * tile L c a (i+k)
  have he : (∑ i ∈ Icc 1 (M*L-k), f i) = ∑ i ∈ Icc 1 (M*L), f i := by
    apply sum_subset
    · intro i hi
      have hh := mem_Icc.mp hi
      exact mem_Icc.mpr ⟨hh.1,hh.2.trans (Nat.sub_le _ _)⟩
    intro i hi hn
    simp only [mem_Icc] at hi hn
    have hx : M ≤ (i+k-1)/L := (Nat.le_div_iff_mul_le hl).mpr (by omega)
    simp [f,tile,hc _ hx]
  rw [he,tile_sum,sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  have hi' := mem_Icc.mp hi
  unfold f
  rw [tile_apply hi, tile, show j*L+i+k-1 = (i+k-1)+L*j by rw [mul_comm L j];omega,
    Nat.add_mul_div_left _ _ hl, Nat.add_mul_mod_self_left, add_comm ((i+k-1)/L) j]
  ring

end TH
end

-- Smooth the indicator of three quarters of the row by L binary averages.
-- Multiply it by the two phases of the period-four pattern ++--.
-- The central plateau still forces a large difference on the reverse diagonal.
noncomputable section
namespace TH
namespace Band
open Finset
open scoped Classical

def prev (f : Seq) : Seq
  | 0 => 0
  | j+1 => f j

def W (L : ℕ) : ℕ → Seq
  | 0 => fun j => if j < 3*L then 1 else 0
  | r+1 => fun j => (W L r j + prev (W L r) j)/2

theorem W_bounds (L r j : ℕ) : 0 ≤ W L r j ∧ W L r j ≤ 1 := by
  induction r generalizing j with
  | zero => simp only [W];split <;> norm_num
  | succ r ih =>
    have hp : 0 ≤ prev (W L r) j ∧ prev (W L r) j ≤ 1 := by
      cases j with
      | zero => simp [prev]
      | succ i => exact ih i
    rw [W]
    constructor <;> linarith [ih j]

theorem W_zero {L r j : ℕ} (h : 3*L+r ≤ j) : W L r j = 0 := by
  induction r generalizing j with
  | zero => simp [W,show ¬j < 3*L by omega]
  | succ r ih =>
    cases j with
    | zero => omega
    | succ i => simp [W,prev,ih (j:=i+1) (by omega),ih (j:=i) (by omega)]

theorem W_one {L r j : ℕ} (h : r ≤ j) (hj : j < 3*L) : W L r j = 1 := by
  induction r generalizing j with
  | zero => simp [W,hj]
  | succ r ih =>
    cases j with
    | zero => omega
    | succ i =>
      simp only [W,prev,ih (j:=i+1) (by omega) hj, ih (j:=i) (by omega) (by omega)]
      norm_num

def u (j : ℕ) : ℝ := if j % 4 < 2 then 1 else -1
def v (j : ℕ) : ℝ := if j % 4 = 0 ∨ j % 4 = 3 then 1 else -1

theorem step_u (j : ℕ) : u (j+1) = v j := by
  unfold u v
  split <;> split <;> first | rfl | omega

theorem step_v (j : ℕ) : v (j+1) = -u j := by
  unfold u v
  split <;> split <;> first | omega | norm_num

theorem pair (j k : ℕ) :
    u j * u (j+k) - v j * v (j+k) = (-1:ℝ)^j * (u k - v k) := by
  induction j with
  | zero => norm_num [u,v]
  | succ j ih =>
    rw [Nat.succ_add,step_u,step_u,step_v,step_v,pow_succ]
    linarith

def U (L j : ℕ) : ℝ := W L L j * u j
def V (L j : ℕ) : ℝ := W L L j * v j

theorem UV_bound (L j : ℕ) : |U L j| ≤ 1 ∧ |V L j| ≤ 1 := by
  simp only [U,V,abs_mul,abs_of_nonneg (W_bounds L L j).1,u,v]
  split <;> split <;> simpa using (W_bounds L L j).2

theorem UV_zero {L j : ℕ} (hj : 4*L ≤ j) : U L j = 0 ∧ V L j = 0 := by
  simp [U,V,W_zero (L:=L) (r:=L) (j:=j) (by omega)]

theorem mirror (L : ℕ) :
    4*(L:ℝ) ≤ (∑ j ∈ range (4*L), V L j * V L (4*L-1-j)) -
      ∑ j ∈ range (4*L), U L j * U L (4*L-1-j) := by
  have he (j : ℕ) (hj : j < 4*L) :
      V L j * V L (4*L-1-j) - U L j * U L (4*L-1-j) =
      2*W L L j * W L L (4*L-1-j) := by
    unfold U V v u
    split_ifs <;> first | omega | ring
  rw [← sum_sub_distrib,sum_congr rfl (fun j hj => he j (mem_range.mp hj))]
  calc
    _ = ∑ _j ∈ Ico L (3*L), (2:ℝ) := by
      rw [sum_const, Nat.card_Ico,show 3*L-L=2*L by omega,nsmul_eq_mul]
      push_cast
      ring
    _ = ∑ j ∈ Ico L (3*L), 2*W L L j * W L L (4*L-1-j) := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
      rw [W_one h₁ h₂,W_one (r:=L) (L:=L) (j:=4*L-1-j) (by omega) (by omega)]
      ring
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact mem_range.mpr (by have := mem_Ico.mp hj;omega)
      · intro j _ _
        exact mul_nonneg (mul_nonneg (by norm_num) (W_bounds _ _ _).1) (W_bounds _ _ _).1

end Band
end TH
end

-- At fixed lag the difference of the two products alternates in sign.
-- One binary average cancels the leading terms at equal lags, leaving
-- two neighboring lags and terms containing a first difference.
noncomputable section
namespace TH.Band
open Finset
open scoped Classical

def alt (L r k : ℕ) (f : Seq) : ℝ :=
  ∑ j ∈ range (4*L), (-1:ℝ)^j * W L r j * W L r (j+k) * f j

def diff (f : Seq) (j : ℕ) : ℝ := f (j+1) - f j

theorem previous {L r : ℕ} (hr : r < L) (g : Seq) :
    (∑ j ∈ range (4*L), (-1:ℝ)^j * prev (W L r) j * g j) =
    -(∑ j ∈ range (4*L), (-1:ℝ)^j * W L r j * g (j+1)) := by
  let F (j : ℕ) := (-1:ℝ)^j * prev (W L r) j * g j
  have ht : F (4*L) = 0 := by
    unfold F
    have h : prev (W L r) (4*L) = 0 := by
      rw [show 4*L=4*L-1+1 by omega,prev,W_zero (by omega)]
    rw [h,mul_zero,zero_mul]
  have h : (∑ j ∈ range (4*L+1), F j) = ∑ j ∈ range (4*L), F j := by
    rw [sum_range_succ,ht,add_zero]
  change (∑ j ∈ range (4*L), F j) = _
  rw [← h,sum_range_succ',show F 0 = 0 by simp [F,prev],add_zero,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  simp only [F,prev,pow_succ]
  ring

theorem alt_step {L r : ℕ} (hr : r < L) (k : ℕ) (f : Seq) :
    4 * alt L (r+1) k f =
      -alt L r k (diff f) - (alt L r (k+1) f + alt L r (k+1) (diff f)) +
      if k = 0 then -(alt L r 1 f + alt L r 1 (diff f)) else alt L r (k-1) f := by
  have h₁ : (∑ j ∈ range (4*L), (-1:ℝ)^j * prev (W L r) j * (W L r (j+k) * f j)) =
      -(alt L r (k+1) f + alt L r (k+1) (diff f)) := by
    rw [previous hr (fun j => W L r (j+k) * f j),alt,alt,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show j+1+k=j+(k+1) by omega,diff]
    ring
  have h₂ : (∑ j ∈ range (4*L), (-1:ℝ)^j * prev (W L r) j * (prev (W L r) (j+k) * f j)) =
      -(alt L r k f + alt L r k (diff f)) := by
    rw [previous hr (fun j => prev (W L r) (j+k) * f j),alt,alt,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show j+1+k=j+k+1 by omega,prev,diff]
    ring
  have h₃ : (∑ j ∈ range (4*L), (-1:ℝ)^j * W L r j * (prev (W L r) (j+k) * f j)) =
      if k = 0 then -(alt L r 1 f + alt L r 1 (diff f)) else alt L r (k-1) f := by
    cases k with
    | zero =>
      simp only [ite_true]
      rw [← h₁]
      apply sum_congr rfl
      intro j _
      simp only [Nat.add_zero]
      ring
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k),Nat.succ_sub_one,alt]
      apply sum_congr rfl
      intro j _
      rw [Nat.add_succ,prev]
      ring
  calc
    _ = alt L r k f +
        (∑ j ∈ range (4*L), (-1:ℝ)^j * prev (W L r) j * (W L r (j+k) * f j)) +
        (∑ j ∈ range (4*L), (-1:ℝ)^j * prev (W L r) j * (prev (W L r) (j+k) * f j)) +
        (∑ j ∈ range (4*L), (-1:ℝ)^j * W L r j * (prev (W L r) (j+k) * f j)) := by
      rw [alt,mul_sum,alt,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      simp only [W]
      ring
    _ = _ := by rw [h₁,h₂,h₃];ring

end TH.Band
end

-- For a monomial of degree d the first difference has degree below d.
-- Work in a weighted basis to make its cost at most one quarter.
noncomputable section
namespace TH.Band
open Finset
open scoped Classical

def rad (s : ℕ) : ℝ := 4*(2:ℝ)^s

theorem rad_le (s : ℕ) : 4 ≤ rad s := by
  unfold rad
  linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=s)]

theorem alt_diff {L r d s : ℕ} {x : Seq} {b B : ℝ} (hb : |b| ≤ 1)
    (hx : ∀ j, x (j+1) = x j + b) (hB : 0 ≤ B) (hd : d ≤ s)
    (ih : ∀ i ≤ s, ∀ k : ℕ, |alt L r k (fun j => (x j)^i)| ≤ B * (rad s)^i)
    (k : ℕ) :
    |alt L r k (diff (fun j => (x j)^d))| ≤ B * (rad s)^d/4 := by
  have hp : 1 ≤ rad s := by linarith [rad_le s]
  have he : alt L r k (diff (fun j => (x j)^d)) =
      ∑ i ∈ range d, alt L r k (fun j => (x j)^i) * b^(d-i) * (d.choose i:ℝ) := by
    simp only [alt,sum_mul]
    rw [sum_comm (s:=range d)]
    apply sum_congr rfl
    intro j hj
    simp only [diff,hx,add_pow (x j) b d,sum_range_succ,Nat.sub_self,pow_zero,
      Nat.choose_self,Nat.cast_one,mul_one,add_sub_cancel_right]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  calc
    _ ≤ ∑ i ∈ range d, |alt L r k (fun j => (x j)^i) * b^(d-i) * (d.choose i:ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range d, (B * (rad s)^d/rad s) * (d.choose i:ℝ) := by
      apply sum_le_sum
      intro i hi
      have hl := mem_range.mp hi
      rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (d.choose i))]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg b) hb)).trans
      apply (ih i (by omega) k).trans
      rw [le_div_iff₀ (by linarith : 0 < rad s),mul_assoc,← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp hl) hB
    _ = (B * (rad s)^d/rad s) * ∑ i ∈ range d, (d.choose i:ℝ) := by rw [mul_sum]
    _ ≤ (B * (rad s)^d/rad s) * 2^s := by
      have h : (∑ i ∈ range d, d.choose i) ≤ 2^s := by
        apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
        rw [← Nat.sum_range_choose,sum_range_succ]
        omega
      apply mul_le_mul_of_nonneg_left _ (by have := rad_le s; positivity)
      exact_mod_cast h
    _ = _ := by
      unfold rad
      field_simp

end TH.Band
end

-- Each step contracts by at least a factor of three quarters uniformly in the lag.
noncomputable section
namespace TH.Band
open Finset
open scoped Classical

theorem alt_bound {L : ℕ} {x : Seq} {b : ℝ} (hb : |b| ≤ 1)
    (hx : ∀ j, x (j+1) = x j + b) (h₀ : ∀ j < 4*L, |x j| ≤ 4)
    (s r : ℕ) (hr : r ≤ L) :
    ∀ d ≤ s, ∀ k : ℕ,
    |alt L r k (fun j => (x j)^d)| ≤ 4*(L:ℝ) * (3/4:ℝ)^r * (rad s)^d := by
  induction r with
  | zero =>
    intro d hd k
    unfold alt
    apply le_trans (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _j ∈ range (4*L), (rad s)^d := by
        apply sum_le_sum
        intro j hj
        have hw (i : ℕ) : |W L 0 i| ≤ 1 := by
          rw [abs_of_nonneg (W_bounds L 0 i).1]
          exact (W_bounds _ _ _).2
        simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        apply (mul_le_of_le_one_left (by positivity)
          ((mul_le_of_le_one_right (abs_nonneg _) (hw (j+k))).trans (hw j))).trans
        exact pow_le_pow_left₀ (abs_nonneg _) ((h₀ j (mem_range.mp hj)).trans (rad_le s)) _
      _ = _ := by simp [sum_const,nsmul_eq_mul]
  | succ r ih =>
    specialize ih (by omega)
    intro d hd k
    let f : Seq := fun j => (x j)^d
    let T := 4*(L:ℝ) * (3/4:ℝ)^r * (rad s)^d
    have ht : 0 ≤ T := by
      have h : 0 ≤ rad s := by linarith [rad_le s]
      unfold T
      positivity
    have hf (i : ℕ) : |alt L r i f| ≤ T := ih d hd i
    have hg (i : ℕ) : |alt L r i (diff f)| ≤ T/4 :=
      alt_diff hb hx (by positivity) hd ih i
    have h : |4 * alt L (r+1) k f| ≤ 3*T := by
      rw [alt_step hr]
      have h₁ := abs_le.mp (hg k)
      have h₂ := abs_le.mp (hf (k+1))
      have h₃ := abs_le.mp (hg (k+1))
      split
      · have h₄ := abs_le.mp (hf 1)
        have h₅ := abs_le.mp (hg 1)
        rw [abs_le]
        constructor <;> linarith only [ht,h₁,h₂,h₃,h₄,h₅]
      · have h₄ := abs_le.mp (hf (k-1))
        rw [abs_le]
        constructor <;> linarith only [ht,h₁,h₂,h₃,h₄]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at h
    change |alt L (r+1) k f| ≤ _
    rw [pow_succ (3/4:ℝ)]
    unfold T at h
    linarith only [h]

theorem row_bound {L : ℕ} {x : Seq} {b : ℝ} (hb : |b| ≤ 1)
    (hx : ∀ j, x (j+1) = x j + b) (h₀ : ∀ j < 4*L, |x j| ≤ 4)
    (s k : ℕ) :
    |(∑ j ∈ range (4*L), (x j)^s * (U L j * U L (j+k))) -
      (∑ j ∈ range (4*L), (x j)^s * (V L j * V L (j+k)))| ≤
      2 * (4*(L:ℝ)) * (3/4:ℝ)^L * (rad s)^s := by
  have he :
      (∑ j ∈ range (4*L), (x j)^s * (U L j * U L (j+k))) -
      (∑ j ∈ range (4*L), (x j)^s * (V L j * V L (j+k))) =
      (u k-v k) * alt L L k (fun j => (x j)^s) := by
    rw [← sum_sub_distrib,alt,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold U V
    linear_combination W L L j * W L L (j+k) * (x j)^s * pair j k
  rw [he,abs_mul]
  have hs : |u k-v k| ≤ 2 := by
    unfold u v
    split <;> split <;> norm_num
  apply (mul_le_mul hs (alt_bound hb hx h₀ s L le_rfl s le_rfl k)
      (abs_nonneg _) (by norm_num)).trans
  exact le_of_eq (by ring)

end TH.Band
end

-- Apply this estimate to the affine position in each residue class.
noncomputable section
namespace TH.Band
open Finset
open scoped Classical

theorem grid {L i k : ℕ} (hl : 1 ≤ L) (hi : i ∈ Icc 1 L) (hk : k < 4*L*L) (s d : ℕ) :
    |(∑ j ∈ range (4*L), ((2*((j*L+i:ℕ):ℝ)+k)/(2*((4*L*L:ℕ):ℝ)))^s *
        (U L j * U L (j+d))) -
     (∑ j ∈ range (4*L), ((2*((j*L+i:ℕ):ℝ)+k)/(2*((4*L*L:ℕ):ℝ)))^s *
        (V L j * V L (j+d)))| ≤
      2 * (4*(L:ℝ)) * (3/4:ℝ)^L * (rad s)^s := by
  have hN : 0 < ((4*L*L:ℕ):ℝ) := by positivity
  have hn : L ≤ 4*L*L := Nat.le_mul_of_pos_left _ (by omega)
  let x (j : ℕ) := (2*((j*L+i:ℕ):ℝ)+k)/(2*((4*L*L:ℕ):ℝ))
  let b : ℝ := (2*L)/(2*((4*L*L:ℕ):ℝ))
  have hb : |b| ≤ 1 := by
    unfold b
    rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
    gcongr
  apply row_bound (x:=x) hb
  · intro j
    unfold x b
    rw [← add_div]
    congr 1
    push_cast
    ring
  · intro j hj
    have hu : j*L+i ≤ 4*L*L := by
      apply le_trans _ (Nat.mul_le_mul_right L hj)
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left (mem_Icc.mp hi).2 _
    have hu' : ((j*L+i:ℕ):ℝ) ≤ ((4*L*L:ℕ):ℝ) := by exact_mod_cast hu
    have hk' : (k:ℝ) < ((4*L*L:ℕ):ℝ) := by exact_mod_cast hk
    unfold x
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith only [hu',hk',hN]

theorem corr {L : ℕ} {a : Seq} (hl : 1 ≤ L) (ha : Good a L 16)
    (s k : ℕ) (hk : k < 4*L*L) :
    |RC (tile L (U L) a) (4*L*L) s k - RC (tile L (V L) a) (4*L*L) s k| ≤
      2 * (4*(L:ℝ)) * (3/4:ℝ)^L * (rad s)^s := by
  let E := 2 * (4*(L:ℝ)) * (3/4:ℝ)^L * (rad s)^s
  have hE : 0 ≤ E := by unfold E rad; positivity
  have hN : 0 < ((4*L*L:ℕ):ℝ) := by positivity
  rw [tile_RC hl (fun j hj => (UV_zero hj).1),tile_RC hl (fun j hj => (UV_zero hj).2),
    ← sub_div,abs_div,abs_of_pos hN,div_le_iff₀ hN,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (b:=∑ _i ∈ Icc 1 L, E)
  · apply sum_le_sum
    intro i hi
    rw [← sub_mul,abs_mul,abs_mul]
    have hd : (i+k-1) % L+1 ∈ Icc 1 L := mem_Icc.mpr
      ⟨by omega, Nat.succ_le_of_lt (Nat.mod_lt _ hl)⟩
    apply (mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) (ha.2.1 _ hd)).trans (ha.2.1 i hi))).trans
    exact grid hl hi hk s _
  · rw [sum_const,Nat.card_Icc,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ hE
    exact_mod_cast (show L+1-1 ≤ 4*L*L by
      rw [Nat.add_sub_cancel]
      exact Nat.le_mul_of_pos_left _ (by omega))

end TH.Band
end

-- The factor (3/4)^L beats every inverse power of the total length 4 L^2.
noncomputable section
namespace TH

theorem Rdecay (s D : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ℕ, 1 ≤ L →
      2 * (4*(L:ℝ)) * (3/4:ℝ)^L * (4*(2:ℝ)^s)^s ≤ M / (((4*L*L:ℕ):ℝ)^D) := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one (D+D+1)
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  obtain ⟨B,hB⟩ := ht.bddAbove_range
  let W := 8 * (4*(2:ℝ)^s)^s * 4^D
  have hw : 0 < W := by unfold W; positivity
  refine ⟨max 1 B * W,mul_pos (lt_max_of_lt_left zero_lt_one) hw,?_⟩
  intro L hL
  have hp : 0 < L := hL
  apply (le_div_iff₀ (by positivity : 0 < ((4*L*L:ℕ):ℝ)^D)).mpr
  have hb : (L:ℝ)^(D+D+1)*(3/4:ℝ)^L ≤ B := hB (Set.mem_range_self L)
  calc
    _ = ((L:ℝ)^(D+D+1)*(3/4:ℝ)^L)*W := by
      unfold W
      push_cast
      rw [pow_succ, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb.trans (le_max_right _ _)) hw.le

theorem Rlength : StrictMono (fun L : ℕ => 4*L*L) := by
  apply strictMono_nat_of_lt_succ
  intro n
  nlinarith

theorem Rlog {L : ℕ} (hL : 4 ≤ L) :
    Real.log ((4*L*L:ℕ):ℝ) ≤ 3 * Real.log L := by
  have hp : 0 < L := by omega
  have hl : Real.log 4 ≤ Real.log L :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hL)
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  linarith

end TH
end

-- The same two sequences work for all degrees and all error exponents.
noncomputable section
namespace TH.Band
open Finset
open scoped Classical

def valid (N : ℕ) (a : Seq) : Prop :=
  (∀ i ∈ Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Icc 1 N, a i) = 0 ∧
  ∀ h ∈ Icc 1 N, (∑ x ∈ Icc 1 (N+h), (∑ j ∈ range h,
   if x-j ∈ Icc 1 N then a (x-j) else 0)^2) ≤
   256*h*N*(Real.log (2*(N:ℝ)/h))^2

def total (N : ℕ) (a : Seq) : ℝ :=
  ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N-i), a i * a j

theorem valid_of_good {a : Seq} {N : ℕ} (ha : Good a N 256) : valid N a := by
  refine ⟨ha.2.1,ha.2.2,?_⟩
  intro h hh
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hh
  simp only [tile_D]
  apply le_trans _ (ha.1 h h₁ h₂)
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    have := mem_Icc.mp hx
    exact mem_Icc.mpr (by omega)
  · intro x _ _
    exact sq_nonneg _

theorem total_eq (a : Seq) (N : ℕ) : total N a = S a N N := by
  simp only [total,S,min_self,min_eq_right (Nat.sub_le _ _),mul_sum]

def base (m : ℕ) : Seq := sheet (allAddr m) (tents m)

theorem base_ok {m : ℕ} (hm : 6 ≤ m) : Good (base m) (lengthN m) 16 := by
  have L := tents_layout (show 1 ≤ m by omega)
  refine ⟨repeated_energy hm L,fun _ hi => bounded_sheet L (mem_Icc.mp hi).1,?_⟩
  unfold base
  rw [sheet_sum L,roof_end L le_rfl]

theorem len_ge {m : ℕ} (hm : 6 ≤ m) : 4 ≤ lengthN m := by
  have h : 12*m < lengthN m := Nat.lt_two_pow_self.trans_le (N_lower (by omega))
  omega

theorem increasing : StrictMono lengthN := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold lengthN period
  have ha : 32 * n^2 < 32 * (n+1)^2 := by
    rw [show (n+1)^2 = n^2 + 2*n + 1 by ring]
    omega
  exact Nat.mul_lt_mul_of_lt_of_le ha
    (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity)

theorem large_total {m : ℕ} (hm : 6 ≤ m) (L : ℕ) (hl : 4 ≤ L) (he : L = lengthN m) :
    1/(128*42^3) * ((4*L*L:ℕ):ℝ) * (Real.log ((4*L*L:ℕ):ℝ))^3 ≤
    |total (4*L*L) (tile L (U L) (base m)) -
      total (4*L*L) (tile L (V L) (base m))| := by
  have hg : Good (base m) L 16 := by rw [he];exact base_ok hm
  have hp : (m:ℝ)^3 * L / 128 ≤ S (base m) L L := by
    rw [he]
    exact repeated_peak (by omega)
  have h0 : 0 < L := by omega
  have hlog : 0 ≤ Real.log ((4*L*L:ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4*L*L from (show 0 < 4*L*L by positivity)))
  have hu : Real.log ((4*L*L:ℕ):ℝ) ≤ 42*m := by
    have hb : Real.log L ≤ 14*(m:ℝ) := by rw [he];exact (log_bounds hm).2
    linarith only [Rlog hl,hb]
  rw [total_eq,total_eq,abs_sub_comm,tile_S h0 hg.2.2,tile_S h0 hg.2.2,← sub_mul]
  calc
    _ ≤ 1/(128*42^3)*((4*L*L:ℕ):ℝ) * (42*(m:ℝ))^3 := by gcongr
    _ = (4*(L:ℝ)) * ((m:ℝ)^3 * L / 128) := by push_cast;ring
    _ ≤ _ := (mul_le_mul (mirror L) hp (by positivity)
      (le_trans (by positivity) (mirror L))).trans (le_abs_self _)

theorem result :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ a b : ℕ → Seq,
    (∀ n, 3 ≤ t n ∧ valid (t n) (a n) ∧ valid (t n) (b n) ∧
      1/(128*42^3)*(t n:ℝ)*Real.log (t n)^3 ≤
        |total (t n) (a n)-total (t n) (b n)|) ∧
    ∀ s D : ℕ, 1 ≤ D → ∃ M : ℝ, 0 < M ∧ ∀ n, ∀ k < t n,
      |RC (a n) (t n) s k - RC (b n) (t n) s k| ≤ M/(t n:ℝ)^D := by
  let L (n : ℕ) := lengthN (n+6)
  have hl (n : ℕ) : 4 ≤ L n := len_ge (by omega)
  have h₀ (n : ℕ) : 1 ≤ L n := by have := hl n;omega
  have hmono : StrictMono L := fun i j hij => increasing (by omega : i+6 < j+6)
  refine ⟨fun n => 4*L n*L n,Rlength.comp hmono,fun n => tile (L n) (U (L n)) (base (n+6)),
    fun n => tile (L n) (V (L n)) (base (n+6)),?_,?_⟩
  · intro n
    have hg := base_ok (show 6 ≤ n+6 by omega)
    have hw : 1 ≤ 4*L n := by have := h₀ n;omega
    refine ⟨?_, valid_of_good (tile_good (h₀ n) hw hg (fun j _ => (UV_bound _ j).1)),
      valid_of_good (tile_good (h₀ n) hw hg (fun j _ => (UV_bound _ j).2)),
      large_total (by omega) (L n) (hl n) rfl⟩
    nlinarith [hl n]
  · intro s D _
    obtain ⟨M,hM,hb⟩ := Rdecay s D
    refine ⟨M,hM,?_⟩
    intro n k hk
    exact (corr (h₀ n) (base_ok (by omega : 6 ≤ n+6)) s k hk).trans (hb _ (h₀ n))

end TH.Band
end

theorem Conjectures.TriangleLogSaving.Mbr18 : (open scoped Classical in
let ok := fun (B : ℝ) (N : ℕ) (a : ℕ → ℝ) =>
 (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0 ∧
 ∀ h ∈ Finset.Icc 1 N,
 (∑ x ∈ Finset.Icc 1 (N+h), (∑ j ∈ Finset.range h,
   if x-j ∈ Finset.Icc 1 N then a (x-j) else 0)^2) ≤
 B*h*N*(Real.log (2*(N:ℝ)/h))^2
let S := fun (N : ℕ) (a : ℕ → ℝ) =>
 ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N-i), a i * a j
let C := fun (N : ℕ) (a : ℕ → ℝ) (s k : ℕ) =>
 (∑ i ∈ Finset.Icc 1 (N-k), ((2*(i:ℝ)+k)/(2*N))^s * a i * a (i+k))/(N:ℝ)
∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ a b : ℕ → ℕ → ℝ,
 (∀ n, 3 ≤ t n ∧ ok B (t n) (a n) ∧ ok B (t n) (b n) ∧
  c*(t n:ℝ)*(Real.log (t n))^3 ≤ |S (t n) (a n)-S (t n) (b n)|) ∧
 ∀ s D : ℕ, 1 ≤ D → ∃ M : ℝ, 0 < M ∧ ∀ n, ∀ k < t n,
 |C (t n) (a n) s k-C (t n) (b n) s k| ≤ M/(t n:ℝ)^D) := by
  exact ⟨256, 1/(128*42^3), by norm_num, by norm_num, TH.Band.result⟩
