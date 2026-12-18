import Mathlib

-- The sequence is a discrete derivative of a sum of disjoint triangular
-- tents. Each period contains two reflected rows of tents at dyadic widths.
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

-- Each interval sum is the change in the height of the roof.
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

-- At most two tents contribute to any interval sum. Bound the support
-- and the sum of squares using each tent separately.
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

-- Telescope the estimates at adjacent widths before introducing logarithms.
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

-- Parameters for the period, widths and heights, and uniform logarithmic bounds.
noncomputable section
namespace TH
open Finset
open scoped Classical

def period (m : ℕ) := 2^(12*m)
def width (m i : ℕ) := 2^(7*m+i)
def tall (m : ℕ) : ℝ := m * 2^(6*m)
def amp (m i : ℕ) : ℝ := tall m / (width m i:ℝ)
def lengthN (m : ℕ) := 2*m*period m

theorem twice_pow (m : ℕ) : 2*m ≤ 2^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    have hm := m.lt_two_pow_self
    omega

theorem P_pos (m : ℕ) : 0 < period m := by unfold period; positivity

theorem P_ge (m : ℕ) : 2*m ≤ period m :=
  (twice_pow m).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem P_N {m : ℕ} (hm : 1 ≤ m) : period m ≤ lengthN m :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem N_upper (m : ℕ) : lengthN m ≤ 2^(13*m) := by
  unfold lengthN period
  rw [show 13*m=m+12*m by omega,pow_add]
  exact Nat.mul_le_mul_right _ (twice_pow m)

theorem P_lower {m : ℕ} (hm : 6 ≤ m) : 64*(m+1)*width m m ≤ period m := by
  have ht' : 64 ≤ 2^m := Nat.pow_le_pow_right (n:=2) (by decide) hm
  have hb : m+1 ≤ 2^m := m.lt_two_pow_self
  unfold width period
  calc
    _ ≤ 2^m*2^m*2^(7*m+m) := Nat.mul_le_mul_right _ (Nat.mul_le_mul ht' hb)
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem width_pos (m i : ℕ) : 0 < width m i := by unfold width; positivity

theorem width_double (m i : ℕ) : width m (i+1) = 2*width m i := by
  rw [width,width,← add_assoc,pow_succ,Nat.mul_comm]

theorem width_bounds {m : ℕ} (hm : 1 ≤ m) (i : ℕ) (hi : i < m) :
    2 ≤ width m i ∧ width m i ≤ width m m := by
  unfold width
  constructor
  · simpa using Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ 7*m+i by omega)
  · exact Nat.pow_le_pow_right (by decide) (by omega)

theorem amp_times (m i : ℕ) : amp m i * (width m i:ℝ) = tall m := by
  rw [amp, div_mul_cancel₀ _ (by exact_mod_cast (width_pos m i).ne')]

theorem amp_bound (m i : ℕ) : 0 ≤ amp m i ∧ amp m i ≤ 1 := by
  have hp : 0 < (width m i:ℝ) := by exact_mod_cast width_pos m i
  unfold amp tall
  refine ⟨by positivity, (div_le_one hp).mpr ?_⟩
  have h : m * 2^(6*m) ≤ width m i := by
    calc
      _ ≤ 2^m * 2^(6*m) := Nat.mul_le_mul_right _ m.lt_two_pow_self.le
      _ ≤ _ := by
        rw [← pow_add,width]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h

theorem tall_sq (m : ℕ) : (tall m)^2 = (m:ℝ)^2 * (period m:ℝ) := by
  rw [tall,mul_pow,← pow_mul,period, Nat.cast_pow, Nat.cast_ofNat]
  rw [show 6*m*2=12*m by omega]

theorem I_bound (m : ℕ) : (I (lengthN m)).card ≤ 13*m := by
  suffices I (lengthN m) ⊆ range (13*m) by simpa using card_le_card this
  intro i hi
  have he := (mem_filter.mp hi).2.1.trans (N_upper m)
  apply mem_range.mpr
  by_contra! ho
  have ht' := Nat.pow_le_pow_right (by decide : 0 < 2) ho
  have : 0 < 2^i := by positivity
  omega

theorem m_pow (n : ℕ) : (2^n)^7 ≤ 2^(4*(2^n)) := by
  rw [← pow_mul]
  have := twice_pow n
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem S_small {m : ℕ} (hm : 1 ≤ m) (hp : m^7 ≤ 2^(4*m)) :
    (m:ℝ)^7 * width m m ≤ lengthN m := by
  have hh : m^7 * width m m ≤ period m := by
    apply (Nat.mul_le_mul_right _ hp).trans
    rw [width,period,← pow_add,show 4*m+(7*m+m)=12*m by omega]
  exact_mod_cast hh.trans (P_N hm)

theorem lo_log2 : 1/2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at this
  linarith

theorem hi_log2 : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem N_log {m : ℕ} (hm : 1 ≤ m) : Real.log (lengthN m) ≤ 13*m := by
  have hp : 0 < lengthN m := (P_pos m).trans_le (P_N hm)
  have he := Real.log_le_log (show 0 < (lengthN m:ℝ) by exact_mod_cast hp)
    (show (lengthN m:ℝ) ≤ 2^(13*m) by exact_mod_cast N_upper m)
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at he
  exact he.trans (mul_le_of_le_one_right (by positivity) hi_log2)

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

-- A support bound and Cauchy-Schwarz control the entire square budget.
noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem sparse_square (s : Finset ℕ) (f g : Seq) (U : ℝ)
    (h : ((s.filter fun x => f x ≠ 0).card : ℝ) ≤ U) :
    (∑ x ∈ s, f x * g x)^2 ≤ U * ∑ x ∈ s, (f x * g x)^2 := by
  let r := s.filter fun x => f x ≠ 0
  have hs : r ⊆ s := filter_subset _ _
  have he : (∑ x ∈ s, f x * g x) = ∑ x ∈ r, f x * g x := by
    refine (sum_subset hs ?_).symm
    intro x hx hxr
    have hf : f x = 0 := by
      by_contra hne
      exact hxr (mem_filter.mpr ⟨hx,hne⟩)
    rw [hf, zero_mul]
  have hc := sum_mul_sq_le_sq_mul_sq r (fun _ => (1:ℝ)) (fun x => f x * g x)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  rw [he]
  refine hc.trans ?_
  exact mul_le_mul h (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)) ((Nat.cast_nonneg _).trans h)

private theorem convolution_fiber {M t : ℕ} (ht : t ≤ M) (f : Seq) :
    (∑ x ∈ Ico 1 t, (f x * f (t-x))^2) =
      ∑ p ∈ (Icc 1 M ×ˢ Icc 1 M) with p.1 + p.2 = t, (f p.1 * f p.2)^2 := by
  refine sum_bij (fun x _ => (x,t-x)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_Ico, mem_filter, mem_product, mem_Icc] at *
    omega
  · intro x _ y _ h
    exact congrArg Prod.fst h
  · rintro ⟨x,y⟩ hxy
    simp only [mem_filter, mem_product, mem_Icc] at hxy
    exact ⟨x, mem_Ico.mpr (by omega), Prod.ext rfl (by dsimp; omega)⟩
  · intro x _
    rfl

private theorem convolution_mass (M : ℕ) (f : Seq) :
    (∑ t ∈ Icc 1 M, ∑ x ∈ Ico 1 t, (f x * f (t-x))^2) ≤
      (∑ x ∈ Icc 1 M, (f x)^2)^2 := by
  let s := Icc 1 M
  let w := fun p : ℕ × ℕ => (f p.1 * f p.2)^2
  let g := fun p : ℕ × ℕ => p.1 + p.2
  calc
    _ = ∑ t ∈ s, ∑ p ∈ s ×ˢ s with g p = t, w p :=
      sum_congr rfl fun t ht => convolution_fiber (mem_Icc.mp ht).2 f
    _ = ∑ p ∈ s ×ˢ s with g p ∈ s, w p := sum_fiberwise_eq_sum_filter _ _ g w
    _ ≤ ∑ p ∈ s ×ˢ s, w p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ = _ := by
      rw [sum_product, sq, sum_mul_sum]
      simp only [s, w, mul_pow]

private theorem single_budget {N h : ℕ} {a : Seq} {L U : ℝ}
    (hN : 0 < N) (hh : 1 ≤ h) (hu : 0 ≤ U)
    (hE : (∑ x ∈ Icc 1 (2*N), (D a N h x)^2) ≤ L*h*N)
    (hS : (((Icc 1 (2*N)).filter fun x => D a N h x ≠ 0).card : ℝ) ≤ U) :
    (∑ t ∈ Icc 1 (2*N), (A a N h t)^2) ≤ U*L^2 := by
  let f := D a N h
  let s := Icc 1 (2*N)
  have hsq : (∑ x ∈ s, (f x)^2)^2 ≤ (L*h*N)^2 :=
    pow_le_pow_left₀ (sum_nonneg (fun _ _ => sq_nonneg _)) hE _
  have hh' : 0 < h := hh
  unfold A
  simp only [div_pow]
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ t ∈ s, U * ∑ x ∈ Ico 1 t, (f x * f (t-x))^2 := by
      apply sum_le_sum
      intro t ht
      apply sparse_square (Ico 1 t) f (fun x => f (t-x))
      refine le_trans ?_ hS
      apply Nat.cast_le.mpr
      apply card_le_card
      intro x hx
      obtain ⟨hx,hne⟩ := mem_filter.mp hx
      have ht' := (mem_Icc.mp ht).2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ico.mp hx).1,
        (mem_Ico.mp hx).2.le.trans ht'⟩, hne⟩
    _ ≤ U * (L*h*N)^2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((convolution_mass (2*N) f).trans hsq) hu
    _ = _ := by ring

theorem budget {N : ℕ} {a : Seq} {L U : ℝ} (hN : 0 < N) (_hl : 0 ≤ L) (hu : 0 ≤ U)
    (hE : ∀ h : ℕ, 1 ≤ h → h ≤ N → (∑ x ∈ Icc 1 (2*N), (D a N h x)^2) ≤ L*h*N)
    (hS : ∀ h : ℕ, 1 ≤ h → h ≤ N →
      (((Icc 1 (2*N)).filter fun x => D a N h x ≠ 0).card : ℝ) ≤ U) :
    (∑ t ∈ Icc 1 (2*N), ∑ i ∈ I N, (A a N (2^i) t)^2) ≤ (I N).card * (U*L^2) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ I N, U*L^2 := by
      apply sum_le_sum
      intro i hi
      have hi' := (mem_filter.mp hi).2.1
      have hh : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
      have hh' : 2^i ≤ N := by omega
      exact single_budget hN hh hu (hE _ hh hh') (hS _ hh hh')
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end TH
end

-- At each multiple of the period, the only interacting tents are reflected
-- partners with the same width. All their contributions have the same sign.
noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem slot_bounds {m P U i : ℕ} (hP : 64*(m+1)*U ≤ P) (hi : i < m) :
    8*U ≤ 8*(i+1)*U ∧ 8*(8*(i+1)*U) ≤ P := by
  constructor
  · exact Nat.mul_le_mul_right U (by omega)
  · rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right U (show 64*(i+1) ≤ 64*(m+1) by omega)).trans hP

private theorem slot_unique {U i j : ℕ} (hU : 0 < U)
    (h₁ : 8*(i+1)*U ≤ 8*(j+1)*U + 4*U) (h₂ : 8*(j+1)*U ≤ 8*(i+1)*U + 4*U) :
    i = j := by
  have gap (u v : ℕ) (huv : u < v) : 8*(u+1)*U + 8*U ≤ 8*(v+1)*U := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rcases lt_trichotomy i j with h|h|h
  · have := gap i j h
    omega
  · exact h
  · have := gap j i h
    omega

private theorem same_period {P r s x : ℕ} (h₁ : r*P < x) (h₂ : x ≤ (r+1)*P)
    (h₃ : s*P < x) (h₄ : x ≤ (s+1)*P) : r = s := by
  rcases lt_trichotomy r s with h|h|h
  · have := Nat.mul_le_mul_right P (show r+1 ≤ s from h)
    omega
  · exact h
  · have := Nat.mul_le_mul_right P (show s+1 ≤ r from h)
    omega

variable {m P U : ℕ} {w : ℕ → ℕ} {a : Seq}

private theorem slot_box (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) {r i : ℕ} {b : Bool} (hi : i < m) :
    let p := blocks P U w a (r,i,b)
    r*P + p.w ≤ p.c ∧ p.c + p.w < (r+1)*P := by
  have hs := slot_bounds hP hi
  have hd := hw i hi
  cases b <;> simp [blocks,Nat.add_mul] <;> omega

private theorem live_period (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) {r i x : ℕ} {b : Bool} (hi : i < m)
    (hx : live (blocks P U w a (r,i,b)) x) : r*P < x ∧ x < (r+1)*P := by
  have hb := slot_box (a := a) (r := r) (b := b) hP hw hi
  dsimp only at hb
  unfold live at hx
  omega

theorem peak_layout (hU : 0 < U) (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) (ha : ∀ i < m, 0 ≤ a i ∧ a i ≤ 1) :
    Layout (2*m*P) (keys m) (blocks P U w a) := by
  constructor
  · rintro ⟨r,i,b⟩ hb
    simp [keys] at hb
    have h := slot_box (a := a) (r := r) (b := b) hP hw hb.2
    dsimp only at h
    have := Nat.mul_le_mul_right P (show r+1 ≤ 2*m from hb.1)
    omega
  · rintro ⟨r,i,b⟩ hb
    simp [keys] at hb
    exact ha i hb.2
  · rintro ⟨r,i,b⟩ hb ⟨s,j,c⟩ hc x hx hy
    simp [keys] at hb hc
    obtain ⟨h₁,h₂⟩ := live_period hP hw hb.2 hx
    obtain ⟨h₃,h₄⟩ := live_period hP hw hc.2 hy
    have he := same_period h₁ h₂.le h₃ h₄.le
    subst s
    have hi := slot_bounds hP hb.2
    have hj := slot_bounds hP hc.2
    have wi := hw i hb.2
    have wj := hw j hc.2
    cases b <;> cases c <;> simp [blocks,live,Nat.add_mul] at hx hy ⊢
    · exact slot_unique hU (by omega) (by omega)
    · omega
    · omega
    · exact slot_unique hU (by omega) (by omega)

private theorem meet_at_peak (hU : 0 < U) (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) {b c : Key} (hb : b ∈ keys m) (hc : c ∈ keys m)
    {x y k : ℕ} (hxy : x + y = k*P) (hx : live (blocks P U w a b) x)
    (hy : live (blocks P U w a c) y) : x ≤ (blocks P U w a b).c := by
  rcases b with ⟨r,i,b⟩
  rcases c with ⟨s,j,c⟩
  simp [keys] at hb hc
  obtain ⟨h₁,h₂⟩ := live_period hP hw hb.2 hx
  obtain ⟨h₃,h₄⟩ := live_period hP hw hc.2 hy
  have he : k = r+s+1 := by
    rcases lt_trichotomy k (r+s+1) with h|h|h
    · have hle := Nat.mul_le_mul_right P (show k ≤ r+s by omega)
      rw [Nat.add_mul] at hle
      omega
    · exact h
    · have hle := Nat.mul_le_mul_right P (show r+1+(s+1) ≤ k by omega)
      rw [Nat.add_mul] at hle
      omega
  subst k
  simp only [Nat.add_mul,one_mul] at hxy
  have hi := slot_bounds hP hb.2
  have hj := slot_bounds hP hc.2
  have wi := hw i hb.2
  have wj := hw j hc.2
  cases b <;> cases c <;> simp [blocks,live,Nat.add_mul] at hx hy ⊢
  · omega
  · have h : i = j := slot_unique hU (by omega) (by omega)
    subst j
    omega
  · have h : i = j := slot_unique hU (by omega) (by omega)
    subst j
    omega
  · omega

private theorem peak_term_nonneg (hU : 0 < U) (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) (ha : ∀ i < m, 0 ≤ a i ∧ a i ≤ 1)
    {b c : Key} (hb : b ∈ keys m) (hc : c ∈ keys m)
    {k x : ℕ} (hx : x ∈ Icc 1 (k*P)) :
    0 ≤ slope (blocks P U w a b) x * ht (blocks P U w a c) (k*P-x) := by
  by_cases hs : slope (blocks P U w a b) x = 0
  · simp [hs]
  by_cases ht' : ht (blocks P U w a c) (k*P-x) = 0
  · simp [ht']
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
  have he := meet_at_peak hU hP hw hb hc (Nat.add_sub_of_le hx2) (live_slope hs) (live_ht ht')
  rw [slope_up hx1 (live_slope hs).1 he, ht]
  have L := peak_layout hU hP hw ha
  exact mul_nonneg (L.amp _ hb).1 (mul_nonneg (L.amp _ hc).1 (Nat.cast_nonneg _))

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

private theorem mirror_center (hP : 64*(m+1)*U ≤ P)
    {k r i : ℕ} (hr : r < k) (hi : i < m) :
    (blocks P U w a (r,i,false)).c + (blocks P U w a (k-r-1,i,true)).c =
      k*P + w i := by
  have he : r*P + (k-r-1+1)*P = k*P := by
    rw [← Nat.add_mul,show r+(k-r-1+1) = k by omega]
  have hl : P ≤ (k-r-1+1)*P := by rw [Nat.add_mul,one_mul]; omega
  have hs := slot_bounds hP hi
  change r*P + 8*(i+1)*U + ((k-r-1+1)*P - 8*(i+1)*U + w i) = _
  omega

theorem peak_lower {Z : ℝ} (hU : 0 < U) (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) (ha : ∀ i < m, 0 ≤ a i ∧ a i ≤ 1)
    (hz : ∀ i < m, a i * (w i : ℝ) = Z) (k : ℕ) (hk : k ≤ 2*m) :
    (k:ℝ)*m*Z^2 / 8 ≤ S (sheet (keys m) (blocks P U w a)) (2*m*P) (k*P) := by
  let f (b : Key) (x : ℕ) := slope (blocks P U w a b) x *
    roof (keys m) (blocks P U w a) (k*P-x)
  let first : Finset Key := range k ×ˢ (range m ×ˢ {false})
  have hsub : first ⊆ keys m := by
    rintro ⟨r,i,b⟩ hb
    simp [first] at hb
    simp [keys, hb.1.trans_le hk,hb.2.1]
  have L := peak_layout hU hP hw ha
  have hf (b : Key) (hb : b ∈ keys m) (x : ℕ) (hx : x ∈ Icc 1 (k*P)) :
      0 ≤ f b x := by
    simp only [f,roof,mul_sum]
    exact sum_nonneg fun c hc => peak_term_nonneg hU hP hw ha hb hc hx
  have he : S (sheet (keys m) (blocks P U w a)) (2*m*P) (k*P) =
      ∑ b ∈ keys m, ∑ x ∈ Icc 1 (k*P), f b x := by
    rw [S]
    simp_rw [prefix_sheet L]
    rw [min_eq_right (Nat.mul_le_mul_right P hk)]
    simp only [sheet,sum_mul]
    exact sum_comm
  rw [he]
  calc
    _ = ∑ _b ∈ first, Z^2 / 8 := by
      rw [sum_const,nsmul_eq_mul]
      simp only [first,card_product,card_range,card_singleton,mul_one,Nat.cast_mul]
      ring
    _ ≤ ∑ b ∈ first, ∑ x ∈ Icc 1 (k*P), f b x := by
      apply sum_le_sum
      rintro ⟨r,i,b⟩ hb
      have hb' := hsub hb
      simp [first] at hb
      obtain ⟨hr,hi,rfl⟩ := hb
      have hc : (k-r-1,i,true) ∈ keys m := by simp [keys,hi]; omega
      have hs := slot_box (a := a) (r := r) (b := false) hP hw hi
      dsimp only at hs
      have hr' := Nat.mul_le_mul_right P (show r+1 ≤ k from hr)
      rw [← hz i hi]
      refine rising_sum (p := blocks P U w a (r,i,false))
        (q := blocks P U w a (k-r-1,i,true)) (hw i hi).1 (L.box _ hb').1 (by omega)
        (mirror_center hP hr hi) rfl rfl (hf _ hb') ?_
      intro x hx
      simp only [f,roof,mul_sum]
      exact single_le_sum (fun c hc' => peak_term_nonneg hU hP hw ha hb' hc' hx) hc
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => sum_nonneg (hf b hb)

end TH
end

-- Verify the two bounds uniformly and quantify the peaks.
noncomputable section
namespace TH
open Finset
open scoped Classical

def row (m : ℕ) := sheet (keys m) (blocks (period m) (width m m) (width m) (amp m))

theorem row_layout {m : ℕ} (hm : 6 ≤ m) :
    Layout (lengthN m) (keys m) (blocks (period m) (width m m) (width m) (amp m)) :=
  peak_layout (width_pos m m) (P_lower hm) (width_bounds (by omega)) (fun i _ => amp_bound m i)

theorem row_energy {m : ℕ} (hm : 6 ≤ m) {h : ℕ} (hh : 1 ≤ h) :
    (∑ x ∈ Icc 1 (2*lengthN m), (D (row m) (lengthN m) h x)^2) ≤
      96 * (m:ℝ)^2 * min (h:ℝ) (width m m:ℝ) * lengthN m := by
  apply (keys_energy (row_layout hm) (width_pos m) (width_double m) (amp_times m) hh).trans_eq
  rw [tall_sq,lengthN,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem row_good {m : ℕ} (hm : 6 ≤ m) : Good (row m) (lengthN m) 2000000 := by
  refine ⟨?_, fun _ hi => bounded_sheet (row_layout hm) (mem_Icc.mp hi).1, ?_⟩
  · intro h hh hn
    apply (row_energy hm hh).trans
    have ht' := absorb (P_N (show 1 ≤ m by omega)) hh hn
    calc
      _ = 96 * ((m:ℝ)^2 * min (h:ℝ) (width m m:ℝ)) * lengthN m := by ring
      _ ≤ 96 * (4*h*Real.log (2*(lengthN m:ℝ)/h)^2) * lengthN m := by gcongr
      _ = 384*h*(lengthN m:ℝ)*Real.log (2*(lengthN m:ℝ)/h)^2 := by ring
      _ ≤ _ := by gcongr; norm_num
  · exact (sheet_sum (row_layout hm) _).trans (roof_end (row_layout hm) le_rfl)

theorem row_budget {m : ℕ} (hm : 6 ≤ m) (hp : m^7 ≤ 2^(4*m)) :
    (∑ t ∈ Icc 1 (2*lengthN m), ∑ i ∈ I (lengthN m),
      (A (row m) (lengthN m) (2^i) t)^2) ≤ 2000000 * (lengthN m:ℝ) := by
  have h0 : 1 ≤ m := by omega
  have hn := (P_pos m).trans_le (P_N h0)
  apply (budget (a:=row m) (L:=96*(m:ℝ)^2) (U:=16*(m:ℝ)^2*width m m)
    hn (by positivity) (by positivity) ?_ ?_).trans
  · have hc : ((I (lengthN m)).card:ℝ) ≤ 13*m := by exact_mod_cast I_bound m
    calc
      _ ≤ 13*(m:ℝ) * (16*(m:ℝ)^2*width m m * (96*(m:ℝ)^2)^2) := by gcongr
      _ = 1916928 * ((m:ℝ)^7 * width m m) := by ring
      _ ≤ _ := mul_le_mul (by norm_num) (S_small h0 hp) (by positivity) (by norm_num)
  · intro h hh _
    exact (row_energy hm hh).trans (by gcongr; exact min_le_left _ _)
  · intro h _ _
    exact keys_support (row_layout hm) (fun i hi => (width_bounds h0 i hi).2) h

theorem row_large {m k : ℕ} (hm : 6 ≤ m) (hk : m ≤ k) (hk' : k ≤ 2*m) :
    1/65536 * lengthN m * Real.log (lengthN m)^3 ≤
      |S (row m) (lengthN m) (k*period m)| := by
  apply le_trans _ (le_abs_self _)
  apply le_trans _ (peak_lower (width_pos m m) (P_lower hm) (width_bounds (by omega))
    (fun i _ => amp_bound m i) (fun i _ => amp_times m i) k hk')
  have h0 : 1 ≤ m := by omega
  have hN : 1 ≤ lengthN m := (P_pos m).trans_le (P_N h0)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ lengthN m by exact_mod_cast hN)
  have hm' : (m:ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ 1/65536 * (lengthN m:ℝ) * (13*(m:ℝ))^3 := by
      gcongr
      exact N_log h0
    _ ≤ (m:ℝ)*m*(tall m)^2/8 := by
      rw [tall_sq,lengthN,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
      have hn : 0 ≤ (m:ℝ)^4 * period m := by positivity
      linarith
    _ ≤ _ := by gcongr

end TH
end

-- The number of widely separated peaks grows without bound.
noncomputable section
namespace TH
open Finset
open scoped Classical

def peaks (m : ℕ) := (Icc m (2*m)).image fun k => k*period m

theorem peak_count (m : ℕ) : (peaks m).card = m+1 := by
  have hi : Function.Injective (fun k : ℕ => k * period m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_right (P_pos m) h
  rw [peaks,card_image_of_injective _ hi,Nat.card_Icc]
  omega

theorem peak_all {m : ℕ} (hm : 6 ≤ m) (t : ℕ) (ht : t ∈ peaks m) :
    lengthN m ≤ 2*t ∧ 2*t ≤ 3*lengthN m ∧
    1/65536 * lengthN m * Real.log (lengthN m)^3 ≤ |S (row m) (lengthN m) t| := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
  refine ⟨?_,?_, row_large hm h₁ h₂⟩
  · rw [lengthN,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hu := Nat.mul_le_mul_right (period m) h₂
    unfold lengthN
    omega

theorem peak_dist {m t y : ℕ} (ht : t ∈ peaks m) (hy : y ∈ peaks m) (hne : t ≠ y) :
    lengthN m ≤ (Nat.dist t y)^2 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have hl : 1 ≤ Nat.dist i j := Nat.dist_pos_of_ne (fun h => hne (by rw [h]))
  rw [Nat.dist_mul_right]
  calc
    _ ≤ period m * period m := Nat.mul_le_mul_right _ (P_ge m)
    _ = (period m)^2 := (sq _).symm
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hl) 2

theorem impossible : ¬ (∀ B u : ℝ, 0 < B → 0 < u → ∃ K : ℕ, ∀ (N : ℕ) (a : Seq), 16 ≤ N →
    Good a N B →
    (∑ t ∈ Icc 1 (2*N), ∑ i ∈ I N, (A a N (2^i) t)^2) ≤ B*N →
    ∀ T : Finset ℕ, (∀ t ∈ T, N ≤ 2*t ∧ 2*t ≤ 3*N ∧ u*N*Real.log N^3 ≤ |S a N t|) →
    (∀ t ∈ T, ∀ y ∈ T, t ≠ y → N ≤ (Nat.dist t y)^2) → T.card ≤ K) := by
  intro h
  obtain ⟨K,hK⟩ := h 2000000 (1/65536) (by norm_num) (by norm_num)
  let m := 2^(K+16)
  have hm : K+16 < m := Nat.lt_two_pow_self
  have hm' : 6 ≤ m := by omega
  have hn : 16 ≤ lengthN m :=
    le_trans (by omega : 16 ≤ 2*m) ((P_ge m).trans (P_N (by omega)))
  have he := hK (lengthN m) (row m) hn (row_good hm') (row_budget hm' (m_pow (K+16)))
    (peaks m) (peak_all hm') (fun _ ht _ hy hne => peak_dist ht hy hne)
  rw [peak_count] at he
  omega

end TH
end

theorem Conjectures.Cuts.Refute9a7fb65f663b1dde9297a837 : ¬ (open scoped Classical in
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let Good := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  Energy a N B ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0
let A := fun (a : ℕ → ℝ) (N h t : ℕ) =>
  (∑ x ∈ Finset.Ico 1 t, D a N h x * D a N h (t-x)) / ((h:ℝ)*N)
let I := fun N : ℕ => (Finset.range N).filter fun i =>
  4*2^i ≤ N ∧ Real.log N ≤ (2:ℝ)^i ∧ (2:ℝ)^i*Real.log N^2 ≤ N
∀ B u : ℝ, 0 < B → 0 < u → ∃ K : ℕ, ∀ (N : ℕ) (a : ℕ → ℝ), 16 ≤ N →
Good a N B →
(∑ t ∈ Finset.Icc 1 (2*N), ∑ i ∈ I N, (A a N (2^i) t)^2) ≤ B*N →
∀ T : Finset ℕ, (∀ t ∈ T, N ≤ 2*t ∧ 2*t ≤ 3*N ∧ u*N*Real.log N^3 ≤ |S a N t|) →
(∀ t ∈ T, ∀ y ∈ T, t ≠ y → N ≤ (Nat.dist t y)^2) → T.card ≤ K) := by
  exact TH.impossible
