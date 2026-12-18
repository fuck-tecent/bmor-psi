import Conjectures.TriangleLogSaving.SF9.OffDiagonal
import Conjectures.TriangleLogSaving.SF9.Geom

noncomputable section
open Finset
open scoped ComplexConjugate
namespace SquareWindow

def freq (p : ℕ × ℕ) := (p.2:ℝ) / (p.1:ℝ)^2

def wave (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (n : ℕ) :=
  ∑ p ∈ S, c p * ph (freq p * n)

def cross (c : ℕ × ℕ → ℂ) (M : ℕ) (x : (ℕ × ℕ) × ℕ × ℕ) :=
  c x.1 * conj (c x.2) * geo M (freq x.1 - freq x.2)

lemma cross_sum (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (M : ℕ) :
    ((∑ n ∈ range M, ‖wave S c n‖^2 : ℝ):ℂ) = ∑ x ∈ S ×ˢ S, cross c M x := by
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_pow, ← Complex.mul_conj']
  unfold cross geo
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  unfold wave
  rw [map_sum, sum_mul, sum_product]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  dsimp only
  rw [map_mul,sub_mul,ph_sub]
  ring

lemma freq_le {p : ℕ × ℕ} (hp : 1 ≤ p.1) (hb : 2*p.2 ≤ p.1^2) :
    freq p ≤ 1/2 := by
  unfold freq
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact_mod_cast hb

lemma freq_diff {p q : ℕ × ℕ} (hp : 1 ≤ p.1) (hq : 1 ≤ q.1) :
    |freq p - freq q| =
      (disc p.2 q.2 (p.1,q.1) : ℝ) / ((p.1:ℝ)^2 * (q.1:ℝ)^2) := by
  unfold freq disc
  dsimp only
  rw [div_sub_div _ _ (by positivity) (by positivity),abs_div,abs_of_pos
    (by positivity : 0 < (p.1:ℝ)^2 * (q.1:ℝ)^2),real_dist]
  push_cast
  rw [mul_comm ((p.1:ℝ)^2)]

lemma cross_off {D M : ℕ} {p q : ℕ × ℕ} {c : ℕ × ℕ → ℂ} {h : ℝ}
    (hp : p ∈ box D (D^2)) (hq : q ∈ box D (D^2))
    (h₁ : 2*p.2 ≤ p.1^2) (h₂ : 2*q.2 ≤ q.1^2)
    (hc : ‖c p‖ ≤ amp h p) (hc' : ‖c q‖ ≤ amp h q)
    (hne : ¬same (p,q)) :
    ‖cross c M (p,q)‖ ≤ (D:ℝ)^4 * gapWeight (switchIndex (p,q)) := by
  obtain ⟨⟨hp,hp'⟩,_⟩ := box_iff.mp hp
  obtain ⟨⟨hq,hq'⟩,_⟩ := box_iff.mp hq
  have hne' : freq p - freq q ≠ 0 := by
    have hs : 0 < disc p.2 q.2 (p.1,q.1) := Nat.dist_pos_of_ne hne
    rw [← abs_pos,freq_diff hp hq]
    positivity
  have hd : |freq p - freq q| ≤ 1/2 := by
    rw [abs_le]
    have hnp : 0 ≤ freq p := by unfold freq; positivity
    have hnq : 0 ≤ freq q := by unfold freq; positivity
    constructor <;> linarith [freq_le hp h₁, freq_le hq h₂]
  have hb := geo_bound M hne' hd
  rw [freq_diff hp hq,one_div,inv_div] at hb
  unfold cross gapWeight switchIndex
  dsimp only
  rw [norm_mul,norm_mul,Complex.norm_conj]
  have hl : (p.1:ℝ)^2 * (q.1:ℝ)^2 ≤ (D:ℝ)^4 := by
    calc
      _ ≤ (D:ℝ)^2 * (D:ℝ)^2 := by gcongr
      _ = _ := by ring
  have ht := hb.trans (div_le_div_of_nonneg_right hl (by positivity))
  apply (mul_le_mul (mul_le_mul (hc.trans (min_le_right _ _))
    (hc'.trans (min_le_right _ _)) (norm_nonneg _) (by positivity))
    ht (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

lemma cross_diag {M : ℕ} {p q : ℕ × ℕ} {c : ℕ × ℕ → ℂ} {h : ℝ}
    (hc : ‖c p‖ ≤ amp h p) (hc' : ‖c q‖ ≤ amp h q) :
    ‖cross c M (p,q)‖ ≤ (M:ℝ) * (amp h p * amp h q) := by
  unfold cross
  rw [norm_mul,norm_mul,Complex.norm_conj,mul_comm (M:ℝ)]
  exact mul_le_mul (mul_le_mul hc hc' (by positivity) ((norm_nonneg _).trans hc))
    (geo_count _ _) (by positivity) (mul_nonneg ((norm_nonneg _).trans hc)
      ((norm_nonneg _).trans hc'))


lemma wave_raw {D : ℕ} {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ → ℂ} {h : ℝ}
    (hD : 1 ≤ D) (hh : 0 < h) (hS : S ⊆ box D (D^2))
    (hF : ∀ p ∈ S, 2*p.2 ≤ p.1^2) (hc : ∀ p ∈ S, ‖c p‖ ≤ amp h p) (M : ℕ) :
    ∑ n ∈ range M, ‖wave S c n‖^2 ≤
      (M:ℝ)*(32*Real.sqrt h) + (D:ℝ)^4 * (36 * (1 + 8 * Real.log D)^4) := by
  classical
  have h₀ : 0 ≤ ∑ n ∈ range M, ‖wave S c n‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [← abs_of_nonneg h₀, ← Real.norm_eq_abs, ← Complex.norm_real, cross_sum]
  have hs' : S ×ˢ S ⊆ box D (D^2) ×ˢ box D (D^2) := product_subset_product hS hS
  apply (norm_sum_le _ _).trans
  rw [← sum_filter_add_sum_filter_not _ same]
  apply add_le_add
  · have hd := diag_bound hh D (D^2) _ ((filter_subset same (S ×ˢ S)).trans hs')
      (fun _ hi => (mem_filter.mp hi).2)
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg M))
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hx).1
    exact cross_diag (hc _ hp) (hc _ hq)
  · have ho := offdiag_sum hD _ ((filter_subset (fun x => ¬same x) (S ×ˢ S)).trans hs')
    apply le_trans _ (mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ (D:ℝ)^4))
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    obtain ⟨hx,hne⟩ := mem_filter.mp hx
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    exact cross_off (hS hp) (hS hq) (hF _ hp) (hF _ hq) (hc _ hp) (hc _ hq) hne

def smallC : ℝ := 96 + 36 * 801^4

lemma wave_bound {D M : ℕ} {S : Finset (ℕ × ℕ)} {c : ℕ × ℕ → ℂ} {X H : ℝ}
    (hX : 2 ≤ X) (hH : 1 ≤ H) (hHX : H ≤ X)
    (hD : 1 ≤ D) (hDX : (D:ℝ) ≤ Real.sqrt H * X^(4/100:ℝ)) (hM : (M:ℝ) ≤ 3*X)
    (hS : S ⊆ box D (D^2)) (hF : ∀ p ∈ S, 2*p.2 ≤ p.1^2)
    (hc : ∀ p ∈ S, ‖c p‖ ≤ amp H p) :
    ∑ n ∈ range M, ‖wave S c n‖^2 ≤
      smallC * (X * Real.sqrt H + H^2 * X^(22/100:ℝ)) := by
  have hx : 0 < X := by linarith
  apply (wave_raw hD (by linarith : 0 < H) hS hF hc M).trans
  have hu := power_absorb hX hH hHX hD hDX
  unfold smallC
  linarith [mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg H),
    show 0 ≤ X * Real.sqrt H by positivity, show 0 ≤ H^2 * X^(22/100:ℝ) by positivity]

end SquareWindow
end
