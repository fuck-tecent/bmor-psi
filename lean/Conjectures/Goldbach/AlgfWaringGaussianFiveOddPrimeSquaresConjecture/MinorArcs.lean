import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.LinearSums
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.Foundations
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianBombieriVinogradov
import Conjectures.Goldbach.AlgfWaringGaussianFiveOddPrimeSquaresConjecture.FiniteFourier

section

noncomputable section
namespace GaussianFive.Minor
open Finset GaussianInt
open scoped Classical

abbrev GPair := GaussianInt × GaussianInt
abbrev GTriple := GPair × GaussianInt

def pairs (H : ℕ) : Finset GPair := box H ×ˢ box H
def delta (p : GPair) : GaussianInt := p.1 ^ 2 - p.2 ^ 2
def freq (t : GTriple) : GaussianInt := 2 * delta t.1 * t.2

def tripleBox (M H : ℕ) : Finset GTriple := pairs H ×ˢ box (2 * M)

def tripleHit (M H : ℕ) (α : ℂ) (T : ℝ) : Finset GTriple :=
  (tripleBox M H).filter (fun t => Hit α (T / M) (freq t))

lemma sum_short (M H : ℕ) (α : ℂ) (T : ℝ) :
    ∑ p ∈ pairs H, ((shortShifts M α (delta p) T).card : ℝ) =
      (tripleHit M H α T).card := by
  have hn : ∑ p ∈ pairs H, (shortShifts M α (delta p) T).card =
      (tripleHit M H α T).card := by
    rw [tripleHit, tripleBox, card_filter, sum_product]
    apply sum_congr rfl
    intro p _
    rw [shortShifts, card_filter]
    rfl
  exact_mod_cast hn

def decomposition (t : GTriple) : Fin 3 → GaussianInt :=
  ![2 * t.2, t.1.1 - t.1.2, t.1.1 + t.1.2]

lemma product_decomp (t : GTriple) : ∏ i, decomposition t i = freq t := by
  simp [Fin.prod_univ_succ, decomposition, freq, delta]
  ring

lemma decomposition_inj : Function.Injective decomposition := by
  rintro ⟨⟨x,y⟩,h⟩ ⟨⟨u,v⟩,k⟩ he
  have h0 : 2 * h = 2 * k := congrFun he 0
  have h1 : x - y = u - v := congrFun he 1
  have h2 : x + y = u + v := congrFun he 2
  have hn : (2 : GaussianInt) ≠ 0 := by norm_num
  refine Prod.ext (Prod.ext ?_ ?_) (mul_left_cancel₀ hn h0)
  · exact mul_left_cancel₀ hn (by change 2*x=2*u; linear_combination h1+h2)
  · exact mul_left_cancel₀ hn (by change 2*y=2*v; linear_combination h2-h1)

lemma fiber_card {s : Finset GTriple} {r : GaussianInt} (hr : r ≠ 0)
    (hs : ∀ t ∈ s, freq t = r) : s.card ≤ tau 3 r := by
  have _ := factor_finite 3 hr
  let f : ↥s → {u : Fin 3 → GaussianInt // ∏ i, u i = r} :=
    fun t => ⟨decomposition t.val, (product_decomp _).trans (hs _ t.property)⟩
  have hf : Function.Injective f := by
    intro t u he
    exact Subtype.ext (decomposition_inj (congrArg Subtype.val he))
  have hu := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_eq_fintype_card, tau] using hu

lemma freq_bound {M H : ℕ} {t : GTriple} (ht : t ∈ tripleBox M H) :
    ‖((freq t : GaussianInt) : ℂ)‖ ≤ 64 * (M : ℝ) * (H : ℝ)^2 := by
  obtain ⟨hp,hh⟩ := mem_product.mp ht
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have h1 := pow_le_pow_left₀ (by positivity) (norm_box hx) 2
  have h2 := pow_le_pow_left₀ (by positivity) (norm_box hy) 2
  have h3 := norm_box hh
  push_cast at h3
  have hd : ‖(delta t.1 : ℂ)‖ ≤ 8 * (H : ℝ)^2 := by
    rw [delta, toComplex_sub, map_pow, map_pow]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    linarith
  rw [freq, toComplex_mul, toComplex_mul, norm_mul, norm_mul, map_ofNat, Complex.norm_ofNat]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)) h3
    (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

lemma pairs_card {H : ℕ} (hH : 1 ≤ (H : ℝ)) :
    ((pairs H).card : ℝ) ≤ 81 * (H : ℝ)^4 := by
  rw [pairs, card_product, Nat.cast_mul, ← sq]
  exact (pow_le_pow_left₀ (by positivity) (card_box_le hH) 2).trans (le_of_eq (by ring))

lemma double_box_card {M : ℕ} (hM : 1 ≤ (M : ℝ)) :
    ((box (2*M)).card : ℝ) ≤ 36 * (M : ℝ)^2 := by
  have hu := card_box_le (X := 2 * M) (by push_cast; linarith)
  push_cast at hu
  linarith

def diag (H : ℕ) : Finset GPair :=
  (box H).image (fun z => (z,z)) ∪ (box H).image (fun z => (z,-z))

lemma diag_card {H : ℕ} (hH : 1 ≤ (H : ℝ)) :
    ((diag H).card : ℝ) ≤ 18 * (H : ℝ)^2 := by
  have h : (diag H).card ≤ (box H).card + (box H).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hh : ((diag H).card : ℝ) ≤ ((box H).card : ℝ) + (box H).card := by exact_mod_cast h
  linarith [card_box_le hH]

lemma freq_zero {M H : ℕ} {t : GTriple} (ht : t ∈ tripleBox M H) (he : freq t = 0) :
    t ∈ (pairs H ×ˢ {0}) ∪ (diag H ×ˢ box (2*M)) := by
  obtain ⟨hp,hh⟩ := mem_product.mp ht
  obtain ⟨hx,_⟩ := mem_product.mp hp
  have hn : (2 : GaussianInt) ≠ 0 := by norm_num
  rw [freq, mul_eq_zero, mul_eq_zero, or_iff_right hn, delta, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg] at he
  rcases he with (hx'|hx')|hz
  · exact mem_union_right _ (mem_product.mpr
      ⟨mem_union_left _ (mem_image.mpr ⟨_, hx, Prod.ext rfl hx'⟩), hh⟩)
  · exact mem_union_right _ (mem_product.mpr
      ⟨mem_union_right _ (mem_image.mpr ⟨_, hx, Prod.ext rfl (by rw [hx', neg_neg])⟩), hh⟩)
  · exact mem_union_left _ (mem_product.mpr ⟨hp, mem_singleton.mpr hz⟩)

lemma zero_card {M H : ℕ} (hM : 1 ≤ (M : ℝ)) (hH : 1 ≤ (H : ℝ))
    {s : Finset GTriple} (hs : s ⊆ tripleBox M H) :
    ((s.filter (fun t => freq t = 0)).card : ℝ) ≤
      81 * (H : ℝ)^4 + 648 * (M : ℝ)^2 * (H : ℝ)^2 := by
  have hu : s.filter (fun t => freq t = 0) ⊆ (pairs H ×ˢ {0}) ∪ (diag H ×ˢ box (2*M)) :=
    fun _ ht => freq_zero (hs (mem_filter.mp ht).1) (mem_filter.mp ht).2
  have hn := (card_le_card hu).trans (card_union_le _ _)
  rw [card_product, card_product, card_singleton, mul_one] at hn
  refine (Nat.cast_le (α := ℝ) |>.mpr hn).trans ?_
  rw [Nat.cast_add, Nat.cast_mul]
  exact add_le_add (pairs_card hH)
    ((mul_le_mul (diag_card hH) (double_box_card hM) (by positivity) (by positivity)).trans
      (le_of_eq (by ring)))

lemma cauchy_card {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

lemma triple_le_tau {s : Finset GTriple} (hs : ∀ t ∈ s, freq t ≠ 0) :
    (s.card : ℝ) ≤ ∑ r ∈ s.image freq, (tau 3 r : ℝ) := by
  have hm : ∀ t ∈ s, freq t ∈ s.image freq := fun _ ht => mem_image_of_mem _ ht
  have ht := sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ))
  rw [sum_const, nsmul_eq_mul, mul_one] at ht
  rw [← ht]
  apply sum_le_sum
  intro r hr
  have hn : r ≠ 0 := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hr
    exact hs t ht
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (fiber_card hn (fun _ hu => (mem_filter.mp hu).2))

def gain (R ε q : ℝ) : ℝ := (1 + 64 * R / q) * (1 + 16 * ε * q)

lemma packed_triples {α : ℂ} {a q : GaussianInt} (h : Approx α a q)
    {R ε B : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hτ : ∀ u : Finset GaussianInt, (∀ r ∈ u, r ≠ 0 ∧ ‖(r : ℂ)‖ ≤ R) →
      ∑ r ∈ u, (tau 3 r : ℝ)^2 ≤ B^2)
    (s : Finset GTriple)
    (hs : ∀ t ∈ s, freq t ≠ 0 ∧ ‖(freq t : ℂ)‖ ≤ R ∧ Hit α ε (freq t)) :
    (s.card : ℝ) ≤ gain R ε ‖(q : ℂ)‖ * B := by
  have hu : ∀ r ∈ s.image freq, r ≠ 0 ∧ ‖(r : ℂ)‖ ≤ R ∧ Hit α ε r := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    exact hs t ht
  have ht := hτ (s.image freq) (fun r hr => ⟨(hu r hr).1, (hu r hr).2.1⟩)
  have hc := pack h hR hε (s.image freq) (fun r hr => (hu r hr).2.1) (fun r hr => (hu r hr).2.2)
  have hsq := cauchy_card (s.image freq) (fun r => (tau 3 r : ℝ))
  refine (triple_le_tau (s := s) (fun t ht => (hs t ht).1)).trans ?_
  unfold gain
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow]
  exact hsq.trans (mul_le_mul hc ht (by positivity) (by positivity))

end GaussianFive.Minor

end
end

section

noncomputable section

namespace GaussianFive.Minor
open GaussianInt Finset

def ints (z : ℂ) : GaussianInt := ⟨⌊z.re⌋, ⌊z.im⌋⟩
def fr (z : ℂ) : ℂ := z - (ints z : ℂ)

lemma fr_re (z : ℂ) : (fr z).re = Int.fract z.re := by
  simp only [fr, ints, Complex.sub_re, re_toComplex, Int.fract]

lemma fr_im (z : ℂ) : (fr z).im = Int.fract z.im := by
  simp only [fr, ints, Complex.sub_im, im_toComplex, Int.fract]

lemma fr_mem {N : ℕ} (hN : 0 < N) (z : ℂ) :
    cell 0 N (fr z) ∈ range N ×ˢ range N := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hf : ∀ x : ℝ, ⌊Int.fract x * (N : ℝ)⌋₊ < N := by
    intro x
    rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hN'.le)]
    exact mul_lt_of_lt_one_left hN' (Int.fract_lt_one _)
  simp only [cell, fr_re, fr_im, add_zero, mem_product, mem_range]
  exact ⟨hf _, hf _⟩

lemma fr_near {N : ℕ} {z w : ℂ} (he : cell 0 N (fr z) = cell 0 N (fr w)) :
    ‖fr z - fr w‖ * N ≤ 2 := by
  have hN : 0 ≤ (N : ℝ) := by positivity
  have hf : ∀ x y : ℝ, ⌊Int.fract x * (N : ℝ)⌋₊ = ⌊Int.fract y * (N : ℝ)⌋₊ →
      |Int.fract x - Int.fract y| * N ≤ 1 := by
    intro x y h
    have hh := floor_cell (mul_nonneg (Int.fract_nonneg x) hN)
      (mul_nonneg (Int.fract_nonneg y) hN) h
    rwa [← sub_mul, abs_mul, abs_of_nonneg hN] at hh
  simp only [cell, fr_re, fr_im, add_zero, Prod.mk.injEq] at he
  refine (mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im _) hN).trans ?_
  rw [add_mul, Complex.sub_re, Complex.sub_im, fr_re, fr_re, fr_im, fr_im]
  linarith [hf _ _ he.1, hf _ _ he.2]

def node (u : ℕ × ℕ) : GaussianInt := ⟨u.1, u.2⟩

lemma node_inj : Function.Injective node := by
  rintro ⟨x, y⟩ ⟨a, b⟩ h
  have hr : (x : ℤ) = a := congrArg Zsqrtd.re h
  have hi : (y : ℤ) = b := congrArg Zsqrtd.im h
  exact Prod.ext (by exact_mod_cast hr) (by exact_mod_cast hi)

lemma node_diam {N : ℕ} {u v : ℕ × ℕ}
    (hu : u ∈ range (N + 1) ×ˢ range (N + 1))
    (hv : v ∈ range (N + 1) ×ˢ range (N + 1)) :
    ‖((node u - node v : GaussianInt) : ℂ)‖ ≤ 2 * (N : ℝ) := by
  simp only [mem_product, mem_range, Nat.lt_succ_iff] at hu hv
  have hr : (u.1 : ℝ) ≤ N := by exact_mod_cast hu.1
  have hi : (u.2 : ℝ) ≤ N := by exact_mod_cast hu.2
  have hr' : (v.1 : ℝ) ≤ N := by exact_mod_cast hv.1
  have hi' : (v.2 : ℝ) ≤ N := by exact_mod_cast hv.2
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [node, toComplex_sub, Complex.sub_re, Complex.sub_im, re_toComplex,
    im_toComplex, Int.cast_natCast]
  rw [two_mul]
  apply add_le_add <;> rw [abs_le] <;> constructor <;>
    linarith [Nat.cast_nonneg (α := ℝ) u.1, Nat.cast_nonneg (α := ℝ) u.2,
      Nat.cast_nonneg (α := ℝ) v.1, Nat.cast_nonneg (α := ℝ) v.2]

lemma dirichlet_raw (α : ℂ) {N : ℕ} (hN : 0 < N) :
    ∃ a q : GaussianInt, q ≠ 0 ∧ ‖(q : ℂ)‖ ≤ 2 * N ∧ ‖α * q - (a : ℂ)‖ * N ≤ 2 := by
  let f := fun u : ℕ × ℕ => cell 0 N (fr (α * node u))
  have hcard : (range N ×ˢ range N).card <
      (range (N + 1) ×ˢ range (N + 1)).card := by
    simp only [card_product, card_range]
    nlinarith
  have hmap : Set.MapsTo f ↑(range (N + 1) ×ˢ range (N + 1)) ↑(range N ×ˢ range N) :=
    fun _ _ => fr_mem hN _
  obtain ⟨u, hu, v, hv, huv, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  refine ⟨ints (α * node u) - ints (α * node v), node u - node v,
    sub_ne_zero.mpr (node_inj.ne huv), node_diam hu hv, ?_⟩
  rw [toComplex_sub, toComplex_sub, mul_sub, sub_sub_sub_comm]
  exact fr_near he

lemma reduced (α : ℂ) {a q : GaussianInt} (hq : q ≠ 0) :
    ∃ b d : GaussianInt, d ≠ 0 ∧ IsCoprime b d ∧ ‖(d : ℂ)‖ ≤ ‖(q : ℂ)‖ ∧
      ‖α * d - (b : ℂ)‖ ≤ ‖α * q - (a : ℂ)‖ := by
  let _ := EuclideanDomain.gcdMonoid GaussianInt
  let g := GCDMonoid.gcd a q
  have hg : g ≠ 0 := gcd_ne_zero_of_right hq
  have hga : g * (a / g) = a := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left a q)
  have hgq : g * (q / g) = q := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right a q)
  refine ⟨a / g, q / g, right_div_gcd_ne_zero hq, isCoprime_div_gcd_div_gcd hq,
    lattice_dvd hq ⟨g, (mul_comm _ _).trans hgq |>.symm⟩, ?_⟩
  have hmul :
      α * q - (a : ℂ) = (g : ℂ) * (α * ((q / g : GaussianInt) : ℂ) - ((a / g : GaussianInt) : ℂ)) := by
    rw [mul_sub, mul_left_comm, ← toComplex_mul, ← toComplex_mul, hga, hgq]
  rw [hmul, norm_mul]
  exact le_mul_of_one_le_left (by positivity) (lattice_min hg)

lemma dirichlet (α : ℂ) {N : ℕ} (hN : 0 < N) :
    ∃ a q : GaussianInt, Approx α a q ∧ ‖(q : ℂ)‖ ≤ 2 * N ∧
        ‖α - (a : ℂ) / q‖ * N ≤ 2 := by
  obtain ⟨b,d,hd,hdN,he⟩ := dirichlet_raw α hN
  obtain ⟨a,q,hq,hcop,hqq,hee⟩ := reduced (a := b) α hd
  have hqn := hqq.trans hdN
  have hsmall := (mul_le_mul_of_nonneg_right hee (Nat.cast_nonneg N)).trans he
  refine ⟨a, q, ⟨hq, hcop, ?_⟩, hqn, ?_⟩
  · have ht := mul_le_mul_of_nonneg_left hqn (norm_nonneg (α * q - (a : ℂ)))
    linarith
  · have hq' : (q : ℂ) ≠ 0 := by simpa using hq
    rw [← mul_div_cancel_right₀ α hq', ← sub_div, norm_div]
    exact (mul_le_mul_of_nonneg_right
      (div_le_self (norm_nonneg _) (lattice_min hq)) (Nat.cast_nonneg N)).trans hsmall

lemma minor_rational {X Q : ℝ} {α : ℂ} (hQ : 0 < Q) (hX : Q ≤ X ^ 2)
    (hm : ¬∃ a q : GaussianInt, q ≠ 0 ∧ IsCoprime a q ∧ ‖(q : ℂ)‖ ≤ Q ∧
      ‖α - (a : ℂ) / q‖ ≤ Q / X ^ 2) :
    ∃ a q : GaussianInt, Approx α a q ∧ Q ≤ ‖(q : ℂ)‖ ∧ ‖(q : ℂ)‖ * Q ≤ 6 * X ^ 2 := by
  have hx : 0 < X ^ 2 := hQ.trans_le hX
  let N := ⌈2 * X ^ 2 / Q⌉₊
  have hlo : 2 * X ^ 2 / Q ≤ (N : ℝ) := Nat.le_ceil _
  have hi : (N : ℝ) < 2 * X ^ 2 / Q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨a,q,h,hqn,he⟩ := dirichlet α (show 0 < N by exact_mod_cast hn)
  refine ⟨a, q, h, ?_, ?_⟩
  · by_contra! hle
    refine hm ⟨a, q, h.ne, h.cop, hle.le, ?_⟩
    have hmul := (mul_le_mul_of_nonneg_left hlo (norm_nonneg (α - (a : ℂ) / q))).trans he
    rw [← mul_div_assoc, div_le_iff₀ hQ] at hmul
    rw [le_div_iff₀ hx]
    linarith
  · have ht : (N : ℝ) - 1 < 2 * X ^ 2 / Q := by linarith
    rw [lt_div_iff₀ hQ] at ht
    linarith [mul_le_mul_of_nonneg_right hqn hQ.le]

end GaussianFive.Minor

end
end

section

noncomputable section
namespace GaussianFive.Minor
open Finset GaussianInt
open scoped Classical

structure Scale (X : ℕ) (B : ℝ) : Prop where
  large : 1000000 ≤ B
  xlarge : B^2048 ≤ (X : ℝ)
  log_le : 100 * Real.log (X : ℝ) ≤ B
  tau_le : ∀ j : ℕ, j = 2 ∨ j = 3 → ∀ Y : ℝ, 2 ≤ Y → Y ≤ (X : ℝ)^8 →
    ∀ u : Finset GaussianInt, (∀ r ∈ u, r ≠ 0 ∧ ‖(r : ℂ)‖ ≤ Y) →
      ∑ r ∈ u, (tau j r : ℝ)^2 ≤ B * Y^2

structure MinorArc (X : ℕ) (B : ℝ) (α : ℂ) (a q : GaussianInt) : Prop
    extends Approx α a q where
  lower : B^1024 ≤ ‖(q : ℂ)‖
  upper : ‖(q : ℂ)‖ * B^1024 ≤ 6 * (X : ℝ)^2

variable {X : ℕ} {B : ℝ} {α : ℂ} {a q : GaussianInt}

lemma Scale.one (h : Scale X B) : 1 ≤ B := by linarith [h.large]
lemma Scale.pos (h : Scale X B) : 0 < B := by linarith [h.large]
lemma Scale.pow_le (h : Scale X B) {k l : ℕ} (hkl : k ≤ l) : B^k ≤ B^l :=
  pow_le_pow_right₀ h.one hkl
lemma Scale.const_pow (h : Scale X B) {C : ℝ} {k l : ℕ} (hc : C ≤ 1000000) (hk : k < l) :
    C * B^k ≤ B^l := by
  have hp := h.pos
  calc
    C * B^k ≤ B * B^k := mul_le_mul_of_nonneg_right (hc.trans h.large) (by positivity)
    _ = B^(k+1) := by rw [pow_succ']
    _ ≤ _ := h.pow_le hk

lemma Scale.const_x (h : Scale X B) {C : ℝ} {k : ℕ} (hc : C ≤ 1000000) (hk : k < 2048) :
    C * B^k ≤ X := (h.const_pow hc hk).trans h.xlarge

lemma Scale.bx (h : Scale X B) : B ≤ X :=
  (show B ≤ B^2048 by simpa using h.pow_le (show 1 ≤ 2048 by norm_num)).trans h.xlarge

lemma Scale.xone (h : Scale X B) : 1 ≤ (X : ℝ) := h.one.trans h.bx
lemma Scale.xpos (h : Scale X B) : 0 < (X : ℝ) := h.pos.trans_le h.bx
lemma Scale.xbig (h : Scale X B) : 1000000 ≤ (X : ℝ) := h.large.trans h.bx

lemma Scale.xpow (h : Scale X B) {C : ℝ} {k l : ℕ} (hc : C ≤ 1000000) (hk : k < l) :
    C * (X : ℝ)^k ≤ (X : ℝ)^l := by
  calc
    _ ≤ (X : ℝ) * (X : ℝ)^k :=
      mul_le_mul_of_nonneg_right (hc.trans h.xbig) (by positivity)
    _ = (X : ℝ)^(k+1) := by rw [pow_succ']
    _ ≤ _ := pow_le_pow_right₀ h.xone hk

lemma Scale.approx (h : Scale X B)
    (hm : ¬∃ a q : GaussianInt, q ≠ 0 ∧ IsCoprime a q ∧ ‖(q : ℂ)‖ ≤ B^1024 ∧
      ‖α - (a : ℂ) / q‖ ≤ B^1024 / (X : ℝ)^2) :
    ∃ a q : GaussianInt, MinorArc X B α a q := by
  have hp := h.pos
  have hx : B^1024 ≤ (X : ℝ)^2 :=
    ((h.pow_le (by norm_num : 1024 ≤ 2048)).trans h.xlarge).trans (le_self_pow₀ h.xone (by norm_num))
  have H := minor_rational (α := α) (Q := B^1024) (X := (X : ℝ)) (by positivity) hx hm
  refine Exists.elim H (fun a' ht => Exists.elim ht (fun q' hu => ?_))
  refine ⟨a',q',MinorArc.mk (And.left hu) ?_ (And.right (And.right hu))⟩
  exact And.left (And.right hu)

lemma gain_disc {Y H R T q D : ℝ} (hq : 0 < q) (hH : 0 < H)
    (h1 : D ≤ Y) (h2 : R*D ≤ Y*q) (h3 : T*q*D ≤ Y*H) (h4 : R*T*D ≤ Y*H) :
    gain R (T / H) q * D ≤ 1105 * Y := by
  have ha : R*D/q ≤ Y := (div_le_iff₀ hq).mpr h2
  have hb : T*q*D/H ≤ Y := (div_le_iff₀ hH).mpr h3
  have hc : R*T*D/H ≤ Y := (div_le_iff₀ hH).mpr h4
  have he :
      gain R (T/H) q * D = D + 64 * (R*D/q) + 16 * (T*q*D/H) + 1024 * (R*T*D/H) := by
    unfold gain
    field_simp
    ring
  rw [he]
  linarith

lemma MinorArc.proj (s : Scale X B) (h : MinorArc X B α a q)
    {k : ℕ} (hk : k < 1024) :
    B^k * ‖(q : ℂ)‖ ≤ (X : ℝ)^2 := by
  have he := s.const_pow (by norm_num : (6 : ℝ) ≤ 1000000) hk
  have ht := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ‖(q : ℂ)‖)).trans h.upper
  linarith

lemma absorb_gain {G Y B : ℝ} (hB : 1105 ≤ B) (hg : 0 ≤ G)
    {k : ℕ} (h : G * B^(k+1) ≤ 1105 * Y) : G * B^k ≤ Y := by
  have hp : 0 < B := by linarith
  rw [pow_succ] at h
  have ht := mul_le_mul_of_nonneg_left hB (show 0 ≤ G * B^k by positivity)
  linarith

lemma Scale.gain_short (s : Scale X B) (h : MinorArc X B α a q)
    {N : ℕ} (hN : (X : ℝ) ≤ N) :
    gain (8 * B^256 * N) (B^640 / N) ‖(q : ℂ)‖ * B^300 ≤ N := by
  have hb := s.pos
  have hn := s.xpos.trans_le hN
  have hq : 0 < ‖(q : ℂ)‖ := by simpa using h.ne
  apply absorb_gain (by linarith [s.large]) (by unfold gain; positivity)
  apply gain_disc hq hn
  · exact ((s.pow_le (by norm_num : 300+1 ≤ 2048)).trans s.xlarge).trans hN
  · have hu := (s.const_pow (by norm_num : (8 : ℝ) ≤ 1000000)
      (by norm_num : 557 < 1024)).trans h.lower
    convert mul_le_mul_of_nonneg_left hu hn.le using 1
    ring
  · have hu := (h.proj s (by norm_num : 941 < 1024)).trans (pow_le_pow_left₀ s.xpos.le hN 2)
    convert hu using 1 <;> ring
  · have hu := (s.const_x (by norm_num : (8 : ℝ) ≤ 1000000)
      (by norm_num : 1197 < 2048)).trans hN
    convert mul_le_mul_of_nonneg_left hu hn.le using 1
    ring

structure Band (X : ℕ) (B : ℝ) (M H : ℕ) : Prop where
  left : B^64 ≤ M
  right : B^64 ≤ H
  lower : (X : ℝ) ≤ (M : ℝ) * H
  upper : (M : ℝ) * H ≤ 8 * X

variable {M H : ℕ}

lemma Band.mone (h : Band X B M H) (s : Scale X B) : 1 ≤ (M : ℝ) :=
  (one_le_pow₀ s.one).trans h.left

lemma Band.hone (h : Band X B M H) (s : Scale X B) : 1 ≤ (H : ℝ) :=
  (one_le_pow₀ s.one).trans h.right

lemma Band.mupper (h : Band X B M H) (s : Scale X B) : (M : ℝ) ≤ 8 * X :=
  (le_mul_of_one_le_right (by positivity) (h.hone s)).trans h.upper

lemma Band.hupper (h : Band X B M H) (s : Scale X B) : (H : ℝ) ≤ 8 * X :=
  (le_mul_of_one_le_left (by positivity) (h.mone s)).trans h.upper

lemma Band.disc_lower (h : Band X B M H) (s : Scale X B) :
    (X : ℝ) ≤ (M : ℝ) * (H : ℝ)^2 := by
  rw [sq, ← mul_assoc]
  exact h.lower.trans (le_mul_of_one_le_right (by positivity) (h.hone s))

lemma Band.disc_upper (h : Band X B M H) (s : Scale X B) :
    64 * (M : ℝ) * (H : ℝ)^2 ≤ (X : ℝ)^8 := by
  have hu := mul_le_mul h.upper (h.hupper s) (by positivity) (by positivity)
  refine le_trans ?_ (s.xpow (by norm_num : (4096 : ℝ) ≤ 1000000) (by norm_num : 2 < 8))
  linarith

lemma Scale.gain_long (s : Scale X B) (h : MinorArc X B α a q)
    (w : Band X B M H) :
    gain (64 * M * (H : ℝ)^2) (B^32 / M) ‖(q : ℂ)‖ * B^29 ≤ (M : ℝ) * (H : ℝ)^2 := by
  have hb := s.pos
  have hm : 0 < (M : ℝ) := by linarith [w.mone s]
  have hq : 0 < ‖(q : ℂ)‖ := by simpa using h.ne
  apply absorb_gain (by linarith [s.large]) (by unfold gain; positivity)
  apply gain_disc hq hm
  · exact ((s.pow_le (by norm_num : 29+1 ≤ 2048)).trans s.xlarge).trans (w.disc_lower s)
  · have hu := (s.const_pow (by norm_num : (64 : ℝ) ≤ 1000000)
      (by norm_num : 30 < 1024)).trans h.lower
    convert mul_le_mul_of_nonneg_left hu (show 0 ≤ (M : ℝ) * (H : ℝ)^2 by positivity) using 1
    ring
  · have hu := (h.proj s (by norm_num : 62 < 1024)).trans
      (pow_le_pow_left₀ s.xpos.le w.lower 2)
    convert hu using 1 <;> ring
  · have hu := (s.const_pow (by norm_num : (64 : ℝ) ≤ 1000000)
      (by norm_num : 62 < 64)).trans w.left
    convert mul_le_mul_of_nonneg_left hu (show 0 ≤ (M : ℝ) * (H : ℝ)^2 by positivity) using 1
    ring

end GaussianFive.Minor

end
end

section

noncomputable section
namespace GaussianFive.Minor
open Finset GaussianInt
open scoped Classical

variable {X M H N : ℕ} {B : ℝ} {α : ℂ} {a q m : GaussianInt}

lemma shrink (s : Scale X B) {u v C : ℝ} {k l : ℕ} (hu : 0 ≤ u)
    (hc : C ≤ 1000000) (hk : k < l) (h : u * B^l ≤ C*v) (hC : 0 < C) :
    u * B^k ≤ v := by
  have ht := (mul_le_mul_of_nonneg_left (s.const_pow hc hk) hu).trans h
  exact (mul_le_mul_iff_of_pos_left hC).mp (by linarith)

lemma div_scale (s : Scale X B) {k l : ℕ} (hk : k ≤ l) {u : ℝ} (hu : 0 ≤ u) :
    u / B^l * B^k ≤ u := by
  have hb := s.pos
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < B^l)]
  exact mul_le_mul_of_nonneg_left (s.pow_le hk) hu

lemma shifts_short (s : Scale X B) (h : MinorArc X B α a q)
    (hN : (X : ℝ) ≤ N) (hm : m ≠ 0) (hl : ‖(m : ℂ)‖ ≤ B^128) :
    ((shortShifts N α (m^2) (B^640)).card : ℝ) * B^600 ≤ (N : ℝ)^2 := by
  have hb := s.pos
  let u := shortShifts N α (m^2) (B^640)
  let f := fun t : GaussianInt => 2 * m^2 * t
  have hf : Function.Injective f := fun _ _ he =>
    mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm)) he
  have hu : ∀ r ∈ u.image f, ‖(r : ℂ)‖ ≤ 8 * B^256 * N ∧ Hit α (B^640 / N) r := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    obtain ⟨ht',hh⟩ := mem_filter.mp ht
    refine ⟨?_, hh⟩
    have hn := norm_box ht'
    push_cast at hn
    have hp := pow_le_pow_left₀ (by positivity) hl 2
    rw [show f t = 2 * m^2 * t by rfl, toComplex_mul, toComplex_mul, map_pow, map_ofNat,
      norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2)) hn
      (by positivity) (by positivity)).trans (le_of_eq ?_)
    ring
  have hc := pack h.toApprox (by positivity) (by positivity) (u.image f)
    (fun r hr => (hu r hr).1) (fun r hr => (hu r hr).2)
  rw [card_image_of_injective _ hf] at hc
  have hg := pow_le_pow_left₀ (show 0 ≤ gain (8 * B^256 * N) (B^640 / N) ‖(q : ℂ)‖ * B^300 by
    unfold gain; positivity) (s.gain_short h hN) 2
  rw [mul_pow, ← pow_mul, show 300*2=600 by norm_num] at hg
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans hg

lemma type_one_plain (s : Scale X B) (h : MinorArc X B α a q)
    (hN : (X : ℝ) ≤ N) (hm : m ≠ 0) (hl : ‖(m : ℂ)‖ ≤ B^128)
    {u : Finset GaussianInt} (hu : u ⊆ box N) (hc : LConvex (· ∈ u)) :
    ‖∑ z ∈ u, phase α (m^2 * z^2)‖ * B^299 ≤ (N : ℝ)^2 := by
  have hb := s.pos
  have hw := weyl (s.xone.trans hN) hu hc (by positivity : 0 < B^640) α (m^2)
  have hh := shifts_short s h hN hm hl
  have ht := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ B^600)
  rw [add_mul] at ht
  have hd := div_scale s (by norm_num : 600 ≤ 640) (by positivity : 0 ≤ 108 * (N : ℝ)^4)
  have he := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 9 * (N : ℝ)^2)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, ← pow_mul, show 299*2=598 by norm_num]
  refine shrink s (by positivity) (by norm_num : (117 : ℝ) ≤ 1000000)
    (by norm_num : 598 < 600) ?_ (by norm_num)
  linarith

lemma shifts_long_pos (s : Scale X B) (h : MinorArc X B α a q) (w : Band X B M H)
    {u : Finset GTriple} (hu : u ⊆ tripleHit M H α (B^32))
    (hn : ∀ t ∈ u, freq t ≠ 0) :
    (u.card : ℝ) * B^28 ≤ 64 * (M : ℝ)^2 * (H : ℝ)^4 := by
  have hb := s.pos
  let Y := 64 * (M : ℝ) * (H : ℝ)^2
  have hy : 2 ≤ Y := by
    unfold Y
    linarith [w.disc_lower s, s.xbig]
  have hτ : ∀ v : Finset GaussianInt, (∀ r ∈ v, r ≠ 0 ∧ ‖(r : ℂ)‖ ≤ Y) →
      ∑ r ∈ v, (tau 3 r : ℝ)^2 ≤ (B * Y)^2 := by
    intro v hv
    refine (s.tau_le 3 (Or.inr rfl) Y hy (w.disc_upper s) v hv).trans ?_
    rw [mul_pow B Y 2]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ s.one (by norm_num : (2 : ℕ) ≠ 0)) (by positivity)
  have ht : ∀ t ∈ u, freq t ≠ 0 ∧ ‖(freq t : ℂ)‖ ≤ Y ∧ Hit α (B^32 / M) (freq t) := by
    intro t ht
    obtain ⟨h1,h2⟩ := mem_filter.mp (hu ht)
    exact ⟨hn _ ht, freq_bound h1, h2⟩
  have hc := packed_triples h.toApprox (by linarith : 0 ≤ Y) (by positivity)
    (by positivity : 0 ≤ B * Y) hτ u ht
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ B^28)).trans ?_
  calc
    _ = gain Y (B^32 / M) ‖(q : ℂ)‖ * B^29 * Y := by ring
    _ ≤ (M : ℝ) * (H : ℝ)^2 * Y := mul_le_mul_of_nonneg_right (s.gain_long h w) (by linarith)
    _ = _ := by unfold Y; ring

lemma shifts_long_zero (s : Scale X B) (w : Band X B M H)
    {u : Finset GTriple} (hu : u ⊆ tripleBox M H) :
    ((u.filter (fun t => freq t = 0)).card : ℝ) * B^28 ≤ 729 * (M : ℝ)^2 * (H : ℝ)^4 := by
  have hb := s.pos
  have hm : B^28 ≤ (M : ℝ)^2 :=
    ((s.pow_le (by norm_num : 28 ≤ 64)).trans w.left).trans (le_self_pow₀ (w.mone s) (by norm_num))
  have hh : B^28 ≤ (H : ℝ)^2 :=
    ((s.pow_le (by norm_num : 28 ≤ 64)).trans w.right).trans (le_self_pow₀ (w.hone s) (by norm_num))
  refine (mul_le_mul_of_nonneg_right (zero_card (w.mone s) (w.hone s) hu)
    (by positivity : 0 ≤ B^28)).trans ?_
  have hu1 := mul_le_mul_of_nonneg_left hm (show 0 ≤ (H : ℝ)^4 by positivity)
  have hu2 := mul_le_mul_of_nonneg_left hh (show 0 ≤ (M : ℝ)^2 * (H : ℝ)^2 by positivity)
  linarith

lemma shifts_long (s : Scale X B) (h : MinorArc X B α a q) (w : Band X B M H) :
    (∑ p ∈ pairs H, ((shortShifts M α (delta p) (B^32)).card : ℝ)) * B^27 ≤
      (M : ℝ)^2 * (H : ℝ)^4 := by
  rw [sum_short]
  let u := tripleHit M H α (B^32)
  have he := shifts_long_pos s h w (u := u.filter (fun t => freq t ≠ 0))
    (filter_subset _ _) (fun _ ht => (mem_filter.mp ht).2)
  have hz := shifts_long_zero s w (u := u) (filter_subset _ _)
  have hc := card_filter_add_card_filter_not (s := u) (fun t => freq t = 0)
  refine shrink s (by positivity) (by norm_num : (793 : ℝ) ≤ 1000000)
    (by norm_num : 27 < 28) ?_ (by norm_num)
  change (u.card : ℝ) * B^28 ≤ _
  rw [← hc, Nat.cast_add, add_mul]
  exact (add_le_add hz he).trans (le_of_eq (by ring))

end GaussianFive.Minor

end
end

section

noncomputable section
namespace GaussianFive.Minor
open Finset
open scoped Classical ComplexConjugate

def osc (X : ℕ) (α : ℂ) (m n : GaussianInt) : ℂ :=
  if m * n ∈ box X then phase α (m^2 * n^2) else 0

def supportK (X M : ℕ) (p : GPair) : Finset GaussianInt :=
  (box M).filter fun m => p.1 * m ∈ box X ∧ p.2 * m ∈ box X

def kernel (X M : ℕ) (α : ℂ) (p : GPair) : ℂ :=
  ∑ m ∈ supportK X M p, phase α (delta p * m^2)

lemma supportK_convex (X M : ℕ) (p : GPair) : LConvex (· ∈ supportK X M p) :=
  (convex_box M).filter (((convex_box X).pre_mul p.1).and ((convex_box X).pre_mul p.2))

lemma kernel_as_product (X M : ℕ) (α : ℂ) (p : GPair) :
    kernel X M α p = ∑ m ∈ box M, osc X α m p.1 * conj (osc X α m p.2) := by
  rw [kernel, supportK, sum_filter]
  apply sum_congr rfl
  intro m _
  unfold osc
  rw [mul_comm m p.1, mul_comm m p.2]
  by_cases h1 : p.1 * m ∈ box X
  · by_cases h2 : p.2 * m ∈ box X
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1,h2⟩, phase_conj, ← div_eq_mul_inv, ← phase_sub]
      unfold delta
      congr 1
      ring
    · simp [h2]
  · simp [h1]

def bilinear (X : ℕ) (α : ℂ) (u v : Finset GaussianInt) (a b : GaussianInt → ℂ) : ℂ :=
  ∑ m ∈ u, a m * ∑ n ∈ v, b n * osc X α m n

def pairWeight (b : GaussianInt → ℂ) (p : GPair) : ℂ := b p.1 * conj (b p.2)

lemma gram_expand (X M H : ℕ) (α : ℂ) (b : GaussianInt → ℂ) :
    (∑ m ∈ box M, (∑ n ∈ box H, b n * osc X α m n) *
      conj (∑ n ∈ box H, b n * osc X α m n)) =
      ∑ p ∈ pairs H, pairWeight b p * kernel X M α p := by
  simp_rw [kernel_as_product, Finset.mul_sum]
  rw [sum_comm (s := pairs H)]
  apply sum_congr rfl
  intro m _
  rw [map_sum, sum_mul_sum, pairs, sum_product]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro n' _
  rw [map_mul]
  unfold pairWeight
  ring

lemma gram_norm {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    ∑ i ∈ s, ‖f i‖^2 = ‖∑ i ∈ s, f i * conj (f i)‖ := by
  have h : ∑ i ∈ s, f i * conj (f i) = ((∑ i ∈ s, ‖f i‖^2 : ℝ) : ℂ) := by
    simp only [Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]
  rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma weighted_sq {ι : Type} (s : Finset ι) (f g : ι → ℂ) :
    ‖∑ i ∈ s, f i * g i‖^2 ≤ (∑ i ∈ s, ‖f i‖^2) * ∑ i ∈ s, ‖g i‖^2 := by
  have h := norm_sum_le s (fun i => f i * g i)
  simp_rw [norm_mul] at h
  exact (pow_le_pow_left₀ (by positivity) h 2).trans (sum_mul_sq_le_sq_mul_sq s _ _)

lemma bilinear_fourth (X M H : ℕ) (α : ℂ) (a b : GaussianInt → ℂ) :
    ‖bilinear X α (box M) (box H) a b‖^4 ≤
      (∑ m ∈ box M, ‖a m‖^2)^2 *
      ((∑ p ∈ pairs H, ‖pairWeight b p‖^2) * ∑ p ∈ pairs H, ‖kernel X M α p‖^2) := by
  have h := weighted_sq (box M) a (fun m => ∑ n ∈ box H, b n * osc X α m n)
  rw [gram_norm (box M) (fun m => ∑ n ∈ box H, b n * osc X α m n), gram_expand] at h
  rw [bilinear, show 4 = 2*2 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (weighted_sq (pairs H) (pairWeight b) (kernel X M α))
    (by positivity)

lemma pair_weight_bound {H : ℕ} (hH : 1 ≤ (H : ℝ)) {b : GaussianInt → ℂ} {B : ℝ}
    (hb : ∀ z ∈ box H, ‖b z‖ ≤ B) :
    ∑ p ∈ pairs H, ‖pairWeight b p‖^2 ≤ 81 * (H : ℝ)^4 * B^4 := by
  have h : ∀ p ∈ pairs H, ‖pairWeight b p‖^2 ≤ B^4 := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    rw [pairWeight, norm_mul, Complex.norm_conj, show 4 = 2*2 by rfl, pow_mul B, sq B]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (hb _ h1) (hb _ h2) (by positivity) ((norm_nonneg _).trans (hb _ h1))) _
  have ht := sum_le_card_nsmul _ _ _ h
  rw [nsmul_eq_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (pairs_card hH) (by positivity))

end GaussianFive.Minor

end
end

section

noncomputable section
namespace GaussianFive.Minor
open Finset
open scoped Classical

variable {X M H : ℕ} {B : ℝ} {α : ℂ} {a q : GaussianInt}

lemma kernel_sq (s : Scale X B) (h : MinorArc X B α a q) (w : Band X B M H) :
    (∑ p ∈ pairs H, ‖kernel X M α p‖^2) * B^26 ≤ (M : ℝ)^4 * (H : ℝ)^4 := by
  have hb := s.pos
  have hk : ∀ p ∈ pairs H, ‖kernel X M α p‖^2 ≤
      9 * (M : ℝ)^2 * (shortShifts M α (delta p) (B^32)).card +
      108 * (M : ℝ)^4 / B^32 := by
    intro p _
    exact weyl (w.mone s) (filter_subset _ _) (supportK_convex X M p) (by positivity) α (delta p)
  have hs := sum_le_sum hk
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul] at hs
  refine shrink s (by positivity) (by norm_num : (8757 : ℝ) ≤ 1000000)
    (by norm_num : 26 < 27) ?_ (by norm_num)
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ B^27)).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (shifts_long s h w)
    (show 0 ≤ 9 * (M : ℝ)^2 by positivity)
  have h2 := mul_le_mul (pairs_card (w.hone s))
    (div_scale s (by norm_num : 27 ≤ 32) (show 0 ≤ 108 * (M : ℝ)^4 by positivity))
    (by positivity) (by positivity)
  linarith

lemma coeff_sq (s : Scale X B) (w : Band X B M H) {c : GaussianInt → ℂ}
    (hz : c 0 = 0) (hc : ∀ z ∈ box M, z ≠ 0 → ‖c z‖ ≤ tau 2 z) :
    ∑ z ∈ box M, ‖c z‖^2 ≤ 4 * B * (M : ℝ)^2 := by
  let u := (box M).erase 0
  have hs : ∀ z ∈ u, z ≠ 0 ∧ ‖(z : ℂ)‖ ≤ 2 * (M : ℝ) := by
    intro z hz
    obtain ⟨hne,hmem⟩ := mem_erase.mp hz
    exact ⟨hne, norm_box hmem⟩
  have hu : 2 * (M : ℝ) ≤ (X : ℝ)^8 := by
    have ht := s.xpow (by norm_num : (16 : ℝ) ≤ 1000000) (by norm_num : 1 < 8)
    rw [pow_one] at ht
    linarith [w.mupper s]
  have hτ := s.tau_le 2 (Or.inl rfl) _ (by linarith [w.mone s]) hu u hs
  have he : ∑ z ∈ u, ‖c z‖^2 = ∑ z ∈ box M, ‖c z‖^2 := by
    apply sum_subset (erase_subset _ _)
    intro z hz' hne
    have h0 : z = 0 := by
      by_contra h'
      exact hne (mem_erase.mpr ⟨h',hz'⟩)
    simp [h0,hz]
  rw [← he]
  refine le_trans (b := ∑ z ∈ u, (tau 2 z : ℝ)^2) ?_ (hτ.trans (le_of_eq (by ring)))
  apply sum_le_sum
  intro z hu
  obtain ⟨hne,hmem⟩ := mem_erase.mp hu
  exact pow_le_pow_left₀ (by positivity) (hc z hmem hne) _

lemma type_two_band (s : Scale X B) (h : MinorArc X B α a q) (w : Band X B M H)
    {c d : GaussianInt → ℂ} (hz : c 0 = 0)
    (hc : ∀ z ∈ box M, z ≠ 0 → ‖c z‖ ≤ tau 2 z) (hd : ∀ z ∈ box H, ‖d z‖ ≤ B) :
    ‖bilinear X α (box M) (box H) c d‖ * B^4 ≤ 64 * (X : ℝ)^2 := by
  have hb := s.pos
  have h1 := bilinear_fourth X M H α c d
  have h2 := pow_le_pow_left₀ (by positivity) (coeff_sq s w hz hc) 2
  have h3 := pair_weight_bound (w.hone s) hd
  have h4 := kernel_sq s h w
  have h5 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ B^26 by positivity)
  rw [mul_assoc, mul_assoc (∑ p ∈ pairs H, ‖pairWeight d p‖^2)] at h5
  have he := h5.trans (mul_le_mul h2 (mul_le_mul h3 h4 (by positivity) (by positivity))
    (by positivity) (by positivity))
  have h6 : ‖bilinear X α (box M) (box H) c d‖^4 * B^20 ≤
      1296 * ((M : ℝ) * H)^8 := by
    apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < B^6)).mp
    convert he using 1 <;> ring
  have h7 := shrink s (by positivity) (by norm_num : (1296 : ℝ) ≤ 1000000)
    (by norm_num : 16 < 20) h6 (by norm_num)
  calc
    _ ≤ ((M : ℝ) * H)^2 := by
      apply le_of_pow_le_pow_left₀ (show (4 : ℕ) ≠ 0 by norm_num) (by positivity)
      rw [mul_pow, ← pow_mul, ← pow_mul]
      exact h7
    _ ≤ 64 * (X : ℝ)^2 :=
      (pow_le_pow_left₀ (by positivity) w.upper 2).trans (le_of_eq (by ring))

end GaussianFive.Minor

end
end

section

noncomputable section
namespace GaussianFive.Minor
open Finset
open scoped Classical

variable {X M H : ℕ} {B : ℝ} {α : ℂ} {a q : GaussianInt}

def pin (u : Finset GaussianInt) (f : GaussianInt → ℂ) (z : GaussianInt) : ℂ :=
  if z ∈ u then f z else 0

lemma pin_sum (u t : Finset GaussianInt) (f g : GaussianInt → ℂ)
    (h : ∀ z ∈ u, z ∉ t → g z = 0) :
    ∑ z ∈ u, f z * g z = ∑ z ∈ t, pin u f z * g z := by
  have he : ∑ z ∈ t ∩ u, f z * g z = ∑ z ∈ u, f z * g z := by
    apply sum_subset (inter_subset_right)
    intro z hz hn
    rw [h z hz (fun ht => hn (mem_inter.mpr ⟨ht,hz⟩)), mul_zero]
  rw [← he]
  apply sum_subset_zero_on_sdiff inter_subset_left
  · intro z hz
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hz
    have hu : z ∉ u := fun hu => hn (mem_inter.mpr ⟨ht,hu⟩)
    simp [pin, hu]
  · intro z hz
    simp [pin, (mem_inter.mp hz).2]

lemma bilinear_pin {u v : Finset GaussianInt} (hu : u ⊆ box M)
    (hv : ∀ m ∈ u, ∀ n ∈ v, m*n ∈ box X → n ∈ box H)
    (c d : GaussianInt → ℂ) :
    bilinear X α u v c d = bilinear X α (box M) (box H) (pin u c) (pin v d) := by
  unfold bilinear
  calc
    _ = ∑ m ∈ u, c m * ∑ n ∈ box H, pin v d n * osc X α m n := by
      apply sum_congr rfl
      intro m hm
      congr 1
      apply pin_sum
      intro n hn hnh
      have he : m*n ∉ box X := fun h => hnh (hv _ hm _ hn h)
      simp [osc, he]
    _ = _ := pin_sum _ _ c _ (fun _ hm h => (h (hu hm)).elim)

lemma Scale.log_limit (_s : Scale X B) {Y : ℝ} (hy : 0 < Y) (hu : Y ≤ (X : ℝ)^8) :
    Real.log Y ≤ 8 * Real.log X := by
  have h := Real.log_le_log hy hu
  rw [Real.log_pow] at h
  norm_num at h
  exact h

lemma Scale.levels (s : Scale X B) {Y : ℕ} (hy : 0 < Y) (hu : (Y : ℝ) ≤ (X : ℝ)^8) :
    ((Nat.log 2 Y + 1 : ℕ) : ℝ) ≤ B := by
  have hn := Nat.pow_log_le_self 2 hy.ne'
  have hf : (2 : ℝ) ^ Nat.log 2 Y ≤ Y := by exact_mod_cast hn
  have h := s.log_limit (by positivity : 0 < (2 : ℝ)^Nat.log 2 Y) (hf.trans hu)
  rw [Real.log_pow] at h
  push_cast
  have hh := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_gt_d9)
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 Y))
  linarith [s.log_le, s.large]

def level (m : GaussianInt) : ℕ := Nat.log 2 ⌊‖(m : ℂ)‖⌋₊

lemma level_range (m : GaussianInt) (hu : ‖(m : ℂ)‖ ≤ 2 * (X : ℝ)) :
    level m ∈ range (Nat.log 2 (2*X)+1) := by
  have hh : ⌊‖(m : ℂ)‖⌋₊ ≤ 2 * X := by
    exact_mod_cast ((Nat.floor_le (norm_nonneg (m : ℂ))).trans hu)
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hh))

lemma level_size (m : GaussianInt) (hm : 1 ≤ ‖(m : ℂ)‖) {k : ℕ} (he : level m = k) :
    ‖(m : ℂ)‖ ≤ ((2^(k+1) : ℕ) : ℝ) ∧ ((2^(k+1) : ℕ) : ℝ) ≤ 2 * ‖(m : ℂ)‖ := by
  let n := ⌊‖(m : ℂ)‖⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hm)
  have h1 : 2^k ≤ n := by rw [← he]; exact Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h2 : n < 2^(k+1) := by rw [← he]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  constructor
  · exact ((Nat.floor_lt (norm_nonneg (m : ℂ))).mp h2).le
  · rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr h1).trans (Nat.floor_le (norm_nonneg (m : ℂ)))) (by norm_num)

lemma product_height {m n : GaussianInt} (hm : (M : ℝ) ≤ 2 * ‖(m : ℂ)‖)
    (hp : m*n ∈ box X) (hM : 0 < (M : ℝ)) :
    ‖(n : ℂ)‖ ≤ (⌈4 * (X : ℝ) / M⌉₊ : ℝ) := by
  refine le_trans ?_ (Nat.le_ceil _)
  have h := norm_box hp
  rw [GaussianInt.toComplex_mul, norm_mul] at h
  rw [le_div_iff₀ hM]
  linarith [mul_le_mul_of_nonneg_right hm (norm_nonneg (n : ℂ))]

lemma build_band (s : Scale X B) {m n : GaussianInt}
    (hm : B^64 ≤ ‖(m : ℂ)‖) (hm' : ‖(m : ℂ)‖ ≤ 2 * X) (hn : B^64 ≤ ‖(n : ℂ)‖)
    (hp : m*n ∈ box X) (hlo : ‖(m : ℂ)‖ ≤ M) (hhi : (M : ℝ) ≤ 2 * ‖(m : ℂ)‖) :
    Band X B M ⌈4 * (X : ℝ) / M⌉₊ := by
  have hb := s.pos
  have hM : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity : 0 < B^64) (hm.trans hlo)
  have h1 := (div_le_iff₀ hM).mp (Nat.le_ceil (4 * (X : ℝ) / M))
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ 4 * (X : ℝ) / M by positivity)
  have h3 := (lt_div_iff₀ hM).mp (show
      (⌈4 * (X : ℝ) / M⌉₊ : ℝ) - 1 < 4 * (X : ℝ) / M by linarith)
  exact ⟨hm.trans hlo, hn.trans (product_height hhi hp hM), by linarith [s.xpos], by linarith⟩

lemma type_two_level (s : Scale X B) (h : MinorArc X B α a q)
    {u v : Finset GaussianInt} {k : ℕ}
    (hu : ∀ m ∈ u, B^64 ≤ ‖(m : ℂ)‖ ∧ ‖(m : ℂ)‖ ≤ 2 * X ∧ level m = k)
    (hv : ∀ n ∈ v, B^64 ≤ ‖(n : ℂ)‖)
    {c d : GaussianInt → ℂ} (hc : ∀ m ∈ u, ‖c m‖ ≤ tau 2 m) (hd : ∀ n ∈ v, ‖d n‖ ≤ B) :
    ‖bilinear X α u v c d‖ * B^4 ≤ 64 * (X : ℝ)^2 := by
  have hb := s.pos
  by_cases hex : ∃ m ∈ u, ∃ n ∈ v, m*n ∈ box X
  · obtain ⟨m,hm,n,hn,hp⟩ := hex
    let M : ℕ := 2^(k+1)
    let H := ⌈4 * (X : ℝ) / (M : ℕ)⌉₊
    have he : ∀ z ∈ u, ‖(z : ℂ)‖ ≤ (M : ℝ) ∧ (M : ℝ) ≤ 2 * ‖(z : ℂ)‖ :=
      fun z hz => level_size z ((one_le_pow₀ s.one).trans (hu z hz).1) (hu z hz).2.2
    have w : Band X B M H := build_band s (hu m hm).1 (hu m hm).2.1 (hv n hn)
      hp (he m hm).1 (he m hm).2
    have hm0 : 0 < (M : ℝ) := by linarith [w.mone s]
    have h0 : (0 : GaussianInt) ∉ u := by
      intro hz
      have hz' := (hu 0 hz).1
      simp only [GaussianInt.toComplex_zero, norm_zero] at hz'
      exact (not_lt.mpr hz') (by positivity)
    have hf : u ⊆ box M := fun _ hz => norm_mem_box (he _ hz).1
    have hg : ∀ z ∈ u, ∀ t ∈ v, z*t ∈ box X → t ∈ box H :=
      fun _ hz _ _ ht => norm_mem_box (product_height (he _ hz).2 ht hm0)
    rw [bilinear_pin hf hg]
    apply type_two_band s h w
    · simp [pin, h0]
    · intro z _ _
      by_cases hz : z ∈ u
      · simpa [pin, hz] using hc z hz
      · simp [pin, hz]
    · intro z _
      by_cases hz : z ∈ v
      · simpa [pin, hz] using hd z hz
      · simp [pin, hz, hb.le]
  · have hzero : bilinear X α u v c d = 0 := by
      apply sum_eq_zero
      intro m hm
      have hi : ∑ n ∈ v, d n * osc X α m n = 0 := by
        apply sum_eq_zero
        intro n hn
        have hp : m*n ∉ box X := fun h' => hex ⟨m,hm,n,hn,h'⟩
        simp [osc, hp]
      rw [hi, mul_zero]
    rw [hzero, norm_zero, zero_mul]
    positivity

lemma type_two (s : Scale X B) (h : MinorArc X B α a q)
    {u v : Finset GaussianInt}
    (hu : ∀ m ∈ u, B^64 ≤ ‖(m : ℂ)‖ ∧ ‖(m : ℂ)‖ ≤ 2 * X)
    (hv : ∀ n ∈ v, B^64 ≤ ‖(n : ℂ)‖)
    {c d : GaussianInt → ℂ} (hc : ∀ m ∈ u, ‖c m‖ ≤ tau 2 m) (hd : ∀ n ∈ v, ‖d n‖ ≤ B) :
    ‖bilinear X α u v c d‖ * B^3 ≤ 64 * (X : ℝ)^2 := by
  have hb := s.pos
  let levels := range (Nat.log 2 (2*X)+1)
  let block := fun k => u.filter fun m => level m = k
  let F := fun k => bilinear X α (block k) v c d
  have he : ∑ k ∈ levels, F k = bilinear X α u v c d :=
    sum_fiberwise_of_maps_to (g := level) (s := u) (t := levels)
      (fun z hz => level_range z (hu _ hz).2) (fun m => c m * ∑ n ∈ v, d n * osc X α m n)
  have hl : (levels.card : ℝ) ≤ B := by
    rw [show levels = range (Nat.log 2 (2*X)+1) by rfl, card_range]
    have hx : 0 < X := by exact_mod_cast s.xpos
    apply s.levels (by positivity)
    push_cast
    simpa using s.xpow (by norm_num : (2 : ℝ) ≤ 1000000) (by norm_num : 1 < 8)
  have hf : ∀ k ∈ levels, ‖F k‖ * B^4 ≤ 64 * (X : ℝ)^2 := by
    intro k _
    refine type_two_level s h (k := k) ?_ hv ?_ hd
    · intro m hm
      obtain ⟨hm',he'⟩ := mem_filter.mp hm
      exact ⟨(hu _ hm').1, (hu _ hm').2, he'⟩
    · intro m hm
      exact hc m (mem_filter.mp hm).1
  rw [← he]
  apply (mul_le_mul_iff_of_pos_right hb).mp
  rw [mul_assoc, ← pow_succ]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  have ht := sum_le_card_nsmul _ _ _ hf
  rw [nsmul_eq_mul] at ht
  rw [mul_comm (64 * (X : ℝ)^2)]
  exact ht.trans (mul_le_mul_of_nonneg_right hl (by positivity))

end GaussianFive.Minor

end
end

section

noncomputable section
namespace GaussianFive.Minor
open Finset GaussianChen
open scoped Classical

variable {X : ℕ} {B : ℝ} {α : ℂ} {a q m : GaussianInt}

lemma norm_sq (z : GaussianInt) : (gnorm z : ℝ) = ‖(z : ℂ)‖ ^ 2 := by
  rw [← Int.cast_natCast, gnorm_coe_int, GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]

lemma gnorm_cut (k : ℕ) : LConvex (fun z => gnorm z ≤ k) := by
  have h : (fun z => gnorm z ≤ k) = (fun z : GaussianInt => ‖(z : ℂ)‖ ≤ Real.sqrt k) := by
    funext z
    apply propext
    rw [Real.le_sqrt (norm_nonneg _) (by positivity), ← norm_sq]
    exact_mod_cast Iff.rfl
  rw [h]
  exact convex_ball _

lemma gnorm_box {z : GaussianInt} (hz : z ∈ box (2*X)) : gnorm z ≤ 16 * X^2 := by
  have h := norm_box hz
  push_cast at h
  have hu : (gnorm z : ℝ) ≤ 16 * (X : ℝ)^2 := by
    rw [norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (le_of_eq (by ring))
  exact_mod_cast hu

lemma Scale.log_short (s : Scale X B) {n : ℕ} (hn : n ≤ 16 * X^2) : Real.log n ≤ B := by
  by_cases h0 : n = 0
  · simpa [h0] using s.pos.le
  have h : (n : ℝ) ≤ (X : ℝ)^8 := by
    refine le_trans (b := 16 * (X : ℝ)^2) ?_ (s.xpow (by norm_num) (by norm_num))
    exact_mod_cast hn
  have ht := s.log_limit (by positivity) h
  linarith [s.log_le, s.large]

lemma Scale.log_short_abs (s : Scale X B) {n : ℕ} (hn : n ≤ 16 * X^2) :
    |Real.log n| ≤ B := by
  by_cases h0 : n = 0
  · simpa [h0] using s.pos.le
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  exact s.log_short hn

def logStep (k : ℕ) : ℝ := Real.log ((k+1 : ℕ) : ℝ) - Real.log (k : ℝ)

lemma logStep_nonneg (k : ℕ) : 0 ≤ logStep k := by
  by_cases hk : k = 0
  · simp [logStep, hk]
  exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k))

lemma logStep_sum (n : ℕ) : ∑ k ∈ range n, logStep k = Real.log n := by
  unfold logStep
  rw [sum_range_sub (fun k => Real.log (k : ℝ))]
  simp

lemma logStep_cut {n K : ℕ} (h : n ≤ K) :
    ∑ k ∈ range K, (if k < n then logStep k else 0) = Real.log n := by
  have he : (range K).filter (fun k => k < n) = range n := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, he, logStep_sum]

lemma abel_log (u : Finset GaussianInt) (f : GaussianInt → ℂ)
    {K : ℕ} (hu : ∀ z ∈ u, gnorm z ≤ K) :
    ∑ z ∈ u, (Real.log (gnorm z) : ℂ) * f z =
      ∑ k ∈ range K, (logStep k : ℂ) * ∑ z ∈ u with k < gnorm z, f z := by
  calc
    _ = ∑ z ∈ u, ∑ k ∈ range K, if k < gnorm z then (logStep k : ℂ) * f z else 0 := by
      apply sum_congr rfl
      intro z hz
      rw [← logStep_cut (hu z hz), Complex.ofReal_sum, Finset.sum_mul]
      apply sum_congr rfl
      intro k _
      split_ifs <;> simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_filter, Finset.mul_sum]
      apply sum_congr rfl
      intro z _
      split_ifs <;> simp

lemma tail_convex_bound {u : Finset GaussianInt} (hu : LConvex (· ∈ u))
    (f : GaussianInt → ℂ) {D E : ℝ} (hd : 0 ≤ D)
    (hf : ∀ v ⊆ u, LConvex (· ∈ v) → ‖∑ z ∈ v, f z‖ * D ≤ E)
    (p : GaussianInt → ℕ) {k : ℕ} (hp : LConvex (fun z => p z ≤ k)) :
    ‖∑ z ∈ u with k < p z, f z‖ * D ≤ 2 * E := by
  have ht := sum_filter_add_sum_filter_not u (fun z => p z ≤ k) f
  simp only [not_le] at ht
  rw [show (∑ z ∈ u with k < p z, f z) =
    (∑ z ∈ u, f z) - ∑ z ∈ u with p z ≤ k, f z by rw [← ht, add_sub_cancel_left]]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hd).trans ?_
  rw [add_mul, two_mul]
  exact add_le_add (hf u (Subset.refl _) hu) (hf _ (filter_subset _ _) (hu.filter hp))

lemma abel_bound {u : Finset GaussianInt} (hu : LConvex (· ∈ u))
    (f : GaussianInt → ℂ) {D E : ℝ} (hd : 0 ≤ D)
    (hf : ∀ v ⊆ u, LConvex (· ∈ v) → ‖∑ z ∈ v, f z‖ * D ≤ E)
    {K : ℕ} (hk : ∀ z ∈ u, gnorm z ≤ K) :
    ‖∑ z ∈ u, (Real.log (gnorm z) : ℂ) * f z‖ * D ≤ 2 * E * Real.log K := by
  rw [abel_log u f hk]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hd).trans ?_
  rw [Finset.sum_mul, ← logStep_sum K, Finset.mul_sum]
  apply sum_le_sum
  intro k _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (logStep_nonneg k),
    mul_assoc, mul_comm (2 * E)]
  exact mul_le_mul_of_nonneg_left (tail_convex_bound hu f hd hf gnorm (gnorm_cut k))
    (logStep_nonneg k)

def shortWeight (t : Bool) (z : GaussianInt) : ℂ :=
  if t then (Real.log (gnorm z) : ℂ) else 1

lemma short_convex (s : Scale X B) (h : MinorArc X B α a q)
    (hm : m ≠ 0) (hl : ‖(m : ℂ)‖ ≤ B^128)
    {u : Finset GaussianInt} (hu : u ⊆ box (2*X)) (hc : LConvex (· ∈ u)) (t : Bool) :
    ‖∑ z ∈ u, shortWeight t z * phase α (m^2 * z^2)‖ * B^298 ≤ 8 * (X : ℝ)^2 := by
  have hb := s.pos
  let f := fun z => phase α (m^2 * z^2)
  have hx : (X : ℝ) ≤ ((2*X : ℕ) : ℝ) := by push_cast; linarith [s.xpos]
  have hv : ∀ v ⊆ u, LConvex (· ∈ v) →
      ‖∑ z ∈ v, f z‖ * B^299 ≤ 4 * (X : ℝ)^2 := by
    intro v hs hv
    refine (type_one_plain s h hx hm hl (hs.trans hu) hv).trans ?_
    push_cast
    exact le_of_eq (by ring)
  cases t
  · simp only [shortWeight, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact (mul_le_mul_of_nonneg_left (s.pow_le (by norm_num : 298 ≤ 299)) (norm_nonneg _)).trans
      ((hv u (Subset.refl _) hc).trans (by linarith [sq_nonneg (X : ℝ)]))
  · simp only [shortWeight, ↓reduceIte]
    have ht := abel_bound hc f (by positivity : 0 ≤ B^299) hv
      (fun z hz => gnorm_box (hu hz))
    have he := mul_le_mul_of_nonneg_left (s.log_short (le_refl (16*X^2)))
      (show 0 ≤ 2 * (4 * (X : ℝ)^2) by positivity)
    apply (mul_le_mul_iff_of_pos_right hb).mp
    rw [mul_assoc, ← pow_succ]
    exact (ht.trans he).trans (le_of_eq (by ring))

def shortSet (X U : ℕ) (m : GaussianInt) : Finset GaussianInt :=
  ((box (2*X)).filter fun z => m*z ∈ box X).filter fun z => U < gnorm (m*z)

def shortSum (X U : ℕ) (α : ℂ) (t : Bool) (m : GaussianInt) : ℂ :=
  ∑ z ∈ shortSet X U m, shortWeight t z * phase α (m^2 * z^2)

lemma short_sum (s : Scale X B) (h : MinorArc X B α a q)
    (hm : m ≠ 0) (hl : ‖(m : ℂ)‖ ≤ B^128) (U : ℕ) (t : Bool) :
    ‖shortSum X U α t m‖ * B^298 ≤ 16 * (X : ℝ)^2 := by
  have hb := s.pos
  have hc := (convex_box (2*X)).filter ((convex_box X).pre_mul m)
  have hf : ∀ v ⊆ (box (2*X)).filter (fun z => m*z ∈ box X), LConvex (· ∈ v) →
      ‖∑ z ∈ v, shortWeight t z * phase α (m^2*z^2)‖ * B^298 ≤ 8 * (X : ℝ)^2 :=
    fun _ hv hc => short_convex s h hm hl (hv.trans (filter_subset _ _)) hc t
  have ht := tail_convex_bound hc _ (by positivity : 0 ≤ B^298) hf (fun z => gnorm (m*z))
    ((gnorm_cut U).pre_mul m)
  exact ht.trans (le_of_eq (by ring))

lemma card_disc {R : ℝ} (hR : 1 ≤ R)
    {u : Finset GaussianInt} (hu : ∀ z ∈ u, ‖(z : ℂ)‖ ≤ R) :
    (u.card : ℝ) ≤ 9 * R^2 := by
  have hs : u ⊆ box ⌊R⌋₊ := fun _ hz => box_of_norm (hu _ hz)
  have ht : 1 ≤ (⌊R⌋₊ : ℝ) := by
    exact_mod_cast (Nat.le_floor (by simpa using hR) : 1 ≤ ⌊R⌋₊)
  have hp : 0 ≤ R := by linarith
  exact ((Nat.cast_le.mpr (card_le_card hs)).trans (card_box_le ht)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.floor_le hp) 2)
      (by norm_num))

lemma type_one (s : Scale X B) (h : MinorArc X B α a q)
    {u : Finset GaussianInt} (hu : ∀ z ∈ u, z ≠ 0 ∧ ‖(z : ℂ)‖ ≤ B^128)
    {c : GaussianInt → ℂ} (hc : ∀ z ∈ u, ‖c z‖ ≤ B) (U : ℕ) (t : Bool) :
    ‖∑ z ∈ u, c z * shortSum X U α t z‖ * B^3 ≤ 144 * (X : ℝ)^2 := by
  have hb := s.pos
  have hs := card_disc (one_le_pow₀ s.one) (u := u) (fun z hz => (hu z hz).2)
  have ht : ∀ z ∈ u, ‖c z * shortSum X U α t z‖ * B^298 ≤ B * (16 * (X : ℝ)^2) := by
    intro z hz
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hc z hz) (short_sum s h (hu z hz).1 (hu z hz).2 U t)
      (by positivity) hb.le
  have he := sum_le_card_nsmul _ _ _ ht
  rw [nsmul_eq_mul] at he
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < B^257)).mp
  rw [mul_assoc, ← pow_add]
  refine (mul_le_mul_of_nonneg_left (s.pow_le (by norm_num : 3+257 ≤ 298))
    (norm_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  exact (he.trans (mul_le_mul_of_nonneg_right hs (by positivity))).trans (le_of_eq (by ring))

end GaussianFive.Minor

end
end

section

noncomputable section
namespace GaussianFive.Minor
open Finset GaussianChen
open scoped Classical

def bigBox (X U : ℕ) : Finset GaussianInt := (box X).filter fun z => U < gnorm z
def bases (X : ℕ) : Finset GaussianInt :=
  (box (2*X)).filter fun m => IsPrimary m ∧ ‖(m : ℂ)‖ ≤ 2 * X

def factors (X U : ℕ) : Finset GPair :=
  (bases X ×ˢ box (2*X)).filter fun p => p.1 * p.2 ∈ bigBox X U

lemma big_ne {X U : ℕ} {z : GaussianInt} (hz : z ∈ bigBox X U) : z ≠ 0 :=
  (gnorm_pos_iff z).mp (lt_of_le_of_lt (Nat.zero_le U) (mem_filter.mp hz).2)

lemma quot_mul_eq {z m : GaussianInt} (hm : m ∈ gDivisors z) : m * (z / m) = z := by
  obtain ⟨_,hp,hd⟩ := mem_gDivisors.mp hm
  exact EuclideanDomain.mul_div_cancel' (isPrimary_ne_zero hp) hd

lemma primary_quot {z m : GaussianInt} (hm : m ∈ gDivisors z) :
    primary (primary z / m) = primary (z / m) := by
  have hp : m ∈ gDivisors (primary z) := by rwa [gDivisors_primary]
  have he : primary z / m = primaryUnit z * (z / m) := by
    apply mul_left_cancel₀ (isPrimary_ne_zero (mem_gDivisors.mp hm).2.1)
    rw [quot_mul_eq hp, mul_left_comm m, quot_mul_eq hm]
    rfl
  rw [he, primary_mul_unit (primaryUnit_isUnit z)]

lemma pair_fiber {X U : ℕ} {z : GaussianInt} (hz : z ∈ bigBox X U) (m : GaussianInt)
    (hm : m ∈ gDivisors z) : (m,z/m) ∈ (factors X U).filter (fun p => p.1*p.2 = z) := by
  have h0 := big_ne hz
  have hx := norm_box (mem_filter.mp hz).1
  have hm' := mem_gDivisors.mp hm
  have hb : ‖(m : ℂ)‖ ≤ 2 * X := (dvd_norm_le h0 hm'.2.2).trans hx
  have hc : ‖((z/m : GaussianInt) : ℂ)‖ ≤ 2 * X :=
    (dvd_norm_le h0 ⟨m, by rw [mul_comm, quot_mul_eq hm]⟩).trans hx
  have hmB : m ∈ box (2*X) := norm_mem_box (by push_cast; exact hb)
  have hnB : z/m ∈ box (2*X) := norm_mem_box (by push_cast; exact hc)
  refine mem_filter.mpr ⟨?_, quot_mul_eq hm⟩
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hmB,hm'.2.1,hb⟩,hnB⟩,?_⟩
  change m * (z/m) ∈ bigBox X U
  rwa [quot_mul_eq hm]

lemma fiber_sum {X U : ℕ} {z : GaussianInt} (hz : z ∈ bigBox X U)
    (F : GaussianInt → GaussianInt → ℂ) :
    (∑ p ∈ factors X U with p.1*p.2 = z, F p.1 p.2) = ∑ m ∈ gDivisors z, F m (z/m) := by
  have he : ∀ p ∈ (factors X U).filter (fun p => p.1 * p.2 = z),
      p.1 ∈ gDivisors z ∧ z / p.1 = p.2 := by
    intro p hp
    obtain ⟨ht,hz'⟩ := mem_filter.mp hp
    have hm := (mem_product.mp (mem_filter.mp ht).1).1
    have hm' := (mem_filter.mp hm).2.1
    have hd : p.1 ∈ gDivisors z :=
      mem_gDivisors.mpr ⟨big_ne hz, hm', p.2, hz'.symm⟩
    exact ⟨hd, mul_left_cancel₀ (isPrimary_ne_zero hm') ((quot_mul_eq hd).trans hz'.symm)⟩
  apply sum_bij' (fun p _ => p.1) (fun m _ => (m,z/m))
  · exact fun p hp => (he p hp).1
  · exact pair_fiber hz
  · intro p hp
    exact Prod.ext rfl (he p hp).2
  · intro m _
    rfl
  · intro p hp
    rw [(he p hp).2]

lemma divisor_sum (X U : ℕ) (F : GaussianInt → GaussianInt → ℂ) :
    (∑ z ∈ bigBox X U, ∑ m ∈ gDivisors z, F m (z/m)) =
      ∑ m ∈ bases X, ∑ n ∈ shortSet X U m, F m n := by
  have hmap : ∀ p ∈ factors X U, p.1*p.2 ∈ bigBox X U := fun _ hp => (mem_filter.mp hp).2
  calc
    _ = ∑ z ∈ bigBox X U, ∑ p ∈ factors X U with p.1*p.2 = z, F p.1 p.2 := by
      apply sum_congr rfl
      exact fun z hz => (fiber_sum hz F).symm
    _ = ∑ p ∈ factors X U, F p.1 p.2 := sum_fiberwise_of_maps_to
      (g := fun p : GPair => p.1*p.2) hmap _
    _ = _ := by
      rw [factors, sum_filter, sum_product]
      apply sum_congr rfl
      intro m _
      rw [shortSet, filter_filter, sum_filter]
      simp only [bigBox, mem_filter]

def lambdaC (n : GaussianInt) : ℂ := (gLambda (primary n) : ℂ)
def muC (m : GaussianInt) : ℂ := (gMu m : ℂ)
def vA (U : ℕ) (m : GaussianInt) : ℂ := (vaughanA U m : ℂ)
def vC (U : ℕ) (m : GaussianInt) : ℂ := (vaughanC U U m : ℂ)

def vShort (V : ℕ) (t : Bool) (c : GaussianInt → ℂ) (m n : GaussianInt) : ℂ :=
  if gnorm m ≤ V then c m * shortWeight t n else 0

def vLong (U : ℕ) (m n : GaussianInt) : ℂ :=
  if U < gnorm m ∧ U < gnorm n then vA U m * lambdaC n else 0

lemma vaughan_pointwise {X U : ℕ} (hU : 1 ≤ U) {z : GaussianInt} (hz : z ∈ bigBox X U) :
    lambdaC z =
      (∑ m ∈ gDivisors z, vShort U true muC m (z/m)) -
      (∑ m ∈ gDivisors z, vShort (U*U) false (vC U) m (z/m)) -
      (∑ m ∈ gDivisors z, vLong U m (z/m)) := by
  have h : U < gnorm (primary z) := by rw [gnorm_primary]; exact (mem_filter.mp hz).2
  have he := gaussian_vaughan_identity hU (isPrimary_primary (big_ne hz)) h h
  rw [gDivisors_primary] at he
  rw [lambdaC, he, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_sum, Complex.ofReal_sum, sum_filter, sum_filter, sum_filter]
  congr 1
  · congr 1
    · apply sum_congr rfl
      intro m hm
      by_cases hL : gnorm m ≤ U <;> simp [vShort, muC, shortWeight, primary_quot hm, gnorm_primary, hL]
    · apply sum_congr rfl
      intro m _
      by_cases hL : gnorm m ≤ U*U <;> simp [vShort, vC, shortWeight, hL]
  · apply sum_congr rfl
    intro m hm
    by_cases hL : U < gnorm m ∧ U < gnorm (z/m) <;>
      simp [vLong, vA, lambdaC, primary_quot hm, gnorm_primary, hL]

def divisorPhase (X U : ℕ) (α : ℂ) (F : GaussianInt → GaussianInt → ℂ) : ℂ :=
  ∑ z ∈ bigBox X U, (∑ m ∈ gDivisors z, F m (z/m)) * phase α (z^2)

def lambdaSum (X U : ℕ) (α : ℂ) : ℂ :=
  ∑ z ∈ bigBox X U, lambdaC z * phase α (z^2)

lemma vaughan_sum (X : ℕ) {U : ℕ} (hU : 1 ≤ U) (α : ℂ) :
    lambdaSum X U α =
      divisorPhase X U α (vShort U true muC) -
      divisorPhase X U α (vShort (U*U) false (vC U)) -
      divisorPhase X U α (vLong U) := by
  unfold lambdaSum divisorPhase
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro z hz
  rw [vaughan_pointwise hU hz, sub_mul, sub_mul]

lemma divisorPhase_pairs (X U : ℕ) (α : ℂ) (F : GaussianInt → GaussianInt → ℂ) :
    divisorPhase X U α F =
      ∑ m ∈ bases X, ∑ n ∈ shortSet X U m, F m n * phase α (m^2*n^2) := by
  rw [← divisor_sum X U (fun m n => F m n * phase α (m^2*n^2)), divisorPhase]
  apply sum_congr rfl
  intro z _
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro m hm
  rw [← mul_pow, quot_mul_eq hm]

lemma divisorPhase_short (X U V : ℕ) (α : ℂ) (t : Bool) (c : GaussianInt → ℂ) :
    divisorPhase X U α (vShort V t c) =
      ∑ m ∈ bases X with gnorm m ≤ V, c m * shortSum X U α t m := by
  rw [divisorPhase_pairs, sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases hm : gnorm m ≤ V
  · simp [vShort, hm, shortSum, Finset.mul_sum, mul_assoc]
  · simp [vShort, hm]

lemma divisorPhase_long (X U : ℕ) (α : ℂ) :
    divisorPhase X U α (vLong U) =
      bilinear X α ((bases X).filter fun m => U < gnorm m)
        ((box (2*X)).filter fun n => U < gnorm n) (vA U) lambdaC := by
  rw [divisorPhase_pairs, bilinear, sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases hm : U < gnorm m
  · rw [ite_eq_left hm, shortSet, filter_filter, sum_filter, sum_filter, Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    by_cases hn : U < gnorm n
    · have hmn : U < gnorm (m*n) := by
        rw [gnorm_mul]
        exact hn.trans_le (Nat.le_mul_of_pos_left _ (lt_of_le_of_lt (Nat.zero_le U) hm))
      by_cases hp : m*n ∈ box X
      · simp [vLong, hm, hn, hmn, hp, osc, mul_assoc]
      · simp [hp, osc]
    · simp [vLong, hn]
  · simp [vLong, hm]

end GaussianFive.Minor

end
end

section

noncomputable section
namespace GaussianFive.Minor
open Finset GaussianChen
open scoped Classical

variable {X U : ℕ} {B : ℝ} {α : ℂ} {a q m : GaussianInt}

def cut (B : ℝ) : ℕ := ⌊B^128⌋₊

lemma cut_pos (s : Scale X B) : 1 ≤ cut B :=
  Nat.le_floor (by simpa using (one_le_pow₀ s.one : 1 ≤ B^128))

lemma cut_short (s : Scale X B) (hm : gnorm m ≤ cut B * cut B) : ‖(m : ℂ)‖ ≤ B^128 := by
  have hb := s.pos
  have hc : (cut B : ℝ) ≤ B^128 := Nat.floor_le (by positivity)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← norm_sq]
  exact (show (gnorm m : ℝ) ≤ (cut B : ℝ)^2 by rw [sq]; exact_mod_cast hm).trans
    (pow_le_pow_left₀ (by positivity) hc 2)

lemma cut_long (s : Scale X B) (hm : cut B < gnorm m) : B^64 ≤ ‖(m : ℂ)‖ := by
  have hb := s.pos
  have he : B^128 ≤ (gnorm m : ℝ) := by
    refine (Nat.lt_floor_add_one (B^128)).le.trans ?_
    change (cut B : ℝ) + 1 ≤ (gnorm m : ℝ)
    exact_mod_cast (show cut B + 1 ≤ gnorm m from hm)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← norm_sq, ← pow_mul, show 64 * 2 = 128 by norm_num]
  exact he

lemma tau_two_ge_gTau (hm : m ≠ 0) : gTau m ≤ tau 2 m := by
  have _ := factor_finite 2 hm
  let f : ↥(gDivisors m) → {u : Fin 2 → GaussianInt // ∏ i, u i = m} :=
    fun d => ⟨![d.val, m / d.val], by
      simp [Fin.prod_univ_succ, quot_mul_eq d.property]⟩
  have hf : Function.Injective f := by
    intro u v he
    exact Subtype.ext (congrFun (congrArg Subtype.val he) 0)
  have hu := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_eq_fintype_card, tau, gTau] using hu

lemma mu_bound (s : Scale X B) (m : GaussianInt) : ‖muC m‖ ≤ B := by
  unfold muC gMu
  split_ifs
  · simpa using s.one
  · simpa using s.pos.le

lemma vC_bound (s : Scale X B) (hm : m ∈ box (2*X)) (hm0 : m ≠ 0) :
    ‖vC U m‖ ≤ B := by
  rw [vC, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_vaughanC_le U U hm0).trans (s.log_short (gnorm_box hm))

lemma vA_bound (hm : m ≠ 0) : ‖vA U m‖ ≤ tau 2 m := by
  rw [vA, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_vaughanA_le U m).trans (Nat.cast_le.mpr (tau_two_ge_gTau hm))

lemma lambda_bound (s : Scale X B) (hm : m ∈ box (2*X)) : ‖lambdaC m‖ ≤ B := by
  rw [lambdaC, Complex.norm_real, Real.norm_of_nonneg (gLambda_nonneg _)]
  by_cases h0 : primary m = 0
  · rw [h0, gLambda_zero]
    exact s.pos.le
  have hh := gLambda_le_log_gnorm h0
  rw [gnorm_primary] at hh
  exact hh.trans (s.log_short (gnorm_box hm))

lemma short_divisor (s : Scale X B) (h : MinorArc X B α a q)
    {V : ℕ} (hV : V ≤ cut B * cut B) (t : Bool) (c : GaussianInt → ℂ)
    (hc : ∀ m ∈ bases X, ‖c m‖ ≤ B) :
    ‖divisorPhase X (cut B) α (vShort V t c)‖ * B^3 ≤ 144 * (X : ℝ)^2 := by
  rw [divisorPhase_short]
  refine type_one s h ?_ ?_ _ _
  · intro m hm
    obtain ⟨hm',hgn⟩ := mem_filter.mp hm
    exact ⟨isPrimary_ne_zero (mem_filter.mp hm').2.1, cut_short s (hgn.trans hV)⟩
  · intro m hm
    exact hc m (mem_filter.mp hm).1

lemma long_divisor (s : Scale X B) (h : MinorArc X B α a q) :
    ‖divisorPhase X (cut B) α (vLong (cut B))‖ * B^3 ≤ 64 * (X : ℝ)^2 := by
  rw [divisorPhase_long]
  apply type_two s h
  · intro m hm
    obtain ⟨hb,hg⟩ := mem_filter.mp hm
    exact ⟨cut_long s hg, (mem_filter.mp hb).2.2⟩
  · intro n hn
    exact cut_long s (mem_filter.mp hn).2
  · intro m hm
    have hp := (mem_filter.mp (mem_filter.mp hm).1).2.1
    exact vA_bound (isPrimary_ne_zero hp)
  · intro n hn
    exact lambda_bound s (mem_filter.mp hn).1

lemma lambda_sum_bound (s : Scale X B) (h : MinorArc X B α a q) :
    ‖lambdaSum X (cut B) α‖ * B^3 ≤ 352 * (X : ℝ)^2 := by
  have hU := cut_pos s
  have hb := s.pos
  have h1 := short_divisor s h (Nat.le_mul_of_pos_left (cut B) hU) true muC
    (fun m _ => mu_bound s m)
  have h2 := short_divisor s h (le_refl (cut B * cut B)) false (vC (cut B))
    (fun m hm => vC_bound s (mem_filter.mp hm).1 (isPrimary_ne_zero (mem_filter.mp hm).2.1))
  have h3 := long_divisor s h
  rw [vaughan_sum X hU]
  refine (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add_left (norm_sub_le _ _) _)) (by positivity : 0 ≤ B^3)).trans ?_
  linarith

end GaussianFive.Minor

end
end

section

noncomputable section
namespace GaussianFive.Minor
open Finset GaussianChen
open scoped Classical

variable {X U : ℕ} {B : ℝ} {α : ℂ} {a q z : GaussianInt}

lemma odd_prime (hz : Prime z) (hg : 2 < gnorm z) : Odd (z.re + z.im) := by
  by_contra h
  have he : Even (z.re + z.im) := Int.not_odd_iff_even.mp h
  obtain ⟨k,hk⟩ := he
  let u : GaussianInt := ⟨k, k - z.re⟩
  have hzu : z = gOnePlusI * u := by
    apply Zsqrtd.ext <;> simp [gOnePlusI,u]
    linarith
  have hu := (hz.irreducible.isUnit_or_isUnit hzu).resolve_left isPrimaryPrime_gOnePlusI.2.not_isUnit
  rw [hzu, gnorm_mul, gnorm_gOnePlusI, gnorm_unit hu] at hg
  omega

lemma lambda_prime (hz : Prime z) : lambdaC z = (Real.log (‖(z : ℂ)‖^2) : ℂ) := by
  rw [lambdaC, gLambda_prime (isPrimaryPrime_primary hz), gnorm_primary, norm_sq]

lemma lambda_support (hl : lambdaC z ≠ 0) (hn : ¬Prime z) :
    ∃ p : GaussianInt, ∃ k : ℕ, Prime p ∧ 2 ≤ k ∧ Associated (p^k) z := by
  have hg : gLambda (primary z) ≠ 0 := fun ht => hl (by rw [lambdaC, ht, Complex.ofReal_zero])
  unfold gLambda at hg
  obtain ⟨p,hp,hp'⟩ := exists_ne_zero_of_sum_ne_zero hg
  obtain ⟨hz',hprime,hdvd⟩ := mem_gPrimeFactors.mp hp
  have he : primary z = primary (p ^ gVal (primary z) p) := by
    by_contra he
    simp [he] at hp'
  have ha := associated_iff_primary_eq.mpr he.symm
  have h1 := (gVal_pos_iff hz' hprime.2).mpr hdvd
  have h2 : 2 ≤ gVal (primary z) p := by
    by_contra! hk
    have hke : gVal (primary z) p = 1 := by omega
    rw [hke, pow_one] at ha
    exact hn (ha.prime_iff.mp hprime.2)
  exact ⟨p, _, hprime.2, h2, ha⟩

def roots (X : ℕ) : Finset GaussianInt :=
  (box ⌊Real.sqrt (2 * (X : ℝ))⌋₊).filter (fun z => ‖(z : ℂ)‖ ≤ Real.sqrt (2 * (X : ℝ)))

def powers (X : ℕ) : Finset GaussianInt :=
  ((roots X ×ˢ range (Nat.log 2 (16*X^2)+1)) ×ˢ gUnits).image
    (fun t => t.1.1 ^ t.1.2 * t.2)

lemma lambda_power_mem (hz : z ∈ box X) (hl : lambdaC z ≠ 0) (hn : ¬Prime z) :
    z ∈ powers X := by
  obtain ⟨p,k,hp,hk,ha⟩ := lambda_support hl hn
  have he : gnorm z = gnorm p ^ k := by
    rw [← gnorm_primary z, ← associated_iff_primary_eq.mp ha, gnorm_primary, gnorm_pow]
  have hg : gnorm z ≤ 16 * X^2 := gnorm_box (box_mono (by omega : X ≤ 2*X) hz)
  have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two hp
  have hu : 2^k ≤ 16 * X^2 := (Nat.pow_le_pow_left h2 k).trans (he ▸ hg)
  have hr : k ∈ range (Nat.log 2 (16*X^2)+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hu))
  have hroot : ‖(p : ℂ)‖ ≤ Real.sqrt (2 * (X : ℝ)) := by
    have hh : gnorm p ^ 2 ≤ gnorm z := by
      rw [he]
      exact Nat.pow_le_pow_right (by omega) hk
    have hs : (gnorm p : ℝ) ≤ ‖(z : ℂ)‖ := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [← norm_sq]
      exact_mod_cast hh
    rw [Real.le_sqrt (by positivity) (by positivity), ← norm_sq]
    exact hs.trans (norm_box hz)
  have hpR : p ∈ roots X := mem_filter.mpr ⟨box_of_norm hroot, hroot⟩
  obtain ⟨u,hu⟩ := ha
  exact mem_image.mpr ⟨((p,k),u), mem_product.mpr
    ⟨mem_product.mpr ⟨hpR,hr⟩, (mem_gUnits_iff _).mpr u.isUnit⟩, hu⟩

lemma roots_card (s : Scale X B) : ((roots X).card : ℝ) ≤ 18 * X := by
  have hx : 1 ≤ Real.sqrt (2 * (X : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [s.xone]
  have ht := card_disc hx (u := roots X) (fun _ hz => (mem_filter.mp hz).2)
  rw [Real.sq_sqrt (by positivity)] at ht
  linarith

lemma powers_card (s : Scale X B) : ((powers X).card : ℝ) ≤ 72 * X * B := by
  have hx : 0 < X := by exact_mod_cast s.xpos
  have hr : ((Nat.log 2 (16*X^2)+1 : ℕ) : ℝ) ≤ B := by
    apply s.levels (by positivity)
    push_cast
    exact s.xpow (by norm_num) (by norm_num)
  have hc : (powers X).card ≤ (roots X).card * (Nat.log 2 (16*X^2)+1) * 4 := by
    unfold powers
    refine card_image_le.trans ?_
    rw [card_product, card_product, card_range, card_gUnits]
  have hc' : ((powers X).card : ℝ) ≤
      ((roots X).card : ℝ) * ((Nat.log 2 (16*X^2)+1 : ℕ) : ℝ) * 4 := by exact_mod_cast hc
  exact hc'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul (roots_card s) hr
    (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 4)).trans (le_of_eq (by ring)))

def small (X U : ℕ) : Finset GaussianInt := (primeBox X).filter fun z => gnorm z ≤ U
def extra (X U : ℕ) : Finset GaussianInt :=
  (bigBox X U).filter fun z => ¬Prime z ∧ lambdaC z ≠ 0

def weighted (u : Finset GaussianInt) (α : ℂ) : ℂ := ∑ z ∈ u, lambdaC z * phase α (z^2)

lemma small_card (s : Scale X B) : ((small X (cut B)).card : ℝ) ≤ 9 * B^128 := by
  have hb := s.pos
  have hh : ∀ z ∈ small X (cut B), ‖(z : ℂ)‖ ≤ B^64 := by
    intro z hz
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [← norm_sq, ← pow_mul, show 64*2=128 by norm_num]
    have ht : (cut B : ℝ) ≤ B^128 := Nat.floor_le (by positivity)
    exact (Nat.cast_le.mpr (mem_filter.mp hz).2).trans ht
  have ht := card_disc (one_le_pow₀ s.one) hh
  rwa [← pow_mul, show 64*2=128 by norm_num] at ht

lemma extra_card (s : Scale X B) (U : ℕ) : ((extra X U).card : ℝ) ≤ 72 * X * B := by
  have hs : extra X U ⊆ powers X := by
    intro z hz
    obtain ⟨ht,hn,hl⟩ := mem_filter.mp hz
    exact lambda_power_mem (mem_filter.mp ht).1 hl hn
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (powers_card s)

lemma cut_two (s : Scale X B) : 2 ≤ cut B := by
  have ht := s.const_pow (by norm_num : (2 : ℝ) ≤ 1000000) (by norm_num : 0 < 128)
  exact Nat.le_floor (by simpa using ht)

lemma big_prime_eq (hU : 2 ≤ U) (X : ℕ) :
    (primeBox X).filter (fun z => U < gnorm z) = (bigBox X U).filter Prime := by
  ext z
  simp only [primeBox, bigBox, mem_filter]
  constructor
  · rintro ⟨⟨hx,hp,_⟩,hu⟩
    exact ⟨⟨hx,hu⟩,hp⟩
  · rintro ⟨⟨hx,hu⟩,hp⟩
    exact ⟨⟨hx,hp,odd_prime hp (hU.trans_lt hu)⟩,hu⟩

lemma prime_split (hU : 2 ≤ U) (X : ℕ) (α : ℂ) :
    primeSum X α = (lambdaSum X U α - weighted (extra X U) α) + weighted (small X U) α := by
  let F := fun z : GaussianInt => lambdaC z * phase α (z^2)
  have hp : primeSum X α = ∑ z ∈ primeBox X, F z := by
    apply sum_congr rfl
    intro z hz
    have hz' := (mem_filter.mp hz).2.1
    simp only [F, lambda_prime hz']
  have he : (∑ z ∈ extra X U, F z) = ∑ z ∈ bigBox X U with ¬ Prime z, F z := by
    apply sum_subset
    · intro z hz
      obtain ⟨hb,hn,_⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hb,hn⟩
    · intro z hz hn
      obtain ⟨hb,hp'⟩ := mem_filter.mp hz
      have hl : lambdaC z = 0 := by
        by_contra hl
        exact hn (mem_filter.mpr ⟨hb,hp',hl⟩)
      simp [F,hl]
  have ht := sum_filter_add_sum_filter_not (primeBox X) (fun z => U < gnorm z) F
  simp only [not_lt, big_prime_eq hU X] at ht
  have hl := sum_filter_add_sum_filter_not (bigBox X U) Prime F
  rw [← he] at hl
  rw [hp, ← ht]
  change _ = ((∑ z ∈ bigBox X U, F z) - ∑ z ∈ extra X U, F z) + _
  rw [← hl, add_sub_cancel_right]
  rfl

end GaussianFive.Minor

end
end

section

noncomputable section
namespace GaussianFive.Minor
open Finset GaussianChen Filter
open scoped Classical

variable {X : ℕ} {B : ℝ} {α : ℂ} {a q : GaussianInt}

lemma weighted_bound (s : Scale X B) {u : Finset GaussianInt} (hu : u ⊆ box X) :
    ‖weighted u α‖ ≤ (u.card : ℝ) * B := by
  have ht : ∀ z ∈ u, ‖lambdaC z * phase α (z^2)‖ ≤ B := by
    intro z hz
    rw [norm_mul, phase_norm, mul_one]
    exact lambda_bound s (box_mono (by omega : X ≤ 2*X) (hu hz))
  have he := sum_le_card_nsmul _ _ _ ht
  rw [nsmul_eq_mul] at he
  exact (norm_sum_le _ _).trans he

lemma small_bound (s : Scale X B) :
    ‖weighted (small X (cut B)) α‖ * B^3 ≤ 9 * (X : ℝ)^2 := by
  have hb := s.pos
  have hs : small X (cut B) ⊆ box X :=
    fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).1
  have hu := (weighted_bound (α := α) s hs).trans (mul_le_mul_of_nonneg_right (small_card s) hb.le)
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ B^3)).trans ?_
  have h1 := ((s.pow_le (by norm_num : 132 ≤ 2048)).trans s.xlarge).trans
    (le_self_pow₀ s.xone (show (2 : ℕ) ≠ 0 by norm_num))
  convert mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 9) using 1
  ring

lemma extra_bound (s : Scale X B) :
    ‖weighted (extra X (cut B)) α‖ * B^3 ≤ 72 * (X : ℝ)^2 := by
  have hb := s.pos
  have hs : extra X (cut B) ⊆ box X :=
    fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).1
  have hu := (weighted_bound (α := α) s hs).trans
    (mul_le_mul_of_nonneg_right (extra_card s _) hb.le)
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ B^3)).trans ?_
  have h1 := (s.pow_le (by norm_num : 5 ≤ 2048)).trans s.xlarge
  convert mul_le_mul_of_nonneg_left h1 (show 0 ≤ 72 * (X : ℝ) by positivity) using 1 <;> ring

lemma prime_bound (s : Scale X B) (h : MinorArc X B α a q) :
    ‖primeSum X α‖ * B^3 ≤ 433 * (X : ℝ)^2 := by
  have hb := s.pos
  rw [prime_split (cut_two s)]
  refine (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add_left (norm_sub_le _ _) _)) (by positivity : 0 ≤ B^3)).trans ?_
  linarith [small_bound (α := α) s, extra_bound (α := α) s, lambda_sum_bound s h]

lemma scale_tau (j : ℕ) (hj : 1 ≤ j) (hk : j*j-1 < 50) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℝ, 2 ≤ Y → Y ≤ (X : ℝ)^8 →
      ∀ u : Finset GaussianInt, (∀ r ∈ u, r ≠ 0 ∧ ‖(r : ℂ)‖ ≤ Y) →
        ∑ r ∈ u, (tau j r : ℝ)^2 ≤ (Real.log X)^50 * Y^2 := by
  obtain ⟨C,hC,ht⟩ := tau_second j hj
  let k := j*j-1
  filter_upwards [eventually_ge_atTop (2 : ℕ), log_large 1, log_large (C * 9^k)] with X hX hL hC'
  intro Y hY hu u hs
  have hx : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog : Real.log (2*Y) ≤ 9 * Real.log X := by
    have he : 2*Y ≤ (X : ℝ)^9 := by
      rw [show 9 = 8+1 by rfl, pow_succ']
      exact mul_le_mul hx hu (by linarith) (by positivity)
    have hh := Real.log_le_log (by linarith : 0 < 2 * Y) he
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  have h0 : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hl0 : 0 ≤ Real.log X := by linarith
  refine (ht Y hY u hs).trans ?_
  calc
    C * Y^2 * Real.log (2 * Y)^k ≤ C * Y^2 * (9 * Real.log X)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hlog k) (by positivity)
    _ = C * 9^k * (Real.log X)^k * Y^2 := by rw [mul_pow 9]; ring
    _ ≤ Real.log X * (Real.log X)^k * Y^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hk) (by positivity)

lemma scale_eventual : ∀ᶠ X : ℕ in atTop, Scale X ((Real.log X)^50) := by
  filter_upwards [log_large 1000000, log_power_small 1 (50*2048),
    scale_tau 2 (by norm_num) (by norm_num), scale_tau 3 (by norm_num) (by norm_num)]
    with X hl hx ht hu
  have h1 : 1 ≤ Real.log X := by linarith
  have hp : 0 ≤ Real.log X := by linarith
  refine ⟨hl.trans (le_self_pow₀ h1 (by norm_num)), ?_, ?_, ?_⟩
  · rw [← pow_mul]
    rwa [one_mul] at hx
  · have h2 : 100 * Real.log X ≤ (Real.log X)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) hp
    exact h2.trans (pow_le_pow_right₀ h1 (by norm_num))
  · rintro j (rfl|rfl)
    · exact ht
    · exact hu

lemma minor_fixed : MinorEstimate (50 * 1024) 433 := by
  unfold MinorEstimate
  filter_upwards [scale_eventual, log_large 1] with X s hl
  intro α hm
  have hb : 0 < Real.log X := by linarith
  have he : ¬ ∃ a q : GaussianInt, q ≠ 0 ∧ IsCoprime a q ∧
      ‖(q : ℂ)‖ ≤ ((Real.log X)^50)^1024 ∧
      ‖α - (a : ℂ)/q‖ ≤ ((Real.log X)^50)^1024 / (X : ℝ)^2 := by
    rw [← pow_mul]
    exact hm
  refine Exists.elim (s.approx he) (fun a ha => Exists.elim ha (fun q h => ?_))
  rw [le_div_iff₀ (by positivity)]
  have hp := prime_bound s h
  rw [← pow_mul] at hp
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by norm_num : 40 ≤ 50*3))
    (norm_nonneg _)).trans hp

end GaussianFive.Minor

namespace GaussianFive

theorem minor_estimate : ∃ (A : ℕ) (K : ℝ), 1 ≤ A ∧ 0 < K ∧ MinorEstimate A K :=
  ⟨50*1024, 433, by norm_num, by norm_num, Minor.minor_fixed⟩

end GaussianFive

end
end
