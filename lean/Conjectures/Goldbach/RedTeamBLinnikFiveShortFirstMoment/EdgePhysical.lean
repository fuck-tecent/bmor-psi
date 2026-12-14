import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.WrapPair
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.EdgeCarry
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineSites

/-! A single useful edge bounds an ordered five-power sum from below. -/

noncomputable section
open Finset
open GBLin.Fiber (primeSite primeAt shifts)
open scoped BigOperators Classical
namespace Five.Line

private lemma exponent_step {α : Type} {I : Finset α} {m L : ℕ}
    (k : ℕ) (u : α → ℕ) (hu : Function.Injective u)
    (hb : ∀ i ∈ I, u i ∈ Icc 1 L) (hc : m ≤ I.card)
    {f : α → ℝ} {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j)
    (hf : ∀ i ∈ I, (m:ℝ)^k * f i ≤ g (u i)) :
    (m:ℝ)^(k+1) * (𝔼 i ∈ I, f i) ≤ ∑ j ∈ Icc 1 L, g j := by
  have hsub : I.image u ⊆ Icc 1 L := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hb i hi
  rw [pow_succ', mul_assoc, mul_expect I f]
  calc
    _ ≤ (m:ℝ) * (𝔼 i ∈ I, g (u i)) :=
      mul_le_mul_of_nonneg_left (expect_le_expect hf) (by positivity)
    _ ≤ (I.card:ℝ) * (𝔼 i ∈ I, g (u i)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (expect_nonneg fun _ _ => hg _)
    _ = ∑ j ∈ I.image u, g j := by rw [card_mul_expect, sum_image hu.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg _

private def idx {d m : ℕ} (a : Fin d) (i : Fin m) := a.val + 1 + d*i.val

private lemma idx_mem {d m L : ℕ} (hl : d*m ≤ L) (a : Fin d) (i : Fin m) :
    idx a i ∈ Icc 1 L := by
  have h := Nat.mul_le_mul_left d (show i.val + 1 ≤ m from i.isLt)
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [mem_Icc]
  unfold idx
  omega

private lemma idx_inj {d m : ℕ} (a : Fin d) : Function.Injective (@idx d m a) := by
  intro i j h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt a.isLt) (Nat.add_left_cancel h))

private lemma succ_mem {Q d m L : ℕ} (hl : d*m ≤ L)
    (x : ZMod Q) (e : ℕ) (he : e ∈ slice Q (d*m) x) : e+1 ∈ Icc 1 L := by
  have h := mem_range.mp (mem_filter.mp he).1
  exact mem_Icc.mpr ⟨Nat.succ_pos _, le_trans h hl⟩

private def edgeSum {d m : ℕ} (a b c : Fin d) (i k l : Fin m) (e f : ℕ) : ℕ :=
  2^(idx a i) + 2^(idx b k) + 2^(idx c l) + 2^(e+1) + 2^(f+1)

private lemma edgeSum_le {Q d m L : ℕ} (hl : d*m ≤ L)
    (a b c : Fin d) (i k l : Fin m) {x y : ZMod Q} {e f : ℕ}
    (he : e ∈ slice Q (d*m) x) (hf : f ∈ slice Q (d*m) y) :
    edgeSum a b c i k l e f ≤ 5 * 2^L := by
  have h (j : ℕ) (hj : j ∈ Icc 1 L) : (2:ℕ)^j ≤ 2^L :=
    Nat.pow_le_pow_right (by decide) (mem_Icc.mp hj).2
  have ha := h _ (idx_mem hl a i)
  have hb := h _ (idx_mem hl b k)
  have hc := h _ (idx_mem hl c l)
  have hx := h _ (succ_mem hl x e he)
  have hy := h _ (succ_mem hl y f hf)
  unfold edgeSum
  omega

private lemma edge_nonneg (n : ℕ) : 0 ≤ Five.rep n :=
  sum_nonneg fun _ _ => mul_nonneg (GBLin.pw_nonneg _) (GBLin.pw_nonneg _)

private lemma edge_total {Q d m L : ℕ} (n : ℕ) (hl : d*m ≤ L)
    (a b c : Fin d) (x y : ZMod Q)
    (hx : m ≤ (slice Q (d*m) x).card) (hy : m ≤ (slice Q (d*m) y).card) :
    (m:ℝ)^5 * (𝔼 i : Fin m, 𝔼 k : Fin m, 𝔼 l : Fin m,
      𝔼 e ∈ slice Q (d*m) x, 𝔼 f ∈ slice Q (d*m) y,
        Five.rep (n - edgeSum a b c i k l e f)) ≤ Five.total n L := by
  have hm : m ≤ (univ : Finset (Fin m)).card := by simp
  have hs : Function.Injective (fun i : ℕ => i+1) := Nat.succ_injective
  unfold Five.total
  refine exponent_step 4 _ (idx_inj a) (fun i _ => idx_mem hl a i) hm ?_ ?_
  · exact fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => edge_nonneg _
  intro i _
  refine exponent_step 3 _ (idx_inj b) (fun k _ => idx_mem hl b k) hm ?_ ?_
  · exact fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => edge_nonneg _
  intro k _
  refine exponent_step 2 _ (idx_inj c) (fun l _ => idx_mem hl c l) hm ?_ ?_
  · exact fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => edge_nonneg _
  intro l _
  refine exponent_step 1 _ hs (succ_mem hl x) hx ?_ ?_
  · exact fun _ => sum_nonneg fun _ _ => edge_nonneg _
  intro e _
  refine exponent_step 0 _ hs (succ_mem hl y) hy (fun _ => edge_nonneg _) ?_
  intro f _
  rw [pow_zero, one_mul]
  exact le_rfl

private lemma pair_cost {n Q T L s : ℕ} [NeZero Q] [NeZero T]
    (ho : Odd Q) (hN : 2*Q*T ≤ n) (hs : 5*2^L < n)
    (hcost : 2 * ((n - 2*Q*T : ℕ) + 5*2^L + 1 : ℝ) * (Real.log n)^2 ≤
        0.0005 * (T:ℝ))
    (x y : ZMod Q) (r : ZMod T) (e f : ℕ)
    (hsmall : s ≤ 5*2^L)
    (h : ∀ t, (arg Q T x e t : ZMod (2*Q*T)) + arg Q T y f (r - t) + s =
      (n : ZMod (2*Q*T))) :
    (T:ℝ) * (𝔼 t : ZMod T, primeAt (2*Q) (2*Q*T) (arg Q T x e t) *
        primeAt (2*Q) (2*Q*T) (arg Q T y f (r - t))) ≤
      Five.rep (n-s) + 0.0005 * (T:ℝ) := by
  have hw := Five.wrap_pair (M := 2*Q) (T := T) rfl hN (hsmall.trans_lt hs)
    (arg Q T x e) (fun t => arg Q T y f (r - t)) (arg_lt ho x e)
    (fun t => arg_lt ho y f (r - t)) (arg_inj x e) h
  have hs' : (s:ℝ) ≤ 5*2^L := by exact_mod_cast hsmall
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne T : (T:ℝ) ≠ 0)]
  refine hw.trans (add_le_add le_rfl (le_trans ?_ hcost))
  gcongr

private lemma signal_pair {n Q T L : ℕ} [NeZero Q] [NeZero T]
    (ho : Odd Q) (hN : 2*Q*T ≤ n) (hs : 5*2^L < n)
    (hcost : 2 * ((n - 2*Q*T : ℕ) + 5*2^L + 1 : ℝ) * (Real.log n)^2 ≤
        0.0005 * (T:ℝ))
    (x y : ZMod Q) (r : ZMod T) (l : ℕ)
    (hx : (slice Q l x).Nonempty) (hy : (slice Q l y).Nonempty)
    (s : ℕ → ℕ → ℕ)
    (hsmall : ∀ e ∈ slice Q l x, ∀ f ∈ slice Q l y, s e f ≤ 5*2^L)
    (h : ∀ e f t, (arg Q T x e t : ZMod (2*Q*T)) + arg Q T y f (r - t) + s e f =
      (n : ZMod (2*Q*T))) :
    (T:ℝ) * (𝔼 t : ZMod T, signal Q T l x t * signal Q T l y (r - t)) ≤
      (𝔼 e ∈ slice Q l x, 𝔼 f ∈ slice Q l y, Five.rep (n-s e f)) + 0.0005 * (T:ℝ) := by
  have hb := expect_le_expect fun e he => expect_le_expect fun f hf =>
    pair_cost ho hN hs hcost x y r e f (hsmall e he f hf) (h e f)
  simp_rw [expect_add_distrib, expect_const hy, expect_const hx, ← mul_expect] at hb
  refine le_trans ?_ hb
  unfold signal buffer
  simp_rw [expect_mul_expect]
  rw [expect_comm]
  apply le_of_eq
  congr 1
  refine expect_congr rfl fun e _ => ?_
  rw [expect_comm]
  rfl

theorem edge_physical (n Q T d m L : ℕ) [NeZero Q] [NeZero T] [NeZero d] [NeZero m]
    (ho : Odd Q) (hpow : 2^d ≡ 1 [MOD Q]) (hr : Ready Q T d m)
    (he : Even n) (hN : 2*Q*T ≤ n) (hl : d*m ≤ L) (hs : 5*2^L < n)
    (hcost : 2 * ((n - 2*Q*T : ℕ) + 5*2^L + 1 : ℝ) * (Real.log n)^2 ≤
        0.0005 * (T:ℝ)) :
    0.0005 * (T:ℝ) * (m:ℝ)^5 ≤ Five.total n L := by
  obtain ⟨x, y, a, b, c, hxy, hx, hy, hm⟩ := hr ((n/2:ℕ) : ZMod Q)
  obtain ⟨z, hz⟩ := carry (m := m) (T := T) ho he hpow hxy
  have hcx := le_card hpow x hx m
  have hcy := le_card hpow y hy m
  have hnx := card_pos.mp ((NeZero.pos m).trans_le hcx)
  have hny := card_pos.mp ((NeZero.pos m).trans_le hcy)
  let V := shifts T (2*Q) d m
  have hb := expect_le_expect fun i (_ : i ∈ univ) =>
    expect_le_expect fun k (_ : k ∈ univ) =>
    expect_le_expect fun l (_ : l ∈ univ) =>
    signal_pair ho hN hs hcost x y (z - V a i - V b k - V c l) (d*m) hnx hny
      (edgeSum a b c i k l) (fun _ h₁ _ h₂ => edgeSum_le hl a b c i k l h₁ h₂)
      (hz i k l)
  simp_rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at hb
  have ht : 0.001 * (T:ℝ) ≤ (T:ℝ) * middle Q T d m x y a b c z := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hm z) (by positivity)
  have hu := ht.trans hb
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (edge_total n hl a b c x y hcx hcy)
  linarith only [hu]

end Five.Line
