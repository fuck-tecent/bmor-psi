import Conjectures.Erdos.P838.BandBudget
import Conjectures.Erdos.P838.BandThin

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

theorem floor_bin_dist {a b lo w : ℝ} (hw : 0 < w) (ha : lo ≤ a) (hb : lo ≤ b)
    (he : ⌊(a-lo)/w⌋₊ = ⌊(b-lo)/w⌋₊) : |b-a| < w := by
  have hlA := Nat.floor_le (div_nonneg (sub_nonneg.mpr ha) hw.le)
  have hlB := Nat.floor_le (div_nonneg (sub_nonneg.mpr hb) hw.le)
  have huA := Nat.lt_floor_add_one ((a-lo)/w)
  have huB := Nat.lt_floor_add_one ((b-lo)/w)
  rw [he] at hlA huA
  have hA : (a-lo)/w - (b-lo)/w < 1 := by linarith
  have hB : (b-lo)/w - (a-lo)/w < 1 := by linarith
  rw [← sub_div] at hA hB
  exact abs_lt.mpr ⟨by linarith [(div_lt_iff₀ hw).mp hA], by linarith [(div_lt_iff₀ hw).mp hB]⟩

theorem exists_close_subset {α : Type*} (S : Finset α) (F : α → ℝ) (lo w : ℝ)
    (hw : 0 < w) {k : ℕ} (hk : 0 < k)
    (hS : ∀ a ∈ S, lo ≤ F a ∧ (F a-lo)/w < k) :
    ∃ T ⊆ S, S.card ≤ k * T.card ∧ ∀ a ∈ T, ∀ b ∈ T, |F b - F a| ≤ w := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let f : α → Fin k := fun a =>
    if h : ⌊(F a-lo)/w⌋₊ < k then ⟨⌊(F a-lo)/w⌋₊, h⟩ else ⟨0, hk⟩
  have hf : ∀ a ∈ S, (f a).val = ⌊(F a-lo)/w⌋₊ := by
    intro a ha
    have h := (Nat.floor_lt (div_nonneg (sub_nonneg.mpr (hS a ha).1) hw.le)).mpr (hS a ha).2
    simp [f, h]
  obtain ⟨c, hc⟩ := exists_large_color S f
  let T := S.filter (fun a => f a = c)
  have hCard : S.card ≤ k * T.card := by
    rw [Fintype.card_fin] at hc
    dsimp [T]
    convert hc using 3
    ext a
    simp
  refine ⟨T, filter_subset _ _, hCard, ?_⟩
  intro a ha b hb
  obtain ⟨haS, haC⟩ := mem_filter.mp ha
  obtain ⟨hbS, hbC⟩ := mem_filter.mp hb
  have h := congrArg Fin.val (haC.trans hbC.symm)
  rw [hf a haS, hf b hbS] at h
  exact (floor_bin_dist hw (hS a haS).1 (hS b hbS).1 h).le

def binCount (s w : ℝ) : ℕ := ⌈s/w⌉₊ + 3

theorem exists_next_width {P S : Finset Pt} (hSP : S ⊆ P) (hS : S.Nonempty)
    {u v w s : ℝ} (huv : u ≤ v) (hstep : v - u ≤ s) (hw : 0 < w)
    (hu : PathWidth P S u w) :
    ∃ T ⊆ S, S.card ≤ binCount s w * T.card ∧ PathWidth P T v w := by
  obtain ⟨p, hp⟩ := hS
  let lo := pathX P p u - w
  refine exists_close_subset S (fun a => pathX P a v) lo w hw
    (by unfold binCount; omega) (fun a ha => ?_)
  have h₁ := (abs_le.mp (hu p hp a ha)).1
  have h₂ := (abs_le.mp (hu p hp a ha)).2
  have h₃ := pathX_mono (hSP ha) huv
  have h₄ := pathX_add_bound (hSP ha) huv
  have hl : lo ≤ pathX P a v := by dsimp [lo]; linarith
  have hh : (pathX P a v - lo) / w ≤ s/w + 2 := by
    apply (div_le_iff₀ hw).mpr
    rw [add_mul, div_mul_cancel₀ _ hw.ne']
    dsimp [lo]
    linarith
  refine ⟨hl, hh.trans_lt ?_⟩
  have hceil := Nat.le_ceil (s/w)
  unfold binCount
  push_cast
  linarith

theorem PathWidth.mono {P S T : Finset Pt} {u w : ℝ} (hTS : T ⊆ S)
    (h : PathWidth P S u w) : PathWidth P T u w :=
  fun a ha b hb => h a (hTS ha) b (hTS hb)

theorem exists_width_all {P S : Finset Pt} (hSP : S ⊆ P) (hS : S.Nonempty)
    {w s : ℝ} (hw : 0 < w) (u : ℕ → ℝ) (h₀ : u 0 = 0)
    (hu : Monotone u) (hstep : ∀ r, u (r+1) - u r ≤ s) (n : ℕ) :
    ∃ T ⊆ S, S.card ≤ (binCount s w)^n * T.card ∧
      ∀ r ≤ n, PathWidth P T (u r) w := by
  induction n with
  | zero =>
    refine ⟨S, Subset.rfl, by simp, ?_⟩
    intro r hr a ha b hb
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
    rw [h₀, pathX_zero (hSP ha), pathX_zero (hSP hb), sub_self, abs_zero]
    exact hw.le
  | succ n ih =>
    obtain ⟨T, hTS, hTCard, hT⟩ := ih
    have hTNonempty : T.Nonempty := by
      refine card_pos.mp (Nat.pos_of_ne_zero ?_)
      intro ht
      rw [ht, mul_zero] at hTCard
      exact (card_pos.mpr hS).not_ge hTCard
    obtain ⟨U, hUT, hUCard, hU⟩ := exists_next_width (hTS.trans hSP) hTNonempty
      (hu (Nat.le_succ n)) (hstep n) hw (hT n le_rfl)
    refine ⟨U, hUT.trans hTS, ?_, fun r hr => ?_⟩
    · rw [pow_succ, mul_assoc]
      exact hTCard.trans (Nat.mul_le_mul_left _ hUCard)
    · rcases eq_or_lt_of_le hr with rfl | h
      · exact hU
      · exact (hT r (Nat.le_of_lt_succ h)).mono hUT

end Erdos838
