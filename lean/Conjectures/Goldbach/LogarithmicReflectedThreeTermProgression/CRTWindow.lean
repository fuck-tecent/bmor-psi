import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTStage
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTMean

/-! Mixed moments of distinct grid points averaged over the base and target. -/

noncomputable section
namespace ShortAP
open Finset Filter
open scoped BigOperators Classical

variable {X A q a b N₀ : ℕ} {E : Finset ℕ} {ν : ℤ → ℝ}

private theorem wide_targets (hs : Sample X A q a b N₀ E) :
    CRT.Wide X (A+2) (E.image (fun n : ℕ => (n:ℤ))) := by
  constructor
  · rw [card_image_of_injective _ Nat.cast_injective]
    exact hs.many
  · intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    rw [abs_of_nonneg (Nat.cast_nonneg m)]
    exact_mod_cast (mem_Icc.mp (hs.sub hm)).2

private theorem starts_count (hs : Sample X A q a b N₀ E) (hH : 100 * H X ≤ X) :
    ((I X b).card:ℝ) ≤ 10 * Z X := by
  have hc : (I X b).card ≤ X / W X + 1 := by
    rw [← card_range (X / W X + 1)]
    apply card_le_card_of_injOn (fun n => n / W X)
    · intro n hn
      have ht := (FixedCluster.mem_starts.mp hn).2.1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show n ≤ X by omega)))
    · intro n hn m hm he
      have h₁ := Nat.div_add_mod n (W X)
      have h₂ := Nat.div_add_mod m (W X)
      change n / W X = m / W X at he
      rw [he, (FixedCluster.mem_starts.mp hn).2.2] at h₁
      rw [(FixedCluster.mem_starts.mp hm).2.2] at h₂
      omega
  have hw : 0 < (W X:ℝ) := by exact_mod_cast W_pos X
  rw [Z, ← mul_div_assoc, le_div_iff₀ hw]
  have hc' : (I X b).card * W X ≤ 10 * X := by
    apply (Nat.mul_le_mul_right _ hc).trans
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self X (W X)
    have := hs.W_le_H
    omega
  exact_mod_cast hc'

private theorem long_starts (hs : Sample X A q a b N₀ E) (hH : 100 * H X ≤ X) :
    Long X ((I X b).image (fun n : ℕ => (n:ℤ))) := by
  constructor
  · refine ⟨↑(X/3), ↑(2*X/5), ↑b, ?_⟩
    ext n
    simp only [mem_image, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨m,hm,rfl⟩
      obtain ⟨h₁,h₂,h₃⟩ := FixedCluster.mem_starts.mp hm
      exact ⟨⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩, by rw [← Int.natCast_emod,h₃]⟩
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      have hn : 0 ≤ n := by omega
      lift n to ℕ using hn
      rw [← Int.natCast_emod] at h₃
      exact ⟨n, FixedCluster.mem_starts.mpr
        ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, by exact_mod_cast h₃⟩, rfl⟩
  · rw [card_image_of_injective _ Nat.cast_injective]
    exact starts_count hs hH

private theorem from_mean {ε : ℝ} (hε : 0 < ε) (hs : Sample X A q a b N₀ E)
    (hH : 100 * H X ≤ X) (g : ℕ × ℕ → ℝ)
    (hm : |𝔼 n ∈ E, ((∑ x ∈ I X b, g (n,x)) - ((I X b).card:ℝ))| ≤
      ε/30 * Z X) : |(𝔼 ω ∈ windows X b E, g ω) - 1| ≤ ε := by
  have hc : 0 < ((I X b).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hs.I_nonempty hH))
  have hw : 0 < (W X:ℝ) := by exact_mod_cast W_pos X
  have hz : Z X ≤ 30 * ((I X b).card:ℝ) := by
    rw [Z, div_le_iff₀ hw, mul_right_comm]
    exact_mod_cast hs.I_lower hH
  rw [expect_sub_distrib, expect_const hs.ne] at hm
  rw [windows, expect_product]
  simp_rw [expect_eq_sum_div_card (I X b)]
  rw [← expect_div, div_sub_one hc.ne', abs_div, abs_of_pos hc, div_le_iff₀ hc]
  exact hm.trans ((mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ ε/30)).trans_eq (by ring))

variable [NeZero q]

private def grids (X : ℕ) (s : Finset (ZMod q)) : CRT.Pattern ↥s :=
  ⟨fun i => W X * (i.val.val:ℤ), fun _ => 1⟩

private def flips (X : ℕ) (s : Finset (ZMod q)) : CRT.Pattern ↥s :=
  ⟨fun i => -(W X * (i.val.val:ℤ)), fun _ => 1⟩

private theorem pattern_values (X : ℕ) (ν : ℤ → ℝ) (s : Finset (ZMod q)) (n x : ℕ) :
    (grids X s).val ν x * (flips X s).val ν (n-x : ℤ) =
      ∏ z ∈ s, wt X ν (n,x) z := by
  unfold CRT.Pattern.val
  rw [← prod_coe_sort s (fun z => wt X ν (n,x) z), ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp [wt,coord,grids,flips,sub_eq_add_neg,add_assoc,add_comm]

private theorem pat_good {ε η : ℝ} (hs : Sample X A q a b N₀ E)
    (st : CRT.Stage X (A+2) η ε ν) (s : Finset (ZMod q)) :
    (grids X s).Good X η ∧ (flips X s).Good X η := by
  have hinj : Function.Injective (grids X s).a := by
    intro i j he
    have hw : (W X:ℤ) ≠ 0 := by exact_mod_cast (W_pos X).ne'
    apply Subtype.ext
    apply ZMod.val_injective q
    exact Int.ofNat_inj.mp (mul_left_cancel₀ hw he)
  have hsize : ∀ i, ((grids X s).a i).natAbs ≤ L X ^ 8 := by
    intro i
    change ((W X:ℤ)*(i.val.val:ℤ)).natAbs ≤ _
    rw [← Int.natCast_mul, Int.natAbs_natCast, mul_comm]
    apply le_trans _ (Nat.pow_le_pow_right (show 1 ≤ L X by have := st.large; omega)
      (by decide : 6 ≤ 8))
    apply le_trans _ hs.upper
    exact Nat.mul_le_mul_right _ (i.val.val_lt.le.trans (Nat.le_mul_of_pos_left _ (by decide)))
  constructor
  · exact CRT.Pattern.good_of_short st (fun _ => by norm_num [grids]) hsize hinj
  · exact CRT.Pattern.good_of_short st (fun _ => by norm_num [flips])
      (fun i => by simpa only [flips, Int.natAbs_neg, grids] using hsize i)
      (fun _ _ h => hinj (neg_injective h))

theorem wt_moment (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ {q a b N₀ : ℕ} [NeZero q] {E : Finset ℕ} {ν : ℤ → ℝ},
      Sample X A q a b N₀ E → Sieve X ν → ∀ s : Finset (ZMod q), s.card ≤ 12 →
      |(𝔼 ω ∈ windows X b E, ∏ z ∈ s, wt X ν ω z) - 1| ≤ ε := by
  obtain ⟨η,_,h⟩ := CRT.eventually_stage (A+2) (show 0 < ε/30 by positivity)
  filter_upwards [h, eventually_H_le] with X hh hH
  intro q a b N₀ _ E ν hs hν s hsize
  have st := hh hν
  obtain ⟨hp,hq⟩ := pat_good hs st s
  have hk : Fintype.card ↥s + (Fintype.card ↥s + Fintype.card Empty) ≤ 32 := by
    rw [Fintype.card_coe, Fintype.card_empty]
    omega
  have he := wide_targets hs
  have hj := long_starts hs hH
  have hm := st.mean he hk hp hq CRT.Pattern.good_blank
    (fun _ _ => (I X b).image (fun n : ℕ => (n:ℤ))) (fun _ _ _ _ => hj) (by
      intro n hn m _ x hx
      obtain ⟨n, hn', rfl⟩ := mem_image.mp hn
      obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
      have hw : (n,x) ∈ windows X b E := mem_product.mpr ⟨hn',hx'⟩
      refine ⟨fun i => (hs.coord_bounds hH hw i.val).1, ?_, CRT.Pattern.valid_blank _⟩
      intro i
      change Within X ((n:ℤ)-x + -(W X*(i.val.val:ℤ)))
      rw [← sub_eq_add_neg, ← sub_add_eq_sub_sub]
      exact (hs.coord_bounds hH hw i.val).2)
  have hinj : Function.Injective (fun n : ℕ => (n:ℤ)) := Nat.cast_injective
  have hne := st.nonempty he
  have hg : (grids X s).main = 1 := by simp [CRT.Pattern.main, grids]
  have hf : (flips X s).main = 1 := by simp [CRT.Pattern.main, flips]
  simp only [CRT.Pattern.val_blank, CRT.Pattern.main_blank, hg, hf, mul_one,
    expect_const hne, card_image_of_injective _ hinj, sum_image hinj.injOn,
    expect_image hinj.injOn, pattern_values] at hm
  exact from_mean hε hs hH (fun ω => ∏ z ∈ s, wt X ν ω z) hm

end ShortAP
