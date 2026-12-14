import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTMean
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTStage

/-! For a pair of translates the same free variable must belong to
two reflected intervals. The filter preserves a single residue class. -/

namespace ShortAP
open Filter Finset CRT
open scoped BigOperators

theorem Long.filter_sub {X : ℕ} {Y J : Finset ℤ} (hY : Long X Y) (hJ : Long X J)
    (n : ℤ) : Long X (Y.filter fun y => n-y ∈ J) := by
  refine ⟨?_, (Nat.cast_le.mpr (card_filter_le _ _)).trans hY.2⟩
  obtain ⟨l, u, b, rfl⟩ := hY.1
  obtain ⟨s, t, c, rfl⟩ := hJ.1
  by_cases h : (n % (W X : ℤ) - b) % (W X : ℤ) = c
  · refine ⟨max l (n-t-1), min u (n-s-1), b, ?_⟩
    ext y
    simp only [mem_filter, mem_Ioc]
    by_cases hy : y % (W X : ℤ) = b
    · rw [Int.sub_emod, hy, h]
      omega
    · simp [hy]
  · refine ⟨0, 0, b, ?_⟩
    ext y
    simp only [mem_filter, mem_Ioc]
    rw [Int.sub_emod]
    constructor
    · rintro ⟨⟨-,hy⟩, -, hn⟩
      exact (h (by rwa [hy] at hn)).elim
    · omega

private theorem crt_shift_expand (E Y J : Finset ℤ) (g : ℤ → ℝ) :
    (∑ y ∈ Y, (𝔼 n ∈ E, if n-y ∈ J then g (n-y) else 0)^2) =
      𝔼 n ∈ E, 𝔼 m ∈ E,
        ∑ y ∈ (Y.filter (fun y => n-y ∈ J)).filter (fun y => m-y ∈ J),
          g (n-y) * g (m-y) := by
  simp_rw [sq, expect_mul_expect, ← expect_sum_comm]
  refine expect_congr rfl fun n _ => expect_congr rfl fun m _ => ?_
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  split <;> split <;> simp

theorem crt_shift (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, ∀ {ν : ℤ → ℝ}, Sieve X ν →
      ∀ {α : Type} [Fintype α] [DecidableEq α], Fintype.card α ≤ 16 →
      ∀ (A : α → ℤ), (∀ i, ((W X : ℤ)*A i).natAbs ≤ L X ^ 8) →
      Function.Injective A → ∀ (ZD : Finset α), ZD.Nonempty →
      ∀ {J : Finset ℤ}, Long X J → (∀ x ∈ J, ∀ i, Within X (x+W X*A i)) →
      ∀ {E : Finset ℤ}, (X:ℝ) ≤ (E.card:ℝ)*(L X:ℝ)^B →
      (∀ n ∈ E, |n| ≤ 2*(X:ℤ)) → ∀ {Y : Finset ℤ}, Long X Y →
      (∑ y ∈ Y, (𝔼 n ∈ E, if n-y ∈ J then
         ∏ i, if i ∈ ZD then ν (n-y+W X*A i)-1 else ν (n-y+W X*A i)
        else 0)^2) ≤ ε * Z X := by
  obtain ⟨η, _, hst⟩ := eventually_stage B hε
  filter_upwards [hst] with X hst
  intro ν hν α _ _ hk A hA hi ZD hZD J hJ hwithin E hE hsub Y hY
  have st := hst hν
  let p : Pattern α :=
    ⟨fun i => (W X : ℤ) * A i, fun i => if i ∈ ZD then 0 else 1⟩
  have hgood : p.Good X η := by
    refine Pattern.good_of_short st ?_ hA ?_
    · intro i
      dsimp [p]
      split <;> norm_num
    · intro i j hij
      have hw : (W X : ℤ) ≠ 0 := by
        have := W_pos X
        positivity
      exact hi (mul_left_cancel₀ hw hij)
  have hmain : p.main = 0 := by
    obtain ⟨i, hi⟩ := hZD
    exact prod_eq_zero (mem_univ i) (show p.c i = 0 from ite_eq_left hi)
  have hval (x : ℤ) :
      (∏ i, if i ∈ ZD then ν (x+W X*A i)-1 else ν (x+W X*A i)) = p.val ν x := by
    refine prod_congr rfl fun i _ => ?_
    dsimp [Pattern.val, p]
    split <;> ring
  let T := fun n m : ℤ => (Y.filter (fun y => n-y ∈ J)).filter (fun y => m-y ∈ J)
  have hT (n m : ℤ) : Long X (T n m) := (hY.filter_sub hJ n).filter_sub hJ m
  have hw : Wide X B E := ⟨hE,hsub⟩
  have hcard : Fintype.card Empty + (Fintype.card α + Fintype.card α) ≤ 32 := by
    simp only [Fintype.card_empty]
    omega
  have hvalid (n m : ℤ) (x : ℤ) (hx : x ∈ T n m) :
      Pattern.blank.Valid X x ∧ p.Valid X (n-x) ∧ p.Valid X (m-x) := by
    obtain ⟨hy, hm⟩ := mem_filter.mp hx
    exact ⟨Pattern.valid_blank _, hwithin _ (mem_filter.mp hy).2, hwithin _ hm⟩
  have hm := st.mean hw hcard Pattern.good_blank hgood hgood T
    (fun n _ m _ => hT n m) (fun n _ m _ => hvalid n m)
  simp only [Pattern.val_blank, one_mul, hmain, mul_zero, sub_zero] at hm
  simp_rw [hval]
  rw [crt_shift_expand]
  exact (le_abs_self _).trans hm

end ShortAP
