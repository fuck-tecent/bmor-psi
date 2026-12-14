import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CollisionCount

/-! A finite test for collision estimates.

All rows supported on the free coordinates give different values. When this
does not suffice, a pair of further rows can force one additional value. Its
difference is supported on the free coordinates, but cannot occur between
two retained rows, except possibly under a prescribed forbidden equation. -/

noncomputable section
namespace ShortAP.Collision

open Finset
open scoped BigOperators

variable {q d n : ℕ}

private instance (I : Finset (Fin d)) (v : Row d) : Decidable (On I v) := by
  unfold On
  infer_instance

def retained (R : Fin n → Row d) (I : Finset (Fin d)) : Finset (Fin n) :=
  univ.filter (fun i => On I (R i))

def check (R : Fin n → Row d) (H : Row d) (b : ℕ) : Bool := decide (
  (∀ i t, -2 ≤ R i t ∧ R i t ≤ 2) ∧ Function.Injective R ∧
  ∀ I ∈ (univ : Finset (Fin d)).powerset,
    let J := retained R I
    let z := J.card + (d - I.card)*b
    n ≤ J.card ∨ n < z ∨
      (n ≤ z ∧ ∃ i j : Fin n, On I (R i - R j) ∧
        ∀ a ∈ J, ∀ c ∈ J, R i - R j = R a - R c → R i - R a = H ∧ H ≠ 0))

theorem value_sub (u v : Row d) (x : Fin d → ZMod q) :
    value (u-v) x = value u x - value v x := by
  simp only [value, Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib]

private theorem enough {R : Fin n → Row d} {H : Row d} {b : ℕ}
    (hc : check R H b = true) {x : Fin d → ZMod q} (hH : value H x = 0 → H = 0)
    {I : Finset (Fin d)} (hI : Free I x)
    {f : Fin n → ZMod q} (hf : ∀ i j, f i = f j → value (R i) x = value (R j) x) :
    n ≤ (univ.image f).card ∨ n < (univ.image f).card + (d-I.card)*b := by
  unfold check at hc
  obtain ⟨hb,hi,hs⟩ := of_decide_eq_true hc
  let J := retained R I
  have hj (i : Fin n) (h : i ∈ J) : On I (R i) := (mem_filter.mp h).2
  have hji : (J.image f).card = J.card := by
    apply card_image_iff.mpr
    intro i h1 j h2 he
    refine hi (sub_eq_zero.mp (hI (R i - R j) ?_ ?_ ?_))
    · intro t
      simp only [Pi.sub_apply]
      have := hb i t
      have := hb j t
      omega
    · intro t ht
      simp only [Pi.sub_apply, hj i h1 t ht, hj j h2 t ht, sub_self]
    · rw [value_sub, hf i j he, sub_self]
  have hsub : J.image f ⊆ univ.image f := image_subset_image (subset_univ _)
  have hle := card_le_card hsub
  rw [hji] at hle
  have htest : n ≤ J.card ∨ n < J.card + (d-I.card)*b ∨
      (n ≤ J.card + (d-I.card)*b ∧ ∃ i j : Fin n, On I (R i - R j) ∧
        ∀ a ∈ J, ∀ c ∈ J, R i - R j = R a - R c → R i - R a = H ∧ H ≠ 0) :=
    hs I (mem_powerset.mpr (subset_univ _))
  rcases htest with he|he|⟨he,i,j,hd,hh⟩
  · exact Or.inl (he.trans hle)
  · exact Or.inr (he.trans_le (Nat.add_le_add_right hle _))
  have hlt : J.image f ⊂ univ.image f := by
    refine ⟨hsub,fun h => ?_⟩
    obtain ⟨a,ha,hai⟩ := mem_image.mp (h (mem_image_of_mem f (mem_univ i)))
    obtain ⟨c,hc,hcj⟩ := mem_image.mp (h (mem_image_of_mem f (mem_univ j)))
    have heq : R i - R j = R a - R c := by
      refine sub_eq_zero.mp (hI _ ?_ ?_ ?_)
      · intro t
        simp only [Pi.sub_apply]
        have := hb i t
        have := hb j t
        have := hb a t
        have := hb c t
        omega
      · intro t ht
        rw [Pi.sub_apply, hd t ht, Pi.sub_apply, hj a ha t ht, hj c hc t ht, sub_zero, sub_zero]
      · rw [value_sub, value_sub, value_sub, hf a i hai, hf c j hcj, sub_self]
    obtain ⟨hval,hne⟩ := hh a ha c hc heq
    apply hne
    apply hH
    rw [← hval, value_sub, hf a i hai, sub_self]
  have hlt' := card_lt_card hlt
  rw [hji] at hlt'
  exact Or.inr (he.trans_lt (Nat.add_lt_add_right hlt' _))

theorem checked [NeZero q] (hp : q.Prime) (hq : 8 < q)
    {R : Fin n → Row d} {H : Row d} {b : ℕ} (hb : 0 < b) (hc : check R H b = true)
    (F : (Fin d → ZMod q) → Fin n → ZMod q)
    (hf : ∀ x i j, F x i = F x j → value (R i) x = value (R j) x)
    {m : ℕ} (hm : 0 < m) (E : (Fin d → ZMod q) → Prop) [DecidablePred E]
    (he : ∀ x, E x → m ≤ loss F x ∧ (value H x = 0 → H = 0)) :
    (𝔼 x, if E x then (1:ℝ) else 0) ≤ (countConst d : ℝ) / (q:ℝ)^(m/b + 1) := by
  refine estimate hp hq E _ (fun x hx I hI => ?_)
  obtain ⟨h1,h2⟩ := he x hx
  rw [loss, Fintype.card_fin] at h1
  rcases enough hc h2 hI (hf x) with h|h
  · omega
  have : m / b < d - I.card := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
  have hi := card_le_univ I
  rw [Fintype.card_fin] at hi
  exact (Nat.add_le_add_left (Nat.succ_le_of_lt this) _).trans_eq (Nat.add_sub_of_le hi)

end ShortAP.Collision
