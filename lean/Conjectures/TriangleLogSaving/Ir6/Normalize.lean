import Mathlib
open Real Finset
namespace FullWindow

lemma normalize {δ X P A C : ℝ} {K : ℕ} {b : ℕ → ℝ}
    (hd : 0 < δ) (hd' : δ < 1/2) (hx : 10 ≤ X) (hδ : 2 ≤ δ*X)
    (ha : 0 < A) (hc : 0 < C) (hk : 4*X ≤ K) (hu : (K:ℝ) ≤ X^P)
    (hn : ∀ k, 0 ≤ b k)
    (ht : ∀ k : ℕ, 1 ≤ k → b k ≤ (if (k:ℝ) ≤ 2*X then 34 else 0) + C*X^(-P))
    (hb : ∀ k : ℕ, X ≤ (k:ℝ) → (k:ℝ) ≤ (1+δ)*X → 1/16 ≤ b k ∧ b k ≤ 34) :
    let ρ := fun k => b k/A
    let Z := ∑ k ∈ Icc 1 K, ρ k
    let M := 16*(68+C)+1088/δ
    0 < Z ∧ ∀ k ∈ Icc ⌈X⌉₊ ⌊(1+δ)*X⌋₊, 1/(M*X) ≤ ρ k/Z ∧ ρ k/Z ≤ M/X := by
  intro ρ Z M
  have xp : 0 < X := by linarith
  let S := Icc 1 K
  let R := Icc ⌈X⌉₊ ⌊(1+δ)*X⌋₊
  let B := ∑ k ∈ S, b k
  have mb (k : ℕ) (h : k ∈ R) : X ≤ (k:ℝ) ∧ (k:ℝ) ≤ (1+δ)*X := by
    rw [mem_Icc] at h
    exact ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr h.1),
      (Nat.cast_le.mpr h.2).trans (Nat.floor_le (by positivity))⟩
  have rs : R ⊆ S := by
    intro k h
    obtain ⟨h₁,h₂⟩ := mb k h
    apply mem_Icc.mpr
    constructor
    · exact_mod_cast (show 1 ≤ (k:ℝ) by linarith)
    · exact_mod_cast (show (k:ℝ) ≤ K by nlinarith)
  have hcR : δ*X/2 ≤ (R.card:ℝ) := by
    have hf := Nat.lt_floor_add_one ((1+δ)*X)
    have hg := Nat.ceil_lt_add_one xp.le
    have h : ⌊(1+δ)*X⌋₊+1 ≤ R.card + ⌈X⌉₊ := by
      unfold R
      rw [Nat.card_Icc]
      omega
    have h' : (⌊(1+δ)*X⌋₊:ℝ)+1 ≤ (R.card:ℝ)+⌈X⌉₊ := by exact_mod_cast h
    linarith
  have lo : δ*X/32 ≤ B := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg rs (fun i _ _ => hn i))
    apply le_trans _ (sum_le_sum (s := R) (f := fun _ => (1/16:ℝ))
      (fun k h => (hb k (mb k h).1 (mb k h).2).1))
    rw [sum_const,nsmul_eq_mul]
    linarith
  have bp : 0 < B := (by positivity : 0 < δ*X/32).trans_le lo
  have hi : B ≤ (68+C)*X := by
    apply (sum_le_sum (s := S) (fun k h => ht k (mem_Icc.mp h).1)).trans
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    have ss : S.filter (fun k : ℕ => (k:ℝ) ≤ 2*X) ⊆ Icc 1 ⌊2*X⌋₊ := by
      intro k h
      obtain ⟨hk',h⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨(mem_Icc.mp hk').1,Nat.le_floor h⟩
    have hcard : ((S.filter (fun k : ℕ => (k:ℝ) ≤ 2*X)).card:ℝ) ≤ 2*X := by
      apply (Nat.cast_le.mpr (card_le_card ss)).trans
      rw [Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.floor_le (by positivity)
    have hcS : (S.card:ℝ) ≤ X^P := by
      unfold S
      rwa [Nat.card_Icc,Nat.add_sub_cancel]
    have hC := mul_le_mul_of_nonneg_right hcS (show 0 ≤ C*X^(-P) by positivity)
    rw [show X^P*(C*X^(-P)) = C by
      rw [mul_left_comm,← Real.rpow_add xp,add_neg_cancel,Real.rpow_zero,mul_one]] at hC
    linarith only [hcard,hC,mul_le_mul_of_nonneg_left (show 1 ≤ X by linarith) hc.le]
  have hz : Z = B/A := by unfold Z B S ρ; rw [sum_div]
  have mp : 0 < M := by unfold M; positivity
  rw [hz]
  refine ⟨by positivity,?_⟩
  intro k h
  obtain ⟨h1,h2⟩ := hb k (mb k h).1 (mb k h).2
  unfold ρ
  rw [div_div_div_cancel_right₀ ha.ne']
  constructor
  · rw [div_le_div_iff₀ (by positivity) bp]
    have hM : 16*(68+C) ≤ M := le_add_of_nonneg_right (by positivity)
    linarith only [hi,mul_le_mul_of_nonneg_right h1 (mul_pos mp xp).le,
      mul_le_mul_of_nonneg_right hM xp.le]
  · rw [div_le_div_iff₀ bp xp]
    have hM : 1088 ≤ M*δ := (div_le_iff₀ hd).mp (le_add_of_nonneg_left (by positivity))
    linarith only [mul_le_mul_of_nonneg_right hM xp.le,mul_le_mul_of_nonneg_left lo mp.le,
      mul_le_mul_of_nonneg_right h2 xp.le]

end FullWindow
