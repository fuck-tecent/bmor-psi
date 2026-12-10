import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankOuterCells

/-! Conversion of estimates on individual right-closed dyadic m-intervals
into the cancellation input for the frozen assertion. -/
namespace RivatSargos2001
open Finset
noncomputable section

def hbTypeICells (γ α : ℝ) (X r H : ℕ) (T : ℝ) : Prop :=
  ∀ (e : ℕ), (((X:ℝ)^(2*α) ≤ 65536*(2:ℝ)^e ∧ (2:ℝ)^e ≤ 32*(X:ℝ)^(1/3:ℝ)) ∨
      (X:ℝ)^((1-α)/2) ≤ 65536*(2:ℝ)^e) →
    ∀ M ∈ hbOuterLabels X, X < 8*(max 1 M)*2^e → max 1 M*2^e≤X →
    ∀ (a : ℕ → ℂ), hbUnit X a → ∀ logarithmic : Bool, hbCellNorm γ X r H M a (hbFreeWeight e logarithmic) ≤ T

def hbTypeIICells (γ α : ℝ) (X r H : ℕ) (T : ℝ) : Prop :=
  ∀ (D : ℕ), 1≤D → (X:ℝ)^α ≤ 65536*(D:ℝ) → (D:ℝ) ≤ 32*(X:ℝ)^(2*α) →
    ∀ M ∈ hbOuterLabels X, X < 4096*(max 1 M)*D → max 1 M*D≤X →
    ∀ (a b : ℕ → ℂ), hbUnit X a → hbUnit X b →
      (∀ n ∈ Icc 1 X, b n≠0 → D≤n ∧ n≤1024*D) → hbCellNorm γ X r H M a b ≤ T

theorem hb_inputs_of_cells {γ α T : ℝ} {X r H : ℕ} (hr : r≤X) (hT : 0 ≤ T)
    (hI : hbTypeICells γ α X r H T) (hII : hbTypeIICells γ α X r H T) :
    hbTypeIInput γ α X r H (((Nat.log 2 X+2:ℕ):ℝ)*T) ∧
    hbTypeIIInput γ α X r H (((Nat.log 2 X+2:ℕ):ℝ)*T) := by
  constructor
  · intro e he a ha logW
    apply hb_estim_of_cells (D := 2^e) (B := 2) hr hT
    · intro n hn hw
      have h1 : Nat.log 2 n=e := by by_contra h; simp [hbFreeWeight,h] at hw
      have hh := Nat.pow_log_le_self 2 (show n≠0 by have := (mem_Icc.mp hn).1; omega)
      have hh' := Nat.lt_pow_succ_log_self (by norm_num : 1<2) n
      rw [h1] at hh; rw [h1,pow_succ'] at hh'
      exact ⟨hh,hh'.le⟩
    · intro M hM h1 h2
      exact hI e he M hM h1 h2 a ha logW
  · intro D hD hLo hHi a b ha hb hs
    apply hb_estim_of_cells hr hT a b hs
    intro M hM h1 h2
    exact hII D hD hLo hHi M hM h1 h2 a b ha hb hs

private theorem hb_outer_depth (δ : ℝ) (hδ : 0<δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℕ}, 1≤X → ((Nat.log 2 X+2:ℕ):ℝ) ≤ C*((X:ℝ)+1)^δ := by
  have hl := Real.log_pos (by norm_num : 1 < (2:ℝ))
  refine ⟨1/(δ*Real.log 2)+2,by positivity,?_⟩
  intro X hX
  let Z := (X:ℝ)+1
  have hZ : 1≤Z := by dsimp [Z]; linarith [Nat.cast_nonneg (α := ℝ) X]
  have hp := zero_lt_one.trans_le hZ
  have h1 := Real.one_le_rpow hZ hδ.le
  have hpow : (2:ℝ)^(Nat.log 2 X) ≤ Z := by
    exact (show (2:ℝ)^(Nat.log 2 X) ≤ X by exact_mod_cast Nat.pow_log_le_self 2 (by omega :X≠0)).trans (by dsimp [Z]; linarith)
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h
  have hh := (le_div_iff₀ hδ).mp (h.trans (Real.log_le_rpow_div hp.le hδ))
  change ((Nat.log 2 X+2:ℕ):ℝ) ≤ (1/(δ*Real.log 2)+2)*Z^δ
  rw [Nat.cast_add,Nat.cast_ofNat,add_mul,div_mul_eq_mul_div,one_mul]
  have hk : (Nat.log 2 X:ℝ) ≤ Z^δ/(δ*Real.log 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-- Single dyadic estimates, including the boundary m=1, suffice with a
strictly positive saving for both the mode frequency and the final estimate. -/
theorem mangoldt_of_dyadic_cells {γ α ρ σ A : ℝ} (ha : 1/10≤α) (ha' : α≤1/6)
    (hρ : 0<ρ) (hσ : 0<σ) (hA : 0≤A) {N : ℕ}
    (hb : ∀ X ≥ N, ∀ r ∈ Ioc (X/2) X, ∀ j : ℕ, ((2^j:ℕ):ℝ) ≤ ((X:ℝ)+1)^(1-γ+ρ) →
      hbTypeICells γ α X r (2^j) (A*((X:ℝ)+1)^(1-σ)) ∧
      hbTypeIICells γ α X r (2^j) (A*((X:ℝ)+1)^(1-σ))) : mangoldtBlockCancellation γ := by
  obtain ⟨C,hC,hdepth⟩ := hb_outer_depth (σ/2) (by positivity)
  apply mangoldt_of_type_I_II ha ha' hρ (half_pos hσ) (show 0≤C*A by positivity) (N := max 1 N)
  intro X hX r hr j hf
  obtain ⟨hI,hII⟩ := hb X ((le_max_right 1 N).trans hX) r hr j hf
  let Z := (X:ℝ)+1
  have hp : 0<Z := by dsimp [Z]; positivity
  have hh := hb_inputs_of_cells (mem_Ioc.mp hr).2 (show 0≤A*Z^(1-σ) by positivity) hI hII
  have hs : ((Nat.log 2 X+2:ℕ):ℝ)*(A*Z^(1-σ)) ≤ (C*A)*Z^(1-σ/2) := by
    apply (mul_le_mul_of_nonneg_right (hdepth ((le_max_left 1 N).trans hX)) (show 0≤A*Z^(1-σ) by positivity)).trans_eq
    rw [show 1-σ/2=σ/2+(1-σ) by ring,Real.rpow_add hp]; ring
  constructor
  · intro e he a ha' w; exact (hh.1 e he a ha' w).trans hs
  · intro D hD h1 h2 a b ha' hb' hs'; exact (hh.2 D hD h1 h2 a b ha' hb' hs').trans hs

end
end RivatSargos2001
