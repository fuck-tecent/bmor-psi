import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.EightEisenstein

/-!
# Classification of simultaneous invariant subspaces of the two reduced operators
-/

noncomputable section

namespace Dwork.FKM.Reduction
open Matrix

variable {K : Type*} [Field K]

/-- The six-dimensional summand. -/
def large (K : Type*) [Field K] := LinearMap.range (front (R := K))

/-- The two-dimensional summand. -/
def small (K : Type*) [Field K] := LinearMap.range (back (R := K))

lemma mem_large {x : Fin 8 → K} : x ∈ large K ↔ front x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact front_idem _
  · exact fun h => ⟨x, h⟩

lemma mem_small {x : Fin 8 → K} : x ∈ small K ↔ back x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact back_idem _
  · exact fun h => ⟨x, h⟩

lemma large_ne_bot : large K ≠ ⊥ := by
  intro h
  have hx : front (fun _ => (1:K)) ∈ large K := ⟨_, rfl⟩
  rw [h, Submodule.mem_bot] at hx
  exact one_ne_zero (α := K) (congrFun hx 0)

lemma small_ne_bot : small K ≠ ⊥ := by
  intro h
  have hx : back (fun _ => (1:K)) ∈ small K := ⟨_, rfl⟩
  rw [h, Submodule.mem_bot] at hx
  exact one_ne_zero (α := K) (congrFun hx 6)

lemma large_sup_small : large K ⊔ small K = ⊤ := by
  apply top_unique
  intro x _
  exact Submodule.mem_sup.mpr ⟨front x, ⟨x,rfl⟩, back x, ⟨x,rfl⟩, front_add_back x⟩

lemma large_inf_small : large K ⊓ small K = ⊥ := by
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot, ← mem_small.mp hx.2, ← mem_large.mp hx.1, back_front]

lemma large_small_sum : Module.finrank K (large K) + Module.finrank K (small K) = 8 := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, large_sup_small, large_inf_small]
  simp

def Preserves (W : Submodule K (Fin 8 → K)) (T : Module.End K (Fin 8 → K)) :=
  ∀ w ∈ W, T w ∈ W

structure Regular (t l : K) : Prop where
  t_ne : t ≠ 0
  l_ne : l ≠ 0
  five : (5:K) ≠ 0
  sextic : Irreducible (Polynomial.X ^ 6 - Polynomial.C (l^4*t))
  quad : Irreducible (Polynomial.X ^ 2 - Polynomial.C ((1-l)*t))

variable {t l : K} {W : Submodule K (Fin 8 → K)}

lemma Regular.gap_ne (h : Regular t l) : gap t l ≠ 0 := by
  unfold gap
  have h25 : (25:K) ≠ 0 := by rw [show (25:K) = 5*5 by ring]; exact mul_ne_zero h.five h.five
  exact mul_ne_zero (mul_ne_zero h25 h.l_ne) (pow_ne_zero _ h.t_ne)

lemma Regular.large_dim (h : Regular t l) (hle : W ≤ large K) (hne : W ≠ ⊥)
    (hs : Preserves W (raw t l)) : 6 ≤ Module.finrank K W := by
  refine dim_ge (by decide : 2 ≤ 6) (raw t l) W hne hs
    (mul_ne_zero h.five (pow_ne_zero 11 h.t_ne)) ?_ h.sextic
  intro w hw
  rw [raw_six, mem_large.mp (hle hw)]

lemma Regular.small_dim (h : Regular t l) (hle : W ≤ small K) (hne : W ≠ ⊥)
    (hs : Preserves W (first t l).mulVecLin) : 2 ≤ Module.finrank K W := by
  exact dim_ge (by decide : 2 ≤ 2) (first t l).mulVecLin W hne hs
    (mul_ne_zero h.five (pow_ne_zero 2 h.t_ne))
    (fun w hw => last_two t l w (mem_small.mp (hle hw))) h.quad

lemma raw_large (t l : K) : Preserves (large K) (raw t l) :=
  fun w _ => mem_large.mpr (front_raw t l w)

lemma first_small (t l : K) : Preserves (small K) (first t l).mulVecLin := by
  intro w hw
  rw [mem_small, mulVecLin_apply, back_first, mem_small.mp hw]

lemma Regular.dimensions (h : Regular t l) :
    Module.finrank K (large K) = 6 ∧ Module.finrank K (small K) = 2 := by
  have h6 := h.large_dim le_rfl large_ne_bot (raw_large t l)
  have h2 := h.small_dim le_rfl small_ne_bot (first_small t l)
  have ht := large_small_sum (K := K)
  omega

lemma cancel_smul_mem {x : Fin 8 → K} {a : K} (ha : a ≠ 0) (hx : a • x ∈ W) : x ∈ W := by
  have hh := W.smul_mem a⁻¹ hx
  rwa [inv_smul_smul₀ ha] at hh

lemma Regular.split (h : Regular t l) (hfirst : Preserves W (first t l).mulVecLin) :
    W ⊓ large K ⊔ W ⊓ small K = W := by
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  intro x hx
  have h2 : first t l *ᵥ (first t l *ᵥ x) ∈ W := hfirst _ (hfirst _ hx)
  have hfront : front x ∈ W := cancel_smul_mem h.gap_ne (by
    rw [← split_right]; exact W.sub_mem h2 (W.smul_mem _ hx))
  have hback : back x ∈ W := cancel_smul_mem (neg_ne_zero.mpr h.gap_ne) (by
    rw [← split_left]; exact W.sub_mem h2 (W.smul_mem _ hx))
  exact Submodule.mem_sup.mpr ⟨front x, ⟨hfront, ⟨x,rfl⟩⟩,
    back x, ⟨hback, ⟨x,rfl⟩⟩, front_add_back x⟩

lemma Regular.classify (h : Regular t l) (hfirst : Preserves W (first t l).mulVecLin)
    (hturn : Preserves W (turn t l)) (hbot : W ≠ ⊥) (htop : W ≠ ⊤) :
    W = large K ∨ W = small K := by
  have hraw : Preserves W (raw t l) := by
    intro x hx
    rw [raw, pow_two, mul_apply_eq_comp, mul_apply_eq_comp]
    exact hfirst _ (hturn _ (hturn _ hx))
  have hfront : W ⊓ large K = ⊥ ∨ W ⊓ large K = large K := by
    by_cases hz : W ⊓ large K = ⊥
    · exact .inl hz
    right
    apply Submodule.eq_of_le_of_finrank_le inf_le_right
    rw [h.dimensions.1]
    exact h.large_dim inf_le_right hz fun w hw => ⟨hraw _ hw.1, raw_large t l w hw.2⟩
  have hback : W ⊓ small K = ⊥ ∨ W ⊓ small K = small K := by
    by_cases hz : W ⊓ small K = ⊥
    · exact .inl hz
    right
    apply Submodule.eq_of_le_of_finrank_le inf_le_right
    rw [h.dimensions.2]
    exact h.small_dim inf_le_right hz fun w hw => ⟨hfirst _ hw.1, first_small t l w hw.2⟩
  have hs := (h.split hfirst).symm
  rcases hfront with hf|hf <;> rcases hback with hb|hb <;> rw [hf, hb] at hs
  · rw [bot_sup_eq] at hs
    exact (hbot hs).elim
  · rw [bot_sup_eq] at hs
    exact .inr hs
  · rw [sup_bot_eq] at hs
    exact .inl hs
  · rw [large_sup_small] at hs
    exact (htop hs).elim

lemma Regular.not_middle (h : Regular t l) (hfirst : Preserves W (first t l).mulVecLin)
    (hturn : Preserves W (turn t l)) (hbot : W ≠ ⊥) (htop : W ≠ ⊤) :
    Module.finrank K W ≠ 4 := by
  rcases h.classify hfirst hturn hbot htop with rfl | rfl
  · rw [h.dimensions.1]; decide
  · rw [h.dimensions.2]; decide

lemma Regular.comparable {U : Submodule K (Fin 8 → K)} (h : Regular t l)
    (hfU : Preserves U (first t l).mulVecLin) (htU : Preserves U (turn t l))
    (hfW : Preserves W (first t l).mulVecLin) (htW : Preserves W (turn t l))
    (hbot : U ≠ ⊥) (htop : W ≠ ⊤) (hle : U ≤ W) : U = W := by
  have hu := h.classify hfU htU hbot (fun e => htop (top_unique (e ▸ hle)))
  have hw := h.classify hfW htW (fun e => hbot (bot_unique (e ▸ hle))) htop
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  · rfl
  · exact (hbot ((inf_eq_left.mpr hle).symm.trans large_inf_small)).elim
  · exact (hbot ((inf_eq_right.mpr hle).symm.trans large_inf_small)).elim
  · rfl

end Dwork.FKM.Reduction
