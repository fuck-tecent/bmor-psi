import Conjectures.Goldbach.F2tExp2ApBdhChowla.Part30b4AssemblyFq

-- All-order Gowers U^s exponent doubling over finite characteristic-2 fields.

namespace GoldbachF2tExp2GowersAux.Part30d

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part1
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2BdhAux.Part30a
open GoldbachF2tExp2BdhAux.Part30b
open scoped Classical

/-! ## §1. Gowers `U^s` Norm Power & Inductive `U^2` Reduction -/

section GowersGeneral

/-- Normalized `2^s`-th power of the Gowers `U^s` norm on a finite additive abelian group `G`. -/
noncomputable def gowersNormPowK {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℝ) : ℝ :=
  (1 / (Fintype.card G : ℝ) ^ (s + 1)) *
    ∑ x : G, ∑ hs : Fin s → G, ∏ ε : Fin s → Bool, f (x + ∑ j : Fin s, if ε j then hs j else 0)

/-- Iterated multiplicative derivative `Δ_{H'} f(x) = ∏_{ω : Fin r → Bool} f(x + ∑_j ω_j H'_j)`. -/
noncomputable def iterDeltaK {G : Type*} [AddCommGroup G] {r : ℕ}
    (H' : Fin r → G) (f : G → ℝ) (x : G) : ℝ :=
  ∏ ω : Fin r → Bool, f (x + ∑ j : Fin r, if ω j then H' j else 0)

private def eFin2Sum_30d4 (s : ℕ) (hs : 2 ≤ s) : Fin 2 ⊕ Fin (s - 2) ≃ Fin s where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨j.1 + 2, by omega⟩
  invFun k := if hk : k.1 < 2 then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - 2, by omega⟩
  left_inv x := by
    rcases x with i | j
    · simp [i.2]
    · dsimp only
      rw [dif_neg (show ¬ (j.1 + 2 < 2) by omega)]
      exact congrArg Sum.inr (Fin.ext (by simp))
  right_inv k := by
    dsimp only; split_ifs with hk
    · ext; rfl
    · ext; dsimp only; omega

private def splitFun2Equiv_30d4 {α : Type*} (s : ℕ) (hs : 2 ≤ s) :
    (Fin 2 → α) × (Fin (s - 2) → α) ≃ (Fin s → α) where
  toFun p k := if hk : k.1 < 2 then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - 2, by omega⟩
  invFun f := (fun i => f ⟨i.1, by omega⟩, fun j => f ⟨j.1 + 2, by omega⟩)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · funext i; simp [i.2]
    · funext j; dsimp only
      rw [dif_neg (show ¬ (j.1 + 2 < 2) by omega)]
      exact congrArg p.2 (Fin.ext (by simp))
  right_inv f := by
    funext k; dsimp only; split_ifs with hk
    · rfl
    · congr 1; ext; dsimp only; omega

private theorem sum_splitFun2Equiv_30d4 {G : Type*} [AddCommGroup G] (s : ℕ) (hs : 2 ≤ s)
    (H₂ : Fin 2 → G) (H' : Fin (s - 2) → G) (ε₂ : Fin 2 → Bool) (ω : Fin (s - 2) → Bool) :
    (∑ j : Fin s, if splitFun2Equiv_30d4 s hs (ε₂, ω) j then splitFun2Equiv_30d4 s hs (H₂, H') j else 0) =
      (∑ i : Fin 2, if ε₂ i then H₂ i else 0) + (∑ j : Fin (s - 2), if ω j then H' j else 0) := by
  rw [← Equiv.sum_comp (eFin2Sum_30d4 s hs), Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : splitFun2Equiv_30d4 s hs (ε₂, ω) (eFin2Sum_30d4 s hs (Sum.inl i)) = ε₂ i := by
      dsimp only [eFin2Sum_30d4, splitFun2Equiv_30d4, Equiv.coe_fn_mk]
      rw [dite_eq_left i.2]
    have h2 : splitFun2Equiv_30d4 s hs (H₂, H') (eFin2Sum_30d4 s hs (Sum.inl i)) = H₂ i := by
      dsimp only [eFin2Sum_30d4, splitFun2Equiv_30d4, Equiv.coe_fn_mk]
      rw [dite_eq_left i.2]
    simp only [h1, h2]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have hlt : ¬ (j.1 + 2 < 2) := by omega
    have hj : (⟨j.1 + 2 - 2, by omega⟩ : Fin (s - 2)) = j := Fin.ext (by simp)
    have h1 : splitFun2Equiv_30d4 s hs (ε₂, ω) (eFin2Sum_30d4 s hs (Sum.inr j)) = ω j := by
      simp only [eFin2Sum_30d4, splitFun2Equiv_30d4, Equiv.coe_fn_mk, hlt, ↓reduceDIte, hj]
    have h2 : splitFun2Equiv_30d4 s hs (H₂, H') (eFin2Sum_30d4 s hs (Sum.inr j)) = H' j := by
      simp only [eFin2Sum_30d4, splitFun2Equiv_30d4, Equiv.coe_fn_mk, hlt, ↓reduceDIte, hj]
    simp only [h1, h2]

/-- Inductive `U^2` reduction identity for all `s ≥ 2`:
`gowersNormPowK s f = |G|^{-(s - 2)} ∑_{H' : Fin (s - 2) → G} gowersNormPowK 2 (iterDeltaK H' f)`. -/
theorem gowers_inductive_u2_identity_K {G : Type*} [AddCommGroup G] [Fintype G]
    (s : ℕ) (hs : 2 ≤ s) (f : G → ℝ) :
    gowersNormPowK s f =
      (1 / (Fintype.card G : ℝ) ^ (s - 2)) *
        ∑ H' : Fin (s - 2) → G, gowersNormPowK 2 (iterDeltaK H' f) := by
  unfold gowersNormPowK
  have hpow : (Fintype.card G : ℝ) ^ (s + 1) = (Fintype.card G : ℝ) ^ (s - 2) * (Fintype.card G : ℝ) ^ (2 + 1) := by
    rw [← pow_add]; congr 1; omega
  have hdiv : 1 / ((Fintype.card G : ℝ) ^ (s - 2) * (Fintype.card G : ℝ) ^ (2 + 1)) =
      (1 / (Fintype.card G : ℝ) ^ (s - 2)) * (1 / (Fintype.card G : ℝ) ^ (2 + 1)) := by ring
  rw [hpow, hdiv, mul_assoc]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  have hreidx : (∑ x : G, ∑ hs' : Fin s → G,
        ∏ ε : Fin s → Bool, f (x + ∑ j : Fin s, if ε j then hs' j else 0)) =
      ∑ x : G, ∑ H₂ : Fin 2 → G, ∑ H' : Fin (s - 2) → G,
        ∏ ε₂ : Fin 2 → Bool, iterDeltaK H' f (x + ∑ i : Fin 2, if ε₂ i then H₂ i else 0) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Equiv.sum_comp (splitFun2Equiv_30d4 s hs), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun H₂ _ => Finset.sum_congr rfl (fun H' _ => ?_))
    rw [← Equiv.prod_comp (splitFun2Equiv_30d4 s hs), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl (fun ε₂ _ => ?_)
    unfold iterDeltaK
    refine Finset.prod_congr rfl (fun ω _ => ?_)
    rw [sum_splitFun2Equiv_30d4 s hs H₂ H' ε₂ ω, add_assoc]
  rw [hreidx]
  have hswap1 : (∑ x : G, ∑ H₂ : Fin 2 → G, ∑ H' : Fin (s - 2) → G,
        ∏ ε₂ : Fin 2 → Bool, iterDeltaK H' f (x + ∑ i : Fin 2, if ε₂ i then H₂ i else 0)) =
      ∑ x : G, ∑ H' : Fin (s - 2) → G, ∑ H₂ : Fin 2 → G,
        ∏ ε₂ : Fin 2 → Bool, iterDeltaK H' f (x + ∑ i : Fin 2, if ε₂ i then H₂ i else 0) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hswap1, Finset.sum_comm]

private theorem abs_finset_prod_le_one_30d4 {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    exact (mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

theorem gowersNormPowK_two_le_one {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℝ} (hf : ∀ x, |f x| ≤ 1) : gowersNormPowK 2 f ≤ 1 := by
  unfold gowersNormPowK
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hprod : ∀ x : G, ∀ H : Fin 2 → G,
      (∏ ε : Fin 2 → Bool, f (x + ∑ i : Fin 2, if ε i then H i else 0)) ≤ 1 := fun x H =>
    (le_abs_self _).trans (abs_finset_prod_le_one_30d4 Finset.univ _ (fun _ _ => hf _))
  calc _ ≤ (1 / (Fintype.card G : ℝ) ^ (2 + 1)) * ∑ _x : G, ∑ _H : Fin 2 → G, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun H _ => hprod x H)))
          (by positivity)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; field_simp [hGpos.ne']

theorem gowersNormPowK_le_one {G : Type*} [AddCommGroup G] [Fintype G]
    {s : ℕ} (hs : 2 ≤ s) {f : G → ℝ} (hf : ∀ x, |f x| ≤ 1) : gowersNormPowK s f ≤ 1 := by
  rw [gowers_inductive_u2_identity_K s hs]
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  calc _ ≤ (1 / (Fintype.card G : ℝ) ^ (s - 2)) * ∑ _H' : Fin (s - 2) → G, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H' _ =>
          gowersNormPowK_two_le_one (fun x => by
            unfold iterDeltaK
            exact abs_finset_prod_le_one_30d4 Finset.univ _ (fun _ _ => hf _))))
          (by positivity)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [Nat.cast_pow]; field_simp [hGpos.ne']

/-! ## §2. Discrete Walsh–Fourier Parseval & `U^2` Control on Exponent-2 Groups -/

private def zmod2ModuleOfTwo_30d4 {G : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) : Module (ZMod 2) G :=
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  { smul := fun a x => if a = 0 then 0 else x,
    one_smul := fun x => show (if (1 : ZMod 2) = 0 then (0 : G) else x) = x by simp,
    mul_smul := fun a b x => show (if a * b = 0 then (0 : G) else x) =
      (if a = 0 then 0 else if b = 0 then 0 else x) by
      rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;> simp,
    smul_zero := fun a => show (if a = 0 then (0 : G) else 0) = 0 by simp,
    smul_add := fun a x y => show (if a = 0 then (0 : G) else x + y) =
      (if a = 0 then 0 else x) + (if a = 0 then 0 else y) by
      rcases hcases a with rfl | rfl <;> simp, add_smul := fun a b x =>
      show (if a + b = 0 then (0 : G) else x) =
      (if a = 0 then 0 else x) + (if b = 0 then 0 else x) by
      rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
      · simp
      · simp
      · simp
      · rw [CharTwo.add_self_eq_zero]; simp [h2 x],
    zero_smul := fun x => show (if (0 : ZMod 2) = 0 then (0 : G) else x) = 0 by simp }

private theorem exists_char_ne_zero_30d4 {G : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {x : G} (hx : x ≠ 0) :
    ∃ γ : G →+ ZMod 2, γ x = 1 := by
  let _ : Module (ZMod 2) G := zmod2ModuleOfTwo_30d4 h2
  let B := Module.Basis.ofVectorSpace (ZMod 2) G
  have hex : ∃ i, B.repr x i ≠ 0 := by
    by_contra hall; push Not at hall
    apply hx; apply B.repr.injective; ext i; simpa using hall i
  obtain ⟨i, hi⟩ := hex
  refine ⟨(B.coord i).toAddMonoidHom, ?_⟩
  have hv : B.coord i x = B.repr x i := rfl
  change B.coord i x = 1; rw [hv]
  generalize h : B.repr x i = c at hi ⊢
  fin_cases c
  · exact absurd rfl hi
  · rfl

private noncomputable def fintypeDualZMod2_30d4 {G : Type*} [AddCommGroup G] [Fintype G] :
    Fintype (G →+ ZMod 2) :=
  Fintype.ofInjective (fun γ : G →+ ZMod 2 => (γ : G → ZMod 2)) (fun _ _ h => DFunLike.coe_injective h)

private theorem sum_dual_signZ2_30d4 {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) (x : G) :
    letI : Fintype (G →+ ZMod 2) := fintypeDualZMod2_30d4
    (∑ γ : G →+ ZMod 2, (signZ2 (γ x) : ℝ)) = if x = 0 then (Fintype.card (G →+ ZMod 2) : ℝ) else 0 := by
  let _ : Fintype (G →+ ZMod 2) := fintypeDualZMod2_30d4
  by_cases hx : x = 0
  · subst hx; simp [signZ2_zero]
  · rw [if_neg hx]
    obtain ⟨γ₀, hγ₀⟩ := exists_char_ne_zero_30d4 h2 hx
    have hshift : (∑ γ : G →+ ZMod 2, (signZ2 (γ x) : ℝ)) =
        ∑ γ : G →+ ZMod 2, (signZ2 ((γ + γ₀) x) : ℝ) :=
      (Equiv.sum_comp (Equiv.addRight γ₀) (fun γ : G →+ ZMod 2 => (signZ2 (γ x) : ℝ))).symm
    have hneg : (∑ γ : G →+ ZMod 2, (signZ2 ((γ + γ₀) x) : ℝ)) =
        -(∑ γ : G →+ ZMod 2, (signZ2 (γ x) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      simp only [AddMonoidHom.add_apply, signZ2_add, hγ₀, signZ2_one, Int.cast_mul, Int.cast_neg,
        Int.cast_one]
      ring
    linarith

private theorem sum_primal_signZ2_30d4 {G : Type*} [AddCommGroup G] [Fintype G] (γ : G →+ ZMod 2) :
    (∑ x : G, (signZ2 (γ x) : ℝ)) = if γ = 0 then (Fintype.card G : ℝ) else 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp [signZ2_zero]
  · rw [if_neg hγ]
    have hex : ∃ x₀ : G, γ x₀ = 1 := by
      by_contra hall; push Not at hall
      apply hγ; ext x; have hx := hall x; generalize h : γ x = c at hx ⊢
      fin_cases c
      · rfl
      · exact absurd rfl hx
    obtain ⟨x₀, hx₀⟩ := hex
    have hshift : (∑ x : G, (signZ2 (γ x) : ℝ)) = ∑ x : G, (signZ2 (γ (x + x₀)) : ℝ) :=
      (Equiv.sum_comp (Equiv.addRight x₀) (fun x : G => (signZ2 (γ x) : ℝ))).symm
    have hneg : (∑ x : G, (signZ2 (γ (x + x₀)) : ℝ)) = -(∑ x : G, (signZ2 (γ x) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [map_add, signZ2_add, hx₀, signZ2_one]; push_cast; ring
    linarith

private theorem card_dual_eq_card_30d4 {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) :
    letI : Fintype (G →+ ZMod 2) := fintypeDualZMod2_30d4
    (Fintype.card (G →+ ZMod 2) : ℝ) = (Fintype.card G : ℝ) := by
  let _ : Fintype (G →+ ZMod 2) := fintypeDualZMod2_30d4
  have h1 : (∑ x : G, ∑ γ : G →+ ZMod 2, (signZ2 (γ x) : ℝ)) = (Fintype.card (G →+ ZMod 2) : ℝ) := by
    simp_rw [sum_dual_signZ2_30d4 h2]; simp
  have h2' : (∑ γ : G →+ ZMod 2, ∑ x : G, (signZ2 (γ x) : ℝ)) = (Fintype.card G : ℝ) := by
    simp_rw [sum_primal_signZ2_30d4]; simp
  rw [← h1, Finset.sum_comm, h2']

/-- Discrete Walsh–Fourier coefficient of `f : G → ℝ` at `γ : G →+ ZMod 2`. -/
noncomputable def walshHatK {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) (γ : G →+ ZMod 2) : ℝ :=
  (1 / (Fintype.card G : ℝ)) * ∑ x : G, (signZ2 (γ x) : ℝ) * f x

private theorem parseval_L2_30d4 {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) (f : G → ℝ) :
    letI : Fintype (G →+ ZMod 2) := fintypeDualZMod2_30d4
    (∑ γ : G →+ ZMod 2, (walshHatK f γ) ^ 2) = (1 / (Fintype.card G : ℝ)) * ∑ x : G, (f x) ^ 2 := by
  let _ : Fintype (G →+ ZMod 2) := fintypeDualZMod2_30d4
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hexp : ∀ γ : G →+ ZMod 2,
      (walshHatK f γ) ^ 2 =
      (1 / (Fintype.card G : ℝ) ^ 2) * ∑ x : G, ∑ y : G, (signZ2 (γ (x + y)) : ℝ) * (f x * f y) := fun γ => by
    unfold walshHatK; rw [mul_pow, one_div_pow]
    congr 1; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [map_add, signZ2_add, Int.cast_mul]; ring
  simp_rw [hexp]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hswap : (∑ x : G, ∑ γ : G →+ ZMod 2, ∑ y : G, (signZ2 (γ (x + y)) : ℝ) * (f x * f y)) =
      ∑ x : G, ∑ y : G, (f x * f y) * ∑ γ : G →+ ZMod 2, (signZ2 (γ (x + y)) : ℝ) :=
    Finset.sum_congr rfl (fun x _ => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring))
  rw [hswap]
  have hdiag : ∀ x : G,
      (∑ y : G, (f x * f y) * ∑ γ : G →+ ZMod 2, (signZ2 (γ (x + y)) : ℝ)) =
      (Fintype.card G : ℝ) * (f x) ^ 2 := fun x => by
    simp_rw [sum_dual_signZ2_30d4 h2, card_dual_eq_card_30d4 h2]
    rw [Finset.sum_eq_single x]
    · rw [h2 x, if_pos rfl]; ring
    · intro y _ hyx
      have hne : x + y ≠ 0 := fun h0 => hyx (by
        calc y = (x + x) + y := by rw [h2 x, zero_add]
          _ = x + (x + y) := by abel
          _ = x := by rw [h0, add_zero])
      rw [if_neg hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ x) hnot
  simp_rw [hdiag, ← Finset.mul_sum]
  field_simp [hGpos.ne']

private theorem gowersNormPowK_two_eq_three_sum_30d4 {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℝ) :
    gowersNormPowK 2 f =
      (1 / (Fintype.card G : ℝ) ^ 3) *
        ∑ x : G, ∑ a : G, ∑ b : G, f x * f (x + a) * f (x + b) * f (x + a + b) := by
  unfold gowersNormPowK
  congr 1
  let eG : G × G ≃ (Fin 2 → G) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2,
      invFun := fun H => (H 0, H 1),
      left_inv := fun ⟨_, _⟩ => rfl,
      right_inv := fun H => by funext i; fin_cases i <;> rfl }
  let eB : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2,
      invFun := fun ε => (ε 0, ε 1),
      left_inv := fun ⟨_, _⟩ => rfl,
      right_inv := fun ε => by funext i; fin_cases i <;> rfl }
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Equiv.sum_comp eG, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [← Equiv.prod_comp eB, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, Fin.sum_univ_two, eG, eB, Equiv.coe_fn_mk,
    ↓reduceIte, Fin.isValue, one_ne_zero, Bool.false_eq_true, add_zero, zero_add]
  rw [← add_assoc x a b]; ring

private theorem gowersNormPowK_two_eq_sum_walshHat_pow_four_30d4 {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) (f : G → ℝ) :
    letI : Fintype (G →+ ZMod 2) := fintypeDualZMod2_30d4
    gowersNormPowK 2 f = ∑ γ : G →+ ZMod 2, (walshHatK f γ) ^ 4 := by
  let _ : Fintype (G →+ ZMod 2) := fintypeDualZMod2_30d4
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  rw [gowersNormPowK_two_eq_three_sum_30d4]
  symm
  have h4 : ∀ γ : G →+ ZMod 2,
      (walshHatK f γ) ^ 4 =
      (1 / (Fintype.card G : ℝ) ^ 4) *
        ∑ x₁ : G, ∑ x₂ : G, ∑ x₃ : G, ∑ x₄ : G,
          (signZ2 (γ (x₁ + x₂ + x₃ + x₄)) : ℝ) * (f x₁ * f x₂ * f x₃ * f x₄) := fun γ => by
    unfold walshHatK; rw [mul_pow, one_div_pow]
    congr 1
    set a : G → ℝ := fun x => (signZ2 (γ x) : ℝ) * f x
    have hpow4 : (∑ x : G, a x) ^ 4 = ∑ x₁ : G, ∑ x₂ : G, ∑ x₃ : G, ∑ x₄ : G, a x₁ * a x₂ * a x₃ * a x₄ := by
      have hmul : ∀ u v : G → ℝ, (∑ x : G, u x) * (∑ y : G, v y) = ∑ x : G, ∑ y : G, u x * v y := fun u v => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => Finset.mul_sum _ _ _)
      rw [show (∑ x : G, a x) ^ 4 = ((∑ x : G, a x) * (∑ x : G, a x)) * ((∑ x : G, a x) * (∑ x : G, a x)) by ring,
        hmul a a, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x₃ _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x₄ _ => by ring)
    rw [hpow4]
    refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ =>
      Finset.sum_congr rfl (fun x₃ _ => Finset.sum_congr rfl (fun x₄ _ => ?_))))
    dsimp only [a]; simp only [map_add, signZ2_add, Int.cast_mul]; ring
  simp_rw [h4]; rw [← Finset.mul_sum]
  have hcomm : (∑ γ : G →+ ZMod 2, ∑ x₁ : G, ∑ x₂ : G, ∑ x₃ : G, ∑ x₄ : G,
        (signZ2 (γ (x₁ + x₂ + x₃ + x₄)) : ℝ) * (f x₁ * f x₂ * f x₃ * f x₄)) =
      ∑ x₁ : G, ∑ x₂ : G, ∑ x₃ : G, ∑ x₄ : G, (f x₁ * f x₂ * f x₃ * f x₄) *
        ∑ γ : G →+ ZMod 2, (signZ2 (γ (x₁ + x₂ + x₃ + x₄)) : ℝ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x₃ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x₄ _ => ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hcomm]
  have hcol : ∀ x₁ x₂ x₃ : G,
      (∑ x₄ : G, (f x₁ * f x₂ * f x₃ * f x₄) *
        ∑ γ : G →+ ZMod 2, (signZ2 (γ (x₁ + x₂ + x₃ + x₄)) : ℝ)) =
      (Fintype.card G : ℝ) * (f x₁ * f x₂ * f x₃ * f (x₁ + x₂ + x₃)) := fun x₁ x₂ x₃ => by
    simp_rw [sum_dual_signZ2_30d4 h2, card_dual_eq_card_30d4 h2]
    rw [Finset.sum_eq_single (x₁ + x₂ + x₃)]
    · rw [h2 (x₁ + x₂ + x₃), if_pos rfl]; ring
    · intro x₄ _ hne
      have hnz : x₁ + x₂ + x₃ + x₄ ≠ 0 := fun h0 => hne (by
        calc x₄ = ((x₁ + x₂ + x₃) + (x₁ + x₂ + x₃)) + x₄ := by rw [h2 _, zero_add]
          _ = (x₁ + x₂ + x₃) + (x₁ + x₂ + x₃ + x₄) := by abel
          _ = x₁ + x₂ + x₃ := by rw [h0, add_zero])
      rw [if_neg hnz, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp_rw [hcol, ← Finset.mul_sum]
  have hreidx : (∑ x₁ : G, ∑ x₂ : G, ∑ x₃ : G, f x₁ * f x₂ * f x₃ * f (x₁ + x₂ + x₃)) =
      ∑ x : G, ∑ a : G, ∑ b : G, f x * f (x + a) * f (x + b) * f (x + a + b) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hbij : (∑ x₂ : G, ∑ x₃ : G, f x * f x₂ * f x₃ * f (x + x₂ + x₃)) =
        ∑ a : G, ∑ b : G, f x * f (x + a) * f (x + b) * f (x + (x + a) + (x + b)) := by
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      exact (Equiv.sum_comp (Equiv.addLeft x)
        (fun x₃ => f x * f (x + a) * f x₃ * f (x + (x + a) + x₃))).symm
    rw [hbij]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    have hx3 : x + (x + a) + (x + b) = x + a + b := by
      calc x + (x + a) + (x + b) = (x + x) + x + a + b := by abel
        _ = x + a + b := by rw [h2 x, zero_add]
    rw [hx3]
  rw [hreidx]
  field_simp [hGpos.ne']

/-- `U^2` control by uniform Walsh `L^∞` bound + `L^2` Parseval. -/
theorem gowersNormPowK_two_le_sq_of_walshHat_le {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) {f : G → ℝ} (hf1 : ∀ x, |f x| ≤ 1)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ γ : G →+ ZMod 2, |walshHatK f γ| ≤ B) :
    gowersNormPowK 2 f ≤ B ^ 2 := by
  let _ : Fintype (G →+ ZMod 2) := fintypeDualZMod2_30d4
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  rw [gowersNormPowK_two_eq_sum_walshHat_pow_four_30d4 h2]
  have h1 : (∑ γ : G →+ ZMod 2, (walshHatK f γ) ^ 4) ≤ B ^ 2 * ∑ γ : G →+ ZMod 2, (walshHatK f γ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun γ _ => ?_)
    have hsq : (walshHatK f γ) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB γ) 2
    calc (walshHatK f γ) ^ 4 = (walshHatK f γ) ^ 2 * (walshHatK f γ) ^ 2 := by ring
      _ ≤ B ^ 2 * (walshHatK f γ) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hL2 : (1 / (Fintype.card G : ℝ)) * ∑ x : G, (f x) ^ 2 ≤ 1 := by
    calc _ ≤ (1 / (Fintype.card G : ℝ)) * ∑ _x : G, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hf1 x))) (by positivity)
      _ = 1 := by simp [hGpos.ne']
  have _ := hB_nn
  calc _ ≤ B ^ 2 * ∑ γ : G →+ ZMod 2, (walshHatK f γ) ^ 2 := h1
    _ = B ^ 2 * ((1 / (Fintype.card G : ℝ)) * ∑ x : G, (f x) ^ 2) := by rw [parseval_L2_30d4 h2]
    _ ≤ B ^ 2 * 1 := mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
    _ = B ^ 2 := mul_one _

end GowersGeneral

/-! ## §3. Polynomial Coordinate Bridges & All-Order Gowers `U^s` over `K[X]` -/

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Monic degree-`n` polynomial parameterized by its lower `n` coefficients `c : Fin n → K`. -/
noncomputable def monicPolyK (n : ℕ) (c : Fin n → K) : K[X] :=
  Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

/-- Degree-`< n` polynomial parameterized by its coefficients `c : Fin n → K`. -/
noncomputable def degLTPolyK (n : ℕ) (c : Fin n → K) : K[X] :=
  ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

/-- Additive projection `p ↦ (p.coeff 0, ..., p.coeff (n - 1))` from `K[X]` to `Fin n → K`. -/
noncomputable def polyToCoeffHom (K : Type*) [Field K] (n : ℕ) : K[X] →+ (Fin n → K) where
  toFun p := fun j => p.coeff j.1
  map_zero' := by ext j; simp
  map_add' p q := by ext j; simp [Polynomial.coeff_add]

omit [Fintype K] [CharP K 2] in
theorem degLTPolyK_zero (n : ℕ) : degLTPolyK (K := K) n 0 = 0 := by
  unfold degLTPolyK; simp

omit [Fintype K] [CharP K 2] in
theorem degLTPolyK_add (n : ℕ) (c₁ c₂ : Fin n → K) :
    degLTPolyK n (c₁ + c₂) = degLTPolyK n c₁ + degLTPolyK n c₂ := by
  unfold degLTPolyK
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [Pi.add_apply, map_add, add_mul]

omit [Fintype K] [CharP K 2] in
theorem degLTPolyK_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → Fin n → K) :
    degLTPolyK n (∑ i ∈ s, f i) = ∑ i ∈ s, degLTPolyK n (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [degLTPolyK_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, degLTPolyK_add, ih]

omit [Fintype K] [CharP K 2] in
theorem monicPolyK_add (n : ℕ) (c₁ c₂ : Fin n → K) :
    monicPolyK n (c₁ + c₂) = monicPolyK n c₁ + degLTPolyK n c₂ := by
  unfold monicPolyK
  change Polynomial.X ^ n + degLTPolyK n (c₁ + c₂) = (Polynomial.X ^ n + degLTPolyK n c₁) + degLTPolyK n c₂
  rw [degLTPolyK_add, add_assoc]

omit [Fintype K] [CharP K 2] in
theorem coeff_degLTPolyK_of_lt {n k : ℕ} (hk : k < n) (c : Fin n → K) :
    (degLTPolyK n c).coeff k = c ⟨k, hk⟩ := by
  unfold degLTPolyK
  rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
  · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  · intro j _ hne
    have hval : j.1 ≠ k := fun h => hne (Fin.ext h)
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, hval.symm]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

omit [Fintype K] [CharP K 2] in
theorem coeff_degLTPolyK_of_ge {n k : ℕ} (hk : n ≤ k) (c : Fin n → K) :
    (degLTPolyK n c).coeff k = 0 := by
  unfold degLTPolyK
  rw [← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have hne : k ≠ j.1 := by omega
  simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, hne]

omit [Fintype K] [CharP K 2] in
theorem degLTPolyK_mem_degreeLT (n : ℕ) (c : Fin n → K) :
    degLTPolyK n c ∈ Polynomial.degreeLT K n := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro k hk; exact coeff_degLTPolyK_of_ge hk c

omit [Fintype K] [CharP K 2] in
theorem degLTPolyK_natDegree_lt {n : ℕ} (hn : 1 ≤ n) (c : Fin n → K) :
    (degLTPolyK n c).natDegree < n := by
  by_cases h0 : degLTPolyK n c = 0
  · rw [h0, Polynomial.natDegree_zero]; omega
  · have hmem := Polynomial.mem_degreeLT.mp (degLTPolyK_mem_degreeLT n c)
    rw [Polynomial.degree_eq_natDegree h0] at hmem
    exact WithBot.coe_lt_coe.mp hmem

omit [Fintype K] [CharP K 2] in
theorem polyToCoeffHom_degLTPolyK (n : ℕ) (c : Fin n → K) :
    polyToCoeffHom K n (degLTPolyK n c) = c := by
  funext j
  change (degLTPolyK n c).coeff j.1 = c j
  exact coeff_degLTPolyK_of_lt j.2 c

omit [Fintype K] [CharP K 2] in
theorem degLTPolyK_injective (n : ℕ) : Function.Injective (degLTPolyK (K := K) n) := by
  intro c₁ c₂ heq
  have h := congrArg (polyToCoeffHom K n) heq
  rwa [polyToCoeffHom_degLTPolyK, polyToCoeffHom_degLTPolyK] at h

omit [Fintype K] [CharP K 2] in
theorem polyToCoeffHom_monicPolyK (n : ℕ) (c : Fin n → K) :
    polyToCoeffHom K n (monicPolyK n c) = c := by
  funext j
  change (Polynomial.X ^ n + degLTPolyK n c).coeff j.1 = c j
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt j.2), zero_add]
  exact coeff_degLTPolyK_of_lt j.2 c

omit [Fintype K] [CharP K 2] in
theorem monicPolyK_mem_monicDegK (n : ℕ) (c : Fin n → K) :
    (monicPolyK n c).Monic ∧ (monicPolyK n c).natDegree = n := by
  have hlt : (degLTPolyK n c).degree < (Polynomial.X ^ n : K[X]).degree := by
    rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp (degLTPolyK_mem_degreeLT n c)
  change (Polynomial.X ^ n + degLTPolyK n c).Monic ∧ (Polynomial.X ^ n + degLTPolyK n c).natDegree = n
  exact ⟨(Polynomial.monic_X_pow n).add_of_left hlt, by
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt),
      Polynomial.natDegree_X_pow]⟩

/-- Canonical bijection `(Fin n → K) ≃ MonicDegK K n` sending `c ↦ monicPolyK n c`. -/
noncomputable def coeffToMonicDegEquiv (K : Type*) [Field K] (n : ℕ) :
    (Fin n → K) ≃ MonicDegK K n where
  toFun c := ⟨monicPolyK n c, monicPolyK_mem_monicDegK n c⟩
  invFun F := polyToCoeffHom K n F.1
  left_inv c := polyToCoeffHom_monicPolyK n c
  right_inv F := Subtype.ext (by
    ext k
    change (Polynomial.X ^ n + degLTPolyK n (polyToCoeffHom K n F.1)).coeff k = F.1.coeff k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    by_cases hlt : k < n
    · rw [if_neg (Nat.ne_of_lt hlt), zero_add, coeff_degLTPolyK_of_lt hlt]; rfl
    · rw [coeff_degLTPolyK_of_ge (by omega), add_zero]
      by_cases heq : k = n
      · subst heq; rw [if_pos rfl]; symm; have h := F.2.1.coeff_natDegree; rwa [F.2.2] at h
      · rw [if_neg heq, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)])

/-- Shifted Möbius product `c ↦ ∏_i μ_K(monicPolyK n c + h_i)` on `Fin n → K`. -/
noncomputable def prodMuCoordK {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (c : Fin n → K) : ℝ :=
  ∏ i : Fin L, (muK (monicPolyK n c + h i) : ℝ)

omit [Fintype K] [CharP K 2] in
theorem abs_prodMuCoordK_le_one {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (c : Fin n → K) :
    |prodMuCoordK h n c| ≤ 1 := by
  unfold prodMuCoordK
  exact abs_finset_prod_le_one_30d4 Finset.univ _ (fun i _ => by
    unfold muK; split_ifs <;> simp [abs_pow])

private noncomputable def finBoolEquiv_30d4 (r : ℕ) : Fin (2 ^ r) ≃ (Fin r → Bool) :=
  ((Fintype.equivFin (Fin r → Bool)).trans (finCongr (by simp))).symm

private noncomputable def flatShiftsK {L r n : ℕ} (h : Fin L → K[X])
    (H' : Fin r → (Fin n → K)) : Fin (L * 2 ^ r) → K[X] :=
  let e1 : Fin (L * 2 ^ r) ≃ Fin L × Fin (2 ^ r) := finProdFinEquiv.symm
  let e2 : Fin (2 ^ r) ≃ (Fin r → Bool) := finBoolEquiv_30d4 r
  fun idx =>
    let p := e1 idx
    h p.1 + degLTPolyK n (∑ j : Fin r, if e2 p.2 j then H' j else 0)

private theorem bad_shift_tuple_density_le_K {L r n : ℕ} {h : Fin L → K[X]}
    (hinj : Function.Injective h) :
    (((Finset.univ : Finset (Fin r → (Fin n → K))).filter
      (fun H' => ¬ Function.Injective (flatShiftsK h H'))).card : ℝ) /
      ((qK K : ℝ) ^ n) ^ r ≤ ((L * L * 2 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  let G := Fin n → K
  have hGcard : Fintype.card G = qK K ^ n := by
    simp [G, qK, Fintype.card_fun, Fintype.card_fin]
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set Masks := (Finset.univ : Finset (Fin r → Bool)).filter (fun ν => ∃ j : Fin r, ν j = true)
  set Pairs := (Finset.univ : Finset (Fin L × Fin L))
  let BadSlice : (Fin L × Fin L) → (Fin r → Bool) → Finset (Fin r → G) := fun p ν =>
    Finset.univ.filter (fun H' =>
      (∑ j : Fin r, if ν j then degLTPolyK n (H' j) else 0) = h p.1 + h p.2)
  have hcov : (Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShiftsK h H')) ⊆
      Pairs.biUnion (fun p => Masks.biUnion (fun ν => BadSlice p ν)) := by
    intro H' hH'
    have hnot := (Finset.mem_filter.mp hH').2
    unfold Function.Injective at hnot; push Not at hnot
    obtain ⟨idx₁, idx₂, heq, hne⟩ := hnot
    let e1 : Fin (L * 2 ^ r) ≃ Fin L × Fin (2 ^ r) := finProdFinEquiv.symm
    let e2 : Fin (2 ^ r) ≃ (Fin r → Bool) := finBoolEquiv_30d4 r
    set p₁ := e1 idx₁; set p₂ := e1 idx₂
    set ω₁ := e2 p₁.2; set ω₂ := e2 p₂.2
    have hω_ne : ω₁ ≠ ω₂ := by
      intro hω; apply hne
      have hp2 : p₁.2 = p₂.2 := e2.injective hω
      dsimp only [flatShiftsK] at heq
      have h1 : h p₁.1 = h p₂.1 := by
        have hsum_eq : degLTPolyK n (∑ j : Fin r, if ω₁ j then H' j else 0) =
            degLTPolyK n (∑ j : Fin r, if ω₂ j then H' j else 0) := by rw [hω]
        change h p₁.1 + degLTPolyK n (∑ j : Fin r, if ω₁ j then H' j else 0) =
          h p₂.1 + degLTPolyK n (∑ j : Fin r, if ω₂ j then H' j else 0) at heq
        rw [hsum_eq] at heq; exact add_right_cancel heq
      exact e1.injective (Prod.ext (hinj h1) hp2)
    let ν : Fin r → Bool := fun j => xor (ω₁ j) (ω₂ j)
    have hν_nz : ∃ j : Fin r, ν j = true := by
      by_contra hall; push Not at hall; apply hω_ne; funext j
      have hj := hall j; dsimp only [ν] at hj
      cases h1 : ω₁ j <;> cases h2 : ω₂ j <;> simp_all
    refine Finset.mem_biUnion.mpr ⟨(p₁.1, p₂.1), Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν_nz⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
    have hsum_xor : (∑ j : Fin r, if ν j then degLTPolyK n (H' j) else 0) =
        (∑ j : Fin r, if ω₁ j then degLTPolyK n (H' j) else 0) +
        ∑ j : Fin r, if ω₂ j then degLTPolyK n (H' j) else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [ν]
      have hxor_ite : ∀ (b₁ b₂ : Bool) (x : K[X]),
          (if xor b₁ b₂ then x else 0) = (if b₁ then x else 0) + (if b₂ then x else 0) := by
        intro b₁ b₂ x; cases b₁ <;> cases b₂ <;> simp [add_self_polyK]
      exact hxor_ite (ω₁ j) (ω₂ j) (degLTPolyK n (H' j))
    have hdeg_lin : ∀ ω : Fin r → Bool,
        degLTPolyK n (∑ j : Fin r, if ω j then H' j else 0) =
        ∑ j : Fin r, if ω j then degLTPolyK n (H' j) else 0 := fun ω => by
      rw [degLTPolyK_sum]
      exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp [degLTPolyK_zero])
    rw [hsum_xor, ← hdeg_lin ω₁, ← hdeg_lin ω₂]
    change h p₁.1 + degLTPolyK n (∑ j : Fin r, if ω₁ j then H' j else 0) =
      h p₂.1 + degLTPolyK n (∑ j : Fin r, if ω₂ j then H' j else 0) at heq
    calc degLTPolyK n (∑ j : Fin r, if ω₁ j then H' j else 0) +
          degLTPolyK n (∑ j : Fin r, if ω₂ j then H' j else 0)
        = (h p₁.1 + degLTPolyK n (∑ j : Fin r, if ω₁ j then H' j else 0)) +
          (h p₂.1 + degLTPolyK n (∑ j : Fin r, if ω₂ j then H' j else 0)) + (h p₁.1 + h p₂.1) := by
            calc _ = degLTPolyK n (∑ j : Fin r, if ω₁ j then H' j else 0) +
                degLTPolyK n (∑ j : Fin r, if ω₂ j then H' j else 0) +
                ((h p₁.1 + h p₁.1) + (h p₂.1 + h p₂.1)) := by simp [add_self_polyK]
              _ = _ := by ring
      _ = h p₁.1 + h p₂.1 := by rw [heq, add_self_polyK, zero_add]
  have hslice_card : ∀ p ∈ Pairs, ∀ ν ∈ Masks, (BadSlice p ν).card * qK K ^ n ≤ (qK K ^ n) ^ r := by
    intro p _ ν hν
    obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hν).2
    let rest : (Fin r → G) → (Fin r → G) := fun H' => Function.update H' j₀ 0
    have hinj_rest : Set.InjOn rest (BadSlice p ν) := by
      intro H₁ h1 H₂ h2 heq
      have h1e := (Finset.mem_filter.mp h1).2; have h2e := (Finset.mem_filter.mp h2).2
      funext j
      by_cases hj : j = j₀
      · subst j
        have hdiff : degLTPolyK n (H₁ j₀) = degLTPolyK n (H₂ j₀) := by
          have hsplit : ∀ H' : Fin r → G, (∑ i : Fin r, if ν i then degLTPolyK n (H' i) else 0) =
              degLTPolyK n (H' j₀) + ∑ i ∈ Finset.univ.erase j₀, if ν i then degLTPolyK n (H' i) else 0 := fun H' => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀]; simp
          have h1' := hsplit H₁; have h2' := hsplit H₂
          have hrest_eq : (∑ i ∈ Finset.univ.erase j₀, if ν i then degLTPolyK n (H₁ i) else 0) =
              ∑ i ∈ Finset.univ.erase j₀, if ν i then degLTPolyK n (H₂ i) else 0 :=
            Finset.sum_congr rfl (fun i hi => by
              have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
              have := congrFun heq i; simp [rest, hne] at this; rw [this])
          rw [h1e] at h1'; rw [h2e] at h2'; rw [hrest_eq] at h1'
          exact add_right_cancel (h1'.symm.trans h2')
        exact degLTPolyK_injective n hdiff
      · have := congrFun heq j; simpa [rest, Function.update, hj] using this
    have hcard_img : ((BadSlice p ν).image rest).card * qK K ^ n ≤ (qK K ^ n) ^ r := by
      have hmul : ((BadSlice p ν).image rest).card * Fintype.card G ≤ Fintype.card (Fin r → G) := by
        have hsub0 : (BadSlice p ν).image rest ⊆ (Finset.univ : Finset (Fin r → G)).filter (fun H => H j₀ = 0) := by
          intro H hH; obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp hH
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rest]⟩
        have hcard0 : ((Finset.univ : Finset (Fin r → G)).filter (fun H => H j₀ = 0)).card * Fintype.card G =
            Fintype.card (Fin r → G) := by
          rw [← Finset.card_univ, ← Finset.card_product]
          refine Finset.card_bij (fun q _ => Function.update q.1 j₀ q.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
            have ha1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
            have ha2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
            have hb : b₁ = b₂ := by have := congrFun heq j₀; simpa using this
            have ha : a₁ = a₂ := by
              funext i; by_cases hi : i = j₀
              · subst i; dsimp only at ha1 ha2; rw [ha1, ha2]
              · have := congrFun heq i; simpa [Function.update, hi] using this
            exact Prod.ext ha hb
          · intro H _
            exact ⟨(Function.update H j₀ 0, H j₀),
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Finset.mem_univ _⟩,
              by funext i; by_cases hi : i = j₀ <;> simp [Function.update, hi]⟩
        exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub0)).trans_eq hcard0
      simpa only [Fintype.card_fun, Fintype.card_fin, hGcard] using hmul
    rwa [Finset.card_image_of_injOn hinj_rest] at hcard_img
  have hnat : ((Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShiftsK h H'))).card *
      qK K ^ n ≤ (L * L * 2 ^ r) * (qK K ^ n) ^ r := by
    have h1 : ((Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShiftsK h H'))).card ≤
        ∑ p ∈ Pairs, ∑ ν ∈ Masks, (BadSlice p ν).card :=
      ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
        (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
    calc _ ≤ (∑ p ∈ Pairs, ∑ ν ∈ Masks, (BadSlice p ν).card) * qK K ^ n := Nat.mul_le_mul_right _ h1
      _ = ∑ p ∈ Pairs, ∑ ν ∈ Masks, (BadSlice p ν).card * qK K ^ n := by simp_rw [Finset.sum_mul]
      _ ≤ ∑ _p ∈ Pairs, ∑ _ν ∈ Masks, (qK K ^ n) ^ r :=
          Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun ν hν => hslice_card p hp ν hν))
      _ = Pairs.card * Masks.card * (qK K ^ n) ^ r := by simp [mul_assoc]
      _ ≤ (L * L * 2 ^ r) * (qK K ^ n) ^ r := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ ?_)
          · simp [Pairs]
          · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  have hq_bound : (((Finset.univ : Finset (Fin r → G)).filter
      (fun H' => ¬ Function.Injective (flatShiftsK h H'))).card : ℝ) / ((qK K : ℝ) ^ n) ^ r ≤
      ((L * L * 2 ^ r : ℕ) : ℝ) / (qK K : ℝ) ^ n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hnat
  have h2_le_q : (2 : ℝ) ^ n ≤ (qK K : ℝ) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast two_le_qK (K := K)) n
  exact hq_bound.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2_le_q)

private theorem gowers_u2_iterDelta_good_le_K {L r n : ℕ} {h : Fin L → K[X]}
    (H' : Fin r → (Fin n → K)) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ γ : K[X] →+ ZMod 2, |fullSpaceWalshCorrK K (flatShiftsK h H') n γ| ≤ B) :
    gowersNormPowK 2 (iterDeltaK H' (prodMuCoordK h n)) ≤ B ^ 2 := by
  have h2 : ∀ x : Fin n → K, x + x = 0 := fun x => by funext j; exact add_self_K (x j)
  have hf1 : ∀ x : Fin n → K, |iterDeltaK H' (prodMuCoordK h n) x| ≤ 1 := fun x => by
    unfold iterDeltaK
    exact abs_finset_prod_le_one_30d4 Finset.univ _ (fun _ _ => abs_prodMuCoordK_le_one h n _)
  refine gowersNormPowK_two_le_sq_of_walshHat_le h2 hf1 hB_nn (fun γ => ?_)
  have hcoeff_eq : walshHatK (iterDeltaK H' (prodMuCoordK h n)) γ =
      fullSpaceWalshCorrK K (flatShiftsK h H') n (γ.comp (polyToCoeffHom K n)) := by
    let _ : Fintype (MonicDegK K n) := fintypeMonicDegK K n
    unfold walshHatK fullSpaceWalshCorrK fullSpacePhaseCorrK
    have hcard : (Fintype.card (Fin n → K) : ℝ) = (qK K : ℝ) ^ n := by
      simp [qK, Fintype.card_fun, Fintype.card_fin]
    rw [hcard]; congr 1; rw [Int.cast_sum]
    refine Fintype.sum_equiv (coeffToMonicDegEquiv K n) _ _ (fun c => ?_)
    have hFval : (coeffToMonicDegEquiv K n c).1 = monicPolyK n c := rfl
    rw [hFval, Int.cast_mul, mul_comm (signZ2 (γ c) : ℝ)]
    congr 1
    · unfold iterDeltaK prodMuCoordK
      rw [Int.cast_prod]
      let e1 : Fin L × Fin (2 ^ r) ≃ Fin (L * 2 ^ r) := finProdFinEquiv
      let e2 : Fin (2 ^ r) ≃ (Fin r → Bool) := finBoolEquiv_30d4 r
      symm
      rw [← Equiv.prod_comp e1, Fintype.prod_prod_type, Finset.prod_comm, ← Equiv.prod_comp e2]
      refine Finset.prod_congr rfl (fun k _ => Finset.prod_congr rfl (fun i _ => ?_))
      congr 2
      simp only [flatShiftsK, e1, e2, Equiv.symm_apply_apply]
      rw [monicPolyK_add]; ring
    · simp only [AddMonoidHom.comp_apply, polyToCoeffHom_monicPolyK]
  rw [hcoeff_eq]
  exact hB (γ.comp (polyToCoeffHom K n))

private theorem pow_four_le_21_mul_two_pow_30d4 (k : ℕ) : k ^ 4 ≤ 21 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k1 =>
      cases k1 with
      | zero => norm_num
      | succ k2 =>
        cases k2 with
        | zero => norm_num
        | succ k3 =>
          cases k3 with
          | zero => norm_num
          | succ k4 =>
            cases k4 with
            | zero => norm_num
            | succ k5 =>
              cases k5 with
              | zero => norm_num
              | succ t =>
                have hstep : (t + 7) ^ 4 ≤ 2 * (t + 6) ^ 4 := by
                  have hdiff : 2 * (t + 6) ^ 4 =
                      (t + 7) ^ 4 + (t ^ 4 + 20 * t ^ 3 + 138 * t ^ 2 + 356 * t + 191) := by ring
                  omega
                calc (t + 1 + 1 + 1 + 1 + 1 + 1 + 1) ^ 4 = (t + 7) ^ 4 := by ring
                  _ ≤ 2 * (t + 6) ^ 4 := hstep
                  _ = 2 * (t + 1 + 1 + 1 + 1 + 1 + 1) ^ 4 := by ring
                  _ ≤ 2 * (21 * 2 ^ (t + 1 + 1 + 1 + 1 + 1 + 1)) := Nat.mul_le_mul_left 2 ih
                  _ = 21 * 2 ^ (t + 1 + 1 + 1 + 1 + 1 + 1 + 1) := by rw [pow_succ]; ring

private theorem inv_two_pow_le_log_div_pow_four_30d4 {n : ℕ} (hn2 : 2 ≤ n) :
    1 / (2 : ℝ) ^ n ≤ (21 / (Real.log 2) ^ 4) * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hnat : (n : ℝ) ^ 4 ≤ 21 * (2 : ℝ) ^ n := by exact_mod_cast pow_four_le_21_mul_two_pow_30d4 n
  have hpow4 : (Real.log 2) ^ 4 ≤ (Real.log (n : ℝ)) ^ 4 := pow_le_pow_left₀ hlog2_pos.le hlog_ge 4
  have h1 : 1 / (2 : ℝ) ^ n ≤ 21 / (n : ℝ) ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (pow_pos hn_pos 4)]; linarith
  have h2 : (21 : ℝ) / (n : ℝ) ^ 4 ≤ (21 / (Real.log 2) ^ 4) * ((Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ 4) := by
    rw [show (21 / (Real.log 2) ^ 4) * ((Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ 4) =
        (21 / (n : ℝ) ^ 4) * ((Real.log (n : ℝ)) ^ 4 / (Real.log 2) ^ 4) by ring]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div (pow_pos hlog2_pos 4)).mpr hpow4)
  rw [div_pow]
  exact h1.trans h2

/-- **Uniform Moving-Shift All-Order Gowers `U^s` Bound over Finite Char-2 Fields**:
For every finite char-2 field `K`, `s ≥ 2`, and `L ≥ 1`, there exists `C = C(K, s, L) > 0`
independent of `h` such that for all `n ≥ 2` and all injective `h : Fin L → K[X]` with
`∀ i, (h i).natDegree < n`:
`gowersNormPowK s (prodMuCoordK h n) ≤ C * ((Real.log n) / n) ^ 4`. -/
theorem thm_exp2_uniform_moving_shift_gowers_Us_pow_Fq (s L : ℕ) (hs : 2 ≤ s) (hL : 1 ≤ L) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ∀ h : Fin L → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
        gowersNormPowK s (prodMuCoordK h n) ≤ C * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by
  set r := s - 2
  have hM : 1 ≤ L * 2 ^ r := Nat.mul_pos hL (Nat.pos_of_ne_zero (pow_ne_zero r (by decide)))
  obtain ⟨C₁, hC₁pos, hC₁⟩ := thm_exp2_uniform_moving_shift_walsh_linfty_Fq (K := K) (L := L * 2 ^ r) hM
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Kpow : ℝ := ((L * L * 2 ^ r : ℕ) : ℝ) * (21 / (Real.log 2) ^ 4) + C₁ ^ 2
  refine ⟨Kpow, by dsimp only [Kpow]; positivity, fun n hn2 h hinj hdeg => ?_⟩
  rw [gowers_inductive_u2_identity_K s hs]
  let G := Fin n → K
  have hGcard : (Fintype.card G : ℝ) = (qK K : ℝ) ^ n := by
    simp [G, qK, Fintype.card_fun, Fintype.card_fin]
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  rw [hGcard]
  set Bad := (Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShiftsK h H'))
  set Good := (Finset.univ : Finset (Fin r → G)).filter (fun H' => Function.Injective (flatShiftsK h H'))
  have hpart : (∑ H' : Fin r → G, gowersNormPowK 2 (iterDeltaK H' (prodMuCoordK h n))) =
      (∑ H' ∈ Bad, gowersNormPowK 2 (iterDeltaK H' (prodMuCoordK h n))) +
      (∑ H' ∈ Good, gowersNormPowK 2 (iterDeltaK H' (prodMuCoordK h n))) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun H' => Function.Injective (flatShiftsK h H')) _).symm
  rw [hpart, mul_add]
  have hBad_b : (1 / ((qK K : ℝ) ^ n) ^ r) * ∑ H' ∈ Bad, gowersNormPowK 2 (iterDeltaK H' (prodMuCoordK h n)) ≤
      (((L * L * 2 ^ r : ℕ) : ℝ) * (21 / (Real.log 2) ^ 4)) * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by
    have h1 : (1 / ((qK K : ℝ) ^ n) ^ r) * ∑ H' ∈ Bad, gowersNormPowK 2 (iterDeltaK H' (prodMuCoordK h n)) ≤
        (Bad.card : ℝ) / ((qK K : ℝ) ^ n) ^ r := by
      rw [one_div_mul_eq_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc _ ≤ ∑ _H' ∈ Bad, (1 : ℝ) := Finset.sum_le_sum (fun H' _ =>
            gowersNormPowK_two_le_one (fun c => by
              unfold iterDeltaK
              exact abs_finset_prod_le_one_30d4 Finset.univ _ (fun _ _ => abs_prodMuCoordK_le_one h n _)))
        _ = (Bad.card : ℝ) := by simp
    have h2 := bad_shift_tuple_density_le_K (r := r) (n := n) hinj
    have hinv := inv_two_pow_le_log_div_pow_four_30d4 hn2
    calc _ ≤ ((L * L * 2 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ n := h1.trans h2
      _ = ((L * L * 2 ^ r : ℕ) : ℝ) * (1 / (2 : ℝ) ^ n) := by ring
      _ ≤ ((L * L * 2 ^ r : ℕ) : ℝ) * ((21 / (Real.log 2) ^ 4) * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (((L * L * 2 ^ r : ℕ) : ℝ) * (21 / (Real.log 2) ^ 4)) * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by ring
  have hGood_b : (1 / ((qK K : ℝ) ^ n) ^ r) * ∑ H' ∈ Good, gowersNormPowK 2 (iterDeltaK H' (prodMuCoordK h n)) ≤
      C₁ ^ 2 * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by
    have hB_nn : 0 ≤ C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by positivity
    have hpt : ∀ H' ∈ Good, gowersNormPowK 2 (iterDeltaK H' (prodMuCoordK h n)) ≤
        C₁ ^ 2 * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := fun H' hH' => by
      have hHinj := (Finset.mem_filter.mp hH').2
      have hdeg_all : ∀ idx : Fin (L * 2 ^ r), (flatShiftsK h H' idx).natDegree < n := fun idx => by
        dsimp only [flatShiftsK]; set p := finProdFinEquiv.symm idx
        exact (Polynomial.natDegree_add_le _ _).trans_lt
          (max_lt (hdeg p.1) (degLTPolyK_natDegree_lt (by omega) _))
      refine (gowers_u2_iterDelta_good_le_K H' hB_nn
        (hC₁ n hn2 (flatShiftsK h H') hHinj hdeg_all)).trans_eq ?_
      ring
    calc _ ≤ (1 / ((qK K : ℝ) ^ n) ^ r) * ∑ _H' ∈ Good, (C₁ ^ 2 * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = ((Good.card : ℝ) / ((qK K : ℝ) ^ n) ^ r) * (C₁ ^ 2 * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4) := by simp; ring
      _ ≤ 1 * (C₁ ^ 2 * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4) := mul_le_mul_of_nonneg_right (by
          rw [div_le_one (by positivity)]
          have hle : Good.card ≤ Fintype.card (Fin r → G) := Finset.card_le_univ _
          rw [Fintype.card_fun, Fintype.card_fin] at hle
          have hleR : (Good.card : ℝ) ≤ (Fintype.card G : ℝ) ^ r := by exact_mod_cast hle
          rwa [hGcard] at hleR) (by positivity)
      _ = C₁ ^ 2 * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := one_mul _
  calc _ ≤ (((L * L * 2 ^ r : ℕ) : ℝ) * (21 / (Real.log 2) ^ 4)) * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 +
          C₁ ^ 2 * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := add_le_add hBad_b hGood_b
    _ = Kpow * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by dsimp only [Kpow]; ring

/-- **Shifted-Product All-Order Gowers `U^s` Bound over Finite Char-2 Fields**:
For every finite char-2 field `K`, `s ≥ 2`, `L ≥ 1`, and fixed injective `h : Fin L → K[X]`,
there exists `C > 0` such that for all `n ≥ 2`:
`gowersNormPowK s (prodMuCoordK h n) ≤ C * ((Real.log n) / n) ^ 4`. -/
theorem thm_exp2_shifted_prod_gowers_Us_pow_Fq (s L : ℕ) (hs : 2 ≤ s) (hL : 1 ≤ L)
    (h : Fin L → K[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      gowersNormPowK s (prodMuCoordK h n) ≤ C * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by
  obtain ⟨K₀, hK₀pos, hK₀⟩ := thm_exp2_uniform_moving_shift_gowers_Us_pow_Fq (K := K) s L hs hL
  set Hmax : ℕ := Finset.univ.sup (fun i : Fin L => (h i).natDegree)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K_small : ℝ := ((Hmax + 2 : ℕ) : ℝ) ^ 4 / (Real.log 2) ^ 4
  set Ktot : ℝ := K_small + K₀
  refine ⟨Ktot, by dsimp only [Ktot, K_small]; positivity, fun n hn2 => ?_⟩
  by_cases hsmall : n ≤ Hmax
  · have htriv : gowersNormPowK s (prodMuCoordK h n) ≤ 1 :=
      gowersNormPowK_le_one hs (abs_prodMuCoordK_le_one h n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have h1_le : (1 : ℝ) ≤ K_small * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hn_pos 4), one_mul]
      have h4n : (n : ℝ) ^ 4 ≤ ((Hmax + 2 : ℕ) : ℝ) ^ 4 :=
        pow_le_pow_left₀ hn_pos.le (by exact_mod_cast (by omega : n ≤ Hmax + 2)) 4
      have h4l : (Real.log 2) ^ 4 ≤ (Real.log (n : ℝ)) ^ 4 := pow_le_pow_left₀ hlog2_pos.le hlog_ge 4
      dsimp only [K_small]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2_pos 4)]
      exact mul_le_mul h4n h4l (by positivity) (by positivity)
    exact htriv.trans (h1_le.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [Ktot]; linarith) (by positivity)))
  · push Not at hsmall
    have hdeg : ∀ i : Fin L, (h i).natDegree < n := fun i =>
      lt_of_le_of_lt (Finset.le_sup (f := fun j : Fin L => (h j).natDegree) (Finset.mem_univ i)) hsmall
    exact (hK₀ n hn2 h hinj hdeg).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [Ktot, K_small]; linarith [show (0 : ℝ) ≤ ((Hmax + 2 : ℕ) : ℝ) ^ 4 / (Real.log 2) ^ 4 by positivity])
      (by positivity))

end GeneralChar2Field

end GoldbachF2tExp2GowersAux.Part30d
