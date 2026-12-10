import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.CsStrongLf

namespace GreenTao
noncomputable section
open Finset BigOperators

/-! ### Densification counting lemma (Conlon, Fox and Zhao, Theorem 6.5)

Induction on the set `T` of edges that may carry a sparse majorant (`ν j = 1` off `T`).
At an edge `j₀` the other weights are averaged over the coordinate `j₀` (densification).
The densified weight is compared with its cap at `1` and with the dense model by the
induction hypothesis, the cut norm, strong linear forms and the mean square estimate for the
densified majorant. -/

/-- The densified weight on the edge `univ.erase j₀`. -/
private def blk4_dens {k N : ℕ} [NeZero N] (h : Fin k → (Fin k → ZMod N) → ℝ) (j₀ : Fin k)
    (x : Fin k → ZMod N) : ℝ :=
  (∑ a : ZMod N, ∏ j ∈ univ.erase j₀, h j (Function.update x j₀ a)) / (N : ℝ)

/-- The counting estimate with explicit tolerances, the edges outside `T` being dense. -/
private def blk4_Q (k : ℕ) (T : Finset (Fin k)) (γ ε η : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (ν g g' : Fin k → (Fin k → ZMod N) → ℝ),
    (∀ j, j ∉ T → ∀ x, ν j x = 1) → HLinearForms k N ν η →
    (∀ j, IndepOf j (g j)) → (∀ j, IndepOf j (g' j)) →
    (∀ j x, 0 ≤ g j x ∧ g j x ≤ ν j x) → (∀ j x, 0 ≤ g' j x ∧ g' j x ≤ 1) →
    (∀ j, HCutSmall k N j (fun x => g j x - g' j x) ε) →
    |(∑ x : Fin k → ZMod N, ∏ j, g j x) / (N : ℝ) ^ k -
      (∑ x : Fin k → ZMod N, ∏ j, g' j x) / (N : ℝ) ^ k| ≤ γ

/-- The induction statement. -/
private def blk4_P (k : ℕ) (T : Finset (Fin k)) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ blk4_Q k T γ ε η

/-! #### Elementary facts -/

private theorem blk4_Npos (N : ℕ) [NeZero N] : (0 : ℝ) < N := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

private theorem blk4_card (k N : ℕ) [NeZero N] :
    ((Fintype.card (Fin k → ZMod N) : ℕ) : ℝ) = (N : ℝ) ^ k := by
  simp [ZMod.card]

private theorem blk4_sum_const (k N : ℕ) [NeZero N] (r : ℝ) :
    ∑ _x : Fin k → ZMod N, r = (N : ℝ) ^ k * r := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, blk4_card]

private theorem blk4_update_add {k N : ℕ} (x : Fin k → ZMod N) (j₀ : Fin k) (c : ZMod N) :
    Function.update x j₀ (x j₀ + c) = x + Pi.single j₀ c := by
  funext i
  by_cases h : i = j₀
  · subst h
    simp
  · simp [h]

/-- Averaging over the value of one coordinate. -/
private theorem blk4_sum_update {k N : ℕ} [NeZero N] (j₀ : Fin k)
    (Φ : (Fin k → ZMod N) → ℝ) :
    ∑ a : ZMod N, ∑ x : Fin k → ZMod N, Φ (Function.update x j₀ a) =
      (N : ℝ) * ∑ x, Φ x := by
  have h1 : ∀ x : Fin k → ZMod N, ∑ a : ZMod N, Φ (Function.update x j₀ a) =
      ∑ c : ZMod N, Φ (x + Pi.single j₀ c) := fun x =>
    (Fintype.sum_equiv (Equiv.addLeft (x j₀)) (fun c => Φ (x + Pi.single j₀ c))
      (fun a => Φ (Function.update x j₀ a))
      (fun c => by simp only [Equiv.coe_addLeft, blk4_update_add])).symm
  have h2 : ∀ c : ZMod N, ∑ x : Fin k → ZMod N, Φ (x + Pi.single j₀ c) = ∑ x, Φ x :=
    fun c => Fintype.sum_equiv (Equiv.addRight (Pi.single j₀ c))
      (fun x => Φ (x + Pi.single j₀ c)) Φ (fun x => by simp only [Equiv.coe_addRight])
  rw [Finset.sum_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [h2, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- For `F` ignoring `j₀`, the densified weight can be replaced by the product itself. -/
private theorem blk4_sum_dens {k N : ℕ} [NeZero N] (j₀ : Fin k)
    (h : Fin k → (Fin k → ZMod N) → ℝ) (F : (Fin k → ZMod N) → ℝ) (hF : IndepOf j₀ F) :
    ∑ x, F x * blk4_dens h j₀ x = ∑ x, F x * ∏ j ∈ univ.erase j₀, h j x := by
  have hN : (N : ℝ) ≠ 0 := (blk4_Npos N).ne'
  have key : ∀ x : Fin k → ZMod N, F x * blk4_dens h j₀ x =
      (∑ a : ZMod N, F (Function.update x j₀ a) *
        ∏ j ∈ univ.erase j₀, h j (Function.update x j₀ a)) / (N : ℝ) := by
    intro x
    unfold blk4_dens
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hF x (Function.update x j₀ a) (fun i hi => (Function.update_of_ne hi a x).symm)]
  calc ∑ x, F x * blk4_dens h j₀ x
      = ∑ x, (∑ a : ZMod N, F (Function.update x j₀ a) *
          ∏ j ∈ univ.erase j₀, h j (Function.update x j₀ a)) / (N : ℝ) :=
        Finset.sum_congr rfl (fun x _ => key x)
    _ = (∑ a : ZMod N, ∑ x : Fin k → ZMod N, (fun y => F y * ∏ j ∈ univ.erase j₀, h j y)
          (Function.update x j₀ a)) / (N : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_comm]
    _ = ∑ x, F x * ∏ j ∈ univ.erase j₀, h j x := by
        rw [blk4_sum_update j₀ (fun y => F y * ∏ j ∈ univ.erase j₀, h j y),
          mul_div_cancel_left₀ _ hN]

private theorem blk4_prod_update {k N : ℕ} (j₀ : Fin k) (h : Fin k → (Fin k → ZMod N) → ℝ)
    (F : (Fin k → ZMod N) → ℝ) (x : Fin k → ZMod N) :
    ∏ j, Function.update h j₀ F j x = F x * ∏ j ∈ univ.erase j₀, h j x := by
  rw [← Finset.mul_prod_erase univ (fun j => Function.update h j₀ F j x) (mem_univ j₀)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- The count with the weight on the edge `j₀` replaced by `F`. -/
private theorem blk4_count_update {k N : ℕ} [NeZero N] (j₀ : Fin k)
    (h : Fin k → (Fin k → ZMod N) → ℝ) (F : (Fin k → ZMod N) → ℝ) (hF : IndepOf j₀ F) :
    ∑ x, ∏ j, Function.update h j₀ F j x = ∑ x, F x * blk4_dens h j₀ x := by
  rw [blk4_sum_dens j₀ h F hF]
  exact Finset.sum_congr rfl (fun x _ => blk4_prod_update j₀ h F x)

private theorem blk4_count_self {k N : ℕ} [NeZero N] (j₀ : Fin k)
    (h : Fin k → (Fin k → ZMod N) → ℝ) (hh : IndepOf j₀ (h j₀)) :
    ∑ x, ∏ j, h j x = ∑ x, h j₀ x * blk4_dens h j₀ x := by
  have := blk4_count_update j₀ h (h j₀) hh
  rwa [Function.update_eq_self] at this

private theorem blk4_dens_indep {k N : ℕ} [NeZero N] (h : Fin k → (Fin k → ZMod N) → ℝ) (j₀ : Fin k) :
    IndepOf j₀ (blk4_dens h j₀) := by
  intro x y hxy
  have e : ∀ a : ZMod N, Function.update x j₀ a = Function.update y j₀ a := by
    intro a
    funext i
    by_cases hi : i = j₀
    · subst hi
      simp
    · simp [Function.update_of_ne hi, hxy i hi]
  unfold blk4_dens
  simp only [e]

private theorem blk4_dens_nonneg {k N : ℕ} [NeZero N] (h : Fin k → (Fin k → ZMod N) → ℝ) (j₀ : Fin k)
    (hh : ∀ j x, 0 ≤ h j x) (x : Fin k → ZMod N) : 0 ≤ blk4_dens h j₀ x :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun j _ => hh j _)))
    (Nat.cast_nonneg N)

private theorem blk4_dens_mono {k N : ℕ} [NeZero N] (h h' : Fin k → (Fin k → ZMod N) → ℝ) (j₀ : Fin k)
    (hh : ∀ j x, 0 ≤ h j x ∧ h j x ≤ h' j x) (x : Fin k → ZMod N) :
    blk4_dens h j₀ x ≤ blk4_dens h' j₀ x :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => Finset.prod_le_prod₀
    (fun j _ => (hh j _).1) (fun j _ => (hh j _).2))) (Nat.cast_nonneg N)

private theorem blk4_dens_le_one {k N : ℕ} [NeZero N] (h : Fin k → (Fin k → ZMod N) → ℝ)
    (j₀ : Fin k) (hh : ∀ j x, 0 ≤ h j x ∧ h j x ≤ 1) (x : Fin k → ZMod N) :
    blk4_dens h j₀ x ≤ 1 := by
  unfold blk4_dens
  rw [div_le_one₀ (blk4_Npos N)]
  calc ∑ a : ZMod N, ∏ j ∈ univ.erase j₀, h j (Function.update x j₀ a)
      ≤ ∑ _a : ZMod N, (1 : ℝ) :=
        Finset.sum_le_sum (fun _ _ => Finset.prod_le_one₀ (fun j _ => (hh j _).1)
          (fun j _ => (hh j _).2))
    _ = N := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]

/-! #### Linear forms and cut norm facts -/

private theorem blk4_hlf_mono {k N : ℕ} [NeZero N] (ν : Fin k → (Fin k → ZMod N) → ℝ)
    {η η' : ℝ} (hν : HLinearForms k N ν η) (h : η ≤ η') : HLinearForms k N ν η' := by
  obtain ⟨h0, h1, h2⟩ := hν
  exact ⟨h0, h1, fun S hS => (h2 S hS).trans h⟩

/-- Replacing one majorant by `1` keeps the linear forms condition. -/
private theorem blk4_hlf_update {k N : ℕ} [NeZero N] (ν : Fin k → (Fin k → ZMod N) → ℝ)
    (η : ℝ) (hν : HLinearForms k N ν η) (j₀ : Fin k) :
    HLinearForms k N (Function.update ν j₀ (fun _ => 1)) η := by
  obtain ⟨h0, h1, h2⟩ := hν
  refine ⟨?_, ?_, ?_⟩
  · intro j x
    by_cases hj : j = j₀
    · subst hj
      simp
    · rw [Function.update_of_ne hj]
      exact h0 j x
  · intro j
    by_cases hj : j = j₀
    · subst hj
      intro x y _
      simp
    · rw [Function.update_of_ne hj]
      exact h1 j
  · intro S hS
    have key : ∀ x0 x1 : Fin k → ZMod N,
        ∏ s ∈ S, Function.update ν j₀ (fun _ => 1) s.1 (selPt s.2 x0 x1) =
          ∏ s ∈ S.filter (fun s => s.1 ≠ j₀), ν s.1 (selPt s.2 x0 x1) := by
      intro x0 x1
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl (fun s _ => ?_)
      by_cases hs : s.1 = j₀
      · rw [hs]
        simp
      · rw [Function.update_of_ne hs]
        simp [hs]
    simp only [key]
    exact h2 _ (fun s hs' => hS s (Finset.mem_filter.mp hs').1)

/-- The mean of one majorant is at most `1 + η`. -/
private theorem blk4_mean_le {k N : ℕ} [NeZero N] (ν : Fin k → (Fin k → ZMod N) → ℝ) (η : ℝ)
    (hν : HLinearForms k N ν η) (j₀ : Fin k) :
    (∑ x, ν j₀ x) / (N : ℝ) ^ k ≤ 1 + η := by
  have hNk : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (blk4_Npos N) k
  have h := hν.2.2 {(j₀, fun _ => false)} (by simp)
  have e : ∀ x0 x1 : Fin k → ZMod N, selPt (fun _ => false) x0 x1 = x0 := by
    intro x0 x1
    funext i
    simp [selPt]
  simp only [Finset.prod_singleton, e, blk4_sum_const] at h
  rw [← Finset.mul_sum, two_mul, pow_add, mul_div_mul_left _ _ hNk.ne'] at h
  linarith [(abs_le.mp h).2]

private theorem blk4_cut_mono {k N : ℕ} [NeZero N] {j : Fin k} {f : (Fin k → ZMod N) → ℝ}
    {ε ε' : ℝ} (hf : HCutSmall k N j f ε) (h : ε ≤ ε') : HCutSmall k N j f ε' :=
  fun u h1 h2 h3 => (hf u h1 h2 h3).trans h

private theorem blk4_cut_zero {k N : ℕ} [NeZero N] (j : Fin k) (f : (Fin k → ZMod N) → ℝ)
    (hf : ∀ x, f x = 0) {ε : ℝ} (hε : 0 ≤ ε) : HCutSmall k N j f ε := by
  intro u _ _ _
  simp [hf, hε]

/-- A cut norm bound tested against a densified `[0,1]` family. -/
private theorem blk4_cut_dens {k N : ℕ} [NeZero N] (j₀ : Fin k) (F : (Fin k → ZMod N) → ℝ)
    (ε : ℝ) (hF : HCutSmall k N j₀ F ε) (h : Fin k → (Fin k → ZMod N) → ℝ)
    (hh : ∀ j, IndepOf j (h j)) (hb : ∀ j x, 0 ≤ h j x ∧ h j x ≤ 1) :
    |(∑ x, F x * blk4_dens h j₀ x) / (N : ℝ) ^ k| ≤ ε := by
  have hN := blk4_Npos N
  have hslice : ∀ a : ZMod N,
      |(∑ x, F x * ∏ j ∈ univ.erase j₀, h j (Function.update x j₀ a)) / (N : ℝ) ^ k| ≤ ε := by
    intro a
    refine hF (fun i x => h i (Function.update x j₀ a)) (fun i x => hb i _) ?_ ?_
    · intro i x y hxy
      apply hh i
      intro l hl
      by_cases hlj : l = j₀
      · subst hlj
        simp
      · simp [Function.update_of_ne hlj, hxy l hl]
    · intro i x y hxy
      show h i (Function.update x j₀ a) = h i (Function.update y j₀ a)
      congr 1
      funext l
      by_cases hlj : l = j₀
      · subst hlj
        simp
      · simp [Function.update_of_ne hlj, hxy l hlj]
  have e : (∑ x, F x * blk4_dens h j₀ x) / (N : ℝ) ^ k =
      (∑ a : ZMod N, (∑ x, F x * ∏ j ∈ univ.erase j₀, h j (Function.update x j₀ a)) /
        (N : ℝ) ^ k) / N := by
    unfold blk4_dens
    simp only [mul_div_assoc', Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm]
    ring
  rw [e, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc |∑ a : ZMod N, (∑ x, F x * ∏ j ∈ univ.erase j₀, h j (Function.update x j₀ a)) /
        (N : ℝ) ^ k| ≤ ∑ a : ZMod N, |(∑ x, F x * ∏ j ∈ univ.erase j₀,
          h j (Function.update x j₀ a)) / (N : ℝ) ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : ZMod N, ε := Finset.sum_le_sum (fun a _ => hslice a)
    _ = ε * N := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

/-- Strong linear forms in densified form. -/
private theorem blk4_slf_eq {k N : ℕ} [NeZero N] (j₀ : Fin k) (n : (Fin k → ZMod N) → ℝ)
    (hn : IndepOf j₀ n) (h h' : Fin k → (Fin k → ZMod N) → ℝ) :
    (∑ x, (n x - 1) * (blk4_dens h j₀ x * blk4_dens h' j₀ x)) / (N : ℝ) ^ k =
      (∑ x : Fin k → ZMod N, ∑ a : ZMod N, (n x - 1) *
        ∏ j ∈ univ.erase j₀, (h j x * h' j (Function.update x j₀ a))) /
          (N : ℝ) ^ (k + 1) := by
  have hF : IndepOf j₀ (fun x => (n x - 1) * blk4_dens h' j₀ x) := by
    intro x y hxy
    show (n x - 1) * blk4_dens h' j₀ x = (n y - 1) * blk4_dens h' j₀ y
    rw [hn x y hxy, blk4_dens_indep h' j₀ x y hxy]
  have e2 : ∀ x : Fin k → ZMod N,
      (n x - 1) * blk4_dens h' j₀ x * ∏ j ∈ univ.erase j₀, h j x =
        (∑ a : ZMod N, (n x - 1) *
          ∏ j ∈ univ.erase j₀, (h j x * h' j (Function.update x j₀ a))) / (N : ℝ) := by
    intro x
    unfold blk4_dens
    simp only [Finset.prod_mul_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  calc (∑ x, (n x - 1) * (blk4_dens h j₀ x * blk4_dens h' j₀ x)) / (N : ℝ) ^ k
      = (∑ x, (n x - 1) * blk4_dens h' j₀ x * blk4_dens h j₀ x) / (N : ℝ) ^ k := by
        congr 1
        exact Finset.sum_congr rfl (fun x _ => by ring)
    _ = (∑ x, (n x - 1) * blk4_dens h' j₀ x * ∏ j ∈ univ.erase j₀, h j x) /
          (N : ℝ) ^ k := by
        congr 1
        exact blk4_sum_dens j₀ h (fun x => (n x - 1) * blk4_dens h' j₀ x) hF
    _ = (∑ x, (∑ a : ZMod N, (n x - 1) *
          ∏ j ∈ univ.erase j₀, (h j x * h' j (Function.update x j₀ a))) / (N : ℝ)) /
          (N : ℝ) ^ k := by
        congr 1
        exact Finset.sum_congr rfl (fun x _ => e2 x)
    _ = _ := by
        rw [← Finset.sum_div, div_div, ← pow_succ']

/-! #### The finite inequality behind the densification step -/

private theorem blk4_abs_mean {ι : Type*} [Fintype ι] (c : ℝ) (hc : 0 < c)
    (hcard : ((Fintype.card ι : ℕ) : ℝ) = c) (V : ι → ℝ) (η τ : ℝ) (hτ : 0 < τ)
    (hητ : 3 * η ≤ τ ^ 2) (hV : ∑ x, (V x - 1) ^ 2 ≤ 3 * η * c) :
    ∑ x, |V x - 1| ≤ τ * c := by
  have pw : ∀ x, |V x - 1| ≤ (V x - 1) ^ 2 / (2 * τ) + τ / 2 := by
    intro x
    have h4 : |V x - 1| - τ / 2 ≤ (V x - 1) ^ 2 / (2 * τ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|V x - 1| - τ), sq_abs (V x - 1)]
    linarith
  have h3 : 3 * η * c / (2 * τ) ≤ τ * c / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hητ hc.le]
  calc ∑ x, |V x - 1| ≤ ∑ x, ((V x - 1) ^ 2 / (2 * τ) + τ / 2) :=
        Finset.sum_le_sum (fun x _ => pw x)
    _ = (∑ x, (V x - 1) ^ 2) / (2 * τ) + τ / 2 * c := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hcard]
        ring
    _ ≤ 3 * η * c / (2 * τ) + τ / 2 * c := by gcongr
    _ ≤ τ * c := by linarith

/-- Cauchy-Schwarz, capping and the four comparisons give the densification step. -/
private theorem blk4_abstract {ι : Type*} [Fintype ι] (c : ℝ) (hc : 0 < c)
    (a a' n G G' V : ι → ℝ) (ε η τ s t B : ℝ)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ n x) (hG : ∀ x, 0 ≤ G x ∧ G x ≤ V x)
    (hG' : ∀ x, 0 ≤ G' x ∧ G' x ≤ 1) (hη0 : 0 ≤ η)
    (hB0 : 0 ≤ B) (hB : (1 + η) * (3 * η + 2 * τ + 3 * t + 4 * s) ≤ B ^ 2)
    (hn : (∑ x, n x) / c ≤ 1 + η)
    (hs1 : |(∑ x, (n x - 1) * (G x * G x)) / c| ≤ s)
    (hs2 : |(∑ x, (n x - 1) * (G x * G' x)) / c| ≤ s)
    (hs3 : |(∑ x, (n x - 1) * (G' x * G' x)) / c| ≤ s)
    (hV : (∑ x, (V x - 1) ^ 2) / c ≤ 3 * η) (hVa : ∑ x, |V x - 1| ≤ τ * c)
    (ht1 : |(∑ x, min (G x) 1 * G x) / c - (∑ x, G' x * G' x) / c| ≤ t)
    (ht2 : |(∑ x, G' x * G x) / c - (∑ x, G' x * G' x) / c| ≤ t)
    (ht3 : |(∑ x, min (G x) 1 * G' x) / c - (∑ x, G' x * G' x) / c| ≤ t)
    (hε : |(∑ x, (a x - a' x) * G' x) / c| ≤ ε) :
    |(∑ x, a x * G x) / c - (∑ x, a' x * G' x) / c| ≤ B + ε := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hs1
  have ht0 : 0 ≤ t := (abs_nonneg _).trans ht1
  rw [div_le_iff₀ hc] at hn hV
  rw [abs_div, abs_of_pos hc, div_le_iff₀ hc] at hs1 hs2 hs3 hε
  rw [← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc] at ht1 ht2 ht3
  have pw : ∀ x, (G x - G' x) * (G x - min (G x) 1) ≤ (V x - 1) ^ 2 + 2 * |V x - 1| := by
    intro x
    obtain ⟨hG0, hGV⟩ := hG x
    obtain ⟨hG'0, _⟩ := hG' x
    rcases le_total (G x) 1 with h1 | h1
    · rw [min_eq_left h1, sub_self, mul_zero]
      positivity
    · rw [min_eq_right h1, abs_of_nonneg (by linarith : (0 : ℝ) ≤ V x - 1)]
      nlinarith [mul_nonneg hG'0 (sub_nonneg.mpr h1),
        mul_nonneg (sub_nonneg.mpr hGV) (by linarith : (0 : ℝ) ≤ V x + G x - 1)]
  have hcap : ∑ x, (G x - G' x) * (G x - min (G x) 1) ≤ (3 * η + 2 * τ) * c := by
    calc ∑ x, (G x - G' x) * (G x - min (G x) 1)
        ≤ ∑ x, ((V x - 1) ^ 2 + 2 * |V x - 1|) := Finset.sum_le_sum (fun x _ => pw x)
      _ = ∑ x, (V x - 1) ^ 2 + 2 * ∑ x, |V x - 1| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (3 * η + 2 * τ) * c := by linarith
  have e1 : ∑ x, n x * (G x - G' x) ^ 2 =
      ∑ x, (G x - G' x) * (G x - min (G x) 1) +
        ((∑ x, min (G x) 1 * G x - ∑ x, G' x * G' x) -
          (∑ x, G' x * G x - ∑ x, G' x * G' x) -
          (∑ x, min (G x) 1 * G' x - ∑ x, G' x * G' x)) +
        (∑ x, (n x - 1) * (G x * G x) - 2 * ∑ x, (n x - 1) * (G x * G' x) +
          ∑ x, (n x - 1) * (G' x * G' x)) := by
    rw [Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have hnD : ∑ x, n x * (G x - G' x) ^ 2 ≤ (3 * η + 2 * τ + 3 * t + 4 * s) * c := by
    rw [e1]
    have h1 := abs_le.mp hs1
    have h2 := abs_le.mp hs2
    have h3 := abs_le.mp hs3
    have h4 := abs_le.mp ht1
    have h5 := abs_le.mp ht2
    have h6 := abs_le.mp ht3
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
  have hCS : (∑ x, a x * (G x - G' x)) ^ 2 ≤ (∑ x, a x) * ∑ x, a x * (G x - G' x) ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => (ha x).1)
      (fun x _ => mul_nonneg (ha x).1 (sq_nonneg _)) (fun x _ => le_of_eq (by ring))
  have hA : ∑ x, a x ≤ (1 + η) * c := (Finset.sum_le_sum (fun x _ => (ha x).2)).trans hn
  have hAD : ∑ x, a x * (G x - G' x) ^ 2 ≤ ∑ x, n x * (G x - G' x) ^ 2 :=
    Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (ha x).2 (sq_nonneg _))
  have hAD0 : 0 ≤ ∑ x, a x * (G x - G' x) ^ 2 :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (ha x).1 (sq_nonneg _))
  have hsq : (∑ x, a x * (G x - G' x)) ^ 2 ≤ (B * c) ^ 2 := by
    calc (∑ x, a x * (G x - G' x)) ^ 2 ≤ (∑ x, a x) * ∑ x, a x * (G x - G' x) ^ 2 := hCS
      _ ≤ ((1 + η) * c) * ((3 * η + 2 * τ + 3 * t + 4 * s) * c) :=
          mul_le_mul hA (hAD.trans hnD) hAD0 (mul_nonneg (by linarith) hc.le)
      _ = ((1 + η) * (3 * η + 2 * τ + 3 * t + 4 * s)) * c ^ 2 := by ring
      _ ≤ B ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg c)
      _ = (B * c) ^ 2 := by ring
  have hT1 : |∑ x, a x * (G x - G' x)| ≤ B * c :=
    abs_le_of_sq_le_sq hsq (mul_nonneg hB0 hc.le)
  have e3 : ∑ x, a x * G x - ∑ x, a' x * G' x =
      ∑ x, a x * (G x - G' x) + ∑ x, (a x - a' x) * G' x := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc, e3]
  calc |∑ x, a x * (G x - G' x) + ∑ x, (a x - a' x) * G' x|
      ≤ |∑ x, a x * (G x - G' x)| + |∑ x, (a x - a' x) * G' x| := abs_add_le _ _
    _ ≤ B * c + ε * c := add_le_add hT1 hε
    _ = (B + ε) * c := by ring

/-! #### Densification step -/

/-- Claim (18): the capped densified weight is close in cut norm to the dense model. -/
private theorem blk4_cut18 {k N : ℕ} [NeZero N] (j₀ : Fin k) (G G' V : (Fin k → ZMod N) → ℝ)
    (τ γ₃ : ℝ) (hG : ∀ x, 0 ≤ G x ∧ G x ≤ V x) (hV : ∑ x, |V x - 1| ≤ τ * (N : ℝ) ^ k)
    (hP : ∀ U : (Fin k → ZMod N) → ℝ, IndepOf j₀ U → (∀ x, 0 ≤ U x ∧ U x ≤ 1) →
      |(∑ x, U x * G x) / (N : ℝ) ^ k - (∑ x, U x * G' x) / (N : ℝ) ^ k| ≤ γ₃) :
    HCutSmall k N j₀ (fun x => min (G x) 1 - G' x) (τ + γ₃) := by
  intro u hub _ huj
  have hNk : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (blk4_Npos N) k
  have hU0 : ∀ x, 0 ≤ ∏ i ∈ univ.erase j₀, u i x := fun x =>
    Finset.prod_nonneg (fun i _ => (hub i x).1)
  have hU1 : ∀ x, ∏ i ∈ univ.erase j₀, u i x ≤ 1 := fun x =>
    Finset.prod_le_one₀ (fun i _ => (hub i x).1) (fun i _ => (hub i x).2)
  have hUi : IndepOf j₀ (fun x => ∏ i ∈ univ.erase j₀, u i x) := by
    intro x y hxy
    exact Finset.prod_congr rfl (fun i _ => huj i x y hxy)
  have h1 := hP (fun x => ∏ i ∈ univ.erase j₀, u i x) hUi (fun x => ⟨hU0 x, hU1 x⟩)
  rw [← sub_div, abs_div, abs_of_pos hNk, div_le_iff₀ hNk] at h1
  have h2 : |∑ x, (min (G x) 1 - G x) * ∏ i ∈ univ.erase j₀, u i x| ≤ τ * (N : ℝ) ^ k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (le_trans (Finset.sum_le_sum (fun x _ => ?_)) hV)
    rw [abs_mul, abs_of_nonneg (hU0 x)]
    have hm : |min (G x) 1 - G x| ≤ |V x - 1| := by
      rcases le_total (G x) 1 with hg | hg
      · rw [min_eq_left hg, sub_self, abs_zero]
        exact abs_nonneg _
      · have e1 : |min (G x) 1 - G x| = G x - 1 := by
          rw [min_eq_right hg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hg)]
        rw [e1]
        exact (sub_le_sub_right (hG x).2 1).trans (le_abs_self _)
    calc |min (G x) 1 - G x| * ∏ i ∈ univ.erase j₀, u i x ≤ |min (G x) 1 - G x| * 1 :=
          mul_le_mul_of_nonneg_left (hU1 x) (abs_nonneg _)
      _ ≤ |V x - 1| := by rw [mul_one]; exact hm
  have e : ∑ x, (min (G x) 1 - G' x) * ∏ i ∈ univ.erase j₀, u i x =
      ∑ x, (min (G x) 1 - G x) * ∏ i ∈ univ.erase j₀, u i x +
        (∑ x, (∏ i ∈ univ.erase j₀, u i x) * G x -
          ∑ x, (∏ i ∈ univ.erase j₀, u i x) * G' x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  show |(∑ x, (min (G x) 1 - G' x) * ∏ i ∈ univ.erase j₀, u i x) / (N : ℝ) ^ k| ≤ τ + γ₃
  rw [abs_div, abs_of_pos hNk, div_le_iff₀ hNk, e]
  calc _ ≤ |∑ x, (min (G x) 1 - G x) * ∏ i ∈ univ.erase j₀, u i x| +
        |∑ x, (∏ i ∈ univ.erase j₀, u i x) * G x -
          ∑ x, (∏ i ∈ univ.erase j₀, u i x) * G' x| := abs_add_le _ _
    _ ≤ τ * (N : ℝ) ^ k + γ₃ * (N : ℝ) ^ k := add_le_add h2 h1
    _ = (τ + γ₃) * (N : ℝ) ^ k := by ring

/-- The induction hypothesis applied with the edge `j₀` made dense. -/
private theorem blk4_ih_apply {k : ℕ} (j₀ : Fin k) (T : Finset (Fin k)) (γ' ε' η' : ℝ)
    (hP : blk4_Q k T γ' ε' η') {N : ℕ} [NeZero N] (ν g g' : Fin k → (Fin k → ZMod N) → ℝ)
    (ε η : ℝ) (hT : ∀ j, j ∉ insert j₀ T → ∀ x, ν j x = 1) (hν : HLinearForms k N ν η)
    (hηη : η ≤ η') (hg : ∀ j, IndepOf j (g j)) (hg' : ∀ j, IndepOf j (g' j))
    (hb : ∀ j x, 0 ≤ g j x ∧ g j x ≤ ν j x) (hb' : ∀ j x, 0 ≤ g' j x ∧ g' j x ≤ 1)
    (hcut : ∀ j, HCutSmall k N j (fun x => g j x - g' j x) ε) (hεε : ε ≤ ε')
    (F F' : (Fin k → ZMod N) → ℝ) (hF : IndepOf j₀ F) (hF' : IndepOf j₀ F')
    (hFb : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hFb' : ∀ x, 0 ≤ F' x ∧ F' x ≤ 1)
    (hFc : HCutSmall k N j₀ (fun x => F x - F' x) ε') :
    |(∑ x, F x * blk4_dens g j₀ x) / (N : ℝ) ^ k -
      (∑ x, F' x * blk4_dens g' j₀ x) / (N : ℝ) ^ k| ≤ γ' := by
  rw [← blk4_count_update j₀ g F hF, ← blk4_count_update j₀ g' F' hF']
  refine hP N (Function.update ν j₀ (fun _ => 1)) (Function.update g j₀ F)
    (Function.update g' j₀ F') ?_ (blk4_hlf_mono _ (blk4_hlf_update ν η hν j₀) hηη)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj x
    by_cases hjj : j = j₀
    · subst hjj
      simp
    · rw [Function.update_of_ne hjj]
      exact hT j (by simp [hjj, hj]) x
  · intro j
    by_cases hjj : j = j₀
    · subst hjj
      simpa using hF
    · rw [Function.update_of_ne hjj]
      exact hg j
  · intro j
    by_cases hjj : j = j₀
    · subst hjj
      simpa using hF'
    · rw [Function.update_of_ne hjj]
      exact hg' j
  · intro j x
    by_cases hjj : j = j₀
    · subst hjj
      simpa using hFb x
    · rw [Function.update_of_ne hjj, Function.update_of_ne hjj]
      exact hb j x
  · intro j x
    by_cases hjj : j = j₀
    · subst hjj
      simpa using hFb' x
    · rw [Function.update_of_ne hjj]
      exact hb' j x
  · intro j
    by_cases hjj : j = j₀
    · subst hjj
      simpa using hFc
    · simp only [Function.update_of_ne hjj]
      exact blk4_cut_mono (hcut j) hεε

/-- The dense counting lemma with the edge `j₀` replaced. -/
private theorem blk4_dense_apply {k N : ℕ} [NeZero N] (j₀ : Fin k)
    (h : Fin k → (Fin k → ZMod N) → ℝ)
    (hh : ∀ j, IndepOf j (h j)) (hb : ∀ j x, 0 ≤ h j x ∧ h j x ≤ 1)
    (F F' : (Fin k → ZMod N) → ℝ) (hF : IndepOf j₀ F) (hF' : IndepOf j₀ F')
    (hFb : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hFb' : ∀ x, 0 ≤ F' x ∧ F' x ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (hFc : HCutSmall k N j₀ (fun x => F x - F' x) ε) :
    |(∑ x, F x * blk4_dens h j₀ x) / (N : ℝ) ^ k -
      (∑ x, F' x * blk4_dens h j₀ x) / (N : ℝ) ^ k| ≤ k * ε := by
  rw [← blk4_count_update j₀ h F hF, ← blk4_count_update j₀ h F' hF']
  refine dense_counting k N (Function.update h j₀ F) (Function.update h j₀ F') ε ?_ ?_ ?_ ?_ ?_
  · intro j
    by_cases hjj : j = j₀
    · subst hjj
      simpa using hF
    · rw [Function.update_of_ne hjj]
      exact hh j
  · intro j
    by_cases hjj : j = j₀
    · subst hjj
      simpa using hF'
    · rw [Function.update_of_ne hjj]
      exact hh j
  · intro j x
    by_cases hjj : j = j₀
    · subst hjj
      simpa using hFb x
    · rw [Function.update_of_ne hjj]
      exact hb j x
  · intro j x
    by_cases hjj : j = j₀
    · subst hjj
      simpa using hFb' x
    · rw [Function.update_of_ne hjj]
      exact hb j x
  · intro j
    by_cases hjj : j = j₀
    · subst hjj
      simpa using hFc
    · simp only [Function.update_of_ne hjj]
      exact blk4_cut_zero j _ (fun x => sub_self _) hε

private theorem blk4_step (k : ℕ) (hk : 3 ≤ k) (j₀ : Fin k) (T : Finset (Fin k))
    (ih : blk4_P k T) : blk4_P k (insert j₀ T) := by
  intro γ hγ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨ηs, hηs, hSLF⟩ := strong_linear_forms k (by omega) (γ ^ 2 / 128) (by positivity)
  obtain ⟨ε₁, η₁, hε₁, hη₁, hP₁⟩ := ih (γ ^ 2 / 96) (by positivity)
  obtain ⟨ε₂, hε₂0, hε₂1, hε₂k⟩ :
      ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ ≤ ε₁ ∧ (k : ℝ) * ε₂ ≤ γ ^ 2 / 96 := by
    refine ⟨min ε₁ (γ ^ 2 / 96 / k), lt_min hε₁ (by positivity), min_le_left _ _, ?_⟩
    calc (k : ℝ) * min ε₁ (γ ^ 2 / 96 / k) ≤ k * (γ ^ 2 / 96 / k) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hk0.le
      _ = γ ^ 2 / 96 := by field_simp
  obtain ⟨τ, hτ0, hτγ, hτε⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ γ ^ 2 / 64 ∧ τ ≤ ε₂ / 2 :=
    ⟨min (γ ^ 2 / 64) (ε₂ / 2), lt_min (by positivity) (by positivity), min_le_left _ _,
      min_le_right _ _⟩
  obtain ⟨ε₃, η₃, hε₃, hη₃, hP₃⟩ := ih (ε₂ / 2) (by positivity)
  obtain ⟨ε, hε0, hεγ, hε1, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ γ / 2 ∧ ε ≤ ε₁ ∧ ε ≤ ε₃ :=
    ⟨min (γ / 2) (min ε₁ ε₃), lt_min (by positivity) (lt_min hε₁ hε₃), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨η, hη0, hη1, hηγ, hηs', hη₁', hη₃', hητ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      η ≤ γ ^ 2 / 96 ∧ η ≤ ηs ∧ η ≤ η₁ ∧ η ≤ η₃ ∧ 3 * η ≤ τ ^ 2 := by
    have h7 : min (min 1 (γ ^ 2 / 96)) (min (min ηs η₁) (min η₃ (τ ^ 2 / 3))) ≤ τ ^ 2 / 3 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨min (min 1 (γ ^ 2 / 96)) (min (min ηs η₁) (min η₃ (τ ^ 2 / 3))),
      lt_min (lt_min one_pos (by positivity))
        (lt_min (lt_min hηs hη₁) (lt_min hη₃ (by positivity))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), by linarith⟩
  refine ⟨ε, η, hε0, hη0, ?_⟩
  intro N _ ν g g' hT hν hg hg' hb hb' hcut
  have hNk : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (blk4_Npos N) k
  have hνi : IndepOf j₀ (ν j₀) := by
    obtain ⟨_, hνI, _⟩ := hν
    exact hνI j₀
  have hνs : HLinearForms k N ν ηs := blk4_hlf_mono ν hν hηs'
  -- strong linear forms, in densified form
  have hs1 : |(∑ x, (ν j₀ x - 1) * (blk4_dens g j₀ x * blk4_dens g j₀ x)) / (N : ℝ) ^ k| ≤
      γ ^ 2 / 128 := by
    rw [blk4_slf_eq j₀ (ν j₀) hνi g g]
    exact hSLF N ν g g hνs hg hg (fun j => Or.inl (hb j)) (fun j => Or.inl (hb j)) j₀
  have hs2 : |(∑ x, (ν j₀ x - 1) * (blk4_dens g j₀ x * blk4_dens g' j₀ x)) / (N : ℝ) ^ k| ≤
      γ ^ 2 / 128 := by
    rw [blk4_slf_eq j₀ (ν j₀) hνi g g']
    exact hSLF N ν g g' hνs hg hg' (fun j => Or.inl (hb j)) (fun j => Or.inr (hb' j)) j₀
  have hs3 : |(∑ x, (ν j₀ x - 1) * (blk4_dens g' j₀ x * blk4_dens g' j₀ x)) / (N : ℝ) ^ k| ≤
      γ ^ 2 / 128 := by
    rw [blk4_slf_eq j₀ (ν j₀) hνi g' g']
    exact hSLF N ν g' g' hνs hg' hg' (fun j => Or.inr (hb' j)) (fun j => Or.inr (hb' j)) j₀
  -- the densified majorant is close to `1`
  have hV : (∑ x, (blk4_dens ν j₀ x - 1) ^ 2) / (N : ℝ) ^ k ≤ 3 * η :=
    densify_sq_le k N ν η hν j₀
  have hVa : ∑ x, |blk4_dens ν j₀ x - 1| ≤ τ * (N : ℝ) ^ k :=
    blk4_abs_mean _ hNk (blk4_card k N) _ η τ hτ0 hητ ((div_le_iff₀ hNk).mp hV)
  -- pointwise facts on the densified weights
  have hGb : ∀ x, 0 ≤ blk4_dens g j₀ x ∧ blk4_dens g j₀ x ≤ blk4_dens ν j₀ x := fun x =>
    ⟨blk4_dens_nonneg g j₀ (fun j y => (hb j y).1) x, blk4_dens_mono g ν j₀ hb x⟩
  have hG'b : ∀ x, 0 ≤ blk4_dens g' j₀ x ∧ blk4_dens g' j₀ x ≤ 1 := fun x =>
    ⟨blk4_dens_nonneg g' j₀ (fun j y => (hb' j y).1) x, blk4_dens_le_one g' j₀ hb' x⟩
  have hG'i : IndepOf j₀ (blk4_dens g' j₀) := blk4_dens_indep g' j₀
  have hmi : IndepOf j₀ (fun x => min (blk4_dens g j₀ x) 1) := by
    intro x y hxy
    show min (blk4_dens g j₀ x) 1 = min (blk4_dens g j₀ y) 1
    rw [blk4_dens_indep g j₀ x y hxy]
  have hmb : ∀ x, 0 ≤ min (blk4_dens g j₀ x) 1 ∧ min (blk4_dens g j₀ x) 1 ≤ 1 := fun x =>
    ⟨le_min (hGb x).1 zero_le_one, min_le_right _ _⟩
  -- claim (18)
  have h18 : HCutSmall k N j₀ (fun x => min (blk4_dens g j₀ x) 1 - blk4_dens g' j₀ x) ε₂ := by
    refine blk4_cut_mono (blk4_cut18 j₀ (blk4_dens g j₀) (blk4_dens g' j₀) (blk4_dens ν j₀)
      τ (ε₂ / 2) hGb hVa ?_) (by linarith)
    intro U hU hUb
    exact blk4_ih_apply j₀ T (ε₂ / 2) ε₃ η₃ hP₃ ν g g' ε η hT hν hη₃' hg hg' hb hb' hcut hε3
      U U hU hU hUb hUb (blk4_cut_zero j₀ _ (fun x => sub_self _) hε₃.le)
  -- claim (19): the three comparisons with the dense square
  have ht1 := blk4_ih_apply j₀ T (γ ^ 2 / 96) ε₁ η₁ hP₁ ν g g' ε η hT hν hη₁' hg hg' hb hb'
    hcut hε1 (fun x => min (blk4_dens g j₀ x) 1) (blk4_dens g' j₀) hmi hG'i hmb hG'b
    (blk4_cut_mono h18 hε₂1)
  have ht2 := blk4_ih_apply j₀ T (γ ^ 2 / 96) ε₁ η₁ hP₁ ν g g' ε η hT hν hη₁' hg hg' hb hb'
    hcut hε1 (blk4_dens g' j₀) (blk4_dens g' j₀) hG'i hG'i hG'b hG'b
    (blk4_cut_zero j₀ _ (fun x => sub_self _) hε₁.le)
  have ht3 := blk4_dense_apply j₀ g' hg' hb' (fun x => min (blk4_dens g j₀ x) 1)
    (blk4_dens g' j₀) hmi hG'i hmb hG'b ε₂ hε₂0.le h18
  -- the cut norm term and the mean of the majorant
  have hεt := blk4_cut_dens j₀ (fun x => g j₀ x - g' j₀ x) ε (hcut j₀) g' hg' hb'
  have hn := blk4_mean_le ν η hν j₀
  have hB : (1 + η) * (3 * η + 2 * τ + 3 * (γ ^ 2 / 96) + 4 * (γ ^ 2 / 128)) ≤
      (γ / 2) ^ 2 := by
    have h1 : 3 * η + 2 * τ + 3 * (γ ^ 2 / 96) + 4 * (γ ^ 2 / 128) ≤ γ ^ 2 / 8 := by
      linarith
    have h2 : 0 ≤ 3 * η + 2 * τ + 3 * (γ ^ 2 / 96) + 4 * (γ ^ 2 / 128) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hη1) h2]
  have hfin := blk4_abstract ((N : ℝ) ^ k) hNk (g j₀) (g' j₀) (ν j₀) (blk4_dens g j₀)
    (blk4_dens g' j₀) (blk4_dens ν j₀) ε η τ (γ ^ 2 / 128) (γ ^ 2 / 96) (γ / 2)
    (hb j₀) hGb hG'b hη0.le (by positivity) hB hn hs1 hs2 hs3 hV hVa ht1 ht2
    (ht3.trans hε₂k) hεt
  rw [blk4_count_self j₀ g (hg j₀), blk4_count_self j₀ g' (hg' j₀)]
  linarith

private theorem blk4_base (k : ℕ) (hk : 3 ≤ k) : blk4_P k ∅ := by
  intro γ hγ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine ⟨γ / k, 1, by positivity, one_pos, ?_⟩
  intro N _ ν g g' hT _ hg hg' hb hb' hcut
  have hb1 : ∀ j x, 0 ≤ g j x ∧ g j x ≤ 1 := by
    intro j x
    have h1 := hb j x
    rwa [hT j (Finset.notMem_empty j) x] at h1
  calc _ ≤ (k : ℝ) * (γ / k) := dense_counting k N g g' (γ / k) hg hg' hb1 hb' hcut
    _ = γ := by field_simp

private theorem blk4_main (k : ℕ) (hk : 3 ≤ k) (T : Finset (Fin k)) : blk4_P k T := by
  induction T using Finset.induction_on with
  | empty => exact blk4_base k hk
  | insert j₀ T _ ih => exact blk4_step k hk j₀ T ih

/-- Relative simplex counting lemma (Conlon, Fox and Zhao Theorem 6.5), by densification. -/
theorem relative_counting (k : ℕ) (hk : 3 ≤ k) (γ : ℝ) (hγ : 0 < γ) :
    ∃ (ε η : ℝ) (N₁ : ℕ), 0 < ε ∧ 0 < η ∧
      ∀ (N : ℕ) [NeZero N], N₁ ≤ N → ∀ (ν g g' : Fin k → (Fin k → ZMod N) → ℝ),
        HLinearForms k N ν η →
        (∀ j, IndepOf j (g j)) → (∀ j, IndepOf j (g' j)) →
        (∀ j x, 0 ≤ g j x ∧ g j x ≤ ν j x) → (∀ j x, 0 ≤ g' j x ∧ g' j x ≤ 1) →
        (∀ j, HCutSmall k N j (fun x => g j x - g' j x) ε) →
        |(∑ x : Fin k → ZMod N, ∏ j, g j x) / (N : ℝ) ^ k -
          (∑ x : Fin k → ZMod N, ∏ j, g' j x) / (N : ℝ) ^ k| ≤ γ := by
  obtain ⟨ε, η, hε, hη, h⟩ := blk4_main k hk univ γ hγ
  refine ⟨ε, η, 0, hε, hη, ?_⟩
  intro N _ _ ν g g' hν hg hg' hb hb' hcut
  exact h N ν g g' (fun j hj => absurd (mem_univ j) hj) hν hg hg' hb hb' hcut

end
end GreenTao
