import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Endpoint
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Assemble
namespace KcShift95.Transfer
open Finset Classical
noncomputable section

def labelWindow (P : PrmW) (b : ℕ) : Finset ℕ :=
  (Icc 1 (8*P.D*P.Y)).filter (fun c => isProdCard P (JJ P+1) c ∧ P.D*P.Y*P.M ≤ c*b)

def scaleMass (P : PrmW) (b : ℕ) : ℝ :=
  κ_J P * ((labelWindow P b).card : ℝ) / ((P.D : ℝ)*(P.Y : ℝ))

lemma scaleMass_nonneg (P : PrmW) (b : ℕ) : 0 ≤ scaleMass P b := by
  unfold scaleMass κ_J Vp KcThm26.Vmass
  positivity

theorem endpoint_mass (P : PrmW) (hP : HypW P) {ζ ζβ C : ℝ} {a b c₂ d₂ : ℕ}
    {α β : ℕ → ℂ} (hζ0 : 0 < ζ) (hζβ : ζβ = 0 ∨ ζβ = ζ)
    (h26 : 26 * (Lg P)^ζ ≤ P.δ*Lg P)
    (hMa : P.M ≤ a) (hb : b ≤ 2*P.M) (hMc : P.N₀ ≤ c₂) (hd : d₂ ≤ 2*P.N₀)
    (hCo : KcShiftTII.Coeffs (P.H : ℝ) P.N C ζ ζβ a b c₂ d₂ α β)
    (hdisj : ∀ i j : Fin P.k, i ≠ j → Disjoint (KcThm26.markSet P.H P.k P.lam i) (KcThm26.markSet P.H P.k P.lam j))
    (hlam : 0 < P.lam 1) (hle : ∀ i : Fin P.k, P.lam 1 ≤ P.lam ((i : ℕ)+1))
    (hNz : (P.N.natAbs : ℝ) < Real.exp ((Lg P)^ζ)) :
    κ_J P * ∑ g ∈ range P.N.natAbs, ∑ u ∈ S_fiber P g,
      ‖KcShiftTII.fD (P.H : ℝ) ζ a b c₂ d₂ (fun m => star (α m)) β u‖^2 ≤
    9*((P.D : ℝ)*P.Y*P.M*P.N₀)*(Lg P)^(4*C-ζ-ζβ)*scaleMass P b := by
  have hD1 := hP.hD1
  have hY1 := hP.hY1
  have hxpos : (0 : ℝ) < P.H := by exact_mod_cast (by have := hP.hH; omega : 0 < P.H)
  set L := Lg P
  have hL1 : 1 < L := Lg_pos P hP
  have hLpos : 0 < L := by linarith
  have hκ0 : 0 ≤ κ_J P := by unfold κ_J Vp KcThm26.Vmass; positivity
  obtain ⟨hα,hβ,_,hβsupp⟩ := hCo
  have hαstar : ∀ m, ‖star (α m)‖ ≤ L^C := fun m => by rw [norm_star]; exact hα m
  let f := KcShiftTII.fD (P.H : ℝ) ζ a b c₂ d₂ (fun m => star (α m)) β
  have hcop : ∀ g, ∀ u ∈ S_fiber P g, f u ≠ 0 → Nat.Coprime u.1.1 P.N.natAbs :=
    fun g u hu hf => active_coprime hP hdisj hlam hle hNz hu hf
  have hnf := normSq_fD_le (P := P) (ζ := ζ) (a := a) (b := b) (c₂ := c₂) (d₂ := d₂)
    (α := fun m => star (α m)) (β := β) (A := L^C) (B := L^C) hP.hNne hαstar hβ hcop
  set sD := scaleMass P b
  have hIm_bd : ((((Finset.Ioc a b).filter
      (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ))).card : ℕ) : ℝ) ≤
      3 * (P.M : ℝ) * L ^ (-ζ) :=
    KcShiftTII.C2Red.rough_card_le_three hxpos hL1.le hζ0 hP.hM hMa hb h26
  have hIn_bd : ((((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℕ) : ℝ) ≤
      3 * (P.N₀ : ℝ) * L ^ (-ζβ) := by
    rcases hζβ with h0 | h0
    · rw [h0, neg_zero, Real.rpow_zero, mul_one]
      have hsub : (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0) ⊆ Finset.Ioc c₂ d₂ :=
        Finset.filter_subset _ _
      have hc1 : (((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
          ((Finset.Ioc c₂ d₂).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have hc2 : ((Finset.Ioc c₂ d₂).card : ℝ) ≤ (P.N₀ : ℝ) := by
        rw [Nat.card_Ioc]
        have : d₂ - c₂ ≤ P.N₀ := by omega
        exact_mod_cast this
      linarith
    · rw [h0]
      have hsub : (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0) ⊆
          (Finset.Ioc c₂ d₂).filter (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ)) := by
        intro n hn
        obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
        by_contra hnr
        apply hne
        apply hβsupp n
        rintro ⟨_, _, _, h1 | h2⟩
        · rw [h0] at h1; linarith
        · exact hnr h2
      have hle : (((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
          ((((Finset.Ioc c₂ d₂).filter
            (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hle.trans (KcShiftTII.C2Red.rough_card_le_three hxpos hL1.le hζ0 hP.hN hMc hd h26)
  have hLC4 : (L ^ C) ^ 2 * (L ^ C) ^ 2 = L ^ (4 * C) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
    congr 1; push_cast; ring
  have hLcomb : L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ) = L ^ (4 * C - ζ - ζβ) := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; ring_nf
  have hnf2 : ∑ g ∈ Finset.range P.N.natAbs, ∑ u ∈ S_fiber P g,
        ‖f u‖ ^ 2 ≤
      L ^ (4 * C) * (3 * (P.M : ℝ) * L ^ (-ζ)) * (3 * (P.N₀ : ℝ) * L ^ (-ζβ)) *
        ((labelWindow P b).card : ℝ) := by
    refine hnf.trans ?_
    rw [hLC4]
    have h1 := mul_le_mul_of_nonneg_left hIm_bd (show 0 ≤ L ^ (4 * C) by positivity)
    have h2 := mul_le_mul h1 hIn_bd (Nat.cast_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
  have hDYpos : (0 : ℝ) < (P.D : ℝ) * (P.Y : ℝ) := by exact mul_pos (by exact_mod_cast (by omega : 0 < P.D)) (by exact_mod_cast (by omega : 0 < P.Y))
  calc κ_J P *
          ∑ g ∈ Finset.range P.N.natAbs, ∑ u ∈ S_fiber P g, ‖f u‖ ^ 2
      ≤ κ_J P *
          (L ^ (4 * C) * (3 * (P.M : ℝ) * L ^ (-ζ)) * (3 * (P.N₀ : ℝ) * L ^ (-ζβ)) *
            ((labelWindow P b).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hnf2 hκ0
    _ = 9 * ((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) *
          (L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ)) * sD := by
        change _ = _ * _ * scaleMass P b; unfold scaleMass; field_simp [hDYpos.ne']; ring
    _ = 9 * ((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
        rw [hLcomb]
end
end KcShift95.Transfer
