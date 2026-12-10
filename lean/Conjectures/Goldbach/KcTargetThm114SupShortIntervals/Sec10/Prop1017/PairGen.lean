import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.PairA

/-! Proposition 10.17, Step 8 (interpolation): Lemma 5.6 for an arbitrary Hermitian kernel on
each fiber.  Fork of `KcThm26.MinRed.pairA_D_le_of_TR_S` (Sec10/Prop101/PairS.lean), where the
kernel `K_A` is a parameter (only its Hermitian symmetry is used), the endpoint vector is
`α(u₁/c) β(u₂)` and the size condition is `M N₀ ≤ H`.  Owner KTf. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcSec10.P1017

open KcThm26 KcThm26.MinRed

/-- `fiber_box_card_le` (Red/Common.lean) with `M N₀ ≤ H`. -/
lemma fiber_box_card_le' {H D Y M N₀ α : ℕ}
    (hH : 1 ≤ H) (hD : 1 ≤ D) (hY : 1 ≤ Y) (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hMN : M * N₀ ≤ H) :
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    (B_D.filter inFiber).card ≤ 1040 * D * Y := by
  intro B_D inFiber
  by_cases hne : (B_D.filter inFiber).Nonempty
  · rcases hne with ⟨v₀, hv₀⟩
    rcases Finset.mem_filter.mp hv₀ with ⟨hv₀B, hv₀_dvd, hv₀_gcd⟩
    rcases Finset.mem_product.mp hv₀B with ⟨hx₀I, hy₀I⟩
    set x₀ : ℤ := (v₀.1 : ℤ)
    set y₀ : ℤ := (v₀.2 : ℤ)
    set z₀ : ℤ := (y₀ - (α : ℤ) * x₀) / (H : ℤ)
    have hH0 : (H : ℤ) ≠ 0 := by omega
    have hHpos : (0 : ℤ) < (H : ℤ) := by omega
    have hy₀_eq : y₀ = (α : ℤ) * x₀ + (H : ℤ) * z₀ := by
      rcases hv₀_dvd with ⟨w, hw⟩
      have hz₀ : z₀ = w := by dsimp only [z₀]; rw [hw, Int.mul_ediv_cancel_left _ hH0]
      rw [hz₀]; linarith
    -- Build reduced basis (x', y') with det = -H using Int.gcd_eq_gcd_ab
    set x' : ℤ := Int.gcdB x₀ z₀
    set z' : ℤ := -Int.gcdA x₀ z₀
    set y' : ℤ := (α : ℤ) * x' + (H : ℤ) * z'
    have hbez : z₀ * x' - x₀ * z' = 1 := by
      have hg := Int.gcd_eq_gcd_ab x₀ z₀
      rw [hv₀_gcd] at hg
      push_cast at hg
      dsimp only [x', z']
      linarith
    have hdet : x₀ * y' - y₀ * x' = -(H : ℤ) := by
      linear_combination x₀ * (rfl : y' = (α : ℤ) * x' + (H : ℤ) * z') - x' * hy₀_eq - (H : ℤ) * hbez
    -- Define coordinate map v ↦ (w₁, w₂)
    let w2 : ℕ × ℕ → ℤ := fun v => -((x₀ * (v.2 : ℤ) - y₀ * (v.1 : ℤ)) / (H : ℤ))
    let w1 : ℕ × ℕ → ℤ := fun v => -((y' * (v.1 : ℤ) - x' * (v.2 : ℤ)) / (H : ℤ))
    have hcoords : ∀ v ∈ B_D.filter inFiber,
        (v.1 : ℤ) = x₀ * w1 v + x' * w2 v ∧
        (v.2 : ℤ) = y₀ * w1 v + y' * w2 v ∧
        |w2 v| ≤ 32 * (D : ℤ) * (Y : ℤ) := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvB, hv_dvd, _⟩
      rcases Finset.mem_product.mp hvB with ⟨hxI, hyI⟩
      rcases hv_dvd with ⟨zv, hzv⟩
      have hyv : (v.2 : ℤ) = (α : ℤ) * (v.1 : ℤ) + (H : ℤ) * zv := by linarith
      have hdvd2 : (H : ℤ) ∣ x₀ * (v.2 : ℤ) - y₀ * (v.1 : ℤ) := by
        refine ⟨x₀ * zv - z₀ * (v.1 : ℤ), ?_⟩
        linear_combination x₀ * hyv - (v.1 : ℤ) * hy₀_eq
      have hdvd1 : (H : ℤ) ∣ y' * (v.1 : ℤ) - x' * (v.2 : ℤ) := by
        refine ⟨z' * (v.1 : ℤ) - x' * zv, ?_⟩
        linear_combination (v.1 : ℤ) * (rfl : y' = (α : ℤ) * x' + (H : ℤ) * z') - x' * hyv
      have hw2_mul : (H : ℤ) * w2 v = -(x₀ * (v.2 : ℤ) - y₀ * (v.1 : ℤ)) := by
        dsimp only [w2]; rw [mul_neg, Int.mul_ediv_cancel' hdvd2]
      have hw1_mul : (H : ℤ) * w1 v = -(y' * (v.1 : ℤ) - x' * (v.2 : ℤ)) := by
        dsimp only [w1]; rw [mul_neg, Int.mul_ediv_cancel' hdvd1]
      have hx_eq : (v.1 : ℤ) = x₀ * w1 v + x' * w2 v := by
        apply mul_left_cancel₀ hH0
        linear_combination -x₀ * hw1_mul - x' * hw2_mul + (v.1 : ℤ) * hdet
      have hy_eq : (v.2 : ℤ) = y₀ * w1 v + y' * w2 v := by
        apply mul_left_cancel₀ hH0
        linear_combination -y₀ * hw1_mul - y' * hw2_mul + (v.2 : ℤ) * hdet
      have hw2_bd : |w2 v| ≤ 32 * (D : ℤ) * (Y : ℤ) := by
        have hx₀_nn : (0 : ℤ) ≤ x₀ := Nat.cast_nonneg _
        have hy₀_nn : (0 : ℤ) ≤ y₀ := Nat.cast_nonneg _
        have hx_nn : (0 : ℤ) ≤ (v.1 : ℤ) := Nat.cast_nonneg _
        have hy_nn : (0 : ℤ) ≤ (v.2 : ℤ) := Nat.cast_nonneg _
        have hx₀_le : x₀ ≤ 16 * (D : ℤ) * (Y : ℤ) * (M : ℤ) := by
          dsimp only [x₀]; exact_mod_cast (Finset.mem_Icc.mp hx₀I).2
        have hy₀_le : y₀ ≤ 2 * (N₀ : ℤ) := by
          dsimp only [y₀]; exact_mod_cast (Finset.mem_Icc.mp hy₀I).2
        have hx_le : (v.1 : ℤ) ≤ 16 * (D : ℤ) * (Y : ℤ) * (M : ℤ) := by
          exact_mod_cast (Finset.mem_Icc.mp hxI).2
        have hy_le : (v.2 : ℤ) ≤ 2 * (N₀ : ℤ) := by
          exact_mod_cast (Finset.mem_Icc.mp hyI).2
        have hMN_z : (M : ℤ) * (N₀ : ℤ) ≤ (H : ℤ) := by exact_mod_cast hMN
        have hprod1 : x₀ * (v.2 : ℤ) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) := by
          have h1 : x₀ * (v.2 : ℤ) ≤ (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) * (2 * (N₀ : ℤ)) :=
            mul_le_mul hx₀_le hy_le hy_nn (by positivity)
          have h2 : (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) * (2 * (N₀ : ℤ)) =
              32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) := by ring
          have h3 : 32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) :=
            mul_le_mul_of_nonneg_left hMN_z (by positivity)
          linarith
        have hprod2 : y₀ * (v.1 : ℤ) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) := by
          have h1 : y₀ * (v.1 : ℤ) ≤ (2 * (N₀ : ℤ)) * (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) :=
            mul_le_mul hy₀_le hx_le hx_nn (by positivity)
          have h2 : (2 * (N₀ : ℤ)) * (16 * (D : ℤ) * (Y : ℤ) * (M : ℤ)) =
              32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) := by ring
          have h3 : 32 * (D : ℤ) * (Y : ℤ) * ((M : ℤ) * (N₀ : ℤ)) ≤ 32 * (D : ℤ) * (Y : ℤ) * (H : ℤ) :=
            mul_le_mul_of_nonneg_left hMN_z (by positivity)
          linarith
        have habs_mul : (H : ℤ) * |w2 v| ≤ (H : ℤ) * (32 * (D : ℤ) * (Y : ℤ)) := by
          rw [← abs_of_pos hHpos, ← abs_mul, abs_of_pos hHpos, hw2_mul, abs_neg, abs_le]
          constructor <;> nlinarith [mul_nonneg hx₀_nn hy_nn, mul_nonneg hy₀_nn hx_nn]
        exact le_of_mul_le_mul_left habs_mul hHpos
      exact ⟨hx_eq, hy_eq, hw2_bd⟩
    -- Count by fibers over w2 ∈ Icc (-32*D*Y) (32*D*Y): each fiber has ≤ 16 elements!
    let W2Set := Finset.Icc (-(32 * (D : ℤ) * (Y : ℤ))) (32 * (D : ℤ) * (Y : ℤ))
    have hfib := Finset.card_eq_sum_card_fiberwise (s := B_D.filter inFiber) (t := W2Set) (f := w2)
      (fun v hv => Finset.mem_Icc.mpr (abs_le.mp (hcoords v hv).2.2))
    rw [hfib]
    have hper_w2 : ∀ k ∈ W2Set, ((B_D.filter inFiber).filter (fun v => w2 v = k)).card ≤ 16 := by
      intro k _
      by_cases hkne : ((B_D.filter inFiber).filter (fun v => w2 v = k)).Nonempty
      · rcases hkne with ⟨v₁, hv₁⟩
        obtain ⟨vmin, hvmin_mem, hvmin_le⟩ :=
          ((B_D.filter inFiber).filter (fun v => w2 v = k)).exists_min_image w1 ⟨v₁, hv₁⟩
        have hvmin_in := (Finset.mem_filter.mp hvmin_mem).1
        have hvmin_w2 := (Finset.mem_filter.mp hvmin_mem).2
        have hDYM_pos : (0 : ℤ) < (D : ℤ) * (Y : ℤ) * (M : ℤ) := by positivity
        have hx₀_ge : (D : ℤ) * (Y : ℤ) * (M : ℤ) ≤ x₀ := by
          dsimp only [x₀]; exact_mod_cast (Finset.mem_Icc.mp hx₀I).1
        have hmap_to : ∀ v ∈ (B_D.filter inFiber).filter (fun v => w2 v = k),
            (w1 v - w1 vmin).toNat ∈ Finset.range 16 := by
          intro v hv
          have hv_in := (Finset.mem_filter.mp hv).1
          have hv_w2 := (Finset.mem_filter.mp hv).2
          have hge : w1 vmin ≤ w1 v := hvmin_le v hv
          have hxv := (hcoords v hv_in).1
          have hxvm := (hcoords vmin hvmin_in).1
          have hdiff : (v.1 : ℤ) - (vmin.1 : ℤ) = x₀ * (w1 v - w1 vmin) := by
            rw [hxv, hxvm, hv_w2, hvmin_w2]; ring
          have hv1_le : (v.1 : ℤ) ≤ 16 * (D : ℤ) * (Y : ℤ) * (M : ℤ) := by
            have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hv_in).1).1).2
            exact_mod_cast this
          have hvm1_ge : (D : ℤ) * (Y : ℤ) * (M : ℤ) ≤ (vmin.1 : ℤ) := by
            have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hvmin_in).1).1).1
            exact_mod_cast this
          have hlt16 : w1 v - w1 vmin < 16 := by
            by_contra hge16
            push Not at hge16
            have h1 : 16 * ((D : ℤ) * (Y : ℤ) * (M : ℤ)) ≤ x₀ * (w1 v - w1 vmin) := by
              nlinarith only [hx₀_ge, hge16, hDYM_pos]
            linarith only [hdiff, hv1_le, hvm1_ge, h1, hDYM_pos]
          rw [Finset.mem_range]
          omega
        have hinj : Set.InjOn (fun v => (w1 v - w1 vmin).toNat)
            (((B_D.filter inFiber).filter (fun v => w2 v = k) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro u hu v hv huv
          have hu_in := (Finset.mem_filter.mp hu).1
          have hv_in := (Finset.mem_filter.mp hv).1
          have hu_w2 := (Finset.mem_filter.mp hu).2
          have hv_w2 := (Finset.mem_filter.mp hv).2
          have hge_u : w1 vmin ≤ w1 u := hvmin_le u hu
          have hge_v : w1 vmin ≤ w1 v := hvmin_le v hv
          dsimp only at huv
          have hw1_eq : w1 u = w1 v := by omega
          have hx_eq : (u.1 : ℤ) = (v.1 : ℤ) := by
            rw [(hcoords u hu_in).1, (hcoords v hv_in).1, hw1_eq, hu_w2, hv_w2]
          have hy_eq : (u.2 : ℤ) = (v.2 : ℤ) := by
            rw [(hcoords u hu_in).2.1, (hcoords v hv_in).2.1, hw1_eq, hu_w2, hv_w2]
          exact Prod.ext (by exact_mod_cast hx_eq) (by exact_mod_cast hy_eq)
        calc
          ((B_D.filter inFiber).filter (fun v => w2 v = k)).card
              ≤ (Finset.range 16).card := Finset.card_le_card_of_injOn _ hmap_to hinj
          _ = 16 := Finset.card_range 16
      · rw [Finset.not_nonempty_iff_eq_empty.mp hkne, Finset.card_empty]
        exact Nat.zero_le 16
    calc
      ∑ k ∈ W2Set, ((B_D.filter inFiber).filter (fun v => w2 v = k)).card
          ≤ ∑ _k ∈ W2Set, 16 := Finset.sum_le_sum hper_w2
      _ = W2Set.card * 16 := by simp
      _ ≤ (65 * D * Y) * 16 := by
            refine Nat.mul_le_mul_right 16 ?_
            have hW2 : W2Set.card = 64 * D * Y + 1 := by
              dsimp only [W2Set]
              rw [Int.card_Icc]
              have hval : 32 * (D : ℤ) * (Y : ℤ) + 1 - -(32 * (D : ℤ) * (Y : ℤ)) =
                  ((64 * D * Y + 1 : ℕ) : ℤ) := by push_cast; ring
              rw [hval, Int.toNat_natCast]
            have hDY : 1 ≤ D * Y := Nat.mul_pos hD hY
            rw [hW2]
            nlinarith only [hDY]
      _ = 1040 * D * Y := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

open Classical in
/-- Lemma 5.6 with the endpoint norm bound `S`, for a Hermitian kernel `K_A g` on each fiber. -/
lemma pairGen_le
    {H k J m_exp M N₀ M₁ M₂ N₁ N₂ Y D : ℕ} {ζ C_β : ℝ} {lam : ℕ → ℝ} {S : ℝ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (_hCβ : 0 < C_β)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀)
    (hMN : M * N₀ ≤ H) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hz : ∀ i : Fin k, ∀ p ∈ markSet H k lam i,
      (p : ℝ) < Real.exp ((Real.log (H : ℝ)) ^ ζ))
    (hV_pos : 0 < Vmass H k lam)
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ (Real.log (H : ℝ)) ^ (C_β / 2))
    (hβ : ∀ n, ‖β n‖ ≤ (Real.log (H : ℝ)) ^ (C_β / 2))
    (K_A : ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ)
    (hKA_herm : ∀ g u u', K_A g u' u = star (K_A g u u')) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ζ)
    let R := 2 ^ m_exp
    let P := markSet H k lam
    let V := Vmass H k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p
    let A_Y := AY H k lam Y
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := Finset.Ioc N₁ N₂
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (g : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let S_fiber := fun (g : ℕ) =>
      (B_D.filter (inFiber g)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        α (u.1.1 / u.2) * β u.1.2
      else 0
    let pairA : ℂ :=
      ∑ g ∈ Finset.range H, (κ_J : ℂ) *
        ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_A g u u' * f_D u'
    let A_pow : ℕ → ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun g m =>
      Nat.rec
        (fun u u' => if u = u' then (1 : ℂ) else 0)
        (fun _ prev u u' => ∑ w ∈ S_fiber g, K_A g u w * prev w u')
        m
    let T_R : ℂ :=
      ∑ g ∈ Finset.range H, ∑ v ∈ B_D.filter (inFiber g), (κ_J : ℂ) *
        ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c),
          ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c),
            A_pow g (2 * R) (v, c) (v, c')
    (∑ g ∈ Finset.range H, κ_J * ∑ u ∈ S_fiber g, ‖f_D u‖ ^ 2) ≤ S →
    ‖pairA‖ ≤
      (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ (1 / (2 * (R : ℝ))) *
        S ^ (1 - 1 / (2 * (R : ℝ))) * ‖T_R‖ ^ (1 / (2 * (R : ℝ))) := by
  intro L z R P V isProdCard A_Y I_M I_N κ_J B_D inFiber S_fiber
    f_D pairA A_pow T_R hS
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hL2β_eq : (L ^ C_β) ^ 2 = L ^ (2 * C_β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
  have hL2β_nn : 0 ≤ L ^ (2 * C_β) := Real.rpow_nonneg hLpos.le _
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (pow_nonneg hV_pos.le _)
  have hR_ge1 : 1 ≤ R := Nat.one_le_pow m_exp 2 (by norm_num)
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  set θ : ℝ := 1 / (2 * (R : ℝ))
  have hθ_pos : 0 < θ := div_pos zero_lt_one h2R_pos
  have hθ_le1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [div_le_one h2R_pos]
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
    linarith
  have h1mθ_nn : 0 ≤ 1 - θ := by linarith only [hθ_le1]
  have hDY_pos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) := by positivity
  -- Helper: sum over S_fiber g = ∑ v ∈ B_D.filter (inFiber g), ∑ c ∈ C_v v
  let C_v := fun (v : ℕ × ℕ) => v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)
  have hsum_Sfiber : ∀ (g : ℕ) (Fg : ((ℕ × ℕ) × ℕ) → ℂ),
      ∑ u ∈ S_fiber g, Fg u = ∑ v ∈ B_D.filter (inFiber g), ∑ c ∈ C_v v, Fg (v, c) := by
    intro g Fg
    dsimp only [S_fiber]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun v _ => Finset.sum_image fun c₁ _ c₂ _ h => congrArg Prod.snd h
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.mp hu1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  -- Unique-c fiber collapsing: f_D (v, c) = f_vec v for all c ∈ C_v v
  let f_vec : ℕ × ℕ → ℂ := fun v =>
    if h : ∃ c ∈ C_v v, (v.1 / c) ∈ I_M ∧ v.2 ∈ I_N then
      α (v.1 / h.choose) * β v.2
    else 0
  have hfD_eq_fvec : ∀ (v : ℕ × ℕ) (c : ℕ), c ∈ C_v v → f_D (v, c) = f_vec v := by
    intro v c hc
    dsimp only [f_D, f_vec]
    split_ifs with h1 h2 h3
    · have hch_mem : h2.choose ∈ C_v v := h2.choose_spec.1
      have hch_IM : v.1 / h2.choose ∈ I_M := h2.choose_spec.2.1
      have hc_eq : c = h2.choose :=
        unique_c_in_fiber_of_rough hk hdisj hlam hle hz
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hch_mem).1)
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hc).1)
          (Finset.mem_filter.mp hch_mem).2.2
          (Finset.mem_filter.mp hc).2.2
          (Finset.mem_filter.mp hch_IM).2.1
      rw [hc_eq]
    · exact absurd ⟨c, hc, h1⟩ h2
    · have hch_mem : h3.choose ∈ C_v v := h3.choose_spec.1
      have hch_IM : v.1 / h3.choose ∈ I_M := h3.choose_spec.2.1
      have hch_IN : v.2 ∈ I_N := h3.choose_spec.2.2
      have hc_eq : c = h3.choose :=
        unique_c_in_fiber_of_rough hk hdisj hlam hle hz
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hch_mem).1)
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hc).1)
          (Finset.mem_filter.mp hch_mem).2.2
          (Finset.mem_filter.mp hc).2.2
          (Finset.mem_filter.mp hch_IM).2.1
      exact absurd ⟨hc_eq.symm ▸ hch_IM, hch_IN⟩ h1
    · rfl
  have hfvec_bd : ∀ v, ‖f_vec v‖ ≤ L ^ C_β := by
    intro v
    dsimp only [f_vec]
    split_ifs with h
    · rw [norm_mul]
      have h0 := mul_le_mul (hα (v.1 / h.choose)) (hβ v.2) (norm_nonneg _)
        (Real.rpow_nonneg hLpos.le _)
      refine h0.trans (le_of_eq ?_)
      rw [← Real.rpow_add hLpos]; congr 1; ring
    · rw [norm_zero]; exact Real.rpow_nonneg hLpos.le _
  -- Per-fiber Hermitian spectral quantities
  let pair1 : ℕ → ℂ := fun g =>
    (κ_J : ℂ) * ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_A g u u' * f_D u'
  let normSqF : ℕ → ℝ := fun g => κ_J * ∑ u ∈ S_fiber g, ‖f_D u‖ ^ 2
  let normSqKR : ℕ → ℝ := fun g =>
    κ_J * ∑ w ∈ S_fiber g, ‖∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * f_D u'‖ ^ 2
  let T_R_α : ℕ → ℝ := fun g =>
    ∑ v ∈ B_D.filter (inFiber g),
      κ_J * ∑ w ∈ S_fiber g, ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2
  -- Step 1: normSqKR g ≤ (1040 * D * Y * L^(2*C_β)) * T_R_α g
  have hnormSqKR_le : ∀ g, normSqKR g ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) * T_R_α g := by
    intro g
    have hF_card : ((B_D.filter (inFiber g)).card : ℝ) ≤ 1040 * (D : ℝ) * (Y : ℝ) := by
      exact_mod_cast fiber_box_card_le' (α := g) (by omega : 1 ≤ H) hD1 hY1 hM hN₀ hMN
    have hper_w : ∀ w ∈ S_fiber g,
        ‖∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * f_D u'‖ ^ 2 ≤
          (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            ∑ v ∈ B_D.filter (inFiber g), ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 := by
      intro w _
      have hrew : ∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * f_D u' =
          ∑ v ∈ B_D.filter (inFiber g), f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c) := by
        rw [hsum_Sfiber g]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [hfD_eq_fvec v c hc, mul_comm]
      rw [hrew]
      have htri : ‖∑ v ∈ B_D.filter (inFiber g),
            f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ≤
          ∑ v ∈ B_D.filter (inFiber g),
            ‖f_vec v‖ * ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ := by
        calc ‖∑ v ∈ B_D.filter (inFiber g), f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖
            ≤ ∑ v ∈ B_D.filter (inFiber g), ‖f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ :=
              norm_sum_le _ _
          _ = _ := Finset.sum_congr rfl fun v _ => norm_mul _ _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (B_D.filter (inFiber g))
        (fun v => ‖f_vec v‖) (fun v => ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖)
      have hfsum : ∑ v ∈ B_D.filter (inFiber g), ‖f_vec v‖ ^ 2 ≤ 1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β) := by
        calc ∑ v ∈ B_D.filter (inFiber g), ‖f_vec v‖ ^ 2
            ≤ ∑ _v ∈ B_D.filter (inFiber g), L ^ (2 * C_β) := Finset.sum_le_sum fun v _ => by
              rw [← hL2β_eq]; exact pow_le_pow_left₀ (norm_nonneg _) (hfvec_bd v) 2
          _ = ((B_D.filter (inFiber g)).card : ℝ) * L ^ (2 * C_β) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (1040 * (D : ℝ) * (Y : ℝ)) * L ^ (2 * C_β) := mul_le_mul_of_nonneg_right hF_card hL2β_nn
      calc ‖∑ v ∈ B_D.filter (inFiber g), f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2
          ≤ (∑ v ∈ B_D.filter (inFiber g), ‖f_vec v‖ * ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ v ∈ B_D.filter (inFiber g), ‖f_vec v‖ ^ 2) *
              (∑ v ∈ B_D.filter (inFiber g), ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2) := hcs
        _ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
              ∑ v ∈ B_D.filter (inFiber g), ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hfsum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    dsimp only [normSqKR, T_R_α]
    calc κ_J * ∑ w ∈ S_fiber g, ‖∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * f_D u'‖ ^ 2
        ≤ κ_J * ∑ w ∈ S_fiber g, (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            ∑ v ∈ B_D.filter (inFiber g), ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_w) hκ_nn
      _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            (κ_J * ∑ w ∈ S_fiber g, ∑ v ∈ B_D.filter (inFiber g),
              ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            ∑ v ∈ B_D.filter (inFiber g),
              κ_J * ∑ w ∈ S_fiber g, ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 := by
          congr 1; rw [Finset.sum_comm, Finset.mul_sum]
  -- Step 2: ((∑ g ∈ range H, T_R_α g : ℝ) : ℂ) = T_R, hence ∑ g, T_R_α g = ‖T_R‖
  have hTR_cast : ((∑ g ∈ Finset.range H, T_R_α g : ℝ) : ℂ) = T_R := by
    dsimp only [T_R_α, T_R]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    let u_v : ((ℕ × ℕ) × ℕ) → ℂ := fun u => if u.1 = v then 1 else 0
    have happly_eq : ∀ w ∈ S_fiber g,
        ∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * u_v u' =
          ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c) := by
      intro w _
      rw [hsum_Sfiber g]
      have hterm : ∀ v' ∈ B_D.filter (inFiber g),
          (∑ c ∈ C_v v', matPow (S_fiber g) (K_A g) R w (v', c) * u_v (v', c)) =
          if v' = v then ∑ c ∈ C_v v', matPow (S_fiber g) (K_A g) R w (v', c) else 0 := by
        intro v' _
        dsimp only [u_v]
        by_cases h : v' = v
        · simp only [h, ↓reduceIte, mul_one]
        · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (B_D.filter (inFiber g)) v _]
      simp only [hv, ↓reduceIte]
    have hnormSq_eq :
        ((κ_J * ∑ w ∈ S_fiber g, ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 : ℝ) : ℂ) =
        ((κ_J * ∑ w ∈ S_fiber g, ‖∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * u_v u'‖ ^ 2 : ℝ) : ℂ) := by
      congr 2; refine Finset.sum_congr rfl fun w hw => by rw [happly_eq w hw]
    rw [hnormSq_eq, hermitian_normSq_applyK_eq (S_fiber g) (K_A g) (fun u _ u' _ => hKA_herm g u u') κ_J R u_v]
    congr 1
    rw [hsum_Sfiber g]
    have houter : ∀ v₁ ∈ B_D.filter (inFiber g),
        (∑ c ∈ C_v v₁, ∑ u' ∈ S_fiber g, star (u_v (v₁, c)) * matPow (S_fiber g) (K_A g) (2 * R) (v₁, c) u' * u_v u') =
        if v₁ = v then ∑ c ∈ C_v v₁, ∑ c' ∈ C_v v, matPow (S_fiber g) (K_A g) (2 * R) (v₁, c) (v, c') else 0 := by
      intro v₁ _
      by_cases h1 : v₁ = v
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hsum_Sfiber g]
        have hinner : ∀ v₂ ∈ B_D.filter (inFiber g),
            (∑ c' ∈ C_v v₂, star (u_v (v, c)) * matPow (S_fiber g) (K_A g) (2 * R) (v, c) (v₂, c') * u_v (v₂, c')) =
            if v₂ = v then ∑ c' ∈ C_v v₂, matPow (S_fiber g) (K_A g) (2 * R) (v, c) (v₂, c') else 0 := by
          intro v₂ _
          dsimp only [u_v]
          by_cases h2 : v₂ = v
          · simp only [h2, ↓reduceIte, star_one, one_mul, mul_one]
          · simp only [h2, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (B_D.filter (inFiber g)) v _]
        simp only [hv, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun u' _ => ?_
        dsimp only [u_v]; simp only [h1, ↓reduceIte, star_zero, zero_mul]
    rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq' (B_D.filter (inFiber g)) v _]
    simp only [hv, ↓reduceIte]
    have hpow_eq : matPow (S_fiber g) (K_A g) (2 * R) = A_pow g (2 * R) :=
      matPow_eq_natRec (S_fiber g) (K_A g) (2 * R)
    rw [hpow_eq]
  have hTR_nn : ∀ g, 0 ≤ T_R_α g := fun g =>
    Finset.sum_nonneg fun _ _ => mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hTR_sum_eq : ∑ g ∈ Finset.range H, T_R_α g = ‖T_R‖ := by
    have hnn : 0 ≤ ∑ g ∈ Finset.range H, T_R_α g := Finset.sum_nonneg fun g _ => hTR_nn g
    rw [← hTR_cast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  -- Step 3: Per-fiber spectral Hölder + cross-fiber Hölder over g ∈ range H
  have hper_α : ∀ g ∈ Finset.range H,
      ‖pair1 g‖ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
        ((normSqF g) ^ (1 - θ) * (T_R_α g) ^ θ) := by
    intro g _
    have hsp := hermitian_spectral_holder_pow2 (S_fiber g) (K_A g)
      (fun u _ u' _ => hKA_herm g u u') κ_J hκ_nn f_D m_exp
    have hnormF_nn : 0 ≤ normSqF g := mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnormKR_nn : 0 ≤ normSqKR g := mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1 : (‖pair1 g‖ ^ (2 * R)) ^ θ ≤ (normSqF g ^ (2 * R - 1) * normSqKR g) ^ θ :=
      Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hsp hθ_pos.le
    have hlhs : (‖pair1 g‖ ^ (2 * R)) ^ θ = ‖pair1 g‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      have hexp : ((2 * R : ℕ) : ℝ) * θ = 1 := by
        dsimp only [θ]; push_cast; field_simp [h2R_pos.ne']
      rw [hexp, Real.rpow_one]
    have hfac1 : (normSqF g ^ (2 * R - 1)) ^ θ = (normSqF g) ^ (1 - θ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnormF_nn]
      have hexp : ((2 * R - 1 : ℕ) : ℝ) * θ = 1 - θ := by
        have h2R1 : 1 ≤ 2 * R := by omega
        rw [Nat.cast_sub h2R1]
        dsimp only [θ]; push_cast; field_simp [h2R_pos.ne']
      rw [hexp]
    have hfac2 : (normSqKR g) ^ θ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ * (T_R_α g) ^ θ := by
      rw [← Real.mul_rpow (by positivity) (hTR_nn g)]
      exact Real.rpow_le_rpow hnormKR_nn (hnormSqKR_le g) hθ_pos.le
    rw [hlhs, Real.mul_rpow (pow_nonneg hnormF_nn _) hnormKR_nn, hfac1] at h1
    calc ‖pair1 g‖ ≤ (normSqF g) ^ (1 - θ) * (normSqKR g) ^ θ := h1
      _ ≤ (normSqF g) ^ (1 - θ) * ((1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ * (T_R_α g) ^ θ) :=
          mul_le_mul_of_nonneg_left hfac2 (Real.rpow_nonneg hnormF_nn _)
      _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ * ((normSqF g) ^ (1 - θ) * (T_R_α g) ^ θ) := by ring
  have hsumF_bd : ∑ g ∈ Finset.range H, normSqF g ≤ S := hS
  have hhold := holder_sum_rpow (Finset.range H) normSqF T_R_α
    (fun g _ => mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun g _ => hTR_nn g) hR_ge1
  have hsum_normF_nn : 0 ≤ ∑ g ∈ Finset.range H, normSqF g :=
    Finset.sum_nonneg fun _ _ => mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hC1_nn : 0 ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ :=
    Real.rpow_nonneg (by positivity) _
  calc ‖pairA‖ ≤ ∑ g ∈ Finset.range H, ‖pair1 g‖ := norm_sum_le _ _
    _ ≤ ∑ g ∈ Finset.range H, (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
          ((normSqF g) ^ (1 - θ) * (T_R_α g) ^ θ) := Finset.sum_le_sum hper_α
    _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
          ∑ g ∈ Finset.range H, (normSqF g) ^ (1 - θ) * (T_R_α g) ^ θ := (Finset.mul_sum _ _ _).symm
    _ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
          ((∑ g ∈ Finset.range H, normSqF g) ^ (1 - θ) * (∑ g ∈ Finset.range H, T_R_α g) ^ θ) :=
        mul_le_mul_of_nonneg_left hhold hC1_nn
    _ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ * (S ^ (1 - θ) * ‖T_R‖ ^ θ) := by
        rw [hTR_sum_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hsum_normF_nn hsumF_bd h1mθ_nn)
            (Real.rpow_nonneg (norm_nonneg _) _)) hC1_nn
    _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ * S ^ (1 - θ) * ‖T_R‖ ^ θ := by ring

end KcSec10.P1017
