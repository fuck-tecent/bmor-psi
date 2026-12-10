import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.RelCoord
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.FiberSpec

/-!
# The interaction count for the operator `A = G T G` of one fibre (Lemma 5.1)

If `A^R w u ≠ 0` and `A^R w u' ≠ 0`, the Hermitian property gives a chain of `2R` transitions
with non-vanishing kernel from `u` to `u'`.  A non-vanishing kernel forces
`|det(u, u')| < 5 d |N| Y < 10 D Y |N|`, and all positions lie in the box, so
`chain_endpoints_card_le` bounds the number of positions `u'.1` by `2^23 R D Y`.
-/

namespace KcShiftTII
namespace C2Red

open Finset KcThm26.MinRed

lemma exists_chain {σ : Type} [DecidableEq σ] (S : Finset σ) (K : σ → σ → ℂ) :
    ∀ (n : ℕ) (a b : σ), a ∈ S → b ∈ S → matPow S K n a b ≠ 0 →
      ∃ ch : ℕ → σ, ch 0 = a ∧ ch n = b ∧ (∀ i, i ≤ n → ch i ∈ S) ∧
        (∀ i, i < n → K (ch i) (ch (i + 1)) ≠ 0) := by
  intro n
  induction n with
  | zero =>
    intro a b ha _ h
    simp only [matPow] at h
    have hab : a = b := by by_contra hne; simp [hne] at h
    exact ⟨fun _ => a, rfl, hab, fun _ _ => ha, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro a b ha hb h
    simp only [matPow] at h
    obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hK : K a w ≠ 0 := left_ne_zero_of_mul hne
    have hP : matPow S K n w b ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨ch, h0, hn, hS, hstep⟩ := ih w b hw hb hP
    refine ⟨fun i => if i = 0 then a else ch (i - 1), by simp, ?_, ?_, ?_⟩
    · simp [hn]
    · intro i hi
      by_cases h0' : i = 0
      · simp [h0', ha]
      · simp only [h0', if_false]; exact hS _ (by omega)
    · intro i hi
      by_cases h0' : i = 0
      · subst h0'; simp [h0, hK]
      · simp only [h0', if_false, show i + 1 ≠ 0 by omega]
        have := hstep (i - 1) (by omega)
        rwa [show i - 1 + 1 = i + 1 - 1 by omega] at this

lemma mem_stateSet_pos {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ g : ℕ}
    {u : (ℕ × ℕ) × ℕ} (hu : u ∈ stateSet x N k lam J D Y M₁ M₂ g) :
    u.1 ∈ boxD D Y M₁ M₂ ∧ inFiber N g u.1 := by
  classical
  unfold stateSet at hu
  rw [Finset.mem_biUnion] at hu
  obtain ⟨v, hv, hu⟩ := hu
  rw [Finset.mem_image] at hu
  obtain ⟨c, _, rfl⟩ := hu
  exact Finset.mem_filter.mp hv

/-- A non-vanishing kernel bounds the determinant. -/
lemma KA_ne_zero_det {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J D Y g : ℕ} (hψ : IsCutoff ψ) (hD : 1 ≤ D) (hY : 1 ≤ Y) (hN : N ≠ 0)
    {u u' : (ℕ × ℕ) × ℕ} (hK : KA x N k lam η ψ A₀ h J D Y g u u' ≠ 0) :
    |(u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)| < 10 * ((D * Y : ℕ) : ℤ) * |N| := by
  classical
  unfold KA at hK
  split_ifs at hK with hg
  swap; · exact absurd rfl hK
  unfold KT at hK
  simp only at hK
  split_ifs at hK with hc
  swap; · exact absurd rfl hK
  obtain ⟨_, _, hDd, hd2, hdvd⟩ := hc
  set d := Nat.gcd u.2 u'.2
  set dt : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  have hHm : Hmin x N ψ A₀ Y (dt / (d : ℤ)) (u'.2 / d) (u.2 / d) ≠ 0 := right_ne_zero_of_mul hK
  unfold Hmin at hHm
  split_ifs at hHm with hNd
  swap; · exact absurd rfl hHm
  have hψ0 : ψ (((dt / (d : ℤ) : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ))) ≠ 0 := by
    intro h0; apply hHm; rw [h0]; simp
  have hlt : |(((dt / (d : ℤ) : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ)))| < 5 := by
    by_contra hge; push Not at hge; exact hψ0 (hψ.2.2.1 _ hge)
  have hNY : (0 : ℝ) < |(N : ℝ) * (Y : ℝ)| := by
    rw [abs_pos]; exact mul_ne_zero (by exact_mod_cast hN) (by positivity)
  rw [abs_div, div_lt_iff₀ hNY] at hlt
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
  have hq : dt = (d : ℤ) * (dt / (d : ℤ)) := (Int.mul_ediv_cancel' hdvd).symm
  have hlt' : |dt / (d : ℤ)| < 5 * |N| * (Y : ℤ) := by
    have : ((|dt / (d : ℤ)| : ℤ) : ℝ) < ((5 * |N| * (Y : ℤ) : ℤ) : ℝ) := by
      push_cast
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Y : ℝ))] at hlt
      linarith
    exact_mod_cast this
  rw [hq, abs_mul, abs_of_pos hdpos]
  have hd2' : (d : ℤ) < 2 * (D : ℤ) := by exact_mod_cast hd2
  have hY' : (0 : ℤ) < (Y : ℤ) := by exact_mod_cast hY
  have hN' : (0 : ℤ) < |N| := abs_pos.mpr hN
  push_cast
  calc (d : ℤ) * |dt / (d : ℤ)| ≤ (d : ℤ) * (5 * |N| * (Y : ℤ)) :=
        mul_le_mul_of_nonneg_left hlt'.le hdpos.le
    _ < 2 * (D : ℤ) * (5 * |N| * (Y : ℤ)) := by
        apply mul_lt_mul_of_pos_right hd2'; positivity
    _ = 10 * ((D : ℤ) * (Y : ℤ)) * |N| := by ring

/-- The interaction count for one fibre. -/
theorem interaction_card_le (h51 : Lem51Stmt) {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {η ψ : ℝ → ℝ} {A₀ : ℝ} {h : ℕ → ℂ} {J D Y M₁ M₂ g R : ℕ} (hψ : IsCutoff ψ)
    (hD : 1 ≤ D) (hY : 1 ≤ Y) (hM : 1 ≤ M₁) (hR : 1 ≤ R) (hN : N ≠ 0)
    (hherm : ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ∀ u' ∈ stateSet x N k lam J D Y M₁ M₂ g,
      KA x N k lam η ψ A₀ h J D Y g u' u = star (KA x N k lam η ψ A₀ h J D Y g u u'))
    (Sset : Finset ((ℕ × ℕ) × ℕ)) (hSS : Sset ⊆ stateSet x N k lam J D Y M₁ M₂ g)
    (hinj : ∀ u ∈ Sset, ∀ u' ∈ Sset, u.1 = u'.1 → u = u') :
    ∀ u ∈ Sset, ((Sset.filter (fun u' => ∃ w ∈ stateSet x N k lam J D Y M₁ M₂ g,
        matPow (stateSet x N k lam J D Y M₁ M₂ g) (KA x N k lam η ψ A₀ h J D Y g) R w u ≠ 0 ∧
        matPow (stateSet x N k lam J D Y M₁ M₂ g) (KA x N k lam η ψ A₀ h J D Y g) R w u' ≠ 0)).card
        : ℝ) ≤ 2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) := by
  classical
  intro u hu
  set S := stateSet x N k lam J D Y M₁ M₂ g
  set K := KA x N k lam η ψ A₀ h J D Y g
  set F := Sset.filter (fun u' => ∃ w ∈ S, matPow S K R w u ≠ 0 ∧ matPow S K R w u' ≠ 0)
  have huS : u ∈ S := hSS hu
  have hpos_u := mem_stateSet_pos huS
  have hT := chain_endpoints_card_le h51 N hN g (D * Y) R (D * Y * M₁)
    (Nat.mul_pos hD hY) hR (Nat.mul_pos (Nat.mul_pos hD hY) hM) u.1 hpos_u.2 (F.image Prod.fst)
    (by
      intro v' hv'
      obtain ⟨u', hu'F, rfl⟩ := Finset.mem_image.mp hv'
      obtain ⟨hu'S0, w, hwS, hw1, hw2⟩ := Finset.mem_filter.mp hu'F
      have hu'S : u' ∈ S := hSS hu'S0
      have hw1' : matPow S K R u w ≠ 0 := by
        rw [matPow_herm S K hherm R hwS huS]; exact (star_ne_zero).mpr hw1
      obtain ⟨c1, c10, c1R, c1S, c1K⟩ := exists_chain S K R u w huS hwS hw1'
      obtain ⟨c2, c20, c2R, c2S, c2K⟩ := exists_chain S K R w u' hwS hu'S hw2
      let ch : ℕ → (ℕ × ℕ) × ℕ := fun i => if i ≤ R then c1 i else c2 (i - R)
      have chS : ∀ i, i ≤ 2 * R → ch i ∈ S := by
        intro i hi
        by_cases hiR : i ≤ R
        · simp only [ch, hiR, if_true]; exact c1S i hiR
        · simp only [ch, hiR, if_false]; exact c2S _ (by omega)
      have chK : ∀ i, i < 2 * R → K (ch i) (ch (i + 1)) ≠ 0 := by
        intro i hi
        by_cases hiR : i < R
        · simp only [ch, show i ≤ R by omega, show i + 1 ≤ R by omega, if_true]; exact c1K i hiR
        · by_cases hiR' : i = R
          · subst hiR'
            simp only [ch, le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false,
              show i + 1 - i = 0 + 1 by omega]
            rw [c1R, ← c20]; exact c2K 0 (by omega)
          · simp only [ch, show ¬ i ≤ R by omega, show ¬ i + 1 ≤ R by omega, if_false,
              show i + 1 - R = (i - R) + 1 by omega]
            exact c2K _ (by omega)
      refine ⟨fun i => (ch i).1, ?_, ?_, ?_, ?_⟩
      · simp [ch, c10]
      · simp only [ch, show ¬ 2 * R ≤ R by omega, if_false, show 2 * R - R = R by omega, c2R]
      · intro i hi
        obtain ⟨hb, hf⟩ := mem_stateSet_pos (chS i hi)
        unfold boxD at hb
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hb
        refine ⟨hb.1.1, ?_, hf.1⟩
        have := hb.1.2; nlinarith
      · intro i hi
        exact KA_ne_zero_det hψ hD hY hN (chK i hi))
  have hcard : F.card = (F.image Prod.fst).card := by
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    exact hinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  rw [hcard]
  push_cast at hT ⊢
  exact hT

end C2Red
end KcShiftTII
