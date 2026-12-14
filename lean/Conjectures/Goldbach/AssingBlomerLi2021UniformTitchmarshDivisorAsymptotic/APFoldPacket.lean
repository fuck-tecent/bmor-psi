import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APFoldScale

/-! Cardinality and multiplicity in one Selberg packet. -/

noncomputable section
open Finset WeakChenS1.Geo Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped Classical

namespace TDAP.Fold


variable {R L X d j s H : ℕ} {S : Pairs} {T Y Λ C E : ℝ}

def packet (R L d j : ℕ) (S : Pairs) : Pairs := S.filter (Good R L d j)

def Short (S : Pairs) (X : ℕ) : Prop :=
  ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ X ∧ p.2 ≤ X

theorem short_packet (h : Short S X) (p : ℕ × ℕ) (hp : p ∈ packet R L d j S) :
    factor L d j * value L d j p = p.1*p.2 ∧ 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ 2*X ∧ p.2 ≤ 2*X := by
  obtain ⟨hm,hg⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂,hx,hy⟩ := h p hm
  exact ⟨value_spec hg,h₁,h₂,by omega,by omega⟩

theorem short_value (h : Short S X) (p : ℕ × ℕ) (hp : p ∈ packet R L d j S) :
    0 < value L d j p ∧ value L d j p * factor L d j ≤ X^2 := by
  obtain ⟨hm,hg⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂,hx,hy⟩ := h p hm
  have hv := value_spec hg
  have hv' : 0 < factor L d j * value L d j p := hv.symm ▸ Nat.mul_pos h₁ h₂
  rw [mul_comm,hv,sq]
  exact ⟨Nat.pos_of_mul_pos_left hv',Nat.mul_le_mul hx hy⟩

theorem short_card (h : Short S X) (hd : 0 < d) (hj : 0 < j) :
    (((packet R L d j S).image (value L d j)).card:ℝ) * factor L d j ≤ (X:ℝ)^2 := by
  have ht : (packet R L d j S).image (value L d j) ⊆ Icc 1 (X^2 / factor L d j) := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨h₁,h₂⟩ := short_value h p hp
    exact mem_Icc.mpr ⟨h₁,(Nat.le_div_iff_mul_le (factor_pos L hd hj)).mpr h₂⟩
  have hc := card_le_card ht
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact_mod_cast (Nat.le_div_iff_mul_le (factor_pos L hd hj)).mp hc

theorem short_ratio (h : Short S X) (hY : 0 < Y) (hl : (X:ℝ)^2/Y ≤ Λ)
    (p : ℕ × ℕ) (hp : p ∈ packet R L d j S) :
    (value L d j p:ℝ)/(Y / factor L d j) ≤ Λ := by
  rw [div_div_eq_mul_div]
  exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast (short_value h p hp).2) hY.le) hl

theorem growth_le {ε : ℝ} (hε : 0 < ε) (hT : 0 < T) (hL : 0 < L)
    (hj : 0 < j) (hjd : j ∣ cut L d) :
    ((1+T / decrease L d j)*sing L d j)^ε ≤ ((1+T)*L)^ε := by
  have h₀ : 1 ≤ (decrease L d j:ℝ) := by exact_mod_cast decrease_pos hL d hj
  have h₁ := div_le_self hT.le h₀
  have h₂ := Nat.le_of_dvd hL (sing_dvd hjd)
  gcongr

theorem per_packet (ε : ℝ) (he : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {H R s L X d j : ℕ} {T Y C E Λ Q : ℝ} {σ : ℤ}
      {S : Pairs} {B : ℕ × ℕ → ℝ → ℂ},
      2 ≤ R → 0 < s → 0 < H → 0 < L → 0 < d → 0 < j → ∀ A : ZMod H → Prop,
      0 < T → 0 < Y → 0 < C →
      Real.sqrt T * Real.sqrt Y = Real.sqrt R * C →
      Y ≤ 100 * ((R*s:ℕ):ℝ) → 0 ≤ E → 1 ≤ Λ → (L:ℝ)/T ≤ Λ →
      |σ| = 1 → (X:ℝ)^2/Y ≤ Λ → Short S X →
      (∀ p ∈ S, Test E Λ (B p)) → 0 ≤ Q →
      (∀ t : ℕ, t ≤ 4*X^2 → (t.divisors.card:ℝ) ≤ Q) →
      ‖∑ p ∈ packet R L d j S, block R (moduli s d j) σ
          (fun z => A (((d*j:ℕ):ZMod H)*z)) (C / ((d*j:ℕ):ℝ))
          (sing L d j) (value L d j p) (B p)‖ ≤
        C₀ * ((1+T)*L)^ε * (loss L s d * cost R s L H T (Q*E) Λ ((X:ℝ)^2)) := by
  obtain ⟨C₀,hC₀,ht⟩ := group_bound ε he
  refine ⟨C₀,hC₀,?_⟩
  intro H R s L X d j T Y C E Λ Q σ S B hR hs hH hL hd hj A hT hY hC heq hlo hE hΛ hl' hσ
    hXY hS hB hQ hτ
  have hr : 0 < R := by omega
  by_cases hjd : j ∣ cut L d
  · have hF := factor_pos L hd hj
    have hl := decrease_pos hL d hj
    have hcost := cost_le (Λ:=Λ) H hr hs hL hd hj hjd hT (mul_nonneg hQ hE)
      (Nat.cast_nonneg _) (short_card (R:=R) hS hd hj)
    refine le_trans (ht hR (moduli_pos hs d j) hH (sing_pos hL hj hjd) _
      (by positivity) (by positivity) (by positivity) (scaled_sq hT hY L d j heq)
      (scaled_small hr hs hd hj hlo) hE hΛ (scaled_l hjd hl') hσ
      (short_ratio hS hY hXY) (fun p hp => hB p (mem_filter.mp hp).1) hQ
      (folded_card (short_packet hS) hτ)) ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (growth_le he hT hL hj hjd) hC₀.le)
      hcost (by unfold cost; positivity) (by positivity)
  · have he₀ : packet R L d j S = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr (fun p hp => hjd ?_)
      exact (mem_filter.mp hp).2.2.2.2.2.1
    rw [he₀,sum_empty,norm_zero]
    unfold loss cost
    positivity

end TDAP.Fold
end
