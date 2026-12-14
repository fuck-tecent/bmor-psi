import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomEWeights
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomPositive
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSteps
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomWeil
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomProfile
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSwitch
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSelf

/-!
Apply the mixed-height and level-switch bounds to the at most three
bands of levels formed by products of two short variables.
-/
noncomputable section
open Finset
namespace Dwork.Tau.Mean.Geom

theorem has_pairing : Pairing := by
  exact ⟨fun r => dot_nonneg r, fun r => norm_dot_sq_le r⟩

theorem ApproxSelf.large_sieve (ha : ApproxSelf) : ProfileBound profile := by
  have hp := has_pairing
  have hl := level_step (ha.lower hp) (ha.cover_step hp) (ha.off_step hp)
  exact profile_bound (ha.nonneg hp) ha.thin (ha.weil lam_weil) (ha.height_step hp) hl

private lemma mem_level {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hl : R ≤ (r:ℝ))
    (hu : (r:ℝ) < 2*R) : r ∈ levels R := by
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr, Nat.le_floor hu.le⟩,hl,hu⟩

private lemma rows_subset (U : ℕ) :
    rows U ⊆ (levels ((U:ℝ)^2 / 4) ∪ levels ((U:ℝ)^2 / 2)) ∪ levels ((U:ℝ)^2) := by
  intro r hr
  obtain ⟨hi,hl⟩ := mem_filter.mp hr
  obtain ⟨hr₁,hu⟩ := mem_Icc.mp hi
  have h₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr₁
  have h₂ : (r:ℝ) ≤ (U:ℝ)^2 := by exact_mod_cast hu
  have h₃ : (U:ℝ)^2 ≤ 4*(r:ℝ) := by exact_mod_cast hl
  rcases lt_or_ge (r:ℝ) ((U:ℝ)^2/2) with h | h
  · exact mem_union_left _ (mem_union_left _ (mem_level hr₁ (by linarith) (by linarith)))
  rcases lt_or_ge (r:ℝ) ((U:ℝ)^2) with h' | h'
  · exact mem_union_left _ (mem_union_right _ (mem_level hr₁ h (by linarith)))
  · exact mem_union_right _ (mem_level hr₁ h' (by linarith))

private lemma union_cost (s t : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r) :
    ∑ r ∈ s ∪ t, w r ≤ (∑ r ∈ s, w r) + ∑ r ∈ t, w r := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hw i)

private lemma rows_cost (U : ℕ) (w : ℕ → ℝ) (hw : ∀ r, 0 ≤ w r)
    {B : ℝ} (h : ∀ R : ℝ, (U:ℝ)^2/4 ≤ R → R ≤ (U:ℝ)^2 →
      ∑ r ∈ levels R, w r ≤ B) :
    ∑ r ∈ rows U, w r ≤ 3*B := by
  have hsum := sum_le_sum_of_subset_of_nonneg (rows_subset U)
    (fun r _ _ => hw r)
  refine hsum.trans ((union_cost _ _ w hw).trans ?_)
  rw [show (3:ℝ) * B = B+B+B by ring]
  refine add_le_add ((union_cost _ _ w hw).trans (add_le_add ?_ ?_)) ?_
  all_goals exact h _ (by nlinarith [sq_nonneg (U:ℝ)]) (by nlinarith [sq_nonneg (U:ℝ)])

private lemma price_band {Q V U : ℕ} (hV : 1 ≤ V) (hQV : 256 * V ≤ Q) (hUV : U ≤ V)
    (hQU : Q ≤ U ^ 2 * V) :
    32 ≤ (Q:ℝ)/(4*V) ∧ (Q:ℝ)/(4*V) ≤ (U:ℝ)^2/4 ∧ (Q:ℝ)/(4*V) ≤ (Q:ℝ) ∧
      1 ≤ (Q:ℝ) ∧ (U:ℝ) ≤ (Q:ℝ) := by
  have hv : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hq : 256*(V:ℝ) ≤ Q := by exact_mod_cast hQV
  have hu : (Q:ℝ) ≤ (U:ℝ)^2*V := by exact_mod_cast hQU
  refine ⟨?_,?_,?_,by linarith,by exact_mod_cast (show U ≤ Q by omega)⟩
  · rw [le_div_iff₀ (by positivity : 0 < (4:ℝ)*V)]
    linarith
  · rw [div_le_iff₀ (by positivity : 0 < (4:ℝ)*V)]
    linarith
  · exact div_le_self (by positivity) (by linarith)

private lemma estimate_short_power {ε q m R u : ℝ} (hε : 0 < ε)
    (hq : 1 ≤ q) (hm : 32 ≤ m) (hmq : m ≤ q) (hr : m ≤ R)
    (hu : 0 ≤ u) (huq : u ≤ q) (hR : R ≤ u^2) :
    (m * R * q^2) ^ (ε/5) ≤ q ^ ε := by
  have hre : 0 ≤ R := by linarith
  have hbase : m * R * q^2 ≤ q^5 := by
    calc
      _ ≤ q * q^2 * q^2 := by
        gcongr
        exact hR.trans (by gcongr)
      _ = _ := by ring
  calc
    _ ≤ (q^5)^ (ε/5) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ q)]
      norm_num
      ring_nf

private lemma mass_band {M q u ε A V : ℝ}
    (ha : ApproxSelf) (hε : 0 < ε) (hq : 1 ≤ q) (hM : 32 ≤ M)
    (hMq : M ≤ q) (hu : 0 ≤ u) (huq : u ≤ q) (hMu : M ≤ u^2/4)
    (hV : 1 ≤ V) (hm : M=q/(4*V)) (hA : 0 < A)
    (hs : ∀ R : ℝ, M ≤ R →
      profile M R (q^2) ≤ A * (M*R*q^2)^(ε/5) * (R+Real.sqrt (q^2))) :
    ∀ R : ℝ, u^2/4 ≤ R → R ≤ u^2 →
      (∑ r ∈ levels R, (dot r (seed (q^2) (fc M) β₀)
        (seed (q^2) (fc M) β₀)).re) ≤
        8 * A * q^ε * (q*V) * max (u^2) q := by
  intro R hr hR
  have hmR := hMu.trans hr
  have hR₁ : 1 ≤ R := by linarith
  have hq₂ : 1 ≤ q^2 := one_le_pow₀ hq
  have hq₀ : 0 < q := by linarith
  have hp := estimate_short_power hε hq hM hMq hmR hu huq hR
  have hl : selfMass M R (q^2) β₀ ≤ profile M R (q^2) :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ R+M)).trans (ha.mass_le hM hR₁ hq₂ β₀_good)
  have ht := hl.trans (hs R hmR)
  rw [Real.sqrt_sq hq₀.le] at ht
  have hb : R+q ≤ 2*max (u^2) q := by
    linarith only [hR,le_max_left (u^2) q,le_max_right (u^2) q]
  calc
    _ = 4*(q*V) * selfMass M R (q^2) β₀ := by
      unfold selfMass
      rw [Finset.mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [mass_eq, ← mul_assoc, show 4*(q*V)*(M/q^2)=1 by rw [hm]; field_simp, one_mul]
    _ ≤ 4*(q*V)*(A * q^ε * (2*max (u^2) q)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ht.trans (by gcongr)
    _ = _ := by ring

theorem has_approx : ApproxSelf := by
  exact @self_error

theorem mass_rows (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ Q V U : ℕ,
      1 ≤ V → 256 * V ≤ Q → 1 ≤ U → U ≤ V → Q ≤ U ^ 2 * V →
      (∑ r ∈ rows U, (dot r (seed ((Q : ℝ) ^ 2) (fc ((Q : ℝ) / (4 * V))) β₀)
        (seed ((Q : ℝ) ^ 2) (fc ((Q : ℝ) / (4 * V))) β₀)).re) ≤
        K * (Q : ℝ) ^ ε * ((Q : ℝ) * V) * max ((U : ℝ) ^ 2) Q := by
  have ha : ApproxSelf := @has_approx
  obtain ⟨A,hA,hs⟩ := ha.large_sieve (ε/5) (by positivity)
  refine ⟨3*(8*A), by positivity, ?_⟩
  intro Q V U hV hQV _ hUV hQU
  obtain ⟨hm,hmu,hmq,hq,huq⟩ := price_band hV hQV hUV hQU
  have hv : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hq₂ : 1 ≤ (Q:ℝ)^2 := one_le_pow₀ hq
  have hct := chart_fc hm hq₂ β₀_good
  have hb := mass_band ha hε hq hm hmq (Nat.cast_nonneg U) huq hmu hv rfl hA
    (fun R hr => hs _ R _ hm hr hq₂)
  refine (rows_cost U _ (fun r => dot_nonneg r hct) hb).trans_eq ?_
  ring

end Dwork.Tau.Mean.Geom
