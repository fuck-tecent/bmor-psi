import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomCosts
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomExtra
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomThin
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomProfileDefs

/-! Terminal bounds for the self-pairing, using sparseness and ordinary Weil. -/

noncomputable section
open Finset
namespace Dwork.Tau.Mean.Geom

lemma add_sup_le {M R T B : ℝ}
    (h : ∀ β, GoodBeta β → R + M + selfMass M R T β ≤ B) :
    profile M R T ≤ B := by
  rw [profile, add_comm, ← le_sub_iff_add_le]
  refine csSup_le ⟨_, β₀, β₀_good, rfl⟩ ?_
  rintro _ ⟨β,hβ,rfl⟩
  rw [le_sub_iff_add_le, add_comm]
  exact h β hβ

lemma approx_sup {M R T : ℝ}
    (_h : BddAbove (selfMass M R T '' {β | GoodBeta β})) :
    ∃ β, GoodBeta β ∧ profile M R T ≤ R + M + selfMass M R T β + 1 := by
  obtain ⟨b,⟨β,hβ,rfl⟩,hb⟩ := exists_lt_of_lt_csSup
    (s := selfMass M R T '' {β | GoodBeta β}) ⟨_,β₀,β₀_good,rfl⟩
    (sub_lt_self _ (show (0:ℝ)<1 by norm_num))
  refine ⟨β,hβ,?_⟩
  unfold profile
  linarith

lemma mass_norm_le (M T : ℝ) (r : ℕ) (β : Beta) :
    mass M T r β ≤ ‖off M T r β β‖ + ‖crossLevel M T T T r β β - off M T r β β‖ := by
  have h := norm_add_le (off M T r β β) (crossLevel M T T T r β β - off M T r β β)
  rw [add_sub_cancel] at h
  exact (Complex.re_le_norm _).trans h

lemma ApproxSelf.ordinary_error (ha : ApproxSelf) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {M R T : ℝ}, 32 ≤ M → 1 ≤ R → 1 ≤ T →
      ∀ {β γ : Beta}, GoodBeta β → GoodBeta γ → ∀ s : Finset ℕ, s ⊆ Icc 1 ⌊3*R⌋₊ →
      (∑ r ∈ s, ‖crossLevel M T T T r β γ - off M T r β γ‖) ≤
        K * (M*R*T)^ε * (R + M) := by
  obtain ⟨K,hK,hb⟩ := ha.sum_error ε hε
  refine ⟨K,hK,?_⟩
  intro M R T hM hR hT β γ hβ hγ s hs
  have ht : 0 < T := by linarith
  have hte : T/T ≤ 1 := (div_self ht.ne').le
  simpa only [mul_one] using hb hM hR hT ht ht
    (Real.mul_self_sqrt ht.le).symm le_rfl hte hte hβ hγ s hs

theorem ApproxSelf.terminal (ha : ApproxSelf) (ε : ℝ) (hε : 0 < ε)
    (K : ℝ) (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧ ∀ {M R T B W : ℝ}, 32 ≤ M → 1 ≤ R → 1 ≤ T →
      0 ≤ B → R+M ≤ W → M*B ≤ 200000*W →
      (∀ c : ℤ, 1 ≤ |(c:ℝ)| → |(c:ℝ)| ≤ 200000*T →
        |lam M c| ≤ K * |(c:ℝ)|^(ε / 2) * B) →
      ∀ β, GoodBeta β →
      R + M + selfMass M R T β ≤ A * (M*R*T)^ε * W := by
  obtain ⟨C,hC,hc⟩ := off_cost ε hε
  obtain ⟨D,hD,hd⟩ := ha.ordinary_error ε hε
  refine ⟨1 + C * K * 200000 + D, by positivity, ?_⟩
  intro M R T B W hM hR hT hB hW hW' h β hβ
  have hs := (sum_le_sum fun r (_ : r ∈ levels R) => mass_norm_le M T r β)
  rw [sum_add_distrib] at hs
  have h1 := hc hM hR hT hB hK h hβ hβ
  have h2 := hd hM hR hT hβ hβ _ (level_range hR)
  have h3 := product_le_rpow hM hR hT hε
  have hw : 0 ≤ W := (show 0 ≤ R+M by positivity).trans hW
  calc
    _ ≤ 1 * W + (C*K*(M*R*T)^ε * (200000 * W) + D*(M*R*T)^ε*W) := by
      rw [one_mul]
      exact add_le_add hW (hs.trans (add_le_add (h1.trans
        (mul_le_mul_of_nonneg_left hW' (by positivity)))
        (h2.trans (mul_le_mul_of_nonneg_left hW (by positivity)))))
    _ ≤ (M*R*T)^ε * W + (C*K*(M*R*T)^ε * (200000 * W) + D*(M*R*T)^ε*W) :=
      by exact add_le_add_left (mul_le_mul_of_nonneg_right h3 hw) _
    _ = _ := by ring

theorem ApproxSelf.thin_raw (ha : ApproxSelf) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M R T : ℝ, 32 ≤ M → 1 ≤ R → 1 ≤ T →
      ∀ β, GoodBeta β →
      R + M + selfMass M R T β ≤ C * (M*R*T)^ε * (R+M+T/M) := by
  obtain ⟨K,hK,hk⟩ := lam_thin (ε/2) (by positivity)
  obtain ⟨A,hA,hb⟩ := ha.terminal ε hε K hK
  refine ⟨A,hA,?_⟩
  intro M R T hM hR hT
  have hm : 0 < M := by linarith
  apply hb (B := 1 + 200000*T / M^2) hM hR hT (by positivity)
    (le_add_of_nonneg_right (by positivity))
  · field_simp
    nlinarith
  · intro c h₁ h₂
    have h₀ : c ≠ 0 := by intro hc; norm_num [hc] at h₁
    refine (hk (by linarith : 16 ≤ M) h₀).trans ?_
    gcongr

theorem ApproxSelf.thin (ha : ApproxSelf) : ThinBound profile := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := ha.thin_raw ε hε
  exact ⟨C,hC,fun M R T hM hR hT => add_sup_le (h M R T hM hR hT)⟩

theorem ApproxSelf.bdd (ha : ApproxSelf) {M R T : ℝ} (hM : 32 ≤ M) (hR : 1 ≤ R)
    (hT : 1 ≤ T) : BddAbove (selfMass M R T '' {β | GoodBeta β}) := by
  obtain ⟨C,_,h⟩ := ha.thin_raw 1 zero_lt_one
  refine ⟨C * (M*R*T)^((1:ℝ)) * (R+M+T/M),?_⟩
  rintro _ ⟨β,hβ,rfl⟩
  exact (le_add_of_nonneg_left (by positivity : 0 ≤ R + M)).trans (h M R T hM hR hT β hβ)

theorem ApproxSelf.mass_le (ha : ApproxSelf) {M R T : ℝ} (hM : 32 ≤ M)
    (hR : 1 ≤ R) (hT : 1 ≤ T) {β : Beta} (hβ : GoodBeta β) :
    R+M+selfMass M R T β ≤ profile M R T := by
  exact add_le_add_right (le_csSup (ha.bdd hM hR hT) ⟨β,hβ,rfl⟩) _

theorem ApproxSelf.weil (ha : ApproxSelf)
    (hw : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ}, 16 ≤ M →
      ∀ {c : ℤ}, c ≠ 0 → |lam M c| ≤ C * |(c:ℝ)| ^ ε * Real.sqrt |(c:ℝ)|) :
    WeilBound profile := by
  intro ε hε
  obtain ⟨K,hK,hk⟩ := hw (ε/2) (by positivity)
  obtain ⟨A,hA,hb⟩ := ha.terminal ε hε K hK
  refine ⟨A,hA,?_⟩
  intro M R T hM hR hT
  have ht : 1 ≤ Real.sqrt T := (Real.one_le_sqrt).mpr hT
  apply add_sup_le
  apply hb (B := Real.sqrt (200000*T)) hM hR hT (by positivity)
  · exact add_le_add_right (le_mul_of_one_le_right (by positivity) ht) _
  · rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 200000)]
    have hl : Real.sqrt 200000 ≤ 200000 := by
      rw [Real.sqrt_le_iff]
      norm_num
    calc
      _ ≤ M * (200000 * Real.sqrt T) := by gcongr
      _ ≤ _ := by linarith only [hR]
  · intro c h₁ h₂
    have h₀ : c ≠ 0 := by intro hc; norm_num [hc] at h₁
    refine (hk (by linarith : 16 ≤ M) h₀).trans ?_
    gcongr

end Dwork.Tau.Mean.Geom
