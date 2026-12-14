import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomMod
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomKernel
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomDotDef

/-!
Summing the errors in the geometric expansion.  The two harmonic losses
come from the level and the quotient of the signed modulus by this level.
-/
noncomputable section
open Finset
namespace Dwork.Tau.Mean.Geom

lemma level_range {R : ℝ} (hR : 1 ≤ R) : levels R ⊆ Icc 1 ⌊3 * R⌋₊ := by
  intro r hr
  obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp (mem_filter.mp hr).1
  exact mem_Icc.mpr ⟨hr₁, hr₂.trans (Nat.floor_mono (by linarith))⟩

lemma level_pos {R : ℝ} {r : ℕ} (hr : r ∈ levels R) : 0 < r :=
  (mem_Icc.mp (mem_filter.mp hr).1).1

lemma mod_bounds {T : ℝ} (hT : 1 ≤ T) {r : ℕ} {c : ℤ} (hc : c ∈ mods T r) :
    1 ≤ |(c:ℝ)| ∧ |(c:ℝ)| ≤ 200000 * T := by
  obtain ⟨hc', hc₀, _⟩ := mem_filter.mp hc
  have hh := abs_le.mpr (mem_Icc.mp hc')
  have hp : (1:ℤ) ≤ |c| := by have := abs_pos.mpr hc₀; omega
  exact ⟨by exact_mod_cast hp, (show |(c:ℝ)| ≤ (⌊200000*T⌋₊:ℝ) by exact_mod_cast hh).trans
    (Nat.floor_le (by positivity))⟩

private lemma mod_recip (T : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    (∑ c ∈ mods T r, 1 / |(c:ℝ)|) ≤
      (1 / (r:ℝ)) * (2 * ∑ j ∈ Icc 1 ⌊200000*T⌋₊, 1 / (j:ℝ)) := by
  let e : ℤ → ℕ × Bool := fun c => (c.natAbs / r, decide (0 < c))
  have hp {c : ℤ} (hc : c ∈ mods T r) : c.natAbs / r * r = c.natAbs :=
    Nat.div_mul_cancel (Int.ofNat_dvd_left.mp (mem_filter.mp hc).2.2)
  calc
    _ ≤ ∑ p ∈ (Icc 1 ⌊200000*T⌋₊) ×ˢ (univ : Finset Bool),
        (1 / (r:ℝ)) * (1 / (p.1:ℝ)) := by
      apply Finset.sum_le_sum_of_injOn e
      · intro a ha b hb hab
        have h₁ : a.natAbs = b.natAbs := by
          rw [← hp ha, ← hp hb]
          exact congrArg (fun p : ℕ × Bool => p.1 * r) hab
        have h₂ := congrArg Prod.snd hab
        simp [e] at h₂
        omega
      · intro p hp'
        obtain ⟨c,hc,rfl⟩ := mem_image.mp hp'
        obtain ⟨hi, hnz, _⟩ := mem_filter.mp hc
        have hle : c.natAbs ≤ ⌊200000*T⌋₊ := by
          have hh := mem_Icc.mp hi
          omega
        have hj : 0 < c.natAbs / r := by
          refine Nat.pos_of_ne_zero fun he => hnz ?_
          have hz := hp hc
          rw [he, zero_mul] at hz
          omega
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨hj,(Nat.div_le_self _ _).trans hle⟩,mem_univ _⟩
      · intro c hc
        have h : |(c:ℝ)| = (r:ℝ) * ((e c).1:ℝ) := by
          rw [mul_comm, ← Nat.cast_mul, show (e c).1 = c.natAbs / r from rfl, hp hc,
            Nat.cast_natAbs, Int.cast_abs]
        rw [h, div_mul_div_comm, one_mul]
      · intro p _ _
        positivity
    _ = _ := by
      simp only [sum_product, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul,
        Nat.cast_ofNat]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring

private lemma harmonic_cost {ε : ℝ} (hε : 0 < ε) {T : ℝ} (hT : 1 ≤ T) :
    (∑ j ∈ Icc 1 ⌊T⌋₊, 1 / (j:ℝ)) ≤ (1 + ε⁻¹) * T ^ ε := by
  have hh := harmonic_le_one_add_log ⌊T⌋₊
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  simp only [one_div]
  refine hh.trans ?_
  have hp := Real.log_le_rpow_div (Nat.cast_nonneg (α := ℝ) ⌊T⌋₊) hε
  have hs := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg ⌊T⌋₊)
      (Nat.floor_le (zero_le_one.trans hT)) hε.le) (inv_nonneg.mpr hε.le)
  rw [div_eq_mul_inv] at hp
  linarith only [Real.one_le_rpow hT hε.le, hp, hs]

theorem mod_cost (ε : ℝ) (hε : 0 < ε) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ {M R T : ℝ}, 32 ≤ M → 1 ≤ R → 1 ≤ T → ∀ s : Finset ℕ, s ⊆ Icc 1 ⌊3*R⌋₊ →
    (∑ r ∈ s, ∑ c ∈ mods T r, 1 / |(c:ℝ)|) ≤ A * (M*R*T)^ε := by
  let A : ℝ := 2 * (1 + ε⁻¹)^2 * 3^ε * 200000^ε
  refine ⟨max 1 A, le_max_left _ _, ?_⟩
  intro M R T hM hR hT s hs
  have hm : 1 ≤ M := by linarith
  calc
    _ ≤ ∑ r ∈ s, (1/(r:ℝ)) * (2 * ∑ j ∈ Icc 1 ⌊200000*T⌋₊, 1 / (j:ℝ)) :=
      sum_le_sum (fun _ hr => mod_recip _ (mem_Icc.mp (hs hr)).1)
    _ ≤ (∑ r ∈ Icc 1 ⌊3*R⌋₊, 1 / (r:ℝ)) *
        (2 * ∑ j ∈ Icc 1 ⌊200000*T⌋₊, 1 / (j:ℝ)) := by
      rw [← Finset.sum_mul]
      gcongr
    _ ≤ (1 + ε⁻¹) * (3 * R)^ε * (2 * ((1 + ε⁻¹) * (200000 * T)^ε)) := by
      gcongr <;> exact harmonic_cost hε (by linarith)
    _ = A * (R*T)^ε := by
      dsimp [A]
      rw [Real.mul_rpow (by positivity : 0 ≤ (3:ℝ)) (by positivity : 0 ≤ R),
        Real.mul_rpow (by positivity : 0 ≤ (200000:ℝ)) (by positivity : 0 ≤ T),
        Real.mul_rpow (by positivity : 0 ≤ R) (by positivity : 0 ≤ T)]
      ring
    _ ≤ _ := by
      have ha : 0 ≤ A := by unfold A; positivity
      have hx : R*T ≤ M*R*T := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hm
      exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow (by positivity) hx hε.le)
        (by positivity) (le_trans ha (le_max_right _ _))


lemma product_one {M R T : ℝ} (hM : 32 ≤ M) (hR : 1 ≤ R) (hT : 1 ≤ T) :
    1 ≤ M*R*T :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hR) hT

lemma product_le_rpow {M R T ε : ℝ} (hM : 32 ≤ M) (hR : 1 ≤ R) (hT : 1 ≤ T)
    (hε : 0 < ε) : 1 ≤ (M*R*T)^ε :=
  Real.one_le_rpow (product_one hM hR hT) hε.le

private lemma point_off {M T B K e : ℝ} {β γ : Beta}
    (hM : 32 ≤ M) (hT : 1 ≤ T) (hB : 0 ≤ B) (hK : 0 < K) (he : 0 < e)
    (hβ : GoodBeta β) (hγ : GoodBeta γ)
    (hb : ∀ c : ℤ, 1 ≤ |(c:ℝ)| → |(c:ℝ)| ≤ 200000*T →
        |lam M c| ≤ K * |(c:ℝ)|^e * B) (r : ℕ) :
    ‖off M T r β γ‖ ≤
      (200000 * K * M * B * (200000*T)^e) * ∑ c ∈ mods T r, 1 / |(c:ℝ)| := by
  unfold off
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro c hc
  obtain ⟨h₁,h₂⟩ := mod_bounds hT hc
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (div_nonneg (by linarith : 0 ≤ M) (abs_nonneg _))]
  calc
    _ ≤ M / |(c:ℝ)| * (K * (200000*T)^e * B) * 200000 := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left ((hb c h₁ h₂).trans ?_) (by positivity))
        (norm_J_le hβ hγ _) (norm_nonneg _) (by positivity)
      gcongr
    _ = _ := by ring

theorem off_cost (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ {M R T B K : ℝ}, 32 ≤ M → 1 ≤ R → 1 ≤ T → 0 ≤ B → 0 < K →
      (∀ c : ℤ, 1 ≤ |(c:ℝ)| → |(c:ℝ)| ≤ 200000*T →
        |lam M c| ≤ K * |(c:ℝ)|^(ε / 2) * B) →
      ∀ {β γ : Beta}, GoodBeta β → GoodBeta γ →
      (∑ r ∈ levels R, ‖off M T r β γ‖) ≤ A * K * (M*R*T)^ε * (M*B) := by
  have he : 0 < ε / 2 := by positivity
  obtain ⟨A,hA,hcost⟩ := mod_cost (ε/2) he
  refine ⟨200000 * 200000^(ε/2) * A, by positivity, ?_⟩
  intro M R T B K hM hR hT hB hK h β γ hβ hγ
  have hp : 0 < M*R*T := zero_lt_one.trans_le (product_one hM hR hT)
  have ht : T ≤ M*R*T :=
    le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (by linarith) hR)
  have h1 := hcost hM hR hT (levels R) (level_range hR)
  refine (sum_le_sum (fun r _ => point_off hM hT hB hK he hβ hγ h r)).trans ?_
  rw [← Finset.mul_sum, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 200000) (by positivity : 0 ≤ T)]
  calc
    _ ≤ 200000 * K * M * B * (200000^(ε/2) * (M*R*T)^(ε/2)) *
        (A * (M*R*T)^(ε/2)) := by gcongr
    _ = _ := by
      rw [show (M*R*T)^ε = (M*R*T)^(ε/2) * (M*R*T)^(ε/2) by
        rw [← Real.rpow_add hp, add_halves]]
      ring

def crossLevel (M T₁ T₂ T : ℝ) (r : ℕ) (β₁ β₂ : Beta) : ℂ :=
  ((M/T:ℝ):ℂ) * dot r (seed T₁ (fc M) β₁) (seed T₂ (fc M) β₂)

def mass (M T : ℝ) (r : ℕ) (β : Beta) : ℝ := (crossLevel M T T T r β β).re

def selfMass (M R T : ℝ) (β : Beta) : ℝ :=
  ∑ r ∈ levels R, mass M T r β

def profile (M R T : ℝ) : ℝ :=
  R + M + sSup (selfMass M R T '' {β | GoodBeta β})

/-- Orbital expansion at two heights with the same geometric mean. -/
def ApproxSelf : Prop :=
  ∀ {r : ℕ}, 0 < r → ∀ {M T₁ T₂ T z : ℝ},
    32 ≤ M → 0 < T₁ → 0 < T₂ → T = Real.sqrt T₁ * Real.sqrt T₂ →
    1 ≤ z → T/T₁ ≤ z → T/T₂ ≤ z → ∀ {β₁ β₂ : Beta},
    GoodBeta β₁ → GoodBeta β₂ →
    ‖crossLevel M T₁ T₂ T r β₁ β₂ - off M T r β₁ β₂‖ ≤
      10^20 * (1 + ∑ c ∈ mods T r, M*z/|(c:ℝ)|)

theorem ApproxSelf.sum_error (ha : ApproxSelf) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {M R T₁ T₂ T z : ℝ}, 32 ≤ M → 1 ≤ R →
      1 ≤ T → 0 < T₁ → 0 < T₂ → T = Real.sqrt T₁ * Real.sqrt T₂ →
      1 ≤ z → T/T₁ ≤ z → T/T₂ ≤ z → ∀ {β₁ β₂ : Beta},
      GoodBeta β₁ → GoodBeta β₂ → ∀ s : Finset ℕ, s ⊆ Icc 1 ⌊3*R⌋₊ →
      (∑ r ∈ s, ‖crossLevel M T₁ T₂ T r β₁ β₂ - off M T r β₁ β₂‖) ≤
        K * (M*R*T)^ε * (R + M*z) := by
  obtain ⟨A,hA,hcost⟩ := mod_cost ε hε
  refine ⟨10^20*(3+A), by positivity, ?_⟩
  intro M R T₁ T₂ T z hM hR hT h₁ h₂ he hz hz₁ hz₂ β₁ β₂ hb₁ hb₂ s hs
  have ho := product_le_rpow hM hR hT hε
  have hsc : (s.card:ℝ) ≤ 3*R := by
    have h := card_le_card hs
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  refine (sum_le_sum fun r hr => ha (mem_Icc.mp (hs hr)).1 hM h₁ h₂ he hz hz₁ hz₂ hb₁ hb₂).trans ?_
  simp_rw [show ∀ c : ℤ, M*z/|(c:ℝ)| = M*z*(1 / |(c:ℝ)|) from fun c => by ring]
  rw [← Finset.mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ 10^20 * (3*R * (M*R*T)^ε + M*z*(A * (M*R*T)^ε)) := by
      gcongr
      · exact hsc.trans (le_mul_of_one_le_right (by positivity) ho)
      · exact hcost hM hR hT s hs
    _ ≤ _ := by
      have h1 : 0 ≤ A * (M*R*T)^ε * R := by positivity
      have h2 : 0 ≤ M*z*(M*R*T)^ε := by positivity
      linarith only [h1,h2]

end Dwork.Tau.Mean.Geom
