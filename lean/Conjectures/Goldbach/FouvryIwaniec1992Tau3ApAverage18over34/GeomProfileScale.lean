import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomProfileDescent

/-! Choosing the finite grid and the preliminary loss before fixing the
parameters. The scale W absorbs the constants in the uniform inequalities. -/

namespace Dwork.Tau.Mean.Geom.Profile

def Controlled (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∀ m r t : ℝ,
    32 ≤ Real.exp m → 0 ≤ m → 0 ≤ r → 0 ≤ t →
      Laws (F m) m r t (B+η*(m+r+t))

variable {F : ℝ → ℝ → ℝ → ℝ}

private lemma bounded_laws (hc : Controlled F) {n : ℕ} {β : ℝ} (hβ : 0 < β) :
    ∃ W₀ : ℝ, 0 < W₀ ∧ ∀ W : ℝ, W₀ ≤ W → ∀ m r t : ℝ,
      32 ≤ Real.exp m → 0 ≤ m → m ≤ W → 0 ≤ r → r ≤ W → 0 ≤ t → t ≤ n*W →
        Laws (F m) m r t (β*W) := by
  let η := β / (2*((n:ℝ)+2))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨B,hB,hc'⟩ := hc η hη
  refine ⟨2*B/β, by positivity, ?_⟩
  intro W hw m r t he hm hmw hr hrw ht htw
  have hw' := (div_le_iff₀ hβ).mp hw
  have hh : η * (((n:ℝ)+2)*W) = β*W/2 := by
    unfold η
    field_simp
  apply (hc' m r t he hm hr ht).mono
  have hu : m+r+t ≤ ((n:ℝ)+2)*W := by linarith only [hmw, hrw, htw]
  linarith only [hh, hw', mul_le_mul_of_nonneg_left hu hη.le]

private lemma bounded_region (hc : Controlled F) {η : ℝ} (hη : 0 < η) :
    ∃ W₀ : ℝ, 0 < W₀ ∧ ∀ W : ℝ, W₀ ≤ W → ∀ m : ℝ,
      32 ≤ Real.exp m → 0 ≤ m → m ≤ W → Region (F m) m W (η*W) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (3/η)
  have hn₀ : (0:ℝ) < n := lt_trans (by positivity) hn
  have hn' : 1 ≤ n := by exact_mod_cast hn₀
  have hnη := ((div_lt_iff₀ hη).mp hn).le
  let k := 1+2*((n:ℝ)^2)^2
  have hk : 1 ≤ k := le_add_of_nonneg_right (by positivity)
  have hk₀ : 0 < k := one_pos.trans_le hk
  let β := η/(3*k)
  have hβ : 0 < β := by unfold β; positivity
  have hbη : β ≤ η := by
    apply (div_le_iff₀ (by positivity : 0 < 3*k)).mpr
    nlinarith only [hk, hη]
  obtain ⟨W₀,hw₀,hc'⟩ := bounded_laws (n:=n) hc hβ
  refine ⟨W₀,hw₀,?_⟩
  intro W hw m he hm hmw
  have hw' := hw₀.trans_le hw
  have hw'' : W ≤ n*W := le_mul_of_one_le_left hw'.le (by exact_mod_cast hn')
  have hD : k*(β*W) ≤ η*W/3 := by
    unfold β
    exact le_of_eq (by field_simp)
  constructor
  · intro r hr hrw t ht htw
    exact (hc' W hw m r t he hm hmw hr hrw ht (htw.trans hw'')).mono
      (mul_le_mul_of_nonneg_right hbη hw'.le)
  · intro r hr hrw t₀ t h₀ ht htw
    exact height_le hn' hnη hr h₀ ht htw (mul_pos hβ hw') hD
      (fun y => hc' W hw m r y he hm hmw (hm.trans hr) hrw)

theorem control_bound (hc : Controlled F) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ m r t : ℝ, 32 ≤ Real.exp m → 0 ≤ m → m ≤ r → 0 ≤ t →
      F m r t ≤ max r (t/2) + C + ε*(m+r+t) := by
  let δ := min (ε/5) 1
  have hd : 0 < δ := lt_min (by positivity) one_pos
  have hd' : δ ≤ 1 := min_le_right _ _
  have hdε : 5*δ ≤ ε := by linarith only [show δ ≤ ε/5 from min_le_left _ _]
  let η := δ^2/4
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ δ := by unfold η; nlinarith only [hd, hd']
  obtain ⟨W₀,hw₀,hR⟩ := bounded_region hc hη
  refine ⟨5*δ*W₀, ?_⟩
  intro m r t he hm hr ht
  let W := W₀+(m+r+t)
  have hr₀ := hm.trans hr
  have hs : 0 ≤ m+r+t := by positivity
  have hw : W₀ ≤ W := le_add_of_nonneg_right hs
  have hw' := hw₀.trans_le hw
  have hmw : m ≤ W := by unfold W; linarith
  have hrw : r ≤ W := by unfold W; linarith
  have htw : t ≤ W := by unfold W; linarith
  have hA : 4*(η*W) ≤ δ*(δ*W) := le_of_eq (by unfold η; ring)
  have hD := mul_le_mul_of_nonneg_right hη' hw'.le
  apply (region_bound (hR W hw m he hm hmw) hm hw' hd (mul_pos hη hw').le
    hA hD hr hrw ht htw).trans
  unfold W
  linarith only [mul_le_mul_of_nonneg_right hdε hs]

end Dwork.Tau.Mean.Geom.Profile
