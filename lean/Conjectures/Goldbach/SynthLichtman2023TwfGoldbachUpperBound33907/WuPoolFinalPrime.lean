import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPoolPrime

/-!
SPDX-License-Identifier: Apache-2.0
Uniform prime number theorem for the final factor and finite counting rules.
Adapted by Tazocin with Codex assistance from ChenPoolDouble in
WeakChenUnrestrictedComplementMass, Goldbach-Proofs (Apache-2.0).
-/
noncomputable section
namespace WuChen.Pool
open Filter Finset ChenP3
open scoped Topology

def scale (N : ℕ) := Real.log N / N

theorem scale_nonneg {N : ℕ} (hN : 1 < (N:ℝ)) : 0 ≤ scale N :=
  div_nonneg (Real.log_pos hN).le (by positivity)

theorem xp_mul (N : ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    xp N (x*y) = xp N x + xp N y := by
  unfold xp
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]

theorem xp_mono {N x y : ℕ} (hN : 1 < (N:ℝ)) (hx : 0 < x) (h : x < y) :
    xp N x < xp N y := by
  exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by exact_mod_cast h))
    (Real.log_pos hN)

theorem xp_self {N : ℕ} (hN : 1 < (N:ℝ)) : xp N N = 1 := div_self (Real.log_pos hN).ne'

def PNT (N : ℕ) (A : ℝ) : Prop :=
  ∀ P : ℕ, 0 < P → ∀ e : ℝ, b ≤ e → xp N P + e ≤ 1 →
    scale N * (Nat.primeCounting ⌊(N:ℝ)/P⌋₊ : ℝ) ≤ A / (P*e)

theorem pnt_eventually {A : ℝ} (hA : 1 < A) :
    ∀ᶠ N : ℕ in atTop, PNT N A := by
  have hden : ∀ᶠ y : ℝ in atTop, y / Real.log y ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
    exact (div_pos (zero_lt_one.trans hy) (Real.log_pos hy)).ne'
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one hden).mp Nat.isEquivalent_primeCounting
  obtain ⟨z,hz⟩ := eventually_atTop.1 (hlim.eventually_lt_const hA)
  have hw : Tendsto (fun N : ℕ => (N:ℝ)^b) atTop atTop :=
    (tendsto_rpow_atTop b_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [hw.eventually_ge_atTop z,eventually_ge_atTop (2:ℕ)] with N h hN
  intro P hP e he hp
  have hN₁ : 1 < (N:ℝ) := by exact_mod_cast hN
  have hN₀ := zero_lt_one.trans hN₁
  have hA₀ := zero_lt_one.trans hA
  have hlog := Real.log_pos hN₁
  have he₀ := b_pos.trans_le he
  let y := (N:ℝ)/P
  have hP₀ : 0 < (P:ℝ) := by exact_mod_cast hP
  have hy : 0 < y := div_pos hN₀ hP₀
  have hl : e*Real.log N ≤ Real.log y := by
    have hc : xp N P ≤ 1-e := by linarith
    unfold xp at hc
    rw [div_le_iff₀ hlog] at hc
    rw [show y = (N:ℝ)/P by rfl,Real.log_div hN₀.ne' hP₀.ne']
    linarith
  have hlo := mul_pos he₀ hlog
  have hlow : (N:ℝ)^b ≤ y := by
    rw [← Real.log_le_log_iff (by positivity) hy,Real.log_rpow hN₀]
    exact (mul_le_mul_of_nonneg_right he hlog.le).trans hl
  have hu : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ A*(y / Real.log y) :=
    ((div_lt_iff₀ (div_pos hy (hlo.trans_le hl))).mp (hz y (h.trans hlow))).le
  have hu' := hu.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hy.le hlo hl) hA₀.le)
  refine (mul_le_mul_of_nonneg_left hu' (scale_nonneg hN₁)).trans_eq ?_
  unfold scale y
  field_simp

theorem PNT.count {N : ℕ} {A : ℝ} (h : PNT N A) (hN : 1 < (N:ℝ))
    {α : Type} (s : Finset α) (f : α → ℕ)
    {P : ℕ} (hP : 0 < P) {e : ℝ} (he : b ≤ e) (hp : xp N P + e ≤ 1)
    (hf : ∀ t ∈ s, (f t).Prime ∧ P*f t < N) (hi : Set.InjOn f s) :
    scale N * (s.card:ℝ) ≤ A / (P*e) := by
  have hs : s.card ≤ Nat.primeCounting ⌊(N:ℝ)/P⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card_of_injOn f _ hi
    intro t ht
    obtain ⟨htp,htn⟩ := hf t ht
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_,htp⟩
    rw [le_div_iff₀ (by positivity : 0 < (P:ℝ)),mul_comm]
    exact_mod_cast htn.le
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (scale_nonneg hN)).trans
    (h P hP e he hp)

theorem fiber_bound {α : Type} {N : ℕ} {s : Finset α} {S : Finset ℕ}
    (f : α → ℕ) (hf : ∀ t ∈ s, f t ∈ S) {c : ℝ} {F : ℕ → ℝ}
    (h : ∀ p ∈ S, scale N * ((s.filter (fun t => f t = p)).card : ℝ) ≤ c * F p) :
    scale N * (s.card:ℝ) ≤ c * ∑ p ∈ S, F p := by
  have he := card_eq_sum_card_fiberwise (s := s) (t := S) (f := f) (fun t ht => hf t ht)
  rw [he,Nat.cast_sum,mul_sum,mul_sum]
  exact sum_le_sum h

theorem avg_fiber {α : Type} {N : ℕ} (hN : 1 < (N:ℝ)) {s : Finset α} {l u : ℝ}
    (f : α → ℕ) (hf : ∀ t ∈ s, f t ∈ primeBlock N l u) {c : ℝ} {F : ℝ → ℝ}
    (h : ∀ p : ℕ, p.Prime → l ≤ xp N p → xp N p < u →
      scale N * ((s.filter (fun t => f t = p)).card : ℝ) ≤ c * wp N p * F (xp N p)) :
    scale N * (s.card:ℝ) ≤ c * avg N l u F := by
  refine fiber_bound f hf (F := fun p => wp N p * F (xp N p)) ?_
  intro p hp
  obtain ⟨h₀,h₁,h₂⟩ := (mem_block hN).mp hp
  rw [← mul_assoc]
  exact h p h₀ h₁ h₂

theorem harmonic_fiber {α : Type} {N : ℕ} {s : Finset α} {l u : ℝ}
    (f : α → ℕ) (hf : ∀ t ∈ s, f t ∈ primeBlock N l u) {c : ℝ} {F : ℕ → ℝ}
    (h : ∀ p ∈ primeBlock N l u,
      scale N * ((s.filter (fun t => f t = p)).card : ℝ) ≤ c * (1/(p:ℝ)) * F p) :
    scale N * (s.card:ℝ) ≤ c * ∑ p ∈ primeBlock N l u, 1/(p:ℝ) * F p := by
  refine fiber_bound f hf (F := fun p => 1/(p:ℝ) * F p) ?_
  intro p hp
  rw [← mul_assoc]
  exact h p hp

theorem to_card {s : ℕ → ℕ} {f : ℕ → ℝ} {L C : ℝ}
    (hlim : Tendsto f atTop (𝓝 L)) (hc : L < C)
    (h : ∀ N : ℕ, 1 < (N:ℝ) → ∀ A : ℝ, 1 < A → PNT N A → scale N * s N ≤ A * f N) :
    ∀ᶠ N : ℕ in atTop, (s N : ℝ) ≤ C * ((N:ℝ)/Real.log N) := by
  have hu : Tendsto (fun A : ℝ => A*L) (𝓝[>] 1) (𝓝 (1*L)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const L)
  obtain ⟨A,hA,hn⟩ := ((show ∀ᶠ A : ℝ in 𝓝[>] 1, 1 < A from self_mem_nhdsWithin).and
    (hu.eventually_lt_const (by simpa using hc : 1*L < C))).exists
  filter_upwards [eventually_ge_atTop (2:ℕ),pnt_eventually hA,
    (hlim.const_mul A).eventually_lt_const hn] with N hN hp ht
  have hN₁ : 1 < (N:ℝ) := by exact_mod_cast hN
  have hN₀ := zero_lt_one.trans hN₁
  have hlog := Real.log_pos hN₁
  have hs := (h N hN₁ A hA hp).trans ht.le
  unfold scale at hs
  rw [div_mul_eq_mul_div,div_le_iff₀ hN₀,mul_comm (Real.log N)] at hs
  rwa [← mul_div_assoc,le_div_iff₀ hlog]

end WuChen.Pool
end
