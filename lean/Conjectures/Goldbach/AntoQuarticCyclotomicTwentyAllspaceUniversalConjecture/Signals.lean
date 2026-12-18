import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.FiberScale
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Bound
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Moments

/- Adapted from @zhengjieji, Seven, 13 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 20, degree eight and four positions. -/
open Seven

-- TableSignal
section
open scoped Classical BigOperators
open CMGold NumberField Finset

namespace Twenty
noncomputable section
variable {α : Type} {n : ℕ}

def waveSum (s : Finset (ℤ × ℤ)) (m : ℕ) (z : O)
    (u : ℤ × ℤ → ℂ) (ξ : AddChar (GridGroup n) ℂ) : ℂ :=
  ∑ j ∈ s, u j * ξ (unitQ (gridMap n) m z j)

def tableSignal (s : Finset (ℤ × ℤ)) (m : ℕ) (z : O)
    (S : Finset α) (u : α → ℤ × ℤ → ℂ) (τ : ℝ) (ξ : AddChar (GridGroup n) ℂ) : ℝ :=
  upperValue S (fun d => ‖waveSum s m z (u d) ξ‖ / τ)

variable {s : Finset (ℤ × ℤ)} {m : ℕ} {z : O} {S : Finset α}
    {u : α → ℤ × ℤ → ℂ} {τ : ℝ}

lemma signal_some (ht : 0 < τ) {ξ : AddChar (GridGroup n) ℂ} {b : ℝ} (hb : 0 < b)
    (he : b ≤ tableSignal s m z S u τ ξ) :
    ∃ d ∈ S, b * τ ≤ ‖waveSum s m z (u d) ξ‖ := by
  unfold tableSignal at he
  obtain ⟨d,hd,hd'⟩ := upper_some (hb.trans_le he)
  exact ⟨d,hd,(le_div_iff₀ ht).mp (he.trans_eq hd')⟩

lemma signal_event [Fintype (GridGroup n)] {T : ℕ} {a : ℝ} (ha : 0 < a)
    {ξ : AddChar (GridGroup n) ℂ}
    (h : ξ ∈ ConeSelection.tableEvent n z m T S u (2*a)) :
    2 ≤ tableSignal (unitSquare m T) m z S u (a * (unitSquare m T).card) ξ := by
  obtain ⟨d,hd,hc⟩ := (mem_filter.mp h).2
  have ht : 0 < a * (unitSquare m T).card := by rw [unitSquare_card]; positivity
  unfold tableSignal
  apply le_trans _ (upper_ge _ hd)
  rw [le_div_iff₀ ht,← mul_assoc]
  exact hc

lemma signal_support {ξ : AddChar (GridGroup n) ℂ} (ht : 0 < τ)
    (h : 1 ≤ tableSignal s m z S u τ ξ) :
    ¬ ∀ d ∈ S, ‖waveSum s m z (u d) ξ‖ < τ := by
  intro hh
  obtain ⟨d,hd,he⟩ := signal_some ht zero_lt_one h
  rw [one_mul] at he
  exact he.not_gt (hh _ hd)

lemma signal_chance [Fintype (GridGroup n)] (ht : 0 < τ) {b : ℝ}
    (h : ∀ d ∈ S, chance (fun ξ : AddChar (GridGroup n) ℂ =>
      τ/4 ≤ ‖waveSum s m z (u d) ξ‖) ≤ b) :
    chance (fun ξ : AddChar (GridGroup n) ℂ => 1/4 ≤ tableSignal s m z S u τ ξ) ≤ S.card * b := by
  refine chance_cover _ S (fun d ξ => τ/4 ≤ ‖waveSum s m z (u d) ξ‖) ?_ h
  intro ξ hx
  obtain ⟨d,hd,he⟩ := signal_some ht (by norm_num : (0:ℝ)<1/4) hx
  exact ⟨d,hd,(by linarith : τ/4 ≤ 1/4*τ).trans he⟩

variable [NeZero n] [Fintype (GridGroup n)]

lemma wave_step (u : ℤ × ℤ → ℂ) (i : Idx K) (ξ : AddChar (GridGroup n) ℂ) :
    ‖waveSum s m z u ξ - waveSum s m z u (ξ+gridStep n i)‖ ≤
      (∑ j ∈ s, ‖u j‖ * (2*Real.pi*ht (unitFrequency m z j))) / n := by
  rw [waveSum,waveSum,← sum_sub_distrib,sum_div]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [AddChar.add_apply,← mul_sub,← mul_one_sub,norm_mul,norm_mul,AddChar.norm_apply,one_mul,
    norm_sub_rev,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (grid_step_small i _) (norm_nonneg _)

lemma signal_step (ht : 0 < τ) {L : ℝ} (hl : 0 ≤ L)
    (hs : ∀ d ∈ S, (∑ j ∈ s, ‖u d j‖ * (2*Real.pi*CMGold.ht (unitFrequency m z j))) ≤ L*τ)
    (i : Idx K) (ξ : AddChar (GridGroup n) ℂ) :
    |tableSignal s m z S u τ ξ - tableSignal s m z S u τ (ξ+gridStep n i)| ≤ L/n := by
  refine upper_lip (div_nonneg hl (Nat.cast_nonneg _)) fun d hd => ?_
  rw [← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  apply (abs_norm_sub_norm_le _ _).trans
  apply (wave_step (u d) i ξ).trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hs d hd) (Nat.cast_nonneg _)


omit [NeZero n] in
set_option maxRecDepth 4096 in
theorem signal_tail {a : ℚ} (ha : |logBeta / logAlpha - (a : ℝ)| < 1 / (a.den : ℝ)^2)
    {t C A : ℝ} (h : MomentScale t C A) (ht : scaleLength a.den = t^100)
    (hm : 0 < m) (hz : z ≠ 0) (hC : 1 ≤ C)
    (hx : ∀ i ∈ s, cubicHeight (unitScale m i) ≤ Real.exp (C*t^100))
    (hq : Set.InjOn (gridMap n) (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : (k:ℝ) ≤ t^20)
    (hp : Set.InjOn (gridMap n) (shortWindow s (unitFrequency m z) (2*k+2)))
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hτ : 0 < τ) {V : ℝ} (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hsize : 1536 * k * ((t^100)^2 + V) ≤ (τ/4)^2) :
    chance (fun ξ : AddChar (GridGroup n) ℂ => 1/4 ≤ tableSignal s m z S u τ ξ) ≤
      S.card * (1/4:ℝ)^k := by
  refine signal_chance hτ fun d hd => ?_
  exact unit_small_tail (gridMap n) ha h ht hm hz s hC hx hq hk hkt hp (u d) hA (hu d hd)
    (by positivity) (le_trans (by gcongr; exact hV d hd) hsize)


variable {P : Type*} [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    (π : ∀ p, GridGroup n →+ F p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
omit [NeZero n] in
theorem signal_sector (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm) (hπ : ∀ p y, π p (gridMap n y) = 0 → y ∈ J p)
    {a : ℚ} (ha : |logBeta / logAlpha - (a : ℝ)| < 1 / (a.den : ℝ)^2)
    {t C A ℓ δ r c v W R V : ℝ} (ht : MomentScale t C A)
    (hL : scaleLength a.den = t^100)
    (hm : 0 < m) (hz : z ≠ 0)
    {T U : Finset (ℤ × ℤ)} (hs : s ⊆ T)
    (hU : ∀ b ∈ U, ∀ i ∈ s, i + b ∈ T)
    (hC : 1 ≤ C) (hx : ∀ j ∈ T, cubicHeight (unitScale m j) ≤ Real.exp (C*t^100))
    (hW : 0 ≤ W) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (unitFrequency m z i)‖ ≤ W)
    {k M j l H N : ℕ} (hj : 100*k ≤ M) (hmt : ((2*M:ℕ):ℝ) ≤ t^20)
    (hq : Set.InjOn (gridMap n) (sparseDifferences T (unitFrequency m z)))
    (hp : Set.InjOn (gridMap n) (shortWindow T (unitFrequency m z) (2*(2*M)+2)))
    (g : ∀ h ≤ H, SectorScale (t^100) ℓ (sieveB F) δ (Real.sqrt U.card) c v τ k s.card h j M l)
    (hN : (4 * (M:ℝ) * W)^8 ≤ 2^N) (hB : 0 < sieveB F)
    (hR : 0 ≤ R) (hw : ∀ p, sieveW F p ≤ R)
    (hd : (N * R + R * sieveB F) / sieveB F ≤ δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd' : δ ≤ 1/2)
    (hrh : 2 * H * r ≤ 1) (hn : H < l)
    (hk : 3 * ((s.card:ℝ)^(2*(100*k)) + (s.card:ℝ)^(2*M) + 1) * r^j ≤ δ)
    (hc : 8 * (48 * ((2*(100*k):ℕ):ℝ) * ((t^100)^2 + T.card)) ≤ c)
    (hv : 8 * (48 * ((2*M:ℕ):ℝ) * ((t^100)^2 + V)) ≤ v)
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hS : S.card ≤ ℓ) (ha' : A^200 ≤ ℓ) (β : AddChar (GridGroup n) ℂ) :
    SectorEstimate F π (fun x => 1 ≤ tableSignal s m z S u τ x) β H k (ℓ^(10*k))⁻¹ := by
  intro h hh f hf b h1 h2
  have hh' : 2 * h * r ≤ 1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num : (0:ℝ) ≤ 2)) hr.le).trans hrh
  rw [inv_pow, ← pow_mul, show 10*k*2 = 20*k by omega]
  refine mask_unit_sector F π (gridMap n) β J hcop hsize hπ ha ht hL hm hz hs hU hC hx
    hW hb hj hmt hq hp (g h hh) hN hB hR hw hd hr hδ hd' hh' (hh.trans_lt hn)
    hk hc hv S u hA hu hV hS ha' ?_ h1 h2
  intro w hzero
  by_contra he
  exact signal_support (g h hh).positive (hf w he) hzero

end
end Twenty
end

-- ChargeTable
section
open scoped Classical BigOperators
namespace Twenty
noncomputable section

section
variable {γ α Γ β : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] [Fintype β]

set_option maxHeartbeats 800000 in
theorem mask_table_wide
    {a : β → ℂ} (ha : ∑ v, ‖a v‖ ^ 2 = 1)
    {χ : β → AddChar Γ ℂ} {κ : AddChar Γ ℂ}
    {s : Finset α} {x : α → Γ} {K m k n h : ℕ}
    {L ℓ B δ r ρ c v τ τ₀ A : ℝ} {D : Finset Γ}
    (g : SectorScale L ℓ B δ ρ c v τ₀ K s.card h k m n)
    (hc : MaskCoordinates (maskCoord a χ) (maskModulation (Fin h) χ κ) D δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd : δ ≤ 1/2)
    (hrh : 2 * h * r ≤ 1) (hn : h < n) (hk : 3 * D.card * r^k ≤ δ)
    (hlo : insert 0 (maskOff s x (100*K)) ⊆ D)
    (hhi : (maskWords s m).image (maskDiff x) ⊆ D)
    (hC : maskCount s x (100*K) 0 ≤ c^(100*K))
    (hoff : ∀ d ≠ 0, ρ * maskCount s x (100*K) d ≤ c^(100*K))
    (T : Finset γ) (u : γ → α → ℂ) (hA : 1 ≤ A) (hu : ∀ d ∈ T, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hT : T.card * A^(2*(100*K)) ≤ L^(100*K)) (hj : 100*K ≤ m)
    (hτ : Real.sqrt L * τ₀ ≤ τ)
    (hM : ∀ d ∈ T, (𝔼 ψ : AddChar Γ ℂ, ‖∑ i ∈ s, u d i * ψ (x i)‖ ^ (2*(2*m))) ≤ (v^m)^2)
    {f : Sector β h}
    (hf : ∀ w, (∀ d ∈ T, ‖∑ i ∈ s, u d i * maskFrequency χ κ w (x i)‖ < τ) → f w = 0)
    {b : ℕ} (hb : 0 < b) (hbK : b ≤ K) :
    B^b * sectorEnergy a b f ≤ (ℓ^(20*K))⁻¹ * ‖f‖^2 := by
  have hL : 1 ≤ L := by linarith [g.large]
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have ht := g.positive
  have ht' : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have he := mask_table_occupancy ha hc hr hδ hd hrh hn hk hlo hhi g.gain hC hoff
    (pow_nonneg g.high_base _) T u hA hu hM ht' hf hb
  have hℓ := zero_lt_one.trans_le g.one
  have hl := g.one
  have hw : (ℓ^(30*K))⁻¹ ≤ (ℓ^(20*K))⁻¹ :=
    by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < ℓ^(20*K))
        (pow_le_pow_right₀ hl (by omega : 20*K ≤ 30*K))
  refine le_trans (g.save hbK (sq_nonneg _) (he.trans ?_))
    (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
  rw [← mul_assoc,add_mul,mul_assoc,mul_assoc ((h:ℝ)^b)]
  have hs {d : ℕ} (hd : 100*K ≤ d) {x : ℝ} (hx : 0 ≤ x) :
      x / τ^(2*d) * (T.card * A^(2*(100*K))) ≤ x / τ₀^(2*d) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hx
    refine le_trans (mul_le_mul_of_nonneg_right
      (hT.trans (pow_le_pow_right₀ hL hd)) (by positivity)) ?_
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hτ (2*d))
    rw [mul_pow, pow_mul (Real.sqrt L), Real.sq_sqrt hL'.le]
  have hδ₀ := g.angle
  have hρ := g.gain
  have hc₀ := zero_le_one.trans g.low_base
  have hv₀ := g.high_base
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hs le_rfl (by unfold maskLowBudget; positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left (hs hj (by positivity)) (by positivity))
end


section
variable {γ P Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem mask_unit_wide [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    (π : ∀ p, Γ →+ F p) (q : O →+ Γ) (κ : AddChar Γ ℂ)
    (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, π p (q y) = 0 → y ∈ J p)
    {α : ℚ} (hα : |logBeta / logAlpha - (α : ℝ)| < 1 / (α.den : ℝ)^2)
    {t C A ℓ δ r c v τ τ₀ W R V : ℝ} (ht : MomentScale t C A)
    (hL : scaleLength α.den = t^100)
    {M : ℕ} (hM : 0 < M) {z : O} (hz : z ≠ 0)
    {s T U : Finset (ℤ × ℤ)} (hs : s ⊆ T)
    (hU : ∀ a ∈ U, ∀ i ∈ s, i + a ∈ T)
    (hC : 1 ≤ C) (hx : ∀ u ∈ T, cubicHeight (unitScale M u) ≤ Real.exp (C*t^100))
    (hW : 0 ≤ W) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (unitFrequency M z i)‖ ≤ W)
    {H m k n h N : ℕ} (hj : 100*H ≤ m) (hmt : ((2*m:ℕ):ℝ) ≤ t^20)
    (hq : Set.InjOn q (sparseDifferences T (unitFrequency M z)))
    (hp : Set.InjOn q (shortWindow T (unitFrequency M z) (2*(2*m)+2)))
    (g : SectorScale (t^100) ℓ (sieveB F) δ (Real.sqrt U.card) c v τ₀ H s.card h k m n)
    (hN : (4 * (m:ℝ) * W)^8 ≤ 2^N) (hB : 0 < sieveB F)
    (hR : 0 ≤ R) (hw : ∀ p, sieveW F p ≤ R)
    (hd : (N * R + R * sieveB F) / sieveB F ≤ δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd' : δ ≤ 1/2)
    (hrh : 2 * h * r ≤ 1) (hn : h < n)
    (hk : 3 * ((s.card:ℝ)^(2*(100*H)) + (s.card:ℝ)^(2*m) + 1) * r^k ≤ δ)
    (hc : 8 * (48 * ((2*(100*H):ℕ):ℝ) * ((t^100)^2 + T.card)) ≤ c)
    (hv : 8 * (48 * ((2*m:ℕ):ℝ) * ((t^100)^2 + V)) ≤ v)
    (S : Finset γ) (u : γ → (ℤ × ℤ) → ℂ)
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hS : S.card * A^(2*(100*H)) ≤ (t^100)^(100*H))
    (hτ : Real.sqrt (t^100) * τ₀ ≤ τ)
    {f : Sector (SieveLabel F) h}
    (hf : ∀ w, (∀ d ∈ S, ‖∑ i ∈ s, u d i *
      maskFrequency (sieveLift F π) κ w (unitQ q M z i)‖ < τ) → f w = 0)
    {b : ℕ} (hb' : 0 < b) (hbH : b ≤ H) :
    sieveB F ^ b * sectorEnergy (sieveAmplitude F) b f ≤ (ℓ^(20*H))⁻¹ * ‖f‖^2 := by
  have hH := g.order
  have hm : 0 < m := by omega
  have hsieve := sieve_arith_coordinates F (Fin h) π q J hcop hsize hπ hW hb
    (j := 100*H) (m := m) (N := N) (by rwa [max_eq_right hj]) hB hR hw hd κ
  have hshort := hp.mono (short_window_mono (Finset.Subset.refl T)
    (show 2*(2*(100*H))+2 ≤ 2*(2*m)+2 by omega))
  obtain ⟨hzero,hoff⟩ := mask_unit_coefficients q hα ht hL hM hz hs hU hC hx hq
    (show 0 < 100*H by omega) ((Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hj)).trans hmt)
    hshort hA
  have hc' := pow_le_pow_left₀ (by positivity) hc (100*H)
  have hcard : ((maskDifferences s (q ∘ unitFrequency M z) (100*H) m).card:ℝ) ≤
      (s.card:ℝ)^(2*(100*H)) + (s.card:ℝ)^(2*m) + 1 := by
    exact_mod_cast maskDifferences_card s (q ∘ unitFrequency M z) (100*H) m
  refine mask_table_wide (sieve_amplitude_norm F hB) g hsieve hr hδ hd' hrh hn
    (le_trans (by gcongr) hk) (maskDifferences_low _ _ _ _) (maskDifferences_high _ _ _ _)
    (hzero.trans hc') (fun d hd => (hoff d hd).trans hc') S u hA hu
    hS hj hτ ?_ hf hb' hbH
  intro d hds
  have high := unit_complex_moment q hα ht hL hM hz s hC (fun i hi => hx i (hs hi))
    (hq.mono (sparseDifferences_mono hs _)) (show 0 < 2*m by omega) hmt
    (hp.mono (short_window_mono hs le_rfl)) (u d) hA (hu d hds)
  refine high.trans ?_
  rw [← pow_mul v, mul_comm m 2]
  exact pow_le_pow_left₀ (by positivity) (le_trans (by gcongr; exact hV d hds) hv) _
end

variable {α : Type} {n : ℕ} [NeZero n] [Fintype (GridGroup n)]
    {s : Finset (ℤ × ℤ)} {m : ℕ} {z : O} {S : Finset α}
    {u : α → ℤ × ℤ → ℂ} {τ : ℝ}

variable {P : Type*} [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    (π : ∀ p, GridGroup n →+ F p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
omit [NeZero n] in
theorem signal_wide (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm) (hπ : ∀ p y, π p (gridMap n y) = 0 → y ∈ J p)
    {a : ℚ} (ha : |logBeta / logAlpha - (a : ℝ)| < 1 / (a.den : ℝ)^2)
    {t C A ℓ δ r c v τ₀ W R V : ℝ} (ht : MomentScale t C A)
    (hL : scaleLength a.den = t^100)
    (hm : 0 < m) (hz : z ≠ 0)
    {T U : Finset (ℤ × ℤ)} (hs : s ⊆ T)
    (hU : ∀ b ∈ U, ∀ i ∈ s, i + b ∈ T)
    (hC : 1 ≤ C) (hx : ∀ j ∈ T, cubicHeight (unitScale m j) ≤ Real.exp (C*t^100))
    (hW : 0 ≤ W) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (unitFrequency m z i)‖ ≤ W)
    {k M j l H N : ℕ} (hj : 100*k ≤ M) (hmt : ((2*M:ℕ):ℝ) ≤ t^20)
    (hq : Set.InjOn (gridMap n) (sparseDifferences T (unitFrequency m z)))
    (hp : Set.InjOn (gridMap n) (shortWindow T (unitFrequency m z) (2*(2*M)+2)))
    (g : ∀ h ≤ H, SectorScale (t^100) ℓ (sieveB F) δ (Real.sqrt U.card) c v τ₀ k s.card h j M l)
    (hN : (4 * (M:ℝ) * W)^8 ≤ 2^N) (hB : 0 < sieveB F)
    (hR : 0 ≤ R) (hw : ∀ p, sieveW F p ≤ R)
    (hd : (N * R + R * sieveB F) / sieveB F ≤ δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd' : δ ≤ 1/2)
    (hrh : 2 * H * r ≤ 1) (hn : H < l)
    (hk : 3 * ((s.card:ℝ)^(2*(100*k)) + (s.card:ℝ)^(2*M) + 1) * r^j ≤ δ)
    (hc : 8 * (48 * ((2*(100*k):ℕ):ℝ) * ((t^100)^2 + T.card)) ≤ c)
    (hv : 8 * (48 * ((2*M:ℕ):ℝ) * ((t^100)^2 + V)) ≤ v)
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hS : S.card * A^(2*(100*k)) ≤ (t^100)^(100*k))
    (hτ : Real.sqrt (t^100) * τ₀ ≤ τ) (β : AddChar (GridGroup n) ℂ) :
    SectorEstimate F π (fun x => 1 ≤ tableSignal s m z S u τ x) β H k (ℓ^(10*k))⁻¹ := by
  intro h hh f hf b h1 h2
  have hh' : 2 * h * r ≤ 1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num : (0:ℝ) ≤ 2)) hr.le).trans hrh
  rw [inv_pow, ← pow_mul, show 10*k*2 = 20*k by omega]
  refine mask_unit_wide F π (gridMap n) β J hcop hsize hπ ha ht hL hm hz hs hU hC hx
    hW hb hj hmt hq hp (g h hh) hN hB hR hw hd hr hδ hd' hh' (hh.trans_lt hn)
    hk hc hv S u hA hu hV hS hτ ?_ h1 h2
  intro w hzero
  by_contra he
  have h₀ := (g h hh).positive
  have h₁ : 0 < t^100 := by linarith only [(g h hh).large]
  exact signal_support (lt_of_lt_of_le (by positivity) hτ) (hf w he) hzero

end
end Twenty
end
