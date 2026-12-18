import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part006
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part004
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part001
import Mathlib.GroupTheory.OrderOfElement

-- MaskSector
section
open scoped BigOperators
namespace Seven
noncomputable section

/-- Taking r equal to the square root of the angle bound. A word whose
length exceeds the particle number pays for the entire initial factor. -/
theorem mask_probe_budget {h k n : ℕ} {δ r D : ℝ} (hD : 0 ≤ D)
    (hr : 0 < r) (hδ : δ = r^2) (hd : δ ≤ 1/2)
    (hrh : 2 * h * r ≤ 1) (hn : h < n) (hk : 3 * D * r^k ≤ δ) :
    D^n * (probeFactor δ r h k ^ n * δ⁻¹ ^ h) ≤ 1/2 := by
  have hδ0 : 0 < δ := hδ.symm ▸ sq_pos_of_pos hr
  have hr1 : r ≤ 1 := by nlinarith
  have hp : (1+δ+δ/r)^h ≤ 3 := by
    have he : δ / r = r := by rw [hδ, sq, mul_div_cancel_right₀ _ hr.ne']
    have hc : 1+δ+δ/r ≤ Real.exp (2*r) := by
      rw [he]
      nlinarith [Real.add_one_le_exp (2*r)]
    refine (pow_le_pow_left₀ (by positivity) hc h).trans ?_
    rw [← Real.exp_nat_mul]
    exact (Real.exp_le_exp.mpr (show (h:ℝ)*(2*r) ≤ 1 by linarith)).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hstep : D * probeFactor δ r h k ≤ δ := by
    rw [probeFactor, ← mul_assoc, mul_comm D]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hD)
      (pow_nonneg hr.le _)).trans hk
  rw [← mul_assoc, ← mul_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  calc
    _ ≤ δ^n := pow_le_pow_left₀ (by unfold probeFactor; positivity) hstep n
    _ ≤ δ^(h+1) := pow_le_pow_of_le_one hδ0.le (by linarith) hn
    _ ≤ _ := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right hd (by positivity)

variable {Γ α β : Type*} [AddCommGroup Γ] [DecidableEq Γ] [Fintype Γ] [Fintype β]

omit [DecidableEq Γ] [Fintype Γ] in
lemma mask_coord_zero (ι : Type*) [DecidableEq ι] (a : β → ℂ) (χ : β → AddChar Γ ℂ) :
    maskCoord (ι := ι) a χ 0 = fun i => maskKernel i a a := by
  have hz : maskLabel a χ 0 = a := by ext v; simp [maskLabel]
  funext i
  rw [maskCoord, hz]

def maskLowBudget (J h j : ℕ) (δ ρ C : ℝ) :=
  C * (1 + h * (1 + (J : ℝ) ^ (2*j) * δ) / ρ) + 2 * h * δ * (J : ℝ) ^ (2*j)

set_option maxHeartbeats 650000 in
theorem mask_tensor_occupancy
    {a : β → ℂ} (ha : ∑ v, ‖a v‖ ^ 2 = 1)
    {χ : β → AddChar Γ ℂ} {κ : AddChar Γ ℂ}
    {s : Finset α} {x : α → Γ} {j m k n h : ℕ}
    {δ r ρ C H τ : ℝ} {D : Finset Γ}
    (hc : MaskCoordinates (maskCoord a χ) (maskModulation (Fin h) χ κ) D δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd : δ ≤ 1/2)
    (hrh : 2 * h * r ≤ 1) (hn : h < n) (hk : 3 * D.card * r^k ≤ δ)
    (hlo : insert 0 (maskOff s x j) ⊆ D)
    (hhi : (maskWords s m).image (maskDiff x) ⊆ D)
    (hρ : 0 < ρ) (hC : maskCount s x j 0 ≤ C)
    (hoff : ∀ d ≠ 0, ρ * maskCount s x j d ≤ C)
    (hH : 0 ≤ H)
    (hM : (𝔼 ψ : AddChar Γ ℂ, ‖∑ i ∈ s, ψ (x i)‖ ^ (2*(2*m))) ≤ H^2)
    (hτ : 0 < τ) {f : Sector β h}
    (hf : ∀ w, ‖∑ i ∈ s, maskFrequency χ κ w (x i)‖ < τ → f w = 0)
    {b : ℕ} (hb : 0 < b) :
    sectorEnergy a b f ≤
      ((k:ℝ)^b * (maskLowBudget s.card h j δ ρ C / τ^(2*j)) +
       (h:ℝ)^b * (18 * (n:ℝ)^3 * H / τ^(2*m))) * ‖f‖^2 := by
  let l := (Finset.univ : Finset (Fin h)).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hu : l.toFinset = Finset.univ := by simp [l]
  have he : l.length = h := by simp [l]
  have hδ0 : 0 < δ := hδ.symm ▸ sq_pos_of_pos hr
  have hw := mask_probe_budget (Nat.cast_nonneg _) hr hδ hd hrh hn hk
  have hw' : (D.card:ℝ)^n * (probeFactor δ r l.length k ^ n * δ⁻¹ ^ l.length) ≤ 1/2 :=
    he.symm ▸ hw
  obtain ⟨ha₁, ha₂⟩ := mask_tensor_dual hc hδ0 (by linarith) hr hl
    ((Nat.zero_le h).trans_lt hn) hw' hlo hhi hρ hC hoff hH hM hτ.le hf
  rw [mask_coord_zero, he] at ha₁
  rw [mask_coord_zero] at ha₂
  have hdiv {d : ℕ} {a b : ℝ} (hh : τ^d * a ≤ b * ‖f‖^2) :
      a ≤ b / τ^d * ‖f‖^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact hh
  refine (sector_bound ha hl hu k hb f).trans ?_
  rw [add_mul, mul_assoc, mul_assoc ((h:ℝ)^b)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hdiv ha₁) (by positivity))
    (mul_le_mul_of_nonneg_left (hdiv ha₂) (by positivity))


/-- The bounds below compare the unnormalised sum against threshold τ.
Here K is the expansion order, k is the occupancy cutoff, and h is the
particle number. The moment orders used are 200K and 4m respectively. -/
structure SectorScale (L ℓ B δ ρ c a τ : ℝ) (K J h k m n : ℕ) : Prop where
  log_large : 3 ≤ ℓ
  large : 144 ≤ L
  log_bound : ℓ^30 ≤ L
  size : L ≤ Real.exp ℓ
  order : 0 < K
  mass : 0 ≤ B
  mass_le : B ≤ ℓ
  cutoff : B * k ≤ ℓ^3
  height : (h:ℝ) ≤ L
  word : (n:ℝ) ≤ 2*L
  high_moment : 16 * K * ℓ ≤ m
  gain : 0 < ρ
  gain_size : (h:ℝ) ≤ ℓ * ρ
  angle : 0 ≤ δ
  small : (1 + (h:ℝ))*δ*(J:ℝ)^(2*(100*K)) ≤ 1
  positive : 0 < τ
  low_base : 1 ≤ c
  low : c^2 * ℓ ≤ τ^4
  high_base : 0 ≤ a
  high : 2*a ≤ τ^2

namespace SectorScale

variable {L ℓ B δ ρ c a τ : ℝ} {K J h k m n : ℕ}
    (g : SectorScale L ℓ B δ ρ c a τ K J h k m n)
include g

lemma one : 1 ≤ ℓ := by linarith [g.log_large]

lemma low_cost :
    maskLowBudget J h (100*K) δ ρ (c^(100*K)) ≤ ℓ^3 * c^(100*K) := by
  let I := (J:ℝ)^(2*(100*K))
  have he : 0 ≤ δ * I := mul_nonneg g.angle (by dsimp only [I]; positivity)
  have hb : δ * I + h * (δ * I) ≤ 1 := by
    rw [← one_add_mul]
    exact (mul_assoc _ _ _).symm.trans_le g.small
  have hc : 1 ≤ c^(100*K) := one_le_pow₀ g.low_base
  have hd : I * δ ≤ 1 := by
    rw [mul_comm]
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) he)).trans hb
  have hx : h * (1 + I * δ) / ρ ≤ 2*ℓ := by
    rw [div_le_iff₀ g.gain]
    calc
      _ ≤ (h:ℝ)*2 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg h)
      _ ≤ _ := by linarith only [g.gain_size]
  have hy : 2 * (h:ℝ) * δ * I ≤ 2 := by linarith only [he, hb]
  have hz : 3 + 2*ℓ ≤ ℓ^3 := by
    have ht := g.log_large
    have hpow : ℓ ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ g.one (by decide)
    nlinarith
  unfold maskLowBudget
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz (zero_le_one.trans hc))
  change c^(100*K) * (1 + h * (1 + I * δ) / ρ) + 2 * (h:ℝ) * δ * I ≤ _
  linarith only [hc, hy, mul_le_mul_of_nonneg_left hx (zero_le_one.trans hc)]

lemma low_decay : c^(100*K) * ℓ^(50*K) ≤ τ^(2*(100*K)) := by
  have ht := zero_le_one.trans g.one
  have h := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) ht) g.low (50*K)
  rw [mul_pow, ← pow_mul, ← pow_mul] at h
  rwa [show 2*(50*K) = 100*K by ring, show 4*(50*K) = 2*(100*K) by ring] at h

lemma high_decay : L^(8*K) * a^m ≤ τ^(2*m) := by
  have hL := zero_le_one.trans (show 1 ≤ L by linarith [g.large])
  have ha := g.high_base
  have hm : L^(8*K) ≤ 2^m := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (Real.exp ℓ ^ (8*K)) ^ 2 := by gcongr; exact g.size
      _ = Real.exp (16 * K * ℓ) := by
        rw [← pow_mul, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      _ ≤ Real.exp (m * 1) := Real.exp_le_exp.mpr (by rw [mul_one]; exact g.high_moment)
      _ ≤ _ := by
        rw [Real.exp_nat_mul, ← pow_mul, mul_comm m, pow_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) m
  rw [pow_mul τ]
  exact (mul_le_mul_of_nonneg_right hm (pow_nonneg ha m)).trans
    ((mul_pow _ _ m).symm.trans_le (pow_le_pow_left₀ (by positivity) g.high m))

end SectorScale


namespace SectorScale

variable {L ℓ B δ ρ c a τ : ℝ} {K J h k m n : ℕ}
    (g : SectorScale L ℓ B δ ρ c a τ K J h k m n)
include g

lemma low_save {b : ℕ} (hb : b ≤ K) :
    B^b * (k:ℝ)^b * (maskLowBudget J h (100*K) δ ρ (c^(100*K)) / τ^(2*(100*K))) ≤
      (ℓ^(30*K))⁻¹ / 2 := by
  have hℓ : 0 < ℓ := zero_lt_one.trans_le g.one
  have hτ := g.positive
  have hB := g.mass
  have hc := zero_le_one.trans g.low_base
  have hK := g.order
  have he : B^b * (k:ℝ)^b ≤ ℓ^(3*K) := by
    rw [← mul_pow, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) g.cutoff b).trans
      (pow_le_pow_right₀ (one_le_pow₀ g.one) hb)
  have ho : (2:ℝ) ≤ ℓ^1 := by rw [pow_one]; linarith [g.log_large]
  rw [mul_comm, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num),
    inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm _ (ℓ ^ (30*K))]
  calc
    _ ≤ ℓ^(30*K) * (ℓ^3 * c^(100*K) * ℓ^(3*K) * ℓ^1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul _ ho (by norm_num) (by positivity)
      exact (mul_le_mul_of_nonneg_right g.low_cost (by positivity)).trans
        (mul_le_mul_of_nonneg_left he (by positivity))
    _ = c^(100*K) * ℓ^(30*K + 3 + 3*K + 1) := by ring
    _ ≤ c^(100*K) * ℓ^(50*K) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g.one (by omega)) (by positivity)
    _ ≤ _ := g.low_decay

lemma high_save {b : ℕ} (hb : b ≤ K) :
    B^b * (h:ℝ)^b * (18 * (n:ℝ)^3 * a^m / τ^(2*m)) ≤ (ℓ^(30*K))⁻¹ / 2 := by
  have hℓ : 0 < ℓ := zero_lt_one.trans_le g.one
  have hτ := g.positive
  have hB := g.mass
  have ha := g.high_base
  have hK := g.order
  have hL : 1 ≤ L := by linarith [g.large]
  have hL0 := zero_le_one.trans hL
  have hbL := g.mass_le.trans ((show ℓ ≤ ℓ^30 by
    simpa using pow_le_pow_right₀ g.one (by decide : 1 ≤ 30)).trans g.log_bound)
  have he : B^b * (h:ℝ)^b ≤ L^(2*K) := by
    rw [← mul_pow, pow_mul, sq]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul hbL g.height (by positivity) hL0) b).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hL hL) hb)
  have hn : 18 * (n:ℝ)^3 ≤ L^4 := by
    calc
      _ ≤ 18 * (2*L)^3 := by gcongr; exact g.word
      _ = 144 * L^3 := by ring
      _ ≤ L * L^3 := mul_le_mul_of_nonneg_right g.large (by positivity)
      _ = _ := by ring
  have hlog : ℓ^(30*K) ≤ L^K := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) g.log_bound _
  have htwo : (2:ℝ) ≤ L := by linarith [g.large]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num),
    inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm _ (ℓ ^ (30*K))]
  calc
    _ ≤ L^K * (L^(2*K) * (L^4 * a^m) * L) := by gcongr
    _ = L^(K+2*K+4+1) * a^m := by ring
    _ ≤ L^(8*K) * a^m := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega))
      (by positivity)
    _ ≤ _ := g.high_decay

end SectorScale


theorem SectorScale.save {L ℓ B δ ρ c a τ : ℝ} {K J h k m n : ℕ}
    (g : SectorScale L ℓ B δ ρ c a τ K J h k m n) {b : ℕ} (hb : b ≤ K)
    {V S : ℝ} (hV : 0 ≤ V)
    (hS : S ≤ ((k:ℝ)^b * (maskLowBudget J h (100*K) δ ρ (c^(100*K)) / τ^(2*(100*K))) +
       (h:ℝ)^b * (18 * (n:ℝ)^3 * a^m / τ^(2*m))) * V) :
    B^b * S ≤ (ℓ^(30*K))⁻¹ * V := by
  refine (mul_le_mul_of_nonneg_left hS (pow_nonneg g.mass _)).trans ?_
  rw [← mul_assoc, mul_add, ← mul_assoc, ← mul_assoc (B^b) ((h:ℝ)^b)]
  apply mul_le_mul_of_nonneg_right _ hV
  exact (add_le_add (g.low_save hb) (g.high_save hb)).trans_eq (by ring)

set_option maxHeartbeats 650000 in
theorem mask_sector_small
    {a : β → ℂ} (ha : ∑ v, ‖a v‖ ^ 2 = 1)
    {χ : β → AddChar Γ ℂ} {κ : AddChar Γ ℂ}
    {s : Finset α} {x : α → Γ} {K m k n h : ℕ}
    {L ℓ B δ r ρ c u τ : ℝ} {D : Finset Γ}
    (g : SectorScale L ℓ B δ ρ c u τ K s.card h k m n)
    (hc : MaskCoordinates (maskCoord a χ) (maskModulation (Fin h) χ κ) D δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd : δ ≤ 1/2)
    (hrh : 2 * h * r ≤ 1) (hn : h < n) (hk : 3 * D.card * r^k ≤ δ)
    (hlo : insert 0 (maskOff s x (100*K)) ⊆ D)
    (hhi : (maskWords s m).image (maskDiff x) ⊆ D)
    (hC : maskCount s x (100*K) 0 ≤ c^(100*K))
    (hoff : ∀ d ≠ 0, ρ * maskCount s x (100*K) d ≤ c^(100*K))
    (hM : (𝔼 ψ : AddChar Γ ℂ, ‖∑ i ∈ s, ψ (x i)‖ ^ (2*(2*m))) ≤ (u^m)^2)
    {f : Sector β h} (hf : ∀ w, ‖∑ i ∈ s, maskFrequency χ κ w (x i)‖ < τ → f w = 0)
    {b : ℕ} (hb : 0 < b) (hbK : b ≤ K) :
    B^b * sectorEnergy a b f ≤ (ℓ^(30*K))⁻¹ * ‖f‖^2 :=
  g.save hbK (sq_nonneg _)
    (mask_tensor_occupancy ha hc hr hδ hd hrh hn hk hlo hhi g.gain hC hoff
      (pow_nonneg g.high_base _) hM g.positive hf hb)

end
end Seven
end

-- MaskWeighted
section
open scoped BigOperators ComplexConjugate InnerProductSpace
namespace Seven
noncomputable section

variable {α Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]

def maskWordWeight (b : α → ℂ) {j : ℕ} (w : MaskWord α j) : ℂ :=
  (∏ i, b (w.1 i)) * conj (∏ i, b (w.2 i))

def maskCoeff (s : Finset α) (x : α → Γ) (b : α → ℂ) (j : ℕ) (d : Γ) : ℂ :=
  ∑ w ∈ (maskWords s j).filter (fun w => maskDiff x w = d), maskWordWeight b w

lemma mask_coeff_support {s : Finset α} {x : α → Γ} {b : α → ℂ} {j : ℕ} {d : Γ}
    (h : d ∉ (maskWords s j).image (maskDiff x)) : maskCoeff s x b j d = 0 := by
  have he : ((maskWords s j).filter fun w => maskDiff x w = d) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    exact fun w hw => h (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mp hw⟩)
  rw [maskCoeff, he, Finset.sum_empty]

lemma mask_coeff_count {s : Finset α} (x : α → Γ) {b : α → ℂ}
    {A : ℝ} (ha : ∀ i ∈ s, ‖b i‖ ≤ A) (j : ℕ) (d : Γ) :
    ‖maskCoeff s x b j d‖ ≤ A^(2*j) * maskCount s x j d := by
  have hprod (p : Fin j → α) (hp : ∀ i, p i ∈ s) : ‖∏ i, b (p i)‖ ≤ A^j := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ha _ (hp i))).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rw [maskCoeff]
  refine (norm_sum_le_of_le _ (n := fun _ => A^(2*j)) ?_).trans_eq ?_
  · intro w hw
    obtain ⟨hp, hn⟩ := mem_maskWords.mp (Finset.mem_filter.mp hw).1
    rw [maskWordWeight, norm_mul, RCLike.norm_conj, mul_comm 2, pow_mul, sq]
    exact mul_le_mul (hprod w.1 hp) (hprod w.2 hn) (norm_nonneg _)
      ((norm_nonneg _).trans (hprod _ hp))
  · rw [Finset.sum_const, nsmul_eq_mul, mul_comm, maskCount]

variable [Fintype Γ]

theorem mask_coeff_fourier (s : Finset α) (x : α → Γ) (b : α → ℂ) (j : ℕ)
    (ψ : AddChar Γ ℂ) :
    fiberFourier (maskCoeff s x b j) ψ =
      ((‖∑ i ∈ s, b i * ψ (x i)‖ ^ (2*j) : ℝ) : ℂ) := by
  have hchar (p : Fin j → α) (T : Finset (Fin j)) :
      ψ (∑ i ∈ T, x (p i)) = ∏ i ∈ T, ψ (x (p i)) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih => rw [Finset.sum_insert hi, AddChar.map_add_eq_mul, ih, Finset.prod_insert hi]
  have hword (w : MaskWord α j) : maskWordWeight b w * ψ (maskDiff x w) =
      (∏ i, b (w.1 i) * ψ (x (w.1 i))) * conj (∏ i, b (w.2 i) * ψ (x (w.2 i))) := by
    rw [maskDiff, maskWordWeight, AddChar.map_sub_eq_div, div_eq_mul_inv,
      AddChar.inv_apply_eq_conj, hchar, hchar, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, map_mul]
    ac_rfl
  have hsq (z : ℂ) : ((‖z‖ ^ (2*j) : ℝ) : ℂ) = z^j * conj (z^j) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm 2]
  calc
    _ = ∑ w ∈ maskWords s j, maskWordWeight b w * ψ (maskDiff x w) := by
      rw [← Finset.sum_fiberwise (maskWords s j) (maskDiff x)
        (fun w => maskWordWeight b w * ψ (maskDiff x w))]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [maskCoeff, Finset.sum_mul]
      exact Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
    _ = _ := by
      rw [hsq, Finset.sum_pow', map_sum, Finset.sum_mul, maskWords, Finset.sum_product]
      simp_rw [Finset.mul_sum, hword]

theorem mask_coeff_squares (s : Finset α) (x : α → Γ) (b : α → ℂ) (j : ℕ) :
    (∑ d, ‖maskCoeff s x b j d‖ ^ 2) =
      𝔼 ψ : AddChar Γ ℂ, ‖∑ i ∈ s, b i * ψ (x i)‖ ^ (2*(2*j)) := by
  have h := fiber_fourier_parseval (maskCoeff s x b j)
  simp_rw [mask_coeff_fourier, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _), ← pow_mul, mul_comm (2*j) 2] at h
  exact h.symm


def maskPhase (z : ℂ) := if z = 0 then (1 : ℂ) else z / ‖z‖

lemma mask_phase_norm (z : ℂ) : ‖maskPhase z‖ = 1 := by
  by_cases h : z = 0
  · simp [maskPhase, h]
  simp [maskPhase, h, norm_ne_zero_iff.mpr h]

lemma mask_phase_cancel (z : ℂ) : (‖z‖ : ℂ) * maskPhase z = z := by
  by_cases h : z = 0
  · simp [h]
  rw [maskPhase, ite_eq_right h, mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)]

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

def maskRotate (ι β : Type*) (u : ℂ) : MaskSpace ι β →ₗ[ℝ] MaskSpace ι β :=
  ((u • LinearMap.id : MaskSpace ι β →ₗ[ℂ] MaskSpace ι β)).restrictScalars ℝ

def maskModPhase (z : Γ → ℂ) (M : Γ → MaskSpace ι β →ₗ[ℝ] MaskSpace ι β)
    (d : Γ) : MaskSpace ι β →ₗ[ℝ] MaskSpace ι β :=
  (maskRotate ι β (maskPhase (z d))).comp (M d)

omit [AddCommGroup Γ] [DecidableEq Γ] [Fintype Γ] [DecidableEq ι] [Fintype ι] [Fintype β] in
lemma mask_mod_phase_apply (z : Γ → ℂ) (M : Γ → MaskSpace ι β →ₗ[ℝ] MaskSpace ι β)
    (d : Γ) (v : MaskSpace ι β) : maskModPhase z M d v = maskPhase (z d) • M d v := rfl

omit [Fintype Γ] [DecidableEq Γ] in
lemma mask_coordinates_phase {a : β → ℂ} {χ : β → AddChar Γ ℂ}
    {M : Γ → MaskSpace ι β →ₗ[ℝ] MaskSpace ι β} {D : Finset Γ} {δ : ℝ}
    (h : MaskCoordinates (maskCoord a χ) M D δ) (z : Γ → ℂ) :
    MaskCoordinates (maskCoord a χ) (maskModPhase z M) D δ where
  plane := h.plane
  commute := h.commute
  pair := h.pair
  isometry d v := by rw [mask_mod_phase_apply, norm_smul, mask_phase_norm, one_mul, h.isometry]
  shift d e i v := by
    rw [mask_mod_phase_apply, mask_mod_phase_apply, ← h.shift]
    exact map_smul (maskKernelC i (maskLabel a χ (d+e)) (maskLabel a χ (d+e))) _ _

omit [DecidableEq Γ] [Fintype Γ] in
lemma mask_phase_inner (χ : β → AddChar Γ ℂ) (κ : AddChar Γ ℂ) (z : Γ → ℂ)
    (d : Γ) (f : MaskSpace ι β) :
    ∑ w, ‖f w‖^2 * (z d * maskFrequency χ κ w d).re =
      ‖z d‖ * ⟪f, maskModPhase z (maskModulation ι χ κ) d f⟫_ℝ := by
  simp only [PiLp.inner_apply, real_inner_eq_re_inner ℂ, RCLike.inner_apply, RCLike.re_to_complex,
    mask_mod_phase_apply, PiLp.smul_apply, smul_eq_mul, mask_modulation_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have he (y : ℂ) : ‖z d‖ * y.re = ((‖z d‖ : ℂ) * y).re := by simp
  rw [he, ← mul_assoc (‖z d‖ : ℂ), ← mul_assoc (‖z d‖ : ℂ), mask_phase_cancel,
    mul_assoc _ _ (conj (f w)), mul_assoc _ _ (conj (f w)), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← mul_assoc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem mask_weighted_expansion (s : Finset α) (x : α → Γ) (b : α → ℂ)
    (χ : β → AddChar Γ ℂ) (κ : AddChar Γ ℂ) (j : ℕ) (f : MaskSpace ι β) :
    (∑ w, ‖f w‖ ^ 2 * ‖∑ i ∈ s, b i * maskFrequency χ κ w (x i)‖ ^ (2*j)) =
      ∑ d, ‖maskCoeff s x b j d‖ *
        ⟪f, maskModPhase (maskCoeff s x b j) (maskModulation ι χ κ) d f⟫_ℝ := by
  have he (w : ι → β) := congrArg Complex.re (mask_coeff_fourier s x b j (maskFrequency χ κ w))
  simp only [fiberFourier, Complex.re_sum, Complex.ofReal_re] at he
  simp_rw [← he, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => mask_phase_inner χ κ _ d f


variable {a : β → ℂ} {χ : β → AddChar Γ ℂ} {κ : AddChar Γ ℂ} {s : Finset α}
    {x : α → Γ} {D : Finset Γ} {l : List ι} {δ : ℝ}

omit [DecidableEq Γ] [Fintype Γ] in
theorem mask_markov (b : α → ℂ) (χ : β → AddChar Γ ℂ) (κ : AddChar Γ ℂ)
    (s : Finset α) (x : α → Γ) (m : ℕ) (f : MaskSpace ι β) {τ : ℝ} (hτ : 0 ≤ τ) :
    τ^(2*m) * (∑ w, if τ ≤ ‖∑ i ∈ s, b i * maskFrequency χ κ w (x i)‖ then ‖f w‖ ^ 2 else 0) ≤
      ∑ w, ‖f w‖ ^ 2 * ‖∑ i ∈ s, b i * maskFrequency χ κ w (x i)‖ ^ (2*m) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  split
  · next hw => rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ hw _) (sq_nonneg _)
  · rw [mul_zero]; positivity

set_option maxHeartbeats 650000 in
theorem mask_weighted_high {m k n : ℕ}
    (h : MaskCoordinates (maskCoord a χ) (maskModulation ι χ κ) D δ)
    (hd : 0 < δ) (hd' : δ ≤ 1) {r : ℝ} (hr : 0 < r) (hl : l.Nodup) (hn : 0 < n)
    (hb : (D.card:ℝ)^n * (probeFactor δ r l.length k ^ n * δ⁻¹ ^ l.length) ≤ 1/2)
    (hs : (maskWords s m).image (maskDiff x) ⊆ D)
    {f : MaskSpace ι β} (hf : maskHigh (maskCoord a χ 0) l k f = f)
    (b : α → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hM : (𝔼 ψ : AddChar Γ ℂ, ‖∑ i ∈ s, b i * ψ (x i)‖ ^ (2*(2*m))) ≤ C^2)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    τ^(2*m) * (∑ w, if τ ≤ ‖∑ i ∈ s, b i * maskFrequency χ κ w (x i)‖ then ‖f w‖ ^ 2 else 0) ≤
      18 * (n:ℝ)^3 * C * ‖f‖^2 := by
  let R (d : Γ) := ‖maskHigh (maskCoord a χ d) l k f‖
  let p := fun d => ‖maskCoeff s x b m d‖
  have hsum : (∑ d ∈ D, p d ^ 2) ≤ C^2 := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ D) (fun _ _ _ => sq_nonneg _))
    exact (mask_coeff_squares s x b m).le.trans hM
  have hh : (∑ d ∈ D, p d * R d) ≤ 18 * (n:ℝ)^3 * C * ‖f‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_trans (Finset.sum_mul_sq_le_sq_mul_sq D p R)
    apply le_trans (mul_le_mul hsum (h.frame_high hd hd' hr hl k hn hb f)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _))
    ring_nf
    gcongr
    norm_num
  refine (mask_markov b χ κ s x m f hτ).trans ?_
  rw [mask_weighted_expansion, ← Finset.sum_subset (Finset.subset_univ D) (by
    intro d _ hd0
    rw [mask_coeff_support (fun hm => hd0 (hs hm)), norm_zero, zero_mul])]
  have hu := mask_coordinates_phase h (maskCoeff s x b m)
  calc
    _ ≤ ∑ d ∈ D, p d * R d * ‖f‖ := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hu.high_inner l k hf d) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)


private lemma mask_low_sum {j : ℕ} {C ρ V E H : ℝ}
    (hρ : 0 < ρ) (hC : maskCount s x j 0 ≤ C)
    (hoff : ∀ d ≠ 0, ρ * maskCount s x j d ≤ C) {A : ℝ} {b : α → ℂ}
    (ha : ∀ i ∈ s, ‖b i‖ ≤ A) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (P : Γ → ℝ) (hP : ∀ d ∈ maskOff s x j, 0 ≤ P d)
    (hsum : ∑ d ∈ maskOff s x j, P d ≤ H * V)
    (u : Γ → ℝ) (hu0 : u 0 ≤ V)
    (hu : ∀ d ∈ maskOff s x j, u d ≤ P d + E * V) :
    (∑ d, ‖maskCoeff s x b j d‖ * u d) ≤
      A^(2*j) * ((C * (1 + H / ρ) + E * (s.card : ℝ) ^ (2*j)) * V) := by
  have hC0 := (mask_count_nonneg _ _ _ _).trans hC
  have hA := (even_two_mul j).pow_nonneg A
  let p := fun d => if d ∈ maskOff s x j then P d else 0
  have hp : ∑ d, p d ≤ H * V := by simpa [p, ← Finset.sum_filter] using hsum
  have hpt (d : Γ) :
      ‖maskCoeff s x b j d‖ * u d ≤ A^(2*j) *
      ((if d = 0 then C * V else 0) + C / ρ * p d + maskCount s x j d * (E * V)) := by
    by_cases hd : d = 0
    · subst d
      have hz : p 0 = 0 := by simp [p, maskOff]
      rw [ite_eq_left rfl, hz, mul_zero, add_zero]
      refine (mul_le_mul_of_nonneg_left hu0 (norm_nonneg _)).trans ?_
      refine (mul_le_mul_of_nonneg_right (mask_coeff_count x ha j 0) hV).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hC hV).trans
        (le_add_of_nonneg_right (mul_nonneg (mask_count_nonneg _ _ _ _) (mul_nonneg hE hV)))) hA
    rw [ite_eq_right hd, zero_add]
    by_cases hm : d ∈ maskOff s x j
    · have hpd : p d = P d := ite_eq_left hm
      have hdiv : maskCount s x j d ≤ C / ρ := (le_div_iff₀ hρ).mpr
        ((mul_comm _ _).trans_le (hoff d hd))
      rw [hpd]
      refine (mul_le_mul_of_nonneg_left (hu d hm) (norm_nonneg _)).trans ?_
      refine (mul_le_mul_of_nonneg_right (mask_coeff_count x ha j d)
        (add_nonneg (hP d hm) (mul_nonneg hE hV))).trans ?_
      rw [mul_assoc, mul_add (maskCount _ _ _ d)]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_right hdiv (hP d hm)) _) hA
    · have hz : d ∉ (maskWords s j).image (maskDiff x) :=
        fun h => hm (Finset.mem_erase.mpr ⟨hd, h⟩)
      rw [mask_coeff_support hz, mask_off_zero hd hm, show p d = 0 from ite_eq_right hm]
      simp
  refine (Finset.sum_le_sum fun d _ => hpt d).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, mask_count_mass, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ (0 : Γ))]
  apply mul_le_mul_of_nonneg_left _ hA
  exact le_trans
    (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hp (div_nonneg hC0 hρ.le)) _) _)
    (le_of_eq (by ring))

theorem mask_weighted_low {j : ℕ}
    (h : MaskCoordinates (maskCoord a χ) (maskModulation ι χ κ) D δ)
    (hd : 0 ≤ δ) (hl : l.Nodup) (hs : insert 0 (maskOff s x j) ⊆ D)
    {f : MaskSpace ι β} (hf : maskAny (maskCoord a χ 0) l f = f)
    {b : α → ℂ} {A : ℝ} (ha : ∀ i ∈ s, ‖b i‖ ≤ A) {C ρ : ℝ}
    (hρ : 0 < ρ) (hC : maskCount s x j 0 ≤ C)
    (hoff : ∀ d ≠ 0, ρ * maskCount s x j d ≤ C) {τ : ℝ} (hτ : 0 ≤ τ) :
    τ^(2*j) * (∑ w, if τ ≤ ‖∑ i ∈ s, b i * maskFrequency χ κ w (x i)‖ then ‖f w‖ ^ 2 else 0) ≤
      A^(2*j) * (maskLowBudget s.card l.length j δ ρ C * ‖f‖ ^ 2) := by
  let M := maskModPhase (maskCoeff s x b j) (maskModulation ι χ κ)
  let R := fun d => (‖maskAny (maskCoord a χ d) l f‖ ^ 2 +
    ‖maskAny (maskCoord a χ (-d)) l f‖ ^ 2) / 2
  have hp := mask_coordinates_phase (h.restrict hs) (maskCoeff s x b j)
  refine (mask_markov b χ κ s x j f hτ).trans ?_
  rw [mask_weighted_expansion]
  refine mask_low_sum hρ hC hoff ha (sq_nonneg _) (show 0 ≤ 2*l.length*δ by positivity)
    R (fun _ _ => by dsimp only [R]; positivity) (hp.energy_bound hd l f)
    (fun d => ⟪f, M d f⟫_ℝ) ?_ ?_
  · exact (real_inner_le_norm _ _).trans_eq (by dsimp only [M]; rw [hp.isometry, sq])
  · intro d hd'
    exact hp.matrix_bound hd (Finset.mem_insert_of_mem hd')
      (Finset.mem_erase.mp hd').1 (Finset.mem_insert_self _ _) l hl hf

end
end Seven
end

-- MaskTable
section
open scoped Classical BigOperators
namespace Seven
noncomputable section

variable {γ α Γ β : Type*}

theorem mask_table_dual [Fintype α] (T : Finset γ)
    (Ω : γ → α → Prop) [∀ d, DecidablePred (Ω d)]
    {Q : EuclideanSpace ℂ α →ₗ[ℝ] EuclideanSpace ℂ α} (hq : MaskPlane Q)
    {A B R : ℝ} (ha : 0 < A) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (htail : ∀ d ∈ T, ∀ g, Q g = g →
      A * (∑ i, if Ω d i then ‖g i‖ ^ 2 else 0) ≤ R * (B * ‖g‖ ^ 2))
    {f : EuclideanSpace ℂ α} (hf : ∀ i, (∀ d ∈ T, ¬ Ω d i) → f i = 0) :
    ‖Q f‖ ^ 2 ≤ B / A * ((T.card * R) * ‖f‖^2) := by
  have h : A * ‖Q f‖ ^ 2 ≤ (T.card * R * B) * ‖f‖^2 := by
    refine mask_tail_dual (fun i => ∃ d ∈ T, Ω d i) hq ha.le (by positivity) ?_
      (fun i hi => hf i fun d hd hdi => hi ⟨d, hd, hdi⟩)
    intro g hg
    have hle (i : α) :
        (if ∃ d ∈ T, Ω d i then ‖g i‖ ^ 2 else 0) ≤
          ∑ d ∈ T, if Ω d i then ‖g i‖ ^ 2 else 0 := by
      split
      · next he =>
        obtain ⟨d, hd, hdi⟩ := he
        have hpt := Finset.single_le_sum
          (f := fun e => if Ω e i then ‖g i‖ ^ 2 else 0)
          (fun _ _ => by split <;> positivity) hd
        simpa only [ite_eq_left hdi] using hpt
      · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hle i) ha.le).trans ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum fun d hd => htail d hd g hg).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  exact (mul_comm _ _).trans_le (h.trans_eq (by ring))

variable [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] [Fintype β]

set_option maxHeartbeats 900000 in
theorem mask_table_occupancy
    {a : β → ℂ} (ha : ∑ v, ‖a v‖ ^ 2 = 1)
    {χ : β → AddChar Γ ℂ} {κ : AddChar Γ ℂ}
    {s : Finset α} {x : α → Γ} {j m k n h : ℕ}
    {δ r ρ C H τ A : ℝ} {D : Finset Γ}
    (hc : MaskCoordinates (maskCoord a χ) (maskModulation (Fin h) χ κ) D δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd : δ ≤ 1/2)
    (hrh : 2 * h * r ≤ 1) (hn : h < n) (hk : 3 * D.card * r^k ≤ δ)
    (hlo : insert 0 (maskOff s x j) ⊆ D)
    (hhi : (maskWords s m).image (maskDiff x) ⊆ D)
    (hρ : 0 < ρ) (hC : maskCount s x j 0 ≤ C)
    (hoff : ∀ d ≠ 0, ρ * maskCount s x j d ≤ C)
    (hH : 0 ≤ H)
    (T : Finset γ) (u : γ → α → ℂ) (hA : 1 ≤ A) (hu : ∀ d ∈ T, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hM : ∀ d ∈ T, (𝔼 ψ : AddChar Γ ℂ, ‖∑ i ∈ s, u d i * ψ (x i)‖ ^ (2*(2*m))) ≤ H^2)
    (hτ : 0 < τ) {f : Sector β h}
    (hf : ∀ w, (∀ d ∈ T, ‖∑ i ∈ s, u d i * maskFrequency χ κ w (x i)‖ < τ) → f w = 0)
    {b : ℕ} (hb : 0 < b) :
    sectorEnergy a b f ≤
      ((k:ℝ)^b * (maskLowBudget s.card h j δ ρ C / τ^(2*j)) +
       (h:ℝ)^b * (18 * (n:ℝ)^3 * H / τ^(2*m))) * ((T.card * A^(2*j)) * ‖f‖^2) := by
  let l := (Finset.univ : Finset (Fin h)).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hu' : l.toFinset = Finset.univ := by simp [l]
  have he : l.length = h := by simp [l]
  have hδ0 : 0 < δ := hδ.symm ▸ sq_pos_of_pos hr
  have hw := mask_probe_budget (Nat.cast_nonneg _) hr hδ hd hrh hn hk
  have hw' : (D.card:ℝ)^n * (probeFactor δ r l.length k ^ n * δ⁻¹ ^ l.length) ≤ 1/2 :=
    he.symm ▸ hw
  let Ω := fun d (w : Fin h → β) => τ ≤ ‖∑ i ∈ s, u d i * maskFrequency χ κ w (x i)‖
  have hs : ∀ w, (∀ d ∈ T, ¬ Ω d w) → f w = 0 :=
    fun w hw => hf w fun d hd => lt_of_not_ge (hw d hd)
  have hC0 := (mask_count_nonneg _ _ _ _).trans hC
  have hA0 := zero_lt_one.trans_le hA
  have hlow : ‖maskAny (maskCoord a χ 0) l f‖ ^ 2 ≤
      maskLowBudget s.card h j δ ρ C / τ^(2*j) * ((T.card * A^(2*j)) * ‖f‖^2) := by
    refine mask_table_dual T Ω (hc.plane_any l 0) (by positivity)
      (by unfold maskLowBudget; positivity) (by positivity) ?_ hs
    intro d hd g hg
    have hle := mask_weighted_low hc hδ0.le hl hlo hg (hu d hd) hρ hC hoff hτ.le
    rw [he] at hle
    exact hle
  have hhigh : ‖maskHigh (maskCoord a χ 0) l k f‖ ^ 2 ≤
      18 * (n:ℝ)^3 * H / τ^(2*m) * ((T.card * A^(2*j)) * ‖f‖^2) := by
    refine mask_table_dual T Ω (hc.plane_high l k 0) (by positivity)
      (by positivity) (by positivity) ?_ hs
    intro d hd' g hg
    exact (mask_weighted_high hc hδ0 (by linarith) hr hl
      ((Nat.zero_le h).trans_lt hn) hw' hhi hg (u d) hH (hM d hd') hτ.le).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hA))
  rw [mask_coord_zero] at hlow hhigh
  refine (sector_bound ha hl hu' k hb f).trans ?_
  rw [add_mul, mul_assoc, mul_assoc ((h:ℝ)^b)]
  exact add_le_add (mul_le_mul_of_nonneg_left hlow (by positivity))
    (mul_le_mul_of_nonneg_left hhigh (by positivity))


theorem mask_table_small
    {a : β → ℂ} (ha : ∑ v, ‖a v‖ ^ 2 = 1)
    {χ : β → AddChar Γ ℂ} {κ : AddChar Γ ℂ}
    {s : Finset α} {x : α → Γ} {K m k n h : ℕ}
    {L ℓ B δ r ρ c v τ A : ℝ} {D : Finset Γ}
    (g : SectorScale L ℓ B δ ρ c v τ K s.card h k m n)
    (hc : MaskCoordinates (maskCoord a χ) (maskModulation (Fin h) χ κ) D δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd : δ ≤ 1/2)
    (hrh : 2 * h * r ≤ 1) (hn : h < n) (hk : 3 * D.card * r^k ≤ δ)
    (hlo : insert 0 (maskOff s x (100*K)) ⊆ D)
    (hhi : (maskWords s m).image (maskDiff x) ⊆ D)
    (hC : maskCount s x (100*K) 0 ≤ c^(100*K))
    (hoff : ∀ d ≠ 0, ρ * maskCount s x (100*K) d ≤ c^(100*K))
    (T : Finset γ) (u : γ → α → ℂ) (hA : 1 ≤ A) (hu : ∀ d ∈ T, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hT : T.card * A^(2*(100*K)) ≤ ℓ^(10*K))
    (hM : ∀ d ∈ T, (𝔼 ψ : AddChar Γ ℂ, ‖∑ i ∈ s, u d i * ψ (x i)‖ ^ (2*(2*m))) ≤ (v^m)^2)
    {f : Sector β h}
    (hf : ∀ w, (∀ d ∈ T, ‖∑ i ∈ s, u d i * maskFrequency χ κ w (x i)‖ < τ) → f w = 0)
    {b : ℕ} (hb : 0 < b) (hbK : b ≤ K) :
    B^b * sectorEnergy a b f ≤ (ℓ^(20*K))⁻¹ * ‖f‖^2 := by
  have he := mask_table_occupancy ha hc hr hδ hd hrh hn hk hlo hhi g.gain hC hoff
    (pow_nonneg g.high_base _) T u hA hu hM g.positive hf hb
  have hℓ := zero_lt_one.trans_le g.one
  have hA0 := zero_lt_one.trans_le hA
  refine (g.save hbK (by positivity) he).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq ?_
  rw [show 30*K=20*K+10*K by ring, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity),
    mul_one]

lemma mask_table_size {K : ℕ} (hK : 0 < K) {ℓ A : ℝ} (hℓ : 1 ≤ ℓ)
    (T : Finset γ) (hT : T.card ≤ ℓ) (hA : A^200 ≤ ℓ) :
    T.card * A^(2*(100*K)) ≤ ℓ^(10*K) := by
  rw [show 2*(100*K) = 200*K by ring, pow_mul]
  have hp := pow_le_pow_left₀ (by exact (by decide : Even 200).pow_nonneg A) hA K
  refine (mul_le_mul hT hp (by positivity) (zero_le_one.trans hℓ)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hℓ (by omega)

end
end Seven
end

-- MaskUnit
section
open scoped Classical BigOperators
namespace Seven
noncomputable section

lemma short_window_mono {ι R : Type*} [AddCommGroup R]
    {s t : Finset ι} {x : ι → R} {j m : ℕ} (hs : s ⊆ t) (hm : j ≤ m) :
    shortWindow s x j ⊆ shortWindow t x m := by
  rintro v ⟨p, hp, hd, he⟩
  exact ⟨p, fun i hi => hs (hp i hi), hd.trans hm, he⟩

variable {γ P Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/- The estimates on a sector use the real cubic height for the two Fourier
moments and the absolute size of all conjugates for the exceptional ideals.
The latter can have a much larger constant in the exponent. -/
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem mask_unit_sector [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    (π : ∀ p, Γ →+ F p) (q : O →+ Γ) (κ : AddChar Γ ℂ)
    (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, π p (q y) = 0 → y ∈ J p)
    {α : ℚ} (hα : |logBeta / logAlpha - (α : ℝ)| < 1 / (α.den : ℝ)^2)
    {t C A ℓ δ r c v τ W R V : ℝ} (ht : MomentScale t C A)
    (hL : scaleLength α.den = t^100)
    {M : ℕ} (hM : 0 < M) {z : O} (hz : z ≠ 0)
    {s T U : Finset (ℤ × ℤ)} (hs : s ⊆ T)
    (hU : ∀ a ∈ U, ∀ i ∈ s, i + a ∈ T)
    (hC : 1 ≤ C) (hx : ∀ u ∈ T, cubicHeight (unitScale M u) ≤ Real.exp (C*t^100))
    (hW : 0 ≤ W) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (unitFrequency M z i)‖ ≤ W)
    {H m k n h N : ℕ} (hj : 100*H ≤ m) (hmt : ((2*m:ℕ):ℝ) ≤ t^20)
    (hq : Set.InjOn q (sparseDifferences T (unitFrequency M z)))
    (hp : Set.InjOn q (shortWindow T (unitFrequency M z) (2*(2*m)+2)))
    (g : SectorScale (t^100) ℓ (sieveB F) δ (Real.sqrt U.card) c v τ H s.card h k m n)
    (hN : (4 * (m:ℝ) * W)^6 ≤ 2^N) (hB : 0 < sieveB F)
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
    (hS : S.card ≤ ℓ) (ha : A^200 ≤ ℓ)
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
  refine mask_table_small (sieve_amplitude_norm F hB) g hsieve hr hδ hd' hrh hn
    (le_trans (by gcongr) hk) (maskDifferences_low _ _ _ _) (maskDifferences_high _ _ _ _)
    (hzero.trans hc') (fun d hd => (hoff d hd).trans hc') S u hA hu
    (mask_table_size hH g.one S hS ha) ?_ hf hb' hbH
  intro d hds
  have high := unit_complex_moment q hα ht hL hM hz s hC (fun i hi => hx i (hs hi))
    (hq.mono (sparseDifferences_mono hs _)) (show 0 < 2*m by omega) hmt
    (hp.mono (short_window_mono hs le_rfl)) (u d) hA (hu d hds)
  refine high.trans ?_
  rw [← pow_mul v, mul_comm m 2]
  exact pow_le_pow_left₀ (by positivity) (le_trans (by gcongr; exact hV d hds) hv) _

end
end Seven
end

-- ResidueAverage
section
open scoped BigOperators

namespace Seven

noncomputable section

/-- Uniform sampling of a dependent product samples its coordinates independently. -/
theorem residue_expect_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (f : ∀ i, A i → ℝ) :
    (𝔼 x : ∀ i, A i, ∏ i, f i (x i)) = ∏ i, 𝔼 y : A i, f i y := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_pi, Nat.cast_prod,
    Finset.prod_div_distrib, Fintype.prod_sum]

/-- Exactly one nonzero residue is lost unless the translation is zero. -/
theorem residue_single {K : Type*} [Field K] [Fintype K] [DecidableEq K] (w : K) :
    (𝔼 y : Kˣ, if (y : K) + w ≠ 0 then (1 : ℝ) else 0) =
      if w = 0 then 1 else 1 - 1 / (Fintype.card Kˣ : ℝ) := by
  by_cases hw : w = 0
  · simp [hw]
  rw [ite_eq_right hw]
  let z : Kˣ := Units.mk0 (-w) (neg_ne_zero.mpr hw)
  have eq (y : Kˣ) :
      (if (y : K) + w ≠ 0 then (1 : ℝ) else 0) = 1 - (if y = z then 1 else 0) := by
    have h : (y : K) + w = 0 ↔ y = z := by
      rw [eq_neg_iff_add_eq_zero.symm]
      exact ⟨fun he => Units.ext he, fun he => congrArg Units.val he⟩
    simp only [ne_eq, h]
    split_ifs <;> simp_all
  simp_rw [eq]
  rw [Finset.expect_sub_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card]
  simp

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (F i)]

/-- Indicator for a translated tuple of units remaining coordinatewise nonzero. -/
def residuePass (y : ∀ i, (F i)ˣ) (w : ∀ i, F i) : ℝ :=
  if ∀ i, (y i : F i) + w i ≠ 0 then 1 else 0

/-- The exact survival probability for a fixed displacement. -/
theorem residue_pass_product (w : ∀ i, F i) :
    (𝔼 y : ∀ i, (F i)ˣ, residuePass y w) =
      ∏ i, if w i = 0 then 1 else 1 - 1 / (Fintype.card (F i)ˣ : ℝ) := by
  unfold residuePass
  simp_rw [← Fintype.prod_boole]
  rw [residue_expect_prod (fun i (a : (F i)ˣ) =>
    if (a : F i) + w i ≠ 0 then (1 : ℝ) else 0)]
  simp_rw [residue_single]

/-- The total weight in the exponential sieve bound. -/
def residueH (F : ι → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (F i)] : ℝ :=
  ∑ i, 1 / (Fintype.card (F i)ˣ : ℝ)

/-- Weight of the coordinates which are unchanged by a displacement. -/
def residueLoss (w : ∀ i, F i) : ℝ :=
  ∑ i, (1 / (Fintype.card (F i)ˣ : ℝ)) * (if w i = 0 then 1 else 0)

theorem residue_pass_exp (w : ∀ i, F i) :
    (𝔼 y : ∀ i, (F i)ˣ, residuePass y w) ≤
        Real.exp (-residueH F + residueLoss w) := by
  rw [residue_pass_product]
  unfold residueH residueLoss
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro i _
    have h : (1 : ℝ) ≤ Fintype.card (F i)ˣ := by
      exact_mod_cast Fintype.card_pos (α := (F i)ˣ)
    split
    · exact zero_le_one
    · exact sub_nonneg.mpr (div_le_self zero_le_one h)
  · intro i _
    split_ifs with hw
    · simp
    · simpa only [mul_zero, zero_add, add_zero, sub_eq_add_neg, add_comm] using
        Real.add_one_le_exp (-(1 / (Fintype.card (F i)ˣ : ℝ)))

/-- A pointwise bound which is linear in the total weight of unchanged coordinates. -/
theorem residue_pass_linear (w : ∀ i, F i) (hH : 0 < residueH F) :
    (𝔼 y : ∀ i, (F i)ˣ, residuePass y w) ≤
      Real.exp (-residueH F / 2) + (2 / residueH F) * residueLoss w := by
  have hL : 0 ≤ residueLoss w := by
    unfold residueLoss
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (by split <;> simp)
  by_cases h : residueLoss w ≤ residueH F / 2
  · apply (residue_pass_exp w).trans
    exact (Real.exp_le_exp.mpr (by linarith : -residueH F + residueLoss w ≤
      -residueH F / 2)).trans (le_add_of_nonneg_right (by positivity))
  · have h1 : (1 : ℝ) ≤ (2 / residueH F) * residueLoss w := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hH]
      linarith
    have h2 : (𝔼 y : ∀ i, (F i)ˣ, residuePass y w) ≤ 1 := by
      apply Finset.expect_le Finset.univ_nonempty
      intro y _
      unfold residuePass
      split <;> simp
    exact h2.trans (h1.trans (le_add_of_nonneg_left (Real.exp_pos _).le))

/-- Only marginal collision probabilities are required. The coordinates of the
displacement may be correlated. -/
theorem residue_pass_average {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (w : Ω → ∀ i, F i) {M : ℝ} (hM : 0 < M)
    (hc : ∀ i, (𝔼 a, if w a i = 0 then (1 : ℝ) else 0) ≤ 1 / M) :
    (𝔼 y : ∀ i, (F i)ˣ, 𝔼 a, residuePass y (w a)) ≤
      Real.exp (-residueH F / 2) + 2 / M := by
  have h1 : (𝔼 a, residueLoss (w a)) ≤ residueH F * (1 / M) := by
    unfold residueLoss residueH
    rw [Finset.expect_sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_expect]
    exact mul_le_mul_of_nonneg_left (hc i) (by positivity)
  rw [Finset.expect_comm]
  by_cases hH : 0 < residueH F
  · apply le_trans (Finset.expect_le_expect fun a _ => residue_pass_linear (w a) hH)
    rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
    apply add_le_add le_rfl
    apply le_trans (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / residueH F))
    exact le_of_eq (by field_simp)
  · have he : (1 : ℝ) ≤ Real.exp (-residueH F / 2) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      linarith
    apply le_trans _ (he.trans (le_add_of_nonneg_right (by positivity)))
    apply Finset.expect_le Finset.univ_nonempty
    intro a _
    apply Finset.expect_le Finset.univ_nonempty
    intro y _
    unfold residuePass
    split <;> simp

end Coordinates

/-- Each fiber of a surjective homomorphism of finite groups has the same mass. -/
theorem residue_hom_uniform {G B : Type*} [Group G] [Group B] [Fintype G] [Fintype B]
    [DecidableEq B] (π : G →* B) (hπ : Function.Surjective π) (b : B) :
    (𝔼 u : G, if π u = b then (1 : ℝ) else 0) = 1 / (Fintype.card B : ℝ) := by
  have eq (c : B) :
      (𝔼 u : G, if π u = b then (1 : ℝ) else 0) =
        (𝔼 u : G, if π u = c then (1 : ℝ) else 0) := by
    obtain ⟨v, hv⟩ := hπ (c * b⁻¹)
    refine Fintype.expect_equiv (Equiv.mulLeft v) _ _ fun u => ?_
    change (if π u = b then (1 : ℝ) else 0) = if π (v * u) = c then 1 else 0
    rw [map_mul, hv, mul_assoc]
    have h : π u = b ↔ c * (b⁻¹ * π u) = c := by
      constructor
      · intro hu
        rw [hu, inv_mul_cancel, mul_one]
      · intro hu
        have h1 : b⁻¹ * π u = 1 := mul_left_cancel (hu.trans (mul_one c).symm)
        exact (inv_mul_eq_one.mp h1).symm
    simp only [← h]
  calc
    _ = 𝔼 c : B, 𝔼 u : G, if π u = c then (1 : ℝ) else 0 := by
      simp_rw [← eq]
      rw [Fintype.expect_const]
    _ = _ := by
      rw [Finset.expect_comm]
      have inner (u : G) :
          (𝔼 c : B, if π u = c then (1 : ℝ) else 0) = 1 / (Fintype.card B : ℝ) := by
        rw [Fintype.expect_eq_sum_div_card]
        simp
      simp_rw [inner]
      exact Fintype.expect_const _

/-- The difference of two independent uniform samples collides with the
reciprocal of the size of the quotient. -/
theorem residue_hom_collision {G B : Type*} [Group G] [Group B] [Fintype G] [Fintype B]
    [DecidableEq B] (π : G →* B) (hπ : Function.Surjective π) :
    (𝔼 a : G × G, if π a.1 = π a.2 then (1 : ℝ) else 0) =
      1 / (Fintype.card B : ℝ) := by
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  simp_rw [residue_hom_uniform π hπ]
  exact Fintype.expect_const _


/-- The exact probability that the image of a group difference vanishes. -/
theorem residue_image_collision {G K : Type*} [Group G] [Fintype G] [Field K]
    [DecidableEq K] (π : G →* Kˣ) (d : K) (hd : d ≠ 0) :
    (𝔼 a : G × G,
      if d * ((π a.1 : K) - (π a.2 : K)) = 0 then (1 : ℝ) else 0) =
      1 / (Nat.card π.range : ℝ) := by
  classical
  let : Finite π.range := Finite.of_surjective π.rangeRestrict π.rangeRestrict_surjective
  let : Fintype π.range := Fintype.ofFinite π.range
  rw [Nat.card_eq_fintype_card]
  have eq (a : G × G) :
      d * ((π a.1 : K) - (π a.2 : K)) = 0 ↔
          π.rangeRestrict a.1 = π.rangeRestrict a.2 := by
    rw [mul_eq_zero, or_iff_right hd, sub_eq_zero, Subtype.ext_iff]
    exact Units.val_injective.eq_iff
  simp_rw [eq]
  exact residue_hom_collision π.rangeRestrict π.rangeRestrict_surjective

/-- The coordinate images may come from the same finite group, with no
independence assumption on the different homomorphisms. -/
theorem residue_unit_pair_average {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [Group G] [Fintype G] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (π : ∀ i, G →* (F i)ˣ) (d : ∀ i, F i) (hd : ∀ i, d i ≠ 0)
    {M : ℝ} (hM : 0 < M) (hcard : ∀ i, M ≤ (Nat.card (π i).range : ℝ)) :
    (𝔼 y : ∀ i, (F i)ˣ, 𝔼 a : G × G,
      residuePass y (fun i => d i * ((π i a.1 : F i) - (π i a.2 : F i)))) ≤
        Real.exp (-residueH F / 2) + 2 / M := by
  apply residue_pass_average (fun (a : G × G) i =>
    d i * ((π i a.1 : F i) - (π i a.2 : F i))) hM
  intro i
  rw [residue_image_collision (π i) (d i) (hd i)]
  exact one_div_le_one_div_of_le hM (hcard i)

end

end Seven
end

-- FiberTransfer
section
open scoped BigOperators

namespace Seven

noncomputable section

section Transfer

variable {A Γ ι : Type*} [AddCommGroup A] [Fintype A]
    [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] [Fintype ι]

/-- A character on the residue group shifts a full frequency by pullback. -/
def fiberLift (π : A →+ Γ) (ξ : AddChar A ℂ) (χ : AddChar Γ ℂ) : AddChar A ℂ :=
  ξ + χ.compAddMonoidHom π

/-- The frequencies of one translated copy of the finite dual in the given event. -/
def fiberTest (π : A →+ Γ) (E : Finset (AddChar A ℂ)) (ξ : AddChar A ℂ) :
    Finset (AddChar Γ ℂ) :=
  Finset.univ.filter fun χ => fiberLift π ξ χ ∈ E

omit [Fintype A] [DecidableEq Γ] in
theorem fiber_test_mem (π : A →+ Γ) (E : Finset (AddChar A ℂ)) (ξ : AddChar A ℂ)
    (χ : AddChar Γ ℂ) : χ ∈ fiberTest π E ξ ↔ fiberLift π ξ χ ∈ E := by
  simp [fiberTest]

omit [Fintype A] [Fintype Γ] [DecidableEq Γ] in
theorem fiber_lift_shift (π : A →+ Γ) (ξ : AddChar A ℂ) (χ η : AddChar Γ ℂ) :
    fiberLift π (fiberLift π ξ η) (χ - η) = fiberLift π ξ χ := by
  have h : η.compAddMonoidHom π + (χ - η).compAddMonoidHom π =
      χ.compAddMonoidHom π := by
    ext x
    change (η + (χ - η)) (π x) = χ (π x)
    rw [add_sub_cancel]
  unfold fiberLift
  rw [add_assoc, h]

omit [DecidableEq Γ] in
theorem fiber_lift_average (π : A →+ Γ) (H : AddChar A ℂ → ℝ) :
    (𝔼 ξ, 𝔼 χ, H (fiberLift π ξ χ)) = 𝔼 ξ, H ξ := by
  rw [Finset.expect_comm]
  have h (χ : AddChar Γ ℂ) : (𝔼 ξ, H (fiberLift π ξ χ)) = 𝔼 ξ, H ξ :=
    Fintype.expect_equiv (Equiv.addRight (χ.compAddMonoidHom π)) _ _ fun _ => rfl
  simp_rw [h]
  exact Fintype.expect_const _

/-- Restrict a physical function to the affine residue class y. -/
def fiberPart (π : A →+ Γ) (b : Γ) (P : A → ℂ) (y : Γ) (x : A) : ℂ :=
  if π x + b = y then P x else 0

def fiberMass (π : A →+ Γ) (b : Γ) (P : A → ℂ) (y : Γ) : ℝ :=
  ∑ x, ‖fiberPart π b P y x‖ ^ 2

def fiberSlice (π : A →+ Γ) (b : Γ) (P : A → ℂ) (ξ : AddChar A ℂ) (y : Γ) : ℂ :=
  fiberFourier (fiberPart π b P y) ξ

omit [Fintype Γ] in
theorem fiber_slice_support (π : A →+ Γ) (b : Γ) (P : A → ℂ) (C : Finset Γ)
    (hP : ∀ x, π x + b ∉ C → P x = 0) (ξ : AddChar A ℂ) :
    ∀ y ∉ C, fiberSlice π b P ξ y = 0 := by
  intro y hy
  unfold fiberSlice fiberFourier
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases he : π x + b = y
  · subst y
    simp [fiberPart, hP x hy]
  · simp [fiberPart, he]

theorem fiber_slice_lift (π : A →+ Γ) (b : Γ) (P : A → ℂ)
    (ξ : AddChar A ℂ) (χ : AddChar Γ ℂ) :
    fiberFourier (fiberSlice π b P ξ) χ = χ b * fiberFourier P (fiberLift π ξ χ) := by
  unfold fiberSlice fiberFourier
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [fiberPart, ite_mul, fiberLift, AddChar.map_add_eq_mul]
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem fiber_slice_spectrum (π : A →+ Γ) (b : Γ) (P : A → ℂ)
    (E : Finset (AddChar A ℂ)) :
    (𝔼 ξ, 𝔼 χ, if χ ∈ fiberTest π E ξ then ‖fiberFourier (fiberSlice π b P ξ) χ‖ ^ 2
      else 0) = 𝔼 ξ, if ξ ∈ E then ‖fiberFourier P ξ‖ ^ 2 else 0 := by
  simp_rw [fiber_test_mem, fiber_slice_lift, norm_mul, AddChar.norm_apply, one_mul]
  exact fiber_lift_average π (fun ξ => if ξ ∈ E then ‖fiberFourier P ξ‖ ^ 2 else 0)

omit [Fintype Γ] in
theorem fiber_slice_mass (π : A →+ Γ) (b : Γ) (P : A → ℂ) (y : Γ) :
    (𝔼 ξ, ‖fiberSlice π b P ξ y‖ ^ 2) = fiberMass π b P y :=
  fiber_fourier_parseval (fiberPart π b P y)

/-- Transfer the packing estimate to full frequencies. Surjectivity of the
    residue map is unnecessary because the full frequency is also averaged. -/
theorem fiber_transfer_packing [Nonempty ι] (π : A →+ Γ)
    (b : Γ) (P : A → ℂ) (C : Finset Γ) (hP : ∀ x, π x + b ∉ C → P x = 0)
    (u : ι → Γ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (E : Finset (AddChar A ℂ)) (M : ℕ)
    (hpack : ∀ ξ, ∀ F ⊆ fiberTest π E ξ, fiberSeparated u ρ F → F.card ≤ M) :
    ρ ^ 2 * (𝔼 ξ, if ξ ∈ E then ‖fiberFourier P ξ‖ ^ 2 else 0) ≤
      (M : ℝ) * ∑ y ∈ C, fiberMass π b P y * fiberReturn u C y := by
  rw [← fiber_slice_spectrum π b P E, Finset.mul_expect]
  calc
    _ ≤ 𝔼 ξ, (M : ℝ) * ∑ y ∈ C, ‖fiberSlice π b P ξ y‖ ^ 2 * fiberReturn u C y := by
      refine Finset.expect_le_expect fun ξ _ => ?_
      exact fiber_fourier_of_packing_bound u (fiberSlice π b P ξ) C
        (fiber_slice_support π b P C hP ξ) hρ hρ' _ M (hpack ξ)
    _ = _ := by
      rw [← Finset.mul_expect, Finset.expect_sum_comm]
      simp_rw [← Finset.expect_mul, fiber_slice_mass]

omit [Fintype Γ] [Fintype A] [DecidableEq Γ] in
theorem fiber_lift_zero (π : A →+ Γ) (ξ : AddChar A ℂ) : fiberLift π ξ 0 = ξ := by
  ext x
  simp [fiberLift]

variable {κ : Type*} [Fintype κ]

/-- A finite set of coefficient choices gives the amplified event. The extra
    character η ensures that the event covers the full translated fiber. -/
def fiberExceptional (π : A →+ Γ) (l : κ → A) (M : ℕ) (a : ℝ)
    (ξ : AddChar A ℂ) : Prop :=
  ∃ η : AddChar Γ ℂ, ∃ T : Finset (AddChar Γ ℂ), T.card = M ∧
    ∃ ω : AddChar Γ ℂ → ℂ, (∀ χ, ω χ ∈ fiberPhases) ∧
      (M : ℝ) * a ≤ 2 * ‖𝔼 i, fiberLift π ξ η (l i) * fiberCombo T ω (π (l i))‖ ∧
      (M : ℝ) / 2 ≤ (𝔼 i, ‖fiberCombo T ω (π (l i))‖ ^ 2) ∧
      (𝔼 i, ‖fiberCombo T ω (π (l i))‖ ^ 2) ≤ 3 * (M : ℝ) / 2

omit [Fintype A] [Fintype Γ] [DecidableEq Γ] in
theorem fiber_multiplier_lift (π : A →+ Γ) (l : κ → A)
    (ξ : AddChar A ℂ) (χ : AddChar Γ ℂ) :
    fiberMultiplier l (fiberLift π ξ χ) = 𝔼 i, ξ (l i) * χ (π (l i)) := by
  simp [fiberMultiplier, fiberLift]

/-- The tested event is evaluated on the full dual. A single exceptional set
    contains all simultaneous amplifications, irrespective of its number of tests. -/
theorem fiber_transfer_amplify [Nonempty ι] [Nonempty κ] (π : A →+ Γ)
    (b : Γ) (P : A → ℂ) (C : Finset Γ) (hP : ∀ x, π x + b ∉ C → P x = 0)
    (u : ι → Γ) (l : κ → A) {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : 0 ≤ δ)
    (hcompare : ∀ χ, ‖fiberMultiplier (π ∘ l) χ‖ ≤ ‖fiberMultiplier u χ‖ + δ)
    (M : ℕ) (hM : 0 < M) (hsmall : (M : ℝ) * (ρ + δ) ≤ 1 / 2)
    (E B : Finset (AddChar A ℂ)) {a : ℝ} (ha : ∀ ξ ∈ E, a ≤ ‖fiberMultiplier l ξ‖)
    (hB : ∀ ξ, fiberExceptional π l M a ξ → ξ ∈ B) :
    ρ ^ 2 * (𝔼 ξ, if ξ ∈ E then ‖fiberFourier P ξ‖ ^ 2 else 0) ≤
      ρ ^ 2 * (𝔼 ξ, if ξ ∈ B then ‖fiberFourier P ξ‖ ^ 2 else 0) +
      ((M - 1 : ℕ) : ℝ) * ∑ y ∈ C, fiberMass π b P y * fiberReturn u C y := by
  let D := E \ B
  have hpoint (ξ : AddChar A ℂ) :
      ρ ^ 2 * (𝔼 χ, if χ ∈ fiberTest π D ξ then ‖fiberFourier (fiberSlice π b P ξ) χ‖ ^ 2
        else 0) ≤ ((M - 1 : ℕ) : ℝ) * ∑ y ∈ C,
          ‖fiberSlice π b P ξ y‖ ^ 2 * fiberReturn u C y := by
    have htest (χ : AddChar Γ ℂ) (hχ : χ ∈ fiberTest π D ξ) :
        a ≤ ‖𝔼 i, ξ (l i) * χ ((π ∘ l) i)‖ := by
      rw [Function.comp_def]
      change a ≤ ‖𝔼 i, ξ (l i) * χ (π (l i))‖
      rw [← fiber_multiplier_lift]
      exact ha _ (Finset.mem_sdiff.mp ((fiber_test_mem π D ξ χ).mp hχ)).1
    rcases fiber_fourier_amplify u (π ∘ l) (fun i => ξ (l i)) (fiberSlice π b P ξ)
        C (fiber_slice_support π b P C hP ξ) hρ hρ' hδ hcompare (fiberTest π D ξ)
        M hsmall htest with h | h
    · obtain ⟨T, hTE, hcard, _, ω, hω, hs, hv⟩ := h
      obtain ⟨χ, hχ⟩ := Finset.card_pos.mp (show 0 < T.card from hcard.symm ▸ hM)
      have hout := (Finset.mem_sdiff.mp ((fiber_test_mem π D ξ χ).mp (hTE hχ))).2
      exfalso
      apply hout
      apply hB
      refine ⟨0 - χ, T, hcard, ω, hω, ?_, hv⟩
      rw [fiber_lift_shift, fiber_lift_zero]
      exact hs
    · exact h
  have hav := Finset.expect_le_expect (s := Finset.univ) fun ξ _ => hpoint ξ
  rw [← Finset.mul_expect, fiber_slice_spectrum, ← Finset.mul_expect,
    Finset.expect_sum_comm] at hav
  simp_rw [← Finset.expect_mul, fiber_slice_mass] at hav
  refine le_trans ?_ (add_le_add le_rfl hav)
  rw [← mul_add, ← Finset.expect_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun ξ _ => ?_) (sq_nonneg _)
  by_cases hb : ξ ∈ B
  · by_cases he : ξ ∈ E
    · simp [D, hb, he]
    · simp [D, hb, he]
  · simp [D, hb]

end Transfer

section Residues

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [Group G] [Fintype G]
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

def fiberUnitVal (y : ∀ i, (F i)ˣ) : ∀ i, F i := fun i => y i

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
theorem fiber_unit_injective : Function.Injective (fiberUnitVal (F := F)) := by
  intro y z h
  funext i
  exact Units.ext (congrFun h i)

def fiberUnits (F : ι → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    [∀ i, DecidableEq (F i)] : Finset (∀ i, F i) :=
  Finset.univ.image fiberUnitVal

theorem fiber_units_mem (x : ∀ i, F i) : x ∈ fiberUnits F ↔ ∀ i, x i ≠ 0 := by
  constructor
  · intro h
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
    exact fun i => (y i).ne_zero
  · intro h
    exact Finset.mem_image.mpr ⟨fun i => Units.mk0 (x i) (h i), Finset.mem_univ _, rfl⟩

def fiberUnitLabel (π : ∀ i, G →* (F i)ˣ) (d : ∀ i, F i) (g : G) : ∀ i, F i :=
  fun i => d i * (π i g : F i)

theorem fiber_unit_average (π : ∀ i, G →* (F i)ˣ) (d : ∀ i, F i) (hd : ∀ i, d i ≠ 0)
    {B : ℝ} (hB : 0 < B) (hcard : ∀ i, B ≤ (Nat.card (π i).range : ℝ)) :
    (𝔼 y : ∀ i, (F i)ˣ, fiberReturn (fiberUnitLabel π d) (fiberUnits F) (fiberUnitVal y)) ≤
      Real.exp (-residueH F / 2) + 2 / B := by
  have h := residue_unit_pair_average π d hd hB hcard
  simp_rw [← Finset.univ_product_univ, Finset.expect_product, residuePass] at h
  simp_rw [fiberReturn, fiber_units_mem, Pi.add_apply, Pi.sub_apply, fiberUnitLabel,
    fiberUnitVal, ← mul_sub]
  exact h

theorem fiber_unit_weighted (π : ∀ i, G →* (F i)ˣ) (d : ∀ i, F i) (hd : ∀ i, d i ≠ 0)
    {B : ℝ} (hB : 0 < B) (hcard : ∀ i, B ≤ (Nat.card (π i).range : ℝ))
    (m : (∀ i, F i) → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hm : ∀ y ∈ fiberUnits F, m y ≤ W / Fintype.card (∀ i, (F i)ˣ)) :
    (∑ y ∈ fiberUnits F, m y * fiberReturn (fiberUnitLabel π d) (fiberUnits F) y) ≤
      W * (Real.exp (-residueH F / 2) + 2 / B) := by
  let R (y : ∀ i, F i) := fiberReturn (fiberUnitLabel π d) (fiberUnits F) y
  change (∑ y ∈ Finset.univ.image fiberUnitVal, m y * R y) ≤ _
  rw [Finset.sum_image fiber_unit_injective.injOn]
  calc
    _ ≤ ∑ y : ∀ i, (F i)ˣ, (W / Fintype.card (∀ i, (F i)ˣ)) * R (fiberUnitVal y) := by
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hm _
        ((fiber_units_mem _).mpr fun i => (y i).ne_zero)) ?_
      refine Finset.expect_nonneg fun i _ => Finset.expect_nonneg fun j _ => ?_
      split
      · exact zero_le_one
      · exact le_rfl
    _ = W * (𝔼 y : ∀ i, (F i)ˣ, R (fiberUnitVal y)) := by
      rw [← Finset.mul_sum, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div,
        mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (fiber_unit_average π d hd hB hcard) hW

/-- Finite Fourier transfer to a product of residue fields. The main loss
    depends on the sizes of the separate images, without any requirement that
    the multiplicative label map be onto the product. -/
theorem fiber_transfer_residues {A κ : Type*} [AddCommGroup A] [Fintype A]
    [Fintype κ] [Nonempty κ] (q : A →+ (∀ i, F i)) (b : ∀ i, F i) (P : A → ℂ)
    (hP : ∀ x, q x + b ∉ fiberUnits F → P x = 0)
    {W : ℝ} (hW : 0 ≤ W)
    (hm : ∀ y ∈ fiberUnits F, fiberMass q b P y ≤ W / Fintype.card (∀ i, (F i)ˣ))
    (π : ∀ i, G →* (F i)ˣ) (d : ∀ i, F i) (hd : ∀ i, d i ≠ 0)
    {B : ℝ} (hB : 0 < B) (hcard : ∀ i, B ≤ (Nat.card (π i).range : ℝ))
    (l : κ → A) {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : 0 ≤ δ)
    (hcompare : ∀ χ, ‖fiberMultiplier (q ∘ l) χ‖ ≤
        ‖fiberMultiplier (fiberUnitLabel π d) χ‖ + δ)
    (M : ℕ) (hM : 0 < M) (hsmall : (M : ℝ) * (ρ + δ) ≤ 1 / 2)
    (E Bad : Finset (AddChar A ℂ)) {a : ℝ} (ha : ∀ ξ ∈ E, a ≤ ‖fiberMultiplier l ξ‖)
    (hbad : ∀ ξ, fiberExceptional q l M a ξ → ξ ∈ Bad) :
    ρ ^ 2 * (𝔼 ξ, if ξ ∈ E then ‖fiberFourier P ξ‖ ^ 2 else 0) ≤
      ρ ^ 2 * (𝔼 ξ, if ξ ∈ Bad then ‖fiberFourier P ξ‖ ^ 2 else 0) +
      ((M - 1 : ℕ) : ℝ) * (W * (Real.exp (-residueH F / 2) + 2 / B)) := by
  refine (fiber_transfer_amplify q b P (fiberUnits F) hP (fiberUnitLabel π d)
    l hρ hρ' hδ hcompare M hM hsmall E Bad ha hbad).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (fiber_unit_weighted π d hd hB hcard _ hW hm) (Nat.cast_nonneg _))

end Residues

end

end Seven
end

-- FiberBox
section
open scoped BigOperators
open Filter

namespace Seven

noncomputable section

/-- Translating an interval changes an average by at most two boundary sums. -/
theorem fiber_interval_shift (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (n p : ℕ) :
    ‖(𝔼 i : Fin n, f (p + i.val)) - (𝔼 i : Fin n, f i.val)‖ ≤ 2 * (p : ℝ) / n := by
  have hs : (∑ i ∈ Finset.range n, f (p + i)) - (∑ i ∈ Finset.range n, f i) =
      (∑ i ∈ Finset.range p, f (n + i)) - (∑ i ∈ Finset.range p, f i) := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, ← Finset.sum_range_add, add_comm (∑ i ∈ Finset.range p, f (n + i)), ← Finset.sum_range_add, Nat.add_comm p n]
  have hnorm (k : ℕ) : ‖∑ i ∈ Finset.range p, f (k + i)‖ ≤ (p : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.range p)
      (f := fun i => ‖f (k + i)‖) (g := fun _ => (1 : ℝ)) (fun i _ => hf _)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    ← sub_div, norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Fin.sum_univ_eq_sum_range (fun i => f (p + i)) n, Fin.sum_univ_eq_sum_range f n,
    hs, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hnorm n) (by simpa using hnorm 0))

theorem fiber_rect_shift (f : ℕ → ℕ → ℂ) (hf : ∀ i j, ‖f i j‖ ≤ 1)
    (H K p q : ℕ) [NeZero H] [NeZero K] :
    ‖(𝔼 t : Fin H × Fin K, f (p + t.1.val) (q + t.2.val)) -
        (𝔼 t : Fin H × Fin K, f t.1.val t.2.val)‖ ≤
      2 * (p : ℝ) / H + 2 * (q : ℝ) / K := by
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (𝔼 i : Fin H, 𝔼 j : Fin K, f i.val (q + j.val)) _).trans (add_le_add ?_ ?_)
  · apply fiber_interval_shift (fun i => 𝔼 j : Fin K, f i (q + j.val)) _ H p
    intro i
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      (Finset.expect_le Finset.univ_nonempty (fun _ _ => hf _ _))
  · rw [← Finset.expect_sub_distrib]
    refine (RCLike.norm_expect_le (K := ℂ)).trans
      (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)
    exact fiber_interval_shift (f i.val) (hf i.val) K q

section Group

variable {G : Type*} [CommGroup G] [Fintype G]

def fiberBoxError (G : Type*) [Fintype G] (H K : ℕ) : ℝ :=
  2 * (Fintype.card G : ℝ) / H + 2 * (Fintype.card G : ℝ) / K

def fiberBox (g₀ g₁ g₂ : G) (H K : ℕ) (t : Fin H × Fin K) : G :=
  g₀ * g₁ ^ t.1.val * g₂ ^ t.2.val

theorem fiber_zpow_rep (g : G) (z : ℤ) :
    ∃ p : ℕ, p ≤ Fintype.card G ∧ g ^ p = g ^ z := by
  have hg : 0 < (Fintype.card G : ℤ) := by exact_mod_cast Fintype.card_pos
  refine ⟨(Int.emod z (Fintype.card G : ℤ)).toNat, ?_, ?_⟩
  · exact Int.toNat_le.mpr (Int.emod_lt_of_pos z hg).le
  · have he : ((Int.emod z (Fintype.card G : ℤ)).toNat : ℤ) =
        Int.emod z (Fintype.card G : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hg.ne')
    rw [← zpow_natCast, he]
    exact zpow_mod_card g z

theorem fiber_box_compare (g₀ g₁ g₂ : G)
    (hgen : ∀ g : G, ∃ a b : ℤ, g = g₁ ^ a * g₂ ^ b)
    (f : G → ℂ) (hf : ∀ g, ‖f g‖ ≤ 1) (H K : ℕ) [NeZero H] [NeZero K] :
    ‖(𝔼 t, f (fiberBox g₀ g₁ g₂ H K t)) - (𝔼 g, f g)‖ ≤ fiberBoxError G H K := by
  let V := fiberBox g₀ g₁ g₂ H K
  have hshift (g : G) :
      ‖(𝔼 t, f (V t * g)) - (𝔼 t, f (V t))‖ ≤ fiberBoxError G H K := by
    obtain ⟨a, b, rfl⟩ := hgen g
    obtain ⟨p, hp, ep⟩ := fiber_zpow_rep g₁ a
    obtain ⟨q, hq, eq⟩ := fiber_zpow_rep g₂ b
    have hmul (t : Fin H × Fin K) : V t * (g₁ ^ a * g₂ ^ b) =
        g₀ * g₁ ^ (p + t.1.val) * g₂ ^ (q + t.2.val) := by
      rw [pow_add, pow_add, ep, eq]
      unfold V fiberBox
      ac_rfl
    simp_rw [hmul]
    refine (fiber_rect_shift (fun i j => f (g₀ * g₁ ^ i * g₂ ^ j))
      (fun _ _ => hf _) H K p q).trans ?_
    unfold fiberBoxError
    exact add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp) zero_le_two) (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hq) zero_le_two) (Nat.cast_nonneg _))
  have hmean : (𝔼 g, 𝔼 t, f (V t * g)) = 𝔼 g, f g := by
    rw [Finset.expect_comm]
    have h (t : Fin H × Fin K) : (𝔼 g, f (V t * g)) = 𝔼 g, f g :=
      Fintype.expect_equiv (Equiv.mulLeft (V t)) _ _ fun _ => rfl
    simp_rw [h]
    exact Fintype.expect_const _
  have hsub : (𝔼 g, ((𝔼 t, f (V t * g)) - (𝔼 t, f (V t)))) =
      (𝔼 g, f g) - (𝔼 t, f (V t)) := by
    rw [Finset.expect_sub_distrib, hmean, Fintype.expect_const]
  rw [norm_sub_rev, ← hsub]
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le Finset.univ_nonempty (fun g _ => hshift g))

/-- This is the comparison used by the finite residue transfer. -/
theorem fiber_box_multipliers {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (g₀ g₁ g₂ : G) (hgen : ∀ g : G, ∃ a b : ℤ, g = g₁ ^ a * g₂ ^ b)
    (u : G → Γ) (H K : ℕ) [NeZero H] [NeZero K] (χ : AddChar Γ ℂ) :
    ‖fiberMultiplier (u ∘ fiberBox g₀ g₁ g₂ H K) χ‖ ≤
      ‖fiberMultiplier u χ‖ + fiberBoxError G H K := by
  have h := fiber_box_compare g₀ g₁ g₂ hgen (fun g => χ (u g))
    (fun _ => (χ.norm_apply _).le) H K
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans h)

omit [Fintype G] in
/-- Images of the two basis elements generate every quotient of the unit lattice. -/
theorem fiber_box_generators (σ : Multiplicative (ℤ × ℤ) →* G) (hσ : Function.Surjective σ) :
    ∀ g : G, ∃ a b : ℤ,
      g = σ (Multiplicative.ofAdd (1, 0)) ^ a * σ (Multiplicative.ofAdd (0, 1)) ^ b := by
  intro g
  obtain ⟨x, rfl⟩ := hσ g
  refine ⟨x.toAdd.1, x.toAdd.2, ?_⟩
  rw [← map_zpow σ, ← map_zpow σ, ← map_mul σ]
  apply congrArg σ
  apply Multiplicative.toAdd.injective
  ext <;> simp

theorem fiber_box_from_lattice {A Γ : Type*} [AddCommGroup A]
    [AddCommGroup Γ] [Fintype Γ] (π : A →+ Γ) (u : G → Γ)
    (σ : Multiplicative (ℤ × ℤ) →* G) (hσ : Function.Surjective σ) (g₀ : G)
    (H K : ℕ) [NeZero H] [NeZero K] (l : Fin H × Fin K → A)
    (hl : ∀ t, π (l t) =
        u (g₀ * σ (Multiplicative.ofAdd ((t.1.val : ℤ), (t.2.val : ℤ)))))
    (χ : AddChar Γ ℂ) :
    ‖fiberMultiplier (π ∘ l) χ‖ ≤ ‖fiberMultiplier u χ‖ + fiberBoxError G H K := by
  let e₁ := Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)
  let e₂ := Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)
  have hbox : π ∘ l = u ∘ fiberBox g₀ (σ e₁) (σ e₂) H K := by
    funext t
    rw [Function.comp_apply, hl, Function.comp_apply, fiberBox, mul_assoc, ← map_pow σ,
      ← map_pow σ, ← map_mul σ]
    apply congrArg u
    apply congrArg (g₀ * ·)
    apply congrArg σ
    apply Multiplicative.toAdd.injective
    ext <;> simp [e₁, e₂]
  rw [hbox]
  exact fiber_box_multipliers g₀ (σ e₁) (σ e₂) (fiber_box_generators σ hσ) u H K χ

theorem fiber_box_error_nonneg (G : Type*) [Fintype G] (H K : ℕ) :
    0 ≤ fiberBoxError G H K := by
  unfold fiberBoxError
  positivity

theorem fiber_box_error_tendsto (G : Type*) [Fintype G] {α : Type*} {l : Filter α}
    {H K : α → ℕ} (hH : Tendsto H l atTop) (hK : Tendsto K l atTop) :
    Tendsto (fun t => fiberBoxError G (H t) (K t)) l (nhds 0) := by
  have ht (n : α → ℕ) (hn : Tendsto n l atTop) :
      Tendsto (fun t => 2 * (Fintype.card G : ℝ) / (n t : ℝ)) l (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  simpa only [fiberBoxError, zero_add] using (ht H hH).add (ht K hK)

theorem fiber_box_error_eventually (G : Type*) [Fintype G] {α : Type*} {l : Filter α}
    {H K : α → ℕ} (hH : Tendsto H l atTop) (hK : Tendsto K l atTop)
    (M : ℕ) {ρ : ℝ} (hρ : (M : ℝ) * ρ < 1 / 2) :
    ∀ᶠ t in l, (M : ℝ) * (ρ + fiberBoxError G (H t) (K t)) ≤ 1 / 2 := by
  have ht : Tendsto (fun t => (M : ℝ) * (ρ + fiberBoxError G (H t) (K t))) l
      (nhds ((M : ℝ) * ρ)) := by
    simpa only [add_zero] using (fiber_box_error_tendsto G hH hK).const_add ρ
      |>.const_mul (M : ℝ)
  exact (ht.eventually (gt_mem_nhds hρ)).mono (fun _ h => le_of_lt h)

theorem fiber_box_error_square (G : Type*) [Fintype G] (n : ℕ) :
    fiberBoxError G n n = 4 * (Fintype.card G : ℝ) / n := by
  rw [fiberBoxError, ← add_div]
  ring

/-- In the residue transfer it suffices that the experimental labels reduce to a
    translated rectangular box of the unit lattice in the fixed finite quotient. -/
theorem fiber_box_transfer {A ι : Type*} [AddCommGroup A] [Fintype A]
    [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (q : A →+ (∀ i, F i)) (b : ∀ i, F i) (P : A → ℂ)
    (hP : ∀ x, q x + b ∉ fiberUnits F → P x = 0)
    {W : ℝ} (hW : 0 ≤ W)
    (hm : ∀ y ∈ fiberUnits F, fiberMass q b P y ≤ W / Fintype.card (∀ i, (F i)ˣ))
    (π : ∀ i, G →* (F i)ˣ) (d : ∀ i, F i) (hd : ∀ i, d i ≠ 0)
    {B : ℝ} (hB : 0 < B) (hcard : ∀ i, B ≤ (Nat.card (π i).range : ℝ))
    (σ : Multiplicative (ℤ × ℤ) →* G) (hσ : Function.Surjective σ) (g₀ : G)
    (H K : ℕ) [NeZero H] [NeZero K] (l : Fin H × Fin K → A)
    (hl : ∀ t, q (l t) = fiberUnitLabel π d
        (g₀ * σ (Multiplicative.ofAdd ((t.1.val : ℤ), (t.2.val : ℤ)))))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (M : ℕ) (hM : 0 < M) (hsmall : (M : ℝ) * (ρ + fiberBoxError G H K) ≤ 1 / 2)
    (E Bad : Finset (AddChar A ℂ)) {a : ℝ} (ha : ∀ ξ ∈ E, a ≤ ‖fiberMultiplier l ξ‖)
    (hbad : ∀ ξ, fiberExceptional q l M a ξ → ξ ∈ Bad) :
    ρ ^ 2 * (𝔼 ξ, if ξ ∈ E then ‖fiberFourier P ξ‖ ^ 2 else 0) ≤
      ρ ^ 2 * (𝔼 ξ, if ξ ∈ Bad then ‖fiberFourier P ξ‖ ^ 2 else 0) +
      ((M - 1 : ℕ) : ℝ) * (W * (Real.exp (-residueH F / 2) + 2 / B)) :=
  fiber_transfer_residues q b P hP hW hm π d hd hB hcard l hρ hρ'
    (fiber_box_error_nonneg G H K) (fiber_box_from_lattice q (fiberUnitLabel π d)
      σ hσ g₀ H K l hl) M hM hsmall E Bad ha hbad

end Group

end

end Seven
end

-- FiberTable
section
open scoped Classical BigOperators
namespace Seven
noncomputable section

variable {Γ ι A κ : Type*} [AddCommGroup Γ] [Fintype Γ]
    [AddCommGroup A] [Fintype A] [Fintype κ]

/-- The indexing type depends only on the fixed finite residue group. -/
abbrev FiberRow (Γ : Type*) [AddCommGroup Γ] :=
  AddChar Γ ℂ × Finset (AddChar Γ ℂ) × (AddChar Γ ℂ → ↥fiberPhases)

def fiberRowValue (r : FiberRow Γ) (x : Γ) : ℂ :=
  r.1 x * fiberCombo r.2.1 (fun χ => (r.2.2 χ).val) x

def fiberRowCoeff (M : ℕ) (y : ι → Γ) (r : FiberRow Γ) (i : ι) : ℂ :=
  fiberRowValue r (y i) / Real.sqrt M

def fiberRows (s : Finset ι) (y : ι → Γ) (M : ℕ) : Finset (FiberRow Γ) :=
  Finset.univ.filter fun r => r.2.1.card = M ∧
    (∑ i ∈ s, ‖fiberRowCoeff M y r i‖^2) ≤ 3 * s.card / 2

lemma fiber_rows_card (s : Finset ι) (y : ι → Γ) (M : ℕ) :
    (fiberRows s y M).card ≤ Fintype.card (FiberRow Γ) := Finset.card_le_univ _

lemma fiber_row_energy {s : Finset ι} {y : ι → Γ} {M : ℕ} {r : FiberRow Γ}
    (hr : r ∈ fiberRows s y M) :
    (∑ i ∈ s, ‖fiberRowCoeff M y r i‖^2) ≤ 3 * s.card / 2 :=
  (Finset.mem_filter.mp hr).2.2

lemma fiber_row_bound {s : Finset ι} {y : ι → Γ} {M : ℕ} (hM : 0 < M)
    {r : FiberRow Γ} (hr : r ∈ fiberRows s y M) (i : ι) :
    ‖fiberRowCoeff M y r i‖ ≤ Real.sqrt M := by
  have he := (Finset.mem_filter.mp hr).2.1
  rw [fiberRowCoeff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (by positivity), ← sq, Real.sq_sqrt (Nat.cast_nonneg _), fiberRowValue, norm_mul,
    AddChar.norm_apply, one_mul, fiberCombo]
  refine (norm_sum_le _ _).trans ?_
  simp [AddChar.norm_apply, fiber_phase_norm (r.2.2 _).property, he]

lemma fiber_sum_reindex {R : Type*} [AddCommMonoid R] {s : Finset ι} (e : κ ≃ ↥s)
    (u : ι → R) : (∑ i, u (e i)) = ∑ i ∈ s, u i := by
  rw [← Finset.sum_coe_sort s]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

omit [Fintype A] in
/-- Every exceptional frequency is detected by one fixed table of rows,
with normalization by the square root of the number of phases. -/
theorem fiber_exceptional_table {s : Finset ι} (e : κ ≃ ↥s)
    (π : A →+ Γ) (x : ι → A) (y : ι → Γ) (hy : ∀ i ∈ s, π (x i) = y i)
    {M : ℕ} (hM : 0 < M) {a : ℝ} {ξ : AddChar A ℂ} [Nonempty κ]
    (hx : fiberExceptional π (fun i => x (e i)) M a ξ) :
    ∃ r ∈ fiberRows s y M,
      Real.sqrt M * a / 2 * s.card ≤ ‖∑ i ∈ s, fiberRowCoeff M y r i * ξ (x i)‖ := by
  obtain ⟨η, T, hT, ω, hω, hbig, -, henergy⟩ := hx
  let r : FiberRow Γ := (η, T, fun χ => ⟨ω χ, hω χ⟩)
  have hcard : Fintype.card κ = s.card := (Fintype.card_congr e).trans (Fintype.card_coe _)
  have hpos : (0:ℝ) < s.card := by rw [← hcard]; positivity
  have hμ : (0:ℝ) < M := by positivity
  have hs := Real.sqrt_pos.mpr hμ
  have hs2 := Real.sq_sqrt hμ.le
  have hsq (i : κ) :
      ‖fiberRowCoeff M y r (e i)‖ ^ 2 = ‖fiberCombo T ω (π (x (e i)))‖ ^ 2 / M := by
    rw [fiberRowCoeff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.le,
      div_pow, hs2, fiberRowValue, norm_mul, AddChar.norm_apply, one_mul, hy _ (e i).property]
  refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, ?_⟩, ?_⟩
  · rw [← fiber_sum_reindex e]
    simp_rw [hsq]
    rw [← Finset.sum_div, div_le_iff₀ hμ]
    rw [Fintype.expect_eq_sum_div_card, hcard, div_le_iff₀ hpos] at henergy
    linarith only [henergy]
  · have hu (i : κ) :
        fiberRowCoeff M y r (e i) * ξ (x (e i)) =
          (fiberLift π ξ η (x (e i)) * fiberCombo T ω (π (x (e i)))) / Real.sqrt M := by
      rw [fiberRowCoeff, fiberRowValue, hy _ (e i).property, fiberLift,
        AddChar.add_apply, AddChar.compAddMonoidHom_apply, div_mul_eq_mul_div, hy _ (e i).property]
      change (η _ * fiberCombo T ω _ * ξ _) / _ = _
      ring
    rw [← fiber_sum_reindex e]
    simp_rw [hu]
    rw [← Finset.sum_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.le,
      le_div_iff₀ hs]
    rw [Fintype.expect_eq_sum_div_card, hcard, norm_div, Complex.norm_natCast, ← mul_div_assoc,
      le_div_iff₀ hpos] at hbig
    rw [show Real.sqrt M * a / 2 * s.card * Real.sqrt M =
        (Real.sqrt M)^2 * a * s.card / 2 by ring, hs2]
    linarith only [hbig]


/-- The event tested by the auxiliary sieve is the union over the entire table. -/
def fiberTableEvent (s : Finset ι) (x : ι → A) (y : ι → Γ) (M : ℕ) (τ : ℝ) :
    Finset (AddChar A ℂ) :=
  Finset.univ.filter fun ξ => ∃ r ∈ fiberRows s y M,
    τ ≤ ‖∑ i ∈ s, fiberRowCoeff M y r i * ξ (x i)‖

def fiberWeight (P : A → ℂ) (E : Finset (AddChar A ℂ)) : ℝ :=
  𝔼 ξ, if ξ ∈ E then ‖fiberFourier P ξ‖ ^ 2 else 0

lemma fiber_weight_nonneg (P : A → ℂ) (E : Finset (AddChar A ℂ)) :
    0 ≤ fiberWeight P E :=
  Finset.expect_nonneg fun _ _ => by split <;> positivity

variable {I G : Type*} [Fintype I] [DecidableEq I] [Group G] [Fintype G]
    {F : I → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

theorem fiber_transfer_table [Nonempty κ] {s : Finset ι} (e : κ ≃ ↥s)
    (q : A →+ (∀ i, F i)) (b : ∀ i, F i) (P : A → ℂ)
    (hP : ∀ x, q x + b ∉ fiberUnits F → P x = 0)
    {W : ℝ} (hW : 0 ≤ W)
    (hm : ∀ y ∈ fiberUnits F, fiberMass q b P y ≤ W / Fintype.card (∀ i, (F i)ˣ))
    (π : ∀ i, G →* (F i)ˣ) (d : ∀ i, F i) (hd : ∀ i, d i ≠ 0)
    {B : ℝ} (hB : 0 < B) (hcard : ∀ i, B ≤ (Nat.card (π i).range : ℝ))
    (x : ι → A) (y : ι → ∀ i, F i) (hy : ∀ i ∈ s, q (x i) = y i)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : 0 ≤ δ)
    (hcompare : ∀ χ, ‖fiberMultiplier (q ∘ fun i => x (e i)) χ‖ ≤
        ‖fiberMultiplier (fiberUnitLabel π d) χ‖ + δ)
    (M : ℕ) (hM : 0 < M) (hsmall : (M : ℝ) * (ρ + δ) ≤ 1 / 2)
    (E : Finset (AddChar A ℂ)) {a τ : ℝ}
    (ha : ∀ ξ ∈ E, a ≤ ‖fiberMultiplier (fun i => x (e i)) ξ‖)
    (hτ : τ ≤ Real.sqrt M * a / 2 * s.card) :
    ρ ^ 2 * fiberWeight P E ≤ ρ ^ 2 * fiberWeight P (fiberTableEvent s x y M τ) +
      ((M - 1 : ℕ) : ℝ) * (W * (Real.exp (-residueH F / 2) + 2 / B)) := by
  refine fiber_transfer_residues q b P hP hW hm π d hd hB hcard _ hρ hρ' hδ hcompare M hM
    hsmall E _ ha ?_
  intro ξ hξ
  obtain ⟨r,hr,hle⟩ := fiber_exceptional_table e q x y hy hM hξ
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, hτ.trans hle⟩

end
end Seven
end

