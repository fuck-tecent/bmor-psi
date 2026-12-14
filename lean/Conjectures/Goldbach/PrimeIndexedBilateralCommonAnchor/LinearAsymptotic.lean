import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LinearInverse

open Finset Filter

namespace BilateralAnchor.Linear

def Poly (f : ℕ → ℕ) : Prop :=
  ∃ a : ℕ, ∀ᶠ n : ℕ in atTop, (f n:ℝ) ≤ (Real.log n)^a

theorem log_grows : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

namespace Poly

variable {f g : ℕ → ℕ}

theorem const (c : ℕ) : Poly (fun _ => c) := by
  refine ⟨1,?_⟩
  simpa only [pow_one] using log_grows.eventually_ge_atTop (c:ℝ)

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with n hn hn'
  rw [Nat.cast_mul,pow_add]
  exact mul_le_mul hn hn' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hn)

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1,?_⟩
  filter_upwards [ha,hb,log_grows.eventually_ge_atTop 2] with n hn hn' hl
  have hl' : 1 ≤ Real.log n := one_le_two.trans hl
  have h₁ := hn.trans (pow_le_pow_right₀ hl' (Nat.le_add_right a b))
  have h₂ := hn'.trans (pow_le_pow_right₀ hl' (Nat.le_add_left b a))
  rw [Nat.cast_add,pow_succ]
  change 2 ≤ Real.log n at hl
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hl (pow_nonneg (zero_le_one.trans hl') (a+b))]

theorem pow (hf : Poly f) (k : ℕ) : Poly (fun n => f n ^ k) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a*k,?_⟩
  filter_upwards [ha] with n hn
  rw [Nat.cast_pow,pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hn _

theorem sum (k : ℕ) (F : ℕ → ℕ → ℕ) (hf : ∀ i, Poly (F i)) :
    Poly (fun n => ∑ i ∈ range k, F i n) := by
  induction k with
  | zero => simp only [range_zero,sum_empty]; exact const _
  | succ k ih => simp only [sum_range_succ]; exact ih.add (hf k)

theorem gap (hf : Poly f) : Poly (fun n => Linear.gap (f n)) :=
  (const 128).mul (hf.pow 2)

theorem budget (hf : Poly f) (J : ℕ) : Poly (fun n => Linear.budget (f n) J) :=
  let h := (const 4).mul hf
  h.mul (h.gap.pow _)

theorem cost (hf : Poly f) (hg : Poly g) : Poly (fun n => Linear.cost (f n) (g n)) :=
  ((const 40000).mul (hf.pow 2)).mul (hg.gap.pow 2)

theorem entry (hf : Poly f) (J k : ℕ) : Poly (fun n => Linear.entry (f n) J k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact (const 16).mul ((ih.budget J).pow 4)

theorem initial (hf : Poly f) : Poly (fun n => Linear.initial (f n)) :=
  (const 4).mul (hf.pow 7)

theorem pathLoss (hf : Poly f) (k : ℕ) : Poly (fun n => Linear.pathLoss (f n) k) :=
  ((const 2).mul (hf.pow (k+1))).pow k

theorem inverseLoss (hf : Poly f) (hg : Poly g) (k : ℕ) :
    Poly (fun n => Linear.inverseLoss (f n) (g n) k) :=
  ((hg.pathLoss k).mul (((const 4).mul (hf.pow 2)).mul (const (2^k)))).mul hf

theorem ceiling (a : ℕ) : Poly (fun n => ⌈(Real.log n)^a⌉₊) := by
  refine ⟨a+1,?_⟩
  filter_upwards [log_grows.eventually_ge_atTop 2] with n hl
  change 2 ≤ Real.log n at hl
  have hq : 1 ≤ (Real.log n)^a := one_le_pow₀ (one_le_two.trans hl)
  rw [pow_succ]
  exact (Nat.ceil_lt_add_one (zero_le_one.trans hq)).le.trans
    (by nlinarith only [hq,hl])

end Poly
end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

def capacity (C J k : ℕ) := C + ∑ i ∈ range k,
  (budget (entry (initial C) J i) J +
    cost (budget (entry (initial C) J i) J) (density (entry (initial C) J i)))

def factor (W k : ℕ) := 32 * W^9 * (4*W)^k

theorem Poly.capacity {f : ℕ → ℕ} (hf : Poly f) (J k : ℕ) :
    Poly (fun n => Linear.capacity (f n) J k) := by
  apply hf.add
  apply Poly.sum
  intro i
  have h := hf.initial.entry J i
  exact (h.budget J).add ((h.budget J).cost ((Poly.const 4).mul h))

theorem Poly.factor {f : ℕ → ℕ} (hf : Poly f) (k : ℕ) :
    Poly (fun n => Linear.factor (f n) k) :=
  ((Poly.const 32).mul (hf.pow 9)).mul (((Poly.const 4).mul hf).pow k)

structure Room (C J k W : ℕ) : Prop where
  pos : 0 < C
  cap : capacity C J k ≤ W

namespace Room

variable {C M H J k W : ℕ}

theorem basic (h : Room C J k W) : C ≤ W :=
  (Nat.le_add_right _ _).trans h.cap

theorem large (h : Room C J k W) : 1 ≤ W := h.pos.trans_le h.basic

theorem controls (h : Room C J k W) {i : ℕ} (hi : i < k) :
    budget (entry (initial C) J i) J ≤ W ∧
    cost (budget (entry (initial C) J i) J) (density (entry (initial C) J i)) ≤ W := by
  have hc := h.cap
  unfold capacity at hc
  have h₀ := (single_le_sum (f := fun t =>
    budget (entry (initial C) J t) J +
      cost (budget (entry (initial C) J t) J) (density (entry (initial C) J t)))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hi))
  omega

theorem positive (h : Room C J k W) (i : ℕ) : 1 ≤ entry (initial C) J i := by
  induction i with
  | zero =>
    have := h.pos
    change 0 < 4*C^7
    positivity
  | succ i ih =>
    have hd : 1 ≤ density (entry (initial C) J i) := by unfold density; omega
    have hb := (gap_pos hd).trans_le (budget_ge _ J ih).1
    change 0 < 16*(budget (entry (initial C) J i) J)^4
    positivity

theorem errors (h : Room C J k W) (hm : 0 < M) (hh : 0 < H) (i : ℕ) (hi : i ≤ k) :
    0 ≤ tolerance M (initial C) J (radius C M H) i ∧
    (2*M:ℝ)^i * tolerance M (initial C) J (radius C M H) i ≤
      (4*W:ℝ)^i * radius C M H := by
  induction i with
  | zero =>
    simp only [tolerance, pow_zero,one_mul,le_refl,and_true]
    unfold radius
    positivity
  | succ i ih =>
    obtain ⟨hz,hu⟩ := ih (by omega)
    let d := entry (initial C) J i
    have hc : (cost (budget d J) (density d):ℝ) ≤ W :=
      by exact_mod_cast (h.controls hi).2
    rw [tolerance]
    unfold precisionGain
    refine ⟨by positivity,?_⟩
    calc
      _ = 4 * (cost (budget d J) (density d):ℝ) *
          ((2*M:ℝ)^i * tolerance M (initial C) J (radius C M H) i) := by
        unfold d
        rw [pow_succ]
        field_simp
        ring
      _ ≤ 4 * (W:ℝ) * ((4*W:ℝ)^i * radius C M H) := by gcongr
      _ = _ := by ring

theorem accuracy_bound (h : Room C J k W) (hm : 0 < M) (hh : 0 < H) (i : ℕ)
    (hi : i < k) :
    (2*M:ℝ)^i * accuracy M (initial C) J (radius C M H) i ≤ (factor W k:ℝ)/H := by
  obtain ⟨hz,hu⟩ := h.errors hm hh i hi.le
  have hc := h.controls hi
  let d := entry (initial C) J i
  have hc' : (cost (budget d J) (density d):ℝ) ≤ W := by exact_mod_cast hc.2
  have hw : 1 ≤ (W:ℝ) := by exact_mod_cast h.large
  have hc₀ : (C:ℝ) ≤ W := by exact_mod_cast h.basic
  have hw' : (4*W:ℝ)^i ≤ (4*W:ℝ)^k := pow_le_pow_right₀ (by linarith only [hw]) hi.le
  unfold accuracy precisionGain
  calc
    _ = (cost (budget d J) (density d):ℝ) * ((2*M:ℝ)^i *
        tolerance M (initial C) J (radius C M H) i) / M := by unfold d; ring
    _ ≤ (W:ℝ) * ((4*W:ℝ)^i * radius C M H) / M := by gcongr
    _ ≤ (W:ℝ) * ((4*W:ℝ)^k * (32*(W:ℝ)^8*M/H)) / M := by
      unfold radius
      gcongr
    _ = _ := by unfold factor; push_cast; field_simp

end Room
end BilateralAnchor.Linear

namespace BilateralAnchor.Linear

def divisorBound (W : ℕ) := 4*W*W

def finalError (W k : ℕ) := (2*divisorBound W)^k * factor W k

theorem Poly.divisorBound {f : ℕ → ℕ} (hf : Poly f) :
    Poly (fun n => Linear.divisorBound (f n)) :=
  ((Poly.const 4).mul hf).mul hf

theorem Poly.finalError {f : ℕ → ℕ} (hf : Poly f) (k : ℕ) :
    Poly (fun n => Linear.finalError (f n) k) :=
  (((Poly.const 2).mul hf.divisorBound).pow k).mul (hf.factor k)

theorem finalError_eq (W k H : ℕ) :
    inverseError (divisorBound W) k ((factor W k:ℝ)/H) = (finalError W k:ℝ)/H := by
  unfold inverseError finalError
  push_cast
  ring

namespace Room

variable {C M H J k W : ℕ}

theorem initial_radius (h : Room C J k W)
    (hs : (factor W k:ℝ)*M/H ≤ 1) : radius C M H ≤ 1 := by
  have hc := h.basic
  have hw := h.large
  have hb : 32*C^8 ≤ factor W k := by
    unfold factor
    refine (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hc 8).trans
      (Nat.pow_le_pow_right hw (by decide : 8 ≤ 9)))).trans ?_
    exact Nat.le_mul_of_pos_right _ (by positivity)
  unfold radius
  have h₀ : 32*(C:ℝ)^8 ≤ factor W k := by exact_mod_cast hb
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (by positivity))
    (by positivity)).trans hs

theorem iterations (h : Room C J k W)
    (hm : 0 < M) (hh : 0 < H) (hM : 3*W ≤ M) (hW : 1+Real.log (2*M) ≤ W)
    (hs : (factor W k:ℝ)*M/H ≤ 1) (hj : (M:ℝ)*((factor W k:ℝ)*M/H)^J ≤ 1) :
    Iterations M (initial C) J (divisorBound W) k (radius C M H) ((factor W k:ℝ)/H) := by
  have hw := h.large
  refine ⟨by unfold divisorBound; positivity,by positivity,?_,?_,?_,h.accuracy_bound hm hh⟩
  · intro i hi
    have hd := h.controls hi
    have he := (h.errors hm hh i hi.le).1
    have hs' := h.accuracy_bound hm hh i hi
    let R := precisionGain (entry (initial C) J i) J (tolerance M (initial C) J (radius C M H) i)
    have hr : 0 ≤ R := by unfold R precisionGain; positivity
    have hb : R ≤ (factor W k:ℝ)*M/H := by
      have hm₀ : (1:ℝ) ≤ M := by exact_mod_cast hm
      have hl : 1 ≤ (2*M:ℝ)^i := one_le_pow₀ (by linarith only [hm₀])
      have ha := (le_mul_of_one_le_left (by positivity : 0 ≤ R/M) hl).trans hs'
      rw [div_le_iff₀ (by positivity : 0 < (M:ℝ))] at ha
      exact ha.trans_eq (by ring)
    refine ⟨h.positive _,(Nat.mul_le_mul_left _ hd.1).trans hM,
      hd.2.trans (by omega),he,hb.trans hs,?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hb J) (Nat.cast_nonneg _)).trans hj
  · intro i hi
    exact (h.controls hi).1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  · intro i hi
    have hd := (h.controls hi).1
    have hn : 0 ≤ 1 + Real.log (2*M) := by
      have hm₀ : (1:ℝ) ≤ M := by exact_mod_cast hm
      exact add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hm₀]))
    unfold divisorBound
    push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by norm_num))
      hW hn (by positivity)

end Room
end BilateralAnchor.Linear

open Filter

namespace BilateralAnchor.Linear

noncomputable def height (N : ℕ) := ⌊Real.rpow (N:ℝ) (1/10:ℝ)⌋₊

noncomputable def radix (N : ℕ) := (N:ℝ)^(1/10000:ℝ)

theorem radix_grows : Tendsto radix atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10000)).comp tendsto_natCast_atTop_atTop

theorem Poly.radix_bound {f : ℕ → ℕ} (hf : Poly f) :
    ∀ᶠ n : ℕ in atTop, (f n:ℝ) ≤ radix n := by
  obtain ⟨a,ha⟩ := hf
  have h := (isLittleO_log_rpow_rpow_atTop (a:ℝ)
    (by norm_num : (0:ℝ) < 1/10000)).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [ha,tendsto_natCast_atTop_atTop.eventually h] with n hn hh
  change ‖(Real.log n)^(a:ℝ)‖ ≤ 1*‖radix n‖ at hh
  rw [Real.rpow_natCast, one_mul, Real.norm_of_nonneg
    (by unfold radix; positivity : 0 ≤ radix n)] at hh
  exact hn.trans ((le_abs_self _).trans hh)

structure Scales (N M : ℕ) : Prop where
  two : 2 ≤ radix N
  size : (N:ℝ) = (radix N)^10000
  small : (radix N)^4 ≤ M
  large : (M:ℝ) ≤ (radix N)^996
  high : (radix N)^999 ≤ height N

private theorem floor_pow_lower (x : ℝ) (k : ℕ) (hx : 2 ≤ x) :
    x^k ≤ (⌊x^(k+1)⌋₊:ℝ) := by
  have h₁ := Nat.lt_floor_add_one (x^(k+1))
  have h₂ : x^k*2 ≤ x^(k+1) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hx (pow_nonneg (zero_le_two.trans hx) _)
  have h₃ : 1 ≤ x^k := one_le_pow₀ (one_le_two.trans hx)
  linarith only [h₁,h₂,h₃]

theorem scales (N M : ℕ) (ht : 2 ≤ radix N) (hl : (N:ℝ)^(1/2000:ℝ)/2 ≤ M)
    (hu : (M:ℝ) ≤ 2*(N:ℝ)^(199/2000:ℝ)) : Scales N M := by
  have rt : 1 ≤ radix N := one_le_two.trans ht
  have h₀ : 0 ≤ radix N := zero_le_one.trans rt
  have h₁ : (radix N)^5 = (N:ℝ)^(1/2000:ℝ) := by
    unfold radix
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have h₂ : (radix N)^995 = (N:ℝ)^(199/2000:ℝ) := by
    unfold radix
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have h₃ : (radix N)^1000 = (N:ℝ)^(1/10:ℝ) := by
    unfold radix
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  refine ⟨ht,?_,?_,?_,?_⟩
  · unfold radix
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  · rw [← h₁] at hl
    refine le_trans ?_ hl
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),pow_succ (radix N) 4]
    exact mul_le_mul_of_nonneg_left ht (pow_nonneg h₀ _)
  · rw [← h₂] at hu
    refine hu.trans ?_
    rw [pow_succ' (radix N) 995]
    exact mul_le_mul_of_nonneg_right ht (pow_nonneg h₀ _)
  · change (radix N)^999 ≤ (⌊(N:ℝ)^(1/10:ℝ)⌋₊:ℝ)
    rw [← h₃]
    exact floor_pow_lower (radix N) 999 ht

namespace Scales

variable {N M : ℕ}

theorem one (h : Scales N M) : 1 ≤ radix N := one_le_two.trans h.two

theorem pos (h : Scales N M) : 0 < radix N := zero_lt_one.trans_le h.one

theorem low (h : Scales N M) : radix N ≤ M :=
  (le_self_pow₀ h.one (by decide : (4:ℕ) ≠ 0)).trans h.small

theorem top (h : Scales N M) : radix N ≤ height N :=
  (le_self_pow₀ h.one (by decide : (999:ℕ) ≠ 0)).trans h.high

theorem index (h : Scales N M) : 2*(M:ℝ) ≤ N := by
  rw [h.size]
  calc
    _ ≤ radix N*(radix N)^996 := mul_le_mul h.two h.large (by positivity) h.pos.le
    _ = (radix N)^997 := (pow_succ' _ 996).symm
    _ ≤ _ := pow_le_pow_right₀ h.one (by decide)

theorem depth (h : Scales N M) {k C : ℕ} (hk : 10000 ≤ 4*k) (hc : (C:ℝ) ≤ radix N) :
    C*(N+1) ≤ height N*M^k := by
  have hn : (1:ℝ) ≤ N := h.size.symm ▸ one_le_pow₀ h.one
  have h₁ : (N:ℝ) ≤ (M:ℝ)^k := by
    rw [h.size]
    exact (pow_le_pow_right₀ h.one hk).trans (by rw [pow_mul]; gcongr; exact h.small)
  have h₂ : (C:ℝ)*2 ≤ height N := by
    calc
      _ ≤ radix N*radix N := mul_le_mul hc h.two zero_le_two h.pos.le
      _ = (radix N)^2 := (sq _).symm
      _ ≤ _ := (pow_le_pow_right₀ h.one (by decide : 2 ≤ 999)).trans h.high
  have h₃ : (C:ℝ)*((N:ℝ)+1) ≤ height N*(M:ℝ)^k := by
    calc
      _ ≤ (C:ℝ)*(2*N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (C:ℝ)*2*N := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul h₂ h₁ (by positivity) (by positivity)
  exact_mod_cast h₃

theorem thin (h : Scales N M) {J F : ℕ} (hj : 996 ≤ 2*J) (hf : (F:ℝ) ≤ radix N) :
    (F:ℝ)*M/height N ≤ 1 ∧ (M:ℝ)*((F:ℝ)*M/height N)^J ≤ 1 := by
  have ht := h.pos
  have hh := h.pos.trans_le h.top
  let x := (F:ℝ)*M/height N
  have hx : 0 ≤ x := by unfold x; positivity
  have h₀ : (radix N)^2*x ≤ 1 := by
    unfold x
    rw [← mul_div_assoc, div_le_one hh]
    calc
      _ ≤ (radix N)^2*(radix N*(radix N)^996) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul hf h.large (by positivity) ht.le)
          (sq_nonneg _)
      _ = (radix N)^999 := by
        rw [← pow_succ' _ 996,← pow_add]
      _ ≤ _ := h.high
  refine ⟨(le_mul_of_one_le_left hx (one_le_pow₀ h.one)).trans h₀,?_⟩
  have h₁ : (M:ℝ) ≤ ((radix N)^2)^J := by
    rw [← pow_mul]
    exact h.large.trans (pow_le_pow_right₀ h.one hj)
  refine (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hx J)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (sq_nonneg _) hx) h₀

end Scales
end BilateralAnchor.Linear

open Filter

namespace BilateralAnchor.Linear

noncomputable def ceiling (A N : ℕ) := ⌈(Real.log N)^A⌉₊

noncomputable def reserve (A J k N : ℕ) :=
  capacity (ceiling A N) J k + (1 + ceiling 1 N)

def outputCost (C W k : ℕ) :=
  2*inverseLoss C (divisorBound W) k*(divisorBound W)^k +
    100*inverseLoss C (divisorBound W) k ^ 2 * finalError W k

def overall (C W k : ℕ) :=
  3*W + factor W k + 3*C*pathLoss (divisorBound W) k + outputCost C W k

theorem reserve_poly (A J k : ℕ) : Poly (reserve A J k) :=
  ((Poly.ceiling A).capacity J k).add ((Poly.const 1).add (Poly.ceiling 1))

theorem overall_poly {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) (k : ℕ) :
    Poly (fun n => overall (f n) (g n) k) := by
  have hb := hg.divisorBound
  have hl := hf.inverseLoss hb k
  exact ((((Poly.const 3).mul hg).add (hg.factor k)).add
    (((Poly.const 3).mul hf).mul (hb.pathLoss k))).add
      ((((Poly.const 2).mul hl).mul (hb.pow k)).add
        (((Poly.const 100).mul (hl.pow 2)).mul (hg.finalError k)))

structure Parameters (N M C J k W : ℕ) : Prop where
  cpos : 0 < C
  mpos : 0 < M
  hpos : 0 < height N
  wpos : 0 < W
  small : radius C M (height N) ≤ 1
  good : Iterations M (initial C) J (divisorBound W) k
    (radius C M (height N)) ((factor W k:ℝ)/height N)
  deep : 3*C*pathLoss (divisorBound W) k*(N+1) ≤ height N*M^k
  close : 100*(inverseLoss C (divisorBound W) k:ℝ)^2 *
    inverseError (divisorBound W) k ((factor W k:ℝ)/height N) ≤ 1

private theorem params_small {C N M J k W : ℕ} (hj : 996 ≤ 2*J) (hk : 10000 ≤ 4*k)
    (h : Room C J k W) (hs : Scales N M) (hu : 1+ceiling 1 N ≤ W)
    (hb : (overall C W k:ℝ) ≤ radix N) : Parameters N M C J k W := by
  have hm : 0 < M := Nat.cast_pos.mp (hs.pos.trans_le hs.low)
  have hh : 0 < height N := Nat.cast_pos.mp (hs.pos.trans_le hs.top)
  have hW : 1 + Real.log (2*M) ≤ W := by
    have hv : Real.log N ≤ ceiling 1 N := by
      unfold ceiling
      rw [pow_one]
      exact Nat.le_ceil _
    exact (add_le_add le_rfl ((Real.log_le_log (by positivity) hs.index).trans hv)).trans
      (by exact_mod_cast hu)
  have small {n : ℕ} (hn : n ≤ overall C W k) : (n:ℝ) ≤ radix N :=
    (Nat.cast_le.mpr hn).trans hb
  have hm' : 3*W ≤ M := by
    have hx := small (show 3*W ≤ overall C W k by unfold overall; omega)
    exact_mod_cast hx.trans hs.low
  obtain ⟨hε,hε'⟩ := hs.thin hj (small (show factor W k ≤ overall C W k by
    unfold overall; omega))
  refine ⟨h.pos,hm,hh,h.large,h.initial_radius hε,h.iterations hm hh hm' hW hε hε',
    hs.depth hk (small ?_),?_⟩
  · unfold overall
    omega
  · rw [finalError_eq,← mul_div_assoc,div_le_one (by positivity : 0 < (height N:ℝ))]
    have hl' := small (show 100*inverseLoss C (divisorBound W) k ^ 2 * finalError W k ≤
        overall C W k by unfold overall outputCost; omega)
    exact_mod_cast hl'.trans hs.top

theorem parameters (A J k : ℕ) (hj : 996 ≤ 2*J) (hk : 10000 ≤ 4*k) :
    ∃ B : ℕ, ∀ᶠ N : ℕ in atTop,
      (overall (ceiling A N) (reserve A J k N) k:ℝ) ≤ (Real.log N)^B ∧
      ∀ M : ℕ, (N:ℝ)^(1/2000:ℝ)/2 ≤ M → (M:ℝ) ≤ 2*(N:ℝ)^(199/2000:ℝ) →
        Parameters N M (ceiling A N) J k (reserve A J k N) := by
  have hp := overall_poly (f := ceiling A) (Poly.ceiling A) (reserve_poly A J k) k
  have hrad := hp.radix_bound
  obtain ⟨B,hB⟩ := hp
  refine ⟨B,?_⟩
  filter_upwards [hB,hrad,radix_grows.eventually_ge_atTop 2,
    log_grows.eventually_ge_atTop 1] with N hB' hb ht hl
  refine ⟨hB',?_⟩
  intro M h₁ h₂
  have hc : 0 < ceiling A N := Nat.ceil_pos.mpr (pow_pos (zero_lt_one.trans_le hl) A)
  exact params_small hj hk ⟨hc,Nat.le_add_right _ (1+ceiling 1 N)⟩
    (scales N M ht h₁ h₂) (Nat.le_add_left _ (capacity (ceiling A N) J k)) hb

end BilateralAnchor.Linear

open Filter Finset

namespace BilateralAnchor.Linear

variable {ι : Type*}

def Common (N B : ℕ) (s : Finset ι) (I : ι → Finset ℕ) (α : ι → ℝ) : Prop :=
  ∃ (q : ℕ) (τ : ℝ) (t : Finset ι), 0 < q ∧ (q:ℝ) ≤ (Real.log N)^B ∧
    |τ| ≤ (Real.log N)^B * ((N:ℝ)/height N)^2 ∧ t ⊆ s ∧
    ((N+1:ℕ):ℝ) ≤ (Real.log N)^B * height N * t.card ∧
    ∀ j ∈ t, ∀ x ∈ I j, Near (q*α j-τ/x) ((Real.log N)^B / height N)

private theorem time_bound (N H A F : ℕ) (T L : ℝ) (hn : 0 < N) (hh : 0 < H)
    (hc : 100*(A:ℝ)^2*F ≤ L)
    (ht : H*|T| ≤ 24*(A:ℝ)^2*((F:ℝ)/H)*((N+1:ℕ):ℝ)^2) :
    |T| ≤ L*((N:ℝ)/H)^2 := by
  have h₀ : (((N+1:ℕ):ℝ))^2 ≤ (2*N:ℝ)^2 := by
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by
      exact_mod_cast (show N+1 ≤ 2*N by omega)) _
  apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ) by positivity)
  refine ht.trans ?_
  calc
    _ ≤ 24*(A:ℝ)^2*((F:ℝ)/H)*(2*N:ℝ)^2 := by gcongr
    _ = (96*(A:ℝ)^2*F)*(N:ℝ)^2/H := by ring
    _ ≤ L*(N:ℝ)^2/H := by
      have h' : 96*(A:ℝ)^2*F ≤ L := le_trans (by gcongr; norm_num) hc
      gcongr
    _ = _ := by field_simp

theorem common_of_parameters {N M C J k W B : ℕ} (p : Parameters N M C J k W)
    (hn : 0 < N) (hk : 0 < k)
    (hb : (overall C W k:ℝ) ≤ (Real.log N)^B)
    (Y : ℕ) (s : Finset ι) (I : ι → Finset ℕ) (α : ι → ℝ) (a b : ℕ → ℂ)
    (hy : Y*M ≤ C*(N+1)) (hw : Windows s I) (hI : ∀ j ∈ s, I j ⊆ range (N+1))
    (hl : Location C (height N) (N+1) s I) (ha : ∀ m ∈ band M, ‖a m‖ ≤ C)
    (hb' : ∀ l ∈ range Y, ‖b l‖ ≤ C)
    (hp : ((N+1:ℕ):ℝ) ≤ C * ∑ j ∈ s, ‖shortPeak M Y I α a b j‖) :
    Common N B s I α := by
  have hr := inverse C M (N+1) Y (height N) J (divisorBound W) k
    ((factor W k:ℝ)/height N) s I α a b p.cpos p.mpos (Nat.succ_pos _) p.hpos hk
    p.small hy hw hI hl ha hb' hp p.good p.deep p.close
  rw [finalError_eq] at hr
  obtain ⟨t,ht,ht',q,hq,hq',τ,hτ,hθ⟩ := hr
  let A := inverseLoss C (divisorBound W) k
  have h₁ : 2*(A:ℝ)*(divisorBound W:ℝ)^k ≤ (Real.log N)^B := by
    refine le_trans ?_ hb
    exact_mod_cast (show 2*A*(divisorBound W)^k ≤ overall C W k by
      unfold A overall outputCost; omega)
  have h₂ : 100*(A:ℝ)^2*finalError W k ≤ (Real.log N)^B := by
    refine le_trans ?_ hb
    exact_mod_cast (show 100*A^2*finalError W k ≤ overall C W k by
      unfold A overall outputCost; omega)
  refine ⟨q,τ,t,hq,le_trans (by exact_mod_cast hq') h₁,
    time_bound N _ A _ τ _ hn p.hpos h₂ hτ,ht,?_,?_⟩
  · have h₀ : 1 ≤ (divisorBound W:ℝ)^k := by
      have := p.wpos
      exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ divisorBound W from
        show 0 < divisorBound W by unfold divisorBound; positivity))
    have h' := (le_mul_of_one_le_right (by positivity) h₀).trans h₁
    refine (show ((N+1:ℕ):ℝ) ≤ 2*(A:ℝ)*height N*t.card by exact_mod_cast ht').trans ?_
    gcongr
  · intro j hj x hx
    refine (hθ j hj x hx).mono ?_
    rw [← mul_div_assoc]
    have h₃ : 26*(A:ℝ)^2*finalError W k ≤ (Real.log N)^B :=
      le_trans (by gcongr; norm_num) h₂
    exact div_le_div_of_nonneg_right h₃ (Nat.cast_nonneg _)

end BilateralAnchor.Linear

open Finset Filter

namespace BilateralAnchor.Linear

universe u

def PeakFamily (N M Y A : ℕ) {ι : Type u} (s : Finset ι) (I : ι → Finset ℕ)
    (α : ι → ℝ) (a b : ℕ → ℂ) : Prop :=
  let L := (Real.log N)^A
  let X := ((N+1:ℕ):ℝ)
  (Y:ℝ)*M ≤ L*X ∧ Windows s I ∧ (∀ j ∈ s, I j ⊆ range (N+1)) ∧
    (s.card:ℝ)*height N ≤ L*X ∧
    (∀ j ∈ s, ∀ x ∈ I j, X ≤ L*x) ∧
    (∀ j ∈ s, ∀ x ∈ I j, ∀ z ∈ I j, (x:ℝ) ≤ z+L*height N) ∧
    (∀ m ∈ band M, ‖a m‖ ≤ L) ∧ (∀ l ∈ range Y, ‖b l‖ ≤ L) ∧
    X ≤ L * ∑ j ∈ s, ‖shortPeak M Y I α a b j‖

def InverseStatement (A : ℕ) : Prop :=
  ∃ B : ℕ, ∀ᶠ N : ℕ in atTop, ∀ M Y : ℕ,
    (N:ℝ)^(1/2000:ℝ)/2 ≤ M → (M:ℝ) ≤ 2*(N:ℝ)^(199/2000:ℝ) →
    ∀ {ι : Type u} (s : Finset ι) (I : ι → Finset ℕ) (α : ι → ℝ) (a b : ℕ → ℂ),
      PeakFamily N M Y A s I α a b → Common N B s I α

theorem inverse_with_depth (A J k : ℕ) (hj : 996 ≤ 2*J) (hk : 10000 ≤ 4*k) :
    InverseStatement.{u} A := by
  obtain ⟨B,hB⟩ := parameters A J k hj hk
  refine ⟨B,?_⟩
  filter_upwards [hB,eventually_ge_atTop 1] with N hN hn
  intro M Y hl hu ι s I α a b hf
  obtain ⟨hy,hw,hi,hs,hx,hz,ha,hb,hp⟩ := hf
  have hc : (Real.log N)^A ≤ (ceiling A N:ℝ) := Nat.le_ceil _
  refine common_of_parameters (hN.2 M hl hu) hn (by omega) hN.1 Y s I α a b ?_
    hw hi ⟨?_,?_,?_⟩ (fun m hm => (ha m hm).trans hc) (fun l hl => (hb l hl).trans hc) ?_
  · exact_mod_cast hy.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  · exact_mod_cast hs.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  · intro j hj x hxi
    exact_mod_cast (hx j hj x hxi).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  · intro j hj x hxi z hzi
    exact_mod_cast (hz j hj x hxi z hzi).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
  · exact hp.trans (mul_le_mul_of_nonneg_right hc (by positivity))

/-- Each fixed logarithmic input loss admits a fixed logarithmic output
loss, uniformly over all phases and all short factors in the stated range. -/
theorem inverse_asymptotic (A : ℕ) : InverseStatement.{u} A :=
  inverse_with_depth A 500 2500 (by decide) (by decide)

end BilateralAnchor.Linear
