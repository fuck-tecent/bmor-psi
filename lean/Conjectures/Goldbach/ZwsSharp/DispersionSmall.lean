import Conjectures.Goldbach.ZwsSharp.DispersionSaving
import Conjectures.Goldbach.ZwsSharp.DivisorTotient
import Conjectures.Goldbach.ZwsSharp.Liouville
import Conjectures.Goldbach.ZwsSharp.UnitProgression

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: DispersionScale, DispersionHigh, DispersionSmall. Grouped and scoped for this proof. -/
/- DispersionScale.lean -/
section
noncomputable section
namespace SpectralChen.Mixed
open Finset Real Filter LargeSieve SpectralChen.Matrix Wave
open scoped Classical

def exponent : ℝ := gap / 100

theorem exponent_pos : 0 < exponent := by unfold exponent gap; norm_num

structure Prepared (b : Band) (N : ℕ) (Z : ℝ) : Prop where
  hn : 2 ≤ N
  hz : 320 ≤ Z
  hL : ∀ d ∈ b.mods N, Z^400*d ≤ N
  hQ : ∀ q ∈ moduli N, Z^160*q ≤ N
  hR : ∀ q ∈ moduli N, Z^80*(q:ℝ)^2 ≤ N
  hA : ∀ d ∈ b.mods N, |b.cf N d| ≤ Z
  ht : ∀ x : ℕ, 1 ≤ x → x ≤ N → tau x ≤ Z
  hlog : ((Nat.log 2 N:ℕ):ℝ)+2 ≤ Z
  hsum : (1+log N)^2 ≤ Z

variable {N : ℕ} {Z : ℝ} {b : Band}

theorem Prepared.pos (h : Prepared b N Z) : 0 < Z := by linarith [h.hz]
theorem Prepared.one (h : Prepared b N Z) : 1 ≤ Z := by linarith [h.hz]
theorem Prepared.npos (h : Prepared b N Z) : 0 < N := (by have := h.hn; omega)
theorem Prepared.tauN (h : Prepared b N Z) : tau N ≤ Z := h.ht N h.npos le_rfl
theorem Prepared.harmonic (h : Prepared b N Z) :
    (∑ d ∈ Icc 1 N, 1 / (d.totient:ℝ)) ≤ Z := (totient_harmonic N).trans h.hsum

theorem pow_of_len {d : ℕ} {a : ℝ} (hn : 2 ≤ N) (hd : 0 < d)
    (hl : len N d < a) : (d:ℝ) ≤ (N:ℝ)^a := by
  have hp : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from hn)
  have hlog := (div_lt_iff₀ (log_pos hp)).mp hl
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity)]
  exact hlog.le

theorem exponent_bound {x y : ℝ} {n k : ℕ} (hn : 1 ≤ N) {d : ℕ}
    (hd : (d:ℝ) ≤ (N:ℝ)^x) (hy : y*n + x*k ≤ 1) :
    ((N:ℝ)^y)^n * (d:ℝ)^k ≤ N := by
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp' : 0 < (N:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd k)
    (by positivity : 0 ≤ ((N:ℝ)^y)^n)).trans ?_
  rw [← rpow_natCast _ n, ← rpow_natCast _ k, ← rpow_mul hp'.le,
    ← rpow_mul hp'.le, ← rpow_add hp']
  exact (rpow_le_rpow_of_exponent_le hp hy).trans_eq (rpow_one _)

theorem prepared_eventually (b : Band) (hb : b.size ≤ 4/5) :
    ∀ᶠ N : ℕ in atTop, Prepared b N ((N:ℝ)^exponent) := by
  have hl := (tendsto_rpow_atTop exponent_pos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop 320), eventually_ge_atTop 2,
    cf_subpower b exponent_pos, tau_subpower exponent_pos,
    log_loss_eventually 1 logScale_pos exponent_pos,
    log_loss_eventually 2 one_pos exponent_pos] with N hz hn ha ht hlog hs
  have hn₁ : 1 ≤ N := by omega
  refine ⟨hn,hz,?_,?_,?_,ha,ht,?_,by rwa [one_mul] at hs⟩
  · intro d hd
    have h := Band.mem.mp hd
    have hx := pow_of_len hn h.1.1 (h.2.2.2.trans_le hb)
    simpa only [pow_one] using exponent_bound (y:=exponent) (n:=400) (k:=1) hn₁ hx
      (by unfold exponent gap; norm_num)
  · intro q hq
    have h := mem_filter.mp hq
    have hx := pow_of_len hn (mem_Icc.mp h.1).1 h.2.2
    simpa only [pow_one] using exponent_bound (y:=exponent) (n:=160) (k:=1) hn₁ hx
      (by unfold exponent gap; norm_num)
  · intro q hq
    have h := mem_filter.mp hq
    have hx := pow_of_len hn (mem_Icc.mp h.1).1 h.2.2
    exact exponent_bound hn₁ hx (by unfold exponent gap; norm_num)
  · have ht' := Real.natLog_le_logb N 2
    rw [logb, div_eq_mul_inv, Nat.cast_ofNat] at ht'
    have h₂ : 0 < log 2 := log_pos (by norm_num)
    have h₃ := log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast hn₁)
    have h₄ : 0 < (log 2)⁻¹ := by positivity
    rw [pow_one,logScale] at hlog
    nlinarith

end SpectralChen.Mixed
end
end


/- DispersionHigh.lean -/
section
noncomputable section
namespace SpectralChen.Mixed
open Finset Real LargeSieve SpectralChen.Matrix
open scoped Classical

def shortSet (b : Band) (N : ℕ) (Z : ℝ) := (b.mods N).filter fun d : ℕ => (d:ℝ) < Z^80
def longSet (b : Band) (N : ℕ) (Z : ℝ) := (b.mods N).filter fun d : ℕ => ¬(d:ℝ) < Z^80

def cutLeft (b : Band) (N h d : ℕ) : ℂ := if d.Coprime h then b.cf N d else 0
def cutRight (N h u : ℕ) : ℂ := if u.Coprime (N*h) then 1 else 0
def primitiveBand (b : Band) (N h : ℕ) (S : Finset ℕ) : Spectrum :=
  productWindow S (cutLeft b N h) (cutRight N h) (lo N) (hi N)

variable {b : Band} {N h : ℕ} {Z : ℝ}

theorem short_sub (b : Band) (N : ℕ) (Z : ℝ) : shortSet b N Z ⊆ b.mods N :=
  filter_subset _ _
theorem long_sub (b : Band) (N : ℕ) (Z : ℝ) : longSet b N Z ⊆ b.mods N :=
  filter_subset _ _

theorem cutLeft_bound (p : Prepared b N Z) (h : ℕ) {d : ℕ} (hd : d ∈ b.mods N) :
    ‖cutLeft b N h d‖ ≤ Z := by
  unfold cutLeft
  split
  · simpa using p.hA d hd
  · simpa using p.pos.le

theorem cutRight_bound (N h u : ℕ) : ‖cutRight N h u‖ ≤ 1 := by
  unfold cutRight; split <;> simp

theorem band_block (p : Prepared b N Z) (hh : 0 < h)
    {T : Finset ℕ+} {R : ℕ} (hr : 0 < R)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ) ∧ (r:ℕ) ≤ 2*R)
    (hR : Z^80*(R:ℝ)^2 ≤ N) (hL : Z^40 ≤ 2*R)
    {S : Finset ℕ} (hs : S ⊆ longSet b N Z) {L : ℕ} (hl : 0 < L)
    (hS : ∀ d ∈ S, L ≤ d ∧ d ≤ 2*L) :
    blockCost T h (primitiveBand b N h S) ≤ 1/(h.totient:ℝ) * (320*Z^2*N/Z^40) := by
  have hz := p.pos
  rcases S.eq_empty_or_nonempty with he|he
  · simp [he, blockCost, primitiveBand, productWindow]
    positivity
  obtain ⟨d,hd⟩ := he
  have h₁ := long_sub b N Z (hs hd)
  have h₂ := (hS _ hd).1
  have h₃ := (hS _ hd).2
  have h₄ := h₂.trans (Band.mem.mp h₁).1.2
  have h₅ := (not_lt.mp (mem_filter.mp (hs hd)).2)
  have h₆ := p.hL d h₁
  let K := N/L
  have hK : 0 < K := Nat.div_pos h₄ hl
  have hkn : K ≤ N := Nat.div_le_self _ _
  have hprod : (L:ℝ)*K ≤ N := by exact_mod_cast Nat.mul_div_le N L
  have hM : Z^80*((2*L:ℕ):ℝ) ≤ 2*N := by
    push_cast
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul
      (pow_le_pow_right₀ p.one (by decide : 80 ≤ 400)) (Nat.cast_le.mpr h₂)
      (by positivity) (by positivity)).trans h₆) (by positivity)
  have hu : Z^80*K ≤ 2*N := by
    have hau : Z^80 ≤ 2*(L:ℝ) := h₅.trans (by exact_mod_cast h₃)
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_right hau (Nat.cast_nonneg K)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 2))
  have hm : ∀ d ∈ S, lo N d ≤ hi N d ∧ hi N d ≤ K := by
    intro j hj
    have hj' := (hS j hj).1
    refine ⟨Nat.div_le_div_right (by omega),?_⟩
    apply (Nat.le_div_iff_mul_le hl).mpr
    have ht := Nat.div_mul_le_self (3*N) (4*j)
    unfold hi
    nlinarith only [ht,Nat.mul_le_mul_left (3*N/(4*j)) hj', Nat.zero_le N]
  refine product_power hr hh hT S _ _ (show 0 < 2*L by omega) hK
    (fun j hj => mem_Icc.mpr ⟨hl.trans_le (hS j hj).1,(hS j hj).2⟩) hz
    (fun j hj => cutLeft_bound p h (long_sub b N Z (hs hj))) (cutRight_bound N h)
    _ _ hm (by positivity) ?_ hM hu hR hL ?_
  · push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (by norm_num)
  · exact (add_le_add_left (Nat.cast_le.mpr (Nat.log_mono_right (b:=2) hkn)) 2).trans p.hlog

theorem blockCost_sum {α : Type*} (T : Finset ℕ+) (h : ℕ) (s : Finset α) (f : α → Spectrum) :
    blockCost T h (∑ i ∈ s, f i) ≤ ∑ i ∈ s, blockCost T h (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [blockCost]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (blockCost_add _ _ _ _).trans (add_le_add le_rfl ih)

def logs (N : ℕ) := range (Nat.log 2 N + 1)

theorem logs_size (p : Prepared b N Z) : ((logs N).card:ℝ) ≤ Z := by
  simp only [logs, card_range, Nat.cast_add, Nat.cast_one]
  linarith [p.hlog]

theorem log_point {i j : ℕ} (hi : 0 < i) (hj : Nat.log 2 i = j) :
    2^j ≤ i ∧ i ≤ 2*2^j := by
  subst j
  exact ⟨Nat.pow_log_le_self _ hi.ne',by rw [← pow_succ']; exact
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le⟩

theorem spectrum_apply {α : Type*} (s : Finset α) (f : α → Spectrum) (r : ℕ)
    (χ : DirichletCharacter ℂ r) :
    (∑ i ∈ s, f i) r χ = ∑ i ∈ s, f i r χ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi _ => simp [hi]

theorem band_range (p : Prepared b N Z) (hh : 0 < h)
    {T : Finset ℕ+} {R : ℕ} (hr : 0 < R)
    (hT : ∀ r ∈ T, R ≤ (r:ℕ) ∧ (r:ℕ) ≤ 2*R)
    (hR : Z^80*(R:ℝ)^2 ≤ N) (hL : Z^40 ≤ 2*R) :
    blockCost T h (primitiveBand b N h (longSet b N Z)) ≤
      Z * (1/(h.totient:ℝ) * (320*Z^2*N/Z^40)) := by
  let S j := (longSet b N Z).filter (fun i => Nat.log 2 i = j)
  have hs : ∀ i ∈ longSet b N Z, Nat.log 2 i ∈ logs N := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (Band.mem.mp (long_sub b N Z hi)).1.2))
  have he : primitiveBand b N h (longSet b N Z) =
      ∑ j ∈ logs N, primitiveBand b N h (S j) := by
    funext r χ
    rw [spectrum_apply]
    unfold primitiveBand productWindow
    rw [← sum_fiberwise_of_maps_to (g:=Nat.log 2) hs]
  rw [he]
  refine (blockCost_sum _ _ _ _).trans ?_
  have hv (j : ℕ) (_ : j ∈ logs N) := band_block p hh hr hT hR hL
    (S:=S j) (filter_subset _ _) (L:=2^j) (by positivity) (fun i hi =>
      log_point (Band.mem.mp (long_sub b N Z (mem_filter.mp hi).1)).1.1 (mem_filter.mp hi).2)
  refine (sum_le_sum hv).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (logs_size p) (by positivity)

theorem high_cost (p : Prepared b N Z) (hh : 0 < h)
    {T : Finset ℕ+} (ht : ∀ r ∈ T, (r:ℕ) ≤ N ∧ Z^40 ≤ (r:ℕ) ∧
      Z^80*((r:ℕ):ℝ)^2 ≤ N) :
    blockCost T h (primitiveBand b N h (longSet b N Z)) ≤
      (1/(h.totient:ℝ)) * (320*Z^4*N/Z^40) := by
  have hz := p.pos
  let f (r : ℕ+) := Nat.log 2 (r:ℕ)
  let S j := T.filter (fun r => f r = j)
  have hs : ∀ r ∈ T, f r ∈ logs N := fun r hr =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (ht r hr).1))
  have hv (j : ℕ) (_ : j ∈ logs N) :
      blockCost (S j) h (primitiveBand b N h (longSet b N Z)) ≤
        Z * (1/(h.totient:ℝ) * (320*Z^2*N/Z^40)) := by
    rcases (S j).eq_empty_or_nonempty with he|⟨r,hr⟩
    · simp only [he,blockCost,sum_empty]; positivity
    have hi (d : ℕ+) (hd : d ∈ S j) := log_point d.pos (mem_filter.mp hd).2
    have hh' := ht r (mem_filter.mp hr).1
    exact band_range p hh (R:=2^j) (by positivity) hi
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (hi r hr).1) 2) (by positivity)).trans hh'.2.2)
      (hh'.2.1.trans (by exact_mod_cast (hi r hr).2))
  unfold blockCost
  rw [← sum_fiberwise_of_maps_to (g:=f) hs]
  refine (sum_le_sum hv).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (logs_size p) (by positivity : 0 ≤
    Z * (1/(h.totient:ℝ) * (320*Z^2*N/Z^40)))).trans_eq (by ring)

end SpectralChen.Mixed
end
end


/- DispersionSmall.lean -/
section
noncomputable section
namespace SpectralChen.Mixed
open Finset Real LargeSieve SpectralChen.Matrix DirichletCharacter ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius



variable {N h r : ℕ} {Z : ℝ} {b : Band}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem card_real (S : Finset ℕ) {A : ℝ} (ha : 0 ≤ A)
    (hs : ∀ i ∈ S, 1 ≤ i ∧ (i:ℝ) ≤ A) : (S.card:ℝ) ≤ A := by
  have h₁ : S ⊆ Icc 1 ⌊A⌋₊ := fun i hi =>
    mem_Icc.mpr ⟨(hs i hi).1,Nat.le_floor (hs i hi).2⟩
  have h₂ : S.card ≤ ⌊A⌋₊ := (card_le_card h₁).trans_eq (by simp)
  exact (Nat.cast_le.mpr h₂).trans (Nat.floor_le ha)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem long_card (p : Prepared b N Z) :
    ((longSet b N Z).card:ℝ) ≤ N/Z^400 := by
  have hz := p.pos
  refine card_real _ (by positivity) fun i hi => ?_
  have hd := long_sub b N Z hi
  exact ⟨(Band.mem.mp hd).1.1,(le_div_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact p.hL i hd)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem low_interval [NeZero r] (p : Prepared b N Z) (hh : h ∈ Icc 1 N)
    (hr : 1 < r) (hl : (r:ℝ) ≤ Z^40) (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (m n : ℕ) :
    ‖twisted (Ioc m n) (cutRight N h) χ‖ ≤ Z^82 := by
  have hz := p.pos
  have hp : 0 < h := (mem_Icc.mp hh).1
  have hn := p.npos
  have hne : χ ≠ 1 := by
    intro he
    have hc : χ.conductor = r := hχ
    exact hr.ne (by rw [← hc, he, conductor_one])
  have ht : tau (N*h) ≤ Z^2 := (tau_mul _ _).trans (by
    rw [sq]
    exact mul_le_mul p.tauN (p.ht h hp (mem_Icc.mp hh).2)
      (tau_nonneg _) hz.le)
  have he : twisted (Ioc m n) (cutRight N h) χ =
      ∑ i ∈ Ioc m n with i.Coprime (N*h), χ i := by
    simp [twisted, cutRight, sum_filter, ite_mul]
  rw [he,coprime_interval_eq χ (show N*h ≠ 0 by positivity)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ (N*h).divisors, Z^80 := by
      refine sum_le_sum fun d _ => ?_
      rw [norm_mul,norm_mul]
      have hm : ‖(μ d:ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        simpa using (show |((μ d : ℤ) : ℝ)| ≤ 1 by exact_mod_cast (abs_moebius_le_one (n:=d)))
      refine (mul_le_of_le_one_left (by positivity) hm).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_)
      have hs : Ioc (m/d) (n/d) = Ico (m/d+1) (n/d+1) := by
        ext i; simp only [mem_Ioc,mem_Ico]; omega
      rw [hs]
      have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr.le
      have hsqrt : √(r:ℝ) ≤ r := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have hg : 1+Real.log r ≤ (r:ℝ) := by linarith [log_le_sub_one_of_pos (show 0 < (r:ℝ) by positivity)]
      refine (primitive_interval hχ hne _ _).trans ?_
      exact (mul_le_mul (hsqrt.trans hl) (hg.trans hl)
        (by have := log_nonneg hr'; positivity) (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ Z^80)).trans_eq (by ring)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem low_primitive [NeZero r] (p : Prepared b N Z) (hh : h ∈ Icc 1 N)
    (hr : 1 < r) (hl : (r:ℝ) ≤ Z^40) (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) :
    ‖primitiveBand b N h (longSet b N Z) r χ‖ ≤ N / Z^317 := by
  have hz := p.pos
  unfold primitiveBand productWindow
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ longSet b N Z, Z^83 := by
      refine sum_le_sum fun d hd => ?_
      rw [norm_mul,norm_mul]
      exact (mul_le_mul (mul_le_mul (cutLeft_bound p h (long_sub b N Z hd))
        (χ.norm_le_one _) (norm_nonneg _) hz.le) (low_interval p hh hr hl χ hχ _ _)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (long_card p) (by positivity : 0 ≤ Z^83)).trans_eq
        (by field_simp)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem low_cost (p : Prepared b N Z) (hh : h ∈ Icc 1 N)
    {T : Finset ℕ+} (ht : ∀ r ∈ T, 1 < (r:ℕ) ∧ ((r:ℕ):ℝ) ≤ Z^40) :
    blockCost T h (primitiveBand b N h (longSet b N Z)) ≤
      (1/(h.totient:ℝ)) * (N/Z^277) := by
  have hz := p.pos
  have hp : 0 < h := (mem_Icc.mp hh).1
  have hp' : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have hc : (T.card:ℝ) ≤ Z^40 := by
    rw [← card_image_of_injective T PNat.coe_injective]
    refine card_real _ (by positivity) fun i hi => ?_
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    exact ⟨r.pos,(ht _ hr).2⟩
  calc
    _ ≤ ∑ _ ∈ T, (1/(h.totient:ℝ)) * (N/Z^317) := by
      refine sum_le_sum fun r hr => ?_
      have ht' := ht r hr
      have hq : 0 < (((h*(r:ℕ)).totient):ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hp r.pos)
      rw [div_le_iff₀ hq]
      have hn : (primitiveChars r).card ≤ (r:ℕ).totient := by
        refine (card_le_univ _).trans_eq ?_
        rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
      refine (sum_le_sum fun χ hχ => low_primitive p hh ht'.1 ht'.2 χ
        (mem_filter.mp hχ).2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      calc
        _ ≤ ((r:ℕ).totient:ℝ)*(N/Z^317) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)
        _ = (1/(h.totient:ℝ)) * (N/Z^317) * ((h.totient:ℝ) * (r:ℕ).totient) :=
          by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_super_multiplicative h (r:ℕ)) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hc (by positivity :
        0 ≤ 1/(h.totient:ℝ) * (N/Z^317))).trans_eq ?_
      field_simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem all_cost (p : Prepared b N Z) (hh : h ∈ Icc 1 N)
    {T : Finset ℕ+} (ht : ∀ r ∈ T, 1 < (r:ℕ) ∧ (r:ℕ) ≤ N ∧
      Z^80*((r:ℕ):ℝ)^2 ≤ N) :
    blockCost T h (primitiveBand b N h (longSet b N Z)) ≤
      (1/(h.totient:ℝ)) * (321*N/Z^36) := by
  have hz := p.pos
  let f (r : ℕ+) := ((r:ℕ):ℝ) ≤ Z^40
  have ha := low_cost p hh (T:=T.filter f) (fun r hr =>
    ⟨(ht r (mem_filter.mp hr).1).1,(mem_filter.mp hr).2⟩)
  have hb := high_cost p (h:=h) (mem_Icc.mp hh).1 (T:=T.filter (fun r => ¬f r))
    (fun r hr => by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
      exact ⟨(ht _ h₁).2.1, le_of_not_ge h₂, (ht _ h₁).2.2⟩)
  unfold blockCost
  rw [← sum_filter_add_sum_filter_not _ f]
  refine (add_le_add ha hb).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm : (N:ℝ)/Z^277 ≤ N/Z^36 := div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ p.one (by decide))
  exact (add_le_add_left hm _).trans_eq (by field_simp; ring)

end SpectralChen.Mixed
end
end
