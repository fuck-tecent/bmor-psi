import Conjectures.Goldbach.ZwsSpectral.MellinProfilesGroup
import Conjectures.Goldbach.ZwsSpectral.ReflectedSumsGroup

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- MellinExpansion.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Wave

variable {Q q r : ℕ}

lemma sf_dvd (h : Squarefree Q) (hq : q ∈ Q.divisors) : Squarefree q :=
  h.squarefree_of_dvd (Nat.dvd_of_mem_divisors hq)

lemma expand_product (h : Squarefree Q) (F G : ℕ → ℂ) :
    ∏ p ∈ Q.primeFactors, (F p + G p) =
      ∑ q ∈ Q.divisors, (∏ p ∈ q.primeFactors, F p) *
        (∏ p ∈ Q.primeFactors \ q.primeFactors, G p) := by
  rw [Finset.prod_add]
  have hs (s) (hs : s ∈ Q.primeFactors.powerset) : (∏ p ∈ s, p).primeFactors = s :=
    Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp))
  refine Finset.sum_bij' (fun s _ => ∏ p ∈ s, p) (fun d _ => d.primeFactors) ?_ ?_ hs ?_ ?_
  · intro s hs
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (Finset.mem_powerset.mp hs)
    exact Nat.mem_divisors.mpr ⟨hd.trans Q.prod_primeFactors_dvd,h.ne_zero⟩
  · exact fun _ hd => Finset.mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) h.ne_zero)
  · exact fun _ hd => Nat.prod_primeFactors_of_squarefree (sf_dvd h hd)
  · intro s ht
    rw [hs s ht]

lemma expand_one (h : Squarefree Q) (F : ℕ → ℂ) :
    ∏ p ∈ Q.primeFactors, (1 + F p) =
      ∑ q ∈ Q.divisors, ∏ p ∈ q.primeFactors, F p := by
  simpa only [add_comm _ (1:ℂ),Finset.prod_const_one,mul_one] using
    expand_product h F (fun _ => 1)

lemma expand_forced (h : Squarefree Q) (hr : r ∣ Q) (F : ℕ → ℂ) :
    ∏ p ∈ Q.primeFactors, (if p ∣ r then F p else 1+F p) =
      ∑ q ∈ Q.divisors, if r ∣ q then ∏ p ∈ q.primeFactors, F p else 0 := by
  have hs := h.squarefree_of_dvd hr
  let G (p : ℕ) : ℂ := if p ∣ r then 0 else 1
  have he (p : ℕ) : (if p ∣ r then F p else 1+F p) = F p + G p := by
    unfold G
    split <;> simp [add_comm]
  simp_rw [he]
  rw [expand_product h F G]
  apply Finset.sum_congr rfl
  intro q hq
  have ht := (sf_dvd h hq).ne_zero
  split
  · rename_i hd
    rw [Finset.prod_eq_one (f := G) (by
      intro p hp
      obtain ⟨hp',hp''⟩ := Finset.mem_sdiff.mp hp
      exact ite_eq_right (fun hpr => hp'' ((Nat.prime_of_mem_primeFactors hp').mem_primeFactors
        (dvd_trans hpr hd) ht))),mul_one]
  · rename_i hd
    have hn : ¬r.primeFactors ⊆ q.primeFactors := by
      rw [← Nat.prod_primeFactors_dvd_iff ht,Nat.prod_primeFactors_of_squarefree hs]
      exact hd
    obtain ⟨p,hp,hnp⟩ := Finset.not_subset.mp hn
    have hp' := Finset.mem_sdiff.mpr ⟨Nat.primeFactors_mono hr h.ne_zero hp,hnp⟩
    rw [Finset.prod_eq_zero hp' (show G p = 0 from ite_eq_left (Nat.dvd_of_mem_primeFactors hp)),
      mul_zero]

lemma expand_complement (h : Squarefree Q) (hq : q ∈ Q.divisors) (F : ℕ → ℂ) :
    ∏ p ∈ Q.primeFactors \ q.primeFactors, (1 + F p) =
      ∑ l ∈ Q.divisors, if l.Coprime q then ∏ p ∈ l.primeFactors, F p else 0 := by
  let G (p : ℕ) : ℂ := if p ∈ q.primeFactors then 0 else F p
  have he : ∏ p ∈ Q.primeFactors \ q.primeFactors, (1+F p) =
      ∏ p ∈ Q.primeFactors, (1+G p) := by
    apply Eq.trans (b := ∏ p ∈ Q.primeFactors \ q.primeFactors, (1+G p))
    · exact Finset.prod_congr rfl (fun _ hp => by unfold G; rw [ite_eq_right (Finset.mem_sdiff.mp hp).2])
    · apply Finset.prod_subset (Finset.sdiff_subset)
      intro p hp hn
      simp only [G,ite_true,add_zero,show p ∈ q.primeFactors from by
        by_contra hc
        exact hn (Finset.mem_sdiff.mpr ⟨hp,hc⟩)]
  rw [he,expand_one h]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [← Nat.disjoint_primeFactors (sf_dvd h hl).ne_zero (sf_dvd h hq).ne_zero]
  split
  · rename_i hd
    exact Finset.prod_congr rfl (fun _ hp => ite_eq_right (Finset.disjoint_left.mp hd hp))
  · rename_i hd
    obtain ⟨p,hp,hpq⟩ := Finset.not_disjoint_iff.mp hd
    exact Finset.prod_eq_zero hp (ite_eq_left hpq)

lemma expand_two (h : Squarefree Q) (F G : ℕ → ℂ) :
    ∏ p ∈ Q.primeFactors, (1+(F p+G p)) =
      ∑ q ∈ Q.divisors, (∏ p ∈ q.primeFactors, G p) *
        (∑ l ∈ Q.divisors, if l.Coprime q then ∏ p ∈ l.primeFactors, F p else 0) := by
  simp_rw [show ∀ p, 1+(F p+G p) = G p + (1+F p) by intro; ring]
  rw [expand_product h G (fun p => 1+F p)]
  exact Finset.sum_congr rfl fun q hq => by rw [expand_complement h hq]

lemma product_cast (h : Squarefree Q) : ∏ p ∈ Q.primeFactors, (p:ℂ) = Q := by
  rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree h]

lemma totient_cast (h : Squarefree Q) : ∏ p ∈ Q.primeFactors, ((p:ℂ)-1) = Q.totient := by
  have ht := congrArg (fun q : ℚ => (q:ℂ)) (Nat.totient_eq_mul_prod_factors Q)
  push_cast at ht
  rw [ht,← product_cast h,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [mul_sub,mul_one,mul_inv_cancel₀ hn]

end SpectralChen.Mellin
end
end

-- MellinCoefficient.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Wave ArithmeticFunction
open scoped ArithmeticFunction.Moebius

structure Transform (F : Cut) (f : ℝ → ℂ) : Prop extends Decay f where
  invert : ∀ {x : ℝ}, 0 ≤ x → inverse f x = (F.phi x : ℂ)

theorem transformA : Transform Cut.pA hatA := ⟨hatA_decay,fun hx => hatA_inverse hx⟩
theorem transformB : Transform Cut.pB hatB := ⟨hatB_decay,fun hx => hatB_inverse hx⟩
theorem transformU : Transform Cut.pU hatU := ⟨hatU_decay,fun hx => hatU_inverse hx⟩
theorem transformV : Transform Cut.pV hatV := ⟨hatV_decay,fun hx => hatV_inverse hx⟩

lemma contour_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (h : ∀ i ∈ s, Integrable (f i)) :
    contour (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, contour (f i) := by
  simp only [contour,integral_finsetSum s h,Finset.sum_div]

lemma twice_sum {ι : Type*} (s : Finset ι) {f : ι → Plane → ℂ}
    (h : ∀ i ∈ s, Integrable (f i) planar) :
    twice (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, twice (f i) := by
  rw [twice_eq (integrable_finsetSum s h),integral_finsetSum s h,Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => (twice_eq (h i hi)).symm

lemma four_sum {ι : Type*} (s : Finset ι) {f : ι → Four → ℂ}
    (h : ∀ i ∈ s, Integrable (f i) fourfold) :
    four (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, four (f i) := by
  rw [four_eq (integrable_finsetSum s h),integral_finsetSum s h,Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => (four_eq (h i hi)).symm

def branch (N q : ℕ) (s : ℝ) := ∏ p ∈ q.primeFactors, (1-phase p (shift N s))
def block (N q : ℕ) (x : Plane) := ∏ p ∈ q.primeFactors, Bp p (shift N x.1) (shift N x.2)
def atom (f g : ℝ → ℂ) (N q : ℕ) (x : Plane) := weight f g x * block N q x

variable {q N : ℕ} {f g : ℝ → ℂ} {F G : Cut}

lemma prod_phase (N : ℕ) (hq : Squarefree q) (s : ℝ) :
    ∏ p ∈ q.primeFactors, (-phase p (shift N s)) =
      (μ q:ℂ) * Complex.exp (-(line s)*(len N q:ℂ)) := by
  rw [Finset.prod_neg,moebius_apply_of_squarefree hq,
    ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hq.ne_zero).mpr hq,
    cardDistinctFactors_eq_card_primeFactors]
  push_cast
  congr 1
  unfold phase
  rw [← Complex.exp_sum,← Finset.sum_mul,Finset.sum_neg_distrib,← Complex.ofReal_sum,
    ← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),
    ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hq,len,shift,Complex.ofReal_div]
  congr 1
  ring

lemma Transform.read (h : Transform F f) (N : ℕ) (hq : Squarefree q) :
    contour (fun s => f s * branch N q s) = (F.read N q : ℂ) := by
  have he (s : ℝ) : f s * branch N q s =
      ∑ d ∈ q.divisors, (μ d:ℂ) * (f s * Complex.exp (-(line s)*(len N d:ℂ))) := by
    simp only [branch,sub_eq_add_neg]
    rw [expand_one hq (fun p => -phase p (shift N s)),Finset.mul_sum]
    exact Finset.sum_congr rfl fun d hd => by
      rw [prod_phase N (sf_dvd hq hd)]
      ring
  simp_rw [he]
  rw [contour_sum q.divisors (f := fun d s => (μ d:ℂ) *
      (f s * Complex.exp (-(line s)*(len N d:ℂ))))
    (fun d _ => (inverse_integrable h.integrable _).const_mul _),Cut.read,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [contour_mul,← inverse,h.invert (len_nonneg _ _),Cut.term,Complex.ofReal_mul]
  push_cast
  rfl

lemma B_norm {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖B x y‖ ≤ 3 := by
  have h : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  exact (norm_sub_le _ _).trans (by linarith [norm_sub_le (x*y) x])

lemma atom_integrable (hf : Decay f) (hg : Decay g) (hN : 1 < N) (q : ℕ) :
    Integrable (atom f g N q) planar := by
  have hc : Continuous (block N q) := by unfold block Bp B phase shift line; fun_prop
  have hm := (weight_measurable hf hg).mul hc.aestronglyMeasurable
  apply ((hf.integrable.mul_prod hg.integrable).norm.mul_const
    (3^(q.primeFactors.card):ℝ)).mono' hm
  filter_upwards with x
  change ‖weight f g x * block N q x‖ ≤ ‖weight f g x‖ * 3^q.primeFactors.card
  rw [norm_mul,block,norm_prod,← Finset.prod_const]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun p _ => B_norm (phase_bound p (shift_pos hN x.1).le) (phase_bound p (shift_pos hN x.2).le)))
    (norm_nonneg _)

lemma atom_sum (hf : Transform F f) (hg : Transform G g) (hN : 1 < N) (hq : Squarefree q) :
    ∑ d ∈ q.divisors, twice (atom f g N d) =
      ∑ d ∈ q.divisors, (F.coeff G N d:ℂ) := by
  rw [← twice_sum q.divisors (fun d _ => atom_integrable hf.toDecay hg.toDecay hN d),
    ← Complex.ofReal_sum,← Cut.read_mul,Complex.ofReal_mul,← hf.read N hq,← hg.read N hq]
  have he (x : Plane) : ∑ d ∈ q.divisors, atom f g N d x =
      (f x.1 * branch N q x.1)*(g x.2 * branch N q x.2) := by
    unfold atom weight block branch
    rw [← Finset.mul_sum,← expand_one hq (fun p => Bp p (shift N x.1) (shift N x.2)),
      mul_mul_mul_comm (f x.1) _ (g x.2),← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun _ _ => by unfold Bp B; ring
  simp_rw [he,twice,contour_mul]
  rw [mul_comm,← contour_mul]
  apply congrArg contour
  funext s
  exact mul_comm _ _

theorem coefficient (hf : Transform F f) (hg : Transform G g) (hN : 1 < N)
    (hq : Squarefree q) : twice (atom f g N q) = (F.coeff G N q:ℂ) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    have he := atom_sum hf hg hN hq
    have hm : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hq.ne_zero⟩
    rw [← Finset.add_sum_erase _ _ hm,← Finset.add_sum_erase _ (fun d => (F.coeff G N d:ℂ)) hm] at he
    have hs : ∑ d ∈ q.divisors.erase q, twice (atom f g N d) =
        ∑ d ∈ q.divisors.erase q, (F.coeff G N d:ℂ) := by
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨hn,ht⟩ := Finset.mem_erase.mp hd
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hq.ne_zero)
        (Nat.dvd_of_mem_divisors ht)) hn) (sf_dvd hq ht)
    rw [hs] at he
    exact add_right_cancel he

end SpectralChen.Mellin
end
end

-- MellinExhaust.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter Wave SpectralChen.Matrix

abbrev Primes := Finset Nat.Primes
def selected (N : ℕ) (S : Primes) := (S.image (fun p => p.val)).filter (fun p => ¬p ∣ N)
def modulus (N : ℕ) (S : Primes) := ∏ p ∈ selected N S, p

variable {N q : ℕ} {S : Primes}

lemma selected_prime (N : ℕ) (S : Primes) : ∀ p ∈ selected N S, Nat.Prime p := by
  intro p hp
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
  exact t.prop

lemma modulus_sf (N : ℕ) (S : Primes) : Squarefree (modulus N S) :=
  squarefree_subproduct (selected_prime N S)

lemma selected_eq (N : ℕ) (S : Primes) : (modulus N S).primeFactors = selected N S :=
  Nat.primeFactors_prod (selected_prime N S)

lemma modulus_cp (hN : N ≠ 0) (S : Primes) : (modulus N S).Coprime N := by
  rw [← Nat.disjoint_primeFactors (modulus_sf N S).ne_zero hN,selected_eq,Finset.disjoint_left]
  exact fun _ hp hn => (Finset.mem_filter.mp hp).2 (Nat.dvd_of_mem_primeFactors hn)

lemma modulus_member (hq : Squarefree q) (hc : q.Coprime N) :
    ∀ᶠ S : Primes in atTop, q ∈ (modulus N S).divisors := by
  have hh : ∀ᶠ S : Primes in atTop, ∀ p ∈ q.primeFactors, p ∈ selected N S := by
    apply (eventually_all_finset _).mpr
    intro p hp
    let t : Nat.Primes := ⟨p,Nat.prime_of_mem_primeFactors hp⟩
    filter_upwards [eventually_ge_atTop ({t} : Primes)] with S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t,hS (Finset.mem_singleton_self _),rfl⟩,
      coprime_skip hc t.prop (Nat.dvd_of_mem_primeFactors hp)⟩
  filter_upwards [hh] with S hS
  have hn := (modulus_sf N S).ne_zero
  refine Nat.mem_divisors.mpr ⟨?_,hn⟩
  have ht : q.primeFactors ⊆ (modulus N S).primeFactors := by
    rw [selected_eq]
    exact fun p hp => hS p hp
  simpa only [Nat.prod_primeFactors_of_squarefree hq] using
    (Nat.prod_primeFactors_dvd_iff hn).mpr ht

lemma ready (b : Band) (N : ℕ) :
    ∀ᶠ S : Primes in atTop, b.mods N ⊆ (modulus N S).divisors := by
  have hh : ∀ᶠ S : Primes in atTop, ∀ q ∈ b.mods N, q ∈ (modulus N S).divisors := by
    apply (eventually_all_finset _).mpr
    intro q hq
    exact modulus_member (Band.mem.mp hq).2.1 (Band.mem.mp hq).2.2.1
  exact hh.mono fun _ h _ hp => h _ hp

lemma outside {b : Band} (hN : 1 < N) (hb : b.size ≤ 1)
    (hq : q ∈ (modulus N S).divisors) (hn : q ∉ b.mods N) : b.cf N q = 0 := by
  by_contra ht
  obtain ⟨hs,hl⟩ := Cut.coeff_support ht
  have hp := Nat.pos_of_mem_divisors hq
  apply hn
  refine Band.mem.mpr ⟨⟨hp,?_⟩,hs,(modulus_cp (by omega : N ≠ 0) S).of_dvd_left
    (Nat.dvd_of_mem_divisors hq),hl⟩
  have hx : len N q < 1 := hl.trans_le hb
  have hL := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have hy := (div_lt_one hL).mp hx
  have hh : (q:ℝ) < N := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hy
  exact_mod_cast hh.le

lemma prime_reindex (N : ℕ) (S : Primes) (F : ℕ → ℂ) :
    ∏ p ∈ S, (if p.val ∣ N then (1:ℂ) else F p) =
      ∏ p ∈ (modulus N S).primeFactors, F p := by
  rw [selected_eq,selected,Finset.prod_filter,Finset.prod_image
    (show Function.Injective (fun p : Nat.Primes => p.val) from Subtype.val_injective).injOn]
  exact Finset.prod_congr rfl (fun _ _ => by simp)

lemma prime_star_reindex {r : ℕ} (hc : r.Coprime N) (S : Primes) (s t : ℝ) :
    ∏ p ∈ S, rawStar N r (shift N s) (shift N t) p =
      ∏ p ∈ (modulus N S).primeFactors, (if p ∣ r then
        Bp p (shift N s) (shift N t)/((p:ℂ)-1) else 1+Bp p (shift N s) (shift N t)/((p:ℂ)-1)) := by
  rw [← prime_reindex]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : p.val ∣ r
  · simp [rawStar,h,coprime_skip hc p.prop h]
  · simp [rawStar,raw₁,h]

end SpectralChen.Mellin
end
end

-- MellinNet.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter MeasureTheory
open scoped Topology

def price (N : ℕ) (p : Nat.Primes) := 6*(p:ℝ)^(-(1/Real.log N)-1)

lemma price_sum {N : ℕ} (hn : 1 < N) : Summable (price N) := by
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  exact (Nat.Primes.summable_rpow.mpr
    (show -(1/Real.log N)-1 < -1 by linarith [one_div_pos.mpr hl])).mul_left 6

lemma price_pos (N : ℕ) (p : Nat.Primes) : 0 ≤ price N p := by unfold price; positivity

lemma price_eq (N : ℕ) (p : Nat.Primes) :
    price N p = 6*(p:ℝ)^(-(1/Real.log N))/(p:ℝ) := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast p.prop.pos
  rw [price,Real.rpow_sub hp,Real.rpow_one,mul_div_assoc]

lemma Bp_norm {N : ℕ} (hn : 1 < N) (p : Nat.Primes) (s t : ℝ) :
    ‖Bp p (shift N s) (shift N t)‖ ≤ 3*(p:ℝ)^(-(1/Real.log N)) := by
  have hx := shift_phase_norm N p.prop.pos s
  have hy := shift_phase_norm N p.prop.pos t
  have h := phase_bound p (shift_pos hn s).le
  unfold Bp B
  apply (norm_sub_le _ _).trans
  apply le_trans (add_le_add (norm_sub_le _ _) le_rfl)
  rw [norm_mul]
  linarith [mul_le_of_le_one_left (norm_nonneg (phase p (shift N t))) h]

lemma raw₀_bound {N : ℕ} (hn : 1 < N) (s t : ℝ) (p : Nat.Primes) :
    ‖raw₀ N (shift N s) (shift N t) p - 1‖ ≤ price N p := by
  rw [raw₀]
  split
  · rw [sub_self,norm_zero]; exact price_pos _ _
  rw [add_sub_cancel_left,norm_div,Complex.norm_natCast,price_eq]
  exact div_le_div_of_nonneg_right ((Bp_norm hn p s t).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) (by positivity)

lemma price_phi {N : ℕ} (hn : 1 < N) (s t : ℝ) (p : Nat.Primes) :
    ‖Bp p (shift N s) (shift N t) / ((p:ℂ)-1)‖ ≤ price N p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have hh : ‖(p:ℂ)-1‖ = (p:ℝ)-1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  rw [price_eq,norm_div,hh]
  apply le_trans (div_le_div_of_nonneg_right (Bp_norm hn p s t) (by linarith))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h : 0 ≤ (p:ℝ)^(-(1/Real.log N)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hp h]

lemma raw₁_bound {N : ℕ} (hn : 1 < N) (s t : ℝ) (p : Nat.Primes) :
    ‖raw₁ N (shift N s) (shift N t) p - 1‖ ≤ price N p := by
  rw [raw₁]
  split
  · rw [sub_self,norm_zero]; exact price_pos _ _
  rw [add_sub_cancel_left]
  exact price_phi hn s t p

lemma raw₂_bound {N : ℕ} (hn : 1 < N) (s t a b : ℝ) (p : Nat.Primes) :
    ‖raw₂ N (shift N s) (shift N t) (shift N a) (shift N b) p - 1‖ ≤ price N p := by
  rw [raw₂]
  split
  · rw [sub_self,norm_zero]; exact price_pos _ _
  rw [add_sub_cancel_left,norm_div,Complex.norm_natCast,price_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_add_le _ _).trans (by linarith [Bp_norm hn p s t,Bp_norm hn p a b])

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {N : ℕ}

lemma local_limit (hn : 1 < N) (F : Nat.Primes → ℂ) (hb : ∀ p, ‖F p-1‖ ≤ price N p) :
    HasProd F (∏' p, F p) := by
  have hs := (price_sum hn).of_nonneg_of_le (fun _ => norm_nonneg _) hb
  have hh : Multipliable F := by simpa using multipliable_one_add_of_summable hs
  exact hh.hasProd

lemma price_inc {p : Nat.Primes} {z : ℂ} (h : ‖z-1‖ ≤ price N p) : ‖z‖ ≤ 1+price N p := by
  have ht := (norm_sub_norm_le _ _).trans h
  rw [norm_one] at ht
  linarith

lemma net_limit (hn : 1 < N) (F : α → Nat.Primes → ℂ) (K : α → ℂ)
    (hF : ∀ x, HasProd (F x) (K x)) (hm : ∀ p, StronglyMeasurable (fun x => F x p))
    (hb : ∀ x p, ‖F x p‖ ≤ 1+price N p) (w : α → ℂ) (hw : Integrable w μ)
    (A : (α → ℂ) → ℂ) (d : ℂ)
    (hA : ∀ g, Integrable g μ → A g = (∫ p, g p ∂μ)/d) :
    Tendsto (fun S : Primes => A (fun x => w x * ∏ p ∈ S, F x p))
      atTop (𝓝 (A (fun x => w x * K x))) := by
  apply normalized_dct (hw.norm.mul_const (Real.exp (∑' p, price N p))) _ _ _ A d hA
  · intro S
    have h : StronglyMeasurable (fun x => ∏ p ∈ S, F x p) := by fun_prop
    exact hw.1.mul h.aestronglyMeasurable
  · filter_upwards with S
    intro x
    rw [norm_mul,norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hb x p)).trans
      ((Real.prod_one_add_le_exp_sum S (price_pos N)).trans
        (Real.exp_le_exp.mpr ((price_sum hn).sum_le_tsum S (fun p _ => price_pos _ p))))
  · exact fun x => Tendsto.const_mul (w x) (hF x)

end SpectralChen.Mellin
end
end

-- MellinFinite.lean
section
noncomputable section
namespace SpectralChen.Mellin
open SpectralChen.Matrix MeasureTheory Filter

structure Realizes (b : Band) (f g : ℝ → ℂ) : Prop where
  first : Transform b.fst f
  second : Transform b.snd g
  size : b.size ≤ 1

variable {b c : Band} {f g u v : ℝ → ℂ} {N : ℕ}

lemma Realizes.weight_integrable (h : Realizes b f g) : Integrable (weight f g) planar :=
  h.first.integrable.mul_prod h.second.integrable

lemma Realizes.atom (h : Realizes b f g) (hn : 1 < N) (d : ℕ) :
    Integrable (Mellin.atom f g N d) planar :=
  atom_integrable h.first.toDecay h.second.toDecay hn d

lemma Realizes.extract (h : Realizes b f g) (hn : 1 < N) (S : Primes) (d : ℕ)
    (hd : d ∈ (modulus N S).divisors) :
    twice (Mellin.atom f g N d) = (b.cf N d : ℂ) :=
  coefficient h.first h.second hn (sf_dvd (modulus_sf N S) hd)

theorem Realizes.eval_one (h : Realizes b f g) (hn : 1 < N)
    (S : Primes) (hs : b.mods N ⊆ (modulus N S).divisors) (w : ℕ → ℂ) :
    twice (fun x => weight f g x *
      ∑ d ∈ (modulus N S).divisors, w d * block N d x) =
      ∑ d ∈ b.mods N, w d * (b.cf N d:ℂ) := by
  let M := (modulus N S).divisors
  let W (d : ℕ) (x : Plane) := w d * Mellin.atom f g N d x
  have hi (d : ℕ) (_ : d ∈ M) : Integrable (W d) planar := (h.atom hn d).const_mul _
  have he (x : Plane) : weight f g x * (∑ d ∈ M, w d*block N d x) = ∑ d ∈ M, W d x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  change twice (fun x => weight f g x * ∑ d ∈ M, w d * block N d x) = _
  simp_rw [he]
  rw [twice_sum M hi]
  refine Eq.trans (b := ∑ d ∈ M, w d * (b.cf N d:ℂ)) ?_ ?_
  · apply Finset.sum_congr rfl
    intro d hd
    unfold W
    rw [twice_mul,h.extract hn S d hd]
  · exact (Finset.sum_subset hs (fun d hd hnd => by simp [outside hn h.size hd hnd])).symm

theorem Realizes.eval_two (h : Realizes b f g) (j : Realizes c u v) (hn : 1 < N)
    (S : Primes) (hs : b.mods N ⊆ (modulus N S).divisors)
    (ht : c.mods N ⊆ (modulus N S).divisors) (w : ℕ → ℕ → ℂ) :
    four (fun x => twiceWeight f g u v x *
      ∑ q ∈ (modulus N S).divisors, ∑ l ∈ (modulus N S).divisors,
        w q l * (block N l x.1 * block N q x.2)) =
      ∑ q ∈ c.mods N, ∑ l ∈ b.mods N, w q l * ((b.cf N l:ℂ)*(c.cf N q:ℂ)) := by
  let M := (modulus N S).divisors
  let W (q l : ℕ) (x : Four) := w q l *
    (Mellin.atom f g N l x.1 * Mellin.atom u v N q x.2)
  have hi (q l : ℕ) (_ : l ∈ M) : Integrable (W q l) fourfold :=
    ((h.atom hn l).mul_prod (j.atom hn q)).const_mul _
  have ho (q : ℕ) (_ : q ∈ M) : Integrable (fun x => ∑ l ∈ M, W q l x) fourfold :=
    integrable_finsetSum M (hi q)
  have he (x : Four) : twiceWeight f g u v x * (∑ q ∈ M, ∑ l ∈ M,
      w q l * (block N l x.1 * block N q x.2)) = ∑ q ∈ M, ∑ l ∈ M, W q l x := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l _ => ?_
    unfold W twiceWeight Mellin.atom
    ring
  change four (fun x => twiceWeight f g u v x * ∑ q ∈ M, ∑ l ∈ M,
      w q l * (block N l x.1 * block N q x.2)) = _
  simp_rw [he]
  rw [four_sum M ho]
  refine Eq.trans (b := ∑ q ∈ M, ∑ l ∈ M, w q l * ((b.cf N l:ℂ)*(c.cf N q:ℂ))) ?_ ?_
  · apply Finset.sum_congr rfl
    intro q hq
    rw [four_sum M (hi q)]
    apply Finset.sum_congr rfl
    intro l hl
    unfold W
    rw [four_mul,four_split,h.extract hn S l hl,j.extract hn S q hq]
  · symm
    refine Eq.trans (b := ∑ q ∈ c.mods N, ∑ l ∈ M, w q l * ((b.cf N l:ℂ)*(c.cf N q:ℂ))) ?_ ?_
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_subset hs
        (fun _ hd hnd => by simp [outside hn h.size hd hnd])
    · exact Finset.sum_subset ht (fun _ hd hnd => by simp [outside hn j.size hd hnd])

end SpectralChen.Mellin
end
end

-- MellinEval.lean
section
noncomputable section
namespace SpectralChen.Mellin
open SpectralChen.Matrix Filter MeasureTheory
open scoped Topology

variable {N r : ℕ} {b : Band} {f g : ℝ → ℂ}

theorem Realizes.transfer (h : Realizes b f g) (hn : 1 < N)
    (P : Plane → Nat.Primes → ℂ) (K : Plane → ℂ) (w : ℕ → ℂ)
    (hp : ∀ x, HasProd (P x) (K x))
    (hm : ∀ p, Continuous (fun x => P x p)) (hb : ∀ x p, ‖P x p‖ ≤ 1 + price N p)
    (hex : ∀ᶠ S : Primes in atTop, ∀ x, ∏ p ∈ S, P x p =
      ∑ d ∈ (modulus N S).divisors, w d * block N d x) :
    twice (fun x => weight f g x * K x) = ∑ d ∈ b.mods N, w d * (b.cf N d:ℂ) := by
  have ht := net_limit hn P K hp (fun p => (hm p).stronglyMeasurable) hb (weight f g)
    h.weight_integrable twice scale₂ (fun _ => twice_eq)
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [hex,ready b N] with S hS hr
  simp_rw [hS]
  exact (h.eval_one hn S hr w).symm

theorem Realizes.I₁_eq (h : Realizes b f g) (hn : 1 < N) :
    I₁ f g N = ((∑ q ∈ b.mods N, b.cf N q / (q.totient:ℝ):ℝ):ℂ) := by
  let P (x : Plane) := raw₁ N (shift N x.1) (shift N x.2)
  have ha (x : Plane) := local_limit hn (P x) (raw₁_bound hn x.1 x.2)
  refine Eq.trans (h.transfer hn P (fun x => ∏' p, P x p) (fun q => (q.totient:ℂ)⁻¹)
    ha ?_ (fun x p => price_inc (raw₁_bound hn x.1 x.2 p)) ?_) ?_
  · intro p
    unfold P raw₁ Bp B phase shift line
    split <;> fun_prop
  · filter_upwards with S
    intro x
    let F (p : ℕ) := Bp p (shift N x.1) (shift N x.2) / ((p:ℂ)-1)
    change ∏ p ∈ S, (if p.val ∣ N then 1 else 1+F p) = _
    rw [prime_reindex N S (fun p => 1+F p),expand_one (modulus_sf N S)]
    apply Finset.sum_congr rfl
    intro q hq
    unfold F
    rw [Finset.prod_div_distrib,totient_cast (sf_dvd (modulus_sf N S) hq),div_eq_mul_inv,mul_comm]
    rfl
  · push_cast
    exact Finset.sum_congr rfl fun _ _ => by rw [div_eq_mul_inv,mul_comm]

theorem Realizes.IStar_eq (h : Realizes b f g) (hn : 1 < N) (he : 2 ∣ N)
    (hr : Squarefree r) (hc : r.Coprime N) :
    IStar f g N r = ((∑ q ∈ b.mods N, if r ∣ q then b.cf N q / (q.totient:ℝ) else 0:ℝ):ℂ) := by
  let P (x : Plane) := rawStar N r (shift N x.1) (shift N x.2)
  have ha (x : Plane) : HasProd (P x) (∏' p, P x p) :=
    (forced_product (by omega) he hr.ne_zero hc (shift_pos hn x.1)
      (shift_pos hn x.2)).multipliable.hasProd
  refine Eq.trans (h.transfer hn P (fun x => ∏' p, P x p)
    (fun q => if r ∣ q then (q.totient:ℂ)⁻¹ else 0) ha ?_ ?_ ?_) ?_
  · intro p
    by_cases hp : p.val ∣ r <;> by_cases hq : p.val ∣ N <;>
      simp only [P,rawStar,raw₁,hp,hq,ite_true,ite_false,Bp,B,phase,shift,line] <;> fun_prop
  · intro x p
    unfold P rawStar
    split
    · exact (price_phi hn x.1 x.2 p).trans (le_add_of_nonneg_left zero_le_one)
    · exact price_inc (raw₁_bound hn x.1 x.2 p)
  · filter_upwards [modulus_member hr hc] with S hS
    intro x
    unfold P
    rw [prime_star_reindex hc,expand_forced (modulus_sf N S) (Nat.dvd_of_mem_divisors hS)
      (fun p => Bp p (shift N x.1) (shift N x.2)/((p:ℂ)-1))]
    apply Finset.sum_congr rfl
    intro q hq
    split
    · rw [Finset.prod_div_distrib,totient_cast (sf_dvd (modulus_sf N S) hq),div_eq_mul_inv,mul_comm]
      rfl
    · rw [zero_mul]
  · rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro q _
    split <;> simp [div_eq_mul_inv,mul_comm]

theorem Realizes.I₀_eq (h : Realizes b f g) (hn : 1 < N) :
    I₀ f g N = (N.totient:ℂ)/N * ((∑ q ∈ b.mods N, b.cf N q / (q:ℝ):ℝ):ℂ) := by
  let P (x : Plane) := raw₀ N (shift N x.1) (shift N x.2)
  have ha (x : Plane) := local_limit hn (P x) (raw₀_bound hn x.1 x.2)
  have ht := h.transfer hn P (fun x => ∏' p, P x p) (fun q => (q:ℂ)⁻¹) ha
    (by intro p; unfold P raw₀ Bp B phase shift line; split <;> fun_prop)
    (fun x p => price_inc (raw₀_bound hn x.1 x.2 p)) (by
      filter_upwards with S
      intro x
      let F (p : ℕ) := Bp p (shift N x.1) (shift N x.2) / p
      change ∏ p ∈ S, (if p.val ∣ N then 1 else 1+F p) = _
      rw [prime_reindex N S (fun p => 1+F p),expand_one (modulus_sf N S)]
      apply Finset.sum_congr rfl
      intro q hq
      unfold F
      rw [Finset.prod_div_distrib,product_cast (sf_dvd (modulus_sf N S) hq),div_eq_mul_inv,mul_comm]
      rfl)
  change twice (fun x => weight f g x * ((N.totient:ℂ)/N * ∏' p, P x p)) = _
  simp_rw [mul_left_comm (weight f g _) ((N.totient:ℂ)/N)]
  rw [twice_mul,ht]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by rw [div_eq_mul_inv,mul_comm]

end SpectralChen.Mellin
end
end

-- MellinDouble.lean
section
noncomputable section
namespace SpectralChen.Mellin
open SpectralChen.Matrix Filter MeasureTheory
open scoped Topology

variable {N : ℕ} {b c : Band} {f g u v : ℝ → ℂ}

theorem Realizes.I₂_eq (h : Realizes b f g) (j : Realizes c u v) (hn : 1 < N) :
    I₂ f g u v N = (N.totient:ℂ)/N * ∑ q ∈ c.mods N, ∑ l ∈ b.mods N,
      (if l.Coprime q then (1:ℂ)/l/q else 0) * ((b.cf N l:ℂ)*(c.cf N q:ℂ)) := by
  let P (x : Four) := raw₂ N (shift N x.1.1) (shift N x.1.2) (shift N x.2.1) (shift N x.2.2)
  let K (x : Four) := ∏' p, P x p
  let w (q l : ℕ) := if l.Coprime q then (1:ℂ)/l/q else 0
  have ha (x : Four) := local_limit hn (P x) (raw₂_bound hn x.1.1 x.1.2 x.2.1 x.2.2)
  have hm (p : Nat.Primes) : Continuous (fun x => P x p) := by
    unfold P raw₂ Bp B phase shift line
    split <;> fun_prop
  have ht := net_limit hn P K ha (fun p => (hm p).stronglyMeasurable)
    (fun x p => price_inc (raw₂_bound hn x.1.1 x.1.2 x.2.1 x.2.2 p))
    (twiceWeight f g u v) (h.weight_integrable.mul_prod j.weight_integrable)
    four (scale₂*scale₂) (fun _ => four_eq)
  have hex (S : Primes) (x : Four) : ∏ p ∈ S, P x p =
      ∑ q ∈ (modulus N S).divisors, ∑ l ∈ (modulus N S).divisors,
        w q l * (block N l x.1 * block N q x.2) := by
    let F (p : ℕ) := Bp p (shift N x.1.1) (shift N x.1.2)
    let G (p : ℕ) := Bp p (shift N x.2.1) (shift N x.2.2)
    change ∏ p ∈ S, (if p.val ∣ N then 1 else 1+(F p+G p)/p) = _
    rw [prime_reindex N S (fun p => 1+(F p+G p)/p)]
    simp_rw [add_div]
    rw [expand_two (modulus_sf N S) (fun p => F p/p) (fun p => G p/p)]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.prod_div_distrib,product_cast (sf_dvd (modulus_sf N S) hq),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    unfold w
    split
    · rw [Finset.prod_div_distrib,product_cast (sf_dvd (modulus_sf N S) hl)]
      unfold F G block
      ring
    · simp
  have heq : four (fun x => twiceWeight f g u v x * K x) =
      ∑ q ∈ c.mods N, ∑ l ∈ b.mods N, w q l * ((b.cf N l:ℂ)*(c.cf N q:ℂ)) := by
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    filter_upwards [ready b N,ready c N] with S hs hc
    simp_rw [hex]
    exact (h.eval_two j hn S hs hc w).symm
  change four (fun x => twiceWeight f g u v x * ((N.totient:ℂ)/N * K x)) = _
  simp_rw [mul_left_comm (twiceWeight f g u v _) ((N.totient:ℂ)/N)]
  rw [four_mul,heq]

end SpectralChen.Mellin
end
end
