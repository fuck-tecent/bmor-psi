import Conjectures.Goldbach.ZwsCentral.Part08
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Topology.Algebra.Order.Field

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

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

-- UnitInterval.lean
section
noncomputable section
namespace SpectralChen.Matrix

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def interval (N : ℕ) := Finset.Ioc ((N-1)/4) (3*N/4)
def count (s : Finset ℕ) (q : ℕ) : ℝ := ((s.filter (fun m => q ∣ m)).card : ℝ)

theorem interval_center {N : ℕ} (hN : 0 < N) :
    center N = (interval N).filter fun m => m.Coprime N := by
  ext m
  simp only [mem_center,interval,Finset.mem_filter, Finset.mem_Ioc]
  omega

lemma count_sum (s : Finset ℕ) (q : ℕ) :
    count s q = ∑ m ∈ s, if q ∣ m then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma raw_count (N q : ℕ) :
    count (interval N) q = ((3*N/(4*q) : ℕ) : ℝ) - (((N-1)/(4*q) : ℕ) : ℝ) := by
  let u := (3*N)/4
  let l := (N-1)/4
  have h : l ≤ u := by dsimp [l,u]; omega
  have hh : Finset.Ioc l u = Finset.Ioc 0 u \ Finset.Ioc 0 l := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_sdiff]
    omega
  have hsub : (Finset.Ioc 0 l).filter (q ∣ ·) ⊆ (Finset.Ioc 0 u).filter (q ∣ ·) := by
    intro n hn
    simp only [Finset.mem_Ioc,Finset.mem_filter] at hn ⊢
    exact ⟨⟨hn.1.1,hn.1.2.trans h⟩,hn.2⟩
  change (((Finset.Ioc l u).filter (q ∣ ·)).card : ℝ) = _
  have hx : ((Finset.Ioc 0 u \ Finset.Ioc 0 l).filter (q ∣ ·)) =
      (Finset.Ioc 0 u).filter (q ∣ ·) \ (Finset.Ioc 0 l).filter (q ∣ ·) := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [hh, hx, Finset.card_sdiff_of_subset hsub,Nat.cast_sub
    (Finset.card_le_card hsub),Nat.Ioc_filter_dvd_card_eq_div,Nat.Ioc_filter_dvd_card_eq_div]
  simp [l,u,Nat.div_div_eq_div_mul]

lemma floor_bounds (x : ℕ) {k : ℕ} (hk : 0 < k) :
    ((x/k : ℕ) : ℝ)*k ≤ x ∧ (x:ℝ) < (((x/k:ℕ):ℝ)+1)*k := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self x k
  · rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ x hk

theorem interval_error {N q : ℕ} (hN : 0 < N) (hq : 0 < q) :
    |count (interval N) q - (N:ℝ)/(2*q)| ≤ 2 := by
  have ht : 0 < 4*q := by omega
  have h : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℝ) < q := by linarith
  obtain ⟨hu,hu'⟩ := floor_bounds (3*N) ht
  obtain ⟨hl,hl'⟩ := floor_bounds (N-1) ht
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hN,Nat.cast_one] at hu hu' hl hl'
  rw [raw_count,abs_le]
  constructor <;> field_simp <;> linarith

lemma moebius_coprime {N : ℕ} (hN : N ≠ 0) (m : ℕ) :
    (∑ d ∈ N.divisors, if d ∣ m then (μ d : ℝ) else 0) =
    if m.Coprime N then (1:ℝ) else 0 := by
  have hg : m.gcd N ≠ 0 := by simp [Nat.gcd_eq_zero_iff,hN]
  have hs : N.divisors.filter (· ∣ m) = (m.gcd N).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hN, hg, and_comm]
  rw [← Finset.sum_filter,hs]
  have hh := congrArg (fun f : ArithmeticFunction ℤ => f (m.gcd N)) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at hh
  simp only [Nat.coprime_iff_gcd_eq_one]
  have he := congrArg (Int.cast : ℤ → ℝ) hh
  push_cast at he
  exact he

theorem totient_sum {N : ℕ} (hN : 0 < N) :
    (∑ d ∈ N.divisors, (μ d : ℝ) * ((N:ℝ)/d)) = (N.totient:ℝ) := by
  have h := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun m => (m.totient : ℝ)) (g := fun m => (m : ℝ))).mp
    (fun m _ => by exact_mod_cast Nat.sum_totient m) N hN
  rw [Nat.sum_divisorsAntidiagonal (fun x y => (μ x : ℝ) * y)] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]

theorem unit_count {N q : ℕ} (hN : 0 < N) (hc : q.Coprime N) :
    count (center N) q = ∑ d ∈ N.divisors, (μ d : ℝ) * count (interval N) (d*q) := by
  rw [interval_center hN, count_sum,Finset.sum_filter]
  simp_rw [count_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  trans (if q ∣ m then (∑ d ∈ N.divisors, if d ∣ m then (μ d : ℝ) else 0) else 0)
  · rw [moebius_coprime hN.ne']
    split <;> split <;> simp_all
  · rw [Finset.ite_sum_zero]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdq : d.Coprime q := hc.symm.of_dvd_left (Nat.dvd_of_mem_divisors hd)
    have hi : d*q ∣ m ↔ d ∣ m ∧ q ∣ m :=
      ⟨fun h => ⟨(dvd_mul_right d q).trans h,(dvd_mul_left q d).trans h⟩,
       fun h => hdq.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases ht : q ∣ m <;> by_cases hu : d ∣ m <;> simp [ht,hu,hi]

theorem unit_error {N q : ℕ} (hN : 0 < N) (hq : 0 < q) (hc : q.Coprime N) :
    |count (center N) q - (N.totient:ℝ)/(2*q)| ≤ 2 * N.divisors.card := by
  have hmain : (N.totient:ℝ)/(2*q) =
      ∑ d ∈ N.divisors, (μ d : ℝ) * ((N:ℝ)/(2*(d*q:ℕ))) := by
    rw [← totient_sum hN,div_eq_mul_inv,Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast
    ring
  rw [unit_count hN hc,hmain,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ N.divisors, (2:ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [← mul_sub,abs_mul]
      have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
        (interval_error hN (Nat.mul_pos (Nat.pos_of_mem_divisors hd) hq))
    _ = _ := by simp [mul_comm]

end SpectralChen.Matrix
end
end

-- ResidueLimits.lean
section
noncomputable section
namespace SpectralChen.Matrix
open Filter Wave
open scoped Topology Classical

def density (N : ℕ) : ℝ := singularSeries N / Real.log N
def volume (N : ℕ) : ℝ := (N : ℝ) / (2 * Real.log N)

lemma normal (N : ℕ) : H N = volume N * density N := by
  unfold H scale volume density
  rw [div_mul_div_comm]
  ring_nf

def moduli (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun q => Nat.Coprime q N ∧ len N q < 1/2 - gap)

theorem sub_moduli {b : Band} (hb : b.size ≤ 1/2 - gap) (N : ℕ) :
    b.mods N ⊆ moduli N := by
  intro q hq
  obtain ⟨hq',_,hc,hx⟩ := Band.mem.mp hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hq', hc, hx.trans_le hb⟩

def response (b : Band) (E : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ q ∈ b.mods N, b.cf N q * E N q) / H N

def normError (E : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ q ∈ moduli N, (q.divisors.card : ℝ)^2 * |E N q|) / H N

theorem bounded_zero {u v : ℕ → ℝ}
    (hv : Tendsto v evenInfinity (𝓝 0))
    (h : ∀ᶠ N in evenInfinity, |u N| ≤ v N) : Tendsto u evenInfinity (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, hv.eventually (gt_mem_nhds hε)] with N hN hlt
  rw [Real.dist_eq, sub_zero]
  exact hN.trans_lt hlt

theorem response_zero {b : Band} (hb : b.size ≤ 1/2 - gap) {E : ℕ → ℕ → ℝ}
    (he : Tendsto (normError E) evenInfinity (𝓝 0)) :
    Tendsto (response b E) evenInfinity (𝓝 0) := by
  obtain ⟨C,hC,hb'⟩ := b.cf_bound
  refine bounded_zero (v := fun N => C * normError E N)
    (by simpa using he.const_mul C) ?_
  filter_upwards [eventually_even_ge 2] with N hN
  have hp := H_pos hN
  rw [response,normError,abs_div,abs_of_pos hp,← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ hp.le
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (sub_moduli hb N)
    (fun q _ _ => mul_nonneg hC (mul_nonneg (sq_nonneg _) (abs_nonneg (E N q)))))
  refine Finset.sum_le_sum fun q _ => ?_
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb' N q) (abs_nonneg _)

def mass (f : Sample) (N : ℕ) : ℝ := (∑ m ∈ center N, f N m) / volume N

def kernel (b : Band) (N : ℕ) : ℝ :=
  (∑ q ∈ b.mods N, b.cf N q / (q.totient : ℝ)) / density N

def slice (b : Band) (r : ℕ → ℕ) (N : ℕ) : ℝ :=
  (∑ q ∈ b.mods N, if r N ∣ q then b.cf N q / (q.totient : ℝ) else 0) / density N


structure Mellin (b : Band) (z : ℝ) : Prop where
  main : Tendsto (kernel b) evenInfinity (𝓝 z)
  multiples : ∀ r, Tendsto r evenInfinity atTop →
    Tendsto (slice b r) evenInfinity (𝓝 0)


def error (f : Sample) (r : ℕ → ℕ) (E : ℕ → ℝ) (N q : ℕ) : ℝ :=
  progression f N q -
    ((∑ m ∈ center N, f N m) + if r N ∣ q then volume N * E N else 0) /
      (q.totient : ℝ)


structure Distribution (f : Sample) (x : ℝ) : Prop where
  principal : Tendsto (mass f) evenInfinity (𝓝 x)
  estimate : ∃ (r : ℕ → ℕ) (E : ℕ → ℝ) (C : ℝ),
    Tendsto r evenInfinity atTop ∧ (∀ᶠ N in evenInfinity, |E N| ≤ C) ∧
    Tendsto (normError (error f r E)) evenInfinity (𝓝 0)

theorem decompose (f : Sample) (b : Band) (r : ℕ → ℕ) (E : ℕ → ℝ)
    {N : ℕ} (hN : 1 < N) :
    bracket f b.weight N =
      mass f N * kernel b N + E N * slice b r N + response b (error f r E) N := by
  have hv : volume N ≠ 0 := by
    intro h
    have hh := H_pos hN
    rw [normal,h,zero_mul] at hh
    exact lt_irrefl _ hh
  have eq : ∀ q : ℕ, b.cf N q * progression f N q =
      (∑ m ∈ center N, f N m) * (b.cf N q / q.totient) +
      volume N * E N * (if r N ∣ q then b.cf N q / (q.totient : ℝ) else 0) +
      b.cf N q * error f r E N q := by
    intro q
    unfold error
    split <;> ring
  rw [by_modulus]
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum, add_div,add_div, response, kernel, slice, mass, normal,div_mul_div_comm]
  congr 2
  rw [mul_assoc, mul_div_mul_left _ _ hv, mul_div_assoc]

theorem Distribution.pair {f : Sample} {x : ℝ} (hf : Distribution f x)
    {b : Band} {z : ℝ} (hb : b.size ≤ 1/2 - gap) (hz : Mellin b z) :
    Tendsto (bracket f b.weight) evenInfinity (𝓝 (x*z)) := by
  obtain ⟨r,E,C,hr,he,ht⟩ := hf.estimate
  have hx : Tendsto (fun N => E N * slice b r N) evenInfinity (𝓝 0) := by
    refine bounded_zero (v := fun N => C * |slice b r N|)
      (by simpa using (hz.multiples r hr).abs.const_mul C) ?_
    filter_upwards [he] with N hN
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hN (abs_nonneg _)
  have h := ((hf.principal.mul hz.main).add hx).add (response_zero hb ht)
  rw [add_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_even_ge 2] with N hN
  exact (decompose f b r E hN).symm

end SpectralChen.Matrix
end
end
