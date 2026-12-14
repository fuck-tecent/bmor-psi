import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIGrid

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset ArithmeticFunction
open scoped Classical
noncomputable section

-- Discard set and debit accounting for a fixed quadruple Q

def discardQ (X G : ℝ) (q n : ℕ) : Prop :=
  G ^ 4 < tau q ∨ G < tau n ∨ X - X / G ^ 12 < n

def droppedQ (Q : FormQuad) (X G : ℝ) (q c : ℕ) (w : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (windowQ Q X q c w).filter fun z => discardQ X G q (radForm Q.2.1 w * radForm Q.1 z)

def edgeQ (X G : ℝ) (n : ℕ) : ℝ := if X - X / G ^ 12 < n then 1 else 0

def debitQ (X G : ℝ) (q n : ℕ) : ℝ := (tau n ^ 6 + tau q ^ 2) / G + G ^ 5 * edgeQ X G n

lemma edgeQ_nonneg (X G : ℝ) (n : ℕ) : 0 ≤ edgeQ X G n := by unfold edgeQ; split <;> norm_num

lemma debitQ_nonneg {X G : ℝ} (hg : 0 < G) (q n : ℕ) : 0 ≤ debitQ X G q n := by
  have := edgeQ_nonneg X G n; unfold debitQ tau; positivity

lemma debitQ_bound {X G : ℝ} (hg : 1 ≤ G) {q n : ℕ} (h : discardQ X G q n) :
    tau n ^ 5 ≤ debitQ X G q n := by
  have hg0 : 0 < G := by linarith
  have hn : 0 ≤ tau n := by unfold tau; positivity
  have hq : 0 ≤ tau q := by unfold tau; positivity
  have he := edgeQ_nonneg X G n
  unfold debitQ
  rcases le_or_gt (tau n) G with h₁ | h₁
  · refine le_trans (pow_le_pow_left₀ hn h₁ 5) ?_
    rcases h with h₂ | h₂ | h₂
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [le_div_iff₀ hg0, ← pow_succ]
      have hG68 : G ^ 6 ≤ G ^ 8 := pow_le_pow_right₀ hg (by decide)
      have hq2 : G ^ 8 ≤ tau q ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h₂.le 2
        linarith only [this]
      exact le_add_of_nonneg_of_le (by positivity) (hG68.trans hq2)
    · exact (h₁.not_gt h₂).elim
    · rw [edgeQ, ite_eq_left h₂, mul_one]; exact le_add_of_nonneg_left (by positivity)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ hg0, pow_succ (tau n) 5]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h₁.le (by positivity)) (sq_nonneg _)

lemma droppedQ_per_modulus {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    {X G : ℝ} (hg : 1 ≤ G) (q c : ℕ) (W : Finset (ℤ × ℤ)) :
    ∑ w ∈ W, ((droppedQ Q X G q c w).card : ℝ) ≤
      ((56 * (a * b) ^ 3 : ℝ) ^ 2) * ∑ n ∈ Icc 1 ⌊X⌋₊ with n % q = c % q, debitQ X G q n := by
  have hg0 : 0 < G := by linarith
  let S := (W ×ˢ discQ Q.1 X).filter fun t =>
    (1 ≤ pairNormQ Q t ∧ pairNormQ Q t ≤ ⌊X⌋₊ ∧ pairNormQ Q t % q = c % q) ∧
      discardQ X G q (pairNormQ Q t)
  let T := (Icc 1 ⌊X⌋₊).filter fun n => n % q = c % q ∧ discardQ X G q n
  have hm (t : (ℤ × ℤ) × (ℤ × ℤ)) (ht : t ∈ S) : pairNormQ Q t ∈ T := by
    obtain ⟨_, ⟨hp, hu, he⟩, hd⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hu⟩, he, hd⟩
  calc
    _ = ∑ _t ∈ S, (1 : ℝ) := by
      unfold S; rw [sum_filter, sum_product]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, droppedQ, windowQ, filter_filter]; rfl
    _ ≤ ((56 * (a * b) ^ 3 : ℝ) ^ 2) * ∑ n ∈ T, debitQ X G q n := by
      rw [← sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ)), mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [sum_const, nsmul_eq_mul, mul_one]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (debitQ_bound hg (mem_filter.mp hn).2.2)
        (by positivity : (0 : ℝ) ≤ (56 * (a * b) ^ 3 : ℝ) ^ 2))
      unfold tau; exact_mod_cast pair_bound_Q ha hb hA hB S (mem_Icc.mp (mem_filter.mp hn).1).1
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => debitQ_nonneg hg0 q n)
      exact fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩

lemma edgeQ_card {X G : ℝ} (hg : 1 ≤ G) (hx : G ^ 12 ≤ X) :
    ∑ n ∈ Icc 1 ⌊X⌋₊, edgeQ X G n ≤ 2 * X / G ^ 12 := by
  have hx' := (one_le_pow₀ hg).trans hx
  have hx₀ : 0 ≤ X := by linarith
  have he : 0 ≤ X - X / G ^ 12 := sub_nonneg.mpr (div_le_self hx₀ (one_le_pow₀ hg))
  unfold edgeQ; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hs : ((Icc 1 ⌊X⌋₊).filter fun n : ℕ => X - X / G ^ 12 < n) ⊆ Ioc ⌊X - X / G ^ 12⌋₊ ⌊X⌋₊ := by
    intro n hn
    exact mem_Ioc.mpr ⟨(Nat.floor_lt he).mpr (mem_filter.mp hn).2, (mem_Icc.mp (mem_filter.mp hn).1).2⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (sub_le_self _ (by positivity))), mul_div_assoc]
  linarith [Nat.lt_floor_add_one (X - X / G ^ 12), Nat.floor_le hx₀, (one_le_div (by positivity)).mpr hx]

lemma weighted_moduli_sq {X : ℝ} {R : ℕ} {Qset : Finset ℕ} (hr : 1 ≤ R) (hR : (R : ℝ) ^ 2 ≤ X)
    (hs : Qset ⊆ Icc 1 R) (c : ℕ → ℕ) :
    ∑ q ∈ Qset, ∑ n ∈ Icc 1 ⌊X⌋₊, hits c n q * tau q ^ 2 ≤ 2 * X * (1 + Real.log R) ^ 4 := by
  have hx := (sq_nonneg _).trans hR
  calc
    _ ≤ ∑ q ∈ Qset, 2 * X * (tau q ^ 2 / q) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hp, hq'⟩ := mem_Icc.mp (hs hq)
      have h := double_hits (Y := X) c hp hp (by
        rw [← sq]; exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hq') 2).trans hR)
      have hsq (n : ℕ) : hits c n q * hits c n q = hits c n q := by unfold hits; split <;> simp
      simp only [Nat.lcm_self, hsq] at h
      rw [← sum_mul, show 2 * X * (tau q ^ 2 / q) = 2 * X * (1 / q) * tau q ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right h (by unfold tau; positivity)
    _ ≤ _ := by
      rw [← mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold tau; positivity)).trans ?_
      simpa using harmonic_majorant hr 2

lemma edgeQ_cost {X G : ℝ} {Qset : Finset ℕ} (hg : 1 ≤ G) (hx : G ^ 12 ≤ X) (c : ℕ → ℕ) :
    G ^ 5 * ∑ n ∈ Icc 1 ⌊X⌋₊, multiplicity Qset c n * edgeQ X G n ≤
      (2 * X + ∑ n ∈ Icc 1 ⌊X⌋₊, multiplicity Qset c n ^ 2) / G := by
  have hg' : 0 < G := by linarith
  rw [le_div_iff₀ hg', mul_right_comm, ← pow_succ, mul_sum]
  have ht := edgeQ_card hg hx
  rw [le_div_iff₀ (by positivity), mul_comm] at ht
  refine le_trans ?_ (add_le_add_left ht _)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  unfold edgeQ; split
  · rw [mul_one, mul_one]
    change G ^ 6 * multiplicity Qset c n ≤ G ^ 12 + multiplicity Qset c n ^ 2
    nlinarith only [sq_nonneg (G ^ 6 - multiplicity Qset c n),
      sq_nonneg (G ^ 6), sq_nonneg (multiplicity Qset c n)]
  · simp only [mul_zero, zero_add]; exact sq_nonneg _

def discardExp : ℕ := 2 ^ 12

set_option maxRecDepth 4096 in
theorem debitQ_sum {X G : ℝ} {R : ℕ} {Qset : Finset ℕ} (hg : 1 ≤ G) (hx : G ^ 12 ≤ X)
    (hr : 1 ≤ R) (hR : (R : ℝ) ^ 2 ≤ X) (hs : Qset ⊆ Icc 1 R) (c : ℕ → ℕ) :
    ∑ q ∈ Qset, ∑ n ∈ Icc 1 ⌊X⌋₊ with n % q = c q % q, debitQ X G q n ≤
      9 * X * (1 + Real.log X) ^ discardExp / G := by
  have hx' := (one_le_pow₀ hg).trans hx
  have hr' : 1 ≤ (R : ℝ) := Nat.one_le_cast.mpr hr
  have hl := Real.log_nonneg hx'
  have hrX := (le_self_pow₀ hr' (by decide : (2 : ℕ) ≠ 0)).trans hR
  have hle (k : ℕ) (hk : k ≤ discardExp) : (1 + Real.log R) ^ k ≤ (1 + Real.log X) ^ discardExp := by
    have := Real.log_nonneg hr'
    exact (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (Real.log_le_log (by positivity) hrX) 1) k).trans
      (pow_le_pow_right₀ (by linarith) hk)
  let I := Icc 1 ⌊X⌋₊
  have hm : ∑ n ∈ I, multiplicity Qset c n ^ 2 ≤ 2 * X * (1 + Real.log X) ^ discardExp :=
    (multiplicity_second hr hR hs c).trans
      (mul_le_mul_of_nonneg_left (hle 3 (by decide)) (by positivity))
  have hu := (weighted_moduli_sq hr hR hs c).trans
    (mul_le_mul_of_nonneg_left (hle 4 (by decide)) (by positivity))
  have ht : ∑ q ∈ Qset, ∑ n ∈ I, hits c n q * tau n ^ 6 ≤
      2 * X * (1 + Real.log X) ^ discardExp + X * (1 + Real.log X) ^ discardExp := by
    rw [sum_comm]; simp only [← sum_mul]
    refine le_trans ?_ (add_le_add hm (tau_moment hx' 12))
    rw [← sum_add_distrib]; refine sum_le_sum fun n _ => ?_
    change multiplicity Qset c n * tau n ^ 6 ≤ _
    have hsq : (tau n ^ 6) ^ 2 = tau n ^ 12 := by ring
    nlinarith only [sq_nonneg (multiplicity Qset c n - tau n ^ 6),
      sq_nonneg (multiplicity Qset c n), sq_nonneg (tau n ^ 6), hsq]
  calc
    _ = ((∑ q ∈ Qset, ∑ n ∈ I, hits c n q * tau n ^ 6) +
          (∑ q ∈ Qset, ∑ n ∈ I, hits c n q * tau q ^ 2)) / G +
        G ^ 5 * ∑ n ∈ I, multiplicity Qset c n * edgeQ X G n := by
      simp only [multiplicity, sum_mul]
      rw [sum_comm (s := I), ← sum_add_distrib, sum_div, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_add_distrib, sum_div, mul_sum, ← sum_add_distrib, sum_filter]
      refine sum_congr rfl fun n _ => ?_
      unfold hits debitQ; split <;> ring
    _ ≤ _ := by
      refine (add_le_add (div_le_div_of_nonneg_right (add_le_add ht hu) (by positivity))
        (edgeQ_cost (Qset := Qset) hg hx c)).trans ?_
      rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hm, mul_le_mul_of_nonneg_left
        (one_le_pow₀ (by linarith : 1 ≤ 1 + Real.log X) (n := discardExp))
        (by positivity : 0 ≤ X)]

theorem dropped_total_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    {X G θ : ℝ} (hg : 1 ≤ G) (hx : G ^ 12 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (c : ℕ → ℕ) (W : Finset (ℤ × ℤ)) :
    ∑ q ∈ unitModuli X θ c, ∑ w ∈ W, ((droppedQ Q X G q (c q) w).card : ℝ) ≤
      9 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * X * (1 + Real.log X) ^ discardExp / G := by
  have hx' := (one_le_pow₀ hg).trans hx
  have hr : 1 ≤ ⌊X ^ θ⌋₊ := Nat.le_floor (by simpa using Real.one_le_rpow hx' hθ)
  have hR : (⌊X ^ θ⌋₊ : ℝ) ^ 2 ≤ X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X ^ θ)) 2).trans ?_
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ X)]
    exact (Real.rpow_le_rpow_of_exponent_le hx'
      (by push_cast; linarith : θ * (↑(2 : ℕ) : ℝ) ≤ 1)).trans_eq (Real.rpow_one X)
  have hs : unitModuli X θ c ⊆ Icc 1 ⌊X ^ θ⌋₊ := filter_subset _ _
  refine (sum_le_sum fun q _ => droppedQ_per_modulus ha hb hA hB hg q (c q) W).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (debitQ_sum hg hx hr hR hs c)
    (by positivity : (0 : ℝ) ≤ (56 * (a * b) ^ 3 : ℝ) ^ 2)).trans_eq (by ring)

-- Line operator contraction and transfer to frozenBandQ (reusing lineOpQ, NormalKernelQ, packetEnergyQ from TypeIIGrid)

lemma square_sum_Z2 {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) :
    Summable fun z => ‖f z‖ ^ 2 := by
  refine summable_of_ne_finset_zero (s := hf.toFinset) fun z hz => ?_
  simp [show f z = 0 from not_ne_iff.mp fun h => hz (hf.mem_toFinset.mpr h)]

lemma lineOpQ_finite {Q : FormQuad} {q : ℕ} {w : ℤ × ℤ} {p : ℤ → ℂ} {f : ℤ × ℤ → ℂ}
    (hp : (Function.support p).Finite) (hf : (Function.support f).Finite) :
    (Function.support (lineOpQ Q.2.2.2 q w p f)).Finite := by
  let S : Finset (ℤ × ℤ) :=
    (hp.toFinset ×ˢ hf.toFinset).image fun t => t.2 - (t.1 * (q : ℤ)) • turnQ Q.2.2.2 w
  refine S.finite_toSet.subset fun z hz => ?_
  have hex : ∃ k : ℤ, p k * f (shiftQ Q.2.2.2 q w k z) ≠ 0 := by
    by_contra! h; exact hz (by simp [lineOpQ, h])
  obtain ⟨k, hk⟩ := hex
  obtain ⟨hpk, hfz⟩ := mul_ne_zero_iff.mp hk
  refine mem_image.mpr ⟨(k, shiftQ Q.2.2.2 q w k z),
    mem_product.mpr ⟨hp.mem_toFinset.mpr hpk, hf.mem_toFinset.mpr hfz⟩, ?_⟩
  simp [shiftQ]

lemma lineOpQ_contraction {b : ℕ} {Q : FormQuad} {X : ℝ} {q : ℕ} {w : ℤ × ℤ} {p : ℤ → ℂ}
    (hp : NormalKernelQ b Q X q w p) {g : ℤ × ℤ → ℂ} (hg : (Function.support g).Finite) :
    ∑' z : ℤ × ℤ, ‖lineOpQ Q.2.2.2 q w p g z‖ ^ 2 ≤ ∑' z : ℤ × ℤ, ‖g z‖ ^ 2 := by
  let K := hp.1.1.toFinset
  have hp0 : ∀ k ∉ K, p k = 0 := fun k hk => not_ne_iff.mp fun h => hk (hp.1.1.mem_toFinset.mpr h)
  have hL1 : ∑ k ∈ K, ‖p k‖ = 1 :=
    (tsum_eq_sum fun k hk => by rw [hp0 k hk, norm_zero]).symm.trans hp.2
  have hpoint (z : ℤ × ℤ) : ‖lineOpQ Q.2.2.2 q w p g z‖ ^ 2 ≤
      ∑ k ∈ K, ‖p k‖ * ‖g (shiftQ Q.2.2.2 q w k z)‖ ^ 2 := by
    have hsum : lineOpQ Q.2.2.2 q w p g z = ∑ k ∈ K, p k * g (shiftQ Q.2.2.2 q w k z) :=
      tsum_eq_sum fun k hk => by rw [hp0 k hk, zero_mul]
    rw [hsum]
    have htri : ‖∑ k ∈ K, p k * g (shiftQ Q.2.2.2 q w k z)‖ ≤
        ∑ k ∈ K, Real.sqrt ‖p k‖ * (Real.sqrt ‖p k‖ * ‖g (shiftQ Q.2.2.2 q w k z)‖) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq K
      (fun k => Real.sqrt ‖p k‖) (fun k => Real.sqrt ‖p k‖ * ‖g (shiftQ Q.2.2.2 q w k z)‖)
    refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hcs2.trans ?_)
    have h1 : ∑ k ∈ K, Real.sqrt ‖p k‖ ^ 2 = 1 := by
      simpa [Real.sq_sqrt (norm_nonneg _)] using hL1
    rw [h1, one_mul]
    refine le_of_eq (sum_congr rfl fun k _ => ?_)
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  have hsummable_k (k : ℤ) : Summable fun z : ℤ × ℤ => ‖p k‖ * ‖g (shiftQ Q.2.2.2 q w k z)‖ ^ 2 :=
    ((square_sum_Z2 hg).comp_injective
      (Equiv.addRight ((k * (q : ℤ)) • turnQ Q.2.2.2 w)).injective).mul_left ‖p k‖
  have hsummable_rhs : Summable fun z : ℤ × ℤ => ∑ k ∈ K, ‖p k‖ * ‖g (shiftQ Q.2.2.2 q w k z)‖ ^ 2 :=
    summable_sum fun k _ => hsummable_k k
  refine ((square_sum_Z2 (lineOpQ_finite hp.1.1 hg)).tsum_le_tsum hpoint hsummable_rhs).trans ?_
  rw [Summable.tsum_finsetSum (fun k _ => hsummable_k k)]
  have hshift (k : ℤ) :
      (∑' z : ℤ × ℤ, ‖p k‖ * ‖g (shiftQ Q.2.2.2 q w k z)‖ ^ 2) =
        ‖p k‖ * ∑' z : ℤ × ℤ, ‖g z‖ ^ 2 := by
    rw [tsum_mul_left]
    exact congrArg (‖p k‖ * ·)
      ((Equiv.addRight ((k * (q : ℤ)) • turnQ Q.2.2.2 w)).tsum_eq (fun z => ‖g z‖ ^ 2))
  simp_rw [hshift]
  rw [← sum_mul, hL1, one_mul]

lemma lineOpQ_sub {Q : FormQuad} {q : ℕ} {w : ℤ × ℤ} {p : ℤ → ℂ}
    (hp : (Function.support p).Finite) (f g : ℤ × ℤ → ℂ) (z : ℤ × ℤ) :
    lineOpQ Q.2.2.2 q w p (f - g) z = lineOpQ Q.2.2.2 q w p f z - lineOpQ Q.2.2.2 q w p g z := by
  have hz (k : ℤ) (hk : k ∉ hp.toFinset) : p k = 0 :=
    not_ne_iff.mp fun h => hk (hp.mem_toFinset.mpr h)
  have he (F : ℤ × ℤ → ℂ) : lineOpQ Q.2.2.2 q w p F z = ∑ k ∈ hp.toFinset, p k * F (shiftQ Q.2.2.2 q w k z) :=
    tsum_eq_sum (fun k hk => by rw [hz k hk, zero_mul])
  simp only [he, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma line_transfer_Q {b : ℕ} {Q : FormQuad} {X : ℝ} {q : ℕ} {w : ℤ × ℤ} {p : ℤ → ℂ}
    (hp : NormalKernelQ b Q X q w p) (f g : ℤ × ℤ → ℂ)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    {S : Finset (ℤ × ℤ)} (hs : Function.support (f - g) ⊆ S) (hbnd : ∀ z, ‖(f - g) z‖ ≤ 1) :
    ∑' z, ‖lineOpQ Q.2.2.2 q w p f z‖ ^ 2 ≤ 2 * (∑' z, ‖lineOpQ Q.2.2.2 q w p g z‖ ^ 2) + 2 * S.card := by
  have hd := S.finite_toSet.subset hs
  have hsum (F : ℤ × ℤ → ℂ) (hF : (Function.support F).Finite) :=
    square_sum_Z2 (lineOpQ_finite (Q := Q) (q := q) (w := w) hp.1.1 hF)
  have he : ∑' z, ‖lineOpQ Q.2.2.2 q w p (f - g) z‖ ^ 2 ≤ (S.card : ℝ) := by
    refine (lineOpQ_contraction hp hd).trans ?_
    rw [tsum_eq_sum (s := S) (fun z hz => by
      simp [show (f - g) z = 0 from not_ne_iff.mp fun h => hz (hs h)])]
    exact (sum_le_card_nsmul _ _ 1 fun z _ => pow_le_one₀ (norm_nonneg _) (hbnd z)).trans_eq (by simp)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)) _)
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add ((hsum g hg).mul_left 2) ((hsum _ hd).mul_left 2)]
  refine (hsum f hf).tsum_le_tsum (fun z => ?_)
    (((hsum g hg).mul_left 2).add ((hsum _ hd).mul_left 2))
  rw [lineOpQ_sub hp.1.1]
  have h := norm_sub_le (lineOpQ Q.2.2.2 q w p f z - lineOpQ Q.2.2.2 q w p g z) (-lineOpQ Q.2.2.2 q w p g z)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
    nlinarith only [sq_nonneg (‖lineOpQ Q.2.2.2 q w p f z - lineOpQ Q.2.2.2 q w p g z‖ - ‖lineOpQ Q.2.2.2 q w p g z‖)])

lemma maskQ_finite (Q : FormQuad) (q c : ℕ) (w : ℤ × ℤ) {g : ℤ × ℤ → ℂ}
    (hg : (Function.support g).Finite) :
    (Function.support (maskQ Q q c w g)).Finite :=
  hg.subset fun _ hz => (maskQ_ne hz).2

lemma ampQ_window {a b : ℕ} {Q : FormQuad} (hA : IsReduced a b Q.1) {X : ℝ} {q c : ℕ}
    {w : ℤ × ℤ} (hw : 0 < radForm Q.2.1 w) {z : ℤ × ℤ}
    (hz : maskQ Q q c w (amplitudeQ a b Q X w) z ≠ 0) :
    z ∈ windowQ Q X q c w := by
  obtain ⟨hm, hamp⟩ := maskQ_ne hz
  obtain ⟨_, _, hp, hu, _⟩ := amplitudeQ_bound hamp
  exact (mem_windowQ hA).mpr ⟨Nat.mul_pos hw ((Nat.zero_le _).trans_lt hp), hu, hm⟩

lemma ampQ_norm (a b : ℕ) (Q : FormQuad) (X : ℝ) (q c : ℕ) (w z : ℤ × ℤ) :
    ‖maskQ Q q c w (amplitudeQ a b Q X w) z‖ ≤ 1 := by
  unfold maskQ amplitudeQ
  split_ifs
  · have := abs_moebius_le_one (n := radForm Q.1 z)
    rw [Complex.norm_intCast]; exact_mod_cast this
  · simp
  · simp

def frozenBandQ (a b : ℕ) (Q : FormQuad) (X A : ℝ) (z : ℤ × ℤ) : ℂ :=
  if Odd (radForm Q.1 z) ∧ (radForm Q.1 z).Coprime (a * b) ∧
      largeCut X < radForm Q.1 z ∧ radForm Q.1 z ≤ ⌊A ^ 2⌋₊
  then (moebius (radForm Q.1 z) : ℂ) else 0

lemma frozenBandQ_finite {a b : ℕ} {Q : FormQuad} (hA : IsReduced a b Q.1) (X A : ℝ) :
    (Function.support (frozenBandQ a b Q X A)).Finite := by
  refine (discQ Q.1 (A ^ 2)).finite_toSet.subset fun z hz => ?_
  rw [Function.mem_support, frozenBandQ] at hz
  split_ifs at hz with h
  · exact (mem_discQ hA).mpr h.2.2.2
  · exact (hz rfl).elim

lemma frozenBandQ_norm (a b : ℕ) (Q : FormQuad) (X A : ℝ) (z : ℤ × ℤ) :
    ‖frozenBandQ a b Q X A z‖ ≤ 1 := by
  unfold frozenBandQ
  split_ifs
  · have := abs_moebius_le_one (n := radForm Q.1 z)
    rw [Complex.norm_intCast]; exact_mod_cast this
  · simp

lemma freezeQ_eq {a b : ℕ} {Q : FormQuad} {X A B : ℝ} {w : ℤ × ℤ}
    (hs : A ^ 2 * B ^ 2 = X) (hw : (radForm Q.2.1 w : ℝ) ≤ B ^ 2) {z : ℤ × ℤ}
    (hz : radForm Q.1 z ≤ ⌊A ^ 2⌋₊) :
    amplitudeQ a b Q X w z = frozenBandQ a b Q X A z := by
  have hn : radForm Q.2.1 w * radForm Q.1 z ≤ ⌊X⌋₊ := Nat.le_floor (by
    rw [Nat.cast_mul, mul_comm]
    exact (mul_le_mul ((Nat.cast_le.mpr hz).trans (Nat.floor_le (sq_nonneg A))) hw
      (by positivity) (sq_nonneg _)).trans_eq hs)
  simp [amplitudeQ, frozenBandQ, hz, hn]

lemma freezeQ_drop {a b : ℕ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    {X G A B : ℝ} (_hg : 1 ≤ G) (hs : A ^ 2 * B ^ 2 = X) {w : ℤ × ℤ}
    (hw : 0 < radForm Q.2.1 w) (hu : (radForm Q.2.1 w : ℝ) ≤ B ^ 2)
    (hl : B ^ 2 - B ^ 2 / G ^ 12 ≤ radForm Q.2.1 w) (q c : ℕ) :
    Function.support (maskQ Q q c w (amplitudeQ a b Q X w) -
      maskQ Q q c w (frozenBandQ a b Q X A)) ⊆ droppedQ Q X G q c w ∧
    ∀ z, ‖(maskQ Q q c w (amplitudeQ a b Q X w) -
      maskQ Q q c w (frozenBandQ a b Q X A)) z‖ ≤ 1 := by
  have he (z : ℤ × ℤ) (hz : radForm Q.1 z ≤ ⌊A ^ 2⌋₊) :
      (maskQ Q q c w (amplitudeQ a b Q X w) - maskQ Q q c w (frozenBandQ a b Q X A)) z = 0 := by
    simp only [Pi.sub_apply, maskQ, freezeQ_eq hs hu hz, sub_self]
  have hf (z : ℤ × ℤ) (hz : ¬ radForm Q.1 z ≤ ⌊A ^ 2⌋₊) :
      (maskQ Q q c w (amplitudeQ a b Q X w) - maskQ Q q c w (frozenBandQ a b Q X A)) z =
        maskQ Q q c w (amplitudeQ a b Q X w) z := by
    simp [maskQ, frozenBandQ, hz]
  constructor
  · intro z hz
    have hn : ¬ radForm Q.1 z ≤ ⌊A ^ 2⌋₊ := fun h => hz (he z h)
    have hmask : maskQ Q q c w (amplitudeQ a b Q X w) z ≠ 0 := (hf z hn) ▸ (show _ ≠ 0 from hz)
    refine mem_filter.mpr ⟨ampQ_window hA hw hmask, Or.inr (Or.inr ?_)⟩
    have hlt := lt_of_not_ge (mt Nat.le_floor hn)
    rw [Nat.cast_mul, ← hs]
    calc
      _ = (B ^ 2 - B ^ 2 / G ^ 12) * A ^ 2 := by ring
      _ ≤ radForm Q.2.1 w * A ^ 2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
      _ < _ := mul_lt_mul_of_pos_left hlt (by positivity)
  · intro z; by_cases h : radForm Q.1 z ≤ ⌊A ^ 2⌋₊
    · simp [he z h]
    · rw [hf z h]; exact ampQ_norm a b Q X q c w z

theorem transfer_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X G A B : ℝ} (hx : 1 ≤ X) (hg : 1 ≤ G) (hs : A ^ 2 * B ^ 2 = X)
    {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ} (hw : 0 < radForm Q.2.1 w)
    (hu : (radForm Q.2.1 w : ℝ) ≤ B ^ 2) (hl : B ^ 2 - B ^ 2 / G ^ 12 ≤ radForm Q.2.1 w)
    {p : ℤ → ℂ} (hp : NormalKernelQ b Q X q w p) :
    energyQ a b Q X q c w p ≤
      2 * packetEnergyQ Q q c w p (frozenBandQ a b Q X A) + 2 * (droppedQ Q X G q c w).card := by
  rw [energy_packet_Q ha hb hab hA hB hQ hx hq c hw hp.1]
  obtain ⟨hd, hbnd⟩ := freezeQ_drop hA hg hs hw hu hl q c
  exact line_transfer_Q hp _ _
    (maskQ_finite Q q c w ((discQ Q.1 X).finite_toSet.subset (amplitudeQ_support hA hw)))
    (maskQ_finite Q q c w (frozenBandQ_finite hA X A)) hd hbnd

def idle : ℤ → ℂ := fun k => if k = 0 then 1 else 0

lemma idle_kernel_Q {b : ℕ} {Q : FormQuad} {X : ℝ} (hx : 0 ≤ X) (q : ℕ) (w : ℤ × ℤ) :
    NormalKernelQ b Q X q w idle := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine (({0} : Finset ℤ).finite_toSet).subset fun k hk => ?_
    simp only [Function.mem_support, idle, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      Decidable.not_not] at hk
    simp [hk]
  · rw [tsum_eq_single (0 : ℤ)]
    · simp [idle]
    · intro k hk; simp [idle, hk]
  · intro k hk
    have hk0 : k = 0 := by
      by_contra h; exact hk (by simp [idle, h])
    subst hk0; simpa using hx
  · rw [tsum_eq_single (0 : ℤ)]
    · simp [idle]
    · intro k hk; simp [idle, hk]

theorem idle_cost_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X G : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ}
    (hw : 0 < radForm Q.2.1 w) (hbad : G ^ 4 < tau q ∨ G < tau (radForm Q.2.1 w)) :
    energyQ a b Q X q c w idle ≤ 2 * (droppedQ Q X G q c w).card := by
  have hp := idle_kernel_Q (b := b) (Q := Q) (by linarith : 0 ≤ X) q w
  rw [energy_packet_Q ha hb hab hA hB hQ hx hq c hw hp.1, packetEnergyQ]
  refine (lineOpQ_contraction hp
    (maskQ_finite Q q c w ((discQ Q.1 X).finite_toSet.subset (amplitudeQ_support hA hw)))).trans ?_
  have hs (z : ℤ × ℤ) (hz : z ∉ droppedQ Q X G q c w) :
      maskQ Q q c w (amplitudeQ a b Q X w) z = 0 := by
    by_contra hn
    have he := ampQ_window hA hw hn
    apply hz; refine mem_filter.mpr ⟨he, ?_⟩
    rcases hbad with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (h.trans_le (Nat.cast_le.mpr (card_le_card
        (Nat.divisors_subset_of_dvd (Nat.ne_of_gt ((mem_windowQ hA).mp he).1)
          (dvd_mul_right _ _))))))
  rw [tsum_eq_sum (s := droppedQ Q X G q c w) (fun z hz => by simp [hs z hz])]
  refine (sum_le_card_nsmul _ _ 1 (fun z _ =>
    pow_le_one₀ (norm_nonneg _) (ampQ_norm a b Q X q c w z))).trans ?_
  rw [nsmul_eq_mul, mul_one]
  linarith [Nat.cast_nonneg (α := ℝ) (droppedQ Q X G q c w).card]

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
