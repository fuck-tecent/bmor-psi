import Conjectures.TwinPrimes.FqF3tFrobeniusDiffTwoPointChowla.PrimeGraph

/-
Bound the cost of the restrictions by counting subsets of each auxiliary prime set, with
reciprocal weights. Combine this count with the trace bound.
-/

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

def weightSet (s : Finset Poly) : ℝ := ∏ q ∈ s, rho q

def coeffMass (s : Finset Poly) (k : ℕ) : ℝ := ∑ a ∈ s.powersetCard k, weightSet a

theorem weightSet_pos (s : Finset Poly) : 0 < weightSet s := prod_pos fun p _ => rho_pos p

theorem coeff_nonneg (s : Finset Poly) (k : ℕ) : 0 ≤ coeffMass s k :=
  sum_nonneg fun a _ => (weightSet_pos a).le

theorem coeff_zero (s : Finset Poly) : coeffMass s 0 = 1 := by
  rw [coeffMass,powersetCard_zero,sum_singleton,weightSet,prod_empty]

theorem mass_mono {s t : Finset Poly} (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h fun q _ _ => (rho_pos q).le

theorem weightSet_base {a : Pair} (ha : ProperPair a) : rho (base a) = weightSet a.1 * weightSet a.2 := by
  rw [base,rho_mul ha.1.monic.ne_zero ha.2.monic.ne_zero,ha.1.rho_pack,ha.2.rho_pack]
  rfl

theorem coeff_step (s : Finset Poly) (k : ℕ) :
    (k + 1 : ℝ) * coeffMass s (k+1) = ∑ a ∈ s.powersetCard k, weightSet a * mass (s \ a) := by
  let U := (s.powersetCard (k+1)).sigma (fun a => a)
  let V := (s.powersetCard k).sigma (fun a => s \ a)
  calc
    _ = ∑ b ∈ U, weightSet b.1 := by
      unfold U
      rw [sum_sigma, coeffMass, mul_sum]
      refine sum_congr rfl fun a ha => ?_
      change _ = ∑ _ ∈ a, weightSet a
      rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp ha).2,Nat.cast_add,Nat.cast_one]
    _ = ∑ c ∈ V, weightSet c.1 * rho c.2 := by
      refine sum_bij' (fun b _ => ⟨b.1.erase b.2,b.2⟩)
        (fun c _ => ⟨insert c.2 c.1,c.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨a,p⟩ h
        obtain ⟨ha,hp⟩ := mem_sigma.mp h
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,
          by rw [card_erase_of_mem hp,hc,Nat.add_sub_cancel]⟩, mem_sdiff.mpr ⟨hs hp, notMem_erase _ _⟩⟩
      · rintro ⟨a,p⟩ h
        obtain ⟨ha,hp⟩ := mem_sigma.mp h
        obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
        obtain ⟨hp,hnot⟩ := mem_sdiff.mp hp
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp hs,
          by rw [card_insert_of_notMem hnot,hc]⟩, mem_insert_self _ _⟩
      · rintro ⟨a,p⟩ h
        exact congrArg (fun b => Sigma.mk (β := fun _ : Finset Poly => Poly) b p)
          (insert_erase (mem_sigma.mp h).2)
      · rintro ⟨a,p⟩ h
        exact congrArg (fun b => Sigma.mk (β := fun _ : Finset Poly => Poly) b p)
          (erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2)
      · rintro ⟨a,p⟩ h
        exact (prod_erase_mul _ rho (mem_sigma.mp h).2).symm
    _ = _ := by
      unfold V mass
      rw [sum_sigma]
      simp only [mul_sum]

theorem coeff_upper (s : Finset Poly) (k : ℕ) :
    (k + 1 : ℝ) * coeffMass s (k+1) ≤ coeffMass s k * mass s := by
  rw [coeff_step,coeffMass,sum_mul]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (mass_mono sdiff_subset) (weightSet_pos a).le

theorem coeff_lower {s : Finset Poly} {k : ℕ} {u : ℝ}
    (h : ∀ a ∈ s.powersetCard k, u ≤ mass (s \ a)) :
    coeffMass s k * u ≤ (k + 1 : ℝ) * coeffMass s (k+1) := by
  rw [coeff_step,coeffMass,sum_mul]
  exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (weightSet_pos a).le

theorem coeff_factorial (s : Finset Poly) (k : ℕ) :
    coeffMass s k * k.factorial ≤ mass s ^ k := by
  induction k with
  | zero => rw [coeff_zero,Nat.factorial_zero,Nat.cast_one,mul_one,pow_zero]
  | succ k ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_right (coeff_upper s k) (Nat.cast_nonneg (α := ℝ) k.factorial)
    nlinarith [mul_le_mul_of_nonneg_right ih (mass_pos s)]

theorem coeff_small {s : Finset Poly} {k : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (h : 3 * mass s * z ≤ k) : coeffMass s k * z^k ≤ 1 := by
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have he : (k : ℝ)^k ≤ 3^k * (k.factorial : ℝ) := by
    rw [← div_le_iff₀ hf]
    refine (Real.pow_div_factorial_le_exp k (by positivity) k).trans ?_
    rw [← mul_one (k : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  apply le_of_mul_le_mul_left _ (show 0 < (3:ℝ)^k * k.factorial by positivity)
  calc
    _ = (3:ℝ)^k * (coeffMass s k * k.factorial) * z^k := by ring
    _ ≤ (3*mass s*z)^k := by
      rw [mul_pow,mul_pow]
      gcongr
      exact coeff_factorial _ _
    _ ≤ (k : ℝ)^k := pow_le_pow_left₀ (by have := mass_pos s; positivity) h _
    _ ≤ _ := by rw [mul_one]; exact he

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

def Rich (s : Finset Poly) (J : ℕ) (u : ℝ) : Prop :=
  ∀ a ⊆ s, a.card ≤ J → u ≤ mass (s \ a)

variable {s : Finset Poly} {J k l w B : ℕ} {u z : ℝ}

theorem Rich.drop (h : Rich s J u) {b : Finset Poly} {j : ℕ} (hc : b.card + j ≤ J) :
    Rich (s \ b) j u := by
  intro a _ ha
  have he : (s \ b) \ a = s \ (s ∩ (b ∪ a)) := by ext q; simp only [mem_sdiff,mem_inter,mem_union]; tauto
  rw [he]
  exact h _ inter_subset_left ((card_le_card inter_subset_right).trans
    ((card_union_le _ _).trans ((Nat.add_le_add_left ha _).trans hc)))

theorem Rich.step (h : Rich s J u) (hk : k ≤ J) :
    coeffMass s k * u ≤ (k + 1 : ℝ) * coeffMass s (k+1) :=
  coeff_lower fun a ha => h a (mem_powersetCard.mp ha).1 ((mem_powersetCard.mp ha).2.le.trans hk)

theorem Rich.positive (h : Rich s J u) (hu : 0 < u) (hk : k ≤ J+1) :
    0 < coeffMass s k := by
  induction k with
  | zero => rw [coeff_zero]; norm_num
  | succ k ih =>
    have hh := lt_of_lt_of_le (mul_pos (ih (by omega)) hu) (h.step (k := k) (by omega))
    exact pos_of_mul_pos_right hh (by positivity)

theorem Rich.ratio (h : Rich s J u) (hu : 0 < u) (hz : 0 ≤ z) (hj : J ≤ z * u)
    (hk : k ≤ J) (hl : l ≤ k) : coeffMass s (k-l) ≤ coeffMass s k * z ^ l := by
  induction l generalizing k with
  | zero => rw [Nat.sub_zero,pow_zero,mul_one]
  | succ l ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.succ_sub_succ_eq_sub,pow_succ',← mul_assoc]
      apply le_trans (ih (by omega : k ≤ J) (by omega))
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      apply le_of_mul_le_mul_right _ hu
      rw [mul_assoc,mul_comm _ (z*u)]
      have hc : (k:ℝ)+1 ≤ J := by exact_mod_cast hk
      exact (h.step (by omega : k ≤ J)).trans
        (mul_le_mul_of_nonneg_right (hc.trans hj) (coeff_nonneg _ _))

theorem weight_supersets {b : Finset Poly} (s : Finset Poly) (k : ℕ) :
    ∑ a ∈ s.powersetCard k, flag (b ⊆ a) * weightSet a ≤
    weightSet b * coeffMass s (k-b.card) := by
  let v := (s.powersetCard k).filter fun a => b ⊆ a
  have hinj : Set.InjOn (fun a => a \ b) ↑v := by
    intro a ha c hc he
    change a \ b = c \ b at he
    rw [← sdiff_union_of_subset (mem_filter.mp ha).2,← sdiff_union_of_subset (mem_filter.mp hc).2,he]
  have hsub : v.image (fun a => a \ b) ⊆ s.powersetCard (k-b.card) := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp ha
    exact mem_powersetCard.mpr ⟨sdiff_subset.trans hs,by rw [card_sdiff_of_subset hb,hk]⟩
  rw [flag_sum,coeffMass,mul_comm _ (∑ _ ∈ _, _)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (f := weightSet) hsub fun c _ _ => (weightSet_pos c).le)
    (weightSet_pos b).le)
  rw [sum_image hinj,sum_mul]
  exact (sum_congr rfl fun a ha => (prod_sdiff (f := rho) (mem_filter.mp ha).2).symm).le

def slice (s : Finset Poly) (r : ℕ) := s.filter fun p => p.natDegree = r

theorem overwhelm (hs : ∀ p ∈ s, p.natDegree ≤ B) (w : ℕ) {a : Finset Poly} (ha : a ⊆ s) :
    flag (¬Sparse a w) ≤ ∑ r ∈ range (B+1),
      ∑ b ∈ (slice s r).powersetCard (w+1), flag (b ⊆ a) := by
  by_cases he : Sparse a w
  · rw [flag_no (not_not.mpr he)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_pos _
  rw [flag_yes he]
  unfold Sparse at he
  push Not at he
  obtain ⟨r,hr⟩ := he
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.zero_lt_of_lt hr)
  obtain ⟨hp,hpr⟩ := mem_filter.mp hp
  obtain ⟨b,hb⟩ := powersetCard_nonempty.mpr hr
  obtain ⟨hb,hc⟩ := mem_powersetCard.mp hb
  have hbr : b ⊆ slice s r := hb.trans (filter_subset_filter _ ha)
  have hba : b ⊆ a := hb.trans (filter_subset _ _)
  have hrr : r ∈ range (B+1) := mem_range.mpr (Nat.lt_succ_of_le (hpr ▸ hs p (ha hp)))
  apply le_trans _ (single_le_sum (fun i _ => sum_nonneg fun _ _ => flag_pos _) hrr)
  apply le_trans _ (single_le_sum (f := fun b => flag (b ⊆ a)) (fun _ _ => flag_pos _)
    (mem_powersetCard.mpr ⟨hbr,hc⟩))
  exact (flag_yes hba).symm.le

theorem rare_slice (h : Rich s J u) (hu : 0 < u) (hz : 0 ≤ z) (hj : J ≤ z*u)
    (t : Finset Poly) (ht : 3 * mass t * (2*z) ≤ (l:ℝ)) (hl : l ≤ J) :
    (∑ a ∈ s.powersetCard J, (∑ b ∈ t.powersetCard l, flag (b ⊆ a)) * weightSet a) * 2^l ≤
    coeffMass s J := by
  simp_rw [sum_mul]
  rw [sum_comm]
  have hr := h.ratio hu hz hj le_rfl hl
  calc
    _ ≤ ∑ b ∈ t.powersetCard l, weightSet b * (coeffMass s J * z^l) * 2^l := by
      refine sum_le_sum fun b hb => ?_
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ((weight_supersets s J).trans ?_) (by positivity)
      rw [(mem_powersetCard.mp hb).2]
      exact mul_le_mul_of_nonneg_left hr (weightSet_pos b).le
    _ = coeffMass s J * (coeffMass t l * (2*z)^l) := by
      rw [← sum_mul,← sum_mul,mul_pow]; unfold coeffMass; ring
    _ ≤ _ := mul_le_of_le_one_right (coeff_nonneg s J) (coeff_small (by positivity) ht)

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

variable {s : Finset Poly} {J w B : ℕ} {u : ℝ}

theorem sparse_weight (h : Rich s J u) (hu : 0 < u)
    (hs : ∀ p ∈ s, p.natDegree ≤ B) (hw : B ≤ w)
    (ht : ∀ r ≤ B, 6 * mass (slice s r) * J ≤ ((w:ℝ)+1) * u) :
    coeffMass s J ≤ 2 * ∑ a ∈ (s.powersetCard J).filter (fun a => Sparse a w), weightSet a := by
  have hc := coeff_nonneg s J
  by_cases hj : J ≤ w
  · have he : (s.powersetCard J).filter (fun a => Sparse a w) = s.powersetCard J := by
      apply filter_true_of_mem
      intro a ha r
      exact (card_filter_le _ _).trans ((mem_powersetCard.mp ha).2.le.trans hj)
    rw [he]
    unfold coeffMass at hc ⊢
    linarith
  have hz : 0 ≤ (J:ℝ) / u := by positivity
  let M := ∑ a ∈ s.powersetCard J, flag (¬Sparse a w) * weightSet a
  have h₁ : M * 2^(w+1) ≤ ((B:ℝ)+1) * coeffMass s J := by
    let f := fun a r => ∑ b ∈ (slice s r).powersetCard (w+1), flag (b ⊆ a)
    calc
      _ ≤ (∑ a ∈ s.powersetCard J, (∑ r ∈ range (B+1), f a r) * weightSet a) * 2^(w+1) := by
        refine mul_le_mul_of_nonneg_right (sum_le_sum fun a ha => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (overwhelm hs w (mem_powersetCard.mp ha).1) (weightSet_pos _).le
      _ = ∑ r ∈ range (B+1), (∑ a ∈ s.powersetCard J, f a r * weightSet a) * 2^(w+1) := by
        simp only [sum_mul]
        rw [sum_comm]
      _ ≤ ∑ _ ∈ range (B+1), coeffMass s J := by
        refine sum_le_sum fun r hr => rare_slice h hu hz (by rw [div_mul_cancel₀ _ hu.ne'])
          _ ?_ (by omega)
        rw [← mul_div_assoc,← mul_div_assoc, div_le_iff₀ hu,Nat.cast_succ]
        linarith [ht r (Nat.le_of_lt_succ (mem_range.mp hr))]
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]
  have hb : (B:ℝ)+1 ≤ 2^w := by exact_mod_cast lt_of_le_of_lt hw Nat.lt_two_pow_self
  have hm : 0 ≤ M := sum_nonneg fun a _ => mul_nonneg (flag_pos _) (weightSet_pos a).le
  have hd : M * 2 ≤ coeffMass s J := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < B+1)
    rw [pow_succ] at h₁
    nlinarith [mul_le_mul_of_nonneg_right hb hm]
  have he : (∑ a ∈ (s.powersetCard J).filter (fun a => Sparse a w), weightSet a) + M =
      coeffMass s J := by
    unfold M coeffMass
    rw [flag_sum]
    exact sum_filter_add_sum_filter_not _ _ _
  linarith

namespace Layout

variable {A : Layout}

def total (A : Layout) := ∑ a ∈ A.bases, rho (base a)

theorem Valid.total_eq (h : A.Valid) :
    A.total = coeffMass A.S A.J *
      ∑ a ∈ (A.L.powersetCard A.J).filter (fun a => Sparse a A.w), weightSet a := by
  unfold total
  calc
    _ = ∑ a ∈ A.bases, weightSet a.1 * weightSet a.2 :=
      sum_congr rfl fun a ha => weightSet_base (h.proper ha)
    _ = _ := by rw [bases,sum_product,coeffMass,sum_mul]; simp only [mul_sum]

def pool (A : Layout) := A.S.powersetCard (A.J+2) ×ˢ A.L.powersetCard (A.J+1)

theorem Valid.pool_proper (h : A.Valid) {a : Pair} (ha : a ∈ A.pool) : ProperPair a :=
  ⟨h.small.sub (mem_powersetCard.mp (mem_product.mp ha).1).1,
    h.big.sub (mem_powersetCard.mp (mem_product.mp ha).2).1⟩

theorem Valid.pool_degree (h : A.Valid) {a : Pair} (ha : a ∈ A.pool) :
    (base a).natDegree ≤ A.span := by
  obtain ⟨hs,hl⟩ := mem_product.mp ha
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  obtain ⟨hl,hd⟩ := mem_powersetCard.mp hl
  rw [(h.pool_proper ha).degree]
  have h₁ := (h.pool_proper ha).1.bound fun q hq => h.ds q (hs hq)
  have h₂ := (h.pool_proper ha).2.bound fun q hq => h.dl q (hl hq)
  rw [hc] at h₁
  rw [hd] at h₂
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Valid.pool_eq (h : A.Valid) :
    (∑ a ∈ A.pool, rho (base a)) = coeffMass A.S (A.J+2) * coeffMass A.L (A.J+1) := by
  calc
    _ = ∑ a ∈ A.pool, weightSet a.1 * weightSet a.2 :=
      sum_congr rfl fun a ha => weightSet_base (h.pool_proper ha)
    _ = _ := by rw [pool,sum_product,coeffMass,coeffMass,sum_mul]; simp only [mul_sum]

end Layout

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

namespace Layout

variable {A : Layout} {r n m : ℕ}

def inWindow (A : Layout) (a : Pair) (r : ℕ) :=
  (base a).natDegree ≤ r + 3 * A.B ∧ r ≤ (base a).natDegree + A.B

theorem Valid.factors_dvd (h : A.Valid) (x : Poly) : base (A.factors x) ∣ x := by
  have hd : Disjoint (A.factors x).1 (A.factors x).2 :=
    h.disj.mono (filter_subset _ _) (filter_subset _ _)
  rw [← pack_combined hd,(h.proper_g x).packet.pack_dvd_iff]
  intro q hq
  exact (mem_union.mp hq).elim (fun hq => (mem_filter.mp hq).2) (fun hq => (mem_filter.mp hq).2)

theorem Valid.eligible_flag (h : A.Valid) (x : Poly) (r : ℕ) :
    flag (A.eligible r x) ≤ ∑ a ∈ A.pool, flag (A.inWindow a r) * hit (base a) 0 x := by
  have hp : ∀ a ∈ A.pool, 0 ≤ flag (A.inWindow a r) * hit (base a) 0 x :=
    fun _ _ => mul_nonneg (flag_pos _) (flag_pos _)
  by_cases he : A.eligible r x
  · have ha : A.factors x ∈ A.pool := mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨filter_subset _ _,he.1⟩,mem_powersetCard.mpr ⟨filter_subset _ _,he.2.1⟩⟩
    apply le_trans _ (single_le_sum hp ha)
    rw [flag_yes (show A.inWindow (A.factors x) r from he.2.2), hit, add_zero,
      flag_yes (h.factors_dvd x), mul_one]
    exact flag_le _
  rw [flag_no he]
  exact sum_nonneg hp

theorem Valid.eligible_avg (h : A.Valid) (hn : A.span ≤ n) (r : ℕ) :
    avg (n+r) (fun x => flag (A.eligible r x)) ≤
      ∑ a ∈ A.pool, flag (A.inWindow a r) * rho (base a) := by
  apply le_trans (avg_le fun x _ => h.eligible_flag x r)
  rw [avg_sum (n+r) A.pool (fun a x => flag (A.inWindow a r) * hit (base a) 0 x)]
  apply sum_le_sum
  intro a ha
  rw [avg_smul,avg_hit (h.pool_proper ha).monic
    ((h.pool_degree ha).trans (hn.trans (Nat.le_add_right n r)))]

theorem Valid.window_count (h : A.Valid) (a : Pair) :
    ∑ r ∈ range A.span, flag (A.inWindow a r) ≤ 5 * (A.B:ℝ) := by
  rw [flag_card]
  have hc : ((range A.span).filter (A.inWindow a)).card ≤ 5*A.B := by
    have hh : (range A.span).filter (A.inWindow a) ⊆
        Icc ((base a).natDegree - 3*A.B) ((base a).natDegree + A.B) := by
      intro r hr
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp hr).2
      exact mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr h₁,h₂⟩
    apply (card_le_card hh).trans
    rw [Nat.card_Icc]
    have := h.min_B
    omega
  exact_mod_cast hc

theorem Valid.budget_sum (h : A.Valid) (hn : A.span ≤ n) (m : ℕ) :
    ∑ r ∈ range A.span, Network.budget (n+r) m (A.eligible r) ≤
      5 * A.B * (coeffMass A.S (A.J+2) * coeffMass A.L (A.J+1)) +
        A.span * ((3:ℝ)^m)⁻¹ := by
  unfold Network.budget
  rw [sum_add_distrib, sum_const,card_range,nsmul_eq_mul,← h.pool_eq]
  refine add_le_add_left ((sum_le_sum fun r _ => h.eligible_avg hn r).trans ?_) _
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h.window_count a) (rho_pos _).le

theorem Valid.padding (h : A.Valid) (hm : 5*A.span ≤ m) (hz : 0 < A.total) :
    A.span * ((3:ℝ)^m)⁻¹ * ((A.J:ℝ)+1)^2 * ((A.J:ℝ)+2) ≤ A.total := by
  obtain ⟨a,ha⟩ : A.bases.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    rw [total,he,sum_empty] at hz
    exact lt_irrefl _ hz
  have hb : 1 ≤ A.B := by have := h.min_B; omega
  have hj : A.J + 2 ≤ A.span := (show A.J + 2 ≤ A.J + A.J + 4 by omega).trans
    (Nat.le_mul_of_pos_right _ hb)
  have hdeg : (base a).natDegree ≤ A.span := by
    apply (h.deg_base ha).trans
    unfold span
    rw [add_mul,add_mul]
    omega
  have hs : (A.span:ℝ) ≤ 3 ^ A.span := by
    exact_mod_cast (Nat.lt_two_pow_self (n := A.span)).le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  have hj' : (A.J:ℝ)+2 ≤ 3^A.span := le_trans (by exact_mod_cast hj) hs
  apply le_trans _ (single_le_sum (f := fun a => rho (base a)) (fun _ _ => (rho_pos _).le) ha)
  rw [rho, show (A.span:ℝ) * (3^m:ℝ)⁻¹ * (A.J+1)^2 * (A.J+2) =
    (A.span * (A.J+1)^2 * (A.J+2) : ℝ) / 3^m by rw [div_eq_mul_inv]; ring,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (3:ℝ)^A.span * (3^A.span)^2 * 3^A.span * 3^A.span := by
      have : (A.J:ℝ)+1 ≤ 3^A.span := by linarith
      gcongr
      norm_num
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

end Layout

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

theorem coeff_next {s : Finset Poly} (hs : mass s ≤ 1) (k : ℕ) :
    coeffMass s (k+1) * ((k:ℝ)+1) ≤ coeffMass s k := by
  rw [mul_comm]
  exact (coeff_upper s k).trans (mul_le_of_le_one_right (coeff_nonneg _ _) hs)

theorem coeff_next_two {s : Finset Poly} (hs : mass s ≤ 1) (k : ℕ) :
    coeffMass s (k+2) * ((k:ℝ)+1) * ((k:ℝ)+2) ≤ coeffMass s k := by
  rw [mul_right_comm]
  apply le_trans _ (coeff_next hs k)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [Nat.cast_succ,add_assoc,one_add_one_eq_two] using coeff_next hs (k+1)

namespace Layout

structure Balanced (A : Layout) (u d C : ℝ) : Prop where
  u_pos : 0 < u
  d_small : d ≤ 1
  aux_le : mass A.aux ≤ d
  richS : Rich A.S (A.J+6) u
  richL : Rich A.L (A.J+6) u
  cap : A.B ≤ A.w
  slices : ∀ r ≤ A.B, 6 * mass (slice A.L r) * A.J ≤ ((A.w:ℝ)+1) * u
  cost : ((A.w:ℝ)+1) * A.B ≤ C * (A.J+1)
  cop : ∀ q ∈ A.aux, ¬q ∣ A.H

variable {A : Layout} {u d C R : ℝ} {n m : ℕ}

theorem Balanced.total_le (h : A.Valid) (a : A.Balanced u d C) :
    coeffMass A.S A.J * coeffMass A.L A.J ≤ 2 * A.total := by
  have hr : Rich A.L A.J u := fun b hb hc => a.richL _ hb (by omega)
  rw [h.total_eq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sparse_weight hr a.u_pos h.dl a.cap a.slices) (coeff_nonneg _ _)

theorem Balanced.positive (h : A.Valid) (a : A.Balanced u d C) : 0 < A.total := by
  have h₁ := a.richS.positive a.u_pos (k := A.J) (by omega)
  have h₂ := a.richL.positive a.u_pos (k := A.J) (by omega)
  linarith [a.total_le h, mul_pos h₁ h₂]

theorem Balanced.pool_cost (h : A.Valid) (a : A.Balanced u d C) :
    coeffMass A.S (A.J+2) * coeffMass A.L (A.J+1) * ((A.J:ℝ)+1)^2 * (A.J+2) ≤
      2 * A.total := by
  have h₁ := coeff_next_two ((mass_mono (show A.S ⊆ A.aux from subset_union_left)).trans
    (a.aux_le.trans a.d_small)) A.J
  have h₂ := coeff_next ((mass_mono (show A.L ⊆ A.aux from subset_union_right)).trans
    (a.aux_le.trans a.d_small)) A.J
  have h₃ := mul_le_mul h₁ h₂ (mul_nonneg (coeff_nonneg _ _) (by positivity)) (coeff_nonneg _ _)
  linarith [a.total_le h]

def loss (A : Layout) (n m : ℕ) := ∑ r ∈ range A.span, Network.budget (n+r) m (A.eligible r)

theorem Balanced.loss_le (h : A.Valid) (a : A.Balanced u d C) (hn : A.span ≤ n)
    (hm : 5*A.span ≤ m) :
    A.loss n m * ((A.J:ℝ)+1)^2 * (A.J+2) ≤ 11 * A.B * A.total := by
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.budget_sum hn m) (by positivity)) (by positivity))
  have ht := a.positive h
  have hb : (1:ℝ) ≤ A.B := by exact_mod_cast (show 1 ≤ A.B by have := h.min_B; omega)
  linarith [h.padding hm ht, mul_le_mul_of_nonneg_left (a.pool_cost h) (Nat.cast_nonneg (α := ℝ) A.B),
    mul_le_mul_of_nonneg_right hb ht.le]

theorem Balanced.row_cost (h : A.Valid) (a : A.Balanced u d C) (hn : A.span ≤ n)
    (hm : 5*A.span ≤ m) :
    A.loss n m * A.rowBound ≤ 44 * C * A.total := by
  have h₀ : 0 < (A.J:ℝ)+1 := by positivity
  have h₁ : 0 < (A.J:ℝ)+2 := by positivity
  have ht := a.positive h
  have h₂ : 0 ≤ A.loss n m := by
    exact sum_nonneg fun i _ => add_nonneg (avg_nonneg (fun _ _ => flag_pos _)) (by positivity)
  apply le_of_mul_le_mul_right _ h₀
  have hl := mul_le_mul_of_nonneg_right (a.loss_le h hn hm) (show 0 ≤ 4*((A.w:ℝ)+1) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right a.cost ht.le
  have h₄ := mul_le_mul_of_nonneg_left (show (A.J:ℝ)+2 ≤ 2 * (A.J+1) by
    linarith [Nat.cast_nonneg (α := ℝ) A.J])
    (show 0 ≤ 2 * A.loss n m * (A.w+1) * (A.J+2) * (A.J+1) by positivity)
  unfold rowBound
  linarith

theorem graph_estimate (h : A.Valid) (a : A.Balanced u d C) (v : A.Sized n m R)
    (hm : 5*A.span ≤ m) {k : ℕ} (hk : m = 2^(k+1)) :
    |∑ p ∈ A.P, ∑ b ∈ A.bases, A.delta n p b| ≤ 1056 * C * R * A.total := by
  have hn := v.span_le h
  have hr : 0 ≤ R := by linarith [v.large]
  have h₀ : |2 * ∑ p ∈ A.P, ∑ b ∈ A.bases, A.delta n p b| ≤
      A.loss n m * (48 * A.rowBound * R) := by
    rw [← h.collapse hn,loss,sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => v.bound h r hk lam_le)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h₀
  linarith [mul_le_mul_of_nonneg_right (a.row_cost h hn hm) hr]

end Layout

end

end F3Chowla

end
