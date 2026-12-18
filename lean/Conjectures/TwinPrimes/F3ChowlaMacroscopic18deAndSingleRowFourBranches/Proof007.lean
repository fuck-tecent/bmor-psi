import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof006
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof001
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof005
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof002
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof004

/- SelbergOrtho05 -/
namespace Chowla05.Selberg
open Chowla02 Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
noncomputable section

variable {P a b R S : R3}

def size (a : R3) : ℝ := 3 ^ a.natDegree
theorem size_pos (a : R3) : 0 < size a := by unfold size; positivity
@[simp] theorem size_one : size 1 = 1 := by simp [size]
theorem size_mul (ha : a.Monic) (hb : b.Monic) : size (a*b) = size a * size b := by
  simp only [size,ha.natDegree_mul hb,pow_add]

def sign (a : R3) : ℝ := (-1)^((normalizedFactors a).card)
@[simp] theorem sign_abs (a : R3) : |sign a| = 1 := by simp [sign,abs_pow]
@[simp] theorem sign_one : sign 1 = 1 := by simp [sign]
theorem sign_prime (hp : Irreducible P) (ha : a.Monic) : sign (P*a) = -sign a := by
  simp [sign,normalizedFactors_mul hp.ne_zero ha.ne_zero,normalizedFactors_irreducible hp,pow_add]

theorem mono_eq (ha : a.Monic) (hb : b.Monic) (h₁ : a ∣ b) (h₂ : b ∣ a) : a = b :=
  dvd_antisymm_of_normalize_eq ha.normalize_eq_self hb.normalize_eq_self h₁ h₂

theorem div_one : monicDivisors05 1 = {1} := by
  ext a
  rw [mem_monicDivisors05 one_ne_zero,mem_singleton]
  exact ⟨fun h => h.1.eq_one_of_isUnit (isUnit_of_dvd_one h.2),fun h => by rw [h]; exact ⟨monic_one,dvd_rfl⟩⟩

theorem div_prime (hp : P.Monic) (hi : Irreducible P) : monicDivisors05 P = {1,P} := by
  ext a
  rw [mem_monicDivisors05 hp.ne_zero,mem_insert,mem_singleton]
  constructor
  · rintro ⟨ha,hd⟩
    rcases hi.dvd_iff.mp hd with hu|hu
    · exact Or.inl (ha.eq_one_of_isUnit hu)
    exact Or.inr (mono_eq ha hp hd hu.dvd)
  rintro (rfl|rfl)
  exact ⟨monic_one,one_dvd _⟩
  exact ⟨hp,dvd_rfl⟩

theorem div_sum_prime (hp : P.Monic) (hi : Irreducible P) (ha : a.Monic) (hc : IsCoprime P a)
    (f : R3 → ℝ) : (∑ D ∈ monicDivisors05 (P*a), f D) =
      ∑ D ∈ monicDivisors05 a, (f D + f (P*D)) := by
  let T := monicDivisors05 a
  have hs : monicDivisors05 (P*a) = T ∪ T.image (P * ·) := by
    ext D
    rw [mem_monicDivisors05 (hp.mul ha).ne_zero,mem_union,mem_image]
    constructor
    · rintro ⟨hm,hd⟩
      obtain ⟨u,v,hu,hu',hv,hv',he⟩ := monic_split_exists hp ha hm hd
      have hu'' := (mem_monicDivisors05 hp.ne_zero).mpr ⟨hu,hu'⟩
      have hv'' := (mem_monicDivisors05 ha.ne_zero).mpr ⟨hv,hv'⟩
      rw [div_prime hp hi,mem_insert,mem_singleton] at hu''
      rcases hu'' with rfl|rfl
      · rw [one_mul] at he
        exact Or.inl (he.symm ▸ hv'')
      exact Or.inr ⟨v,hv'',he.symm⟩
    rintro (hD|⟨x,hx,rfl⟩)
    · obtain ⟨hm,hd⟩ := (mem_monicDivisors05 ha.ne_zero).mp hD
      exact ⟨hm,hd.mul_left _⟩
    obtain ⟨hm,hd⟩ := (mem_monicDivisors05 ha.ne_zero).mp hx
    exact ⟨hp.mul hm,mul_dvd_mul dvd_rfl hd⟩
  have hdis : Disjoint T (T.image (P * ·)) := by
    refine disjoint_left.mpr ?_
    intro D hD h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact hi.not_isUnit (hc.isUnit_of_dvd' dvd_rfl
      ((dvd_mul_right P x).trans ((mem_monicDivisors05 ha.ne_zero).mp hD).2))
  rw [hs,sum_union hdis,sum_image (fun _ _ _ _ h => mul_left_cancel₀ hp.ne_zero h),sum_add_distrib]

theorem missing_prime (ha : a.Monic) (hs : Squarefree a) (hb : b.Monic) (hn : ¬ a ∣ b) :
    ∃ P : R3, P.Monic ∧ Irreducible P ∧ P ∣ a ∧ ¬ P ∣ b := by
  by_contra! h
  refine hn ((dvd_iff_normalizedFactors_le_normalizedFactors ha.ne_zero hb.ne_zero).mpr ?_)
  refine (Multiset.le_iff_subset ((squarefree_iff_nodup_normalizedFactors ha.ne_zero).mp hs)).mpr ?_
  intro P hp
  obtain ⟨hi,hm,hd⟩ := (Polynomial.mem_normalizedFactors_iff ha.ne_zero).mp hp
  exact (Polynomial.mem_normalizedFactors_iff hb.ne_zero).mpr ⟨hi,hm,h P hm hi hd⟩

theorem ortho_zero (ha : a.Monic) (hs : Squarefree a) (hb : b.Monic) (hn : ¬ a ∣ b) :
    (∑ D ∈ monicDivisors05 a, sign D * size (gcd D b)) = 0 := by
  obtain ⟨P,hp,hi,⟨a,rfl⟩,hnp⟩ := missing_prime ha hs hb hn
  have hm := hp.of_mul_monic_left ha
  have hc := (IsRelPrime.of_squarefree_mul hs).isCoprime
  rw [div_sum_prime hp hi hm hc]
  refine sum_eq_zero fun D hd => ?_
  have hD := ((mem_monicDivisors05 hm.ne_zero).mp hd).1
  have hg : gcd (P*D) b = gcd D b := by
    refine dvd_antisymm_of_normalize_eq (normalize_gcd _ _) (normalize_gcd _ _) ?_ ?_
    · have hcop := (hi.coprime_iff_not_dvd.mpr hnp).symm.of_isCoprime_of_dvd_left
        (gcd_dvd_right (P*D) b)
      exact dvd_gcd (hcop.dvd_of_dvd_mul_left (gcd_dvd_left _ _)) (gcd_dvd_right _ _)
    exact dvd_gcd ((gcd_dvd_left D b).mul_left P) (gcd_dvd_right _ _)
  rw [hg,sign_prime hi hD,neg_mul,add_neg_cancel]

theorem ortho_diag (ha : a.Monic) (hs : Squarefree a) :
    |∑ D ∈ monicDivisors05 a, sign D * size D| ≤ size a := by
  induction a using WellFounded.induction (measure (fun a : R3 => a.natDegree)).wf with
  | h a ih =>
    by_cases he : a = 1
    · simp [he,div_one]
    obtain ⟨P,hp,hi,⟨a,rfl⟩,_⟩ := missing_prime ha hs monic_one
      (fun hd => he (ha.eq_one_of_isUnit (isUnit_of_dvd_one hd)))
    have hm := hp.of_mul_monic_left ha
    have hc := (IsRelPrime.of_squarefree_mul hs).isCoprime
    have hl : a.natDegree < (P*a).natDegree := by
      rw [hp.natDegree_mul hm]
      exact Nat.lt_add_of_pos_left hi.natDegree_pos
    rw [div_sum_prime hp hi hm hc]
    calc
      _ = |(1-size P) * ∑ D ∈ monicDivisors05 a, sign D * size D| := by
        rw [mul_sum]
        congr 1
        apply sum_congr rfl
        intro D hD
        have hd := ((mem_monicDivisors05 hm.ne_zero).mp hD).1
        rw [sign_prime hi hd,size_mul hp hd]
        ring
      _ ≤ _ := by
        have hu : |1-size P| ≤ size P := by
          have hh : 1 ≤ size P := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)
          rw [abs_le]; constructor <;> linarith
        rw [abs_mul,size_mul hp hm]
        exact mul_le_mul hu (ih a hl hm hs.of_mul_right) (abs_nonneg _) (size_pos _).le

def kernel (R S : R3) : ℝ := ∑ a ∈ monicDivisors05 R, ∑ b ∈ monicDivisors05 S,
  sign a * sign b * size (gcd a b)

theorem kernel_zero (hr : R.Monic) (hz : Squarefree R) (hs : S.Monic) (hn : ¬ R ∣ S) :
    kernel R S = 0 := by
  unfold kernel
  rw [sum_comm]
  refine sum_eq_zero fun b hb => ?_
  obtain ⟨hm,hd⟩ := (mem_monicDivisors05 hs.ne_zero).mp hb
  have he := ortho_zero hr hz hm (fun h => hn (h.trans hd))
  calc
    _ = (∑ a ∈ monicDivisors05 R, sign a * size (gcd a b)) * sign b := by
      rw [sum_mul]
      exact sum_congr rfl fun a _ => by ring
    _ = _ := by rw [he,zero_mul]

theorem kernel_le (hr : R.Monic) (hz : Squarefree R) (hs : S.Monic) (ht : Squarefree S) :
    kernel R S ≤ if R = S then size R else 0 := by
  by_cases he : R = S
  · rw [ite_eq_left he,← he]
    unfold kernel
    rw [sum_comm,sum_eq_single_of_mem R ((mem_monicDivisors05 hr.ne_zero).mpr ⟨hr,dvd_rfl⟩)]
    · calc
        _ = (∑ a ∈ monicDivisors05 R, sign a * size a) * sign R := by
          rw [sum_mul]
          apply sum_congr rfl
          intro a ha
          obtain ⟨hm,hd⟩ := (mem_monicDivisors05 hr.ne_zero).mp ha
          rw [(gcd_eq_left_iff _ _ hm.normalize_eq_self).mpr hd]; ring
        _ ≤ _ := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul,sign_abs,mul_one]
          exact ortho_diag hr hz
    intro b hb hn
    obtain ⟨hm,hd⟩ := (mem_monicDivisors05 hr.ne_zero).mp hb
    have hu := ortho_zero hr hz hm (fun h => hn (mono_eq hm hr hd h))
    calc
      _ = (∑ a ∈ monicDivisors05 R, sign a * size (gcd a b)) * sign b := by
        rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
      _ = _ := by rw [hu,zero_mul]
  rw [ite_eq_right he]
  by_cases hd : R ∣ S
  · have hx : kernel R S = kernel S R := by
      unfold kernel
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [gcd_comm,mul_comm (sign a)]
    rw [hx,kernel_zero hs ht hr (fun h => he (mono_eq hr hs hd h))]
  rw [kernel_zero hr hz hs hd]

end
end Chowla05.Selberg

/- SelbergWeights05 -/
namespace Chowla05.Selberg
open Chowla02 Polynomial UniqueFactorizationMonoid
open Finset hiding lcm_dvd lcm_dvd_iff normalize_lcm normalize_gcd
open scoped Classical
noncomputable section

variable {h a b R : R3} {Y n j : ℕ}

def pool (h : R3) (Y j : ℕ) : Finset R3 :=
  (basisBox (j+1)).filter (Good h Y)

theorem pool_mem : a ∈ pool h Y j ↔ Good h Y a ∧ a.natDegree ≤ j := by
  rw [pool,mem_filter,basisBox_mem]
  constructor
  · rintro ⟨he,hg⟩
    exact ⟨hg,Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hg.1.ne_zero).mpr he)⟩
  rintro ⟨hg,he⟩
  exact ⟨(natDegree_lt_iff_degree_lt hg.1.ne_zero).mp (Nat.lt_succ_of_le he),hg⟩

theorem pool_one (h : R3) (Y j : ℕ) : 1 ∈ pool h Y j :=
  pool_mem.mpr ⟨Good.one _ _, by simp⟩

theorem pool_down (ha : a.Monic) (hd : a ∣ b) (hb : b ∈ pool h Y j) : a ∈ pool h Y j := by
  obtain ⟨⟨hm,hs,hc,hl⟩,he⟩ := pool_mem.mp hb
  exact pool_mem.mpr ⟨⟨ha,hs.squarefree_of_dvd hd,hc.of_isCoprime_of_dvd_left hd,
    fun P hp hP => hl _ hp (hP.trans hd)⟩,(natDegree_le_of_dvd hd hm.ne_zero).trans he⟩

theorem pool_lcm (ha : a ∈ pool h Y j) (hb : b ∈ pool h Y j) : lcm a b ∈ pool h Y (2*j) := by
  obtain ⟨⟨hm,hs,hc,hl⟩,he⟩ := pool_mem.mp ha
  obtain ⟨⟨hm',hs',hc',hl'⟩,he'⟩ := pool_mem.mp hb
  have hn : lcm a b ≠ 0 := lcm_ne_zero_iff.mpr ⟨hm.ne_zero,hm'.ne_zero⟩
  have hx := monic_normalize hn
  rw [normalize_lcm] at hx
  have hsq : Squarefree (lcm a b) := by
    apply IsRadical.squarefree hn
    intro k x h
    exact lcm_dvd (hs.isRadical k x ((dvd_lcm_left a b).trans h))
      (hs'.isRadical k x ((dvd_lcm_right a b).trans h))
  have hd : lcm a b ∣ a*b := lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  refine pool_mem.mpr ⟨⟨hx,hsq,(hc.mul_left hc').of_isCoprime_of_dvd_left hd,?_⟩,?_⟩
  · intro P hi hp
    exact (hi.prime.dvd_or_dvd (hp.trans hd)).elim (hl _ hi) (hl' _ hi)
  refine (natDegree_le_of_dvd hd (hm.mul hm').ne_zero).trans ?_
  rw [hm.natDegree_mul hm']; omega

def mass (h : R3) (Y j : ℕ) : ℝ := ∑ a ∈ pool h Y j, (size a)⁻¹

theorem mass_pos (h : R3) (Y j : ℕ) : 0 < mass h Y j :=
  sum_pos (fun a _ => inv_pos.mpr (size_pos a)) ⟨1,pool_one h Y j⟩

theorem mass_large (hn : 0 < n) (hY : 0 < Y) (hsize : 8*(n+1)^3 ≤ 3^(Y/2))
    (hh : h ≠ 0) (hd : h.natDegree ≤ n) (hj : j ≤ n) :
    (j:ℝ)+1 ≤ 4*Y*mass h Y j := by
  let T := Icc Y j
  let f := fun k => ∑ a ∈ level h Y k, (size a)⁻¹
  have he : mass h Y j = ∑ k ∈ range (j+1), f k := by
    unfold mass
    rw [← sum_fiberwise_of_maps_to (t := range (j+1)) (g := natDegree)
      (fun _ h₁ => mem_range.mpr (Nat.lt_succ_of_le (pool_mem.mp h₁).2))]
    refine sum_congr rfl ?_
    intro k hk
    have hle := Nat.le_of_lt_succ (mem_range.mp hk)
    have he : (pool h Y j).filter (fun a => a.natDegree = k) = level h Y k := by
      ext a
      rw [mem_filter,pool_mem,level_mem]
      exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,z.2.le.trans hle⟩,z.2⟩⟩
    rw [he]
  have h0 : 1 ≤ f 0 := by
    have hh0 : 1 ∈ level h Y 0 := level_mem.mpr ⟨Good.one _ _,natDegree_one⟩
    have hh1 : (size 1)⁻¹ ≤ f 0 := single_le_sum (fun a _ => (inv_pos.mpr (size_pos a)).le) hh0
    simpa using hh1
  have hp (k : ℕ) (hk : k ∈ T) : 1 ≤ (4:ℝ)*Y*f k := by
    obtain ⟨hu,hv⟩ := mem_Icc.mp hk
    have hlev : (3:ℝ)^k ≤ 4*Y*(level h Y k).card := by
      exact_mod_cast level_many hn hY hsize hh hd hu (hv.trans hj)
    have hf : f k = (level h Y k).card * ((3:ℝ)^k)⁻¹ := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun a ha => by rw [size,(level_mem.mp ha).2]
    rw [hf,← mul_assoc,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using hlev)
  have ht : 0 ∉ T := fun hh0 => (Nat.not_le_of_gt hY) (mem_Icc.mp hh0).1
  have hs : insert 0 T ⊆ range (j+1) := by
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact mem_range.mpr (by omega)
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
  rw [he]
  calc
    _ ≤ 4*(Y:ℝ)+(∑ _k ∈ T, (1:ℝ)) := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      have hh' : j+1 ≤ 4*Y+T.card := by unfold T; rw [Nat.card_Icc]; omega
      exact_mod_cast hh'
    _ ≤ 4*Y * ∑ k ∈ insert 0 T, f k := by
      rw [sum_insert ht,mul_add]
      refine add_le_add (le_mul_of_one_le_right (by positivity) h0) ?_
      rw [mul_sum]
      exact sum_le_sum hp
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => sum_nonneg fun a _ => (inv_pos.mpr (size_pos a)).le)) (by positivity)

def weight (h : R3) (Y j : ℕ) (a : R3) :=
  sign a * (∑ R ∈ (pool h Y j).filter (a ∣ ·), size a * (size R)⁻¹) / mass h Y j

theorem weight_one (h : R3) (Y j : ℕ) : weight h Y j 1 = 1 := by
  simp [weight,mass,(show (∑ a ∈ pool h Y j, (size a)⁻¹) ≠ 0 from (mass_pos h Y j).ne')]

theorem weight_le (ha : a ∈ pool h Y j) : |weight h Y j a| ≤ 1 := by
  let s := (pool h Y j).filter (a ∣ ·)
  have hm := (pool_mem.mp ha).1.1
  have he (R : R3) (hr : R ∈ s) : a * (R /ₘ a) = R := by
    obtain ⟨u,rfl⟩ := (mem_filter.mp hr).2
    rw [mul_divByMonic_cancel_left _ hm]
  have hg (R : R3) (hr : R ∈ s) : (R /ₘ a).Monic :=
    hm.of_mul_monic_left ((he R hr).symm ▸ (pool_mem.mp (mem_filter.mp hr).1).1.1)
  have hi : Set.InjOn (· /ₘ a) s := by
    intro R hr S hs hh
    exact (he R hr).symm.trans ((congrArg (a * ·) hh).trans (he S hs))
  have ht : s.image (· /ₘ a) ⊆ pool h Y j := by
    intro T hT
    obtain ⟨R,hr,rfl⟩ := mem_image.mp hT
    exact pool_down (hg R hr) ⟨a,(he R hr).symm.trans (mul_comm _ _)⟩ (mem_filter.mp hr).1
  have hpos := mass_pos h Y j
  have hh : 0 ≤ ∑ R ∈ s, size a * (size R)⁻¹ :=
    sum_nonneg fun R _ => mul_nonneg (size_pos _).le (inv_pos.mpr (size_pos R)).le
  rw [weight,abs_div,abs_mul,sign_abs,one_mul,abs_of_nonneg hh,abs_of_pos hpos,
    div_le_iff₀ hpos,one_mul]
  refine le_trans (b := ∑ T ∈ s.image (· /ₘ a), (size T)⁻¹) ?_
    (sum_le_sum_of_subset_of_nonneg ht (fun T _ _ => (inv_pos.mpr (size_pos T)).le))
  rw [sum_image hi]
  apply le_of_eq
  refine sum_congr rfl ?_
  intro R hr
  have hs : size R = size a * size (R /ₘ a) :=
    (congrArg size (he R hr)).symm.trans (size_mul hm (hg R hr))
  rw [hs,mul_inv,← mul_assoc,mul_inv_cancel₀ (size_pos _).ne',one_mul]

def pairs (h : R3) (Y j : ℕ) (E : R3) :=
  (pool h Y j ×ˢ pool h Y j).filter fun z : R3 × R3 => GCDMonoid.lcm z.1 z.2 = E

def coeff (h : R3) (Y j : ℕ) (E : R3) : ℝ :=
  ∑ z ∈ pairs h Y j E, weight h Y j z.1 * weight h Y j z.2

theorem coeff_apply (h : R3) (Y j : ℕ) (f : R3 → ℝ) :
    (∑ E ∈ pool h Y (2*j), coeff h Y j E * f E) =
      ∑ a ∈ pool h Y j, ∑ b ∈ pool h Y j, weight h Y j a * weight h Y j b * f (lcm a b) := by
  rw [← sum_product', ← sum_fiberwise_of_maps_to (t := pool h Y (2*j))
    (g := fun z : R3 × R3 => lcm z.1 z.2)
    (fun z hz => pool_lcm (mem_product.mp hz).1 (mem_product.mp hz).2)]
  refine sum_congr rfl fun E _ => ?_
  rw [coeff,sum_mul]
  exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

theorem pairs_subset {E : R3} (hE : E.Monic) :
    pairs h Y j E ⊆ monicDivisors05 E ×ˢ monicDivisors05 E := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp h₁
  exact mem_product.mpr ⟨(mem_monicDivisors05 hE.ne_zero).mpr
    ⟨(pool_mem.mp ha).1.1,h₂ ▸ dvd_lcm_left _ _⟩,
    (mem_monicDivisors05 hE.ne_zero).mpr ⟨(pool_mem.mp hb).1.1,h₂ ▸ dvd_lcm_right _ _⟩⟩

theorem coeff_one (h : R3) (Y j : ℕ) : coeff h Y j 1 = 1 := by
  have he : pairs h Y j 1 = {(1,1)} := by
    refine Subset.antisymm ?_ ?_
    · simpa [div_one] using (pairs_subset (h := h) (Y := Y) (j := j) monic_one)
    exact singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_product.mpr
      ⟨pool_one h Y j,pool_one h Y j⟩,by simp⟩)
  simp [coeff,he,weight_one]

theorem coeff_le {E : R3} (hE : E.Monic) : |coeff h Y j E| ≤ 4*tau E^2 := by
  calc
    _ ≤ ∑ z ∈ pairs h Y j E, |weight h Y j z.1 * weight h Y j z.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ pairs h Y j E, (1:ℝ) := by
      refine sum_le_sum ?_
      intro z hz
      obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hz).1
      rw [abs_mul]
      exact (mul_le_mul (weight_le hu) (weight_le hv) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
    _ ≤ ∑ _z ∈ monicDivisors05 E ×ˢ monicDivisors05 E, (1:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (pairs_subset hE) (fun _ _ _ => zero_le_one)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,mul_one]
      unfold tau
      nlinarith [sq_nonneg ((monicDivisors05 E).card:ℝ)]

theorem coeff_nonneg (h : R3) (Y j : ℕ) (V : R3) :
    0 ≤ ∑ E ∈ (pool h Y (2*j)).filter (· ∣ V), coeff h Y j E := by
  have he : (∑ E ∈ (pool h Y (2*j)).filter (· ∣ V), coeff h Y j E) =
      (∑ a ∈ (pool h Y j).filter (· ∣ V), weight h Y j a)^2 := by
    have he : (∑ E ∈ (pool h Y (2*j)).filter (· ∣ V), coeff h Y j E) =
        (∑ E ∈ pool h Y (2*j), coeff h Y j E * (if E ∣ V then 1 else 0)) := by
      simp [sum_filter,mul_ite]
    rw [he,coeff_apply,sq,sum_mul]
    simp only [mul_sum,sum_filter]
    refine sum_congr rfl ?_
    intro a _
    by_cases ha : a ∣ V
    · simp [lcm_dvd_iff,ha,mul_ite]
    simp [lcm_dvd_iff,ha]
  rw [he]
  exact sq_nonneg _

def build (h : R3) (Y j : ℕ) : Sieve h Y j where
  mods := pool h Y (2*j)
  c := coeff h Y j
  one_mem := pool_one h Y (2*j)
  c_one := coeff_one h Y j
  coeff E hE := coeff_le (pool_mem.mp hE).1.1
  support E hE := by
    obtain ⟨⟨ha,hb,hc,hd⟩,he⟩ := pool_mem.mp hE
    exact ⟨ha,hb,hc,he,hd⟩
  positive := coeff_nonneg h Y j

end
end Chowla05.Selberg

namespace Chowla05.Selberg
open Chowla02 Polynomial UniqueFactorizationMonoid
open Finset hiding lcm_dvd lcm_dvd_iff normalize_lcm normalize_gcd
open scoped Classical
noncomputable section

variable {h D M a b : R3} {Y n j k : ℕ} {lam : ZMod 3}

theorem weight_apply (h : R3) (Y j : ℕ) (f : R3 → ℝ) :
    mass h Y j * (∑ a ∈ pool h Y j, weight h Y j a * f a) =
    ∑ R ∈ pool h Y j, (size R)⁻¹ * ∑ a ∈ monicDivisors05 R, sign a * size a * f a := by
  have hm := (mass_pos h Y j).ne'
  simp only [weight,div_eq_mul_inv,sum_filter,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro R hr
  have he : monicDivisors05 R = (pool h Y j).filter (· ∣ R) := by
    ext a
    rw [mem_monicDivisors05 (pool_mem.mp hr).1.1.ne_zero,mem_filter]
    exact ⟨fun hw => ⟨pool_down hw.1 hw.2 hr,hw.2⟩,fun hw => ⟨(pool_mem.mp hw.1).1.1,hw.2⟩⟩
  rw [he,sum_filter]
  refine sum_congr rfl ?_
  intro a _
  by_cases hd : a ∣ R
  · rw [ite_eq_left hd,ite_eq_left hd]
    field_simp
  simp [hd]

theorem size_lcm (ha : a.Monic) (hb : b.Monic) :
    size a * size b * (size (lcm a b))⁻¹ = size (gcd a b) := by
  have hn : lcm a b ≠ 0 := lcm_ne_zero_iff.mpr ⟨ha.ne_zero,hb.ne_zero⟩
  have hg := monic_normalize (ne_zero_of_dvd_ne_zero ha.ne_zero (gcd_dvd_left a b))
  have hl := monic_normalize hn
  rw [normalize_gcd] at hg
  rw [normalize_lcm] at hl
  have he : a*b = gcd a b * lcm a b :=
    mono_eq (ha.mul hb) (hg.mul hl) (gcd_mul_lcm a b).symm.dvd (gcd_mul_lcm a b).dvd
  rw [← size_mul ha hb,he,size_mul hg hl,mul_assoc,mul_inv_cancel₀ (size_pos _).ne',mul_one]

theorem weight_pair (h : R3) (Y j : ℕ) :
    mass h Y j ^ 2 * (∑ E ∈ pool h Y (2*j), coeff h Y j E * (size E)⁻¹) =
    ∑ R ∈ pool h Y j, ∑ T ∈ pool h Y j, (size R)⁻¹ * (size T)⁻¹ * kernel R T := by
  let W := weight h Y j
  let A := pool h Y j
  have hu : (∑ E ∈ pool h Y (2*j), coeff h Y j E * (size E)⁻¹) =
      ∑ a ∈ A, W a * (∑ b ∈ A, W b * (size (lcm a b))⁻¹) := by
    rw [coeff_apply]
    simp only [W,A,mul_sum,mul_assoc]
  rw [hu,sq,mul_assoc]
  unfold W A
  rw [weight_apply]
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro R hr
  rw [mul_left_comm (mass h Y j), mul_sum (monicDivisors05 R)]
  simp only [mul_left_comm (mass h Y j) (sign _ * size _), weight_apply]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro T ht
  unfold kernel
  simp only [mul_sum]
  refine sum_congr rfl ?_
  intro a ha
  refine sum_congr rfl ?_
  intro b hb
  have ha' := ((mem_monicDivisors05 (pool_mem.mp hr).1.1.ne_zero).mp ha).1
  have hb' := ((mem_monicDivisors05 (pool_mem.mp ht).1.1.ne_zero).mp hb).1
  rw [← size_lcm ha' hb']
  ring

namespace Sieve
variable (S : Sieve h Y j)

def density : ℝ := ∑ E ∈ S.mods, S.c E * (size E)⁻¹

end Sieve

theorem density_build (h : R3) (Y j : ℕ) :
    (build h Y j).density ≤ (mass h Y j)⁻¹ := by
  have hm := mass_pos h Y j
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  change _ * (∑ E ∈ pool h Y (2*j), coeff h Y j E * (size E)⁻¹) ≤ _
  rw [weight_pair,sq,mul_assoc,mul_inv_cancel₀ hm.ne',mul_one]
  refine sum_le_sum ?_
  intro R hr
  have hR := (pool_mem.mp hr).1
  have hs := size_pos R
  calc
    _ ≤ ∑ T ∈ pool h Y j, (size R)⁻¹ * (size T)⁻¹ * (if R = T then size R else 0) := by
      refine sum_le_sum fun T ht => ?_
      have hT := (pool_mem.mp ht).1
      have ht' := size_pos T
      exact mul_le_mul_of_nonneg_left (kernel_le hR.1 hR.2.1 hT.1 hT.2.1) (by positivity)
    _ = _ := by
      simp only [mul_ite,mul_zero,sum_ite_eq,ite_eq_left hr]
      rw [mul_assoc,inv_mul_cancel₀ hs.ne',mul_one]

def crtBox (n : ℕ) (lam : ZMod 3) (h D M : R3) :=
  (countMonicBox n).filter (fun f => D ∣ f ∧ M ∣ C lam * f + h)

theorem crtBox_card (hD : D.Monic) (hM : M.Monic) (hdeg : D.natDegree+M.natDegree ≤ n)
    (hDM : IsCoprime D M) (hl : lam = 1 ∨ lam = -1) :
    (crtBox n lam h D M).card = 3^(n-D.natDegree-M.natDegree) := by
  obtain ⟨a,b,ha,hab⟩ := affine05_offsets hM hDM hl h
  have he := affine05_reindex hdeg (countMonicBox_mem n) (countMonicBox_mem _)
    hD rfl hM rfl hDM hl ha hab (fun _ _ _ => 1)
  simp only [modByMonic_eq_zero_iff_dvd hD,modByMonic_eq_zero_iff_dvd hM,sum_const,nsmul_eq_mul,
    mul_one,countMonicBox_card] at he
  unfold crtBox
  exact_mod_cast he

theorem crtBox_empty (hc : IsCoprime D h) (hn : ¬ IsCoprime D M) :
    crtBox n lam h D M = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  intro f hf
  obtain ⟨_,hd,hm⟩ := mem_filter.mp hf
  refine hn (IsCoprime.of_isCoprime_of_dvd_right ?_ hm)
  obtain ⟨x,y,he⟩ := hc
  obtain ⟨t,rfl⟩ := hd
  exact ⟨x - y * C lam * t, y, Eq.trans (by ring) he⟩

theorem size_pow (_hD : D.Monic) (_hM : M.Monic) (hdeg : D.natDegree+M.natDegree ≤ n) :
    (3:ℝ)^(n-D.natDegree-M.natDegree) = (3:ℝ)^n * (size D)⁻¹ * (size M)⁻¹ := by
  have hh : (3:ℝ)^n = 3^(n-D.natDegree-M.natDegree) * size D * size M := by
    rw [size,size,← pow_add,← pow_add,show n-D.natDegree-M.natDegree+D.natDegree+M.natDegree=n by omega]
  rw [hh]
  have hd := size_pos D
  have hm := size_pos M
  field_simp

namespace Sieve
variable (S : Sieve h Y j)

theorem avg (hk : 2*j ≤ k) :
    (∑ V ∈ countMonicBox k, S.B V) = (3:ℝ)^k * S.density := by
  simp only [B,density,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun E hE => ?_
  obtain ⟨hm,_,_,he,_⟩ := S.support E hE
  have hd : E.natDegree + (1:R3).natDegree ≤ k := by simp [he.trans hk]
  have hu := crtBox_card (h := 0) hm monic_one hd isCoprime_one_right (Or.inl (rfl : (1:ZMod 3) = 1))
  simp only [crtBox,one_dvd,and_true] at hu
  rw [← sum_filter,sum_const,nsmul_eq_mul,hu,Nat.cast_pow,Nat.cast_ofNat,size_pow hm monic_one hd,
    size_one,inv_one]
  ring

theorem density_nonneg : 0 ≤ S.density := by
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 3^(2*j) by positivity)
  rw [← S.avg le_rfl]
  exact sum_nonneg fun V _ => S.nonneg V

end Sieve
end
end Chowla05.Selberg

/- SelbergError05 -/
namespace Chowla05.Selberg
open Chowla02 Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
noncomputable section

variable {h P : R3} {n j Y : ℕ}

def budget (n : ℕ) : ℝ := 16*((n:ℝ)+1)^4

theorem budget_pos (n : ℕ) : 0 < budget n := by unfold budget; positivity

theorem tau_density (s : Finset R3) (hs : ∀ E ∈ s, E.Monic ∧ E.natDegree ≤ n) :
    (∑ E ∈ s, tau E^2 * (size E)⁻¹) ≤ ((n:ℝ)+1)^4 := by
  rw [← sum_fiberwise_of_maps_to (t := range (n+1)) (g := natDegree)
    (fun E hE => mem_range.mpr (Nat.lt_succ_of_le (hs _ hE).2))]
  calc
    _ ≤ ∑ _k ∈ range (n+1), ((n:ℝ)+1)^3 := by
      apply sum_le_sum
      intro k hk
      have ht : s.filter (fun E => E.natDegree = k) ⊆ countMonicBox k :=
        fun E hE => (countMonicBox_mem _ _).mpr
          ⟨(hs _ (mem_filter.mp hE).1).1,(mem_filter.mp hE).2⟩
      have hle : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      calc
        _ ≤ ∑ E ∈ countMonicBox k, tau E^2 * (size E)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg ht (fun E _ _ =>
            mul_nonneg (sq_nonneg _) (inv_pos.mpr (size_pos E)).le)
        _ = (∑ E ∈ countMonicBox k, tau E^2) * ((3:ℝ)^k)⁻¹ := by
          rw [sum_mul]
          exact sum_congr rfl fun E hE => by rw [size,((countMonicBox_mem _ _).mp hE).2]
        _ ≤ (3:ℝ)^k*((k:ℝ)+1)^3*((3:ℝ)^k)⁻¹ :=
          mul_le_mul_of_nonneg_right (tau_moment 2 k) (by positivity)
        _ = ((k:ℝ)+1)^3 := by field_simp
        _ ≤ ((n:ℝ)+1)^3 := pow_le_pow_left₀ (by positivity) (by gcongr) 3
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

namespace Sieve
variable (S : Sieve h Y j)

def val (E : R3) : ℝ := S.c E * (size E)⁻¹

theorem val_bound (hj : 2*j ≤ n) :
    (∑ E ∈ S.mods, |S.val E|) ≤ budget n := by
  have hh : ∀ E ∈ S.mods, E.Monic ∧ E.natDegree ≤ n :=
    fun E hE => ⟨(S.support E hE).1, (S.support E hE).2.2.2.1.trans hj⟩
  calc
    _ ≤ 16 * (∑ E ∈ S.mods, tau E ^ 2 * (size E)⁻¹) := by
      rw [mul_sum]
      refine sum_le_sum fun E hE => ?_
      rw [val,abs_mul,abs_of_pos (inv_pos.mpr (size_pos E)),← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((S.coeff E hE).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))) (inv_pos.mpr (size_pos E)).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (tau_density S.mods hh) (by norm_num)

theorem val_prime (hj : 2*j ≤ n) (hp : P.Monic) (hi : Irreducible P) :
    (∑ E ∈ S.mods.filter (P ∣ ·), |S.val E|) ≤ budget n * ((3:ℝ)^Y)⁻¹ := by
  let s := S.mods.filter (P ∣ ·)
  have he (E : R3) (hE : E ∈ s) : P * (E /ₘ P) = E := by
    obtain ⟨x,rfl⟩ := (mem_filter.mp hE).2
    rw [mul_divByMonic_cancel_left _ hp]
  have hm (E : R3) (hE : E ∈ s) : (E /ₘ P).Monic :=
    hp.of_mul_monic_left ((he E hE).symm ▸ (S.support E (mem_filter.mp hE).1).1)
  have hinj : Set.InjOn (· /ₘ P) s := by
    intro E hE F hF hh
    exact (he E hE).symm.trans ((congrArg (P * ·) hh).trans (he F hF))
  have hgood : ∀ U ∈ s.image (· /ₘ P), U.Monic ∧ U.natDegree ≤ n := by
    intro U hU
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hU
    obtain ⟨hu,_,_,hd,_⟩ := S.support E (mem_filter.mp hE).1
    exact ⟨hm E hE,(natDegree_le_of_dvd ⟨P,(he E hE).symm.trans (mul_comm _ _)⟩ hu.ne_zero).trans
      (hd.trans hj)⟩
  have ht : tau P ≤ 2 := by
    rw [tau,div_prime hp hi]
    have hn : (1:R3) ≠ P := fun hh => hi.not_isUnit (hh ▸ isUnit_one)
    simp [hn]
  calc
    _ ≤ 16 * (∑ U ∈ s.image (· /ₘ P), tau U^2 * (size U)⁻¹) * ((3:ℝ)^Y)⁻¹ := by
      rw [sum_image hinj,mul_sum,sum_mul]
      refine sum_le_sum fun E hE => ?_
      obtain ⟨hu,hd⟩ := mem_filter.mp hE
      have hdeg := (S.support E hu).2.2.2.2 P hi hd
      have hu' : (size P)⁻¹ ≤ ((3:ℝ)^Y)⁻¹ := by
        simpa only [one_div,size] using one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hdeg)
      have hx : tau E ≤ 2 * tau (E /ₘ P) := by
        calc
          _ = tau (P*(E /ₘ P)) := congrArg tau (he E hE).symm
          _ ≤ _ := (tau_mul hp (hm E hE)).trans (mul_le_mul_of_nonneg_right ht (tau_nonneg _))
      have hsize : size E = size P * size (E /ₘ P) :=
        (congrArg size (he E hE)).symm.trans (size_mul hp (hm E hE))
      rw [val,abs_mul,abs_of_pos (inv_pos.mpr (size_pos E)),hsize,mul_inv]
      calc
        _ ≤ 4*(2*tau (E /ₘ P))^2 * (((3:ℝ)^Y)⁻¹ * (size (E /ₘ P))⁻¹) := by
          have hq := size_pos P
          have hv := size_pos (E /ₘ P)
          exact mul_le_mul ((S.coeff E hu).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (tau_nonneg _) hx _) (by norm_num)))
            (mul_le_mul_of_nonneg_right hu' (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (tau_density _ hgood) (by norm_num)) (by positivity)

theorem val_bad (hj : 2*j ≤ n) {D : R3} (hD : D ≠ 0) (hd : D.natDegree ≤ n) :
    (∑ E ∈ S.mods.filter (fun E => ¬ IsCoprime E D), |S.val E|) ≤
      n * (budget n * ((3:ℝ)^Y)⁻¹) := by
  let t := (normalizedFactors D).toFinset
  have ht : t.card ≤ n := (Multiset.toFinset_card_le _).trans (((divDegree hD 1 (by decide)).1).trans hd)
  have hp (P : R3) (hP : P ∈ t) : Irreducible P ∧ P.Monic ∧ P ∣ D :=
    (Polynomial.mem_normalizedFactors_iff hD).mp (Multiset.mem_toFinset.mp hP)
  have he (E : R3) (hE : ¬ IsCoprime E D) : ∃ P ∈ t, P ∣ E := by
    by_contra! hh
    refine hE (isCoprime_of_irreducible_dvd (fun hz => hD hz.2) ?_)
    intro Q hQ hQE hQD
    obtain ⟨P,hm,hi,hp'⟩ := exists_monic_irreducible_factor Q hQ.not_isUnit
    exact hh P (Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hD).mpr
      ⟨hi,hm,hp'.trans hQD⟩)) (hp'.trans hQE)
  calc
    _ ≤ ∑ P ∈ t, ∑ E ∈ S.mods.filter (P ∣ ·), |S.val E| := by
      simp only [sum_filter]
      rw [sum_comm (s := t)]
      refine sum_le_sum fun E _ => ?_
      have hn (P : R3) (_ : P ∈ t) : 0 ≤ if P ∣ E then |S.val E| else 0 := by split <;> positivity
      by_cases hE : IsCoprime E D
      · rw [ite_eq_right (not_not.mpr hE)]
        exact sum_nonneg hn
      obtain ⟨P,hP,hd'⟩ := he E hE
      rw [ite_eq_left hE]
      simpa only [ite_eq_left hd'] using single_le_sum hn hP
    _ ≤ ∑ _P ∈ t, budget n * ((3:ℝ)^Y)⁻¹ :=
      sum_le_sum fun P hP => S.val_prime hj (hp P hP).2.1 (hp P hP).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hh := budget_pos n
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)

end Sieve
end
end Chowla05.Selberg

/- SelbergMain05 -/
namespace Chowla05.Selberg
open Chowla02 Finset Polynomial
open scoped Classical
noncomputable section

variable {h D M E F : R3} {n d e Y j : ℕ} {lam : ZMod 3}

theorem crtBox_inside (n : ℕ) (lam : ZMod 3) (h : R3) (hD : D.Monic) (hM : M.Monic)
    (E F : R3) :
    (crtBox n lam h D M).filter (fun f => E ∣ f /ₘ D ∧ F ∣ (C lam * f + h) /ₘ M) =
    crtBox n lam h (D*E) (M*F) := by
  have hh (a b c : R3) (ha : a.Monic) : a*c ∣ b ↔ a ∣ b ∧ c ∣ b /ₘ a := by
    constructor
    · rintro ⟨u,rfl⟩
      rw [mul_assoc,mul_divByMonic_cancel_left _ ha]
      exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
    rintro ⟨⟨u,rfl⟩,hd⟩
    rw [mul_divByMonic_cancel_left _ ha] at hd
    exact mul_dvd_mul dvd_rfl hd
  ext f
  rw [mem_filter,crtBox,crtBox,mem_filter,mem_filter,hh D _ E hD,hh M _ F hM]
  tauto

namespace Sieve
variable (S : Sieve h Y j)

def pair (D M : R3) : ℝ :=
  ∑ E ∈ S.mods, ∑ F ∈ S.mods, if IsCoprime (D*E) (M*F) then S.val E * S.val F else 0

def error (n Y : ℕ) : ℝ :=
  2*n * budget n^2 * ((3:ℝ)^Y)⁻¹

theorem error_nonneg (n Y : ℕ) : 0 ≤ error n Y := by unfold error; positivity

theorem pair_bound (hD : D.Monic) (hM : M.Monic) (hDM : IsCoprime D M)
    (hd : D.natDegree+2*j ≤ n) (he : M.natDegree ≤ n) :
    S.pair D M ≤ S.density^2 + error n Y := by
  have hj : 2*j ≤ n := by omega
  let L := (n:ℝ) * (budget n * ((3:ℝ)^Y)⁻¹)
  have hb := budget_pos n
  have hl : 0 ≤ L := by unfold L; positivity
  have hmain : S.density^2 = ∑ E ∈ S.mods, ∑ F ∈ S.mods, S.val E * S.val F := by
    unfold density val
    rw [sq,sum_mul_sum]
  have hE (E : R3) (he' : E ∈ S.mods) :
      (∑ F ∈ S.mods, if IsCoprime (D*E) (M*F) then S.val E * S.val F else 0) ≤
      (∑ F ∈ S.mods, S.val E * S.val F) +
      ((if ¬ IsCoprime E M then |S.val E| else 0) * budget n + |S.val E| * L) := by
    obtain ⟨hm,_,_,he'',_⟩ := S.support E he'
    have hbad := S.val_bad hj (hD.mul hm).ne_zero (by rw [hD.natDegree_mul hm]; omega)
    let b := if ¬ IsCoprime E M then |S.val E| else 0
    have hbn : 0 ≤ b := by unfold b; split <;> positivity
    refine le_trans (b := (∑ F ∈ S.mods, S.val E * S.val F) +
      (b * (∑ F ∈ S.mods, |S.val F|) +
       |S.val E| * (∑ F ∈ S.mods.filter (fun F => ¬ IsCoprime F (D*E)), |S.val F|))) ?_
      (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (S.val_bound hj) hbn)
        (mul_le_mul_of_nonneg_left hbad (abs_nonneg _))))
    rw [sum_filter,mul_sum S.mods _ b,mul_sum S.mods _ |S.val E|,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun F _ => ?_
    have hu : 0 ≤ S.val E * S.val F + |S.val E| * |S.val F| := by
      rw [← abs_mul]
      linarith [neg_le_abs (S.val E * S.val F)]
    by_cases hgood : IsCoprime (D*E) (M*F)
    · rw [ite_eq_left hgood]
      exact le_add_of_nonneg_right (add_nonneg (mul_nonneg hbn (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (by split <;> positivity)))
    rw [ite_eq_right hgood]
    by_cases hc : IsCoprime F (D*E)
    · have hx : ¬ IsCoprime E M := fun ht => hgood ((hDM.mul_left ht).mul_right hc.symm)
      simpa [b,hx,hc] using hu
    rw [ite_eq_left hc,← add_assoc,add_right_comm]
    exact add_nonneg hu (mul_nonneg hbn (abs_nonneg _))
  refine (sum_le_sum hE).trans ?_
  rw [sum_add_distrib,hmain]
  refine add_le_add le_rfl ?_
  rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_filter]
  calc
    _ ≤ L * budget n + budget n * L := add_le_add (mul_le_mul_of_nonneg_right (S.val_bad hj hM.ne_zero he) hb.le)
        (mul_le_mul_of_nonneg_right (S.val_bound hj) hl)
    _ = _ := by unfold L error; ring

theorem row_expand (n : ℕ) (lam : ZMod 3) (hD : D.Monic) (hM : M.Monic) :
    (∑ f ∈ crtBox n lam h D M, S.B (f /ₘ D) * S.B ((C lam * f + h) /ₘ M)) =
      ∑ E ∈ S.mods, ∑ F ∈ S.mods,
        ((crtBox n lam h (D*E) (M*F)).card:ℝ) * (S.c E * S.c F) := by
  simp only [B,sum_mul_sum,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun E _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun F _ => ?_
  rw [← crtBox_inside n lam h hD hM E F,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl ?_
  intro f _
  by_cases hx : E ∣ f /ₘ D <;> simp [hx]

theorem row (hD : D.Monic) (hM : M.Monic) (hc : IsCoprime D h)
    (hde : D.natDegree+M.natDegree+4*j ≤ n) (hl : lam = 1 ∨ lam = -1) :
    (∑ f ∈ crtBox n lam h D M, S.B (f /ₘ D) * S.B ((C lam * f + h) /ₘ M)) =
      (3:ℝ)^n * (size D)⁻¹ * (size M)⁻¹ * S.pair D M := by
  rw [S.row_expand n lam hD hM,pair,mul_sum]
  refine sum_congr rfl fun E hE => ?_
  rw [mul_sum]
  refine sum_congr rfl fun F hF => ?_
  obtain ⟨hem,_,hec,hed,_⟩ := S.support E hE
  obtain ⟨hfm,_,_,hfd,_⟩ := S.support F hF
  have hh : (D*E).natDegree+(M*F).natDegree ≤ n := by
    rw [hD.natDegree_mul hem,hM.natDegree_mul hfm]; omega
  by_cases hGood : IsCoprime (D*E) (M*F)
  · rw [ite_eq_left hGood,crtBox_card (hD.mul hem) (hM.mul hfm) hh hGood hl,Nat.cast_pow,
      Nat.cast_ofNat,size_pow (hD.mul hem) (hM.mul hfm) hh,size_mul hD hem,size_mul hM hfm,mul_inv,mul_inv]
    unfold val
    ring
  rw [ite_eq_right hGood,crtBox_empty (hc.mul_left hec) hGood]
  simp

theorem main_le (hd : 2*j ≤ d) (he : 2*j ≤ e) (hde : d+e+4*j ≤ n)
    (hl : lam = 1 ∨ lam = -1) :
    S.main n d e lam ≤ S.density^2 * (S.density^2 + error n Y) := by
  let L := S.density^2 + error n Y
  let w := (3:ℝ)^n * ((3:ℝ)^d)⁻¹ * ((3:ℝ)^e)⁻¹
  have hw : 0 ≤ w := by unfold w; positivity
  have hL : 0 ≤ L := add_nonneg (sq_nonneg _) (error_nonneg _ _)
  let A := fun D M : R3 => (S.B D * S.B M) * (w * L)
  have hA (D M : R3) : 0 ≤ A D M :=
    mul_nonneg (mul_nonneg (S.nonneg _) (S.nonneg _)) (mul_nonneg hw hL)
  have hsum : ((3:ℝ)^n)⁻¹ * (∑ D ∈ countMonicBox d, ∑ M ∈ countMonicBox e, A D M) =
      S.density^2 * L := by
    unfold A
    simp only [← sum_mul,← mul_sum]
    rw [S.avg hd,S.avg he]
    unfold w
    field_simp
  rw [← hsum]
  unfold main
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
  intro D hD
  obtain ⟨hm,hu⟩ := (countMonicBox_mem _ _).mp hD
  refine le_trans (b := ∑ M ∈ (countMonicBox e).filter
    (fun M => IsCoprime D M ∧ IsCoprime (D*M) h), A D M)
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun M _ _ => hA D M))
  intro M hM
  obtain ⟨hM,hc,hcc⟩ := mem_filter.mp hM
  obtain ⟨hm',hu'⟩ := (countMonicBox_mem _ _).mp hM
  calc
    _ = (S.B D * S.B M) *
        (∑ f ∈ crtBox n lam h D M, S.B (f /ₘ D) * S.B ((C lam * f + h) /ₘ M)) := by
      rw [mul_sum]
      exact sum_congr rfl fun f _ => by ring
    _ = (S.B D * S.B M) * (w * S.pair D M) := by
      rw [S.row hm hm' hcc.of_mul_left_left (by omega) hl,size,size,hu,hu']
    _ ≤ A D M := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (S.pair_bound hm hm' hc (by omega) (by omega)) hw)
        (mul_nonneg (S.nonneg _) (S.nonneg _))

end Sieve

theorem main_bound (hn : 0 < n) (hY : 0 < Y) (hsize : 8*(n+1)^3 ≤ 3^(Y/2))
    (hh : h ≠ 0) (hh' : h.natDegree ≤ n) (hd : 2*j ≤ d) (he : 2*j ≤ e)
    (hde : d+e+4*j ≤ n) (hl : lam = 1 ∨ lam = -1) :
    (build h Y j).main n d e lam ≤
      (4*Y/((j:ℝ)+1))^4 + 512*n*((n:ℝ)+1)^8*((3:ℝ)^Y)⁻¹ := by
  let S := build h Y j
  have hv := S.density_nonneg
  have hpos := mass_pos h Y j
  have hlarge := mass_large hn hY hsize hh hh' (by omega : j ≤ n)
  have hupper : S.density ≤ 4*Y/((j:ℝ)+1) := by
    refine (density_build h Y j).trans ?_
    rw [le_div_iff₀ (by positivity),inv_mul_le_iff₀ hpos]
    rwa [mul_comm (mass h Y j)]
  have hsmall : S.density ≤ 1 := by
    refine (density_build h Y j).trans (inv_le_one_of_one_le₀ ?_)
    have hl : (size 1)⁻¹ ≤ mass h Y j :=
      single_le_sum (fun a _ => (inv_pos.mpr (size_pos a)).le) (pool_one h Y j)
    simpa using hl
  refine (S.main_le hd he hde hl).trans ?_
  calc
    _ = S.density^4 + S.density^2 * Sieve.error n Y := by ring
    _ ≤ (4*Y/((j:ℝ)+1))^4 + Sieve.error n Y := by
      refine add_le_add (pow_le_pow_left₀ hv hupper _) ?_
      exact mul_le_of_le_one_left (Sieve.error_nonneg _ _) (pow_le_one₀ hv hsmall)
    _ = _ := by unfold Sieve.error budget; ring

 
theorem main_log (hn : 2 ≤ n) (hY : 0 < Y) (hsize : 8*(n+1)^3 ≤ 3^(Y/2))
    (hbig : (n+1)^13 ≤ 3^Y) (hh : h ≠ 0) (hh' : h.natDegree ≤ n)
    (hd : 2*j ≤ d) (he : 2*j ≤ e) (hde : d+e+4*j ≤ n) (hl : lam = 1 ∨ lam = -1)
    {A K : ℝ} (ha : 0 ≤ A) (_hk : 0 ≤ K) (hy : (Y:ℝ) ≤ A * Real.log n)
    (hj : (n:ℝ) ≤ K*((j:ℝ)+1)) :
    (build h Y j).main n d e lam ≤
      ((4*A*K)^4 + 8192)*(Real.log n / (n:ℝ))^4 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hlo : (1:ℝ)/2 ≤ Real.log n := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 2) hn')
    rw [show (1:ℝ)/2 = 1-(2:ℝ)⁻¹ by norm_num]
    exact Real.one_sub_inv_le_log_of_pos (by norm_num)
  have hlog : 0 ≤ Real.log n := by linarith
  have hmain : (4:ℝ)*Y/((j:ℝ)+1) ≤ 4*A*K * (Real.log n / (n:ℝ)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
    calc
      _ ≤ (4:ℝ)*(A*Real.log n)*(K*((j:ℝ)+1)) := by gcongr
      _ = _ := by ring
  have hb : ((n:ℝ)+1)^13 ≤ (3:ℝ)^Y := by exact_mod_cast hbig
  have hsmall : (512:ℝ)*n*((n:ℝ)+1)^8*((3:ℝ)^Y)⁻¹ ≤ 8192*(Real.log n / (n:ℝ))^4 := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm _ (((3:ℝ)^Y)⁻¹),← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    calc
      _ ≤ (512:ℝ)*((n:ℝ)+1)*((n:ℝ)+1)^8*((n:ℝ)+1)^4 := by gcongr <;> linarith
      _ = 8192*((1:ℝ)/2)^4*((n:ℝ)+1)^13 := by ring
      _ ≤ _ := by gcongr
  refine (main_bound (by omega) hY hsize hh hh' hd he hde hl).trans ?_
  rw [add_mul,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (by positivity) hmain _) hsmall

def signed (A : Data n d e) (S : Sieve A.h Y j) : ℂ :=
  ((3:ℂ)^n)⁻¹ * ∑ D ∈ countMonicBox d, ∑ M ∈ countMonicBox e,
    ∑ f ∈ crtBox n A.lam A.h D M,
      A.ψ (f - X^n) * A.J f * (A.mu (f /ₘ D) : ℂ) * (A.mu ((C A.lam*f+A.h) /ₘ M) : ℂ) *
        ((S.B D * S.B (f /ₘ D) * S.B M * S.B ((C A.lam*f+A.h) /ₘ M) : ℝ) : ℂ)

theorem signed_le (A : Data n d e) (S : Sieve A.h Y j) :
    ‖signed A S‖ ≤ S.main n d e A.lam := by
  have hmu (a : R3) : ‖(A.mu a : ℂ)‖ ≤ 1 := by
    by_cases ha : a = 0
    · simp [(A.hmu _).1 ha]
    by_cases hs : Squarefree a
    · simp [((A.hmu _).2 ha).1 hs,norm_pow]
    simp [((A.hmu _).2 ha).2 hs]
  have hJ (f : R3) : ‖A.J f‖ ≤ 1 := by
    by_cases hf : IsCoprime f A.h
    · simp [(A.hc f).1 hf]
    simp [(A.hc f).2 hf]
  rw [signed,norm_mul,norm_inv,norm_pow,Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum ?_)) (by positivity)
  intro D _
  rw [← sum_subset (filter_subset (fun M => IsCoprime D M ∧ IsCoprime (D*M) A.h)
    (countMonicBox e)) (by
      intro M hM hn
      refine sum_eq_zero ?_
      intro f hf
      obtain ⟨_,hd,he⟩ := mem_filter.mp hf
      have bad : ¬ IsCoprime f A.h := fun hc =>
        hn (mem_filter.mpr ⟨hM,coprime_support A.hl hc hd he⟩)
      rw [(A.hc f).2 bad,mul_zero,zero_mul,zero_mul,zero_mul])]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro M _
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro f _
  have hp : 0 ≤ S.B D * S.B (f /ₘ D) * S.B M * S.B ((C A.lam*f+A.h) /ₘ M) :=
    mul_nonneg (mul_nonneg (mul_nonneg (S.nonneg _) (S.nonneg _)) (S.nonneg _)) (S.nonneg _)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (S.nonneg _),A.hp.2.2,one_mul]
  refine mul_le_of_le_one_left hp ?_
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hmu _)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (hmu _)).trans (hJ _))

def cutoff (k n : ℕ) := 2*((Nat.log 3 n + 1)*k)

theorem cutoff_size (hn : 2 ≤ n) {k : ℕ} (hk : 7 ≤ k) :
    0 < cutoff k n ∧ 8*(n+1)^3 ≤ 3^(cutoff k n/2) ∧
    (n+1)^(2*k) ≤ 3^cutoff k n ∧ (cutoff k n : ℝ) ≤ 8*k*Real.log n := by
  have hp : 0 < k := by omega
  have hpow : n+1 ≤ 3^(Nat.log 3 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hk' : (n+1)^k ≤ 3^((Nat.log 3 n + 1)*k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hpow _
  unfold cutoff
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    refine le_trans (b := (n+1)^6) ?_ ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk')
    rw [show 6 = 3+3 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ n+1) 3)
  · rw [Nat.mul_comm 2 k, Nat.mul_comm 2, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hk' _
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (1:ℝ)/2 ≤ Real.log 3 := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 3 by norm_num)]
  have hlow : (1:ℝ)/2 ≤ Real.log n := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 2) hn')
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hle : (3:ℝ)^Nat.log 3 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 3 (by omega : n ≠ 0)
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hlog
  have hu : (Nat.log 3 n:ℝ)+1 ≤ 4*Real.log n := by
    linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (Nat.log 3 n))]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) k)]

theorem signed_bound (A : Data n d e) {k r : ℕ} (hn : 2 ≤ n) (hk : 7 ≤ k) (hr : 0 < r)
    (hd : 2*(n/r) ≤ d) (he : 2*(n/r) ≤ e) (hde : d+e+4*(n/r) ≤ n) :
    ‖signed A (build A.h (cutoff k n) (n/r))‖ ≤
      ((4*(8*(k:ℝ))*r)^4+8192)*(Real.log n / (n:ℝ))^4 := by
  obtain ⟨hY,hsize,hbig,hy⟩ := cutoff_size hn hk
  have hv : (n+1)^13 ≤ 3^cutoff k n :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans hbig
  have hj : n ≤ r*(n/r+1) := by
    have hx := Nat.mod_add_div n r
    have hu := Nat.mod_lt n hr
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine (signed_le _ _).trans (main_log hn hY hsize hv A.hh A.shift_degree hd he hde A.hl
    (by positivity) (by positivity) hy ?_)
  exact_mod_cast hj

end
end Chowla05.Selberg

/- SelbergConv05 -/
namespace Chowla05.Selberg
open Chowla02 Finset Polynomial
open scoped Classical
noncomputable section

variable {a b f : R3} {d x z : ℕ}

def conv (A B : R3 → ℂ) (f : R3) : ℂ :=
  ∑ D ∈ monicDivisors05 f, A D * B (f /ₘ D)

def cut (d : ℕ) (A : R3 → ℂ) (D : R3) : ℂ := if D.natDegree = d then A D else 0

def mob (mu : R3 → ℤ) (D : R3) : ℂ := mu D

theorem cut_conv (d : ℕ) (A B : R3 → ℂ) (f : R3) :
    conv (cut d A) B f = ∑ D ∈ (monicDivisors05 f).filter (fun D => D.natDegree = d),
      A D * B (f /ₘ D) := by simp [conv,cut,sum_filter,ite_mul]

theorem cut_gamma (mu : R3 → ℤ) (d : ℕ) (A : R3 → ℂ) :
    conv (cut d A) (mob mu) = gamma mu d A := by
  funext f
  rw [cut_conv]
  rfl

theorem sigma_div (hf : f.Monic) (ha : a ∈ monicDivisors05 f) :
    a.Monic ∧ (f /ₘ a).Monic ∧ a*(f /ₘ a) = f ∧ a ∣ f ∧ (f /ₘ a) ∣ f := by
  obtain ⟨hm,u,rfl⟩ := (mem_monicDivisors05 hf.ne_zero).mp ha
  rw [mul_divByMonic_cancel_left _ hm]
  exact ⟨hm,hm.of_mul_monic_left hf,rfl,dvd_mul_right _ _,dvd_mul_left _ _⟩

theorem conv_comm (A B : R3 → ℂ) (hf : f.Monic) : conv A B f = conv B A f := by
  unfold conv
  have h (D : R3) (hD : D ∈ monicDivisors05 f) :
      f /ₘ D ∈ monicDivisors05 f ∧ f /ₘ (f /ₘ D) = D := by
    obtain ⟨hm,hu,he,_,hd⟩ := sigma_div hf hD
    refine ⟨(mem_monicDivisors05 hf.ne_zero).mpr ⟨hu,hd⟩,?_⟩
    exact (congrArg (· /ₘ (f /ₘ D)) he.symm).trans
      ((congrArg (· /ₘ (f /ₘ D)) (mul_comm D (f /ₘ D))).trans (mul_divByMonic_cancel_left D hu))
  refine sum_bij (fun D _ => f /ₘ D) (fun D hD => (h D hD).1) ?_ ?_ ?_
  · intro D hD E hE he
    exact (h D hD).2.symm.trans ((congrArg (fun u => f /ₘ u) he).trans (h E hE).2)
  · exact fun D hD => ⟨f /ₘ D,(h D hD).1,(h D hD).2⟩
  intro D hD
  rw [(h D hD).2,mul_comm]

theorem conv_assoc (A B C : R3 → ℂ) (hf : f.Monic) :
    conv A (conv B C) f = conv (conv A B) C f := by
  unfold conv
  simp only [mul_sum,sum_mul]
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun z _ => ⟨z.1*z.2,z.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_sigma.mp h
    change a ∈ monicDivisors05 f at ha
    change b ∈ monicDivisors05 (f /ₘ a) at hb
    obtain ⟨hm,hu,he,_⟩ := sigma_div hf ha
    obtain ⟨hv,_,_,hd,_⟩ := sigma_div hu hb
    exact mem_sigma.mpr ⟨(mem_monicDivisors05 hf.ne_zero).mpr
      ⟨hm.mul hv,(mul_dvd_mul dvd_rfl hd).trans (dvd_of_eq he)⟩,
      (mem_monicDivisors05 (hm.mul hv).ne_zero).mpr ⟨hm,dvd_mul_right _ _⟩⟩
  · rintro ⟨a,b⟩ h ⟨c,d⟩ _ he
    have ha := ((mem_monicDivisors05 hf.ne_zero).mp (mem_sigma.mp h).1).1
    have e₁ : a*b = c*d := congrArg Sigma.fst he
    have e₂ : a = c := congrArg (fun z : Σ _ : R3, R3 => z.2) he
    subst c
    have e := mul_left_cancel₀ ha.ne_zero e₁
    subst d
    rfl
  · rintro ⟨D,a⟩ h
    obtain ⟨hD,ha⟩ := mem_sigma.mp h
    change D ∈ monicDivisors05 f at hD
    change a ∈ monicDivisors05 D at ha
    obtain ⟨hD',u,rfl⟩ := (mem_monicDivisors05 hf.ne_zero).mp hD
    obtain ⟨ha',b,rfl⟩ := (mem_monicDivisors05 hD'.ne_zero).mp ha
    have hb := ha'.of_mul_monic_left hD'
    have hu := hD'.of_mul_monic_left hf
    refine ⟨⟨a,b⟩,mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
    · exact (mem_monicDivisors05 hf.ne_zero).mpr ⟨ha',(dvd_mul_right a b).mul_right u⟩
    change b ∈ monicDivisors05 ((a*b*u) /ₘ a)
    rw [mul_assoc,mul_divByMonic_cancel_left _ ha']
    exact (mem_monicDivisors05 (hb.mul hu).ne_zero).mpr ⟨hb,dvd_mul_right _ _⟩
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb⟩ := mem_sigma.mp h
  change a ∈ monicDivisors05 f at ha
  change b ∈ monicDivisors05 (f /ₘ a) at hb
  obtain ⟨hm,v,rfl⟩ := (mem_monicDivisors05 hf.ne_zero).mp ha
  rw [mul_divByMonic_cancel_left _ hm] at hb
  obtain ⟨hv,u,rfl⟩ := (mem_monicDivisors05 (hm.of_mul_monic_left hf).ne_zero).mp hb
  change A a * (B b * C ((a*(b*u) /ₘ a) /ₘ b)) =
    A a * B ((a*b) /ₘ a) * C (a*(b*u) /ₘ (a*b))
  rw [mul_divByMonic_cancel_left _ hm,mul_divByMonic_cancel_left _ hv,
    mul_divByMonic_cancel_left _ hm,← mul_assoc a,mul_divByMonic_cancel_left _ (hm.mul hv),mul_assoc]

theorem conv_flip (A B C : R3 → ℂ) (hf : f.Monic) :
    conv A (conv B C) f = conv B (conv A C) f := by
  rw [conv_assoc A B C hf,conv_assoc B A C hf]
  exact sum_congr rfl fun D hD => by
    rw [conv_comm A B (sigma_div hf hD).1]

theorem conv_add (A B C : R3 → ℂ) (f : R3) :
    conv (fun D => A D + B D) C f = conv A C f + conv B C f := by
  simp [conv,add_mul,sum_add_distrib]

theorem conv_sum (I : Finset ℕ) (A : ℕ → R3 → ℂ) (B : R3 → ℂ) (f : R3) :
    conv (fun D => ∑ i ∈ I, A i D) B f = ∑ i ∈ I, conv (A i) B f := by
  simp only [conv,sum_mul]
  rw [sum_comm]

theorem conv_congr (A B C : R3 → ℂ) (hf : f.Monic)
    (he : ∀ D : R3, D.Monic → A D = B D) : conv A C f = conv B C f := by
  exact sum_congr rfl fun D hD => by rw [he D (sigma_div hf hD).1]

theorem cut_sum (I : Finset ℕ) (A : R3 → ℂ) (ha : a.Monic)
    (hs : ∀ a : R3, a.Monic → A a ≠ 0 → a.natDegree ∈ I) :
    A a = ∑ i ∈ I, cut i A a := by
  by_cases hx : A a = 0
  · simp [cut,hx]
  simp [cut,hs a ha hx]

theorem cut_conv_const (A : R3 → ℂ) (hxd : x ≤ d) (hf : f.Monic) :
    cut d (conv (cut x A) (fun _ => 1)) f =
    conv (cut x A) (cut (d-x) (fun _ => 1)) f := by
  change (if f.natDegree = d then conv (cut x A) (fun _ => 1) f else 0) = _
  rw [cut_conv,cut_conv]
  by_cases h : f.natDegree = d
  · rw [ite_eq_left h]
    refine sum_congr rfl ?_
    intro a ha
    obtain ⟨hm,hd⟩ := mem_filter.mp ha
    rw [cut,natDegree_divByMonic _ (sigma_div hf hm).1,hd,h,ite_eq_left rfl]
  rw [ite_eq_right h]
  symm
  refine sum_eq_zero ?_
  intro a ha
  obtain ⟨hm,hd⟩ := mem_filter.mp ha
  have hle := natDegree_le_of_dvd (sigma_div hf hm).2.2.2.1 hf.ne_zero
  have h' : f.natDegree - x ≠ d-x := by omega
  rw [cut,natDegree_divByMonic _ (sigma_div hf hm).1,hd,ite_eq_right h',mul_zero]

theorem conv_bound {A B : R3 → ℂ} {c k : ℝ} {i j : ℕ} (hf : f.Monic)
    (hA : ∀ a : R3, a.Monic → ‖A a‖ ≤ c * tau a ^ i)
    (hB : ∀ a : R3, a.Monic → ‖B a‖ ≤ k * tau a ^ j)
    (hc : 0 ≤ c) (hk : 0 ≤ k) :
    ‖conv A B f‖ ≤ (c*k) * tau f^(i+j+1) := by
  have ht := tau_nonneg f
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _D ∈ monicDivisors05 f, (c * tau f ^ i)*(k * tau f ^ j) := by
      refine sum_le_sum ?_
      intro D hD
      obtain ⟨hd,hu,_,hdf,huf⟩ := sigma_div hf hD
      rw [norm_mul]
      exact mul_le_mul ((hA _ hd).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (tau_nonneg _) (tau_dvd hd hf hdf) _) hc))
        ((hB _ hu).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (tau_nonneg _) (tau_dvd hu hf huf) _) hk))
        (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,pow_succ,pow_add]
      unfold tau
      ring

theorem cut_bound {A : R3 → ℂ} {c : ℝ} {i : ℕ} (d : ℕ)
    (hA : ∀ a : R3, a.Monic → ‖A a‖ ≤ c * tau a ^ i) :
    ∀ a : R3, a.Monic → ‖cut d A a‖ ≤ c * tau a ^ i := by
  intro a ha
  unfold cut
  split
  · exact hA _ ha
  rw [norm_zero]
  exact (norm_nonneg _).trans (hA _ ha)

end
end Chowla05.Selberg

/- SelbergLift05 -/
namespace Chowla05.Selberg
open Chowla02 Finset Polynomial
open scoped Classical
noncomputable section

variable {f h : R3} {Y j d : ℕ} {mu : R3 → ℤ}

theorem conv_add_right (A B C : R3 → ℂ) (f : R3) :
    conv A (fun D => B D + C D) f = conv A B f + conv A C f := by
  simp [conv,mul_add,sum_add_distrib]

theorem mob_bound (hmu : IsMobius3 mu) (a : R3) (_ : a.Monic) :
    ‖mob mu a‖ ≤ 1 * tau a ^ 0 := by
  simpa only [mob,pow_zero,mul_one] using mu_bound hmu a

theorem one_bound (a : R3) (_ : a.Monic) : ‖(1:ℂ)‖ ≤ 1 * tau a ^ 0 := by simp

def Modest (A : R3 → ℂ) := ∀ a : R3, a.Monic → ‖A a‖ ≤ 32 * tau a ^ 6

theorem modest_of {A : R3 → ℂ} {c : ℝ} {i : ℕ}
    (hc : c ≤ 32) (hi : i ≤ 6) (ha : ∀ a : R3, a.Monic → ‖A a‖ ≤ c * tau a ^ i) :
    Modest A := fun a h => (ha a h).trans (mul_le_mul hc
      (pow_le_pow_right₀ (one_le_tau h) hi) (pow_nonneg (tau_nonneg _) _) (by norm_num))

namespace Sieve
variable (S : Sieve h Y j)

def mask (E : R3) : ℂ := S.B E
def remA (E : R3) : ℂ := if E ∈ S.mods.erase 1 then S.c E else 0
def remB (mu : R3 → ℤ) (E : R3) : ℂ := S.remA E * mob mu E
def liftMu (mu : R3 → ℤ) (V : R3) : ℂ :=
  mob mu V + conv (S.remB mu) (mob mu) V
def liftRow (mu : R3 → ℤ) (d : ℕ) := conv (cut d S.mask) (S.liftMu mu)
def actual (mu : R3 → ℤ) (d : ℕ) :=
  conv (cut d S.mask) (fun V => S.mask V * mob mu V)
def opposite (mu : R3 → ℤ) (d : ℕ) (V : R3) :=
  cut d S.mask V + conv (cut d S.mask) (S.remB mu) V

theorem remA_support {E : R3} (he : S.remA E ≠ 0) : E ∈ S.mods ∧ E.natDegree ∈ Icc Y (2*j) := by
  have hh : E ∈ S.mods.erase 1 := by
    by_contra hn
    exact he (ite_eq_right hn)
  obtain ⟨hn,hd⟩ := mem_erase.mp hh
  obtain ⟨hm,_,_,hg,hp⟩ := S.support _ hd
  obtain ⟨P,_,hi,hdiv⟩ := exists_monic_irreducible_factor E (fun h => hn (hm.eq_one_of_isUnit h))
  exact ⟨hd,mem_Icc.mpr ⟨(hp P hi hdiv).trans (natDegree_le_of_dvd hdiv hm.ne_zero),hg⟩⟩

theorem remB_support {E : R3} (he : S.remB mu E ≠ 0) : E ∈ S.mods ∧ E.natDegree ∈ Icc Y (2*j) :=
  S.remA_support (left_ne_zero_of_mul he)

theorem remA_bound (a : R3) (_ : a.Monic) : ‖S.remA a‖ ≤ 4 * tau a ^ 2 := by
  unfold remA
  split
  · rename_i h
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact S.coeff _ (mem_erase.mp h).2
  rw [norm_zero]
  positivity

theorem remB_bound (hmu : IsMobius3 mu) (a : R3) (ha : a.Monic) :
    ‖S.remB mu a‖ ≤ 4 * tau a ^ 2 := by
  rw [remB,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mu_bound hmu a)).trans (S.remA_bound _ ha)

theorem mask_bound (a : R3) (ha : a.Monic) : ‖S.mask a‖ ≤ 4 * tau a ^ 3 := by
  rw [mask,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (S.nonneg _)]
  exact S.bound ha

theorem mask_eq (hf : f.Monic) :
    S.mask f = 1 + conv S.remA (fun _ => 1) f := by
  let T := S.mods.filter (· ∣ f)
  have h1 : 1 ∈ T := mem_filter.mpr ⟨S.one_mem,one_dvd _⟩
  have he : (monicDivisors05 f).filter (· ∈ S.mods.erase 1) = T.erase 1 := by
    ext E
    rw [mem_filter,mem_monicDivisors05 hf.ne_zero,mem_erase,mem_erase,mem_filter]
    exact ⟨fun x => ⟨x.2.1,x.2.2,x.1.2⟩,fun x => ⟨⟨(S.support _ x.2.1).1,x.2.2⟩,x.1,x.2.1⟩⟩
  rw [mask,B,Complex.ofReal_sum]
  change (∑ E ∈ T, (S.c E : ℂ)) = _
  rw [← add_sum_erase _ _ h1,S.c_one,Complex.ofReal_one]
  simp only [conv,remA,mul_one,← sum_filter,he]

theorem liftMu_bound (hmu : IsMobius3 mu) (a : R3) (ha : a.Monic) :
    ‖S.liftMu mu a‖ ≤ 5 * tau a ^ 3 := by
  refine (norm_add_le _ _).trans ?_
  have ht : 1 ≤ tau a ^ 3 := one_le_pow₀ (one_le_tau ha)
  have h : ‖mob mu a‖ ≤ 1 := mu_bound hmu a
  have hb := conv_bound ha (S.remB_bound hmu) (mob_bound hmu) (by norm_num) (by norm_num)
  norm_num at hb
  linarith

theorem liftRow_bound (hmu : IsMobius3 mu) (d : ℕ) (hf : f.Monic) :
    ‖S.liftRow mu d f‖ ≤ 20 * tau f ^ 7 := by
  simpa only [liftRow, show (3:ℕ)+3+1=7 by decide,show (4:ℝ)*5 = 20 by norm_num] using
    conv_bound hf (cut_bound d S.mask_bound) (S.liftMu_bound hmu) (by norm_num) (by norm_num)

theorem actual_bound (hmu : IsMobius3 mu) (d : ℕ) (hf : f.Monic) :
    ‖S.actual mu d f‖ ≤ 20 * tau f ^ 7 := by
  have hu (a : R3) (ha : a.Monic) : ‖S.mask a * mob mu a‖ ≤ 5 * tau a ^ 3 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mu_bound hmu a)).trans
      ((S.mask_bound _ ha).trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (tau_nonneg _) _)))
  simpa only [actual, show (3:ℕ)+3+1=7 by decide,show (4:ℝ)*5 = 20 by norm_num] using
    conv_bound hf (cut_bound d S.mask_bound) hu (by norm_num) (by norm_num)

theorem opposite_bound (hmu : IsMobius3 mu) (d : ℕ) : Modest (S.opposite mu d) := by
  intro a ha
  have hu := (cut_bound d S.mask_bound a ha).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_tau ha) (by decide : 3 ≤ 6)) (by norm_num))
  have hv := conv_bound ha (cut_bound d S.mask_bound) (S.remB_bound hmu) (by norm_num) (by norm_num)
  norm_num at hv
  refine (norm_add_le _ _).trans ?_
  linarith [pow_nonneg (tau_nonneg a) 6]

theorem opposite_support (hf : f.Monic) (hh : S.opposite mu d f ≠ 0) :
    f.natDegree ∈ range (d+2*j+1) := by
  by_contra hn
  have hg : d+2*j < f.natDegree := by rw [mem_range] at hn; omega
  refine hh ?_
  rw [opposite,cut,ite_eq_right (by omega : f.natDegree ≠ d),zero_add]
  refine sum_eq_zero ?_
  intro a ha
  obtain ⟨hm,_,_,hd,_⟩ := sigma_div hf ha
  by_cases he : a.natDegree = d
  · have hx := natDegree_le_of_dvd hd hf.ne_zero
    have hu : S.remB mu (f /ₘ a) = 0 := by
      by_contra ha'
      have hv := (mem_Icc.mp (S.remB_support ha').2).2
      rw [natDegree_divByMonic _ hm] at hv
      omega
    rw [hu,mul_zero]
  rw [cut,ite_eq_right he,zero_mul]

theorem liftRow_sum (mu : R3 → ℤ) (d : ℕ) (hf : f.Monic) :
    S.liftRow mu d f = ∑ z ∈ range (d+2*j+1), gamma mu z (S.opposite mu d) f := by
  have he : S.liftRow mu d f = conv (S.opposite mu d) (mob mu) f := by
    unfold liftRow liftMu opposite
    rw [conv_add_right,conv_add,conv_assoc _ _ _ hf]
  rw [he,conv_congr _ (fun D => ∑ i ∈ range (d+2*j+1), cut i (S.opposite mu d) D) _ hf
    (fun D hD => cut_sum _ _ hD (fun _ => S.opposite_support)),conv_sum]
  simp only [cut_gamma]

theorem liftRow_delta (mu : R3 → ℤ) (hd : 2*j ≤ d) (hf : f.Monic) :
    S.liftRow mu d f - gamma mu d (fun _ => 1) f =
      (∑ x ∈ Icc Y (2*j), conv (cut x S.remA) (gamma mu (d-x) (fun _ => 1)) f) +
      (∑ x ∈ Icc Y (2*j), conv (cut x (S.remB mu)) (gamma mu d S.mask) f) := by
  let I := Icc Y (2*j)
  let U := fun _ : R3 => (1:ℂ)
  have hA (a : R3) (ha : a.Monic) :
      cut d S.mask a = cut d U a + ∑ x ∈ I, conv (cut x S.remA) (cut (d-x) U) a := by
    have he : conv S.remA U a = ∑ x ∈ I, conv (cut x S.remA) U a := by
      rw [conv_congr _ (fun D => ∑ i ∈ I, cut i S.remA D) _ ha
        (fun D hD => cut_sum _ _ hD (fun _ _ h => (S.remA_support h).2)),conv_sum]
    rw [sum_congr rfl (fun x hx => (cut_conv_const S.remA ((mem_Icc.mp hx).2.trans hd) ha).symm)]
    change (if a.natDegree = d then S.mask a else 0) =
      (if a.natDegree = d then U a else 0) + ∑ x ∈ I, cut d (conv (cut x S.remA) U) a
    by_cases hx : a.natDegree = d
    · rw [S.mask_eq ha]
      simp only [cut,hx,ite_true]
      change 1 + conv S.remA U a = _
      rw [he]
    simp [hx,cut]
  have hB : conv (S.remB mu) (gamma mu d S.mask) f =
      ∑ x ∈ I, conv (cut x (S.remB mu)) (gamma mu d S.mask) f := by
    rw [conv_congr _ (fun D => ∑ i ∈ I, cut i (S.remB mu) D) _ hf
      (fun D hD => cut_sum _ _ hD (fun _ _ h => (S.remB_support h).2)),conv_sum]
  have hC : conv (cut d S.mask) (mob mu) f = gamma mu d U f +
      ∑ x ∈ I, conv (cut x S.remA) (gamma mu (d-x) U) f := by
    rw [conv_congr _ _ _ hf hA,conv_add,conv_sum,cut_gamma]
    refine congrArg (_ + ·) (sum_congr rfl ?_)
    intro x _
    rw [← conv_assoc _ _ _ hf,cut_gamma]
  unfold liftRow liftMu
  rw [conv_add_right,hC,conv_flip (cut d S.mask) _ _ hf,cut_gamma,hB]
  change (gamma mu d U f + _ + _) - gamma mu d U f = _
  ring

end Sieve
end
end Chowla05.Selberg

namespace Chowla05.Selberg
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {n d e x z Y j : ℕ} {mu : R3 → ℤ}

def guard (h f : R3) : ℂ := if IsCoprime f h then 1 else 0

theorem guard_mul (h a b : R3) : guard h (a*b) = guard h a * guard h b := by
  have hh : IsCoprime (a*b) h ↔ IsCoprime a h ∧ IsCoprime b h :=
    ⟨fun t => ⟨t.of_mul_left_left,t.of_mul_left_right⟩,fun t => t.1.mul_left t.2⟩
  by_cases ha : IsCoprime a h <;> simp [guard,hh,ha]

theorem guard_le (h f : R3) : ‖guard h f‖ ≤ 1 := by unfold guard; split <;> simp

structure RowData (n : ℕ) where
  h : R3
  lam : ZMod 3
  ψ : R3 → ℂ
  hh : h ≠ 0
  hl : lam = 1 ∨ lam = -1
  hp : Character ψ
  hs : ∀ f ∈ countMonicBox n, C lam*f+h ∈ countMonicBox n

def frame (A : Data n d e) : RowData n where
  h := A.h
  lam := A.lam
  ψ := A.ψ
  hh := A.hh
  hl := A.hl
  hp := A.hp
  hs f hf := (countMonicBox_mem _ (C A.lam*f+A.h)).mpr ((A.hMn _).mp
    (A.hs _ ((A.hMn _).mpr ((countMonicBox_mem _ _).mp hf))))

namespace RowData
variable (R : RowData n)

def g (f : R3) := C R.lam * f + R.h
def back (f : R3) := C R.lam * f - C R.lam * R.h

theorem lg : R.lam ≠ 0 := by rcases R.hl with h|h <;> rw [h] <;> decide

theorem back_g (f : R3) : R.back (R.g f) = f := by
  unfold g back
  rcases R.hl with h|h <;> rw [h] <;> simp

theorem inj : Function.Injective R.g := Function.LeftInverse.injective R.back_g

theorem image_g : (countMonicBox n).image R.g = countMonicBox n := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr R.hs) ?_
  rw [card_image_of_injective _ R.inj]

theorem back_mem (f : R3) (hf : f ∈ countMonicBox n) : R.back f ∈ countMonicBox n := by
  rw [← R.image_g] at hf
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
  rw [R.back_g]
  exact hu

def flip : RowData n where
  h := -(C R.lam * R.h)
  lam := R.lam
  ψ := fun u => R.ψ (C R.lam * u)
  hh := neg_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr R.lg) R.hh)
  hl := R.hl
  hp := ⟨by simp only [mul_zero,R.hp.1],fun u v => by simp only [mul_add,R.hp.2.1],fun _ => R.hp.2.2 _⟩
  hs f hf := by rw [← sub_eq_add_neg]; exact R.back_mem f hf

theorem flip_g (f : R3) : R.flip.g (R.g f) = f := by
  change C R.lam * R.g f + -(C R.lam * R.h) = f
  rw [← sub_eq_add_neg]; exact R.back_g f

theorem guard_g (f : R3) : guard R.flip.h (R.g f) = guard R.h f := by
  have hu := (isUnit_iff_ne_zero.mpr R.lg).map (C : ZMod 3 →+* R3)
  have he : IsCoprime (R.g f) R.flip.h ↔ IsCoprime f R.h := by
    change IsCoprime (C R.lam * f + R.h) (-(C R.lam * R.h)) ↔ _
    rw [IsCoprime.neg_right_iff,isCoprime_mul_unit_left_right hu]
    rw [← isCoprime_mul_unit_left_left hu f R.h]
    constructor
    · rintro ⟨a,b,he⟩
      exact ⟨a,a+b,Eq.trans (by ring) he⟩
    rintro ⟨a,b,he⟩
    exact ⟨a,b-a,Eq.trans (by ring) he⟩
  simp [guard,he]

def form (F G : R3 → ℂ) : ℂ :=
  ((3:ℂ)^n)⁻¹ * ∑ f ∈ countMonicBox n, R.ψ f * guard R.h f * F f * G (R.g f)

theorem form_swap (F G : R3 → ℂ) : ‖R.form F G‖ = ‖R.flip.form G F‖ := by
  have he : R.form F G = R.ψ R.flip.h * R.flip.form G F := by
    unfold form
    rw [mul_left_comm (R.ψ _), mul_sum (countMonicBox n) _ (R.ψ _)]
    conv_rhs => enter [2,1]; rw [← R.image_g]
    rw [sum_image (R.inj.injOn)]
    refine congrArg (_ * ·) (sum_congr rfl ?_)
    intro f _
    have hp : R.ψ f = R.ψ R.flip.h * R.flip.ψ (R.g f) := by
      change R.ψ f = R.ψ R.flip.h * R.ψ (C R.lam * R.g f)
      rw [← R.hp.2.1,add_comm]
      exact congrArg R.ψ (R.flip_g f).symm
    rw [R.guard_g,R.flip_g,hp]
    ring
  rw [he,norm_mul,R.hp.2.2,one_mul]

theorem form_single (hxn : x ≤ n) (z : ℕ) (mu : R3 → ℤ) (a b c : R3 → ℂ) :
    R.form (conv (cut x a) b) (gamma mu z c) =
      singleSum n x z R.lam R.h mu (fun D => guard R.h D * a D)
        (fun V => guard R.h V * b V) c R.ψ := by
  unfold form singleSum
  refine congrArg (((3:ℂ)^n)⁻¹ * ·) ?_
  simp only [cut_conv,mul_sum,sum_mul]
  rw [← split_sum n x hxn (fun D V => guard R.h V * b V *
    (guard R.h D * a D * R.ψ (D*V) * gamma mu z c (C R.lam * (D*V)+R.h)))]
  refine sum_congr rfl ?_
  intro f hf
  refine sum_congr rfl ?_
  intro D hD
  have he := (sigma_div ((countMonicBox_mem _ _).mp hf).1 (mem_filter.mp hD).1).2.2.1
  have hg : guard R.h D * guard R.h (f /ₘ D) = guard R.h f := by rw [← guard_mul,he]
  rw [he,← hg]
  unfold g
  ring

theorem form_bound (hmu : IsMobius3 mu) (hxn : x ≤ n)
    (hrow : SingleBound n x z 6 8) {a b c : R3 → ℂ}
    (ha : Modest a) (hb : Modest b) (hc : Modest c) (hn : 2 ≤ n) :
    ‖R.form (conv (cut x a) b) (gamma mu z c)‖ ≤ (((n:ℝ)+1)^8)⁻¹ := by
  rw [R.form_single hxn]
  have h32 : (32:ℝ) ≤ ((n:ℝ)+1)^6 := by
    have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
    exact le_trans (b := (2:ℝ)^6) (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) 6)
  have hu {F : R3 → ℂ} (hF : Modest F) (a : R3) (hma : a.Monic) :
      ‖F a‖ ≤ ((n:ℝ)+1)^6*tau a^6 :=
    (hF a hma).trans (mul_le_mul_of_nonneg_right h32 (pow_nonneg (tau_nonneg _) _))
  refine hrow _ _ _ _ _ _ _ R.hl R.hh R.hs hmu R.hp ?_ ?_ ?_ ?_
  · intro D _ hd
    by_contra hc'
    exact hd (by simp [guard,hc'])
  · intro D hD
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (guard_le _ _)).trans
      (hu ha _ ((countMonicBox_mem _ _).mp hD).1)
  · intro D hD
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (guard_le _ _)).trans
      (hu hb _ ((countMonicBox_mem _ _).mp hD).1)
  intro D hD
  exact hu hc _ ((countMonicBox_mem _ _).mp hD).1

end RowData
end
end Chowla05.Selberg

namespace Chowla05.Selberg
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {n d e Y j : ℕ} {h f : R3} {mu : R3 → ℤ}

def squareHit (Y : ℕ) (f : R3) : Prop :=
  ∃ P : R3, P.Monic ∧ Y ≤ P.natDegree ∧ P^2 ∣ f

theorem square_count (Y n : ℕ) :
    ((countMonicBox n).filter (squareHit Y)).card * 3^Y ≤ (n+1)*3^n := by
  let s := (countMonicBox n).filter (squareHit Y)
  rcases s.eq_empty_or_nonempty with hs|⟨f,hf⟩
  · simp [show (countMonicBox n).filter (squareHit Y) = ∅ from hs]
  obtain ⟨hm,hp⟩ := mem_filter.mp hf
  obtain ⟨ha,hd⟩ := (countMonicBox_mem _ _).mp hm
  obtain ⟨P,_,hu,hv⟩ := hp
  have hh := natDegree_le_of_dvd hv ha.ne_zero
  rw [natDegree_pow,hd] at hh
  have hc : s.card ≤ (n+1)*3^(n-Y) := by
    refine tail05_square_card n Y s ?_
    intro a ha
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    exact ⟨((countMonicBox_mem _ _).mp h₁).1,((countMonicBox_mem _ _).mp h₁).2,h₂⟩
  exact (Nat.mul_le_mul_right _ hc).trans_eq
    (by rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : Y ≤ n)])

theorem noHit_div (hf : ¬ squareHit Y f) {a : R3} (ha : a ∣ f) : ¬ squareHit Y a := by
  rintro ⟨P,hp,hd,ht⟩
  exact hf ⟨P,hp,hd,ht.trans ha⟩

namespace Sieve
variable (S : Sieve h Y j)

theorem liftMu_good (hmu : IsMobius3 mu) (hf : f.Monic) (hgood : ¬ squareHit Y f) :
    S.liftMu mu f = S.mask f * mob mu f := by
  rw [liftMu,S.mask_eq hf,add_mul,one_mul]
  refine congrArg (mob mu f + ·) ?_
  rw [conv,conv,sum_mul]
  refine sum_congr rfl ?_
  intro E hE
  obtain ⟨hm,_,he,_⟩ := sigma_div hf hE
  by_cases hn : S.remA E = 0
  · simp [remB,hn]
  have hc : IsCoprime E (f /ₘ E) := by
    refine isCoprime_of_irreducible_dvd (fun hh => hm.ne_zero hh.1) ?_
    intro Q hi hQ hQ'
    obtain ⟨P,hp,hpi,hpd⟩ := exists_monic_irreducible_factor Q hi.not_isUnit
    have hpE := hpd.trans hQ
    have hdeg := (S.support E (S.remA_support hn).1).2.2.2.2 P hpi hpE
    exact hgood ⟨P,hp,hdeg,by rw [sq]; exact
      (mul_dvd_mul hpE (hpd.trans hQ')).trans (dvd_of_eq he)⟩
  have hm' : mob mu f = mob mu E * mob mu (f /ₘ E) := by
    unfold mob
    rw [← Int.cast_mul,← mu05_mul hmu hc,he]
  rw [remB,hm',mul_one,mul_assoc]

theorem liftRow_good (hmu : IsMobius3 mu) (d : ℕ) (hf : f.Monic) (hgood : ¬ squareHit Y f) :
    S.liftRow mu d f = S.actual mu d f := by
  refine sum_congr rfl ?_
  intro D hD
  obtain ⟨_,hu,_,_,hd⟩ := sigma_div hf hD
  rw [S.liftMu_good hmu hu (noHit_div hgood hd)]

end Sieve

namespace RowData
variable (R : RowData n)

def badSet (Y : ℕ) := (countMonicBox n).filter fun f => squareHit Y f ∨ squareHit Y (R.g f)

theorem badSet_card (Y : ℕ) : (R.badSet Y).card * 3^Y ≤ 2*((n+1)*3^n) := by
  let s := (countMonicBox n).filter (squareHit Y)
  let t := (countMonicBox n).filter fun f => squareHit Y (R.g f)
  have he : t.image R.g ⊆ s := by
    refine image_subset_iff.mpr ?_
    intro a ha
    exact mem_filter.mpr ⟨R.hs _ (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have ht : t.card ≤ s.card := by
    rw [← card_image_of_injective _ R.inj]
    exact card_le_card he
  have hu : R.badSet Y ⊆ s ∪ t := by
    intro a ha
    obtain ⟨hm,hx|hx⟩ := mem_filter.mp ha
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hx⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hm,hx⟩)
  have hc := ((card_le_card hu).trans (card_union_le _ _)).trans (Nat.add_le_add_left ht _)
  rw [two_mul]
  exact (Nat.mul_le_mul_right _ hc).trans (by rw [add_mul]; exact Nat.add_le_add (square_count Y n) (square_count Y n))

theorem rare_tau (hbig : (n+1)^(2^28+10:ℕ) ≤ 3^Y) {g : R3 → R3} (hi : Function.Injective g)
    (hm : ∀ f ∈ countMonicBox n, g f ∈ countMonicBox n) :
    (∑ f ∈ R.badSet Y, tau (g f)^14) ≤ 2*(3:ℝ)^n * (((n:ℝ)+1)^4)⁻¹ := by
  let s := R.badSet Y
  let u := (n:ℝ)+1
  let t : ℕ := 2^28-1
  have hp : 1 ≤ u := by unfold u; simp
  have hs : 0 < u := lt_of_lt_of_le zero_lt_one hp
  have ht : (∑ f ∈ s, (tau (g f)^14)^2) ≤ (3:ℝ)^n * u^t := by
    simp only [← pow_mul]
    have hsub : s.image g ⊆ countMonicBox n :=
      image_subset_iff.mpr fun f hf => hm f (mem_filter.mp hf).1
    refine le_trans (b := ∑ v ∈ s.image g, tau v^28) ?_ ?_
    · rw [sum_image hi.injOn]
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg (tau_nonneg _) _)).trans
      (tau_moment 28 n)
  have hc : (s.card:ℝ)*3^Y ≤ 2*(u*3^n) := by
    unfold u s
    exact_mod_cast R.badSet_card Y
  have he : u^(t+9) ≤ (3:ℝ)^Y := by
    have he' : u^(2^28+10:ℕ) ≤ (3:ℝ)^Y := by
      unfold u
      exact_mod_cast hbig
    exact (pow_le_pow_right₀ hp (by unfold t; omega)).trans he'
  have hcc : (s.card:ℝ)*u^t*u^8 ≤ 2*3^n := by
    have hm' := (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg s.card)).trans hc
    rw [pow_add,show 9 = 8+1 from rfl,pow_succ u 8] at hm'
    apply le_of_mul_le_mul_right _ hs
    calc
      _ = (s.card:ℝ) * (u^t*(u^8*u)) := by simp only [mul_assoc]
      _ ≤ 2*(u*(3:ℝ)^n) := hm'
      _ = _ := by ac_rfl
  have hh : (∑ f ∈ s, tau (g f)^14)^2 ≤ (s.card:ℝ) * ((3:ℝ)^n*u^t) := by
    have hh' := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun f => tau (g f)^14)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  change (∑ f ∈ s, tau (g f)^14) ≤ 2*(3:ℝ)^n * (u^4)⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul,show 4*2=8 from rfl]
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ u^8)).trans ?_
  calc
    _ = ((s.card:ℝ)*u^t*u^8)*3^n := by
      have rearrange (a b c d : ℝ) : a*(b*c)*d = a*c*d*b := by ring
      exact rearrange _ _ _ _
    _ ≤ 2*(3:ℝ)^n * 3^n := mul_le_mul_of_nonneg_right hcc (by positivity)
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (by norm_num)) (by positivity)

theorem rare_error (S : Sieve h Y j) (hmu : IsMobius3 mu) (d e : ℕ)
    (hbig : (n+1)^(2^28+10:ℕ) ≤ 3^Y) :
    ‖R.form (S.liftRow mu d) (S.liftRow mu e) - R.form (S.actual mu d) (S.actual mu e)‖ ≤
      3200 * (((n:ℝ)+1)^4)⁻¹ := by
  let D := fun f => R.ψ f * guard R.h f * S.liftRow mu d f * S.liftRow mu e (R.g f) -
    R.ψ f * guard R.h f * S.actual mu d f * S.actual mu e (R.g f)
  have he : (∑ f ∈ countMonicBox n, D f) = ∑ f ∈ R.badSet Y, D f := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro f hf hn
    have h₁ : ¬ squareHit Y f := fun h => hn (mem_filter.mpr ⟨hf,Or.inl h⟩)
    have h₂ : ¬ squareHit Y (R.g f) := fun h => hn (mem_filter.mpr ⟨hf,Or.inr h⟩)
    unfold D
    rw [S.liftRow_good hmu d ((countMonicBox_mem _ _).mp hf).1 h₁,
      S.liftRow_good hmu e (show (R.g f).Monic from ((countMonicBox_mem _ _).mp (R.hs _ hf)).1) h₂,sub_self]
  have hD (f : R3) (hf : f ∈ R.badSet Y) :
      ‖D f‖ ≤ 800 * (tau f^14 + tau (R.g f)^14) := by
    have hf' := (mem_filter.mp hf).1
    have hm := ((countMonicBox_mem _ _).mp hf').1
    have hg : (R.g f).Monic := ((countMonicBox_mem _ _).mp (R.hs _ hf')).1
    have ht := tau_nonneg f
    have ht' := tau_nonneg (R.g f)
    have hu {a b : ℂ} (ha : ‖a‖ ≤ 20*tau f^7) (hb : ‖b‖ ≤ 20*tau (R.g f)^7) :
        ‖R.ψ f * guard R.h f * a * b‖ ≤ 400 * (tau f^14 + tau (R.g f)^14) := by
      rw [norm_mul,norm_mul,norm_mul,R.hp.2.2,one_mul]
      refine (mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (guard_le _ _)).trans ha)
        hb (norm_nonneg _) (by positivity)).trans ?_
      nlinarith [sq_nonneg (tau f^7 - tau (R.g f)^7),sq_nonneg (tau f^7),sq_nonneg (tau (R.g f)^7)]
    exact (norm_sub_le _ _).trans ((add_le_add
      (hu (S.liftRow_bound hmu _ hm) (S.liftRow_bound hmu _ hg))
      (hu (S.actual_bound hmu _ hm) (S.actual_bound hmu _ hg))).trans_eq (by ring))
  rw [form,form,← mul_sub,← sum_sub_distrib,he,norm_mul,norm_inv,norm_pow,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hD)) (by positivity)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  have h₁ := R.rare_tau hbig Function.injective_id (fun _ hf => hf)
  have h₂ := R.rare_tau hbig R.inj R.hs
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by norm_num : (0:ℝ) ≤ 800)) (by positivity : 0 ≤ ((3:ℝ)^n)⁻¹)).trans_eq ?_
  calc
    _ = (((3:ℝ)^n)⁻¹ * (3:ℝ)^n) * (3200 * (((n:ℝ)+1)^4)⁻¹) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (by positivity),one_mul]

end RowData
end
end Chowla05.Selberg

namespace Chowla05.Selberg
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {n d e Y j : ℕ} {h f : R3}

theorem guard_eq (A : Data n d e) (f : R3) : guard A.h f = A.J f := by
  by_cases hc : IsCoprime f A.h
  · rw [guard,ite_eq_left hc,(A.hc _).1 hc]
  rw [guard,ite_eq_right hc,(A.hc _).2 hc]

theorem divbox (d : ℕ) (hf : f.Monic) :
    (monicDivisors05 f).filter (fun D => D.natDegree = d) =
      (countMonicBox d).filter (· ∣ f) := by
  ext D
  rw [mem_filter,mem_filter,mem_monicDivisors05 hf.ne_zero,countMonicBox_mem]
  tauto

theorem gamma_plain (mu : R3 → ℤ) {s : Finset R3} (hs : Box s d) (hf : f.Monic) :
    gamma mu d (fun _ => 1) f =
      (((s.filter (fun D => f %ₘ D = 0)).sum (fun D => mu (f /ₘ D)) : ℤ) : ℂ) := by
  have he : s.filter (fun D => f %ₘ D = 0) = (countMonicBox d).filter (· ∣ f) := by
    ext D
    rw [mem_filter,mem_filter,hs,countMonicBox_mem]
    exact ⟨fun H => ⟨H.1,(modByMonic_eq_zero_iff_dvd H.1.1).mp H.2⟩,
      fun H => ⟨H.1,(modByMonic_eq_zero_iff_dvd H.1.1).mpr H.2⟩⟩
  rw [gamma,divbox d hf,he,Int.cast_sum]
  simp

theorem value_plain (A : Data n d e) :
    A.val = A.ψ (-(X^n)) * (frame A).form
      (gamma A.mu d (fun _ => 1)) (gamma A.mu e (fun _ => 1)) := by
  have hn : A.Mn = countMonicBox n := by ext f; rw [A.hMn,countMonicBox_mem]
  rw [Data.val,bilinear,hn,RowData.form,mul_left_comm (A.ψ _),mul_sum _ _ (A.ψ _)]
  refine congrArg (_ * ·) (sum_congr rfl ?_)
  intro f hf
  have hm := ((countMonicBox_mem _ _).mp hf).1
  have hg : ((frame A).g f).Monic := ((countMonicBox_mem _ _).mp ((frame A).hs f hf)).1
  rw [gamma_plain A.mu A.hMd hm,gamma_plain A.mu A.hMe hg,sub_eq_add_neg,A.hp.2.1]
  change _ = A.ψ _ * (A.ψ f * guard A.h f * _ * _)
  rw [guard_eq A]
  have he (x y z r s : ℂ) : x*y*z*r*s = y*(x*z*r*s) := by ring
  exact he _ _ _ _ _

theorem actual_expand (S : Sieve h Y j) (mu : R3 → ℤ) (d : ℕ) (hf : f.Monic) :
    S.actual mu d f = ∑ D ∈ countMonicBox d,
      if D ∣ f then S.mask D * (S.mask (f /ₘ D) * mob mu (f /ₘ D)) else 0 := by
  rw [Sieve.actual,cut_conv,divbox d hf,sum_filter]

theorem value_signed (A : Data n d e) (S : Sieve A.h Y j) :
    signed A S = A.ψ (-(X^n)) * (frame A).form (S.actual A.mu d) (S.actual A.mu e) := by
  rw [signed,RowData.form,mul_left_comm (A.ψ _),mul_sum _ _ (A.ψ _)]
  simp only [crtBox,sum_filter]
  conv_lhs => enter [2,2,D]; rw [sum_comm]
  rw [sum_comm (s := countMonicBox d) (t := countMonicBox n)]
  refine congrArg (_ * ·) (sum_congr rfl ?_)
  intro f hf
  have hm := ((countMonicBox_mem _ _).mp hf).1
  have hg : ((frame A).g f).Monic := ((countMonicBox_mem _ _).mp ((frame A).hs f hf)).1
  rw [actual_expand S A.mu d hm,actual_expand S A.mu e hg]
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s := countMonicBox d) (t := countMonicBox e)]
  refine sum_congr rfl fun M _ => sum_congr rfl fun D _ => ?_
  simp only [RowData.g,frame,guard_eq A,Sieve.mask,mob,Complex.ofReal_mul,sub_eq_add_neg,A.hp.2.1]
  by_cases hD : D ∣ f <;> by_cases hM : M ∣ C A.lam * f + A.h <;> simp [hD,hM]
  ring

theorem norm_plain (A : Data n d e) :
    ‖A.val‖ = ‖(frame A).form (gamma A.mu d (fun _ => 1)) (gamma A.mu e (fun _ => 1))‖ := by
  rw [value_plain A,norm_mul,A.hp.2.2,one_mul]

theorem norm_signed (A : Data n d e) (S : Sieve A.h Y j) :
    ‖signed A S‖ = ‖(frame A).form (S.actual A.mu d) (S.actual A.mu e)‖ := by
  rw [value_signed A S,norm_mul,A.hp.2.2,one_mul]

end
end Chowla05.Selberg

namespace Chowla05.Selberg
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {n d e z Y j : ℕ} {h : R3} {mu : R3 → ℤ}

def gamma₀ (mu : R3 → ℤ) (d : ℕ) := gamma mu d (fun _ => 1)

def Sieve.delta (S : Sieve h Y j) (mu : R3 → ℤ) (d : ℕ) (f : R3) :=
  S.liftRow mu d f - gamma₀ mu d f

theorem gamma_modest {c : ℝ} {i : ℕ} (hmu : IsMobius3 mu) (d : ℕ) {F : R3 → ℂ}
    (h₀ : 0 ≤ c) (hc : c ≤ 32) (hi : i+1 ≤ 6)
    (hF : ∀ a : R3, a.Monic → ‖F a‖ ≤ c * tau a ^ i) : Modest (gamma mu d F) := by
  rw [← cut_gamma]
  exact modest_of (show c*1 ≤ 32 by simpa using hc) (show i+0+1 ≤ 6 by omega)
    (fun _ h => conv_bound h (cut_bound d hF) (mob_bound hmu) h₀ (by norm_num))

namespace RowData
variable (R : RowData n) (S : Sieve h Y j)

theorem delta_left (G : R3 → ℂ) (mu : R3 → ℤ) (hd : 2*j ≤ d) :
    R.form (S.delta mu d) G =
      ∑ x ∈ Icc Y (2*j),
        (R.form (conv (cut x S.remA) (gamma₀ mu (d-x))) G +
        R.form (conv (cut x (S.remB mu)) (gamma mu d S.mask)) G) := by
  simp only [form,← mul_add,← mul_sum,← sum_add_distrib]
  rw [sum_comm (s := Icc Y (2*j))]
  refine congrArg (_ * ·) (sum_congr rfl ?_)
  intro f hf
  rw [Sieve.delta,gamma₀,S.liftRow_delta mu hd ((countMonicBox_mem _ _).mp hf).1]
  simp only [gamma₀,mul_add,add_mul,mul_sum,sum_mul,sum_add_distrib]

theorem lift_right (G : R3 → ℂ) (mu : R3 → ℤ) (d : ℕ) :
    R.form G (S.liftRow mu d) =
      ∑ z ∈ range (d+2*j+1), R.form G (gamma mu z (S.opposite mu d)) := by
  simp only [form,← mul_sum]
  rw [sum_comm (s := range (d+2*j+1))]
  refine congrArg (_ * ·) (sum_congr rfl ?_)
  intro f hf
  rw [S.liftRow_sum mu d (show (R.g f).Monic from ((countMonicBox_mem _ _).mp (R.hs _ hf)).1),mul_sum]

theorem charge (hmu : IsMobius3 mu) (hd : 2*j ≤ d) (hj : 2*j ≤ n) (hn : 2 ≤ n)
    {c : R3 → ℂ} (hc : Modest c)
    (hrow : ∀ x ∈ Icc Y (2*j), SingleBound n x z 6 8) :
    ‖R.form (S.delta mu d) (gamma mu z c)‖ ≤
      ((n:ℝ)+1) * (2 * (((n:ℝ)+1)^8)⁻¹) := by
  rw [R.delta_left S _ _ hd]
  refine (norm_sum_le _ _).trans ?_
  have hcard : ((Icc Y (2*j)).card:ℝ) ≤ (n:ℝ)+1 := by
    rw [Nat.card_Icc]; exact_mod_cast (show 2*j+1-Y ≤ n+1 by omega)
  refine le_trans (b := ∑ _x ∈ Icc Y (2*j), 2 * (((n:ℝ)+1)^8)⁻¹) (sum_le_sum ?_) ?_
  · intro x hx
    have hxn := (mem_Icc.mp hx).2.trans hj
    rw [two_mul]
    refine (norm_add_le _ _).trans (add_le_add
      (R.form_bound hmu hxn (hrow x hx) ?_ ?_ hc hn)
      (R.form_bound hmu hxn (hrow x hx) ?_ ?_ hc hn))
    · exact modest_of (by norm_num) (by decide) S.remA_bound
    · exact gamma_modest hmu (d-x) (by norm_num) (by norm_num) (by decide) one_bound
    · exact modest_of (by norm_num) (by decide) (S.remB_bound hmu)
    exact gamma_modest hmu d (by norm_num) (by norm_num) (by decide) S.mask_bound
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem charge_both (hmu : IsMobius3 mu) (hd : 2*j ≤ d) (he : 2*j ≤ e)
    (hde : d+e+4*j ≤ n) (hn : 2 ≤ n)
    (hrow : ∀ x ∈ Icc Y (2*j), ∀ z ≤ max d e + 2*j, SingleBound n x z 6 8) :
    ‖R.form (S.liftRow mu d) (S.liftRow mu e) - R.form (gamma₀ mu d) (gamma₀ mu e)‖ ≤
      4 * (((n:ℝ)+1)^4)⁻¹ := by
  have hj : 2*j ≤ n := by omega
  let B := ((n:ℝ)+1) * (2 * (((n:ℝ)+1)^8)⁻¹)
  have hB : 0 ≤ B := by unfold B; positivity
  have hleft : ‖R.form (S.delta mu d) (gamma₀ mu e)‖ ≤ B :=
    R.charge S hmu hd hj hn (modest_of (by norm_num) (by decide) one_bound)
      (fun x hx => hrow x hx _ (by omega))
  have hright : ‖R.form (S.liftRow mu d) (S.delta mu e)‖ ≤ ((n:ℝ)+1)*B := by
    rw [R.form_swap,R.flip.lift_right S]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _z ∈ range (d+2*j+1), B) (sum_le_sum ?_) ?_
    · intro z hz
      have hz' := mem_range.mp hz
      exact R.flip.charge S hmu he hj hn (S.opposite_bound hmu d)
        (fun x hx => hrow x hx _ (by omega))
    rw [sum_const,nsmul_eq_mul,card_range]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show d+2*j+1 ≤ n+1 by omega)) hB
  have heq : R.form (S.liftRow mu d) (S.liftRow mu e) - R.form (gamma₀ mu d) (gamma₀ mu e) =
      R.form (S.delta mu d) (gamma₀ mu e) + R.form (S.liftRow mu d) (S.delta mu e) := by
    simp only [form,← mul_sub,← mul_add,← sum_sub_distrib,← sum_add_distrib]
    refine congrArg (_ * ·) (sum_congr rfl ?_)
    intro f _
    unfold Sieve.delta
    ring
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add hleft hright).trans ?_)
  have ht : (1:ℝ) ≤ (n:ℝ)+1 := by simp
  calc
    _ ≤ ((n:ℝ)+1)*B+((n:ℝ)+1)*B := add_le_add
      (le_mul_of_one_le_left hB ht) le_rfl
    _ = 4*((n:ℝ)+1)^2 * (((n:ℝ)+1)^8)⁻¹ := by unfold B; ring
    _ ≤ 4*((n:ℝ)+1)^4 * (((n:ℝ)+1)^8)⁻¹ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ht (by decide : 2 ≤ 4)) (by norm_num)) (by positivity)
    _ = _ := by field_simp

end RowData

theorem control (A : Data n d e) (S : Sieve A.h Y j)
    (hd : 2*j ≤ d) (he : 2*j ≤ e) (hde : d+e+4*j ≤ n) (hn : 2 ≤ n)
    (hbig : (n+1)^(2^28+10:ℕ) ≤ 3^Y)
    (hrow : ∀ x ∈ Icc Y (2*j), ∀ z ≤ max d e + 2*j, SingleBound n x z 6 8) :
    ‖A.val‖ ≤ ‖signed A S‖ + 3204 * (((n:ℝ)+1)^4)⁻¹ := by
  have h₁ := (frame A).charge_both S A.hmu hd he hde hn hrow
  have h₂ := (frame A).rare_error S A.hmu d e hbig
  have ht₁ := (norm_sub_norm_le _ _).trans h₂
  rw [norm_sub_rev] at h₁
  have ht₂ := (norm_sub_norm_le _ _).trans h₁
  rw [norm_plain,norm_signed]
  unfold gamma₀ at ht₂
  linarith

theorem control_log (A : Data n d e) {k r : ℕ} (hn : 2 ≤ n)
    (hk : 2^28+10 ≤ k) (hr : 0 < r) (hd : 2*(n/r) ≤ d) (he : 2*(n/r) ≤ e)
    (hde : d+e+4*(n/r) ≤ n)
    (hrow : ∀ x ∈ Icc (cutoff k n) (2*(n/r)), ∀ z ≤ max d e + 2*(n/r), SingleBound n x z 6 8) :
    ‖A.val‖ ≤ ((4*(8*(k:ℝ))*r)^4+8192+3204*16)*(Real.log n/(n:ℝ))^4 := by
  have hk' : 7 ≤ k := by omega
  have hbig : (n+1)^(2^28+10:ℕ) ≤ 3^cutoff k n :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (cutoff_size hn hk').2.2.1
  refine (control A (build A.h (cutoff k n) (n/r)) hd he hde hn hbig hrow).trans ?_
  rw [add_mul]
  refine add_le_add (signed_bound A hn hk' hr hd he hde) ?_
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hlo : (1:ℝ)/2 ≤ Real.log n := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 2) hn')
    rw [show (1:ℝ)/2 = 1-(2:ℝ)⁻¹ by norm_num]
    exact Real.one_sub_inv_le_log_of_pos (by norm_num)
  have he' : ((n:ℝ)+1)⁻¹ ≤ 2 * (Real.log n / (n:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ hp,inv_mul_le_iff₀ (by positivity)]
    nlinarith
  rw [mul_assoc (3204:ℝ) 16,show (16:ℝ)=2^4 by norm_num,← mul_pow,← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he' _) (by norm_num)

theorem balanced (hrow : ShortRow) (σ ε : ℝ) (hσ : 0 < σ) (hσ' : σ < 1/6) (hε : 0 < ε) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ n d e : ℕ, n₀ ≤ n → ε*(n:ℝ) ≤ min (d:ℝ) e →
      max (d:ℝ) e ≤ (1/6-σ)*n → ∀ A : Data n d e,
      ‖A.val‖ ≤ C*(Real.log (n:ℝ)/(n:ℝ))^4 := by
  obtain ⟨n₀,Y,hS⟩ := hrow σ hσ (by linarith) 6 8
  let k := Y + (2^28+10)
  have hk : 2^28+10 ≤ k := Nat.le_add_left _ _
  obtain ⟨r,hr⟩ := exists_nat_gt (max (26/σ) (2/ε))
  obtain ⟨hr₁,hr₂⟩ := max_lt_iff.mp hr
  have hr' : 0 < r := by
    have h : (0:ℝ) < r := lt_trans (by positivity : (0:ℝ) < 26/σ) hr₁
    exact_mod_cast h
  refine ⟨(4*(8*(k:ℝ))*r)^4+8192+3204*16,max n₀ 2,by positivity,?_⟩
  intro n d e hn hmin hmax A
  have hn' : 2 ≤ n := by omega
  let j := n/r
  have hj : (r:ℝ)*j ≤ n := by exact_mod_cast (Nat.mul_div_le n r)
  have hju : 26*(j:ℝ) ≤ σ*n := by
    exact (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hσ).mp hr₁).le (Nat.cast_nonneg j)).trans
      (by rw [mul_comm (r:ℝ),mul_assoc]; exact mul_le_mul_of_nonneg_left hj hσ.le)
  have hjv : 2*(j:ℝ) ≤ ε*n := by
    exact (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hr₂).le (Nat.cast_nonneg j)).trans
      (by rw [mul_comm (r:ℝ),mul_assoc]; exact mul_le_mul_of_nonneg_left hj hε.le)
  obtain ⟨hd,he⟩ := le_min_iff.mp (hjv.trans hmin)
  obtain ⟨hd',he'⟩ := max_le_iff.mp hmax
  have hd'' : 2*j ≤ d := by exact_mod_cast hd
  have he'' : 2*j ≤ e := by exact_mod_cast he
  have hn₀ := mul_nonneg hσ.le (Nat.cast_nonneg (α := ℝ) n)
  have hde : d+e+4*j ≤ n := by
    have h : (d:ℝ)+e+4*j ≤ n := by linarith
    exact_mod_cast h
  refine control_log A hn' hk hr' hd'' he'' hde ?_
  intro x hx z hz
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
  refine hS n x z (by omega) ?_ ?_
  · exact (Nat.pow_le_pow_right (by omega : 0 < n+1) (by unfold k; omega : Y ≤ 2*k)).trans
      ((cutoff_size hn' (by omega : 7 ≤ k)).2.2.1.trans (Nat.pow_le_pow_right (by decide) h₁))
  have hx' : (x:ℝ) ≤ 2*j := by exact_mod_cast h₂
  have hz' : (z:ℝ) ≤ max (d:ℝ) e + 2*j := by exact_mod_cast hz
  linarith

end
end Chowla05.Selberg
