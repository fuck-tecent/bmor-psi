import Mathlib
import Conjectures.Erdos.P52.Part037
import Conjectures.Erdos.P52.Part042

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace IntegralTraces
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}
open IntegerDivisors SmallBasis
variable {ι : Type} [Fintype ι] {b : ι → F} {H Q : ℝ}

def tr (x : F) : ℤ := if h : IsIntegral ℤ x then
    (IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) h)).choose else 0

def gram (b : ι → F) : Matrix ι ι ℤ := Matrix.of fun i j => tr (b i*b j)
def column (b : ι → F) (x : F) (i : ι) : ℤ := tr (b i*x)
def combo (b : ι → F) (c : ι → ℚ) := ∑ j, c j • b j

set_option maxHeartbeats 4000000 in
lemma tr_cast (h : IsIntegral ℤ x) : (tr x:ℚ) = Algebra.trace ℚ F x := by
  rw [tr,dite_eq_left h]
  exact (IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) h)).choose_spec

set_option maxHeartbeats 4000000 in
lemma tr_size (hx : Small x H) (hd : Module.finrank ℚ F ≤ d) :
    |(tr x:ℝ)| ≤ d * Real.exp H := by
  have he : (tr x:ℂ) = ∑ e : F →ₐ[ℚ] ℂ, e x := by
    rw [← trace_eq_sum_embeddings,← tr_cast hx.1,map_intCast]
  have h : ‖(tr x:ℂ)‖ ≤ d * Real.exp H := by
    rw [he]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (g := fun _ => Real.exp H)
      (fun e _ => hx.2 e.toRingHom)).trans
    rw [sum_const,nsmul_eq_mul,card_univ,AlgHom.card]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Real.exp_pos _).le
  simpa using h

set_option maxHeartbeats 4000000 in
lemma combo_mem (b : ι → F) (c : ι → ℚ) : combo b c ∈ spanOf b :=
  (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨c,rfl⟩

set_option maxHeartbeats 4000000 in
lemma combo_lin (b : ι → F) (x : F) (c : ι → ℚ) :
    Algebra.trace ℚ F (x * combo b c) =
    ∑ j, Algebra.trace ℚ F (x*b j) * c j := by
  simp only [combo,mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

set_option maxHeartbeats 4000000 in
lemma gram_apply (h : Frame b E H) (c : ι → ℚ) (i : ι) :
    ((gram b).map (Int.cast : ℤ → ℚ) |>.mulVec c) i =
      Algebra.trace ℚ F (b i * combo b c) := by
  rw [combo_lin,Matrix.mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  exact congrArg (fun z => z*c j) (tr_cast ((h.integral i).mul (h.integral j)))

set_option maxHeartbeats 4000000 in
lemma combo_inj (h : LinearIndependent ℚ b) : Function.Injective (combo b) := by
  intro c e he
  have hx : combo b (c-e) = 0 := by
    simp only [combo,Pi.sub_apply,sub_smul,sum_sub_distrib]
    exact sub_eq_zero.mpr he
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp h _ hx))

set_option maxHeartbeats 4000000 in
lemma gram_inj (h : Frame b E H) :
    Function.Injective ((gram b).map (Int.cast : ℤ → ℚ)).mulVec := by
  intro c z he
  apply combo_inj h.independent
  apply sub_eq_zero.mp
  apply h.separate ((spanOf b).sub_mem (combo_mem _ _) (combo_mem _ _))
  intro i
  rw [mul_sub,map_sub,← gram_apply h,← gram_apply h,he,sub_self]

set_option maxHeartbeats 4000000 in
lemma gram_nonzero [DecidableEq ι] (h : Frame b E H) : (gram b).det ≠ 0 := by
  have hp := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (gram_inj h))
  have hq : (Int.castRingHom ℚ) (gram b).det ≠ 0 := by
    rw [RingHom.map_det]
    exact hp.ne_zero
  exact fun he => hq (by rw [he,map_zero])

set_option maxHeartbeats 4000000 in
lemma reconstruction [DecidableEq ι] (h : Frame b E H)
    (hx : x ∈ spanOf b) (hi : IsIntegral ℤ x) :
    let a := (gram b).cramer (column b x)
    ∑ j, (a j:F)*b j = ((gram b).det:F)*x := by
  let G := gram b
  let a := G.cramer (column b x)
  let c := fun j => (a j:ℚ)
  have he : combo b c = (G.det:ℚ) • x := by
    apply sub_eq_zero.mp
    apply h.separate ((spanOf b).sub_mem (combo_mem _ _) ((spanOf b).smul_mem _ hx))
    intro i
    rw [mul_sub,map_sub,← gram_apply h,mul_smul_comm,map_smul,smul_eq_mul,
      ← tr_cast ((h.integral i).mul hi)]
    have hx' : (∑ j, G i j * a j) = G.det * tr (b i*x) :=
      congrFun (Matrix.mulVec_cramer G (column b x)) i
    have hu := congrArg (fun z : ℤ => (z:ℚ)) hx'
    simp only [Int.cast_sum,Int.cast_mul] at hu
    exact sub_eq_zero.mpr hu
  simpa only [combo,c,Algebra.smul_def,map_intCast] using he

set_option maxHeartbeats 4000000 in
lemma unit_abs (u : ℤˣ) : |((u:ℤ):ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with h|h <;> simp [h]

set_option maxHeartbeats 4000000 in
lemma det_bound [DecidableEq ι] (hι : Fintype.card ι ≤ d)
    (hH : 0 ≤ H) (G : Matrix ι ι ℤ)
    (h : ∀ i j, |(G i j:ℝ)| ≤ d * Real.exp H) :
    |(G.det:ℝ)| ≤ Real.exp (d*(2*d+H)) := by
  let r := Fintype.card ι
  have hd : (d:ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d:ℝ)]
  have hr : (r:ℝ) ≤ d := Nat.cast_le.mpr hι
  have hf : (r.factorial:ℝ) ≤ Real.exp ((r:ℝ)*d) := by
    rw [Real.exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg r) (hr.trans hd) r)
    exact_mod_cast Nat.factorial_le_pow r
  have hg : ∀ σ : Equiv.Perm ι, |∏ i, (G (σ i) i:ℝ)| ≤
      Real.exp ((r:ℝ)*(d+H)) := by
    intro σ
    rw [Finset.abs_prod,Real.exp_nat_mul,Real.exp_add]
    apply le_trans _ (show (∏ _i : ι, Real.exp d * Real.exp H) =
      (Real.exp d * Real.exp H) ^ r from by rw [prod_const,card_univ]).le
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i _ => (h (σ i) i).trans (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le))
  rw [Matrix.det_apply',Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply le_trans (sum_le_sum (g := fun _ => Real.exp ((r:ℝ)*(d+H))) ?_)
  · rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hr
        (show (0:ℝ) ≤ 2*d+H by positivity)])
  intro σ _
  simpa only [Int.cast_mul,Int.cast_prod,Int.cast_id,abs_mul,unit_abs,one_mul] using hg σ

set_option maxHeartbeats 4000000 in
lemma cramer_bounds [DecidableEq ι] (h : Frame b E H) (hX : Small x H)
    (hH : 0 ≤ H) (hd : Module.finrank ℚ F ≤ d) :
    |((gram b).det:ℝ)| ≤ Real.exp (d*(2*d+(H+H))) ∧
    ∀ j, |((gram b).cramer (column b x) j:ℝ)| ≤ Real.exp (d*(2*d+(H+H))) := by
  have hb : ∀ i, Small (b i) H := fun i => ⟨h.integral i,h.arch i⟩
  have hg : ∀ i j, |(gram b i j:ℝ)| ≤ d * Real.exp (H+H) :=
    fun i j => tr_size ((hb i).mul (hb j)) hd
  have hi := h.independent.fintype_card_le_finrank.trans hd
  refine ⟨det_bound hi (by positivity) _ hg,?_⟩
  intro j
  rw [Matrix.cramer_apply]
  apply det_bound hi (by positivity)
  intro i k
  rw [Matrix.updateCol_apply]
  split
  · exact tr_size ((hb i).mul hX) hd
  · exact hg i k

end
end IntegralTraces
end

section
namespace IntegralContacts
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}
open IntegerDivisors
variable {K : ℕ}
def depth (r : Place F → ℕ) (n : ℕ) (θ : ℝ) (v : Place F) :=
  ⌈(n:ℝ) * θ * r v⌉₊
def den (U : Finset (Place F)) (r : Place F → ℕ) (K : ℕ) :=
  divisor U (fun v => K*r v)
def largePole (r : Place F → ℕ) (K : ℕ) (x : F) (v : Place F) :=
  K*r v < (placeOrd v x).natAbs
def reducedList (D : ℕ) (R : Place F → Finset F) (v : Place F) :=
  ((R v).image fun t => (D:F)*t).filter (fun t => valAt v t ≤ 1)
def Contact (U : Finset (Place F)) (r : Place F → ℕ) (d n : ℕ) (θ : ℝ)
    (x : F) (P : Place F → Finset F) :=
  ∃ A ⊆ U, 8*d*wt A r ≤ wt U r ∧
    ∀ v ∈ U, v ∉ A → ∃ t ∈ P v, Near (valAt v) (depth r n θ v) x t

set_option maxHeartbeats 4000000 in
lemma wt_monotone (h : U ⊆ S) (r : Place F → ℕ) : wt U r ≤ wt S r :=
  WeightedPlaces.total_sub h (WeightedPlaces.weight_nonneg (fun v _ => (logSize_pos v).le) r)

set_option maxHeartbeats 4000000 in
lemma wt_union (S U : Finset (Place F)) (r : Place F → ℕ) :
    wt (S ∪ U) r ≤ wt S r + wt U r := by
  have h : wt (S ∪ U) r + wt (S ∩ U) r = wt S r + wt U r :=
    sum_union_inter
  exact le_trans (le_add_of_nonneg_right (wt_nonneg _ _)) h.le

set_option maxHeartbeats 4000000 in
lemma lower_depth (U : Finset (Place F)) (r : Place F → ℕ) (n : ℕ) (θ : ℝ) :
    n*θ*wt U r ≤ wt U (depth r n θ) := by
  unfold wt WeightedPlaces.total WeightedPlaces.weight
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (logSize_pos v).le

set_option maxHeartbeats 4000000 in
lemma upper_depth (hθ : θ ≤ 1) (n : ℕ) (U : Finset (Place F)) (r : Place F → ℕ) :
    wt U (depth r n θ) ≤ n * wt U r := by
  rw [← wt_scale]
  apply sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_left _ (logSize_pos v).le
  apply Nat.cast_le.mpr
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hθ)
    (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
lemma pole_cost (hu : U ⊆ S) (r : Place F → ℕ) (K : ℕ) (x : F) :
    K * wt (U.filter (largePole r K x)) r ≤ cost S x := by
  rw [← wt_scale]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ((filter_subset (largePole r K x) U).trans hu)
    (fun v _ _ => mul_nonneg (logSize_pos v).le (Nat.cast_nonneg _)))
  apply sum_le_sum
  intro v hv
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (le_of_lt (show K*r v < (placeOrd v x).natAbs from (mem_filter.mp hv).2)))
    (logSize_pos v).le

set_option maxHeartbeats 4000000 in
lemma clear_poles (h : Lists E d n M C θ S U r R) (hx : x ∈ E)
    (hK : 16*d*C ≤ K*θ) (hk : 0 < K) :
    16*d*wt (U.filter (largePole r K x)) r ≤ wt U r := by
  have hh := (pole_cost h.sub r K x).trans (h.height _ hx)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : (0:ℝ) < K)
  linarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 16*d by positivity),
    mul_le_mul_of_nonneg_right hK (wt_nonneg S r),
    mul_le_mul_of_nonneg_left h.large (Nat.cast_nonneg K : (0:ℝ) ≤ K)]

set_option maxHeartbeats 4000000 in
lemma move {D : F} {g : ℤ} (he : valAt v (D*x) ≤ 1) (hy : y ≠ 0)
    (hg : 0 < g) (hh : LocalSumProduct.Rel (valAt v) g x y) :
    valAt v (D*y) ≤ 1 ∧ Near (valAt v) g (D*x) (D*y) := by
  have hu : valAt v (x/y) = 1 := by
    have h0 : valAt v (x/y-1) < valAt v 1 := lt_of_le_of_lt hh (by
      rw [map_one,← WithZero.exp_zero,WithZero.exp_lt_exp]
      omega)
    exact ((valAt v).map_eq_of_sub_lt h0).trans (map_one _)
  have hm : D*y*(x/y) = D*x := by rw [mul_assoc,mul_div_cancel₀ x hy]
  rw [← hm,map_mul,hu,mul_one] at he
  refine ⟨he,?_⟩
  unfold Near
  rw [show D*x-D*y = D*y*(x/y-1) by rw [mul_sub,hm,mul_one],map_mul]
  exact (mul_le_of_le_one_left zero_le he).trans hh

set_option maxHeartbeats 4000000 in
lemma depth_le {g : ℤ} (hp : 0 < (n:ℝ)*θ*r v)
    (hg : (n:ℝ)*θ*r v ≤ (g:ℝ)) : 0 < g ∧ (depth r n θ v : ℤ) ≤ g := by
  have hn : 0 < g := by exact_mod_cast hp.trans_le hg
  have h : depth r n θ v ≤ g.toNat := by
    apply Nat.ceil_le.mpr
    rw [← Int.cast_natCast g.toNat,Int.toNat_of_nonneg hn.le]
    exact hg
  omega

set_option maxHeartbeats 4000000 in
lemma clean_card (h : Lists E d n M C θ S U r R) (D : ℕ) (hv : v ∈ U) :
    (reducedList D R v).card ≤ M :=
  (card_filter_le ..).trans (card_image_le.trans (h.centres v hv).2)

set_option maxHeartbeats 4000000 in
lemma log_den (U : Finset (Place F)) (r : Place F → ℕ) (K : ℕ) :
    Real.log (den U r K) = K * wt U r := by
  rw [den,log_divisor,wt_scale]

set_option maxHeartbeats 4000000 in
theorem clean (h : Lists E d n M C θ S U r R) (hn : 0 < n)
    (hθ : 0 < θ) (hK : 16*d*C ≤ K*θ) (hk : 0 < K) (hx : x ∈ E) :
    Contact U r d n θ ((den U r K:F)*x) (reducedList (den U r K) R) := by
  let A := exceptions U r n θ x R
  let B := U.filter (largePole r K x)
  refine ⟨A ∪ B,union_subset (filter_subset _ _) (filter_subset _ _),?_,?_⟩
  · have h1 : 16*d*wt A r ≤ wt U r := h.errors _ hx
    have h2 : 16*d*wt B r ≤ wt U r := clear_poles h hx hK hk
    linarith only [h1,h2,mul_le_mul_of_nonneg_left (wt_union A B r)
      (show (0:ℝ) ≤ 8*d by positivity)]
  intro v hv hbad
  have ha : Close v (n*θ*r v) x (R v) := by
    by_contra hc
    exact hbad (mem_union_left _ (mem_filter.mpr ⟨hv,hc⟩))
  have hb : (placeOrd v x).natAbs ≤ K*r v := by
    by_contra! he
    exact hbad (mem_union_right _ (mem_filter.mpr ⟨hv,he⟩))
  have h0 : x ≠ 0 := fun hz => h.nz (hz ▸ hx)
  have hl : valAt v ((den U r K:F)*x) ≤ 1 :=
    times_small (divisor_bound v hv (fun v => K*r v)) h0 (by omega)
  obtain ⟨t,ht,g,hg,he⟩ := ha
  have hp := h.pos v hv
  obtain ⟨hg0,hdep⟩ := depth_le (by positivity) hg
  have ht' : t ≠ 0 := fun hz => (h.centres _ hv).1 (hz ▸ ht)
  obtain ⟨h1,h2⟩ := move hl ht' hg0 he
  exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ ht,h1⟩,weaken h2 hdep⟩

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma wt_biUnion (A : ι → Finset (Place F)) (r : Place F → ℕ) (t : Finset ι) :
    wt (t.biUnion A) r ≤ ∑ j ∈ t, wt (A j) r := by
  induction t using Finset.induction_on with
  | empty => simp [wt,WeightedPlaces.total]
  | @insert j t hj ih =>
    rw [show (insert j t).biUnion A = A j ∪ t.biUnion A by ext v; simp,sum_insert hj]
    exact (wt_union ..).trans (add_le_add le_rfl ih)

set_option maxHeartbeats 4000000 in
lemma add_close {k : ℤ} {a b x y : F} (ha : Near (valAt v) k a x)
    (hb : Near (valAt v) k b y) : Near (valAt v) k (a+b) (x+y) := by
  unfold Near
  rw [show a+b-(x+y) = a-x+(b-y) by ring]
  exact (valAt v).map_add_le ha hb

set_option maxHeartbeats 4000000 in
lemma mult_close {k : ℤ} {a : F} (ha : valAt v a ≤ 1)
    (h : Near (valAt v) k x y) : Near (valAt v) k (a*x) (a*y) := by
  unfold Near
  rw [← mul_sub,map_mul]
  exact (mul_le_of_le_one_left zero_le ha).trans h

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma sum_close {k : ℤ} {a b : ι → F}
    (h : ∀ j, Near (valAt v) k (a j) (b j)) (t : Finset ι) :
    Near (valAt v) k (∑ j ∈ t, a j) (∑ j ∈ t, b j) := by
  induction t using Finset.induction_on with
  | empty => simp [Near]
  | @insert j t hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact add_close (h j) ih

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma sum_local {a : ι → F} (h : ∀ j, valAt v (a j) ≤ 1) (t : Finset ι) :
    valAt v (∑ j ∈ t, a j) ≤ 1 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [sum_insert hj]
    exact (valAt v).map_add_le (h j) ih

def combos (b : ι → F) (P : Place F → Finset F) (v : Place F) :=
  (Fintype.piFinset (fun _ : ι => P v)).image (fun z => ∑ j, b j * z j)

set_option maxHeartbeats 4000000 in
lemma combo_size {P : Place F → Finset F} (b : ι → F) (hp : (P v).card ≤ M) :
    (combos b P v).card ≤ M ^ Fintype.card ι := by
  apply card_image_le.trans
  rw [Fintype.card_piFinset,prod_const,card_univ]
  exact Nat.pow_le_pow_left hp _

set_option maxHeartbeats 4000000 in
lemma combo_local (b : ι → F) (h : ∀ j, IsIntegral ℤ (b j))
    (D : ℕ) (R : Place F → Finset F) {t : F} (ht : t ∈ combos b (reducedList D R) v) :
    valAt v t ≤ 1 := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
  apply sum_local
  intro j
  rw [map_mul]
  have hb : valAt v (b j) ≤ 1 :=
    v.valuation_le_one (K := F) (⟨b j,h j⟩ : 𝓞 F)
  exact (mul_le_of_le_one_left zero_le hb).trans
    (mem_filter.mp (Fintype.mem_piFinset.mp hf j)).2

set_option maxHeartbeats 4000000 in
lemma combine {z b : ι → F} {P : Place F → Finset F}
    (hz : ∀ j, Contact U r d n θ (z j) P)
    (hb : ∀ j, IsIntegral ℤ (b j)) (hd : 0 < d) (hi : Fintype.card ι ≤ d) :
    Contact U r 1 n θ (∑ j, b j * z j) (combos b P) := by
  choose A hA using hz
  refine ⟨univ.biUnion A,biUnion_subset.mpr (fun j _ => (hA j).1),?_,?_⟩
  · rw [Nat.cast_one,mul_one]
    have hx : 8*d*wt (univ.biUnion A) r ≤ (Fintype.card ι:ℝ) * wt U r := by
      apply le_trans (mul_le_mul_of_nonneg_left (wt_biUnion A r univ) (by positivity))
      rw [mul_sum,← card_univ,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun j _ => (hA j).2.1
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0:ℝ) < d)
    linarith only [hx,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (wt_nonneg U r)]
  · intro v hv hn
    have hh := fun j => (hA j).2.2 v hv (fun hj => hn
      (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩))
    choose g hg using hh
    refine ⟨∑ j, b j*g j,mem_image.mpr ⟨g,Fintype.mem_piFinset.mpr
      (fun j => (hg j).1),rfl⟩,sum_close (fun j => ?_) _⟩
    exact mult_close (v.valuation_le_one (K := F) (⟨b j,hb j⟩ : 𝓞 F)) (hg j).2

end
end IntegralContacts
end

section
namespace ModularProjection
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}
open IntegerDivisors

abbrev Clock (m : ℕ) := AddCircle (m:ℚ)
def tick (m : ℕ) (z : ℤ) : Clock m := ↑(z:ℚ)
variable {m : ℕ} {a b : ℤ} {G : Type} [AddCommGroup G]

set_option maxHeartbeats 4000000 in
lemma tick_add (m : ℕ) (a b : ℤ) : tick m (a+b) = tick m a + tick m b := by
  simp [tick]
set_option maxHeartbeats 4000000 in
lemma tick_sub (m : ℕ) (a b : ℤ) : tick m (a-b) = tick m a - tick m b := by
  simp [tick]
set_option maxHeartbeats 4000000 in
lemma tick_zsmul (m : ℕ) (a b : ℤ) : tick m (a*b) = a • tick m b := by
  unfold tick
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_mul]

set_option maxHeartbeats 4000000 in
lemma tick_zero : tick m a = 0 ↔ (m:ℤ) ∣ a := by
  rw [tick,AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    rw [mul_comm]
    exact_mod_cast h.symm
  rintro ⟨k,rfl⟩
  exact ⟨k,by push_cast;ring⟩

set_option maxHeartbeats 4000000 in
lemma tick_eq (g : G) (h : m = addOrderOf g) (he : a • g = b • g) :
    tick m a = tick m b := by
  rw [← sub_eq_zero,← tick_sub,tick_zero,h,addOrderOf_dvd_iff_zsmul_eq_zero,sub_smul,he,sub_self]

set_option maxHeartbeats 4000000 in
lemma extension (hm : 0 < m) (g : G) (h : m = addOrderOf g) :
    ∃ φ : G →+ Clock m, ∀ z : ℤ, φ (z • g) = tick m z := by
  let S := AddSubgroup.zmultiples g
  have rep : ∀ x : S, ∃ n : ℤ, n • g = (x:G) := fun x =>
    AddSubgroup.mem_zmultiples_iff.mp x.property
  choose N hN using rep
  let f : S →+ Clock m :=
    { toFun := fun x => tick m (N x)
      map_zero' := by
        apply tick_zero.mpr
        rw [h,addOrderOf_dvd_iff_zsmul_eq_zero,hN]
        rfl
      map_add' := by
        intro x y
        rw [← tick_add]
        apply tick_eq g h
        rw [add_smul,hN,hN,hN]
        rfl }
  let _ : Fact (0 < (m:ℚ)) := ⟨by positivity⟩
  have inj := (Module.Baer.of_divisible (AddCircle (m:ℚ))).injective
  obtain ⟨ψ,hψ⟩ := inj.out S.subtype.toIntLinearMap
    (show Function.Injective S.subtype from Subtype.val_injective) f.toIntLinearMap
  refine ⟨ψ.toAddMonoidHom,?_⟩
  intro z
  let x : S := ⟨z • g,AddSubgroup.mem_zmultiples_iff.mpr ⟨z,rfl⟩⟩
  exact (hψ x).trans (tick_eq g h (hN x))

set_option maxHeartbeats 4000000 in
lemma torsion {t : Clock m} (hm : 0 < m) (h : m • t = 0) :
    ∃ z : ℤ, 0 ≤ z ∧ z < m ∧ t = tick m z := by
  obtain ⟨q,rfl⟩ := QuotientAddGroup.mk_surjective t
  change m • (↑q : AddCircle (m:ℚ)) = 0 at h
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n,he⟩ := h
  rw [zsmul_eq_mul,nsmul_eq_mul,mul_comm] at he
  have hn : (n:ℚ) = q := mul_left_cancel₀ (by positivity : (m:ℚ) ≠ 0) he
  subst q
  have hp : (0:ℤ) < m := by positivity
  refine ⟨n % m,Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp,?_⟩
  change tick m n = tick m (n % m)
  rw [← sub_eq_zero,← tick_sub,tick_zero,Int.emod_def]
  exact ⟨n/m,by ring⟩

abbrev Fam (F : Type) [Field F] [NumberField F] := Place F → F

def Allowed (S : Finset (Place F)) (f : Fam F) :=
  ∀ v ∈ S, valAt v (f v) ≤ 1

def kernel (S : Finset (Place F)) (r : Place F → ℕ) : AddSubgroup (Fam F) :=
  { add_mem' := by
      intro f g hf hg v hv
      exact (valAt v).map_add_le (hf v hv) (hg v hv)
    carrier := {f | ∀ v ∈ S, valAt v (f v) ≤ WithZero.exp (-(r v:ℤ))}
    zero_mem' := by
      intro v _
      rw [Pi.zero_apply,map_zero]
      exact zero_le
    neg_mem' := by
      intro f hf v hv
      rw [Pi.neg_apply,Valuation.map_neg]
      exact hf v hv }

def reduce (S : Finset (Place F)) (r : Place F → ℕ) : Fam F →+ (Fam F ⧸ kernel S r) :=
  QuotientAddGroup.mk' (kernel S r)

def modulus (S : Finset (Place F)) (r : Place F → ℕ) : ℕ :=
  addOrderOf (reduce S r 1)

set_option maxHeartbeats 4000000 in
lemma reduces {f : Fam F} : reduce S r f = 0 ↔
    ∀ v ∈ S, valAt v (f v) ≤ WithZero.exp (-(r v:ℤ)) :=
  QuotientAddGroup.eq_zero_iff _

set_option maxHeartbeats 4000000 in
lemma modulus_dvd : modulus S r ∣ m ↔
    ∀ v ∈ S, valAt v (m:F) ≤ WithZero.exp (-(r v:ℤ)) := by
  rw [modulus,addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul,reduces]
  simp only [Pi.smul_apply,Pi.one_apply,nsmul_eq_mul,mul_one]

set_option maxHeartbeats 4000000 in
lemma modulus_small (S : Finset (Place F)) (r : Place F → ℕ) :
    modulus S r ∣ divisor S r := modulus_dvd.mpr fun v hv => divisor_bound v hv r

set_option maxHeartbeats 4000000 in
lemma modulus_pos (S : Finset (Place F)) (r : Place F → ℕ) :
    0 < modulus S r := Nat.pos_of_dvd_of_pos (modulus_small S r) (divisor_pos S r)

set_option maxHeartbeats 4000000 in
lemma log_modulus (S : Finset (Place F)) (r : Place F → ℕ) :
    Real.log (modulus S r) ≤ wt S r := by
  rw [← log_divisor]
  exact Real.log_le_log (Nat.cast_pos.mpr (modulus_pos _ _))
    (Nat.cast_le.mpr (Nat.le_of_dvd (divisor_pos _ _) (modulus_small _ _)))

set_option maxHeartbeats 4000000 in
lemma modulus_kills {f : Fam F} (h : Allowed S f) :
    modulus S r • reduce S r f = 0 := by
  rw [← map_nsmul,reduces]
  intro v hv
  rw [Pi.smul_apply,nsmul_eq_mul,map_mul]
  apply le_trans (mul_le_of_le_one_right zero_le (h v hv))
  exact modulus_dvd.mp (dvd_refl _) v hv

structure Projection (S : Finset (Place F)) (r : Place F → ℕ)
    (φ : Fam F →+ Clock (modulus S r)) : Prop where
  scalar : ∀ z : ℤ, φ (z • (1 : Fam F)) = tick (modulus S r) z
  kernel_le : ∀ f, f ∈ kernel S r → φ f = 0
  repr : ∀ f, Allowed S f → ∃ z : ℤ,
    0 ≤ z ∧ z < modulus S r ∧ φ f = tick (modulus S r) z

set_option maxHeartbeats 4000000 in
lemma project (S : Finset (Place F)) (r : Place F → ℕ) :
    ∃ φ, Projection S r φ := by
  obtain ⟨ψ,hψ⟩ := extension (modulus_pos S r) (reduce S r 1) rfl
  refine ⟨ψ.comp (reduce S r),?_,?_,?_⟩
  · intro z
    rw [AddMonoidHom.comp_apply,map_zsmul,hψ]
  · intro f hf
    rw [AddMonoidHom.comp_apply,reduces.mpr hf,map_zero]
  intro f hf
  apply torsion (modulus_pos S r)
  rw [AddMonoidHom.comp_apply,← map_nsmul,modulus_kills hf,map_zero]

variable {φ : Fam F →+ Clock (modulus S r)}

set_option maxHeartbeats 4000000 in
lemma Projection.equal (h : Projection S r φ) {f g : Fam F}
    (he : ∀ v ∈ S, Near (valAt v) (r v) (f v) (g v)) : φ f = φ g := by
  rw [← sub_eq_zero,← map_sub]
  exact h.kernel_le (f-g) he

set_option maxHeartbeats 4000000 in
lemma Projection.residues (h : Projection S r φ) :
    ∃ t : Fam F → ℤ, (∀ f, 0 ≤ t f ∧ t f < modulus S r) ∧
      ∀ f, Allowed S f → φ f = tick (modulus S r) (t f) := by
  have ex : ∀ f, ∃ z : ℤ, (0 ≤ z ∧ z < modulus S r) ∧
      (Allowed S f → φ f = tick (modulus S r) z) := by
    intro f
    by_cases hf : Allowed S f
    · obtain ⟨z,h1,h2,he⟩ := h.repr _ hf
      exact ⟨z,⟨h1,h2⟩,fun _ => he⟩
    · exact ⟨0,⟨le_rfl,by exact_mod_cast modulus_pos S r⟩,fun a => (hf a).elim⟩
  choose t ht using ex
  exact ⟨t,fun f => (ht f).1,fun f => (ht f).2⟩

set_option maxHeartbeats 4000000 in
lemma tick_sum {ι : Type} (m : ℕ) (I : Finset ι) (f : ι → ℤ) :
    tick m (∑ i ∈ I, f i) = ∑ i ∈ I, tick m (f i) := by
  let h : ℤ →+ Clock m :=
    { toFun := tick m
      map_zero' := tick_zero.mpr (dvd_zero _)
      map_add' := tick_add m }
  exact map_sum h f I

 
set_option maxHeartbeats 4000000 in
theorem slopes {ι : Type} [Fintype ι] (S : Finset (Place F)) (r : Place F → ℕ)
    (u : ι → Fam F) (hu : ∀ j, Allowed S (u j)) :
    ∃ (w : ι → ℤ) (t : Fam F → ℤ),
      (∀ j, 0 ≤ w j ∧ w j < modulus S r) ∧
      (∀ f, 0 ≤ t f ∧ t f < modulus S r) ∧
      ∀ (f : Fam F), Allowed S f → ∀ (a b : ℤ) (c : ι → ℤ),
        (∀ v ∈ S, Near (valAt v) (r v) (a + ∑ j, (c j:F)*u j v) ((b:F)*f v)) →
        (modulus S r:ℤ) ∣ a + ∑ j, c j * w j - b * t f := by
  obtain ⟨φ,hφ⟩ := project S r
  obtain ⟨t,ht,he⟩ := hφ.residues
  refine ⟨fun j => t (u j),t,fun j => ht _,ht,?_⟩
  intro f hf a b c h
  have eq : φ (a • (1 : Fam F) + ∑ j, c j • u j) = φ (b • f) := by
    apply hφ.equal
    intro v hv
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,Finset.sum_apply]
    simp only [zsmul_eq_mul,mul_one]
    exact h v hv
  rw [map_add,hφ.scalar,map_sum,map_zsmul,he f hf] at eq
  rw [← tick_zero,tick_sub,sub_eq_zero,tick_add,tick_sum,tick_zsmul,← eq]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [tick_zsmul,map_zsmul,he _ (hu j)]

set_option maxHeartbeats 4000000 in
lemma overall {ι : Type} (T : ι → Finset (Place F)) (hc : ∀ v ∈ S, ∃ i, v ∈ T i)
    (r : Place F → ℕ) (hd : Module.finrank ℚ F ≤ d)
    (hm : 0 < m) (h : ∀ i, modulus (T i) r ∣ m) : wt S r ≤ d*Real.log m := by
  apply common_bound hm hd
  intro v hv
  obtain ⟨i,hi⟩ := hc v hv
  exact modulus_dvd.mp (h i) v hi

end
end ModularProjection
end

section
namespace PatternModuli
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}
open IntegerDivisors IntegralContacts ModularProjection

variable {I J : Type} [Fintype I] [Fintype J] {P : Place F → Finset F}

def covered (A : I → Finset (Place F)) (v : Place F) :=
  univ.filter fun i => v ∉ A i

def many (U : Finset (Place F)) (A : I → Finset (Place F)) :=
  U.filter fun v => Fintype.card I ≤ 2*(covered A v).card

set_option maxHeartbeats 4000000 in
lemma weighted_miss {A : Finset (Place F)} (ha : A ⊆ U) (r : Place F → ℕ) :
    ∑ v ∈ U, (if v ∈ A then WeightedPlaces.weight logSize r v else 0) = wt A r := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha]
  rfl

set_option maxHeartbeats 4000000 in
lemma many_weight [Nonempty I] {A : I → Finset (Place F)}
    (hA : ∀ i, A i ⊆ U ∧ 8*wt (A i) r ≤ wt U r) :
    wt U r ≤ 2*wt (many U A) r := by
  let w := WeightedPlaces.weight logSize r
  let k := Fintype.card I
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr Fintype.card_pos
  let Q := fun (i : I) v => if v ∈ A i then w v else 0
  have h0 : ∀ v, 0 ≤ w v := fun v => mul_nonneg (logSize_pos v).le (Nat.cast_nonneg _)
  have hx : 8 * (∑ v ∈ U, ∑ i, Q i v) ≤ k * wt U r := by
    rw [sum_comm,mul_sum]
    change _ ≤ (Fintype.card I:ℝ)*wt U r
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    unfold Q w
    rw [weighted_miss (hA i).1]
    exact (hA i).2
  let T := many U A
  have hy : k * wt U r ≤ k * wt T r + 2*(∑ v ∈ U, ∑ i, Q i v) := by
    change k * (∑ v ∈ U, w v) ≤ k * (∑ v ∈ T, w v) + _
    unfold T many
    rw [sum_filter,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro v _
    split
    · apply le_add_of_nonneg_right
      apply mul_nonneg (by norm_num)
      apply sum_nonneg
      intro i _
      exact ite_nonneg (h0 _) le_rfl
    next he =>
      let C := univ.filter (fun i => v ∈ A i)
      have hcount : C.card + (covered A v).card = k :=
        card_filter_add_card_filter_not (s := univ) (fun i => v ∈ A i) |>.trans card_univ
      have h' : (k:ℝ) ≤ 2*C.card := by
        exact_mod_cast (show k ≤ 2*C.card by unfold k at *; omega)
      have heq : ∑ i, Q i v = (C.card:ℝ)*w v := by
        unfold Q C
        rw [← sum_filter,sum_const,nsmul_eq_mul]
      rw [heq,mul_zero,zero_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right h' (h0 v)
  have hq := wt_nonneg U r
  change _ ≤ 2*wt T r
  apply le_of_mul_le_mul_left _ hk
  linarith only [hx,hy,mul_nonneg hk.le hq]

omit [NumberField F] in
set_option maxHeartbeats 4000000 in
lemma number_list (p : Finset F) (hp : p.card ≤ M) :
    ∃ t : Fin M → F, (∀ i, t i ∈ p ∨ t i = 0) ∧ ∀ z ∈ p, ∃ i, t i = z := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥p ≤ Fintype.card (Fin M) by simpa using hp)
  let t := Function.extend e (fun i => (i:F)) (fun _ => 0)
  have he : ∀ i, t (e i) = i.val := e.injective.extend_apply _ _
  refine ⟨t,?_,fun z hz => ⟨e ⟨z,hz⟩,he _⟩⟩
  intro i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hi
    exact Or.inl ((he j).symm ▸ j.property)
  exact Or.inr (Function.extend_apply' _ _ _ hi)

set_option maxHeartbeats 4000000 in
lemma whole_list (P : Place F → Finset F)
    (hs : ∀ v ∈ U, (P v).card ≤ M)
    (ht : ∀ v ∈ U, ∀ z ∈ P v, valAt v z ≤ 1) :
    ∃ t : Fin M → Fam F,
      (∀ j, Allowed U (t j)) ∧ ∀ v ∈ U, ∀ z ∈ P v, ∃ j, t j v = z := by
  have h : ∀ v, ∃ f : Fin M → F, v ∈ U →
      (∀ j, valAt v (f j) ≤ 1) ∧ ∀ z ∈ P v, ∃ j, f j = z := by
    intro v
    by_cases hv : v ∈ U
    · obtain ⟨f,hf,he⟩ := number_list _ (hs v hv)
      refine ⟨f,fun _ => ⟨?_,he⟩⟩
      intro i
      rcases hf i with hi|hi
      · exact ht v hv _ hi
      · rw [hi,map_zero]
        exact zero_le
    · exact ⟨fun _ => 0,fun hv' => (hv hv').elim⟩
  choose f hf using h
  exact ⟨fun j v => f v j,fun j v hv => (hf v hv).1 j,fun v hv => (hf v hv).2⟩

abbrev Pattern (I : Type) [Fintype I] (M : ℕ) :=
  {ν : I → Option (Fin M) // Fintype.card I ≤ 2*(univ.filter (fun i => ν i ≠ none)).card}

set_option maxHeartbeats 4000000 in
lemma allocation {A : I → Finset (Place F)} {Y : I → F} {t : Fin M → Fam F}
    {k : Place F → ℕ}
    (h : ∀ v ∈ U, ∀ i, v ∉ A i → ∃ j, Near (valAt v) (k v) (Y i) (t j v)) :
    ∃ T : Pattern I M → Finset (Place F), (∀ ν, T ν ⊆ U) ∧
      (∀ v ∈ many U A, ∃ ν, v ∈ T ν) ∧
      ∀ ν, ∀ i j, ν.val i = some j → ∀ v ∈ T ν, Near (valAt v) (k v) (Y i) (t j v) := by
  let T : Pattern I M → Finset (Place F) := fun ν => U.filter fun v =>
    ∀ i j, ν.val i = some j → Near (valAt v) (k v) (Y i) (t j v)
  refine ⟨T,fun _ => filter_subset _ _,?_,fun _ i j he _ hv => (mem_filter.mp hv).2 i j he⟩
  intro v hv
  obtain ⟨hv,hc⟩ := mem_filter.mp hv
  have ha : ∀ i, ∃ o : Option (Fin M), (v ∉ A i → o ≠ none) ∧
      ∀ j, o = some j → Near (valAt v) (k v) (Y i) (t j v) := by
    intro i
    by_cases hi : v ∈ A i
    · exact ⟨none,fun hn => (hn hi).elim,by simp⟩
    obtain ⟨j,hj⟩ := h v hv i hi
    exact ⟨some j,by simp,fun l he => by rw [← Option.some.inj he];exact hj⟩
  choose ν hν using ha
  have hsub : covered A v ⊆ univ.filter (fun i => ν i ≠ none) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(hν i).1 (mem_filter.mp hi).2⟩
  exact ⟨⟨ν,hc.trans (Nat.mul_le_mul_left _ (card_le_card hsub))⟩,
    mem_filter.mpr ⟨hv,fun i => (hν i).2⟩⟩

structure Scheme (I J : Type) [Fintype I] [Fintype J] (M : ℕ)
    (a b : I → ℤ) (c : I → J → ℤ) (g : Pattern I M → ℕ)
    (w : Pattern I M → J → ℤ) (t : Pattern I M → Fin M → ℤ) : Prop where
  pos : ∀ ν, 0 < g ν
  left : ∀ ν j, 0 ≤ w ν j ∧ w ν j < g ν
  right : ∀ ν j, 0 ≤ t ν j ∧ t ν j < g ν
  congruence : ∀ ν i j, ν.val i = some j →
    (g ν:ℤ) ∣ a i + ∑ k, c i k * w ν k - b i * t ν j

set_option maxHeartbeats 4000000 in
lemma one_pattern {a b : I → ℤ} {c : I → J → ℤ} {u : J → F}
    {Y : I → F} {t : Fin M → Fam F}
    (hY : ∀ i, a i + ∑ j, (c i j:F) * u j = (b i:F) * Y i)
    (hu : ∀ j, IsIntegral ℤ (u j)) (ht : ∀ j, Allowed S (t j))
    (ν : Pattern I M)
    (he : ∀ i j, ν.val i = some j → ∀ v ∈ S, Near (valAt v) (r v) (Y i) (t j v)) :
    ∃ (w : J → ℤ) (t' : Fin M → ℤ), (∀ j, 0 ≤ w j ∧ w j < modulus S r) ∧
      (∀ j, 0 ≤ t' j ∧ t' j < modulus S r) ∧
      ∀ i j, ν.val i = some j →
        (modulus S r:ℤ) ∣ a i + ∑ k, c i k * w k - b i * t' j := by
  let z := fun j (_ : Place F) => u j
  obtain ⟨w,G,hw,hg,h⟩ := slopes S r z (fun j v _ =>
    v.valuation_le_one (K := F) (⟨u j,hu j⟩ : 𝓞 F))
  refine ⟨w,fun i => G (t i),hw,fun _ => hg _,?_⟩
  intro i j hij
  apply h _ (ht j)
  intro v hv
  unfold z
  rw [hY i]
  exact mult_close (int_le_one _ _) (he i j hij v hv)

 
set_option maxHeartbeats 4000000 in
theorem make_scheme [Nonempty I] {a b : I → ℤ} {c : I → J → ℤ} {u : J → F}
    {Y : I → F} (hY : ∀ i, a i + ∑ j, (c i j:F)*u j = (b i:F) * Y i)
    (hu : ∀ j, IsIntegral ℤ (u j)) (hd : Module.finrank ℚ F ≤ d)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hW : θ*W ≤ wt U r) (hW' : wt U r ≤ W)
    (hs : ∀ v ∈ U, (P v).card ≤ M)
    (ht : ∀ v ∈ U, ∀ z ∈ P v, valAt v z ≤ 1)
    (h : ∀ i, Contact U r 1 n θ (Y i) P) :
    ∃ g w t, Scheme I J M a b c g w t ∧
      (∀ ν, Real.log (g ν) ≤ n * W) ∧
      n * θ^2 * W ≤ 2*d * Real.log (univ.lcm g : ℕ) := by
  obtain ⟨t,ht0,ht1⟩ := whole_list _ hs ht
  choose A hA using h
  have hA' : ∀ i, A i ⊆ U ∧ 8 * wt (A i) r ≤ wt U r :=
    fun i => ⟨(hA i).1,by simpa using (hA i).2.1⟩
  let k := depth r n θ
  have hC : ∀ v ∈ U, ∀ i, v ∉ A i → ∃ j, Near (valAt v) (k v) (Y i) (t j v) := by
    intro v hv i hi
    obtain ⟨z,hz,he⟩ := (hA i).2.2 v hv hi
    obtain ⟨j,he'⟩ := ht1 v hv z hz
    exact ⟨j,by rw [he'];exact he⟩
  obtain ⟨T,hT,hcov,hpattern⟩ := allocation hC
  let g := fun ν => modulus (T ν) k
  choose w t' hh using fun ν => one_pattern hY hu
    (fun j v hv => ht0 j v (hT ν hv)) ν (hpattern ν)
  have hg : ∀ ν, 0 < g ν := fun ν => modulus_pos _ _
  refine ⟨g,w,t',⟨hg,fun ν => (hh ν).1,fun ν => (hh ν).2.1,fun ν => (hh ν).2.2⟩,?_,?_⟩
  · intro ν
    exact (log_modulus _ _).trans ((upper_depth hθ' n (T ν) r).trans
      (mul_le_mul_of_nonneg_left ((wt_monotone (hT ν) r).trans hW') (Nat.cast_nonneg _)))
  · have hm : 0 < univ.lcm g := Nat.pos_of_ne_zero
      (lcm_ne_zero_iff.mpr (fun ν _ => (hg ν).ne'))
    have hn := overall T hcov k hd hm (fun ν => dvd_lcm (mem_univ ν))
    have he := (lower_depth (many U A) r n θ).trans hn
    have hw := hW.trans (many_weight hA')
    linarith only [he,mul_le_mul_of_nonneg_left hw
      (show (0:ℝ) ≤ n*θ by positivity)]

end
end PatternModuli
end

section
namespace IntegerRows
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}
open SmallBasis IntegralTraces IntegerDivisors IntegralContacts PatternModuli
variable {ι : Type} [Fintype ι] {b : ι → F} {H : ℝ} {K : ℕ}

def limit (d : ℕ) (C : ℝ) (K : ℕ) := 4*d*(C+1)+K+1

def factor (d : ℕ) (C : ℝ) (K : ℕ) :=
  d*(2*d+2*limit d C K) + d*C

def value (b : ι → F) (D : ℕ) (z : ι → F) := ∑ j, b j * ((D:F)*z j)

set_option maxHeartbeats 4000000 in
lemma multi_denom {z : ι → F} (h : Lists E d n M C θ S U r R)
    (hC : 0 ≤ C) (hi : Fintype.card ι ≤ d) (hz : ∀ i, z i ∈ E) :
    ∃ m : ℕ, 0 < m ∧ Real.log m ≤ d*C*wt S r ∧
      ∀ i, IsIntegral ℤ ((m:F)*z i) := by
  choose D hD using fun i => denominator h (hz i)
  refine ⟨∏ j, D j,prod_pos fun i _ => (hD i).1,?_,?_⟩
  · rw [Nat.cast_prod,Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hD i).1.ne')]
    apply (sum_le_sum (fun i _ => (hD i).2.1)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi)
      (mul_nonneg hC (wt_nonneg _ _))
  intro i
  obtain ⟨m,he⟩ := dvd_prod_of_mem D (mem_univ i)
  rw [he,Nat.cast_mul,mul_comm (D i:F),mul_assoc]
  exact (isIntegral_natCast _).mul (hD i).2.2

set_option maxHeartbeats 4000000 in
lemma value_mem {z : ι → F} (hb : Frame b E H)
    (hz : ∀ i, z i ∈ E) (D : ℕ) : value b D z ∈ spanOf b := by
  apply (spanOf b).sum_mem
  intro j _
  apply hb.closed j
  simpa [nsmul_eq_mul] using (spanOf b).toAddSubmonoid.nsmul_mem (hb.covers _ (hz j)) D

set_option maxHeartbeats 4000000 in
lemma value_int {z : ι → F} (hb : Frame b E H)
    {m : ℕ} (hi : ∀ i, IsIntegral ℤ ((m:F)*z i)) (D : ℕ) :
    IsIntegral ℤ ((m:F)*value b D z) := by
  unfold value
  rw [mul_sum]
  apply IsIntegral.sum
  intro i _
  rw [show (m:F)*(b i*(D*z i)) = b i*(D*((m:F)*z i)) by ring]
  exact (hb.integral i).mul ((isIntegral_natCast _).mul (hi i))

set_option maxHeartbeats 4000000 in
lemma value_bound {z : ι → F} (hb : Frame b E (d*(C*W+1)))
    (hi : Fintype.card ι ≤ d) (hz : ∀ j, ∀ σ : F →+* ℂ, ‖σ (z j)‖ ≤ 2)
    (hw : 1 ≤ W) (hC : 0 ≤ C)
    {m D : ℕ} (hm : 0 < m) (hm' : Real.log m ≤ d*C*W)
    (hD : 0 < D) (hD' : Real.log D ≤ K*W) (σ : F →+* ℂ) :
    ‖σ ((m:F)*value b D z)‖ ≤ Real.exp (limit d C K * W) := by
  let T := d*C*W + (d*(C*W+1)+(K*W+1))
  unfold value
  rw [mul_sum,map_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_sum (g := fun _ => Real.exp T) ?_)
  · rw [sum_const,card_univ,nsmul_eq_mul]
    have hd : (Fintype.card ι:ℝ) ≤ Real.exp d := (Nat.cast_le.mpr hi).trans
      (by linarith [Real.add_one_le_exp (d:ℝ)])
    apply le_trans (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold T limit
    have hw' : 0 ≤ W := by linarith
    linarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg d : (0:ℝ) ≤ d),
      show (0:ℝ) ≤ d*C*W by positivity]
  intro i _
  simp only [T,map_mul,norm_mul,Real.exp_add]
  exact mul_le_mul ((small_nat hm hm').2 σ) (mul_le_mul (hb.arch i σ)
    (mul_le_mul ((small_nat hD hD').2 σ) ((hz i σ).trans (by linarith [Real.exp_one_gt_d9]))
      (norm_nonneg _) (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma widen (hb : Frame b E (d*(C*W+1))) (hc : 0 ≤ C) (hw : 1 ≤ W)
    (K : ℕ) : Frame b E (limit d C K * W) := by
  refine ⟨hb.independent,hb.integral,?_,hb.one,hb.covers,hb.closed⟩
  intro i σ
  apply (hb.arch _ _).trans
  apply Real.exp_le_exp.mpr
  unfold limit
  have hw' : 0 ≤ W := by linarith
  linarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg d : (0:ℝ) ≤ d),
    show (0:ℝ) ≤ d*C*W by positivity,show (0:ℝ) ≤ K*W by positivity]

 
set_option maxHeartbeats 4000000 in
lemma coordinates (h : Frame b E H) (hd : Module.finrank ℚ F ≤ d)
    (hH : 0 ≤ H) (hx : x ∈ spanOf b)
    {m : ℕ} (hm : 0 < m) (hs : Small ((m:F)*x) H) :
    ∃ (a : ι → ℤ) (q : ℤ), q ≠ 0 ∧ (∑ j, (a j:F)*b j) = (q:F)*x ∧
      (∀ i, |(a i:ℝ)| ≤ Real.exp (d*(2*d+(H+H)))) ∧
      |(q:ℝ)| ≤ Real.exp (d*(2*d+(H+H))) * m := by
  let G := gram b
  let y := (m:F)*x
  have hy : y ∈ spanOf b := by
    simpa [y,nsmul_eq_mul] using (spanOf b).toAddSubmonoid.nsmul_mem hx m
  obtain ⟨hg,ha⟩ := cramer_bounds h hs hH hd
  refine ⟨G.cramer (column b y),G.det * m,
    mul_ne_zero (gram_nonzero h) (Nat.cast_ne_zero.mpr hm.ne'),?_,ha,?_⟩
  · rw [Int.cast_mul,Int.cast_natCast,mul_assoc]
    exact reconstruction h hy hs.1
  · rw [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)

def Represents (b : ι → F) (x : F) (a : ι → ℤ) (q : ℤ) (H : ℝ) : Prop :=
  q ≠ 0 ∧ (∑ j, (a j:F) * b j) = (q:F)*x ∧
    (∀ i, |(a i:ℝ)| ≤ Real.exp H) ∧ |(q:ℝ)| ≤ Real.exp H

set_option maxHeartbeats 4000000 in
theorem one_row {z : ι → F} (h : Lists E d n M C θ S U r R) (hC : 0 ≤ C)
    (hd : Module.finrank ℚ F ≤ d) (hw : 1 ≤ W) (he : W = wt S r)
    (hb : Frame b E (d*(C*W+1))) (K : ℕ) (hz : ∀ j, z j ∈ E) :
    ∃ a q, Represents b (value b (den U r K) z) a q (factor d C K * W) := by
  have hi := hb.independent.fintype_card_le_finrank.trans hd
  obtain ⟨m,hm,hm',hint⟩ := multi_denom h hC hi hz
  rw [← he] at hm'
  let D := den U r K
  have hD : 0 < D := divisor_pos _ _
  have hD' : Real.log D ≤ K*W := by
    unfold D
    rw [log_den,he]
    exact mul_le_mul_of_nonneg_left (wt_monotone h.sub _) (Nat.cast_nonneg _)
  let L := limit d C K * W
  have h0 : 0 ≤ W := by linarith
  have hl : 0 ≤ L := by unfold L limit;positivity
  have hs : Small ((m:F)*value b D z) L := ⟨value_int hb hint D,value_bound hb hi
    (fun j => h.arch _ (hz j)) hw hC hm hm' hD hD'⟩
  obtain ⟨a,q,hq,hx,ha,hy⟩ := coordinates (widen hb hC hw K) hd hl (value_mem hb hz D) hm hs
  have ht : d*(2*d+(L+L)) + d*C*W ≤ factor d C K * W := by
    unfold factor L
    linarith only [mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ (d:ℝ)^2 by positivity)]
  refine ⟨a,q,hq,hx,?_,?_⟩
  · intro i
    exact (ha i).trans (Real.exp_le_exp.mpr ((le_add_of_nonneg_right
      (show (0:ℝ) ≤ d*C*W by positivity)).trans ht))
  apply hy.trans
  apply le_trans _ (Real.exp_le_exp.mpr ht)
  rw [Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← Real.exp_log (Nat.cast_pos.mpr hm : (0:ℝ) < m)]
  exact Real.exp_le_exp.mpr hm'

abbrev Row (m : ℕ) := Option (Option (Fin m)) → ℤ

def Realizes {m : ℕ} (b : Option (Fin m) → F) (E : Finset F) (D : ℕ)
    (a : Row m) :=
  ∃ z : Option (Fin m) → F, (∀ i, z i ∈ E) ∧ a none ≠ 0 ∧
    ∑ j, (a (some j):F)*b j = (a none:F)*value b D z

def Strong {m : ℕ} (A : Row m → Prop) (d n M : ℕ) (W θ : ℝ) :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (a : I → Row m), (∀ i, A (a i)) →
    ∃ g w t, Scheme I (Fin m) ((M+1)^d)
      (fun i => a i (some none)) (fun i => a i none) (fun i k => a i (some (some k)))
      g w t ∧ (∀ ν, Real.log (g ν) ≤ n*W) ∧ n*θ^2*W ≤ 2*d*Real.log (univ.lcm g : ℕ)

set_option maxHeartbeats 4000000 in
lemma strong_rows {m : ℕ} {b : Option (Fin m) → F}
    (h : Lists E d n M C θ S U r R) (hd : Module.finrank ℚ F ≤ d)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hn : 0 < n)
    (hK : 16*d*C ≤ K*θ) (hk : 0 < K)
    (hb : Frame b E H) (h1 : b none = 1) :
    Strong (Realizes b E (den U r K)) d n M (wt S r) θ := by
  let D := den U r K
  let P := combos b (reducedList D R)
  have hi := hb.independent.fintype_card_le_finrank.trans hd
  have hd' : 0 < d := Module.finrank_pos.trans_le hd
  have hP : ∀ v ∈ U, (P v).card ≤ (M+1)^d := fun v hv =>
    (combo_size b ((clean_card h D hv).trans (Nat.le_succ M))).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hi)
  intro I _ _ a ha
  choose z hz using ha
  let Y := fun i => value b D (z i)
  have hy : ∀ i, (a i (some none):F) +
      ∑ j, (a i (some (some j)):F)*b (some j) = (a i none:F)*Y i := by
    intro i
    simpa only [Fintype.sum_option,h1,mul_one] using (hz i).2.2
  apply make_scheme hy (fun j => hb.integral (some j)) hd hθ hθ' h.large
    (wt_monotone h.sub _) hP (fun v _ _ hv => combo_local b hb.integral _ _ hv)
  intro i
  exact combine (fun j => clean h hn hθ hK hk ((hz i).1 j))
    hb.integral hd' hi

structure RowFamily (E : Finset F) (d m n M : ℕ) (A W θ : ℝ)
    (b : Option (Fin m) → F) (D : ℕ) : Prop where
  dim : m+1 ≤ d
  pos : 0 < D
  frame : ∃ H : ℝ, Frame b E H
  solve : ∀ z : Option (Fin m) → F, (∀ i, z i ∈ E) →
    ∃ a q, Represents b (value b D z) a q (A * W)
  strength : Strong (Realizes b E D) d n M W θ

set_option maxHeartbeats 4000000 in
theorem family (h : Lists E d n M C θ S U r R) (hC : 0 ≤ C)
    (hd : Module.finrank ℚ F ≤ d) (ht : 0 < θ) (ht' : θ ≤ 1) (hn : 0 < n)
    (hK : 16*d*C ≤ K*θ) (hk : 0 < K) (hw : 1 ≤ wt S r) :
    ∃ m b D, RowFamily E d m n M (factor d C K) (wt S r) θ b D := by
  have he : ∀ x ∈ E, ∃ k : ℕ, 0 < k ∧ Small ((k:F)*x) (C*wt S r+1) := by
    intro x hx
    obtain ⟨k,hk,_,he⟩ := source h hC hx le_rfl
    exact ⟨k,hk,he⟩
  have hW := wt_nonneg S r
  obtain ⟨m,hm,b,hb,h1⟩ := make_frame (by positivity) hd he
  exact ⟨m,b,den U r K,hm,divisor_pos _ _,⟨_,hb⟩,
    fun _ hz => one_row h hC hd hw rfl hb K hz,
    strong_rows h hd ht ht' hn hK hk hb h1⟩

end
end IntegerRows
end

section
namespace FrameVectors
noncomputable section
open Classical Finset MvPolynomial DegreeCalculus PolynomialSamples TransformedGrid
open SmallBasis IntegerRows IntegralTraces

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι]
variable {b : ι → F} {E : Finset F} {H : ℝ} {D B : ℕ}

def decode (b : ι → F) : Vec ι →ₗ[ℚ] F where
  toFun := combo b
  map_add' := by intro c d; simp [combo,add_smul,sum_add_distrib]
  map_smul' := by intro t c; simp [combo,smul_sum,mul_smul]

def coords (b : ι → F) := (decode b).leftInverse

set_option maxHeartbeats 4000000 in
lemma left (hb : Frame b E H) (c : Vec ι) : coords b (decode b c) = c :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (combo_inj hb.independent)) c

set_option maxHeartbeats 4000000 in
lemma right (hb : Frame b E H) {x : F} (hx : x ∈ spanOf b) : decode b (coords b x) = x := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
  change decode b c = x at hc
  rw [← hc,left hb]

def transforms (b : ι → F) : Maps ι :=
  fun i => (coords b).comp ((LinearMap.mul ℚ F (b i)).comp (decode b))

set_option maxHeartbeats 4000000 in
lemma action (hb : Frame b E H) (i : ι) (v : Vec ι) :
    decode b (transforms b i v) = b i * decode b v :=
  right hb (hb.closed i _ (combo_mem b v))

set_option maxHeartbeats 4000000 in
lemma good [DecidableEq ι] (hb : Frame b E H) : Good (transforms b) := by
  intro v hv
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  apply Fintype.linearIndependent_iff.mpr
  intro c he
  change ∑ i, c i • transforms b i v = 0 at he
  have ha := congrArg (decode b) he
  rw [map_sum,map_zero] at ha
  simp only [map_smul,action hb] at ha
  have hm : decode b c * decode b v = 0 := by
    change (∑ i, c i • b i) * decode b v = 0
    simpa only [sum_mul,smul_mul_assoc] using ha
  have hn : decode b v ≠ 0 := fun he => hv (by rw [← left hb v,he,map_zero])
  have hz := (mul_eq_zero.mp hm).resolve_right hn
  have h : c = 0 := by rw [← left hb c,hz,map_zero]
  exact fun i => congrFun h i

def entry (b : ι → F) (D : ℕ) (x : F) := coords b ((D:F)*x)

set_option maxHeartbeats 4000000 in
lemma recover (hb : Frame b E H) (D : ℕ) {x : F} (hx : x ∈ E) :
    decode b (entry b D x) = (D:F)*x := by
  apply right hb
  simpa [nsmul_eq_mul] using (spanOf b).toAddSubmonoid.nsmul_mem (hb.covers _ hx) D

set_option maxHeartbeats 4000000 in
lemma entry_inj (hb : Frame b E H) (hd : 0 < D) :
    Set.InjOn (entry b D) E := by
  intro x hx y hy he
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne' : (D:F) ≠ 0)
  rw [← recover hb D hx,← recover hb D hy,he]

set_option maxHeartbeats 4000000 in
lemma entry_grid (hb : Frame b E H) (D : ℕ) {z : ι → F} (hz : ∀ i, z i ∈ E) :
    grid (transforms b) (fun i => entry b D (z i)) = coords b (value b D z) := by
  unfold grid value
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  change coords b (b i * decode b (entry b D (z i))) = _
  rw [recover hb D (hz i)]

def FieldTests (b : ι → F) (D : ℕ) (E : Finset F) (B : ℕ) :=
  ∀ p : MvPolynomial ι ℚ, p.totalDegree ≤ B →
    (∀ z, (∀ i, z i ∈ E) → eval (coords b (value b D z)) p = 0) → p = 0

set_option maxHeartbeats 4000000 in
theorem field_tests (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (F : Type) [Field F] [NumberField F] (E : Finset F)
      (b : ι → F) (H : ℝ) (D : ℕ), Frame b E H → 0 < D → N ≤ E.card → FieldTests b D E B := by
  obtain ⟨N,hn,hN⟩ := large_tests ι B
  refine ⟨N,hn,?_⟩
  intro F _ _ E b H D hb hd hc p hp hz
  apply hN (E.image (entry b D)) (by rw [card_image_iff.mpr (entry_inj hb hd)]; exact hc)
    _ (good hb) p hp
  intro f hf
  choose z hz1 hz2 using fun i => mem_image.mp (hf i)
  rw [← show (fun i => entry b D (z i)) = f from funext hz2,entry_grid hb D hz1]
  exact hz _ hz1

set_option maxHeartbeats 4000000 in
lemma solve_coords {x : F} {a : ι → ℤ} {q : ℤ} {L : ℝ}
    (hb : Frame b E H) (ha : Represents b x a q L) :
    (fun i => (a i:ℚ)) = (q:ℚ) • coords b x := by
  have hh : decode b (fun i => (a i:ℚ)) = (q:ℚ) • x := by
    change (∑ i, (a i:ℚ) • b i) = _
    simpa only [Algebra.smul_def,map_intCast] using ha.2.1
  rw [← map_smul,← hh,left hb]
end
end FrameVectors
end

section
namespace ScaledRows
noncomputable section
open Classical Finset MvPolynomial DegreeCalculus PolynomialSamples FrameVectors
open SmallBasis IntegerRows

variable {F ι κ : Type} [Field F] [NumberField F]
variable {m d n M D B : ℕ} {A W θ : ℝ} {E : Finset F}
variable {b : Option (Fin m) → F}
variable {p : MvPolynomial ι ℚ}

def restrictLine (x : Vec ι) (p : MvPolynomial ι ℚ) : Polynomial ℚ :=
  aeval (fun i => Polynomial.C (x i) * Polynomial.X) p

set_option maxHeartbeats 4000000 in
lemma line_degree (x : Vec ι) (hp : p.totalDegree ≤ B) :
    (restrictLine x p).natDegree ≤ B := by
  unfold restrictLine
  refine by_degree (P := fun q d =>
    (aeval (fun i => Polynomial.C (x i) * Polynomial.X) q : Polynomial ℚ).natDegree ≤ d) ?_ ?_ ?_ hp
  · intro a d
    simp [Polynomial.algebraMap_eq]
  · intro p q d h₁ h₂
    rw [map_add]
    exact Polynomial.natDegree_add_le .. |>.trans (max_le h₁ h₂)
  intro p i d _ ih
  rw [map_mul,aeval_X]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih
    (Polynomial.natDegree_mul_le.trans (by simp)))

set_option maxHeartbeats 4000000 in
lemma line_apply (x : Vec ι) (t : ℚ) (p : MvPolynomial ι ℚ) :
    (restrictLine x p).eval t = eval (t • x) p := by
  unfold restrictLine
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q h₁ h₂ => rw [map_add,Polynomial.eval_add,h₁,h₂,map_add]
  | mul_X p i ih =>
    rw [map_mul,aeval_X,Polynomial.eval_mul,ih,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,map_mul,eval_X,Pi.smul_apply,smul_eq_mul,mul_comm (x i)]

def Tests (S : (ι → ℤ) → Prop) (B : ℕ) :=
  ∀ p : MvPolynomial ι ℚ, p.totalDegree ≤ B →
    (∀ a, S a → eval (fun i => (a i:ℚ)) p = 0) → p = 0

def prepend {α : Type} (t : α) (x : ι → α) (i : Option ι) : α := i.elim t x

def ray (v : Vec ι) := prepend 1 v

set_option maxHeartbeats 4000000 in
lemma chart {p : MvPolynomial (Option ι) ℚ}
    (hz : ∀ v : Vec ι, ∀ t : ℚ, eval (t • ray v) p = 0) : p = 0 := by
  apply MvPolynomial.funext_set (fun _ => Set.univ \ ({0} : Set ℚ))
    (fun _ => Set.infinite_univ.sdiff (Set.finite_singleton _))
  intro x hx
  have hx' : x none ≠ 0 := (hx none (Set.mem_univ _)).2
  have he : (x none) • ray (fun i => x (some i) / x none) = x := by
    funext i
    cases i with
    | none => exact mul_one _
    | some i => exact mul_div_cancel₀ _ hx'
  rw [map_zero,← he]
  exact hz _ _

def scaledVars (t : ℚ) : Option ι → MvPolynomial ι ℚ :=
  prepend (C t) (fun i => C t * X i)

set_option maxHeartbeats 4000000 in
lemma scaled_degree (t : ℚ) (i : Option ι) :
    (scaledVars (ι := ι) t i).totalDegree ≤ 1 := by
  cases i with
  | none => exact (totalDegree_C _).trans_le (Nat.zero_le _)
  | some i => exact (totalDegree_mul (C t) (X i)).trans (by simp)

set_option maxHeartbeats 4000000 in
lemma scaled_eval (t : ℚ) (v : Vec ι) (p : MvPolynomial (Option ι) ℚ) :
    eval v (aeval (scaledVars t) p) = eval (t • ray v) p := by
  rw [evaluate]
  apply congrArg (fun a => eval a p)
  funext i
  cases i with
  | none => exact (eval_C ..).trans (mul_one _).symm
  | some i => change eval v (C t * X i) = t * v i; rw [map_mul,eval_C,eval_X]

def bounded (b : Option (Fin m) → F) (E : Finset F) (D : ℕ) (H : ℝ) (a : Row m) :=
  Realizes b E D a ∧ ∀ j, |(a j:ℝ)| ≤ Real.exp H

set_option maxHeartbeats 4000000 in
lemma bound_mult {i : Fin (B+1)} {x : ℤ} (hw : (B:ℝ) ≤ W)
    (hx : |(x:ℝ)| ≤ Real.exp (A*W)) :
    |((((i.val+1:ℕ):ℤ)*x:ℤ):ℝ)| ≤ Real.exp ((A+1)*W) := by
  rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),add_mul,one_mul,
    Real.exp_add,mul_comm]
  apply mul_le_mul hx _ (Nat.cast_nonneg _) (Real.exp_pos _).le
  rw [Nat.cast_add,Nat.cast_one]
  exact (add_le_add_left ((Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans hw) _).trans
    (Real.add_one_le_exp W)

set_option maxHeartbeats 4000000 in
lemma all_multiples (h : RowFamily E d m n M A W θ b D)
    (hw : (B:ℝ) ≤ W) {z : Option (Fin m) → F} (hz : ∀ i, z i ∈ E) :
    ∃ q : ℤ, q ≠ 0 ∧ ∀ i : Fin (B+1),
      ∃ a : Row m, bounded b E D ((A+1)*W) a ∧
        (fun j => (a j:ℚ)) = (((i.val+1:ℕ):ℚ)*q) • ray (coords b (value b D z)) := by
  obtain ⟨a,q,ha⟩ := h.solve z hz
  obtain ⟨H,hb⟩ := h.frame
  have he := solve_coords hb ha
  refine ⟨q,ha.1,?_⟩
  intro i
  let k := i.val+1
  let r : Row m := prepend (k*q) (fun j => k*a j)
  refine ⟨r,⟨⟨z,hz,mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) ha.1,?_⟩,?_⟩,?_⟩
  · change ∑ j, ((k*a j:ℤ):F)*b j = ((k*q:ℤ):F)*value b D z
    simp only [Int.cast_mul,mul_assoc,← mul_sum,ha.2.1]
  · intro j
    cases j with
    | none => exact bound_mult (i := i) hw ha.2.2.2
    | some j => exact bound_mult (i := i) hw (ha.2.2.1 j)
  funext j
  cases j with
  | none =>
    change ((k*q:ℤ):ℚ) = (k:ℚ)*q*1
    simp
  | some j =>
    change ((k*a j:ℤ):ℚ) = (k:ℚ)*q*coords b (value b D z) j
    rw [Int.cast_mul,Int.cast_natCast,mul_assoc]
    exact congrArg ((k:ℚ)*·) (congrFun he j)

set_option maxHeartbeats 4000000 in
lemma row_tests (h : RowFamily E d m n M A W θ b D)
    (hw : (B:ℝ) ≤ W) (ht : FieldTests b D E B) :
    Tests (bounded b E D ((A+1)*W)) B := by
  intro p hp hz
  apply chart
  intro v t
  have he : aeval (scaledVars t) p = 0 := by
    apply ht _ (by simpa using subst_degree (scaled_degree t) hp)
    intro z hz'
    rw [scaled_eval]
    let x := ray (coords b (value b D z))
    obtain ⟨q,hq,h⟩ := all_multiples h hw hz'
    let f : Fin (B+1) → ℚ := fun i => ((i.val+1:ℕ):ℚ)*q
    have hf : Function.Injective f := by
      intro i j hij
      have hh := mul_right_cancel₀ (Int.cast_ne_zero.mpr hq : (q:ℚ) ≠ 0) hij
      exact Fin.ext (Nat.succ.inj (Nat.cast_injective (R := ℚ) hh))
    have hm (i : Fin (B+1)) : (restrictLine x p).eval (f i) = 0 := by
      obtain ⟨a,ha,he⟩ := h i
      rw [line_apply]
      change eval (f i • x) p = 0
      exact (congrArg (fun y => eval y p) he.symm).trans (hz a ha)
    have hz₀ := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (restrictLine x p) hf hm
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (line_degree x hp))
    rw [← line_apply,hz₀,Polynomial.eval_zero]
  rw [← scaled_eval,he,map_zero]

def product {I : Type} (S : (ι → ℤ) → Prop) (a : (I × ι) → ℤ) :=
  ∀ i, S (fun j => a (i,j))

set_option maxHeartbeats 4000000 in
lemma power {I : Type} [Fintype I] {S : (ι → ℤ) → Prop} (h : Tests S B) :
    Tests (product (I := I) S) B := by
  intro p hp hz
  have hh (s : Finset I) (x : I × ι → ℚ)
      (hx : ∀ i ∉ s, ∃ a : ι → ℤ, S a ∧ ∀ j, x (i,j) = a j) : eval x p = 0 := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      choose a ha he using fun i => hx i (notMem_empty _)
      have hm : x = fun ij => (a ij.1 ij.2:ℚ) := funext fun ⟨i,j⟩ => he i j
      rw [hm]
      exact hz (fun ij => a ij.1 ij.2) ha
    | @insert i s hi ih =>
      let f : I × ι → MvPolynomial ι ℚ :=
        fun ij => if ij.1 = i then X ij.2 else C (x ij)
      have hd (ij) : (f ij).totalDegree ≤ 1 := by unfold f; split <;> simp
      have hv : aeval f p = 0 := by
        apply h _ (by simpa using subst_degree hd hp)
        intro a ha
        rw [evaluate]
        apply ih
        intro k hk
        by_cases hki : k = i
        · subst k
          exact ⟨a,ha,by simp [f]⟩
        obtain ⟨b,hb,he⟩ := hx k (by simp [hki,hk])
        exact ⟨b,hb,fun j => by simp [f,hki,he]⟩
      have he : (fun k => eval (fun j => x (i,j)) (f k)) = x := by
        funext ⟨k,j⟩
        by_cases hi' : k = i <;> simp [f,hi']
      rw [← he,← evaluate,hv,map_zero]
  exact MvPolynomial.funext fun x => (hh univ x (by simp)).trans (map_zero _).symm
end
end ScaledRows
end
