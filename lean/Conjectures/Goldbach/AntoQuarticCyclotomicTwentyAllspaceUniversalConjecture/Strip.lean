import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.RealTable
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.High

/- Adapted from @zhengjieji, Seven, 18 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 20, degree eight and four positions. -/
open Seven

-- StripJoint
section
open scoped Classical
open Finset Real Filter
namespace Twenty
noncomputable section
namespace Aux

open scoped BigOperators ComplexConjugate
namespace Strip
variable {ι Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

def wave (x : ι → Γ) (S : Finset ι) (χ : AddChar Γ ℂ) := ∑ i ∈ S, χ (x i)

def coeff (x : ι → Γ) (U : ℕ → Finset ι) (I : Finset ℕ) (p n : Multiset ι) :=
  𝔼 χ : AddChar Γ ℂ, χ ((p.map x).sum - (n.map x).sum) *
    ∏ j ∈ I, ((‖wave x (U j) χ‖^2:ℝ):ℂ)

lemma square_sum (x : ι → Γ) (S : Finset ι) (χ : AddChar Γ ℂ) :
    ((‖wave x S χ‖^2:ℝ):ℂ) = ∑ i ∈ S, ∑ j ∈ S, χ (x i) * χ (-x j) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj, wave,map_sum]
  simp_rw [← AddChar.inv_apply_eq_conj,AddChar.map_neg_eq_inv]
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => mul_sum _ _ _

lemma coeff_insert (x : ι → Γ) (U : ℕ → Finset ι) (I : Finset ℕ)
    (p n : Multiset ι) {j : ℕ} (hj : j ∉ I) :
    coeff x U (insert j I) p n =
      ∑ u ∈ U j, ∑ v ∈ U j, coeff x U I (u ::ₘ p) (v ::ₘ n) := by
  unfold coeff
  simp_rw [prod_insert hj,square_sum,sum_mul,mul_sum]
  rw [expect_sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [expect_sum_comm]
  refine sum_congr rfl fun v _ => ?_
  apply expect_congr rfl
  intro χ _
  rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,
    show x u + (p.map x).sum - (x v + (n.map x).sum) =
      ((p.map x).sum - (n.map x).sum) + (x u + -x v) by abel,
    AddChar.map_add_eq_mul χ _ (x u + -x v),AddChar.map_add_eq_mul]
  ring

lemma coeff_empty (x : ι → Γ) (U : ℕ → Finset ι) (p n : Multiset ι) :
    ‖coeff x U ∅ p n‖ ≤ 1 ∧ (coeff x U ∅ p n ≠ 0 → (p.map x).sum = (n.map x).sum) := by
  simp only [coeff,prod_empty,mul_one]
  by_cases he : (p.map x).sum = (n.map x).sum
  · simp [he]
  rw [AddChar.expect_apply_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr he)]
  simp

lemma coeff_root (x : ι → Γ) (U : ℕ → Finset ι) (I : Finset ℕ) :
    ‖coeff x U I 0 0‖ = 𝔼 χ, ∏ j ∈ I, ‖wave x (U j) χ‖^2 := by
  have hp : 0 ≤ 𝔼 χ, ∏ j ∈ I, ‖wave x (U j) χ‖^2 :=
    expect_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hp,← Complex.norm_real]
  congr 1
  simp only [coeff, Multiset.map_zero,Multiset.sum_zero,sub_zero,AddChar.map_zero_eq_one,
    one_mul,Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_prod,
    Complex.ofReal_natCast]

variable {x : ι → Γ} {U : ℕ → Finset ι} {S : Finset ι} {y : ι → ℝ}
  {I : Finset ℕ} {D : ℕ} {B M r : ℝ} {b : ℕ → ℝ}

structure Rows (S : Finset ι) (y : ι → ℝ) (U : ℕ → Finset ι) (I : Finset ℕ)
    (b : ℕ → ℝ) (r B M : ℝ) : Prop where
  small : 0 < r
  unit : r ≤ 1/2
  mass : 0 ≤ M
  size : 0 ≤ B
  pos : ∀ i ∈ I, 0 < b i
  mem : ∀ i ∈ I, U i ⊆ S
  large : ∀ i ∈ I, ∀ u ∈ U i, b i ≤ y u
  few : ∀ i ∈ I, ((U i).card:ℝ) ≤ B
  jump : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ u ∈ U i, y u ≤ r * b j
  near : ∀ i ∈ I, ∀ T ⊆ U i, (∀ u ∈ T, ∀ v ∈ T, |y u - y v| ≤ 4*r*b i) → (T.card:ℝ) ≤ M

lemma Rows.subset (h : Rows S y U I b r B M) {J : Finset ℕ} (hj : J ⊆ I) :
    Rows S y U J b r B M :=
  ⟨h.small,h.unit,h.mass,h.size,fun i hi => h.pos i (hj hi),fun i hi => h.mem i (hj hi),
    fun i hi => h.large i (hj hi),fun i hi => h.few i (hj hi),
    fun i hi j hj' => h.jump i (hj hi) j (hj hj'),fun i hi => h.near i (hj hi)⟩

def mass (y : ι → ℝ) (p n : Multiset ι) := (p.map y).sum - (n.map y).sum

lemma mass_cons (y : ι → ℝ) (p n : Multiset ι) (u v : ι) :
    mass y (u ::ₘ p) (v ::ₘ n) = mass y p n + y u - y v := by
  simp only [mass,Multiset.map_cons,Multiset.sum_cons]
  ring

lemma pick_nonzero {A : Finset ι} {f : ι → ι → ℂ}
    (hf : ∑ u ∈ A, ∑ v ∈ A, f u v ≠ 0) :
    ∃ u ∈ A, ∃ v ∈ A, f u v ≠ 0 := by
  by_contra! h
  exact hf (sum_eq_zero fun u hu => sum_eq_zero fun v hv => h u hu v hv)

lemma sparse_double {A : Finset ι} {f : ι → ι → ℂ} {E : ℝ} (hb : (A.card:ℝ) ≤ B)
    (hm : 0 ≤ M) (he : 0 ≤ E)
    (hn : ∀ u ∈ A, ((A.filter fun v => f u v ≠ 0).card:ℝ) ≤ M)
    (hf : ∀ u ∈ A, ∀ v ∈ A, ‖f u v‖ ≤ E) :
    ‖∑ u ∈ A, ∑ v ∈ A, f u v‖ ≤ B * M * E := by
  rw [mul_assoc]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (mul_nonneg hm he))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun u hu => ?_
  rw [← sum_filter_of_ne (s := A) (p := fun v => f u v ≠ 0) (f := f u) (fun _ _ h => h)]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hn u hu) he)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun v hv => hf _ hu _ (mem_filter.mp hv).1

set_option maxHeartbeats 850000 in
theorem coeff_estimate (h : Rows S y U I b r B M) (hq : shortPreserves S x y D)
    (p n : Multiset ι) (hp : ∀ u ∈ p, u ∈ S) (hn : ∀ u ∈ n, u ∈ S)
    (hp' : p.card + I.card ≤ D) (hn' : n.card + I.card ≤ D) :
    ‖coeff x U I p n‖ ≤ (B*M)^I.card ∧
      (coeff x U I p n ≠ 0 → ∀ H : ℝ, 0 ≤ H → (∀ i ∈ I, ∀ u ∈ U i, y u ≤ H) →
        |mass y p n| ≤ 2*H) := by
  induction I using Finset.induction_on_max generalizing p n with
  | empty =>
    obtain ⟨h₁,h₂⟩ := coeff_empty x U p n
    refine ⟨by simpa using h₁,?_⟩
    intro he H hH _
    simp only [card_empty,add_zero] at hp' hn'
    rw [mass,hq p n hp hn hp' hn' (h₂ he),sub_self,abs_zero]
    positivity
  | insert j J hj ih =>
    have hj' : j ∉ J := fun hh => (hj _ hh).false
    have hj₁ : j ∈ insert j J := mem_insert_self _ _
    have hj₂ : J ⊆ insert j J := subset_insert _ _
    have hJ := h.subset hj₂
    rw [card_insert_of_notMem hj'] at hp' hn' ⊢
    have step (u) (hu : u ∈ U j) (v) (hv : v ∈ U j) :=
      ih hJ (u ::ₘ p) (v ::ₘ n)
        (by simpa using And.intro (h.mem j hj₁ hu) hp)
        (by simpa using And.intro (h.mem j hj₁ hv) hn)
        (by rw [Multiset.card_cons]; omega) (by rw [Multiset.card_cons]; omega)
    have hpos := h.pos j hj₁
    have available (u) (hu : u ∈ U j) (v) (hv : v ∈ U j)
        (hz : coeff x U J (u ::ₘ p) (v ::ₘ n) ≠ 0) :
        |mass y p n + y u - y v| ≤ 2 * (r*b j) := by
      rw [← mass_cons]
      exact (step u hu v hv).2 hz _ (mul_nonneg h.small.le hpos.le)
        (fun i hi => h.jump i (hj₂ hi) j hj₁ (hj i hi))
    rw [coeff_insert x U J p n hj',pow_succ'] 
    constructor
    · apply sparse_double (h.few j hj₁) h.mass (pow_nonneg (mul_nonneg h.size h.mass) _)
        _ (fun u hu v hv => (step u hu v hv).1)
      intro u hu
      apply h.near j hj₁ _ (filter_subset _ _)
      intro v hv w hw
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
      obtain ⟨h₃,h₄⟩ := mem_filter.mp hw
      obtain ⟨h₅,h₆⟩ := abs_le.mp (available u hu v h₁ h₂)
      obtain ⟨h₇,h₈⟩ := abs_le.mp (available u hu w h₃ h₄)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    intro he H hH hupp
    obtain ⟨u,hu,v,hv,hz⟩ := pick_nonzero he
    obtain ⟨h₁,h₂⟩ := abs_le.mp (available u hu v hv hz)
    have h₃ := mul_le_mul_of_nonneg_right h.unit hpos.le
    have hu' := h.large _ hj₁ _ hu
    have hv' := h.large _ hj₁ _ hv
    have hu₁ := hupp _ hj₁ _ hu
    have hv₁ := hupp _ hj₁ _ hv
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem joint (h : Rows S y U I b r B M) (hq : shortPreserves S x y D) (hi : I.card ≤ D) :
    (𝔼 χ, ∏ i ∈ I, ‖wave x (U i) χ‖^2) ≤ (B*M)^I.card := by
  rw [← coeff_root]
  exact (coeff_estimate h hq 0 0 (by simp) (by simp) (by simpa) (by simpa)).1

end Strip

end Aux
end
end Twenty
end

-- StripRare
section
open scoped Classical
open Finset Real Filter
namespace Twenty
noncomputable section
namespace Aux

open scoped BigOperators
namespace Strip
variable {ι Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

def separated (I : Finset ℕ) := ∀ i ∈ I, ∀ j ∈ I, i < j → i+2 ≤ j

theorem separate (I : Finset ℕ) :
    ∃ J ⊆ I, I.card ≤ 2*J.card ∧ separated J := by
  let p := fun i : ℕ => i % 2 = 0
  have hc : I.card = (I.filter p).card + (I.filter (fun i => ¬p i)).card :=
    (card_filter_add_card_filter_not p).symm
  by_cases h : (I.filter (fun i => ¬p i)).card ≤ (I.filter p).card
  · refine ⟨I.filter p,filter_subset _ _,by omega,?_⟩
    intro i hi j hj hij
    have hi' : i % 2 = 0 := (mem_filter.mp hi).2
    have hj' : j % 2 = 0 := (mem_filter.mp hj).2
    omega
  refine ⟨I.filter (fun i => ¬p i),filter_subset _ _,by omega,?_⟩
  intro i hi j hj hij
  have hi' : i % 2 ≠ 0 := (mem_filter.mp hi).2
  have hj' : j % 2 ≠ 0 := (mem_filter.mp hj).2
  omega

def choices (I : Finset ℕ) (k : ℕ) := I.powerset.filter (fun J => J.card ≤ k)

lemma mem_choices {I J : Finset ℕ} {k : ℕ} :
    J ∈ choices I k ↔ J ⊆ I ∧ J.card ≤ k := by simp [choices]

theorem choices_bound (I : Finset ℕ) (k : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hs : (I.card:ℝ)*exp (-a) ≤ a*k) :
    ((choices I k).card:ℝ) ≤ exp (2*a*k) := by
  have h : ((choices I k).card:ℝ)*exp (-a*k) ≤ exp (a*k) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (b := ∑ J ∈ choices I k, ∏ _j ∈ J, exp (-a))
    · refine sum_le_sum fun J hJ => ?_
      rw [prod_const,← exp_nat_mul,exp_le_exp,mul_comm _ (-a)]
      exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (mem_choices.mp hJ).2)
        (by linarith)
    apply le_trans (b := ∑ J ∈ I.powerset, ∏ _j ∈ J, exp (-a))
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => prod_nonneg fun _ _ => (exp_pos _).le
    rw [← prod_one_add,prod_const]
    apply (pow_le_pow_left₀ (by positivity)
      (show 1 + exp (-a) ≤ exp (exp (-a)) by linarith only [add_one_le_exp (exp (-a))])
      I.card).trans
    rwa [← exp_nat_mul,exp_le_exp]
  apply le_of_mul_le_mul_right _ (exp_pos (-a*k))
  exact h.trans_eq (by rw [← exp_add]; congr 1; ring)

variable {x : ι → Γ} {U : ℕ → Finset ι} {S : Finset ι} {y : ι → ℝ}
  {I : Finset ℕ} {D k : ℕ} {B M r a δ : ℝ} {b : ℕ → ℝ}

def Active (x : ι → Γ) (U : ℕ → Finset ι) (δ : ℝ) (I : Finset ℕ)
    (χ : AddChar Γ ℂ) := ∀ j ∈ I, δ ≤ ‖wave x (U j) χ‖

lemma activity_bound (hq : shortPreserves S x y D) (hi : I.card ≤ D)
    (h : Rows S y U I b r B M) (hd : 0 < δ)
    (he : B*M ≤ exp (-16*a)*δ^2) :
    chance (Active x U δ I) ≤ exp (-16*a*I.card) := by
  apply le_of_mul_le_mul_right _ (pow_pos (sq_pos_of_pos hd) I.card)
  rw [chance,expect_mul]
  apply le_trans _ ((joint h hq hi).trans ?_)
  · refine expect_le_expect fun χ _ => ?_
    split
    · rename_i hχ
      rw [one_mul,← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j hj =>
        pow_le_pow_left₀ hd.le (hχ _ hj) 2
    rw [zero_mul]
    exact prod_nonneg fun _ _ => sq_nonneg _
  rw [mul_comm (-16*a) _,exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg h.size h.mass) he _

theorem active_bound (hq : shortPreserves S x y D) (hi : I.card ≤ D)
    (h : ∀ J ⊆ I, separated J → Rows S y U J b r B M)
    (ha : 0 ≤ a) (hd : 0 < δ) (he : B*M ≤ exp (-16*a)*δ^2)
    (hk : k ≤ I.card) : chance (Active x U δ I) ≤ exp (-8*a*k) := by
  obtain ⟨J,hJ,hc,hj⟩ := separate I
  have he' := activity_bound hq ((card_le_card hJ).trans hi) (h _ hJ hj) hd he
  apply le_trans _ (he'.trans (exp_le_exp.mpr ?_))
  · apply expect_le_expect
    intro χ _
    split
    · rename_i hχ
      rw [ite_eq_left (show Active x U δ J χ from fun i h => hχ i (hJ h))]
    split <;> norm_num
  have hc' : (k:ℝ) ≤ 2 * J.card := by exact_mod_cast hk.trans hc
  linarith only [mul_le_mul_of_nonneg_left hc' ha]

def loud (x : ι → Γ) (U : ℕ → Finset ι) (δ : ℝ) (I : Finset ℕ)
    (χ : AddChar Γ ℂ) := I.filter fun i => δ ≤ ‖wave x (U i) χ‖

lemma many_bound (hq : shortPreserves S x y D) (hi : I.card ≤ D)
    (h : ∀ J ⊆ I, separated J → Rows S y U J b r B M)
    (ha : 0 ≤ a) (hd : 0 < δ) (he : B*M ≤ exp (-16*a)*δ^2)
    (hs : (I.card:ℝ)*exp (-a) ≤ a*k) :
    chance (fun χ => k ≤ (loud x U δ I χ).card) ≤ exp (-6*a*k) := by
  apply le_trans (b := ((I.powersetCard k).card:ℝ)*exp (-8*a*k))
  · refine chance_cover _ _ (fun J => Active x U δ J) ?_ ?_
    · intro χ hχ
      obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq hχ
      exact ⟨J,mem_powersetCard.mpr ⟨hJ.trans (filter_subset _ _),hc⟩,
        fun i hi => (mem_filter.mp (hJ hi)).2⟩
    intro J hJ
    obtain ⟨hj,hc⟩ := mem_powersetCard.mp hJ
    exact active_bound hq ((card_le_card hj).trans hi)
      (fun A hh => h A (hh.trans hj)) ha hd he hc.ge
  have hu : I.powersetCard k ⊆ choices I k := by
    intro J hJ
    obtain ⟨hj,hc⟩ := mem_powersetCard.mp hJ
    exact mem_choices.mpr ⟨hj,hc.le⟩
  apply (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card hu)).trans (choices_bound I k ha hs)) (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

end Strip

end Aux
end
end Twenty
end

-- StripTable
section
open scoped Classical
open Finset Real Filter
namespace Twenty
noncomputable section
namespace Aux

namespace Strip
variable {ι Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

def pick (S : Finset ι) (f : ι → ℕ) (I : Finset ℕ) := S.filter fun i => f i ∈ I
def row (S : Finset ι) (f : ι → ℕ) (j : ℕ) := S.filter fun i => f i = j

variable {I : Finset ℕ} {f g : ι → ℕ} {S : Finset ι} {δ : ℝ}

lemma pick_split (x : ι → Γ) (S : Finset ι) (f : ι → ℕ) (I : Finset ℕ)
    (χ : AddChar Γ ℂ) :
    wave x (pick S f I) χ = ∑ j ∈ I, wave x (row S f j) χ := by
  exact (sum_fiberwise_eq_sum_filter S I f (fun u => χ (x u))).symm

lemma pick_card (S : Finset ι) (f : ι → ℕ) (I : Finset ℕ) :
    (pick S f I).card = ∑ j ∈ I, (row S f j).card := by
  simpa [pick,row] using (sum_fiberwise_eq_sum_filter S I f (fun _ => (1:ℕ))).symm

lemma pick_full (hf : ∀ i ∈ S, f i ∈ I) : pick S f I = S := filter_true_of_mem hf

theorem trim (x : ι → Γ) (hf : ∀ i ∈ S, f i ∈ I) (hd : 0 ≤ δ) (χ : AddChar Γ ℂ) :
    ‖wave x S χ‖ ≤ ‖wave x (pick S f (loud x (row S f) δ I χ)) χ‖ + I.card*δ := by
  let p j := δ ≤ ‖wave x (row S f j) χ‖
  have he : wave x S χ = ∑ j ∈ I, wave x (row S f j) χ := by
    rw [← pick_split,pick_full hf]
  rw [he,pick_split,← sum_filter_add_sum_filter_not I p]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le I (fun j => ¬p j))) hd)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => le_of_not_ge (mem_filter.mp hj).2

lemma wave_card (x : ι → Γ) (S : Finset ι) (χ : AddChar Γ ℂ) :
    ‖wave x S χ‖ ≤ S.card := by
  unfold wave
  exact (norm_sum_le _ _).trans_eq (by simp [AddChar.norm_apply])

lemma grid_card (S : Finset ι) (f g : ι → ℕ) (I J : Finset ℕ) {C : ℝ}
    (h : ∀ i j, ((row (row S f i) g j).card:ℝ) ≤ C) :
    ((pick (pick S f I) g J).card:ℝ) ≤ J.card*(I.card*C) := by
  rw [pick_card,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j _ => ?_
  have he : row (pick S f I) g j = pick (row S g j) f I := by
    ext
    simp [row,pick,and_comm,and_assoc,and_left_comm]
  rw [he,pick_card,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  have he' : row (row S g j) f i = row (row S f i) g j := by
    ext
    simp [row,and_comm,and_assoc,and_left_comm]
  rw [he']
  exact h i j

variable {x : ι → Γ} {k : ℕ} {C a T : ℝ}

theorem large_cover (hf : ∀ i ∈ S, f i ∈ I) (hg : ∀ i ∈ S, g i ∈ I)
    (hd : 0 ≤ δ) (hc : 0 ≤ C)
    (h : ∀ i j, ((row (row S f i) g j).card:ℝ) ≤ C)
    (hs : 2*I.card*δ + k*(k*C) < T)
    (χ : AddChar Γ ℂ) (hx : T ≤ ‖wave x S χ‖) :
    k ≤ (loud x (row S f) δ I χ).card ∨
      ∃ J ∈ choices I k, k ≤ (loud x (row (pick S f J) g) δ I χ).card := by
  let J := loud x (row S f) δ I χ
  let K := loud x (row (pick S f J) g) δ I χ
  by_cases hj : k ≤ J.card
  · exact Or.inl hj
  have hj' := (lt_of_not_ge hj).le
  refine Or.inr ⟨J,mem_choices.mpr ⟨filter_subset _ _,hj'⟩,?_⟩
  change k ≤ K.card
  by_contra hk
  have hg' : ∀ i ∈ pick S f J, g i ∈ I := fun i hi => hg i (mem_filter.mp hi).1
  have hb : ‖wave x (pick (pick S f J) g K) χ‖ ≤ (k:ℝ)*(k*C) := by
    apply (wave_card _ _ _).trans
    apply (grid_card S f g J K h).trans
    gcongr
    exact (lt_of_not_ge hk).le
  have ht : T ≤ ‖wave x (pick S f J) χ‖ + I.card*δ := hx.trans (trim x hf hd χ)
  have ht' : ‖wave x (pick S f J) χ‖ ≤
      ‖wave x (pick (pick S f J) g K) χ‖ + I.card*δ := trim x hg' hd χ
  linarith only [hs,hb,ht,ht']

lemma union_bound {Ω : Type*} [Fintype Ω] {E U V : Ω → Prop}
    (h : ∀ x, E x → U x ∨ V x) : chance E ≤ chance U + chance V := by
  unfold chance
  rw [← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases he : E x
  · rcases h x he with hu|hv
    · rw [ite_eq_left he,ite_eq_left hu]; split <;> norm_num
    rw [ite_eq_left he,ite_eq_left hv]; split <;> norm_num
  rw [ite_eq_right he]
  split <;> split <;> norm_num

def Occurs (x : ι → Γ) (S : Finset ι) (f : ι → ℕ) (I : Finset ℕ) (k : ℕ) (δ : ℝ) :=
  fun χ => k ≤ (loud x (row S f) δ I χ).card

set_option maxHeartbeats 700000 in
theorem wave_bound (hf : ∀ i ∈ S, f i ∈ I) (hg : ∀ i ∈ S, g i ∈ I)
    (hd : 0 ≤ δ) (hc : 0 ≤ C)
    (h : ∀ i j, ((row (row S f i) g j).card:ℝ) ≤ C)
    (hs : 2*I.card*δ + k*(k*C) < T)
    (ha : 0 ≤ a) (hk : 1 ≤ a*k) (hI : (I.card:ℝ)*exp (-a) ≤ a*k)
    (h₁ : chance (Occurs x S f I k δ) ≤ exp (-6*a*k))
    (h₂ : ∀ W ⊆ S, chance (Occurs x W g I k δ) ≤ exp (-6*a*k)) :
    chance (fun χ => T ≤ ‖wave x S χ‖) ≤ exp (-3*a*k) := by
  have hw := chance_cover (fun χ => ∃ J ∈ choices I k, Occurs x (pick S f J) g I k δ χ)
    (choices I k) (fun J => Occurs x (pick S f J) g I k δ) (fun _ h => h)
    (fun J _ => h₂ _ (filter_subset _ _))
  have he := union_bound (U := Occurs x S f I k δ)
    (V := fun χ => ∃ J ∈ choices I k, Occurs x (pick S f J) g I k δ χ)
    (large_cover hf hg hd hc h hs)
  apply he.trans
  apply (add_le_add h₁ (hw.trans
    (mul_le_mul_of_nonneg_right (choices_bound I k ha hI) (exp_pos _).le))).trans
  rw [← exp_add]
  have h₃ : exp (-6*a*k) ≤ exp (2*a*k + -6*a*k) := exp_le_exp.mpr (by linarith only [hk])
  have h₄ : 2 ≤ exp (a*k) := by linarith only [add_one_le_exp (a*k),hk]
  apply le_trans (b := 2 * exp (2*a*k + -6*a*k)) (by linarith only [h₃])
  apply (mul_le_mul_of_nonneg_right h₄ (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

end Strip

end Aux
end
end Twenty
end

-- StripAxis
section
open scoped Classical
open Finset Real Filter
namespace Twenty
noncomputable section
namespace Aux

namespace Strip
variable {ι Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
variable {L h B M : ℝ} {S : Finset ι} {y : ι → ℝ}

def label (L h : ℝ) (y : ι → ℝ) (i : ι) := ⌊(y i + 2*L)/h⌋₊
def slots (L h : ℝ) := range (⌊3*L/h⌋₊ + 1)
def base (L h : ℝ) (j : ℕ) := j*h - 2*L

lemma slot_count (hh : 0 < h) (hl : h ≤ L) :
    ((slots L h).card:ℝ) ≤ 4*L/h := by
  have hp := hh.trans_le hl
  rw [slots,card_range,Nat.cast_add,Nat.cast_one]
  apply (add_le_add (Nat.floor_le (by positivity : 0 ≤ 3*L/h)) le_rfl).trans
  rw [div_add_one hh.ne',div_le_div_iff_of_pos_right hh]
  linarith

lemma label_bound (hh : 0 < h) {i : ι} (hi : y i ∈ Set.Icc (-2*L) L) :
    y i ∈ Set.Icc (base L h (label L h y i)) (base L h (label L h y i) + h) := by
  have hp : 0 ≤ (y i + 2*L)/h := div_nonneg (by linarith only [hi.1]) hh.le
  have hl := (le_div_iff₀ hh).mp (Nat.floor_le hp)
  have hu := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((y i + 2*L)/h))
  unfold base label
  exact ⟨by linarith,by linarith⟩

lemma label_mem (hh : 0 < h) {i : ι} (hi : y i ∈ Set.Icc (-2*L) L) :
    label L h y i ∈ slots L h := by
  rw [slots,mem_range,Nat.lt_succ_iff]
  exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith only [hi.2]) hh.le)

lemma label_row (hh : 0 < h) (hy : ∀ i ∈ S, y i ∈ Set.Icc (-2*L) L) {j : ℕ} :
    ∀ i ∈ row S (label L h y) j, y i ∈ Set.Icc (base L h j) (base L h j + h) := by
  intro i hi
  obtain ⟨hi',rfl⟩ := mem_filter.mp hi
  exact label_bound hh (hy _ hi')

lemma close_logs {a b c w : ℝ} (ha : c ≤ a) (hb : c ≤ b) (hw : 0 ≤ w)
    (he : |exp a - exp b| ≤ w * exp c) : |a-b| ≤ w := by
  have hl {x z : ℝ} (hz : c ≤ z) (hh : exp x - exp z ≤ w*exp c) : x-z ≤ w := by
    have hx := mul_le_mul_of_nonneg_right (add_one_le_exp (x-z)) (exp_pos z).le
    rw [← exp_add,sub_add_cancel] at hx
    apply le_of_mul_le_mul_right _ (exp_pos z)
    linarith only [hx,hh,mul_le_mul_of_nonneg_left (exp_le_exp.mpr hz) hw]
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith only [hl ha (by linarith only [h₁] :
    exp b - exp a ≤ w*exp c)],hl hb h₂⟩

structure Axis (S : Finset ι) (y : ι → ℝ) (L h B M : ℝ) : Prop where
  pos : 0 < h
  small : exp (-h) ≤ 1/2
  bound : 0 ≤ B
  mass : 0 ≤ M
  place : ∀ i ∈ S, y i ∈ Set.Icc (-2*L) L
  few : ∀ W ⊆ S, ∀ a : ℝ, (∀ i ∈ W, y i ∈ Set.Icc a (a+h)) → (W.card:ℝ) ≤ B
  near : ∀ W ⊆ S, ∀ a : ℝ, (∀ i ∈ W, y i ∈ Set.Icc a (a+8*exp (-h))) → (W.card:ℝ) ≤ M

variable (g : Axis S y L h B M)
include g

lemma Axis.box (W : Finset ι) (hw : W ⊆ S) {J : Finset ℕ} (hs : separated J) :
    Rows S (fun i => exp (y i)) (row W (label L h y)) J
      (fun i => exp (base L h i)) (exp (-h)) B M := by
  have hp := g.pos
  have hr (j : ℕ) := label_row (j:=j) hp (fun i hi => g.place i (hw hi))
  refine ⟨exp_pos _,g.small,g.mass,g.bound,fun _ _ => exp_pos _,
    fun _ _ => (filter_subset _ _).trans hw,
    fun i _ u hu => exp_le_exp.mpr (hr i u hu).1,
    fun i _ => g.few _ ((filter_subset _ _).trans hw) _ (hr i),?_,?_⟩
  · intro i hi j hj hij u hu
    have hl : (i:ℝ)+2 ≤ j := by exact_mod_cast hs i hi j hj hij
    rw [← exp_add,exp_le_exp]
    apply (hr i u hu).2.trans
    unfold base
    linarith only [mul_le_mul_of_nonneg_right hl hp.le]
  intro i hi T hT hnear
  rcases T.eq_empty_or_nonempty with h₀|⟨v,hv⟩
  · simpa [h₀] using g.mass
  apply g.near T (hT.trans ((filter_subset _ _).trans hw)) (y v - 4*exp (-h))
  intro u hu
  obtain ⟨h₁,h₂⟩ := abs_le.mp (close_logs (hr i _ (hT hu)).1 (hr i _ (hT hv)).1
    (by positivity : 0 ≤ 4*exp (-h)) (hnear u hu v hv))
  exact ⟨by linarith,by linarith⟩

lemma Axis.event {x : ι → Γ} {k D : ℕ} {a δ : ℝ}
    (hq : shortPreserves S x (fun i => exp (y i)) D)
    (hi : (slots L h).card ≤ D) (ha : 0 ≤ a) (hd : 0 < δ)
    (he : B*M ≤ exp (-16*a)*δ^2)
    (hs : ((slots L h).card:ℝ)*exp (-a) ≤ a*k) (W : Finset ι) (hw : W ⊆ S) :
    chance (Occurs x W (label L h y) (slots L h) k δ) ≤ exp (-6*a*k) :=
  many_bound hq hi (fun _ _ hj => g.box W hw hj) ha hd he hs

end Strip

end Aux
end
end Twenty
end
