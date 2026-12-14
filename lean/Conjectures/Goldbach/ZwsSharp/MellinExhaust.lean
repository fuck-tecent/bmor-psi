import Conjectures.Goldbach.ZwsSharp.MellinFour
import Conjectures.Goldbach.ZwsSharp.MellinMean
import Conjectures.Goldbach.ZwsSharp.ProofLink
import Mathlib.Data.Nat.Totient

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: Progressions, MellinExpansion, MellinCoefficient, MellinExhaust. Grouped and scoped for this proof. -/
/- Progressions.lean -/
section
noncomputable section
namespace SpectralChen.Matrix
open Wave Wave.Cut
open scoped Classical

abbrev Sample := ℕ → ℕ → ℝ

def bracket (f g : Sample) (N : ℕ) : ℝ :=
  pairMean N (H N) (fun m y => f N m * g N y)

lemma reflect_sum (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ center N, f m (N-m)) = ∑ m ∈ center N, f (N-m) m := by
  refine Finset.sum_bij' (fun m _ => N-m) (fun m _ => N-m)
    (fun _ hm => reflect_center hm) (fun _ hm => reflect_center hm) ?_ ?_ ?_
  · exact fun _ hm => Nat.sub_sub_self (mem_center.mp hm).1.le
  · exact fun _ hm => Nat.sub_sub_self (mem_center.mp hm).1.le
  · intro m hm
    rw [Nat.sub_sub_self (mem_center.mp hm).1.le]

theorem bracket_swap (f g : Sample) (N : ℕ) : bracket f g N = bracket g f N := by
  unfold bracket pairMean
  rw [reflect_sum N (fun m y => f N m * g N y)]
  simp only [mul_comm]

lemma center_nonzero {N m : ℕ} (hm : m ∈ center N) : m ≠ 0 := by
  obtain ⟨h₁,h₂,_⟩ := mem_center.mp hm
  omega

structure Band where
  fst : Cut
  snd : Cut

namespace Band
def size (b : Band) : ℝ := b.fst.stop + b.snd.stop
def weight (b : Band) : Sample := fun N m => b.fst.read N m * b.snd.read N m
def cf (b : Band) (N q : ℕ) : ℝ := b.fst.coeff b.snd N q

def mods (b : Band) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun q => Squarefree q ∧ q.Coprime N ∧ len N q < b.size)

theorem mem {b : Band} {N q : ℕ} :
    q ∈ b.mods N ↔ (1 ≤ q ∧ q ≤ N) ∧ (Squarefree q ∧ q.Coprime N ∧ len N q < b.size) := by
  simp [mods]

theorem cf_bound (b : Band) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N q : ℕ,
    |b.cf N q| ≤ C * (q.divisors.card : ℝ)^2 := coeff_bound _ _

theorem support (b : Band) {N m q : ℕ} (hm : m ∈ center N) (hd : q ∈ m.divisors)
    (hn : b.cf N q ≠ 0) : q ∈ b.mods N := by
  obtain ⟨hs,ht⟩ := coeff_support hn
  obtain ⟨hlt,_,_,hc⟩ := mem_center.mp hm
  have hdv := Nat.dvd_of_mem_divisors hd
  exact mem.mpr ⟨⟨Nat.pos_of_mem_divisors hd,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (center_nonzero hm)) hdv).trans hlt.le⟩,
      hs,hc.of_dvd_left hdv,ht⟩

theorem expand (b : Band) {N m : ℕ} (hm : m ∈ center N) :
    b.weight N m = ∑ q ∈ b.mods N, if q ∣ m then b.cf N q else 0 := by
  rw [← Finset.sum_filter,weight,read_mul]
  symm
  apply Finset.sum_subset
  · exact fun q hq => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, center_nonzero hm⟩
  intro q hd hn
  by_contra h
  apply hn
  exact Finset.mem_filter.mpr ⟨b.support hm hd h,Nat.dvd_of_mem_divisors hd⟩

def AB : Band := ⟨pA,pB⟩
def UV : Band := ⟨pU,pV⟩
def UU : Band := ⟨pU,pU⟩
def AA : Band := ⟨pA,pA⟩
def BB : Band := ⟨pB,pB⟩
def VV : Band := ⟨pV,pV⟩

theorem sizes :
    AB.size = 1/2 - gap ∧ UV.size = 1/2 - gap ∧
    UU.size ≤ 1/2 - gap ∧ AA.size ≤ 1/2 - gap ∧
    BB.size < 1 ∧ VV.size < 1 ∧ 0 < gap := by
  norm_num [size,AB,UV,UU,AA,BB,VV,pA,pB,pU,pV,linear,a,b,c,e,gap]

theorem actual {N m : ℕ} (hm : m ∈ center N) :
    AB.weight N m = (reflectedWaves N).F m ∧
    UV.weight N m = (reflectedWaves N).U m * (reflectedWaves N).V m ∧
    UU.weight N m = (reflectedWaves N).U m ^ 2 ∧
    AA.weight N m = (reflectedWaves N).A m ^ 2 ∧
    BB.weight N m = (reflectedWaves N).B m ^ 2 ∧
    VV.weight N m = (reflectedWaves N).V m ^ 2 := by
  have h := center_nonzero hm
  simp [weight,AB,UV,UU,AA,BB,VV,WaveData.F,reflectedWaves,readA N h,readB N h,
    readU N h,readV N h,sq]

end Band

def progression (f : Sample) (N q : ℕ) : ℝ :=
  ∑ m ∈ center N, if q ∣ N-m then f N m else 0

theorem by_modulus (f : Sample) (b : Band) (N : ℕ) :
    bracket f b.weight N =
      (∑ q ∈ b.mods N, b.cf N q * progression f N q) / H N := by
  unfold bracket pairMean
  congr 1
  simp only [progression,Finset.mul_sum]
  rw [Finset.sum_comm (s := b.mods N)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [b.expand (reflect_center hm),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  split <;> simp [mul_comm]

def intersections (N l q : ℕ) : ℕ :=
  ((center N).filter fun m => l ∣ m ∧ q ∣ N-m).card

theorem inter_coprime {N l q : ℕ} (h : 0 < intersections N l q) : l.Coprime q := by
  obtain ⟨m,hm⟩ := Finset.card_pos.mp h
  obtain ⟨hc,hl,hq⟩ := Finset.mem_filter.mp hm
  have ht := mem_center.mp hc
  have hv : m.Coprime (N-m) := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpy
    have hd := Nat.dvd_add hpm hpy
    rw [Nat.add_sub_of_le ht.1.le] at hd
    exact hp.not_dvd_one (ht.2.2.2.symm.gcd_eq_one ▸ Nat.dvd_gcd hd hpm)
  exact (hv.of_dvd_left hl).of_dvd_right hq

theorem prog_product (a : Band) (N q : ℕ) :
    progression a.weight N q =
      ∑ l ∈ a.mods N, a.cf N l * (intersections N l q : ℝ) := by
  unfold progression
  trans ∑ m ∈ center N, ∑ l ∈ a.mods N, if l ∣ m ∧ q ∣ N-m then a.cf N l else 0
  · refine Finset.sum_congr rfl fun m hm => ?_
    by_cases h : q ∣ N-m
    · simp [h,a.expand hm]
    · simp [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem by_pair (a b : Band) (N : ℕ) :
    bracket a.weight b.weight N =
      (∑ q ∈ b.mods N, b.cf N q *
        ∑ l ∈ a.mods N, a.cf N l * (intersections N l q : ℝ)) / H N := by
  rw [by_modulus]
  simp_rw [prog_product]

end SpectralChen.Matrix
end
end


/- MellinExpansion.lean -/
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


/- MellinCoefficient.lean -/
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


/- MellinExhaust.lean -/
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
