import Conjectures.Legendre.RichertWeightFloor.Weight
import Conjectures.Legendre.RichertWeightFloor.BilinearScales
import Conjectures.Legendre.RichertWeightFloor.SharpTransfer
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.LinearSieveSmall

section PrimeCorePart

open Finset

namespace LegendreFloor.Sieve
noncomputable section

def band (n : ℕ) (a b : ℝ) : Finset ℕ := (Ico ⌈X n ^ a⌉₊ ⌈X n ^ b⌉₊).filter Nat.Prime

def markBox (s : Finset ℕ) (w : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ∈ s ∧ d.Prime then w d else 0, by simp [Nat.not_prime_zero]⟩

theorem markBox_apply (s : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) :
    markBox s w d = if d ∈ s ∧ d.Prime then w d else 0 := rfl

theorem markBox_band (n : ℕ) (a b : ℝ) (w : ℕ → ℝ) (d : ℕ) :
    markBox (band n a b) w d = if d ∈ band n a b then w d else 0 := by
  rw [markBox_apply]
  by_cases h : d ∈ band n a b
  · simp only [h, (mem_filter.mp h).2, and_self, ite_true]
  · simp [h]

end
end LegendreFloor.Sieve

end PrimeCorePart

section SieveCoverPart

open Finset Filter Dyadic2k.RI

namespace LegendreFloor.Sieve
noncomputable section

abbrev AF := ArithmeticFunction ℝ
abbrev Range := ℝ × ℝ

def Expo (τ μ ν : ℝ) : Prop :=
  μ ≤ 1/2 - τ ∧ ν ≤ 22/100 - τ ∧
    (ν ≤ 1/6 - τ ∨ μ + 2 * ν ≤ 3/4 - τ ∨
      ∃ r : ℕ, (r = 4 ∨ r = 5) ∧ Bilinear.GoodOrder τ μ ν r)

def Between (I : Range) (x : ℝ) : Prop :=
  I.1 ≤ x ∧ x ≤ I.2

def total {ι : Type} (I : ι → Range) (s : Finset ι) : Range :=
  (∑ i ∈ s, (I i).1, ∑ i ∈ s, (I i).2)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def SplitAt (τ : ℝ) (I : ι → Range) (r : ℝ) (s : Finset ι) (left : Bool) : Prop :=
  ∀ μ ν : ℝ, Between (total I s) μ → Between (total I sᶜ) ν →
    Expo τ (μ + if left then r else 0) (ν + if left then 0 else r)

def Cover (τ : ℝ) (I : ι → Range) (R : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r ≤ R → ∃ s : Finset ι, ∃ left : Bool, SplitAt τ I r s left

def size (n m : ℕ) : ℝ := Real.log m / Real.log (X n)

def Located (n : ℕ) (I : Range) (f : AF) : Prop :=
  ∀ m, f m ≠ 0 → Between I (size n m)

def UnitCoeff (f : AF) : Prop := ∀ d, |f d| ≤ 1

def DivBound (f : AF) (J : ℕ) : Prop :=
  ∀ d, |f d| ≤ (d.divisors.card : ℝ) ^ J

def residue (n : ℕ) (f : AF) : ℝ :=
  ∑ d ∈ Ioc 0 (edge n), f d * sharpRem n d

def PairEstimate (n : ℕ) (τ : ℝ) (J : ℕ) (C : ℝ) : Prop :=
  ∀ f g : AF, DivBound f J → DivBound g J →
    (∀ m k : ℕ, f m ≠ 0 → g k ≠ 0 → Bilinear.Good τ (X n) m k) →
    |residue n (f * g)| ≤ C

lemma size_mul {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (n : ℕ) :
    size n (m * k) = size n m + size n k := by
  simp only [size, Nat.cast_mul, Real.log_mul (by exact_mod_cast hm : (m : ℝ) ≠ 0)
    (by exact_mod_cast hk : (k : ℝ) ≠ 0), add_div]

lemma x_gt {n : ℕ} (hn : 2 ≤ n) : 1 < X n := by
  unfold X
  exact one_lt_pow₀ (by exact_mod_cast (show 1 < n by omega)) (by decide)

lemma size_nonneg {n : ℕ} (hn : 2 ≤ n) (m : ℕ) : 0 ≤ size n m :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg (x_gt hn).le)

lemma x_size {n m : ℕ} (hn : 2 ≤ n) (hm : m ≠ 0) : (m : ℝ) = X n ^ size n m := by
  rw [size, Real.rpow_def_of_pos (by linarith [x_gt hn] : 0 < X n),
    mul_div_cancel₀ _ (Real.log_pos (x_gt hn)).ne', Real.exp_log (by positivity)]

lemma Expo.good {n m k : ℕ} {τ : ℝ} (hn : 2 ≤ n) (hm : m ≠ 0) (hk : k ≠ 0)
    (h : Expo τ (size n m) (size n k)) : Bilinear.Good τ (X n) m k :=
  ⟨size n m, size n k, x_size hn hm, x_size hn hk,
    size_nonneg hn _, size_nonneg hn _, h⟩

lemma index_ne_zero {f : AF} {d : ℕ} (hd : f d ≠ 0) : d ≠ 0 := by
  rintro rfl
  simp at hd

lemma factors_of_mul_ne {f g : AF} {d : ℕ} (hd : (f * g) d ≠ 0) :
    ∃ a b, a * b = d ∧ f a ≠ 0 ∧ g b ≠ 0 := by
  rw [convolution_apply] at hd
  obtain ⟨a,ha,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact ⟨a, d/a, Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1,
    left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩

lemma Located.mul {n : ℕ} {I J : Range} {f g : AF} (hf : Located n I f) (hg : Located n J g) :
    Located n (I.1 + J.1, I.2 + J.2) (f * g) := by
  intro d hd
  obtain ⟨a,b,rfl,ha,hb⟩ := factors_of_mul_ne hd
  rw [size_mul (index_ne_zero ha) (index_ne_zero hb)]
  exact ⟨add_le_add (hf _ ha).1 (hg _ hb).1, add_le_add (hf _ ha).2 (hg _ hb).2⟩

omit [Fintype ι] in
lemma located_prod {n : ℕ} {I : ι → Range} {f : ι → AF}
    (hf : ∀ i, Located n (I i) (f i)) (s : Finset ι) :
    Located n (total I s) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    intro d hd
    have hd1 : d = 1 := by
      by_contra hh
      simp [hh] at hd
    simp [hd1, size, Between, total]
  | @insert i s hi ih =>
    rw [prod_insert hi]
    simpa only [total, sum_insert hi] using (hf i).mul ih

omit [Fintype ι] in
lemma divBound_prod {f : ι → AF} (hf : ∀ i, UnitCoeff (f i)) (s : Finset ι) :
    DivBound (∏ i ∈ s, f i) s.card := by
  induction s using Finset.induction_on with
  | empty =>
    intro d
    simp only [prod_empty, ArithmeticFunction.one_apply, card_empty, pow_zero]
    split <;> simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi]
    have h : DivBound (f i) 0 := fun d => by simpa using hf i d
    simpa only [zero_add] using
      (show DivBound (f i * ∏ j ∈ s, f j) (0 + s.card + 1) from
        convolution_abs_le_divisors_pow h ih)

lemma DivBound.mono {f : AF} {J K : ℕ} (h : DivBound f J) (hle : J ≤ K) : DivBound f K := by
  intro d
  by_cases hd : d = 0
  · subst d
    simp
  have hpos : 1 ≤ d.divisors.card :=
    Finset.card_pos.mpr ⟨d, Nat.mem_divisors.mpr ⟨dvd_refl _,hd⟩⟩
  exact (h d).trans (pow_le_pow_right₀ (by exact_mod_cast hpos) hle)

end
end LegendreFloor.Sieve

end SieveCoverPart

section SieveResiduePart

open Finset Filter Dyadic2k.RI

namespace LegendreFloor.Sieve
noncomputable section

lemma sum_apply {α : Type} (s : Finset α) (f : α → AF) (d : ℕ) :
    (∑ i ∈ s, f i) d = ∑ i ∈ s, f i d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [sum_insert hi, ih]

lemma residue_sum {α : Type} (n : ℕ) (s : Finset α) (f : α → AF) :
    residue n (∑ i ∈ s, f i) = ∑ i ∈ s, residue n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, ← ih]
    simp [residue, add_mul, Finset.sum_add_distrib]

lemma residue_decompose {α : Type} [Fintype α] [DecidableEq α] (n : ℕ) (w : ℕ → α)
    (f g : AF) (C : ℝ)
    (h : ∀ i : α, ∀ u : AF, (∀ d, |u d| ≤ |g d|) → (∀ d, u d ≠ 0 → w d = i) →
      |residue n (f * u)| ≤ C) :
    |residue n (f * g)| ≤ Fintype.card α * C := by
  let pieces (i : α) : AF := ⟨fun d => if w d = i then g d else 0, by simp⟩
  have hap (i : α) (d : ℕ) : pieces i d = if w d = i then g d else 0 := rfl
  have hsum : ∑ i, pieces i = g := by
    ext d
    rw [sum_apply, Finset.sum_eq_single (w d)]
    · simp [hap]
    · intro i _ hne
      have hz : pieces i d = 0 := by simp [hap, Ne.symm hne]
      exact hz
    · simp
  rw [← hsum, Finset.mul_sum, residue_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i, |residue n (f * pieces i)| ≤ C := by
    intro i
    apply h i
    · intro d
      rw [hap]
      split
      · exact le_rfl
      · simp
    · intro d hne
      by_contra hbad
      exact hne (by simp [hap, hbad])
  exact (Finset.sum_le_sum fun i _ => this i).trans (by simp)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma small_product_bound (f : ι → AF) (s : Finset ι)
    (hf : ∀ i, UnitCoeff (f i)) {u : AF} {J : ℕ} (hu : DivBound u J) :
    DivBound ((∏ i ∈ s, f i) * u) (Fintype.card ι + J + 1) :=
  DivBound.mono (show DivBound _ (s.card + J + 1) from
    convolution_abs_le_divisors_pow (divBound_prod hf s) hu) (by
      have := s.card_le_univ
      omega)

lemma split_product_bound {n : ℕ} (hn : 2 ≤ n) {τ C : ℝ} {J : ℕ}
    (hpair : PairEstimate n τ (Fintype.card ι + J + 1) C)
    {I : ι → Range} {f : ι → AF} (hf : ∀ i, UnitCoeff (f i))
    (hI : ∀ i, Located n (I i) (f i))
    (s : Finset ι) (side : Bool) {u : AF} (hu : DivBound u J)
    (hsplit : ∀ d, u d ≠ 0 → SplitAt τ I (size n d) s side) :
    |residue n ((∏ i, f i) * u)| ≤ C := by
  let F := ∏ i ∈ s, f i
  let G := ∏ i ∈ sᶜ, f i
  have hF : DivBound F (Fintype.card ι + J + 1) :=
    (divBound_prod hf s).mono (by have := s.card_le_univ; omega)
  have hG : DivBound G (Fintype.card ι + J + 1) :=
    (divBound_prod hf (sᶜ)).mono (by have := (sᶜ).card_le_univ; omega)
  have hprod : (∏ i, f i) = F * G := (Finset.prod_mul_prod_compl s f).symm
  rw [hprod]
  cases side with
  | false =>
    rw [mul_assoc]
    apply hpair F (G * u) hF (small_product_bound f _ hf hu)
    intro m k hm hk
    apply Expo.good hn (index_ne_zero hm) (index_ne_zero hk)
    obtain ⟨b,d,rfl,hb,hd⟩ := factors_of_mul_ne hk
    rw [size_mul (index_ne_zero hb) (index_ne_zero hd)]
    simpa using hsplit d hd (size n m) (size n b) (located_prod hI s m hm)
      (located_prod hI sᶜ b hb)
  | true =>
    rw [mul_right_comm F G u]
    apply hpair (F * u) G (small_product_bound f _ hf hu) hG
    intro m k hm hk
    apply Expo.good hn (index_ne_zero hm) (index_ne_zero hk)
    obtain ⟨a,d,rfl,ha,hd⟩ := factors_of_mul_ne hm
    rw [size_mul (index_ne_zero ha) (index_ne_zero hd)]
    simpa using hsplit d hd (size n a) (size n k) (located_prod hI s a ha)
      (located_prod hI sᶜ k hk)

def splitCost (ι : Type) [Fintype ι] : ℝ := Fintype.card (Finset ι × Bool)

/-- A whole last divisor can be assigned to either column. Its exact log
size determines the choice, independently of all prime markers. -/
theorem Cover.residue_bound {n : ℕ} (hn : 2 ≤ n) {τ C R : ℝ} {J : ℕ}
    {I : ι → Range} (hcover : Cover τ I R)
    (hpair : PairEstimate n τ (Fintype.card ι + J + 1) C)
    (f : ι → AF) (hf : ∀ i, UnitCoeff (f i)) (hI : ∀ i, Located n (I i) (f i))
    (g : AF) (hg : DivBound g J) (hcut : ∀ d, g d ≠ 0 → size n d ≤ R) :
    |residue n ((∏ i, f i) * g)| ≤ splitCost ι * C := by
  classical
  have hchoose : ∀ d, ∃ t : Finset ι × Bool,
      g d ≠ 0 → SplitAt τ I (size n d) t.1 t.2 := by
    intro d
    by_cases hd : g d ≠ 0
    · obtain ⟨s,b,h⟩ := hcover _ (size_nonneg hn d) (hcut d hd)
      exact ⟨(s,b),fun _ => h⟩
    · exact ⟨(∅,false),fun h => (hd h).elim⟩
  choose w hw using hchoose
  apply residue_decompose n w
  rintro ⟨s,b⟩ u hu htag
  apply split_product_bound hn hpair hf hI s b (fun d => (hu d).trans (hg d))
  intro d hd
  have hg0 : g d ≠ 0 := by
    intro hz
    have hu' := hu d
    rw [hz, abs_zero] at hu'
    exact hd (abs_nonpos_iff.mp hu')
  have hh := hw d hg0
  rw [htag d hd] at hh
  exact hh

end
end LegendreFloor.Sieve

end SieveResiduePart

section SieveWindowPart

open Finset Filter IwaniecLaborde Dyadic2k.RI

namespace LegendreFloor.Sieve
noncomputable section

def Clear (z : ℕ) (f : AF) : Prop := ∀ d, f d ≠ 0 → Nat.Coprime d (IwaniecLaborde.primorial z)
def Positive (f : AF) : Prop := ∀ d, 0 ≤ f d
def Short (n : ℕ) (f : AF) : Prop := ∀ d, edge n < d → f d = 0
def mass (n : ℕ) (f : AF) : ℝ := natDivMass (edge n) f
def sieveCond (z : ℕ) : AF :=
  ⟨fun m => if m ≠ 0 ∧ Nat.Coprime m (IwaniecLaborde.primorial z) then 1 else 0,
    by simp⟩
def sift (n z : ℕ) (f : AF) : ℝ := ∑ m ∈ window n, (f * sieveCond z) m

variable {m n z : ℕ} {f g : AF}

lemma clear_one (z : ℕ) : Clear z 1 := by
  intro d hd
  by_cases h : d = 1
  · simp [h]
  · exact (hd (ArithmeticFunction.one_apply_ne h)).elim

lemma Clear.mono {w : ℕ} (hf : Clear z f) (hw : w ≤ z) : Clear w f := by
  intro d hd
  apply coprime_primorial_iff.mpr
  intro p hp hpd
  exact hw.trans ((coprime_primorial_iff.mp (hf d hd)) p hp hpd)

lemma Clear.mul (hf : Clear z f) (hg : Clear z g) : Clear z (f*g) := by
  intro d hd
  obtain ⟨a,b,rfl,ha,hb⟩ := factors_of_mul_ne hd
  exact Nat.coprime_mul_iff_left.mpr ⟨hf _ ha,hg _ hb⟩

lemma Clear.coprime (hf : Clear z f)
    (hg : HasPrimeSupport ((Finset.range z).filter Nat.Prime) g) :
    ∀ a b, f a ≠ 0 → g b ≠ 0 → a.Coprime b := by
  intro a b ha hb
  refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
  have hp' := mem_range.mp (mem_filter.mp
    (hg b hb (Nat.mem_primeFactors.mpr ⟨hp,hpb,index_ne_zero hb⟩))).1
  exact (not_lt_of_ge ((coprime_primorial_iff.mp (hf _ ha)) p hp hpa)) hp'

lemma Positive.mul (hf : Positive f) (hg : Positive g) : Positive (f*g) := by
  intro d
  rw [convolution_apply]
  exact sum_nonneg fun a _ => mul_nonneg (hf a) (hg _)

lemma Positive.divisor (hf : Positive f) (m : ℕ) : 0 ≤ divisorSum f m :=
  sum_nonneg fun d _ => hf d

lemma Positive.mass_nonneg (hf : Positive f) (n : ℕ) : 0 ≤ mass n f := by
  unfold mass natDivMass
  exact sum_nonneg fun d _ => div_nonneg (hf d) (Nat.cast_nonneg _)

lemma sieveCond_apply (hm : m ≠ 0) :
    sieveCond z m = if m.Coprime (IwaniecLaborde.primorial z) then 1 else 0 := by
  simp [sieveCond, hm]

lemma div_nonzero {d : ℕ} (hd : d ∈ m.divisors) : m/d ≠ 0 :=
  right_ne_zero_of_mul (by rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]; exact (Nat.mem_divisors.mp hd).2 : d*(m/d) ≠ 0)

lemma sift_of_clear (hf : Clear z f) (n : ℕ) :
    sift n z f = ∑ m ∈ window n,
      divisorSum f m * (if Nat.Coprime m (IwaniecLaborde.primorial z) then 1 else 0 : ℝ) := by
  apply sum_congr rfl
  intro m hm
  rw [convolution_apply, divisorSum, Finset.sum_mul]
  apply sum_congr rfl
  intro d hd
  by_cases hfd : f d = 0
  · simp [hfd]
  have he : m.Coprime (IwaniecLaborde.primorial z) ↔ (m/d).Coprime (IwaniecLaborde.primorial z) := by
    conv_lhs => rw [← Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    rw [Nat.coprime_mul_iff_left, and_iff_right (hf d hfd)]
  simp only [sieveCond_apply (div_nonzero hd), he]

lemma Positive.sift_nonneg (hf : Positive f) (n z : ℕ) : 0 ≤ sift n z f := by
  have hg : Positive (sieveCond z) := by
    intro m
    simp only [sieveCond, ArithmeticFunction.coe_mk]
    split <;> norm_num
  exact sum_nonneg fun m _ => hf.mul hg m

lemma Positive.antitone (hf : Positive f) {w : ℕ} (h : w ≤ z) (n : ℕ) :
    sift n z f ≤ sift n w f := by
  apply Finset.sum_le_sum
  intro m _
  rw [convolution_apply, convolution_apply]
  apply Finset.sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_left _ (hf d)
  rw [sieveCond_apply (div_nonzero hd), sieveCond_apply (div_nonzero hd)]
  have hcop : Nat.Coprime (m/d) (IwaniecLaborde.primorial z) →
      Nat.Coprime (m/d) (IwaniecLaborde.primorial w) :=
    fun hm => coprime_primorial_iff.mpr fun p hp hpm =>
      h.trans (coprime_primorial_iff.mp hm p hp hpm)
  split_ifs <;> norm_num
  tauto

lemma short_of_size (hn : 2 ≤ n) (hf : ∀ m, f m ≠ 0 → size n m ≤ 1) :
    Short n f := by
  intro d hd
  by_contra h
  have hd' : (d : ℝ) ≤ X n := by
    calc
      (d : ℝ) = X n ^ size n d := x_size hn (index_ne_zero h)
      _ ≤ X n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (x_gt hn).le (hf _ h)
      _ = X n := Real.rpow_one _
  have : d ≤ n^2 := by unfold X at hd'; exact_mod_cast hd'
  unfold edge at hd
  omega

lemma mass_mul (hf : Short n f) (hg : Short n g) (hfg : Short n (f*g)) :
    mass n (f*g) = mass n f * mass n g := by
  have hx := natDivMass_convolution (D := (edge n)*(edge n)) le_rfl hf hg
  have he : edge n ≤ edge n * edge n := by nlinarith [Nat.mul_le_mul_left (edge n) (Nat.zero_le (edge n))]
  rwa [natDivMass_eq_of_support he _ hfg] at hx

lemma sum_window (hf : Short n f) :
    ∑ m ∈ window n, divisorSum f m = 2 * n * mass n f + residue n f := by
  have hw : ∑ m ∈ Icc 1 (edge n), box n m * divisorSum f m =
      ∑ m ∈ window n, divisorSum f m := by
    simp_rw [box_nat, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have he : (Icc 1 (edge n)).filter (fun m => m ∈ window n) = window n := by
      ext m
      simp only [window, mem_filter, mem_Ioc, mem_Icc, edge]
      omega
    rw [he]
  have hx := sum_weight_mul_divisorSum_eq_main_add_rem (box n) (edge n)
    (edge n) (2 * n) f hf
  rw [hw] at hx
  simpa only [mass, residue, sharpRem_eq_remA] using hx

lemma window_ne_zero (hm : m ∈ window n) : m ≠ 0 :=
  (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1).ne'

lemma divisorSum_mul (f g : AF) (m : ℕ) :
    divisorSum (f*g : AF) m = ∑ d ∈ m.divisors, f d * divisorSum g (m/d) := by
  unfold divisorSum
  rw [← ArithmeticFunction.coe_mul_zeta_apply, mul_assoc, convolution_apply]
  simp_rw [ArithmeticFunction.coe_mul_zeta_apply]

lemma sieve_upper (hp : Positive f)
    (hfS : Short n f) (hgS : Short n g) (hfg : Short n (f*g))
    (hu : ∀ m, m ≠ 0 → (if Nat.Coprime m (IwaniecLaborde.primorial z) then 1 else 0 : ℝ) ≤ divisorSum g m) :
    sift n z f ≤ 2 * n * (mass n f * mass n g) + residue n (f*g) := by
  rw [← mass_mul hfS hgS hfg, ← sum_window hfg]
  apply sum_le_sum
  intro m hm
  rw [convolution_apply, divisorSum_mul]
  apply sum_le_sum
  intro d hd
  rw [sieveCond_apply (div_nonzero hd)]
  exact mul_le_mul_of_nonneg_left (hu _ (div_nonzero hd)) (hp d)

lemma sieve_lower (hp : Positive f)
    (hfS : Short n f) (hgS : Short n g) (hfg : Short n (f*g))
    (hl : ∀ m, m ≠ 0 → divisorSum g m ≤ (if Nat.Coprime m (IwaniecLaborde.primorial z) then 1 else 0 : ℝ)) :
    2 * n * (mass n f * mass n g) + residue n (f*g) ≤ sift n z f := by
  rw [← mass_mul hfS hgS hfg, ← sum_window hfg]
  apply sum_le_sum
  intro m hm
  rw [convolution_apply, divisorSum_mul]
  apply sum_le_sum
  intro d hd
  rw [sieveCond_apply (div_nonzero hd)]
  exact mul_le_mul_of_nonneg_left (hl _ (div_nonzero hd)) (hp d)

end
end LegendreFloor.Sieve

end SieveWindowPart

section SieveBuchstabPart

open Finset Filter IwaniecLaborde Dyadic2k.RI

namespace LegendreFloor.Sieve
noncomputable section

def atom (p : ℕ) : AF := markBox {p} (fun _ => 1)

lemma atom_apply (p d : ℕ) : atom p d = if d = p ∧ d.Prime then 1 else 0 := by
  simp [atom, markBox_apply]

lemma atom_pos (p : ℕ) : Positive (atom p) := by
  intro d
  rw [atom_apply]
  split <;> norm_num

lemma sieve_step (p : ℕ) :
    sieveCond p = sieveCond (p+1) + atom p * sieveCond p := by
  ext m
  by_cases hm : m = 0
  · simp [hm]
  have hs : m.Coprime (IwaniecLaborde.primorial (p+1)) ↔
      m.Coprime (IwaniecLaborde.primorial p) ∧ ¬(p.Prime ∧ p ∣ m) := by
    simp only [coprime_primorial_iff]
    constructor
    · intro h
      exact ⟨fun q hq hqm => le_trans (by omega) (h q hq hqm),
        fun hp => (Nat.not_succ_le_self _) (h p hp.1 hp.2)⟩
    · rintro ⟨h, h'⟩ q hq hqm
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (h _ hq hqm) (by
        rintro rfl
        exact h' ⟨hq,hqm⟩))
  rw [add_apply, convolution_apply,
    sieveCond_apply hm, sieveCond_apply hm]
  by_cases hp : p.Prime ∧ p ∣ m
  · have hpC : p.Coprime (IwaniecLaborde.primorial p) :=
      coprime_primorial_iff.mpr fun q hq hqp => le_of_eq
        ((Nat.prime_dvd_prime_iff_eq hq hp.1).mp hqp).symm
    have he : m.Coprime (IwaniecLaborde.primorial p) ↔
        (m/p).Coprime (IwaniecLaborde.primorial p) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hp.2]
      rw [Nat.coprime_mul_iff_left, and_iff_right hpC]
    have hd := Nat.mem_divisors.mpr ⟨hp.2, hm⟩
    rw [Finset.sum_eq_single_of_mem p hd]
    · simp [hs, hp, atom_apply, he, sieveCond_apply (div_nonzero hd)]
    · intro d _ hne
      simp [atom_apply, hne]
  · rw [Finset.sum_eq_zero]
    · simp [hs, hp]
    · intro d hd
      have h : ¬(d = p ∧ d.Prime) := by
        rintro ⟨rfl,hq⟩
        exact hp ⟨hq,(Nat.mem_divisors.mp hd).1⟩
      simp [atom_apply, h]

lemma sift_add (n z : ℕ) (f g : AF) : sift n z (f+g) = sift n z f + sift n z g := by
  simp only [sift, add_mul, add_apply, sum_add_distrib]

lemma sift_step (n p : ℕ) (f : AF) :
    sift n p f = sift n (p+1) f + sift n p (f * atom p) := by
  unfold sift
  conv_lhs => rw [sieve_step, mul_add, ← mul_assoc]
  simp only [add_apply, sum_add_distrib]

lemma sift_atom_sum (n z : ℕ) (f : AF) (s : Finset ℕ) :
    ∑ p ∈ s, sift n z (f * atom p) = sift n z (f * markBox s (fun _ => 1)) := by
  have he : markBox s (fun _ => 1) = ∑ p ∈ s, atom p := by
    ext d
    rw [sum_apply]
    by_cases h : d ∈ s
    · rw [sum_eq_single_of_mem d h]
      · simp [markBox_apply, atom_apply, h]
      · intro p _ hp
        simp [atom_apply, Ne.symm hp]
    · rw [sum_eq_zero]
      · simp [markBox_apply, h]
      · intro p hp
        have hne : d ≠ p := by rintro rfl; exact h hp
        simp [atom_apply, hne]
  unfold sift
  rw [he, mul_sum, Finset.sum_mul]
  simp only [sum_apply]
  rw [sum_comm]

lemma sift_buchstab (n : ℕ) (f : AF) {u v : ℕ} (huv : u ≤ v) :
    sift n u f = sift n v f + ∑ p ∈ Ico u v, sift n p (f * atom p) := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ w hw ih =>
    have hE : Ico u (w+1) = insert w (Ico u w) := by
      ext d
      simp only [mem_Ico, mem_insert]
      omega
    rw [ih, hE, sum_insert (by simp), sift_step n w f, add_assoc]

lemma sift_bracket (n : ℕ) {f : AF} (hf : Positive f) {u v : ℕ} (huv : u ≤ v) :
    let g := markBox (Ico u v) (fun _ => 1)
    sift n v (f * g) ≤ sift n u f - sift n v f ∧
    sift n u f - sift n v f ≤ sift n u (f * g) := by
  dsimp only
  rw [sift_buchstab n f huv, add_sub_cancel_left,
    ← sift_atom_sum, ← sift_atom_sum]
  constructor
  · exact sum_le_sum fun p hp =>
      (hf.mul (atom_pos p)).antitone (mem_Ico.mp hp).2.le n
  · exact sum_le_sum fun p hp =>
      (hf.mul (atom_pos p)).antitone (mem_Ico.mp hp).1 n

lemma sift_bracket_band {n : ℕ} (hn : 2 ≤ n) {f : AF} (hf : Positive f)
    {a b : ℝ} (hab : a ≤ b) :
    let g := markBox (band n a b) (fun _ => 1)
    let U := ⌈X n ^ a⌉₊
    let V := ⌈X n ^ b⌉₊
    sift n V (f * g) ≤ sift n U f - sift n V f ∧
    sift n U f - sift n V f ≤ sift n U (f * g) := by
  dsimp only
  have he : markBox (band n a b) (fun _ => 1) =
      markBox (Ico ⌈X n ^ a⌉₊ ⌈X n ^ b⌉₊) (fun _ => 1) := by
    ext d
    simp [band, markBox_apply]
  rw [he]
  exact sift_bracket n hf (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le
    (x_gt hn).le hab))

end
end LegendreFloor.Sieve

end SieveBuchstabPart

section SieveLocalPart

open Finset Filter
open scoped Topology

namespace LegendreFloor.Sieve
noncomputable section

variable {ι : Type} [Fintype ι]

def ballBox (P : ι → ℝ) (δ : ℝ) (i : ι) : Range := (P i - δ, P i + δ)

abbrev Family (ι : Type) := ℕ → ι → AF

/-- The coefficients are chosen separately for each fixed collection of
intervals. Every sufficiently large n is allowed to use different weights. -/
def Regular (P : ι → ℝ) (δ : ℝ) (f : Family ι) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    (∀ i, Positive (f n i) ∧ UnitCoeff (f n i) ∧ Located n (ballBox P δ i) (f n i)) ∧
      c ≤ ∏ i, mass n (f n i)

def score (n : ℕ) (f : ι → AF) (a : ℝ) : ℝ :=
  L n * sift n ⌈X n ^ a⌉₊ (∏ i, f i) / (2 * n * ∏ i, mass n (f i))

/-- Signed upper estimate, uniformly local in the preceding factor and sieve exponents.
Use σ = 1 at an upper node and σ = -1 at a lower node. -/
def Bound (P : ι → ℝ) (z σ B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ f : Family ι, Regular P δ f →
    ∀ a : ℝ, |a - z| < δ →
      ∀ᶠ n : ℕ in atTop, σ * score n (f n) a ≤ B + ε

variable {P : ι → ℝ} {δ ρ z σ B C : ℝ} {f : Family ι}

lemma Regular.mono (hf : Regular P δ f) (hd : δ ≤ ρ) : Regular P ρ f := by
  obtain ⟨c,hc,hf⟩ := hf
  refine ⟨c,hc,?_⟩
  filter_upwards [hf] with n hn
  refine ⟨fun i => ⟨(hn.1 i).1,(hn.1 i).2.1,?_⟩,hn.2⟩
  intro d h
  have hh := (hn.1 i).2.2 d h
  simp only [Between, ballBox] at hh ⊢
  constructor <;> linarith

lemma Bound.mono (h : Bound P z σ B) (hle : B ≤ C) : Bound P z σ C := by
  intro ε hε
  obtain ⟨ρ,hρ,hr⟩ := h ε hε
  refine ⟨ρ,hρ,fun f hf a ha => ?_⟩
  filter_upwards [hr f hf a ha] with n hn
  exact hn.trans (add_le_add_left hle ε)

def addPrime (P : ι → ℝ) (t : ℝ) : Option ι → ℝ
  | none => t
  | some i => P i

def addBand (f : Family ι) (u v : ℝ) : Family (Option ι) := fun n i => match i with
  | none => markBox (band n u v) (fun _ => 1)
  | some j => f n j

end
end LegendreFloor.Sieve

end SieveLocalPart

section SieveProductPart

open Finset IwaniecLaborde

namespace LegendreFloor.Sieve

noncomputable section

theorem positive_prod {ι : Type} [Fintype ι] {f : ι → AF}
    (hf : ∀ i, Positive (f i)) : Positive (∏ i, f i) := by
  classical
  have h (s : Finset ι) : Positive (∏ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty =>
      intro d
      simp only [Finset.prod_empty, ArithmeticFunction.one_apply]
      split <;> norm_num
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (hf i).mul ih
  exact h Finset.univ

theorem mass_prod {ι : Type} [Fintype ι] {n : ℕ} (hn : 2 ≤ n)
    {U : ι → ℝ} {f : ι → AF} (hU : ∀ i, 0 ≤ U i) (hU1 : ∑ i, U i ≤ 1)
    (hf : ∀ i d, f i d ≠ 0 → size n d ≤ U i) :
    mass n (∏ i, f i) = ∏ i, mass n (f i) := by
  classical
  have hsum (s : Finset ι) : ∑ i ∈ s, U i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => hU i)).trans hU1
  have hs (s : Finset ι) : Short n (∏ i ∈ s, f i) := by
    apply short_of_size hn
    have hloc : ∀ i, Located n (0, U i) (f i) :=
      fun i d hd => ⟨size_nonneg hn d, hf i d hd⟩
    intro d hd
    exact ((located_prod hloc s d hd).2 : size n d ≤ ∑ i ∈ s, U i).trans (hsum s)
  have hone : mass n (1 : AF) = 1 := by
    have hmem : 1 ∈ Finset.Ioc 0 (edge n) := by
      apply Finset.mem_Ioc.mpr
      have he : 1 ≤ edge n := by unfold edge; nlinarith
      exact ⟨by decide, he⟩
    unfold mass natDivMass
    rw [Finset.sum_eq_single 1
      (fun d _ hd => by simp [ArithmeticFunction.one_apply_ne hd])
      (fun h => (h hmem).elim)]
    simp
  have h (s : Finset ι) : mass n (∏ i ∈ s, f i) = ∏ i ∈ s, mass n (f i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using hone
    | @insert i s hi ih =>
      have hins := hs (insert i s)
      rw [Finset.prod_insert hi] at hins
      have hiShort : Short n (f i) := by simpa using hs ({i} : Finset ι)
      rw [Finset.prod_insert hi, Finset.prod_insert hi, mass_mul hiShort (hs s) hins, ih]
  exact h Finset.univ

theorem Cover.sum_le {ι : Type} [Fintype ι] [DecidableEq ι] {I : ι → Range}
    {R τ : ℝ} (hc : Cover τ I R) (hτ : 0 ≤ τ) (hR : 0 ≤ R)
    (hI : ∀ i, (I i).1 ≤ (I i).2) : (∑ i, (I i).2) + R ≤ 1 := by
  obtain ⟨s, left, hs⟩ := hc R hR le_rfl
  have hb (t : Finset ι) : Between (total I t) (∑ i ∈ t, (I i).2) :=
    ⟨Finset.sum_le_sum fun i _ => hI i, le_rfl⟩
  obtain ⟨hl, hr, _⟩ := hs _ _ (hb s) (hb sᶜ)
  rw [← Finset.sum_add_sum_compl s (fun i => (I i).2)]
  cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_zero] at hl hr <;> linarith

end

end LegendreFloor.Sieve

end SieveProductPart
