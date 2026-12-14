import Mathlib

/-!
Finite differences and a positive majorant reduce the comparison of the
two valuation laws to residue-class counts at small moduli. The prime
powers in each simultaneous congruence are combined by the Chinese
remainder theorem, and the local probabilities use the resulting indices.
-/

namespace OgpSjKub
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

def rect (v : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun i => range (v i+1)

lemma in_rect {v a : ι → ℕ} : a ∈ rect v ↔ a ≤ v := by
  simp [rect, Fintype.mem_piFinset, Pi.le_def]

def vol (a : ι → ℕ) : ℝ := ∏ i, ((a i:ℝ)+1)

lemma rect_card (v : ι → ℕ) : ((rect v).card:ℝ) = vol v := by
  simp [vol,rect,Fintype.card_piFinset]

def stepK (a t : ℕ) : ℝ := (if a = t then 1 else 0) - (if a = t+1 then 1 else 0)

lemma step_cum (v t : ℕ) : (∑ a ∈ range (v+1), stepK a t) = if t = v then 1 else 0 := by
  simp only [stepK,sum_sub_distrib,sum_ite_eq',mem_range]
  split_ifs <;> norm_num <;> omega

def coef (T : Finset (ι → ℕ)) (a : ι → ℕ) : ℝ :=
  ∑ t ∈ T, ∏ i, stepK (a i) (t i)

theorem inversion (T : Finset (ι → ℕ)) (v : ι → ℕ) :
    ∑ a ∈ rect v, coef T a = if v ∈ T then 1 else 0 := by
  unfold coef
  rw [sum_comm]
  have h (t : ι → ℕ) :
      (∑ a ∈ rect v, ∏ i, stepK (a i) (t i)) = if t = v then (1:ℝ) else 0 := by
    rw [rect,← prod_univ_sum (fun i => range (v i+1)) (fun i a => stepK a (t i))]
    simp_rw [step_cum]
    split_ifs with he
    · subst t;simp
    · have hw : ∃ i, t i ≠ v i := by by_contra! hf;exact he (funext hf)
      obtain ⟨i,hi⟩ := hw
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp_rw [h]
  rw [sum_ite_eq']

theorem coef_bound (T : Finset (ι → ℕ)) {a v : ι → ℕ} (h : a ≤ v) : |coef T a| ≤ vol v := by
  have hr : coef T a = ∑ t ∈ (rect v).filter (· ∈ T), ∏ i, stepK (a i) (t i) := by
    symm
    refine sum_subset (fun t ht => (mem_filter.mp ht).2) ?_
    intro t ht hno
    have hn : ¬ t ≤ v := fun hl => hno (mem_filter.mpr ⟨in_rect.mpr hl,ht⟩)
    have hn' : ∃ i, v i < t i := by simpa [Pi.le_def] using hn
    obtain ⟨i,hi⟩ := hn'
    apply prod_eq_zero (mem_univ i)
    have hai := lt_of_le_of_lt (show a i ≤ v i from h i) hi
    simp [stepK,hai.ne,(lt_trans hai (Nat.lt_succ_self _)).ne]
  rw [hr,← rect_card]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∀ t : ι → ℕ, |∏ i, stepK (a i) (t i)| ≤ 1 := by
    intro t
    rw [abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (g := fun _ => (1:ℝ)) ?_).trans_eq (by simp)
    intro i _
    unfold stepK
    split_ifs <;> norm_num
  refine (sum_le_sum (fun t _ => hle t)).trans ?_
  simpa using (show (((rect v).filter (· ∈ T)).card:ℝ) ≤ (rect v).card by
    exact_mod_cast card_filter_le (rect v) (· ∈ T))

end
end OgpSjKub

namespace OgpSjKub
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

def deg (a : ι → ℕ) : ℕ := ∑ i, a i

lemma raise_to {a v : ι → ℕ} (hav : a ≤ v) {k : ℕ} (ha : deg a ≤ k) (hv : k ≤ deg v) :
    ∃ w : ι → ℕ, a ≤ w ∧ w ≤ v ∧ deg w = k := by
  induction k,ha using Nat.le_induction with
  | base => exact ⟨a,le_rfl,hav,rfl⟩
  | succ k _ ih =>
    obtain ⟨w,haw,hwv,hw⟩ := ih (by omega)
    have hj : ∃ j, w j < v j := by
      by_contra! hh
      have he : v = w := le_antisymm hh hwv
      rw [he,hw] at hv
      omega
    obtain ⟨j,hj⟩ := hj
    refine ⟨fun i => w i + if i=j then 1 else 0,?_,?_,?_⟩
    · exact fun i => (haw i).trans (Nat.le_add_right _ _)
    · intro i
      by_cases h : i=j
      · subst i; simpa using hj
      · simp [h,hwv i]
    · simp [deg,sum_add_distrib,show ∑ i, w i = k from hw]

def block (ι : Type) [Fintype ι] (k : ℕ) := (rect (fun _ : ι => k)).filter fun a => deg a ≤ k
def shell (ι : Type) [Fintype ι] (k : ℕ) := (block ι k).filter fun a => deg a = k

lemma in_block {k : ℕ} {a : ι → ℕ} : a ∈ block ι k ↔ deg a ≤ k := by
  rw [block,mem_filter,in_rect]
  exact and_iff_right_of_imp fun h i => le_trans (single_le_sum (f := a)
    (fun _ _ => Nat.zero_le _) (mem_univ i)) h

lemma in_shell {k : ℕ} {a : ι → ℕ} : a ∈ shell ι k ↔ deg a = k := by
  rw [shell,mem_filter,in_block]
  exact and_iff_right_of_imp fun h => h.le

def active (k : ℕ) (v : ι → ℕ) := (block ι k).filter (· ≤ v)
def fringe (k : ℕ) (v : ι → ℕ) := (shell ι k).filter (· ≤ v)

lemma cover {k : ℕ} {v : ι → ℕ} (hv : k ≤ deg v) :
    active k v ⊆ (fringe k v).biUnion rect := by
  intro a ha
  obtain ⟨hd,hl⟩ := mem_filter.mp ha
  obtain ⟨w,haw,hwv,hw⟩ := raise_to hl (in_block.mp hd) hv
  exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨in_shell.mpr hw,hwv⟩,in_rect.mpr haw⟩

lemma cost (T : Finset (ι → ℕ)) (w : ι → ℕ) :
    ∑ a ∈ rect w, |coef T a| ≤ vol w ^ 2 := by
  refine (sum_le_sum fun a ha => coef_bound T (in_rect.mp ha)).trans ?_
  rw [sum_const,nsmul_eq_mul,rect_card,sq]
  
lemma sum_cover (T U : Finset (ι → ℕ)) :
    ∑ a ∈ U.biUnion rect, |coef T a| ≤ ∑ w ∈ U, ∑ a ∈ rect w, |coef T a| := by
  let S := U.biUnion rect
  let f (a w : ι → ℕ) := if a ∈ rect w then |coef T a| else 0
  refine le_trans (b := ∑ a ∈ S, ∑ w ∈ U, f a w) (sum_le_sum ?_) ?_
  · intro a ha
    obtain ⟨w,hw,hm⟩ := mem_biUnion.mp ha
    have hh := single_le_sum (f := f a) (fun w _ => by unfold f;split <;> positivity) hw
    exact le_trans (by simp [f,hm] : |coef T a| ≤ f a w) hh
  · rw [sum_comm]
    refine sum_le_sum fun w hw => ?_
    have he : S.filter (· ∈ rect w) = rect w := by
      ext a;rw [mem_filter]
      exact and_iff_right_of_imp fun ha => mem_biUnion.mpr ⟨w,hw,ha⟩
    unfold f
    rw [← sum_filter, he]

lemma pointwise (T : Finset (ι → ℕ)) (v : ι → ℕ) (k : ℕ) :
    |(if v ∈ T then (1:ℝ) else 0) - ∑ a ∈ active k v, coef T a| ≤
    ∑ w ∈ fringe k v, (1 + vol w ^ 2) := by
  by_cases hv : k ≤ deg v
  · have hn : (fringe k v).Nonempty := by
      have ha : (fun _ : ι => 0) ≤ v := fun _ => Nat.zero_le _
      obtain ⟨w,_,hwv,hw⟩ := raise_to ha (by simp [deg]) hv
      exact ⟨w,mem_filter.mpr ⟨in_shell.mpr hw,hwv⟩⟩
    rw [sum_add_distrib]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · have hh : (1:ℝ) ≤ (fringe k v).card := by exact_mod_cast card_pos.mpr hn
      rw [sum_const,nsmul_eq_mul,mul_one]
      split_ifs
      · rw [abs_one];exact hh
      · rw [abs_zero];positivity
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (cover hv)
        (fun _ _ _ => abs_nonneg _)).trans ?_)
      exact (sum_cover T _).trans
        (sum_le_sum fun w _ => cost T w)
  · have he : active k v = rect v := by
      ext a
      rw [active,mem_filter,in_block,in_rect]
      exact and_iff_right_of_imp fun h => le_trans (sum_le_sum fun i _ => h i)
        (le_of_lt (lt_of_not_ge hv))
    rw [he,inversion,sub_self,abs_zero]
    exact sum_nonneg fun _ _ => by positivity

end
end OgpSjKub

namespace OgpSjKub
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

abbrev Expect (ι : Type) := ((ι → ℕ) → ℝ) →ₗ[ℝ] ℝ

def above (a v : ι → ℕ) : ℝ := if a ≤ v then 1 else 0
def hit (T : Finset (ι → ℕ)) (v : ι → ℕ) : ℝ := if v ∈ T then 1 else 0
def approxK (T : Finset (ι → ℕ)) (k : ℕ) : (ι → ℕ) → ℝ :=
  ∑ a ∈ block ι k, (coef T a) • above a
def remainderK (ι : Type) [Fintype ι] (k : ℕ) : (ι → ℕ) → ℝ :=
  ∑ a ∈ shell ι k, (1 + vol a ^ 2) • above a

lemma pointK (T : Finset (ι → ℕ)) (k : ℕ) (v : ι → ℕ) :
    |hit T v - approxK T k v| ≤ remainderK ι k v := by
  simpa [hit, active, fringe, sum_filter, approxK, remainderK, sum_apply,
    Pi.smul_apply, smul_eq_mul, above] using pointwise T v k

lemma remK (μ : Expect ι) (hm : Monotone μ) (T : Finset (ι → ℕ)) (k : ℕ) :
    |μ (hit T) - μ (approxK T k)| ≤ ∑ a ∈ shell ι k, (1 + vol a ^ 2) * μ (above a) := by
  have hu : |μ (hit T) - μ (approxK T k)| ≤ μ (remainderK ι k) := by
    rw [← map_sub, abs_le]
    have h1 : -(remainderK ι k) ≤ hit T - approxK T k :=
      fun v => (abs_le.mp (pointK T k v)).1
    have h2 : hit T - approxK T k ≤ remainderK ι k :=
      fun v => (abs_le.mp (pointK T k v)).2
    rw [← map_neg]
    exact ⟨hm h1,hm h2⟩
  simpa [remainderK, map_sum, map_smul] using hu

lemma vol_one (a : ι → ℕ) : 1 ≤ vol a := by
  rw [← rect_card]
  exact_mod_cast card_pos.mpr ⟨a,in_rect.mpr le_rfl⟩

lemma compareK (μ ν : Expect ι) (hm : Monotone μ) (hn : Monotone ν)
    (T : Finset (ι → ℕ)) (k : ℕ) (E : ℝ) (he : 0 ≤ E) (F : (ι → ℕ) → ℝ)
    (hf : ∀ a, 0 ≤ F a) (hu : ∀ a ∈ block ι k, ν (above a) ≤ F a)
    (hd : ∀ a ∈ block ι k, |μ (above a) - ν (above a)| ≤ E * F a) :
    |μ (hit T) - ν (hit T)| ≤
    E * (∑ a ∈ block ι k, vol a ^ 2 * F a) +
    (4+2*E) * (∑ a ∈ shell ι k, vol a ^ 2 * F a) := by
  have h1 : |μ (approxK T k) - ν (approxK T k)| ≤ E * (∑ a ∈ block ι k, vol a ^ 2 * F a) := by
    simp only [approxK,map_sum,map_smul,smul_eq_mul,← sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
    rw [← mul_sub,abs_mul,mul_left_comm E]
    exact mul_le_mul ((coef_bound T (le_refl a)).trans
      (le_self_pow₀ (vol_one a) (by decide))) (hd a ha) (abs_nonneg _) (sq_nonneg _)
  have h2 : |μ (hit T) - μ (approxK T k)| + |ν (hit T) - ν (approxK T k)| ≤
      (4+2*E) * (∑ a ∈ shell ι k, vol a ^ 2 * F a) := by
    refine (add_le_add (remK μ hm T k) (remK ν hn T k)).trans ?_
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro a ha
    have hb := (mem_filter.mp ha).1
    have hmom : μ (above a) + ν (above a) ≤ (2+E)*F a := by
      linarith [(abs_le.mp (hd a hb)).2,hu a hb]
    rw [← mul_add]
    calc
      _ ≤ (1 + vol a ^ 2) * ((2+E)*F a) := mul_le_mul_of_nonneg_left hmom (by positivity)
      _ ≤ (2 * vol a ^ 2) * ((2+E)*F a) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (hf a))
        linarith [one_le_pow₀ (vol_one a) (n := 2)]
      _ = _ := by ring
  have h3 := abs_sub_le (μ (hit T)) (μ (approxK T k)) (ν (hit T))
  have h4 := abs_sub_le (μ (approxK T k)) (ν (approxK T k)) (ν (hit T))
  rw [abs_sub_comm (ν (approxK T k))] at h4
  linarith

end
end OgpSjKub

namespace OgpSjIdeal
noncomputable section
open Finset Real UniqueFactorizationMonoid
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
  [Module.Free ℤ R] [Module.Finite ℤ R]

scoped instance hfq (S : Type) [CommRing S] [IsDomain S] [Module.Finite ℤ S] :
    Ring.HasFiniteQuotients S := Ring.HasFiniteQuotients.of_module_finite ℤ S

def pr (z : R) : Ideal R := Ideal.span {z}
def pf (d : Ideal R) := (normalizedFactors d).toFinset
def om (a : Bool) (d : Ideal R) : ℤ :=
  if a then (normalizedFactors d).card else (pf d).card
def scale (X : ℕ) (A : ℝ) (k : ℕ) := exp (log (X : ℝ) / (A * k))
def limX (X : ℕ) := exp (log (X : ℝ) / 32)
def sm (Y : ℝ) (d : Ideal R) : Prop :=
  d ≠ 0 ∧ ∀ p ∈ pf d, (Ideal.absNorm p : ℝ) ≤ Y
def good (X : ℕ) (Y : ℝ) (k : ℕ) (d e : Ideal R) : Prop :=
  sm Y d ∧ sm Y e ∧ (Ideal.absNorm d : ℝ) * (Ideal.absNorm e : ℝ) ≤ limX X ∧
  (k = 1 ∨ log (X : ℝ) ≤ 64 * (log (Ideal.absNorm d : ℝ) + log (Ideal.absNorm e : ℝ)))
def plate (T : Finset R) (Y : ℝ) (d e : Ideal R) :=
  T.filter fun z => z ∈ d ∧ z+1 ∈ e ∧ ∀ p : Ideal R,
    Prime p → (Ideal.absNorm p : ℝ) ≤ Real.sqrt Y → ¬p ∣ d*e → z ∉ p ∧ z+1 ∉ p
def full (T : Finset R) := T.filter fun z => z ≠ 0 ∧ z+1 ≠ 0

def BoxSpec (T : Finset R) (n X : ℕ) (c : ℝ) (H : ℕ) (b : Module.Basis (Fin n) ℤ R) : Prop :=
  (∀ z ∈ full T, Ideal.absNorm (pr z) ≤ X^H ∧ Ideal.absNorm (pr (z+1)) ≤ X^H) ∧
  (∀ z : R, (∀ i, |b.repr z i| ≤ (X : ℤ)) → z ∈ T) ∧
  ∀ d : Ideal R, d ≠ 0 → Ideal.absNorm d ≤ X → ∀ a : R,
    |((T.filter (fun z => z - a ∈ d)).card : ℝ) -
      (2*(X:ℝ)+1)^n / (Ideal.absNorm d : ℝ)| ≤ c * (Ideal.absNorm d : ℝ) * (X:ℝ)^(n-1)

def atomW (Y : ℝ) (d : Ideal R) : ℝ :=
  1 / (Ideal.absNorm d : ℝ) * exp (log (Ideal.absNorm d : ℝ) / (16 * log Y)) *
    ∏ p ∈ pf d, (1+2/(Ideal.absNorm p : ℝ))

def cut (X : ℕ) (P : Finset (Ideal R)) :=
  P.powerset.filter fun s => (∏ p ∈ s, (Ideal.absNorm p : ℝ)) ≤ limX X

def W (X : ℕ) (P : Finset (Ideal R)) :=
  ∑ s ∈ cut X P, ∏ p ∈ s, 2 / (Ideal.absNorm p : ℝ)

variable (R)
def primes (Y : ℝ) : Finset (Ideal R) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S := R) ⌊Y⌋₊).toFinset).filter Prime
def Z (Y : ℝ) := exp (∑ p ∈ primes R Y, 1 / (Ideal.absNorm p : ℝ))
def Atom (C : ℝ) : Prop :=
  ∀ Y : ℝ, 2 ≤ Y → ∀ S : Finset (Ideal R), (∀ d ∈ S, sm Y d) →
    (∑ d ∈ S, atomW Y d) ≤ C * Z R Y ∧
    ∀ a : Bool, ∀ k : ℤ, (∀ d ∈ S, om a d = k) →
      (∑ d ∈ S, atomW Y d) ≤ C * Z R Y / sqrt (1 + log (log Y))
variable {R}

def Pre (T : Finset R) (X : ℕ) (A : ℝ) (B : ℕ) : Prop :=
  ∀ z ∈ full T, ∃ k : ℕ, 1 ≤ k ∧ 2 ≤ scale X A k ∧
     ∃ d e : Ideal R, good X (scale X A k) k d e ∧ z ∈ plate T (scale X A k) d e ∧
       ∀ a : Bool, |om a (pr z) - om a d| ≤ (B : ℤ) * k ∧
          |om a (pr (z+1)) - om a e| ≤ (B : ℤ) * k

def Bound (T : Finset R) (n X : ℕ) (A K : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → 2 ≤ scale X A k → ∀ d e : Ideal R, good X (scale X A k) k d e →
    ((plate T (scale X A k) d e).card : ℝ) ≤
      K * (X:ℝ)^n * exp (-(k:ℝ)/1024) / (Z R (scale X A k))^2 *
      atomW (scale X A k) d * atomW (scale X A k) e

def finalBound (T : Finset R) (n X : ℕ) (C : ℝ) : Prop :=
  ∀ i j : Bool,
  (∀ a b : ℤ, (((full T).filter (fun z => om i (pr z) = a ∧ om j (pr (z+1)) = b)).card : ℝ) ≤
      C * (X:ℝ)^n / log (log X)) ∧
  ∀ m : ℤ, (((full T).filter (fun z => om j (pr (z+1)) - om i (pr z) = m)).card : ℝ) ≤
      C * (X:ℝ)^n / sqrt (log (log X))
end
end OgpSjIdeal

namespace OgpSjIdeal
noncomputable section
open Finset UniqueFactorizationMonoid
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]

omit [Module.Finite ℤ R] in
lemma pf_mul {d e : Ideal R} (hd : d ≠ 0) (he : e ≠ 0) :
    pf (d * e) = pf d ∪ pf e := by
  rw [pf, pf, pf, normalizedFactors_mul hd he, Multiset.toFinset_add]

omit [Module.Finite ℤ R] in
lemma pf_prime {p : Ideal R} (hp : Prime p) : pf p = {p} := by
  simp [pf, normalizedFactors_irreducible hp.irreducible, normalize_eq]

omit [Module.Finite ℤ R] in
lemma mem_pf {d p : Ideal R} (hd : d ≠ 0) : p ∈ pf d ↔ Prime p ∧ p ∣ d := by
  rw [pf, Multiset.mem_toFinset, UniqueFactorizationMonoid.mem_normalizedFactors_iff hd]

lemma gnorm_pos_iff (p : Ideal R) : 0 < Ideal.absNorm p ↔ p ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.zero_eq_bot]

lemma gnorm_prime_ge_two {p : Ideal R} (hp : Prime p) : 2 ≤ Ideal.absNorm p := by
  have hn := (gnorm_pos_iff p).mpr hp.ne_zero
  have hu : Ideal.absNorm p ≠ 1 := by
    intro h
    have h1 : p = 1 := (Ideal.absNorm_eq_one_iff.mp h).trans Ideal.one_eq_top.symm
    exact hp.not_isUnit (h1 ▸ isUnit_one)
  omega

omit [Module.Finite ℤ R] in
lemma om_mul_coprime (a : Bool) {d e : Ideal R} (hd : d ≠ 0) (he : e ≠ 0)
    (h : IsRelPrime d e) : om a (d * e) = om a d + om a e := by
  have hu := Multiset.disjoint_toFinset.mpr (disjoint_normalizedFactors h)
  cases a
  · simp only [om, pf, Bool.false_eq_true, ite_false, normalizedFactors_mul hd he,
      Multiset.toFinset_add, card_union_of_disjoint hu, Nat.cast_add]
  · simp [om, normalizedFactors_mul hd he]

omit [Module.Finite ℤ R] in
lemma om_prime_pow (a : Bool) {p : Ideal R} (hp : Prime p) (i : ℕ) :
    om a (p ^ i) = ((if a then i else if i = 0 then 0 else 1 : ℕ) : ℤ) := by
  have hf : normalizedFactors (p ^ i) = Multiset.replicate i p := by
    rw [hp.irreducible.normalizedFactors_pow, normalize_eq]
  have ht : (normalizedFactors (p ^ i)).toFinset = if i = 0 then ∅ else {p} := by
    ext q
    rw [hf, Multiset.mem_toFinset, Multiset.mem_replicate]
    split <;> simp_all
  cases a
  · simp only [om, pf, Bool.false_eq_true, ite_false, ht]
    split <;> simp
  · simp [om, hf]

lemma mem_primes {p : Ideal R} {Y : ℝ} : p ∈ primes R Y ↔ Prime p ∧ (Ideal.absNorm p : ℝ) ≤ Y := by
  rw [primes, mem_filter, Set.Finite.mem_toFinset]
  change Ideal.absNorm p ≤ ⌊Y⌋₊ ∧ Prime p ↔ _
  constructor
  · rintro ⟨h,hp⟩
    have hY : 0 ≤ Y := by
      by_contra! hl
      rw [Nat.floor_of_nonpos hl.le] at h
      exact (gnorm_pos_iff p).mpr hp.ne_zero |>.not_ge h
    exact ⟨hp, (Nat.le_floor_iff hY).mp h⟩
  · exact fun h => ⟨Nat.le_floor h.2, h.1⟩

end
end OgpSjIdeal

namespace OgpSjKub
noncomputable section
open Finset UniqueFactorizationMonoid OgpSjIdeal
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R]

def Event (A : Ideal R) (β η : R) (p : Ideal R) (i j : ℕ) : Prop :=
  ∃ u : R, u-β ∈ A ∧ u ∈ p^i ∧ u+η ∈ p^j

def H (A : Ideal R) (β η : R) (p : Ideal R) (i j : ℕ) : ℝ :=
  if Event A β η p i j then
    (Ideal.absNorm A : ℝ)/Ideal.absNorm (A ⊓ (p^(max i j) : Ideal R)) else (0 : ℝ)

def mass (A : Ideal R) (β η : R) (p : Ideal R) (i j : ℕ) : ℝ :=
  H A β η p i j - H A β η p (i+1) j - H A β η p i (j+1) + H A β η p (i+1) (j+1)

def val (A p : Ideal R) : ℕ := (normalizedFactors A).count p

variable {A p : Ideal R} {β η : R} {i j : ℕ}

lemma val_iff (ha : A ≠ 0) (hp : Prime p) (k : ℕ) : k ≤ val A p ↔ A ≤ p^k := by
  rw [← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity,
    emultiplicity_eq_count_normalizedFactors hp.irreducible ha, normalize_eq, val]
  exact_mod_cast Iff.rfl

lemma inf_eq (ha : A ≠ 0) (hp : Prime p) (k : ℕ) :
    A ⊓ p^k = A * p^(k-val A p) := by
  have ha' := (val_iff ha hp _).mp le_rfl
  have hm : A * p^(k-val A p) ≤ A ⊓ p^k := by
    refine le_inf (Ideal.dvd_iff_le.mp (dvd_mul_right _ _)) ?_
    apply Ideal.dvd_iff_le.mp
    have h : p^val A p ∣ A := Ideal.dvd_iff_le.mpr ha'
    exact (pow_dvd_pow p (show k ≤ val A p + (k-val A p) by omega)).trans
      (by rw [pow_add]; exact mul_dvd_mul_right h _)
  refine le_antisymm ?_ hm
  obtain ⟨D,hD⟩ := Ideal.dvd_iff_le.mpr (inf_le_left : A ⊓ p^k ≤ A)
  have h0 : A ⊓ p^k ≠ 0 := by
    intro h
    have hn := mul_ne_zero ha (pow_ne_zero (k-val A p) hp.ne_zero)
    exact hn (le_bot_iff.mp (hm.trans h.le))
  rw [hD] at h0 ⊢
  have hd := right_ne_zero_of_mul h0
  have hle : k ≤ val (A*D) p := (val_iff h0 hp k).mpr (hD ▸ inf_le_right)
  rw [val, normalizedFactors_mul ha hd, Multiset.count_add] at hle
  apply Ideal.dvd_iff_le.mp
  exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr ((val_iff hd hp _).mp (by
    unfold val
    omega)))

omit [IsDedekindDomain R] in
lemma weaken {a b : ℕ} (he : Event A β η p i j) (hi : a ≤ i) (hj : b ≤ j) :
    Event A β η p a b := by
  obtain ⟨u,hu,h1,h2⟩ := he
  exact ⟨u,hu,Ideal.pow_le_pow_right hi h1,Ideal.pow_le_pow_right hj h2⟩

lemma H_nonneg (A : Ideal R) (β η : R) (p : Ideal R) (i j : ℕ) :
    0 ≤ H A β η p i j := by
  unfold H
  split <;> positivity

lemma H_zero (he : ¬ Event A β η p i j) : H A β η p i j = 0 := ite_eq_right he

lemma telescope (A : Ideal R) (β η : R) (p : Ideal R) (a b r s : ℕ) :
    (∑ i ∈ range r, ∑ j ∈ range s, mass A β η p (a+i) (b+j)) =
      H A β η p a b - H A β η p (a+r) b - H A β η p a (b+s) + H A β η p (a+r) (b+s) := by
  have row (i : ℕ) :
      (∑ j ∈ range s, mass A β η p i (b+j)) =
      H A β η p i b - H A β η p (i+1) b - H A β η p i (b+s) + H A β η p (i+1) (b+s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ, ih]
      unfold mass
      simp only [← Nat.add_assoc]
      ring
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, row]
    simp only [← Nat.add_assoc]
    ring

variable [Module.Finite ℤ R]

lemma H_value (ha : A ≠ 0) (hp : Prime p) (he : Event A β η p i j) :
    H A β η p i j = (1 / (Ideal.absNorm p : ℝ)) ^ (max i j - val A p) := by
  have han : 0 < (Ideal.absNorm A:ℝ) := by exact_mod_cast (gnorm_pos_iff A).mpr ha
  rw [H, ite_eq_left he, inf_eq ha hp, map_mul, map_pow, Nat.cast_mul, Nat.cast_pow,
    div_pow, one_pow]
  field_simp

lemma r_bounds (hp : Prime p) : 0 < 1 / (Ideal.absNorm p : ℝ) ∧
    1 / (Ideal.absNorm p : ℝ) ≤ 1/2 := by
  have hn : 2 ≤ (Ideal.absNorm p : ℝ) := by exact_mod_cast gnorm_prime_ge_two hp
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hn⟩

lemma H_anti (ha : A ≠ 0) (hp : Prime p) {a b : ℕ}
    (hi : a ≤ i) (hj : b ≤ j) : H A β η p i j ≤ H A β η p a b := by
  by_cases he : Event A β η p i j
  · rw [H_value ha hp he, H_value ha hp (weaken he hi hj)]
    obtain ⟨h1,h2⟩ := r_bounds hp
    exact pow_le_pow_of_le_one h1.le (by linarith) (by omega)
  · rw [H_zero he]
    exact H_nonneg ..

lemma mass_nonneg (ha : A ≠ 0) (hp : Prime p) (β η : R) (i j : ℕ) :
    0 ≤ mass A β η p i j := by
  have hi : H A β η p (i+1) j ≤ H A β η p i j :=
    H_anti ha hp (Nat.le_succ _) le_rfl
  have hj : H A β η p i (j+1) ≤ H A β η p i j :=
    H_anti ha hp le_rfl (Nat.le_succ _)
  have hd := H_nonneg A β η p (i+1) (j+1)
  unfold mass
  by_cases he : Event A β η p (i+1) j
  · by_cases hf : Event A β η p i (j+1)
    · have hb := weaken he (Nat.le_succ i) le_rfl
      have hi' : j < i ∨ j < val A p → Event A β η p (i+1) (j+1) := by
        intro ht
        obtain ⟨u,hu,hui,_⟩ := he
        obtain ⟨v,hv,hvi,hvj⟩ := hf
        have hsub : u - v ∈ p^(j+1) := by
          rcases ht with h | h
          · exact sub_mem (Ideal.pow_le_pow_right (by omega : j+1 ≤ i+1) hui)
              (Ideal.pow_le_pow_right h hvi)
          · apply (val_iff ha hp (j+1)).mp h
            simpa using sub_mem hu hv
        refine ⟨u,hu,hui,?_⟩
        rw [show u + η = (u-v)+(v+η) by ring]
        exact add_mem hsub hvj
      rcases lt_trichotomy j i with hji | rfl | hij
      · have hx : H A β η p (i+1) (j+1) = H A β η p (i+1) j := by
          rw [H_value ha hp (hi' (Or.inl hji)), H_value ha hp he,
            max_eq_left (by omega : j+1 ≤ i+1), max_eq_left (by omega : j ≤ i+1)]
        linarith
      · by_cases hm : j < val A p
        · have hx : H A β η p (j+1) (j+1) = H A β η p (j+1) j := by
            rw [H_value ha hp (hi' (Or.inr hm)), H_value ha hp he, max_self,
              max_eq_left (Nat.le_succ j)]
          linarith
        · rw [H_value ha hp hb, H_value ha hp he, H_value ha hp hf, max_self,
            max_eq_left (Nat.le_succ j), max_eq_right (Nat.le_succ j),
            show j+1-val A p = (j-val A p)+1 by omega, pow_succ]
          have hm' := mul_le_mul_of_nonneg_left (r_bounds hp).2
            (pow_nonneg (r_bounds hp).1.le (j-val A p))
          linarith
      · have hboth : Event A β η p (i+1) (j+1) := by
          obtain ⟨u,_,hui,huj⟩ := he
          obtain ⟨v,hv,_,hvj⟩ := hf
          refine ⟨v,hv,?_,hvj⟩
          have hsub := sub_mem (Ideal.pow_le_pow_right (by omega : i+1 ≤ j+1) hvj)
            (Ideal.pow_le_pow_right hij huj)
          rw [show v = (v+η-(u+η))+u by ring]
          exact add_mem hsub hui
        have hx : H A β η p (i+1) (j+1) = H A β η p i (j+1) := by
          rw [H_value ha hp hboth, H_value ha hp hf,
            max_eq_right (by omega : i+1 ≤ j+1), max_eq_right (by omega : i ≤ j+1)]
        linarith
    · rw [H_zero hf]
      linarith
  · rw [H_zero he]
    linarith

lemma mass_le (ha : A ≠ 0) (hp : Prime p) (β η : R) (i j : ℕ) :
    mass A β η p i j ≤ H A β η p i j := by
  have hu : H A β η p (i+1) (j+1) ≤ H A β η p i (j+1) :=
    H_anti ha hp (Nat.le_succ _) le_rfl
  unfold mass
  linarith [H_nonneg A β η p (i+1) j]

def base (A p : Ideal R) (z : R) :=
  Nat.findGreatest (fun e => z ∈ p^e) (val A p)

omit [Module.Finite ℤ R] in
lemma base_le (A p : Ideal R) (z : R) : base A p z ≤ val A p :=
  Nat.findGreatest_le _

omit [Module.Finite ℤ R] in
lemma mem_base (A p : Ideal R) (z : R) : z ∈ p ^ base A p z := by
  apply Nat.findGreatest_spec (P := fun e => z ∈ p^e) (Nat.zero_le _)
  simp

omit [Module.Finite ℤ R] in
lemma base_iff (A p : Ideal R) (z : R) (k : ℕ) :
    k ≤ base A p z ↔ k ≤ val A p ∧ z ∈ p^k := by
  constructor
  · exact fun h => ⟨h.trans (base_le ..), Ideal.pow_le_pow_right h (mem_base ..)⟩
  · exact fun h => Nat.le_findGreatest (P := fun e => z ∈ p^e) h.1 h.2

omit [Module.Finite ℤ R] in
lemma base_mono (ha : A ≠ 0) (hp : Prime p) {u z : R} (h : u-z ∈ A) :
    base A p z ≤ base A p u := by
  have hl := base_le A p z
  rw [base_iff]
  exact ⟨hl, by simpa using add_mem ((val_iff ha hp _).mp hl h) (mem_base A p z)⟩

omit [Module.Finite ℤ R] in
lemma base_congr (ha : A ≠ 0) (hp : Prime p) {u z : R} (h : u-z ∈ A) :
    base A p u = base A p z :=
  le_antisymm (base_mono ha hp (by simpa using neg_mem h)) (base_mono ha hp h)

omit [Module.Finite ℤ R] in
lemma offset (ha : A ≠ 0) (hp : Prime p) {u z : R} (h : u-z ∈ A)
    (k : ℕ) (hu : u ∈ p^(base A p z + k)) :
    base A p z + k - val A p = k := by
  have hl := base_le A p z
  by_cases he : base A p z = val A p
  · omega
  by_cases h0 : k = 0
  · omega
  have hu' : u ∈ p ^ (base A p z + 1) := Ideal.pow_le_pow_right (by omega) hu
  have hg := (base_iff A p u _).mpr ⟨by omega,hu'⟩
  rw [base_congr ha hp h] at hg
  omega

omit [Module.Finite ℤ R] in
lemma Event.offset (ha : A ≠ 0) (hp : Prime p)
    (he : Event A β η p (base A p β+i) (base A p (β+η)+j)) :
    max (base A p β+i) (base A p (β+η)+j) - val A p = max i j := by
  obtain ⟨u,hu,h1,h2⟩ := he
  have hi := OgpSjKub.offset ha hp hu i h1
  have hu' : u+η-(β+η) ∈ A := by simpa using hu
  have hj := OgpSjKub.offset ha hp hu' j h2
  omega

lemma H_base (ha : A ≠ 0) (hp : Prime p) (β η : R) :
    H A β η p (base A p β) (base A p (β+η)) = 1 := by
  have he : Event A β η p (base A p β) (base A p (β+η)) :=
    ⟨β,by simp,mem_base ..,mem_base ..⟩
  rw [H_value ha hp he, Nat.sub_eq_zero_of_le (max_le (base_le ..) (base_le ..)),pow_zero]

lemma H_tail_eq (ha : A ≠ 0) (hp : Prime p) (β η : R) (i j : ℕ) :
    H A β η p (base A p β+i) (base A p (β+η)+j) =
      if Event A β η p (base A p β+i) (base A p (β+η)+j) then
        (1 / (Ideal.absNorm p:ℝ))^(max i j) else 0 := by
  split
  · rename_i he
    rw [H_value ha hp he, Event.offset ha hp he]
  · exact H_zero ‹_›

lemma H_tail (ha : A ≠ 0) (hp : Prime p) (β η : R) (i j : ℕ) :
    H A β η p (base A p β+i) (base A p (β+η)+j) ≤
      (1 / (Ideal.absNorm p:ℝ))^(max i j) := by
  rw [H_tail_eq ha hp]
  split
  · exact le_rfl
  · positivity

lemma mass_tail (ha : A ≠ 0) (hp : Prime p) (β η : R) (i j : ℕ) :
    mass A β η p (base A p β+i) (base A p (β+η)+j) ≤
      (1 / (Ideal.absNorm p:ℝ))^(max i j) :=
  (mass_le ha hp ..).trans (H_tail ha hp β η i j)

omit [Module.Finite ℤ R] in
lemma H_event (h : 0 < H A β η p i j) : Event A β η p i j := by
  by_contra he
  exact h.ne' (H_zero he)

omit [Module.Finite ℤ R] in
lemma H_inf_eq (ha : A ≠ 0) (hp : Prime p)
    (he : 0 < H A β η p (base A p β+i) (base A p (β+η)+j)) :
    A ⊓ p ^ max (base A p β+i) (base A p (β+η)+j) = A * p ^ max i j := by
  rw [inf_eq ha hp, Event.offset ha hp (H_event he)]

lemma H_index (ha : A ≠ 0) (hp : Prime p)
    (he : 0 < H A β η p (base A p β+i) (base A p (β+η)+j)) :
    Ideal.absNorm (A ⊓ p ^ max (base A p β+i) (base A p (β+η)+j)) ≤
      Ideal.absNorm A * Ideal.absNorm p ^ (i+j) := by
  rw [H_inf_eq ha hp he,map_mul,map_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ((gnorm_pos_iff _).mpr hp.ne_zero)
    (by omega))

end
end OgpSjKub

namespace OgpSjKub
noncomputable section
open Finset
open scoped Classical

def diff2 (h : ℕ → ℕ → ℝ) (x y : ℕ) :=
  h x y - h (x+1) y - h x (y+1) + h (x+1) (y+1)
def boundedH (h : ℕ → ℕ → ℝ) (M i j : ℕ) :=
  if i ≤ M ∧ j ≤ M then h i j else 0
def atom (h : ℕ → ℕ → ℝ) (M : ℕ) (t : ℕ × ℕ) :=
  diff2 (boundedH h M) t.1 t.2

lemma interior_atom (h : ℕ → ℕ → ℝ) (M : ℕ) {t : ℕ × ℕ} (hi : t.1 < M) (hj : t.2 < M) :
    atom h M t = diff2 h t.1 t.2 := by
  simp [atom,diff2,boundedH,hi.le,hj.le,hi,hj]

lemma atom_pos {h : ℕ → ℕ → ℝ} (hn : ∀ i j, 0 ≤ h i j)
    (hx : ∀ i j, h (i+1) j ≤ h i j) (hy : ∀ i j, h i (j+1) ≤ h i j)
    (hd : ∀ i j, 0 ≤ diff2 h i j) (M : ℕ) (t : ℕ × ℕ) : 0 ≤ atom h M t := by
  by_cases hi : t.1 ≤ M
  · by_cases hj : t.2 ≤ M
    · rcases hi.eq_or_lt with h1|h1 <;> rcases hj.eq_or_lt with h2|h2
      · simp [atom,diff2,boundedH,h1,h2,hn]
      · simpa [atom,diff2,boundedH,h1,h2.le,h2] using sub_nonneg.mpr (hy M t.2)
      · simpa [atom,diff2,boundedH,h1.le,h1,h2] using sub_nonneg.mpr (hx t.1 M)
      · rw [interior_atom h M h1 h2];exact hd _ _
    · simp [atom,diff2,boundedH,hj,show ¬t.2 < M by omega]
  · simp [atom,diff2,boundedH,hi,show ¬t.1 < M by omega]

lemma backsum (f : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    ∑ t ∈ Ico i j, (f t - f (t+1)) = f i - f j := by
  rw [sum_Ico_eq_sub _ h]
  have aux (n : ℕ) : ∑ t ∈ range n, (f t - f (t+1)) = f 0 - f n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih];ring
  rw [aux,aux]
  ring

lemma survival (h : ℕ → ℕ → ℝ) {M i j : ℕ} (hi : i ≤ M) (hj : j ≤ M) :
    ∑ t ∈ range (M+1) ×ˢ range (M+1), (if i ≤ t.1 ∧ j ≤ t.2 then atom h M t else 0) = h i j := by
  have he : ((range (M+1) ×ˢ range (M+1)).filter fun t => i ≤ t.1 ∧ j ≤ t.2) =
      Ico i (M+1) ×ˢ Ico j (M+1) := by
    ext t
    simp only [mem_filter,mem_product,mem_range,mem_Ico]
    tauto
  rw [← sum_filter,he,sum_product]
  let H := boundedH h M
  have row (x : ℕ) : (∑ y ∈ Ico j (M+1), atom h M (x,y)) = H x j - H (x+1) j := by
    let f (y : ℕ) := H x y - H (x+1) y
    have ha (y : ℕ) : atom h M (x,y) = f y - f (y+1) := by
      simp only [atom,diff2,f,H];ring
    simp_rw [ha]
    rw [backsum f (by omega : j ≤ M+1)]
    simp [f,H,boundedH]
  simp_rw [row]
  rw [backsum (fun x => H x j) (by omega : i ≤ M+1)]
  simp [H,boundedH,hi,hj]

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]

def localH (A : Ideal R) (β η : R) (p : Ideal R) (i j : ℕ) :=
  H A β η p (base A p β+i) (base A p (β+η)+j)

omit [Module.Finite ℤ R] in
lemma local_diff (A : Ideal R) (β η : R) (p : Ideal R) (i j : ℕ) :
    diff2 (localH A β η p) i j = mass A β η p (base A p β+i) (base A p (β+η)+j) := by
  simp only [mass,diff2,localH,Nat.add_assoc]

lemma local_pos {A p : Ideal R} (ha : A ≠ 0) (hp : Prime p) (β η : R) (M : ℕ) (t : ℕ × ℕ) :
    0 ≤ atom (localH A β η p) M t := by
  apply atom_pos
  · intro i j; exact H_nonneg ..
  · intro i j;unfold localH;apply H_anti ha hp _ le_rfl;omega
  · intro i j;unfold localH;apply H_anti ha hp le_rfl;omega
  · intro i j;rw [local_diff];exact mass_nonneg ha hp ..

end
end OgpSjKub

namespace OgpSjKub
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

def flatV (v : ι → ℕ × ℕ) : ι × Bool → ℕ :=
  fun t => if t.2 then (v t.1).2 else (v t.1).1

omit [Fintype ι] in
lemma flat_inj : Function.Injective (flatV (ι := ι)) := by
  intro v w h
  funext i
  exact Prod.ext (congrFun h (i,false)) (congrFun h (i,true))

omit [Fintype ι] in
lemma flat_le (a : ι × Bool → ℕ) (v : ι → ℕ × ℕ) :
    a ≤ flatV v ↔ ∀ i, a (i,false) ≤ (v i).1 ∧ a (i,true) ≤ (v i).2 := by
  constructor
  · intro h i; exact ⟨h (i,false), h (i,true)⟩
  · rintro h ⟨i,_ | _⟩
    · exact (h i).1
    · exact (h i).2

def panel (ι : Type) [Fintype ι] (M : ℕ) :=
  Fintype.piFinset fun _ : ι => (range (M+1)) ×ˢ (range (M+1))

def model (h : ι → ℕ → ℕ → ℝ) (M : ℕ) : Expect (ι × Bool) where
  toFun f := ∑ v ∈ panel ι M, (∏ i, atom (h i) M (v i)) * f (flatV v)
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' c f := by simp [mul_sum,mul_left_comm]

lemma model_mono {h : ι → ℕ → ℕ → ℝ} {M : ℕ}
    (hp : ∀ i t, 0 ≤ atom (h i) M t) : Monotone (model h M) := by
  intro f g hle
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hle _) (prod_nonneg fun i _ => hp i _)

lemma model_above (h : ι → ℕ → ℕ → ℝ) (M : ℕ) (a : ι × Bool → ℕ) (ha : ∀ i, a i ≤ M) :
    model h M (above a) = ∏ i, h i (a (i,false)) (a (i,true)) := by
  let f (i : ι) (t : ℕ × ℕ) := if a (i,false) ≤ t.1 ∧ a (i,true) ≤ t.2 then atom (h i) M t else 0
  have hf (i : ι) : (∑ t ∈ range (M+1) ×ˢ range (M+1), f i t) = h i (a (i,false)) (a (i,true)) :=
    survival _ (ha _) (ha _)
  simp_rw [← hf]
  rw [prod_univ_sum (fun _ : ι => range (M+1) ×ˢ range (M+1)) f]
  change (∑ v ∈ panel ι M, (∏ i, atom (h i) M (v i)) * above a (flatV v)) = _
  apply sum_congr rfl
  intro v _
  simp only [above,flat_le]
  split_ifs with hgood
  · rw [mul_one]
    exact prod_congr rfl fun i _ => (ite_eq_left (hgood i)).symm
  · rw [mul_zero]
    obtain ⟨i,hi⟩ := not_forall.mp hgood
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi : f i (v i) = 0)).symm

lemma model_hit (h : ι → ℕ → ℕ → ℝ) (M : ℕ) (T : Finset (ι → ℕ × ℕ))
    (ht : ∀ v ∈ T, ∀ i, (v i).1 < M ∧ (v i).2 < M) :
    model h M (hit (T.image flatV)) = ∑ v ∈ T, ∏ i, diff2 (h i) (v i).1 (v i).2 := by
  have hs : T ⊆ panel ι M := by
    intro v hv
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (ht v hv i).1.le),
      mem_range.mpr (Nat.lt_succ_of_le (ht v hv i).2.le)⟩
  have hmem (v : ι → ℕ × ℕ) : flatV v ∈ T.image flatV ↔ v ∈ T :=
    by simp [mem_image,flat_inj.eq_iff]
  change (∑ v ∈ panel ι M, (∏ i, atom (h i) M (v i)) * hit (T.image flatV) (flatV v)) = _
  simp only [hit,hmem,mul_ite,mul_one,mul_zero]
  rw [← sum_filter, show (panel ι M).filter (· ∈ T) = T by ext v; rw [mem_filter];exact and_iff_right_of_imp (fun hm => hs hm)]
  exact sum_congr rfl fun v hv => prod_congr rfl fun i _ => interior_atom _ _ (ht v hv i).1 (ht v hv i).2

end
end OgpSjKub

namespace OgpSjIdeal
noncomputable section
open Finset Real UniqueFactorizationMonoid
open scoped Classical

variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R]
  [Module.Finite ℤ R]

def aq (p : Ideal R) : ℝ := 1 / (Ideal.absNorm p : ℝ)
def ar (Y : ℝ) (p : Ideal R) : ℝ := log (Ideal.absNorm p : ℝ) / (16 * log Y)

omit [CharZero R] [Module.Free ℤ R] in
lemma atomP_mem {Y : ℝ} {p : Ideal R} (hp : p ∈ primes R Y) :
    Prime p ∧ (Ideal.absNorm p : ℝ) ≤ Y := mem_primes.mp hp

omit [CharZero R] in
private lemma prime_log {s : Finset (Ideal R)} (hs : ∀ p ∈ s, Prime p)
    {m : ℕ} (hm : 0 < m) (hd : ∀ p ∈ s, Ideal.absNorm p ∣ m) :
    ∑ p ∈ s, log (Ideal.absNorm p : ℝ) ≤ (Module.finrank ℤ R : ℝ) * log m := by
  have hp : (∏ p ∈ s, p) ∣ Ideal.span {(m : R)} := by
    refine prod_primes_dvd _ hs ?_
    intro p h
    obtain ⟨k,hk⟩ := hd p h
    rw [Ideal.dvd_span_singleton,hk,Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem p)
  have hn : Ideal.absNorm (∏ p ∈ s, p) ∣ Ideal.absNorm (Ideal.span {(m:R)}) := map_dvd Ideal.absNorm hp
  rw [map_prod,Ideal.absNorm_span_natCast] at hn
  have hle := Nat.le_of_dvd (pow_pos hm _) hn
  have hpos (p) (hp : p ∈ s) : 0 < (Ideal.absNorm p : ℝ) :=
    by exact_mod_cast (gnorm_pos_iff p).mpr (hs p hp).ne_zero
  have hc : ∏ p ∈ s, (Ideal.absNorm p : ℝ) ≤ (m:ℝ)^(Module.finrank ℤ R) := by
    exact_mod_cast hle
  rw [← log_prod (fun p hp => (hpos p hp).ne'), ← log_pow]
  exact log_le_log (prod_pos hpos) hc

private lemma atom_mul (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    (n:ℝ) / (d:ℝ) ≤ 2 * ((n/d : ℕ) : ℝ) := by
  have hq : 1 ≤ n/d := Nat.div_pos hdn hd
  have hh : n < (n/d+1)*d := by
    have h := Nat.mod_lt n hd
    nlinarith [Nat.mod_add_div n d]
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (by nlinarith : n ≤ 2*(n/d)*d)

variable (R) in
omit [CharZero R] in
lemma atom_log : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
    ∑ p ∈ primes R Y, log (Ideal.absNorm p : ℝ) / (Ideal.absNorm p : ℝ) ≤ C * log Y := by
  let D : ℝ := Module.finrank ℤ R
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨2*D+1, by positivity, ?_⟩
  intro Y hY
  let P := primes R Y
  let n := ⌊Y⌋₊
  let f := fun p : Ideal R => log (Ideal.absNorm p : ℝ)
  have h2 : 2 ≤ n := Nat.le_floor (by simpa using hY)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hY0 : 0 ≤ log Y := log_nonneg (by linarith)
  have hrow (i : ℕ) (hi : i ∈ range n) :
      ∑ p ∈ P, (if Ideal.absNorm p ∣ i+1 then f p else 0) ≤ D * log Y := by
    rw [← sum_filter]
    refine le_trans (prime_log ?_ (Nat.succ_pos i) ?_) ?_
    · intro p hp
      exact (atomP_mem (mem_filter.mp hp).1).1
    · exact fun p hp => (mem_filter.mp hp).2
    · have hle : ((i+1 : ℕ) : ℝ) ≤ Y :=
        (Nat.le_floor_iff (by linarith : 0 ≤ Y)).mp (mem_range.mp hi)
      exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) hle) hD
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, 2 * (∑ i ∈ range n, (if Ideal.absNorm p ∣ i+1 then f p else 0)) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp',hm⟩ := atomP_mem hp
      have hnorm := gnorm_prime_ge_two hp'
      have hfl : 0 ≤ f p := log_nonneg (by exact_mod_cast (show 1 ≤ Ideal.absNorm p by omega))
      rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_right
        (atom_mul n (Ideal.absNorm p) (by omega) (Nat.le_floor hm)) hfl
      rw [div_mul_eq_mul_div,mul_assoc] at h
      unfold f at *
      rwa [← mul_div_assoc]
    _ = 2 * (∑ i ∈ range n, ∑ p ∈ P, if Ideal.absNorm p ∣ i+1 then f p else 0) := by
      rw [← mul_sum,sum_comm]
    _ ≤ 2 * (∑ _i ∈ range n, D * log Y) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hrow) (by norm_num)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      linarith only [mul_nonneg hn.le hY0]

variable (R) in
omit [CharZero R] in
lemma atom_sq : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
    ∑ p ∈ primes R Y, aq p ^ 2 ≤ C := by
  let D : ℝ := Module.finrank ℤ R
  have hD : 0 ≤ D := by unfold D; positivity
  have hs : Summable fun j : ℕ => (1 : ℝ) / (j : ℝ)^2 :=
    summable_one_div_nat_pow.mpr (by decide)
  refine ⟨D * (∑' j : ℕ, (1:ℝ) / (j:ℝ)^2) + 1, by positivity, ?_⟩
  intro Y _
  let P := primes R Y
  let B := Icc 2 ⌊Y⌋₊
  have hmaps (p : Ideal R) (hp : p ∈ P) : Ideal.absNorm p ∈ B :=
    mem_Icc.mpr ⟨gnorm_prime_ge_two (atomP_mem hp).1, Nat.le_floor (atomP_mem hp).2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ j ∈ B, D * ((1:ℝ)/(j:ℝ)^2) := by
      refine sum_le_sum fun j hj => ?_
      have hj2 := (mem_Icc.mp hj).1
      have hj' : 1 < (j:ℝ) := by exact_mod_cast (show 1 < j by omega)
      let T := P.filter (fun p => Ideal.absNorm p = j)
      have hm : (T.card:ℝ) ≤ D := by
        have h := prime_log (s:=T) (fun p hp => (atomP_mem (mem_filter.mp hp).1).1)
          (show 0 < j by omega) (fun p hp => dvd_of_eq (mem_filter.mp hp).2)
        have he : (∑ p ∈ T, log (Ideal.absNorm p : ℝ)) = ∑ _p ∈ T, log (j:ℝ) :=
          sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
        rw [he,sum_const,nsmul_eq_mul] at h
        exact le_of_mul_le_mul_right h (log_pos hj')
      have he : (∑ p ∈ T, aq p ^ 2) = ∑ _p ∈ T, 1 / (j:ℝ)^2 :=
        sum_congr rfl fun p hp => by rw [aq,(mem_filter.mp hp).2,div_pow,one_pow]
      rw [he,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (hs.sum_le_tsum B (by intros; positivity)) hD).trans
        (le_add_of_nonneg_right zero_le_one)
end
end OgpSjIdeal

namespace OgpSjIdeal
noncomputable section
open NumberField
open scoped nonZeroDivisors

theorem field_iso (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Finite ℤ R] :
    ∃ K : Type, ∃ _ : Field K, ∃ _ : NumberField K, Nonempty (R ≃+* 𝓞 K) := by
  let K := FractionRing R
  let : Algebra ℤ K := Ring.toIntAlgebra K
  have : NumberField K := { to_finiteDimensional := Module.Finite.of_isLocalization ℤ R ℤ⁰ }
  have : IsIntegralClosure R ℤ K := IsIntegralClosure.of_isIntegrallyClosed R ℤ K
  exact ⟨K,inferInstance,inferInstance,⟨(RingOfIntegers.equiv (K := K) R).symm⟩⟩

variable {R S : Type} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]

theorem norm_map [Infinite R] [Infinite S] (e : R ≃+* S) (d : Ideal R) :
    Ideal.absNorm (d.map e) = Ideal.absNorm d := by
  rw [Ideal.absNorm_apply,Ideal.absNorm_apply]
  exact Nat.card_congr (Ideal.quotientEquiv d _ e rfl).toEquiv.symm

theorem prime_map (e : R ≃+* S) {d : Ideal R} (h : Prime d) : Prime (d.map e) := by
  have := Ideal.isPrime_of_prime h
  have hd : d.map e ≠ ⊥ := mt (Ideal.map_eq_bot_iff_of_injective e.injective).mp h.ne_zero
  exact Ideal.prime_of_isPrime hd inferInstance


omit [IsDedekindDomain R] [IsDedekindDomain S] in
theorem map_inj (e : R ≃+* S) : Function.Injective (Ideal.map e) := by
  intro d f h
  have he := congrArg (Ideal.map (e.symm : S →+* R)) h
  change Ideal.map (e.symm : S →+* R) (Ideal.map (e : R →+* S) d) =
    Ideal.map (e.symm : S →+* R) (Ideal.map (e : R →+* S) f) at he
  rwa [Ideal.map_of_equiv,Ideal.map_of_equiv] at he

end
end OgpSjIdeal

namespace OgpSjIdeal
noncomputable section
open Finset Real
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R]

open Filter NumberField

def cardCtl (R : Type) [CommRing R] [IsDedekindDomain R] (C : ℝ) : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∀ s : Finset (Ideal R),
    (∀ d ∈ s, (Ideal.absNorm d : ℝ) ≤ H) → (s.card : ℝ) ≤ C * H

lemma count_int (K : Type) [Field K] [NumberField K] : ∃ C : ℝ, 0 < C ∧ cardCtl (𝓞 K) C := by
  let F (h : ℝ) := (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ h} : ℝ)
  obtain ⟨L,hL⟩ : ∃ L : ℝ, Tendsto (fun h : ℝ => F h / h) atTop (nhds L) :=
    ⟨_,NumberField.Ideal.tendsto_norm_le_div_atTop K⟩
  obtain ⟨x,hx⟩ := eventually_atTop.mp (hL.eventually (gt_mem_nhds (show L < |L|+1 from
    lt_of_le_of_lt (le_abs_self L) (lt_add_one _))))
  let A := max 1 x
  refine ⟨(|L|+1)*A, by have ha : 1 ≤ A := le_max_left _ _; exact mul_pos (by positivity) (by linarith),?_⟩
  intro H hH s hs
  let D := A*H
  have ha : 1 ≤ A := le_max_left _ _
  have hd : H ≤ D := le_mul_of_one_le_left (by linarith) ha
  have hd0 : 0 < D := by linarith
  have hD : x ≤ D := (le_max_right 1 x).trans (le_mul_of_one_le_right (by linarith) hH)
  have hFin : {I : Ideal (𝓞 K) | (Ideal.absNorm I : ℝ) ≤ D}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_le ⌊D⌋₊).subset (fun _ h => Nat.le_floor h)
  have hc : (s.card : ℝ) ≤ F D := by
    have cc : s ⊆ hFin.toFinset := by
      intro d hm;exact hFin.mem_toFinset.mpr ((hs d hm).trans hd)
    have hcard := Finset.card_le_card cc
    rw [← Set.ncard_eq_toFinset_card _ hFin] at hcard
    unfold F
    rw [← Nat.card_coe_set_eq] at hcard
    exact_mod_cast hcard
  have hb : F D / D < |L|+1 := hx D hD
  refine hc.trans ((le_of_lt ((div_lt_iff₀ hd0).mp hb)).trans ?_)
  exact le_of_eq (mul_assoc _ _ _).symm

variable (R) [CharZero R] [Module.Finite ℤ R] in
lemma count_ring : ∃ C : ℝ, 0 < C ∧ cardCtl R C := by
  obtain ⟨K,_,_,⟨e⟩⟩ := field_iso R
  obtain ⟨C,hC,h⟩ := count_int K
  refine ⟨C,hC,?_⟩
  intro H hH s hs
  have hh := h H hH (s.image (Ideal.map e)) (by
    intro J hJ
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hJ
    rw [norm_map]
    exact hs d hd)
  rwa [card_image_of_injective _ (map_inj e)] at hh
end
end OgpSjIdeal

namespace OgpSjKub
noncomputable section
open Finset OgpSjIdeal Real
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R]
  [Module.Finite ℤ R]

private lemma k_moment {α : Type} [DecidableEq α] (P : Finset α) (r w : α → ℝ)
    (hr : ∀ p ∈ P, 0 ≤ r p) (hw : ∀ p ∈ P, 0 ≤ w p) :
    (∑ s ∈ P.powerset, (∏ p ∈ s, r p) * ∑ p ∈ s, w p) ≤
      (∏ p ∈ P, (1 + r p)) * ∑ p ∈ P, r p * w p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hp1 := hr p (mem_insert_self _ _)
    have wp1 := hw p (mem_insert_self _ _)
    have hr' : ∀ q ∈ P, 0 ≤ r q := fun q hq => hr q (mem_insert_of_mem hq)
    have hw' : ∀ q ∈ P, 0 ≤ w q := fun q hq => hw q (mem_insert_of_mem hq)
    specialize ih hr' hw'
    rw [sum_powerset_insert hp,prod_insert hp,sum_insert hp]
    have he :
        (∑ s ∈ P.powerset, (∏ q ∈ insert p s, r q) * ∑ q ∈ insert p s, w q) =
        r p * w p * (∏ q ∈ P, (1+r q)) +
          r p * ∑ s ∈ P.powerset, (∏ q ∈ s, r q) * ∑ q ∈ s, w q := by
      rw [prod_one_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s hs => ?_
      have hps : p ∉ s := fun h => hp (mem_powerset.mp hs h)
      rw [prod_insert hps, sum_insert hps]
      ring
    rw [he]
    have h0 : 0 ≤ ∏ q ∈ P, (1+r q) :=
      prod_nonneg fun q hq => add_nonneg zero_le_one (hr' q hq)
    linarith only [ih, mul_le_mul_of_nonneg_left ih hp1,
      mul_nonneg (mul_nonneg (sq_nonneg (r p)) wp1) h0]


omit [CharZero R] [Module.Free ℤ R] [Module.Finite ℤ R] in
private lemma kharm {C : ℝ} (hC : 0 < C) (h : cardCtl R C) (j : ℕ)
    (s : Finset (Ideal R)) (hs : ∀ p ∈ s, 1 ≤ (Ideal.absNorm p : ℝ) ∧
      (Ideal.absNorm p : ℝ) ≤ exp (j:ℝ)) :
    (∑ d ∈ s, aq d) ≤ (j+1:ℝ) * (C * exp 1) := by
  induction j generalizing s with
  | zero =>
    have ht : ∀ p ∈ s, (Ideal.absNorm p : ℝ) ≤ 1 :=
      fun p hp => by simpa using (hs p hp).2
    calc
      _ ≤ ∑ _d ∈ s, (1:ℝ) := sum_le_sum fun p hp => by
        simpa only [aq,one_div_one] using one_div_le_one_div_of_le zero_lt_one (hs p hp).1
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_one, Nat.cast_zero, zero_add, one_mul]
        exact (h _ le_rfl s ht).trans (mul_le_mul_of_nonneg_left
          (one_le_exp_iff.mpr zero_le_one) hC.le)
  | succ j ih =>
    let t := fun p : Ideal R => (Ideal.absNorm p:ℝ) ≤ exp (j:ℝ)
    have hsmall := ih (s.filter t) (fun p hp =>
      ⟨(hs p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
    let u := s.filter (fun p => ¬t p)
    have hlarge : (∑ d ∈ u, aq d) ≤ C * exp 1 := by
      have hu := h (exp ((j+1:ℕ):ℝ)) (one_le_exp_iff.mpr (by positivity)) u
        (fun p hp => (hs p (mem_filter.mp hp).1).2)
      calc
        _ ≤ ∑ _d ∈ u, 1/exp (j:ℝ) := sum_le_sum fun p hp =>
          one_div_le_one_div_of_le (exp_pos _) (le_of_not_ge (mem_filter.mp hp).2)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (exp_pos _)]
          rw [Nat.cast_succ,exp_add] at hu
          linarith only [hu]
    rw [← sum_filter_add_sum_filter_not s t, Nat.cast_succ]
    unfold u at hlarge
    linarith only [hsmall,hlarge]

omit [CharZero R] [Module.Free ℤ R] [Module.Finite ℤ R] in
private lemma kinj {s t : Finset (Ideal R)}
    (hs : ∀ p ∈ s, Prime p) (ht : ∀ p ∈ t, Prime p)
    (h : (∏ p ∈ s, p) = ∏ p ∈ t, p) : s = t := by
  have aux (u : Finset (Ideal R)) (hu : ∀ p ∈ u, Prime p) :
      pf (∏ p ∈ u, p) = u := by
    induction u using Finset.induction_on with
    | empty => rw [prod_empty,pf,UniqueFactorizationMonoid.normalizedFactors_one]; rfl
    | @insert p u hp ih =>
      have hpu := hu p (mem_insert_self _ _)
      have hu' : ∀ q ∈ u, Prime q := fun q hq => hu q (mem_insert_of_mem hq)
      rw [prod_insert hp,pf_mul hpu.ne_zero (prod_ne_zero_iff.mpr
        (fun q hq => (hu' q hq).ne_zero)),pf_prime hpu,ih hu',singleton_union]
  rw [← aux s hs,h,aux t ht]

variable (R) in
private lemma kprod : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
    (∏ p ∈ primes R X, (1 + aq p)) ≤ C * log X := by
  obtain ⟨A,hA,h⟩ := atom_log R
  obtain ⟨D,hD,hcard⟩ := count_ring R
  refine ⟨2 * ((2*A+4) * (D * exp 1)), by positivity, ?_⟩
  intro X hX
  let P := primes R X
  let f := fun s : Finset (Ideal R) => ∏ p ∈ s, p
  let w := fun p : Ideal R => log (Ideal.absNorm p : ℝ)
  let L := 2*A*log X
  let T := P.powerset.filter (fun s => (Ideal.absNorm (f s) : ℝ) ≤ exp L)
  have hxl : 1/2 ≤ log X := by
    linarith [log_two_gt_d9,log_le_log (by norm_num : (0:ℝ) < 2) hX]
  have hL : 0 < L := by exact mul_pos (by positivity) (by linarith)
  have hw (p : Ideal R) (hp : p ∈ P) : 2 ≤ (Ideal.absNorm p:ℝ) := by
    exact_mod_cast gnorm_prime_ge_two (mem_primes.mp hp).1
  have hw' (p : Ideal R) (hp : p ∈ P) : 0 ≤ w p :=
    log_nonneg (le_trans (by norm_num) (hw p hp))
  have ha (p : Ideal R) : 0 ≤ aq p := by unfold aq; positivity
  have hP : 0 ≤ ∏ p ∈ P, (1 + aq p) :=
    prod_nonneg fun p _ => add_nonneg zero_le_one (ha p)
  have hm := k_moment P aq w (fun p _ => ha p) hw'
  have hr : ∑ p ∈ P, aq p * w p ≤ L / 2 := by
    simpa only [P,aq,w,one_div,inv_mul_eq_div,L,mul_assoc,mul_div_cancel_left₀ _ (by norm_num :
      (2:ℝ) ≠ 0)] using h X hX
  have hm' := hm.trans (mul_le_mul_of_nonneg_left hr hP)
  have hf (s : Finset (Ideal R)) : (Ideal.absNorm (f s) : ℝ) =
      ∏ p ∈ s, (Ideal.absNorm p : ℝ) := by simp [f,map_prod]
  have ht (s : Finset (Ideal R)) (hs : s ∈ P.powerset) : 1 ≤ (Ideal.absNorm (f s):ℝ) := by
    rw [hf]
    exact one_le_prod₀ (fun p hp => le_trans (by norm_num) (hw p (mem_powerset.mp hs hp)))
  have he (s : Finset (Ideal R)) : aq (f s) = ∏ p ∈ s, aq p := by
    simp only [aq,hf,one_div,prod_inv_distrib]
  have hb : (∏ p ∈ P, (1 + aq p)) * L ≤
      (∑ s ∈ T, aq (f s)) * L + (∑ s ∈ P.powerset, (∏ p ∈ s, aq p) * ∑ p ∈ s, w p) := by
    unfold T
    rw [prod_one_add, sum_filter, sum_mul, sum_mul,← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    have hp0 := prod_nonneg (s := s) (fun p _ => ha p)
    rw [he]
    split
    · exact le_add_of_nonneg_right (mul_nonneg hp0
        (sum_nonneg (fun p hp => hw' p (mem_powerset.mp hs hp))))
    · rename_i hn
      rw [zero_mul,zero_add]
      apply mul_le_mul_of_nonneg_left _ hp0
      have hl := log_le_log (exp_pos _) (le_of_not_ge hn)
      rw [log_exp,hf,log_prod (fun p hp => ne_of_gt (lt_of_lt_of_le (by norm_num)
        (hw p (mem_powerset.mp hs hp))))] at hl
      exact hl
  have hs : ∑ s ∈ T, aq (f s) ≤ (2*A+4) * (D * exp 1) * log X := by
    have hh := kharm hD hcard ⌈L⌉₊ (T.image f) (by
      intro d hd
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
      exact ⟨ht s (mem_filter.mp hs).1,(mem_filter.mp hs).2.trans
        (exp_le_exp.mpr (Nat.le_ceil _))⟩)
    have hpr {s : Finset (Ideal R)} (hs : s ∈ T) : ∀ p ∈ s, Prime p :=
      fun _ hp => (mem_primes.mp (mem_powerset.mp (mem_filter.mp hs).1 hp)).1
    rw [sum_image (fun _ hs _ hs' he' => kinj (hpr hs) (hpr hs') he')] at hh
    refine hh.trans ?_
    rw [mul_right_comm (2*A+4)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh' := Nat.ceil_lt_add_one hL.le
    unfold L at hh'
    linarith
  apply le_of_mul_le_mul_right _ hL
  linarith only [hb,hm',mul_le_mul_of_nonneg_right hs hL.le]

variable (R) in
lemma k_log_upper : ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
    ∑ p ∈ primes R X, aq p ≤ C + log (log X) := by
  obtain ⟨C,hC,h⟩ := kprod R
  obtain ⟨D,_,hd⟩ := atom_sq R
  refine ⟨log C + D,?_⟩
  intro X hX
  have hp (p : Ideal R) : 0 < 1 + aq p := by unfold aq; positivity
  have hl := log_le_log (prod_pos (fun p _ => hp p)) (h X hX)
  rw [log_prod (fun p _ => (hp p).ne'),log_mul hC.ne' (log_pos (by linarith : 1 < X)).ne'] at hl
  have hq (x : ℝ) (hx : 0 ≤ x) : x ≤ log (1 + x) + x^2 := by
    have ht := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+x by positivity))
    rw [log_inv] at ht
    have hr : x - x^2 ≤ 1 - (1+x)⁻¹ := by
      rw [le_sub_comm,← one_div,div_le_iff₀ (by positivity)]
      nlinarith only [pow_nonneg hx 3]
    linarith
  have ht := sum_le_sum (s := primes R X) (fun p _ => hq (aq p) (by unfold aq; positivity))
  rw [sum_add_distrib] at ht
  linarith only [hl,hd X hX,ht]

end
end OgpSjKub

namespace OgpSjKub
noncomputable section
open Finset OgpSjIdeal Real
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R]
  [Module.Finite ℤ R]

def B (q i j : ℕ) : ℝ :=
  ((i:ℝ)+1)^2*((j:ℝ)+1)^2*(1.1:ℝ)^(i+j)/(q:ℝ)^(max i j)

private def ku (i : ℕ) : ℝ := ((i:ℝ)+1)^2 * (0.8:ℝ)^i

private lemma ku_sum : Summable ku := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 2
    (r := (0.8:ℝ)) (by norm_num)
  apply (summable_nat_add_iff 1).mpr h |>.mul_right (1/(0.8:ℝ)) |>.congr
  intro i
  simp only [ku, Nat.cast_add,Nat.cast_one,pow_succ (0.8:ℝ)]
  ring

private lemma B_tail {q i j : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ max i j) :
    B q i j ≤ (4 / (q:ℝ)^2) * ku i * ku j := by
  have h : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq' : 0 < (q:ℝ) := by positivity
  have h1 : (11/8:ℝ)^(i+j) ≤ 4 * (q:ℝ)^(max i j - 2) := by
    calc
      _ ≤ (11/8:ℝ)^(2*max i j) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (2:ℝ)^(max i j) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = 4 * (2:ℝ)^(max i j - 2) := by
        rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add,Nat.add_sub_of_le hk]
      _ ≤ _ := by gcongr
  have h2 : (1.1:ℝ)^(i+j) * (q:ℝ)^2 ≤
      4 * ((0.8:ℝ)^i*(0.8:ℝ)^j) * (q:ℝ)^max i j := by
    have hh := mul_le_mul_of_nonneg_right h1 (by positivity :
      0 ≤ (0.8:ℝ)^(i+j) * (q:ℝ)^2)
    rw [← mul_assoc,← mul_pow, show (11/8:ℝ)*0.8 = 1.1 by norm_num] at hh
    refine hh.trans (le_of_eq ?_)
    rw [← pow_add, show (q:ℝ)^max i j = (q:ℝ)^(max i j - 2) * q^2 from
      by rw [← pow_add, Nat.sub_add_cancel hk]]
    ring
  unfold B ku
  field_simp
  linarith only [h2]

lemma B_bound : ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, 2 ≤ q → ∀ M : ℕ,
    (∑ i ∈ range (M+1), ∑ j ∈ range (M+1), B q i j) ≤
      1 + 30/(q:ℝ) + D/(q:ℝ)^2 := by
  let T := ∑' i : ℕ, ku i
  refine ⟨4*T^2+1, by positivity, ?_⟩
  intro q hq M
  have hq' : 0 < (q:ℝ) := by positivity
  have hu (i : ℕ) : 0 ≤ ku i := by unfold ku; positivity
  have hM := ku_sum.sum_le_tsum (range (M+1)) (fun i _ => hu i)
  let b := fun i j => if i < 2 then (if j < 2 then B q i j else 0) else 0
  have hk : (∑ i ∈ range (M+1), ∑ j ∈ range (M+1), b i j) ≤ 1 + 30 / (q:ℝ) := by
    have hb (i j) : 0 ≤ B q i j := by unfold B; positivity
    have hsub : (range (M+1)).filter (· < 2) ⊆ range 2 :=
      fun _ h => mem_range.mpr (mem_filter.mp h).2
    calc
      _ ≤ ∑ i ∈ range 2, ∑ j ∈ range 2, B q i j := by
        have hbe (i) : (∑ j ∈ range (M+1), b i j) =
            if i < 2 then ∑ j ∈ (range (M+1)).filter (· < 2), B q i j else 0 := by
          by_cases hi : i < 2 <;> simp only [b, hi, ite_true, ite_false, sum_filter, sum_const_zero]
        simp_rw [hbe]
        rw [← sum_filter]
        refine (sum_le_sum (s := (range (M+1)).filter (· < 2)) (fun i _ =>
          sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hb i j))).trans ?_
        exact sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sum_nonneg fun j _ => hb i j
      _ ≤ _ := by
        norm_num [sum_range_succ,B]
        field_simp
        linarith
  have hsum : (∑ i ∈ range (M+1), ∑ j ∈ range (M+1), 4 / (q:ℝ)^2 * ku i * ku j) ≤
      (4*T^2+1)/(q:ℝ)^2 := by
    simp only [← mul_sum,← sum_mul]
    have hs := pow_le_pow_left₀ (sum_nonneg (s:=range (M+1)) (fun i _ => hu i)) hM 2
    unfold T
    field_simp
    linarith only [hs]
  refine le_trans ?_ (add_le_add hk hsum)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases ht : 2 ≤ max i j
  · exact (B_tail hq ht).trans (le_add_of_nonneg_left (by unfold b B; split_ifs <;> positivity))
  · simp only [b,ite_eq_left (show i < 2 by omega),ite_eq_left (show j < 2 by omega)]
    exact le_add_of_nonneg_right (by unfold ku; positivity)
end
end OgpSjKub

namespace OgpSjKub
noncomputable section
open Finset OgpSjIdeal Real
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R]
  [Module.Finite ℤ R]

variable (R) in
theorem K_main : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
    ∀ P : Finset (Ideal R), P ⊆ primes R X → ∀ M : ℕ,
    (∏ p ∈ P, ∑ i ∈ range (M+1), ∑ j ∈ range (M+1), B (Ideal.absNorm p) i j) ≤
      C * exp (30 * log (log X)) := by
  obtain ⟨D,hD,hd⟩ := B_bound
  obtain ⟨L,hl⟩ := k_log_upper R
  obtain ⟨E,_,he⟩ := atom_sq R
  refine ⟨exp (30*L + D*E),exp_pos _,?_⟩
  intro X hX P hP M
  have ha : ∑ p ∈ P, aq p ≤ L + log (log X) :=
    (sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => by unfold aq; positivity)).trans (hl X hX)
  have hs : ∑ p ∈ P, aq p ^ 2 ≤ E :=
    (sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => sq_nonneg _)).trans (he X hX)
  calc
    _ ≤ ∏ p ∈ P, exp (30*aq p + D*aq p^2) := by
      refine prod_le_prod₀ ?_ ?_
      · intro p _
        exact sum_nonneg fun i _ => sum_nonneg fun j _ => by unfold B; positivity
      intro p hp
      refine (hd _ (gnorm_prime_ge_two (mem_primes.mp (hP hp)).1) M).trans ?_
      refine le_trans ?_ (add_one_le_exp _)
      simp only [aq,div_eq_mul_inv,one_mul]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← exp_sum,← exp_add,exp_le_exp,sum_add_distrib,← mul_sum,← mul_sum]
      linarith only [ha,mul_le_mul_of_nonneg_left hs hD.le]
end
end OgpSjKub

namespace OgpSjKub
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

def major (q : ι → ℕ) (a : ι × Bool → ℕ) : ℝ :=
  ∏ i, (1/(q i:ℝ))^(max (a (i,false)) (a (i,true)))

lemma major_nonneg (q : ι → ℕ) (a : ι × Bool → ℕ) : 0 ≤ major q a :=
  prod_nonneg (fun _ _ => by positivity)

private lemma major_terms (q : ι → ℕ) (a : ι × Bool → ℕ) :
    (1.1:ℝ)^(deg a) * (vol a ^ 2 * major q a) =
      ∏ i, B (q i) (a (i,false)) (a (i,true)) := by
  rw [vol,deg,major,Fintype.prod_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Fintype.prod_bool]
  rw [← prod_pow_eq_pow_sum,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [B,pow_add,div_eq_mul_inv]
  ring

private lemma major_box (q : ι → ℕ) (k : ℕ) (s : Finset (ι × Bool → ℕ))
    (hs : s ⊆ block (ι × Bool) k) :
    (∑ a ∈ s, (1.1:ℝ)^(deg a) * (vol a ^ 2 * major q a)) ≤
      ∏ i, ∑ u ∈ range (k+1), ∑ v ∈ range (k+1), B (q i) u v := by
  let f := fun a : ι × Bool → ℕ => fun i : ι => (a (i,false),a (i,true))
  let A := fun i : ι => fun t : ℕ × ℕ => B (q i) t.1 t.2
  let S := fun _ : ι => range (k+1) ×ˢ range (k+1)
  have hinj : Function.Injective f := by
    intro a b hab
    funext x
    obtain ⟨i,c⟩ := x
    cases c
    · exact congrArg Prod.fst (congrFun hab i)
    · exact congrArg Prod.snd (congrFun hab i)
  have hsub : s.image f ⊆ Fintype.piFinset S := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have ht := in_rect.mp (mem_filter.mp (hs ha)).1
    exact Fintype.mem_piFinset.mpr (fun i => mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (ht (i,false))),
       mem_range.mpr (Nat.lt_succ_of_le (ht (i,true)))⟩)
  calc
    _ = ∑ v ∈ s.image f, ∏ i, A i (v i) := by
      rw [sum_image hinj.injOn]
      exact sum_congr rfl fun a _ => major_terms q a
    _ ≤ ∑ v ∈ Fintype.piFinset S, ∏ i, A i (v i) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      exact fun _ _ _ => prod_nonneg (fun _ _ => by unfold A B; positivity)
    _ = _ := by
      rw [← prod_univ_sum S A]
      exact prod_congr rfl fun i _ => sum_product _ _ _

lemma major_sums (q : ι → ℕ) (k : ℕ) :
    ((∑ a ∈ block (ι × Bool) k, vol a ^ 2 * major q a) ≤
      ∏ i, ∑ u ∈ range (k+1), ∑ v ∈ range (k+1), B (q i) u v) ∧
    ((1.1:ℝ)^k * (∑ a ∈ shell (ι × Bool) k, vol a ^ 2 * major q a) ≤
      ∏ i, ∑ u ∈ range (k+1), ∑ v ∈ range (k+1), B (q i) u v) := by
  constructor
  · refine le_trans ?_ (major_box q k _ (Subset.refl _))
    exact sum_le_sum fun a _ => le_mul_of_one_le_left
      (mul_nonneg (sq_nonneg _) (major_nonneg _ _)) (one_le_pow₀ (by norm_num))
  · rw [mul_sum]
    refine le_trans (le_of_eq ?_) (major_box q k (shell (ι × Bool) k) (filter_subset _ _))
    refine sum_congr rfl fun a ha => ?_
    rw [in_shell.mp ha]

end
end OgpSjKub

namespace OgpSjKub
noncomputable section
open Finset OgpSjIdeal Real
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R] [Module.Free ℤ R]
  [Module.Finite ℤ R]

private lemma knum {C V E : ℝ} (hC : 0 < C) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (he : E ≤ exp (-50*V)) (k : ℕ) (hk : 1000*V ≤ k)
    {b s : ℝ} (hb : b ≤ C * exp (30*V)) (hs : (1.1:ℝ)^k * s ≤ C * exp (30*V)) :
    E * b + (4+2*E)*s ≤ 7*C / (exp V)^10 := by
  have hE1 : E ≤ 1 := he.trans (exp_le_one_iff.mpr (by linarith))
  have hl : 1/20 ≤ log 1.1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.1⁻¹)
    rw [log_inv] at h
    norm_num at h
    linarith
  have hpow : exp (50*V) ≤ (1.1:ℝ)^k := by
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp, log_pow]
    linarith only [hk, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) k)]
  have hs' : s ≤ exp (-50*V) * (C * exp (30*V)) := by
    rw [neg_mul,exp_neg,inv_mul_eq_div, le_div_iff₀ (exp_pos _)]
    by_cases hh : 0 ≤ s
    · rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hpow hh).trans hs
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hh) (exp_pos _).le).trans (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hb hE
  have h2 := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 4+2*E by positivity)
  have h3 := mul_le_mul_of_nonneg_right he (show 0 ≤ C * exp (30*V) by positivity)
  have h4 := mul_le_mul_of_nonneg_right hE1 (show 0 ≤ exp (-50*V) * (C * exp (30*V)) by positivity)
  have hh : exp (-50*V) * (C * exp (30*V)) ≤ C / (exp V)^10 := by
    rw [le_div_iff₀ (by positivity),mul_left_comm,← exp_add,mul_assoc,
      ← exp_nat_mul, ← exp_add]
    exact mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr (by push_cast; linarith))
  rw [mul_div_assoc]
  linarith only [h1,h2,h3,h4,hh]

variable (R) in
theorem K_compare : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, exp 1 ≤ X →
    ∀ P : Finset (Ideal R), P ⊆ primes R X →
    let k := ⌈1000 * log (log X)⌉₊
    let F := major (fun p : P => Ideal.absNorm p.val)
    ∀ μ ν : Expect (↥P × Bool), Monotone μ → Monotone ν →
    ∀ (T : Finset (↥P × Bool → ℕ)) (E : ℝ), 0 ≤ E → E ≤ exp (-50*log (log X)) →
    (∀ a ∈ block (↥P × Bool) k, ν (above a) ≤ F a) →
    (∀ a ∈ block (↥P × Bool) k, |μ (above a) - ν (above a)| ≤ E * F a) →
    |μ (hit T) - ν (hit T)| ≤ C / (log X)^10 := by
  obtain ⟨C,hC,h⟩ := K_main R
  refine ⟨7*C,by positivity,?_⟩
  intro X hX P hP k F μ ν hm hn T E hE he hu hd
  have hX' : 2 ≤ X := by linarith [exp_one_gt_d9]
  have hL := log_le_log (exp_pos 1) hX
  rw [log_exp] at hL
  refine (compareK μ ν hm hn T k E hE F (major_nonneg _) hu hd).trans ?_
  have ht := h X hX' P hP k
  rw [← prod_coe_sort P (fun p => ∑ i ∈ range (k+1), ∑ j ∈ range (k+1),
    B (Ideal.absNorm p) i j)] at ht
  obtain ⟨h1,h2⟩ := major_sums (fun p : P => Ideal.absNorm p.val) k
  have hh := knum hC (log_nonneg hL) hE he k (Nat.le_ceil _) (h1.trans ht) (h2.trans ht)
  rw [exp_log (by linarith : 0 < log X)] at hh
  exact hh

end
end OgpSjKub

namespace OgpSjKub
noncomputable section
open Finset OgpSjIdeal
open scoped Classical
variable {ι R : Type} [Fintype ι] [CommRing R]

private lemma glue (A : Ideal R) (β : R) (D : ι → Ideal R)
    (hD : Pairwise (fun i j => IsCoprime (D i) (D j))) (w : ι → R)
    (hw : ∀ i, w i - β ∈ A) :
    ∃ u, u - β ∈ A ∧ ∀ i, u - w i ∈ D i := by
  have hweight (i : ι) : ∃ r : R, ∀ j, r - (if i = j then 1 else 0) ∈ D j :=
    Ideal.exists_forall_sub_mem_ideal hD (fun j => if i = j then 1 else 0)
  choose r hr using hweight
  refine ⟨β + ∑ i, r i * (w i - β), ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact A.sum_mem (fun i _ => A.mul_mem_left _ (hw i))
  · intro j
    have ht : ∑ i, (r i - (if i = j then 1 else 0)) * (w i - β) ∈ D j :=
      (D j).sum_mem (fun i _ => Ideal.mul_mem_right _ (D j) (hr i j))
    simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true] at ht
    rwa [show β + ∑ i, r i * (w i - β) - w j =
      (∑ i, r i * (w i - β)) - (w j - β) by ring]

def Joint (A : Ideal R) (β η : R) (P : ι → Ideal R) (f g : ι → ℕ) (z : R) : Prop :=
  z - β ∈ A ∧ ∀ t, z ∈ P t ^ f t ∧ z + η ∈ P t ^ g t

variable [IsDedekindDomain R]
variable {A : Ideal R} {β η : R} {P : ι → Ideal R} {f g : ι → ℕ}

omit [Fintype ι] [IsDedekindDomain R] in
lemma joint_event {z : R} (hz : Joint A β η P f g z) (t : ι) :
    Event A β η (P t) (f t) (g t) := ⟨z,hz.1,hz.2 t⟩

omit [Fintype ι] in
lemma pairwise_prime_pow (hp : ∀ t, Prime (P t)) (hi : Function.Injective P) (k : ι → ℕ) :
    Pairwise (fun t u => IsCoprime (P t ^ k t) (P u ^ k u)) := by
  intro t u hne
  exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_pow_eq_top (Ideal.IsMaximal.coprime_of_ne
    (Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime (hp t)) (hp t).ne_zero)
    (Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime (hp u)) (hp u).ne_zero)
    (hi.ne hne)))

theorem joint_iff (hp : ∀ t, Prime (P t)) (hi : Function.Injective P) :
    (∃ z, Joint A β η P f g z) ↔ ∀ t, Event A β η (P t) (f t) (g t) := by
  constructor
  · rintro ⟨z,hz⟩
    exact joint_event hz
  · intro h
    unfold Event at h
    choose w hw using h
    let k (t : ι) := max (f t) (g t)
    obtain ⟨z,hz,hzw⟩ := glue A β (fun t => P t ^ k t)
      (pairwise_prime_pow hp hi k) w (fun i => (hw i).1)
    refine ⟨z,hz,fun t => ⟨?_,?_⟩⟩
    · have h1 : z - w t ∈ P t ^ f t :=
        Ideal.pow_le_pow_right (le_max_left _ _) (hzw t)
      simpa using add_mem h1 (hw t).2.1
    · have h1 : z - w t ∈ P t ^ g t :=
        Ideal.pow_le_pow_right (le_max_right _ _) (hzw t)
      rw [show z+η = z-w t+(w t+η) by ring]
      exact add_mem h1 (hw t).2.2

omit [Fintype ι] in
lemma inf_factorization (ha : A ≠ 0) (hp : ∀ t, Prime (P t)) (hi : Function.Injective P)
    (k : ι → ℕ) (s : Finset ι) :
    A ⊓ (∏ t ∈ s, P t ^ k t) = A * ∏ t ∈ s, P t ^ (k t - val A (P t)) := by
  have eqn (e : ι → ℕ) := IsDedekindDomain.inf_pow_eq_prod_of_prime s P e
    (fun t _ => hp t) (fun _ _ _ _ h => hi.ne h)
  rw [← eqn k, ← eqn (fun t => k t - val A (P t))]
  clear eqn
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, Ideal.mul_inf, ← ih, ← inf_eq ha (hp t)]
    exact le_antisymm
      (le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
              (le_inf inf_le_left (inf_le_right.trans inf_le_right)))
      (le_inf (inf_le_left.trans inf_le_left)
              (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))

lemma joint_coset (ha : A ≠ 0) (hp : ∀ t, Prime (P t)) (hi : Function.Injective P)
    {u : R} (hu : Joint A β η P f g u) (z : R) :
    Joint A β η P f g z ↔ z - u ∈ A * ∏ t, P t ^ (max (f t) (g t) - val A (P t)) := by
  rw [← inf_factorization ha hp hi (fun t => max (f t) (g t)),
    ← IsDedekindDomain.inf_pow_eq_prod_of_prime univ P (fun t => max (f t) (g t))
      (fun t _ => hp t) (fun _ _ _ _ h => hi.ne h),
    Ideal.mem_inf, Finset.inf_eq_iInf]
  simp only [Ideal.mem_iInf, mem_univ, forall_true_left]
  constructor
  · intro hz
    refine ⟨by simpa using sub_mem hz.1 hu.1, ?_⟩
    intro t
    rcases le_total (f t) (g t) with h | h
    · rw [max_eq_right h]
      simpa using sub_mem (hz.2 t).2 (hu.2 t).2
    · rw [max_eq_left h]
      exact sub_mem (hz.2 t).1 (hu.2 t).1
  · rintro ⟨hz,h⟩
    refine ⟨?_,fun t => ⟨?_,?_⟩⟩
    · rw [show z-β = (z-u)+(u-β) by ring]
      exact add_mem hz hu.1
    · have h1 : z-u ∈ P t ^ f t := Ideal.pow_le_pow_right (le_max_left _ _) (h t)
      simpa using add_mem h1 (hu.2 t).1
    · have h2 : z-u ∈ P t ^ g t := Ideal.pow_le_pow_right (le_max_right _ _) (h t)
      rw [show z+η = (z-u)+(u+η) by ring]
      exact add_mem h2 (hu.2 t).2

variable [Module.Finite ℤ R]

theorem joint_H (ha : A ≠ 0) (hp : ∀ t, Prime (P t)) (hi : Function.Injective P)
    (β η : R) (f g : ι → ℕ) :
    (∏ t, H A β η (P t) (f t) (g t)) =
      if ∃ z, Joint A β η P f g z then
        (Ideal.absNorm A : ℝ) / Ideal.absNorm (A * ∏ t,
          P t ^ (max (f t) (g t) - val A (P t))) else 0 := by
  split
  · rename_i hex
    obtain ⟨z,hz⟩ := hex
    have h (t : ι) := H_value ha (hp t) (joint_event hz t)
    simp only [h, div_pow, one_pow, prod_div_distrib, prod_const_one, map_mul, map_prod,
      map_pow, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
    have ha0 : 0 < (Ideal.absNorm A:ℝ) := by exact_mod_cast (gnorm_pos_iff A).mpr ha
    field_simp
  · rename_i h
    rw [joint_iff hp hi] at h
    push Not at h
    obtain ⟨t,ht⟩ := h
    exact prod_eq_zero (mem_univ t) (H_zero ht)

def shifted (A : Ideal R) (P : ι → Ideal R) (z : R) (a : ι → ℕ) : ι → ℕ :=
  fun t => base A (P t) z + a t

omit [Module.Finite ℤ R] in
theorem shifted_coset (ha : A ≠ 0) (hp : ∀ t, Prime (P t)) (hi : Function.Injective P)
    {a b : ι → ℕ} {u : R}
    (hu : Joint A β η P (shifted A P β a) (shifted A P (β+η) b) u) (z : R) :
    Joint A β η P (shifted A P β a) (shifted A P (β+η) b) z ↔
      z - u ∈ A * ∏ t, P t ^ max (a t) (b t) := by
  have he (t : ι) := Event.offset ha (hp t) (i := a t) (j := b t) (joint_event hu t)
  rw [joint_coset ha hp hi hu]
  simp only [shifted, he]

theorem shifted_H (ha : A ≠ 0) (hp : ∀ t, Prime (P t)) (hi : Function.Injective P)
    (β η : R) (a b : ι → ℕ) :
    (∏ t, H A β η (P t) (base A (P t) β + a t) (base A (P t) (β+η) + b t)) =
      if ∃ z, Joint A β η P (shifted A P β a) (shifted A P (β+η) b) z then
        (Ideal.absNorm A : ℝ) / Ideal.absNorm (A * ∏ t, P t ^ max (a t) (b t)) else 0 := by
  have hr := joint_H ha hp hi β η (shifted A P β a) (shifted A P (β+η) b)
  refine hr.trans ?_
  split
  · rename_i hex
    obtain ⟨z,hz⟩ := hex
    have he (t : ι) := Event.offset ha (hp t) (i := a t) (j := b t) (joint_event hz t)
    simp only [shifted, he]
  · rfl

end
end OgpSjKub

namespace OgpSjKub
noncomputable section
open Finset OgpSjIdeal Real
open scoped Classical
variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]

variable (R) [CharZero R] [Module.Free ℤ R] in
theorem reduction : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, exp 1 ≤ X →
    ∀ P : Finset (Ideal R), P ⊆ primes R X →
    ∀ A : Ideal R, A ≠ 0 → ∀ β η : R,
    ∀ μ : Expect (↥P × Bool), Monotone μ →
    (∀ a ∈ block (↥P × Bool) ⌈1000 * log (log X)⌉₊,
      |μ (above a) - ∏ t : P, localH A β η t.val (a (t,false)) (a (t,true))| ≤
        exp (-50*log (log X)) * major (fun p : P => Ideal.absNorm p.val) a) →
    ∀ T : Finset (↥P → ℕ × ℕ),
      |μ (hit (T.image flatV)) - ∑ v ∈ T, ∏ t : P,
        mass A β η t.val (base A t.val β + (v t).1) (base A t.val (β+η) + (v t).2)| ≤
      C / (log X)^10 := by
  obtain ⟨C,hc,hc'⟩ := K_compare R
  refine ⟨C,hc,?_⟩
  intro X hx P hp A ha β η μ hm hd T
  let k := ⌈1000 * log (log X)⌉₊
  let b (v : ↥P → ℕ × ℕ) := univ.sup (fun t => max (v t).1 (v t).2)
  let M := max k (T.sup b) + 1
  let F (t : P) := localH A β η t.val
  have hP (t : P) : Prime t.val := (mem_primes.mp (hp t.property)).1
  have ht : ∀ v ∈ T, ∀ i, (v i).1 < M ∧ (v i).2 < M := by
    intro v hv i
    have hv' : b v ≤ T.sup b := le_sup hv
    have hi : max (v i).1 (v i).2 ≤ b v := le_sup (f := fun t => max (v t).1 (v t).2) (mem_univ i)
    unfold M;omega
  have hr (a : ↥P × Bool → ℕ) (h : a ∈ block (↥P × Bool) k) :
      model F M (above a) = ∏ t, F t (a (t,false)) (a (t,true)) := by
    apply model_above
    intro i
    have hh := in_rect.mp (mem_filter.mp h).1 i
    exact le_trans hh ((le_max_left _ _).trans (Nat.le_succ _))
  have hn := model_mono (h := F) (M := M) fun t => local_pos ha (hP t) β η M
  have hu : ∀ a ∈ block (↥P × Bool) k,
      model F M (above a) ≤ major (fun p : P => Ideal.absNorm p.val) a := by
    intro a h
    rw [hr a h]
    exact prod_le_prod₀ (fun _ _ => H_nonneg ..) (fun t _ => H_tail ha (hP t) β η _ _)
  have hh := hc' X hx P hp μ (model F M) hm hn (T.image flatV) _ (exp_pos _).le le_rfl hu
    (fun a h => by rw [hr a h];exact hd a h)
  rw [model_hit F M T ht] at hh
  simp only [F,local_diff] at hh
  exact hh

end
end OgpSjKub

namespace OgpSjKub
noncomputable section
open Finset Filter Real
open scoped Classical

private lemma k_growth {n : ℕ} (hn : 0 < n) :
    ∀ᶠ X : ℝ in atTop, 1 < X ∧ 1 ≤ log (log X) ∧
      100000*(n:ℝ)*log (log X) ≤ log X := by
  have h := (Real.isLittleO_log_id_atTop.def (show 0 < (1:ℝ)/(100000*n) by positivity))
  filter_upwards [eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually h,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop (1:ℝ))]
    with X hx he hv
  change 1 ≤ log (log X) at hv
  refine ⟨hx,hv,?_⟩
  change ‖log (log X)‖ ≤ 1/(100000*(n:ℝ)) * ‖log X‖ at he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (log_pos hx),
    abs_of_nonneg (show 0 ≤ log (log X) by linarith),one_div,inv_mul_eq_div,
    le_div_iff₀ (by positivity),mul_comm] at he
  exact he

lemma k_scale {n : ℕ} (hn : 0 < n) :
    ∀ᶠ X : ℝ in atTop,
    let Y := X^(1/(100000*n*log (log X)))
    let k := ⌈1000*log (log X)⌉₊
    2 ≤ Y ∧ Y ≤ X ∧ Y^k ≤ X^(1/4:ℝ) := by
  filter_upwards [k_growth hn] with X hx
  obtain ⟨hx,hv,hl⟩ := hx
  intro Y k
  have h0 : 0 < X := by linarith
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh := le_mul_of_one_le_left (by linarith : 0 ≤ log (log X)) hn'
  have hd : 1 ≤ 100000*(n:ℝ)*log (log X) := by linarith
  have hd' : 0 < 100000*(n:ℝ)*log (log X) := by linarith
  refine ⟨?_,?_,?_⟩
  · refine (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1]).trans ?_
    unfold Y
    rw [Real.rpow_def_of_pos h0, exp_le_exp, ← mul_div_assoc, mul_one, le_div_iff₀ hd',one_mul]
    exact hl
  · exact rpow_le_self_of_one_le hx.le (one_div_le_one_div_of_le zero_lt_one hd |>.trans
      (by norm_num))
  · have ht : (k:ℝ) < 1000*log (log X) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    unfold Y
    rw [← Real.rpow_mul_natCast h0.le]
    apply rpow_le_rpow_of_exponent_le hx.le
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hd']
    linarith

lemma k_decay {n : ℕ} (hn : 0 < n) (D : ℝ) :
    ∀ᶠ X : ℝ in atTop, D * X^(1-1/(2*n:ℝ)) ≤ X * exp (-50*log (log X)) := by
  filter_upwards [k_growth hn,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop D)]
    with X hx hD
  obtain ⟨hx,hv,hl⟩ := hx
  change D ≤ log (log X) at hD
  have h0 : 0 < X := by linarith
  have hD' : D ≤ exp (log (log X)) := hD.trans (by linarith [add_one_le_exp (log (log X))])
  refine le_trans (mul_le_mul_of_nonneg_right hD' (by positivity)) ?_
  rw [Real.rpow_def_of_pos h0,← exp_add]
  have he : 51*log (log X) ≤ log X / (2*n:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0 ≤ log (log X) by linarith)
    linarith
  calc
    _ ≤ exp (log X + -50 * log (log X)) := by
      rw [exp_le_exp,mul_sub, mul_one, ← mul_div_assoc,mul_one]
      linarith only [he]
    _ = _ := by rw [exp_add,exp_log h0]

lemma k_norm {ι R : Type} [Fintype ι] [CommRing R] [IsDedekindDomain R]
    {X Y : ℝ} {k : ℕ} (hx : 0 < X) (hy : 2 ≤ Y) (hyx : Y^k ≤ X^(1/4:ℝ))
    {A : Ideal R} (ha : (Ideal.absNorm A:ℝ) ≤ X^(1/4:ℝ)) {P : ι → Ideal R}
    (hp : ∀ t, (Ideal.absNorm (P t) : ℝ) ≤ Y)
    {a : ι × Bool → ℕ} (ha' : a ∈ block (ι × Bool) k) :
    (Ideal.absNorm (A * ∏ t, P t ^ max (a (t,false)) (a (t,true))) : ℝ) ≤
      X^(1/2:ℝ) := by
  let f := fun t => max (a (t,false)) (a (t,true))
  have hs : ∑ t, f t ≤ k := by
    have h := in_block.mp ha'
    rw [deg,Fintype.sum_prod_type] at h
    refine le_trans (sum_le_sum ?_) h
    intro i _
    rw [Fintype.sum_bool]
    unfold f
    omega
  simp only [map_mul,map_prod,map_pow,Nat.cast_mul,Nat.cast_prod,Nat.cast_pow]
  have ht : (∏ t, (Ideal.absNorm (P t):ℝ) ^ f t) ≤ X^(1/4:ℝ) := by
    calc
      _ ≤ ∏ t, Y ^ f t := prod_le_prod₀ (fun _ _ => by positivity)
        (fun t _ => pow_le_pow_left₀ (by positivity) (hp t) _)
      _ ≤ Y^k := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ (by linarith) hs
      _ ≤ _ := hyx
  refine (mul_le_mul ha ht (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hx]
  norm_num

end
end OgpSjKub

namespace OgpSjKub
noncomputable section
open Filter Real

theorem k_dom {n : ℕ} (hn : 0 < n) (D c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, let E := Real.exp (-50*Real.log (Real.log X))
    0 < E ∧ E ≤ 1 ∧ ∀ M : ℝ, c*X ≤ M →
      0 < M ∧ D * X^(1-1/(2*n:ℝ)) ≤ E*M/4 := by
  filter_upwards [k_decay hn (4*D/c),eventually_ge_atTop (exp 1)] with X hd hx
  have hx' := lt_of_lt_of_le (exp_pos 1) hx
  have hl := log_le_log (exp_pos 1) hx
  rw [log_exp] at hl
  intro E
  have hE : 0 < E := exp_pos _
  refine ⟨hE,exp_le_one_iff.mpr (by linarith [log_nonneg hl]),?_⟩
  intro M hM
  refine ⟨lt_of_lt_of_le (mul_pos hc hx') hM,?_⟩
  change _ ≤ X * E at hd
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hd
  linarith only [hd,mul_le_mul_of_nonneg_left hM hE.le]

theorem k_quarter {X : ℝ} (hx : 1 ≤ X) :
    X^(1/4:ℝ) ≤ X^(1/2:ℝ) :=
  rpow_le_rpow_of_exponent_le hx (by norm_num)

end
end OgpSjKub

namespace OgpSjKub
noncomputable section
open Finset OgpSjIdeal Real
open scoped Classical

lemma ratio {A D T S U E : ℝ} (ha : 0 < A) (hd : 0 < D) (ht : 0 < T)
    (he : 0 < E) (he1 : E ≤ 1)
    (hs : |A*S-T| ≤ E*T/4) (hu : |D*U-T| ≤ E*T/4) :
    |U/S - A/D| ≤ E * (A/D) := by
  have ht1 : E*T ≤ T := mul_le_of_le_one_left ht.le he1
  have has : T/2 ≤ A*S := by linarith [(abs_le.mp hs).1]
  have hsp : 0 < S := pos_of_mul_pos_right (by linarith : 0 < A*S) ha.le
  have h1 : |D*U-A*S| ≤ E * (A*S) := by
    have hx := mul_le_mul_of_nonneg_left has he.le
    obtain ⟨h2,h3⟩ := abs_le.mp hs
    obtain ⟨h4,h5⟩ := abs_le.mp hu
    rw [abs_le];constructor <;> linarith
  rw [div_sub_div _ _ hsp.ne' hd.ne',abs_div,abs_of_pos (mul_pos hsp hd),
    div_le_iff₀ (mul_pos hsp hd), mul_comm U D, mul_comm S A]
  refine h1.trans_eq ?_
  field_simp

variable {R ι : Type} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R] [Fintype ι]
lemma rate {A : Ideal R} (ha : A ≠ 0) (P : ι → Ideal R) 
    (a : ι × Bool → ℕ) :
    (Ideal.absNorm A : ℝ) / Ideal.absNorm (A * ∏ t, P t ^ max (a (t,false)) (a (t,true))) =
    major (fun t => Ideal.absNorm (P t)) a := by
  have hn : (Ideal.absNorm A:ℝ) ≠ 0 := by exact_mod_cast (gnorm_pos_iff A).mpr ha |>.ne'
  simp only [map_mul,map_prod,map_pow,Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,major,
    one_div,inv_pow,prod_inv_distrib]
  rw [← div_div,div_self hn,one_div]

end
end OgpSjKub
