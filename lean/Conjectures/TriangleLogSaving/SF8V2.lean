import Mathlib
import Conjectures.TriangleLogSaving.SF1V2
import Conjectures.TriangleLogSaving.SF5
import Conjectures.TriangleLogSaving.SF7V2

/- The finite progression model has a rational-frequency expansion by Poisson
   summation. The mesh at fixed D is large on the Y scale, so integration by
   parts removes the non-diagonal terms uniformly in the allowed Y interval.
   Unique square-parts of denominators turn diagonal frequencies into triples.
   The arithmetic majorant and weighted Riemann limit give their limiting sum.
   The final two truncations are removed by weighted quadratic inequalities in
   the prescribed order: first choose D large, then h large depending on D. -/

section
noncomputable section
namespace FareySpec
open FreqLift FreqBlock Finset MeasureTheory
def μ (r : ℕ) : ℝ := ArithmeticFunction.moebius r

def T (Φ : ℝ → ℝ) (a D : ℕ) (h Y y : ℝ) :=
 (∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 ⌊h^(51/100:ℝ)⌋₊,
   let M := d*r^2
   ((c a d*μ r:ℝ):ℂ) * ∑' q : ℤ,
     (((if (M:ℤ) ∣ q then 1 else 0) - 1/(M:ℝ) : ℝ):ℂ)*k Φ a h Y y q)
 / (((a:ℝ)*H a h y:ℝ):ℂ)
def g (a : ℕ) (u : ℚ) (p : ℕ × ℕ) : ℝ :=
 if 0 < p.1 ∧ 0 < p.2 ∧ (u/(a:ℚ)).den ∣ p.1*p.2^2 then
   c a p.1 * μ p.2 / ((a:ℝ)*(p.1:ℝ)*(p.2:ℝ)^2) else 0
def V (a : ℕ) (u : ℚ) := ∑' p, g a u p
def L (t : ℕ) : ℝ := ∏ p ∈ t.primeFactors,
 let x := (p:ℝ)
 let u := (x/(x-1))^2
 u/((1-1/x)*(1+u/x))
def f (n t : ℕ) : ℝ := if Squarefree t ∧ Nat.Coprime n t then (L t)^2 else 0
def ρ (n : ℕ) := ∏' p : ℕ, if p.Prime then (1-1/(p:ℝ))*(1+f n p/(p:ℝ)) else 1
def cut (a D : ℕ) (h : ℝ) (u : ℚ) :=
  ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 ⌊h^(51/100:ℝ)⌋₊, g a u (d,r)
def I (Φ W : ℝ → ℝ) := (∫ y : ℝ, W y * y^3) * (∫ x : ℝ, Real.sqrt x * (Φ x)^2) / 2
def J (Φ W : ℝ → ℝ) (s : ℝ) := ∫ y : ℝ, W y * (Φ (s/y^2))^2
def C (a b : ℕ) (p : ℕ × ℕ) : ℝ :=
 let r := p.1
 let m := p.2
 let u := (r:ℚ)/(m:ℚ)
 if 0 < r ∧ 0 < m ∧ Nat.Coprime r m ∧ Squarefree m then
   ρ (a*b*r*m)*((m:ℝ)/(r:ℝ))^(3/2:ℝ)*V a u*V b u else 0

def bound (D : ℕ) (h : ℝ) := D*⌊h^(51/100:ℝ)⌋₊^2
def grid (D : ℕ) (h : ℝ) : Finset ℚ :=
  let K := bound D h
  ((Icc 1 (5*K) ×ˢ Icc 1 K).image (fun p => (p.1:ℚ)/(p.2:ℚ))).filter
    (fun u => 0<u ∧ (u:ℝ) ≤ 5/h)
def wave (Φ : ℝ → ℝ) (h Y : ℝ) (u : ℚ) (y : ℝ) :=
  (Φ (h*(u:ℝ)/y^2):ℂ)*e (-2*Real.pi*(u:ℝ)*Y/y)

end FareySpec
end
end

section
namespace FareySpec
open Finset
open scoped BigOperators

def validTriple (p : (ℕ × ℕ) × ℕ) : Prop :=
  0 < p.1.1 ∧ 0 < p.1.2 ∧ 0 < p.2 ∧
  Nat.Coprime p.1.1 (p.1.2 * p.2) ∧ Squarefree (p.1.2 * p.2)

def ratTriple (p : (ℕ × ℕ) × ℕ) : ℚ :=
  (p.1.1 : ℚ) / ((p.1.2 : ℚ) * (p.2 : ℚ)^2)

private lemma triple_coprime_pow (r m t : ℕ) :
    Nat.Coprime r (m * t^2) ↔ Nat.Coprime r (m*t) := by
  simp [Nat.coprime_mul_iff_right]

private lemma triple_split_inj {m t m' t' : ℕ} (h : m * t^2 = m' * t'^2)
    (h1 : Squarefree (m*t)) (h2 : Squarefree (m'*t')) : m = m' ∧ t = t' := by
  have hm : m ≠ 0 := (mul_ne_zero_iff.mp h1.ne_zero).1
  have ht : t ≠ 0 := (mul_ne_zero_iff.mp h1.ne_zero).2
  have hm' : m' ≠ 0 := (mul_ne_zero_iff.mp h2.ne_zero).1
  have ht' : t' ≠ 0 := (mul_ne_zero_iff.mp h2.ne_zero).2
  have hp (p : ℕ) : m.factorization p = m'.factorization p ∧
      t.factorization p = t'.factorization p := by
    have hf := congrArg (fun n : ℕ => n.factorization p) h
    simp only [Nat.factorization_mul hm (pow_ne_zero _ ht),
      Nat.factorization_mul hm' (pow_ne_zero _ ht'), Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at hf
    have hs1 := h1.natFactorization_le_one p
    have hs2 := h2.natFactorization_le_one p
    simp only [Nat.factorization_mul hm ht, Nat.factorization_mul hm' ht',
      Finsupp.add_apply] at hs1 hs2
    constructor <;> omega
  exact ⟨Nat.eq_of_factorization_eq hm hm' fun p => (hp p).1,
    Nat.eq_of_factorization_eq ht ht' fun p => (hp p).2⟩

lemma triple_inj : Set.InjOn ratTriple {p | validTriple p} := by
  rintro ⟨⟨r,m⟩,t⟩ h ⟨⟨r',m'⟩,t'⟩ h' he
  obtain ⟨_,hm,ht,hc,hs⟩ := h
  obtain ⟨_,hm',ht',hc',hs'⟩ := h'
  change (r:ℚ) / ((m:ℚ)*(t:ℚ)^2) = (r':ℚ) / ((m':ℚ)*(t':ℚ)^2) at he
  have he' : (((r:ℕ):ℤ):ℚ) / (((m*t^2:ℕ):ℤ):ℚ) =
      (((r':ℕ):ℤ):ℚ) / (((m'*t'^2:ℕ):ℤ):ℚ) := by
    simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_pow, Nat.cast_mul, Nat.cast_pow] using he
  have hpos : 0 < (((m*t^2:ℕ):ℤ)) := Int.natCast_pos.mpr (Nat.mul_pos hm (pow_pos ht _))
  have hpos' : 0 < (((m'*t'^2:ℕ):ℤ)) := Int.natCast_pos.mpr (Nat.mul_pos hm' (pow_pos ht' _))
  have ⟨hr,hd⟩ := Rat.div_int_inj hpos hpos'
    (by simpa only [Int.natAbs_natCast] using (triple_coprime_pow r m t).mpr hc)
    (by simpa only [Int.natAbs_natCast] using (triple_coprime_pow r' m' t').mpr hc') he'
  have hden : m*t^2 = m'*t'^2 := Int.ofNat.inj hd
  obtain ⟨he₁,he₂⟩ := triple_split_inj hden hs hs'
  have he₀ : r = r' := Int.ofNat.inj hr
  subst r'; subst m'; subst t'
  rfl

private lemma squareProd_factor (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (p : ℕ) :
    (∏ q ∈ s, q).factorization p = if p ∈ s then 1 else 0 := by
  rw [Nat.factorization_prod_apply (g := fun q : ℕ => q) (fun q hq => (hs q hq).ne_zero)]
  calc
    _ = ∑ q ∈ s, if q = p then 1 else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [ (hs q hq).factorization, Finsupp.single_apply]
    _ = _ := by simp

private lemma split_cubeFree (n : ℕ) (hn : n ≠ 0)
    (hc : ¬ ∃ p : ℕ, p.Prime ∧ p^3 ∣ n) : ∃ m t : ℕ,
    0 < m ∧ 0 < t ∧ Squarefree (m*t) ∧ m*t^2 = n := by
  let s1 := n.primeFactors.filter (fun p => n.factorization p = 1)
  let s2 := n.primeFactors.filter (fun p => n.factorization p = 2)
  let m := ∏ p ∈ s1, p
  let t := ∏ p ∈ s2, p
  have hs1 (p : ℕ) (hp : p ∈ s1) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
  have hs2 (p : ℕ) (hp : p ∈ s2) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hs1 p hp).ne_zero
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hs2 p hp).ne_zero
  have h1 (p : ℕ) : m.factorization p = if p ∈ s1 then 1 else 0 :=
    squareProd_factor s1 hs1 p
  have h2 (p : ℕ) : t.factorization p = if p ∈ s2 then 1 else 0 :=
    squareProd_factor s2 hs2 p
  have hs : Squarefree (m*t) := by
    apply Nat.squarefree_of_factorization_le_one (mul_ne_zero hm ht)
    intro p
    simp only [Nat.factorization_mul hm ht, Finsupp.add_apply, h1, h2]
    by_cases h : p ∈ s1
    · have hh : p ∉ s2 := fun h' => by
        have a := (Finset.mem_filter.1 h).2
        have b := (Finset.mem_filter.1 h').2
        omega
      simp [h,hh]
    · simp [h]; split <;> omega
  refine ⟨m,t,Nat.pos_of_ne_zero hm,Nat.pos_of_ne_zero ht,hs,?_⟩
  apply Nat.eq_of_factorization_eq (mul_ne_zero hm (pow_ne_zero _ ht)) hn
  intro p
  have hb : n.factorization p ≤ 2 := by
    by_cases hp : p.Prime
    · by_contra hh
      exact hc ⟨p,hp,(hp.pow_dvd_iff_le_factorization hn).2 (by omega)⟩
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hx (k : ℕ) (hk : 0 < k) (he : n.factorization p = k) : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.2 (he.symm ▸ hk.ne')
  simp only [Nat.factorization_mul hm (pow_ne_zero _ ht), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, h1, h2]
  rcases (show n.factorization p = 0 ∨ n.factorization p = 1 ∨ n.factorization p = 2 by omega)
    with h | h | h
  · simp [s1,s2,h]
  · simp [s1,s2,h,hx 1 (by decide) h]
  · simp [s1,s2,h,hx 2 (by decide) h]

lemma triple_surj (u : ℚ) (hu : 0 < u)
    (hc : ¬ ∃ p : ℕ, p.Prime ∧ p^3 ∣ u.den) :
    ∃ p, validTriple p ∧ ratTriple p = u := by
  obtain ⟨m,t,hm,ht,hs,hd⟩ := split_cubeFree u.den u.den_ne_zero hc
  let r := u.num.natAbs
  have hnum : 0 < u.num := Rat.num_pos.mpr hu
  have hr : 0 < r := Int.natAbs_pos.mpr hnum.ne'
  have hcast : (r:ℤ) = u.num := Int.natAbs_of_nonneg hnum.le
  have hcop : Nat.Coprime r (m*t^2) := hd ▸ u.reduced
  refine ⟨((r,m),t), ⟨hr,hm,ht,(triple_coprime_pow r m t).1 hcop,hs⟩,?_⟩
  change (r:ℚ) / ((m:ℚ)*(t:ℚ)^2) = u
  rw [← Nat.cast_pow, ← Nat.cast_mul, hd]
  rw [← Int.cast_natCast, hcast, Rat.num_div_den]


open scoped Classical in
lemma triple_sum (g : ℚ → ℝ) (hg : ∀ u, u ≤ 0 → g u = 0)
    (hc : ∀ u : ℚ, (∃ p : ℕ, p.Prime ∧ p^3 ∣ u.den) → g u = 0) (S : ℝ)
    (hs : HasSum (fun p => if validTriple p then g (ratTriple p) else 0) S) : HasSum g S := by
  let A : Set ((ℕ × ℕ) × ℕ) := {p | validTriple p}
  let B : Set ℚ := ratTriple '' A
  let e : A ≃ B := Equiv.ofBijective (fun p => ⟨ratTriple p, ⟨p, p.property, rfl⟩⟩) (by
    constructor
    · intro p q he
      exact Subtype.ext (triple_inj p.property q.property (congrArg Subtype.val he))
    · rintro ⟨u,p,hp,rfl⟩
      exact ⟨⟨p,hp⟩,rfl⟩)
  have hsupport : Function.support g ⊆ B := by
    intro u hu
    have hn : g u ≠ 0 := hu
    have hp : 0 < u := lt_of_not_ge (fun hh => hn (hg u hh))
    have hcu : ¬ ∃ p : ℕ, p.Prime ∧ p^3 ∣ u.den := fun hh => hn (hc u hh)
    obtain ⟨p,hp',hu'⟩ := triple_surj u hp hcu
    exact ⟨p,hp',hu'⟩
  have hA : HasSum (fun p : A => g (ratTriple p)) S :=
    (hasSum_subtype_iff_indicator (s := A) (f := fun p => g (ratTriple p))).mpr (by
      have heq : A.indicator (fun p => g (ratTriple p)) =
          (fun p => if validTriple p then g (ratTriple p) else 0) := by
        funext p
        by_cases hp : validTriple p <;> simp [A, hp]
      rw [heq]
      exact hs)
  apply (hasSum_subtype_iff_of_support_subset hsupport).mp
  exact e.hasSum_iff.mp hA

end FareySpec
end

section
noncomputable section
namespace FareySpec
open FreqLift FreqBlock MeasureTheory

lemma j_neg (Φ W : ℝ → ℝ) (hΦ : FreqBlock.valid Φ) {s : ℝ} (hs : s ≤ 0) :
    J Φ W s = 0 := by
  have ht : ∀ y : ℝ, Φ (s/y^2) = 0 := by
    intro y
    apply hΦ.2
    exact fun hy => (not_lt_of_ge (show s/y^2 ≤ 1 from
      (div_nonpos_of_nonpos_of_nonneg hs (sq_nonneg y)).trans zero_le_one)) hy.1
  simp [J, ht]

lemma j_outside (Φ W : ℝ → ℝ) (hΦ : FreqBlock.valid Φ)
    (hw : ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1)
    {s : ℝ} (hs : J Φ W s ≠ 0) : 1 < s ∧ s < 5 := by
  by_contra hbad
  apply hs
  have ht : ∀ y : ℝ, W y * Φ (s / y^2)^2 = 0 := by
    intro y
    by_cases hy : y ∈ Set.Ioo (1:ℝ) (3/2)
    · have h1 := hy.1
      have h2 := hy.2
      have hp : 0 < y^2 := by
        have : 0 < y := by linarith
        positivity
      have hz : Φ (s/y^2) = 0 := by
        apply hΦ.2
        intro hh
        apply hbad
        have ha := (lt_div_iff₀ hp).mp hh.1
        have hb := (div_lt_iff₀ hp).mp hh.2
        constructor <;> nlinarith
      rw [hz]; ring
    · rw [(hw y).1 hy, zero_mul]
  simp [J, ht]

lemma j_height (Φ W : ℝ → ℝ) (hΦ : FreqBlock.valid Φ)
    (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, 0 ≤ J Φ W s ∧ J Φ W s ≤ M := by
  have hc : HasCompactSupport W := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (1:ℝ)) (b := 3/2))
    intro y hy
    exact Set.Ioo_subset_Icc_self (by
      by_contra he
      exact hy ((hw y).1 he))
  have hi : Integrable W := (hs 0).continuous.integrable_of_hasCompactSupport hc
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hΦ.1 0).continuous.continuousOn
  have hp : ∀ x, Φ x ^ 2 ≤ C^2 := by
    intro x
    by_cases hx : x ∈ Set.Ioo (1:ℝ) 2
    · have hb := hC x (Set.Ioo_subset_Icc_self hx)
      rw [Real.norm_eq_abs] at hb
      simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
    · rw [hΦ.2 x hx, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg C
  let M := ∫ y : ℝ, W y * C^2
  refine ⟨1+|M|, by positivity, fun s => ?_⟩
  have hnn (y : ℝ) : 0 ≤ W y * Φ (s/y^2)^2 :=
    mul_nonneg (hw y).2.1 (sq_nonneg _)
  refine ⟨integral_nonneg hnn, le_trans (b := M) ?_ (by linarith [le_abs_self M])⟩
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) (hi.mul_const (C^2))
    (Filter.Eventually.of_forall fun y => mul_le_mul_of_nonneg_left (hp _) (hw y).2.1)

theorem j_bound (Φ W : ℝ → ℝ) (hΦ : FreqBlock.valid Φ)
    (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1)
    (K : ℝ) (hK : 0 < K) : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
    (∀ T : ℕ, (∑ t ∈ Finset.Icc 1 T, f n t) ≤ K*(T:ℝ)) →
    ∀ r m : ℕ, 0 < r → 0 < m → ∀ h : ℝ, 1 ≤ h →
    let T := fun t : ℕ => f n t/(t:ℝ)^4*J Φ W (h*(r:ℝ)/((m:ℝ)*(t:ℝ)^2))
    (∀ t, 0 ≤ T t) ∧ (Function.support T).Finite ∧
    h^(3/2:ℝ)*(∑' t, T t) ≤ B*((m:ℝ)/(r:ℝ))^(3/2:ℝ) := by
  obtain ⟨M,hM,hJ⟩ := j_height Φ W hΦ hs hw
  refine ⟨25*M*K, by positivity, ?_⟩
  intro n hn r m hr hm h hh T
  let q : ℝ := h*r/m
  have hq : 0 < q := by dsimp [q]; positivity
  have hf (t : ℕ) : 0 ≤ f n t := by unfold f; split <;> positivity
  have hT (t : ℕ) : T t = f n t/(t:ℝ)^4*J Φ W (q/(t:ℝ)^2) := by
    dsimp [q, T]
    rw [div_mul_eq_div_div]
  have hwin (t : ℕ) (ht : T t ≠ 0) :
      0 < t ∧ (t:ℝ)^2 ≤ q ∧ q^2 ≤ 25*(t:ℝ)^4 := by
    have ht0 : 0 < t := Nat.pos_of_ne_zero (by
      intro h0
      exact ht (by simp [T, h0]))
    have ht2 : (0:ℝ) < (t:ℝ)^2 := by positivity
    have hne : J Φ W (q/(t:ℝ)^2) ≠ 0 := by
      intro h0
      exact ht (by rw [hT, h0, mul_zero])
    obtain ⟨hs1,hs2⟩ := j_outside Φ W hΦ hw hne
    have hq1 := (lt_div_iff₀ ht2).mp hs1
    have hq2 := (div_lt_iff₀ ht2).mp hs2
    refine ⟨ht0, by linarith, ?_⟩
    calc
      _ ≤ (5*(t:ℝ)^2)^2 := pow_le_pow_left₀ hq.le hq2.le 2
      _ = _ := by ring
  let N : ℕ := ⌊Real.sqrt q⌋₊
  have hsub : Function.support T ⊆ (↑(Finset.Icc 1 N) : Set ℕ) := by
    intro t ht
    obtain ⟨ht0,hq1,_⟩ := hwin t ht
    exact Finset.mem_Icc.mpr ⟨ht0, Nat.le_floor
      ((Real.le_sqrt (Nat.cast_nonneg _) hq.le).mpr hq1)⟩
  refine ⟨fun t => ?_, (Finset.Icc 1 N).finite_toSet.subset hsub, ?_⟩
  · exact mul_nonneg (div_nonneg (hf t) (by positivity)) (hJ _).1
  have hscale (t : ℕ) : q^2 * T t ≤ 25*M*f n t := by
    by_cases h0 : T t = 0
    · rw [h0, mul_zero]
      exact mul_nonneg (by positivity) (hf t)
    obtain ⟨ht0,_,hqt⟩ := hwin t h0
    rw [hT]
    calc
      _ ≤ 25*(t:ℝ)^4*(f n t/(t:ℝ)^4*M) := mul_le_mul hqt
        (mul_le_mul_of_nonneg_left (hJ _).2 (div_nonneg (hf t) (by positivity)))
        (mul_nonneg (div_nonneg (hf t) (by positivity)) (hJ _).1) (by positivity)
      _ = _ := by field_simp
  have hsum : q^2 * (∑' t, T t) ≤ 25*M*K*Real.sqrt q := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun t ht => by
      by_contra hbad
      exact ht (hsub hbad)), Finset.mul_sum]
    calc
      _ ≤ ∑ t ∈ Finset.Icc 1 N, 25*M*f n t := Finset.sum_le_sum fun t _ => hscale t
      _ = 25*M*(∑ t ∈ Finset.Icc 1 N, f n t) := (Finset.mul_sum _ _ _).symm
      _ ≤ 25*M*(K*Real.sqrt q) := mul_le_mul_of_nonneg_left
        ((hn N).trans (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg _)) hK.le))
        (by positivity)
      _ = _ := by ring
  have hsum' : q^(3/2:ℝ)*(∑' t, T t) ≤ 25*M*K := by
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.2 hq)).mp
    have hcomb : q^(3/2:ℝ)*Real.sqrt q = q^2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq, show (3/2:ℝ)+1/2 = (2:ℕ) by norm_num,
        Real.rpow_natCast]
    rw [mul_right_comm, hcomb]
    exact hsum
  calc
    _ = q^(3/2:ℝ)*(∑' t, T t)*((m:ℝ)/(r:ℝ))^(3/2:ℝ) := by
      rw [mul_right_comm, ← Real.mul_rpow hq.le (by positivity),
        show q*((m:ℝ)/r) = h by dsimp [q]; field_simp]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum' (by positivity)

end FareySpec
end
end

section
namespace FareySpec

theorem J_bound_uniform (Φ W : ℝ → ℝ) (hΦ : FreqBlock.valid Φ)
    (hW : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (h : ℝ) (u : ℚ), 1 ≤ h →
      0 ≤ J Φ W (h*(u:ℝ)) ∧ J Φ W (h*(u:ℝ)) ≤ B ∧
      (¬ (0 < u ∧ (u:ℝ) ≤ 5/h) → J Φ W (h*(u:ℝ)) = 0) := by
  obtain ⟨B,hB,hJ⟩ := j_height Φ W hΦ hW hw
  refine ⟨B,hB,fun h u hh => ⟨(hJ _).1, (hJ _).2, ?_⟩⟩
  intro hn
  by_contra hne
  obtain ⟨h1,h5⟩ := j_outside Φ W hΦ hw hne
  have hp : 0 < h := by linarith
  have hu0 : 0 < (u:ℝ) := by
    by_contra hu
    have := mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hu)
    linarith
  apply hn
  exact ⟨by exact_mod_cast hu0, (le_div_iff₀ hp).mpr (by linarith only [h5,mul_comm h (u:ℝ)])⟩

end FareySpec
end

section
noncomputable section
namespace FareySpec

lemma v_triple (a r m t : ℕ) (ha : 1 ≤ a) (hr : 0 < r) (hm : 0 < m)
    (ht : 0 < t) (hc : Nat.Coprime r (m*t)) (hs : Squarefree (m*t)) :
    V a ((r:ℚ)/((m:ℚ)*(t:ℚ)^2)) =
    if Nat.Coprime a t then μ t*L t*V a ((r:ℚ)/m)/(t:ℝ)^2 else 0 :=
  (Conjectures.TriangleLogSaving.SF5 a ha).2 r m t hr hm ht hc hs

theorem factor (a b r m t : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 0 < r)
    (hm : 0 < m) (hcop : Nat.Coprime r m) (hsq : Squarefree m) :
    (if 0 < t ∧ Nat.Coprime r (m*t) ∧ Squarefree (m*t) then
      V a ((r:ℚ)/((m:ℚ)*(t:ℚ)^2))*V b ((r:ℚ)/((m:ℚ)*(t:ℚ)^2)) else 0) =
    V a ((r:ℚ)/m)*V b ((r:ℚ)/m)*(f (a*b*r*m) t/(t:ℝ)^4) := by
  by_cases h : 0 < t ∧ Nat.Coprime r (m*t) ∧ Squarefree (m*t)
  · rw [ite_eq_left h, v_triple a r m t ha hr hm h.1 h.2.1 h.2.2,
      v_triple b r m t hb hr hm h.1 h.2.1 h.2.2]
    obtain ⟨hmt,_,hst⟩ := Nat.squarefree_mul_iff.mp h.2.2
    have hrt := (Nat.coprime_mul_iff_right.mp h.2.1).2
    have hμ : μ t ^ 2 = 1 := by
      unfold μ
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hst
    by_cases hat : Nat.Coprime a t
    · by_cases hbt : Nat.Coprime b t
      · have hfull : Nat.Coprime (a*b*r*m) t := ((hat.mul_left hbt).mul_left hrt).mul_left hmt
        rw [ite_eq_left hat, ite_eq_left hbt, f, ite_eq_left (And.intro hst hfull)]
        calc
          _ = μ t ^ 2 * (V a ((r:ℚ)/m)*V b ((r:ℚ)/m)*(L t^2/(t:ℝ)^4)) := by ring
          _ = _ := by rw [hμ, one_mul]
      · simp [f, Nat.coprime_mul_iff_left, hbt]
    · simp [f, Nat.coprime_mul_iff_left, hat]
  · have hk : ¬(Squarefree t ∧ Nat.Coprime (a*b*r*m) t) := by
      rintro ⟨hst,ht⟩
      obtain ⟨habrt,hmt⟩ := Nat.coprime_mul_iff_left.mp ht
      have hrt := (Nat.coprime_mul_iff_left.mp habrt).2
      exact h ⟨Nat.pos_of_ne_zero hst.ne_zero, hcop.mul_right hrt,
        Nat.squarefree_mul_iff.mpr ⟨hmt,hsq,hst⟩⟩
    simp [h, f, hk]

end FareySpec
end
end

section
namespace FareySpec
noncomputable section

def grouped (Φ W : ℝ → ℝ) (a b : ℕ) (h : ℝ) (p : ℕ × ℕ) (t : ℕ) : ℝ :=
  let r := p.1
  let m := p.2
  if 0 < r ∧ 0 < m ∧ Nat.Coprime r m ∧ Squarefree m then
    (V a ((r:ℚ)/m)*V b ((r:ℚ)/m))*
      (f (a*b*r*m) t/(t:ℝ)^4*J Φ W (h*(r:ℝ)/((m:ℝ)*(t:ℝ)^2))) else 0

end
end FareySpec
end

section
namespace FareySpec
noncomputable section

open scoped Classical in
lemma grouped_spec (Φ W : ℝ → ℝ) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : ℝ) (p : (ℕ × ℕ) × ℕ) :
    grouped Φ W a b h p.1 p.2 =
    if validTriple p then
      V a (ratTriple p)*V b (ratTriple p)*J Φ W (h*(ratTriple p:ℝ)) else 0 := by
  rcases p with ⟨⟨r,m⟩,t⟩
  by_cases hgood : 0 < r ∧ 0 < m ∧ Nat.Coprime r m ∧ Squarefree m
  · obtain ⟨hr,hm,hcop,hsq⟩ := hgood
    have hJ : h * (ratTriple ((r,m),t):ℝ) = h*(r:ℝ)/((m:ℝ)*(t:ℝ)^2) := by
      simp [ratTriple, mul_div_assoc]
    rw [hJ]
    dsimp only [grouped]
    rw [ite_eq_left (show 0 < r ∧ 0 < m ∧ Nat.Coprime r m ∧ Squarefree m from ⟨hr,hm,hcop,hsq⟩)]
    rw [← mul_assoc, ← factor a b r m t ha hb hr hm hcop hsq]
    by_cases ht : 0 < t ∧ Nat.Coprime r (m*t) ∧ Squarefree (m*t)
    · have hv : validTriple ((r,m),t) := ⟨hr,hm,ht⟩
      rw [ite_eq_left ht, ite_eq_left hv]
      rfl
    · have hv : ¬ validTriple ((r,m),t) := fun hv => ht hv.2.2
      rw [ite_eq_right ht, ite_eq_right hv, zero_mul]
  · have hv : ¬ validTriple ((r,m),t) := by
      rintro ⟨hr,hm,_,hc,hs⟩
      exact hgood ⟨hr,hm,(Nat.coprime_mul_iff_right.mp hc).1,
        (Nat.squarefree_mul_iff.mp hs).2.1⟩
    simp [grouped, hgood, hv]

theorem regroup (Φ W : ℝ → ℝ) (hΦ : FreqBlock.valid Φ) (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : ℝ) (hh : 1 ≤ h) (S : ℝ)
    (hs : HasSum (fun p : (ℕ × ℕ) × ℕ => grouped Φ W a b h p.1 p.2) S) :
    HasSum (fun u : ℚ => V a u*V b u*J Φ W (h*(u:ℝ))) S := by
  classical
  have hn (u : ℚ) (hu : u ≤ 0) : V a u*V b u*J Φ W (h*(u:ℝ)) = 0 := by
    have h₁ : (u:ℝ) ≤ 0 := by exact_mod_cast hu
    rw [j_neg Φ W hΦ (mul_nonpos_of_nonneg_of_nonpos (by linarith) h₁), mul_zero]
  refine triple_sum _ hn ?_ S ?_
  · intro u hc
    rcases le_or_gt u 0 with hu | hu
    · exact hn u hu
    have hv : V a u = 0 := ((Conjectures.TriangleLogSaving.SF5 a ha).1 u hu).2 hc
    rw [hv, zero_mul, zero_mul]
  · simpa only [grouped_spec Φ W a b ha hb h] using hs

end
end FareySpec
end

section
open private sfC sfU sfGeo sfCm sfCp sfBound sfTest sfCS sfTS sfMS sfT sfMu sfDen from Conjectures.TriangleLogSaving.SF5
open private FreqLift.prime_count from Conjectures.TriangleLogSaving.SF1V2

noncomputable section
namespace FareySpec
open FreqLift FreqBlock Finset Filter
open scoped Classical Topology

-- Prime-power test adapted from public SF6 (74b6522715cb44e9) with exponent 1/8.
private def ds8P (n : ℕ) := (n:ℝ)^(1/8:ℝ)
private def ds8W (a d : ℕ) := |sfC a d| / ds8P d
private lemma ds8P0 {d : ℕ} (hd : 0 < d) : 0 < ds8P d := by unfold ds8P;positivity
private lemma ds8W0 (a d : ℕ) : 0 ≤ ds8W a d := by unfold ds8W ds8P;positivity
private lemma ds8Geo (a : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => ds8W a (p^(k+1)))
      (|sfU a p - 1|/ds8P p*(1-1/ds8P p)⁻¹) := by
  have h : 1 < ds8P p := Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by norm_num)
  have h1 := ds8P0 hp.pos
  refine ((hasSum_geometric_of_lt_one (by positivity : (0:ℝ) ≤ 1/ds8P p)
    ((div_lt_one h1).mpr h)).mul_left _).congr_fun ?_
  intro k
  have e : ds8P (p^(k+1)) = ds8P p ^ (k+1) := by
    rw [ds8P,ds8P,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_mul_natCast (by positivity),mul_comm (↑(k+1:ℕ):ℝ)]
  rw [ds8W,sfCp a hp,e,pow_succ]
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,div_eq_mul_inv,mul_inv]
  ring

private lemma ds8WS (a : ℕ) (ha : 0 < a) : Summable (ds8W a) := by
  let C := (1-1/ds8P 2)⁻¹
  have h2 : 1 < ds8P 2 := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hc : 0 < C := inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr h2))
  have ht : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ds8W a (p^k)) :=
    fun {_} hp => (summable_nat_add_iff 1).mp (ds8Geo a hp).summable
  refine sfTest _ (fun p => (((a:ℝ)+8)*C)*(1/(p:ℝ)^(1+1/8:ℝ))) (ds8W0 a)
    (by simp [ds8W]) (by simp [ds8W,ds8P,(sfCm a).map_one]) ?_ ht
    ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 1+1/8)).mul_left _)
    (fun p => by positivity) ?_
  · intro m n h
    rw [ds8W,ds8W,ds8W,(sfCm a).map_mul_of_coprime h,abs_mul,div_mul_div_comm]
    simp only [ds8P,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  intro p hp
  have hm : ds8P 2 ≤ ds8P p := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp.two_le) (by norm_num)
  have h : 0 < ds8P p := ds8P0 hp.pos
  have h0 := hp.pos
  have hi : 0 < 1-1/ds8P p := sub_pos.mpr ((div_lt_one h).mpr (h2.trans_le hm))
  have hj : (1-1/ds8P p)⁻¹ ≤ C := by
    unfold C
    exact inv_anti₀ (by rw [sub_pos,div_lt_one (by linarith)];exact h2)
      (sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hm) _)
  have he : ds8W a 1 = 1 := by simp [ds8W,ds8P,(sfCm a).map_one]
  rw [(ht hp).tsum_eq_zero_add,(ds8Geo a hp).tsum_eq,pow_zero,he]
  gcongr 1 + ?_
  refine (mul_le_mul (div_le_div_of_nonneg_right (sfBound a ha hp) h.le) hj
    (inv_nonneg.mpr hi.le) (by positivity)).trans_eq ?_
  rw [Real.rpow_add (by positivity : 0 < (p:ℝ)),Real.rpow_one,ds8P]
  ring



private lemma c_e (a d : ℕ) : c a d = sfC a d := by rfl

private lemma white (a : ℕ) (ha : 0 < a) :
    Summable (fun d : ℕ => |c a d| / (d:ℝ)^(1/8:ℝ)) := by
  simp only [c_e]
  exact ds8WS a ha

lemma g_abs (a : ℕ) (ha : 0 < a) (u : ℚ) : Summable (fun p => |g a u p|) := by
  have hr := (sfTS a (u/(a:ℚ)).den ha).abs.div_const (a:ℝ)
  refine hr.congr ?_
  rintro ⟨d,r⟩
  simp only [g,sfT,← c_e,show sfMu = μ from rfl]
  by_cases d0 : d = 0
  · simp [d0]
  by_cases r0 : r = 0
  · simp [r0]
  simp only [Nat.pos_of_ne_zero d0,Nat.pos_of_ne_zero r0,true_and]
  split
  · simp only [abs_mul,abs_div,abs_pow,Nat.abs_cast]
    ring
  · simp

private lemma divisor_sum : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 0 < n →
    (∑ m ∈ n.divisors.filter Squarefree, (m:ℝ)^(3/4:ℝ)) ≤ B*(n:ℝ)^(7/8:ℝ) := by
  obtain ⟨B,hB,hb⟩ := FreqLift.prime_count
  refine ⟨B,hB,fun n hn => ?_⟩
  let s := n.divisors.filter Squarefree
  have hi : s.card ≤ n.primeFactors.powerset.card := by
    apply card_le_card_of_injOn Nat.primeFactors
    · intro m hm
      exact mem_powerset.mpr (Nat.primeFactors_mono
        (Nat.mem_divisors.mp (mem_filter.mp hm).1).1 hn.ne')
    intro i hi j hj h
    have ei := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hi).2
    have ej := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hj).2
    rw [h] at ei
    exact ei.symm.trans ej
  rw [card_powerset] at hi
  have hc : (s.card:ℝ) ≤ B*(n:ℝ)^(1/8:ℝ) := by
    refine (show (s.card:ℝ) ≤ 2^n.primeFactors.card by exact_mod_cast hi).trans ?_
    refine (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ 4 by norm_num) _).trans ((hb n hn).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num)) hB.le
  calc
    _ ≤ ∑ _ ∈ s, (n:ℝ)^(3/4:ℝ) := by
      refine sum_le_sum fun m hm => Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
      exact Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.mem_divisors.mp (mem_filter.mp hm).1).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (n:ℝ)^(3/4:ℝ))).trans_eq ?_
      rw [mul_assoc,← Real.rpow_add (by positivity)]
      norm_num


private def major (a m : ℕ) (p : ℕ × ℕ) : ℝ :=
  if m ∈ (p.1*p.2).divisors.filter Squarefree then
    (m:ℝ)^(3/4:ℝ) * (|c a p.1| / (p.1:ℝ) * (1/(p.2:ℝ)^2)) else 0

private lemma major_pos (a m : ℕ) (p : ℕ × ℕ) : 0 ≤ major a m p := by
  unfold major
  split <;> positivity

private lemma major_fin (a : ℕ) (p : ℕ × ℕ) :
    HasSum (fun m => major a m p)
      ((∑ m ∈ (p.1*p.2).divisors.filter Squarefree, (m:ℝ)^(3/4:ℝ)) *
        (|c a p.1| / (p.1:ℝ) * (1/(p.2:ℝ)^2))) := by
  rw [sum_mul]
  let s := (p.1*p.2).divisors.filter Squarefree
  have he : (∑ i ∈ s, major a i p) = ∑ i ∈ s,
      (i:ℝ)^(3/4:ℝ) * (|c a p.1| / (p.1:ℝ) * (1/(p.2:ℝ)^2)) :=
    sum_congr rfl fun i hi => by simp [major,show i ∈ (p.1*p.2).divisors.filter Squarefree from hi]
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero (fun i hi => by unfold major; exact ite_eq_right hi)

private lemma major_summable (a : ℕ) (ha : 0 < a) :
    (∀ m, Summable (major a m)) ∧ Summable (fun m : ℕ => ∑' p, major a m p) := by
  obtain ⟨B,hB,hb⟩ := divisor_sum
  have hf := ((white a ha).mul_of_nonneg (Real.summable_one_div_nat_rpow.mpr
    (by norm_num : (1:ℝ) < 9/8)) (fun _ => by positivity) (fun _ => by positivity)).mul_left B
  have hj : Summable (fun p : (ℕ × ℕ) × ℕ => major a p.2 p.1) := by
    refine (summable_prod_of_nonneg (fun _ => major_pos ..)).mpr
      ⟨fun p => (major_fin a p).summable,?_⟩
    refine hf.of_nonneg_of_le (fun p => tsum_nonneg fun m => major_pos ..) ?_
    rintro ⟨d,r⟩
    rw [(major_fin a (d,r)).tsum_eq]
    dsimp only
    by_cases h : d*r = 0
    · rw [h,Nat.divisors_zero,filter_empty,sum_empty,zero_mul]
      positivity
    have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul h)
    have hr : 0 < r := Nat.pos_of_ne_zero (right_ne_zero_of_mul h)
    have hd' : 0 < (d:ℝ) := by positivity
    have hr' : 0 < (r:ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_right (hb (d*r) (Nat.pos_of_ne_zero h)) (by positivity)).trans_eq ?_
    rw [Nat.cast_mul,Real.mul_rpow hd'.le hr'.le]
    have he : (d:ℝ)^(7/8:ℝ) * (d:ℝ)^(1/8:ℝ) = d := by
      rw [← Real.rpow_add hd',show (7/8:ℝ)+1/8 = 1 by norm_num,Real.rpow_one]
    have he' : (r:ℝ)^(7/8:ℝ) * (r:ℝ)^(9/8:ℝ) = (r:ℝ)^2 := by
      rw [← Real.rpow_add hr',show (7/8:ℝ)+9/8 = 2 by norm_num,Real.rpow_two]
    field_simp
    linear_combination |c a d| * ((r:ℝ)^(7/8:ℝ)*(r:ℝ)^(9/8:ℝ)*he + (d:ℝ)*he')
  have hs : Summable (fun q : ℕ × (ℕ × ℕ) => major a q.1 q.2) :=
    hj.comp_injective (i:=fun q : ℕ × (ℕ × ℕ) => q.swap) Prod.swap_injective
  exact ⟨hs.prod_factor,hs.prod⟩

private def major_sum (a m : ℕ) := ∑' p, major a m p


private lemma denom_step (a r m d j : ℕ) (ha : 0 < a) (hm : 0 < m)
    (hc : Nat.Coprime r m) (hs : Squarefree m)
    (h : (((r:ℚ)/m)/a).den ∣ d*j^2) : m ∣ d*j := by
  rw [div_div,← Nat.cast_mul,sfDen _ _ (by positivity)] at h
  have hm' : m ∣ m*a/(m*a).gcd r := by
    apply (hc.symm.of_dvd_right (Nat.gcd_dvd_right (m*a) r)).dvd_of_dvd_mul_right
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    exact dvd_mul_right _ _
  rw [← hs.dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0),mul_pow]
  exact (hm'.trans h).trans (mul_dvd_mul (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) dvd_rfl)

private lemma V_major (a r m : ℕ) (ha : 0 < a) (hm : 0 < m)
    (hc : Nat.Coprime r m) (hs : Squarefree m) :
    (m:ℝ)^(3/4:ℝ)*|V a ((r:ℚ)/m)| ≤ major_sum a m := by
  let u := (r:ℚ)/m
  have hg := g_abs a ha u
  have hn : |V a u| ≤ ∑' p, |g a u p| := by
    have hn' : Summable (fun p => ‖g a u p‖) := by simpa only [Real.norm_eq_abs] using hg
    simpa only [Real.norm_eq_abs,V] using norm_tsum_le_tsum_norm hn'
  refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (m:ℝ)^(3/4:ℝ))).trans ?_
  rw [← tsum_mul_left]
  refine (hg.mul_left _).tsum_le_tsum ?_ ((major_summable a ha).1 m)
  rintro ⟨d,j⟩
  dsimp only [g]
  split
  next h =>
    obtain ⟨hd,hj,hh⟩ := h
    have hm' : m ∈ (d*j).divisors.filter Squarefree :=
      mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨denom_step a r m d j ha hm hc hs hh,by positivity⟩,hs⟩
    simp only [major,ite_eq_left hm',abs_div,abs_mul,Nat.abs_cast,abs_pow]
    have hu : |μ j| ≤ 1 := by
      by_cases hz : ArithmeticFunction.moebius j = 0
      · simp [μ,hz]
      rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp hz with h|h <;> simp [μ,h]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show |c a d|/(d:ℝ)*(1/(j:ℝ)^2) = |c a d|/((d:ℝ)*(j:ℝ)^2) by ring]
    refine (div_le_div_of_nonneg_right
      (show |c a d| * |μ j| ≤ |c a d| from mul_le_of_le_one_right (abs_nonneg _) hu)
        (by positivity)).trans ?_
    refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha)) (sq_nonneg _)
  next =>
    rw [abs_zero,mul_zero]
    exact major_pos ..


def weight (a b : ℕ) (p : ℕ × ℕ) : ℝ :=
  1/(p.1:ℝ)^(3/2:ℝ)*(major_sum a p.2*major_sum b p.2)

lemma pos_weight (a b : ℕ) (p : ℕ × ℕ) : 0 ≤ weight a b p :=
  mul_nonneg (by positivity) (mul_nonneg
    (tsum_nonneg fun _ => major_pos ..) (tsum_nonneg fun _ => major_pos ..))

set_option maxHeartbeats 800000 in
lemma sum_weight (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Summable (weight a b) := by
  have h₁ : Summable (major_sum a) := (major_summable a ha).2
  have h₂ : Summable (major_sum b) := (major_summable b hb).2
  have h₃ : Summable (fun m => major_sum a m*major_sum b m) :=
    (h₁.mul_of_nonneg h₂ (fun _ => tsum_nonneg fun _ => major_pos ..)
      (fun _ => tsum_nonneg fun _ => major_pos ..)).comp_injective
        (i:=fun m : ℕ => (m,m)) (fun _ _ h => congrArg Prod.fst h)
  exact (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)).mul_of_nonneg h₃
    (fun _ => by positivity) (fun _ => mul_nonneg
      (tsum_nonneg fun _ => major_pos ..) (tsum_nonneg fun _ => major_pos ..))

lemma coeff_bound (a b r m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (hc : Nat.Coprime r m) (hs : Squarefree m) :
    |V a ((r:ℚ)/m)*V b ((r:ℚ)/m)| * ((m:ℝ)/(r:ℝ))^(3/2:ℝ) ≤ weight a b (r,m) := by
  unfold weight
  dsimp only
  have h₁ := V_major a r m ha hm hc hs
  have h₂ := V_major b r m hb hm hc hs
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity)
    (tsum_nonneg fun _ => major_pos ..)) (by positivity : 0 ≤ 1/(r:ℝ)^(3/2:ℝ))
  refine le_trans (le_of_eq ?_) h₃
  rw [abs_mul,Real.div_rpow (by positivity) (by positivity),
    show (m:ℝ)^(3/2:ℝ) = (m:ℝ)^(3/4:ℝ)*(m:ℝ)^(3/4:ℝ) by
      rw [← Real.rpow_add (by positivity : 0 < (m:ℝ))];norm_num]
  ring

end FareySpec
end
end

section
noncomputable section
namespace FareySpec
open FreqBlock FreqLift Finset Filter
open scoped Classical Topology


private def kernel8 (Φ W : ℝ → ℝ) (n r m : ℕ) (h : ℝ) (t : ℕ) : ℝ :=
  f n t/(t:ℝ)^4*J Φ W (h*(r:ℝ)/((m:ℝ)*(t:ℝ)^2))

private lemma kernel8_bounds (Φ W : ℝ → ℝ) (hΦ : FreqBlock.valid Φ)
    (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1)
    (hnΦ : ∃ x, Φ x ≠ 0) (hnw : ∃ x, 0 < W x) :
    0 < I Φ W ∧ ∃ B : ℝ, 0 < B ∧ ∀ n r m : ℕ, 0 < n → 0 < r → 0 < m →
    (∀ h : ℝ, 1 ≤ h →
      (∀ t, 0 ≤ kernel8 Φ W n r m h t) ∧
      (Function.support (kernel8 Φ W n r m h)).Finite ∧
      h^(3/2:ℝ)*(∑' t, kernel8 Φ W n r m h t) ≤ B*((m:ℝ)/(r:ℝ))^(3/2:ℝ)) ∧
    Tendsto (fun h : ℝ => h^(3/2:ℝ)*(∑' t, kernel8 Φ W n r m h t)) atTop
      (𝓝 (ρ n*((m:ℝ)/(r:ℝ))^(3/2:ℝ)*I Φ W)) := by
  obtain ⟨hi,K,hK,hk⟩ := Conjectures.TriangleLogSaving.SF7V2 Φ W hΦ.1 hs
    (fun x => ⟨hΦ.2 x,hw x⟩) hnΦ hnw
  obtain ⟨B,hB,hj⟩ := j_bound Φ W hΦ hs hw K hK
  refine ⟨hi,B,hB,fun n r m hn hr hm => ?_⟩
  have hj' := hj n (hk n hn).2.2.1 r m hr hm
  refine ⟨hj',?_⟩
  have he : Tendsto (fun h : ℝ => h^(3/2:ℝ)*(∑ᶠ t, kernel8 Φ W n r m h t))
      atTop (𝓝 (ρ n*((m:ℝ)/(r:ℝ))^(3/2:ℝ)*I Φ W)) := (hk n hn).2.2.2.2 r m hr hm
  apply he.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with h hh
  have hfin : (Function.support (kernel8 Φ W n r m h)).Finite := (hj' h hh).2.1
  have hmem : Function.support (kernel8 Φ W n r m h) ⊆ ↑hfin.toFinset := by simp
  rw [finsum_eq_sum_of_support_subset _ hmem]
  have he' : HasSum (kernel8 Φ W n r m h)
      (∑ t ∈ hfin.toFinset, kernel8 Φ W n r m h t) :=
    hasSum_sum_of_ne_finset_zero fun t ht => by
      by_contra hz
      exact ht (hmem (show t ∈ Function.support (kernel8 Φ W n r m h) from hz))
  rw [he'.tsum_eq]


private lemma grouped_bounds (Φ W : ℝ → ℝ) (hΦ : FreqBlock.valid Φ)
    (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1)
    (hnΦ : ∃ x, Φ x ≠ 0) (hnw : ∃ x, 0 < W x) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < I Φ W ∧ ∃ E : ℕ × ℕ → ℝ, Summable E ∧ ∀ p : ℕ × ℕ,
      (∀ h : ℝ, 1 ≤ h → Summable (grouped Φ W a b h p) ∧
        h^(3/2:ℝ)*(∑' t, ‖grouped Φ W a b h p t‖) ≤ E p) ∧
      Tendsto (fun h : ℝ => h^(3/2:ℝ)*(∑' t, grouped Φ W a b h p t)) atTop
        (𝓝 (I Φ W*C a b p)) := by
  obtain ⟨hI,B,hB,hj⟩ := kernel8_bounds Φ W hΦ hs hw hnΦ hnw
  refine ⟨hI,fun p => B*weight a b p,(sum_weight a b ha hb).mul_left B,?_⟩
  rintro ⟨r,m⟩
  by_cases h : 0 < r ∧ 0 < m ∧ Nat.Coprime r m ∧ Squarefree m
  · let n := a*b*r*m
    let v := V a ((r:ℚ)/m)*V b ((r:ℚ)/m)
    have hr := h.1
    have hm := h.2.1
    have hn : 0 < n := by unfold n; positivity
    obtain ⟨hk,hl⟩ := hj n r m hn hr hm
    have he (x : ℝ) : grouped Φ W a b x (r,m) = fun t => v*kernel8 Φ W n r m x t := by
      funext t
      simp only [grouped,ite_eq_left h,v,kernel8,n]
    constructor
    · intro x hx
      rw [he]
      obtain ⟨ht,hs',hu⟩ := hk x hx
      have hf : Summable (kernel8 Φ W n r m x) := summable_of_hasFiniteSupport hs'
      refine ⟨hf.mul_left v,?_⟩
      have he' (t : ℕ) : ‖v*kernel8 Φ W n r m x t‖ = |v| * kernel8 Φ W n r m x t := by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ht t)]
      simp_rw [he',tsum_mul_left]
      rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left hu (abs_nonneg v)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (coeff_bound a b r m ha hb hm h.2.2.1 h.2.2.2) hB.le
    · have he' : I Φ W*C a b (r,m) = v*(ρ n*((m:ℝ)/(r:ℝ))^(3/2:ℝ)*I Φ W) := by
        simp only [C,ite_eq_left h,v,n]
        ring
      rw [he']
      refine (hl.const_mul v).congr' ?_
      exact Eventually.of_forall fun x => by dsimp only; rw [he,tsum_mul_left,mul_left_comm]
  · have he (x : ℝ) : grouped Φ W a b x (r,m) = fun _ => 0 := by
      ext1 t
      simp only [grouped,ite_eq_right h]
    have he' : C a b (r,m) = 0 := by simp only [C,ite_eq_right h]
    constructor
    · intro x _
      rw [he]
      exact ⟨summable_zero,by simpa using mul_nonneg hB.le (pos_weight a b (r,m))⟩
    · simp only [he,he',tsum_zero,mul_zero]
      exact tendsto_const_nhds


set_option maxHeartbeats 800000 in
theorem spec_limit (Φ W : ℝ → ℝ) (hΦ : FreqBlock.valid Φ)
    (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1)
    (hnΦ : ∃ x, Φ x ≠ 0) (hnw : ∃ x, 0 < W x) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ u : ℚ, Summable (fun p => |g a u p|) ∧ Summable (fun p => |g b u p|)) ∧
    Summable (fun p => |C a b p|) ∧
    (∀ h : ℝ, 1 ≤ h → Summable (fun u : ℚ => V a u*V b u*J Φ W (h*(u:ℝ)))) ∧
    Filter.Tendsto (fun h : ℝ => h^(3/2:ℝ) * ∑' u : ℚ, V a u*V b u*J Φ W (h*(u:ℝ)))
      Filter.atTop (nhds (I Φ W*(∑' p, C a b p))) := by
  obtain ⟨hI,E,hE,hbnd⟩ := grouped_bounds Φ W hΦ hs hw hnΦ hnw a b ha hb
  let F := fun h : ℝ => fun p : ℕ × ℕ => h^(3/2:ℝ)*(∑' t, grouped Φ W a b h p t)
  have hlimit (p : ℕ × ℕ) : Tendsto (fun h => F h p) atTop (𝓝 (I Φ W*C a b p)) :=
    (hbnd p).2
  have hdom (h : ℝ) (hh : 1 ≤ h) (p : ℕ × ℕ) : ‖F h p‖ ≤ E p := by
    obtain ⟨hg,hg'⟩ := (hbnd p).1 h hh
    unfold F
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hg.norm) (by positivity)).trans hg'
  have hc : Summable (fun p => I Φ W*C a b p) := by
    refine Summable.of_norm_bounded hE ?_
    intro p
    exact le_of_tendsto (hlimit p).norm (by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with h hh
      exact hdom h hh p)
  have hsum (h : ℝ) (hh : 1 ≤ h) :
      HasSum (fun u : ℚ => V a u*V b u*J Φ W (h*(u:ℝ)))
        (∑' p : ℕ × ℕ, ∑' t, grouped Φ W a b h p t) := by
    have hj : Summable (fun q : (ℕ × ℕ) × ℕ => grouped Φ W a b h q.1 q.2) := by
      apply Summable.of_norm
      refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun p => ((hbnd p).1 h hh).1.norm,?_⟩
      refine hE.of_nonneg_of_le (fun p => tsum_nonneg fun _ => norm_nonneg _) ?_
      intro p
      refine le_trans ?_ ((hbnd p).1 h hh).2
      exact le_mul_of_one_le_left (tsum_nonneg fun _ => norm_nonneg _)
        (Real.one_le_rpow hh (by norm_num))
    exact regroup Φ W hΦ a b ha hb h hh _ (hj.tsum_prod ▸ hj.hasSum)
  refine ⟨fun u => ⟨g_abs a ha u,g_abs b hb u⟩,
    ((summable_mul_left_iff hI.ne').mp hc).abs,fun h hh => (hsum h hh).summable,?_⟩
  have hd := tendsto_tsum_of_dominated_convergence (f:=F) hE hlimit (by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with h hh
    exact hdom h hh)
  rw [tsum_mul_left] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with h hh
  dsimp only [F]
  rw [(hsum h hh).tsum_eq,tsum_mul_left]

end FareySpec
end
end

section
noncomputable section
namespace FareySpec
open FreqLift FreqBlock Finset MeasureTheory Filter
open scoped Topology
abbrev Param := ℕ × ℝ × ℝ
def far : Filter Param where
  sets := {S | ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D ≥ D₀, ∃ t : ℝ, 10 ≤ t ∧
    ∀ h ≥ t, ∀ Y : ℝ, h^(5/2:ℝ) ≤ Y → Y ≤ h^(9/2:ℝ) → (D,h,Y) ∈ S}
  univ_sets := ⟨1, le_rfl, fun _ _ => ⟨10,le_rfl,fun _ _ _ _ _ => trivial⟩⟩
  sets_of_superset := by
    rintro _ _ ⟨d,hd,r⟩ hg
    refine ⟨d,hd,fun D hD => ?_⟩
    obtain ⟨t,ht,h⟩ := r D hD
    exact ⟨t,ht, fun u hu Y hY h' => hg (h u hu Y hY h')⟩
  inter_sets := by
    rintro _ _ ⟨d,hd,r⟩ ⟨e,_,s⟩
    refine ⟨max d e,hd.trans (le_max_left ..),fun D hD => ?_⟩
    obtain ⟨t,ht,h⟩ := r D ((le_max_left ..).trans hD)
    obtain ⟨w,_,g⟩ := s D ((le_max_right ..).trans hD)
    exact ⟨max t w, ht.trans (le_max_left ..), fun u hu Y hY h' =>
      ⟨h u ((le_max_left ..).trans hu) Y hY h',g u ((le_max_right ..).trans hu) Y hY h'⟩⟩

lemma eventually_far {S : Param → Prop} :
    (∀ᶠ p in far, S p) ↔ ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D ≥ D₀, ∃ t : ℝ, 10 ≤ t ∧
      ∀ h ≥ t, ∀ Y : ℝ, h^(5/2:ℝ) ≤ Y → Y ≤ h^(9/2:ℝ) → S (D,h,Y) := Iff.rfl

lemma far_h : Tendsto (fun p : Param => p.2.1) far atTop := by
  exact tendsto_atTop.mpr fun t => eventually_far.mpr
    ⟨1,le_rfl,fun _ _ => ⟨max 10 t,le_max_left ..,
      fun _ hh _ _ _ => (le_max_right ..).trans hh⟩⟩

lemma far_good : ∀ᶠ p in far, 1 ≤ p.1 ∧ 10 ≤ p.2.1 ∧ p.2.1^(5/2:ℝ) ≤ p.2.2 ∧
    p.2.2 ≤ p.2.1^(9/2:ℝ) ∧ 0 < p.2.2 := by
  exact eventually_far.mpr ⟨1,le_rfl,fun _ hd => ⟨10,le_rfl,fun h hh _ hY hy =>
    ⟨hd,hh,hY,hy,lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith : 0 < h) _) hY⟩⟩⟩

def normFactor (p : Param) : ℝ := p.2.1^(3/2:ℝ)

lemma far_nn : ∀ᶠ p in far, 0 ≤ normFactor p := by
  filter_upwards [far_good] with p hp
  exact Real.rpow_nonneg (by linarith [hp.2.1]) _

lemma far_decay {x : Param → ℝ} (hx : ∀ᶠ p in far, 0 ≤ x p)
    (hb : ∀ D : ℕ, 1 ≤ D → ∃ B : ℝ, 0 < B ∧
      ∀ h Y : ℝ, 10 ≤ h → h^(5/2:ℝ) ≤ Y → x (D,h,Y) ≤ B/h) :
    Tendsto x far (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hl => hx.mono fun _ ht => hl.trans_le ht, fun ε he => ?_⟩
  refine eventually_far.mpr ⟨1, le_rfl, fun D hd => ?_⟩
  obtain ⟨B,_,hB⟩ := hb D hd
  refine ⟨max 10 (B/ε+1),le_max_left ..,fun h hh Y hY _ => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hh
  refine lt_of_le_of_lt (hB h Y h₁ hY) ?_
  have hx' := (div_lt_iff₀ he).mp (by linarith : B/ε < h)
  rw [div_lt_iff₀ (by linarith : 0 < h), mul_comm]
  exact hx'

lemma small_modulus {x y z : Param → ℝ} {c : ℝ}
    (hy : Tendsto y far (𝓝 c)) (hz : Tendsto z far (𝓝 0))
    (hx : ∀ᶠ p in far, 0 ≤ x p)
    (hb : ∀ t : ℝ, 0 < t → ∀ᶠ p in far, x p ≤ t*y p + (1+1/t)*z p) :
    Tendsto x far (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hl => hx.mono fun _ ht => hl.trans_le ht, fun ε he => ?_⟩
  let t := ε/(|c|+1)
  have ht : 0 < t := by unfold t; positivity
  have he' : t*c + (1+1/t)*0 < ε := by
    rw [mul_zero, add_zero]
    calc
      _ < t*(|c|+1) := mul_lt_mul_of_pos_left (by linarith [le_abs_self c]) ht
      _ = ε := div_mul_cancel₀ _ (by positivity)
  have hs := ((hy.const_mul t).add (hz.const_mul (1+1/t))).eventually_lt_const he'
  exact (hb t ht).and hs |>.mono fun _ h => lt_of_le_of_lt h.1 h.2

lemma switch {E : Type} [NormedAddCommGroup E] {x y : Param → E} {L : E}
    (hy : Tendsto y far (𝓝 L)) (hx : Tendsto (fun p => ‖x p - y p‖) far (𝓝 0)) :
    Tendsto x far (𝓝 L) := by
  have ht := (tendsto_zero_iff_norm_tendsto_zero.mpr hx).add hy
  simpa only [zero_add,sub_add_cancel] using ht

lemma young {x y t : ℝ} (ht : 0 < t) : x*y ≤ t*y^2 + 1/t*x^2 := by
  have hp : 0 ≤ (x-t*y)^2 + (t*y)^2 + x^2 := by positivity
  field_simp
  nlinarith

lemma product_err {x y X Y : ℂ} {t : ℝ} (ht : 0 < t) :
    ‖X * star Y - x * star y‖ ≤
    t*(‖x‖^2+‖y‖^2) + (1+1/t)*(‖X-x‖^2+‖Y-y‖^2) := by
  have he : X * star Y - x * star y =
      (X-x) * star y + x * star (Y-y) + (X-x) * star (Y-y) := by
    rw [star_sub]; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  simp only [norm_mul,norm_star]
  linarith [young (x:=‖X-x‖) (y:=‖y‖) ht, young (x:=‖Y-y‖) (y:=‖x‖) ht,
    sq_nonneg (‖X-x‖-‖Y-y‖),mul_nonneg (norm_nonneg (X-x)) (norm_nonneg (Y-y))]

end FareySpec
end
end

section
noncomputable section
namespace FareySpec
open FreqLift FreqBlock Finset

private def freq (a M n : ℕ) : ℚ := (a:ℚ)*n/M

private lemma freq_inj {a M : ℕ} (ha : 0 < a) (hm : 0 < M) :
    Function.Injective (freq a M) := by
  intro n m h
  unfold freq at h
  have h' := (div_left_inj₀ (by positivity : (M:ℚ) ≠ 0)).mp h
  exact_mod_cast mul_left_cancel₀ (by positivity : (a:ℚ) ≠ 0) h'

private lemma den_freq {a : ℕ} (ha : 0 < a) (M n : ℕ) :
    (freq a M n/(a:ℚ)).den ∣ M := by
  have h : freq a M n/(a:ℚ) = (n:ℚ)/M := by
    unfold freq
    rw [mul_div_assoc,mul_div_cancel_left₀ _ (by positivity)]
  rw [h,Rat.natCast_div_eq_divInt]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd (n:ℤ) (M:ℤ))

private lemma freq_of_den {a M : ℕ} {u : ℚ} (ha : 0 < a) (hm : 0 < M)
    (hu : 0 < u) (hd : (u/(a:ℚ)).den ∣ M) : u ∈ Set.range (freq a M) := by
  let v := u/(a:ℚ)
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨z,hz⟩ := hd
  change M = v.den * z at hz
  have hn : (v.num.toNat:ℚ) = (v.num:ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_pos.mpr hv).le]
  have he : (v.num.toNat * z : ℕ) / (M:ℚ) = v := by
    apply (div_eq_iff (by positivity : (M:ℚ) ≠ 0)).mpr
    rw [hz,Nat.cast_mul,Nat.cast_mul,hn,← mul_assoc]
    have heq := (div_eq_iff (by exact_mod_cast v.den_ne_zero : (v.den:ℚ) ≠ 0)).mp
      v.num_div_den
    rw [heq]
  refine ⟨v.num.toNat*z,?_⟩
  unfold freq
  rw [mul_div_assoc,he]
  exact mul_div_cancel₀ _ (by positivity)

private lemma mem_freq_grid {a M D : ℕ} {u : ℚ} {h : ℝ}
    (ha : 0 < a) (hm : 0 < M) (hM : M ≤ bound D h) (hh : 10 ≤ h)
    (hu : 0 < u) (hu' : (u:ℝ) ≤ 5/h) (hd : (u/(a:ℚ)).den ∣ M) : u ∈ grid D h := by
  obtain ⟨n,hn⟩ := freq_of_den ha hm hu hd
  have he : ((a*n:ℕ):ℚ)/M = u := by simpa only [freq,Nat.cast_mul] using hn
  have he' : ((a*n:ℕ):ℝ)/M = (u:ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun q : ℚ => (q:ℝ)) he
  have hb : ((a*n:ℕ):ℝ) ≤ 5*M := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < M)).mp
    rw [he']
    exact hu'.trans ((div_le_iff₀ (by linarith : 0 < h)).mpr (by linarith))
  have hp : 0 < a*n := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,Nat.cast_zero,zero_div] at he
    exact hu.ne he)
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(a*n,M), mem_product.mpr
    ⟨mem_Icc.mpr ⟨hp,?_⟩,mem_Icc.mpr ⟨hm,hM⟩⟩,he⟩,hu,hu'⟩
  exact (show a*n ≤ 5*M by exact_mod_cast hb).trans (Nat.mul_le_mul_left 5 hM)

theorem cut_out (a D : ℕ) (h : ℝ) (ha : 1 ≤ a) (_hd : 1 ≤ D) (hh : 10 ≤ h)
    (u : ℚ) (hu : 0<u) (hu' : (u:ℝ) ≤ 5/h) (hno : u ∉ grid D h) :
    cut a D h u = 0 := by
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
  apply sum_eq_zero
  intro r hr
  obtain ⟨hr,hr'⟩ := mem_Icc.mp hr
  unfold g
  apply ite_eq_right
  rintro ⟨hd0,hr0,hdiv⟩
  exact hno (mem_freq_grid ha (Nat.mul_pos hd0 (pow_pos hr0 2))
    (Nat.mul_le_mul hd' (Nat.pow_le_pow_left hr' 2)) hh hu hu' hdiv)

private lemma wave_nonzero {Φ : ℝ → ℝ} (hΦ : valid Φ) {h Y y : ℝ} {u : ℚ}
    (hh : 10 ≤ h) (hy : y ∈ Set.Icc (1:ℝ) (3/2)) (hn : wave Φ h Y u y ≠ 0) :
    0 < u ∧ (u:ℝ) ≤ 5/h := by
  have hy0 : 0 < y := by linarith [hy.1]
  have hh0 : 0 < h := by linarith
  have hx : h*(u:ℝ)/y^2 ∈ Set.Ioo (1:ℝ) 2 := by
    by_contra hx
    exact hn (by rw [wave,hΦ.2 _ hx,Complex.ofReal_zero,zero_mul])
  have h1 := (lt_div_iff₀ (by positivity : 0 < y^2)).mp hx.1
  have h2 := (div_lt_iff₀ (by positivity : 0 < y^2)).mp hx.2
  constructor
  · apply Rat.cast_pos (K := ℝ) |>.mp
    by_contra! hs
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hh0.le hs]
  · apply (le_div_iff₀ hh0).mpr
    nlinarith [hy.2]

private lemma poisson_lattice (Φ : ℝ → ℝ) (hΦ : valid Φ) (a M : ℕ) (h Y y : ℝ)
    (ha : 0 < a) (hm : 0 < M) (hh : 0 < h) (hy : 0 < y) :
    Summable (fun j : ℤ => k Φ a h Y y ((M:ℝ)*j)) ∧
    (∑' j : ℤ, k Φ a h Y y ((M:ℝ)*j)) =
      (H a h y:ℂ)/M * ∑' n : ℕ, wave Φ h Y (freq a M n) y := by
  let N := (M:ℝ)/H a h y
  let θ := -((a:ℝ)*Y/y)/M
  let F := fun z => (Φ z:ℂ)
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) F :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr hΦ.1)
  have hz (z : ℝ) (h : z ≤ 0 ∨ 2 < z) : F z = 0 := by
    unfold F
    rw [hΦ.2 z (by rcases h with h|h <;> intro hm <;> linarith [hm.1, hm.2]),
      Complex.ofReal_zero]
  have ht : 0 < H a h y := by unfold H; positivity
  have hn : 0 < N := by unfold N; positivity
  obtain ⟨hs,he⟩ := TriangleP.single F 2 N θ (by norm_num) hn hc hz
  have hek (m : ℤ) : TriangleP.Φhat F (N*(((-m:ℤ):ℝ)-θ)) =
      k Φ a h Y y ((M:ℝ)*m) := by
    rw [k,hat_eq]
    unfold F N θ
    congr 1
    push_cast
    field_simp
    ring
  have hew (n : ℕ) : F ((n:ℝ)/N) *
      Complex.exp (2 * Real.pi * Complex.I * ((n:ℝ):ℂ) * (θ:ℂ)) =
      wave Φ h Y (freq a M n) y := by
    have eq : (n:ℝ)/N = h*(freq a M n:ℝ)/y^2 := by
      unfold N H freq
      push_cast
      field_simp
    unfold wave F e
    rw [eq]
    congr 2
    unfold θ freq
    push_cast
    ring
  let z := fun j : ℤ => TriangleP.Φhat F (N*((j:ℝ)-θ))
  constructor
  · have h' := hs.of_norm.comp_injective (Equiv.neg ℤ).injective
    exact h'.congr (fun m => hek m)
  · rw [← funext hek, ← funext hew,he]
    refine ((Equiv.neg ℤ).tsum_eq z).trans ?_
    rw [← mul_assoc]
    have hn' : (H a h y:ℂ)/M * (N:ℂ) = 1 := by
      unfold N
      push_cast
      have hh' : (H a h y:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      have hm' : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
    rw [hn',one_mul]

private lemma no_mean (Φ : ℝ → ℝ) (hΦ : valid Φ) (a : ℕ) (h Y y : ℝ) (ha : 0 < a)
    (hh : 10 ≤ h) (hy : y ∈ Set.Icc (1:ℝ) (3/2)) :
    Summable (fun j : ℤ => k Φ a h Y y j) ∧ (∑' j : ℤ, k Φ a h Y y j) = 0 := by
  have hh0 : 0 < h := by linarith
  have hy0 : 0 < y := by linarith [hy.1]
  obtain ⟨hs,he⟩ := poisson_lattice Φ hΦ a 1 h Y y ha (by decide) hh0 hy0
  simp only [Nat.cast_one,one_mul] at hs he
  refine ⟨hs,he.trans ?_⟩
  rw [tsum_eq_sum (s := (∅ : Finset ℕ)) ?_,sum_empty,mul_zero]
  intro n _
  by_contra hn
  obtain ⟨hu,hu'⟩ := wave_nonzero hΦ hh hy hn
  have hp : n ≠ 0 := by
    intro heq
    simp [freq, heq] at hu
  have hm : (1:ℝ) ≤ (a:ℝ)*n := by
    exact_mod_cast Nat.mul_pos ha (Nat.pos_of_ne_zero hp)
  unfold freq at hu'
  push_cast at hu'
  rw [div_one] at hu'
  exact not_lt_of_ge (hm.trans hu') ((div_lt_iff₀ hh0).mpr (by linarith))

private lemma lattice_balance (Φ : ℝ → ℝ) (hΦ : valid Φ) (a M : ℕ) (h Y y : ℝ) (ha : 0 < a)
    (hm : 0 < M) (hh : 10 ≤ h) (hy : y ∈ Set.Icc (1:ℝ) (3/2)) :
    (∑' q : ℤ, (((if (M:ℤ) ∣ q then 1 else 0) - 1/(M:ℝ) : ℝ):ℂ)*k Φ a h Y y q) =
      (H a h y:ℂ)/M * ∑' n : ℕ, wave Φ h Y (freq a M n) y := by
  obtain ⟨hs,he⟩ := no_mean Φ hΦ a h Y y ha hh hy
  let z := fun q : ℤ => k Φ a h Y y q
  let w := fun q : ℤ => if (M:ℤ) ∣ q then z q else 0
  have hw : Summable w := by
    refine Summable.of_norm_bounded hs.norm (fun j => ?_)
    simp only [w,z]
    split <;> simp
  let c0 := ((1/(M:ℝ):ℝ):ℂ)
  have heq (q : ℤ) :
      (((if (M:ℤ) ∣ q then 1 else 0) - 1/(M:ℝ) : ℝ):ℂ)*k Φ a h Y y q =
      w q - c0 * k Φ a h Y y q := by
    unfold w z c0
    split <;> simp [sub_mul]
  have hi : Function.Injective (fun j : ℤ => (M:ℤ)*j) :=
    fun _ _ h => mul_left_cancel₀ (by positivity : (M:ℤ) ≠ 0) h
  have hwr : Function.support w ⊆ Set.range (fun j : ℤ => (M:ℤ)*j) := by
    intro j hj
    by_cases hd : (M:ℤ) ∣ j
    · obtain ⟨q,hq⟩ := hd
      exact ⟨q,hq.symm⟩
    exact False.elim (hj (ite_eq_right hd))
  rw [funext heq,hw.tsum_sub (hs.mul_left c0),tsum_mul_left,he,mul_zero,sub_zero,← hi.tsum_eq hwr]
  have hx (j : ℤ) : w ((M:ℤ)*j) = k Φ a h Y y ((M:ℝ)*j) := by
    simp [w,z]
  rw [funext hx]
  exact (poisson_lattice Φ hΦ a M h Y y ha hm (by linarith) (by linarith [hy.1])).2

private lemma lattice_grid (Φ : ℝ → ℝ) (hΦ : valid Φ) (a M D : ℕ) (h Y y : ℝ)
    (ha : 0 < a) (hm : 0 < M) (hM : M ≤ bound D h)
    (hh : 10 ≤ h) (hy : y ∈ Set.Icc (1:ℝ) (3/2)) :
    (∑' n : ℕ, wave Φ h Y (freq a M n) y) =
      ∑ u ∈ grid D h, if (u/(a:ℚ)).den ∣ M then wave Φ h Y u y else 0 := by
  let z := fun u : ℚ => if (u/(a:ℚ)).den ∣ M then wave Φ h Y u y else 0
  have hz (u : ℚ) (hu : z u ≠ 0) :
      0 < u ∧ (u:ℝ) ≤ 5/h ∧ (u/(a:ℚ)).den ∣ M := by
    by_cases hd : (u/(a:ℚ)).den ∣ M
    · simp only [z,hd,ite_true] at hu
      obtain ⟨hp,hle⟩ := wave_nonzero hΦ hh hy hu
      exact ⟨hp,hle,hd⟩
    exact False.elim (hu (ite_eq_right hd))
  have hs : Function.support z ⊆ Set.range (freq a M) := by
    intro u hu
    obtain ⟨hp,_,hd⟩ := hz u hu
    exact freq_of_den ha hm hp hd
  have ho (u : ℚ) (hno : u ∉ grid D h) : z u = 0 := by
    by_contra hn
    obtain ⟨hp,hle,hd⟩ := hz u hn
    exact hno (mem_freq_grid ha hm hM hh hp hle hd)
  have he (n : ℕ) : wave Φ h Y (freq a M n) y = z (freq a M n) := by
    simp only [z,den_freq ha M n,ite_true]
  rw [funext he, (freq_inj ha hm).tsum_eq hs, tsum_eq_sum ho]

private lemma single_cut (Φ : ℝ → ℝ) (hΦ : valid Φ) (a d r D : ℕ) (h Y y : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hr : 0 < r) (hm : d*r^2 ≤ bound D h)
    (hh : 10 ≤ h) (hy : y ∈ Set.Icc (1:ℝ) (3/2)) :
    let M := d*r^2
    ((c a d*μ r:ℝ):ℂ) * (∑' q : ℤ,
      (((if (M:ℤ) ∣ q then 1 else 0) - 1/(M:ℝ) : ℝ):ℂ)*k Φ a h Y y q) /
      (((a:ℝ)*H a h y:ℝ):ℂ) =
      ∑ u ∈ grid D h, (g a u (d,r):ℂ)*wave Φ h Y u y := by
  dsimp only
  have hp : 0 < d*r^2 := by positivity
  have ht : 0 < H a h y := by
    have hy' : 0 < y := by linarith [hy.1]
    have hh' : 0 < h := by linarith
    unfold H
    positivity
  have ht' : (H a h y:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [lattice_balance Φ hΦ a _ h Y y ha hp hh hy,
    lattice_grid Φ hΦ a _ D h Y y ha hp hm hh hy,Finset.mul_sum,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro u _
  by_cases hu : (u/(a:ℚ)).den ∣ d*r^2
  · simp only [g,hd,hr,hu,and_self,ite_true]
    push_cast
    field_simp
  · simp [g,hu]

theorem expand_T (Φ : ℝ → ℝ) (hΦ : valid Φ) (a D : ℕ) (h Y y : ℝ) (ha : 1 ≤ a)
    (_hd : 1 ≤ D) (hh : 10 ≤ h) (hy : y ∈ Set.Icc (1:ℝ) (3/2)) :
    T Φ a D h Y y = ∑ u ∈ grid D h, (cut a D h u:ℂ)*wave Φ h Y u y := by
  simp only [T,cut,Complex.ofReal_sum,Finset.sum_mul,Finset.sum_div]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hr,hr'⟩ := mem_Icc.mp hr
  exact single_cut Φ hΦ a d r D h Y y ha hd hr
    (Nat.mul_le_mul hd' (Nat.pow_le_pow_left hr' 2)) hh hy

end FareySpec
end
end

section
namespace FareySpec
open MeasureTheory
noncomputable section
namespace Smooth

open scoped ContDiff
open Filter

abbrev X := ℝ × ℝ × ℝ
def T (f : X → ℝ) (v : X) := fderiv ℝ (fun w : X => w.1^2*f w) v (1,0,0)
def flat (f : X → ℝ) := ∀ y p q : ℝ, y ∉ Set.Icc (1:ℝ) (3/2) → f (y,p,q) = 0

lemma smoothT (f : X → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (T f) := by
  have h : ContDiff ℝ ∞ (fun w : X => w.1^2*f w) := by fun_prop
  exact (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

lemma derivT (f : X → ℝ) (hf : ContDiff ℝ ∞ f) (y p q : ℝ) :
    HasDerivAt (fun x : ℝ => x^2*f (x,p,q)) (T f (y,p,q)) y := by
  have h : ContDiff ℝ ∞ (fun w : X => w.1^2*f w) := by fun_prop
  have hq : HasDerivAt (fun x : ℝ => (x,p,q)) (1,0,0) y := by
    exact (hasDerivAt_id' y).prodMk ((hasDerivAt_const y p).prodMk (hasDerivAt_const y q))
  exact ((h.differentiable (by simp)) (y,p,q)).hasFDerivAt.comp_hasDerivAt y hq

lemma flatT (f : X → ℝ) (hf : ContDiff ℝ ∞ f) (he : flat f) : flat (T f) := by
  intro y p q hy
  have hz : (fun x : ℝ => x^2*f (x,p,q)) =ᶠ[nhds y] (fun _ => (0:ℝ)) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with x hx
    rw [he x p q hx, mul_zero]
  rw [←(derivT f hf y p q).deriv, hz.deriv_eq]
  exact deriv_const _ _


def phase (t x : ℝ) := Complex.exp (Complex.I*((-t/x:ℝ):ℂ))

lemma dphase (t x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (phase t) (Complex.I * ((t/x^2:ℝ):ℂ)*phase t x) x := by
  have hd : HasDerivAt (fun y : ℝ => -t/y) (t/x^2) x := by
    have hh := (hasDerivAt_const x (-t)).div (hasDerivAt_id' x) hx
    simp only [zero_mul,zero_sub,mul_one,neg_neg] at hh
    exact hh
  rw [mul_comm (_ * _) (phase t x)]
  exact (hd.ofReal_comp.const_mul Complex.I).cexp

def J (f : X → ℝ) (p q t : ℝ) :=
  ∫ y in (1/2:ℝ)..2, (f (y,p,q):ℂ)*phase t y

lemma step (f : X → ℝ) (hf : ContDiff ℝ ∞ f) (he : flat f) (p q t : ℝ) :
    |t| * ‖J f p q t‖ = ‖J (T f) p q t‖ := by
  have hb : (1/2:ℝ) ≤ 2 := by norm_num
  have hx (x : ℝ) (ha : x ∈ Set.uIcc (1/2:ℝ) 2) : x ≠ 0 := by
    rw [Set.uIcc_of_le hb] at ha
    linarith [ha.1]
  have h1 : ∀ x ∈ Set.uIcc (1/2:ℝ) 2,
      HasDerivAt (fun y : ℝ => ((y^2*f (y,p,q):ℝ):ℂ)) (T f (x,p,q):ℂ) x :=
    fun x _ => (derivT f hf x p q).ofReal_comp
  have h2 : ∀ x ∈ Set.uIcc (1/2:ℝ) 2, HasDerivAt (phase t)
      (Complex.I*((t/x^2:ℝ):ℂ)*phase t x) x :=
    fun x ha => dphase t x (hx x ha)
  have i1 : IntervalIntegrable (fun x : ℝ => (T f (x,p,q):ℂ)) volume (1/2:ℝ) 2 := by
    have hh := (smoothT f hf).continuous
    apply Continuous.intervalIntegrable
    fun_prop
  have i2 : IntervalIntegrable (fun x : ℝ => Complex.I*((t/x^2:ℝ):ℂ)*phase t x) volume (1/2:ℝ) 2 := by
    apply ContinuousOn.intervalIntegrable
    unfold phase
    fun_prop (disch := first | exact hx | intro x h; exact pow_ne_zero _ (hx x h))
  have hd := intervalIntegral.integral_mul_deriv_eq_deriv_mul h1 h2 i1 i2
  have ha : f (1/2,p,q) = 0 := he _ _ _ (by norm_num)
  have hz : f (2,p,q) = 0 := he _ _ _ (by norm_num)
  simp only [ha,hz,mul_zero,Complex.ofReal_zero,zero_mul,sub_zero,zero_sub] at hd
  have hi : (Complex.I * (t:ℂ)) * J f p q t = -J (T f) p q t := by
    unfold J
    rw [←hd,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x ha'
    have hn := hx x ha'
    have hnc : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    dsimp only
    push_cast
    field_simp
  simpa only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_neg] using congrArg norm hi


lemma base (f : X → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q t : ℝ, p ∈ Set.Icc (0:ℝ) 5 → q ∈ Set.Icc (0:ℝ) 5 →
      ‖J f p q t‖ ≤ C := by
  let S : Set X := Set.Icc (1/2:ℝ) 2 ×ˢ (Set.Icc (0:ℝ) 5 ×ˢ Set.Icc (0:ℝ) 5)
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨(1+|C|) * |2-1/2|,mul_pos (by positivity) (by norm_num),?_⟩
  intro p q t hp hq
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hx
  have he : ‖phase t x‖ = 1 := by
    unfold phase
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul,he,mul_one,Complex.norm_real]
  exact (hC (x,p,q) ⟨⟨hx.1.le,hx.2⟩,hp,hq⟩).trans
    ((le_abs_self C).trans (le_add_of_nonneg_left zero_le_one))

lemma rapid (k : ℕ) (f : X → ℝ) (hf : ContDiff ℝ ∞ f) (he : flat f) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q t : ℝ, p ∈ Set.Icc (0:ℝ) 5 → q ∈ Set.Icc (0:ℝ) 5 →
      |t|^k * ‖J f p q t‖ ≤ C := by
  induction k generalizing f with
  | zero =>
    simpa only [pow_zero,one_mul] using base f hf
  | succ k ih =>
    obtain ⟨C,hc,hb⟩ := ih (T f) (smoothT f hf) (flatT f hf he)
    refine ⟨C,hc,?_⟩
    intro p q t hp hq
    rw [pow_succ,mul_assoc,step f hf he]
    exact hb p q t hp hq


def amp (Φ W : ℝ → ℝ) (x : X) := W x.1 * Φ (x.2.1/x.1^2) * Φ (x.2.2/x.1^2)
lemma amp_flat (Φ W : ℝ → ℝ) (hw : ∀ x, x ∉ Set.Ioo (1:ℝ) (3/2) → W x = 0) :
    flat (amp Φ W) := by
  intro y p q hy
  simp [amp,hw y (fun h => hy (Set.Ioo_subset_Icc_self h))]

lemma amp_smooth (Φ W : ℝ → ℝ) (hΦ : ContDiff ℝ ∞ Φ) (hW : ContDiff ℝ ∞ W)
    (hw : ∀ x, x ∉ Set.Ioo (1:ℝ) (3/2) → W x = 0) :
    ContDiff ℝ ∞ (amp Φ W) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x.1 = 0
  · have h : ∀ᶠ z : X in nhds x, z.1 < 1 :=
      (continuous_fst.continuousAt).eventually (gt_mem_nhds (by simpa only [hx] using zero_lt_one))
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [h] with z hz
    simp [amp,hw _ (fun h => not_lt.mpr hz.le h.1)]
  · unfold amp
    fun_prop (disch := exact pow_ne_zero _ hx)

lemma global (f : X → ℝ) (he : flat f) (p q t : ℝ) :
    (∫ y : ℝ, (f (y,p,q):ℂ)*phase t y) = J f p q t := by
  unfold J
  rw [intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 2)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h : x ∉ Set.Icc (1:ℝ) (3/2) := by
    intro hm
    exact hx ⟨by linarith [hm.1],by linarith [hm.2]⟩
  simp only [he x p q h,Complex.ofReal_zero,zero_mul]


open FreqBlock

lemma phase_product (a b c r s t : ℝ) (h : r-s = t) :
    (a:ℂ)*((b:ℂ)*e r)*star ((c:ℂ)*e s) = ((a*b*c:ℝ):ℂ)*e t := by
  have he : star (e s) = e (-s) := by
    unfold e
    rw [Complex.star_def,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
      Complex.ofReal_neg,neg_mul,mul_neg]
  have hp : e r * e (-s) = e t := by
    unfold e
    rw [←Complex.exp_add,←mul_add,←Complex.ofReal_add,←sub_eq_add_neg,h]
  rw [star_mul,he,Complex.star_def,Complex.conj_ofReal,←hp]
  push_cast
  ring

lemma pair_J (Φ W : ℝ → ℝ) (h Y : ℝ) (u v : ℚ)
    (hw : ∀ t, t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) :
    (∫ y : ℝ, (W y:ℂ)*wave Φ h Y u y * star (wave Φ h Y v y)) =
      J (amp Φ W) (h*u) (h*v) (2*Real.pi*Y*((u:ℝ)-v)) := by
  rw [←global _ (amp_flat Φ W hw)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  unfold wave
  exact phase_product (W y) _ _ _ _ _ (by ring)

end Smooth

open FreqLift FreqBlock

theorem oscill (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ h Y : ℝ, 1 ≤ h → 0 < Y → ∀ u v : ℚ,
    0<u → (u:ℝ)≤5/h → 0<v → (v:ℝ)≤5/h → u≠v →
    ‖∫ y : ℝ, (W y:ℂ)*wave Φ h Y u y * star (wave Φ h Y v y)‖ ≤ C/(Y*|(u:ℝ)-(v:ℝ)|)^16 := by
  have hw' := fun t => (hw t).1
  obtain ⟨C,hc,hb⟩ := Smooth.rapid 16 (Smooth.amp Φ W)
    (Smooth.amp_smooth Φ W (contDiff_infty.mpr hΦ.1) (contDiff_infty.mpr hs) hw')
    (Smooth.amp_flat Φ W hw')
  refine ⟨C,hc,?_⟩
  intro h Y hh hy u v hu hu' hv hv' hne
  have hp : 0 < h := by linarith
  have hm (w : ℚ) (hw : 0 < w) (hw' : (w:ℝ) ≤ 5/h) : h*(w:ℝ) ∈ Set.Icc (0:ℝ) 5 :=
    ⟨by positivity,by rw [mul_comm]; exact (le_div_iff₀ hp).mp hw'⟩
  have hd : 0 < |(u:ℝ)-v| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  rw [Smooth.pair_J Φ W h Y u v hw',le_div_iff₀ (by positivity),mul_comm]
  apply le_trans _ (hb _ _ (2*Real.pi*Y*((u:ℝ)-v)) (hm _ hu hu') (hm _ hv hv'))
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi*Y),mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])

end
end FareySpec
end

section
namespace FareySpec
open FreqLift FreqBlock Finset MeasureTheory
noncomputable section
namespace Bound

lemma grid_card (D : ℕ) (h : ℝ) : (grid D h).card ≤ 5*(bound D h)^2 := by
  unfold grid
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel]
  exact le_of_eq (by ring)

lemma grid_data (D : ℕ) (h : ℝ) {u : ℚ} (hu : u ∈ grid D h) :
    ∃ p q : ℕ, 1 ≤ q ∧ q ≤ bound D h ∧ (u:ℝ) = (p:ℝ)/q := by
  obtain ⟨⟨p,q⟩,hp,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
  obtain ⟨hq,hq'⟩ := mem_Icc.mp (mem_product.mp hp).2
  exact ⟨p,q,hq,hq',by push_cast; rfl⟩

lemma int_gap {a b : ℕ} (hne : (a:ℝ) ≠ b) : 1 ≤ |(a:ℝ)-b| := by
  have h : a ≠ b := by exact_mod_cast hne
  rcases lt_or_gt_of_ne h with h|h
  · have h' : (a:ℝ)+1 ≤ b := by exact_mod_cast h
    exact (le_abs.mpr (Or.inr (by linarith)))
  · have h' : (b:ℝ)+1 ≤ a := by exact_mod_cast h
    exact (le_abs.mpr (Or.inl (by linarith)))

lemma gap (D : ℕ) (h : ℝ) {u v : ℚ} (hu : u ∈ grid D h) (hv : v ∈ grid D h)
    (hne : u ≠ v) : 1 ≤ |(u:ℝ)-v| * (bound D h:ℝ)^2 := by
  obtain ⟨p,q,hq,hq',eu⟩ := grid_data D h hu
  obtain ⟨r,s,hs,hs',ev⟩ := grid_data D h hv
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast hs
  have hn : (u:ℝ) ≠ v := by exact_mod_cast hne
  have hc : ((p*s:ℕ):ℝ) ≠ ((r*q:ℕ):ℝ) := by
    rw [eu,ev] at hn
    push_cast
    exact mt (div_eq_div_iff hq0.ne' hs0.ne').mpr hn
  have hg := int_gap hc
  have he : |(u:ℝ)-v| * ((q:ℝ)*s) = |((p*s:ℕ):ℝ) - ((r*q:ℕ):ℝ)| := by
    calc
      _ = |((u:ℝ)-v)*(q*s)| := by rw [abs_mul,abs_of_pos (mul_pos hq0 hs0)]
      _ = _ := by rw [eu,ev]; push_cast; congr 1; field_simp
  rw [←he] at hg
  apply hg.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [sq]
  exact_mod_cast Nat.mul_le_mul hq' hs'


lemma g_bound (a : ℕ) (ha : 1 ≤ a) (d r : ℕ) (u : ℚ) :
    |g a u (d,r)| ≤ |c a d| * (1/(r:ℝ)^2) := by
  unfold g
  dsimp only
  split
  · rename_i he
    have hd : (1:ℝ) ≤ d := by exact_mod_cast he.1
    have hr : (0:ℝ) < r := by exact_mod_cast he.2.1
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    have hm : |μ r| ≤ 1 := by
      unfold μ
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=r))
    have hv := one_le_mul_of_one_le_of_one_le ha' hd
    rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)*d*(r:ℝ)^2),←mul_div_assoc]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
      (by positivity : 0 ≤ (a:ℝ)*d*(r:ℝ)^2)).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (sq_nonneg _) hv)
  · rw [abs_zero]
    positivity

lemma cut_bound (a D : ℕ) (ha : 1 ≤ a) :
    ∃ A : ℝ, 0 < A ∧ ∀ h : ℝ, ∀ u : ℚ, |cut a D h u| ≤ A := by
  let R := ∑' n : ℕ, 1/(n:ℝ)^2
  let B := ∑ d ∈ Icc 1 D, |c a d| * R
  refine ⟨1+|B|,by positivity,?_⟩
  intro h u
  apply le_trans _ ((le_abs_self B).trans (le_add_of_nonneg_left zero_le_one))
  unfold cut B
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d _
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun r _ => g_bound a ha d r u).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _
    (fun _ _ => by positivity)


lemma budget (K D h Y : ℝ) (hk : 0 ≤ K) (_hd : 0 ≤ D) (hh : 1 ≤ h)
    (hK : K ≤ D*(h^(51/100:ℝ))^2) (hy : h^(5/2:ℝ) ≤ Y) :
    h^(3/2:ℝ)*K^36/Y^16 ≤ D^36 / h := by
  have hp : 0 < h := by linarith
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  calc
    _ ≤ h^(3/2:ℝ)*(D*(h^(51/100:ℝ))^2)^36/(h^(5/2:ℝ))^16 := by gcongr
    _ = D^36 * h^(3/2 + (51/100)*↑(2:ℕ)*↑(36:ℕ) - (5/2)*↑(16:ℕ):ℝ) := by
      rw [Real.rpow_sub hp,Real.rpow_add hp,Real.rpow_mul_natCast hp.le _ 36,
        Real.rpow_mul_natCast hp.le _ 2,Real.rpow_mul_natCast hp.le _ 16,mul_pow]
      ring
    _ ≤ D^36 * h^(-(1:ℝ)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hh (by norm_num)) (by positivity)
    _ = _ := by rw [Real.rpow_neg hp.le,Real.rpow_one,div_eq_mul_inv]

lemma term (A B d Y K a b : ℝ) (hA : 0 < A) (hB : 0 < B) (hY : 0 < Y)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hd : 0 < d) (hg : 1 ≤ d*K^2) :
    |a| * |b|/(Y*d)^16 ≤ A*B*(K^2/Y)^16 := by
  have hx : 1/(Y*d) ≤ K^2/Y := by
    rw [div_le_div_iff₀ (by positivity) hY,one_mul]
    exact (le_mul_of_one_le_right hY.le hg).trans_eq (by ring)
  rw [show |a| * |b|/(Y*d)^16 = |a| * |b| * (1/(Y*d))^16 by rw [div_pow,one_pow,←mul_div_assoc,mul_one]]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hA.le) (pow_le_pow_left₀ (by positivity) hx _)
    (by positivity) (by positivity)


end Bound

theorem off_bound (a b D : ℕ) (ha : 1≤a) (hb : 1≤b) (hd : 1≤D) :
    ∃ C : ℝ, 0<C ∧ ∀ h Y : ℝ, 10≤h → h^(5/2:ℝ) ≤ Y →
      (h^(3/2:ℝ))*(∑ u ∈ grid D h, ∑ v ∈ grid D h, if u=v then 0 else
        |cut a D h u| * |cut b D h v|/(Y*|(u:ℝ)-(v:ℝ)|)^16) ≤ C / h := by
  obtain ⟨A,hA,hc⟩ := Bound.cut_bound a D ha
  obtain ⟨B,hB,hd'⟩ := Bound.cut_bound b D hb
  have hD : 0 < (D:ℝ) := by exact_mod_cast hd
  refine ⟨25*A*B*(D:ℝ)^36,by positivity,?_⟩
  intro h Y hh hy
  have hp : 0 < h := by linarith
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  let s := grid D h
  let K : ℝ := bound D h
  have hk : 0 ≤ K := Nat.cast_nonneg _
  have hK : K ≤ D*(h^(51/100:ℝ))^2 := by
    unfold K bound
    push_cast
    gcongr
    exact Nat.floor_le (by positivity)
  let M := A*B*(K^2/Y)^16
  have hm : 0 ≤ M := by unfold M; positivity
  have hcard : (s.card:ℝ) ≤ 5*K^2 := by unfold s K; exact_mod_cast Bound.grid_card D h
  calc
    _ ≤ h^(3/2:ℝ)*(∑ _ ∈ s, ∑ _ ∈ s, M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
      split
      · exact hm
      · rename_i he
        exact Bound.term _ _ _ _ K _ _ hA hB hY (hc h u) (hd' h v)
          (abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast he))) (Bound.gap D h hu hv he)
    _ = h^(3/2:ℝ)*(s.card:ℝ)^2*M := by
      simp only [sum_const,nsmul_eq_mul];ring
    _ ≤ h^(3/2:ℝ)*(5*K^2)^2*M := by gcongr
    _ = 25*A*B * (h^(3/2:ℝ)*K^36/Y^16) := by
      unfold M
      rw [div_pow]
      ring
    _ ≤ 25*A*B * ((D:ℝ)^36/h) :=
      mul_le_mul_of_nonneg_left (Bound.budget _ _ _ _ hk hD.le (by linarith) hK hy) (by positivity)
    _ = _ := by ring

end
end FareySpec
end

section
namespace FareySpec
open FreqLift FreqBlock Finset MeasureTheory
noncomputable section
namespace MatrixEstimate

def Z (Φ W : ℝ → ℝ) (h Y : ℝ) (u v : ℚ) (y : ℝ) : ℂ :=
  (W y:ℂ)*wave Φ h Y u y * star (wave Φ h Y v y)

lemma int_Z (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1)
    (h Y : ℝ) (u v : ℚ) : Integrable (Z Φ W h Y u v) := by
  let B := Set.Icc (1:ℝ) (3/2)
  have ht : Function.support (Z Φ W h Y u v) ⊆ B := by
    intro y hy
    apply Set.Ioo_subset_Icc_self
    by_contra h
    exact hy (by simp [Z,(hw y).1 h])
  rw [← integrableOn_iff_integrable_of_support_subset ht]
  apply ContinuousOn.integrableOn_Icc
  have hn (y : ℝ) (hy : y ∈ B) : y ≠ 0 := by linarith [hy.1]
  have hc := (hΦ.1 0).continuous
  have hc' := (hs 0).continuous
  unfold Z wave e
  fun_prop (disch := first | exact hn | intro y hy; exact pow_ne_zero _ (hn y hy))

lemma diag_Z (Φ W : ℝ → ℝ) (h Y : ℝ) (u : ℚ) :
    (∫ y : ℝ, Z Φ W h Y u u y) = (J Φ W (h*u):ℂ) := by
  unfold J
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  let p := -2*Real.pi*(u:ℝ)*Y/y
  have he := Smooth.phase_product (W y) (Φ (h*u/y^2)) (Φ (h*u/y^2)) p p 0 (sub_self _)
  rw [show e 0 = 1 by simp [e],mul_one,mul_assoc (W y),←sq] at he
  exact he

lemma diag_le (s : Finset ℚ) (A : ℚ → ℚ → ℂ) (G : ℚ → ℂ) (f : ℚ → ℚ → ℝ)
    (C : ℝ) (h1 : ∀ u, A u u = G u)
    (h2 : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ‖A u v‖ ≤ C*f u v) :
    ‖(∑ u ∈ s, ∑ v ∈ s, A u v) - ∑ u ∈ s, G u‖ ≤
      C*(∑ u ∈ s, ∑ v ∈ s, if u=v then 0 else f u v) := by
  rw [←sum_sub_distrib,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro u hu
  have he : G u = ∑ v ∈ s, if u=v then G u else 0 := by simp [hu]
  rw [he,←sum_sub_distrib,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro v hv
  by_cases huv : u = v
  · subst v; simp [h1]
  · simp only [ite_eq_right huv,sub_zero]
    exact h2 u hu v hv huv


lemma prod_expand (s : Finset ℚ) (A B : ℚ → ℝ) (F : ℚ → ℂ) (w : ℂ) :
    w*(∑ u ∈ s, (A u:ℂ)*F u)*star (∑ v ∈ s, (B v:ℂ)*F v) =
    ∑ u ∈ s, ∑ v ∈ s, ((A u*B v:ℝ):ℂ)*(w*F u*star (F v)) := by
  conv_lhs => lhs; rw [mul_sum]
  rw [star_sum,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

lemma expand_Z (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1)
    (a b D : ℕ) (ha : 1≤a) (hb : 1≤b) (hd : 1≤D) (h Y : ℝ) (hh : 10 ≤ h) :
    let M := fun y : ℝ => (W y:ℂ)*T Φ a D h Y y*star (T Φ b D h Y y)
    Integrable M ∧
    (∫ y, M y) = ∑ u ∈ grid D h, ∑ v ∈ grid D h,
      ((cut a D h u * cut b D h v:ℝ):ℂ) * ∫ y, Z Φ W h Y u v y := by
  intro M
  let s := grid D h
  let c := fun u v => ((cut a D h u * cut b D h v:ℝ):ℂ)
  have he : M = fun y => ∑ u ∈ s, ∑ v ∈ s, c u v*Z Φ W h Y u v y := by
    funext y
    by_cases hy : y ∈ Set.Icc (1:ℝ) (3/2)
    · unfold M
      rw [expand_T Φ hΦ a D h Y y ha hd hh hy,expand_T Φ hΦ b D h Y y hb hd hh hy]
      exact prod_expand s (cut a D h) (cut b D h) (fun u => wave Φ h Y u y) (W y)
    · have hw' := (hw y).1 (fun h => hy (Set.Ioo_subset_Icc_self h))
      simp [M,Z,hw']
  have hi (u v : ℚ) : Integrable (fun y => c u v * Z Φ W h Y u v y) :=
    (int_Z Φ W hΦ hs hw h Y u v).const_mul _
  have hj (u : ℚ) : Integrable (fun y => ∑ v ∈ s, c u v * Z Φ W h Y u v y) :=
    integrable_finsetSum _ (fun v _ => hi u v)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun u _ => hj u),?_⟩
  rw [integral_finsetSum _ (fun u _ => hj u)]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ (fun v _ => hi u v)]
  refine sum_congr rfl fun v _ => ?_
  exact integral_const_mul _ _

end MatrixEstimate

open MatrixEstimate

theorem T_bound (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1)
    (a b D : ℕ) (ha : 1≤a) (hb : 1≤b) (hd : 1≤D) :
    ∃ B : ℝ, 0<B ∧ ∀ h Y : ℝ, 10≤h → h^(5/2:ℝ) ≤ Y →
    let M := fun y : ℝ => (W y:ℂ)*T Φ a D h Y y*star (T Φ b D h Y y)
    Integrable M ∧ h^(3/2:ℝ)*‖(∫ y, M y) -
      ((∑ u ∈ grid D h, cut a D h u * cut b D h u * J Φ W (h*(u:ℝ)) : ℝ):ℂ)‖ ≤ B/h := by
  obtain ⟨C,hc,ho⟩ := oscill Φ W hΦ hs hw
  obtain ⟨K,hk,he⟩ := off_bound a b D ha hb hd
  refine ⟨C*K,by positivity,?_⟩
  intro h Y hh hy M
  have hp : 0 < h := by linarith
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  obtain ⟨hi,hm⟩ := expand_Z Φ W hΦ hs hw a b D ha hb hd h Y hh
  refine ⟨hi,?_⟩
  rw [hm,Complex.ofReal_sum]
  let r := fun u v : ℚ => |cut a D h u| * |cut b D h v| / (Y*|(u:ℝ)-(v:ℝ)|)^16
  have hpt (u : ℚ) (hu : u ∈ grid D h) (v : ℚ) (hv : v ∈ grid D h) (huv : u ≠ v) :
      ‖((cut a D h u * cut b D h v:ℝ):ℂ) * ∫ y, Z Φ W h Y u v y‖ ≤ C*r u v := by
    obtain ⟨hu₁,hu₂⟩ := (mem_filter.mp hu).2
    obtain ⟨hv₁,hv₂⟩ := (mem_filter.mp hv).2
    have hbound := ho h Y (by linarith) hY u v hu₁ hu₂ hv₁ hv₂ huv
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    apply (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ |cut a D h u| * |cut b D h v|)).trans_eq
    unfold r
    ring
  refine le_trans (mul_le_mul_of_nonneg_left (diag_le _ _ _ r C ?_ hpt) (by positivity)) ?_
  · intro u
    rw [diag_Z, Complex.ofReal_mul _ (J _ _ _)]
  · rw [mul_left_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (he h Y hh hy) hc.le

end
end FareySpec
end

section
noncomputable section
namespace FareySpec
open FreqBlock FreqLift MeasureTheory

private lemma self_re (w : ℝ) (z : ℂ) :
    RCLike.re ((w:ℂ)*z*star z) = w*‖z‖^2 := by
  change Complex.re _ = _
  rw [mul_assoc,Complex.star_def,Complex.mul_conj,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem integral_error (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1)
    (a b D : ℕ) (h Y : ℝ) (ha : 1≤a) (hb : 1≤b) (hh : 10≤h) (hY : 0<Y) :
    let M := fun i j y => (W y:ℂ)*T Φ i D h Y y*star (T Φ j D h Y y)
    let N := fun y => (W y:ℂ)*U Φ a h Y y*star (U Φ b h Y y)
    let E := fun i y => W y*‖U Φ i h Y y-T Φ i D h Y y‖^2
    Integrable (M a b) → Integrable (M a a) → Integrable (M b b) →
    Integrable (E a) → Integrable (E b) → Integrable N ∧
    ∀ t : ℝ, 0<t → ‖(∫ y, N y) - (∫ y, M a b y)‖ ≤
    t * (‖∫ y, M a a y‖+‖∫ y, M b b y‖) + (1+1/t)*((∫ y, E a y)+(∫ y, E b y)) := by
  intro M N E hab haa hbb hea heb
  have hh' : 0 < h := by linarith
  have hm := (FreqLift.measurable Φ hΦ).2
  have hn : Measurable N := by
    let B := Set.Icc (1:ℝ) (3/2)
    have hw' := Complex.measurable_ofReal.comp (hs 0).continuous.measurable
    have he : N = fun y => (W y:ℂ) * B.indicator (U Φ a h Y) y *
        star (B.indicator (U Φ b h Y) y) := by
      funext y
      by_cases hy : y ∈ B
      · simp only [N,Set.indicator_of_mem hy]
      · have ho : y ∉ Set.Ioo (1:ℝ) (3/2) := fun h => hy (Set.Ioo_subset_Icc_self h)
        simp [N,(hw y).1 ho]
    rw [he]
    exact (hw'.mul (hm a ha h Y hh' hY)).mul
      ((continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp (hm b hb h Y hh' hY))
  let P := fun t y => t*(RCLike.re (M a a y)+RCLike.re (M b b y)) + (1+1/t)*(E a y+E b y)
  have hp (t : ℝ) : Integrable (P t) :=
    ((haa.re.add hbb.re).const_mul t).add ((hea.add heb).const_mul (1+1/t))
  have hbnd (t : ℝ) (ht : 0 < t) (y : ℝ) : ‖N y - M a b y‖ ≤ P t y := by
    unfold P M N E
    rw [self_re,self_re,mul_assoc,mul_assoc (W y:ℂ) (T Φ a D h Y y), ← mul_sub,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw y).2.1]
    exact (mul_le_mul_of_nonneg_left (product_err ht) (hw y).2.1).trans_eq (by ring)
  have hi : Integrable (N - M a b) := (hp 1).mono'
    (hn.aestronglyMeasurable.sub hab.aestronglyMeasurable)
      (Filter.Eventually.of_forall (hbnd 1 (by norm_num)))
  have hi' : Integrable N := by simpa only [sub_add_cancel] using hi.add hab
  refine ⟨hi',?_⟩
  intro t ht
  rw [← integral_sub hi' hab]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hi.norm (hp t) (hbnd t ht)).trans ?_)
  unfold P
  have hr : Integrable (fun y => RCLike.re (M a a y)+RCLike.re (M b b y)) := haa.re.add hbb.re
  have he : Integrable (fun y => E a y + E b y) := hea.add heb
  rw [integral_add (hr.const_mul t) (he.const_mul (1+1/t)),
    integral_const_mul,integral_const_mul,integral_add haa.re hbb.re,integral_add hea heb,
    integral_re haa,integral_re hbb]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)) ht.le) _

end FareySpec
end
end

section
noncomputable section
namespace FareySpec
open FreqLift FreqBlock Finset MeasureTheory Filter
open scoped Topology

def weightOK (W : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, (t ∉ Set.Ioo (1:ℝ) (3/2) → W t = 0) ∧ 0 ≤ W t ∧ W t ≤ 1

def squareTail (a : ℕ) (p : Param) (u : ℚ) : ℝ :=
  if 0 < u ∧ (u:ℝ) ≤ 5/p.2.1 then (cut a p.1 p.2.1 u - V a u)^2 else 0

def spectral (Φ W : ℝ → ℝ) (a b : ℕ) (p : Param) (u : ℚ) :=
  V a u * V b u * J Φ W (p.2.1*(u:ℝ))

def spectralMain (Φ W : ℝ → ℝ) (a b : ℕ) (p : Param) :=
  normFactor p * ∑' u, spectral Φ W a b p u

def spectralCut (Φ W : ℝ → ℝ) (a b : ℕ) (p : Param) :=
  normFactor p * ∑ u ∈ grid p.1 p.2.1,
    cut a p.1 p.2.1 u * cut b p.1 p.2.1 u * J Φ W (p.2.1*(u:ℝ))

def specConst (Φ W : ℝ → ℝ) (a b : ℕ) := I Φ W * ∑' z, C a b z

def spectralLaw (Φ W : ℝ → ℝ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    (∀ᶠ p in far, Summable (spectral Φ W a b p)) ∧
      Tendsto (spectralMain Φ W a b) far (𝓝 (specConst Φ W a b))

def lowLaw : Prop :=
  ∀ a : ℕ, 1 ≤ a → (∀ᶠ p in far, Summable (squareTail a p)) ∧
    Tendsto (fun p => normFactor p * ∑' u, squareTail a p u) far (𝓝 0)

def lowApprox : Prop :=
  ∀ a : ℕ, 1 ≤ a →
  ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
  ∃ h₀ : ℝ, 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
    Summable (squareTail a (D,h,0)) ∧
    normFactor (D,h,0) * (∑' u, squareTail a (D,h,0) u) ≤ ε

lemma to_low (hl : lowApprox) : lowLaw := by
  intro a ha
  have he (ε : ℝ) (he : 0 < ε) : ∀ᶠ p in far, Summable (squareTail a p) ∧
      normFactor p * (∑' u, squareTail a p u) ≤ ε := by
    obtain ⟨d,hd,r⟩ := hl a ha ε he
    refine eventually_far.mpr ⟨d,hd,fun D hD => ?_⟩
    obtain ⟨t,_,ht⟩ := r D hD
    exact ⟨max 10 t,le_max_left ..,fun h hh _ _ _ => ht h ((le_max_right ..).trans hh)⟩
  refine ⟨(he 1 one_pos).mono fun _ h => h.1, tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro t ht
    filter_upwards [far_nn] with p hp
    refine ht.trans_le (mul_nonneg hp (tsum_nonneg fun u => ?_))
    unfold squareTail
    split <;> positivity
  · intro t ht
    exact (he (t/2) (half_pos ht)).mono fun _ h => h.2.trans_lt (half_lt_self ht)

private lemma scalar_product_err {x y X Y t : ℝ} (ht : 0 < t) :
    |X*Y-x*y| ≤ t*(x^2+y^2)+(1+1/t)*((X-x)^2+(Y-y)^2) := by
  have hx := product_err (X:=(X:ℂ)) (Y:=(Y:ℂ)) (x:=(x:ℂ)) (y:=(y:ℂ)) ht
  simpa only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] using hx

private lemma scalar_weight_err {x y X Y t j B : ℝ} (ht : 0 < t)
    (hj : 0 ≤ j) (hb : j ≤ B) :
    |X*Y*j - x*y*j| ≤ t*(x*x*j+y*y*j) + (1+1/t)*(B*((X-x)^2+(Y-y)^2)) := by
  rw [← sub_mul, abs_mul, abs_of_nonneg hj]
  refine (mul_le_mul_of_nonneg_right (scalar_product_err ht) hj).trans ?_
  have hi := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (1+1/t)*((X-x)^2+(Y-y)^2) by positivity)
  linarith

private lemma scalar_tsum_bound {x y s r l m : ℚ → ℝ} {t B : ℝ}
    (hx : Summable x) (hy : Summable y) (hs : Summable s) (hr : Summable r)
    (hl : Summable l) (hm : Summable m)
    (h : ∀ u, |x u - y u| ≤ t*(s u+r u) + (1+1/t)*(B*(l u+m u))) :
    |(∑' u, x u)-(∑' u, y u)| ≤
      t*((∑' u,s u)+(∑' u,r u)) + (1+1/t)*(B*((∑' u,l u)+(∑' u,m u))) := by
  rw [← hx.tsum_sub hy,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (hx.sub hy).norm).trans ?_
  have h₁ := (hs.add hr).mul_left t
  have h₂ := ((hl.add hm).mul_left B).mul_left (1+1/t)
  simp only [Real.norm_eq_abs]
  refine ((hx.sub hy).abs.tsum_le_tsum h (h₁.add h₂)).trans_eq ?_
  rw [h₁.tsum_add h₂, tsum_mul_left,tsum_mul_left,tsum_mul_left,
    hs.tsum_add hr, hl.tsum_add hm]

lemma cut_estimate {Φ W : ℝ → ℝ} {a b : ℕ} (ha : 1 ≤ a) {B t : ℝ}
    (hJ : ∀ (h : ℝ) (u : ℚ), 1 ≤ h → 0 ≤ J Φ W (h*(u:ℝ)) ∧ J Φ W (h*(u:ℝ)) ≤ B ∧
      (¬ (0 < u ∧ (u:ℝ) ≤ 5/h) → J Φ W (h*(u:ℝ)) = 0))
    (ht : 0 < t) (p : Param) (hd : 1 ≤ p.1) (hh : 10 ≤ p.2.1)
    (hs : Summable (spectral Φ W a b p)) (hl : Summable (spectral Φ W a a p))
    (hr : Summable (spectral Φ W b b p))
    (hm : Summable (squareTail a p)) (hn : Summable (squareTail b p)) :
    ‖spectralCut Φ W a b p - spectralMain Φ W a b p‖ ≤
      t*(spectralMain Φ W a a p + spectralMain Φ W b b p) +
        (1+1/t)*(B*(normFactor p*(∑' u, squareTail a p u) +
          normFactor p*(∑' u, squareTail b p u))) := by
  let c := fun u => cut a p.1 p.2.1 u * cut b p.1 p.2.1 u * J Φ W (p.2.1*(u:ℝ))
  have hc (u : ℚ) (hu : u ∉ grid p.1 p.2.1) : c u = 0 := by
    by_cases hx : 0 < u ∧ (u:ℝ) ≤ 5/p.2.1
    · simp only [c,cut_out a p.1 p.2.1 ha hd hh u hx.1 hx.2 hu,zero_mul]
    · simp only [c,(hJ _ u (by linarith : 1 ≤ p.2.1)).2.2 hx,mul_zero]
  have he (u : ℚ) : |c u-spectral Φ W a b p u| ≤
      t*(spectral Φ W a a p u + spectral Φ W b b p u) +
        (1+1/t)*(B*(squareTail a p u + squareTail b p u)) := by
    obtain ⟨h₁,h₂,h₃⟩ := hJ _ u (by linarith : 1 ≤ p.2.1)
    by_cases hx : 0 < u ∧ (u:ℝ) ≤ 5/p.2.1
    · simp only [squareTail,ite_eq_left hx]
      exact scalar_weight_err ht h₁ h₂
    · simp [c,spectral,squareTail,hx,h₃ hx]
  have hb := scalar_tsum_bound (summable_of_ne_finset_zero hc) hs hl hr hm hn he
  rw [tsum_eq_sum hc] at hb
  have hnorm : 0 ≤ normFactor p := Real.rpow_nonneg (by linarith) _
  unfold spectralCut spectralMain
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hnorm]
  refine (mul_le_mul_of_nonneg_left hb hnorm).trans_eq ?_
  ring

lemma cut_limit {Φ W : ℝ → ℝ} (hl : lowLaw) (hs : spectralLaw Φ W)
    (hJ : ∃ B : ℝ, 0 < B ∧ ∀ (h : ℝ) (u : ℚ), 1 ≤ h →
      0 ≤ J Φ W (h*(u:ℝ)) ∧ J Φ W (h*(u:ℝ)) ≤ B ∧
      (¬ (0 < u ∧ (u:ℝ) ≤ 5/h) → J Φ W (h*(u:ℝ)) = 0))
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Tendsto (spectralCut Φ W a b) far (𝓝 (specConst Φ W a b)) := by
  obtain ⟨B,_,hj⟩ := hJ
  obtain ⟨h₀,t₀⟩ := hs a b ha hb
  obtain ⟨h₁,t₁⟩ := hs a a ha ha
  obtain ⟨h₂,t₂⟩ := hs b b hb hb
  obtain ⟨h₃,t₃⟩ := hl a ha
  obtain ⟨h₄,t₄⟩ := hl b hb
  have ht := (t₃.add t₄).const_mul B
  rw [add_zero,mul_zero] at ht
  refine switch t₀ (small_modulus (t₁.add t₂) ht (.of_forall fun _ => norm_nonneg _) ?_)
  intro t ht'
  filter_upwards [far_good,h₀,h₁,h₂,h₃,h₄] with p hp h₀' h₁' h₂' h₃' h₄'
  exact cut_estimate ha hj ht' p hp.1 hp.2.1 h₀' h₁' h₂' h₃' h₄'

end FareySpec
end
end

section
noncomputable section
namespace FareySpec
open FreqLift FreqBlock Finset MeasureTheory Filter
open scoped Topology

def timeTail (Φ W : ℝ → ℝ) (a : ℕ) (p : Param) (y : ℝ) :=
  W y*‖U Φ a p.2.1 p.2.2 y-T Φ a p.1 p.2.1 p.2.2 y‖^2

def timeMain (Φ W : ℝ → ℝ) (a b : ℕ) (p : Param) (y : ℝ) :=
  (W y:ℂ)*U Φ a p.2.1 p.2.2 y*star (U Φ b p.2.1 p.2.2 y)

def timeCut (Φ W : ℝ → ℝ) (a b : ℕ) (p : Param) (y : ℝ) :=
  (W y:ℂ)*T Φ a p.1 p.2.1 p.2.2 y*star (T Φ b p.1 p.2.1 p.2.2 y)

def scaled (M : Param → ℝ → ℂ) (p : Param) :=
  (normFactor p:ℂ)*(∫ y : ℝ, M p y)

def timeApprox (Φ W : ℝ → ℝ) : Prop :=
  ∀ a : ℕ, 1 ≤ a →
  ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
  ∃ h₀ : ℝ, 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
  ∀ Y : ℝ, h^(5/2:ℝ) ≤ Y → Y ≤ h^(9/2:ℝ) →
    Integrable (timeTail Φ W a (D,h,Y)) ∧
    normFactor (D,h,Y)*(∫ y, timeTail Φ W a (D,h,Y) y) ≤ ε

def timeLaw (Φ W : ℝ → ℝ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → (∀ᶠ p in far, Integrable (timeTail Φ W a p)) ∧
    Tendsto (fun p => normFactor p * (∫ y, timeTail Φ W a p y)) far (𝓝 0)

def crossLaw (Φ W : ℝ → ℝ) (M : ℕ → ℕ → Param → ℝ → ℂ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (∀ᶠ p in far, Integrable (M a b p)) ∧
    Tendsto (scaled (M a b)) far (𝓝 (specConst Φ W a b : ℂ))

lemma to_time {Φ W : ℝ → ℝ} (hw : weightOK W) (hl : timeApprox Φ W) : timeLaw Φ W := by
  intro a ha
  have he (ε : ℝ) (he : 0 < ε) : ∀ᶠ p in far, Integrable (timeTail Φ W a p) ∧
      normFactor p * (∫ y, timeTail Φ W a p y) ≤ ε := by
    obtain ⟨d,hd,r⟩ := hl a ha ε he
    refine eventually_far.mpr ⟨d,hd,fun D hD => ?_⟩
    obtain ⟨t,_,ht⟩ := r D hD
    exact ⟨max 10 t,le_max_left ..,fun h hh => ht h ((le_max_right ..).trans hh)⟩
  refine ⟨(he 1 one_pos).mono fun _ h => h.1, tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro t ht
    filter_upwards [far_nn] with p hp
    exact ht.trans_le (mul_nonneg hp (integral_nonneg fun y =>
      mul_nonneg (hw y).2.1 (sq_nonneg _)))
  · intro t ht
    exact (he (t/2) (half_pos ht)).mono fun _ h => h.2.trans_lt (half_lt_self ht)

lemma to_cut {Φ W : ℝ → ℝ} (hΦ : valid Φ) (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : weightOK W) (hL : lowLaw) (hv : spectralLaw Φ W) :
    crossLaw Φ W (timeCut Φ W) := by
  intro a b ha hb
  have ht := T_bound Φ W hΦ hs hw a b
  have hc := cut_limit hL hv (J_bound_uniform Φ W hΦ hs hw) a b ha hb
  constructor
  · filter_upwards [far_good] with p hp
    obtain ⟨_,_,h⟩ := ht p.1 ha hb hp.1
    exact (h p.2.1 p.2.2 hp.2.1 hp.2.2.1).1
  · refine switch (Complex.continuous_ofReal.continuousAt.tendsto.comp hc)
      (far_decay (.of_forall fun _ => norm_nonneg _) ?_)
    intro D hd
    obtain ⟨B,hB,h⟩ := ht D ha hb hd
    refine ⟨B,hB,fun H Y hh hy => ?_⟩
    have hn : 0 ≤ normFactor (D,H,Y) := Real.rpow_nonneg (by change 0 ≤ H; linarith) _
    unfold scaled
    simp only [Function.comp_apply,spectralCut,Complex.ofReal_mul (normFactor _),
      ← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    exact (h H Y hh hy).2

private lemma norm_change (z w : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖(r:ℂ)*z-(r:ℂ)*w‖ = r*‖z-w‖ := by
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

private lemma norm_scale (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖(r:ℂ)*z‖ = r*‖z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

private lemma apply_scale {t r l m : ℝ} {u v x y : ℂ} (hr : 0 ≤ r)
    (hh : ‖u-v‖ ≤ t*(‖x‖+‖y‖)+(1+1/t)*(l+m)) :
    ‖(r:ℂ)*u-(r:ℂ)*v‖ ≤
      t*(‖(r:ℂ)*x‖+‖(r:ℂ)*y‖)+(1+1/t)*(r*l+r*m) := by
  rw [norm_change _ _ hr, norm_scale _ hr, norm_scale _ hr]
  refine (mul_le_mul_of_nonneg_left hh hr).trans_eq ?_
  ring

lemma to_main {Φ W : ℝ → ℝ} (hΦ : valid Φ) (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : weightOK W) (ht : timeLaw Φ W) (hc : crossLaw Φ W (timeCut Φ W)) :
    crossLaw Φ W (timeMain Φ W) := by
  intro a b ha hb
  obtain ⟨h₀,t₀⟩ := hc a b ha hb
  obtain ⟨h₁,t₁⟩ := hc a a ha ha
  obtain ⟨h₂,t₂⟩ := hc b b hb hb
  obtain ⟨h₃,t₃⟩ := ht a ha
  obtain ⟨h₄,t₄⟩ := ht b hb
  have ih := integral_error Φ W hΦ hs hw a b
  have hE := t₃.add t₄
  rw [add_zero] at hE
  constructor
  · filter_upwards [far_good,h₀,h₁,h₂,h₃,h₄] with p hp h₀' h₁' h₂' h₃' h₄'
    exact (ih p.1 p.2.1 p.2.2 ha hb hp.2.1 hp.2.2.2.2 h₀' h₁' h₂' h₃' h₄').1
  · refine switch t₀ (small_modulus (t₁.norm.add t₂.norm) hE (.of_forall fun _ => norm_nonneg _) ?_)
    intro t ht'
    filter_upwards [far_good,far_nn,h₀,h₁,h₂,h₃,h₄] with p hp hn h₀' h₁' h₂' h₃' h₄'
    exact apply_scale hn ((ih p.1 p.2.1 p.2.2 ha hb hp.2.1 hp.2.2.2.2
      h₀' h₁' h₂' h₃' h₄').2 t ht')

lemma result {Φ W : ℝ → ℝ} (hΦ : valid Φ) (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : weightOK W) (ht : timeApprox Φ W) (hl : lowApprox)
    (hv : spectralLaw Φ W) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ h₀ : ℝ, 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
    ∀ Y : ℝ, h^(5/2:ℝ) ≤ Y → Y ≤ h^(9/2:ℝ) →
      Integrable (timeMain Φ W a b (0,h,Y)) ∧
        ‖scaled (timeMain Φ W a b) (0,h,Y)-(specConst Φ W a b : ℂ)‖ ≤ ε := by
  obtain ⟨hi,hm⟩ := to_main hΦ hs hw (to_time hw ht) (to_cut hΦ hs hw (to_low hl) hv) a b ha hb
  obtain ⟨d,_,g⟩ := eventually_far.mp (hi.and (Metric.tendsto_nhds.mp hm ε hε))
  obtain ⟨t,ht',h⟩ := g d le_rfl
  refine ⟨t,by linarith,fun H hh Y hy hy' => ?_⟩
  obtain ⟨h₁,h₂⟩ := h H hh Y hy hy'
  rw [dist_eq_norm] at h₂
  exact ⟨h₁,h₂.le⟩

end FareySpec
end
end

namespace FareySpec
open Filter
lemma law (Φ W : ℝ → ℝ) (hΦ : FreqBlock.valid Φ) (hs : ∀ n : ℕ, ContDiff ℝ n W)
    (hw : weightOK W) (hnΦ : ∃ x, Φ x ≠ 0) (hnw : ∃ x, 0 < W x) :
    spectralLaw Φ W := by
  intro a b ha hb
  obtain ⟨_,_,hx,ht⟩ := spec_limit Φ W hΦ hs hw hnΦ hnw a b ha hb
  refine ⟨?_,ht.comp far_h⟩
  filter_upwards [far_good] with p hp
  exact hx p.2.1 (by linarith [hp.2.1])
end FareySpec

open FareySpec FreqLift in
theorem Conjectures.TriangleLogSaving.SF8V2 :
∀ Φ W : ℝ → ℝ, (∀ order : ℕ, ContDiff ℝ order Φ) → (∀ order : ℕ, ContDiff ℝ order W) →
 (∀ x : ℝ, (x ∉ Set.Ioo (1:ℝ) 2 → Φ x = 0) ∧
   (x ∉ Set.Ioo (1:ℝ) (3/2) → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1) →
 (∃ x, Φ x ≠ 0) → (∃ x, 0 < W x) →
let v : ℕ → ℕ → ℝ := fun a q =>
  if 0 < q ∧ Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let m : ℕ → ℝ := fun a => 6 / Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : ℝ → ℂ := fun x => ∫ z : ℝ, (Φ z:ℂ)*e (-2*Real.pi*z*x)
let H : ℕ → ℝ → ℝ → ℝ := fun a h y => (a:ℝ)*h/y^2
let k : ℕ → ℝ → ℝ → ℝ → ℝ → ℂ := fun a h Y y q =>
  F (((a:ℝ)*Y/y-q)/H a h y)
(∀ a : ℕ, 1 ≤ a → Summable (fun d : ℕ => |c a d/(d:ℝ)|) ∧
  ∀ h Y y : ℝ, 0 < h → 0 < Y → y ∈ Set.Icc (1:ℝ) (3/2) →
   Summable (fun q : ℕ => ‖((v a (q+1)-m a:ℝ):ℂ)*k a h Y y (q+1:ℕ)‖)) ∧
(let U : ℕ → ℝ → ℝ → ℝ → ℂ := fun a h Y y =>
  (∑' q : ℕ, if q = 0 then (0:ℂ) else ((v a q-m a:ℝ):ℂ)*k a h Y y q) /
   (((a:ℝ)*H a h y:ℝ):ℂ)
let μ : ℕ → ℝ := fun r => (ArithmeticFunction.moebius r:ℝ)
let T : ℕ → ℕ → ℝ → ℝ → ℝ → ℂ := fun a D h Y y =>
 (∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 ⌊h^(51/100:ℝ)⌋₊,
   let M := d*r^2
   ((c a d*μ r:ℝ):ℂ) * ∑' q : ℤ,
     (((if (M:ℤ) ∣ q then 1 else 0) - 1/(M:ℝ) : ℝ):ℂ)*k a h Y y q)
 / (((a:ℝ)*H a h y:ℝ):ℂ)
let g : ℕ → ℚ → ℕ × ℕ → ℝ := fun a u p =>
 if 0 < p.1 ∧ 0 < p.2 ∧ (u/(a:ℚ)).den ∣ p.1*p.2^2 then
   c a p.1 * μ p.2 / ((a:ℝ)*(p.1:ℝ)*(p.2:ℝ)^2) else 0
let V : ℕ → ℚ → ℝ := fun a u => ∑' p, g a u p
let L : ℕ → ℝ := fun t => ∏ p ∈ t.primeFactors,
 let x := (p:ℝ)
 let u := (x/(x-1))^2
 u/((1-1/x)*(1+u/x))
let f : ℕ → ℕ → ℝ := fun n t =>
 if Squarefree t ∧ Nat.Coprime n t then (L t)^2 else 0
let ρ : ℕ → ℝ := fun n =>
 ∏' p : ℕ, if p.Prime then (1-1/(p:ℝ))*(1+f n p/(p:ℝ)) else 1
let cut : ℕ → ℕ → ℝ → ℚ → ℝ := fun a D h u =>
  ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 ⌊h^(51/100:ℝ)⌋₊, g a u (d,r)
(∀ a : ℕ, 1 ≤ a →
∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
∃ h₀ : ℝ, 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
∀ Y : ℝ, h^(5/2:ℝ) ≤ Y → Y ≤ h^(9/2:ℝ) →
let err : ℝ → ℝ := fun y => W y*‖U a h Y y-T a D h Y y‖^2
MeasureTheory.Integrable err ∧ h^(3/2:ℝ)*(∫ y : ℝ, err y) ≤ ε) →
(∀ a : ℕ, 1 ≤ a →
∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
∃ h₀ : ℝ, 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
let Q : ℚ → ℝ := fun u => if 0 < u ∧ (u:ℝ) ≤ 5/h then (cut a D h u-V a u)^2 else 0
Summable Q ∧ h^(3/2:ℝ)*(∑' u, Q u) ≤ ε) →
let I : ℝ := (∫ y : ℝ, W y * y^3) * (∫ x : ℝ, Real.sqrt x * (Φ x)^2) / 2
∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
let C : ℕ × ℕ → ℝ := fun p =>
 let r := p.1
 let m := p.2
 let u := (r:ℚ)/(m:ℚ)
 if 0 < r ∧ 0 < m ∧ Nat.Coprime r m ∧ Squarefree m then
   ρ (a*b*r*m)*((m:ℝ)/(r:ℝ))^(3/2:ℝ)*V a u*V b u else 0
(∀ u : ℚ, Summable (fun p => |g a u p|) ∧ Summable (fun p => |g b u p|)) ∧
Summable (fun p => |C p|) ∧
∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
∀ Y : ℝ, h^(5/2:ℝ) ≤ Y → Y ≤ h^(9/2:ℝ) →
let M : ℝ → ℂ := fun y => (W y:ℂ)*U a h Y y*star (U b h Y y)
MeasureTheory.Integrable M ∧
 ‖((h^(3/2:ℝ):ℝ):ℂ)*(∫ y : ℝ, M y) - ((I*(∑' p, C p):ℝ):ℂ)‖ ≤ ε) := by
  intro Φ W hΦ hs hz hnΦ hnw
  have hv : FreqBlock.valid Φ := ⟨hΦ,fun x => (hz x).1⟩
  have hw : FareySpec.weightOK W := fun x => (hz x).2
  have hmean := (Conjectures.TriangleLogSaving.SF1V2 Φ W hΦ hs hz hnΦ hnw).1
  refine ⟨hmean,?_⟩
  intro U' μ' T' g' V' L' f' ρ' cut' hT hQ I' a b ha hb C'
  obtain ⟨h₁,h₂,_⟩ := spec_limit Φ W hv hs hw hnΦ hnw a b ha hb
  refine ⟨h₁,h₂,?_⟩
  have hu : timeApprox Φ W := hT
  have hq : lowApprox := hQ
  exact FareySpec.result hv hs hw hu hq (law Φ W hv hs hw hnΦ hnw) a b ha hb
