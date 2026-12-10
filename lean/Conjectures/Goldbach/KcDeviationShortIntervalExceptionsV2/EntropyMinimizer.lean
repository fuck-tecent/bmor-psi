import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.DistanceGrowth
import Mathlib.Analysis.Convex.StdSimplex

open Finset Real
open scoped BigOperators Pointwise NNReal
namespace ShortIntervalExceptions.Spectrum
noncomputable section

abbrev Weights (A : Finset ℤ) := stdSimplex ℝ A

def simplexLaw {A : Finset ℤ} (p : Weights A) : Law :=
  AddMonoidAlgebra.ofCoeff (Finsupp.indicator A fun x hx => ⟨p.val ⟨x,hx⟩,p.property.1 _⟩)

lemma simplex_atoms {A : Finset ℤ} (p : Weights A) : atoms (simplexLaw p) ⊆ A :=
  Finsupp.support_indicator_subset _ _

lemma simplex_wt {A : Finset ℤ} (p : Weights A) {x : ℤ} (hx : x ∈ A) :
    wt (simplexLaw p) x = p.val ⟨x,hx⟩ := by
  exact congrArg (fun z : ℝ≥0 => (z : ℝ)) (Finsupp.indicator_of_mem hx
    (fun x hx => (⟨p.val ⟨x,hx⟩,p.property.1 _⟩ : ℝ≥0)))

private lemma total_on {A : Finset ℤ} (P : Law) (hs : atoms P ⊆ A) :
    total P = ∑ a : A, wt P a := by
  rw [total,sum_subset hs (fun a _ ha => atom_zero P ha)]
  exact (Finset.sum_coe_sort ..).symm

lemma simplex_total {A : Finset ℤ} (p : Weights A) : total (simplexLaw p)=1 := by
  rw [total_on _ (simplex_atoms p)]
  simp_rw [simplex_wt p (Subtype.prop _)]
  exact p.property.2

private lemma simplex_represents {A : Finset ℤ} (P : Law) (hP : total P=1) (hs : atoms P ⊆ A) :
    ∃ p : Weights A, simplexLaw p = P := by
  let p : Weights A := ⟨fun a => wt P a, fun _ => NNReal.coe_nonneg _,(total_on P hs).symm.trans hP⟩
  refine ⟨p,?_⟩
  ext a
  change wt (simplexLaw p) a = wt P a
  by_cases ha : a ∈ A
  · exact simplex_wt p ha
  · rw [atom_zero _ (fun h => ha (simplex_atoms p h)),atom_zero P (fun h => ha (hs h))]

private lemma continuous_wt_simplex (A : Finset ℤ) (a : ℤ) :
    Continuous fun p : Weights A => wt (simplexLaw p) a := by
  by_cases ha : a ∈ A
  · simp_rw [simplex_wt _ ha]
    exact (continuous_apply (⟨a,ha⟩ : A)).comp continuous_subtype_val
  · have hz (p : Weights A) := atom_zero (simplexLaw p) (fun h => ha (simplex_atoms p h))
    simp only [hz,continuous_const]

private lemma continuous_entropy_on {T : Type*} [TopologicalSpace T] (P : T → Law)
    (A : Finset ℤ) (hs : ∀ t, atoms (P t) ⊆ A) (hp : ∀ a, Continuous fun t => wt (P t) a) :
    Continuous fun t => entropy (P t) := by
  have he (t) : entropy (P t) = -(∑ a ∈ A, wt (P t) a * Real.log (wt (P t) a)) := by
    rw [entropy,sum_subset (hs t) (fun a _ ha => by simp [atom_zero _ ha])]
  simp_rw [he]
  exact (continuous_finsetSum _ fun a _ => Real.continuous_mul_log.comp (hp a)).neg

private lemma continuous_conv_entropy {T : Type*} [TopologicalSpace T] (P Q : T → Law)
    (A B : Finset ℤ) (hs : ∀ t, atoms (P t) ⊆ A) (ht : ∀ t, atoms (Q t) ⊆ B)
    (hp : ∀ a, Continuous fun t => wt (P t) a) (hq : ∀ a, Continuous fun t => wt (Q t) a) :
    Continuous fun t => entropy (P t*Q t) := by
  apply continuous_entropy_on _ (A+B) (fun t => (atoms_mul_subset ..).trans (add_subset_add (hs t) (ht t)))
  intro a
  have he (t) : wt (P t * Q t) a = ∑ x ∈ A, wt (P t) x*wt (Q t) (a-x) := by
    rw [conv_weight,sum_subset (hs t) (fun x _ hx => by simp [atom_zero _ hx])]
  simp_rw [he]
  exact continuous_finsetSum _ fun x _ => (hp x).mul (hq (a-x))

lemma reflected_uniform (A : Finset ℤ) : reflected (uniform A) = uniform (-A) := by
  ext a
  change wt (reflected (uniform A)) a = wt (uniform (-A)) a
  rw [wt_reflected]
  simp [wt,uniform,Finsupp.indicator_apply]

lemma distance_uniform (A : Finset ℤ) (hA : A.Nonempty) (X : Law) :
    ruzsaDistance X (uniform A) = distUniform X A := by
  simp [ruzsaDistance,distUniform,difference,reflected_uniform,entropy_uniform A hA]

def penalty (A : Finset ℤ) (lam : ℝ) (X Y : Law) :=
  ruzsaDistance X Y+lam*(distUniform X A+distUniform Y A)

private lemma continuous_distance_on {T : Type*} [TopologicalSpace T] (P Q : T → Law)
    (A B : Finset ℤ) (hs : ∀ t, atoms (P t) ⊆ A) (ht : ∀ t, atoms (Q t) ⊆ B)
    (hp : ∀ a, Continuous fun t => wt (P t) a) (hq : ∀ a, Continuous fun t => wt (Q t) a) :
    Continuous fun t => ruzsaDistance (P t) (Q t) := by
  have href (t) : atoms (reflected (Q t)) ⊆ -B := by
    rw [atoms_reflected]
    intro a ha
    simpa using ht t (show -a ∈ atoms (Q t) by simpa using ha)
  exact (continuous_conv_entropy P (fun t => reflected (Q t)) A (-B) hs href hp
    (fun a => by simpa only [wt_reflected] using hq (-a))).sub
    (((continuous_entropy_on P A hs hp).add (continuous_entropy_on Q B ht hq)).div_const 2)

private lemma continuous_penalty (A : Finset ℤ) (hA : A.Nonempty) (lam : ℝ) :
    Continuous fun p : Weights A × Weights A => penalty A lam (simplexLaw p.1) (simplexLaw p.2) := by
  let T := Weights A × Weights A
  let X (p : T) := simplexLaw p.1
  let Y (p : T) := simplexLaw p.2
  let U (_ : T) := uniform A
  have hx (a) : Continuous fun p : T => wt (X p) a := (continuous_wt_simplex A a).comp continuous_fst
  have hy (a) : Continuous fun p : T => wt (Y p) a := (continuous_wt_simplex A a).comp continuous_snd
  have hu (p : T) : atoms (U p) ⊆ A := (uniform_atoms _ hA).le
  have hxy := continuous_distance_on X Y A A (fun p => simplex_atoms p.1) (fun p => simplex_atoms p.2) hx hy
  have hxu := continuous_distance_on X U A A (fun p => simplex_atoms p.1) hu hx (fun a => by dsimp only [U]; exact continuous_const)
  have hyu := continuous_distance_on Y U A A (fun p => simplex_atoms p.2) hu hy (fun a => by dsimp only [U]; exact continuous_const)
  have hc : Continuous fun p : T => penalty A lam (X p) (Y p) := by
    simpa only [penalty,U,Pi.add_def,Pi.mul_def,distance_uniform A hA] using hxy.add (continuous_const.mul (hxu.add hyu))
  exact hc

theorem exists_minimizer (A : Finset ℤ) (hA : A.Nonempty) (lam : ℝ) :
    ∃ X Y : Law, total X=1 ∧ total Y=1 ∧ atoms X ⊆ A ∧ atoms Y ⊆ A ∧
      ∀ P Q : Law, total P=1 → total Q=1 → atoms P ⊆ A → atoms Q ⊆ A →
        penalty A lam X Y ≤ penalty A lam P Q := by
  let T := Weights A × Weights A
  let X (p : T) := simplexLaw p.1
  let Y (p : T) := simplexLaw p.2
  have hc := continuous_penalty A hA lam
  obtain ⟨p₀,_⟩ := simplex_represents (uniform A) (total_uniform _ hA) (uniform_atoms _ hA).le
  have hs : (Set.univ : Set T).Nonempty := ⟨(p₀,p₀),Set.mem_univ _⟩
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn hs hc.continuousOn
  refine ⟨X p,Y p,simplex_total _,simplex_total _,simplex_atoms _,simplex_atoms _,?_⟩
  intro P Q hP hQ hPs hQs
  obtain ⟨i,rfl⟩ := simplex_represents P hP hPs
  obtain ⟨j,rfl⟩ := simplex_represents Q hQ hQs
  exact (isMinOn_iff.mp hp) (i,j) (Set.mem_univ _)


private lemma uniform_distance_bound (A : Finset ℤ) (hA : A.Nonempty) {K : ℝ} (hK : 0 < K)
    (hd : ((A+A).card:ℝ) ≤ K*A.card) : ruzsaDistance (uniform A) (uniform A) ≤ 2*Real.log K := by
  have ha : 0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hs : atoms (difference (uniform A) (uniform A)) = A-A := by
    rw [difference,sum_atoms_eq,atoms_reflected,uniform_atoms A hA,sub_eq_add_neg]
  have hc := entropy_cap _ (total_difference _ _ (total_uniform A hA) (total_uniform A hA)) _ hs.le
  have htriangle : ((A-A).card:ℝ)*A.card ≤ ((A+A).card:ℝ)*(A+A).card := by
    exact_mod_cast ruzsa_triangle_inequality_sub_add_add A A A
  have hcard : ((A-A).card:ℝ) ≤ K^2*A.card := by
    apply le_of_mul_le_mul_right _ ha
    calc
      _ ≤ _ := htriangle
      _ ≤ (K*A.card)*(K*A.card) := mul_self_le_mul_self (Nat.cast_nonneg _) hd
      _ = _ := by ring
  have hv : 0 < ((A-A).card:ℝ) := by exact_mod_cast (hA.sub hA).card_pos
  have hl := Real.log_le_log hv hcard
  rw [Real.log_mul (pow_ne_zero 2 hK.ne') ha.ne',Real.log_pow] at hl
  rw [ruzsaDistance,entropy_uniform A hA]
  norm_num at hl
  linarith only [hl,hc]

/-- Both conclusions of (79), including existence of the probability law,
for every nonempty small-doubling set and every admissible scale D. -/
theorem exists_growth_law (A : Finset ℤ) (hA : A.Nonempty) {K D : ℝ} (hK : 0 < K)
    (hd : ((A+A).card:ℝ) ≤ K*A.card) (hKD : Real.log K ≤ D)
    (hD : 0 < D) (hlog : 1 ≤ Real.log D) :
    ∃ X : Law, total X=1 ∧ atoms X ⊆ A ∧
      (∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ D^8 → entropyGain X n ≤ (400*D)*Real.log n) ∧
      distUniform X A ≤ 15*(400*D)*Real.log (400*D) := by
  let lam := 1/(2000*Real.log D)
  have hlam : 0 ≤ lam := by dsimp only [lam]; apply div_nonneg <;> linarith
  have hquarter : lam ≤ 1/4 := by
    dsimp only [lam]
    apply (div_le_iff₀ (show 0 < 2000*Real.log D by linarith)).mpr
    linarith
  obtain ⟨X,Y,hX,hY,hx,hy,hmin⟩ := exists_minimizer A hA lam
  let U := uniform A
  have hu : total U=1 := total_uniform A hA
  have hs : atoms U ⊆ A := (uniform_atoms A hA).le
  have comp := hmin U U hu hu hs hs
  have huu := uniform_distance_bound A hA hK hd
  have hnon := ruzsa_nonnegative U U hu hu
  have href : distUniform U A = ruzsaDistance U U := (distance_uniform A hA U).symm
  have hb : penalty A lam U U ≤ 3*D := by
    rw [penalty,href]
    change ruzsaDistance U U ≤ 2*Real.log K at huu
    nlinarith only [mul_le_mul_of_nonneg_right hquarter hnon,huu,hKD]
  have hx0 := ruzsa_nonnegative X U hX hu
  have hy0 := ruzsa_nonnegative Y U hY hu
  change 0 ≤ ruzsaDistance X (uniform A) at hx0
  change 0 ≤ ruzsaDistance Y (uniform A) at hy0
  rw [distance_uniform A hA] at hx0 hy0
  have hpen := comp.trans hb
  rw [penalty,mul_add] at hpen
  have hxy := ruzsa_nonnegative X Y hX hY
  have hlx := mul_nonneg hlam hx0
  have hly := mul_nonneg hlam hy0
  exact ⟨X,hX,hx,fun _ hn hN => growth_for_minimizer A X Y hX hY hx hy hlog hD
    (by linarith only [hpen,hlx,hly]) hmin hn hN,
    reference_of_penalty hD (by linarith only [hlog]) (by change lam * _ ≤ _; linarith only [hpen,hxy,hly])⟩


/-- Apply the growth law at the two scales required by the lattice cover. -/
theorem small_doubling_cover (A : Finset ℤ) (hA : A.Nonempty) {K D C ε : ℝ}
    {l m n : ℕ} (hl : 0 < l) (hm : 0 < m) (hK : 0 < K)
    (hdbl : ((A+A).card:ℝ) ≤ K*A.card) (hKD : Real.log K ≤ D)
    (hD : 0 < D) (hlog : 1 ≤ Real.log D)
    (hshort : (l:ℝ)+1 ≤ D^8) (hlong : (l:ℝ)*m ≤ D^8)
    (havg : (400*D)*Real.log (l+1) ≤ l/32)
    (hscale : Real.log ((l:ℝ)*m) ≤ 6*Real.log (400*D))
    (he : 0 ≤ ε) (hcut : 21*(400*D)*Real.log (400*D)+Real.log 2 ≤ 2*m*ε^2)
    (hd : 2 ≤ 400*D) (hC : 400*D ≤ C*Real.log (2*K))
    (hg : (400*D)^(1/4:ℝ) ≤ (2:ℝ)^n)
    (hwidth : ((2:ℝ)^n+(⌈400*(400*D)⌉₊:ℝ)*(2:ℝ)^n)*ε ≤ 1/8) :
    ∃ (r : ℕ) (body : ProgressionLine.Body r) (φ : RankPacking.Lattice r →+ ℤ) (T : Finset ℤ),
      (r:ℝ) ≤ 400*C*Real.log (2*K) ∧ T ⊆ A ∧ (T.card:ℝ) ≤ 4*K*Real.exp (60*(400*D)*Real.log (400*D)) ∧
      ((ProgressionLine.image body φ).card:ℝ) ≤ 4*A.card*Real.exp (21*(400*D)*Real.log (400*D)) ∧
      A ⊆ T + ProgressionLine.image body φ := by
  obtain ⟨X,hX,hs,hgrowth,hdist⟩ := exists_growth_law A hA hK hdbl hKD hD hlog
  have h1 := hgrowth (l+1) (by omega) (by simpa using hshort)
  have h2 := hgrowth (l*m) (Nat.mul_pos hl hm) (by simpa using hlong)
  apply cover_of_79 A hA X hX hs hl hm hdbl hdist _ _ havg hscale he hcut hd hC hg hwidth
  · simpa only [entropyGain,Nat.cast_add,Nat.cast_one] using h1
  · simpa only [entropyGain,Nat.cast_mul] using h2

end
end ShortIntervalExceptions.Spectrum
