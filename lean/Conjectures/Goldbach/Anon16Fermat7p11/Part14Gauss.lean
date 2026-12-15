import Conjectures.Goldbach.Anon16Fermat7p11.Part13HeightFrame

noncomputable section
namespace F711.HeightData.Gauss
open Polynomial Valuative Filter

section
variable {E : Type} [Field E] (V : ValuationSubring E)

def value (u : ℕ → E) : V.ValueGroup := by
  classical
  exact if h : ∃ i, ∀ j, V.valuation (u j) ≤ V.valuation (u i)
    then V.valuation (u h.choose) else 0

structure PeakCF (u : ℕ → E) (i : ℕ) (r : V.ValueGroup) : Prop where
  le : ∀ j, V.valuation (u j) ≤ r
  hit : V.valuation (u i) = r
  lt : r ≠ 0 → ∀ j, i < j → V.valuation (u j) < r

variable {V} {u v : ℕ → E} {i j : ℕ} {r s : V.ValueGroup}

theorem value_eq (h : ∀ j, V.valuation (u j) ≤ r) (he : V.valuation (u i) = r) :
    value V u = r := by
  have h' : ∃ i, ∀ j, V.valuation (u j) ≤ V.valuation (u i) :=
    ⟨i, by rw [he]; exact h⟩
  rw [value,dite_eq_left h']
  exact le_antisymm (h _) (he ▸ h'.choose_spec i)

theorem PeakCF.eq (h : PeakCF V u i r) : value V u = r := value_eq h.le h.hit

theorem cfpeak_of_bound (V : ValuationSubring E) {d : ℕ} (h : ∀ j, d < j → u j = 0) :
    ∃ i ≤ d, PeakCF V u i (value V u) := by
  let f (j : ℕ) := V.valuation (u j)
  let S := Finset.range (d + 1)
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image f ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hle : ∀ j, f j ≤ f i := by
    intro j
    by_cases hj : j ≤ d
    · exact hmax _ (Finset.mem_range.mpr (by omega))
    simp only [f,h j (lt_of_not_ge hj),
      map_zero,zero_le]
  let A := S.filter (fun j => f j = f i)
  have hA : A.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp (A.max'_mem hA)
  rw [value_eq (r := f i) (i := i) hle rfl]
  refine ⟨A.max' hA, Nat.le_of_lt_succ (Finset.mem_range.mp ha), hle,hb,?_⟩
  intro hn j hj
  refine lt_of_le_of_ne (hle j) ?_
  intro he
  have hj' : j ≤ d := by
    by_contra ht
    apply hn
    rw [← he,h j (lt_of_not_ge ht),map_zero]
  exact hj.not_ge (A.le_max' j (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),he⟩))

theorem PeakCF.mul (a : PeakCF V u i r) (b : PeakCF V v j s)
    {w : ℕ → E} (cf_mul : ∀ k, w k =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, u x.1 * v x.2) :
    PeakCF V w (i+j) (r*s) := by
  have le : ∀ k, V.valuation (w k) ≤ r*s := by
    intro k
    rw [cf_mul]
    apply V.valuation.map_sum_le
    intro x _
    rw [map_mul]
    exact mul_le_mul (a.le _) (b.le _) zero_le zero_le
  have lt : ∀ x : ℕ × ℕ, r*s ≠ 0 → (i < x.1 ∨ j < x.2) →
      V.valuation (u x.1 * v x.2) < r*s := by
    intro x h h'
    obtain ⟨hr,hs⟩ := mul_ne_zero_iff.mp h
    rw [map_mul]
    rcases h' with h'|h'
    · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (a.lt hr _ h') (b.le _) zero_le
        (lt_of_le_of_ne zero_le (Ne.symm hs))
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (a.le _) (b.lt hs _ h') zero_le
      (lt_of_le_of_ne zero_le (Ne.symm hr))
  refine ⟨le,?_,?_⟩
  · by_cases h : r*s = 0
    · exact le_antisymm (le _) (by rw [h]; exact zero_le)
    rw [cf_mul,V.valuation.map_sum_eq_of_lt (j := (i,j)) (by simp),map_mul,a.hit,b.hit]
    intro x hx
    simp at hx
    rw [show V.valuation (u (i,j).1 * v (i,j).2) = r*s by simp [a.hit,b.hit]]
    exact lt x h (by rcases x with ⟨l,m⟩; simp only [Prod.mk.injEq] at *; omega)
  intro h k hk
  rw [cf_mul]
  apply V.valuation.map_sum_lt h
  intro x hx
  simp at hx
  exact lt x h (by omega)

theorem PeakCF.sub (a : PeakCF V u i r) (b : PeakCF V v j s) (h : i ≠ j)
    {w : ℕ → E} (cf_sub : ∀ k, w k = u k - v k) :
    value V w = max r s := by
  have le : ∀ k, V.valuation (w k) ≤ max r s := by
    intro k
    rw [cf_sub]
    exact V.valuation.map_sub_le ((a.le k).trans (le_max_left _ _))
      ((b.le k).trans (le_max_right _ _))
  have L : V.valuation (v i) < r → value V w = max r s := by
    intro ht
    by_cases hs : s ≤ r
    · apply value_eq (i := i) le
      rw [cf_sub,V.valuation.map_sub_eq_of_lt_left (a.hit.symm ▸ ht),a.hit,max_eq_left hs]
    apply value_eq (i := j) le
    have hj := lt_of_le_of_lt (a.le j) (lt_of_not_ge hs)
    rw [cf_sub,V.valuation.map_sub_eq_of_lt_right (b.hit.symm ▸ hj),b.hit,max_eq_right (le_of_not_ge hs)]
  rcases lt_trichotomy r s with ht|ht|ht
  · apply value_eq (i := j) le
    have hj := lt_of_le_of_lt (a.le j) ht
    rw [cf_sub,V.valuation.map_sub_eq_of_lt_right (b.hit.symm ▸ hj),b.hit,max_eq_right ht.le]
  · subst s
    by_cases hr : r = 0
    · exact value_eq (i := i) le (le_antisymm (le _) (by rw [hr,max_self]; exact zero_le))
    rcases lt_or_gt_of_ne h with hi|hi
    · apply value_eq (i := j) le
      have hj := a.lt hr _ hi
      rw [cf_sub,V.valuation.map_sub_eq_of_lt_right (b.hit.symm ▸ hj),b.hit,max_self]
    exact L (b.lt hr _ hi)
  exact L (lt_of_le_of_lt (b.le _) ht)


end

/-- The coefficients of the polynomial over the ultrapower. -/
def cf (u : ℕ → K[X]) (i : ℕ) : Valuative.U K := ↑(fun n => (u n).coeff i)

def Bounded (u : ℕ → K[X]) : Prop := ∃ d, ∀ n, (u n).natDegree ≤ d

variable (V : ValuationSubring (Valuative.U K))

def size (u : ℕ → K[X]) : V.ValueGroup := value V (cf u)

abbrev Peak (u : ℕ → K[X]) (i : ℕ) (r : V.ValueGroup) := PeakCF V (cf u) i r

variable {V} {u v : ℕ → K[X]} {i j : ℕ} {r s : V.ValueGroup}

theorem cf_zero (h : ∀ n, (u n).natDegree < i) : cf u i = 0 := by
  change (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) (fun n => (u n).coeff i) = 0
  rw [show (fun n => (u n).coeff i) = 0 from funext fun n => coeff_eq_zero_of_natDegree_lt (h n)]
  exact map_zero _

theorem peak_of_bound (V : ValuationSubring (Valuative.U K)) {d : ℕ} (h : ∀ n, (u n).natDegree ≤ d) :
    ∃ i ≤ d, Peak V u i (size V u) := by
  exact cfpeak_of_bound V (fun j hj => cf_zero (fun n => lt_of_le_of_lt (h n) hj))

theorem peak (V : ValuationSubring (Valuative.U K)) (h : Bounded u) : ∃ i, Peak V u i (size V u) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨i,_,hi⟩ := peak_of_bound V hd
  exact ⟨i,hi⟩

theorem cf_mul (u v : ℕ → K[X]) (k : ℕ) :
    cf (fun n => u n * v n) k =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, cf u x.1 * cf v x.2 := by
  let e : (ℕ → K) →+* Valuative.U K := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)
  change e (fun n => (u n * v n).coeff k) = _
  rw [show (fun n => (u n * v n).coeff k) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (fun n => (u n).coeff x.1) *
        (fun n => (v n).coeff x.2) by ext n; simp only [coeff_mul, Finset.sum_apply, Pi.mul_apply],
      map_sum]
  simp only [map_mul]
  rfl

theorem Peak.mul (a : Peak V u i r) (b : Peak V v j s) :
    Peak V (fun n => u n * v n) (i+j) (r*s) := by
  exact PeakCF.mul a b (cf_mul u v)

theorem size_mul (V : ValuationSubring (Valuative.U K)) (hu : Bounded u) (hv : Bounded v) :
    size V (fun n => u n * v n) = size V u * size V v := by
  obtain ⟨_,a⟩ := peak V hu
  obtain ⟨_,b⟩ := peak V hv
  exact (Peak.mul a b).eq

theorem cf_sub (u v : ℕ → K[X]) (k : ℕ) :
    cf (fun n => u n - v n) k = cf u k - cf v k := by
  let e : (ℕ → K) →+* Valuative.U K := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)
  change e (fun n => (u n - v n).coeff k) = _
  simp only [coeff_sub]
  exact map_sub e (fun n => (u n).coeff k) (fun n => (v n).coeff k)

theorem Peak.sub (a : Peak V u i r) (b : Peak V v j s) (h : i ≠ j) :
    size V (fun n => u n - v n) = max r s := by
  exact PeakCF.sub a b h (cf_sub u v)

theorem peak_const {p : K[X]} (hd : p.natDegree = 11)
    (hV : ∀ a, ground K a ∈ V) : Peak V (fun _ => p) 11 1 := by
  refine ⟨fun j => (V.valuation_le_one_iff _).mpr (hV (p.coeff j)),?_,?_⟩
  · have hp : p ≠ 0 := by intro e; simp [e] at hd
    have hl : p.coeff 11 ≠ 0 := by rw [← hd]; exact leadingCoeff_ne_zero.mpr hp
    change V.valuation (ground K (p.coeff 11)) = 1
    refine le_antisymm ((V.valuation_le_one_iff _).mpr (hV _)) ?_
    rw [V.valuation.one_le_val_iff ((map_ne_zero_iff (ground K) (ground K).injective).mpr hl),
      ← map_inv₀]
    exact (V.valuation_le_one_iff _).mpr (hV _)
  intro _ j hj
  rw [cf_zero (fun _ => hd ▸ hj),map_zero]
  exact zero_lt_one

theorem peak_scalar (V : ValuationSubring (Valuative.U K)) (t : ℕ → K) :
    Peak V (fun n => C (t n)) 0 (V.valuation (↑t : Valuative.U K)) := by
  have e : cf (fun n => C (t n)) 0 = (↑t : Valuative.U K) := by simp [cf]
  have h : ∀ j : ℕ, 0 < j → cf (fun n => C (t n)) j = 0 :=
    fun j hj => cf_zero (fun n => by simp [hj])
  refine ⟨fun j => ?_,congrArg V.valuation e,fun hn j hj => ?_⟩
  · rcases j with _|j
    · rw [e]
    rw [h _ (by omega),map_zero]
    exact zero_le
  rw [h j hj,map_zero]
  exact lt_of_le_of_ne zero_le (Ne.symm hn)

theorem norm_size {p : K[X]} (hd : p.natDegree = 11)
    (V : ValuationSubring (Valuative.U K)) (hV : ∀ a, ground K a ∈ V)
    (z : ℕ → Coord p) (hr : Bounded (fun n => (z n).re))
    (hi : Bounded (fun n => (z n).im)) :
    size V (fun n => (z n).norm) =
      max (size V (fun n => (z n).re)) (size V (fun n => (z n).im)) ^ 2 := by
  obtain ⟨i,a⟩ := peak V hr
  obtain ⟨j,b⟩ := peak V hi
  have H := Peak.sub (Peak.mul a a) (Peak.mul (peak_const hd hV) (Peak.mul b b)) (by omega)
  simp only [Descent.norm_formula,max_pow_of_nonneg zero_le zero_le,pow_two,one_mul] at H ⊢
  exact H

theorem leading_mul {f g : K[X]} (h : Associated f g) (hm : g.Monic) :
    C f.leadingCoeff * g = f := by
  obtain ⟨a,ha⟩ := h.symm
  subst f
  rw [leadingCoeff_mul,hm.leadingCoeff,one_mul,mul_comm]
  have e := natDegree_eq_zero_of_isUnit a.isUnit
  rw [leadingCoeff,e,← eq_C_of_natDegree_eq_zero e]

theorem section_size {p : K[X]} (hd : p.natDegree = 11)
    (V : ValuationSubring (Valuative.U K)) (hV : ∀ a, ground K a ∈ V)
    (a b c : ℕ → Pair p) (z : ℕ → Coord p) (hz : ∀ n, Pair.Section (a n) (b n) (c n) (z n)) :
    max (size V (fun n => (z n).re)) (size V (fun n => (z n).im)) ^ 2 =
      V.valuation (↑(fun n => (z n).norm.leadingCoeff) : Valuative.U K) *
        size V (fun n => (a n).u) * size V (fun n => (b n).u) * size V (fun n => (c n).u) := by
  rw [← norm_size hd V hV z ⟨7,fun n => (hz n).2.1⟩ ⟨2,fun n => (hz n).2.2.1⟩]
  obtain ⟨_,A⟩ := peak V (u := fun n => (a n).u) ⟨5,fun n => (a n).small⟩
  obtain ⟨_,B⟩ := peak V (u := fun n => (b n).u) ⟨5,fun n => (b n).small⟩
  obtain ⟨_,D⟩ := peak V (u := fun n => (c n).u) ⟨5,fun n => (c n).small⟩
  have E := peak_scalar V (fun n => (z n).norm.leadingCoeff)
  have h : (fun n => C (z n).norm.leadingCoeff * ((a n).u * (b n).u * (c n).u)) =
      (fun n => (z n).norm) :=
    funext fun n => leading_mul (hz n).1 (((a n).monic.mul (b n).monic).mul (c n).monic)
  have e : size V (fun n => C (z n).norm.leadingCoeff * ((a n).u * (b n).u * (c n).u)) = _ :=
    (Peak.mul E (Peak.mul (Peak.mul A B) D)).eq
  rw [← h, e, ← mul_assoc, ← mul_assoc]


section
variable {E : Type} [Field E] (W : ValuationSubring E)

def polySize (f : E[X]) : W.ValueGroup := value W f.coeff

theorem poly_peak (f : E[X]) :
    ∃ i ≤ f.natDegree, PeakCF W f.coeff i (polySize W f) :=
  cfpeak_of_bound W (fun _ hk => coeff_eq_zero_of_natDegree_lt hk)

theorem polySize_mul (f g : E[X]) : polySize W (f*g) = polySize W f * polySize W g := by
  obtain ⟨_,_,a⟩ := poly_peak W f
  obtain ⟨_,_,b⟩ := poly_peak W g
  exact (a.mul b (coeff_mul f g)).eq

theorem polySize_fin {f : E[X]} {d : ℕ} (hd : f.natDegree ≤ d) :
    polySize W f = Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (d+1) => W.valuation (f.coeff i)) := by
  obtain ⟨i,hi,a⟩ := poly_peak W f
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ => a.le j)
  exact Finset.le_sup'_of_le _ (Finset.mem_univ (⟨i,by omega⟩ : Fin (d+1))) a.hit.ge

theorem polySize_X_sub_C (x : E) : polySize W (X - C x) = max 1 (W.valuation x) := by
  obtain ⟨i,hi,a⟩ := poly_peak W (X - C x)
  rw [natDegree_X_sub_C] at hi
  apply le_antisymm
  · rw [← a.hit]
    interval_cases i <;> simp
  exact max_le (by simpa using a.le 1) (by simpa using a.le 0)

theorem polySize_prod (l : Multiset E) :
    polySize W (l.map (X - C ·)).prod = (l.map (fun x => max 1 (W.valuation x))).prod := by
  induction l using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rw [polySize_fin W (d := 0) (by simp)]
    simp
  | cons x l ih => simp only [Multiset.map_cons, Multiset.prod_cons, polySize_mul,
      polySize_X_sub_C, ih]

theorem polySize_roots (f : E[X]) (hm : f.Monic) (hs : f.Splits) :
    polySize W f = (f.roots.map (fun x => max 1 (W.valuation x))).prod := by
  conv_lhs => rw [hs.eq_prod_roots_of_monic hm]
  exact polySize_prod W _

theorem coeffs_roots (f : E[X]) (hm : f.Monic) (hs : f.Splits) (hd : f.natDegree ≤ 5) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 6 => W.valuation (f.coeff i)) =
      (f.roots.map (fun x => max 1 (W.valuation x))).prod :=
  (polySize_fin W hd).symm.trans (polySize_roots W f hm hs)

theorem monic_bound (f : E[X]) (hm : f.Monic) : 1 ≤ polySize W f := by
  obtain ⟨_,_,a⟩ := poly_peak W f
  simpa [hm.coeff_natDegree] using a.le f.natDegree

theorem coeffs7_roots (f : E[X]) (hm : f.Monic) (hs : f.Splits) (hd : f.natDegree ≤ 5) :
    let x : Fin 7 → E := Fin.cons 1 (fun i : Fin 6 => f.coeff i)
    let R := (f.roots.map (fun x => max 1 (W.valuation x))).prod
    (∀ i, W.valuation (x i) ≤ R) ∧ ∃ i, W.valuation (x i) = R := by
  dsimp only
  rw [← polySize_roots W f hm hs]
  obtain ⟨i,hi,a⟩ := poly_peak W f
  constructor
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa using monic_bound W f hm
    simpa using a.le k.val
  refine ⟨(⟨i,by omega⟩ : Fin 6).succ,?_⟩
  simp only [Fin.cons_succ]
  exact a.hit

/-- No leading cancellation between the two terms of an odd-degree norm. -/
theorem polySize_norm (p f g : E[X]) (hd : p.natDegree = 11)
    (hp : ∀ i, W.valuation (p.coeff i) ≤ 1) (hl : W.valuation p.leadingCoeff = 1) :
    polySize W (f^2 - p * g^2) = max (polySize W f) (polySize W g) ^ 2 := by
  obtain ⟨i,_,a⟩ := poly_peak W f
  obtain ⟨j,_,b⟩ := poly_peak W g
  have c : PeakCF W p.coeff 11 1 := by
    refine ⟨hp,by rw [← hd]; exact hl,?_⟩
    intro _ j hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j),map_zero]
    exact zero_lt_one
  have h₁ := a.mul a (coeff_mul f f)
  have h₂ := c.mul (b.mul b (coeff_mul g g)) (coeff_mul p (g*g))
  rw [max_pow_of_nonneg zero_le zero_le,pow_two,pow_two,pow_two,pow_two]
  have h := h₁.sub h₂ (by omega) (w := (f*f - p*(g*g)).coeff) (by intro k; rw [coeff_sub])
  rw [one_mul] at h
  exact h

end

end F711.HeightData.Gauss
end
