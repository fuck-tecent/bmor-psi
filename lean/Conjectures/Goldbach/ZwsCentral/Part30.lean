import Conjectures.Goldbach.ZwsCentral.Part03
import Conjectures.Goldbach.ZwsCentral.Part05
import Conjectures.Goldbach.ZwsCentral.Part12
import Conjectures.Goldbach.ZwsCentral.Part15
import Conjectures.Goldbach.ZwsCentral.Part17
import Mathlib.NumberTheory.LSeries.WeakPNT

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- PrimeSampling.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Filter Real Wave
open scoped Topology Classical

def height (N d : ℕ) := (N:ℝ)/d
def width (N d : ℕ) := log (height N d) / log N

def primesTo (N d : ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter (fun p => p.Prime ∧ p.Coprime (N*d))
def bias (p : ℕ) := log p / p
def accum (N d : ℕ) (X : ℝ) := ∑ p ∈ primesTo N d X, bias p

def lastPrimes (N d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p =>
    p.Prime ∧ p.Coprime (N*d) ∧ N ≤ 4*(d*p) ∧ 4*(d*p) ≤ 3*N)
def lastWeight (N d : ℕ) := 2*(d:ℝ)*log N/N * (lastPrimes N d).card


structure Scale (d : ℕ → ℕ) (z : ℝ) : Prop where
  pos : 0 < z
  valid : ∀ᶠ N : ℕ in atTop, 1 ≤ d N ∧ d N ≤ N
  limit : Tendsto (fun N => width N (d N)) atTop (𝓝 z)

structure PrimeLimits : Prop where
  cdf : ∀ {d : ℕ → ℕ} {z : ℝ}, Scale d z → ∀ t : ℝ, 0 < t →
    Tendsto (fun N => accum N (d N) ((height N (d N))^t) / log N) atTop (𝓝 (z*t))
  last : ∀ {d : ℕ → ℕ} {z : ℝ}, Scale d z →
    Tendsto (fun N => lastWeight N (d N)) atTop (𝓝 z⁻¹)

end SpectralChen.Sampling
end
end

-- SamplingPool.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Real Filter Wave
open scoped Classical Topology

def pool (n N d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m =>
    m.primeFactorsList.Nodup ∧ m.primeFactorsList.length = n+1 ∧
    m.Coprime (N*d) ∧ N ≤ 4*(d*m) ∧ 4*(d*m) ≤ 3*N)

def options (N d : ℕ) := primesTo N d (height N d)

def normFactor (N d : ℕ) := 2 * (d:ℝ) * log N / N

end SpectralChen.Sampling
end
end

-- SamplingFactor.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Real Finset
open scoped Classical

theorem pool_zero (N d : ℕ) : pool 0 N d = lastPrimes N d := by
  ext m
  simp only [pool,lastPrimes,mem_filter,zero_add,← prime_iff_length]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by simp [Nat.primeFactorsList_prime h.2.1],h.2⟩⟩

private lemma perm_mul {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    (p*m).primeFactorsList.Perm (p :: m.primeFactorsList) := by
  simpa only [Nat.primeFactorsList_prime hp,List.singleton_append] using
    Nat.perm_primeFactorsList_mul hp.ne_zero hm.ne'

theorem pool_perm {n N d p m : ℕ} (hp : p ∈ options N d) (hm : m ∈ pool n N (d*p)) :
    (p*m).primeFactorsList.Perm (p :: m.primeFactorsList) ∧ p*m ∈ pool (n+1) N d := by
  obtain ⟨hpI,hpr,hpc⟩ := mem_filter.mp hp
  have hd : 0 < d := by
    by_contra! h
    have hd : d = 0 := by omega
    simp [height,hd] at hpI
  obtain ⟨hmI,hnd,hl,hc,hlow,hhigh⟩ := mem_filter.mp hm
  have hm0 : 0 < m := (mem_Icc.mp hmI).1
  have he := perm_mul hpr hm0
  rw [← mul_assoc,Nat.coprime_mul_iff_right] at hc
  rw [mul_assoc] at hlow hhigh
  have hpm : 0 < p*m := Nat.mul_pos hpr.pos hm0
  have hu : p*m ≤ d*(p*m) := Nat.le_mul_of_pos_left _ hd
  refine ⟨he,mem_filter.mpr ⟨mem_Icc.mpr ⟨hpm,by omega⟩,he.nodup_iff.mpr ?_,
    he.length_eq.trans (by simp [hl]),Nat.coprime_mul_iff_left.mpr ⟨hpc,hc.1⟩,hlow,hhigh⟩⟩
  refine List.nodup_cons.mpr ⟨fun h => ?_,hnd⟩
  exact hpr.coprime_iff_not_dvd.mp hc.2.symm ((Nat.mem_primeFactorsList hm0.ne').mp h).2

private lemma pool_div {n N d p m : ℕ} (hd : 0 < d) (hm : m ∈ pool (n+1) N d)
    (hp : p ∈ m.primeFactors) : p ∈ options N d ∧ m/p ∈ pool n N (d*p) := by
  obtain ⟨hmI,hnd,hl,hc,hlow,hhigh⟩ := mem_filter.mp hm
  obtain ⟨hpr,hdv,hm0⟩ := Nat.mem_primeFactors.mp hp
  have hp0 := hpr.pos
  have hm1 := Nat.pos_of_ne_zero hm0
  have hpm := Nat.le_of_dvd hm1 hdv
  have hu := Nat.div_pos hpm hp0
  have he : m.primeFactorsList.Perm (p :: (m/p).primeFactorsList) := by
    simpa only [Nat.mul_div_cancel' hdv] using perm_mul hpr hu
  obtain ⟨hnp,hn⟩ := List.nodup_cons.mp (he.nodup_iff.mp hnd)
  have hlen := he.length_eq
  rw [List.length_cons] at hlen
  have hpc : (m/p).Coprime p := (hpr.coprime_iff_not_dvd.mpr fun hh =>
    hnp ((Nat.mem_primeFactorsList hu.ne').mpr ⟨hpr,hh⟩)).symm
  have hmc : (m/p).Coprime (N*d) := hc.of_dvd_left (Nat.div_dvd_of_dvd hdv)
  have hpd : p*d ≤ N := by
    have := Nat.mul_le_mul_left d hpm
    rw [mul_comm p]
    omega
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp0,Nat.le_floor ?_⟩,hpr,hc.of_dvd_left hdv⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hu,(Nat.div_le_self _ _).trans (mem_Icc.mp hmI).2⟩,
      hn,by omega,?_,?_⟩⟩
  · exact (le_div_iff₀ (by positivity : (0:ℝ) < d)).mpr (by exact_mod_cast hpd)
  · rw [← mul_assoc,Nat.coprime_mul_iff_right]
    exact ⟨hmc,hpc⟩
  · rw [mul_assoc d p,Nat.mul_div_cancel' hdv]
    exact ⟨hlow,hhigh⟩

theorem pool_reindex (n : ℕ) {N d : ℕ} (hd : 0 < d) (W : ℕ → ℕ → ℝ) :
    (∑ p ∈ options N d, ∑ u ∈ pool n N (d*p), W p (p*u)) =
      ∑ m ∈ pool (n+1) N d, ∑ p ∈ m.primeFactors, W p m := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1*x.2,x.1⟩) (fun y _ => ⟨y.2,y.1/y.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨p,u⟩ h
    obtain ⟨hp,hu⟩ := mem_sigma.mp h
    have hpr : p.Prime := (mem_filter.mp hp).2.1
    have hu0 : 0 < u := (mem_Icc.mp (mem_filter.mp hu).1).1
    exact mem_sigma.mpr ⟨(pool_perm hp hu).2,Nat.mem_primeFactors.mpr
      ⟨hpr,dvd_mul_right _ _,(Nat.mul_pos hpr.pos hu0).ne'⟩⟩
  · intro y hy
    obtain ⟨hm,hp⟩ := mem_sigma.mp hy
    exact mem_sigma.mpr (pool_div hd hm hp)
  · rintro ⟨p,u⟩ h
    have hpr : p.Prime := (mem_filter.mp (mem_sigma.mp h).1).2.1
    change (⟨p,p*u/p⟩ : Σ _ : ℕ, ℕ) = ⟨p,u⟩
    rw [Nat.mul_div_cancel_left _ hpr.pos]
  · rintro ⟨m,p⟩ h
    have hdv : p ∣ m := (Nat.mem_primeFactors.mp (mem_sigma.mp h).2).2.1
    change (⟨p*(m/p),p⟩ : Σ _ : ℕ, ℕ) = ⟨m,p⟩
    rw [Nat.mul_div_cancel' hdv]

theorem pool_rec (n : ℕ) {N d : ℕ} (hN : 1 < N) (hd : 0 < d) (F : ℕ → ℝ) :
    (∑ p ∈ options N d, bias p * (normFactor N (d*p) *
      ∑ u ∈ pool n N (d*p), F (p*u) / log (↑(p*u:ℕ)))) =
      normFactor N d * ∑ m ∈ pool (n+1) N d, F m := by
  let W (p m : ℕ) := log p * (normFactor N d * F m / log m)
  refine Eq.trans (b := ∑ p ∈ options N d, ∑ u ∈ pool n N (d*p), W p (p*u)) ?_ ?_
  · apply sum_congr rfl
    intro p hp
    have hpr : p.Prime := (mem_filter.mp hp).2.1
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    have hn0 : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro u _
    unfold W bias normFactor
    rw [Nat.cast_mul d]
    field_simp [hp0,hn0]
  rw [pool_reindex n hd W,mul_sum]
  apply sum_congr rfl
  intro m hm
  obtain ⟨hmI,hnd,hl,_⟩ := mem_filter.mp hm
  have h₁ : 1 < m := by
    have := (mem_Icc.mp hmI).1
    by_contra! h
    have he : m = 1 := by omega
    simp [he] at hl
  have hs := (Nat.squarefree_iff_nodup_primeFactorsList (by omega : m ≠ 0)).mpr hnd
  have hlog : log m ≠ 0 := (log_pos (by exact_mod_cast h₁)).ne'
  unfold W
  rw [← sum_mul,← log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),
    ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs,mul_div_cancel₀ _ hlog]

end SpectralChen.Sampling
end
end

-- SamplingQuantile.lean
section
noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Shape
open scoped Classical

structure Positive (s : Finset ℕ) (w : ℕ → ℝ) : Prop where
  index : ∀ p ∈ s, 0 < p
  weight : ∀ p ∈ s, 0 < w p

def distFn (s : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  (∑ p ∈ s with p ≤ n, w p) / (∑ p ∈ s, w p)

def cell (s : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  Set.Ioc (distFn s w (n-1)) (distFn s w n)

def pick (s : Finset ℕ) (w : ℕ → ℝ) (u : ℝ) : ℕ :=
  if h : ∃ p ∈ s, u ∈ cell s w p then h.choose else 0

variable {s : Finset ℕ} {w : ℕ → ℝ} {p n : ℕ} {u : ℝ}

theorem Positive.total (h : Positive s w) (hs : s.Nonempty) : 0 < ∑ q ∈ s, w q :=
  Finset.sum_pos h.weight hs

theorem Positive.dist_mono (h : Positive s w) : Monotone (distFn s w) := by
  intro i j hij
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
    (Finset.sum_nonneg fun p hp => (h.weight p hp).le)
  · exact fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2.trans hij⟩
  · exact fun p hp _ => (h.weight p (Finset.mem_filter.mp hp).1).le

theorem Positive.dist_zero (h : Positive s w) : distFn s w 0 = 0 := by
  have h₁ : s.filter (· ≤ 0) = ∅ := Finset.filter_eq_empty_iff.mpr
    (fun p hp => not_le.mpr (h.index p hp))
  rw [distFn,h₁,Finset.sum_empty,zero_div]

theorem Positive.dist_one (h : Positive s w) (hs : s.Nonempty)
    (hn : ∀ p ∈ s, p ≤ n) : distFn s w n = 1 := by
  rw [distFn,Finset.filter_true_of_mem hn,div_self (h.total hs).ne']

theorem Positive.cell_sub (h : Positive s w) (hp : p ∈ s) :
    cell s w p ⊆ Set.Ioc 0 1 := by
  have hx : p ≤ s.sup id := Finset.le_sup (f:=id) hp
  have hr := h.dist_one ⟨p,hp⟩ (n := s.sup id)
    (fun q hq => Finset.le_sup (f:=id) hq)
  exact Set.Ioc_subset_Ioc (h.dist_zero ▸ h.dist_mono (Nat.zero_le (p-1)))
    ((h.dist_mono hx).trans_eq hr)

theorem Positive.difference (h : Positive s w) (hp : p ∈ s) :
    distFn s w p - distFn s w (p-1) = w p / (∑ q ∈ s, w q) := by
  have hp' := h.index p hp
  have hc : s.filter (· ≤ p) = insert p (s.filter (· ≤ p-1)) := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_insert]
    by_cases hh : q = p
    · simp [hh,hp]
    · simp only [hh,false_or]
      exact and_congr_right' (by omega)
  have hn : p ∉ s.filter (· ≤ p-1) := fun hh => by
    have := (Finset.mem_filter.mp hh).2
    omega
  rw [distFn,distFn,← sub_div,hc,Finset.sum_insert hn,add_sub_cancel_right]

theorem Positive.unique (h : Positive s w) {p q : ℕ}
    (hp : u ∈ cell s w p) (hq : u ∈ cell s w q) : p = q := by
  rcases lt_trichotomy p q with hl|hl|hl
  · exact False.elim (not_lt.mpr (hp.2.trans (h.dist_mono (by omega : p ≤ q-1))) hq.1)
  · exact hl
  · exact False.elim (not_lt.mpr (hq.2.trans (h.dist_mono (by omega : q ≤ p-1))) hp.1)

theorem Positive.exists_cell (h : Positive s w) (hs : s.Nonempty) (hu : u ∈ Set.Ioc 0 1) :
    ∃ p ∈ s, u ∈ cell s w p := by
  have ht : ∃ p : ℕ, u ≤ distFn s w p := by
    exact ⟨s.sup id,hu.2.trans_eq (h.dist_one hs fun q hq => Finset.le_sup (f:=id) hq).symm⟩
  let i := Nat.find ht
  have hi : u ≤ distFn s w i := Nat.find_spec ht
  have hi' : 0 < i := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,h.dist_zero] at hi
    exact hu.1.not_ge hi
  have hh : distFn s w (i-1) < u := lt_of_not_ge (Nat.find_min ht (by change i-1 < i; omega))
  refine ⟨i,?_,hh,hi⟩
  by_contra hm
  have he : s.filter (· ≤ i-1) = s.filter (· ≤ i) := by
    ext q
    simp only [Finset.mem_filter]
    by_cases hq : q ∈ s
    · have hn : i ≠ q := fun he => hm (he ▸ hq)
      simp only [hq,true_and]
      omega
    · simp [hq]
  have he' : distFn s w (i-1) = distFn s w i := by rw [distFn,distFn,he]
  exact not_lt_of_ge (hi.trans_eq he'.symm) hh

theorem Positive.chosen (h : Positive s w) (hs : s.Nonempty) (hu : u ∈ Set.Ioc 0 1) :
    pick s w u ∈ s ∧ u ∈ cell s w (pick s w u) := by
  have ht := h.exists_cell hs hu
  rw [pick,dite_eq_left ht]
  exact ht.choose_spec

theorem pick_cases (s : Finset ℕ) (w : ℕ → ℝ) (u : ℝ) :
    pick s w u = 0 ∨ (pick s w u ∈ s ∧ u ∈ cell s w (pick s w u)) := by
  unfold pick
  split
  · next h => exact Or.inr h.choose_spec
  · exact Or.inl rfl

theorem Positive.picked (h : Positive s w) (hp : p ∈ s) :
    pick s w u = p ↔ u ∈ cell s w p := by
  constructor
  · intro he
    rcases pick_cases s w u with h₀|⟨_,hh⟩
    · exact False.elim ((h.index p hp).ne' (he.symm.trans h₀))
    · exact he ▸ hh
  · intro hu
    exact h.unique (h.chosen ⟨p,hp⟩ (h.cell_sub hp hu)).2 hu

theorem Positive.picked_le (h : Positive s w) (hs : s.Nonempty) (hu : u ∈ Set.Ioc 0 1) :
    pick s w u ≤ n ↔ u ≤ distFn s w n := by
  obtain ⟨h₁,h₂⟩ := (h.chosen hs hu).2
  exact ⟨fun hn => h₂.trans (h.dist_mono hn), fun hn => by
    by_contra! hh
    exact h₁.not_ge (hn.trans (h.dist_mono (by omega)))⟩

theorem Positive.measurable_pick (h : Positive s w) : Measurable (pick s w) := by
  apply measurable_to_countable'
  intro p
  by_cases hp : p ∈ s
  · have he : pick s w ⁻¹' {p} = cell s w p := Set.ext fun _ => h.picked hp
    rw [he]
    exact measurableSet_Ioc
  by_cases hz : p = 0
  · subst p
    have he : pick s w ⁻¹' {0} = (⋃ i ∈ s, cell s w i)ᶜ := by
      ext u
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_compl_iff,
        Set.mem_iUnion]
      constructor
      · rintro hv ⟨i,hi,hu⟩
        exact (h.index i hi).ne' (((h.picked hi).mpr hu).symm.trans hv)
      intro hn
      exact (pick_cases s w u).resolve_right fun hs => hn ⟨_,hs.1,hs.2⟩
    rw [he]
    exact (MeasurableSet.biUnion s.countable_toSet (fun _ _ => measurableSet_Ioc)).compl
  have he : pick s w ⁻¹' {p} = ∅ := Set.eq_empty_of_forall_notMem fun u hu => by
    change pick s w u = p at hu
    rcases pick_cases s w u with h₀|h₀
    · exact hz (hu.symm.trans h₀)
    exact hp (hu ▸ h₀.1)
  rw [he]
  exact MeasurableSet.empty

theorem Positive.integral_pick (h : Positive s w) (f : ℕ → ℝ) (h₀ : f 0 = 0) :
    (∫ u, f (pick s w u) ∂seg 1) = ∑ p ∈ s, w p / (∑ q ∈ s, w q) * f p := by
  have he : (fun u => f (pick s w u)) =
      fun u => ∑ p ∈ s, (cell s w p).indicator (fun _ => f p) u := by
    funext u
    simp only [Set.indicator_apply]
    by_cases hu : pick s w u ∈ s
    · rw [Finset.sum_eq_single_of_mem _ hu]
      · exact (ite_eq_left ((h.picked hu).mp rfl)).symm
      · exact fun p hp hne => ite_eq_right (mt (h.picked hp).mpr hne.symm)
    · have hz := (pick_cases s w u).resolve_right (fun z => hu z.1)
      rw [hz,h₀]
      exact (Finset.sum_eq_zero fun p hp =>
        ite_eq_right (mt (h.picked hp).mpr (fun he => hu (he.symm ▸ hp)))).symm
  rw [he,integral_finsetSum]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [seg,setIntegral_indicator (show MeasurableSet (cell s w p) from measurableSet_Ioc),
      Set.inter_eq_self_of_subset_right (h.cell_sub hp),cell,setIntegral_const,
      Real.volume_real_Ioc,h.difference hp,max_eq_left
        (div_nonneg (h.weight p hp).le (h.total ⟨p,hp⟩).le), smul_eq_mul]
  · exact fun p _ => (integrable_const _).indicator measurableSet_Ioc

end SpectralChen.Sampling
end
end

-- SamplingMixture.lean
section
noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Shape Real
open scoped Classical

def rest (r : Stream) : Stream := fun i => r (i+1)

lemma measurable_rest : Measurable rest :=
  Measurable.of_eval (fun i => measurable_pi_apply (i+1))

lemma Positive.mixture {s : Finset ℕ} {w : ℕ → ℝ} (h : Positive s w)
    (n : ℕ) (F : ℕ → Stream → ℝ)
    (h₀ : ∀ r, F 0 r = 0) (hm : ∀ p, Measurable (F p))
    (hi : ∀ p ∈ s, Integrable (F p) (cube n)) :
    Measurable (fun r : Stream => F (pick s w (r 0)) (rest r)) ∧
    Integrable (fun r : Stream => F (pick s w (r 0)) (rest r)) (cube (n+1)) ∧
    (∫ r, F (pick s w (r 0)) (rest r) ∂cube (n+1)) =
      ∑ p ∈ s, w p / (∑ q ∈ s, w q) * ∫ r, F p r ∂cube n := by
  have hmf : Measurable (fun x : ℕ × Stream => F x.1 x.2) :=
    measurable_from_prod_countable_right hm
  have hme : Measurable (fun r : Stream => F (pick s w (r 0)) (rest r)) :=
    hmf.comp ((h.measurable_pick.comp (measurable_pi_apply 0)).prodMk measurable_rest)
  refine ⟨hme,?_⟩
  let Q (x : ℝ × Stream) := F (pick s w x.1) x.2
  have hQ : Integrable Q ((seg 1).prod (cube n)) := by
    let W p := (cell s w p).indicator (fun _ => (1:ℝ))
    have hv : Q = fun x : ℝ × Stream => ∑ p ∈ s, W p x.1 * F p x.2 := by
      funext x
      simp only [W,Set.indicator_apply,ite_mul,one_mul,zero_mul,Q]
      by_cases hx : pick s w x.1 ∈ s
      · rw [Finset.sum_eq_single_of_mem _ hx]
        · exact (ite_eq_left ((h.picked hx).mp rfl)).symm
        exact fun p hp hne => ite_eq_right (mt (h.picked hp).mpr hne.symm)
      · have hz := (pick_cases s w x.1).resolve_right (fun z => hx z.1)
        rw [hz,h₀]
        exact (Finset.sum_eq_zero fun p hp =>
          ite_eq_right (mt (h.picked hp).mpr (fun he => hx (he.symm ▸ hp)))).symm
    rw [hv]
    refine integrable_finsetSum _ fun p hp => ?_
    have hb : Integrable (W p) (seg 1) := (integrable_const _).indicator measurableSet_Ioc
    exact hb.mul_prod (hi p hp)
  rw [cube,integrable_map_measure hme.aestronglyMeasurable measurable_push.aemeasurable,
    integral_map measurable_push.aemeasurable hme.aestronglyMeasurable]
  refine ⟨hQ,?_⟩
  change (∫ x, Q x ∂(seg 1).prod (cube n)) = _
  rw [integral_prod Q hQ]
  exact h.integral_pick (fun p => ∫ r, F p r ∂cube n) (by simp [h₀])

lemma option_mem {N d p : ℕ} :
    p ∈ options N d ↔ p.Prime ∧ p.Coprime (N*d) ∧ (p:ℝ) ≤ height N d := by
  simp only [options,primesTo,Finset.mem_filter,Finset.mem_Icc,
    Nat.le_floor_iff (show 0 ≤ height N d by unfold height; positivity)]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩, fun h => ⟨⟨h.1.pos,h.2.2⟩,h.1,h.2.1⟩⟩

lemma positive_bias (N d : ℕ) : Positive (options N d) bias := by
  refine ⟨fun _ hp => (option_mem.mp hp).1.pos,fun p hp => ?_⟩
  have h := (option_mem.mp hp).1
  exact div_pos (log_pos (by exact_mod_cast h.one_lt)) (by exact_mod_cast h.pos)

lemma positive_last (N d : ℕ) : Positive (lastPrimes N d) (fun _ => 1) :=
  ⟨fun _ hp => (Finset.mem_filter.mp hp).2.1.pos,fun _ _ => one_pos⟩

lemma option_size {N d p : ℕ} (hd : 0 < d) (hp : p ∈ options N d) : d*p ≤ N := by
  have hv : (0:ℝ) < d := by exact_mod_cast hd
  have h := (le_div_iff₀ hv).mp (option_mem.mp hp).2.2
  rw [mul_comm]
  exact_mod_cast h

end SpectralChen.Sampling
end
end

-- SamplingDraw.lean
section
noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Shape Real
open scoped Classical

def nextPrime (N d : ℕ) (u : ℝ) := pick (options N d) bias u
def finalPrime (N d : ℕ) (u : ℝ) := pick (lastPrimes N d) (fun _ => 1) u
def budget (N d : ℕ) := accum N d (height N d)

def draws : ℕ → ℕ → ℕ → Stream → List ℕ
  | 0,N,d,r => [finalPrime N d (r 0)]
  | n+1,N,d,r =>
      let p := nextPrime N d (r 0)
      p :: draws n N (d*p) (rest r)

def score : ℕ → ℕ → ℕ → Stream → ℝ
  | 0,N,d,r => if finalPrime N d (r 0) = 0 then 0 else lastWeight N d
  | n+1,N,d,r =>
      let p := nextPrime N d (r 0)
      budget N d * score n N (d*p) (rest r) / log (draws (n+1) N d r).prod

def readout (n N d : ℕ) (F : ℕ → ℝ) (r : Stream) :=
  score n N d r * F (draws n N d r).prod

def shiftTest (p : ℕ) (F : ℕ → ℝ) (m : ℕ) := F (p*m) / log (↑(p*m : ℕ))

theorem readout_zero (N d : ℕ) (F : ℕ → ℝ) (r : Stream) :
    readout 0 N d F r =
      if finalPrime N d (r 0) = 0 then 0 else lastWeight N d * F (finalPrime N d (r 0)) := by
  simp only [readout,score,draws,List.prod_singleton,ite_mul,zero_mul]

theorem readout_step (n N d : ℕ) (F : ℕ → ℝ) (r : Stream) :
    readout (n+1) N d F r =
      budget N d * readout n N (d*nextPrime N d (r 0))
        (shiftTest (nextPrime N d (r 0)) F) (rest r) := by
  simp only [readout,score,draws,List.prod_cons,shiftTest]
  ring

theorem readout_integrable (n N d : ℕ) (F : ℕ → ℝ) :
    Measurable (readout n N d F) ∧ Integrable (readout n N d F) (cube (n+1)) := by
  induction n generalizing d F with
  | zero =>
    let f (p : ℕ) (_ : Stream) := if p = 0 then 0 else lastWeight N d * F p
    have h := (positive_last N d).mixture 0 f (by simp [f])
      (fun _ => measurable_const) (fun _ _ => integrable_const _)
    have he : readout 0 N d F = fun r => f (finalPrime N d (r 0)) (rest r) :=
      funext (readout_zero N d F)
    rw [he]
    exact ⟨h.1,h.2.1⟩
  | succ n ih =>
    let f (p : ℕ) (r : Stream) := budget N d * readout n N (d*p) (shiftTest p F) r
    have h := (positive_bias N d).mixture (n+1) f (by simp [f,readout,shiftTest])
      (fun p => (ih (d*p) (shiftTest p F)).1.const_mul (budget N d)) (fun p _ => (ih (d*p) (shiftTest p F)).2.const_mul (budget N d))
    have he : readout (n+1) N d F = fun r => f (nextPrime N d (r 0)) (rest r) :=
      funext (readout_step n N d F)
    rw [he]
    exact ⟨h.1,h.2.1⟩

theorem draw_terminal (N d : ℕ) (F : ℕ → ℝ) :
    (∫ r, readout 0 N d F r ∂cube 1) =
      normFactor N d * ∑ p ∈ lastPrimes N d, F p := by
  let f (p : ℕ) (_ : Stream) := if p = 0 then 0 else lastWeight N d * F p
  have h := (positive_last N d).mixture 0 f (by simp [f])
    (fun _ => measurable_const) (fun _ _ => integrable_const _)
  have he : readout 0 N d F = fun r => f (finalPrime N d (r 0)) (rest r) :=
    funext (readout_zero N d F)
  rw [he]
  simp only [finalPrime]
  rw [h.2.2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p ≠ 0 := ((positive_last N d).index p hp).ne'
  have hc : ((lastPrimes N d).card:ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (show (lastPrimes N d).Nonempty from ⟨p,hp⟩)).ne'
  simp only [f,ite_eq_right hp',cube,integral_dirac,Finset.sum_const,nsmul_eq_mul,
    mul_one,lastWeight,normFactor]
  field_simp

theorem draw_step (n N d : ℕ) (F : ℕ → ℝ) :
    (∫ r, readout (n+1) N d F r ∂cube (n+2)) =
      ∑ p ∈ options N d, bias p * ∫ r, readout n N (d*p) (shiftTest p F) r ∂cube (n+1) := by
  let f (p : ℕ) (r : Stream) := budget N d * readout n N (d*p) (shiftTest p F) r
  have h := (positive_bias N d).mixture (n+1) f (by simp [f,readout,shiftTest])
    (fun p => (readout_integrable n N (d*p) (shiftTest p F)).1.const_mul (budget N d))
    (fun p _ => (readout_integrable n N (d*p) (shiftTest p F)).2.const_mul (budget N d))
  have he : readout (n+1) N d F = fun r => f (nextPrime N d (r 0)) (rest r) :=
    funext (readout_step n N d F)
  rw [he]
  simp only [nextPrime]
  rw [h.2.2]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hb : 0 < ∑ q ∈ options N d, bias q := (positive_bias N d).total ⟨p,hp⟩
  change _ * (∫ r, budget N d * readout n N (d*p) (shiftTest p F) r ∂cube (n+1)) = _
  rw [integral_const_mul,← mul_assoc]
  change bias p / (∑ q ∈ options N d, bias q) * (∑ q ∈ options N d, bias q) * _ = _
  rw [div_mul_cancel₀ _ hb.ne']

end SpectralChen.Sampling
end
end

-- BoxData.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real Filter SpectralChen.Matrix
open scoped ComplexConjugate Classical

structure Star (N Q : ℕ) where
  r : ℕ
  ξ : DirichletCharacter ℂ r
  valid : r = N+1 ∨ (1 < r ∧ r ≤ Q ∧ ξ.IsPrimitive)

abbrev PrimitiveIndex := Σ r : ℕ, DirichletCharacter ℂ r

def cutoff (C N : ℕ) := ⌊(log N)^C⌋₊

def SmallAt (N Q A : ℕ) (δ : ℝ) (S : Star N Q) : Prop :=
  ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r),
    1 < r → r ≤ Q → χ.IsPrimitive → (⟨r,χ⟩ : PrimitiveIndex) ≠ ⟨S.r,S.ξ⟩ →
      ∀ x : ℕ, (N:ℝ)^δ ≤ x → x ≤ N →
        ‖∑ p ∈ Icc 1 x with p.Prime, χ p‖ ≤ x/(log N)^A

def SmallInput : Prop :=
  ∀ (C A : ℕ) (δ : ℝ), 0 < δ →
    ∃ S : ∀ N, Star N (cutoff C N),
      Tendsto (fun N => (S N).r) atTop atTop ∧
      ∀ᶠ N : ℕ in atTop, SmallAt N (cutoff C N) A δ (S N)

def single (x y m : ℕ) : ℝ := if m ∈ Ioc x y ∧ m.Prime then 1 else 0

def rectangle (x y : ℕ) (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ Ioc x y with p.Prime ∧ p ∣ m, a (m/p)

structure IsBox (N : ℕ) (δ B : ℝ) (f : ℕ → ℝ) : Prop where
  bounded : ∀ m ∈ center N, |f m| ≤ B
  rough : ∀ m ∈ center N, f m ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ m → (N:ℝ)^δ ≤ p
  shape : (∃ x y : ℕ, x ≤ y ∧ y ≤ N ∧ ∀ m ∈ center N, f m = single x y m) ∨
    (∃ (x y : ℕ) (a : ℕ → ℝ), x ≤ y ∧ y ≤ N ∧ (N:ℝ)^δ ≤ (x:ℝ)+1 ∧
      (∀ u ∈ Icc 1 N, |a u| ≤ B ∧ (a u ≠ 0 → (N:ℝ)^δ ≤ u)) ∧
      ∀ m ∈ center N, f m = rectangle x y a m)

def amplitude {N Q : ℕ} (S : Star N Q) (f : ℕ → ℝ) : ℝ :=
  (conj (S.ξ N) * ∑ m ∈ center N, (f m:ℂ)*S.ξ m).re / volume N

def residual {N Q : ℕ} (S : Star N Q) (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  (∑ m ∈ center N, if q ∣ N-m then f m else 0) -
    ((∑ m ∈ center N, f m) + if S.r ∣ q then volume N * amplitude S f else 0) / q.totient

def weightedError {N Q : ℕ} (S : Star N Q) (f : ℕ → ℝ) (j : ℕ) :=
  ∑ q ∈ moduli N, (q.divisors.card:ℝ)^j * |residual S f q|

def IsFamily (N : ℕ) (δ B : ℝ) (J : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ (s : Finset ℕ) (g : ℕ → ℕ → ℝ), (s.card:ℝ) ≤ (log N)^J ∧
    (∀ i ∈ s, IsBox N δ B (g i)) ∧
    ∀ m ∈ center N, f m = ∑ i ∈ s, g i m

def Uniform : Prop :=
  ∀ (A j : ℕ) (δ B : ℝ), 0 < δ → 1 ≤ B →
    ∃ C : ℕ, ∃ S : ∀ N, Star N (cutoff C N),
      Tendsto (fun N => (S N).r) atTop atTop ∧
      ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ, IsBox N δ B f →
        weightedError (S N) f j ≤ N/(log N)^A

end SpectralChen.Boxes
end
end

-- BoxFamily.lean
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Real Filter SpectralChen.Matrix
open scoped ComplexConjugate Classical Topology

variable {N Q : ℕ}

theorem amplitude_bound (S : Star N Q) (f : ℕ → ℝ) {C : ℝ}
    (hN : 1 < N) (hf : (∑ m ∈ center N, |f m|) ≤ C*volume N) :
    |amplitude S f| ≤ C := by
  have hv : 0 < volume N := by
    have := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    unfold volume
    positivity
  rw [amplitude,abs_div,abs_of_pos hv,div_le_iff₀ hv]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,RCLike.norm_conj]
  refine (mul_le_of_le_one_left (norm_nonneg _) (S.ξ.norm_le_one _)).trans ?_
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hf)
  intro m _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (S.ξ.norm_le_one _)

theorem family_residual (S : Star N Q) (f : ℕ → ℝ) (s : Finset ℕ) (g : ℕ → ℕ → ℝ)
    (hf : ∀ m ∈ center N, f m = ∑ i ∈ s, g i m) (q : ℕ) :
    residual S f q = ∑ i ∈ s, residual S (g i) q := by
  have hp : (∑ m ∈ center N, if q ∣ N-m then f m else 0) =
      ∑ i ∈ s, ∑ m ∈ center N, if q ∣ N-m then g i m else 0 := by
    rw [sum_comm (s:=s)]
    refine sum_congr rfl fun m hm => ?_
    rw [hf m hm]
    split <;> simp_all only [sum_const_zero]
  have hs : (∑ m ∈ center N, f m) = ∑ i ∈ s, ∑ m ∈ center N, g i m := by
    rw [sum_comm (s:=s)]
    exact sum_congr rfl hf
  have ha : amplitude S f = ∑ i ∈ s, amplitude S (g i) := by
    have ht : (∑ m ∈ center N, (f m:ℂ)*S.ξ m) =
        ∑ i ∈ s, ∑ m ∈ center N, (g i m:ℂ)*S.ξ m := by
      rw [sum_comm (s:=s)]
      refine sum_congr rfl fun m hm => ?_
      rw [hf m hm,Complex.ofReal_sum,sum_mul]
    simp only [amplitude,ht,mul_sum,Complex.re_sum,sum_div]
  unfold residual
  rw [hp, hs, ha]
  by_cases h : S.r ∣ q <;>
    simp [h, mul_sum, sum_sub_distrib, ← sum_div, sum_add_distrib, add_div]

theorem weighted_family (S : Star N Q) (f : ℕ → ℝ) (s : Finset ℕ) (g : ℕ → ℕ → ℝ)
    (hf : ∀ m ∈ center N, f m = ∑ i ∈ s, g i m) (j : ℕ) :
    weightedError S f j ≤ ∑ i ∈ s, weightedError S (g i) j := by
  unfold weightedError
  rw [sum_comm (s:=s)]
  refine sum_le_sum fun q _ => ?_
  rw [family_residual S f s g hf, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

theorem Uniform.family (h : Uniform) (A j J : ℕ) (δ B : ℝ) (hδ : 0 < δ) (hB : 1 ≤ B) :
    ∃ C : ℕ, ∃ S : ∀ N, Star N (cutoff C N),
      Tendsto (fun N => (S N).r) atTop atTop ∧
      ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℝ, IsFamily N δ B J f →
        weightedError (S N) f j ≤ N/(log N)^A := by
  obtain ⟨C,S,ht,he⟩ := h (A+J) j δ B hδ hB
  refine ⟨C,S,ht,?_⟩
  filter_upwards [he,eventually_ge_atTop 2] with N hN hp
  intro f hf
  obtain ⟨s,g,hs,hg,hf⟩ := hf
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hp)
  refine (weighted_family _ _ _ _ hf j).trans ?_
  refine (sum_le_sum fun i hi => hN _ (hg i hi)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (N:ℝ)/(log N)^(A+J))).trans_eq ?_
  rw [pow_add]
  field_simp

theorem Uniform.estimate (h : Uniform) (f : Sample) {δ B C : ℝ} {J : ℕ}
    (hδ : 0 < δ) (hB : 1 ≤ B)
    (hf : ∀ᶠ N in evenInfinity, IsFamily N δ B J (f N))
    (hm : ∀ᶠ N in evenInfinity, (∑ m ∈ center N, |f N m|) ≤ C*volume N) :
    ∃ (r : ℕ → ℕ) (E : ℕ → ℝ), Tendsto r evenInfinity atTop ∧
      (∀ᶠ N in evenInfinity, |E N| ≤ C) ∧
      Tendsto (normError (error f r E)) evenInfinity (𝓝 0) := by
  obtain ⟨D,S,ht,he⟩ := h.family 3 2 J δ B hδ hB
  have hi : evenInfinity ≤ (atTop : Filter ℕ) := inf_le_left
  refine ⟨fun N => (S N).r,fun N => amplitude (S N) (f N),ht.mono_left hi,?_,?_⟩
  · filter_upwards [hm,eventually_even_ge 2] with N hN hn
    exact amplitude_bound _ _ hn hN
  · have hl := (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).mono_left hi
    apply bounded_zero ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop hl)
    filter_upwards [hf,he.filter_mono hi,eventually_even_ge 2] with N hN hp hn
    have hb := hp (f N) hN
    have hv := H_pos hn
    have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
    have hu : (N:ℝ)/(2*log N^2) ≤ H N :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (singularSeries_lower N)) (by positivity)
    change |weightedError (S N) (f N) 2 / H N| ≤ 2/log N
    rw [abs_of_nonneg (by unfold weightedError; positivity)]
    exact (div_le_div₀ (by positivity) hb (by positivity) hu).trans_eq
      (by field_simp)

end SpectralChen.Boxes
end
end
