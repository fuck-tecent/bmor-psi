import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Integrals
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Sieve
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Bridge
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Allocation
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Masks
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Factorization
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Transform

section

/-! Ordinary lower Rosser weights for the second cutoff. The seed
correction uses a shorter upper sieve, with total exponent .49. -/
noncomputable section
namespace WangS2
open WangSieve Dyadic2k.RI Finset Filter
open ArithmeticFunction (vonMangoldt)

def z : ℝ := 31/200

def Q (η : ℝ) (N : ℕ) : Finset ℕ := band η z N

def level (d : ℝ) (N : ℕ) := ⌊(N:ℝ)^d⌋₊

def lo (d η : ℝ) (N : ℕ) :=
  rosserArithmeticWeight (Q η N) (level d N) false

def hi (η : ℝ) (N : ℕ) :=
  rosserArithmeticWeight (Q η N) (level (49/100) N) true

def weight (η : ℝ) (N : ℕ) (aL aU L : ArithmeticFunction ℝ) :=
  presievedLower aL aU L (hi η N)

def rate (d : ℝ) : ℝ := 4/d * Real.log (d/z-1)

def sifted (N : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 N with Odd n, vonMangoldt n * sieveSetIndicator (primeSet z N) (N-n)

def goal : ℝ := 215509262438483/31000000000000

def SiftedLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → (goal-ε)*base N ≤ sifted N

end WangS2
end

end

section

/-! A numerical interface between lower Rosser profiles and the
four factors of the distribution theorem. The first coordinate
includes the upper bound for the small-prime seed. -/
noncomputable section
namespace WangS2.Bins
open WangS1.Split (mass term acc)
open Goldbach.Dyadic2k.HighModulus (hbSplit)

abbrev Gate := ℝ → ℝ → ℝ → ℝ → ℝ → Prop

def hybrid (ν q x y u : ℝ) : Prop :=
  (x + y/2 ≤ 49997/100000 - ν ∨ x = 0 ∧ y = 0) ∧
    u + y/2 ≤ 8305/100000 ∧ q+x+y+u ≤ 58250/100000

structure Profile {α : Type*} (A : ℝ) (v : α → ℝ) (xs : List α) : Prop where
  pos : ∀ i : ℕ, 0 ≤ term v xs i
  cap : ∀ i : ℕ, term v xs i ≤ z
  mono : Antitone (term v xs)
  square : ∀ i : ℕ, acc v xs i + 2 * term v xs i ≤ A
  cube : ∀ i : ℕ, Odd i → acc v xs i + 3 * term v xs i ≤ A

def Packed {α : Type*} (G : Gate) (v : α → ℝ) (xs : List α) (ν : ℝ) : Prop :=
  ∃ q x y u : List α, xs.Perm (q++x++y++u) ∧
    mass v q + 1/100000 ≤ hbSplit ν ∧
    mass v x + mass v y + mass v u ≤ WangS7.span ν ∧
    G ν (mass v q + 1/100000) (mass v x) (mass v y) (mass v u)

def Geometry (d : ℝ) (G : Gate) : Prop :=
  ∀ {r : ℕ} (v : Fin r → ℝ) (ν : ℝ), 333/1000 ≤ ν → ν ≤ 1/2 →
    Profile (d+1/100000) v (List.finRange r) →
    49998/100000 ≤ mass v (List.finRange r) → Packed G v (List.finRange r) ν

def Fits (k : ℕ) (x : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ n, f n ≠ 0 → 0 < n ∧ (n:ℝ) ≤ (2^k:ℝ)^x

def Realizes (shape : WangS7.Shape) (G : Gate) (k : ℕ) : Prop :=
  ∀ ν q x y u, G ν q x y u → ∀ f W T U,
    Fits k q f → Fits k x W → Fits k y T → Fits k u U →
    shape (2^k) ν f W T U

end WangS2.Bins
end

end

section

/-! An admissible profile is selected using the tags of the ordered
primes. This interface allows deleting arbitrary whole branches of
the lower sieve. -/
noncomputable section
namespace WangS2.Bins
open WangS1.Split (mass)
open WangSieve (Covered)

def tag (k j : ℕ) : ℝ := min z (((j+1:ℕ):ℝ) / k)
def bin (k p : ℕ) := tag k (Nat.log 2 p)

abbrev Policy := ∀ {r : ℕ}, (Fin r → ℝ) → Prop
abbrev Bad := Fin 4 → Finset ℕ → Prop

def SafeGeometry (d : ℝ) (G : Gate) (S : Policy) : Prop :=
  ∀ {r : ℕ} (v : Fin r → ℝ) (ν : ℝ), 333/1000 ≤ ν → ν ≤ 1/2 →
    Profile (d+1/100000) v (List.finRange r) → S v →
    49998/100000 ≤ mass v (List.finRange r) → Packed G v (List.finRange r) ν

def Matches (k : ℕ) (B : Bad) (S : Policy) : Prop :=
  ∀ {r : ℕ} (x : Fin r → ℕ), StrictAnti x →
    (¬ Covered B (Finset.univ.image x) ↔ S (fun i => bin k (x i)))

def all : Policy := fun _ => True
def none : Bad := fun _ _ => False

theorem matches_none (k : ℕ) : Matches k none all := by
  intro r x _
  simp [none,all,Covered]

theorem Geometry.safe {d : ℝ} {G : Gate} (h : Geometry d G) (S : Policy) :
    SafeGeometry d G S :=
  fun v ν hν hν' hp _ => h v ν hν hν' hp

end WangS2.Bins
end

end

section

/- Based on the Wang S7 selection and Wang S4 Rosser boxes
(Goldbach-Proofs, Apache-2.0). A single box flag handles both retention
and repair. The repair mask has a positive sign because only even
exceptional prefixes are used. -/
noncomputable section
namespace WangS3.Packets
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split WangS4.Pack
open WangS4 (goodUpper goodUpper_apply upper_on_prod)
open scoped Classical

variable {k D r R j N : ℕ} {B : BadFamily} {P : Finset ℕ} {η : ℝ}
    {z : Fin r → ℕ} {F : Finset ℕ → Prop} {ι : Type} {T : ι → Tariff} {l : ι}

def flag (F : Finset ℕ → Prop) (k : ℕ) (z : Fin r → ℕ) :=
  ∃ x : Fin r → ℕ, StrictAnti x ∧
    (fun i => WangS1.bin k (x i)) = (fun i => tagWeight k (z i)) ∧ F (univ.image x)

def table (F : Finset ℕ → Prop) (k D r : ℕ) (P : Finset ℕ) :=
  (boxProfiles P (2^k) r D true).filter (flag F k)

def degree (F : Finset ℕ → Prop) (k D r : ℕ) (P : Finset ℕ) (d : ℕ) :=
  ∑ z ∈ table F k D r P, rosserBoxCount P z D true d

theorem flag_iff (f : Frame k D P) (hi : Invariant k F) {d : ℕ}
    (hne : rosserBoxCount P z D true d ≠ 0) :
    flag F k z ↔ F d.primeFactors := by
  unfold rosserBoxCount at hne
  obtain ⟨x,hx,hn⟩ := exists_ne_zero_of_sum_ne_zero hne
  have ht : tupleRosserCut D true x ∧ (∏ t,x t) = d := by
    by_contra h
    exact hn (ite_eq_right h)
  have hm (t : Fin r) : x t ∈ P := (mem_filter.mp (Fintype.mem_piFinset.mp hx t)).1
  have hs := (tuple_primes_facts ht.1.1 (fun t => f.prime _ (hm t))).1
  rw [ht.2] at hs
  rw [hs]
  constructor
  · rintro ⟨y,hy,he,hc⟩
    exact (hi y x hy ht.1.1 (fun t => congrFun (he.trans (weight_eq hx).symm) t)).mp hc
  exact fun hc => ⟨x,ht.1.1,weight_eq hx,hc⟩


theorem degree_eq (f : Frame k D P) (hi : Invariant k F) (d : ℕ) :
    degree F k D r P d = if F d.primeFactors then rosserDegreeCount P r D true d else 0 := by
  rw [degree,table,sum_filter,rosserDegreeCount,rosser_group_by_bins P (2^k) r D d true f.cap']
  by_cases hc : F d.primeFactors
  · rw [ite_eq_left hc]
    apply sum_congr rfl
    intro z _
    by_cases he : rosserBoxCount P z D true d = 0
    · simp [he]
    exact ite_eq_left ((flag_iff f hi he).mpr hc)
  rw [ite_eq_right hc]
  apply sum_eq_zero
  intro z _
  by_cases he : rosserBoxCount P z D true d = 0
  · simp [he]
  exact ite_eq_right (fun h => hc ((flag_iff f hi he).mp h))

theorem degree_sum (f : Frame k D P) (hi : Invariant k F)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ):ℝ)^η ≤ p) (d : ℕ) :
    (if F d.primeFactors then rosserArithmeticWeight P D true d else 0) =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val * (degree F k D r.val P d).re := by
  simp_rw [degree_eq f hi d]
  by_cases hc : ¬ F d.primeFactors
  · simp [hc]
  replace hc := not_not.mp hc
  simp only [ite_eq_left hc]
  simp_rw [← rosser_degree_eq_count P D _ d true f.prime]
  change mainRosser P D true d = _
  by_cases hd : rosserPermitted P D true d
  · obtain ⟨x,hx,ht,_⟩ := permitted_tuple_exists f.prime hd rfl
    have hr := (rosser_tuple_rank_le hη (f.level₂.trans f.level_cap)
      f.level_cap (fun i => hp _ (hx i)) ht).trans hR
    let i : Fin (R+1) := ⟨d.primeFactors.card,by omega⟩
    rw [sum_eq_single i]
    · exact (ite_eq_left (show d.primeFactors.card = i.val from rfl)).symm
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Fin.ext h.symm))
    exact fun h => False.elim (h (mem_univ i))
  simp [rosser_signed_indicator,hd]



def survives (B : BadFamily) (k j : ℕ) := fun S => ¬ Covered (B k (b j)) S

theorem StableAt.survives (h : StableAt T B k) (hj : j < nGrid) :
    Invariant k (survives B k j) := by
  intro r x y hx hy he
  exact not_congr (h.covered hj _ _ hx hy he)

theorem retained_sum (f : Frame k D P) (hi : StableAt T B k) (hj : j < nGrid)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ):ℝ)^η ≤ p) (d : ℕ) :
    goodUpper (B k (b j)) P D d =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val * (degree (survives B k j) k D r.val P d).re := by
  rw [goodUpper_apply, ← degree_sum f (hi.survives hj) hη hR hp d]
  by_cases h : Covered (B k (b j)) d.primeFactors <;> simp [survives,h]

theorem choose_iff (S : Finset ℕ) : branch T B N l k (b j) 0 S ↔
    Chosen T B l k (b j) S ∧ upperRosserSetWeight ⌊(N:ℝ)^(d j)⌋₊ S = 1 := by
  constructor
  · rintro ⟨⟨i,hb,hu,hf⟩,hr⟩
    exact ⟨⟨⟨i,hb⟩,hf,hr⟩,hu⟩
  rintro ⟨⟨⟨i,hb⟩,hf,hr⟩,hu⟩
  exact ⟨⟨i,hb,hu,hf⟩,hr⟩

theorem chosen_eq (he : EvenCells B k) (hj : j < nGrid)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) (n : ℕ) :
    marked (branch T B N l k (b j)) 0 P n =
      if Chosen T B l k (b j) n.primeFactors then
        rosserArithmeticWeight P ⌊(N:ℝ)^(d j)⌋₊ true n else 0 := by
  by_cases hn : n ∈ (P.prod id).divisors
  · have hp : ∀ p ∈ P, p.Prime := fun p h => (hP p h).1
    obtain ⟨hd,hn'⟩ := Nat.mem_divisors.mp hn
    have hq : n.primeFactors ⊆ P := by
      have hh := Nat.primeFactors_mono hd hn'
      rwa [primeSet_factors hp] at hh
    have hsq : Squarefree (P.prod id) := by
      have hh := Nat.squarefree_prod_primeFactors (P.prod id)
      rwa [primeSet_factors hp] at hh
    have heq : n.primeFactors.prod id = n :=
      Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hd)
    conv_lhs => rw [← heq,marked_prod hp hq]
    have hr : rosserArithmeticWeight P ⌊(N:ℝ)^(d j)⌋₊ true n =
        upperRosserSetWeight ⌊(N:ℝ)^(d j)⌋₊ n.primeFactors := by
      rw [← upper_on_prod hp hq,heq]
    rw [hr]
    simp only [choose_iff]
    by_cases hc : Chosen T B l k (b j) n.primeFactors
    · have hh := chosen_even he hj hc
      simp only [hc,true_and,ite_true,upperRosserSetWeight,hh]
      split <;> norm_num
    simp [hc]
  have hz : marked (branch T B N l k (b j)) 0 P n = 0 :=
    Classical.byContradiction fun h => hn (marked_nonzero hP h).1
  have hz' : rosserArithmeticWeight P ⌊(N:ℝ)^(d j)⌋₊ true n = 0 :=
    Classical.byContradiction fun h => hn (rosserArithmeticWeight_support _ _ _ hP h).1
  simp [hz,hz']

theorem chosen_sum (f : Frame k ⌊(N:ℝ)^(d j)⌋₊ P) (hi : StableAt T B k)
    (he : EvenCells B k) (hj : j < nGrid) (hP : ∀ p ∈ P, p.Prime ∧ Odd p)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ):ℝ)^η ≤ p) (n : ℕ) :
    marked (branch T B N l k (b j)) 0 P n =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val *
        (degree (Chosen T B l k (b j)) k ⌊(N:ℝ)^(d j)⌋₊ r.val P n).re := by
  rw [chosen_eq he hj hP,degree_sum f (hi.chosen hj l) hη hR hp n]

end WangS3.Packets
end

end

section

/-! Convert the four numerical colours into a decomposition of the
Fourier summands. The distribution shape remains a parameter. -/
noncomputable section
namespace WangS2.Bins
open WangS1.Split (mass)
open WangS4.Pack
open WangS7 (Shape FourPlan APFactor FourChoice conv3)
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {k : ℕ} {x ν : ℝ} {f seed : ArithmeticFunction ℂ} {G : Gate} {sh : Shape}

structure Placed (sh : Shape) (M k : ℕ) (ν : ℝ) (f W T U : ArithmeticFunction ℂ) : Prop where
  α : Bounded M f
  w : Bounded M W
  t : Bounded M T
  u : Bounded M U
  left : Length k (hbSplit ν) f
  roughW : Rough k W
  roughT : Rough k T
  roughU : Rough k U
  size : ∀ a b c, W a ≠ 0 → T b ≠ 0 → U c ≠ 0 →
    ((a*(b*c):ℕ):ℝ) ≤ (2^k:ℝ)^WangS7.span ν
  shape : ∀ i j l m, sh (2^k) ν (coord i f) (coord j W) (coord l T) (coord m U)

theorem fits_coord (h : Length k x f) (i : Bool) : Fits k x (coord i f) := by
  intro n hn
  have hf := coord_zero i hn
  exact ⟨Nat.pos_of_ne_zero (fun he => hf (by simp [he])),h n hf⟩

theorem place {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ} {xs : List ι}
    (hsh : Realizes sh G k) (hg : Rows k v g) (hs : Bounded 1 seed)
    (hl : Length k (1/100000) seed) (hp : Packed G v xs ν) :
    ∃ f W T U : ArithmeticFunction ℂ, Placed sh (xs.length+2) k ν f W T U ∧
      f * (W*(T*U)) = seed * (xs.map g).prod := by
  obtain ⟨q,w,t,u,he,ha,hb,hcase⟩ := hp
  let F := seed * (q.map g).prod
  let W := (w.map g).prod
  let T := (t.map g).prod
  let U := (u.map g).prod
  have hlen : q.length + w.length + t.length + u.length = xs.length := by
    simpa [add_assoc] using he.length_eq.symm
  have hf : Bounded (xs.length+2) F := by
    have ht : Bounded (1+q.length+1) F :=
      convolution_norm_le_divisors_pow hs (hg.bound_list q)
    exact ht.mono (by omega)
  have hf' : Length k (mass v q + 1/100000) F := by
    rw [add_comm]
    exact hl.mul (hg.length_list q)
  have hw : Length k (mass v w) W := hg.length_list w
  have ht : Length k (mass v t) T := hg.length_list t
  have hu : Length k (mass v u) U := hg.length_list u
  refine ⟨F,W,T,U,⟨hf,(hg.bound_list w).mono (by omega),
    (hg.bound_list t).mono (by omega),(hg.bound_list u).mono (by omega),
    hf'.mono ha,hg.rough_list w,hg.rough_list t,hg.rough_list u,?_,?_⟩,?_⟩
  · intro i j l hi hj hl'
    exact (size_mul (hw i hi) (size_mul (ht j hj) (hu l hl'))).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        (by rwa [← add_assoc]))
  · exact fun i j l m => hsh _ _ _ _ _ hcase _ _ _ _
      (fits_coord hf' i) (fits_coord hw j) (fits_coord ht l) (fits_coord hu m)
  · have hh := (he.map g).prod_eq
    simp only [List.map_append,List.prod_append] at hh
    unfold F W T U
    rw [hh]
    simp only [mul_assoc]

end WangS2.Bins
end

end

section

/- Rosser Fourier series on the original bins. A repaired initial segment has
the extra headroom for an independent tail assigned by its tariff.
Adapted from the Wang S4 prime-box calculus (Goldbach-Proofs, Apache-2.0). -/
noncomputable section
namespace WangS3.Packets
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split WangS4.Pack
open WangS1 (bin)
open scoped Classical

variable {k D r R j N : ℕ} {B : BadFamily} {P : Finset ℕ} {η ν : ℝ}
    {F : Finset ℕ → Prop} {ι : Type} {T : ι → Tariff} {l : ι} {t : Tariff}

theorem series_flag (f : Frame k D P) (hi : Invariant k F)
    (hk : (r+2)*1000000 ≤ k) (hr : ∀ p ∈ P, p ∉ r3Primes (2^k))
    {A : (Fin r → ℝ) → Prop}
    (hA : ∀ (x : Fin r → ℕ), (∀ i, x i ∈ P) → tupleRosserCut D true x →
      F (univ.image x) → A (fun i => bin k (x i))) :
    Series k r A (degree F k D r P) := by
  refine series_of_boxes f (by omega) f.level₂ f.level_cap hr (filter_subset ..) ?_
  intro z hz
  obtain ⟨hz,y,hy,he,hf⟩ := mem_filter.mp hz
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp hz).2
  rw [← weight_eq hx]
  exact hA x (fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1) ht
    ((hi y x hy ht.1 (fun i => congrFun (he.trans (weight_eq hx).symm) i)).mp hf)

theorem widen {α : Type*} {v : α → ℝ} {xs : List α} {A A' : ℝ}
    (h : UpperData A v xs) (hle : A ≤ A') : UpperData A' v xs :=
  ⟨h.pos,h.cap,h.mono,fun i he => (h.cube i he).trans hle,h.total.trans hle⟩

def Works (j : ℕ) (ν : ℝ) {r : ℕ} (v : Fin r → ℝ) :=
  let xs := List.finRange r
  (∀ i ∈ xs, 0 ≤ v i) ∧ b j + mass v xs ≤ 582495/1000000 ∧
    (49998/100000 ≤ b j + mass v xs → Geometry.Flexible v xs (b j) ν)

theorem retained_series (f : Frame k D P) (hi : StableAt T B k)
    (hg : Retained B k) (hj : j < nGrid) (hD : (D:ℝ) ≤ (2^k:ℝ)^(d j))
    (hk : (r+2)*1000000 ≤ k) (hr : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    Series k r (Works j ν) (degree (survives B k j) k D r P) := by
  refine series_flag f (hi.survives hj) hk hr ?_
  intro x hx ht hf
  have h := narrow_data hk (fun i => (f.prime _ (hx i)).pos)
    (by linarith only [(d_bounds hj).1]) hD ht
  have hs : b j + mass (fun i => bin k (x i)) (List.finRange r) ≤ 582495/1000000 :=
    by linarith only [h.total,bd j]
  refine ⟨fun _ _ => bin_nonneg _ _,hs,fun hlo =>
    hg j hj ν hν hν' x ht.1 hf (widen h ?_) hlo hs⟩
  linarith only [bd j]

def Prefix (T : ι → Tariff) (B : BadFamily) (l : ι) (k j : ℕ) {r : ℕ} (v : Fin r → ℝ) :=
  let xs := List.finRange r
  Carries k (Chosen T B l k (b j)) v xs ∧
  UpperData (5825/10000-b j) v xs ∧
  b j + mass v xs ≤ 582491/1000000 - (T l).d

theorem prefix_series (f : Frame k D (largeQ η N)) (hi : StableAt T B k)
    (hj : j < nGrid) (hD : (D:ℝ) ≤ (2^k:ℝ)^(d j)) (hfit : (T l).Fits η k N)
    (hk : (r+2)*1000000 ≤ k) (hr : ∀ p ∈ largeQ η N, p ∉ r3Primes (2^k)) :
    Series k r (Prefix T B l k j) (degree (Chosen T B l k (b j)) k D r (largeQ η N)) := by
  refine series_flag f (hi.chosen hj l) hk hr ?_
  intro x hx ht hf
  have hp (i) := (f.prime _ (hx i)).pos
  have h := narrow_data hk hp (by linarith only [(d_bounds hj).1]) hD ht
  refine ⟨⟨r,x,ht.1,hf,rfl⟩,widen h (by linarith only [bd j]),?_⟩
  have hs : univ.image x ⊆ largeQ η N := by
    intro p h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hx i
  have hq := (hfit j hj _ hs (chosen_original hf)).2.2
  rw [prod_image ht.1.injective.injOn] at hq
  have hl : ((∏ i, x i : ℕ):ℝ) ≤ (2^k:ℝ)^(58249/100000-b j-(T l).d) := by
    have hq' := (Nat.cast_le (α := ℝ)).mpr hq
    exact hq'.trans (by simpa using Nat.floor_le (by positivity :
        0 ≤ ((2^k:ℕ):ℝ)^(58249/100000-b j-(T l).d)))
  linarith only [narrow_total hk hp hl]

def allSets (_ : Finset ℕ) := True

theorem all_inv (k : ℕ) : Invariant k allSets := by
  intro r x y _ _ _
  exact Iff.rfl

theorem all_sum (f : Frame k D P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ):ℝ)^η ≤ p) (n : ℕ) :
    rosserArithmeticWeight P D true n =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val * (degree allSets k D r.val P n).re := by
  rw [← degree_sum f (all_inv k) hη hR hp n, ite_eq_left (show allSets n.primeFactors from trivial)]

def Suffix (t : Tariff) {r : ℕ} (v : Fin r → ℝ) :=
  UpperData (t.d + 1/1000000) v (List.finRange r)

theorem tail_series (f : Frame k D P) (hpos : 0 ≤ t.d)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^t.d)
    (hk : (r+2)*1000000 ≤ k) (hr : ∀ p ∈ P, p ∉ r3Primes (2^k)) :
    Series k r (Suffix t) (degree allSets k D r P) := by
  refine series_flag f (all_inv k) hk hr ?_
  intro x hx ht _
  exact narrow_data hk (fun i => (f.prime _ (hx i)).pos) hpos hD ht

theorem tail_le {α : Type*} {v : α → ℝ} {ys : List α}
    (h : UpperData (t.d+1/1000000) v ys) (hd : t.d ≤ 14999/100000) :
    ∀ p ∈ ys, v p ≤ 5/100 := by
  intro p hp
  have hh := h.cube 0 (by decide)
  rw [acc_zero] at hh
  linarith only [hh,hd,(h.after 0 p (by simpa using hp)).2]

end WangS3.Packets
end

end

section

/-! Splitting the real parts of four complex arithmetic functions.
Derived from the Wang S7 real expansion and the Wang S4 Fourier
decomposition, Apache-2.0. -/
noncomputable section
namespace WangS2.Bins
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS4.Pack
open WangS7 (Shape FourPlan APFactor FourChoice conv3 PrimeSupport)

variable {sh : Shape}

abbrev Bits := Bool × WangS4.Pack.Choice

def signed4 (v : Bits) (z : ℂ) := signed v.2 (z * WangS4.Pack.unit v.1)

theorem real_four (z a b c d : ℂ) :
    (z * (a * (b*(c*d)))).re =
      ∑ v : Bits, signed4 v z *
        (comp v.1 a * (comp v.2.1 b * (comp v.2.2.1 c * comp v.2.2.2 d))) := by
  unfold Bits
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  unfold signed4
  have h (i : Bool) :
      (∑ v : WangS4.Pack.Choice, signed v (z * WangS4.Pack.unit i) *
        (comp i a * (comp v.1 b * (comp v.2.1 c * comp v.2.2 d)))) =
      comp i a * ((z * WangS4.Pack.unit i) * (b*(c*d))).re := by
    rw [real_triple,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [h,h]
  simp [comp,WangS4.Pack.unit,Complex.mul_re,Complex.mul_im]
  ring

theorem signed4_le (v : Bits) (z : ℂ) : |signed4 v z| ≤ ‖z‖ := by
  refine (signed_le _ _).trans_eq ?_
  rw [norm_mul]
  cases h : v.1 <;> simp [WangS4.Pack.unit]

variable {k M J : ℕ} {ν : ℝ} {f W T U : ArithmeticFunction ℂ}

def right (v : Bits) (W T U : ArithmeticFunction ℂ) : ℕ → ℝ :=
  conv3 (coord v.2.1 W) (coord v.2.2.1 T) (coord v.2.2.2 U)

theorem conv4_coord (v : Bits) (z : ℂ) (n : ℕ) :
    signed4 v z * divisorConvolution (coord v.1 f) (right v W T U) n =
    ∑ a ∈ n.divisors, ∑ b ∈ (n/a).divisors, ∑ c ∈ (n/a/b).divisors,
      signed4 v z * (comp v.1 (f a) *
        (comp v.2.1 (W b) * (comp v.2.2.1 (T c) * comp v.2.2.2 (U (n/a/b/c))))) := by
  simp only [divisorConvolution,right,conv3,coord,mul_sum]
  rfl

theorem real_coord (z : ℂ) (n : ℕ) :
    (z * (f*(W*(T*U))) n).re =
      ∑ v : Bits, signed4 v z * divisorConvolution (coord v.1 f) (right v W T U) n := by
  simp_rw [conv4_coord]
  rw [convolution_apply,mul_sum,Complex.re_sum,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [convolution_apply,mul_sum,mul_sum,Complex.re_sum,sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [convolution_apply,mul_sum,mul_sum,mul_sum,Complex.re_sum,sum_comm]
  exact sum_congr rfl fun c _ => real_four _ _ _ _ _

theorem real_plan (h : Placed sh M k ν f W T U) (hM : M ≤ J) (v : Bits) :
    FourPlan sh (2^k) J ν (coord v.1 f) (coord v.2.1 W) (coord v.2.2.1 T)
      (coord v.2.2.2 U) := by
  refine ⟨h.shape _ _ _ _, fun n => ⟨coord_le _ (h.w.mono hM) n,coord_le _ (h.t.mono hM) n,
      coord_le _ (h.u.mono hM) n⟩,?_⟩
  intro a b c ha hb hc
  have hw := coord_zero _ ha
  have ht := coord_zero _ hb
  have hu := coord_zero _ hc
  exact ⟨PrimeSupport.mul (h.roughW _ hw) (PrimeSupport.mul (h.roughT _ ht) (h.roughU _ hu)),
    by simpa using h.size a b c hw ht hu⟩

theorem real_pair (h : Placed sh M k ν f W T U) (hJ : M+M+1+(M+M+1)+1 ≤ J) (v : Bits) :
    APFactor J k ν (coord v.1 f) (right v W T U) ∧
    FourChoice sh (2^k) J ν (coord v.1 f) (right v W T U) := by
  have hM : M ≤ J := by omega
  have hp := real_plan h hM v
  have hr (n : ℕ) : |right v W T U n| ≤ (n.divisors.card:ℝ)^J := by
    have hs (m : ℕ) := convolution_abs_le_divisors_pow
      (coord_le v.2.2.1 h.t) (coord_le v.2.2.2 h.u) m
    have ht := convolution_abs_le_divisors_pow (coord_le v.2.1 h.w) hs n
    have he : right v W T U n =
        (coord v.2.1 W * (coord v.2.2.1 T * coord v.2.2.2 U)) n := by
      simp only [right,conv3,divisorConvolution,convolution_apply]
    rw [he]
    by_cases hn : n = 0
    · subst n; simp
    have hc : (1:ℝ) ≤ n.divisors.card := by
      exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
    exact ht.trans (pow_le_pow_right₀ hc (by omega))
  refine ⟨⟨fun n => ⟨coord_le _ (h.α.mono hM) n,hr n⟩,?_⟩,_,_,_,hp,rfl⟩
  intro n
  constructor
  · intro he
    by_contra hn
    exact he.not_ge (Nat.le_floor (by simpa using h.left _ (coord_zero _ hn)))
  · intro he
    by_contra hn
    exact he.not_ge (Nat.le_floor (hp.right hn).2)

end WangS2.Bins
end

end

section

/-! Join real Fourier packets whose coefficients agree on the high
moduli. Adapted from the Wang S7 packet calculus, Apache-2.0. -/
noncomputable section
namespace WangS2.Bins
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (mass)
open WangS4.Pack
open WangS7 (APFactor FourChoice Shape r7Above)

def Expansion (sh : Shape) (k J : ℕ) (ν : ℝ) (c : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
    (∑ i, |b i|) ≤ C ∧
    (∀ i, APFactor J k ν (α i) (β i) ∧ FourChoice sh (2^k) J ν (α i) (β i)) ∧
    ∀ r ∈ r7Above (49999/100000) k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

variable {sh : Shape} {k J : ℕ} {ν C C' : ℝ} {c c' : ℕ → ℝ}

theorem Expansion.mk {ι : Type*} [Fintype ι] (b : ι → ℝ) (α β : ι → ℕ → ℝ)
    (h : (∑ i, |b i|) ≤ C)
    (hf : ∀ i, APFactor J k ν (α i) (β i) ∧ FourChoice sh (2^k) J ν (α i) (β i))
    (he : ∀ r ∈ r7Above (49999/100000) k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r) :
    Expansion sh k J ν c C := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,b ∘ e,α ∘ e,β ∘ e,?_,fun i => hf (e i),?_⟩
  · change (∑ i, |b (e i)|) ≤ _
    rwa [e.sum_comp (fun i => |b i|)]
  intro r hr
  exact (he r hr).trans (e.sum_comp (fun i => b i * divisorConvolution (α i) (β i) r)).symm

theorem Expansion.sum {ι : Type*} [Fintype ι] (a : ι → ℕ → ℝ) (d : ι → ℝ)
    (h : ∀ i, Expansion sh k J ν (a i) (d i)) :
    Expansion sh k J ν (fun n => ∑ i, a i n) (∑ i, d i) := by
  classical
  choose N b A B hb hf he using h
  apply Expansion.mk (fun i : Σ j, Fin (N j) => b i.1 i.2)
    (fun i => A i.1 i.2) (fun i => B i.1 i.2)
  · rw [Fintype.sum_sigma]
    exact sum_le_sum fun i _ => hb i
  · exact fun i => hf i.1 i.2
  intro r hr
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => he i r hr

theorem Expansion.transfer (h : Expansion sh k J ν c C) (hle : C ≤ C')
    (he : ∀ n ∈ r7Above (49999/100000) k, c' n = c n) : Expansion sh k J ν c' C' := by
  obtain ⟨N,b,A,B,hb,hf,heq⟩ := h
  exact ⟨N,b,A,B,hb.trans hle,hf,fun n hn => (he n hn).trans (heq n hn)⟩

theorem Expansion.scale (h : Expansion sh k J ν c C) (s : ℝ) (hs : |s| = 1) :
    Expansion sh k J ν (fun n => s * c n) C := by
  obtain ⟨N,b,A,B,hb,hf,heq⟩ := h
  refine ⟨N,fun i => s*b i,A,B,?_,hf,?_⟩
  · simpa only [abs_mul,hs,one_mul]
  intro r hr
  simp only [heq r hr,mul_sum,mul_assoc]

theorem Expansion.vanish (hC : 0 ≤ C) (hz : ∀ n ∈ r7Above (49999/100000) k, c n = 0) :
    Expansion sh k J ν c C := by
  refine ⟨0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,by simpa using hC,fun i => Fin.elim0 i,?_⟩
  intro n hn
  simp [hz _ hn]

theorem packet {M : ℕ} {f W T U : ArithmeticFunction ℂ}
    (h : Placed sh M k ν f W T U) (hJ : M+M+1+(M+M+1)+1 ≤ J) (z : ℂ) :
    Expansion sh k J ν (fun n => (z * (f*(W*(T*U))) n).re) (16*‖z‖) := by
  refine Expansion.mk (fun v : Bits => signed4 v z) (fun v => coord v.1 f)
    (fun v => right v W T U) ?_ (real_pair h hJ) (fun n _ => real_coord z n)
  refine (sum_le_sum (fun i _ => signed4_le i z)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  norm_num [Bits,WangS4.Pack.Choice,Fintype.card_prod]

theorem quiet {m : ℝ} {f : ArithmeticFunction ℂ} (hf : Length k m f)
    (hm : m ≤ 49999/100000) (z : ℂ) :
    Expansion sh k J ν (fun n => (z * f n).re) (16*‖z‖) := by
  refine Expansion.vanish (by positivity) ?_
  intro n hn
  have hl := (mem_Ioc.mp (mem_filter.mp hn).1).1
  have he : f n = 0 := by
    by_contra hb
    exact hl.not_ge (Nat.le_floor (by simpa using hf.mono hm n hb))
  simp [he]

def Allowed {ι : Type*} (G : Gate) (v : ι → ℝ) (xs : List ι) (ν : ℝ) :=
  49998/100000 ≤ mass v xs → Packed G v xs ν

theorem allocated {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ} {xs : List ι}
    {seed : ArithmeticFunction ℂ} {G : Gate} (hsh : Realizes sh G k)
    (hg : Rows k v g) (hs : Bounded 1 seed) (hl : Length k (1/100000) seed)
    (hp : Allowed G v xs ν) (hJ : 4*(xs.length+2)+3 ≤ J) (z : ℂ) :
    Expansion sh k J ν (fun n => (z * (seed * (xs.map g).prod) n).re) (16*‖z‖) := by
  by_cases hθ : 49998/100000 ≤ mass v xs
  · obtain ⟨f,W,T,U,h,he⟩ := place hsh hg hs hl (hp hθ)
    rw [← he]
    exact packet h (by omega) z
  exact quiet (hl.mul (hg.length_list xs)) (by linarith only [hθ]) z

end WangS2.Bins
end

end

section

/- Adapted from hbase.Place and hbase.Gate of the Wang S2 development,
and the Wang S4 packet calculus (Goldbach-Proofs, Apache-2.0).
The left factor now includes one marked prime of exponent at most m. -/
noncomputable section
namespace WangS3.Packets
open WangS1.Split (mass mass_append)
open WangS4.Pack
open WangS7 (hybridShape)
open WangS2.Bins (Placed fits_coord Fits packet quiet Expansion)
open WangS3.Geometry (Flexible)
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

variable {k n : ℕ} {x : ℝ} {f : ℕ → ℝ}

theorem fit_log (h : Fits k x f) (hk : 0 < k) (hn : f n ≠ 0) :
    r6Log (2^k) n ≤ x := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (h n hn).1
  have hh : (1:ℝ) < 2^k := one_lt_pow₀ (by norm_num) hk.ne'
  have ht := Real.log_le_log hp (h n hn).2
  rw [Real.log_rpow (by positivity)] at ht
  rw [r6Log,Nat.cast_pow,Nat.cast_ofNat]
  exact (div_le_iff₀ (Real.log_pos hh)).mpr ht

theorem fit_unit (h : Fits k 0 f) (hn : f n ≠ 0) : n = 1 := by
  obtain ⟨hp,hu⟩ := h n hn
  rw [Real.rpow_zero] at hu
  exact le_antisymm (by exact_mod_cast hu) hp


variable {m ν : ℝ} {seed : ArithmeticFunction ℂ}

private theorem positive {α : Type*} {v : α → ℝ} {xs : List α}
    (h : ∀ p ∈ xs, 0 ≤ v p) : 0 ≤ mass v xs := by
  unfold mass
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact h p hp

theorem place {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ} {xs : List ι}
    (hk : 0 < k) (hg : Rows k v g) (hs : Bounded 1 seed)
    (hl : Length k (m+1/100000) seed) (hn : ∀ p ∈ xs, 0 ≤ v p)
    (htotal : m + mass v xs ≤ 582495/1000000)
    (hp : Flexible v xs m ν) (hν : ν ≤ 1/2) :
    ∃ f W T U : ArithmeticFunction ℂ, Placed hybridShape (xs.length+2) k ν f W T U ∧
      f * (W*(T*U)) = seed * (xs.map g).prod := by
  obtain ⟨q,w,t,u,he,ha,hb,hcase⟩ := hp
  have hv : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have hh : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (he.map v).sum_eq
    simpa only [mass_append] using hh
  have hw0 : 0 ≤ mass v w := positive fun p h =>
    hn p (he.mem_iff.mpr (by simp [h]))
  have ht0 : 0 ≤ mass v t := positive fun p h =>
    hn p (he.mem_iff.mpr (by simp [h]))
  have hLeft : m + 1/100000 + mass v q ≤ hbSplit ν := by
    unfold hbSplit
    split <;> linarith only [ha]
  have hRight : mass v w + mass v t + mass v u ≤ WangS7.span ν := by
    have hsplit : hbSplit ν ≤ ν := by unfold hbSplit; split <;> linarith
    unfold WangS7.span WangS7.limit
    rcases hcase with hr | hr
    · rcases le_max_iff.mp hb with hb|hb
      · linarith only [hr,hb,hν,hsplit]
      · linarith only [hr,hb,hsplit]
    linarith only [hr.2.1,hsplit]
  let F := seed * (q.map g).prod
  let W := (w.map g).prod
  let T := (t.map g).prod
  let U := (u.map g).prod
  have hlen : q.length + w.length + t.length + u.length = xs.length := by
    simpa [add_assoc] using he.length_eq.symm
  have hf : Bounded (xs.length+2) F := by
    have ht : Bounded (1+q.length+1) F :=
      convolution_norm_le_divisors_pow hs (hg.bound_list q)
    exact ht.mono (by omega)
  have hf' : Length k (m + 1/100000 + mass v q) F :=
    hl.mul (hg.length_list q)
  have hw : Length k (mass v w) W := hg.length_list w
  have ht : Length k (mass v t) T := hg.length_list t
  have hu : Length k (mass v u) U := hg.length_list u
  refine ⟨F,W,T,U,⟨hf,(hg.bound_list w).mono (by omega),
    (hg.bound_list t).mono (by omega),(hg.bound_list u).mono (by omega),
    hf'.mono hLeft,hg.rough_list w,hg.rough_list t,hg.rough_list u,?_,?_⟩,?_⟩
  · intro i j l hi hj hl'
    exact (size_mul (hw i hi) (size_mul (ht j hj) (hu l hl'))).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        (by rw [← add_assoc]; exact hRight))
  · intro i j l m' n a b c hq ha' hb' hc
    have hf₁ := fits_coord hf' i
    have hw₁ := fits_coord hw j
    have ht₁ := fits_coord ht l
    have hu₁ := fits_coord hu m'
    have h₁ := fit_log hf₁ hk hq
    have h₂ := fit_log hw₁ hk ha'
    have h₃ := fit_log ht₁ hk hb'
    have h₄ := fit_log hu₁ hk hc
    refine ⟨?_,?_,by linarith only [hv,htotal,h₁,h₂,h₃,h₄]⟩
    · rcases le_max_iff.mp hb with hz|hz
      · have hw' : mass v w = 0 := by linarith only [hz,hw0,ht0]
        have ht' : mass v t = 0 := by linarith only [hz,hw0,ht0]
        rw [hw'] at hw₁
        rw [ht'] at ht₁
        exact Or.inr ⟨fit_unit hw₁ ha',fit_unit ht₁ hb'⟩
      exact Or.inl (by linarith only [hz,h₂,h₃])
    rcases hcase with hr | ⟨hr,_,hs'⟩
    · exact Or.inl (by linarith only [hr,h₃,h₄])
    exact Or.inr ⟨by linarith only [hr,h₃,h₄],by linarith only [hv,hs',h₁,h₂,h₃,h₄]⟩
  · have hh := (he.map g).prod_eq
    simp only [List.map_append,List.prod_append] at hh
    unfold F W T U
    rw [hh]
    simp only [mul_assoc]


theorem allocated {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ} {xs : List ι}
    {J : ℕ} (hk : 0 < k) (hg : Rows k v g) (hs : Bounded 1 seed)
    (hl : Length k (m+1/100000) seed) (hn : ∀ p ∈ xs, 0 ≤ v p)
    (htotal : m + mass v xs ≤ 582495/1000000)
    (hp : 49998/100000 ≤ m + mass v xs → Flexible v xs m ν) (hν : ν ≤ 1/2)
    (hJ : 4*(xs.length+2)+3 ≤ J) (z : ℂ) :
    Expansion hybridShape k J ν (fun n => (z * (seed * (xs.map g).prod) n).re) (16*‖z‖) := by
  by_cases hθ : 49998/100000 ≤ m + mass v xs
  · obtain ⟨f,W,T,U,h,he⟩ := place hk hg hs hl hn htotal (hp hθ) hν
    rw [← he]
    exact packet h (by omega) z
  exact quiet (hl.mul (hg.length_list xs)) (by linarith only [hθ]) z

end WangS3.Packets
end

end

section

/- Adapted from Wang S4 pack4.Joined and pack4.RepairData
(Goldbach-Proofs, Apache-2.0). The two Rosser ranks are independent
and no restriction on the length of the repaired initial segment is needed. -/
noncomputable section
namespace WangS3.Packets
open WangS1.Split WangS4.Pack
open WangS2.Bins (Expansion)
open WangS7 (hybridShape)
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus

private theorem move_data {α β : Type*} {v : α → ℝ} {xs : List α} {A : ℝ}
    {f : α → β} {g : β → ℝ} (h : UpperData A v xs) (he : g ∘ f = v) :
    UpperData A g (xs.map f) := by
  have hm i : term g (xs.map f) i = term v xs i := by
    subst v
    simp [term]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [hm]; exact h.pos
  · simp only [hm]; exact h.cap
  · intro i j hij
    rw [hm,hm]
    exact h.mono hij
  · intro i hi
    rw [hm]
    simpa [acc,mass,he] using h.cube i hi
  simpa [mass,he] using h.total

variable {k J r t j : ℕ} {ν : ℝ} {s : ArithmeticFunction ℂ}
  {v : Fin r → ℝ} {u : Fin t → ℝ}
  {g : Fin r → ArithmeticFunction ℂ} {h : Fin t → ArithmeticFunction ℂ}
  {ι : Type} {T : ι → Tariff} {B : BadFamily} {l : ι}

theorem joined_packet (hk : 0 < k) (hg : Rows k v g) (hh : Rows k u h)
    (hv : Prefix T B l k j v) (hu : Suffix (T l) u)
    (hd : (T l).d ≤ 14999/100000) (hp : Repaired T B k) (hj : j < nGrid)
    (hs : Bounded 1 s) (hl : Length k (b j+1/100000) s)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    (hJ : 4*(r+t+2)+3 ≤ J) (z : ℂ) :
    Expansion hybridShape k J ν (fun n => (z * (s * ((∏ a, g a) * ∏ b, h b)) n).re)
      (16*‖z‖) := by
  let xs := (List.finRange r).map (Sum.inl : Fin r → Fin r ⊕ Fin t)
  let ys := (List.finRange t).map (Sum.inr : Fin t → Fin r ⊕ Fin t)
  let V := Sum.elim v u
  let G := Sum.elim g h
  have hG : Rows k V G := by
    constructor
    · rintro (a|b)
      · exact hg.bounded a
      exact hh.bounded b
    · rintro (a|b)
      · exact hg.size a
      exact hh.size b
    rintro (a|b)
    · exact hg.rough a
    exact hh.rough b
  obtain ⟨hcar,hupp,hmass⟩ := hv
  have hx : UpperData (5825/10000-b j) V xs := move_data hupp rfl
  have hy : UpperData ((T l).d+1/1000000) V ys := move_data hu rfl
  have hc : Carries k (Chosen T B l k (b j)) V xs := by
    obtain ⟨R,x,hx',hc',h'⟩ := hcar
    refine ⟨R,x,hx',hc',?_⟩
    rw [← h']
    unfold xs
    rw [List.map_map]
    rfl
  have hm : b j + mass V xs + mass V ys ≤ 582495/1000000 := by
    have he : mass V xs = mass v (List.finRange r) := by
      unfold xs
      rw [mass,List.map_map]
      rfl
    linarith only [he,hmass,hy.total]
  have hpos : ∀ p ∈ xs++ys, 0 ≤ V p := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact (hx.after 0 p (by simpa using h)).1
    exact (hy.after 0 p (by simpa using h)).1
  have hw := allocated (J := J) hk hG hs hl hpos
    (by rw [mass_append,← add_assoc]; exact hm)
    (fun hlo => hp j hj l ν hν hν' V xs ys hc hx hy (tail_le hy hd)
      (by rwa [mass_append,← add_assoc] at hlo) hm) hν' (by simpa [xs,ys]) z
  have he : ((xs++ys).map G).prod = (∏ a, g a) * ∏ b, h b := by
    simp only [xs,ys,List.map_append,List.prod_append,List.map_map,Fin.prod_univ_def]
    rfl
  rwa [he] at hw

def splice (s : ArithmeticFunction ℂ) (a b : ℕ → ℂ) (n : ℕ) :=
  (∑ d ∈ n.divisors, s d * ∑ e ∈ (n/d).divisors, a e * b (n/d/e)).re

theorem splice_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : ℕ → ℂ}
    {w : ι → ℂ} {z : κ → ℂ} {f : ι → ArithmeticFunction ℂ} {g : κ → ArithmeticFunction ℂ}
    (ha : ∀ d, a d = ∑ j, w j * f j d) (hb : ∀ d, b d = ∑ j, z j * g j d) (n : ℕ) :
    splice s a b n =
      ∑ c : ι × κ, (w c.1 * z c.2 * (s * (f c.1 * g c.2)) n).re := by
  have hh (d m : ℕ) : a d * b m =
      ∑ c : ι × κ, w c.1 * z c.2 * (f c.1 d * g c.2 m) := by
    rw [ha,hb,Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  rw [splice,← Complex.re_sum]
  apply congrArg Complex.re
  symm
  simp_rw [convolution_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [hh,mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem splice_series {a₀ b₀ : ℕ → ℂ} (hk : 0 < k)
    (ha : Series k r (Prefix T B l k j) a₀)
    (hb : Series k t (Suffix (T l)) b₀)
    (hd : (T l).d ≤ 14999/100000) (hp : Repaired T B k) (hj : j < nGrid)
    (hs : Bounded 1 s) (hl : Length k (b j+1/100000) s)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    (hJ : 4*(r+t+2)+3 ≤ J) :
    Expansion hybridShape k J ν (splice s a₀ b₀)
      (16 * rosserExpansionCost (2^k) r * rosserExpansionCost (2^k) t) := by
  obtain ⟨I,hI,w,v,g,hw,hg,he⟩ := ha
  obtain ⟨K,hK,z,u,h,hz,hh,he'⟩ := hb
  have hprod (c : I × K) := joined_packet hk (hg c.1).1 (hh c.2).1 (hg c.1).2 (hh c.2).2
    hd hp hj hs hl hν hν' hJ (w c.1 * z c.2)
  apply (Expansion.sum _ _ hprod).transfer
  · rw [Fintype.sum_prod_type,mul_assoc]
    simp_rw [norm_mul,← mul_sum,← sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hw hz (by positivity) (expansion_nonneg k r))
      (by norm_num)
  exact fun n _ => splice_sum (f := fun j => ∏ b, g j b) (g := fun l => ∏ b, h l b) he he' n

end WangS3.Packets
end

end

section

/- Adapted from Wang S4 pack4.RepairSeries and Wang S2 hbase.Series
(Goldbach-Proofs, Apache-2.0). Keep both signed ranks in the expansion. -/
noncomputable section
namespace WangS3.Packets
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split WangS4.Pack
open WangS2.Bins (Expansion)
open WangS7 (hybridShape)
open scoped Classical

variable {k D r R j J N : ℕ} {B : BadFamily} {P : Finset ℕ} {η δ ν : ℝ}
    {ι : Type} {T : ι → Tariff} {l : ι} {s : ArithmeticFunction ℂ}

theorem series_piece {a : ℕ → ℂ} (hk : 0 < k)
    (h : Series k r (Works j ν) a)
    (hs : Bounded 1 s) (hl : Length k (b j+1/100000) s)
    (hν' : ν ≤ 1/2)
    (hJ : 4*(r+2)+3 ≤ J) :
    Expansion hybridShape k J ν (fun n => (∑ d ∈ n.divisors, s d * a (n/d)).re)
      (16 * rosserExpansionCost (2^k) r) := by
  obtain ⟨ι,hι,w,v,g,hw,hg,he⟩ := h
  let piece (i : ι) (n : ℕ) := (w i * (s * ∏ j, g i j) n).re
  have hp (i : ι) : Expansion hybridShape k J ν (piece i) (16 * ‖w i‖) := by
    simpa [piece,Fin.prod_univ_def] using allocated (xs:=List.finRange r) hk (hg i).1 hs hl
      (hg i).2.1 (hg i).2.2.1 (hg i).2.2.2 hν'
      (J := J) (by simpa) (w i)
  apply (Expansion.sum piece _ hp).transfer
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  intro n _
  simp_rw [he,mul_sum]
  rw [sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [show piece i n = (w i * (s * ∏ j, g i j) n).re from rfl,
    convolution_apply,mul_sum]
  exact congrArg Complex.re (sum_congr rfl fun d _ => by ring)


theorem separate (f : Frame k D P) (hi : StableAt T B k)
    (hg : Retained B k) (hj : j < nGrid) (hD : (D:ℝ) ≤ (2^k:ℝ)^(d j))
    (hk : (R+2)*1000000 ≤ k) (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R)
    (hp : ∀ p ∈ P, ((2^k:ℕ):ℝ)^η ≤ p) (hr : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : 4*(R+2)+3 ≤ J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 1 (liftSeed s))
    (hl : Length k (b j+1/100000) (liftSeed s))
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    Expansion hybridShape k J ν (↑(s * WangS4.goodUpper (B k (b j)) P D) : ℕ → ℝ)
      (∑ r : Fin (R+1), 16 * rosserExpansionCost (2^k) r.val) := by
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors,
      liftSeed s d * degree (survives B k j) k D r.val P (n/d)).re
  have ht (r : Fin (R+1)) : (r.val+2)*1000000 ≤ k :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_of_lt_succ r.isLt) _)).trans hk
  have hx (r : Fin (R+1)) := retained_series f hi hg hj hD (ht r) hr hν hν'
  have he (r : Fin (R+1)) : Expansion hybridShape k J ν (c r)
      (16 * rosserExpansionCost (2^k) r.val) :=
    (series_piece (by omega) (hx r) hs hl hν' (J := J) (by omega)).scale _ (by simp [abs_pow])
  apply (Expansion.sum c _ he).transfer le_rfl
  intro n _
  rw [convolution_apply]
  simp_rw [retained_sum f hi hj hη hR hp,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [c,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [show liftSeed s d = (s d : ℂ) from rfl,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

abbrev Ranks (R : ℕ) := Fin (R+1) × Fin (R+1)

theorem splice_ranks {M U : ArithmeticFunction ℝ} {a b : Fin (R+1) → ℕ → ℂ}
    (s : ArithmeticFunction ℝ)
    (ha : ∀ d, M d = ∑ r : Fin (R+1), (-1:ℝ)^r.val * (a r d).re)
    (ha' : ∀ r d, (a r d).im = 0)
    (hb : ∀ d, U d = ∑ r : Fin (R+1), (-1:ℝ)^r.val * (b r d).re) (n : ℕ) :
    (s * (M * U)) n = ∑ r : Ranks R,
      (-1:ℝ)^(r.1.val+r.2.val) * splice (liftSeed s) (a r.1) (b r.2) n := by
  have he (d m : ℕ) : M d * U m = ∑ r : Ranks R,
      (-1:ℝ)^(r.1.val+r.2.val) * ((a r.1 d).re * (b r.2 m).re) := by
    rw [ha,hb,Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [pow_add]; ring
  simp only [convolution_apply,he,splice,mul_sum,Complex.re_sum]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro r _
  rw [show liftSeed s d = (s d : ℂ) from rfl]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,ha',zero_mul,sub_zero]
  ring

def pairFee (R k : ℕ) := ∑ r : Ranks R, 16 * rosserExpansionCost (2^k) r.1.val *
  rosserExpansionCost (2^k) r.2.val

theorem separate_repair (f : Frame k ⌊(N:ℝ)^(d j)⌋₊ (largeQ η N))
    (g : Frame k ⌊(N:ℝ)^(T l).d⌋₊ (band η (T l).s N))
    (hi : StableAt T B k) (he : EvenCells B k)
    (hg : Repaired T B k) (hj : j < nGrid)
    (hfit : (T l).Fits η k N) (hd : 0 ≤ (T l).d) (hd' : (T l).d ≤ 14999/100000)
    (hD : (⌊(N:ℝ)^(d j)⌋₊:ℝ) ≤ (2^k:ℝ)^(d j))
    (hE : (⌊(N:ℝ)^(T l).d⌋₊:ℝ) ≤ (2^k:ℝ)^(T l).d)
    (hk : (R+2)*1000000 ≤ k) (hδ : 0 < δ) (hR : ⌈1/δ⌉₊ ≤ R)
    (hp : ∀ p ∈ largeQ η N, ((2^k:ℕ):ℝ)^δ ≤ p)
    (hr : ∀ p ∈ largeQ η N, p ∉ r3Primes (2^k))
    (hq : band η (T l).s N ⊆ largeQ η N)
    (hJ : 4*(R+R+2)+3 ≤ J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 1 (liftSeed s))
    (hl : Length k (b j+1/100000) (liftSeed s))
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    Expansion hybridShape k J ν (↑(s * restore T B l η (b j) k N) : ℕ → ℝ)
      (pairFee R k) := by
  let x (r : Fin (R+1)) := degree (Chosen T B l k (b j)) k ⌊(N:ℝ)^(d j)⌋₊ r.val (largeQ η N)
  let y (r : Fin (R+1)) := degree allSets k ⌊(N:ℝ)^(T l).d⌋₊ r.val (band η (T l).s N)
  have hP p (h : p ∈ largeQ η N) := And.intro (f.prime p h) (f.odd p h)
  have ht (r : Fin (R+1)) : (r.val+2)*1000000 ≤ k :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_of_lt_succ r.isLt) _)).trans hk
  have hx (r : Fin (R+1)) : Series k r.val (Prefix T B l k j) (x r) :=
    prefix_series f hi hj hD hfit (ht r) hr
  have hy (r : Fin (R+1)) : Series k r.val (Suffix (T l)) (y r) :=
    tail_series g hd hE (ht r) (fun p h => hr p (hq h))
  have hex (r : Ranks R) :=
    (splice_series (J := J) (by omega) (hx r.1) (hy r.2) hd' hg hj hs hl hν hν'
      (by omega)).scale ((-1:ℝ)^(r.1.val+r.2.val)) (by simp [abs_pow])
  apply (Expansion.sum _ _ hex).transfer le_rfl
  intro n _
  exact splice_ranks (a := x) (b := y) s (chosen_sum (l := l) f hi he hj hP hδ hR hp)
    (fun r m => boxes_real _ _ _ _ _) (all_sum g hδ hR (fun p h => hp p (hq h))) n

end WangS3.Packets
end

end

section

/- From the retained series and the product of the two repaired series
to the actual AP coefficient arrays. The small-level estimates are
adapted from Wang S4 pack4.Budget (Goldbach-Proofs, Apache-2.0). -/
noncomputable section
namespace WangS3.Packets
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS4.Pack
open WangS4 (markWeight markWeight_bound markWeight_mem mem_marks)
open WangS7 (FlexSplit FourChoice hybridShape)

theorem fee_bound (R : ℕ) :
    ∃ J : ℕ, 4*(R+R+2)+3 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      (∑ r : Fin (R+1), 16 * rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J ∧
      pairFee R k ≤ (1+(k:ℝ))^J := by
  obtain ⟨j,_,h⟩ := block_cost R
  let J := max (4*(R+R+2)+3) (j+j+1)
  refine ⟨J,le_max_left ..,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k hk hk'
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk'
  have hJ : j+j+1 ≤ J := le_max_right ..
  let C := ∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val
  have hC : 0 ≤ C := sum_nonneg (fun r _ => expansion_nonneg k r.val)
  change 8*C ≤ (1+(k:ℝ))^j at hk
  constructor
  · rw [← mul_sum]
    calc
      _ = 2*(8*C) := by unfold C; ring
      _ ≤ 2*(1+(k:ℝ))^j := mul_le_mul_of_nonneg_left hk (by norm_num)
      _ ≤ (1+(k:ℝ))^(j+1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have he : pairFee R k = 16*C*C := by
    rw [pairFee,Fintype.sum_prod_type]
    unfold C
    simp_rw [← mul_sum,← sum_mul,← mul_sum]
  calc
    _ = 16*C*C := he
    _ ≤ (8*C)*(8*C) := by nlinarith [sq_nonneg C]
    _ ≤ (1+(k:ℝ))^(j+j) := by
      rw [pow_add]
      exact mul_le_mul hk hk (by positivity) (by positivity)
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

variable {ι : Type} {B : BadFamily} {T : ι → Tariff}
    {N k j : ℕ} {η : ℝ} {seed : ArithmeticFunction ℝ}

theorem marked_seed (hu : N ≤ 2^k) (hs : Seed η N seed) (hj : j < nGrid) :
    Bounded 1 (liftSeed (markWeight N (a j) (b j)*seed)) ∧
    Length k (b j+1/100000) (liftSeed (markWeight N (a j) (b j)*seed)) := by
  have hl : Length k (1/100000) (liftSeed seed) := by
    intro n hn
    have he : n ≤ smallLevel N := le_of_not_gt (fun h => hn (by
      simp [liftSeed,hs.support n (fun hw => h.not_ge hw.2)]))
    exact (Nat.cast_le.mpr he).trans
      ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(1/100000:ℝ))).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))
  have hl' : Length k (b j) (liftSeed (markWeight N (a j) (b j))) := by
    intro n hn
    have hw : markWeight N (a j) (b j) n ≠ 0 := fun h => hn (by simp [liftSeed,h])
    have hb : 0 ≤ b j := by linarith only [(interval_bounds hj).1,(interval_bounds hj).2.1]
    exact (mem_marks.mp (markWeight_mem hw)).2.2.2.2.2.le.trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) hb)
  rw [lift_mul]
  exact ⟨convolution_norm_le_divisors_pow (lift_bound (markWeight_bound N (a j) (b j)))
     (lift_bound hs.bounded),hl'.mul hl⟩

theorem level_frames (hN : 2 ≤ N) (hu : N ≤ 2^k)
    (hN' : 2 ≤ (N:ℝ)^(1/100000:ℝ)) {P : Finset ℕ} (hP : P ⊆ largeQ η N)
    {x : ℝ} (hx : 1/100000 ≤ x) (hx' : x ≤ 1) :
    Frame k ⌊(N:ℝ)^x⌋₊ P ∧ (⌊(N:ℝ)^x⌋₊:ℝ) ≤ (2^k:ℝ)^x := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h₂ : 2 ≤ ⌊(N:ℝ)^x⌋₊ := Nat.le_floor (by
    push_cast
    exact hN'.trans (Real.rpow_le_rpow_of_exponent_le h1 hx))
  have hD : (⌊(N:ℝ)^x⌋₊:ℝ) ≤ (N:ℝ)^x := Nat.floor_le (by positivity)
  exact ⟨make_frame hN hu hP h₂ hD hx',hD.trans
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by linarith))⟩

theorem splittable (ht : ∀ l, (T l).Valid) (hd : ∀ l, (T l).d ≤ 14999/100000)
    (hη : 0 < η) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      StableAt T B k → Retained B k → Repaired T B k → EvenCells B k →
      ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k → (∀ l, (T l).Fits η k N) →
      ∀ seed, Seed η N seed → ∀ j < nGrid,
        FlexSplit (FourChoice hybridShape) J k (↑(selected B η k N seed j) : ℕ → ℝ) ∧
        ∀ l, FlexSplit (FourChoice hybridShape) J k (↑(restored T B l η k N seed j) : ℕ → ℝ) := by
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hc⟩ := fee_bound R
  have htend : ∀ᶠ N : ℕ in atTop, 2 ≤ (N:ℝ)^(1/100000:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100000)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  refine ⟨J,by omega,?_⟩
  filter_upwards [hc,rough_cut (half_pos hη),eventually_ge_atTop ((R+2)*1000000),
    eventually_on_block htend] with k hc' hr hk hN' hi hg hg' he N hN hL hu hfit seed hs j hj
  have hp (p : ℕ) (h : p ∈ largeQ η N) : ((2^k:ℕ):ℝ)^(η/2) < p :=
    (block_half hN hL hη.le).trans_lt (band_mem.mp h).2.2.2.1
  have hrough (p : ℕ) (h : p ∈ largeQ η N) (he : p ∈ r3Primes (2^k)) : False :=
    (hr.trans_lt (hp p h)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)
  obtain ⟨f,hD⟩ := level_frames (x := d j) (η := η) hN hu (hN' N hL) (Subset.refl _)
    (by linarith only [(d_bounds hj).1]) (by linarith only [(d_bounds hj).2])
  obtain ⟨hb,hl⟩ := marked_seed hu hs hj
  constructor
  · unfold selected selectedWeight pruned
    rw [← mul_assoc]
    intro ν hν hν'
    obtain ⟨n,w,α,β,hw,hα,he'⟩ := separate (J := J) f hi hg hj hD hk
      (half_pos hη) (le_refl R) (fun p h => (hp p h).le) hrough (by omega)
      _ hb hl hν hν'
    exact ⟨n,w,α,β,hw.trans hc'.1,hα,he'⟩
  intro l
  have hq := band_sub (η := η) (show 1 ≤ N by omega) ((ht l).2.1.trans (ht l).2.2.1)
  have hpos : 1/100000 ≤ (T l).d := by linarith only [(ht l).1,(ht l).2.2.2.1]
  obtain ⟨g,hE⟩ := level_frames hN hu (hN' N hL) hq hpos (by linarith only [hd l])
  unfold restored
  rw [← mul_assoc]
  intro ν hν hν'
  obtain ⟨n,w,α,β,hw,hα,he'⟩ := separate_repair f g hi he hg' hj (hfit l)
    (by linarith only [hpos]) (hd l) hD hE hk (half_pos hη) (le_refl R)
    (fun p h => (hp p h).le) hrough hq hJ _ hb hl hν hν'
  exact ⟨n,w,α,β,hw.trans hc'.2,hα,he'⟩

end WangS3.Packets
end

end
