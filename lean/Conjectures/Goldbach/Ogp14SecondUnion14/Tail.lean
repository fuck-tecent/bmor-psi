import Conjectures.Goldbach.Ogp14SecondUnion14.Index
import Conjectures.Goldbach.Ogp14SecondUnion14.Counting

open Finset FiniteLevel AddSubgroup
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def failure (pts : Points) (space : Lattice) (dim power scale prime : ℕ) : Prop :=
  ∃ proof : Fact prime.Prime, letI := proof
    (red model prime).Δ ≠ 0 ∧ thin (project pts prime) (scale^power) dim space

theorem sparse_failure {pts : Points} (hp : GivenPoints pts) (space : Lattice)
    (dim power step : ℕ) (need : 0 < dim) (fit : 100 < step * dim + power) (saving : step * (dim+2) ≤ 99) :
    sparse (failure pts space dim power) := by
  obtain ⟨extra,cost,hc,bound,good⟩ := index_exceptions hp space dim
  refine sparse_of_bound _ (fun scale => extra (2 * scale^step)) ?_ (cost * 2^(dim+2))
    (by positivity) ?_
  · intro scale hs prime mem fail
    obtain ⟨proof,disc,bad⟩ := fail
    by_contra out
    have hprime := (mem_Icc.mp (mem_filter.mp mem).1).2
    have ht := (mem_filter.mp mem).2.two_le
    have large : 2 ≤ scale := by
      by_contra! h
      have eq : scale = 1 := by omega
      rw [eq, one_pow] at hprime
      omega
    apply good _ (by positivity) prime proof disc out _ _ bad
    calc
      2 * prime + 1 ≤ 2 * scale^100 + scale^100 := by omega
      _ ≤ 2 * (scale^100 * scale) := by nlinarith [Nat.mul_le_mul_left (scale^100) large]
      _ = 2 * scale^(100+1) := by rw [pow_succ scale 100]
      _ ≤ 2^dim * scale^(step * dim + power) :=
        Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) need)
          (Nat.pow_le_pow_right hs fit)
      _ = (2 * scale^step)^dim * scale^power := by rw [mul_pow, pow_add, pow_mul, mul_assoc]
      _ ≤ (2 * scale^step + 1)^dim * scale^power :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  · intro scale hs
    refine (bound _ (by positivity)).trans ?_
    push_cast
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hs) saving) (by positivity)

def badLattices (pts : Points) (params : Finset ℤ) (scale prime : ℕ) : Prop :=
  (∃ subset ∈ params.powerset, failure pts (lattice subset) 7 24 scale prime) ∨
  (∃ first ∈ params.powerset, ∃ second ∈ params.powerset,
    failure pts (lattice first ⊓ lattice second) 3 48 scale prime)

lemma sparse_lattices {pts : Points} (hp : GivenPoints pts) (params : Finset ℤ) :
    sparse (badLattices pts params) := by
  unfold badLattices
  apply sparse.or
  · exact sparse_finite params.powerset (fun subset => failure pts (lattice subset) 7 24)
      fun _ _ => sparse_failure hp _ 7 24 11 (by decide) (by decide) (by decide)
  · apply sparse_finite params.powerset (fun first scale prime => ∃ second ∈ params.powerset,
      failure pts (lattice first ⊓ lattice second) 3 48 scale prime)
    intro first _
    exact sparse_finite params.powerset (fun second => failure pts (lattice first ⊓ lattice second) 3 48)
      fun _ _ => sparse_failure hp _ 3 48 18 (by decide) (by decide) (by decide)

def exceptional (pts : Points) (params : Finset ℤ) (scale prime : ℕ) :=
  badLattices pts params scale prime ∨ prime ∈ exceptions pts (params.sup fun param => width (row param))

theorem sparse_exceptional {pts : Points} (hp : GivenPoints pts) (params : Finset ℤ) :
    sparse (exceptional pts params) := by
  let extra := exceptions pts (params.sup fun param => width (row param))
  apply (sparse_lattices hp params).or
  exact sparse_of_bound _ (fun _ => extra) (fun _ _ _ _ h => h) extra.card (by positivity)
    fun scale hs => le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hs))

lemma onto_coprime {group : Type} [AddCommGroup group] [Finite group]
    {point : group} {ell : ℕ} (hell : ell.Prime)
    (passTest : onto (fun _ : Fin 1 => point) ell) : ¬ ell ∣ (zmultiples point).index := by
  let subgroup := zmultiples point
  let proj := QuotientAddGroup.mk' subgroup
  have surj : Function.Surjective (fun elem : group ⧸ subgroup => ell • elem) := by
    intro elem
    obtain ⟨val, rfl⟩ := QuotientAddGroup.mk'_surjective subgroup elem
    obtain ⟨coeff,rest,hrest⟩ := passTest val
    have zero : proj point = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (mem_zmultiples point)
    simp only [Fin.sum_univ_one] at hrest
    refine ⟨proj rest, ?_⟩
    change ell • proj rest = proj val
    rw [← hrest,map_add,map_zsmul,map_nsmul,zero,smul_zero,zero_add]
  intro hd
  rw [index_eq_card] at hd
  let _ : Fact ell.Prime := ⟨hell⟩
  obtain ⟨elem,order⟩ := exists_prime_addOrderOf_dvd_card' ell hd
  have zero : elem = 0 := Finite.injective_iff_surjective.mpr surj
    (show ell • elem = ell • (0 : group ⧸ subgroup) by rw [← order, addOrderOf_nsmul_eq_zero, nsmul_zero])
  rw [zero, addOrderOf_zero] at order
  exact hell.ne_one order.symm

def largeFactors (order level : ℕ) := order.primeFactors.filter fun ell => level < ell

lemma generates_of_survivor {pt : curve.Point} {prime level : ℕ} [proof : Fact prime.Prime]
    (small : pass (W := model) (fun _ : Fin 1 => pt) level prime)
    (large : ∀ ell ∈ largeFactors (Nat.card (Pt model prime)) level,
      ¬ ell ∣ (zmultiples (reduceAt prime pt)).index) : generates pt prime := by
  obtain ⟨disc,validPt,tests⟩ := (pass_iff (W := model) _ _ _).mp small
  have full : zmultiples (reduceAt prime pt) = ⊤ := by
    apply index_eq_one.mp
    by_contra ne
    obtain ⟨ell,hell,dvd⟩ := Nat.exists_prime_and_dvd ne
    rcases le_or_gt ell level with le | gt
    · exact onto_coprime hell (tests ell hell le) dvd
    · exact large ell (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hell,dvd.trans (index_dvd_card _),Nat.card_pos.ne'⟩,gt⟩) dvd
  refine ⟨proof.out,disc,fun _ => reduceAt prime pt,
    fun idx => (reduces_iff (W := model) _ _).mpr ⟨validPt idx,rfl⟩,fun target => ?_⟩
  have member : target ∈ zmultiples (reduceAt prime pt) := by rw [full]; trivial
  obtain ⟨mult,eq⟩ := mem_zmultiples_iff.mp member
  exact ⟨fun _ => mult,by simpa only [Fin.sum_univ_one] using eq⟩

def screened (pts : Points) (params : Finset ℤ) (scale prime : ℕ) :=
  ∃ proof : Fact prime.Prime, letI := proof
    (red model prime).Δ ≠ 0 ∧ IsAddCyclic (Pt model prime) ∧
    ∃ level ≥ scale^24, joint pts params level prime ∧
      (largeFactors (Nat.card (Pt model prime)) level).card ≤ 3

theorem survive {pts : Points} {params : Finset ℤ} (size : params.card = 14)
    (scale prime : ℕ) (main : screened pts params scale prime)
    (good : ¬ exceptional pts params scale prime) : success pts params prime := by
  obtain ⟨proof,disc,cyclic,level,levelLarge,tests,few⟩ := main
  let _ : Fact prime.Prime := proof
  let factors := largeFactors (Nat.card (Pt model prime)) level
  let removed := killed (project pts prime) params
  have facts {ell} (mem : ell ∈ factors) : ell.Prime ∧ ell ∣ Nat.card (Pt model prime) ∧ scale^24 < ell := by
    obtain ⟨factor,gt⟩ := mem_filter.mp mem
    exact ⟨Nat.prime_of_mem_primeFactors factor, Nat.dvd_of_mem_primeFactors factor,levelLarge.trans_lt gt⟩
  have single (ell) (mem : ell ∈ factors) : (removed ell).card ≤ 6 := by
    apply single_bound _ cyclic (facts mem).2.1 (facts mem).2.2
    intro subset sub bad
    exact good (Or.inl (Or.inl ⟨subset,mem_powerset.mpr sub,proof,disc,bad⟩))
  have pair (left) (hl : left ∈ factors) (right) (hr : right ∈ factors) (ne : left ≠ right) :
      (removed left).card + (removed right).card ≤ 9 := by
    apply double_bound _ cyclic (facts hl).1 (facts hr).1 ne (facts hl).2.1 (facts hr).2.1
      (facts hl).2.2 (facts hr).2.2 (single _ hl) (single _ hr)
    intro first hf second hs bad
    rw [← pow_mul] at bad
    exact good (Or.inl (Or.inr ⟨first,mem_powerset.mpr hf,second,mem_powerset.mpr hs,proof,disc,bad⟩))
  obtain ⟨param,mem,ok⟩ := survivor params factors size few removed (fun _ _ => filter_subset _ _) single pair
  refine ⟨param,mem,generates_of_survivor (tests param mem) ?_⟩
  have widthBound := le_sup (f := fun param => width (row param)) mem
  have eq : reduceAt prime (parameter pts param) = project pts prime (row param) :=
    projected pts disc widthBound (fun h => good (Or.inr h))
  intro ell factor
  rw [eq]
  exact fun dvd => ok ell factor (mem_filter.mpr ⟨mem,dvd⟩)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
