import Conjectures.Goldbach.SquareShiftDensityManyCentres.PairBridge

/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.Endpoint. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

def NatSquareFree (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ m : ℕ, 1 ≤ m → b ≠ a + m^2

noncomputable def natIndicator (A : Finset ℕ) (n : ℕ) : ℝ := if n∈A then 1 else 0

lemma natIndicator_bound (A : Finset ℕ) (n : ℕ) : |natIndicator A n|≤1 := by
  unfold natIndicator
  split_ifs <;> norm_num

lemma natIndicator_nonneg (A : Finset ℕ) (n : ℕ) : 0≤natIndicator A n := by
  unfold natIndicator
  split_ifs <;> norm_num

lemma natIndicator_vanish (N : ℕ) (A : Finset ℕ) (hA : A⊆range N) (n : ℕ) (hn : N≤n) :
    natIndicator A n=0 := by
  exact ite_eq_right (fun h => (Nat.not_lt.mpr hn) (mem_range.mp (hA h)))

lemma sum_natIndicator (N : ℕ) (A : Finset ℕ) (hA : A⊆range N) :
    (∑n∈range N,natIndicator A n)=(A.card:ℝ) := by
  unfold natIndicator
  rw [sum_boole]
  congr 1
  exact congrArg Finset.card (filter_mem_eq_inter.trans (inter_eq_right.mpr hA))

noncomputable def squareChild (A : Finset ℕ) (c D L : ℕ) : Finset ℕ :=
  (range L).filter (fun t => c+D^2*t∈A)

lemma squareChild_sub (A : Finset ℕ) (c D L : ℕ) : squareChild A c D L⊆range L := filter_subset _ _

lemma squareChild_free (A : Finset ℕ) (hA : NatSquareFree A) (c D L : ℕ) (hD : 0<D) :
    NatSquareFree (squareChild A c D L) := by
  intro a ha b hb m hm he
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  apply hA _ ha' _ hb' (D*m) (by nlinarith)
  rw [he]
  ring

lemma squareChild_indicator (N : ℕ) (A : Finset ℕ) (hA : A⊆range N)
    (c D L : ℕ) (hNL : N≤D^2*L) (t : ℕ) :
    natIndicator (squareChild A c D L) t=natIndicator A (c+D^2*t) := by
  by_cases ht : t<L
  · simp only [natIndicator,squareChild,mem_filter,mem_range,ht,true_and]
  · have hn : N≤c+D^2*t := hNL.trans (by nlinarith [Nat.le_of_not_gt ht])
    rw [natIndicator_vanish N A hA _ hn]
    exact ite_eq_right (fun h => ht (mem_range.mp ((mem_filter.mp h).1)))

section Functional

variable {J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]

noncomputable def setFunctional (N Q : ℕ) (A : Finset ℕ) : ℝ :=
  diagonalIntegral (productTupleLaw p) (actualTruncatedLift p N Q (natIndicator A))

lemma setFunctional_nonneg (hp : ∀j,tupleReflectionThreshold≤(p j:ℝ)) (N Q : ℕ) (A : Finset ℕ) :
    0≤ setFunctional p N Q A := productTupleLaw_diagonal_nonneg p hp _

lemma setFunctional_density (hp : ∀j,max tupleMassThreshold tupleReflectionThreshold≤(p j:ℝ))
    (N Q : ℕ) (hQ : 1≤Q) (A : Finset ℕ) (hA : A⊆range N) :
    ((A.card:ℝ)/(N:ℝ))^(Fintype.card TupleVertex)≤ setFunctional p N Q A := by
  have hm := productTupleLaw_mean p hp (actualTruncatedLift p N Q (natIndicator A))
  rw [PairBridge.actualLift_mean p N Q hQ,sum_natIndicator N A hA] at hm
  have h0 : 0≤(A.card:ℝ)/(N:ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [show (N:ℝ)⁻¹*(A.card:ℝ)=(A.card:ℝ)/(N:ℝ) by ring,abs_of_nonneg h0] at hm
  have hh := pow_le_pow_left₀ h0 hm (Fintype.card TupleVertex)
  rw [diagonalRoot_pow _ (productTupleLaw_diagonal_nonneg p (fun j => (le_max_right _ _).trans (hp j)))] at hh
  exact hh

end Functional

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.CRTTransfer. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

section ResidueCombine

variable {J : Type*} [instDecidableEqJ : DecidableEq J] (p : J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
  (hp : Pairwise fun i j => (p i).Coprime (p j))
  (M : ℕ) [instNeZeroM : NeZero M] (hM : ∀j,M.Coprime (p j))

include hp hM

lemma combined_residue (B : Finset J) (s : ZMod M) (z : ResidueSpace p) :
    ∃a : ℕ,a < M*(∏j∈B,p j) ∧ ∀n : ℕ,
      ((n:ZMod M)=s ∧ ∀j∈B,(n:ZMod (p j))=z j) ↔ (Nat.mod n (M*(∏j∈B,p j)))=a := by
  let p' : Option J → ℕ := fun j => j.elim M p
  let : ∀j,NeZero (p' j) := fun j => by cases j <;> dsimp [p'] <;> infer_instance
  have hp' : Pairwise fun i j => (p' i).Coprime (p' j) := by
    intro i j hij
    cases i with
    | none => cases j with
      | none => exact False.elim (hij rfl)
      | some j => exact hM j
    | some i => cases j with
      | none => exact (hM i).symm
      | some j => exact hp (fun h => hij (congrArg some h))
  let B' : Finset (Option J) := insert none (B.image some)
  let z' : ResidueSpace p' := fun j => by cases j with
    | none => exact s
    | some j => exact z j
  have hprod : (∏j∈B',p' j)=M*(∏j∈B,p j) := by
    rw [show B'=insert none (B.image some) by rfl,prod_insert (by simp),prod_image]
    · rfl
    · exact fun _ _ _ _ h => Option.some.inj h
  obtain ⟨a,ha,hres⟩ := residue_crt p' hp' B' z'
  refine ⟨a,by rwa [hprod] at ha,fun n => ?_⟩
  rw [show ∀ n d : ℕ, Nat.mod n d = n % d from fun _ _ => rfl, ←hprod,←hres]
  constructor
  · rintro ⟨hn,hj⟩ j hmem
    rcases mem_insert.mp hmem with rfl | hj'
    · exact hn
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
      exact hj i hi
  · intro h
    refine ⟨h none (mem_insert_self _ _),fun j hj => ?_⟩
    exact h (some j) (mem_insert_of_mem (mem_image.mpr ⟨j,hj,rfl⟩))

omit hp hM in
lemma combined_modulus_coprime {J : Type*}
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)]
    (hp : Pairwise fun i j => (p i).Coprime (p j))
    (M : ℕ)
    [NeZero M]
    (hM : ∀ (j : J), M.Coprime (p j)) (B : Finset J) (j : J) (hj : j∉B) :
    (M*(∏i∈B,p i)).Coprime (p j) := by
  apply (hM j).mul_left
  apply Nat.coprime_prod_left_iff.mpr
  intro i hi
  exact hp (fun he => hj (he ▸ hi))

lemma exists_combined_units (B : Finset J) :
    ∃w : ∀j,(ZMod (p j))ˣ,∀j,j∉B → (w j:ZMod (p j))=((M*(∏i∈B,p i):ℕ):ZMod (p j)) := by
  classical
  refine ⟨fun j => if hj : j∈B then 1 else ZMod.unitOfCoprime _ (combined_modulus_coprime p hp M hM B j hj),?_⟩
  intro j hj
  simp only [dite_eq_right hj,ZMod.coe_unitOfCoprime]

end ResidueCombine

noncomputable def smallResidueInput (M : ℕ) (A : Finset ℕ) (s : ZMod M) (n : ℕ) : ℝ :=
  (M:ℝ)*(if (n:ZMod M)=s then natIndicator A n else 0)

lemma smallResidueInput_bound (M : ℕ) (A : Finset ℕ) (s : ZMod M) (n : ℕ) :
    |smallResidueInput M A s n|≤M := by
  unfold smallResidueInput
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  split_ifs
  · exact natIndicator_bound A n
  · norm_num

lemma smallResidueInput_average (M : ℕ) [NeZero M] (A : Finset ℕ) (n : ℕ) :
    (𝔼 s : ZMod M,smallResidueInput M A s n)=natIndicator A n := by
  rw [expect_eq_sum_div_card]
  simp only [smallResidueInput,←mul_sum,sum_ite_eq,mem_univ,ite_true,card_univ,ZMod.card]
  exact mul_div_cancel_left₀ (natIndicator A n) (show (M:ℝ)≠0 from Nat.cast_ne_zero.mpr (NeZero.ne M))

section ActualResidueTransfer

variable {J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]
  (hp : Pairwise fun i j => (p i).Coprime (p j))
  (M : ℕ) [NeZero M] (hM : ∀j,M.Coprime (p j))

include hp hM

lemma smallResidue_fiber_identity (B : Finset J) (s : ZMod M) (z : ResidueSpace p)
    (A : Finset ℕ) :
    ∃a : ℕ,a < M*(∏j∈B,p j) ∧ ∀n : ℕ,
      (∏j∈B,p j:ℝ)*(if ∀j∈B,(n:ZMod (p j))=z j then smallResidueInput M A s n else 0)=
        ((M*(∏j∈B,p j):ℕ):ℝ)*(if (Nat.mod n (M*(∏j∈B,p j)))=a then natIndicator A n else 0) := by
  obtain ⟨a,ha,hres⟩ := combined_residue p hp M hM B s z
  refine ⟨a,ha,fun n => ?_⟩
  simp only [←hres]
  unfold smallResidueInput
  push_cast
  split_ifs <;> simp_all ; ring

lemma actual_set_fiber_transfer
    (hcond : ∀j,tupleConditionalThreshold≤(p j:ℝ))
    (href : ∀j,tupleReflectionThreshold≤(p j:ℝ))
    (N Q H L Qc : ℕ) (B : Finset J) (s : ZMod M) (z : ResidueSpace p)
    (hH : 0<H) (hHQ : H*(∏j∈B,p j)≤Q) (hHQc : H≤Qc)
    (hL : 0<L) (hNL : N≤(M*(∏j∈B,p j))^2*L)
    (A : Finset ℕ) (hA : A⊆range N) (hfree : NatSquareFree A)
    (K M₁ M₂ : ℝ) (hK : 0≤K) (hM₁ : 0≤M₁) (hM₂ : 0≤M₂)
    (hm₁ : ∀t,t⊆liftSupportFamily p Q → ∀r,r=1 ∨ r+1=Fintype.card TupleVertex →
      (𝔼 x,(∑U∈t,actualLiftPiece p N (smallResidueInput M A s) U x)^(2*r))≤M₁^(2*r))
    (hm₂ : ∀C : Finset ℕ,C⊆range L → ∀t,t⊆liftSupportFamily p Qc →
      ∀r,r=1 ∨ r+1=Fintype.card TupleVertex →
      (𝔼 x,(∑U∈t,actualLiftPiece p L (natIndicator C) U x)^(2*r))≤M₂^(2*r))
    (hchild : ∀C : Finset ℕ,C⊆range L → NatSquareFree C → setFunctional p L Qc C≤K) :
    diagonalIntegral (productTupleLaw p)
      (fun x => actualTruncatedLift p N Q (smallResidueInput M A s) (freezeCoordinates B z x))≤
      (((M*(∏j∈B,p j):ℕ):ℝ)^2*L/N)^(Fintype.card TupleVertex)*
        (K+(Fintype.card TupleVertex:ℝ)*(H:ℝ)^(-(1:ℝ)/64)*M₂^(Fintype.card TupleVertex))+
      (Fintype.card TupleVertex:ℝ)*(H:ℝ)^(-(1:ℝ)/64)*(∏j∈B,p j:ℝ)*M₁^(Fintype.card TupleVertex) := by
  let D := M*(∏j∈B,p j)
  have hD : 0<D := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne M))
    (prod_pos (fun j _ => (Fact.out : (p j).Prime).pos))
  obtain ⟨a,ha,hres⟩ := smallResidue_fiber_identity p hp M hM B s z A
  obtain ⟨w,hw⟩ := exists_combined_units p hp M hM B
  apply actual_frozen_diagonal_transfer p hcond href N Q H D L Qc a B z hH hHQ hHQc
    hD hL ha hNL (smallResidueInput M A s) (natIndicator A)
    (natIndicator_vanish N A hA) hres w hw K M₁ M₂ hK hM₁ hM₂ hm₁
  · intro j hj t ht r hr
    have hid : (fun t => natIndicator A (a+D*j+D^2*t))=natIndicator (squareChild A (a+D*j) D L) := by
      funext t
      exact (squareChild_indicator N A hA (a+D*j) D L hNL t).symm
    rw [hid]
    exact hm₂ _ (squareChild_sub _ _ _ _) t ht r hr
  · intro j hj
    have hid : (fun t => natIndicator A (a+D*j+D^2*t))=natIndicator (squareChild A (a+D*j) D L) := by
      funext t
      exact (squareChild_indicator N A hA (a+D*j) D L hNL t).symm
    rw [hid]
    exact hchild _ (squareChild_sub _ _ _ _) (squareChild_free A hfree _ _ _ hD)

end ActualResidueTransfer

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.UniformTransfer. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

def LiftSizeConditions (L Q : ℕ) : Prop :=
  0<L ∧ 0<Q ∧ 2*(Q:ℝ)≤L ∧ (Q:ℝ)^5≤L

lemma uniform_partial_lift_moments (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ)
      [∀j,Fact (p j).Prime],Function.Injective p →
      ∀(L Q N : ℕ),LiftSizeConditions L Q → Q≤N →
      ∀(f : ℕ → ℝ) (M : ℝ),0≤M → (∀n<L,|f n|≤M) →
      ∀t,t⊆liftSupportFamily p Q → ∀r,r=1 ∨ r+1=Fintype.card TupleVertex →
      (𝔼 x,(∑U∈t,actualLiftPiece p L f U x)^(2*r))≤(C*M*(N:ℝ)^ε)^(2*r) := by
  obtain ⟨C,hC,hb⟩ := uniform_common_lift_moments (V:=TupleVertex) ε hε
  refine ⟨C,hC,?_⟩
  intro J _ _ p _ hinj L Q N hs hQN f M hM hf t ht r hr
  have hp : Pairwise fun i j => (p i).Coprime (p j) := by
    intro i j hij
    exact ((Fact.out : (p i).Prime).coprime_iff_not_dvd.mpr
      (fun h => hij (hinj ((Nat.prime_dvd_prime_iff_eq (Fact.out : (p i).Prime) (Fact.out : (p j).Prime)).mp h))))
  apply (hb p hp hinj t Q hs.2.1 (fun U hU => (mem_filter.mp (ht hU)).2)
    L hs.1 hs.2.2.1 hs.2.2.2 f M hM hf r hr).trans
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hQN) hε.le)
    (mul_nonneg hC.le hM)

lemma fiber_transfer_algebra (l K H C t m q : ℝ) (d : ℕ) :
    l^d*(K+(d:ℝ)*H*(C*t)^d)+(d:ℝ)*H*q*(C*m*t)^d=
      l^d*K+(d:ℝ)*H*(C*t)^d*(l^d+q*m^d) := by
  rw [show C*m*t=(C*t)*m by ring,mul_pow]
  ring

lemma uniform_actual_fiber_transfer (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ)
      [∀j,Fact (p j).Prime],Function.Injective p →
      (∀j,tupleConditionalThreshold≤(p j:ℝ)) →
      (∀j,tupleReflectionThreshold≤(p j:ℝ)) →
      ∀(M : ℕ) [NeZero M],(∀j,M.Coprime (p j)) →
      ∀(N Q H L Qc : ℕ) (B : Finset J) (s : ZMod M) (z : ResidueSpace p),
      LiftSizeConditions N Q → LiftSizeConditions L Qc → Q≤N → Qc≤N →
      0<H → H*(∏j∈B,p j)≤Q → H≤Qc → N≤(M*(∏j∈B,p j))^2*L →
      ∀(A : Finset ℕ),A⊆range N → NatSquareFree A →
      ∀K : ℝ,0≤K →
      (∀A' : Finset ℕ,A'⊆range L → NatSquareFree A' → setFunctional p L Qc A'≤K) →
      diagonalIntegral (productTupleLaw p)
        (fun x => actualTruncatedLift p N Q (smallResidueInput M A s) (freezeCoordinates B z x))≤
      (((M*(∏j∈B,p j):ℕ):ℝ)^2*L/N)^(Fintype.card TupleVertex)*K+
      (Fintype.card TupleVertex:ℝ)*(H:ℝ)^(-(1:ℝ)/64)*(C*(N:ℝ)^ε)^(Fintype.card TupleVertex)*
        ((((M*(∏j∈B,p j):ℕ):ℝ)^2*L/N)^(Fintype.card TupleVertex)+
          (∏j∈B,p j:ℝ)*(M:ℝ)^(Fintype.card TupleVertex)) := by
  obtain ⟨C,hC,hb⟩ := uniform_partial_lift_moments ε hε
  refine ⟨C,hC,?_⟩
  intro J _ _ p _ hinj hcond href M _ hM N Q H L Qc B s z hs hs' hQN hQcN hH hHQ hHQc hNL A hA hfree K hK hchild
  have hp : Pairwise fun i j => (p i).Coprime (p j) := by
    intro i j hij
    exact ((Fact.out : (p i).Prime).coprime_iff_not_dvd.mpr
      (fun h => hij (hinj ((Nat.prime_dvd_prime_iff_eq (Fact.out : (p i).Prime) (Fact.out : (p j).Prime)).mp h))))
  have hh := actual_set_fiber_transfer p hp M hM hcond href N Q H L Qc B s z
    hH hHQ hHQc hs'.1 hNL A hA hfree K (C*M*(N:ℝ)^ε) (C*(N:ℝ)^ε)
    hK (by positivity) (by positivity)
    (fun t ht r hr => hb p hinj N Q N hs hQN _ M (Nat.cast_nonneg _)
      (fun n _ => smallResidueInput_bound M A s n) t ht r hr)
    (by
      intro A' hA' t ht r hr
      simpa only [mul_one] using hb p hinj L Qc N hs' hQcN (natIndicator A') 1
        (by norm_num) (fun n _ => natIndicator_bound A' n) t ht r hr)
    hchild
  exact hh.trans_eq (fiber_transfer_algebra _ _ _ _ _ _ _ _)

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.IntervalLift. -/

namespace OAI

section

open Finset

open scoped BigOperators ComplexConjugate

namespace SquareDifference

open LiftTheory.SquareDifference

noncomputable def intervalInput (a L : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n∈Ico a (a+L) then f n else 0

lemma intervalInput_bound (a L : ℕ) (f : ℕ → ℝ) (M : ℝ) (hM : 0≤M)
    (hf : ∀n,|f n|≤M) (n : ℕ) : |intervalInput a L f n|≤M := by
  unfold intervalInput
  split_ifs
  · exact hf n
  · simpa only [abs_zero] using hM

lemma interval_sum_mask {E : Type*} [AddCommMonoid E] (N a L : ℕ) (f : ℕ → E)
    (hf : ∀n,N≤n → f n=0) :
    (∑n∈range N,if n∈Ico a (a+L) then f n else 0)=∑t∈range L,f (a+t) := by
  rw [←sum_filter,filter_mem_eq_inter,inter_comm]
  have h := sum_subset (inter_subset_left (s₁:=Ico a (a+L)) (s₂:=range N))
    (f:=f) (fun n hn hni => hf n (by simpa only [mem_inter,hn,true_and,mem_range,not_lt] using hni))
  rw [h,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]

section Interval

variable {J : Type*} [instFintypeJ : Fintype J] [DecidableEq J] (p : J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]

noncomputable def intervalPiece (a L : ℕ) (f : ℕ → ℝ) (U : Finset J) (x : ResidueSpace p) : ℝ :=
  (L:ℝ)⁻¹*∑t∈range L,f (a+t)*exactGate p U (x-fun j => ((a+t:ℕ):ZMod (p j)))

noncomputable def intervalLift (a L Q : ℕ) (f : ℕ → ℝ) (x : ResidueSpace p) : ℝ :=
  ∑U∈liftSupportFamily p Q,intervalPiece p a L f U x

lemma intervalPiece_shift {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)] (a L : ℕ) (f : ℕ → ℝ) (U : Finset J) (x : ResidueSpace p) :
    intervalPiece p a L f U x=actualLiftPiece p L (fun n => f (a+n)) U
      (x-fun j => (a:ZMod (p j))) := by
  unfold intervalPiece actualLiftPiece LiftAnalysis.SquareDifference.liftPiece
  congr 1
  apply sum_congr rfl
  intro n _
  congr 2
  funext j
  simp only [Pi.sub_apply,Nat.cast_add]
  ring

lemma intervalLift_shift (a L Q : ℕ) (f : ℕ → ℝ) (x : ResidueSpace p) :
    intervalLift p a L Q f x=actualTruncatedLift p L Q (fun n => f (a+n))
      (x-fun j => (a:ZMod (p j))) := by
  simp only [intervalLift,intervalPiece_shift,actualTruncatedLift,LiftAnalysis.SquareDifference.truncatedLift]

lemma intervalPiece_exactSupport {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)] (a L : ℕ) (f : ℕ → ℝ) (U : Finset J) :
    ExactSupport U (intervalPiece p a L f U) := by
  constructor
  · intro j hj x
    simp only [intervalPiece,←mul_expect,expect_sum_comm,exactGate_update_mean p U j hj,
      mul_zero,sum_const_zero]
  · intro j hj x t
    simp only [intervalPiece,exactGate_update_outside p U j hj]

lemma intervalPiece_global {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)] (N a L : ℕ) (hN : 0<N) (f : ℕ → ℝ)
    (hf : ∀n,N≤n → f n=0) (U : Finset J) (x : ResidueSpace p) :
    intervalPiece p a L f U x=(N:ℝ)/L*actualLiftPiece p N (intervalInput a L f) U x := by
  have hn : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold intervalPiece actualLiftPiece LiftAnalysis.SquareDifference.liftPiece intervalInput
  simp only [ite_mul,zero_mul]
  change (L:ℝ)⁻¹*(∑t∈range L,f (a+t)*exactGate p U (x-fun j => ((a+t:ℕ):ZMod (p j)))) =
    (N:ℝ)/L*((N:ℝ)⁻¹*∑n∈range N,if n∈Ico a (a+L) then f n*exactGate p U (x-fun j => (n:ZMod (p j))) else 0)
  rw [interval_sum_mask N a L (fun n => f n*exactGate p U (x-fun j =>(n:ZMod (p j))))
    (fun n hn => by rw [hf n hn,zero_mul])]
  field_simp

lemma intervalLift_global (N a L Q : ℕ) (hN : 0<N) (f : ℕ → ℝ)
    (hf : ∀n,N≤n → f n=0) (x : ResidueSpace p) :
    intervalLift p a L Q f x=(N:ℝ)/L*actualTruncatedLift p N Q (intervalInput a L f) x := by
  simp only [intervalLift,intervalPiece_global p N a L hN f hf,actualTruncatedLift,LiftAnalysis.SquareDifference.truncatedLift,mul_sum]

lemma intervalPiece_moment (a L : ℕ) (f : ℕ → ℝ) (s : Finset (Finset J)) (r : ℕ) :
    (𝔼 x,(∑U∈s,intervalPiece p a L f U x)^r)=
      𝔼 x,(∑U∈s,actualLiftPiece p L (fun n => f (a+n)) U x)^r := by
  simp only [intervalPiece_shift]
  exact Fintype.expect_equiv (Equiv.subRight (fun j => (a:ZMod (p j)))) _ _ (fun _ => rfl)

lemma blockPiece_decomposition {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)] (N K L : ℕ) (hN : 0<N) (hL : 0<L) (hcover : N≤K*L)
    (f : ℕ → ℝ) (hf : ∀n,N≤n → f n=0) (U : Finset J) (x : ResidueSpace p) :
    actualLiftPiece p N f U x=(L:ℝ)/N*∑i∈range K,intervalPiece p (L*i) L f U x := by
  have hs := sum_subset (range_mono hcover) (f:=fun n => f n*exactGate p U (x-fun j =>(n:ZMod (p j))))
    (fun n hn hni => by rw [hf n (by simpa only [mem_range,not_lt] using hni),zero_mul])
  rw [mul_comm K L,LiftAnalysis.SquareDifference.sum_range_blocks _ L K hL,sum_comm] at hs
  unfold actualLiftPiece LiftAnalysis.SquareDifference.liftPiece intervalPiece
  change (N:ℝ)⁻¹*(∑n∈range N,f n*exactGate p U (x-fun j => (n:ZMod (p j)))) = _
  rw [hs]
  rw [←mul_sum]
  have hl : (L:ℝ)≠0 := Nat.cast_ne_zero.mpr hL.ne'
  field_simp
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro t _
  rw [Nat.add_comm t (L*i)]

lemma blockLift_decomposition (N K L Q : ℕ) (hN : 0<N) (hL : 0<L) (hcover : N≤K*L)
    (f : ℕ → ℝ) (hf : ∀n,N≤n → f n=0) (x : ResidueSpace p) :
    actualTruncatedLift p N Q f x=(L:ℝ)/N*∑i∈range K,intervalLift p (L*i) L Q f x := by
  change (∑U∈liftSupportFamily p Q,actualLiftPiece p N f U x)=_
  unfold intervalLift
  simp_rw [blockPiece_decomposition p N K L hN hL hcover f hf]
  rw [←mul_sum,sum_comm]

end Interval

lemma uniform_interval_moments (ε : ℝ) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀{J : Type} [Fintype J] [DecidableEq J] (p : J → ℕ)
      [∀j,Fact (p j).Prime],Function.Injective p →
      ∀(a L Q N : ℕ),LiftSizeConditions L Q → Q≤N →
      ∀(f : ℕ → ℝ) (M : ℝ),0≤M → (∀n,|f n|≤M) →
      ∀s,s⊆liftSupportFamily p Q → ∀r,r=1 ∨ r+1=Fintype.card TupleVertex →
      (𝔼 x,(∑U∈s,intervalPiece p a L f U x)^(2*r))≤(C*M*(N:ℝ)^ε)^(2*r) := by
  obtain ⟨C,hC,hb⟩ := uniform_partial_lift_moments ε hε
  refine ⟨C,hC,?_⟩
  intro J _ _ p _ hinj a L Q N hs hQN f M hM hf s hsub r hr
  rw [intervalPiece_moment]
  exact hb p hinj L Q N hs hQN _ M hM (fun _ _ => hf _) s hsub r hr

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.IntervalCounting. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace LiftAnalysis

namespace SquareDifference

open Finset

section SupportCounting

variable {J : Type*} [instFintypeJ : Fintype J] [instDecidableEqJ : DecidableEq J] (p : J → ℕ)
  [∀j,Fact (p j).Prime] (hinj : Function.Injective p)

include hinj

omit hinj in
lemma primeProduct_injective {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))]
    (hinj : Function.Injective p) : Function.Injective (fun U : Finset J => ∏j∈U,p j) := by
  intro U W he
  dsimp only at he
  apply subset_antisymm
  all_goals intro j hj
  · have hjd : p j∣∏i∈W,p i := by rw [←he]; exact dvd_prod_of_mem p hj
    obtain ⟨i,hi,hji⟩ := ((Fact.out : (p j).Prime).prime.dvd_finsetProd_iff p).mp hjd
    have heq : p j=p i := ((Fact.out : (p i).Prime).eq_one_or_self_of_dvd (p j) hji).resolve_left
      (Fact.out : (p j).Prime).ne_one
    simpa only [hinj heq] using hi
  · have hjd : p j∣∏i∈U,p i := by rw [he]; exact dvd_prod_of_mem p hj
    obtain ⟨i,hi,hji⟩ := ((Fact.out : (p j).Prime).prime.dvd_finsetProd_iff p).mp hjd
    have heq : p j=p i := ((Fact.out : (p i).Prime).eq_one_or_self_of_dvd (p j) hji).resolve_left
      (Fact.out : (p j).Prime).ne_one
    simpa only [hinj heq] using hi

lemma supportFamily_card_le (Q : ℕ) : (supportFamily p Q).card≤Q := by
  calc
    _ ≤ (Icc 1 Q).card := card_le_card_of_injOn (fun U => ∏j∈U,p j)
      (fun U hU => mem_Icc.mpr ⟨primeProduct_pos p U,(mem_filter.mp hU).2⟩)
      (primeProduct_injective p hinj).injOn
    _ ≤ Q := by simp

omit hinj in
lemma liftPiece_sup {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))]
    (_ : Function.Injective p) (L : ℕ) (f : ℕ → ℝ) (M : ℝ) (hM : 0≤M)
    (hf : ∀n<L,|f n|≤M) (U : Finset J) (x : ResidueSpace p) :
    |liftPiece p L f U x|≤M*(∏j∈U,p j : ℝ) := by
  unfold liftPiece
  rw [abs_mul,abs_inv,abs_of_nonneg (Nat.cast_nonneg L)]
  by_cases hL : L=0
  · rw [hL,Nat.cast_zero,inv_zero,zero_mul]; positivity
  have hg (z : ResidueSpace p) : |exactGate p U z|≤(∏j∈U,p j : ℝ) := by
    rw [exactGate,abs_prod]
    apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro j hj
    unfold residueGate
    split_ifs
    · have hjp : (1:ℝ)≤p j := by exact_mod_cast (Fact.out : (p j).Prime).one_lt.le
      rw [abs_of_nonneg (sub_nonneg.mpr hjp)]
      linarith
    · simpa only [zero_sub,abs_neg,abs_one] using (show (1:ℝ)≤p j by exact_mod_cast (Fact.out : (p j).Prime).one_lt.le)
  have hs : |∑n∈range L,f n*exactGate p U (x-fun j => (n:ZMod (p j)))|≤
      (L:ℝ)*(M*(∏j∈U,p j : ℝ)) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (sum_le_sum (fun n hn => ?_))
    · rw [sum_const,card_range,nsmul_eq_mul]
    · rw [abs_mul]
      exact mul_le_mul (hf n (mem_range.mp hn)) (hg _) (abs_nonneg _) hM
  exact le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) (by
    rw [←mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hL),one_mul])

end SupportCounting

end SquareDifference

end LiftAnalysis

namespace SquareDifference

open LiftTheory.SquareDifference

section Counting

variable {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]

lemma liftSupportFamily_card_le (hinj : Function.Injective p) (Q : ℕ) : (liftSupportFamily p Q).card≤Q :=
  LiftAnalysis.SquareDifference.supportFamily_card_le p hinj Q

lemma intervalPiece_sup (hinj : Function.Injective p) (a L : ℕ) (f : ℕ → ℝ) (M : ℝ) (hM : 0≤M)
    (hf : ∀n,|f n|≤M) (U : Finset J) (x : ResidueSpace p) :
    |intervalPiece p a L f U x|≤M*(∏j∈U,p j:ℝ) := by
  rw [intervalPiece_shift]
  exact LiftAnalysis.SquareDifference.liftPiece_sup p hinj L _ M hM (fun n _ => hf _) U _

end Counting

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.OutsideFourier. -/

namespace OAI

section

open Finset

open scoped BigOperators ComplexConjugate

namespace SquareDifference.PairBridge

open LiftTheory.SquareDifference

section Outside

variable {J : Type*} [instFintypeJ : Fintype J] [DecidableEq J] (p : J → ℕ) [instNeZeropj : ∀j,NeZero (p j)] (B : Finset J)

def outsideExtend (a : ResidueSpace (OutsideModulus p B)) : ResidueSpace p :=
  fun j => if hj : j∈B then 0 else a ⟨j,hj⟩

lemma outsideExtend_neg {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)]
    (B : Finset J) (a : ResidueSpace (OutsideModulus p B)) :
    outsideExtend p B (-a)= -(outsideExtend p B a) := by
  funext j
  simp only [outsideExtend, Pi.neg_apply]
  split_ifs <;> simp

lemma outsideExtend_disjoint {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)]
    (B : Finset J) (a : ResidueSpace (OutsideModulus p B)) :
    Disjoint (primeSupport p (outsideExtend p B a)) B := by
  apply disjoint_left.mpr
  intro j hj hB
  simp [primeSupport,outsideExtend,hB] at hj

lemma outsideExtend_char (a : ResidueSpace (OutsideModulus p B)) (x : ResidueSpace p) :
    prodChar p (outsideExtend p B a) x=prodChar (OutsideModulus p B) a (outsideCoordinate p B x) := by
  rw [prodChar_split p B]
  have ho : outsideCoordinate p B (outsideExtend p B a)=a := by
    funext j
    simp only [outsideCoordinate,outsideExtend,j.property,dite_false]
  have hr : rootCharacter p B (outsideExtend p B a) x=1 := by
    apply prod_eq_one
    intro j hj
    simp only [outsideExtend,hj,dite_true,zero_mul,AddChar.map_zero_eq_one]
  rw [hr,ho,one_mul]

lemma outsideExtend_denominator {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)]
    (B : Finset J) (a : ResidueSpace (OutsideModulus p B)) :
    supportDenominator p (outsideExtend p B a)=supportDenominator (OutsideModulus p B) a := by
  unfold supportDenominator primeSupport
  rw [prod_filter]
  have he : (∏j,if outsideExtend p B a j≠0 then p j else 1)=
      ∏j∈Bᶜ,if outsideExtend p B a j≠0 then p j else 1 := by
    symm
    apply prod_subset (subset_univ _)
    intro j _ hj
    have hB : j∈B := by simpa using hj
    simp [outsideExtend,hB]
  rw [he,prod_filter]
  rw [prod_subtype Bᶜ (fun j => mem_compl) (fun j => if outsideExtend p B a j≠0 then p j else 1)]
  apply prod_congr rfl
  intro j _
  simp only [outsideExtend,j.property,dite_false,OutsideModulus]

lemma expect_outside {E : Type*} [AddCommMonoid E] [Module ℚ≥0 E]
    (f : ResidueSpace (OutsideModulus p B) → E) :
    (𝔼 x : ResidueSpace p,f (outsideCoordinate p B x))=𝔼 y,f y := by
  let e := Equiv.piEquivPiSubtypeProd (fun j : J => j∈B) (fun j => ZMod (p j))
  rw [Fintype.expect_equiv e (fun x => f (outsideCoordinate p B x)) (fun x => f x.2) (fun _ => rfl)]
  rw [←univ_product_univ,expect_product]
  simp only [Fintype.expect_const]

noncomputable def assembleOutside (z : ResidueSpace p) (x : ResidueSpace (OutsideModulus p B)) : ResidueSpace p :=
  fun j => if hj : j∈B then z j else x ⟨j,hj⟩

lemma assembleOutside_freeze {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)]
    (B : Finset J) (z x : ResidueSpace p) :
    assembleOutside p B z (outsideCoordinate p B x)=freezeCoordinates B z x := by
  funext j
  simp only [assembleOutside,outsideCoordinate,freezeCoordinates]
  split_ifs <;> rfl

lemma frozenFourier_outside (F : ResidueSpace p → ℂ) (z : ResidueSpace p)
    (a : ResidueSpace (OutsideModulus p B)) :
    residueFourier p (fun x => F (freezeCoordinates B z x)) (outsideExtend p B a)=
      residueFourier (OutsideModulus p B) (fun x => F (assembleOutside p B z x)) a := by
  simp only [residueFourier,outsideExtend_char]
  rw [←expect_outside p B (fun x => F (assembleOutside p B z x)*conj (prodChar (OutsideModulus p B) a x))]
  simp only [assembleOutside_freeze]

lemma sequenceCoeff_outside (L : ℕ) (f : ℕ → ℝ) (a : ResidueSpace (OutsideModulus p B)) :
    sequenceCoeff p L f (outsideExtend p B a)=sequenceCoeff (OutsideModulus p B) L f a := by
  simp only [sequenceCoeff,outsideExtend_char]
  rfl

lemma actual_frozen_outside_coefficient (L Q H : ℕ) (f : ℕ → ℝ)
    (hHQ : H*(∏j∈B,p j)≤Q) (z : ResidueSpace p) (a : ResidueSpace (OutsideModulus p B))
    (ha : supportDenominator (OutsideModulus p B) a≤H) :
    residueFourier (OutsideModulus p B)
      (fun x => (actualTruncatedLift p L Q f (assembleOutside p B z x):ℂ)) a=
      sequenceCoeff (OutsideModulus p B) L (gatedSequence p B z f) a := by
  rw [←frozenFourier_outside p B (fun x => (actualTruncatedLift p L Q f x:ℂ)) z a, frozen_lift_fiber_fourier p L Q H f B hHQ z _
    (by rwa [outsideExtend_denominator]) (outsideExtend_disjoint p B a),sequenceCoeff_outside]

lemma outside_fiber_second_moment (F : ResidueSpace p → ℝ) (z : ResidueSpace p) :
    (𝔼 x,F (assembleOutside p B z x)^2)≤(∏j∈B,p j:ℝ)*(𝔼 x,F x^2) := by
  have h := expect_freeze_le (fun x => F x^2) (fun _ => sq_nonneg _) B z
  rw [←expect_outside p B (fun x => F (assembleOutside p B z x)^2)]
  simpa only [assembleOutside_freeze,ZMod.card] using h

end Outside

end SquareDifference.PairBridge

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.TensorLaw. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open Finset

section TensorExpansion

variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  {X : J → Type*} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
  (L E : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)

noncomputable def mixedTensorLaw (B : Finset J) : ((V → ∀j,X j) → ℝ) →ₗ[ℝ] ℝ :=
  tensorLaw (fun j => if j∈B then E j else L j)

lemma mixedTensorLaw_empty : mixedTensorLaw L E ∅=tensorLaw L := by
  simp only [mixedTensorLaw,Finset.notMem_empty,ite_false]

lemma mixedTensorLaw_nonneg (hL : ∀j F,(∀z,0≤F z) → 0≤L j F)
    (hE : ∀j F,(∀z,0≤F z) → 0≤E j F) (B : Finset J) (F : (V → ∀j,X j) → ℝ)
    (hF : ∀z,0≤F z) : 0 ≤ mixedTensorLaw L E B F := by
  apply tensorLaw_nonneg _ _ F hF
  intro j G hG
  split_ifs
  · exact hE j G hG
  · exact hL j G hG

lemma mixedTensorLaw_mass (hL : ∀j,L j (fun _ => 1)=1) (B : Finset J) :
    mixedTensorLaw L E B (fun _ => 1)=∏j∈B,E j (fun _ => 1) := by
  have hh := tensorLaw_fubini (fun j => if j∈B then E j else L j) (fun _ _ => 1)
  have he (j : J) : (if j∈B then E j else L j) (fun _ => 1)=if j∈B then E j (fun _ => 1) else 1 := by
    by_cases hj : j∈B <;> simp only [hj,ite_true,ite_false,hL]
  simpa only [prod_const_one,he,prod_ite_mem,univ_inter,mixedTensorLaw] using hh

lemma tensorLaw_scalar (c : J → ℝ) (F : (V → ∀j,X j) → ℝ) :
    tensorLaw (fun j => c j • L j) F=(∏j,c j)*tensorLaw L F := by
  change (∑z : ∀j,V → X j,(∏j,lawDensity (c j • L j) (z j))*F (fun v j => z j v))=_
  simp only [lawDensity,LinearMap.smul_apply,smul_eq_mul,prod_mul_distrib,mul_assoc,←mul_sum]
  rfl

lemma tensorLaw_sub_expansion (F : (V → ∀j,X j) → ℝ) :
    tensorLaw (fun j => L j-E j) F=
      ∑B : Finset J,(-1:ℝ)^B.card*mixedTensorLaw L E B F := by
  change (∑z : ∀j,V → X j,(∏j,lawDensity (L j-E j) (z j))*F (fun v j => z j v))=_
  simp only [lawDensity,LinearMap.sub_apply]
  simp_rw [prod_sub]
  simp only [powerset_univ,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  change (∑x : ∀j,V → X j,_) = (-1:ℝ)^B.card*(∑x : ∀j,V → X j,_)
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  have he : (∏j,lawDensity (if j∈B then E j else L j) (z j))=
      (∏j∈univ\B,lawDensity (L j) (z j))*(∏j∈B,lawDensity (E j) (z j)) := by
    rw [←prod_mul_prod_compl B (fun j => lawDensity (if j∈B then E j else L j) (z j))]
    have h₁ : (∏j∈B,lawDensity (if j∈B then E j else L j) (z j))=∏j∈B,lawDensity (E j) (z j) := by
      apply prod_congr rfl
      intro j hj
      rw [ite_eq_left hj]
    have h₂ : (∏j∈Bᶜ,lawDensity (if j∈B then E j else L j) (z j))=∏j∈Bᶜ,lawDensity (L j) (z j) := by
      apply prod_congr rfl
      intro j hj
      rw [ite_eq_right (mem_compl.mp hj)]
    rw [h₁,h₂,mul_comm]
    rfl
  change (-1:ℝ)^B.card*(_)*(_)*_=(-1:ℝ)^B.card*((∏j,lawDensity (if j∈B then E j else L j) (z j))*_)
  rw [he]
  simp only [lawDensity]
  ring

lemma tensorLaw_exceptional_bound (_ : ∀j,L j (fun _ => 1)=1)
    (G : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (eta : J → ℝ)
    (heta : ∀j,eta j∈Set.Icc (0:ℝ) 1)
    (hdec : ∀j,L j-E j=(1-eta j) • G j)
    (F : (V → ∀j,X j) → ℝ) :
    |tensorLaw L F|≤|tensorLaw G F|+
      ∑B∈(univ : Finset (Finset J)).erase ∅,|mixedTensorLaw L E B F| := by
  have he := tensorLaw_sub_expansion L E F
  simp_rw [hdec] at he
  rw [tensorLaw_scalar] at he
  rw [←sum_erase_add _ _ (mem_univ (∅ : Finset J))] at he
  simp only [card_empty,pow_zero,one_mul,mixedTensorLaw_empty] at he
  have hc : 0≤∏j,(1-eta j) := prod_nonneg (fun j _ => sub_nonneg.mpr (heta j).2)
  have hc' : (∏j,(1-eta j))≤1 := prod_le_one₀ (fun j _ => sub_nonneg.mpr (heta j).2)
    (fun j _ => sub_le_self _ (heta j).1)
  have ha : |(∏j,(1-eta j))*tensorLaw G F|≤|tensorLaw G F| := by
    rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_of_le_one_left (abs_nonneg _) hc'
  have hb : |∑B∈(univ : Finset (Finset J)).erase ∅,(-1:ℝ)^B.card*mixedTensorLaw L E B F|≤
      ∑B∈(univ : Finset (Finset J)).erase ∅,|mixedTensorLaw L E B F| := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum (fun B _ => by simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,le_refl])
  have he' : tensorLaw L F=(∏j,(1-eta j))*tensorLaw G F-
      ∑B∈(univ : Finset (Finset J)).erase ∅,(-1:ℝ)^B.card*mixedTensorLaw L E B F := by linarith
  rw [he']
  exact (abs_sub _ _).trans (add_le_add ha hb)

end TensorExpansion

end SquareDifference

namespace SquareDifference

open Finset

section TensorFreeze

variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  {X : J → Type*} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
  (M L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)

noncomputable def frozenTensorLaw (B : Finset J) : ((V → ∀j,X j) → ℝ) →ₗ[ℝ] ℝ where
  toFun F := tensorLaw M (fun z => tensorLaw L (fun x => F (fun v j => if j∈B then z v j else x v j)))
  map_add' F G := by
    simp only [Pi.add_apply]
    simp only [←Pi.add_def,map_add]
  map_smul' c F := by
    simp only [Pi.smul_apply,←Pi.smul_def,map_smul,RingHom.id_apply]

lemma tensorLaw_freeze (B : Finset J) (hL : ∀j,L j (fun _ => 1)=1)
    (hML : ∀j,j∉B → M j=L j) (F : (V → ∀j,X j) → ℝ) :
    tensorLaw M (fun z => tensorLaw L (fun x => F (fun v j => if j∈B then z v j else x v j)))=tensorLaw M F := by
  have hd (y : V → ∀j,X j) : lawDensity (frozenTensorLaw M L B) y=lawDensity (tensorLaw M) y := by
    change tensorLaw M (fun z => tensorLaw L (fun x => if (fun v j => if j∈B then z v j else x v j)=y then 1 else 0))=_
    have hind (z x : V → ∀j,X j) :
        (if (fun v j => if j∈B then z v j else x v j)=y then (1:ℝ) else 0)=
        ∏j,if j∈B then (if (fun v => z v j)=(fun v => y v j) then 1 else 0)
          else (if (fun v => x v j)=(fun v => y v j) then 1 else 0) := by
      have he : (fun v j => if j∈B then z v j else x v j)=y ↔
          ∀j,(if j∈B then (fun v => z v j) else (fun v => x v j))=(fun v => y v j) := by
        constructor
        · intro h j; funext v; simpa only [ite_apply] using congrFun (congrFun h v) j
        · intro h; funext v j; simpa only [ite_apply] using congrFun (h j) v
      simp only [he]
      rw [←prod_indicator_forall]
      apply prod_congr rfl
      intro j _
      split_ifs <;> rfl
    simp_rw [hind]
    have hi (z : V → ∀j,X j) :
        tensorLaw L (fun x => ∏j,if j∈B then (if (fun v => z v j)=(fun v => y v j) then 1 else 0)
          else (if (fun v => x v j)=(fun v => y v j) then 1 else 0))=
        ∏j,if j∈B then (if (fun v => z v j)=(fun v => y v j) then 1 else 0)
          else lawDensity (L j) (fun v => y v j) := by
      rw [tensorLaw_fubini L (fun j w => if j∈B then (if (fun v => z v j)=(fun v => y v j) then 1 else 0)
        else (if w=(fun v => y v j) then 1 else 0))]
      apply prod_congr rfl
      intro j _
      by_cases hj : j∈B
      · simp only [hj,ite_true]
        by_cases hz : (fun v => z v j)=(fun v => y v j)
        · simp only [hz,ite_true,hL]
        · simp only [hz,ite_false]
          exact (L j).map_zero
      · simp only [hj,ite_false,lawDensity]
    simp_rw [hi]
    rw [tensorLaw_fubini M (fun j w => if j∈B then (if w=(fun v => y v j) then 1 else 0)
      else lawDensity (L j) (fun v => y v j)),tensorLaw_density]
    apply prod_congr rfl
    intro j _
    by_cases hj : j∈B
    · simp only [hj,ite_true,lawDensity]
    · simp only [hj,ite_false,hML j hj]
      simpa only [Pi.smul_def,smul_eq_mul,mul_one,hL] using
        (L j).map_smul (lawDensity (L j) (fun v => y v j)) (fun _ => (1:ℝ))
  change frozenTensorLaw M L B F=tensorLaw M F
  rw [linearFunctional_density (frozenTensorLaw M L B),linearFunctional_density (tensorLaw M)]
  exact sum_congr rfl (fun y _ => congrArg (fun t => t*F y) (hd y))

end TensorFreeze

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.TensorPair. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

section TensorPair

variable {J V : Type*} [Fintype J] [instDecidableEqJ : DecidableEq J] [Fintype V] [DecidableEq V]
  {X Ω : J → Type*} [instFintypeXj : ∀j,Fintype (X j)] [∀j,DecidableEq (X j)] [∀j,Fintype (Ω j)]
  (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (u v : V)
  (a b : ∀j,Ω j → X j)

noncomputable def pairPush : (((∀j,X j) × (∀j,X j)) → ℝ) →ₗ[ℝ] ℝ where
  toFun F := tensorLaw L (fun z => F (z u,z v))
  map_add' F G := by simp only [Pi.add_apply,←Pi.add_def,map_add]
  map_smul' c F := by simp only [Pi.smul_apply,←Pi.smul_def,map_smul,RingHom.id_apply]

noncomputable def pairSample : (((∀j,X j) × (∀j,X j)) → ℝ) →ₗ[ℝ] ℝ where
  toFun F := 𝔼 w : ∀j,Ω j,F (fun j => a j (w j),fun j => b j (w j))
  map_add' F G := by simp only [Pi.add_apply,expect_add_distrib]
  map_smul' c F := by simp only [Pi.smul_apply,smul_eq_mul,mul_expect,RingHom.id_apply]

lemma pair_indicator_pi {J : Type*}
    [Fintype J]
    [DecidableEq J]
    {X : J → Type*}
    [(j : J) → Fintype (X j)]
    [(j : J) → DecidableEq (X j)] (x y r s : ∀j,X j) :
    (if (x,y)=(r,s) then (1:ℝ) else 0)=∏j,if (x j,y j)=(r j,s j) then 1 else 0 := by
  rw [prod_indicator_forall]
  congr 1
  apply propext
  constructor
  · intro h; cases h; simp
  · intro h
    apply Prod.ext
    · funext j; exact congrArg Prod.fst (h j)
    · funext j; exact congrArg Prod.snd (h j)

lemma tensorLaw_pair_sampling
    (hloc : ∀j (F : X j → X j → ℝ),L j (fun z => F (z u) (z v))=𝔼 w,F (a j w) (b j w))
    (F : (∀j,X j) → (∀j,X j) → ℝ) :
    tensorLaw L (fun z => F (z u) (z v))=
      𝔼 w : ∀j,Ω j,F (fun j => a j (w j)) (fun j => b j (w j)) := by
  have hd (y : (∀j,X j) × (∀j,X j)) :
      lawDensity (pairPush L u v) y=lawDensity (pairSample a b) y := by
    rcases y with ⟨r,s⟩
    change tensorLaw L (fun z => if (z u,z v)=(r,s) then (1:ℝ) else 0)=
      𝔼 w : ∀j,Ω j,if ((fun j => a j (w j)),(fun j => b j (w j)))=(r,s) then 1 else 0
    simp_rw [pair_indicator_pi]
    rw [tensorLaw_fubini L (fun j z => if (z u,z v)=(r j,s j) then 1 else 0)]
    rw [expect_prod_pi (fun j w => if (a j w,b j w)=(r j,s j) then (1:ℝ) else 0)]
    apply prod_congr rfl
    intro j _
    exact hloc j (fun x y => if (x,y)=(r j,s j) then 1 else 0)
  change pairPush L u v (fun z => F z.1 z.2)=pairSample a b (fun z => F z.1 z.2)
  rw [linearFunctional_density,linearFunctional_density]
  exact sum_congr rfl (fun y _ => congrArg (fun t => t*F y.1 y.2) (hd y))

end TensorPair

section PiProduct

variable {J : Type*} [Fintype J] [DecidableEq J] {X Y : J → Type*}
  [∀j,Fintype (X j)] [∀j,Fintype (Y j)]

def piProductEquiv : (∀j,X j × Y j) ≃ (∀j,X j) × (∀j,Y j) where
  toFun z := (fun j => (z j).1,fun j => (z j).2)
  invFun z j := (z.1 j,z.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

lemma expect_pi_product (F : (∀j,X j) → (∀j,Y j) → ℝ) :
    (𝔼 w : ∀j,X j × Y j,F (fun j => (w j).1) (fun j => (w j).2))=𝔼 x,𝔼 y,F x y := by
  rw [Fintype.expect_equiv piProductEquiv (fun w => F (fun j => (w j).1) (fun j => (w j).2)) (fun w => F w.1 w.2) (fun _ => rfl)]
  rw [←univ_product_univ,expect_product]

end PiProduct

lemma tensorLaw_pair_product_sampling {J V : Type*} [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] {X Y : J → Type*} [∀j,Fintype (X j)]
    [∀j,DecidableEq (X j)] [∀j,Fintype (Y j)]
    (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (u v : V) (t : ∀j,Y j → X j → X j)
    (hloc : ∀j (G : X j → X j → ℝ),L j (fun z => G (z u) (z v))=
      𝔼 w : Y j × X j,G w.2 (t j w.1 w.2))
    (F : (∀j,X j) → (∀j,X j) → ℝ) :
    tensorLaw L (fun z => F (z u) (z v))=
      𝔼 w : ∀j,Y j,𝔼 x,F x (fun j => t j (w j) (x j)) := by
  exact (tensorLaw_pair_sampling L u v (fun j (w : Y j × X j) => w.2)
    (fun j (w : Y j × X j) => t j w.1 w.2) hloc F).trans
      (expect_pi_product (fun w x => F x (fun j => t j (w j) (x j))))

lemma tupleGoodLaw_pair_product {p : ℕ} [Fact p.Prime]
    (hp : tupleMassThreshold ≤ (p:ℝ)) (k : ℕ) (G : ZMod p → ZMod p → ℝ) :
    tupleGoodLaw (fun z => G (z (cycleVertex k)) (z (cycleVertex (k+1))))=
      𝔼 w : (ZMod p)ˣ × ZMod p,G w.2 (w.2+(w.1:ZMod p)^2) := by
  rw [tupleGoodLaw_pair hp,squarePairAverage,←univ_product_univ,expect_product]

lemma tensorLaw_squarePair_sampling {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
    (p : J → ℕ) [∀j,Fact (p j).Prime]
    (L : ∀j,((V → ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ) (u v : V)
    (hloc : ∀j (G : ZMod (p j) → ZMod (p j) → ℝ),L j
      (fun z => G (z u) (z v))=𝔼 w : (ZMod (p j))ˣ × ZMod (p j),G w.2 (w.2+(w.1:ZMod (p j))^2))
    (F : (∀j,ZMod (p j)) → (∀j,ZMod (p j)) → ℝ) :
    tensorLaw L (fun z => F (z u) (z v))=
      𝔼 w : ∀j,(ZMod (p j))ˣ × ZMod (p j),
        F (fun j => (w j).2) (fun j => (w j).2+((w j).1:ZMod (p j))^2) := by
  exact tensorLaw_pair_sampling (X:=fun j => ZMod (p j))
    (Ω:=fun j => (ZMod (p j))ˣ × ZMod (p j)) L u v
    (fun j (w : (ZMod (p j))ˣ × ZMod (p j)) => w.2)
    (fun j (w : (ZMod (p j))ˣ × ZMod (p j)) => w.2+(w.1:ZMod (p j))^2) hloc F

lemma tensorGood_pair [Fintype TupleVertex] [DecidableEq TupleVertex] {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → ℕ) [∀j,Fact (p j).Prime] (hp : ∀j,tupleMassThreshold ≤ (p j:ℝ))
    (k : ℕ) (F : (∀j,ZMod (p j)) → (∀j,ZMod (p j)) → ℝ) :
    tensorLaw (fun j => tupleGoodLaw (p:=p j))
      (fun z => F (z (cycleVertex k)) (z (cycleVertex (k+1))))=
      𝔼 w : ∀j,(ZMod (p j))ˣ,𝔼 x : ∀j,ZMod (p j),F x (fun j => x j+(w j:ZMod (p j))^2) := by
  calc
    _ = 𝔼 w : ∀j,(ZMod (p j))ˣ × ZMod (p j),
        F (fun j => (w j).2) (fun j => (w j).2+((w j).1:ZMod (p j))^2) := by
      apply tensorLaw_squarePair_sampling p (fun j => tupleGoodLaw (p:=p j))
        (cycleVertex k) (cycleVertex (k+1))
      intro j G
      exact tupleGoodLaw_pair_product (hp j) k G
    _ = _ := expect_pi_product (fun (w : ∀j,(ZMod (p j))ˣ) (x : ∀j,ZMod (p j)) =>
      F x (fun j => x j+(w j:ZMod (p j))^2))

lemma expect_restrict_compl {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀j,Fintype (X j)] [∀j,Nonempty (X j)] (B : Finset J)
    {E : Type*} [AddCommMonoid E] [Module ℚ≥0 E]
    (F : (∀j : {j : J // j∉B},X j.val) → E) :
    (𝔼 x : ∀j,X j,F (fun j => x j.val))=𝔼 x,F x := by
  let e := Equiv.piEquivPiSubtypeProd (fun j : J => j∈B) X
  rw [Fintype.expect_equiv e (fun x => F (fun j => x j.val)) (fun x => F x.2) (fun _ => rfl)]
  rw [←univ_product_univ,expect_product]
  simp only [Fintype.expect_const]

section FrozenPair

variable [Fintype TupleVertex] [DecidableEq TupleVertex]

open LiftTheory.SquareDifference PairBridge

variable {J : Type*} [Fintype J] [DecidableEq J]
  (p : J → ℕ) [∀j,Fact (p j).Prime] (hp : ∀j,tupleMassThreshold ≤ (p j:ℝ))

include hp in
lemma tensorGood_frozen_pair (k : ℕ) (B : Finset J) (r s : ResidueSpace p)
    (F G : ResidueSpace p → ℝ) :
    (tensorLaw (fun j => tupleGoodLaw (p:=p j)) (fun z =>
      F (freezeCoordinates B r (z (cycleVertex k)))*
      G (freezeCoordinates B s (z (cycleVertex (k+1))))):ℂ)=
      squarePairForm (OutsideModulus p B)
        (fun x => (F (assembleOutside p B r x):ℂ))
        (fun x => (G (assembleOutside p B s x):ℂ)) := by
  rw [tensorGood_pair p hp k (fun x y => F (freezeCoordinates B r x)*G (freezeCoordinates B s y))]
  have he (w : ∀j,(ZMod (p j))ˣ) (x : ResidueSpace p) :
      freezeCoordinates B s (fun j => x j+(w j:ZMod (p j))^2)=
        assembleOutside p B s ((outsideCoordinate p B x)+(fun j : {j : J // j∉B} => (w j.val:ZMod (p j.val))^2)) := by
    funext j
    simp only [freezeCoordinates,assembleOutside,Pi.add_apply,outsideCoordinate]
    split_ifs <;> rfl
  simp_rw [←assembleOutside_freeze p B r,he]
  have hbase (w : ∀j,(ZMod (p j))ˣ) := expect_outside p B
    (fun x => F (assembleOutside p B r x)*G (assembleOutside p B s (x+(fun j : {j : J // j∉B} => (w j.val:ZMod (p j.val))^2))))
  simp_rw [hbase]
  rw [expect_restrict_compl (X:=fun j => (ZMod (p j))ˣ) B
    (fun w => 𝔼 x,F (assembleOutside p B r x)*G (assembleOutside p B s (x+(fun j => (w j:ZMod (p j.val))^2))))]
  simp only [squarePairForm,expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,Complex.ofReal_mul]

end FrozenPair

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.LocalizedPair. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

lemma positiveLaw_density_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (hL : ∀F,(∀z,0≤F z) → 0≤L F) (z : Ω) :
    0≤lawDensity L z := hL _ (fun x => by split_ifs <;> norm_num)

lemma positiveLaw_bound_on_support {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (hL : ∀F,(∀z,0≤F z) → 0≤L F)
    (F : Ω → ℝ) (C : ℝ) (hF : ∀z,lawDensity L z≠0 → |F z|≤C) :
    |L F|≤C*L (fun _ => 1) := by
  rw [linearFunctional_density L F,linearFunctional_density L (fun _ => 1)]
  calc
    _ ≤ ∑z,|lawDensity L z*F z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑z,lawDensity L z*C := by
      apply sum_le_sum
      intro z _
      by_cases hz : lawDensity L z=0
      · simp only [hz,zero_mul,abs_zero,le_refl]
      · rw [abs_mul,abs_of_nonneg (positiveLaw_density_nonneg L hL z)]
        exact mul_le_mul_of_nonneg_left (hF z hz) (positiveLaw_density_nonneg L hL z)
    _ = _ := by simp only [mul_one,mul_sum,lawDensity]; apply sum_congr rfl; intros; ring

lemma positiveLaw_density_pair_support {Ω A : Type*} [Fintype Ω] [DecidableEq Ω]
    (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (hL : ∀F,(∀z,0≤F z) → 0≤L F)
    (T : Ω → A) (P : A → Prop) [DecidablePred P]
    (hP : L (fun x => if P (T x) then 0 else 1)=0)
    (z : Ω) (hz : lawDensity L z≠0) : P (T z) := by
  by_contra hn
  have hle : lawDensity L z≤L (fun x => if P (T x) then 0 else 1) := by
    apply positiveLaw_mono L hL
    intro x
    by_cases hx : x=z
    · subst x; simp only [ite_true,hn,ite_false,le_refl]
    · simp only [hx,ite_false]; split_ifs <;> norm_num
  rw [hP] at hle
  exact hz (le_antisymm hle (positiveLaw_density_nonneg L hL z))

section Localized

variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  {X : J → Type*} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
  (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)
  (hL : ∀j F,(∀z,0≤F z) → 0≤L j F) (hm : ∀j,L j (fun _ => 1)=1)

include hL hm in
lemma tensorLaw_localized_pair (B : Finset J) (W : (V → ∀j,X j) → ℝ)
    (F G : (∀j,X j) → ℝ) (u v : V) (C E : ℝ) (hC : 0≤C) (_ : 0≤E)
    (hW : ∀(z x : V → ∀j,X j),W (fun v j => if j∈B then z v j else x v j)=W z)
    (hWC : ∀z,|W z|≤C)
    (hpair : ∀z,lawDensity (tensorLaw L) z≠0 →
      |tensorLaw L (fun x => F (fun j => if j∈B then z u j else x u j)*
        G (fun j => if j∈B then z v j else x v j))|≤E) :
    |tensorLaw L (fun z => W z*F (z u)*G (z v))|≤C*E := by
  rw [←tensorLaw_freeze L L B hm (fun _ _ => rfl)]
  have hh (z : V → ∀j,X j) :
      tensorLaw L (fun x => W (fun v j => if j∈B then z v j else x v j)*
        F (fun j => if j∈B then z u j else x u j)*G (fun j => if j∈B then z v j else x v j))=
      W z*tensorLaw L (fun x => F (fun j => if j∈B then z u j else x u j)*
        G (fun j => if j∈B then z v j else x v j)) := by
    simp_rw [hW,mul_assoc]
    exact (tensorLaw L).map_smul (W z) _
  simp_rw [hh]
  have hpos := tensorLaw_nonneg L hL
  have hmass : tensorLaw L (fun _ => 1)=1 := by
    simpa only [prod_const_one,hm] using tensorLaw_fubini L (fun _ _ => (1:ℝ))
  have hb := positiveLaw_bound_on_support (tensorLaw L) hpos
    (fun z => W z*tensorLaw L (fun x => F (fun j => if j∈B then z u j else x u j)*
      G (fun j => if j∈B then z v j else x v j))) (C*E) (by
        intro z hz
        rw [abs_mul]
        exact mul_le_mul (hWC z) (hpair z hz) (abs_nonneg _) hC)
  simpa only [hmass,mul_one] using hb

end Localized

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.GoodPairSupport. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

lemma tensorGood_density_square [Fintype TupleVertex] [DecidableEq TupleVertex]
    {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) [∀j,Fact (p j).Prime]
    (hp : ∀j,tupleMassThreshold≤(p j:ℝ)) (k : ℕ)
    (z : TupleVertex → ResidueSpace p)
    (hz : lawDensity (tensorLaw (fun j => tupleGoodLaw (p:=p j))) z≠0) :
    ∀j,z (cycleVertex (k+1)) j-z (cycleVertex k) j≠0 ∧
      IsSquare (z (cycleVertex (k+1)) j-z (cycleVertex k) j) := by
  classical
  let P : ResidueSpace p × ResidueSpace p → Prop := fun xy =>
    ∀j,xy.2 j-xy.1 j≠0 ∧ IsSquare (xy.2 j-xy.1 j)
  have hprob : tensorLaw (fun j => tupleGoodLaw (p:=p j))
      (fun z => if P (z (cycleVertex k),z (cycleVertex (k+1))) then 0 else 1)=0 := by
    rw [tensorGood_pair p hp k (fun x y => if P (x,y) then 0 else 1)]
    have hp' (w : ∀j,(ZMod (p j))ˣ) (x : ResidueSpace p) :
        P (x,fun j => x j+(w j:ZMod (p j))^2) := by
      intro j
      dsimp only
      rw [add_sub_cancel_left]
      exact ⟨pow_ne_zero _ (Units.ne_zero _),⟨(w j:ZMod (p j)),by ring⟩⟩
    simp only [hp',ite_true,Fintype.expect_const]
  exact positiveLaw_density_pair_support _
    (tensorLaw_nonneg _ (fun _ => tupleGoodLaw_nonneg))
    (fun z => (z (cycleVertex k),z (cycleVertex (k+1)))) P hprob z hz

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.GateExpansion. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

def OtherVertices {V : Type*} (u v : V) := {w : V // w≠u ∧ w≠v}

instance {V : Type*} [Fintype V] [DecidableEq V] (u v : V) : Fintype (OtherVertices u v) := inferInstanceAs (Fintype {w : V // w≠u ∧ w≠v})

instance {V : Type*} [DecidableEq V] (u v : V) : DecidableEq (OtherVertices u v) := inferInstanceAs (DecidableEq {w : V // w≠u ∧ w≠v})

lemma product_pair_split {V E : Type*} [Fintype V] [DecidableEq V] [CommMonoid E]
    (u v : V) (huv : u≠v) (f : V → E) :
    (∏w,f w)=f u*f v*∏w : OtherVertices u v,f w.val := by
  rw [←prod_mul_prod_compl {u,v} f]
  rw [prod_insert (by simpa using huv),prod_singleton]
  congr 1
  exact prod_subtype _ (fun w => by simp only [mem_compl,mem_insert,mem_singleton,not_or]) f

lemma otherVertices_card {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (huv : u≠v) :
    Fintype.card (OtherVertices u v)+2=Fintype.card V := by
  have he : Fintype.card (OtherVertices u v)=({u,v}ᶜ : Finset V).card := by
    change Fintype.card {w : V // w≠u ∧ w≠v} = _
    rw [Fintype.card_subtype]
    congr 1
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_compl,mem_insert,mem_singleton,not_or]
  rw [he,card_compl,card_insert_of_notMem (by simpa using huv),card_singleton]
  have ht : 2≤Fintype.card V := by
    have hcard := card_le_univ ({u,v} : Finset V)
    simpa [huv] using hcard
  omega

lemma multilinear_pair_expand {V X I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (L : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (u v : V) (huv : u≠v)
    (F G : X → ℝ) (f : OtherVertices u v → I → X → ℝ) :
    multilinearIntegral L (fun w => if hu : w=u then F else if hv : w=v then G else
      fun x => ∑i,f ⟨w,hu,hv⟩ i x)=
    ∑a : OtherVertices u v → I,L (fun z => F (z u)*G (z v)*∏w,f w (a w) (z w.val)) := by
  classical
  unfold multilinearIntegral
  have he (z : V → X) : (∏w,(if hu : w=u then F else if hv : w=v then G else
      fun x => ∑i,f ⟨w,hu,hv⟩ i x) (z w))=
      ∑a : OtherVertices u v → I,F (z u)*G (z v)*∏w,f w (a w) (z w.val) := by
    rw [product_pair_split u v huv]
    simp only [dite_true,Ne.symm huv,dite_false]
    have hw (w : OtherVertices u v) :
        (if hu : w.val=u then F else if hv : w.val=v then G else
          fun x => ∑i,f ⟨w.val,hu,hv⟩ i x) (z w.val)=∑i,f w i (z w.val) := by
      rcases w with ⟨w,hw⟩
      simp only [hw.1,hw.2,dite_false]
    simp_rw [hw]
    rw [Fintype.prod_sum,mul_sum]
  simp_rw [he]
  have hs : (fun z : V → X => ∑a : OtherVertices u v → I,F (z u)*G (z v)*∏w,f w (a w) (z w.val))=
      ∑a : OtherVertices u v → I,fun z : V → X => F (z u)*G (z v)*∏w,f w (a w) (z w.val) := by
    funext z
    exact (Finset.sum_apply z (univ : Finset (OtherVertices u v → I))
      (fun a z => F (z u)*G (z v)*∏w,f w (a w) (z w.val))).symm
  rw [hs,map_sum]

lemma primeProduct_union_le {J : Type*} [DecidableEq J] (p : J → ℕ)
    (hp : ∀j,1≤p j) (U W : Finset J) : (∏j∈U∪W,p j)≤(∏j∈U,p j)*(∏j∈W,p j) := by
  have hge : 1≤∏j∈U∩W,p j := one_le_prod₀ (fun j _ => hp j)
  calc
    _ ≤ (∏j∈U∪W,p j)*(∏j∈U∩W,p j) := Nat.le_mul_of_pos_right _ (by omega)
    _ = _ := prod_union_inter

lemma primeProduct_biUnion_le {J I : Type*} [DecidableEq J] (p : J → ℕ)
    (hp : ∀j,1≤p j) (s : Finset I) (U : I → Finset J) :
    (∏j∈s.biUnion U,p j)≤∏i∈s,∏j∈U i,p j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert,prod_insert hi]
    exact (primeProduct_union_le p hp _ _).trans (Nat.mul_le_mul_left _ ih)

lemma intervalPiece_depends {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → ℕ) [∀j,NeZero (p j)] (a L : ℕ) (f : ℕ → ℝ) (U : Finset J)
    (x y : ResidueSpace p) (hxy : ∀j∈U,x j=y j) : intervalPiece p a L f U x=intervalPiece p a L f U y := by
  unfold intervalPiece
  congr 1
  apply sum_congr rfl
  intro n hn
  congr 1
  unfold exactGate
  apply prod_congr rfl
  intro j hj
  simp only [Pi.sub_apply,hxy j hj]

section PieceBound

variable {J V : Type*} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  (p : J → ℕ) [∀j,Fact (p j).Prime]

lemma interval_piece_product_bound (hinj : Function.Injective p)
    (Llaw : ∀j,((V → ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀j F,(∀z,0≤F z) → 0≤Llaw j F) (hmass : ∀j,Llaw j (fun _ => 1)=1)
    (u v : V) (a : V → ℕ) (L : ℕ) (f : V → ℕ → ℝ) (M : ℝ) (hM : 0≤M)
    (hf : ∀v n,|f v n|≤M) (T : ℕ) (U : OtherVertices u v → Finset J)
    (hU : ∀w,∏j∈U w,p j≤T) (F G : ResidueSpace p → ℝ) (E : ℝ) (hE : 0≤E)
    (hpair : ∀(B : Finset J),(∏j∈B,p j)≤T^(Fintype.card (OtherVertices u v)) →
      ∀z,lawDensity (tensorLaw Llaw) z≠0 →
      |tensorLaw Llaw (fun x => F (freezeCoordinates B (z u) (x u))*
        G (freezeCoordinates B (z v) (x v)))|≤E) :
    |tensorLaw Llaw (fun z =>
      (∏w,intervalPiece p (a w.val) L (f w.val) (U w) (z w.val))*F (z u)*G (z v))|≤
      (M*T)^(Fintype.card (OtherVertices u v))*E := by
  classical
  let B := univ.biUnion U
  have hB : (∏j∈B,p j)≤T^(Fintype.card (OtherVertices u v)) := by
    apply (primeProduct_biUnion_le p (fun j => (Fact.out : (p j).Prime).one_lt.le) univ U).trans
    calc
      _ ≤ ∏w : OtherVertices u v,T := prod_le_prod (fun w _ => hU w)
      _ = _ := by simp
  apply tensorLaw_localized_pair Llaw hpos hmass B
    (fun z => ∏w,intervalPiece p (a w.val) L (f w.val) (U w) (z w.val)) F G u v
    ((M*T)^(Fintype.card (OtherVertices u v))) E (pow_nonneg (mul_nonneg hM (Nat.cast_nonneg T)) _) hE
  · intro z x
    apply prod_congr rfl
    intro w _
    apply intervalPiece_depends p
    intro j hj
    have hjB : j∈B := mem_biUnion.mpr ⟨w,mem_univ _,hj⟩
    simp only [hjB,ite_true]
  · intro z
    rw [abs_prod]
    calc
      _ ≤ ∏w : OtherVertices u v,M*T := by
        apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro w _
        apply (intervalPiece_sup p hinj (a w.val) L (f w.val) M hM (hf w.val) (U w) (z w.val)).trans
        apply mul_le_mul_of_nonneg_left _ hM
        exact_mod_cast hU w
      _ = _ := by simp
  · intro z hz
    exact hpair B hB z hz

end PieceBound

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.IntervalTruncation. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

section Truncate

variable {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) [instFactNatPrimepj : ∀j,Fact (p j).Prime]

noncomputable def retainedFamily (Q T : ℕ) (keep : Finset TupleVertex) (v : TupleVertex) : Finset (Finset J) :=
  if v∈keep then liftSupportFamily p Q else (liftSupportFamily p Q).filter (fun U => ∏j∈U,p j≤T)

lemma retainedFamily_sub {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))] (Q T : ℕ) (keep : Finset TupleVertex) (v : TupleVertex) :
    retainedFamily p Q T keep v⊆liftSupportFamily p Q := by
  unfold retainedFamily
  split_ifs
  · exact Subset.rfl
  · exact filter_subset _ _

lemma retainedFamily_tail_den {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), Fact (Nat.Prime (p j))] (Q T : ℕ) (keep : Finset TupleVertex) (v : TupleVertex)
    (U : Finset J) (hU : U∈liftSupportFamily p Q\retainedFamily p Q T keep v) : T<∏j∈U,p j := by
  have hu := mem_sdiff.mp hU
  unfold retainedFamily at hu
  split_ifs at hu with hv
  · exact False.elim (hu.2 hu.1)
  · exact lt_of_not_ge (fun h => hu.2 (mem_filter.mpr ⟨hu.1,h⟩))

noncomputable def retainedIntervalLift (a : TupleVertex → ℕ) (L Q T : ℕ) (keep : Finset TupleVertex)
    (f : TupleVertex → ℕ → ℝ) (v : TupleVertex) (x : ResidueSpace p) : ℝ :=
  ∑U∈retainedFamily p Q T keep v,intervalPiece p (a v) L (f v) U x

lemma retainedInterval_diff (a : TupleVertex → ℕ) (L Q T : ℕ) (keep : Finset TupleVertex)
    (f : TupleVertex → ℕ → ℝ) (v : TupleVertex) :
    intervalLift p (a v) L Q (f v)-retainedIntervalLift p a L Q T keep f v=
      fun x => ∑U∈liftSupportFamily p Q\retainedFamily p Q T keep v,intervalPiece p (a v) L (f v) U x := by
  funext x
  exact (eq_sub_iff_add_eq.mpr (sum_sdiff (retainedFamily_sub p Q T keep v))).symm

lemma uniform_marginal_moment {V X : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] [Fintype X] (Llaw : ((V → X) → ℝ) →ₗ[ℝ] ℝ)
    (hmar : ∀(v : V) (g : X → ℝ),Llaw (fun z => g (z v))=𝔼 x,g x)
    (F : V → X → ℝ) (R : ℝ)
    (hm : ∀v r,r+1=Fintype.card V → (𝔼 x,F v x^(2*r))≤R^(2*r))
    (v w : V) :
    Llaw (fun z => |F w (z w)|^(2*Fintype.card {w : V // w≠v}))≤
      1*R^(2*Fintype.card {w : V // w≠v}) := by
  rw [hmar w (fun x => |F w x|^(2*Fintype.card {w : V // w≠v}))]
  simp only [(even_two_mul _).pow_abs,one_mul]
  apply hm
  rw [Fintype.card_subtype_compl]
  simp only [Fintype.card_unique]
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt Fintype.card_pos)

lemma interval_tail_energy (hp : ∀j,max tupleMassThreshold tupleConditionalThreshold≤(p j:ℝ))
    (a : TupleVertex → ℕ) (L Q T : ℕ) (hT : 0<T) (keep : Finset TupleVertex)
    (f : TupleVertex → ℕ → ℝ) (R : ℝ)
    (hm : ∀v s,s⊆liftSupportFamily p Q → (𝔼 x,(∑U∈s,intervalPiece p (a v) L (f v) U x)^2)≤R^2)
    (v : TupleVertex) :
    conditionalEnergy (jointDensity (tensorLaw (fun j => tupleGoodLaw (p:=p j))) (Equiv.funSplitAt v _))
      (intervalLift p (a v) L Q (f v)-retainedIntervalLift p a L Q T keep f v)≤
      (T:ℝ)^(-(1:ℝ)/32)*(1*R^2) := by
  rw [retainedInterval_diff]
  apply (tupleGoodTensor_conductor_energy p hp v _
    (intervalPiece p (a v) L (f v)) (fun U _ => intervalPiece_exactSupport p (a v) L (f v) U)
    T (by exact_mod_cast hT) (fun U hU => by exact_mod_cast (retainedFamily_tail_den p Q T keep v U hU).le)).trans
  simpa only [one_mul] using mul_le_mul_of_nonneg_left (hm v _ sdiff_subset)
    (Real.rpow_nonneg (Nat.cast_nonneg T) (-(1:ℝ)/32))

lemma uniform_truncation_error {V X : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] [Fintype X] [Nonempty X] [DecidableEq X]
    (Llaw : ((V → X) → ℝ) →ₗ[ℝ] ℝ) (hpos : ∀F,(∀z,0≤F z) → 0≤Llaw F)
    (hmar : ∀(v : V) (g : X → ℝ),Llaw (fun z => g (z v))=𝔼 x,g x)
    (F G : V → X → ℝ) (T R : ℝ) (hT : 0<T) (hR : 0≤R)
    (henergy : ∀v,conditionalEnergy (jointDensity Llaw (Equiv.funSplitAt v X)) (F v-G v)≤T^(-(1:ℝ)/32)*(1*R^2))
    (hmF : ∀v r,r+1=Fintype.card V → (𝔼 x,F v x^(2*r))≤R^(2*r))
    (hmG : ∀v r,r+1=Fintype.card V → (𝔼 x,G v x^(2*r))≤R^(2*r)) :
    |multilinearIntegral Llaw F-multilinearIntegral Llaw G|≤
      (Fintype.card V:ℝ)*T^(-(1:ℝ)/64)*R^(Fintype.card V) := by
  have hb := multilinear_truncation_error Llaw hpos F G T 1 R hT zero_le_one hR henergy
    (fun v w => ⟨uniform_marginal_moment Llaw hmar F R hmF v w,
      uniform_marginal_moment Llaw hmar G R hmG v w⟩)
  simpa only [mul_one] using hb

lemma tensor_all_marginals {V : Type*} [Fintype V] [DecidableEq V]
    (Llaw : ∀j,((V → ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ)
    (hm : ∀j (v : V) (g : ZMod (p j) → ℝ),Llaw j (fun z => g (z v))=𝔼 x,g x) :
    ∀(v : V) (g : ResidueSpace p → ℝ),tensorLaw Llaw (fun z => g (z v))=𝔼 x,g x := by
  exact fun v g => tensorLaw_marginal Llaw v (fun j => hm j v) g

lemma tensorGood_uniform_marginal (hp : ∀j,max tupleMassThreshold tupleConditionalThreshold≤(p j:ℝ))
    (v : TupleVertex) (g : ResidueSpace p → ℝ) :
    tensorLaw (fun j => tupleGoodLaw (p:=p j)) (fun z => g (z v))=𝔼 x,g x := by
  exact tensor_all_marginals p (fun j => tupleGoodLaw (p:=p j))
    (fun j => tupleGoodLaw_marginal ((le_max_left _ _).trans (hp j))) v g

lemma interval_full_moment (a : TupleVertex → ℕ) (L Q : ℕ) (f : TupleVertex → ℕ → ℝ) (R : ℝ)
    (hm : ∀v s,s⊆liftSupportFamily p Q → ∀r,r=1 ∨ r+1=Fintype.card TupleVertex →
      (𝔼 x,(∑U∈s,intervalPiece p (a v) L (f v) U x)^(2*r))≤R^(2*r)) :
    ∀v r,r+1=Fintype.card TupleVertex → (𝔼 x,intervalLift p (a v) L Q (f v) x^(2*r))≤R^(2*r) := by
  exact fun v r hr => hm v _ Subset.rfl r (Or.inr hr)

lemma interval_retained_moment (a : TupleVertex → ℕ) (L Q T : ℕ) (keep : Finset TupleVertex)
    (f : TupleVertex → ℕ → ℝ) (R : ℝ)
    (hm : ∀v s,s⊆liftSupportFamily p Q → ∀r,r=1 ∨ r+1=Fintype.card TupleVertex →
      (𝔼 x,(∑U∈s,intervalPiece p (a v) L (f v) U x)^(2*r))≤R^(2*r)) :
    ∀v r,r+1=Fintype.card TupleVertex →
      (𝔼 x,retainedIntervalLift p a L Q T keep f v x^(2*r))≤R^(2*r) := by
  exact fun v r hr => hm v _ (retainedFamily_sub p Q T keep v) r (Or.inr hr)

lemma interval_two_moment (a : TupleVertex → ℕ) (L Q : ℕ) (f : TupleVertex → ℕ → ℝ) (R : ℝ)
    (hm : ∀v s,s⊆liftSupportFamily p Q → ∀r,r=1 ∨ r+1=Fintype.card TupleVertex →
      (𝔼 x,(∑U∈s,intervalPiece p (a v) L (f v) U x)^(2*r))≤R^(2*r)) :
    ∀v s,s⊆liftSupportFamily p Q → (𝔼 x,(∑U∈s,intervalPiece p (a v) L (f v) U x)^2)≤R^2 := by
  exact fun v s hs => hm v s hs 1 (Or.inl rfl)

lemma interval_truncation_error (hp : ∀j,max tupleMassThreshold tupleConditionalThreshold≤(p j:ℝ))
    (a : TupleVertex → ℕ) (L Q T : ℕ) (hT : 0<T) (keep : Finset TupleVertex)
    (f : TupleVertex → ℕ → ℝ) (R : ℝ) (hR : 0≤R)
    (hm : ∀v s,s⊆liftSupportFamily p Q → ∀r,r=1 ∨ r+1=Fintype.card TupleVertex →
      (𝔼 x,(∑U∈s,intervalPiece p (a v) L (f v) U x)^(2*r))≤R^(2*r)) :
    |multilinearIntegral (tensorLaw (fun j => tupleGoodLaw (p:=p j))) (fun v => intervalLift p (a v) L Q (f v))-
      multilinearIntegral (tensorLaw (fun j => tupleGoodLaw (p:=p j))) (retainedIntervalLift p a L Q T keep f)|≤
      (Fintype.card TupleVertex:ℝ)*(T:ℝ)^(-(1:ℝ)/64)*R^(Fintype.card TupleVertex) := by
  exact uniform_truncation_error (tensorLaw (fun j => tupleGoodLaw (p:=p j)))
    (tensorLaw_nonneg _ (fun _ => tupleGoodLaw_nonneg)) (tensorGood_uniform_marginal p hp)
    _ _ _ _ (by exact_mod_cast hT) hR
    (interval_tail_energy p hp a L Q T hT keep f R (interval_two_moment p a L Q f R hm))
    (interval_full_moment p a L Q f R hm) (interval_retained_moment p a L Q T keep f R hm)

end Truncate

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.SelectedPair. -/

namespace OAI

section

open Finset

open scoped BigOperators ComplexConjugate

namespace SquareDifference

open LiftTheory.SquareDifference

lemma complex_scaled_bound {D a b E : ℝ} (hD : 0 < D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (S : ℂ) (h : ‖(D:ℂ)*S‖ ≤ E) :
    ‖(a:ℂ)*(b:ℂ)*S‖ ≤ a*b/D*E := by
  have he : (a:ℂ)*(b:ℂ)*S=((a*b/D:ℝ):ℂ)*((D:ℂ)*S) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hD.ne']
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg ha hb) hD.le)]
  exact mul_le_mul_of_nonneg_left h (div_nonneg (mul_nonneg ha hb) hD.le)

lemma squarePair_bound_from_low {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → ℕ) [∀j,Fact (p j).Prime] (hp : ∀j,64 ≤ p j)
    (F G : ResidueSpace p → ℂ) (H M₁ M₂ E : ℝ) (hH : 0 < H)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF : (𝔼 x,‖F x‖^2) ≤ M₁^2) (hG : (𝔼 x,‖G x‖^2) ≤ M₂^2)
    (hlow : ‖∑a∈univ.filter (fun a => (supportDenominator p a:ℝ) ≤ H),
      residueFourier p F (-a)*residueFourier p G a*squareMultiplier p a‖ ≤ E) :
    ‖squarePairForm p F G‖ ≤ E+H^(-(1:ℝ)/3)*M₁*M₂ := by
  have ht := squarePair_tail_bound p hp F G H hH
  have hd : 0 ≤ H^(-(1:ℝ)/3) := Real.rpow_nonneg hH.le _
  have he : H^(-(2:ℝ)/3)=(H^(-(1:ℝ)/3))^2 := by
    rw [←Real.rpow_mul_natCast hH.le]
    congr 1 ; norm_num
  rw [he,mul_assoc] at ht
  have ht' := ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hF hG (expect_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
  have hb : ‖∑a∈univ.filter (fun a => H < (supportDenominator p a:ℝ)),
      residueFourier p F (-a)*residueFourier p G a*squareMultiplier p a‖ ≤ H^(-(1:ℝ)/3)*M₁*M₂ := by
    have hh : (H^(-(1:ℝ)/3))^2*(M₁^2*M₂^2)=(H^(-(1:ℝ)/3)*M₁*M₂)^2 := by ring
    rw [hh] at ht'
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hd hM₁) hM₂)).mp ht'
  rw [squarePairForm_fourier]
  have hs := sum_filter_add_sum_filter_not (s:=univ)
    (p:=fun a : ResidueSpace p => (supportDenominator p a:ℝ) ≤ H)
    (f:=fun a => residueFourier p F (-a)*residueFourier p G a*squareMultiplier p a)
  simp only [not_le] at hs
  rw [←hs]
  exact (norm_add_le _ _).trans (add_le_add hlow hb)

section KernelPair

variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → ℕ) [∀i,Fact (p i).Prime] (hinj : Function.Injective p)
  (R : Finset I) (c : ∀i,ZMod (p i))

include hinj in
lemma actual_kernel_low_pair
    (H : ℝ) (hH : 1 ≤ H) (N : ℕ) (hN : 1 ≤ N)
    (hD : (rootSquareModulus p R:ℝ) ≤ (N:ℝ)^((1:ℝ)/1000))
    (hHn : H ≤ (N:ℝ)^((1:ℝ)/1000)) (hlarge : 8 ≤ (N:ℝ)^((1:ℝ)/16))
    (hcover : ∀b : ℚ,(b.den:ℝ) ≤ (N:ℝ)^((1:ℝ)/8) →
      b.den∣∏i,primaryModulus b.den (p i))
    (hcover' : ∀b : ℚ,b.den ≤ ⌈(rootSquareModulus p R:ℝ)*H⌉₊ →
      b.den∣∏i,primaryModulus b.den (p i))
    (htwo : ∀i,p i=2 → i∈R)
    (hc : ∀i∈R,if p i=2 then c i=1 else c i≠0)
    {q : ℕ} [NeZero q] (hq : N < q) (F G : ZMod q → ℂ)
    (hF : (∑x,‖F x‖^2) ≤ N) (hG : (∑x,‖G x‖^2) ≤ N)
    (hord : ∀x y,F x*G y≠0 → x.val < y.val ∧ y.val ≤ N)
    (hsquare : ∀x y m,m∈range N.sqrt → (((m+1)^2:ℕ):ZMod q)=y-x → F x*G y=0)
    (s t : ∀i,ZMod (smallQuadraticModulus (p i)))
    (hr : ∀i∈R,smallRootSquare (p i) (c i)=t i-s i)
    (hs : ∀z,F z≠0 → ∀i∈R,(z.val:ZMod (smallQuadraticModulus (p i)))=s i)
    (ht : ∀z,G z≠0 → ∀i∈R,(z.val:ZMod (smallQuadraticModulus (p i)))=t i)
    (f g : ResidueSpace (OutsideModulus (fun i => smallQuadraticModulus (p i)) R) → ℂ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ξ,(supportDenominator (OutsideModulus (fun i => smallQuadraticModulus (p i)) R) ξ:ℝ) ≤ H →
      residueFourier _ f ξ=(a:ℂ)*sequenceResidueFourier _ N F ZMod.val ξ)
    (hg : ∀ξ,(supportDenominator (OutsideModulus (fun i => smallQuadraticModulus (p i)) R) ξ:ℝ) ≤ H →
      residueFourier _ g ξ=(b:ℂ)*sequenceResidueFourier _ N G ZMod.val ξ) :
    ‖∑ξ∈univ.filter (fun ξ => (supportDenominator (OutsideModulus (fun i => smallQuadraticModulus (p i)) R) ξ:ℝ) ≤ H),
      residueFourier _ f (-ξ)*residueFourier _ g ξ*squareMultiplier _ ξ‖ ≤
      a*b/(rootSquareModulus p R:ℝ)*(kernelAbsoluteConstant*H^(-(1:ℝ)/3)) := by
  let m := OutsideModulus (fun i => smallQuadraticModulus (p i)) R
  have hk := actual_kernel_ordered_bilinear p R c hinj H hH N hN hD hHn hlarge hcover htwo hc hq F G hF hG hord hsquare
  rw [modelBilinear_root p hinj R c H _ N (Nat.le_ceil _) hcover' htwo hc F G s t hr hs ht] at hk
  have hd : (∏i∈R,smallQuadraticModulus (p i))=rootSquareModulus p R := rfl
  rw [hd] at hk
  let S : ℂ := ∑ξ : ResidueSpace m,(if (supportDenominator m ξ:ℝ) ≤ H then squareMultiplier m ξ else 0)*
    sequenceResidueFourier m N F ZMod.val (-ξ)*sequenceResidueFourier m N G ZMod.val ξ
  have hscaled := complex_scaled_bound (Nat.cast_pos.mpr (rootSquareModulus_pos p R)) ha hb S hk
  apply le_trans (le_of_eq ?_) hscaled
  congr 1
  change (∑ξ∈univ.filter (fun ξ : ResidueSpace m => (supportDenominator m ξ:ℝ) ≤ H),
    residueFourier m f (-ξ)*residueFourier m g ξ*squareMultiplier m ξ)=(a:ℂ)*(b:ℂ)*S
  dsimp only [S]
  simp only [mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [←sum_filter]
  apply sum_congr rfl
  intro ξ hξ
  have hξ' := (mem_filter.mp hξ).2
  have hneg : supportDenominator m (-ξ)=supportDenominator m ξ := by
    unfold supportDenominator primeSupport
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and,Pi.neg_apply,neg_ne_zero]
  rw [hf (-ξ) (by rwa [hneg]),hg ξ hξ']
  ring

end KernelPair

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.ResidueReindex. -/

namespace OAI

section

open Finset

open scoped BigOperators ComplexConjugate

namespace SquareDifference

open LiftTheory.SquareDifference

section Reindex

variable {J K : Type*} [instFintypeJ : Fintype J] [instDecidableEqJ : DecidableEq J] [instFintypeK : Fintype K] [instDecidableEqK : DecidableEq K]
  (p : J → ℕ) (m : K → ℕ) [instNeZeropj : ∀j,NeZero (p j)] [∀k,NeZero (m k)]
  (e : K ≃ J) (hm : m=fun k => p (e k))

noncomputable def residueReindex : ResidueSpace p ≃ ResidueSpace m := by
  subst m
  exact (Equiv.piCongrLeft (fun j => ZMod (p j)) e).symm

lemma residueReindex_neg {J : Type*}
    {K : Type*}
    [Fintype J]
    [DecidableEq J]
    [Fintype K]
    [DecidableEq K]
    (p : J → ℕ)
    (m : K → ℕ)
    [∀ (j : J), NeZero (p j)]
    [∀ (k : K), NeZero (m k)]
    (e : K ≃ J)
    (hm : m = fun k => p (e k)) (a : ResidueSpace p) :
    residueReindex p m e hm (-a)= -residueReindex p m e hm a := by
  subst m
  rfl

lemma residueReindex_natCast {J : Type*}
    {K : Type*}
    [Fintype J]
    [DecidableEq J]
    [Fintype K]
    [DecidableEq K]
    (p : J → ℕ)
    (m : K → ℕ)
    [∀ (j : J), NeZero (p j)]
    [∀ (k : K), NeZero (m k)]
    (e : K ≃ J)
    (hm : m = fun k => p (e k)) (n : ℕ) :
    residueReindex p m e hm (fun j => (n:ZMod (p j)))=(fun k => (n:ZMod (m k))) := by
  subst m
  rfl

lemma prodChar_reindex {J : Type*}
    {K : Type*}
    [Fintype J]
    [DecidableEq J]
    [Fintype K]
    [DecidableEq K]
    (p : J → ℕ)
    (m : K → ℕ)
    [∀ (j : J), NeZero (p j)]
    [∀ (k : K), NeZero (m k)]
    (e : K ≃ J)
    (hm : m = fun k => p (e k)) (a x : ResidueSpace p) :
    prodChar m (residueReindex p m e hm a) (residueReindex p m e hm x)=prodChar p a x := by
  subst m
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

lemma supportDenominator_reindex {J : Type*}
    {K : Type*}
    [Fintype J]
    [DecidableEq J]
    [Fintype K]
    [DecidableEq K]
    (p : J → ℕ)
    (m : K → ℕ)
    [∀ (j : J), NeZero (p j)]
    [∀ (k : K), NeZero (m k)]
    (e : K ≃ J)
    (hm : m = fun k => p (e k)) (a : ResidueSpace p) :
    supportDenominator m (residueReindex p m e hm a)=supportDenominator p a := by
  subst m
  simp only [supportDenominator,primeSupport,prod_filter]
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

lemma residueFourier_reindex (F : ResidueSpace p → ℂ) (a : ResidueSpace p) :
    residueFourier m (fun x => F ((residueReindex p m e hm).symm x)) (residueReindex p m e hm a)=
      residueFourier p F a := by
  symm
  apply Fintype.expect_equiv (residueReindex p m e hm)
  intro x
  simp only [Equiv.symm_apply_apply,prodChar_reindex]

lemma squareMultiplier_reindex (a : ResidueSpace p) :
    squareMultiplier m (residueReindex p m e hm a)=squareMultiplier p a := by
  subst m
  unfold squareMultiplier
  let u := (Equiv.piCongrLeft (fun j => (ZMod (p j))ˣ) e).symm
  have hu : (𝔼 x : ∀j,(ZMod (p j))ˣ,
      prodChar (fun k => p (e k)) (residueReindex p (fun k => p (e k)) e rfl a)
        (fun k => (x (e k):ZMod (p (e k)))^2))=
      𝔼 y : ∀k,(ZMod (p (e k)))ˣ,
        prodChar (fun k => p (e k)) (residueReindex p (fun k => p (e k)) e rfl a)
          (fun k => (y k:ZMod (p (e k)))^2) :=
    Fintype.expect_equiv u _ _ (fun _ => rfl)
  rw [←hu]
  apply expect_congr rfl
  intro x _
  unfold prodChar
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

lemma sequenceResidueFourier_reindex {Ω : Type*} [Fintype Ω]
    (N : ℕ) (F : Ω → ℂ) (n : Ω → ℕ) (a : ResidueSpace p) :
    sequenceResidueFourier m N F n (residueReindex p m e hm a)=sequenceResidueFourier p N F n a := by
  unfold sequenceResidueFourier
  congr 1
  apply sum_congr rfl
  intro x _
  rw [←residueReindex_natCast p m e hm,prodChar_reindex]

lemma low_pair_reindex (F G : ResidueSpace p → ℂ) (H : ℝ) :
    (∑a∈univ.filter (fun a => (supportDenominator m a:ℝ)≤H),
      residueFourier m (fun x => F ((residueReindex p m e hm).symm x)) (-a)*
      residueFourier m (fun x => G ((residueReindex p m e hm).symm x)) a*squareMultiplier m a)=
    ∑a∈univ.filter (fun a => (supportDenominator p a:ℝ)≤H),
      residueFourier p F (-a)*residueFourier p G a*squareMultiplier p a := by
  simp only [sum_filter]
  symm
  apply Fintype.sum_equiv (residueReindex p m e hm)
  intro a
  rw [supportDenominator_reindex,←residueReindex_neg,residueFourier_reindex,
    residueFourier_reindex,squareMultiplier_reindex]

end Reindex

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.PrimeExtension. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

section Indexed

variable {S J : Type*} [instFintypeS : Fintype S] [instDecidableEqS : DecidableEq S] [instFintypeJ : Fintype J] [instDecidableEqJ : DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ)

abbrev extendedPrime : S ⊕ J → ℕ := Sum.elim ps p

noncomputable def extendedRoots (B : Finset J) : Finset (S ⊕ J) := univ.disjSum B

@[simp] lemma inl_mem_extendedRoots {S : Type*}
    {J : Type*}
    [Fintype S]
    [DecidableEq S]
    [Fintype J]
    [DecidableEq J] (B : Finset J) (s : S) : Sum.inl s∈extendedRoots (S:=S) B := by simp [extendedRoots]
@[simp] lemma inr_mem_extendedRoots {S : Type*}
    {J : Type*}
    [Fintype S]
    [DecidableEq S]
    [Fintype J]
    [DecidableEq J] (B : Finset J) (j : J) : Sum.inr j∈extendedRoots (S:=S) B ↔ j∈B := by simp [extendedRoots]
noncomputable def outsideSumEquiv (B : Finset J) :
    {i : S ⊕ J // i∉extendedRoots (S:=S) B} ≃ {j : J // j∉B} where
  toFun i := match i with
    | ⟨Sum.inl s,hi⟩ => False.elim (hi (inl_mem_extendedRoots B s))
    | ⟨Sum.inr j,hi⟩ => ⟨j,fun hj => hi ((inr_mem_extendedRoots B j).mpr hj)⟩
  invFun j := ⟨Sum.inr j.val,by simpa using j.property⟩
  left_inv i := by
    rcases i with ⟨s|j,hi⟩
    · exact False.elim (hi (inl_mem_extendedRoots B s))
    · rfl
  right_inv _ := rfl

lemma extendedPrime_injective {S : Type*}
    {J : Type*}
    [Fintype S]
    [DecidableEq S]
    [Fintype J]
    [DecidableEq J]
    (ps : S → ℕ)
    (p : J → ℕ) (hs : Function.Injective ps) (hp : Function.Injective p)
    (hdis : ∀s j,ps s≠p j) : Function.Injective (extendedPrime ps p) := by
  intro i j hij
  cases i <;> cases j
  · exact congrArg Sum.inl (hs hij)
  · exact False.elim (hdis _ _ hij)
  · exact False.elim (hdis _ _ hij.symm)
  · exact congrArg Sum.inr (hp hij)

instance extendedPrime_prime [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime] :
    ∀i,Fact (extendedPrime ps p i).Prime := fun i => by cases i <;> dsimp [extendedPrime] <;> infer_instance

lemma extended_roots_modulus {S : Type*}
    {J : Type*}
    [Fintype S]
    [DecidableEq S]
    [Fintype J]
    [DecidableEq J]
    (ps : S → ℕ)
    (p : J → ℕ) (B : Finset J) (hp2 : ∀j,p j≠2) :
    rootSquareModulus (extendedPrime ps p) (extendedRoots (S:=S) B)=
      (∏s,smallQuadraticModulus (ps s))*(∏j∈B,p j) := by
  unfold rootSquareModulus extendedRoots
  rw [prod_disjSum]
  simp only [extendedPrime,Sum.elim_inl,Sum.elim_inr,smallQuadraticModulus,hp2,ite_false]
  rfl

lemma extended_outside_modulus (B : Finset J) (hp2 : ∀j,p j≠2) :
    OutsideModulus (fun i => smallQuadraticModulus (extendedPrime ps p i)) (extendedRoots (S:=S) B)=
      fun i => OutsideModulus p B (outsideSumEquiv (S:=S) B i) := by
  funext i
  rcases i with ⟨s|j,hi⟩
  · exact False.elim (hi (inl_mem_extendedRoots B s))
  · simp only [OutsideModulus,outsideSumEquiv,extendedPrime,Sum.elim_inr,smallQuadraticModulus,hp2,ite_false,
      Equiv.coe_fn_mk]

end Indexed

lemma primary_product_cover {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℕ) (hinj : Function.Injective p) (N : ℕ)
    (hcover : ∀r : ℕ,r.Prime → r≤N → ∃i,p i=r)
    (q : ℕ) (hq : 0<q) (hqN : q≤N) : q∣∏i,primaryModulus q (p i) := by
  have hS : q.primeFactors⊆univ.image p := by
    intro r hr
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨i,hi⟩ := hcover r hp ((Nat.le_of_dvd hq hd).trans hqN)
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  have h := dvd_primaryModulus_product q hq.ne' (univ.image p) hS
  rwa [prod_image (fun _ _ _ _ h => hinj h)] at h

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.ExtendedPair. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

lemma coefficient_reindex {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (p : J → ℕ) (m : K → ℕ) [∀j,NeZero (p j)] [∀k,NeZero (m k)]
    (e : K ≃ J) (hm : m=fun k => p (e k)) {Ω : Type*} [Fintype Ω]
    (N : ℕ) (F : Ω → ℂ) (n : Ω → ℕ) (f : ResidueSpace p → ℂ) (a : ℝ) (H : ℝ)
    (hf : ∀ξ,(supportDenominator p ξ:ℝ)≤H →
      residueFourier p f ξ=(a:ℂ)*sequenceResidueFourier p N F n ξ) :
    ∀ξ,(supportDenominator m ξ:ℝ)≤H →
      residueFourier m (fun x => f ((residueReindex p m e hm).symm x)) ξ=
        (a:ℂ)*sequenceResidueFourier m N F n ξ := by
  intro ξ hξ
  obtain ⟨η,rfl⟩ := (residueReindex p m e hm).surjective ξ
  rw [supportDenominator_reindex] at hξ
  rw [residueFourier_reindex,sequenceResidueFourier_reindex]
  exact hf η hξ

lemma kernel_cover_from_bound {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℕ) (hinj : Function.Injective p) (N : ℕ) (hN : 1≤N)
    (hcover : ∀r : ℕ,r.Prime → r≤N → ∃i,p i=r) :
    ∀b : ℚ,(b.den:ℝ)≤(N:ℝ)^((1:ℝ)/8) → b.den∣∏i,primaryModulus b.den (p i) := by
  intro b hb
  apply primary_product_cover p hinj N hcover b.den b.den_pos
  have hh : (b.den:ℝ)≤N := hb.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1:ℝ)≤N) (show (1:ℝ)/8≤1 by norm_num))
  exact_mod_cast hh

lemma kernel_cover_cutoff {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℕ) (hinj : Function.Injective p) (N : ℕ) (hN : 1≤N)
    (hcover : ∀r : ℕ,r.Prime → r≤N → ∃i,p i=r)
    (D H : ℝ) (hH : 0≤H) (hD : D≤(N:ℝ)^((1:ℝ)/1000))
    (hHn : H≤(N:ℝ)^((1:ℝ)/1000)) :
    ∀b : ℚ,b.den≤⌈D*H⌉₊ → b.den∣∏i,primaryModulus b.den (p i) := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hh : D*H≤N := by
    calc
      _ ≤ (N:ℝ)^((1:ℝ)/1000)*(N:ℝ)^((1:ℝ)/1000) := mul_le_mul hD hHn hH (by positivity)
      _ = (N:ℝ)^((1:ℝ)/1000+1/1000) := (Real.rpow_add hn _ _).symm
      _ ≤ N := by
        have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1:ℝ)≤N)
          (show (1:ℝ)/1000+1/1000≤1 by norm_num)
        simpa only [Real.rpow_one] using h
  intro b hb
  exact primary_product_cover p hinj N hcover b.den b.den_pos (hb.trans (Nat.ceil_le.mpr hh))

section Extended

variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ) [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime]

lemma extended_kernel_low_pair (hinj : Function.Injective (extendedPrime ps p)) (hp2 : ∀j,p j≠2)
    (B : Finset J) (c : ∀i,ZMod (extendedPrime ps p i))
    (H : ℝ) (hH : 1≤H) (N : ℕ) (hN : 1≤N)
    (hD : ((∏s,smallQuadraticModulus (ps s))*(∏j∈B,p j):ℝ)≤(N:ℝ)^((1:ℝ)/1000))
    (hHn : H≤(N:ℝ)^((1:ℝ)/1000)) (hlarge : 8≤(N:ℝ)^((1:ℝ)/16))
    (hcover : ∀r : ℕ,r.Prime → r≤N → ∃i,extendedPrime ps p i=r)
    (hc : ∀i∈extendedRoots (S:=S) B,if extendedPrime ps p i=2 then c i=1 else c i≠0)
    {q : ℕ} [NeZero q] (hq : N<q) (F G : ZMod q → ℂ)
    (hF : (∑x,‖F x‖^2)≤N) (hG : (∑x,‖G x‖^2)≤N)
    (hord : ∀x y,F x*G y≠0 → x.val<y.val ∧ y.val≤N)
    (hsquare : ∀x y m,m∈range N.sqrt → (((m+1)^2:ℕ):ZMod q)=y-x → F x*G y=0)
    (s t : ∀i,ZMod (smallQuadraticModulus (extendedPrime ps p i)))
    (hr : ∀i∈extendedRoots (S:=S) B,smallRootSquare (extendedPrime ps p i) (c i)=t i-s i)
    (hs : ∀z,F z≠0 → ∀i∈extendedRoots (S:=S) B,(z.val:ZMod (smallQuadraticModulus (extendedPrime ps p i)))=s i)
    (ht : ∀z,G z≠0 → ∀i∈extendedRoots (S:=S) B,(z.val:ZMod (smallQuadraticModulus (extendedPrime ps p i)))=t i)
    (f g : ResidueSpace (OutsideModulus p B) → ℂ) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hf : ∀ξ,(supportDenominator (OutsideModulus p B) ξ:ℝ)≤H →
      residueFourier _ f ξ=(a:ℂ)*sequenceResidueFourier _ N F ZMod.val ξ)
    (hg : ∀ξ,(supportDenominator (OutsideModulus p B) ξ:ℝ)≤H →
      residueFourier _ g ξ=(b:ℂ)*sequenceResidueFourier _ N G ZMod.val ξ) :
    ‖∑ξ∈univ.filter (fun ξ => (supportDenominator (OutsideModulus p B) ξ:ℝ)≤H),
      residueFourier _ f (-ξ)*residueFourier _ g ξ*squareMultiplier _ ξ‖≤
      a*b/((∏s,smallQuadraticModulus (ps s))*(∏j∈B,p j):ℝ)*
        (kernelAbsoluteConstant*H^(-(1:ℝ)/3)) := by
  let m := OutsideModulus (fun i => smallQuadraticModulus (extendedPrime ps p i)) (extendedRoots (S:=S) B)
  let e := outsideSumEquiv (S:=S) B
  have hm : m=fun i => OutsideModulus p B (e i) := extended_outside_modulus ps p B hp2
  let re := residueReindex (OutsideModulus p B) m e hm
  have hmod := extended_roots_modulus ps p B hp2
  have hD' : (rootSquareModulus (extendedPrime ps p) (extendedRoots (S:=S) B):ℝ)≤(N:ℝ)^((1:ℝ)/1000) := by
    simpa only [hmod,Nat.cast_mul,Nat.cast_prod] using hD
  have htwo : ∀i,extendedPrime ps p i=2 → i∈extendedRoots (S:=S) B := by
    intro i hi
    cases i with
    | inl s => exact inl_mem_extendedRoots B s
    | inr j => exact False.elim (hp2 j hi)
  have hk := actual_kernel_low_pair (extendedPrime ps p) hinj (extendedRoots (S:=S) B) c
    H hH N hN hD' hHn hlarge (kernel_cover_from_bound _ hinj N hN hcover)
    (kernel_cover_cutoff _ hinj N hN hcover _ H (by linarith) hD' hHn)
    htwo hc hq F G hF hG hord hsquare s t hr hs ht
    (fun x => f (re.symm x)) (fun x => g (re.symm x)) a b ha hb
    (coefficient_reindex _ m e hm N F ZMod.val f a H hf)
    (coefficient_reindex _ m e hm N G ZMod.val g b H hg)
  rw [low_pair_reindex _ m e hm f g H] at hk
  simpa only [hmod,Nat.cast_mul,Nat.cast_prod] using hk

end Extended

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.CyclicIndicator. -/

namespace OAI

section

open Finset

open scoped BigOperators ComplexConjugate

namespace SquareDifference

open LiftTheory.SquareDifference

lemma sum_zmod_val {E : Type*} [AddCommMonoid E] (q : ℕ) [NeZero q] (f : ℕ → E) :
    (∑z : ZMod q,f z.val)=∑n∈range q,f n := by
  apply sum_bij (fun z _ => z.val)
  · intro z _; exact mem_range.mpr (ZMod.val_lt z)
  · intro x _ y _ h; exact ZMod.val_injective q h
  · intro n hn
    refine ⟨(n:ZMod q),mem_univ _,?_⟩
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hn)]
  · intros; rfl

lemma sum_zmod_val_support {E : Type*} [AddCommMonoid E] (q : ℕ) [NeZero q]
    (N : ℕ) (hN : N≤q) (f : ℕ → E) (hf : ∀n,N≤n → f n=0) :
    (∑z : ZMod q,f z.val)=∑n∈range N,f n := by
  rw [sum_zmod_val]
  symm
  exact sum_subset (range_mono hN) (fun n _ hn => hf n (by simpa only [mem_range,not_lt] using hn))

section Selected

variable {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]

noncomputable def selectedIndicator (M a L : ℕ) (A : Finset ℕ) (s : ZMod M)
    (B : Finset J) (z : ResidueSpace p) (n : ℕ) : ℝ :=
  if n∈A ∧ n∈Ico a (a+L) ∧ (n:ZMod M)=s ∧ ∀j∈B,(n:ZMod (p j))=z j then 1 else 0

lemma selectedIndicator_bound {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)] (M a L : ℕ) (A : Finset ℕ) (s : ZMod M)
    (B : Finset J) (z : ResidueSpace p) (n : ℕ) : |selectedIndicator p M a L A s B z n|≤1 := by
  unfold selectedIndicator
  split_ifs <;> norm_num

lemma selectedIndicator_zero {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)] (M a L N : ℕ) (A : Finset ℕ) (hA : A⊆range N) (s : ZMod M)
    (B : Finset J) (z : ResidueSpace p) (n : ℕ) (hn : N≤n) : selectedIndicator p M a L A s B z n=0 := by
  apply ite_eq_right
  intro h
  exact (Nat.not_lt.mpr hn) (mem_range.mp (hA h.1))

lemma selectedIndicator_mem {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)] (M a L : ℕ) (A : Finset ℕ) (s : ZMod M)
    (B : Finset J) (z : ResidueSpace p) (n : ℕ) (hn : selectedIndicator p M a L A s B z n≠0) :
    n∈A ∧ n∈Ico a (a+L) ∧ (n:ZMod M)=s ∧ ∀j∈B,(n:ZMod (p j))=z j := by
  by_contra h
  exact hn (ite_eq_right h)

lemma selectedIndicator_norm (M a L N : ℕ) (A : Finset ℕ) (hA : A⊆range N) (s : ZMod M)
    (B : Finset J) (z : ResidueSpace p) (q : ℕ) [NeZero q] (hN : N≤q) :
    (∑x : ZMod q,‖(selectedIndicator p M a L A s B z x.val:ℂ)‖^2)≤N := by
  rw [sum_zmod_val_support q N hN (fun n => ‖(selectedIndicator p M a L A s B z n:ℂ)‖^2)
    (fun n hn => by rw [selectedIndicator_zero p M a L N A hA s B z n hn]; simp)]
  calc
    _ ≤ ∑n∈range N,(1:ℝ) := by
      apply sum_le_sum
      intro n _
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (selectedIndicator_bound p M a L A s B z n)
    _ = _ := by simp

lemma selectedIndicator_order (M a b L N : ℕ) (hab : a+L≤b) (A : Finset ℕ) (hA : A⊆range N)
    (s t : ZMod M) (B : Finset J) (z w : ResidueSpace p)
    {q : ℕ} [NeZero q] (x y : ZMod q)
    (hxy : (selectedIndicator p M a L A s B z x.val:ℂ)*(selectedIndicator p M b L A t B w y.val:ℂ)≠0) :
    x.val<y.val ∧ y.val≤N := by
  have hx := selectedIndicator_mem p M a L A s B z x.val (by exact_mod_cast (mul_ne_zero_iff.mp hxy).1)
  have hy := selectedIndicator_mem p M b L A t B w y.val (by exact_mod_cast (mul_ne_zero_iff.mp hxy).2)
  exact ⟨(mem_Ico.mp hx.2.1).2.trans_le (hab.trans (mem_Ico.mp hy.2.1).1),le_of_lt (mem_range.mp (hA hy.1))⟩

lemma selectedIndicator_square (M a b L N : ℕ) (A : Finset ℕ) (hA : A⊆range N) (hfree : NatSquareFree A)
    (s t : ZMod M) (B : Finset J) (z w : ResidueSpace p)
    {q : ℕ} [NeZero q] (hq : 2*N<q) (x y : ZMod q) (m : ℕ) (hm : m∈range N.sqrt)
    (he : (((m+1)^2:ℕ):ZMod q)=y-x) :
    (selectedIndicator p M a L A s B z x.val:ℂ)*(selectedIndicator p M b L A t B w y.val:ℂ)=0 := by
  by_contra hxy
  have hx := selectedIndicator_mem p M a L A s B z x.val (by exact_mod_cast (mul_ne_zero_iff.mp hxy).1)
  have hy := selectedIndicator_mem p M b L A t B w y.val (by exact_mod_cast (mul_ne_zero_iff.mp hxy).2)
  have hxN := mem_range.mp (hA hx.1)
  have hyN := mem_range.mp (hA hy.1)
  have hmN : (m+1)^2≤N := by
    have hs := Nat.sqrt_le' N
    exact (Nat.pow_le_pow_left (Nat.succ_le_of_lt (mem_range.mp hm)) 2).trans hs
  have hsum : x.val+(m+1)^2<q := by omega
  have he' : ((x.val+(m+1)^2:ℕ):ZMod q)=(y.val:ZMod q) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,he]
    ring
  have hv := congrArg ZMod.val he'
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt hsum,Nat.mod_eq_of_lt (ZMod.val_lt y)] at hv
  exact hfree _ hx.1 _ hy.1 (m+1) (by omega) hv.symm

end Selected

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.IntervalCoefficient. -/

namespace OAI

section

open Finset

open scoped BigOperators ComplexConjugate

namespace SquareDifference

open LiftTheory.SquareDifference PairBridge

section Coefficient

variable {J : Type*} [Fintype J] [instDecidableEqJ : DecidableEq J] (p : J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]

lemma residueFourier_real_mul (a : ℝ) (f : ResidueSpace p → ℝ) (ξ : ResidueSpace p) :
    residueFourier p (fun x => ((a*f x:ℝ):ℂ)) ξ=(a:ℂ)*residueFourier p (fun x => (f x:ℂ)) ξ := by
  simp only [residueFourier,Complex.ofReal_mul,mul_assoc,mul_expect]

lemma sequenceCoeff_mul {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)] (N : ℕ) (a : ℝ) (f : ℕ → ℝ) (ξ : ResidueSpace p) :
    sequenceCoeff p N (fun n => a*f n) ξ=(a:ℂ)*sequenceCoeff p N f ξ := by
  simp only [sequenceCoeff,Complex.ofReal_mul,mul_assoc,←mul_sum]
  ring

lemma selected_gated {J : Type*}
    [Fintype J]
    [DecidableEq J]
    (p : J → ℕ)
    [∀ (j : J), NeZero (p j)] (M a L : ℕ) (A : Finset ℕ) (s : ZMod M) (B : Finset J) (z : ResidueSpace p) (n : ℕ) :
    gatedSequence p B z (intervalInput a L (smallResidueInput M A s)) n=
      (M*(∏j∈B,p j):ℝ)*selectedIndicator p M a L A s B z n := by
  unfold gatedSequence intervalInput smallResidueInput natIndicator selectedIndicator
  by_cases hA : n∈A <;> by_cases hi : n∈Ico a (a+L) <;>
    by_cases hs : (n:ZMod M)=s <;> by_cases hz : ∀j∈B,(n:ZMod (p j))=z j <;>
    simp [hA,hi,hs,hz,Nat.cast_prod] ; ring_nf

lemma smallResidueInput_zero (M N : ℕ) (A : Finset ℕ) (hA : A⊆range N) (s : ZMod M)
    (n : ℕ) (hn : N≤n) : smallResidueInput M A s n=0 := by
  unfold smallResidueInput
  rw [natIndicator_vanish N A hA n hn]
  simp

lemma selected_sequenceCoeff (M a L N : ℕ) (A : Finset ℕ) (hA : A⊆range N)
    (s : ZMod M) (B : Finset J) (z : ResidueSpace p) (q : ℕ) [NeZero q] (hN : N≤q)
    (ξ : ResidueSpace (OutsideModulus p B)) :
    sequenceCoeff (OutsideModulus p B) N (selectedIndicator p M a L A s B z) ξ=
      sequenceResidueFourier (OutsideModulus p B) N
        (fun x : ZMod q => (selectedIndicator p M a L A s B z x.val:ℂ)) ZMod.val ξ := by
  unfold sequenceCoeff sequenceResidueFourier
  congr 1
  symm
  exact sum_zmod_val_support q N hN
    (fun n => (selectedIndicator p M a L A s B z n:ℂ)*conj (prodChar (OutsideModulus p B) ξ (fun j => (n:ZMod (p j)))))
    (fun n hn => by rw [selectedIndicator_zero p M a L N A hA s B z n hn]; simp)

lemma actual_interval_outside_coefficient (M a L N Q H : ℕ) (hN : 0<N)
    (A : Finset ℕ) (hA : A⊆range N) (s : ZMod M) (B : Finset J)
    (hHQ : H*(∏j∈B,p j)≤Q) (z : ResidueSpace p) (q : ℕ) [NeZero q] (hNq : N≤q)
    (ξ : ResidueSpace (OutsideModulus p B)) (hξ : supportDenominator (OutsideModulus p B) ξ≤H) :
    residueFourier (OutsideModulus p B)
      (fun x => (intervalLift p a L Q (smallResidueInput M A s) (assembleOutside p B z x):ℂ)) ξ=
      (((N:ℝ)/L*(M*(∏j∈B,p j):ℝ)):ℂ)*
        sequenceResidueFourier (OutsideModulus p B) N
          (fun x : ZMod q => (selectedIndicator p M a L A s B z x.val:ℂ)) ZMod.val ξ := by
  simp_rw [intervalLift_global p N a L Q hN (smallResidueInput M A s)
    (smallResidueInput_zero M N A hA s)]
  rw [residueFourier_real_mul,actual_frozen_outside_coefficient p B N Q H _ hHQ z ξ hξ]
  have heg : gatedSequence p B z (intervalInput a L (smallResidueInput M A s))=
      fun n => (M*(∏j∈B,p j):ℝ)*selectedIndicator p M a L A s B z n :=
    funext (selected_gated p M a L A s B z)
  rw [heg]
  rw [sequenceCoeff_mul,selected_sequenceCoeff p M a L N A hA s B z q hNq]
  push_cast
  ring

end Coefficient

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.SmallRoots. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

noncomputable def smallStrict (p : ℕ) (x : ZMod (smallQuadraticModulus p)) : Prop :=
  if p=2 then x=1 else x≠0 ∧ IsSquare x

lemma exists_small_root (p : ℕ) [Fact p.Prime] (x : ZMod (smallQuadraticModulus p))
    (hx : smallStrict p x) : ∃c : ZMod p,(if p=2 then c=1 else c≠0) ∧ smallRootSquare p c=x := by
  classical
  by_cases h2 : p=2
  · subst p
    refine ⟨1,by simp,?_⟩
    simpa only [smallStrict,smallRootSquare,ite_true] using hx.symm
  · have he : smallQuadraticModulus p=p := by simp only [smallQuadraticModulus,h2,ite_false]
    let e : ZMod (smallQuadraticModulus p) ≃+* ZMod p := RingEquiv.cast he
    have hx' : x≠0 ∧ IsSquare x := by simpa only [smallStrict,h2,ite_false] using hx
    have hn := hx'.1
    have hs := hx'.2
    obtain ⟨y,hy⟩ := hs
    refine ⟨e y,by simpa only [h2,ite_false] using (show e y≠0 from fun hz => hn (by
      have hy0 : y=0 := e.injective (by simpa using hz)
      simp only [hy0,mul_zero] at hy; exact hy)),?_⟩
    apply e.injective
    rw [hy,map_mul]
    have hh : e (smallRootSquare p (e y))=(e y)^2 := by
      simp only [smallRootSquare,h2,ite_false,map_pow,map_natCast,ZMod.natCast_zmod_val]
    rw [hh,pow_two]

section Small

variable {S : Type*} [Fintype S] [instDecidableEqS : DecidableEq S] (ps : S → ℕ)

noncomputable def smallModulus : ℕ := ∏s,smallQuadraticModulus (ps s)

lemma smallModulus_dvd {S : Type*}
    [Fintype S]
    [DecidableEq S]
    (ps : S → ℕ) (s : S) : smallQuadraticModulus (ps s)∣smallModulus ps := dvd_prod_of_mem _ (mem_univ s)

noncomputable def smallProjection (s : S) : ZMod (smallModulus ps) →+* ZMod (smallQuadraticModulus (ps s)) :=
  ZMod.castHom (smallModulus_dvd ps s) _

@[simp] lemma smallProjection_nat (s : S) (n : ℕ) : smallProjection ps s (n:ZMod (smallModulus ps))=(n:ZMod (smallQuadraticModulus (ps s))) := map_natCast _ _

noncomputable def smallStrictPair (s t : ZMod (smallModulus ps)) : Prop :=
  ∀i,smallStrict (ps i) (smallProjection ps i (t-s))

end Small

end SquareDifference

end

end OAI



/- Adapted from OpenAI math, Apache-2.0, revision 231fff3d84657fd4e36282e32c099d048bbe6b68.
   Original module: OAI.Combinatorics.SquareDifference.SelectedRoots. -/

namespace OAI

section

open Finset

open scoped BigOperators

namespace SquareDifference

open LiftTheory.SquareDifference

lemma exists_large_root (p : ℕ) [Fact p.Prime] (hp : p≠2) (z w : ZMod p)
    (hne : w-z≠0) (hsq : IsSquare (w-z)) : ∃c : ZMod p,c≠0 ∧
      smallRootSquare p c=(w.val:ZMod (smallQuadraticModulus p))-(z.val:ZMod (smallQuadraticModulus p)) := by
  obtain ⟨c,hc⟩ := hsq
  refine ⟨c,(fun h => hne (by simpa only [h,mul_zero] using hc)),?_⟩
  let e : ZMod (smallQuadraticModulus p) ≃+* ZMod p := RingEquiv.cast (by simp only [smallQuadraticModulus,hp,ite_false])
  apply e.injective
  simp only [smallRootSquare,hp,ite_false,map_pow,map_natCast,ZMod.natCast_zmod_val,map_sub]
  simpa only [pow_two] using hc.symm

section Roots

variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  (ps : S → ℕ) (p : J → ℕ) [instFactNatPrimepsi : ∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]

noncomputable def selectedRootLabels (s : ZMod (smallModulus ps)) (z : ResidueSpace p) :
    ∀i,ZMod (smallQuadraticModulus (extendedPrime ps p i)) := fun i => match i with
  | Sum.inl j => smallProjection ps j s
  | Sum.inr j => ((z j).val:ZMod (smallQuadraticModulus (p j)))

lemma selectedRootLabels_nat {S : Type*}
    {J : Type*}
    [Fintype S]
    [DecidableEq S]
    [Fintype J]
    [DecidableEq J]
    (ps : S → ℕ)
    (p : J → ℕ)
    [∀ (i : S), Fact (Nat.Prime (ps i))]
    [∀ (j : J), Fact (Nat.Prime (p j))] (hp2 : ∀j,p j≠2) (B : Finset J) (s : ZMod (smallModulus ps))
    (z : ResidueSpace p) (n : ℕ) (hn : (n:ZMod (smallModulus ps))=s)
    (hz : ∀j∈B,(n:ZMod (p j))=z j) :
    ∀i∈extendedRoots (S:=S) B,(n:ZMod (smallQuadraticModulus (extendedPrime ps p i)))=selectedRootLabels ps p s z i := by
  intro i hi
  cases i with
  | inl j =>
    change (n:ZMod (smallQuadraticModulus (ps j)))=smallProjection ps j s
    rw [← smallProjection_nat ps j n,hn]
  | inr j =>
    have hj : j∈B := (inr_mem_extendedRoots B j).mp hi
    have hpj := hp2 j
    have he : smallQuadraticModulus (p j)=p j := by simp only [smallQuadraticModulus,hpj,ite_false]
    let e : ZMod (smallQuadraticModulus (p j)) ≃+* ZMod (p j) := RingEquiv.cast he
    change (n:ZMod (smallQuadraticModulus (p j)))=((z j).val:ZMod (smallQuadraticModulus (p j)))
    apply e.injective
    simpa only [map_natCast,ZMod.natCast_zmod_val] using hz j hj

lemma selectedRoot_witnesses (hp2 : ∀j,p j≠2) (B : Finset J)
    (s t : ZMod (smallModulus ps)) (hst : smallStrictPair ps s t) (z w : ResidueSpace p)
    (hzw : ∀j∈B,w j-z j≠0 ∧ IsSquare (w j-z j)) :
    ∃c : ∀i,ZMod (extendedPrime ps p i),
      (∀i∈extendedRoots (S:=S) B,if extendedPrime ps p i=2 then c i=1 else c i≠0) ∧
      (∀i∈extendedRoots (S:=S) B,smallRootSquare (extendedPrime ps p i) (c i)=
        selectedRootLabels ps p t w i-selectedRootLabels ps p s z i) := by
  classical
  choose cs hcs using (fun i => exists_small_root (ps i) (smallProjection ps i (t-s)) (hst i))
  have hex (j : J) : ∃c : ZMod (p j),c≠0 ∧ (j∈B → smallRootSquare (p j) c=
      ((w j).val:ZMod (smallQuadraticModulus (p j)))-((z j).val:ZMod (smallQuadraticModulus (p j)))) := by
    by_cases hj : j∈B
    · obtain ⟨c,hc,he⟩ := exists_large_root (p j) (hp2 j) (z j) (w j) (hzw j hj).1 (hzw j hj).2
      exact ⟨c,hc,fun _ => he⟩
    · exact ⟨1,one_ne_zero,fun h => False.elim (hj h)⟩
  choose cp hcp using hex
  let c : ∀i,ZMod (extendedPrime ps p i) := fun i => match i with
    | Sum.inl j => cs j
    | Sum.inr j => cp j
  refine ⟨c,?_,?_⟩
  · intro i hi
    cases i with
    | inl j => exact (hcs j).1
    | inr j =>
      change (if p j=2 then cp j=1 else cp j≠0)
      simpa only [hp2,ite_false] using (hcp j).1
  · intro i hi
    cases i with
    | inl j =>
      change smallRootSquare (ps j) (cs j)=smallProjection ps j t-smallProjection ps j s
      simpa only [map_sub] using (hcs j).2
    | inr j => exact (hcp j).2 ((inr_mem_extendedRoots B j).mp hi)

end Roots

end SquareDifference

end

end OAI

