import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Algebra.ZMod
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.B02
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.G04

-- StepProject
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
variable (z : ℂ_[p]) (S : Set V) {x : Box ℂ_[p] (Key E)}
def splitLow (K : Type) [NontriviallyNormedField K] (E : Region V) (i : V) :=
  sectionOp K E (fun f => f i=false)
omit [Fintype V] [DecidableEq V] in
theorem low_proj (v : Key E) : splitLow ℂ_[p] E i x v=if v.face i then 0 else x v := by
  rw [splitLow,section_get]
  cases v.face i <;> simp
theorem p_short :
    Short (carrier C D z S (allOn S)) (carrier C D z S (lowOn S i))
      (carrier C D z S (highOn S i)) (splitLow ℂ_[p] E i).toLinearMap := by
  classical
  constructor
  · intro y a
    rw [carried] at a ⊢
    refine ⟨carried_by C D z (A:=splitLow ℂ_[p] E i) (section_frob C D (fun f => f i=false)) a.1,?_,?_⟩
    · intro v t
      change splitLow ℂ_[p] E i y v≠0 at t
      rw [low_proj] at t
      split at t
      · exact (t rfl).elim
      next b => exact ⟨a.2.1 v t,Bool.eq_false_iff.mpr b⟩
    intro j t
    exact diff_killed C D j (A:=splitLow ℂ_[p] E i) (r:=fun f => @ite ℂ_[p] (f i=false) (Classical.propDecidable _) 1 0)
      (section_pull ℂ_[p] E (fun f => f i=false)) y (a.2.2 j t)
  · intro y a
    rw [carried] at a
    refine ⟨y,(carried C D z S (allOn S)).mpr ⟨a.1,fun v b => (a.2.1 v b).1,a.2.2⟩,?_⟩
    exact (marked_iff (fun f => f i=false) y).mp (fun v b => (a.2.1 v b).2)
  intro y
  rw [carried,carried]
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨⟨a,fun v t => (b v t).1,c⟩,box_ext fun v => ?_⟩
    change splitLow ℂ_[p] E i y v=0
    rw [low_proj]
    by_cases e : y v=0
    · simp [e]
    rw [(b v e).2,ite_eq_left rfl]
  rintro ⟨⟨a,b,c⟩,d⟩
  refine ⟨a,fun v t => ⟨b v t,?_⟩,c⟩
  have e : splitLow ℂ_[p] E i y v=0 := by
    change splitLow ℂ_[p] E i y=0 at d
    rw [d]
    rfl
  rw [low_proj] at e
  exact Classical.byContradiction fun q => t (by rwa [ite_eq_right q] at e)
end R51
end
end

-- OddMap
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
variable (z : ℂ_[p]) (S : Set V) {x : Box ℂ_[p] (Key E)}
theorem flip_sign (v : Key E) (e : v.face i=false) :
    sign ℂ_[p] (raised i v) = - sign ℂ_[p] v.face := by
  rw [sign,sign,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _
    (show i ∈ (univ : Finset V) from mem_univ i)]
  simp only [e,raised,set_self,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul]
  apply congrArg Neg.neg
  exact prod_congr rfl fun j hj => by simp only [set_else (mem_erase.mp hj).1]
theorem odd_map (y : Box ℂ_[p] (Key E)) :
    R47.diff C D i (parity p E y) = -(parity p E (R47.diff C D i y)) := by
  apply (C.space D).ext
  intro v
  have u (w) : (C.space D).get (-w) v = -(C.space D).get w v := map_neg ((C.space D).read v) _
  rw [diff_pull C D i (r:=sign ℂ_[p]) signed,u,signed.read _ (fun _ => rfl),Equiv.refl_apply]
  cases e : v.face i
  · rw [flip_sign i v e,neg_mul]
  rw [diff_get,e,ite_eq_left rfl,mul_zero,mul_zero,neg_zero]
theorem parity_stable (F : Faces V) :
    Keeps (carrier C D z S F) (parity p E).toLinearMap := by
  intro y g
  rw [carried] at g ⊢
  refine ⟨carried_by C D z (C.commute D) g.1,?_,?_⟩
  · intro v t
    change parity p E y v ≠ 0 at t
    rw [signed,Equiv.refl_apply] at t
    exact g.2.1 v (right_ne_zero_of_mul t)
  intro j b
  exact diff_killed _ _ _ (r:=sign ℂ_[p]) signed y (g.2.2 j b)
end R51
end
end

-- EulerCut
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
variable (z : ℂ_[p]) (S : Set V) {x : Box ℂ_[p] (Key E)}
def eChar :=
  trOn (carrier C D z S (allOn S)) (parity p E).toLinearMap
omit [DecidableEq V] in
theorem cut_parity (w : Box ℂ_[p] (Key E)) :
    splitLow ℂ_[p] E i (parity p E w)=parity p E (splitLow ℂ_[p] E i w) := by
  apply box_ext
  intro v
  rw [low_proj,signed,Equiv.refl_apply,signed,Equiv.refl_apply,low_proj,mul_ite,mul_zero]
theorem eChar_step (hz : z≠0) (b : Ready E ν) (e : i∉S) (m : Onto C D z S i) :
    eChar C D z S=eChar C D z (insert i S) := by
  have := finite_carrier C D z S hz (allOn S)
  exact cancel_trace (p_short C D i z S) (d_short C D i z S b e m)
    (parity_stable _ _ _ _ _) (fun w _ => cut_parity i w) (fun w _ => odd_map C D i w)
end R51
end
end

-- PhaseValue
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
open R40.PAdic.Scale
variable {F : Type} [Field F]
open R28Linear
theorem coordinate_sum (n : ℕ) (x : Fin n → F) : coordinates n x=∑ i, x i := by
  induction n with
  | zero => rw [coordinates,sum_of_isEmpty]
  | succ n ih => rw [coordinates,Fin.sum_univ_succ,ih]
theorem dot_sum (n : ℕ) (x y : Fin n → F) : blockDot n x y=∑ i, x i*y i := by
  induction n with
  | zero => rw [blockDot,sum_of_isEmpty]
  | succ n ih => rw [blockDot,Fin.sum_univ_succ,ih]
theorem curve_sum (i : Fin 10) (x : Axis → F) :
    ∑ j, monomial (curve i j) x =
      R40.form (x S0) (x S0) (x (B0 i false)) (x (B0 i true)) := by
  simp only [curve_value,Fin.sum_univ_three]
  simp [ua,xa,coeffs,R40.form]
theorem home_value (x : Fin 23 → F) : phase home (x ∘ axisEquiv) = R40.phase x := by
  rw [phase,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [home,gauss_value,← Finset.sum_mul,disc_eq,curve_sum,Fintype.sum_bool]
  rw [R40.phase,coordinate_sum]
  change delta (x 0) (x 0)*(x 2)^2+delta (x 0) (x 0)*(x 1)^2+_ = _
  rw [add_comm (_ * (x 2)^2),← mul_add]
  rfl
theorem adjacent {k : ℕ} (b : F) (a : Fin 23 → F) (x : Fin (k+1) → Fin 23 → F) :
    rowsPhase (blockDot 23) R40.perturb b (k+1) a x =
      b*blockDot 23 a (x 0) + (∑ i, R40.perturb b (x i)) +
        ∑ i : Fin k, b*blockDot 23 (x i.castSucc) (x i.succ) := by
  induction k generalizing a with
  | zero =>
    simp [rowsPhase]
  | succ k ih =>
    rw [Fin.sum_univ_succ (n:=k),Fin.sum_univ_succ (n:=k+1),rowsPhase,ih]
    simp only [Fin.castSucc_zero,Fin.succ_castSucc]
    abel
end R45
end
end

-- Board
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
open R40.PAdic.Scale R28Linear
variable {F : Type} [Field F] {k p : ℕ}
abbrev Stack (k : ℕ) (F : Type) := Fin (k+1) → Fin 23 → F
def board (b : F) (x : Stack k F) : Big k → F
  | none => b
  | some (i,v) => x i (axisEquiv v)
def cells (k : ℕ) (F : Type) [Field F] : F × Stack k F ≃ (Big k → F) where
  toFun z := board z.1 z.2
  invFun f := (f none,fun i a => f (some (i,axisEquiv.symm a)))
  left_inv := by
    rintro ⟨b,x⟩
    simp [board]
  right_inv := by
    intro f
    funext j
    cases j with
    | none => rfl
    | some v => simp [board]
theorem keep_board {K : Type} [Field K] [DecidableEq F] (b : F) (x : Stack k F) :
    allowedValue torus K (board b x)=if b=0 then 0 else 1 := by
  rw [allowedValue,Fintype.prod_option]
  simp [board,keep,torus]
theorem inside_term (b : F) (x : Stack k F) (i : Fin (k+1)) :
    (∑ j, monomial (amp (Sum.inl (i,j))) (board b x)) = R40.phase (x i) := by
  simp only [amp,spread_mono]
  exact home_value (x i)
theorem pure_term (b : F) (x : Stack k F) (i : Fin (k+1)) :
    (∑ v, monomial (amp (Sum.inr (Sum.inl (i,v)))) (board b x)) =
      b * coordinates 23 (fun j => (x i j)^18) := by
  rw [coordinate_sum,← axisEquiv.sum_comp,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  rw [amp,monomial_add,monomial_atom,monomial_atom,pow_one]
  rfl
theorem tie_term (b : F) (x : Stack k F) (i : Fin k) :
    (∑ v, monomial (tie i v) (board b x)) =
      b * blockDot 23 (x i.castSucc) (x i.succ) := by
  rw [dot_sum,← axisEquiv.sum_comp,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [tie,monomial_add,monomial_atom,pow_one,mul_assoc]
  rfl
end R45
end
end

-- Common
section
noncomputable section
namespace R41
open R40 R28Linear R33
variable {p : ℕ} [hp : Fact p.Prime]
variable {K J : Type} [Field K] [Field J] {z : K} (h : IsPrimitiveRoot z p)
abbrev Common := AlgebraicClosure ℚ
def into (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : Common →+* K :=
  (IsAlgClosed.lift (R:=ℚ) (S:=Common) (M:=K)).toRingHom
theorem pull [CharZero K] [IsAlgClosed K] (h : IsPrimitiveRoot z p) :
    ∃ a : Common, IsPrimitiveRoot a p ∧ into K a = z := by
  obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Common p
  have h' := hu.map_of_injective (into K).injective
  obtain ⟨i,_,e⟩ := h'.eq_pow_of_pow_eq_one h.pow_eq_one
  have hu' : into K (u^i) = z := (map_pow _ _ _).trans e
  refine ⟨u^i,?_,hu'⟩
  apply (IsPrimitiveRoot.map_iff_of_injective (into K).injective).mp
  rwa [hu']
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    [Algebra (ZMod p) F] [Algebra (ZMod p) E] [Algebra F E]
theorem tower (x : E) :
    liftedChar E (absolute h F) x = absolute h E x := by
  simp only [liftedChar,absolute_apply,Algebra.trace_trace]
def component (E : Type) [Field E] [Fintype E] [Algebra (ZMod p) E] [Algebra F E] (s : F) :=
  let u := firstPower (fieldGrid F) (absolute h F) s s
  let v := firstPower (fieldGrid E) (absolute h E) (algebraMap F E s) (algebraMap F E s)
  cutoff (fieldGrid F) (absolute h F) (delta s s) ^ 2 * symTrace u (detFromTwo u v) 10
def diagonal (F E : Type) [Field F] [Field E] [Fintype F] [Fintype E]
    [Algebra (ZMod p) F] [Algebra (ZMod p) E] [Algebra F E] :=
  ∑ s : F, component h E s
omit hp in
theorem sym_map (r : K →+* J) (a b : K) (n : ℕ) :
    r (symTrace a b n) = symTrace (r a) (r b) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]
  | more n i j => rw [symTrace.eq_3,symTrace.eq_3 (r a),map_sub,map_mul,map_mul,i,j]
theorem component_map [DecidableEq F] [DecidableEq E] (r : K →+* J) (s : F) :
    r (component h E s) = component (h.map_of_injective r.injective) E s := by
  simp only [component,sym_map,detFromTwo,cutoff,firstPower,sumGrid,absolute_apply,
    map_mul,map_pow,map_sum,map_sub,map_inv₀,map_ofNat,sign_cast,map_intCast]
theorem diagonal_map (r : K →+* J) :
    r (diagonal h F E) = diagonal (h.map_of_injective r.injective) F E := by
  classical
  simp only [diagonal,map_sum,component_map]
end R41
end
end

-- Twists
section
noncomputable section
namespace R41
open AddChar R40 R28Linear Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
variable {K : Type} [Field K] {z : K} (h : IsPrimitiveRoot z p)
def twisted (F : Type) [Field F] [Algebra (ZMod p) F] (a : ZMod p) : F → K :=
  fun x => zmodChar p h.pow_eq_one (a * Algebra.trace (ZMod p) F x)
omit [Fintype F] [DecidableEq F] in
theorem twist_pow (a : ZMod p) (x : F) :
    twisted h F a x = (z^a.val)^(Algebra.trace (ZMod p) F x).val := by
  rw [twisted,← pow_mul,← zmodChar_apply' h.pow_eq_one,Nat.cast_mul,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
def penalty (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F] (x : F) : ℤ :=
  (if Algebra.trace (ZMod p) F x=0 then (p:ℤ) else 0)-1
omit [Fintype F] [DecidableEq F] in
theorem twist_sum (x : F) :
    ∑ a ∈ univ.erase 0, twisted h F a x = (penalty p x : K) := by
  rw [sum_erase_eq_sub (mem_univ _)]
  unfold twisted penalty
  rw [sum_mulShift _ (zmodChar_primitive_of_primitive_root p h),
    ZMod.card,zero_mul,map_zero_eq_one,Int.cast_sub,Int.cast_one]
  split <;> simp
theorem complete {B C : Type} [Fintype B] [AddCommMonoid C] (D : Grid B) (f : B → C) :
    sigma D.points f = ∑ x, f x := by
  classical
  have e : D.points.toFinset=univ := by ext x;simp [D.full x]
  rw [sigma,← List.sum_toFinset _ D.nodup,e]
def averaged (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (k : ℕ) : ℤ :=
  ∑ b : F, if b=0 then 0 else ∑ x : Fin k → Fin 23 → F, penalty p (liftPhase k b x)
theorem moment_twist (k : ℕ) :
    ∑ a ∈ univ.erase 0, moment (fieldGrid F) (twisted h F a) k = (averaged p F k : K) := by
  simp only [moment,complete,averaged,Int.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  split
  · simp
  rw [sum_comm, Int.cast_sum]
  exact sum_congr rfl (fun _ _ => twist_sum h _)
end R41
end
end

-- BoardTrace
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
open R40.PAdic.Scale R28Linear
variable {F : Type} [Field F] {k p : ℕ}
open R41 R40.PAdic
theorem amp_eq (b : F) (x : Stack k F) :
    phase amp (board b x) = R40.liftPhase (k+1) b x := by
  have z : blockDot 23 (fun _ => 0) (x 0) = 0 := by rw [dot_sum];simp
  rw [phase,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique,inside_term,pure_term]
  have w (i : Fin k) : (∑ v, monomial (amp (.inr (.inr (.inl (i,v))))) (board b x)) =
      b*blockDot 23 (x i.castSucc) (x i.succ) := tie_term b x i
  have y : monomial (amp (.inr (.inr (.inr default)))) (board b x) = b^7 := by
    rw [amp,monomial_atom]
    rfl
  simp only [w,y,R40.liftPhase,adjacent,z,mul_zero,zero_add,R40.perturb,sum_add_distrib]
  abel
variable [hp : Fact p.Prime] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
  {z : ℂ_[p]} (h : IsPrimitiveRoot z p)
theorem finite_eq (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] (k : ℕ) :
    finiteSum torus (@amp k) h F =
      R40.moment (R40.fieldGrid F) (absolute h F) (k+1) := by
  rw [finiteSum,← (cells k F).sum_comp,Fintype.sum_prod_type]
  simp only [cells,Equiv.coe_fn_mk,keep_board,amp_eq,R40.moment,R41.complete]
  apply sum_congr rfl
  intro b _
  split
  · simp
  simp
theorem actual_moment (k : ℕ) (D : Scale p) (hp' : 1344 ≤ p) (m : ℕ) (hm : 0 < m)
    [Fintype (GaloisField p m)] [DecidableEq (GaloisField p m)] :
    R42.Traced (parity p (allowable (@torus k)) * (machine k hp').frob D ^ m)
      (R40.moment (R40.fieldGrid (GaloisField p m))
        (absolute (D.unity_primitive (by omega)) (GaloisField p m)) (k+1)) := by
  rw [← finite_eq]
  obtain ⟨L⟩ := ordinary_lift p m hm
  apply Chart.traced _ _ m hm L _ (GaloisField.finrank p hm.ne')
  rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hm.ne']
end R45
end
end

-- EulerSeries
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
variable {p q : ℕ} {V J : Type} [Fintype J]
variable {E : Region V} {ν : J → V → ℕ}
variable [Fintype V] {r : V → ℕ}
open R40.PAdic R42
variable [hp : Fact p.Prime] (C : Chart p E ν) (D : Scale p)
namespace Chart
def euler (z : ℂ_[p]) : ℤ := index (slice (Green.lift_comm (C.commute D)) z)
theorem euler_at {z : ℂ_[p]} (hz : z ≠ 0) :
    wt (Green.lift_comm (C.commute D)) z=(C.euler D z:ℂ_[p]) := by
  have := eig_finite C D hz
  exact wt_index _ (fun x => parity_sq x) z
theorem expansion {f : ℕ → ℂ_[p]}
    (h : ∀ n, 0 < n → Traced (parity p E*C.frob D ^ n) (f n)) :
    Expansion f (fun z => (C.euler D z:ℂ_[p])) := by
  have := box_ultra (K:=ℂ_[p]) (I:=Key E)
  exact agree ((C.approx D).series (C.commute D) h) (fun _ _ => rfl)
    (fun _ hz => C.euler_at D hz)
end Chart
variable (k : ℕ) (h : 1344 ≤ p)
open R41
def bigIndex (Z : ZMod p → Scale p) (z : ℂ_[p]) :=
  ∑ a ∈ univ.erase 0, (machine k h).euler (Z a) z
theorem moments [∀ n : ℕ, Fintype (GaloisField p n)] [∀ n : ℕ, DecidableEq (GaloisField p n)] :
    Expansion (fun n => R40.moment (R40.fieldGrid (GaloisField p n))
        (absolute (D.unity_primitive (show 5 ≤ p by omega)) (GaloisField p n)) (k+1))
      (fun z => ((machine k h).euler D z:ℂ_[p])) :=
  (machine k h).expansion D (fun n hn => actual_moment k D h n hn)
theorem bigIndex_nonzero {Z : ZMod p → Scale p} (g : Z 1 = D)
    {z : ℂ_[p]} {s : ℤ} (a : ∀ L, 0 ≤ s*(machine k h).euler L z)
    (b : 0 < s*(machine k h).euler D z) : bigIndex k h Z z ≠ 0 := by
  have e : 0 < s*bigIndex k h Z z := by
    rw [bigIndex,Finset.mul_sum]
    exact sum_pos' (fun _ _ => a _) ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩,g.symm ▸ b⟩
  exact right_ne_zero_of_mul e.ne'
end R45
end
end

-- AllGrades
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
variable (z : ℂ_[p]) (S : Set V) {x : Box ℂ_[p] (Key E)}
theorem carrier_start : carrier C D z ∅ (allOn ∅)=Root (C.frob D) z := by
  apply Submodule.ext
  intro y
  rw [carried]
  exact ⟨fun t => t.1,fun t => ⟨t,fun _ _ _ c => c.elim,fun _ c => c.elim⟩⟩
theorem carrier_end :
    x∈carrier C D z Set.univ (allOn Set.univ) ↔ x∈Root (C.frob D) z ∧ Cycle C D x := by
  simp only [carried,R48.Cycle,Marked,allOn,Set.mem_univ,forall_const,High]
  constructor
  · rintro ⟨e,g,f⟩
    refine ⟨e,?_,f⟩
    intro v i b
    by_contra t
    exact Bool.false_ne_true (b.symm.trans (g _ t i))
  rintro ⟨e,g,f⟩
  refine ⟨e,?_,f⟩
  intro v t i
  cases b : v.face i
  · exact (t (g _ _ b)).elim
  rfl
omit [DecidableEq V] in
theorem end_sign (e : High x) :
    parity p E x = ((-1:ℂ_[p])^Fintype.card V) • x := by
  apply box_ext
  intro v
  rw [signed,Equiv.refl_apply]
  change _=(((-1:ℂ_[p])^Fintype.card V)*x v)
  by_cases t : x v=0
  · rw [t,mul_zero,mul_zero]
  have g (i) : v.face i=true := by
    cases b : v.face i
    · exact (t (e v i b)).elim
    rfl
  simp only [sign,g,ite_true,prod_const,card_univ]
end R51
end
end

-- IndexEnd
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
variable (z : ℂ_[p]) (S : Set V) {x : Box ℂ_[p] (Key E)}
theorem char_start (hz : z≠0) :
    eChar C D z ∅ = (C.euler D z:ℂ_[p]) := by
  rw [eChar,carrier_start,← C.euler_at D hz]
  have a := parity_stable C D z ∅ (allOn ∅)
  rw [carrier_start] at a
  rw [tr_eq a]
  rfl
def totalRank := finrank ℂ_[p] (carrier C D z Set.univ (allOn Set.univ))
theorem char_end (hz : z ≠ 0) :
    eChar C D z Set.univ = (-1:ℂ_[p])^Fintype.card V * totalRank C D z := by
  have := finite_carrier C D z Set.univ hz (allOn Set.univ)
  exact tr_scalar _ _ _ (fun y e => end_sign ((carrier_end C D z).mp e).2.1)
theorem rank_pos (hz : z ≠ 0) (a : R48.Cycle C D x) (l : C.frob D x=z • x)
    (u : x≠0) : 0 < totalRank C D z := by
  have := finite_carrier C D z Set.univ hz (allOn Set.univ)
  have t : x∈Root (C.frob D) z := by
    rw [Root,mem_maxGenEigenspace]
    refine ⟨1,?_⟩
    rw [pow_one]
    exact sub_eq_zero.mpr l
  have e := (carrier_end C D z).mpr ⟨t,a⟩
  have n : Nontrivial (carrier C D z Set.univ (allOn Set.univ)) :=
    ⟨⟨⟨x,e⟩,0,fun h => u (congrArg Subtype.val h)⟩⟩
  exact finrank_pos
end R51
end
end

-- LooseChart
section
noncomputable section
namespace R54
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
abbrev Board (p : ℕ) [Fact p.Prime] := Box ℂ_[p] Tile
def cost (x : Tile) := ∑ i, (x.pos i).natAbs
theorem original_cost (x : Tile) : degree (curveChart h).r x = cost x := by
  change level (fun _ => 1) x.pos=_
  simp [level,cost]
def loose : Chart p core home where
  r := fun _ => 192
  positive := fun _ => by decide
  step := (curveChart h).step
  price := by
    intro j
    have e : load (fun _ => 192) (home j) = 4*load (fun _ => 48) (home j) := by
      simp only [load,Finset.mul_sum,← mul_assoc]
      rfl
    rw [e]
    have := home_cost j
    omega
  large := by omega
theorem loose_cost (x : Tile) : degree (loose h).r x = 192*cost x := by
  rw [cost,Finset.mul_sum]
  rfl
abbrev fineW := (curveChart h).space D
abbrev wideW := (loose h).space D
theorem fine_norm (x : Tile) : ‖(fineW D h).val x‖ = base D^cost x := by
  rw [fineW,Chart.norm_space,original_cost]
theorem wide_norm (x : Tile) : ‖(wideW D h).val x‖ = base D^(192*cost x) := by
  rw [wideW,Chart.norm_space,loose_cost]
theorem wide_le (x : Tile) : ‖(fineW D h).val x‖ ≤ ‖(wideW D h).val x‖ := by
  rw [fine_norm,wide_norm]
  exact pow_le_pow_right₀ (base_large D).le (by omega)
def relax (x : Board p) :=
  (wideW D h).build ((fineW D h).get x) (B:=‖x‖) (fun i => ((fineW D h).size x i).trans
    (mul_le_mul_of_nonneg_right (wide_le D h i) (norm_nonneg _)))
theorem relaxed (x : Board p) :
    (wideW D h).get (relax D h x) = (fineW D h).get x := Weight.build_get _ _ _
theorem relax_inj : Function.Injective (relax D h) := by
  intro x y e
  have r := congrArg (wideW D h).get e
  rw [relaxed,relaxed] at r
  exact (fineW D h).ext (congrFun r)
end R54
end
end

-- Regain
section
noncomputable section
namespace R54
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
include h in
theorem bridge_cost {a : Seed → ℕ} {x y : Tile}
    (e : Step home p a x.pos y.pos) : 192*cost y ≤ cost x+order a := by
  have l := (e.level_bound (loose h).r).trans
    (Nat.add_le_add_left (low_load (loose h).price a) _)
  change p * degree (loose h).r y ≤ degree (loose h).r x+p*order a at l
  rw [loose_cost,loose_cost] at l
  apply Nat.le_of_mul_le_mul_left _ (hp.out.pos)
  rw [mul_add]
  exact l.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
theorem piece_cross {a : Seed → ℕ} {x y : Tile}
    (e : (((loose h).packet D).flow.rule 1 a).hit x y) :
    ‖piece D a‖ * ‖(wideW D h).val y‖ ≤ ‖(fineW D h).val x‖ := by
  have m := bridge_cost h (((loose h).first D a x y).mp e).2
  rw [wide_norm,fine_norm]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (base_large D).le
    (show 192*cost y ≤ 2*order a+cost x by omega)) (norm_nonneg _)).trans
  rw [pow_add,← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg (base_pos D).le _)
    (piece_bound D (by omega) a)
theorem regains (x : Board p) (i : Tile) :
    ‖(wideW D h).get (((loose h).packet D).total x) i‖ ≤ ‖(fineW D h).val i‖*‖x‖ := by
  let F := (loose h).packet D
  refine le_of_tendsto (F.read_sum x i).norm (.of_forall fun s => ?_)
  refine R42.ultra_sum _ _ (by positivity) (fun a _ => ?_)
  by_cases l : ∃ j, (F.flow.rule 1 a).hit i j
  · obtain ⟨j,e⟩ := l
    rw [(F.flow.rule 1 a).get e,norm_mul]
    apply (mul_le_mul_of_nonneg_left (F.S.U.size _ _) (norm_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (piece_cross D h e) (norm_nonneg _)
  rw [(F.flow.rule 1 a).off l,mul_zero,norm_zero]
  positivity
end R54
end
end

-- Relate
section
noncomputable section
namespace R54
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
theorem relax_zero : relax D h 0=0 := by
  apply (wideW D h).ext
  intro v
  rw [relaxed,Weight.get_zero,Weight.get_zero]
theorem relax_iff (x : Board p) (v : Tile) : relax D h x v=0 ↔ x v=0 := by
  rw [← row_zero (wideW D h),relaxed,row_zero]
theorem relax_marked (x : Board p) (B : Faces Axis) :
    Marked B (relax D h x) ↔ Marked B x := by
  simp only [Marked,ne_eq,relax_iff]
theorem relax_diff (i : Axis) (x : Board p) :
    R47.diff (loose h) D i (relax D h x) = relax D h (R47.diff (curveChart h) D i x) := by
  apply (wideW D h).ext
  intro v
  rw [relaxed,wideW,fineW,diff_get,diff_get]
  rw [show ((loose h).space D).get (relax D h x)=_ from relaxed D h x]
theorem relax_total (x : Board p) :
    ((loose h).packet D).total (relax D h x) = relax D h (((curveChart h).packet D).total x) := by
  apply (wideW D h).ext
  intro v
  rw [relaxed]
  have g := ((loose h).packet D).read_sum (relax D h x) v
  rw [show ((loose h).packet D).S.U.get (relax D h x)=_ from relaxed D h x] at g
  exact g.unique (((curveChart h).packet D).read_sum x v)
theorem relax_frob (x : Board p) :
    (loose h).frob D (relax D h x) = relax D h ((curveChart h).frob D x) := by
  apply (wideW D h).ext
  intro v
  rw [relaxed,Chart.frob,Chart.frob,mul_apply_eq_comp,mul_apply_eq_comp,relax_total,
    adjusted.read _ (fun _ => rfl),adjusted.read _ (fun _ => rfl),relaxed]
theorem smooth (x : Board p) : ∃ y, (loose h).frob D x=relax D h y := by
  let v := (wideW D h).get (((loose h).packet D).total x)
  let y := (fineW D h).build v (regains D h x)
  refine ⟨adjust p core y,?_⟩
  apply (wideW D h).ext
  intro i
  have g : (fineW D h).get y=v := Weight.build_get _ _ _
  rw [relaxed,Chart.frob,mul_apply_eq_comp,adjusted.read _ (fun _ => rfl),
    adjusted.read _ (fun _ => rfl),g]
end R54
end
end

-- Solvable
section
noncomputable section
namespace R54
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable (C : Chart p core home) (S : Set Axis) (i : Axis) (B : Faces Axis)
abbrev fixed := Stay S (R47.diff C D) B
theorem fixed_stable : Keeps (fixed D C S B) (C.frob D).toLinearMap := by
  intro x r
  change C.frob D x ∈ fixed D C S B
  rw [fixed,stay_iff,marked_iff] at r ⊢
  refine ⟨?_,fun j e => ?_⟩
  · rw [← mul_apply_eq_comp,(section_frob C D B).eq,mul_apply_eq_comp,r.1]
  rw [← mul_apply_eq_comp,(diff_link C D j core_ready).eq,mul_apply_eq_comp,r.2 j e,map_zero]
theorem fixed_relax (x : Board p) :
    relax D h x ∈ fixed D (loose h) S B ↔ x ∈ fixed D (curveChart h) S B := by
  rw [fixed,fixed,stay_iff,stay_iff,relax_marked]
  exact and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun _ => by
    rw [relax_diff,← (relax_inj D h).eq_iff (a:=(R47.diff (curveChart h) D j) x) (b:=0),relax_zero])
def Pre :=
  ∀ y∈fixed D (curveChart h) S (lowOn S i),
    ∃ x∈fixed D (loose h) S (highOn S i), R47.diff (loose h) D i x = relax D h y
end R54
end
end

-- PreOnto
section
noncomputable section
namespace R54
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable {z : ℂ_[p]} (hz : z≠0) {S : Set Axis} {i : Axis}
include hz in
theorem Pre.onto (l : Pre D h S i) : Onto (curveChart h) D z S i := by
  intro y a
  have := box_ultra (K:=ℂ_[p]) (I:=Tile)
  obtain ⟨R⟩ := (focus ((curveChart h).approx D) hz).1
  obtain ⟨t,g,r⟩ := previous (fixed_stable D (curveChart h) S (lowOn S i)) hz a.2 a.1
  obtain ⟨x,m,e⟩ := l t g
  obtain ⟨u,w⟩ := smooth D h x
  have k := fixed_stable D (loose h) S (highOn S i) x m
  change (loose h).frob D x∈_ at k
  rw [w,fixed_relax] at k
  have v : R47.diff (curveChart h) D i u=y := by
    apply relax_inj D h
    rw [← relax_diff,← w,← mul_apply_eq_comp,(diff_link (loose h) D i core_ready).eq,
      mul_apply_eq_comp,e,relax_frob]
    exact congrArg (relax D h) r
  have b := stay_proj R (section_frob (curveChart h) D (highOn S i))
    (A:=R47.diff (curveChart h) D) (fun j _ => curve_link h D j) u k
  exact ⟨R.P u,⟨R.into _,b⟩,by
    rw [← R.follows (curve_link h D i),v,R.fix _ a.1]⟩
end R54
end
end

-- SingleEquation
section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
def Floor (a : Bool) (x : ℤ) := (if a then 1 else 0 : ℤ) ≤ x
def Eqn (q d : ℕ) (x : ℤ) := x + (d:ℤ) = (q:ℤ)*x
theorem eqn_iff {d : ℕ} {x : ℤ} : Eqn q d x ↔ (d:ℤ) = ((q:ℤ)-1)*x := by
  unfold Eqn
  rw [sub_mul,one_mul]
  omega
theorem same_eqn (hq : 1 < q) {d : ℕ} {x y : ℤ} (e : Eqn q d x) (b : Eqn q d y) : x=y :=
  mul_left_cancel₀ (by show (q:ℤ)-1 ≠ 0;omega)
    ((eqn_iff.mp e).symm.trans (eqn_iff.mp b))
theorem as_natural (hq : 1 < q) {d : ℕ} {x : ℤ} (h : Eqn q d x) :
    ∃ a : ℕ, x=a ∧ d=(q-1)*a := by
  have g := eqn_iff.mp h
  have a : 0 ≤ x := nonneg_of_mul_nonneg_right (g ▸ (Nat.cast_nonneg d)) (by omega)
  refine ⟨x.toNat,(Int.toNat_of_nonneg a).symm,?_⟩
  have r : (d:ℤ)=((q-1:ℕ):ℤ)*(x.toNat:ℤ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one,Int.toNat_of_nonneg a,g]
  exact_mod_cast r
theorem of_natural (hq : 1 < q) (a : ℕ) {d : ℕ} (h : d=(q-1)*a) : Eqn q d a := by
  rw [eqn_iff,h,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
def OddSlot (q d : ℕ) := ∃ a : ℕ, d = (q-1)*(2*a+1)
theorem odd_slot (hq : 1 < q) {d : ℕ} (f : Bool) :
    (∃ x : ℤ, Floor f x ∧ (∃ a : ℤ, x=2*a+1) ∧ Eqn q d x) ↔ OddSlot q d := by
  constructor
  · rintro ⟨x,_,⟨a,e⟩,b⟩
    obtain ⟨w,v,t⟩ := as_natural hq b
    exact ⟨a.toNat,by rw [t,show w=2*a.toNat+1 by omega]⟩
  rintro ⟨a,g⟩
  exact ⟨↑(2*a+1:ℕ),by unfold Floor;split <;> omega,⟨a,by omega⟩,of_natural hq _ g⟩
end R52
end
end

-- CurveEquation
section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
def Safe (f : Bool → Bool) (x : Bool → ℤ) :=
  (∀ b, Floor (f b) (x b)) ∧ ∃ a : ℤ, 2*x false+x true=3+6*a
def CurveSlot (q : ℕ) (n : Bool → ℕ) (f : Bool → Bool) :=
  R41.Proj (q-1) (n false) (n true) ∧ (f false=true → n false≠0)
theorem curve_slot (hq : 1 < q) (n : Bool → ℕ) (f : Bool → Bool) :
    (∃ x : Bool → ℤ, Safe f x ∧ ∀ b, Eqn q (n b) (x b)) ↔ CurveSlot q n f := by
  constructor
  · rintro ⟨x,⟨w,⟨a,l⟩⟩,h⟩
    obtain ⟨u,e,g⟩ := as_natural hq (h false)
    obtain ⟨v,t,j⟩ := as_natural hq (h true)
    refine ⟨⟨u,v,a.toNat,g,j,by omega⟩,fun b => ?_⟩
    have s := w false
    simp only [Floor,b,ite_true] at s
    rw [g]
    exact Nat.mul_ne_zero (by omega) (by omega)
  rintro ⟨⟨u,v,a,g,j,l⟩,b⟩
  let x : Bool → ℤ := fun i => if i then v else u
  refine ⟨x,⟨?_,a,?_⟩,?_⟩
  · intro i
    cases i
    · by_cases y : f false=true
      · have r := b y
        rw [g] at r
        have m : u≠0 := fun e => r (by rw [e,mul_zero])
        simp only [Floor,y,ite_true,x,Bool.false_eq_true,ite_false]
        omega
      simp [Floor,x,y]
    simp only [x,ite_true,Floor]
    split <;> omega
  · simp only [x,Bool.false_eq_true,ite_false,ite_true]
    omega
  rintro (_|_)
  · exact of_natural hq u g
  exact of_natural hq v j
end R52
end
end

-- Across
section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
def together (q : ℕ) (d e : Bool → ℕ) (i : Bool) := e i+q*d i
def Across (q : ℕ) (d e : ℕ) (x y : ℤ) := y+(d:ℤ)=(q:ℤ)*x ∧ x+(e:ℤ)=(q:ℤ)*y
theorem reduce_pair {x y : ℤ} {d e : ℕ} (h : Across q d e x y) :
    Eqn (q^2) (e+q*d) x := by
  unfold Eqn
  push_cast
  linear_combination (q:ℤ)*h.1+h.2
theorem across_at {x : ℤ} {d e : ℕ} (h : Eqn (q^2) (e+q*d) x) :
    Across q d e x ((q:ℤ)*x-d) := by
  unfold Eqn at h
  push_cast at h
  exact ⟨sub_add_cancel _ _,by linear_combination h⟩
theorem paired_floor (hq : 1 < q) {x y : ℤ} {d e : ℕ} {b : Bool}
    (v : Floor b x) (h : Across q d e x y) : Floor b y := by
  have g := h.2
  have t : (0:ℤ)<q := by omega
  cases b <;> simp only [Floor,Bool.false_eq_true,ite_true,ite_false] at v ⊢
  · exact nonneg_of_mul_nonneg_right (by omega : 0 ≤ (q:ℤ)*y) t
  have := pos_of_mul_pos_right (by omega : 0 < (q:ℤ)*y) t.le
  omega
theorem sq_big (h : 1<q) : 1<q^2 := one_lt_pow₀ h (by decide)
theorem pair_slot (l : unitSix q) (hq : 1 < q) (d e : Bool → ℕ) (f : Bool → Bool)
    (b : 6 ∣ 2*e false+e true) :
    (∃ x y, Safe f x ∧ Safe f y ∧ ∀ i, Across q (d i) (e i) (x i) (y i)) ↔
    CurveSlot (q^2) (together q d e) f := by
  rw [← curve_slot (sq_big hq)]
  constructor
  · rintro ⟨x,y,h,_,g⟩
    exact ⟨x,h,fun i => reduce_pair (g i)⟩
  rintro ⟨x,h,g⟩
  let y (i : Bool) := (q:ℤ)*x i-d i
  have r (i : Bool) : Across q (d i) (e i) (x i) (y i) := across_at (g i)
  refine ⟨x,y,h,⟨fun i => paired_floor hq (h.1 i) (r i),?_⟩,r⟩
  apply (six_iff l _ _ _ b _).mp h.2
  push_cast
  linear_combination 2*(r false).2+(r true).2
end R52
end
end

-- FixedStamp
section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
abbrev Stamp (I J : Type) := Bool × (Bool → Bool) × (I → Bool → Bool) × (J → Bool → Bool)
variable {I J : Type} (P : Pack I J)
def stamp (x : Tile) : Stamp I J :=
  (x.face S0,x.face ∘ G0,fun i => x.face ∘ B0 (solo P i),fun j => x.face ∘ B0 (pair P j false))
def unstamp (u : Stamp I J) := setAxis u.1 u.2.1 (combineLabel P u.2.2.1 (fun j _ => u.2.2.2 j))
theorem stamp_solo (u : Stamp I J) (i : I) (b : Bool) :
    unstamp P u (B0 (solo P i) b) = u.2.2.1 i b := by
  change combineLabel P u.2.2.1 (fun j _ => u.2.2.2 j) (solo P i) b = _
  rw [at_solo]
theorem stamp_pair (u : Stamp I J) (j : J) (t b : Bool) :
    unstamp P u (B0 (pair P j t) b) = u.2.2.2 j b := by
  change combineLabel P u.2.2.1 (fun j _ => u.2.2.2 j) (pair P j t) b = _
  rw [at_pair]
theorem stamp_eq {u : Stamp I J} {x : Tile} (e : x.face=unstamp P u) : stamp P x=u := by
  unfold stamp
  rw [e]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext
    (funext fun i => funext (stamp_solo P u i)) (funext fun j => funext (stamp_pair P u j false))))
def partMove (a : Seed → ℕ) (v : Label) (b : Bool) := move home a (B0 v b)
def Qual (q : ℕ) (a : Seed → ℕ) (u : Stamp I J) : Prop :=
  fits false u.1 q (move home a S0) ∧
  (∀ b, OddSlot q (move home a (G0 b))) ∧
  (∀ i, CurveSlot q (partMove a (solo P i)) (u.2.2.1 i)) ∧
  (∀ j, CurveSlot (q^2) (together q (partMove a (pair P j false)) (partMove a (pair P j true)))
    (u.2.2.2 j))
def Valid (q : ℕ) (a : Seed → ℕ) (x : Tile) :=
  (whirl (flipAll P) x).face=x.face ∧ Step home q a (whirl (flipAll P) x).pos x.pos
variable {P} {a : Seed → ℕ} {x : Tile}
theorem Valid.face (v : Valid P q a x) (i : Label) (b : Bool) :
    x.face (B0 (flipAll P i) b) = x.face (B0 i b) := congrFun v.1 (B0 i b)
theorem Valid.pos (v : Valid P q a x) (i : Label) (b : Bool) :
    x.pos (B0 (flipAll P i) b)+(partMove a i b:ℤ) = (q:ℤ)*x.pos (B0 i b) := v.2 (B0 i b)
theorem Valid.same (v : Valid P q a x) (j : J) (b : Bool) :
    x.face (B0 (pair P j true) b) = x.face (B0 (pair P j false) b) := by
  simpa only [flip_pair,Bool.not_false] using v.face (pair P j false) b
theorem Valid.on_pair (v : Valid P q a x) (j : J) (b : Bool) :
    Across q (partMove a (pair P j false) b) (partMove a (pair P j true) b)
      (x.pos (B0 (pair P j false) b)) (x.pos (B0 (pair P j true) b)) := by
  constructor
  · simpa only [flip_pair,Bool.not_false] using v.pos (pair P j false) b
  simpa only [flip_pair,Bool.not_true] using v.pos (pair P j true) b
end R52
end
end

-- FixedRecover
section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
variable {I J : Type} {P : Pack I J} {a : Seed → ℕ} {x y : Tile}
theorem floor_tile (x : Tile) (i : Axis) : Floor (x.face i) (x.pos i) :=
  (x.valid.1 i).resolve_left (by simp)
theorem safe_tile (x : Tile) (i : Label) : Safe (x.face ∘ B0 i) (x.pos ∘ B0 i) :=
  ⟨fun _ => floor_tile x _,x.valid.2.2 i⟩
namespace Valid
theorem on_solo (v : Valid P q a x) (i : I) (b : Bool) :
    Eqn q (partMove a (solo P i) b) (x.pos (B0 (solo P i) b)) := by
  simpa only [flip_single,Eqn] using v.pos (solo P i) b
theorem good (v : Valid P q a x) (h : 1 < q) : Qual P q a (stamp P x) := by
  refine ⟨fits_of h (eqn_iff.mp (v.2 S0)) (x.valid.1 S0),?_,?_,?_⟩
  · intro b
    exact (odd_slot h (x.face (G0 b))).mp ⟨_,floor_tile x _,x.valid.2.1 _,v.2 (G0 b)⟩
  · intro i
    exact (curve_slot h _ _).mp ⟨_,safe_tile x _,v.on_solo i⟩
  intro j
  exact (curve_slot (sq_big h) _ _).mp ⟨_,safe_tile x _,fun i => reduce_pair (v.on_pair j i)⟩
theorem restore (v : Valid P q a x) : unstamp P (stamp P x)=x.face := by
  funext i
  refine split_axis (M:=fun j => unstamp P (stamp P x) j=x.face j) rfl (fun _ => rfl) ?_ i
  refine split_labels P ?_ ?_
  · intro i b
    exact stamp_solo P (stamp P x) i b
  rintro j (_|_) b
  · exact stamp_pair P (stamp P x) j false b
  exact (stamp_pair P _ j true b).trans (v.same j b).symm
theorem unique (v : Valid P q a x) (w : Valid P q a y) (h : 1 < q)
    (s : stamp P x=stamp P y) : x=y := by
  apply Key.ext (v.restore.symm.trans ((congrArg (unstamp P) s).trans w.restore))
  funext i
  refine split_axis (M:=fun j => x.pos j=y.pos j) ?_ ?_ ?_ i
  · exact same_eqn h (v.2 S0) (w.2 S0)
  · intro b
    exact same_eqn h (v.2 (G0 b)) (w.2 (G0 b))
  refine split_labels P ?_ ?_
  · intro i b
    exact same_eqn h (v.on_solo i b) (w.on_solo i b)
  rintro j t b
  have g := same_eqn (sq_big h) (reduce_pair (v.on_pair j b)) (reduce_pair (w.on_pair j b))
  cases t
  · exact g
  exact add_right_cancel (((v.on_pair j b).1.trans (congrArg ((q:ℤ)*·) g)).trans (w.on_pair j b).1.symm)
end Valid
end R52
end
end

-- FibFrame
section
noncomputable section
namespace R55
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54
structure Frame where
  f : Axis → Bool
  u : Label → Bool → ℤ
  safe : ∀ a, Safe (f ∘ B0 a) (u a)
theorem Frame.ext {r s : Frame} (e : r.f=s.f) (a : r.u=s.u) : r=s := by
  cases r
  cases s
  congr
def frame (x : Tile) : Frame where
  f := x.face
  u a := x.pos ∘ B0 a
  safe := safe_tile x
def origin (r : Frame) : ℕ := if r.f S0 then 1 else 0
def loc (r : Frame) (j k i : ℕ) :=
  setAxis ((origin r+i:ℕ):ℤ)
    (fun b => if b then ((2*k+1:ℕ):ℤ) else ((2*j+1:ℕ):ℤ)) r.u
theorem at_s (r : Frame) (j k i : ℕ) : loc r j k i S0 = ((origin r+i:ℕ):ℤ) := rfl
theorem at_g (r : Frame) (j k i : ℕ) (b : Bool) :
    loc r j k i (G0 b) = if b then ((2*k+1:ℕ):ℤ) else ((2*j+1:ℕ):ℤ) := rfl
theorem at_b (r : Frame) (j k i : ℕ) (a : Label) (b : Bool) :
    loc r j k i (B0 a b) = r.u a b := rfl
theorem legal (r : Frame) (j k i : ℕ) : core r.f (loc r j k i) := by
  refine ⟨?_,?_,fun a => (r.safe a).2⟩
  · unfold flat allowable
    refine split_axis ?_ ?_ ?_
    · right
      rw [at_s,origin]
      split <;> omega
    · intro b
      right
      rw [at_g]
      split <;> split <;> omega
    exact fun a b => Or.inr ((r.safe a).1 b)
  rintro (_|_)
  · exact ⟨j,by simp [at_g]⟩
  exact ⟨k,by simp [at_g]⟩
def point (r : Frame) (j k i : ℕ) : Tile := ⟨_,_,legal r j k i⟩
theorem frame_at (r : Frame) (j k i : ℕ) : frame (point r j k i) = r := rfl
end R55
end
end

-- FrameFlag
section
noncomputable section
namespace R55
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54
def flag (r : Frame) (b a : Bool) : Frame where
  f := setAt (G0 b) a r.f
  u := r.u
  safe i := by
    have e : setAt (G0 b) a r.f ∘ B0 i = r.f ∘ B0 i :=
      funext fun _ => set_else (by simp [B0,G0]) a r.f
    rw [e]
    exact r.safe i
theorem flag_here (r : Frame) (b a : Bool) : (flag r b a).f (G0 b)=a :=
  set_self _ _ _
theorem flag_other (r : Frame) (b a t : Bool) (e : t≠b) :
    (flag r b a).f (G0 t)=r.f (G0 t) :=
  set_else (by simp [G0,e]) a r.f
theorem origin_flag (r : Frame) (b a : Bool) : origin (flag r b a)=origin r := by
  simp only [flag,origin,set_else (show S0≠G0 b by simp [S0,G0])]
theorem flag_same {r : Frame} {b a : Bool} (h : r.f (G0 b)=a) : flag r b a=r :=
  Frame.ext (set_no h) rfl
theorem flag_twice (r : Frame) (b a t : Bool) : flag (flag r b a) b t=flag r b t :=
  Frame.ext (set_twice _ _ _ _) rfl
theorem flag_exchange (r : Frame) (b a c t : Bool) (e : c≠b) :
    flag (flag r b a) c t=flag (flag r c t) b a :=
  Frame.ext (set_swap (by simp [G0,e]) _ _ _) rfl
theorem alone_loc (r : Frame) (b a : Bool) (j k i : ℕ) :
    loc (flag r b a) j k i = loc r j k i := by
  rw [loc,origin_flag]
  rfl
end R55
end
end

-- GaussStep
section
noncomputable section
namespace R55
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54
def leftNext (b : Bool) (j : ℕ) := if b then j else j+1
def rightNext (b : Bool) (k : ℕ) := if b then k+1 else k
theorem shove_g (r : Frame) (j k i : ℕ) (b : Bool) (d : Delta) :
    shove (loc r j k i) (R45.gauss b d) =
      loc (flag r b true) (leftNext b j) (rightNext b k) (i+powD d) := by
  rw [alone_loc]
  funext v
  revert v
  refine split_axis ?_ ?_ ?_
  · rw [shove,at_s,at_s]
    simp [R45.gauss,atom,S0,G0,add_assoc]
  · rintro (_|_) <;> rw [shove,at_g,at_g] <;> cases b <;>
      simp [R45.gauss,atom,S0,G0,leftNext,rightNext] <;> omega
  intro a t
  rw [shove,at_b,at_b]
  simp [R45.gauss,atom,S0,G0,B0]
variable {K : Type} [NontriviallyNormedField K]
theorem read_g (x : Tile → K) (r : Frame) (j k i : ℕ) (b : Bool) :
    read x (raised (G0 b) (point r j k i)) (loc r j k i) =
      x (point (flag r b true) j k i) := by
  rw [← alone_loc r b true]
  exact read_valid x (legal _ _ _ _)
theorem read_next (x : Tile → K) (r : Frame) (j k i : ℕ) (b : Bool) (d : Delta) :
    read x (raised (G0 b) (point r j k i)) (shove (loc r j k i) (R45.gauss b d)) =
      x (point (flag r b true) (leftNext b j) (rightNext b k) (i+powD d)) := by
  rw [shove_g]
  exact read_valid x (legal _ _ _ _)
end R55
end
end

-- GaussLeg
section
noncomputable section
namespace R55
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54
variable {K : Type} [NontriviallyNormedField K]
theorem sum_g (x : Axis → ℤ) (b : Bool) (c : K) (u : (Axis → ℤ) → K) :
    (∑ j, leg home (G0 b) c j u x) =
      ∑ d, c*2*u (shove x (R45.gauss b d)) := by
  have d (a : Bool) (n : Delta) :
      home (.inl (a,n)) (G0 b)=if b=a then 2 else 0 := by
    simp [home,R45.gauss,atom,G0,S0]
  have l (a : Label) (j : Fin 3) : home (.inr (a,j)) (G0 b)=0 := by
    simp [home,curve,atom,S0,B0,G0]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [leg,d,l,apply_ite Nat.cast,Nat.cast_zero,Nat.cast_ofNat,mul_ite,
    mul_zero,ite_mul,zero_mul,sum_const_zero,add_zero,sum_ite_irrel,sum_ite_eq,mem_univ,ite_true]
  rfl
theorem delta_sum (c : K) (x : ℕ → K) (i : ℕ) :
    (∑ d, c*2*x (i+powD d)) = 2*c*R40.Cut.delta x i := by
  rw [Fintype.sum_sum_type]
  simp [powD,R40.Cut.delta,nsmul_eq_mul]
  ring
end R55
end
end

-- FrameCost
section
noncomputable section
namespace R55
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54
def idx (x : Tile) := (x.pos S0).toNat-origin (frame x)
def gi (x : Tile) (b : Bool) := (x.pos (G0 b)).toNat / 2
theorem dS (x : Tile) : ((origin (frame x)+idx x:ℕ):ℤ)=x.pos S0 := by
  have a (b : Bool) (z : ℤ) (e : Floor b z) :
      (((if b then 1 else 0)+ (z.toNat - if b then 1 else 0):ℕ):ℤ)=z := by
    cases b <;> simp [Floor] at e ⊢ <;> omega
  exact a _ _ (floor_tile x S0)
theorem dG (x : Tile) (b : Bool) : ((2*gi x b+1:ℕ):ℤ)=x.pos (G0 b) := by
  have e := floor_tile x (G0 b)
  obtain ⟨n,g⟩ := x.valid.2.1 b
  unfold gi
  unfold Floor at e
  split at e <;> omega
theorem at_tile (x : Tile) : point (frame x) (gi x false) (gi x true) (idx x) = x := by
  refine Key.ext ?_ ?_
  · rfl
  change loc (frame x) (gi x false) (gi x true) (idx x) = x.pos
  funext v
  refine split_axis (M:=fun w => loc (frame x) (gi x false) (gi x true) (idx x) w=x.pos w)
    (dS x) ?_ (fun _ _ => rfl) v
  rintro (_|_)
  · exact dG x false
  exact dG x true
theorem at_idx (r : Frame) (j k i : ℕ) : idx (point r j k i)=i := by
  unfold idx
  rw [frame_at]
  change ((↑(origin r+i):ℤ).toNat)-_=_
  omega
theorem at_gi (r : Frame) (j k i : ℕ) (b : Bool) :
    gi (point r j k i) b = if b then k else j := by
  unfold gi
  change (loc r j k i (G0 b)).toNat/2=_
  rw [at_g]
  split <;> omega
def baggage (r : Frame) := ∑ a, ∑ b, (r.u a b).natAbs
def weight (r : Frame) := origin r+2+baggage r
theorem point_cost (r : Frame) (j k i : ℕ) :
    cost (point r j k i)=weight r+2*(j+k)+i := by
  unfold cost
  rw [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_sum_type,Fintype.sum_bool,
    Fintype.sum_prod_type]
  change ((↑(origin r+i):ℤ).natAbs)+
    (((↑(2*k+1:ℕ):ℤ).natAbs+(↑(2*j+1:ℕ):ℤ).natAbs)+baggage r)=_
  unfold weight
  omega
end R55
end
end

-- Sheets
section
noncomputable section
namespace R55
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54
open R40.Cut
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable (C : Chart p core home)
def sheet (x : Board p) (r : Frame) : Slab ℂ_[p] :=
  fun j k i => (C.space D).get x (point r j k i)
theorem sheet_ext {x y : Board p} (w : ∀ r, sheet D C x r=sheet D C y r) : x=y := by
  apply (C.space D).ext
  intro v
  have e := congrFun (congrFun (congrFun (w (frame v)) (gi v false)) (gi v true)) (idx v)
  simpa only [sheet,at_tile] using e
theorem sheet_zero (r : Frame) : sheet D C 0 r=allZero :=
  funext fun _ => funext fun _ => funext fun _ => Weight.get_zero _ _
theorem blank {B : Faces Axis} {x : Board p} (w : Marked B x)
    {r : Frame} (e : ¬B r.f) : sheet D C x r=allZero := by
  funext j k i
  exact (row_zero _ _ _).mpr (not_ne_iff.mp (mt (w (point r j k i)) e))
theorem marked_sheet (x : Board p) (B : Faces Axis)
    (w : ∀ r, ¬B r.f → sheet D C x r=allZero) : Marked B x := by
  intro v g
  by_contra t
  have a := congrFun (congrFun (congrFun (w (frame v) t) (gi v false)) (gi v true)) (idx v)
  rw [sheet,at_tile] at a
  exact g ((row_zero _ _ _).mp a)
theorem by_sheet (x : Board p) (r : Frame) :
    sheet D (loose h) (relax D h x) r = sheet D (curveChart h) x r := by
  unfold sheet
  rw [show ((loose h).space D).get _ = _ from relaxed D h x]
end R55
end
end

-- GaussRead
section
noncomputable section
namespace R55
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54
open R40.Cut
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (C : Chart p core home)
def gDer (b : Bool) := if b then D.rawY else D.rawX
theorem g_at (b : Bool) (x : Board p) (r : Frame) (e : r.f (G0 b)=false) :
    sheet D C (R47.diff C D (G0 b) x) r =
      gDer D b (sheet D C x (flag r b true)) := by
  funext j k i
  let t := point r j k i
  have a : t.face (G0 b)=false := e
  change (C.space D).get (R47.diff C D (G0 b) x) t=_
  rw [diff_get,ite_eq_right (show ¬ t.face (G0 b)=true by rw [a];decide),direct,sum_g]
  rw [show t.pos=loc r j k i from rfl]
  unfold t
  rw [at_g,read_g]
  simp only [read_next]
  rw [delta_sum D.pi (fun l => (C.space D).get x (point (flag r b true) (leftNext b j) (rightNext b k) l)) i]
  cases b <;> simp [gDer,Scale.rawX,Scale.rawY,leftNext,rightNext,sheet] <;> exact Or.inl rfl
theorem g_nil (b : Bool) (x : Board p) (r : Frame) (e : r.f (G0 b)=true) :
    sheet D C (R47.diff C D (G0 b) x) r = allZero := by
  funext j k i
  unfold sheet
  rw [diff_get,ite_eq_left (show (point r j k i).face (G0 b)=true from e)]
  rfl
theorem g_ker (b : Bool) (x : Board p) :
    R47.diff C D (G0 b) x=0 ↔
    ∀ r : Frame, r.f (G0 b)=true → gDer D b (sheet D C x r)=allZero := by
  constructor
  · intro a r h
    have e := g_at D C b x (flag r b false) (flag_here r _ _)
    rw [a,sheet_zero,flag_twice,flag_same h] at e
    exact e.symm
  intro v
  apply sheet_ext D C
  intro r
  rw [sheet_zero]
  cases h : r.f (G0 b)
  · rw [g_at _ _ _ _ _ h,v _ (flag_here _ _ _)]
  exact g_nil D C b x r h
end R55
end
end

-- CurveTaps
section
noncomputable section
namespace R56
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55
variable {p : ℕ} (i : Label)
abbrev X := B0 i false
abbrev U := B0 i true
theorem homeX (j : Fin 3) : home (.inr (i,j)) (X i)=Scale.xa j := by
  simp [home,curve,X,atom,S0,B0]
theorem homeU (j : Fin 3) : home (.inr (i,j)) (U i)=Scale.ua j := by
  simp [home,curve,U,atom,S0,B0]
theorem pure_x : curve i 0 = atom (X i) 3 := by
  funext v
  simp [curve,Scale.xa,Scale.ua,powS,X,atom]
theorem load_mixed : load (fun _ => 1) (curve i 1)=6 := by
  rw [curve,load_add,load_add,load_atom,load_atom,load_atom]
  decide
variable {K : Type} [NontriviallyNormedField K] (c : K) (A : (Axis → ℤ) → K) (u : Axis → ℤ)
theorem curve_legs (b : Bool) :
    ∑ j, leg home (B0 i b) c j A u =
      ∑ j : Fin 3, leg home (B0 i b) c (.inr (i,j)) A u := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  have z (a : Bool) (d : Delta) : leg home (B0 i b) c (.inl (a,d)) A u=0 := by
    simp [leg,home,R45.gauss,atom,S0,B0,G0]
  simp only [z,sum_const_zero,zero_add]
  apply sum_eq_single_of_mem i (mem_univ _)
  intro j _ h
  exact sum_eq_zero fun r _ => by simp [leg,home,curve,atom,S0,B0,Ne.symm h]
theorem direct_x :
    direct home (X i) c A u = (u (X i) : K)*A u +
        (c*3*A (shove u (curve i 0))+c*A (shove u (curve i 1))) := by
  rw [direct,curve_legs i c A u false,Fin.sum_univ_three]
  simp only [leg,homeX]
  simp [Scale.xa,home]
theorem direct_u :
    direct home (U i) c A u = (u (U i) : K)*A u +
        (c*4*A (shove u (curve i 1))+c*6*A (shove u (curve i 2))) := by
  rw [direct,curve_legs i c A u true,Fin.sum_univ_three]
  simp only [leg,homeU]
  norm_num [Scale.ua,Scale.xa,home]
end R56
end
end

-- CutX
section
noncomputable section
namespace R56
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55
variable {p : ℕ} (i : Label)
def drop3 (u : Axis → ℤ) (v : Axis) := u v - if v=X i then 3 else 0
def cross3 (u : Axis → ℤ) := shove (drop3 i u) (curve i 1)
theorem drop3_at (u : Axis → ℤ) : drop3 i u (X i)=u (X i)-3 := by simp [drop3]
theorem cross3_at (u : Axis → ℤ) : cross3 i u (X i)=u (X i)-2 := by
  rw [cross3,shove,drop3_at]
  have w : curve i 1 (X i)=1 := homeX i 1
  rw [w]
  omega
theorem push_x (u : Axis → ℤ) (v : Axis) :
    shove u (curve i 0) v = u v + if v=X i then 3 else 0 := by
  rw [shove,pure_x,atom]
  split <;> simp
theorem drop_push (u : Axis → ℤ) : drop3 i (shove u (curve i 0))=u := by
  funext v
  rw [drop3,push_x,add_sub_cancel_right]
theorem push_drop (u : Axis → ℤ) : shove (drop3 i u) (curve i 0)=u := by
  funext v
  rw [push_x,drop3,sub_add_cancel]
theorem core_drop (v : Tile) (h : 3 ≤ v.pos (X i)) :
    core (setAt (X i) false v.face) (drop3 i v.pos) := by
  constructor
  · intro j
    right
    rw [drop3]
    by_cases e : j=X i
    · subst j
      simp only [set_self,Bool.false_eq_true,ite_true,ite_false]
      omega
    rw [set_else e,ite_eq_right e,sub_zero]
    exact (v.valid.1 j).resolve_left Bool.false_ne_true
  apply (band_shove _ (.inr (i,0))).mpr
  rw [home,push_drop]
  exact v.valid.2
end R56
end
end

-- MakeX
section
noncomputable section
namespace R56
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55
variable {p : ℕ} (i : Label)
variable [hp : Fact p.Prime] (D : Scale p) (a : (Axis → ℤ) → ℂ_[p])
def stepX (u : Axis → ℤ) (x y : ℂ_[p]) :=
  (3:ℂ_[p])⁻¹ * (D.c * (a u-(u (X i):ℂ_[p])*x) - y)
def makeX (u : Axis → ℤ) : ℂ_[p] :=
  if _e : 3≤u (X i) then
    stepX i D a (drop3 i u) (makeX (drop3 i u)) (makeX (cross3 i u)) else 0
termination_by (u (X i)).toNat
decreasing_by
  all_goals simp only [drop3_at,cross3_at];omega
theorem makeX_low (u : Axis → ℤ) (h : u (X i)<3) : makeX i D a u=0 := by
  rw [makeX,dite_eq_right (by omega)]
theorem makeX_hi (u : Axis → ℤ) (h : 0 ≤ u (X i)) :
    makeX i D a (shove u (curve i 0)) =
      stepX i D a u (makeX i D a u) (makeX i D a (shove u (curve i 1))) := by
  have b : 3≤shove u (curve i 0) (X i) := by rw [push_x,ite_eq_left rfl];omega
  rw [makeX,dite_eq_left b,cross3,drop_push]
theorem stepX_eq (u : Axis → ℤ) (x y : ℂ_[p]) :
    (u (X i):ℂ_[p])*x+(D.pi*3*stepX i D a u x y+D.pi*y)=a u := by
  have v : D.pi*D.c=1 := mul_inv_cancel₀ D.pi_ne
  unfold stepX
  linear_combination (a u-(u (X i):ℂ_[p])*x)*v
end R56
end
end

-- PriceX
section
noncomputable section
namespace R56
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55
variable {p : ℕ} (i : Label)
def tax (u : Axis → ℤ) := (∑ j, (u j).natAbs) + 96*(u (X i)).natAbs
theorem tax_size (x : Tile) : tax i x.pos ≤ 192*cost x := by
  have h : (x.pos (X i)).natAbs ≤ cost x := single_le_sum
    (f:=fun j => (x.pos j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ _)
  unfold tax cost
  unfold cost at h
  omega
theorem reduced (u : Axis → ℤ) (h : 3≤u (X i)) :
    (∑ j, (drop3 i u j).natAbs) ≤ ∑ j, (u j).natAbs := by
  apply sum_le_sum
  intro j _
  rw [drop3]
  split
  next e => rw [e];omega
  omega
theorem tax_drop (u : Axis → ℤ) (h : 3≤u (X i)) :
    192+tax i (drop3 i u) ≤ tax i u := by
  have := reduced i u h
  rw [tax,tax,drop3_at]
  omega
theorem tax_cross (u : Axis → ℤ) (h : 3≤u (X i)) :
    tax i (cross3 i u) ≤ tax i u := by
  have l := shove_bound (fun _ => 1) (drop3 i u) (curve i 1)
  rw [load_mixed] at l
  simp only [level,one_mul] at l
  have r : (∑ j, (cross3 i u j).natAbs) ≤ (∑ j, (u j).natAbs)+6 :=
    l.trans (Nat.add_le_add_right (reduced i u h) _)
  rw [tax,tax,cross3_at]
  omega
end R56
end
end

-- BoundX
section
noncomputable section
namespace R56
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55
variable {p : ℕ} (i : Label)
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344≤p)
variable (a : (Axis → ℤ) → ℂ_[p])
include h in
theorem x_estimate (u : Axis → ℤ) (x y : ℂ_[p]) {A B : ℝ}
    (t : ‖a u‖ ≤ A) (e : ‖x‖ ≤ A) (z : ‖y‖ ≤ B)
    (l : base D^192 * A ≤ B) : ‖stepX i D a u x y‖ ≤ B := by
  have b : ‖(3:ℂ_[p])‖=1 := by
    simpa only [Nat.cast_ofNat] using cp_unit p (n:=3) (by decide) (by omega)
  have c : ‖D.c‖=base D^192 := by
    rw [D.c_norm,← base_power,← pow_mul]
  rw [stepX,norm_mul,norm_inv,b,inv_one,one_mul,sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_neg,norm_mul,c,sub_eq_add_neg]
  refine max_le ((mul_le_mul_of_nonneg_left ?_ (pow_nonneg (base_pos D).le _)).trans l) z
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_neg,norm_mul]
  exact max_le t ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans e)
include h in
theorem make_bound (M : ℝ) (e : 0≤M)
    (b : ∀ v, ‖a v‖ ≤ base D ^ tax i v*M) (u : Axis → ℤ) :
    ‖makeX i D a u‖ ≤ base D^tax i u*M := by
  have g := base_pos D
  suffices ∀ n : ℕ, ∀ v : Axis → ℤ, (v (X i)).toNat ≤ n →
      ‖makeX i D a v‖ ≤ base D^tax i v*M from this _ u le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv
    by_cases w : 3≤v (X i)
    · rw [makeX,dite_eq_left w]
      apply x_estimate i D h a _ _ _ (b _)
      · exact ih ((drop3 i v (X i)).toNat) (by rw [drop3_at];omega) (drop3 i v) le_rfl
      · exact (ih ((cross3 i v (X i)).toNat) (by rw [cross3_at];omega) (cross3 i v) le_rfl).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (base_large D).le (tax_cross i v w)) e)
      rw [← mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (base_large D).le (tax_drop i v w)) e
    rw [makeX_low i D a _ (by omega),norm_zero]
    positivity
end R56
end
end

-- FormX
section
noncomputable section
namespace R56
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55
variable {p : ℕ} (i : Label)
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
def feed (y : Board p) (f : Axis → Bool) :=
  read ((fineW D h).get y) (setAt (X i) false f)
def raw (y : Board p) (v : Tile) :=
  if v.face (X i) then makeX i D (feed i D h y v.face) v.pos else 0
theorem raw_basis (y : Board p) (v : Tile) (l : raw i D h y v ≠ 0) :
    v.face (X i)=true ∧ 3≤v.pos (X i) := by
  unfold raw at l
  split at l
  next e => exact ⟨e,le_of_not_gt fun g => l (makeX_low _ _ _ _ g)⟩
  exact (l rfl).elim
theorem x_right (y : Board p) (a : ∀ v : Tile, y v ≠ 0 → v.face (X i)=false)
    (x : Board p) (e : (wideW D h).get x=raw i D h y) :
    R47.diff (loose h) D (X i) x = relax D h y := by
  apply (wideW D h).ext
  intro v
  let c := feed i D h y (raised (X i) v)
  have r (u : Axis → ℤ) (g : core (raised (X i) v) u) :
      ((loose h).space D).get x ⟨_,_,g⟩=makeX i D c u := by
    change (wideW D h).get x _=_
    rw [e,raw]
    exact ite_eq_left (show raised (X i) v (X i)=true from set_self _ _ _)
  rw [relaxed,wideW,diff_change _ _ _ core_ready _ _ _ r]
  cases b : v.face (X i)
  · have n : 0≤v.pos (X i) := by
      have e := floor_tile v (X i)
      simpa [Floor,b] using e
    simp only [Bool.false_eq_true,ite_false,direct_x,makeX_hi i D c _ n,stepX_eq]
    change feed i D h y (setAt (X i) true v.face) v.pos=_
    rw [feed,set_twice,set_no b]
    exact read_valid _ v.valid
  exact ((row_zero _ _ _).mpr (not_ne_iff.mp (mt (a v) (by rw [b];decide)))).symm
end R56
end
end

-- SectionX
section
noncomputable section
namespace R56
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55
variable {p : ℕ} (i : Label)
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
theorem feed_bound (y : Board p) (f : Axis → Bool) (u : Axis → ℤ) :
    ‖feed i D h y f u‖ ≤ base D^tax i u*‖y‖ := by
  have k := base_pos D
  unfold feed R47.read
  split
  next e =>
    apply ((fineW D h).size y ⟨_,_,e⟩).trans
    rw [fine_norm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (base_large D).le (Nat.le_add_right _ _)) (norm_nonneg _)
  rw [norm_zero]
  positivity
theorem raw_bound (y : Board p) (v : Tile) :
    ‖raw i D h y v‖ ≤ ‖(wideW D h).val v‖*‖y‖ := by
  rw [raw]
  split
  · apply (make_bound i D h _ _ (norm_nonneg _) (feed_bound i D h y v.face) v.pos).trans
    rw [wide_norm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (base_large D).le (tax_size i v))
      (norm_nonneg _)
  rw [norm_zero]
  positivity
def xSec (y : Board p) := (wideW D h).build (raw i D h y) (raw_bound i D h y)
theorem sec_eq (y : Board p) : (wideW D h).get (xSec i D h y) = raw i D h y :=
  Weight.build_get _ _ _
theorem sec_mark {S : Set Axis} (e : X i∉S) (y : Board p) (a : Marked (lowOn S (X i)) y) :
    Marked (highOn S (X i)) (xSec i D h y) := by
  intro v m
  have q := mt (row_zero (wideW D h) _ v).mp m
  rw [sec_eq] at q
  have g := (raw_basis i D h y v q).1
  by_contra t
  have b (u : Axis → ℤ) : feed i D h y v.face u=0 := by
    by_contra l
    obtain ⟨w,k,r,_⟩ := read_witness (fineW D h) y (f:=setAt (X i) false v.face) (u:=u) l
    have c := ((low_add _ _ e _).mp (a w k)).2
    rw [r,set_twice,set_no g] at c
    exact t c
  apply q
  rw [raw,ite_eq_left g]
  apply norm_le_zero_iff.mp
  have z := make_bound i D h (feed i D h y v.face) 0 le_rfl
    (fun u => by rw [b u,norm_zero,mul_zero]) v.pos
  rwa [mul_zero] at z
end R56
end
end

-- UniqueX
section
noncomputable section
namespace R56
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55
variable {p : ℕ} (i : Label)
variable [hp : Fact p.Prime] (C : Chart p core home) (D : Scale p)
def starts (x : Board p) := ∀ v : Tile, x v≠0 → v.face (X i)=true ∧ 3≤v.pos (X i)
theorem step_zero (x : Board p) (e : R47.diff C D (X i) x=0)
    (v : Tile) (m : v.face (X i)=true) (g : 3≤v.pos (X i))
    (u : ∀ f (a : Axis → ℤ), a (X i)<v.pos (X i) → read ((C.space D).get x) f a=0) : x v=0 := by
  let w : Tile := ⟨_,_,core_drop i v g⟩
  have z : w.face (X i)=false := set_self _ _ _
  have t : raised (X i) w=v.face := (set_twice _ _ _ _).trans (set_no m)
  have r : (C.space D).get (R47.diff C D (X i) x) w=0 := by rw [e,Weight.get_zero]
  have b : w.pos=drop3 i v.pos := rfl
  rw [diff_get,ite_eq_right (show ¬ w.face (X i)=true by rw [z];decide),direct_x,t,b,push_drop] at r
  rw [u _ (drop3 i v.pos) (by rw [drop3_at];omega),u _ (shove (drop3 i v.pos) (curve i 1))
    (by change cross3 i v.pos (X i)<_;rw [cross3_at];omega),read_valid _ v.valid,
    mul_zero,mul_zero,add_zero,zero_add] at r
  exact (row_zero _ _ v).mp ((mul_eq_zero.mp r).resolve_left (mul_ne_zero D.pi_ne (by norm_num)))
theorem initial_unique (x : Board p) (h : starts i x) (e : R47.diff C D (X i) x=0) : x=0 := by
  suffices ∀ n : ℕ, ∀ v : Tile, (v.pos (X i)).toNat≤n → x v=0 from
    box_ext fun v => this _ v le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v q
    by_contra b
    obtain ⟨m,g⟩ := h _ b
    apply b
    apply step_zero i C D x e v m g
    intro f a k
    by_contra l
    obtain ⟨w,s,_,d⟩ := read_witness _ x l
    exact s (ih (w.pos (X i)).toNat (by rw [d];omega) _ le_rfl)
end R56
end
end

-- Exterior
section
noncomputable section
namespace R56
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55
variable {p : ℕ} (i : Label)
def Far (t : Axis) := t≠S0 ∧ t≠X i ∧ t≠U i
theorem inert {t : Axis} (a : Far i t) (j : Seed) (b : home j t≠0) (s : Bool) :
    home j (B0 i s)=0 := by
  rcases j with ⟨r,d⟩|⟨u,k⟩
  · simp [home,R45.gauss,atom,S0,G0,B0]
  by_cases e : i=u
  · subst u
    have l : t≠ B0 i false := a.2.1
    have w : t≠ B0 i true := a.2.2
    exact (b (by simp [home,curve,atom,l,w,a.1])).elim
  simp [home,curve,atom,S0,B0,e]
variable [hp : Fact p.Prime] (C : Chart p core home) (D : Scale p)
theorem keep_other {t : Axis} (a : Far i t) {x : Board p} {v : Tile}
    (m : R47.diff C D t x v ≠ 0) :
    ∃ w : Tile, x w≠0 ∧ ∀ s, w.face (B0 i s)=v.face (B0 i s) ∧
      w.pos (B0 i s)=v.pos (B0 i s) := by
  obtain ⟨_,w,g,e,r⟩ := diff_witness _ _ _ _ _ m
  refine ⟨w,g,fun s => ⟨?_,?_⟩⟩
  · rw [e,raised,set_else]
    cases s
    · exact Ne.symm a.2.1
    exact Ne.symm a.2.2
  rcases r with r|⟨j,l,r⟩
  · rw [r]
  rw [r,shove,inert i a _ l, Nat.cast_zero,add_zero]
theorem stay_initial {t : Axis} (a : Far i t) {x : Board p} (s : starts i x) :
    starts i (R47.diff C D t x) := by
  intro v m
  obtain ⟨w,r,u⟩ := keep_other i C D a m
  have b := s w r
  change v.face (B0 i false)=true ∧ 3≤v.pos (B0 i false)
  rw [← (u false).1,← (u false).2]
  exact b
theorem swap_zero {t : Axis} {x : Board p} (e : R47.diff C D t x=0) :
    R47.diff C D t (R47.diff C D (X i) x)=0 := by
  rw [← mul_apply_eq_comp,(diff_swap C D t core_ready _).eq,mul_apply_eq_comp,e,map_zero]
end R56
end
end

-- XPre
section
noncomputable section
namespace R56
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55
variable {p : ℕ} (i : Label)
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
variable {S : Set Axis}
theorem start_sec (y : Board p) : starts i (xSec i D h y) := by
  intro v w
  have b := mt (row_zero (wideW D h) _ _).mp w
  rw [sec_eq] at b
  exact raw_basis i D h y v b
theorem far_ex (e : ∀ t∈S, Far i t) : X i∉S ∧ U i∉S :=
  ⟨fun g => (e _ g).2.1 rfl,fun g => (e _ g).2.2 rfl⟩
theorem x_pre (e : ∀ t∈S, Far i t) : Pre D h S (X i) := by
  intro y u
  rw [fixed,stay_iff] at u
  have b := x_right i D h y (fun v a => (u.1 v a).2) _ (sec_eq i D h y)
  refine ⟨xSec i D h y,?_,b⟩
  rw [fixed,stay_iff]
  refine ⟨sec_mark i D h (far_ex i e).1 y u.1,?_⟩
  intro t l
  apply initial_unique i (loose h) D _ (stay_initial i _ _ (e _ l) (start_sec i D h y))
  rw [← mul_apply_eq_comp,(diff_swap (loose h) D (X i) core_ready t).eq,mul_apply_eq_comp,
    b,relax_diff,u.2 t l,relax_zero]
theorem x_onto {z : ℂ_[p]} (hz : z≠0) (e : ∀ t∈S, Far i t) :
    Onto (curveChart h) D z S (X i) := Pre.onto D h hz (x_pre i D h e)
end R56
end
end

-- SheetBound
section
noncomputable section
namespace R55
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54
open R40.Cut
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
def G := D.fine (le_trans (by decide : 384≤1344) h)
theorem ball_eq (n : ℕ) (z : ℂ_[p]) :
    (G D h).ball n z ↔ ‖z‖ ≤ base D ^ n := by
  change ‖z‖^8 ≤ D.t^n ↔ _
  rw [← base_power,pow_right_comm]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg (base_pos D).le _) (by decide)
theorem sheet_bound (x : Board p) :
    ∃ N : ℕ, ∀ r, mild (G D h) (N+weight r) 1 2 (sheet D (curveChart h) x r) := by
  obtain ⟨N,n⟩ := pow_unbounded_of_one_lt ‖x‖ (base_large D)
  refine ⟨N,fun r j k i => ?_⟩
  rw [ball_eq]
  apply ((fineW D h).size x (point r j k i)).trans
  rw [fine_norm,point_cost]
  apply (mul_le_mul_of_nonneg_left n.le (pow_nonneg (base_pos D).le _)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (base_large D).le (by omega)
def Allowed (x : Frame → Slab ℂ_[p]) :=
  ∃ N, ∀ r j k i, (G D h).ball (N+192*(weight r+2*(j+k)+i)) (x r j k i)
theorem loose_sheet {x : Frame → Slab ℂ_[p]} (e : Allowed D h x) :
    ∃ y : Board p, ∀ r, sheet D (loose h) y r=x r := by
  obtain ⟨N,n⟩ := e
  let u (v : Tile) := x (frame v) (gi v false) (gi v true) (idx v)
  have l (v : Tile) : ‖u v‖ ≤ ‖(wideW D h).val v‖ * base D^N := by
    rw [wide_norm,← pow_add,add_comm,← ball_eq D h]
    have a := point_cost (frame v) (gi v false) (gi v true) (idx v)
    rw [at_tile] at a
    rw [a]
    exact n _ _ _ _
  let y := (wideW D h).build u l
  have v : ((loose h).space D).get y = u := Weight.build_get _ _ _
  refine ⟨y,fun r => ?_⟩
  funext j k i
  simp only [sheet,v,u,frame_at,at_gi,at_idx,Bool.false_eq_true,ite_false,ite_true]
end R55
end
end

-- SolveG
section
noncomputable section
namespace R55
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54
open R40.Cut
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
def before (b : Bool) : Set Axis := if b then {G0 false} else ∅
theorem fresh (b : Bool) : G0 b∉before b := by cases b <;> simp [before,G0]
def req (b : Bool) (x : Slab ℂ_[p]) := b=true → D.rawX x=allZero
def solveG (b : Bool) (x : Slab ℂ_[p]) :=
  if b then D.hOne allZero x else D.hTwo x
theorem rawX_zero : D.rawX allZero=allZero := by
  funext j k i
  simp [Scale.rawX,allZero,delta]
theorem rawY_zero : D.rawY allZero=allZero := by
  funext j k i
  simp [Scale.rawY,allZero,delta]
theorem solved (b : Bool) {x : Slab ℂ_[p]} (e : req D b x) :
    req D b (solveG D b x) ∧ gDer D b (solveG D b x)=x := by
  cases b
  · exact ⟨fun t => (Bool.false_ne_true t).elim,D.raw_bottom _⟩
  have k := D.raw_middle allZero x ((rawY_zero D).trans (e rfl).symm)
  exact ⟨fun _ => k.1,k.2⟩
theorem zero_ball (n : ℕ) : (G D h).ball n 0 := (G D h).zero n
theorem solveG_bound {n : ℕ} {x : Slab ℂ_[p]} (m : mild (G D h) n 1 2 x) (b : Bool) :
    mild (G D h) (n+4*Scale.margin p+6) 1 4 (solveG D b x) := by
  have a : 384≤p := by omega
  cases b
  · have t := D.hTwo_fine a m
    exact fun j k i => (G D h).mono (by omega) (t j k i)
  have z : mild (G D h) n 1 2 allZero := fun _ _ _ => zero_ball D h _
  have t := D.hOne_fine a z m
  exact fun j k i => (G D h).mono (by omega) (t j k i)
end R55
end
end

-- ApplyG
section
noncomputable section
namespace R55
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54
open R40.Cut
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
open Classical in
def applied (b : Bool) (x : Board p) (r : Frame) : Slab ℂ_[p] :=
  if highOn (before b) (G0 b) r.f then
    solveG D b (sheet D (curveChart h) x (flag r b false)) else allZero
theorem same_weight (r : Frame) (b a : Bool) : weight (flag r b a)=weight r := by
  rw [weight,origin_flag]
  rfl
theorem applied_bound (b : Bool) (x : Board p) : Allowed D h (applied D h b x) := by
  obtain ⟨n,w⟩ := sheet_bound D h x
  refine ⟨n+4*Scale.margin p+6,fun r j k i => ?_⟩
  rw [applied]
  split
  · have v := solveG_bound D h (w (flag r b false)) b j k i
    rw [same_weight] at v
    exact (G D h).mono (by omega) v
  exact zero_ball D h _
theorem absent {b : Bool} {x : Board p} {r : Frame}
    (g : ¬highOn (before b) (G0 b) r.f) : applied D h b x r=allZero := by
  rw [applied,ite_eq_right g]
theorem active {b : Bool} {x : Board p} {r : Frame}
    (e : ∀ i∈before b, R47.diff (curveChart h) D i x=0)
    (g : highOn (before b) (G0 b) r.f) :
    req D b (applied D h b x r) ∧
    gDer D b (applied D h b x r) = sheet D (curveChart h) x (flag r b false) := by
  rw [applied,ite_eq_left g]
  apply solved
  rintro rfl
  apply (g_ker D (curveChart h) false x).mp (e _ (by simp [before]))
  rw [flag_other _ _ _ _ (by decide)]
  exact g.1 _ (by simp [before])
end R55
end
end

-- GPre
section
noncomputable section
namespace R55
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54
open R40.Cut
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
theorem gpre (b : Bool) : Pre D h (before b) (G0 b) := by
  intro x u
  rw [fixed,stay_iff] at u
  obtain ⟨y,w⟩ := loose_sheet D h (applied_bound D h b x)
  refine ⟨y,?_,?_⟩
  · rw [fixed,stay_iff]
    refine ⟨marked_sheet D (loose h) _ _ (fun r a => (w _).trans (absent D h a)),?_⟩
    cases b
    · intro i hi
      exact (show False from hi).elim
    intro i hi
    have v : i=G0 false := by simpa [before] using hi
    subst i
    rw [g_ker]
    intro r _
    rw [w]
    by_cases a : highOn (before true) (G0 true) r.f
    · exact (active D h u.2 a).1 rfl
    rw [absent D h a]
    exact rawX_zero D
  apply sheet_ext D (loose h)
  intro r
  rw [by_sheet]
  by_cases g : lowOn (before b) (G0 b) r.f
  · have v : highOn (before b) (G0 b) (flag r b true).f :=
      ((low_add _ _ (fresh b) _).mp g).2
    rw [g_at _ _ _ _ _ g.2,w,(active D h u.2 v).2,flag_twice,flag_same g.2]
  rw [blank _ _ u.1 g]
  cases a : r.f (G0 b)
  · have e : ¬highOn (before b) (G0 b) (flag r b true).f :=
      fun e => g ((low_add _ _ (fresh b) _).mpr ⟨a,e⟩)
    rw [g_at _ _ _ _ _ a,w,absent D h e]
    cases b
    · exact rawX_zero D
    exact rawY_zero D
  exact g_nil _ _ _ _ _ a
theorem g_onto {z : ℂ_[p]} (hz : z≠0) (b : Bool) :
    Onto (curveChart h) D z (before b) (G0 b) :=
  Pre.onto D h hz (gpre D h b)
end R55
end
end

-- GaussFold
section
noncomputable section
namespace R57
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56
open R40.Cut
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
def foldV (v : V ℂ_[p]) := D.pack false false (lifted v.val)
def scalar (j k : ℕ) := D.factor false j*D.factor false k
theorem scalar_ne (j k : ℕ) : scalar D j k ≠ 0 := mul_ne_zero (D.factor_ne _ _) (D.factor_ne _ _)
theorem fold_at (v : V ℂ_[p]) (j k i : ℕ) :
    foldV D v j k i=scalar D j k*v.val (j+k) i := rfl
theorem fold_inj : Function.Injective (foldV D) := by
  intro x y a
  have b := D.inject false false a
  exact Subtype.ext (funext fun j => congrFun (congrFun b j) 0)
theorem fold_zero : foldV D 0=allZero := D.pack_zero _ _
theorem top_iff (x : Slab ℂ_[p]) :
    D.rawX x=allZero ∧ D.rawY x=allZero ↔ ∃ v : V ℂ_[p], x=foldV D v := by
  rw [D.raw_top]
  exact ⟨fun ⟨v,g,e⟩ => ⟨⟨v,g⟩,e⟩,fun ⟨v,e⟩ => ⟨v.val,v.property,e⟩⟩
variable (C : Chart p core home)
def Paired (x : Board p) := ∀ r, ∃ v, sheet D C x r=foldV D v
open Classical in
def removeG (x : Board p) (r : Frame) : V ℂ_[p] :=
  if e : ∃ v, sheet D C x r=foldV D v then e.choose else 0
theorem Paired.eq {x : Board p} (e : Paired D C x) (r : Frame) :
    sheet D C x r=foldV D (removeG D C x r) := by
  rw [removeG,dite_eq_left (e r)]
  exact (e r).choose_spec
theorem Paired.closed {x : Board p} (e : Paired D C x) (b : Bool) :
    R47.diff C D (G0 b) x=0 := by
  rw [g_ker]
  intro r _
  have t := (top_iff D _).mpr (e r)
  cases b
  · exact t.1
  exact t.2
end R57
end
end

-- PairSheets
section
noncomputable section
namespace R57
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56
open R40.Cut
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
variable (C : Chart p core home) {x : Board p}
theorem paired_of (a : ∀ b, R47.diff C D (G0 b) x=0)
    (e : ∀ v : Tile, x v≠0 → ∀ b, v.face (G0 b)=true) : Paired D C x := by
  intro r
  by_cases g : ∀ b, r.f (G0 b)=true
  · exact (top_iff D _).mp
      ⟨(g_ker D C false x).mp (a _) _ (g _),(g_ker D C true x).mp (a _) _ (g _)⟩
  exact ⟨0,(blank D C (B:=fun f => ∀ b, f (G0 b)=true) e g).trans (fold_zero D).symm⟩
theorem eq_removed (r : Frame) (v : V ℂ_[p]) (e : sheet D C x r=foldV D v) :
    removeG D C x r=v := by
  have g : ∃ a, sheet D C x r=foldV D a := ⟨v,e⟩
  rw [removeG,dite_eq_left g]
  exact fold_inj D (g.choose_spec.symm.trans e)
theorem removed_blank (r : Frame) (e : sheet D C x r=allZero) :
    removeG D C x r=0 := eq_removed D C r _ (e.trans (fold_zero D).symm)
theorem Paired.at_point (a : Paired D C x) (r : Frame) (j k l : ℕ) :
    (C.space D).get x (point r j k l)=scalar D j k*(removeG D C x r).val (j+k) l := by
  change sheet D C x r j k l=_
  rw [a.eq,fold_at]
end R57
end
end

-- StripGrowth
section
noncomputable section
namespace R57
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56
open R40.Cut
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
variable (h : 1344 ≤ p)
theorem removed_growth (x : Board p) (a : Paired D (curveChart h) x) :
    ∃ N, ∀ r, space (G D h) (N+weight r) (removeG D (curveChart h) x r) := by
  obtain ⟨n,b⟩ := sheet_bound D h x
  refine ⟨n+2*Scale.margin p,fun r => ?_⟩
  obtain ⟨v,f,e,g⟩ := D.fine_top (by omega) (b r) ((top_iff D _).mpr (a r))
  have l := eq_removed D (curveChart h) r ⟨v,f⟩ e
  rw [l]
  rw [show n+2*Scale.margin p+weight r=n+weight r+2*Scale.margin p by omega]
  exact g
def Controlled (v : Frame → V ℂ_[p]) :=
  ∃ N, ∀ r, space (G D h) (N+192*weight r) (v r)
theorem lift_allowed {v : Frame → V ℂ_[p]} (g : Controlled D h v) :
    Allowed D h (fun r => foldV D (v r)) := by
  obtain ⟨n,a⟩ := g
  refine ⟨n+2*Scale.margin p,fun r j k i => ?_⟩
  have u := (D.pack_fine (by omega) false false
    (lift_bound (G D h) (z:=(v r).val) (a r))).1 j k i
  exact (G D h).mono (by omega) u
theorem install {v : Frame → V ℂ_[p]} (g : Controlled D h v) :
    ∃ x : Board p, Paired D (loose h) x ∧ removeG D (loose h) x=v := by
  obtain ⟨x,e⟩ := loose_sheet D h (lift_allowed D h g)
  exact ⟨x,fun r => ⟨v r,e r⟩,funext fun r => eq_removed D (loose h) r _ (e r)⟩
end R57
end
end

-- Ribbon
section
noncomputable section
namespace R57
open R44 R45 R46 R47 R48 R49 R50 R51 R40.PAdic Finset Filter Topology R52 R54 R55 R56
open R40.Cut R40.Fibre
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
abbrev VTab (p : ℕ) [Fact p.Prime] := Table (V ℂ_[p])
def XE (d : ℕ) (y : VTab p) :=
  ∀ (n j : ℕ), j+d+2 ≤ 3*n → ∀ a b,
    (j:ℂ_[p])*(y (n-1) (j-1)).val a b +
    (D.pi*3*(y n (j+2)).val a b+D.pi*(y n j).val a (b+1)) = 0
def UE (x y : VTab p) :=
  ∀ (n j : ℕ), j+3 ≤ 3*n → ∀ a b,
    (6*(n:ℂ_[p])-5-2*(j:ℂ_[p]))*(x (n-1) j).val a b +
    (D.pi*4*(x n (j+1)).val a (b+1)+D.pi*6*(x n j).val a (b+1)) =
      (y n j).val a b
theorem c_pi : D.c*D.pi=1 := inv_mul_cancel₀ D.pi_ne
theorem x_equiv (d : ℕ) (x : VTab p) :
    XE D d x ↔ ∀ (n j : ℕ), j+d+2≤3*n → vx D.c x n j=0 := by
  have r (n j a b : ℕ) :
      D.c*((j:ℂ_[p])*(x (n-1) (j-1)).val a b +
        (D.pi*3*(x n (j+2)).val a b + D.pi*(x n j).val a (b+1))) =
      (vx D.c x n j).val a b := by
    rw [vx_raw]
    linear_combination (3*(x n (j+2)).val a b + (x n j).val a (b+1))*c_pi D
  constructor
  · intro h n j g
    exact Subtype.ext (funext fun a => funext fun b => by rw [← r,h _ _ g,mul_zero];rfl)
  intro h n j g a b
  apply mul_left_cancel₀ (show D.c≠0 from inv_ne_zero D.pi_ne)
  rw [r,h _ _ g,mul_zero]
  rfl
end R57
end
end
