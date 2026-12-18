import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Advance

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section
open Slots Function

variable {I J : Type} {D : Polynomial K} {n : ℕ}

lemma plainT_exposed (hd : Mono D) (e : ℕ)
    (v : XCore ((I × Tail n) × ℕ) e D → K) :
    (plainT hd v) ∘ expose I n e D =
      onLeft (Full n) (plainT hd) (v ∘ expose I n e D) := by
  funext z
  obtain ⟨⟨⟨⟨i,r⟩,s⟩,k⟩,u⟩ := z
  let w : XCore I e D → K := fun j => exposeRow n e D v (j,u)
  let a := (((i,(residual.symm u).1),(residual.symm u).2),r)
  exact (xPlain_t hd v w a (i,r) 1 (fun s k => (one_mul _).symm) s k).trans (one_mul _)

lemma xMatrix_exposed (hd : Mono D) (e : ℕ) (A : Fin (e-1) → BiPoly)
    (v : XCore ((I × Tail n) × ℕ) e D → K) :
    (xMatrix hd e A v) ∘ expose I n e D =
      onLeft (Full n) (xMatrix hd e A) (v ∘ expose I n e D) := by
  funext z
  obtain ⟨⟨⟨⟨i,r⟩,s⟩,k⟩,u⟩ := z
  let w : XCore I e D → K := fun j => exposeRow n e D v (j,u)
  let a := ((i,(residual.symm u).1),(residual.symm u).2)
  simp only [comp_apply,onLeft,xMatrix,Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  exact (xPlain_local hd ((A j).coeff r.val) (xRow e j v) (xRow e j w) a i 1
    (fun s k => (one_mul _).symm) s k).trans (one_mul _)

lemma xPart_offset (hd : Mono D) (r : Fin D.natDegree) (f : UVCore I D → K) (g : UVCore J D → K)
    (i : I) (j : J) (t : ℤ) (h : ∀ s m, f ((i,s),m) = g ((j,s),m+t)) (s m) :
    plainMulPart hd r f ((i,s),m) = plainMulPart hd r g ((j,s),m+t) := by
  unfold plainMulPart
  split
  · simp only [plainPart,h]
  simp only [Pi.sub_apply,plainShift,plainPart,Finset.sum_apply,Pi.smul_apply,h,
    show m-1+t = m+t-1 by omega]

lemma xPoly_offset (hd : Mono D) (P : Polynomial K) (f : UVCore I D → K) (g : UVCore J D → K)
    (i : I) (j : J) (t : ℤ) (h : ∀ s m, f ((i,s),m) = g ((j,s),m+t)) (s m) :
    plainPoly hd P f ((i,s),m) = plainPoly hd P g ((j,s),m+t) := by
  simp only [plainPoly,Finset.sum_apply,Pi.smul_apply]
  refine sum_congr rfl fun r hr => ?_
  clear hr
  congr 1
  induction r generalizing s m with
  | zero => exact h s m
  | succ r ih =>
    simp only [iterate_succ_apply',plainMulT,Finset.sum_apply]
    exact sum_congr rfl fun r _ => xPart_offset hd r _ _ i j t ih s m

lemma xTwist_exposed (hd : Mono D) (e M : ℕ)
    (v : XCore ((I × Tail n) × ℕ) e D → K) :
    (xTwist Gamma hd e M v) ∘ expose I n e D =
      Gamma • shiftH (onLeft (Full n)
        (fun f => (-(M:K)) • (plainUnshift D)^[M+1] (plainPoly hd (Polynomial.derivative D) f))
        (v ∘ expose I n e D)) := by
  funext z
  obtain ⟨⟨⟨⟨i,r⟩,s⟩,k⟩,u⟩ := z
  let a := (((i,(residual.symm u).1),(residual.symm u).2),r)
  let w : XCore I e D → K := fun j => exposeRow n e D v (j,u - Action.coord none)
  have hh : (residual.symm u).2 = u none := rfl
  change (Gamma * (-(M:K))) *
    plainPoly hd (Polynomial.derivative D) (xPrev e M v) ((a,s),k+1) = _
  rw [Pi.smul_apply,smul_eq_mul,shiftH]
  by_cases h : u none = 0
  · have h0 : ∀ s m, xPrev e M v ((a,s),m) = (1:K) * (0 : UVCore (I × Fin (e-1)) D → K) (((i,r),s),m) :=
      fun s m => by simp only [xPrev,a,hh,ite_eq_left h,Pi.zero_apply,mul_zero]
    rw [xPlain_local hd _ _ _ _ _ _ h0,xPlain_empty,Pi.zero_apply,ite_eq_left h,mul_zero,mul_zero,mul_zero]
  · have h1 : ∀ s m, xPrev e M v ((a,s),m) = w (((i,r),s),m+M) := by
      intro s m
      simp only [a,xPrev,w,hh,ite_eq_right h,exposeRow,comp_apply,expose,Equiv.coe_fn_mk,
        residual_minus]
    rw [ite_eq_right h,xPoly_offset hd _ _ _ _ _ _ h1]
    change _ = Gamma * (-(M:K) *
      (plainUnshift D)^[M+1] (plainPoly hd (Polynomial.derivative D) w) (((i,r),s),k))
    rw [← HVar.TBlock.shifted_iter,HVar.TBlock.shifted,mul_assoc,
      show k + 1 + (M:ℤ) = k + ((M+1:ℕ):ℤ) by omega]

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots MvPolynomial

variable {n : ℕ} {h : Data c G D}

def slideTail (m : Full (n+1)) (z : I × Tail n) :=
  (downBy (freeTail m) z.2).map (fun u => (z.1,u))

def rawTerm (m : Full (n+1)) : Op (Body I n) :=
  baseMul (Polynomial.X^(m (blockLoc 0 0))) ∘ rowMove (slideTail m) (fun _ => 1) (m none)

def xTerm (hd : Mono D) (e : ℕ) (m : Full (n+1)) :
    Op (XCore ((I × Tail n) × ℕ) e D) :=
  plainPoly hd (Polynomial.X^(m (blockLoc 0 0))) ∘ xMove e (slideTail m) (fun _ => 1) (m none)

def rawFree (Q : BPoly n) : Op (Body I n) :=
  ∑ m ∈ Q.support, Q.coeff m • rawTerm m

def xFree (hd : Mono D) (e : ℕ) (Q : BPoly n) :
    Op (XCore ((I × Tail n) × ℕ) e D) :=
  ∑ m ∈ Q.support, Q.coeff m • xTerm hd e m

lemma Transfer.free (Q : BPoly n) :
    Transfer (MidWt d n) h M (rawFree Q) (xFree h.hd G.natDegree Q) := by
  apply Transfer.sum
  intro m _
  apply Transfer.smul
  apply (Transfer.poly _).comp
  apply Transfer.move _ _ _ (total (freeTail m)) (by simp)
  rintro ⟨i,a⟩ j he
  unfold slideTail at he
  cases hj : downBy (freeTail m) a with
  | none => simp [hj] at he
  | some b =>
    simp only [hj,Option.map_some,Option.some.injEq] at he
    subst j
    have := downBy_le _ _ _ hj
    simp only [MidWt,pairWt]; omega

lemma unpack_term (i : I) (m : Full (n+1)) (f : Body I n → K) :
    unpack i (rawTerm m f) = freeSrcAct m (unpack i f) := by
  have h1 : unpack i (rowMove (slideTail m) (fun _ => 1) (m none) f) =
      rowMove (downBy (freeTail m)) (fun _ => 1) (m none) (unpack i f) := by
    funext z
    obtain ⟨⟨⟨⟨⟨r,k⟩,v⟩,w⟩,b⟩,t,x⟩ := z
    cases he : downBy (freeTail m) r <;>
      simp [rowMove,slideTail,unpack,takeBody,he]
  rw [rawTerm,Function.comp_apply,freeSrcAct,← h1]
  rfl

lemma unpack_free (i : I) (Q : BPoly n) (f : Body I n → K) :
    unpack i (rawFree Q f) = freeSrc Q (unpack i f) := by
  funext z
  simp only [unpack,rawFree,freeSrc,Finset.sum_apply,Pi.smul_apply]
  exact sum_congr rfl fun m _ => congrArg (Q.coeff m • ·) (congrFun (unpack_term i m f) z)

lemma xFree_eval (hd : Mono D) (e : ℕ) (Q : BPoly n)
    (v : XCore ((I × Tail n) × ℕ) e D → K) (z : XCore ((I × Tail n) × ℕ) e D) :
    xFree hd e Q v z = polyTest (fun m => xTerm hd e m v z) Q := by
  conv_rhs => rw [Q.as_sum,map_sum]
  simp only [xFree,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,polyTest_monomial]

lemma xFree_add (hd : Mono D) (e : ℕ) (P Q : BPoly n)
    (v : XCore ((I × Tail n) × ℕ) e D → K) :
    xFree hd e (P+Q) v = xFree hd e P v + xFree hd e Q v := by
  funext z
  simp only [xFree_eval,map_add,Pi.add_apply]

lemma xFree_smul (hd : Mono D) (e : ℕ) (a : K) (Q : BPoly n)
    (v : XCore ((I × Tail n) × ℕ) e D → K) :
    xFree hd e (a • Q) v = a • xFree hd e Q v := by
  funext z
  simp only [xFree_eval,map_smul,Pi.smul_apply]

def fullMul (Q : MvPolynomial (Label n) K) : Op (Full n) := fun f z =>
  polyTest (fun m => if m ≤ z then f (z-m) else 0) Q

lemma advance_inj : Function.Injective (advance (n := n)) := by
  intro i j h
  cases i <;> cases j <;> simp [advance,next_inj.eq_iff] at *
  assumption

lemma pushed (m : Label n →₀ ℕ) (r : ℕ) :
    let m' := Finsupp.single (blockLoc (0:Fin (n+1)) 0) r + m.mapDomain advance
    m' (blockLoc 0 0) = r ∧ m' none = m none ∧ freeTail m' = fun i => m (some i) := by
  have hr : blockLoc 0 0 ∉ Set.range (advance (n := n)) := by
    rintro ⟨(_ | i),hi⟩ <;> simp [advance,nextIdx,blockLoc] at hi
  have hn : m.mapDomain advance none = m none :=
    Finsupp.mapDomain_apply_of_injective advance_inj m none
  refine ⟨by simp [Finsupp.mapDomain_of_notMem_range _ _ hr],
    by simp [blockLoc,hn],?_⟩
  funext i
  have hh : m.mapDomain advance (blockLoc i.1.succ i.2) = m (some i) :=
    Finsupp.mapDomain_apply_of_injective advance_inj m (some i)
  simp [freeTail,hh,show blockLoc i.1.succ i.2 ≠ blockLoc 0 0 by
    simp [blockLoc]]

def backShift (m : Full n) (z : I × Tail n) :=
  (downBy (fun i => m (some i)) z.2).map (fun u => (z.1,u))

lemma residual_le (m : Full n) (z : Tail n) (k : ℕ) :
    m ≤ residual (z,k) ↔ (fun i => m (some i)) ≤ z ∧ m none ≤ k :=
  ⟨fun h => ⟨fun i => h (some i),h none⟩,fun h l => by
    cases l with
    | none => exact h.2
    | some i => exact h.1 i⟩

lemma expose_shift (e : ℕ) (D : Polynomial K) (m : Full n)
    (v : XCore ((I × Tail n) × ℕ) e D → K) :
    exposeRow n e D (xMove e (backShift m) (fun _ => 1) (m none) v) =
      onRight (XCore I e D) (fun f z => if m ≤ z then f (z-m) else 0) (exposeRow n e D v) := by
  funext z
  obtain ⟨⟨⟨⟨i,r⟩,s⟩,l⟩,u⟩ := z
  obtain ⟨⟨z,k⟩,rfl⟩ := (residual (L := ChainBlock n)).surjective u
  have hu : residual.symm (residual (z,k)-m) = (z-(fun i => m (some i)),k-m none) := rfl
  simp only [exposeRow,Function.comp_apply,onRight,expose,Equiv.coe_fn_mk,Equiv.symm_apply_apply,
    xMove,backShift,downBy,one_mul,hu,residual_le]
  split_ifs <;> simp_all; omega

lemma expose_free (hd : Mono D) (e : ℕ) (Q : MvPolynomial (Label n) K) (r : ℕ)
    (v : XCore ((I × Tail n) × ℕ) e D → K) :
    exposeRow n e D (xFree hd e (X (blockLoc 0 0)^r * rename advance Q) v) =
      onLeft (Full n) (plainPoly hd (Polynomial.X^r))
        (onRight (XCore I e D) (fullMul Q) (exposeRow n e D v)) := by
  induction Q using MvPolynomial.induction_on' with
  | add P Q hp hq =>
    have hh : fullMul (P+Q) = fullMul P + fullMul Q := by
      funext f z; simp only [fullMul,map_add,Pi.add_apply]
    rw [map_add,mul_add,xFree_add,hh]
    change exposeRow n e D (xFree hd e (X (blockLoc 0 0)^r * rename advance P) v) +
      exposeRow n e D (xFree hd e (X (blockLoc 0 0)^r * rename advance Q) v) = _
    rw [hp,hq]
    funext z
    exact (congrFun (xPlain_add hd (Polynomial.X^r)
        (fun j => onRight _ (fullMul P) (exposeRow n e D v) (j,z.2))
        (fun j => onRight _ (fullMul Q) (exposeRow n e D v) (j,z.2))) z.1).symm
  | monomial m a =>
    have hm := pushed m r
    dsimp only at hm
    have hu : xFree hd e (X (blockLoc 0 0)^r * rename advance (monomial m a)) v =
        a • plainPoly hd (Polynomial.X^r) (xMove e (backShift m) (fun _ => 1) (m none) v) := by
      funext z
      rw [xFree_eval,rename_monomial,X_pow_eq_monomial,monomial_mul_monomial,
        one_mul,polyTest_monomial,xTerm,Function.comp_apply]
      have hu : slideTail (I := I) ((Finsupp.single (blockLoc 0 0) r + m.mapDomain advance : Label (n+1) →₀ ℕ) : Full (n+1)) = backShift m := by
        funext z
        rw [slideTail,backShift,hm.2.2]
      simp only [hu,hm.1,hm.2.1,Pi.smul_apply,smul_eq_mul]
    rw [hu]
    change a • exposeRow n e D (plainPoly hd (Polynomial.X^r)
      (xMove e (backShift m) (fun _ => 1) (m none) v)) = _
    rw [expose_poly,expose_shift]
    funext z
    have hh : fullMul (monomial m a) =
        a • (fun (f : Full n → K) z => if (m : Full n) ≤ z then f (z-(m : Full n)) else 0) := by
      funext f u
      rw [fullMul,polyTest_monomial];rfl
    rw [hh]
    exact (congrFun (xPlain_const hd (Polynomial.X^r) a
      (fun j => if (m : Full n) ≤ z.2 then exposeRow n e D v (j,z.2-(m : Full n)) else 0)) z.1).symm

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots MvPolynomial
variable {n : ℕ} {ι L : Type} [Fintype ι] [Fintype L]
    {U : Type} [Fintype U] {P : MvPolynomial (Label n) K}

lemma full_shift (i : Label n) (f : Full n → K) (u : Full n) :
    fullMul (X i * P) f (u + Action.coord i) = fullMul P f u := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [mul_add,fullMul,map_add] at *; rw [hp,hq]
  | monomial m a =>
    rw [fullMul,fullMul,X,monomial_mul_monomial,one_mul,polyTest_monomial,polyTest_monomial]
    have he : ((Finsupp.single i 1 + m : Label n →₀ ℕ) : Full n) =
        (m : Full n) + Action.coord i := by
      funext s
      by_cases hs : s = i <;> simp [Action.coord,hs,add_comm]
    simp only [he,add_le_add_iff_right,add_tsub_add_eq_tsub_right]

lemma log_view {T R : Finset (Label n)} {a : L → K} {W : L → Full n}
    (i : Label n) (hl : i ∈ R ∨ i ∈ T) (f : Full n → K) (u : Full n) :
    rawMixed T R a W i f u =
      ((u i : K) + half 3 T i) * f u + Gamma * fullMul (X i * pderiv i (phaseForm a W)) f u := by
  have hh : rawMixed T R a W i = rawPlain T a W i := by
    rcases hl with h | h <;> simp [rawMixed,h]
  rw [hh,rawPlain_apply,fullMul,← phase_test,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => by unfold Gamma; ring)

def inert (j : ChainBlock n) (f : Full n → K) (u : Full n) :=
  if j.2 ∈ sixMask then ((u (some j):K)+1/2)*f u
  else ((u (some j)+1:ℕ):K)*f (u + Action.coord (some j))

lemma action_apply (b : ι → Poly) (Δ : Poly) (M : ℕ) (z : K)
    (j : ChainBlock n) (f : OCV (Label n)) (u : Full n) :
    (action (phase b Δ n M z) (some j) f).val u =
      inert j f.val u + Gamma * fullMul (mixedTerm (fullSixForm b Δ) j M) f.val u := by
  let P := phase b Δ n M z
  have hd : pderiv (some j) P = basicTerm (fullSixForm b Δ) j M :=
    fullChain_deriv _ _ z j.1 j.2
  have ht : some j ∈ chainPlusMask n ↔ j.2 ∈ sixMask := by
    simp [chainPlusMask,chainBodyMask]
  change rawMixed (chainPlusMask n) {none} (weigh P) (extraIndices P) (some j) f.val u = _
  by_cases hh : j.2 ∈ sixMask
  · rw [log_view _ (.inr (ht.mpr hh)),canonical,hd,mixedTerm,ite_eq_left hh,
      inert,ite_eq_left hh]
    simp [half,ht,hh]
  rw [plain_shifted _ _ _ _ _ (mt ht.mp hh) (by simp),inert,ite_eq_right hh,
    mixedTerm,ite_eq_right hh,← hd,← full_shift (some j),fullMul,
    phase_test (fun m => if m ≤ u + Action.coord (some j) then f.val (u + Action.coord (some j) - m) else 0)
      (weigh P) (extraIndices P) (some j),canonical]

lemma action_h (b : ι → Poly) (Δ : Poly) (M : ℕ) (z : K)
    (f : OCV (Label n)) (u : Full n) :
    (action (phase b Δ n M z) none f).val u =
      (u none:K)*f.val u + Gamma * fullMul (eulerPoly n M z) f.val u := by
  let P := phase b Δ n M z
  have hd : X none * pderiv none P = eulerPoly n M z := by
    rw [show P = fullChainForm n (fullSixForm b Δ) (edgeOver K n M) z from rfl,
      fullChainForm,map_add,map_sum,sum_eq_zero,pderiv_mul,pderiv_X_self,
      one_mul,map_add,pderiv_C,pderiv_rename_zero _ _ (fun i => by simp),add_zero,
      mul_zero,add_zero,zero_add,eulerPoly]
    intro i _
    exact pderiv_rename_zero _ _ (fun j => by simp [blockLoc]) _
  change rawMixed (chainPlusMask n) {none} (weigh P) (extraIndices P) none f.val u = _
  rw [log_view _ (.inl (mem_singleton_self _)),canonical,hd]
  simp [half,chainPlusMask]

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots MvPolynomial
variable {n : ℕ}

lemma full_X (u : Label n) (x : Cell I n → K) (z : Cell I n) :
    onRight I (fullMul (X u)) x z =
      if z.2 u=0 then 0 else x (z.1,z.2 - Action.coord u) := by
  rw [onRight,fullMul,X,polyTest_monomial,one_mul]
  have he : ((Finsupp.single u 1 : Label n →₀ ℕ) : Full n) = Action.coord u := by
    funext i
    simp [Finsupp.single_apply,Action.coord,eq_comm]
  have hh : Action.coord u ≤ z.2 ↔ z.2 u ≠ 0 := by
    constructor
    · intro hl
      have := hl u
      simp [Action.coord] at this
      omega
    · intro hl i
      by_cases hi : i = u
      · simp [Action.coord,hi];omega
      · simp [Action.coord,hi]
  simp only [he,hh,ne_eq,ite_not]

lemma full_mul_h (n : ℕ) (x : Cell I n → K) :
    onRight I (fullMul (X none)) x = shiftH x := funext (full_X none x)

lemma full_mul_front (n : ℕ) (x : Cell I n → K) :
    onRight I (fullMul (frontLabel n)) x = lead n x := by
  cases n with
  | zero =>
    funext z
    simp [onRight,fullMul,frontLabel,frontT,lead]
  | succ n =>
    rw [frontLabel,frontT,rename_X]
    exact funext (full_X _ x)

lemma full_mul_h_left (Q : MvPolynomial (Label n) K) (x : Cell I n → K) :
    onRight I (fullMul (X none * Q)) x = shiftH (onRight I (fullMul Q) x) := by
  funext z
  rw [onRight,shiftH]
  split
  · rename_i h
    unfold fullMul
    induction Q using MvPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add,map_add,hp,hq,add_zero]
    | monomial m a =>
      rw [X,monomial_mul_monomial,polyTest_monomial]
      split
      · rename_i hl
        have := hl none
        simp [h] at this
      · simp
  · rename_i h
    have he : z.2 - Action.coord none + Action.coord none = z.2 := by
      apply tsub_add_cancel_of_le
      rintro (_|i)
      · simp [Action.coord];omega
      · simp [Action.coord]
    exact (congrArg (fullMul (X none * Q) (fun i => x (z.1,i))) he.symm).trans
      (full_shift none _ _)

variable {e : ℕ}

abbrev freshFree (hd : Mono D) (e : ℕ) (Q : BPoly n)
    (v : XCore ((I × Tail n) × ℕ) e D → K) :=
  exposeRow n e D (xFree hd e Q v)

lemma fresh_add (hd : Mono D) (P Q : BPoly n)
    (v : XCore ((I × Tail n) × ℕ) e D → K) :
    freshFree hd e (P+Q) v = freshFree hd e P v + freshFree hd e Q v := by
  unfold freshFree
  rw [xFree_add]
  rfl

lemma fresh_zero (hd : Mono D) (v : XCore ((I × Tail n) × ℕ) e D → K) :
    freshFree hd e 0 v = 0 := by
  funext z
  simp [freshFree,exposeRow,xFree_eval]

lemma fresh_tail (hd : Mono D) (Q : MvPolynomial (Label n) K)
    (v : XCore ((I × Tail n) × ℕ) e D → K) :
    freshFree hd e (rename advance Q) v =
      onRight (XCore I e D) (fullMul Q) (exposeRow n e D v) := by
  have hu := expose_free hd e Q 0 v
  rw [pow_zero,one_mul] at hu
  refine hu.trans ?_
  funext z
  simp only [onLeft,HVar.TBlock.x_pow]
  rfl

lemma fresh_pow (hd : Mono D) (r : ℕ)
    (v : XCore ((I × Tail n) × ℕ) e D → K) :
    freshFree hd e (X none * X (blockLoc 0 0)^r) v =
      onLeft (Full n) (plainPoly hd (Polynomial.X^r)) (shiftH (exposeRow n e D v)) := by
  have hu := expose_free hd e (X none) r v
  rw [rename_X,show advance (n := n) none = none from rfl,mul_comm (X _ ^ r),
    full_mul_h] at hu
  exact hu

lemma fresh_mixed (hd : Mono D)
    (v : XCore ((I × Tail n) × ℕ) e D → K) :
    freshFree hd e (X none * X (blockLoc 0 0)) v =
      onLeft (Full n) (plainPoly hd Polynomial.X) (shiftH (exposeRow n e D v)) := by
  simpa only [pow_one] using fresh_pow hd 1 v

lemma fresh_cross (hd : Mono D)
    (v : XCore ((I × Tail n) × ℕ) e D → K) :
    freshFree hd e (X none * (X (blockLoc 0 0) * rename advance (frontLabel n))) v =
      onLeft (Full n) (plainPoly hd Polynomial.X)
        (shiftH (lead n (exposeRow n e D v))) := by
  have hu := expose_free hd e (X none * frontLabel n) 1 v
  rw [map_mul,rename_X,show advance (n := n) none = none from rfl,pow_one,pow_one,
    mul_left_comm (X (blockLoc 0 0)),full_mul_h_left,full_mul_front] at hu
  exact hu

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots HVar FullMoment.Kummer
variable {m k n : ℕ} {S : Polynomial K} {B : Fin (G.natDegree-1) → BiPoly}
    {h : Data c G D} {ι : Type} [Fintype ι] {b : ι → Poly} {Δ : Poly} {z : K}

def freshOp (l : ChainBlock n) (u : I × Tail n) :=
  (fNext l u.2).map (fun j => (u.1,j))

def rawBase (l : ChainBlock n) : Stack.Op (Body I n) :=
  rowMove (freshOp l) (fun u => fCoeff l u.2) 0

def xBase (e : ℕ) (l : ChainBlock n) : Stack.Op (XCore ((I × Tail n) × ℕ) e D) :=
  xMove e (freshOp l) (fun u => fCoeff l u.2) 0

lemma Transfer.fresh (l : ChainBlock n) :
    Transfer (MidWt d n) h M (rawBase l) (xBase G.natDegree l) := by
  apply Transfer.move _ _ _ 0 (fun _ => fCoeff_norm _ _)
  rintro ⟨i,u⟩ j he
  unfold freshOp at he
  cases ha : fNext l u with
  | none => simp [ha] at he
  | some y =>
    simp only [ha,Option.map_some,Option.some.injEq] at he
    subst j
    have := fNext_le _ _ _ ha
    simp only [MidWt,pairWt];omega

lemma unpack_base (i : I) (l : ChainBlock n) (f : Body I n → K) :
    unpack i (rawBase l f) = rowMove (fNext l) (fCoeff l) 0 (unpack i f) := by
  funext z
  obtain ⟨⟨⟨⟨⟨r,k⟩,v⟩,w⟩,b⟩,t,x⟩ := z
  cases he : fNext l r <;> simp [rawBase,freshOp,rowMove,unpack,takeBody,he]

lemma expose_base (e : ℕ) (l : ChainBlock n)
    (v : XCore ((I × Tail n) × ℕ) e D → K) (i : XCore I e D) (u : Full n) :
    exposeRow n e D (xBase e l v) (i,u) =
      inert l (fun z => exposeRow n e D v (i,z)) u := by
  obtain ⟨⟨r,t⟩,rfl⟩ := (residual (L := ChainBlock n)).surjective u
  have hm : residual.symm (residual (r,t) + Action.coord (some l)) = (r + Action.coord l,t) := by
    ext <;> simp [residual,lineIndex,Action.coord]
  have hh : residual (r,t) (some l) = r l := rfl
  by_cases hl : l.2 ∈ sixMask <;>
    simp [inert,xBase,xMove,fNext,fCoeff,freshOp,hl,exposeRow,expose,hm,hh]

lemma shift_left {L : Stack.Op I} (hL : L 0 = 0) (v : Cell I n → K) :
    onLeft (Full n) L (shiftH v) = shiftH (onLeft (Full n) L v) := by
  funext z
  by_cases hz : z.2 none = 0
  · simpa only [onLeft,shiftH,ite_eq_left hz] using! congrFun hL z.1
  simp [onLeft,shiftH,hz]

variable {hm : k+(n+1)=m} {p : RowLayer V G.natDegree D k (n+1)}
    {F : Label m → Module.End K V}
    {E : Label m → Module.End K (RowTag (MidWt (rowDegree G.natDegree D k) n) G D)}
    {u : Complement (E (places hm).x)
      (embedChain (MidWt (rowDegree G.natDegree D k) n) G.natDegree D)}

lemma Stage.spare (hs : Stage h b Δ M z S B hm p F) (l : ChainBlock n)
    (f : Raw (MidWt (rowDegree G.natDegree D k) n) c) :
    (strip (p.chart h.hc) F (advancing hm (fIndex l)) f).val =
      rawBase l f.val + Gamma • rawFree (fPotential (fullSixForm b Δ) l M) f.val := by
  have hv (i : Rows G.natDegree D k) (x : V) :
      column p i (F (advancing hm (fIndex l)) x) =
      action (phase b Δ (n+1) M z) (fIndex l) (column p i x) := by
    apply Subtype.ext
    funext y
    simpa [fIndex,blockLoc,beside] using congrFun (hs.fresh (l.1.succ,l.2) i x) y
  apply byColumn
  intro i
  rw [slice_strip p h.hc (canonical_first b Δ n M z) (l := fIndex l)
    (by simp [fIndex,blockLoc]) hv,fView_tail (canonical_first b Δ n M z),
    unpack_extend]
  change _ = unpack i (rawBase l f.val) +
    Gamma • unpack i (rawFree (fPotential (fullSixForm b Δ) l M) f.val)
  rw [unpack_free,unpack_base]

lemma Stage.move_fresh (hs : Stage h b Δ M z S B hm p F)
    (hi : Intertwine h (p.chart h.hc) (places hm) F M E) (l : ChainBlock n)
    (i : Rows G.natDegree D (k+1))
    (v : RowOut (MidWt (rowDegree G.natDegree D k) n) G D) :
    let p' : RowLayer _ G.natDegree D (k+1) n := exposeChart (rowDegree G.natDegree D k) n G D
    (column p' i (reducedOp E u (advancing (nextProof hm) (some l)) v)).val =
      (action (phase b Δ n M z) (some l) (column p' i v)).val +
        fun w => beside h.hd G.natDegree (k+1) l (p' v).val (i,w) := by
  have hl := hi.act (u := u) (places_fresh hm l)
    ((Transfer.fresh l).add ((Transfer.free (fPotential (fullSixForm b Δ) l M)).smul Gamma))
    (hs.spare l) v
  rw [advancing_succ] at hl
  dsimp only
  funext w
  rw [Pi.add_apply,action_apply]
  change exposeRow n G.natDegree D (reducedOp E u _ v).val (i,w) =
    inert l (fun z => exposeRow n G.natDegree D v.val (i,z)) w +
      Gamma * onRight _ (fullMul (mixedTerm (fullSixForm b Δ) l M))
        (exposeRow n G.natDegree D v.val) (i,w) +
      beside h.hd G.natDegree (k+1) l (exposeRow n G.natDegree D v.val) (i,w)
  rw [hl]
  change exposeRow n G.natDegree D (xBase G.natDegree l v.val) (i,w) +
    Gamma * freshFree h.hd G.natDegree (fPotential (fullSixForm b Δ) l M) v.val (i,w) = _
  erw [expose_base,fPotential_next,fresh_add,fresh_tail,Pi.add_apply,mul_add,← add_assoc,beside]
  by_cases ht : l.1.val=0 ∧ l.2=0
  · rw [ite_eq_left ht,ite_eq_left ht,fresh_mixed]
    have hz : plainPoly h.hd Polynomial.X (0 : XCore (Rows G.natDegree D k) G.natDegree D → K) = 0 :=
      map_zero (xPlain_map h.hd _ _)
    rw [shift_left hz,hooked,leftX,rowX,rowPoly,rowOn_last]
    rfl
  rw [ite_eq_right ht,ite_eq_right ht,fresh_zero]
  simp
  rfl

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots HVar FullMoment.Kummer
variable {m k n : ℕ} {S : Polynomial K} {B : Fin (G.natDegree-1) → BiPoly}
    {h : Data c G D} {ι : Type} [Fintype ι] {b : ι → Poly} {Δ : Poly} {z : K}

def linkAfter (hd : Mono D) (e M k n : ℕ) : Stack.Op (Basis e D (k+1) n) :=
  Gamma • (shiftH ∘ (pull n (rowLift e D (potential hd e M k)) +
    pull n (rowX hd e (k+1) (Fin.last k)) ∘ pull n (rowLift e D (leftX hd e k))))

def hookAfter (hd : Mono D) (e k n : ℕ) : Stack.Op (Basis e D (k+1) n) :=
  Gamma • (shiftH ∘ pull n (rowLift e D (leftX hd e k)))

lemma relay_linked (h : Data c G D) (k n M : ℕ) :
    RowRel h M (linked h.hd G.natDegree M k (n+1))
      (linkAfter h.hd G.natDegree M k n) := by
  unfold linked linkAfter
  apply Relay.smul
  apply Relay.comp Relay.shiftH
  apply Relay.add (relay_pull (potential_band h.hd _ _ _))
  apply Relay.comp _ (relay_pull (leftX_band h.hd _ _))
  unfold pull rowX rowPoly
  rw [rowOn_last]
  exact Relay.lead

lemma relay_hooked (h : Data c G D) (k n M : ℕ) :
    RowRel h M (hooked h.hd G.natDegree k (n+1))
      (hookAfter h.hd G.natDegree k n) :=
  (Relay.shiftH.comp (relay_pull (leftX_band h.hd _ _))).smul _

lemma plain_move (hd : Mono D) (P : Polynomial K)
    (v : Cell (UVCore I D) n → K) :
    onLeft (Full n) (plainPoly hd P) (shiftH v) =
      shiftH (onLeft (Full n) (plainPoly hd P) v) :=
  shift_left (map_zero (xPlain_map hd I P)) v

lemma shift_add (f g : Cell I n → K) :
    shiftH (f+g) = shiftH f + shiftH g := by
  funext z; simp [shiftH]; split <;> simp

lemma shift_smul (a : K) (f : Cell I n → K) :
    shiftH (a • f) = a • shiftH f := by
  funext z; simp [shiftH]

lemma iter_unshift (D : Polynomial K) (M : ℕ) (f : UVCore I D → K) (j : I)
    (s : Fin D.natDegree) (l : ℤ) :
    (plainUnshift D)^[M] f ((j,s),l) = f ((j,s),l+M) := by
  induction M generalizing l with
  | zero => simp
  | succ M ih =>
    rw [Function.iterate_succ',Function.comp_apply,plainUnshift,ih,Nat.cast_succ]
    congr 2; omega

lemma expose_prev (e M : ℕ) (v : XCore ((I × Tail n) × ℕ) e D → K) :
    exposeRow n e D (xPrev e M v) =
    shiftH (onLeft (Full n) ((plainUnshift D)^[M]) (exposeRow n e D v)) := by
  funext z
  obtain ⟨⟨⟨⟨i,r⟩,s⟩,k⟩,u⟩ := z
  have hh : (residual.symm u).2 = u none := rfl
  simp only [shiftH,exposeRow,Function.comp_apply,expose,Equiv.coe_fn_mk,xPrev,onLeft,
    iter_unshift,residual_minus,hh]

def scaleH (v : Cell I n → K) (z : Cell I n) := (z.2 none:K) * v z

lemma expose_euler (e M : ℕ) (v : XCore ((I × Tail n) × ℕ) e D → K) :
    exposeRow n e D (xEuler Gamma e M v) =
    scaleH (exposeRow n e D v) +
      Gamma • shiftH (onLeft (Full n) ((plainUnshift D)^[M]) (exposeRow n e D v)) := by
  rw [← expose_prev]
  rfl

end
end FullMoment.Forms.Stack
