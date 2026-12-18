import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.StageEuler
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.FullRun
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.StageEnds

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

open MvPolynomial in
lemma fresh_time (hd : Mono D) (e M : ℕ) (v : XCore ((I × Tail n) × ℕ) e D → K) :
    freshFree hd e (timePotential (n := n) 0 M) v =
      ((M:K)+2) • shiftH (onLeft (Full n) (plainPoly hd (Polynomial.X^(M+1)))
        (exposeRow n e D v)) + shiftH (lead n (exposeRow n e D v)) := by
  have hp : (X none * (((M+2:ℕ) : BPoly n) * X (blockLoc 0 0)^(M+1))) =
      ((M:K)+2) • (X none * X (blockLoc 0 0)^(M+1)) := by
    rw [← C_mul',map_add,map_ofNat,map_natCast,Nat.cast_add,Nat.cast_ofNat]
    ring
  have hq : (X none * rename advance (frontLabel n)) =
      rename advance (X none * frontLabel n) := by rw [map_mul,rename_X];rfl
  rw [time_head,hp,hq,fresh_add,fresh_tail,full_mul_h_left,full_mul_front]
  have hs (P : BPoly n) : freshFree hd e (((M:K)+2) • P) v =
      ((M:K)+2) • freshFree hd e P v := by
    unfold freshFree;rw [xFree_smul];rfl
  rw [hs,fresh_pow,plain_move]



def anti (hd : Mono D) (M : ℕ) (v : UVCore I D → K) :=
  (-(M:K)) • (plainUnshift D)^[M+1] (plainPoly hd (Polynomial.derivative D) v)

abbrev linePart (e k n : ℕ) (D : Polynomial K) :=
  Cell (XCore (Rows e D k) e D) n

def liftLeft (hd : Mono D) (e k n : ℕ) : Stack.Op (linePart e k n D) :=
  pull n (rowLift e D (leftX hd e k))

def lastDir (hd : Mono D) (e k M n : ℕ) : Stack.Op (linePart e k n D) :=
  tailDir hd e M n (Fin.last k)

lemma time_last (hd : Mono D) (e k M n : ℕ) (v : linePart e k n D → K) :
    lastDir hd e k M n v =
      ((M:K)+2) • onLeft (Full n) (plainPoly hd (Polynomial.X^(M+1))) v +
        onLeft (Full n) (anti hd M) v + liftLeft hd e k n v + lead n v := by
  rw [lastDir,tailDir,rowDir,neighbors_last,rowGrad,rowOn_last,ite_eq_left (by simp)]
  rfl

def hookCast (hd : Mono D) (e k n : ℕ) : Stack.Op (linePart e k n D) :=
  hookAfter hd e k n

lemma combine_time (hd : Mono D) (M e k : ℕ)
    (v : XCore ((Rows e D k × Tail n) × ℕ) e D → K)
    (hv : exposeRow n e D (xTwist Gamma hd e M v) =
      Gamma • shiftH (onLeft (Full n) (anti hd M) (exposeRow n e D v))) :
    exposeRow n e D (xTwist Gamma hd e M v) +
      (Gamma • freshFree hd e (timePotential (n := n) 0 M) v +
        hookCast hd e k n (exposeRow n e D v)) =
      Gamma • shiftH (lastDir hd e k M n (exposeRow n e D v)) := by
  rw [hv,fresh_time,time_last]
  have hh : hookCast hd e k n (exposeRow n e D v) = Gamma • shiftH (liftLeft hd e k n (exposeRow n e D v)) := rfl
  rw [hh]
  simp only [shift_add,shift_smul,smul_add]
  abel

variable {hm : k+(n+1)=m} {p : RowLayer V G.natDegree D k (n+1)}
    {F : Label m → Module.End K V}
    {E : Label m → Module.End K (RowTag (MidWt (rowDegree G.natDegree D k) n) G D)}
    {u : Complement (E (places hm).x)
      (embedChain (MidWt (rowDegree G.natDegree D k) n) G.natDegree D)}

lemma Stage.strip_time (hs : Stage h b Δ M z S B hm p F) (hG : G = fRoots b)
    (hD : D = liftUni Δ)
    {L : Stack.Op (Body (Rows G.natDegree D k) n)}
    (hL : Into (hooked h.hd G.natDegree k (n+1)) L)
    (f : Raw (MidWt (rowDegree G.natDegree D k) n) c) :
    (strip (p.chart h.hc) F (advancing hm (blockLoc 0 0)) f).val =
      DT0 G D f.val +
      (Gamma • rawFree (timePotential (n := n) 0 M) f.val + L f.val) := by
  subst G D
  have ht (i : Rows (fRoots b).natDegree (liftUni Δ) k) (v : V) :
      (column p i (F (advancing hm (blockLoc 0 0)) v)).val =
        (action (phase b Δ (n+1) M z) (blockLoc 0 0) (column p i v)).val +
          (fun l => hooked h.hd (fRoots b).natDegree k (n+1) (p v).val (i,l)) := by
    simpa only [blockLoc,beside,Fin.val_zero,and_self,ite_true] using hs.fresh (0,0) i v
  conv_rhs => rw [← add_assoc]
  apply byColumn
  intro i
  rw [slice_add h.hc (canonical_first b Δ n M z) (l := blockLoc 0 0) (by simp [blockLoc])
    hL ht,fView_dt (canonical_first b Δ n M z),unpack_extend]
  change _ = DT0 (fRoots b) (liftUni Δ) (unpack i f.val) +
    Gamma • unpack i (rawFree (timePotential (n := n) 0 M) f.val) + unpack i (L f.val)
  rw [unpack_free]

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

lemma expose_add (e : ℕ) (x y : XCore ((I × Tail n) × ℕ) e D → K) :
    exposeRow n e D (x+y) = exposeRow n e D x + exposeRow n e D y := rfl

lemma time_expose (hd : Mono D) (e : ℕ) (S : Polynomial K) (A : Fin (e-1) → BiPoly)
    (x a y : XCore ((I × Tail n) × ℕ) e D → K)
    (hy : plainPoly hd S y =
      plainPoly hd S (plainT hd x + a) + xMatrix hd e A x) :
    onLeft (Full n) (plainPoly hd S) (exposeRow n e D y) =
      onLeft (Full n) (fun f => plainPoly hd S (plainT hd f) + xMatrix hd e A f)
        (exposeRow n e D x) + onLeft (Full n) (plainPoly hd S) (exposeRow n e D a) := by
  have h1 : exposeRow n e D (plainT hd x) =
      onLeft (Full n) (plainT hd) (exposeRow n e D x) := plainT_exposed hd e x
  have h2 : exposeRow n e D (xMatrix hd e A x) =
      onLeft (Full n) (xMatrix hd e A) (exposeRow n e D x) := xMatrix_exposed hd e A x
  rw [← expose_poly,hy,xPlain_add,expose_add,expose_add,expose_poly,expose_poly,
    h1,h2,add_right_comm]
  rfl

lemma time_last_eq (hd : Mono D) (e M : ℕ) (S : Polynomial K) (A : Fin (e-1) → BiPoly)
    (x a y : XCore ((Rows e D k × Tail n) × ℕ) e D → K)
    (hy : plainPoly hd S y =
      plainPoly hd S (plainT hd x + a) + xMatrix hd e A x)
    (ha : exposeRow n e D a = Gamma • shiftH (lastDir hd e k M n (exposeRow n e D x))) :
    pull n (rowS hd e S (k+1) (Fin.last k)) (exposeRow n e D y) =
    timeRhs hd e M n S A (Fin.last k) (exposeRow n e D x) := by
  have ht := time_expose hd e S A x a y hy
  rw [ha] at ht
  unfold timeRhs rowS rowPoly rowA
  rw [rowOn_last,rowOn_last]
  exact ht

variable {hm : k+(n+1)=m} {p : RowLayer V G.natDegree D k (n+1)}
    {F : Label m → Module.End K V}
    {E : Label m → Module.End K (RowTag (MidWt (rowDegree G.natDegree D k) n) G D)}
    {u : Complement (E (places hm).x)
      (embedChain (MidWt (rowDegree G.natDegree D k) n) G.natDegree D)}

lemma Stage.move_head (hs : Stage h b Δ M z S B hm p F)
    (hi : Intertwine h (p.chart h.hc) (places hm) F M E)
    (hG : G = fRoots b) (hD : D = liftUni Δ)
    (hx : ExactX (lineDeg (MidWt (rowDegree G.natDegree D k) n)) G h.he h.hd)
    (hdx : DX h E (places hm).x) (hT : TProjection G h.he S B)
    (v : RowOut (MidWt (rowDegree G.natDegree D k) n) G D) :
    pull n (rowS h.hd G.natDegree S (k+1) (Fin.last k))
      (exposeChart _ n G D (reducedOp E u (Stack.old (nextProof hm) (Fin.last k)) v)).val =
    timeRhs h.hd G.natDegree M n S B (Fin.last k) (exposeChart _ n G D v).val := by
  obtain ⟨L,R,hL,hR,hr⟩ := relay_hooked h k n M
  have ht := hi.time (u := u) (places_time hm) hx hdx
    (((Transfer.free (timePotential (n := n) 0 M)).smul Gamma).add hR)
    (hs.strip_time hG hD hL) hT v
  rw [old_last hm]
  refine time_last_eq h.hd G.natDegree M S B v.val _ _ ht ?_
  have hr' : exposeRow n G.natDegree D (R v.val) =
      hookCast h.hd G.natDegree k n (exposeRow n G.natDegree D v.val) := hr v.val
  refine Eq.trans ?_
    (combine_time h.hd M G.natDegree k v.val (xTwist_exposed h.hd _ M v.val))
  rw [← hr']
  rfl


theorem Stage.step (hs : Stage h b Δ M z S B hm p F)
    (hM : 0 < M) (hG : G = fRoots b) (hD : D = liftUni Δ)
    (hS : Bound S 1) (hB : ∀ j l, Bound ((B j).coeff l) 1) (hT : TProjection G h.he S B)
    {e : Order (Label m)} (hf : Flat e (live m k) F)
    (hx : ExactX (lineDeg (MidWt (rowDegree G.natDegree D k) n)) G h.he h.hd) :
    ∃ (E : Label m → Module.End K (RowTag (MidWt (rowDegree G.natDegree D k) n) G D))
      (u : Complement (E (places hm).x)
        (embedChain (MidWt (rowDegree G.natDegree D k) n) G.natDegree D)),
      ReducesBy (live m k) F (live m (k+1)) (reducedOp E u) 5 (h.push (p.chart h.hc) M u) ∧
      DX h E (places hm).x ∧
      Stage h b Δ M z S B (nextProof hm) (exposeChart (rowDegree G.natDegree D k) n G D)
        (reducedOp E u) := by
  have h0 := hs.input hM hG hD
  obtain ⟨E,u,hr,hdx,hi⟩ := h0.reduce h hf hx
  rw [places_done hm] at hr
  refine ⟨E,u,hr,hdx,⟨?_,hs.move_fresh hi,hs.move_euler hi⟩⟩
  intro i
  cases i using Fin.lastCases with
  | last => exact hs.move_head hi hG hD hx hdx hT
  | cast j => exact hs.move_old h0 hi hS hB j

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum Dwork Finset FullMoment.Affine Koszul Filter Slots
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d a : I → ℕ}
  {G : BiPoly} {D : Polynomial K} {c M n l B : ℕ} {q : ℝ}
open HVar FullMoment.Kummer

variable {m k : ℕ} {S : Polynomial K} {A : Fin (G.natDegree-1) → BiPoly}
    {h : Data c G D} {ι : Type} [Fintype ι] {b : ι → Poly} {Δ : Poly} {z : K}
    {w : Order (Label m)}

open TgfqtLongProof

lemma extend_run (ha : Advances (Fintype.equivFin (Label m)) h b Δ M z S A) :
    FullRun m h b Δ M z S A := by
  refine ⟨Stage.initial h S A (canonical _),ha,?_⟩
  intro V _ _ p F hs
  exact hs.finish

theorem fast_chain {s : ℕ} (hs : 1 ≤ s) {b : Fin (2*s) → Poly}
    (hb : Function.Injective b) {P : Poly}
    (hp : P.Monic) (hsq : Squarefree P) (hpos : 0 < P.natDegree)
    (hdiv : ∀ i l, i ≠ l → ∃ m : ℕ, b i - b l ∣ P^m) (m : ℕ) :
    ∃ (M d : ℕ) (u : FF 3 d 1), 0 < d ∧ FastChain b P m M u := by
  have hd := liftUni_mono hp hpos
  have hn : 1 < Fintype.card (Fin (2*s)) := by rw [Fintype.card_fin]; omega
  have hg : 1 < (fRoots b).natDegree := by rw [fRoots,Connection.roots_degree]; exact hn
  have h₀ := good_for b (by omega) hd
  have hsep := Connection.compatible_lift hb (by omega) hdiv
  obtain ⟨B,hB,hx⟩ := Window.swift_exists hb hg hd h₀.weight h₀.bound rfl hsep
  let c := B + ∑ i, (b i).natDegree
  have hc : B ≤ c := Nat.le_add_right _ _
  have hG := Good.of_lift (u := b) (by omega) hd (hB.trans_le hc) (fun i =>
    (single_le_sum (f:=fun j => (b j).natDegree) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans (Nat.le_add_left _ _))
  have h : Data c (fRoots b) (liftUni P) :=
    ⟨hG.weight,hG.deg,Connection.roots_monic _,hG.bound,hd⟩
  have hReg : XRegular h.he c := ⟨h.hc,h.hp,h.hG⟩
  have hExact {I : Type} (d : I → ℕ) (ht : Tendsto d cofinite atTop) :
      ExactX d (fRoots b) h.he h.hd := Window.exact_X hb hg hd h.hc h.hG rfl hsep ht
  obtain ⟨S,N,_,hS,hS₁,hu⟩ := hsep
  obtain ⟨U,_,hU,he⟩ := hu 1 1
  simp only [pow_one] at he
  obtain ⟨A,hA,hT⟩ := XRegular.uniform_bounded hb rfl hReg hg hS hS₁
  refine chain_of_runs (h := h) hsq hU he hA (hx c hc) (fun M hM z => extend_run ?_)
  intro k n V _ _ hm p F ht hf
  have htend : Tendsto (lineDeg (MidWt (rowDegree (fRoots b).natDegree (liftUni P) k) n))
      cofinite atTop := deg_prod (deg_prod (row_tail _ _ _) (total_tendsto _)) nat_proper
  exact ht.step hM rfl rfl hS₁ hA hT hf (hExact _ htend)

end
end FullMoment.Forms.Stack
