import Mathlib
import Conjectures.Erdos.P52.Part013
import Conjectures.Erdos.P52.Part014
import Conjectures.Erdos.P52.Part015
import Conjectures.Erdos.P52.Part016
import Conjectures.Erdos.P52.Part017
import Conjectures.Erdos.P52.Part018

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

set_option maxHeartbeats 4000000 in
lemma Step.progress (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    500*(Q*G.cross (fun v => f (p v))) ≤ 495*(Q*G.cross p) + Nat.card V + 2*(m*k) := by
  let c (i j) := if f i = i ∧ f j = j then Q*wt G p i j else 0
  let u (i j) := if f i = i then 0 else Q*wt G p i j
  have main : Q*G.cross p ≤ (∑ i, ∑ j, c i j) + 2*(∑ i, ∑ j, u i j) := by
    rw [two_mul,← sum_degree]
    conv_rhs => rhs;rhs;rw [sum_comm]
    simp only [degree,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    dsimp [c,u]
    rw [wt_symm G p j i]
    split_ifs <;> first | omega | tauto
  have attached : (∑ i, ∑ j, u i j) ≤ 64*Q * ∑ i, wt G p i (f i) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases e : f i = i
    · simp [u,e]
    simp only [u,ite_eq_right e,← mul_sum]
    exact (Nat.le_add_right _ _).trans (h.heavy i e).2
  have pairs : 64*(∑ i, ∑ j, c i j) ≤ 6*(Q*G.cross p + Nat.card V) + 12*(m*k) := by
    simpa only [mul_sum,c,mul_ite,mul_zero,mul_assoc] using h.centers hp hm hs
  have save := Nat.mul_le_mul_left Q h.removed
  rw [mul_add,mul_left_comm] at save
  rw [mul_assoc 64] at attached
  omega

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

set_option maxHeartbeats 4000000 in
theorem iterates (G : Map V) (n : V → I) (hn : Function.Injective n)
    (p : ℕ → V → I) (p0 : p 0 = n) {b r Q a K}
    (step : ∀ t < r, ∃ f, Step G (p t) Q f ∧ p (t+1) = fun v => f (p t v))
    (ha : 2*a ≤ Q) (hb : 8*a ≤ 2^b) (hr : 100*b ≤ r)
    (size : 65^r * (Q*4+1) ≤ K) : Cut G n (p r) a K := by
  have ok (t) (ht : t ≤ r) :
      Led G n (p t) ∧ ∀ i, load G (p t) Q i ≤ 65^t * (Q*4+1) := by
    induction t with
    | zero =>
      rw [p0,pow_zero,one_mul]
      exact ⟨Led.base G n hn,load_singleton G n hn Q⟩
    | succ t ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      obtain ⟨f,hf,e⟩ := step t ht
      rw [e,pow_succ',mul_assoc]
      exact ⟨hf.led a,fun i => (hf.load_le i).trans (Nat.mul_le_mul_left _ (b i))⟩
  have cap (t) (ht : t ≤ r) (i) : load G (p t) Q i ≤ K :=
    ((ok t ht).2 i).trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) ht)).trans size)
  have fin := (ok r le_rfl).1
  refine ⟨fin.part,fin.leader,fun i => ?_,fun k hk => ?_⟩
  · rw [← vol_card]
    exact (Nat.le_add_left ..).trans (cap r le_rfl i)
  apply shrink (fun t => G.cross (p t)) ha hb hr (G.cross_le _)
  intro t ht
  obtain ⟨f,hf,e⟩ := step t ht
  rw [e]
  have one := hf.progress (ok t ht.le).1.part (cap t ht.le) hk
  omega

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

def batches (a : ℕ) := Nat.log 2 a + 4
def rounds (a : ℕ) := 100*batches a

set_option maxHeartbeats 4000000 in
lemma enough (a : ℕ) : 8*a ≤ 2^batches a := by
  have q := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  rw [pow_succ] at q
  rw [batches,pow_add]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma growth {a : ℕ} (ha : 2 ≤ a) :
    65^rounds a * (100*a*4+1) ≤ a^3510 := by
  have low : 2^batches a ≤ a^5 := by
    rw [batches,pow_add,show (5:ℕ) = 1+4 from rfl,pow_add a,pow_one]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) (Nat.pow_le_pow_left ha _)
  have height : 65^rounds a ≤ a^3500 := calc
    _ ≤ (2^7)^rounds a := Nat.pow_le_pow_left (by decide) _
    _ = (2^batches a)^700 := by
      have e : 7*rounds a = batches a*700 := by unfold rounds;omega
      exact (pow_mul (2:ℕ) 7 (rounds a)).symm.trans
        ((congrArg (fun t : ℕ => (2:ℕ)^t) e).trans (pow_mul _ _ _))
    _ ≤ (a^5)^700 := Nat.pow_le_pow_left low _
    _ = _ := by rw [← pow_mul]
  have factor : 100*a*4+1 ≤ a^10 := by
    have f := Nat.mul_le_mul_right a (Nat.pow_le_pow_left ha 9)
    rw [pow_succ a 9]
    omega
  rw [show (3510:ℕ) = 3500+10 from rfl,pow_add]
  exact Nat.mul_le_mul height factor

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

open Function
abbrev Label (M t : ℕ) := (Fin (t+1) → Fin M) × (Fin t → Round.Label M)
variable {M t : ℕ}

def Test (Q : ℕ) (e : Env (Fin M × Label M t)) :=
  e.self.2.1 0 = e.self.1 ∧
  ∀ i : Fin t,
    Round.Test Q (e.map fun x => (x.1,x.2.1 i.castSucc,x.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge (e.self.2.2 i)

def key (r : Label M t) := r.1 (Fin.last t)

variable {V : Type} [Fintype V] (G : Map V) (n : V → Fin M)

def Valid (Q : ℕ) (a : V → Label M t) := ∀ v, Test Q (G.env (fun u => (n u,a u)) v)

set_option maxHeartbeats 4000000 in
lemma certificate (hn : Injective n) (Q : ℕ) (hq : 0 < Q)
    {a b K : ℕ} (ha : 2*a ≤ Q) (hb : 8*a ≤ 2^b) (ht : 100*b ≤ t)
    (hK : 65^t * (Q*4+1) ≤ K) :
    (∃! s : V → Label M t, Valid G n Q s) ∧
      ∀ s : V → Label M t, Valid G n Q s → Cut G n (key ∘ s) a K := by
  let State := {p // Led G n p}
  choose c ok only using fun p : State => Round.valid Q hn p.property
  choose f step nxt using fun p : State => Round.step Q hq hn p.property (ok p)
  let first : State := ⟨n,Led.base G n hn⟩
  let run (p : State) : State := ⟨fun v => f p (p.val v),(step p).led p.property⟩
  let P : ℕ → State := Nat.rec first (fun _ => run)
  let s (v : V) : Label M t := (fun i => (P i.val).val v,fun i => c (P i.val) v)
  have nextKey i v : (P (i+1)).val v = Round.merge (c (P i) v) := (nxt (P i) v).symm
  have pass : Valid G n Q s := fun v => ⟨rfl,fun i => ⟨ok (P i.val) v,nextKey i.val v⟩⟩
  have force (w : V → Label M t) (h : Valid G n Q w) : w = s := by
    let A (i : Fin (t+1)) := (fun v => (w v).1 i) = (P i.val).val
    have data (i : Fin t) (a : A i.castSucc) :
        (fun v => (w v).2 i) = c (P i.val) := by
      apply only (P i.val)
      change (fun v => (w v).1 i.castSucc) = (P i.val).val at a
      rw [← a]
      exact fun v => ((h v).2 i).1
    have all i : A i := by
      induction i using Fin.induction with
      | zero => exact funext fun v => (h v).1
      | succ i ih =>
        exact funext fun v => (((h v).2 i).2.trans (congrArg Round.merge
          (congrFun (data i ih) v))).trans (nextKey i.val v).symm
    exact funext fun v => Prod.ext (funext fun i => congrFun (all i) v)
      (funext fun i => congrFun (data i (all _)) v)
  refine ⟨⟨s,pass,force⟩,fun w hw => ?_⟩
  rw [force w hw]
  exact iterates G n hn (fun t => (P t).val) rfl
    (fun i _ => ⟨_,step (P i),rfl⟩) ha hb ht hK

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

variable {V : Type} {M : ℕ} {G : Map V} {root : V → Bool} {p : V → Label M}

variable {n s : V → ℕ}

set_option maxHeartbeats 4000000 in
lemma Prefix.window (a : Prefix G root p s n) (t : Totals G p (fun _ => 1) s)
    (x : ℕ) (v : V) (lo : n v ≤ x) (hi : x < n v + s v) :
    ∃ y, n y = x := by
  induction v using (measure (fun v => x - n v)).wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with eq|strict
    · exact ⟨v,eq⟩
    rw [t v] at hi
    obtain ⟨i,b,c⟩ := four _ (subpay G p s v) _ strict hi
    change n v + start G p s v i ≤ x at b
    change x < n v + start G p s v i + subpay G p s v i at c
    have edge : child G p v i := by
      by_contra no
      rw [subpay,ite_eq_right no] at c
      omega
    rw [← (a v).2 i edge] at b c
    rw [subpay,ite_eq_left edge] at c
    refine ih _ ?_ b c
    change x - n _ < x - n _
    rw [(a v).2 i edge,start]
    omega

set_option maxHeartbeats 4000000 in
lemma Prefix.numbering [Fintype V] (a : Prefix G root p s n) (h : Valid G root p)
    (t : Totals G p (fun _ => 1) s) (u : ∃! v, root v = true) :
    Function.Injective n ∧ ∀ v, n v < Nat.card V := by
  obtain ⟨r,hr⟩ := u.exists
  have l := (a r).1 hr
  have b : s r = Nat.card V := by simpa [Nat.card_eq_fintype_card] using t.root_val h u r hr
  choose f hf using fun i : Fin (Nat.card V) =>
    a.window t i.val r (by simp [l]) (by simpa [l,b] using i.isLt)
  have inj : Function.Injective f := fun i j e =>
    Fin.ext ((hf i).symm.trans ((congrArg n e).trans (hf j)))
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [Nat.card_eq_fintype_card]⟩).2
  constructor
  · intro v w e
    obtain ⟨i,rfl⟩ := onto v
    obtain ⟨j,rfl⟩ := onto w
    rw [hf,hf] at e
    exact congrArg f (Fin.ext e)
  intro v
  obtain ⟨i,rfl⟩ := onto v
  rw [hf]
  exact i.isLt

end SumProductProof.Separator.Parent

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

def nameScheme (M : ℕ) : NameScheme M where
  alphabet := Row M M M
  finite := inferInstance
  card := row_card _ _ _ _ (by omega) (by omega) (by nlinarith) (by nlinarith)
  test := NameCheck
  name x := x.2.2
  valid {V} _ G root hm hr hg := by
    let _ := Fintype.ofFinite V
    obtain ⟨p,hp⟩ := exists_valid hm hg hr
    obtain ⟨s,t,force⟩ := totals hp (fun _ => 1)
    obtain ⟨n,a⟩ := prefix_exists hp s
    have bound v : s v < M+1 := by
      have q : s v ≤ Nat.card V := by simpa [Nat.card_eq_fintype_card] using t.bound hp hr v
      exact Nat.lt_succ_of_le (q.trans hm)
    let label (v : V) : Row M M M :=
      (p v,⟨s v,bound v⟩,⟨n v,((a.numbering hp t hr).2 v).trans_le hm⟩)
    refine ⟨label,fun v => ⟨⟨hp v,t v⟩,a v⟩,?_⟩
    intro c hc
    obtain ⟨u,k⟩ := checked (w:=fun _ => 1) c (fun v => (hc v).1)
    have e := u.unique hp
    rw [e] at k
    have eq := force _ k
    have z := checkedPrefix c hc
    rw [e,eq] at z
    exact funext fun v => Prod.ext (congrFun e v)
      (Prod.ext (Fin.ext (congrFun eq v)) (Fin.ext (congrFun (z.unique hp a) v)))
  sound {V} _ G root hr c hc := by
    let _ := Fintype.ofFinite V
    obtain ⟨u,k⟩ := checked (w:=fun _ => 1) c (fun v => (hc v).1)
    have a := checkedPrefix c hc
    have i : Function.Injective (fun v => (c v).2.2) :=
      fun _ _ e => (a.numbering u k hr).1 (congrArg Fin.val e)
    exact ⟨u.preconn hr,i,by simpa using Nat.card_le_card_of_injective _ i⟩
  rooted _ _ c hc v := by
    have val := (checked (w:=fun _ => 1) c (fun v => (hc v).1)).1
    obtain ⟨x,e,_⟩ := (val.path v).reached
    exact ⟨x,e⟩

end SumProductProof.Separator.Parent

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

open Function

def scheme (M Q b t : ℕ) (hq : 0 < Q)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 8*a ≤ 2^b) (ht : 100*b ≤ t)
    (hK : 65^t * (Q*4+1) ≤ K) : SepScheme M a K where
  alphabet := Label M t
  finite := inferInstance
  test := Test Q
  key := key
  valid {V} _ G n hn := by
    let _ := Fintype.ofFinite V
    exact (certificate G n hn Q hq ha hb ht hK).1
  cut {V} _ G n hn := by
    let _ := Fintype.ofFinite V
    exact (certificate G n hn Q hq ha hb ht hK).2

set_option maxHeartbeats 4000000 in
lemma card (M t : ℕ) : Nat.card (Label M t) ≤ (M+2)^(t+1+8000*t) := by
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,Nat.card_fin,
    pow_add (M+2),pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (Round.round_card M) _)

def local_partition (M a : ℕ) (ha : 2 ≤ a) : SepScheme M a (a^3510) :=
  scheme M (100*a) (batches a) (rounds a) (by omega) (by omega)
    (enough a) le_rfl (growth ha)

set_option maxHeartbeats 4000000 in
theorem separator (a : ℕ) : ∃ K e : ℕ, 0 < K ∧ ∀ M,
    ∃ S : SepScheme M a K, Nat.card S.alphabet ≤ (M+2)^e := by
  let x := a+2
  have ge : 2 ≤ x := by omega
  refine ⟨x^3510,rounds x+1+8000*rounds x,by positivity,fun M => ?_⟩
  have b : 8*a ≤ 2^batches x := (Nat.mul_le_mul_left _ (Nat.le_add_right a 2)).trans (enough x)
  exact ⟨scheme M (100*x) _ _ (by omega) (by omega) b le_rfl (growth ge),card M (rounds x)⟩

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

open SumProductProof.Graded
variable {M Q t n : ℕ} {σ : Type} {S : Source σ} {b : Budget}

abbrev port := Codec.fin 4
abbrev label (M : ℕ) := (Codec.fin M).prod port
abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  (label M).prod ((Codec.fin (M*4+1)).prod (Codec.fin (M*4+1)))
abbrev data (M : ℕ) : Codec (Round.Data M) :=
  (Codec.fin (M+1)).prod (Codec.fin (4*M+1))
abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((data M).prod ((Codec.pi fun _ : Trial => Codec.fin M).prod
    (Codec.pi fun _ : Trial => data M)))
abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)
abbrev roundInput (M : ℕ) := (Codec.fin M).prod ((Codec.fin M).prod (round M))
abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod (Codec.pi fun _ : Fin t => round M)
abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)

structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr : ∀ i, Access S n c (fun s => ((e s).nbr i).1)
  side : ∀ i, Access S n port (fun s => ((e s).nbr i).2)

set_option maxHeartbeats 4000000 in
lemma small (k : ℕ) (e : k ≤ 4096 := by decide) : k ≤ 2 ^ b.fuel 0 :=
  (e.trans (b.big _)).trans Nat.lt_two_pow_self.le
set_option maxHeartbeats 4000000 in
lemma ports : Nat.card Port ≤ b.fuel 0 := by rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
set_option maxHeartbeats 4000000 in
lemma trials : Nat.card Trial ≤ b.fuel 0 := by rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
set_option maxHeartbeats 4000000 in
lemma stats : Nat.card Round.Stat ≤ b.fuel 0 := by
  rw [Round.stat_card]
  exact le_trans (by decide) (b.big _)

set_option maxHeartbeats 4000000 in
lemma recognize (room : 4*M+1 ≤ 2 ^ b.fuel 0) (time : t+1 ≤ b.fuel 0) :
    Recognize b 9 (alphabet M t) := by
  have key := Recognize.fin b M (by omega)
  have d := (Recognize.fin b (M+1) (by omega)).prod (Recognize.fin b _ room)
  have head := key.prod (d.prod ((key.array trials).prod (d.array trials)))
  have total := Recognize.fin b (M*4+1) (by omega)
  have row := (key.prod (Recognize.fin b 4 (small 4))).prod (total.prod total)
  have single := head.prod (row.array stats)
  have ek : Nat.card (Fin (t+1)) ≤ b.fuel 0 := by simpa
  have es : Nat.card (Fin t) ≤ b.fuel 0 := by rw [Nat.card_fin]; omega
  exact (key.array ek).prod (single.array es)

set_option maxHeartbeats 4000000 in
lemma add4 {x : Port → σ → ℕ} (h : ∀ i, Amount S n (x i)) :
    Amount S (n+3) (fun s => ∑ i, x i s) := by
  simp only [Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (by omega)

set_option maxHeartbeats 4000000 in
lemma port_const (i : Port) : Access S 1 port (fun _ => i) :=
  ⟨by rw [port,Codec.len_fin]; exact (show Nat.clog 2 4 ≤ 4096 by decide).trans (S.b.wide _),.const i⟩

end SumProductProof.Separator.Fast

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

open SumProductProof.Graded
variable {M Q t n : ℕ} {σ : Type} {S : Source σ} {b : Budget}
set_option maxHeartbeats 4000000 in
lemma mask {α : Type} {c : Codec α} {e : σ → Env (Fin M × α)}
    (h : Info S 15 ((Codec.fin M).prod c) e) : Info S 17 c (fun s => Block.mask (e s)) := by
  have r (i : Port) : Access S 17 (c.prod port) (fun s => (Block.mask (e s)).nbr i) :=
    Access.ite ((h.nbr i).fst.eq h.self.fst) ((h.nbr i).snd.prod (h.side i))
      (h.self.snd.prod (port_const i))
  exact ⟨h.self.snd.mono (by decide),fun i => (r i).fst,fun i => (r i).snd⟩

set_option maxHeartbeats 4000000 in
lemma parentTest {e : σ → Env (Parent.Label M)} (h : Info S 17 (label M) e)
    {r : σ → Bool} (root : Query S 17 (fun s => r s = true)) :
    Query S 27 (fun s => Parent.Test (e s) (r s)) := by
  have a := h.self.fst.val
  have p := h.self.snd
  have b (i) := (h.nbr i).fst.val.add (.tiny 1)
  have bounds := Query.all ports (fun i => a.le (b i))
  have zero := root.imp ((a.eq (.tiny 0)).and (p.eq_const 0))
  have links := Query.all ports (fun i => (p.eq_const i).imp (a.eq (b i)))
  have chosen : Query S 22 (fun s =>
      Parent.depth (e s).self = Parent.depth ((e s).nbr (e s).self.2).1 + 1) := by
    apply links.congr
    exact fun s => ⟨fun g => g _ rfl,fun g i hpi => hpi ▸ g⟩
  have first := Query.all ports (fun i => (a.eq (b i)).imp (p.val.le (port_const i).val))
  have child : Query S 18 (fun s => r s = false) := root.not.congr (by simp)
  exact (bounds.and (zero.and (child.imp (chosen.and first)))).mono (by decide)

set_option maxHeartbeats 4000000 in
lemma sumTest {e : σ → Env (Round.sums M).alphabet} (h : Info S 17 (sumRow M) e)
    {r : σ → Bool} (root : Query S 17 (fun s => r s = true))
    {w : σ → ℕ} (weight : Amount S 35 w) :
    Query S 40 (fun s => (Round.sums M).test (e s) (r s) (w s)) := by
  have lab : Info S 17 (label M) (fun s => (e s).map Prod.fst) :=
    ⟨h.self.fst,fun i => (h.nbr i).fst,h.side⟩
  have read (i) : Amount S 22 (fun s => Parent.read (e s) i) := by
    have p := (h.nbr i).fst
    have send := (p.fst.val.eq (.tiny 0)).not.and ((h.side i).eq p.snd)
    exact Amount.ite send (h.nbr i).snd.fst.val (.tiny 0)
  have a := h.self.snd.fst.val
  have t := h.self.snd.snd
  have subtotal := a.eq (weight.add (add4 read))
  have common := Query.all ports fun i => t.eq (h.nbr i).snd.snd
  exact ((parentTest lab root).and subtotal).and ((root.imp (t.val.eq a)).and common)

end SumProductProof.Separator.Fast

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

open SumProductProof.Graded
variable {M Q t n : ℕ} {σ : Type} {S : Source σ} {b : Budget}

set_option maxHeartbeats 4000000 in
lemma priority {a} (h : Access S 15 (data M) a) (room : Q ≤ 2^S.b.fuel 0) :
    Amount S 17 (fun s => Round.priority Q (a s)) :=
  (h.snd.val.scale room).add h.fst.val

set_option maxHeartbeats 4000000 in
lemma earlier {i j a b} (hi : Access S 15 (Codec.fin M) i) (hj : Access S 15 (Codec.fin M) j)
    (ha : Amount S 17 a) (hb : Amount S 17 b) :
    Query S 21 (fun s => Before (i s) (j s) (a s) (b s)) :=
  (hb.lt ha).or ((ha.eq hb).and (hi.val.lt hj.val))

set_option maxHeartbeats 4000000 in
lemma counts {i a j b} (hi : Access S 15 (Codec.fin M) i) (ha : Access S 15 (header M) a)
    (hj : Access S 15 (Codec.fin M) j) (hb : Access S 15 (header M) b)
    (room : Q ≤ 2^S.b.fuel 0) (r : Round.DartStat) :
    Query S 23 (fun s => Round.counts Q (i s) (a s) (j s) (b s) r) := by
  have names := ha.snd.snd.fst
  have samples := ha.snd.snd.snd
  rcases r with _ | (k | k | k | k)
  · exact (Query.const True).mono (by decide)
  · exact (hj.val.lt (names.get k).val).mono (by decide)
  · exact (hj.eq (names.get k)).mono (by decide)
  · exact ((hj.eq (names.get k)).and ((samples.get k).eq hb.snd.fst)).mono (by decide)
  · have first := earlier hj hi (priority hb.snd.fst room) (priority ha.snd.fst room)
    exact (hj.eq (names.get k)).and (first.and (hb.fst.eq hj))

set_option maxHeartbeats 4000000 in
lemma weight {e} (h : Info S 15 ((Codec.fin M).prod (header M)) e)
    (room : Q ≤ 2^S.b.fuel 0) (r : Round.Stat) :
    Amount S 35 (fun s => Round.weight Q (e s) r) := by
  cases r with
  | none => exact (Amount.tiny 1).mono (by decide)
  | some r =>
    have term (i) := (h.self.fst.eq (h.nbr i).fst).not.and
      (counts h.self.fst h.self.snd (h.nbr i).fst (h.nbr i).snd room r)
    have a := add4 fun i => Amount.ite (term i) (.tiny 1) (.tiny 0)
    exact a.mono (by decide)

end SumProductProof.Separator.Fast

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

open SumProductProof.Graded
variable {M Q t n : ℕ} {σ : Type} {S : Source σ} {b : Budget}

set_option maxHeartbeats 4000000 in
lemma hit {i x d a z} (hi : Access S 15 (Codec.fin M) i) (hx : Access S 15 (Codec.fin M) x)
    (hd : Amount S 15 d) (ha : Amount S 15 a) (hz : Amount S 15 z) (k : Trial) :
    Query S 22 (fun s => Hit (i s) k (d s) (x s) (a s) (z s)) := by
  have idx := hd.scale (le_trans (show k.val+1 ≤ 64 from k.isLt) (small 64))
  have lo := (ha.scale (small 64)).lt idx
  have up := idx.le ((ha.add hz).scale (small 64))
  have zero := hd.eq (.tiny 0)
  exact ((zero.imp (hx.eq hi)).and (zero.not.imp (lo.and up))).mono (by decide)

set_option maxHeartbeats 4000000 in
lemma check {i a} (hi : Access S 15 (Codec.fin M) i) (h : Access S 15 (header M) a)
    {z : σ → Round.Stat → ℕ} (hz : ∀ r, Amount S 15 (fun s => z s r))
    (room : Q ≤ 2^S.b.fuel 0) : Query S 36 (fun s => Round.Check Q (i s) (a s) (z s)) := by
  have d := h.snd.fst
  have names := h.snd.snd.fst
  have cp := h.snd.snd.snd
  have deg := d.snd.val
  have zero := deg.eq (.tiny 0)
  have positions := Query.all trials fun k =>
    hit hi (names.get k) deg (hz (some (Round.less k))) (hz (some (Round.mass k))) k
  have agree := Query.all trials fun k => (zero.imp ((cp.get k).eq d)).and
    (zero.not.imp ((Amount.tiny 0).lt (hz (some (Round.agree k)))))
  have scale : Amount S 1 (fun _ => 64*Q) := (Amount.tiny 64).mul (Amount.const Q room)
  have ok (k : Trial) := ((Amount.tiny 0).lt (hz (some (Round.eligible k)))).and
    ((priority d room).le (scale.mul (hz (some (Round.eligible k)))))
  have stay := (Query.all trials fun k => (ok k).not).and (h.fst.eq hi)
  have ahead (l k : Trial) := earlier (names.get l) (names.get k)
    (priority (cp.get l) room) (priority (cp.get k) room)
  have join := Query.ex trials fun k => (ok k).and ((h.fst.eq (names.get k)).and
    (Query.all trials (fun l => (ok l).imp (ahead l k).not)))
  exact ((d.fst.val.eq (hz none)).and ((deg.eq (hz (some none))).and
    (positions.and (agree.and (stay.or join))))).mono (by decide)

end SumProductProof.Separator.Fast

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

open SumProductProof.Graded
variable {M Q t n : ℕ} {σ : Type} {S : Source σ} {b : Budget}

set_option maxHeartbeats 4000000 in
lemma roundTest {e} (h : Info S 14 (roundInput M) e) (room : Q ≤ 2^S.b.fuel 0) :
    Query S 43 (fun s => Round.Test Q (e s)) := by
  have heads : Info S 15 ((Codec.fin M).prod (header M))
      (fun s => (e s).map (fun x => (x.2.1,x.2.2.1))) :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.fst,
      fun i => (h.nbr i).snd.fst.prod (h.nbr i).snd.snd.fst,
      fun i => (h.side i).mono (by decide)⟩
  have rows (r : Round.Stat) : Info S 15 ((Codec.fin M).prod (sumRow M))
      (fun s => (e s).map (fun x => (x.2.1,x.2.2.2 r))) :=
    ⟨h.self.snd.fst.prod (h.self.snd.snd.snd.get r),
      fun i => (h.nbr i).snd.fst.prod ((h.nbr i).snd.snd.snd.get r),
      fun i => (h.side i).mono (by decide)⟩
  have atRoot : Query S 17 (fun s => decide ((e s).self.1 = (e s).self.2.1) = true) :=
    ((h.self.fst.eq h.self.snd.fst).mono (by decide)).congr (by simp)
  have agree := Query.all ports fun i => ((heads.nbr i).fst.eq heads.self.fst).imp
    (heads.self.snd.eq (heads.nbr i).snd)
  have checks := Query.all stats fun r => sumTest (mask (rows r)) atRoot (weight heads room r)
  have last := check heads.self.fst heads.self.snd
    (z:=fun s r => (Round.sums M).total ((e s).self.2.2.2 r))
    (fun r => (rows r).self.snd.snd.snd.val) room
  exact agree.and (checks.and last)

set_option maxHeartbeats 4000000 in
lemma test {e} (h : Info S 12 (input M t) e) (room : Q ≤ 2^S.b.fuel 0)
    (time : t ≤ S.b.fuel 0) : Query S 46 (fun s => Separator.Test Q (e s)) := by
  have hist := h.self.snd.fst
  have block (i : Fin t) : Info S 14 (roundInput M)
      (fun s => (e s).map fun x => (x.1,x.2.1 i.castSucc,x.2.2 i)) :=
    ⟨h.self.fst.prod ((hist.get i.castSucc).prod (h.self.snd.snd.get i)),
      fun j => (h.nbr j).fst.prod
        (((h.nbr j).snd.fst.get i.castSucc).prod ((h.nbr j).snd.snd.get i)),
      fun j => (h.side j).mono (by decide)⟩
  have stages := Query.all (show Nat.card (Fin t) ≤ S.b.fuel 0 by simpa using time)
    fun i => (roundTest (block i) room).and ((hist.get i.succ).eq (h.self.snd.snd.get i).fst.fst)
  exact ((hist.get 0).eq h.self.fst).and stages

end SumProductProof.Separator.Fast

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}
variable {c : Codec α} {d : Codec β} {x y : σ → α}

namespace Codec
abbrev port : Codec Port := fin 4
def env (c : Codec α) : Codec (Env α) :=
  (c.prod (Codec.pi fun _ => c.prod port)).equiv Env.equiv

set_option maxHeartbeats 4000000 in
lemma len_port : port.len = 2 := by rw [port,len_fin]; decide
set_option maxHeartbeats 4000000 in
lemma fast_port : port.Fast w 3 where
  len_le := by rw [len_port]; decide
  test := by
    refine (Test.const True).congr fun u => ?_
    exact iff_of_true trivial ((range_fin (m:=4) u).mpr (Nat.ofBits_lt_two_pow u))

set_option maxHeartbeats 4000000 in
lemma Fast.env (h : c.Fast w k) : c.env.Fast w (5*k+24) := by
  have r := (h.prod (.pi fun _ : Port => h.prod fast_port)).equiv Env.equiv
  exact r.mono (by rw [Nat.card_fin]; omega)

variable {u : σ → Env α}
set_option maxHeartbeats 4000000 in
lemma Easy.self (h : c.env.Easy w S k u) : c.Easy w S k (fun s => (u s).self) :=
  (easy_equiv_iff.mp h).fst
set_option maxHeartbeats 4000000 in
lemma Easy.nbr (h : c.env.Easy w S k u) (i : Port) :
    (c.prod port).Easy w S k (fun s => (u s).nbr i) := (easy_equiv_iff.mp h).snd.apply i
set_option maxHeartbeats 4000000 in
lemma easy_env_iff :
    c.env.Easy w S k u ↔ c.Easy w S k (fun s => (u s).self) ∧
      ∀ i, (c.prod port).Easy w S k (fun s => (u s).nbr i) := by
  refine ⟨fun g => ⟨g.self,g.nbr⟩,fun ⟨a,g⟩ => ?_⟩
  exact a.prod (Easy.pi g)
set_option maxHeartbeats 4000000 in
lemma len_env : c.env.len = c.len + 4*(c.len+2) := by
  change (c.prod (Codec.pi fun _ : Port => c.prod port)).len = _
  simp [len_prod,len_pi,Port]
  decide

end Codec

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

open SumProductProof.Graded
variable {M Q t n : ℕ} {σ : Type} {S : Source σ} {b : Budget}

set_option maxHeartbeats 4000000 in
lemma key_easy {w k : ℕ} :
    (Codec.fin M).Easy w (alphabet M t).src k key :=
  ((Codec.Easy.id (alphabet M t)).fst.apply (Fin.last t))

set_option maxHeartbeats 4000000 in
lemma test_easy (length : (input M t).len ≤ b.span 12) (hq : Q ≤ 2^b.fuel 0)
    (time : t+1 ≤ b.fuel 0) :
    SumProductProof.Test b.w (input M t).env.src (b.fuel 46) (Separator.Test Q) := by
  let D : Source (Env (Fin M × Label M t)) := ⟨b,(input M t).env.src⟩
  have rd := Codec.Easy.id (w:=b.w) (k:=b.fuel 12) (input M t).env
  have side : port.len ≤ b.span 12 :=
    Codec.len_port.le.trans ((show 2 ≤ 4096 by decide).trans (b.wide 12))
  have view : Info D 12 (input M t) id :=
    ⟨⟨length,rd.self⟩,fun i => ⟨length,(rd.nbr i).fst⟩,fun i => ⟨side,(rd.nbr i).snd⟩⟩
  exact (test view hq (Nat.le_of_succ_le time)).test

def base (M R : ℕ) := 4096 + Nat.log 2 M + 100*Nat.log 2 R
set_option maxHeartbeats 4000000 in
lemma room (M R : ℕ) : 4*M+1 ≤ 2^base M R := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  apply le_trans _ (Nat.pow_le_pow_right (by decide)
    (show Nat.log 2 M + 1 + 2 ≤ base M R by unfold base; omega))
  rw [pow_add _ _ 2]
  omega
set_option maxHeartbeats 4000000 in
lemma parameter (M R : ℕ) : 100*R ≤ 2^base M R := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
  apply le_trans _ (Nat.pow_le_pow_right (by decide)
    (show Nat.log 2 R + 1 + 7 ≤ base M R by unfold base; omega))
  rw [pow_add _ _ 7]
  omega

set_option maxHeartbeats 4000000 in
theorem polynomial_partition (M R : ℕ) (h : 2 ≤ R) :
    let A := local_partition M R h
    let k := base M R ^ (4^46)
    ∃ c : Codec A.alphabet, c.Fast 0 k ∧
      (Codec.fin M).Easy 0 c.src k A.key ∧
      SumProductProof.Test 0 ((Codec.fin M).prod c).env.src k A.test := by
  let d := Budget.poly 0 (base M R) (by unfold base; omega)
  have eq : d.fuel 0 = base M R := by simp [d,Budget.poly]
  have hn : 4*M+1 ≤ 2^d.fuel 0 := eq.symm ▸ room M R
  have hq : 100*R ≤ 2^d.fuel 0 := eq.symm ▸ parameter M R
  have ht : rounds R+1 ≤ d.fuel 0 := by rw [eq]; unfold rounds batches base; omega
  have name := Recognize.fin d M (by omega)
  have len : (input M (rounds R)).len ≤ d.span 12 :=
    ((name.prod (recognize hn ht)).mono (by decide : 10 ≤ 12)).fast.len_le
  exact ⟨alphabet M (rounds R), ((recognize hn ht).mono (by decide : 9 ≤ 46)).fast,
    key_easy, test_easy len hq ht⟩

end SumProductProof.Separator.Fast

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

open SumProductProof.Graded
variable (s : Scale) [s.Ample]
def width (n : ℕ) := 20100+n
def budget (n : ℕ) := 20100 + n*(20110+n)

def schedule (w : ℕ) : Budget where
  w := w
  fuel n := s.B (budget n)
  span n := s.B (width n)
  big n := (s.base_size (by decide)).trans (s.B_mono (by unfold budget; omega))
  same := rfl
  thin n := s.B_mono (by unfold width budget; nlinarith)
  step n := by
    rw [mul_comm]
    exact Scale.Bprod (i:=width n) (j:=1) le_rfl s.two_B
  grow n := by
    have e := s.base_size (show 64 ≤ 10^100 by decide)
    have a : 64*s.B (width n) ≤ s.B (1+width n) := Scale.Bprod e le_rfl
    have b : 64*s.B (budget n) ≤ s.B (1+budget n) := Scale.Bprod e le_rfl
    exact (Scale.Bprod a b).trans_lt (s.B_strictMono (by unfold budget width; nlinarith))

set_option maxHeartbeats 4000000 in
lemma top_cost (w : ℕ) : (schedule s w).fuel 46 ≤ s.B 950000 :=
  s.B_mono (show budget 46 ≤ 950000 by decide)

set_option maxHeartbeats 4000000 in
lemma label_cost (w : ℕ) : (schedule s w).fuel 9 ≤ s.B 202000 :=
  s.B_mono (show budget 9 ≤ 202000 by decide)

end SumProductProof.Separator.Fast

end
end

section
noncomputable section
open Classical
namespace SumProductProof

abbrev shrinkBy := gap + 100000
abbrev maxPart := shrinkBy * 1100
variable {s : Scale} {A : Type}

def supportSize (v : A → ℤ) := Nat.card {i // v i ≠ 0}
namespace Soup
variable (S : Soup s)

def group (m : Multiset S.Row) (k : S.Key) := m.filter fun r => S.key r = k
def sparsity (m : Multiset S.Row) :=
  ∑ᶠ k, ((if S.group m k = 0 then 0 else 1) + supportSize (S.charges (S.group m k)))

structure SmallA : Prop where
  cap : S.cap ≤ s.N * s.B (peak + 30000)
  sparse : ∀ x m, S.Valid x m → S.sparsity m ≤ s.N * s.B (peak-gap)
  count : ∀ x m, S.Valid x m → ∀ k, (S.group m k).card ≤ s.B maxPart
end Soup

set_option maxHeartbeats 4000000 in
lemma supportSize_eq [Fintype A] (v : A → ℤ) :
    supportSize v = ∑ a, if v a = 0 then 0 else 1 := by
  rw [supportSize,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [Finset.card_filter,ne_eq,ite_not]

set_option maxHeartbeats 4000000 in
lemma supportSize_le [Finite A] (v : A → ℤ) : supportSize v ≤ Nat.card A :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

@[simp] lemma supportSize_zero [Finite A] : supportSize (0 : A → ℤ) = 0 := by
  let := Fintype.ofFinite A
  simp [supportSize_eq]

set_option maxHeartbeats 4000000 in
lemma supportSize_case {C : Type} [Finite A] [Finite C] (v : A ⊕ C → ℤ) :
    supportSize v = supportSize (fun i => v (.inl i)) + supportSize (fun j => v (.inr j)) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite C
  simp only [supportSize_eq,Fintype.sum_sum_type]

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator

set_option maxHeartbeats 4000000 in
lemma sharp_growth {a : ℕ} (h : 2^16 ≤ a) :
    65^rounds a * (100*a*4+1) ≤ a^1100 := by
  have ge : 2 ≤ a := by omega
  have one : 1 ≤ a := by omega
  have hi : 2^batches a ≤ a*2^4 := by
    rw [batches,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by omega))
  have c : (2^4)^700 ≤ a^175 := by
    rw [← pow_mul,show 4*700 = 16*175 by decide,pow_mul]
    exact Nat.pow_le_pow_left h _
  have est : 65^rounds a ≤ a^700*a^175 := calc
    _ ≤ (2^7)^rounds a := Nat.pow_le_pow_left (by decide) _
    _ = (2^batches a)^700 := by
      rw [← pow_mul,← pow_mul,show 7*rounds a = batches a * 700 by unfold rounds; omega]
    _ ≤ (a*2^4)^700 := Nat.pow_le_pow_left hi _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ c
  have factor : 100*a*4+1 ≤ a^2 := by
    have high := Nat.mul_le_mul_right a h
    rw [sq]
    omega
  refine (Nat.mul_le_mul est factor).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right one (by decide)

set_option maxHeartbeats 4000000 in
lemma radial (s : Scale) : 2^16 ≤ s.B shrinkBy := by
  rw [s.B_eq]
  exact Nat.pow_le_pow_right (by decide) ((show 16 ≤ shrinkBy by decide).trans
    (Nat.le_mul_of_pos_right _ s.T_pos))

def scale_scheme (s : Scale) (M : ℕ) : SepScheme M (s.B shrinkBy) (s.B maxPart) :=
  let a := s.B shrinkBy
  scheme M (100*a) (batches a) (rounds a) (by have : 0 < a := s.B_pos _; omega)
    (by omega) (enough a) le_rfl (by rw [maxPart,s.B_mul]; exact sharp_growth (radial s))

end SumProductProof.Separator

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

variable (s : Scale) [s.Ample]

abbrev names (s : Scale) := 2^(10*s.L)
abbrev radius (s : Scale) := s.B shrinkBy
abbrev steps (s : Scale) := rounds (radius s)

set_option maxHeartbeats 4000000 in
lemma idx_rad : Nat.log 2 (radius s) ≤ s.B 2 := by
  rw [radius,s.B_eq,Nat.log_pow (by decide)]
  exact s.local_small (by decide)

set_option maxHeartbeats 4000000 in
lemma steps_le : steps s+1 ≤ s.B 7 := by
  have t := idx_rad s
  unfold steps rounds batches
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma base_size : base (names s) (radius s) ≤ s.B 10010 := by
  have t := idx_rad s
  unfold base names
  rw [Nat.log_pow (by decide)]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma fits {a : ℕ} (h : a ≤ 4*names s+1) : (Codec.fin a).len ≤ s.B 10010 := by
  rw [Codec.len_fin,Nat.clog_le_iff_le_pow (by decide)]
  exact h.trans ((room _ (radius s)).trans (Nat.pow_le_pow_right (by decide) (base_size s)))

set_option maxHeartbeats 4000000 in
lemma array_length {α I : Type} [Finite I] (c : Codec α) :
    (Codec.pi fun _ : I => c).len = Nat.card I * c.len := by
  let := Fintype.ofFinite I
  simp [Codec.len_pi,Nat.card_eq_fintype_card]

set_option maxHeartbeats 4000000 in
lemma input_length :
    (input (names s) (steps s)).len ≤ s.B 10040 := by
  have u := fits s (a:=names s) (by omega)
  have v := fits s (a:=names s+1) (by omega)
  have w := fits s (a:=4*names s+1) le_rfl
  have z := fits s (a:=names s*4+1) (by omega)
  have l : (Codec.fin 4).len ≤ s.B 1 :=
    Codec.len_port.le.trans s.two_B
  have g := steps_le s
  have h := Nat.le_of_succ_le g
  have stat (M : ℕ) : (Codec.pi (fun _ : Round.Stat => sumRow M)).len = 258*(sumRow M).len := by
    rw [array_length,Round.stat_card]
  simp only [input,alphabet,round,Codec.len_prod,array_length,stat]
  simp only [Trial,Nat.card_fin]
  unfold sumRow
  erw [Codec.len_prod,Codec.len_prod,Codec.len_prod]
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Separator.Fast

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

variable (s : Scale) [s.Ample]

abbrev stampCode : Codec (scale_scheme s (names s)).alphabet :=
  alphabet (names s) (steps s)

variable {w : ℕ}

set_option maxHeartbeats 4000000 in
lemma schedule_ok (w : ℕ) :
    4*names s+1 ≤ 2^(schedule s w).fuel 0 ∧ 100*radius s ≤ 2^(schedule s w).fuel 0 ∧
      steps s+1 ≤ (schedule s w).fuel 0 := by
  have a : base (names s) (radius s) ≤ (schedule s w).fuel 0 :=
    (base_size s).trans (s.B_mono (show 10010 ≤ budget 0 by decide))
  have g := Nat.pow_le_pow_right (by decide : 0 < 2) a
  exact ⟨(room ..).trans g,(parameter ..).trans g,(steps_le s).trans
    (s.B_mono (by decide : 7 ≤ budget 0))⟩

set_option maxHeartbeats 4000000 in
lemma stampFast : (stampCode s).Fast w (s.B 202000) :=
  ((recognize (schedule_ok s w).1 (schedule_ok s w).2.2).fast).mono (label_cost s w)

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma stampKey {k : ℕ} :
    (Codec.fin (names s)).Easy w (stampCode s).src k (scale_scheme s (names s)).key :=
  key_easy

set_option maxHeartbeats 4000000 in
lemma stampLen : (stampCode s).len ≤ s.B 10040 := by
  have hi := input_length s
  rw [input,Codec.len_prod] at hi
  exact (Nat.le_add_left _ _).trans hi

set_option maxHeartbeats 4000000 in
lemma stampTest :
    SumProductProof.Test w ((Codec.fin (names s)).prod (stampCode s)).env.src
      (s.B 950000) (scale_scheme s (names s)).test := by
  have a : (input (names s) (steps s)).len ≤ (schedule s w).span 12 :=
    (input_length s).trans (s.B_mono (by decide : 10040 ≤ width 12))
  exact (test_easy a (schedule_ok s w).2.1 (schedule_ok s w).2.2).mono (top_cost s w)

end SumProductProof.Separator.Fast

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.LabelData

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : LabelData B M R K) 

set_option maxHeartbeats 4000000 in
lemma checks (m : Multiset P.Row) (x : s.Input) :
    (∀ c : P.Coord, P.soup.charges m c + ∑ p, P.outside p (x p) c ≤ 0) ↔
      B.marked (P.erase m) = Library.markAll x ∧
      (∀ d, B.aggregate (P.erase m) d ≤ 0) ∧ Bal P.wire m := by
  rw [← compare_tickets,← ports_iff]
  have a (v) : P.soup.charges m (.inl v) + ∑ p, P.outside p (x p) (.inl v) =
      ((B.marked (P.erase m)).map ticket).sum v - ((Library.markAll x).map ticket).sum v := by
    rw [P.sum_input,sub_eq_add_neg,← Library.outerPart]
    rfl
  have b (v : B.D ⊕ P.ColorPair) :
      ∑ p, P.outside p (x p) (.inr v) = 0 :=
    Finset.sum_eq_zero fun _ _ => rfl
  simp only [Sum.forall,a,b,add_zero,P.sum_delta,P.sum_port]

set_option maxHeartbeats 4000000 in
lemma correct (x : s.Input) (m : Multiset P.Row) :
    P.soup.Valid x m ↔ P.Sound x m := by
  have card : (P.erase m).card = m.card := Multiset.card_map ..
  constructor
  · intro h
    obtain ⟨mark,gate,bal⟩ := (P.checks m x).mp (by exact h.charges)
    exact ⟨bal,mark,gate,card.le.trans h.size,h.lo.trans_eq (P.exp_eq m),
      (P.exp_eq m).symm.trans_le h.hi⟩
  rintro ⟨h,c⟩
  exact ⟨card.symm.le.trans c.cap,c.lo.trans_eq (P.exp_eq m).symm,(P.exp_eq m).trans_le c.hi,
    (P.checks m x).mpr ⟨c.marks,c.gate,h⟩⟩

end SumProductProof.First.LabelData

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

set_option maxHeartbeats 4000000 in
lemma accepted_sum {I J : Type} [Fintype I] (fin : Finite J)
    (p : I → Prop) [DecidablePred p] (e : Subtype p → J)
    (f : I → ℝ) (g : J → ℝ) (bij : Function.Bijective e)
    (eq : ∀ i, g (e i) = f i.val) :
    ∑ᶠ j, g j = ∑ i, if p i then f i else 0 := by
  let _ := Fintype.ofFinite J
  rw [finsum_eq_sum_of_fintype,← Finset.sum_filter,Finset.sum_subtype (p:=p) _ (by simp)]
  exact (Fintype.sum_bijective e bij _ _ fun i => (eq i).symm).symm

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.LabelData

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : LabelData B M R K) 

def send (h : B.Feasible) (j : {t : B.Job x // B.accepted t}) : P.soup.Config x :=
  let Q := Classical.choice (B.pages j.val)
  ⟨P.bag Q,(P.correct x _).mpr (P.bag_sound Q h j.property)⟩

set_option maxHeartbeats 4000000 in
lemma erase_send (h : B.Feasible) (j : {t : B.Job x // B.accepted t}) :
    P.erase (P.send h j).val = B.rows j.val := P.erases _

set_option maxHeartbeats 4000000 in
lemma send_bijective (h : B.Feasible) (x : s.Input) : Function.Bijective (P.send (x:=x) h) := by
  constructor
  · intro j k e
    apply Subtype.ext
    apply B.rows_injective x
    rw [← P.erase_send h j,← P.erase_send h k,e]
  intro m
  have q := (P.correct x m.val).mp m.property
  obtain ⟨j,e,a⟩ := extract q
  exact ⟨⟨j,a⟩,Subtype.ext (P.forces (Classical.choice (B.pages j)) _ q.1 e.symm).symm⟩

set_option maxHeartbeats 4000000 in
lemma to_jobs (h : B.Feasible) (x : s.Input) :
    P.soup.val x = ∑ t : B.Job x, if B.accepted t then B.term (B.rows t) else 0 :=
  accepted_sum (P.soup.configs x).1 (B.accepted (x:=x)) (P.send h)
    (fun t => B.term (B.rows t)) (fun m => P.soup.term m.val) (P.send_bijective h x)
    (fun j => (P.term_eq _).trans (congrArg B.term (P.erase_send h j)))

set_option maxHeartbeats 4000000 in
lemma vary_sum {Y : Type} {u v : Fintype Y} {f g : Y → ℝ} (e : ∀ i, f i = g i) :
    ∑ i ∈ @Finset.univ Y u, f i = ∑ i ∈ @Finset.univ Y v, g i := by
  have eq := Subsingleton.elim u v
  subst v
  exact Finset.sum_congr rfl fun i _ => e i

set_option maxHeartbeats 4000000 in
lemma exact_sum (h : B.Feasible) (x : s.Input) :
    P.soup.val x = ∑ a : s.Setting,
      bundleValue (fun _ : s.pid => B.L) B.C (s.words x a) (s.power a) := by
  let F (j : B.Job x) := if B.accepted j then B.term (B.rows j) else (0:ℝ)
  have inner (a : s.Setting) :
      ∑ c : (∀ p, B.L.Cfg (s.words x a p)), F ⟨a,c⟩ =
        bundleValue (fun _ : s.pid => B.L) B.C (s.words x a) (s.power a) :=
    vary_sum (fun c => if_congr Iff.rfl (B.job_product ⟨a,c⟩) rfl)
  exact (P.to_jobs h x).trans ((Fintype.sum_sigma F).trans (Finset.sum_congr rfl fun a _ => inner a))

end SumProductProof.First.LabelData

end
end

section
noncomputable section
open Classical
namespace SumProductProof

def Near (ε x y : ℝ) := ∃ z : ℤ, |x-y-2*z| ≤ ε
def err (n : ℕ) : ℝ := ((2:ℝ)^n)⁻¹
set_option maxHeartbeats 4000000 in
lemma err_pos (n : ℕ) : 0 < err n := by unfold err; positivity
set_option maxHeartbeats 4000000 in
lemma err_nonneg (n : ℕ) : 0 ≤ err n := (err_pos n).le
@[simp] lemma err_zero : err 0 = 1 := by simp [err]
set_option maxHeartbeats 4000000 in
lemma err_eq_zpow (n : ℕ) : err n = 2^(-(n:ℤ)) := by simp [err]
set_option maxHeartbeats 4000000 in
lemma err_strictAnti : StrictAnti err := fun _ _ h =>
  inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) h)
set_option maxHeartbeats 4000000 in
lemma err_anti : Antitone err := err_strictAnti.antitone
set_option maxHeartbeats 4000000 in
lemma two_pow_mul_err_add (m n : ℕ) : 2^m * err (m+n) = err n := by
  rw [err,err,pow_add,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
set_option maxHeartbeats 4000000 in
lemma mul_err_budget {n m k c : ℕ} (a : c ≤ 2^k) (h : k + m ≤ n) : c * err n ≤ err m := by
  rw [← two_pow_mul_err_add k m]
  exact mul_le_mul (by exact_mod_cast a) (err_anti h) (err_nonneg n) (by positivity)

namespace Near
variable {ε δ x y z : ℝ}
set_option maxHeartbeats 4000000 in
lemma of_abs (h : |x-y| ≤ ε) : Near ε x y := ⟨0,by simpa using h⟩
set_option maxHeartbeats 4000000 in
lemma refl (x : ℝ) : Near 0 x x := of_abs (by simp)
set_option maxHeartbeats 4000000 in
lemma mono (h : Near ε x y) (i : ε ≤ δ) : Near δ x y := ⟨_,h.choose_spec.trans i⟩
set_option maxHeartbeats 4000000 in
lemma relax {n m : ℕ} (h : Near (err n) x y) (a : m ≤ n) : Near (err m) x y :=
  h.mono (err_anti a)
set_option maxHeartbeats 4000000 in
lemma symm (h : Near ε x y) : Near ε y x := by
  obtain ⟨i,h⟩ := h
  refine ⟨-i,?_⟩
  rw [Int.cast_neg,show y-x-2* -(i:ℝ) = -(x-y-2*i) by ring,abs_neg]
  exact h
set_option maxHeartbeats 4000000 in
lemma add {x' y' : ℝ} (h : Near ε x y) (a : Near δ x' y') :
    Near (ε+δ) (x+x') (y+y') := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,a⟩ := a
  refine ⟨u+v,?_⟩
  rw [Int.cast_add,show x+x'-(y+y')-2*((u:ℝ)+v) = (x-y-2*u)+(x'-y'-2*v) by ring]
  exact (abs_add_le ..).trans (add_le_add h a)
set_option maxHeartbeats 4000000 in
lemma trans (h : Near ε x y) (a : Near δ y z) : Near (ε+δ) x z := by
  obtain ⟨u,e⟩ := h.add a
  exact ⟨u,by rwa [show x+y-(y+z) = x-z by ring] at e⟩
set_option maxHeartbeats 4000000 in
lemma trans_budget {m n k : ℕ} (h : Near (err m) x y) (a : Near (err n) y z)
    (hm : k < m) (hn : k < n) : Near (err k) x z := by
  have e : err (k+1)+err (k+1) = err k := by
    simpa [two_mul,add_comm 1 k] using two_pow_mul_err_add 1 k
  exact ((h.relax hm).trans (a.relax hn)).mono e.le
set_option maxHeartbeats 4000000 in
lemma diag (h : Near ε x y) (e : x = 1+y) : 1 ≤ ε := by
  obtain ⟨u,h⟩ := h
  rw [e,add_sub_cancel_right] at h
  have a : (1:ℤ) ≤ |1-2*u| := by rw [le_abs]; omega
  exact le_trans (by exact_mod_cast a) h

variable {I : Type*} {s : Finset I} {a f g : I → ℝ}
set_option maxHeartbeats 4000000 in
lemma sum (h : ∀ i ∈ s, Near (a i) (f i) (g i)) :
    Near (∑ i ∈ s, a i) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using refl 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)
set_option maxHeartbeats 4000000 in
lemma sum_budget {n m k : ℕ} (h : ∀ i ∈ s, Near (err n) (f i) (g i))
    (hc : s.card ≤ 2^k) (hm : k + m ≤ n) :
    Near (err m) (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  (Near.sum h).mono (by simpa using mul_err_budget hc hm)
end Near

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Finset
variable {I : Type}

variable [Fintype I]
def Clip (B L u N : ℕ) (d : ℤ) (e : I → ℤ) : Prop :=
  -(L:ℤ)*u*N ≤ d ∧ B * #{i | 2*e i ≤ -(L:ℤ)*u} ≤ N ∧ d + ∑ i, e i ≤ 0
instance (B L u N : ℕ) (d : ℤ) (e : I → ℤ) : Decidable (Clip B L u N d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

namespace Clip
variable {B L u N : ℕ} {d : ℤ} {e : I → ℤ} (h : Clip B L u N d e)
    (shift : ∀ i, -(L:ℤ)*u ≤ e i) (parts : Fintype.card I ≤ N)
include h shift parts

set_option maxHeartbeats 4000000 in
lemma lower : -2*(L:ℤ)*u*N ≤ d + ∑ i, e i := by
  have g := sum_le_sum (s:=univ) fun i _ => shift i
  rw [sum_const,card_univ,nsmul_eq_mul] at g
  have a := mul_le_mul_of_nonneg_left
    (show (Fintype.card I:ℤ) ≤ N by exact_mod_cast parts) (show 0 ≤ (L:ℤ)*u by positivity)
  linarith [h.1]

set_option maxHeartbeats 4000000 in
lemma high_bound (hl : 0 < L) (hu : 0 < u) :
    B * #{i | 4*(B:ℤ)*L*u ≤ e i} ≤ N := by
  let t := 4*(B:ℤ)*L*u
  have bound (i) : (if t ≤ e i then t else 0) ≤ e i + (L:ℤ)*u := by
    split <;> linarith [shift i,show 0 ≤ (L:ℤ)*u by positivity]
  have g := sum_le_sum (s:=univ) fun i _ => bound i
  rw [← sum_filter,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ] at g
  dsimp [t] at g
  have a := mul_le_mul_of_nonneg_left
    (show (Fintype.card I:ℤ) ≤ N by exact_mod_cast parts) (show 0 ≤ (L:ℤ)*u by positivity)
  rw [← Int.ofNat_le,Int.natCast_mul]
  apply le_of_mul_le_mul_left _ (show 0 < 4*(L:ℤ)*u by positivity)
  linarith [h.1,h.2.2,show 0 ≤ (L:ℤ)*u*N by positivity]
end Clip

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

namespace Map

 
inductive Tree : {V : Type} → Map V → List (Dart V) → Prop
  | node (k : ℕ) : Tree (⟨id,fun _ => rfl⟩ : Map Unit)
      ((List.ofFn (fun i : Port => ((),i))).take k)
  | insert {V W : Type} {A : Map V} {B : Map W} {C : Map (V ⊕ W)}
      {p : Dart V} {q : Dart W} {l r : List (Dart V)} {t : List (Dart W)}
      (a : Tree A (l++p::r)) (b : Tree B (q::t))
      (e : A.flip p = p) (f : B.flip q = q)
      (left : ∀ d, C.flip (onDart Sum.inl d) =
        if d = p then onDart Sum.inr q else onDart Sum.inl (A.flip d))
      (right : ∀ d, C.flip (onDart Sum.inr d) =
        if d = q then onDart Sum.inl p else onDart Sum.inr (B.flip d)) :
      Tree C (l.map (onDart Sum.inl) ++ t.map (onDart Sum.inr) ++ r.map (onDart Sum.inl))
  | rename {V W : Type} {A : Map V} {l : List (Dart V)} (a : Tree A l) (e : V ≃ W) :
      Tree (A.rename e) (l.map (onDart e))

end Map

abbrev Signal := ℕ × ℕ

namespace Patch

structure Piece (s : ℕ) where
  n : ℕ
  size : n ≤ 3*s
  G : Map (Fin n)
  rule : Fin n → LocalRule
  leg : Fin s → Dart (Fin n)
  inj : Function.Injective leg
  fixed : ∀ i, G.flip (leg i) = leg i
  preconn : G.Preconn
  disk : G.Disk (List.ofFn leg)
  tree : G.Tree (List.ofFn leg)
  e : ℤ

variable {s : ℕ}

def Piece.eval (p : Piece s) := p.G.partition p.rule p.leg

structure Piece.Bounds (p : Piece s) (K M L H w : ℕ) : Prop where
  lower : -(L:ℤ)*w ≤ p.e
  upper : p.e ≤ ((H:ℤ)+M)*w
  wide : ∀ v, (p.rule v).Small (1000*(K+1)*w)
  narrow : (-(L:ℤ)+M)*w < p.e → p.e < H*w → ∀ v, (p.rule v).Small (1000*w)

def CanExpand (K M L H w : ℕ) : Prop :=
  ∀ {V : Type} [Finite V], Nat.card V ≤ K → ∀ (G : Map V) (r : V → LocalRule),
    (∀ v, (r v).Small w) → ∀ {s : ℕ}, 0 < s → ∀ leg : Fin s → Dart V,
    Function.Injective leg → (∀ i, G.flip (leg i) = leg i) →
    ∃ (c : ℕ) (t : Fin c → Piece s), c ≤ 2^(2*w) ∧
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x : Fin s → Signal, (G.partition r leg x : ℝ) =
        ∑ i, (2:ℝ)^(t i).e * (t i).eval x

end Patch

def PatchRule : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ L H : ℕ, 2*M < L → 2*M < H →
    ∀ᶠ w in Filter.atTop, Patch.CanExpand K M L H w

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar

structure Params where
  a : ℕ
  K : ℕ
  M : ℕ
  apos : 0 < a
  kpos : 0 < K

def patchBits (w : ℕ) := 2*w

namespace Params
variable (p : Params)
def rate := 100*p.a
def q := 100*p.a*(p.K+1)
def damage := 120*p.a*p.K*p.q^p.K
def B := 2*p.damage
def F := 1000*(p.K+1)
def C := p.F*(12*p.K) + 2*p.F + 4
def L := max (100*p.B*(2*p.C+2)) (2*p.M+1)
def H := 4*p.B*p.L
def bits (w : ℕ) := p.F * patchBits w
def low (w : ℕ) (e : ℤ) : ℕ := if 2*e ≤ -(p.L:ℤ)*patchBits w then 1 else 0
def high (w : ℕ) (e : ℤ) : ℕ := if 4*(p.B:ℤ)*p.L*patchBits w ≤ e then 1 else 0
def CanPatch (w : ℕ) := Patch.CanExpand p.K p.M p.L p.H (patchBits w)
def buffer (w : ℕ) := p.K*p.q^p.K + p.B + (p.H+p.M)*patchBits w
def depth (w N : ℕ) := 2*p.L * patchBits w * N

set_option maxHeartbeats 4000000 in
lemma rate_pos : 0 < p.rate := Nat.mul_pos (by decide) p.apos
set_option maxHeartbeats 4000000 in
lemma qpos : 0 < p.q := Nat.mul_pos p.rate_pos (Nat.succ_pos _)
set_option maxHeartbeats 4000000 in
lemma bpos : 0 < p.B := by
  have := p.apos
  have := p.kpos
  have := p.qpos
  unfold B damage
  positivity
set_option maxHeartbeats 4000000 in
lemma ML : 2*p.M < p.L := Nat.lt_of_succ_le (le_max_right ..)
set_option maxHeartbeats 4000000 in
lemma lpos : 0 < p.L := (Nat.zero_le _).trans_lt p.ML
set_option maxHeartbeats 4000000 in
lemma LH : p.L ≤ p.H := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p.bpos)
set_option maxHeartbeats 4000000 in
lemma largeL : 8*p.B*(p.C+2) ≤ p.L :=
  (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 8 ≤ 100)) (by omega)).trans
    (le_max_left ..)
set_option maxHeartbeats 4000000 in
lemma low_le_one (w : ℕ) (e : ℤ) : p.low w e ≤ 1 := by unfold low; split <;> omega
set_option maxHeartbeats 4000000 in
lemma mild {w : ℕ} {e : ℤ} (h : p.low w e + p.high w e = 0) :
    (-(p.L:ℤ)+p.M) * patchBits w < e ∧ e < (p.H:ℤ)*patchBits w := by
  simp [low,high] at h
  have a : 2*(p.M:ℤ)*patchBits w ≤ (p.L:ℤ)*patchBits w := by
    exact_mod_cast Nat.mul_le_mul_right _ p.ML.le
  exact ⟨by linarith,by unfold H; push_cast; omega⟩

set_option maxHeartbeats 4000000 in
lemma unscaled_low (w : ℕ) (e : ℤ) :
    p.low w e = if e ≤ -(p.L:ℤ)*w then 1 else 0 := by
  unfold low patchBits
  push_cast
  split_ifs <;> first | rfl | exfalso; linarith
set_option maxHeartbeats 4000000 in
lemma unscaled_high (w : ℕ) (e : ℤ) :
    p.high w e = if 2*(p.H:ℤ)*w ≤ e then 1 else 0 := by
  unfold high H patchBits
  push_cast
  split_ifs <;> first | rfl | exfalso; linarith
end Params

end SumProductProof.Grammar

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar

namespace Params
variable (p : Params)
def area (m : ℕ) (s : Scale) (r : ℕ) := 12^r * s.B m
def width (t : ℕ) (s : Scale) (r : ℕ) := (2^20)^r * s.B (t+1)
def cap (t : ℕ) (s : Scale) (r : ℕ) := (p.K+2)^r * s.B (t+50)
def dim (r : ℕ) := 1+4*r
def terminals (z : ℕ) (s : Scale) := s.N*s.B z
def quota (z : ℕ) (s : Scale) (r : ℕ) := p.a^(s.T-r) * (terminals z s * s.B 1)
variable (m z t : ℕ) (s : Scale)

set_option maxHeartbeats 4000000 in
lemma width_mono : Monotone (width t s) := fun _ _ a =>
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) a)
set_option maxHeartbeats 4000000 in
lemma start_width (r : ℕ) : s.B (t+1) ≤ width t s r := by
  simpa [width] using width_mono t s (Nat.zero_le r)
set_option maxHeartbeats 4000000 in
lemma area_mono : Monotone (area m s) := fun _ _ a =>
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) a)
set_option maxHeartbeats 4000000 in
lemma cap_mono : Monotone (p.cap t s) := fun _ _ a =>
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) a)
set_option maxHeartbeats 4000000 in
lemma dim_mono : Monotone dim := by intro i j h; unfold dim; omega
set_option maxHeartbeats 4000000 in
lemma quota_anti : Antitone (p.quota z s) := fun _ _ a =>
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p.apos (Nat.sub_le_sub_left a _))
set_option maxHeartbeats 4000000 in
lemma quota_pos (r) : 0 < p.quota z s r :=
  Nat.mul_pos (Nat.pow_pos p.apos) (Nat.mul_pos (Nat.mul_pos s.N_pos (s.B_pos _)) (s.B_pos _))
set_option maxHeartbeats 4000000 in
lemma quota_step {r} (h : r < s.T) : p.quota z s r = p.a*p.quota z s (r+1) := by
  rw [quota,quota,show s.T-r = s.T-(r+1)+1 by omega,pow_succ',mul_assoc]
set_option maxHeartbeats 4000000 in
lemma quota_end : p.quota z s s.T = s.N*s.B z*s.B 1 := by simp [quota,terminals]
set_option maxHeartbeats 4000000 in
lemma width_end : width t s s.T = s.B (t+21) := by
  rw [width,← pow_mul,← s.B_eq,← s.B_add,show 20+(t+1) = t+21 by omega]
set_option maxHeartbeats 4000000 in
lemma cap_end : p.cap t s s.T ≤ s.B (p.K+2+(t+50)) := by
  rw [s.B_add,s.B_eq (p.K+2),pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
end Params

end SumProductProof.Grammar

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Function

structure PanelCert (M b : ℕ) [NeZero b] where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+b+2)^1000
  test : Env (Option (Fin b) × alphabet) → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hm : Nat.card V ≤ M) (h : G.Panel terminal) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun x => (terminal x,c x)) v)
  sound {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hr : ∃! v, terminal v = some 0) (c : V → alphabet)
      (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) :
    G.Panel terminal ∧ Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v))
      (v : V) : ∃ w, terminal w = some 0

instance instP52PanelCertfinite : (fun {α : Sort _} (_ : α) => α) (@PanelCert.finite) := @PanelCert.finite

end SumProductProof

end
end
