import Mathlib
import Conjectures.Erdos.P52.Part000

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {X Y S : Type} [Finite X] [Finite Y] {B : Board S X}
    {x : X → ℚ} {u : X → ℤ} {m : ℕ}

def Clears (x : X → ℚ) (m : ℕ) (u : X → ℤ) :=
  0 < m ∧ ∀ i, (u i : ℚ) = (m:ℚ)*x i

set_option maxHeartbeats 4000000 in
lemma clearable (x : X → ℚ) : ∃ m : ℕ, ∃ u, Clears x m u := by
  let _ := Fintype.ofFinite X
  let m := ∏ i, (x i).den
  have hm : 0 < m := Finset.prod_pos (fun i _ => Rat.den_pos (x i))
  have h (i : X) : (x i).den ∣ m :=
    Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
  choose k hk using h
  refine ⟨m,fun i => (x i).num * (k i:ℤ),hm,fun i => ?_⟩
  rw [hk i]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

def common (x : X → ℚ) := (clearable x).choose
def cleared (x : X → ℚ) := (clearable x).choose_spec.choose

set_option maxHeartbeats 4000000 in
lemma clears_spec (x : X → ℚ) : Clears x (common x) (cleared x) :=
  (clearable x).choose_spec.choose_spec

omit [Finite X] in
set_option maxHeartbeats 4000000 in
lemma Clears.unique {n : ℕ} {v : X → ℤ} (h : Clears x m u) (k : Clears x n v) :
    (n:ℤ) • u = (m:ℤ) • v := by
  funext i
  apply Int.cast_injective (α:=ℚ)
  simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,h.2,k.2,Int.cast_natCast]
  ring

namespace Book
variable (H : Book S)

def qval (B : Board S X) (x : X → ℚ) : WithBot ℝ := H.val B (cleared x)
def qreal (B : Board S X) (x : X → ℚ) : ℝ := H.real B (cleared x)

set_option maxHeartbeats 4000000 in
lemma of_clear (B : Board S X) (h : Clears x m u) : H.qval B x = H.val B u := by
  have k := clears_spec x
  rw [qval,← H.scale B (cleared x) (show (m:ℤ) ≠ 0 by exact_mod_cast h.1.ne'),
    k.unique h,H.scale B u (show (common x:ℤ) ≠ 0 by exact_mod_cast k.1.ne')]

set_option maxHeartbeats 4000000 in
lemma qval_int (B : Board S X) (u : X → ℤ) :
    H.qval B (Int.cast ∘ u) = H.val B u :=
  H.of_clear (m:=1) B ⟨one_pos,fun i => by simp⟩

set_option maxHeartbeats 4000000 in
lemma qreal_int (B : Board S X) (u : X → ℤ) :
    H.qreal B (Int.cast ∘ u) = H.real B u := by
  change (H.qval B (Int.cast ∘ u)).unbotD 0 = _
  rw [H.qval_int]
  rfl

set_option maxHeartbeats 4000000 in
lemma qval_bot (B : Board S X) (x : X → ℚ) : H.qval B x = ⊥ ↔ x = 0 := by
  rw [qval,H.dead]
  constructor
  · intro e
    funext i
    have h := clears_spec x
    have he := h.2 i
    rw [e,Pi.zero_apply,Int.cast_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left ((Nat.cast_pos.mpr h.1 : (0:ℚ)<_).ne')
  rintro rfl
  funext i
  apply Int.cast_injective (α:=ℚ)
  rw [(clears_spec _).2]
  simp

@[simp] lemma qzero (B : Board S X) : H.qval B 0 = ⊥ := (H.qval_bot ..).mpr rfl

set_option maxHeartbeats 4000000 in
lemma qval_eq (B : Board S X) (hx : x ≠ 0) : H.qval B x = ↑(H.qreal B x) :=
  H.val_eq_real B ((H.dead B (cleared x)).not.mp ((H.qval_bot B x).not.mpr hx))

end Book

end
end Ledger
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

set_option maxHeartbeats 4000000 in
lemma integer_factors [Finite X] {f : X → ℚ} (h : P.Pure f) (D : Finset R)
    (p : Covers P D) :
    ∃ c : ℚ, ∃ v : R → X → ℤ, (∀ s, P.At s (v s)) ∧
      ∀ x, f x = c * (intMap v D x:ℚ) := by
  by_cases e : f = 0
  · exact ⟨0,fun _ _ => 1,fun _ _ _ _ => rfl,by simp [e]⟩
  obtain ⟨z,hz⟩ := Function.ne_iff.mp e
  have t : f z ≠ 0 := hz
  let v (s : R) (x : X) := f (P.replace s z x) / f z
  choose m u hu using fun s => clearable (v s)
  let M := ∏ s ∈ D, (m s:ℚ)
  have hm : 0 < M := Finset.prod_pos fun s _ => Nat.cast_pos.mpr (hu s).1
  refine ⟨f z/M,u,fun s x y q => ?_,fun x => ?_⟩
  · apply Int.cast_injective (α:=ℚ)
    rw [(hu s).2,(hu s).2]
    dsimp only [v]
    rw [show P.replace s z x = P.replace s z y from P.get_eq s z _ _ q]
  have a : (intMap u D x:ℚ) = M * ∏ s ∈ D, v s x := by
    rw [intMap,Int.cast_prod]
    simp only [M,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun s _ => (hu s).2 x)
  rw [a,← mul_assoc,div_mul_cancel₀ _ hm.ne']
  exact h.pieces t D x fun s hs => p s hs _ _

end Ledger.Lift

end
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [Finite X] {n : ℕ} {r t : ℝ}

def coordinate (x y : X → ℤ) (i : Bool) := if i then y else x
def counts (u : Fin n → Bool) : ℕ := ∑ i, if u i then 1 else 0

def strand (x y : X → ℤ) (u : Fin n → Bool) (z : Fin n → X) : ℤ :=
  ∏ i, coordinate x y (u i) (z i)

def charge (u : Fin n → Bool) (r t : ℝ) := n * r + counts u * (t-r)

set_option maxHeartbeats 4000000 in
lemma counts_le (u : Fin n → Bool) : counts u ≤ n := by
  unfold counts
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ => 1)
    (fun i _ => show (if u i then 1 else 0) ≤ 1 by split <;> simp))

set_option maxHeartbeats 4000000 in
lemma charge_start (u : Fin (n+1) → Bool) (r t : ℝ) :
    charge u r t = (if u 0 then t else r) + charge (fun i : Fin n => u i.succ) r t := by
  have he : counts u = (if u 0 then 1 else 0) + counts (fun i : Fin n => u i.succ) := by
    simp only [counts,Fin.sum_univ_succ]
  rw [charge,he,charge]
  cases h : u 0 <;> simp <;> ring

omit [Finite X] in
set_option maxHeartbeats 4000000 in
lemma strand_sum (x y : X → ℤ) (n : ℕ) :
    tpow (x+y) n = ∑ u : Fin n → Bool, strand x y u := by
  funext z
  have e := Fintype.prod_sum (κ:=fun _ : Fin n => Bool) (fun i b => coordinate x y b (z i))
  simpa only [Fintype.sum_bool,coordinate,Bool.false_eq_true,ite_false,ite_true,add_comm,
    tpow_apply,Pi.add_apply,Finset.sum_apply,strand] using e

def peel (n : ℕ) (X : Type) : (Fin (n+1) → X) ≃ X × (Fin n → X) :=
  (Fin.consEquiv (fun _ : Fin (n+1) => X)).symm

omit [Finite X] in
set_option maxHeartbeats 4000000 in
lemma peel_rel (B : Board S X) (s : S) (x y : Fin (n+1) → X) :
    (B.pow (n+1)).rel s x y ↔ (B.prod (B.pow n)).rel s (peel n X x) (peel n X y) := by
  exact ⟨fun h => ⟨h 0,fun i => h i.succ⟩,
    fun h i => Fin.cases h.1 (fun j => h.2 j) i⟩

omit [Finite X] in
set_option maxHeartbeats 4000000 in
lemma strand_start (x y : X → ℤ) (u : Fin (n+1) → Bool) :
    strand x y u = tmul (coordinate x y (u 0))
      (strand x y (fun i : Fin n => u i.succ)) ∘ peel n X := by
  funext z
  rw [strand,Fin.prod_univ_succ]
  rfl

variable {x y : X → ℤ} {B : Board S X}

set_option maxHeartbeats 4000000 in
lemma word_arch (hx : Arch x r) (hy : Arch y t) (u : Fin n → Bool) :
    Arch (strand x y u) (charge u r t) := by
  induction n with
  | zero =>
    let _ := Fintype.ofFinite X
    simp [Arch,weight_eq,strand,charge,counts]
  | succ n ih =>
    let _ := Fintype.ofFinite X
    have ha : Arch (coordinate x y (u 0)) (if u 0 then t else r) := by
      cases e : u 0 <;> simp only [coordinate,Bool.false_eq_true,ite_false,ite_true] <;> assumption
    have hb := ha.tmul (ih fun i => u i.succ)
    rw [Arch,weight_eq] at hb
    rw [Arch,charge_start,strand_start,weight_eq]
    exact (Equiv.sum_comp (peel n X) (fun z =>
      ((tmul (coordinate x y (u 0)) (strand x y (fun i : Fin n => u i.succ)) z : ℤ):ℝ)^2)).le.trans hb

namespace Book

variable (H : Book S)

set_option maxHeartbeats 4000000 in
lemma by_letter (u : Fin n → Bool) (hx : H.val B x ≤ ↑r) (hy : H.val B y ≤ ↑t) :
    H.val (B.pow n) (strand x y u) ≤ ↑(charge u r t) := by
  induction n with
  | zero =>
    rw [show strand x y u = 1 by ext; simp [strand],H.single]
    simp [charge,counts]
  | succ n ih =>
    have ha : H.val B (coordinate x y (u 0)) ≤ ↑(if u 0 then t else r) := by
      cases e : u 0 <;> simp only [coordinate,Bool.false_eq_true,ite_false,ite_true] <;> assumption
    rw [charge_start,strand_start]
    refine le_trans ?_ (H.product ha (ih fun i => u i.succ))
    exact (H.val_eq (e:=peel n X) (fun s => peel_rel B s) (fun _ => rfl)).le

set_option maxHeartbeats 4000000 in
lemma power (B : Board S X) (x : X → ℤ) (n : ℕ) :
    H.val (B.pow n) (tpow x n) = n • H.val B x := by
  induction n with
  | zero => rw [show tpow x 0 = 1 by ext; simp,H.single,zero_smul]
  | succ n ih =>
    have eq (u : Fin (n+1) → X) :
        tpow x (n+1) u = tmul x (tpow x n) (peel n X u) := by rw [tpow,Fin.prod_univ_succ]; rfl
    rw [H.val_eq (e:=peel n X) (fun s => peel_rel B s) eq,H.pair,ih,succ_nsmul,add_comm]

set_option maxHeartbeats 4000000 in
lemma power_le {a : ℝ} (h : H.val B x ≤ ↑a) (n : ℕ) :
    H.val (B.pow n) (tpow x n) ≤ ↑(n * a) := by
  rw [H.power,← nsmul_eq_mul,WithBot.coe_nsmul]
  exact nsmul_le_nsmul_right h n

end Book

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [Finite X]

 
def Tested (H : Book S) : Prop :=
  ∀ {X : Type} [Finite X] (B : Board S X) {T : X → ℤ}, T ≠ 0 →
  ∀ m : ℕ, 0 < m →
    ¬ ∀ n : ℕ, ∃ E Z : (Fin n → X) → ℤ,
       ((m:ℤ)^n) • tpow T n = E + Z ∧ Arch E (n * (log m - 1)) ∧
       H.val (B.pow n) Z ≤ ↑(n * (H.real B T - 1))

omit [Finite X] in
set_option maxHeartbeats 4000000 in
lemma tpow_scale (f : X → ℤ) (n : ℕ) (m : ℤ) :
    tpow (m • f) n = m^n • tpow f n := by
  funext z
  simp [Finset.prod_mul_distrib]

set_option maxHeartbeats 4000000 in
lemma div_scalar {X : Type} {f : X → ℤ} {m : ℤ} (h : ∀ x, m ∣ f x) : ∃ g : X → ℤ, f = m • g := by
  choose g hg using h
  exact ⟨g,funext hg⟩

set_option maxHeartbeats 4000000 in
lemma common_denom {X : Type} {x y : X → ℤ} {m : ℕ}
    (h : ∀ i, (m:ℤ) ∣ x i-y i) : ∃ z, (m:ℤ) • z = x + -y := by
  obtain ⟨z,hz⟩ := div_scalar (f:=x-y) h
  exact ⟨z,by rw [← hz,sub_eq_add_neg]⟩

namespace Book
variable {H : Book S} {B : Board S X} {x y z : X → ℤ}
    {c u b t : ℝ} {D : Finset S}

set_option maxHeartbeats 4000000 in
lemma stability (hD : D.Nonempty) (hL : B.supp ⊆ D) {m : ℕ}
    (hm : 0 < m) (he : (m:ℤ) • z = x + y) (hp : ↑c ≤ H.val B x)
    (hy : H.val B y ≤ ↑b) (hl : b + H.toll D < c) :
    z ≠ 0 ∧ c ≤ H.real B z + H.toll D := by
  have hn : (m:ℤ) ≠ 0 := by positivity
  have bound (k : ℝ) (hk : H.val B z ≤ ↑k) (hbk : b ≤ k) : c ≤ k + H.toll D := by
    have h := H.add (x:=(m:ℤ) • z) (z:=-y) hD hL
      ((H.scale B z hn).le.trans hk) ((H.neg B y).le.trans
        (hy.trans (WithBot.coe_le_coe.mpr hbk)))
    rw [he,add_neg_cancel_right] at h
    exact WithBot.coe_le_coe.mp (hp.trans h)
  have hz : z ≠ 0 := by
    intro h
    exact hl.not_ge (bound b (by simp [h]) le_rfl)
  refine ⟨hz,?_⟩
  by_cases hlt : H.real B z ≤ b
  · exact (hl.not_ge (bound b ((H.val_le_real ..).trans (WithBot.coe_le_coe.mpr hlt)) le_rfl)).elim
  exact bound _ (H.val_le_real ..) (le_of_not_ge hlt)

end Book

end
end Ledger
end

section
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S X Y Z I J K : Type} {B : Board S X} {C : Board S Y} {D : Board S Z}
    [CommSemiring K] {f : X → K} {g : Y → K} {h : Z → K}

set_option maxHeartbeats 4000000 in
lemma Res.trans [Finite X] [Finite Y] (u : B.Res f C g) (v : C.Res g D h) : B.Res f D h := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [res_iff] at u v ⊢
  obtain ⟨p,hp,e⟩ := u
  obtain ⟨q,hq,k⟩ := v
  let M := (B.prod D).prod C
  have a : M.Local (B.prod C) (fun w => (w.1.1,w.2)) := fun _ _ _ b => ⟨b.1.1,b.2⟩
  have b : M.Local (C.prod D) (fun w => (w.2,w.1.2)) := fun _ _ _ c => ⟨c.2,c.1.2⟩
  refine ⟨_,((hp.pull a).mul (hq.pull b)).contract,fun z => ?_⟩
  simp only [k,e,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

set_option maxHeartbeats 4000000 in
lemma Res.tmul {P : Board S I} {u : I → K}
    [Finite X] [Finite Z] (a : B.Res f C g) (b : D.Res h P u) :
    (B.prod D).Res (Ledger.tmul f h) (C.prod P) (Ledger.tmul g u) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Z
  rw [res_iff] at a b ⊢
  obtain ⟨p,hp,e⟩ := a
  obtain ⟨q,hq,k⟩ := b
  let M := (B.prod D).prod (C.prod P)
  have r : M.Local (B.prod C) (fun w => (w.1.1,w.2.1)) := fun _ _ _ i => ⟨i.1.1,i.2.1⟩
  have t : M.Local (D.prod P) (fun w => (w.1.2,w.2.2)) := fun _ _ _ i => ⟨i.1.2,i.2.2⟩
  refine ⟨_,(hp.pull r).mul (hq.pull t),fun z => ?_⟩
  simp only [tmul_apply,e,k,Finset.sum_mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact mul_mul_mul_comm .. 

def manyKernel (p : X × Y → K) (n : ℕ) (w : (Fin n → X) × (Fin n → Y)) :=
  ∏ i, p (w.1 i,w.2 i)

set_option maxHeartbeats 4000000 in
lemma Pure.manyKernel {p : X × Y → K} (hp : (B.prod C).Pure p) (n : ℕ) :
    ((B.pow n).prod (C.pow n)).Pure (Board.manyKernel p n) := by
  refine Pure.prod (D:=Finset.univ) (f:=fun (i : Fin n) (w : (Fin n → X) × (Fin n → Y)) => p (w.1 i,w.2 i)) fun i _ => ?_
  exact hp.pull (C:=(B.pow n).prod (C.pow n)) (u:=fun w => (w.1 i,w.2 i)) (fun _ _ _ h => ⟨h.1 i,h.2 i⟩)

set_option maxHeartbeats 4000000 in
lemma kernel_power [Fintype X] {p : X × Y → K} (hg : ∀ y, g y = ∑ x, f x * p (x,y))
    (n : ℕ) (y : Fin n → Y) : tpow g n y = ∑ x, tpow f n x * manyKernel p n (x,y) := by
  simp only [tpow_apply,hg,manyKernel,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (κ:=fun _ : Fin n => X) (fun i x => f x * p (x,y i))

set_option maxHeartbeats 4000000 in
lemma Res.pow [Finite X] (u : B.Res f C g) (n : ℕ) :
    (B.pow n).Res (tpow f n) (C.pow n) (tpow g n) := by
  let _ := Fintype.ofFinite X
  rw [res_iff] at u ⊢
  obtain ⟨p,hp,he⟩ := u
  exact ⟨_,hp.manyKernel n,kernel_power he n⟩

set_option maxHeartbeats 4000000 in
lemma Res.hom [Finite X] {F A : Type} [CommSemiring A] [FunLike F K A] [RingHomClass F K A]
    (r : B.Res f C g) (j : F) : B.Res (j ∘ f) C (j ∘ g) := by
  let _ := Fintype.ofFinite X
  rw [res_iff] at r ⊢
  obtain ⟨k,hk,e⟩ := r
  exact ⟨_,hk.map j,fun y => by simp [e,map_sum]⟩

end
end Ledger.Board
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X I : Type} {s : Finset I} {m : I → ℕ} {c : ℝ}
  {H : Book S} {B : Board S X} {D : Finset S} {x : X → ℤ}

set_option maxHeartbeats 4000000 in
lemma coefficients (hm : ∀ i ∈ s, m i ≠ 0)
    (hc : (↑s : Set I).Pairwise (Function.onFun Nat.Coprime m)) :
    ∃ a : I → ℤ, ∀ i ∈ s, ∀ j, a j ≡ (if j = i then 1 else 0) [ZMOD m i] := by
  refine ⟨fun j => (Nat.chineseRemainderOfFinset (fun i => if j = i then 1 else 0)
    m s hm hc).val,?_⟩
  intro i hi j
  have h := (Nat.chineseRemainderOfFinset (fun i => if j = i then 1 else 0)
    m s hm hc).property i hi
  apply Int.modEq_iff_dvd.mpr
  simpa only [apply_ite (Nat.cast : ℕ → ℤ),Nat.cast_one,Nat.cast_zero] using h.dvd

set_option maxHeartbeats 4000000 in
theorem combine {z : I → X → ℤ} (hm : ∀ i ∈ s, m i ≠ 0)
    (hc : (↑s : Set I).Pairwise (Function.onFun Nat.Coprime m))
    (hz : ∀ i ∈ s, ∀ u, (m i:ℤ) ∣ x u - z i u) :
    ∃ a : I → ℤ, ∀ u, ((∏ i ∈ s, m i:ℕ):ℤ) ∣ x u - (∑ i ∈ s, a i • z i) u := by
  obtain ⟨a,ha⟩ := coefficients hm hc
  refine ⟨a,fun u => ?_⟩
  rw [Nat.cast_prod,Finset.sum_apply]
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hij
    have e : Nat.gcd (m i) (m j) = 1 := hc hi hj hij
    have h := Nat.gcd_eq_gcd_ab (m i) (m j)
    rw [e,Nat.cast_one] at h
    exact ⟨(m i).gcdA (m j),(m i).gcdB (m j),by rw [mul_comm,mul_comm _ (m j : ℤ)]; exact h.symm⟩
  intro i hi
  have hi' := Int.ModEq.sum (s:=s) (fun j _ => (ha i hi j).mul_right (z j u))
  have hn : ∑ j ∈ s, (a j • z j) u ≡ z i u [ZMOD m i] := by
    simpa [ite_mul,hi] using hi'
  exact Int.modEq_iff_dvd.mp (hn.trans (Int.modEq_iff_dvd.mpr (hz i hi u)))

variable [Finite X]
set_option maxHeartbeats 4000000 in
lemma Book.scale_le {b : ℝ} (h : H.val B x ≤ ↑b) (a : ℤ) :
    H.val B (a • x) ≤ ↑b := by
  by_cases ha : a = 0
  · simp [ha]
  exact (H.scale B x ha).le.trans h

set_option maxHeartbeats 4000000 in
theorem book_crt (hD : D.Nonempty) (hL : B.supp ⊆ D) (hm : ∀ i ∈ s, m i ≠ 0)
    (hc : (↑s : Set I).Pairwise (Function.onFun Nat.Coprime m))
    (hz : ∀ i ∈ s, ∃ y : X → ℤ, (∀ u, (m i:ℤ) ∣ x u - y u) ∧ H.val B y ≤ ↑c) :
    ∃ y : X → ℤ, (∀ u, ((∏ i ∈ s, m i:ℕ):ℤ) ∣ x u-y u) ∧
      H.val B y ≤ ↑(c+H.width D*log s.card) := by
  choose! z hv hp using hz
  obtain ⟨a,ha⟩ := combine hm hc hv
  exact ⟨_,ha,H.total hD hL s (fun i => a i • z i)
    (fun i hi => Book.scale_le (hp i hi) _)⟩

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y I : Type} {p : ℕ} {ρ a b u v : ℝ}
    {H : Book S} {B : Board S X} {C : Board S Y}
    {x : X → ℤ} {y : Y → ℤ}

structure Series (X : Type) where
  J : Type
  [finite : Fintype J]
  index : J → ℕ
  term : J → X → ℤ

instance instP52Seriesfinite : (fun {α : Sort _} (_ : α) => α) (@Series.finite) := @Series.finite

def rate (p : ℕ) (ρ : ℝ) (i : ℕ) := ρ * (i * log p)

def Series.apply (p : ℕ) (s : Series X) : X → ℤ :=
  ∑ i : s.J, (p:ℤ)^s.index i • s.term i

def Budget [Finite X] (H : Book S) (p : ℕ) (ρ : ℝ) (B : Board S X)
    (x : X → ℤ) (a u : ℝ) : Prop :=
  ∃ s : Series X, x = s.apply p ∧ (Fintype.card s.J:ℝ) ≤ exp u ∧
    ∀ i, H.val B (s.term i) ≤ ↑(a + rate p ρ (s.index i))

 
def Plain [Finite X] (H : Book S) (p : ℕ) (ρ : ℝ) (B : Board S X) (x : X → ℤ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    Budget H p ρ (B.pow n) (tpow x n) (n * (a+ε)) (n*ε)

variable [Finite X] [Finite Y]

set_option maxHeartbeats 4000000 in
lemma Budget.mono (h : Budget H p ρ B x a u) (ha : a ≤ b) (hu : u ≤ v) :
    Budget H p ρ B x b v := by
  obtain ⟨d,hx,hc,hp⟩ := h
  exact ⟨d,hx,hc.trans (Real.exp_le_exp.mpr hu),
    fun i => (hp i).trans (WithBot.coe_le_coe.mpr (by gcongr))⟩

set_option maxHeartbeats 4000000 in
lemma Budget.atom {i : ℕ} (hx : H.val B x ≤ ↑(a + rate p ρ i)) :
    Budget H p ρ B ((p:ℤ)^i • x) a 0 := by
  let s : Series X := ⟨Unit,fun _ => i,fun _ => x⟩
  exact ⟨s,by simp [s,Series.apply],by simp [s],fun _ => hx⟩

set_option maxHeartbeats 4000000 in
lemma Budget.plain (hx : H.val B x ≤ ↑a) (p : ℕ) (ρ : ℝ) :
    Budget H p ρ B x a 0 := by
  simpa only [pow_zero,one_smul] using
    Budget.atom (i:=0) (p:=p) (ρ:=ρ) (a:=a) (x:=x) (H:=H) (B:=B)
      (by simpa [rate] using hx)

set_option maxHeartbeats 4000000 in
lemma Budget.product (hx : Budget H p ρ B x a u) (hy : Budget H p ρ C y b v) :
    Budget H p ρ (B.prod C) (tmul x y) (a+b) (u+v) := by
  obtain ⟨s,rfl,hs,he⟩ := hx
  obtain ⟨t,rfl,ht,hf⟩ := hy
  let d : Series (X × Y) := ⟨s.J × t.J,fun z => s.index z.1+t.index z.2,
    fun z => tmul (s.term z.1) (t.term z.2)⟩
  refine ⟨d,?_,?_,?_⟩
  · funext z
    simp only [Series.apply,d,tmul_apply,Finset.sum_apply,Fintype.sum_prod_type,Finset.sum_mul_sum,
      Pi.smul_apply,smul_eq_mul,pow_add]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  · simp only [d,Fintype.card_prod,Nat.cast_mul,Real.exp_add]
    exact mul_le_mul hs ht (Nat.cast_nonneg _) (Real.exp_pos _).le
  rintro ⟨i,j⟩
  apply le_trans (H.product (he i) (hf j))
  apply WithBot.coe_le_coe.mpr
  dsimp [d,rate]
  push_cast
  exact le_of_eq (by ring)

set_option maxHeartbeats 4000000 in
lemma Budget.contract (h : Budget H p ρ B x a u) (f : B.Res x C y) :
    Budget H p ρ C y a u := by
  let _ := Fintype.ofFinite X
  obtain ⟨s,rfl,hs,hp⟩ := h
  obtain ⟨k,hk,he⟩ := (Board.res_iff ..).mp f
  let d : Series Y := ⟨s.J,s.index,fun i y => ∑ x, s.term i x * k (x,y)⟩
  refine ⟨d,?_,hs,fun i => (H.contract ?_).trans (hp i)⟩
  · funext z
    simp only [he,d,Series.apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,
      Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  rw [Board.res_iff]
  exact ⟨k,hk,fun _ => rfl⟩

set_option maxHeartbeats 4000000 in
lemma Plain.mono (h : Plain H p ρ B x a) (ha : a ≤ b) : Plain H p ρ B x b := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl

set_option maxHeartbeats 4000000 in
lemma Plain.move (h : Plain H p ρ B x a) (hr : B.Res x C y) : Plain H p ρ C y a := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.contract (hr.pow _)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Finset Filter
variable {S X : Type} [Finite X] {H : Book S} {B : Board S X}
    {p k : ℕ} {ρ a u : ℝ} {x : X → ℤ} {D : Finset S}

set_option maxHeartbeats 4000000 in
lemma log_of_size {j : ℕ} (h : (j:ℝ) ≤ exp u) (hu : 0 ≤ u) : log j ≤ u := by
  rcases j.eq_zero_or_pos with e|e
  · simpa [e] using hu
  exact (Real.log_le_iff_le_exp (by positivity)).mpr h

set_option maxHeartbeats 4000000 in
lemma Budget.extract (h : Budget H p ρ B x a u) (hD : D.Nonempty) (hL : B.supp ⊆ D)
    (hr : 0 ≤ ρ) (hu : 0 ≤ u) (k : ℕ) :
    ∃ z : X → ℤ, (∀ i, ((p^k:ℕ):ℤ) ∣ x i - z i) ∧
      H.val B z ≤ ↑(a + rate p ρ k + H.width D * u) := by
  obtain ⟨s,rfl,hs,hp⟩ := h
  let v (i : s.J) := (p:ℤ)^s.index i • s.term i
  let J := Finset.univ.filter fun i => s.index i < k
  refine ⟨∑ i ∈ J, v i,?_,?_⟩
  · intro i
    have eq : s.apply p = ∑ j ∈ J, v j +
        ∑ j ∈ Finset.univ.filter (fun j => ¬ s.index j < k), v j :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [eq,Pi.add_apply,add_sub_cancel_left,Finset.sum_apply,Nat.cast_pow]
    apply Finset.dvd_sum
    intro j hj
    unfold v
    rw [Pi.smul_apply,smul_eq_mul]
    exact (pow_dvd_pow (p:ℤ) (le_of_not_gt (mem_filter.mp hj).2)).trans (dvd_mul_right ..)
  refine H.sum hD hL ?_ (log_of_size ((Nat.cast_le.mpr (card_le_univ J)).trans hs) hu)
  intro i hi
  refine Book.scale_le ((hp i).trans (WithBot.coe_le_coe.mpr ?_)) _
  have := (mem_filter.mp hi).2
  have := Real.log_natCast_nonneg p
  unfold rate
  gcongr

def order (p : ℕ) (ρ g : ℝ) (n : ℕ) : ℕ := ⌈(n:ℝ) * g / (4 * ρ * log p)⌉₊

set_option maxHeartbeats 4000000 in
lemma order_low (hp : p.Prime) {g : ℝ} (hr : 0 < ρ) (n : ℕ) :
    (n:ℝ)*g ≤ 4*ρ*log ((p^order p ρ g n:ℕ):ℝ) := by
  have hl := Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ)<p)
  rw [Nat.cast_pow,Real.log_pow]
  have h : (n:ℝ)*g / (4*ρ*log p) ≤ order p ρ g n := Nat.le_ceil _
  linarith only [(div_le_iff₀ (by positivity)).mp h]

set_option maxHeartbeats 4000000 in
lemma order_high (hp : p.Prime) {g : ℝ} (hr : 0 < ρ) (hg : 0 < g) (n : ℕ) :
    rate p ρ (order p ρ g n) ≤ n*g/4 + ρ*log p := by
  have hl := Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ)<p)
  have h : (order p ρ g n:ℝ) < (n:ℝ)*g / (4*ρ*log p)+1 := Nat.ceil_lt_add_one (by positivity)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)] at h
  unfold rate
  linarith only [h]

set_option maxHeartbeats 4000000 in
lemma big {c : ℝ} (hc : 0 < c) (a : ℝ) : ∀ᶠ n : ℕ in atTop, a < (n:ℝ)*c := by
  obtain ⟨n,h⟩ := exists_nat_gt (a/c)
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (div_lt_iff₀ hc).mp (h.trans_le (Nat.cast_le.mpr hk))
set_option maxHeartbeats 4000000 in
lemma Plain.approximation {g h : ℝ} (hg : 0 < g) (hp : p.Prime) (hr : 0 < ρ)
    (hD : D.Nonempty) (hL : B.supp ⊆ D) (ha : Plain H p ρ B x (h-g)) :
    ∀ᶠ n : ℕ in atTop, ∃ y : (Fin n → X) → ℤ,
      (∀ z, ((p^order p ρ g n:ℕ):ℤ) ∣ tpow x n z - y z) ∧
      H.val (B.pow n) y ≤ ↑(n*(h-g/2)) := by
  let ε := g/8/(1+H.width D)
  have hw := H.positive D
  have he : 0 < ε := by unfold ε; positivity
  have eq : (1+H.width D)*ε = g/8 := mul_div_cancel₀ _ (by positivity)
  filter_upwards [ha ε he,big (show 0 < g/8 by positivity) (ρ*log p)] with n hn hl
  obtain ⟨y,hy,hb⟩ := hn.extract hD ((B.supp_pow _).trans hL)
    hr.le (by positivity) (order p ρ g n)
  refine ⟨y,hy,hb.trans (WithBot.coe_le_coe.mpr ?_)⟩
  linarith only [hl,order_high hp hr hg n,congrArg (fun t => (n:ℝ)*t) eq]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter
variable {S X Y : Type} [Finite X] [Finite Y] {H : Book S} {B : Board S X} {C : Board S Y}
    {x : X → ℤ} {y : Y → ℤ} {p k : ℕ} {a b u v ρ : ℝ}

set_option maxHeartbeats 4000000 in
lemma Budget.pull (h : Budget H p ρ B x a u) {f : Y → X}
    (hf : C.Local B f) (e : ∀ i, y i = x (f i)) :
    Budget H p ρ C y a u := by
  rw [show y = fun i => x (f i) from funext e]
  exact h.contract (Board.res_pull x hf)

set_option maxHeartbeats 4000000 in
lemma Plain.pull (h : Plain H p ρ B x a) {f : Y → X}
    (hf : C.Local B f) (e : ∀ i, y i = x (f i)) :
    Plain H p ρ C y a := by
  rw [show y = fun i => x (f i) from funext e]
  exact h.move (Board.res_pull x hf)

set_option maxHeartbeats 4000000 in
lemma Plain.initial (hx : H.val B x ≤ ↑a) (p : ℕ) (ρ : ℝ) : Plain H p ρ B x a := by
  intro ε he
  filter_upwards with n
  exact (Budget.plain (H.power_le hx n) p ρ).mono
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (Nat.cast_nonneg _))
    (by positivity)

set_option maxHeartbeats 4000000 in
lemma Plain.shift {j : ℕ} (hx : H.val B x ≤ ↑(a + rate p ρ j)) :
    Plain H p ρ B ((p:ℤ)^j • x) a := by
  intro ε he
  filter_upwards with n
  rw [tpow_scale,← pow_mul]
  refine Budget.mono (Budget.atom ?_) le_rfl (by positivity)
  refine (H.power_le hx n).trans (WithBot.coe_le_coe.mpr ?_)
  unfold rate
  push_cast
  linarith only [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) he.le]

set_option maxHeartbeats 4000000 in
lemma Plain.product (hx : Plain H p ρ B x a) (hy : Plain H p ρ C y b) :
    Plain H p ρ (B.prod C) (tmul x y) (a+b) := by
  intro ε he
  filter_upwards [hx _ (half_pos he),hy _ (half_pos he)] with n hn hm
  let f : (Fin n → X × Y) → (Fin n → X) × (Fin n → Y) :=
    fun z => (Prod.fst ∘ z,Prod.snd ∘ z)
  refine ((hn.product hm).pull (f:=f) (C:=(B.prod C).pow n) (y:=tpow (tmul x y) n)
    (fun _ _ _ h => ⟨fun i => (h i).1,fun i => (h i).2⟩) ?_).mono
      (by exact le_of_eq (by ring)) (by exact le_of_eq (by ring))
  intro z
  simp [f,Finset.prod_mul_distrib]

set_option maxHeartbeats 4000000 in
lemma Plain.tight {h : ℝ} (ha : ∀ ε : ℝ, 0 < ε → Plain H p ρ B x (h+ε)) :
    Plain H p ρ B x h := by
  intro ε he
  filter_upwards [ha _ (half_pos he) _ (half_pos he)] with n hn
  exact hn.mono (by exact le_of_eq (by ring)) (by gcongr;linarith)

set_option maxHeartbeats 4000000 in
lemma Plain.all (h : Plain H p ρ B x a) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      Budget H p ρ (B.pow n) (tpow x n) (n*(a+ε)+C) (n*ε) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h ε he)
  let r := |H.real B x-(a+ε)|
  refine ⟨N*r,by unfold r; positivity,fun n => ?_⟩
  rcases le_total N n with hle|hle
  · exact (hN n hle).mono (le_add_of_nonneg_right (by unfold r; positivity)) le_rfl
  refine (Budget.plain (H.power_le (H.val_le_real B x) n) p ρ).mono ?_ (by positivity)
  have hs := mul_le_mul_of_nonneg_left (le_abs_self (H.real B x-(a+ε)))
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle : (n:ℝ) ≤ N) (abs_nonneg (H.real B x-(a+ε)))
  unfold r
  linarith only [hs.trans ht]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter
variable {S X : Type} [Finite X] {H : Book S} {B : Board S X}
    {x : X → ℤ} {p m n : ℕ} {a b u v ρ : ℝ}

set_option maxHeartbeats 4000000 in
lemma Budget.concat (hx : Budget H p ρ (B.pow m) (tpow x m) a u)
    (hy : Budget H p ρ (B.pow n) (tpow x n) b v) :
    Budget H p ρ (B.pow (m+n)) (tpow x (m+n)) (a+b) (u+v) := by
  let f : (Fin (m+n) → X) → (Fin m → X) × (Fin n → X) :=
    fun z => (fun i => z (Fin.castAdd n i), fun i => z (Fin.natAdd m i))
  refine (hx.product hy).pull (f:=f)
    (fun _ _ _ h => ⟨fun i => h (Fin.castAdd _ i),fun i => h (Fin.natAdd _ i)⟩) ?_
  intro z
  rw [tpow,Fin.prod_univ_add]
  rfl

set_option maxHeartbeats 4000000 in
lemma Budget.unroll (hx : Budget H p ρ ((B.pow m).pow n) (tpow (tpow x m) n) a u) :
    Budget H p ρ (B.pow (n*m)) (tpow x (n*m)) a u := by
  let f : (Fin (n*m) → X) → Fin n → Fin m → X :=
    fun z i j => z (finProdFinEquiv (i,j))
  refine hx.pull (f:=f) (fun _ _ _ h i j => h (finProdFinEquiv (i,j))) ?_
  intro z
  rw [tpow,← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  rfl

set_option maxHeartbeats 4000000 in
lemma Plain.power (hx : Plain H p ρ B x a) (n : ℕ) :
    Plain H p ρ (B.pow n) (tpow x n) (n*a) := by
  induction n with
  | zero =>
    apply Plain.initial
    rw [show tpow x 0 = 1 by ext; simp,H.single]
    simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*a)]
    refine (hx.product ih).pull (f:=peel n X) (fun s z z' => (peel_rel B s z z').mp) ?_
    intro z
    rw [tpow,Fin.prod_univ_succ]
    rfl

set_option maxHeartbeats 4000000 in
lemma Plain.root (hm : 0 < m) (hx : Plain H p ρ (B.pow m) (tpow x m) (m*a)) :
    Plain H p ρ B x a := by
  intro ε he
  obtain ⟨C,_,hc⟩ := hx.all (show 0 < (m:ℝ)*(ε/2) by positivity)
  filter_upwards [big (half_pos he) (C + m*|H.real B x-a|)] with n hn
  let r := n % m
  let k := n/m
  have hk : k*m+r = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n m
  have hh := (hc k).unroll.concat (Budget.plain (H.power_le (H.val_le_real B x) r) p ρ)
  rw [hk] at hh
  have hnk : (k:ℝ)*m+r = n := by exact_mod_cast hk
  have hre : (r:ℝ) * (H.real B x-a) ≤ m * |H.real B x-a| := by
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt n hm).le) (abs_nonneg _))
  refine hh.mono ?_ ?_
  · linarith only [hn,hre,congrArg (fun z : ℝ => z*(a+ε/2)) hnk,
      mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) he.le]
  · rw [← hnk]
    linarith only [mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) he.le,
      show 0 ≤ (k:ℝ)*m*ε by positivity]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y I : Type} [Finite X] [Finite Y] {H : Book S} {B : Board S X} {C : Board S Y}
  {x : X → ℤ} {y : Y → ℤ} {p : ℕ} {a b u v ρ : ℝ} {D : Finset S}

set_option maxHeartbeats 4000000 in
lemma Budget.overlay (h : Budget H p ρ B x a u) (hD : D.Nonempty) (hs : C.supp ⊆ D)
    (A : Finset I) (f : I → Y → X) (hf : ∀ i ∈ A, C.Local B (f i))
    (e : ∀ z, y z = ∑ i ∈ A, x (f i z)) (hc : log A.card ≤ b) :
    Budget H p ρ C y (a + H.width D * b) u := by
  obtain ⟨s,rfl,hsz,hcost⟩ := h
  let d : Series Y := ⟨s.J, s.index, fun j => ∑ i ∈ A, s.term j ∘ f i⟩
  refine ⟨d,?_,hsz,fun j => ?_⟩
  · funext z
    rw [e]
    simp only [Series.apply,d,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
  dsimp only [d]
  rw [add_right_comm a]
  exact H.sum hD hs (fun i hi =>
    (H.val_le_of_pull (hf i hi) (fun _ => rfl)).trans (hcost j)) hc

set_option maxHeartbeats 4000000 in
lemma Budget.merge [Fintype I] {z : I → X → ℤ}
    (h : ∀ i, Budget H p ρ B (z i) a u) (hc : (Fintype.card I:ℝ) ≤ exp v) :
    Budget H p ρ B (∑ i, z i) a (u+v) := by
  choose s hs hsz hcost using h
  let d : Series X := ⟨Σ i, (s i).J,fun j => (s j.1).index j.2, fun j => (s j.1).term j.2⟩
  refine ⟨d,?_,?_,fun j => hcost j.1 j.2⟩
  · simp only [hs,d,Series.apply,Fintype.sum_sigma]
  simp only [d,Fintype.card_sigma,Nat.cast_sum,Real.exp_add]
  have hj := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hsz i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,mul_comm] at hj
  exact hj.trans (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} {n : ℕ} {a b d θ : ℝ}

def low (n : ℕ) (θ : ℝ) := Finset.univ.filter fun u : Fin n → Bool => (counts u:ℝ) < θ*n
def high (n : ℕ) (θ : ℝ) := Finset.univ.filter fun u : Fin n → Bool => ¬(counts u:ℝ) < θ*n

def early (x y : X → ℤ) (n : ℕ) (θ : ℝ) := ∑ u ∈ low n θ, strand x y u
def late (x y : X → ℤ) (n : ℕ) (θ : ℝ) := ∑ u ∈ high n θ, strand x y u

set_option maxHeartbeats 4000000 in
lemma cuts (x y : X → ℤ) (n : ℕ) (θ : ℝ) :
    tpow (x+y) n = early x y n θ + late x y n θ := by
  rw [strand_sum,early,late,low,high,Finset.sum_filter_add_sum_filter_not]

set_option maxHeartbeats 4000000 in
lemma card_bound (A : Finset (Fin n → Bool)) : (A.card:ℝ) ≤ exp (n * log 2) := by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  have ha := Finset.card_le_univ A
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at ha
  exact_mod_cast ha

set_option maxHeartbeats 4000000 in
lemma card_log_bound (A : Finset (Fin n → Bool)) : log A.card ≤ n * log 2 := by
  by_cases h : A.card = 0
  · simpa [h] using (show 0 ≤ (n:ℝ) * log 2 from
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num)))
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr (card_bound A)

variable [Finite X] {x y : X → ℤ}

set_option maxHeartbeats 4000000 in
lemma early_bound (hx : Arch x a) (hy : Arch y (a+d)) (hd : 0 ≤ d) (n : ℕ) (θ : ℝ) :
    Arch (early x y n θ) (n * (a + θ*d + log 2)) := by
  rw [early,mul_add]
  refine Arch.sum ?_ (card_bound _)
  intro u hu
  refine (word_arch hx hy u).mono ?_
  have hl := (Finset.mem_filter.mp hu).2
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right hl.le hd]

set_option maxHeartbeats 4000000 in
lemma portion_bound (hx : Arch x a) (hy : Arch y a) (A : Finset (Fin n → Bool)) :
    Arch (∑ u ∈ A, strand x y u) (n * (a + log 2)) := by
  rw [mul_add]
  refine Arch.sum ?_ (card_bound _)
  intro u _
  simpa [charge] using word_arch hx hy u

set_option maxHeartbeats 4000000 in
lemma late_bound {H : Book S} {B : Board S X} {D : Finset S} (hD : D.Nonempty)
    (hL : B.supp ⊆ D) {h g : ℝ} (hg : 0 ≤ g) (hx : H.val B x ≤ ↑h)
    (hy : H.val B y ≤ ↑(h-g)) (n : ℕ) (θ : ℝ) :
    H.val (B.pow n) (late x y n θ) ≤ ↑(n * (h - θ*g + H.toll D)) := by
  rw [late,show n * (h - θ*g + H.toll D) =
    n * (h - θ*g) + H.width D * (n * log 2) by unfold Book.toll; ring]
  refine H.sum hD ((B.supp_pow _).trans hL) ?_ (card_log_bound _)
  intro u hu
  have hh := le_of_not_gt (Finset.mem_filter.mp hu).2
  refine (H.by_letter u hx hy).trans (WithBot.coe_le_coe.mpr ?_)
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right hh hg]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} {B : Board S X} {n : ℕ}
def indexOfWord (u : Fin n → Bool) : Fin (n+1) := ⟨counts u, Nat.lt_succ_of_le (counts_le u)⟩

abbrev wordsOf (j : Fin (n+1)) := {u : Fin n → Bool // indexOfWord u = j}

set_option maxHeartbeats 4000000 in
lemma word_arrangement (B : Board S X) (x y : X → ℤ)
    {j : Fin (n+1)} (u : wordsOf j) :
    ∃ f : (Fin n → X) → (Fin j.val → X) × (Fin (n-j.val) → X),
      (B.pow n).Local ((B.pow j.val).prod (B.pow (n-j.val))) f ∧
      ∀ z, strand x y u.val z = tmul (tpow y j.val) (tpow x (n-j.val)) (f z) := by
  let q : Fin n → Prop := fun i => u.val i = true
  have h : Fintype.card {i // q i} = j.val := by
    rw [Fintype.card_subtype, Finset.card_filter]
    exact congrArg Fin.val u.property
  have h' : Fintype.card {i // ¬q i} = n-j.val := by
    rw [Fintype.card_subtype_compl, h, Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq h).symm
  let d := (Fintype.equivFinOfCardEq h').symm
  refine ⟨fun z => (fun k => z (e k).val,fun k => z (d k).val),
    fun _ _ _ hr => ⟨fun k => hr (e k).val,fun k => hr (d k).val⟩,fun z => ?_⟩
  rw [strand,← Fintype.prod_subtype_mul_prod_subtype q]
  simp only [tmul_apply,tpow_apply]
  congr 1
  · refine Eq.trans (b:=∏ i : {i // q i}, y (z i.val)) ?_
      (Equiv.prod_comp e (fun i => y (z i.val))).symm
    exact Finset.prod_congr rfl (fun i _ => congrFun (ite_eq_left i.property) _)
  · refine Eq.trans (b:=∏ i : {i // ¬q i}, x (z i.val)) ?_
      (Equiv.prod_comp d (fun i => x (z i.val))).symm
    exact Finset.prod_congr rfl (fun i _ => congrFun (ite_eq_right i.property) _)

variable [Finite X] {H : Book S} {D : Finset S}
    {x y : X → ℤ} {p : ℕ} {a b u v ρ : ℝ}

set_option maxHeartbeats 4000000 in
lemma Budget.by_count (hD : D.Nonempty) (hs : B.supp ⊆ D) (j : Fin (n+1))
    (hx : Budget H p ρ (B.pow (n-j.val)) (tpow x (n-j.val)) a u)
    (hy : Budget H p ρ (B.pow j.val) (tpow y j.val) b v) :
    Budget H p ρ (B.pow n) (∑ w : wordsOf j, strand x y w.val)
      (b+a+n*H.toll D) (v+u) := by
  choose f hf he using fun w : wordsOf j => word_arrangement B x y w
  have hc : log (Finset.univ : Finset (wordsOf j)).card ≤ n * log 2 := by
    rw [Finset.card_univ, Fintype.card_subtype]
    exact card_log_bound _
  rw [Book.toll,mul_left_comm (n:ℝ)]
  exact (hy.product hx).overlay hD ((B.supp_pow n).trans hs) Finset.univ f
    (fun i _ => hf i) (fun z => by simp only [Finset.sum_apply,he]) hc

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter
set_option maxHeartbeats 4000000 in
lemma many_counts {δ : ℝ} (he : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1) ≤ exp (n*δ) := by
  filter_upwards [big (show 0 < (δ/2)^2 by positivity) 1] with n hn
  have hg := mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hs := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ((n:ℝ)*(δ/2))) 2
  rw [sq (exp _),← Real.exp_add,show (n:ℝ)*(δ/2)+n*(δ/2) = n*δ by ring] at hs
  linarith only [hg,hs,mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) he.le]

variable {S X : Type} [Finite X] {H : Book S} {B : Board S X} {D : Finset S}
    {x y : X → ℤ} {p : ℕ} {a ρ : ℝ}

set_option maxHeartbeats 4000000 in
lemma Plain.add (hx : Plain H p ρ B x a) (hy : Plain H p ρ B y a)
    (hD : D.Nonempty) (hs : B.supp ⊆ D) :
    Plain H p ρ B (x+y) (a+H.toll D) := by
  intro ε hε
  obtain ⟨c,_,hc⟩ := hx.all (half_pos hε)
  obtain ⟨d,_,hd⟩ := hy.all (half_pos hε)
  filter_upwards [many_counts (half_pos hε),big (half_pos hε) (c+d)] with n hn hcd
  rw [strand_sum,← Fintype.sum_fiberwise indexOfWord]
  have hk (j : Fin (n+1)) :
      Budget H p ρ (B.pow n) (∑ w : wordsOf j, strand x y w.val)
        (n*(a+H.toll D+ε)) (n*(ε/2)) := by
    have hh := Budget.by_count hD hs j (hc _) (hd _)
    have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    rw [Nat.cast_sub hj] at hh
    exact hh.mono (by linarith only [hcd]) (by exact le_of_eq (by ring))
  refine (Budget.merge hk (v:=n*(ε/2)) ?_).mono le_rfl (by exact le_of_eq (by ring))
  simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hn

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y J : Type} [Finite X] [Finite Y] [Finite J] [Nonempty J]
    {B : Board S X} {C : Board S Y} {x : X → ℤ} {y : Y → ℤ}
    {H : Book S} {p : ℕ} {ρ a b : ℝ} {R R' : S → S → Prop}

set_option maxHeartbeats 4000000 in
lemma wire_live (J : Type) [Nonempty J] : wire J ℤ ≠ 0 := by
  obtain ⟨j⟩ := ‹Nonempty J›
  intro h
  have e := congrFun h (j,j)
  simp [wire] at e

omit [Finite X] [Finite Y] in
set_option maxHeartbeats 4000000 in
lemma tmul_live (hx : x ≠ 0) (hy : y ≠ 0) : tmul x y ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  exact Function.ne_iff.mpr ⟨(i,j),mul_ne_zero hi hj⟩

set_option maxHeartbeats 4000000 in
lemma Book.real_prod (H : Book S) (B : Board S X) (C : Board S Y) (hx : x ≠ 0) (hy : y ≠ 0) :
    H.real (B.prod C) (tmul x y) = H.real B x + H.real C y := by
  apply WithBot.coe_eq_coe.mp
  rw [WithBot.coe_add,← H.val_eq_real B hx, ← H.val_eq_real C hy,← H.pair,
    H.val_eq_real _ (tmul_live hx hy)]

def Book.cost (H : Book S) (s t : S) (J : Type) [Finite J] :=
  H.real (Board.wire s t J) (wire J ℤ)

inductive Ride (H : Book S) (p : ℕ) (ρ : ℝ) (R : S → S → Prop) :
    {X : Type} → [Finite X] → Board S X → (X → ℤ) → ℝ → Prop
  | plain {X : Type} [Finite X] {B : Board S X} {x : X → ℤ} {a : ℝ}
      (h : Plain H p ρ B x a) : Ride H p ρ R B x a
  | drop {X : Type} [Finite X] {B : Board S X} {x : X → ℤ} {a : ℝ}
      {s t : S} (h : R s t) (J : Type) [Finite J] [Nonempty J]
      (h' : Ride H p ρ R (B.prod (Board.wire s t J)) (tmul x (wire J ℤ))
        (a + H.cost s t J)) : Ride H p ρ R B x a

set_option maxHeartbeats 4000000 in
lemma Plain.wire (H : Book S) (p : ℕ) (ρ : ℝ) (s t : S) (J : Type) [Finite J] :
    Plain H p ρ (Board.wire s t J) (wire J ℤ) (H.cost s t J) :=
  Plain.initial (H.val_le_real ..) p ρ

set_option maxHeartbeats 4000000 in
lemma Ride.mono (h : Ride H p ρ R B x a) (ha : a ≤ b) : Ride H p ρ R B x b := by
  induction h generalizing b with
  | plain h => exact .plain (h.mono ha)
  | drop hr J _ ih => exact .drop hr J (ih (by gcongr))

set_option maxHeartbeats 4000000 in
lemma Ride.more (h : Ride H p ρ R B x a) (hr : ∀ s t, R s t → R' s t) :
    Ride H p ρ R' B x a := by
  induction h with
  | plain h => exact .plain h
  | drop he J _ ih => exact .drop (hr _ _ he) J ih

set_option maxHeartbeats 4000000 in
lemma Ride.move (h : Ride H p ρ R B x a) (r : B.Res x C y) : Ride H p ρ R C y a := by
  induction h generalizing Y with
  | plain h => exact .plain (h.move r)
  | drop hr J _ ih => exact .drop hr J (ih (r.tmul (Board.res_refl ..)))

set_option maxHeartbeats 4000000 in
lemma Ride.pull (h : Ride H p ρ R B x a) {f : Y → X}
    (hf : C.Local B f) (e : ∀ i, y i = x (f i)) :
    Ride H p ρ R C y a := by
  rw [show y = fun i => x (f i) from funext e]
  exact h.move (Board.res_pull x hf)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y : Type} [Finite X] [Finite Y] {B : Board S X} {C : Board S Y}
    {x : X → ℤ} {y : Y → ℤ} {H : Book S} {p : ℕ} {ρ a b : ℝ}
    {R : S → S → Prop}

set_option maxHeartbeats 4000000 in
lemma Ride.swap (h : Ride H p ρ R (B.prod C) (tmul x y) a) :
    Ride H p ρ R (C.prod B) (tmul y x) a :=
  h.pull (f:=Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => mul_comm _ _)

set_option maxHeartbeats 4000000 in
lemma Ride.prepend (hy : Ride H p ρ R C y b) (hx : Plain H p ρ B x a) :
    Ride H p ρ R (B.prod C) (tmul x y) (a+b) := by
  induction hy with
  | plain h => exact .plain (hx.product h)
  | drop hr J _ ih =>
    apply Ride.drop hr J
    rw [add_assoc]
    exact ih.pull (f:=fun z => (z.1.1,z.1.2,z.2))
      (fun _ _ _ e => ⟨e.1.1,e.1.2,e.2⟩) (fun _ => mul_assoc _ _ _)

set_option maxHeartbeats 4000000 in
lemma Ride.product (hx : Ride H p ρ R B x a) (hy : Ride H p ρ R C y b) :
    Ride H p ρ R (B.prod C) (tmul x y) (a+b) := by
  induction hy with
  | plain h =>
    rw [add_comm]
    exact (hx.prepend h).swap
  | drop hr J _ ih =>
    apply Ride.drop hr J
    rw [add_assoc]
    exact ih.pull (f:=fun z => (z.1.1,z.1.2,z.2))
      (fun _ _ _ e => ⟨e.1.1,e.1.2,e.2⟩) (fun _ => mul_assoc _ _ _)

set_option maxHeartbeats 4000000 in
lemma Ride.power (hx : Ride H p ρ R B x a) (n : ℕ) :
    Ride H p ρ R (B.pow n) (tpow x n) (n*a) := by
  induction n with
  | zero =>
    apply Ride.plain
    apply Plain.initial
    rw [show tpow x 0 = 1 by ext; simp,H.single]
    simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*a)]
    refine (hx.product ih).pull (f:=peel n X) (fun s z z' => (peel_rel B s z z').mp) ?_
    intro z
    rw [tpow,Fin.prod_univ_succ]
    rfl

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y Z W : Type} [Finite X] [Finite Y] [Finite Z] [Finite W]
    {B : Board S X} {C : Board S Y} {D : Board S Z} {E : Board S W}
    {x : X → ℤ} {y : Y → ℤ} {z : Z → ℤ} {w : W → ℤ}
    {H : Book S} {p n : ℕ} {ρ a b c : ℝ} {R : S → S → Prop}

omit [Finite X] in
set_option maxHeartbeats 4000000 in
lemma Board.takeAlong {f : X → Y} (hf : B.Local C f) (e : ∀ i, x i = y (f i)) :
    C.Res y B x := by
  rw [show x = fun i => y (f i) from funext e]
  exact Board.res_pull y hf

set_option maxHeartbeats 4000000 in
lemma Board.Res.add_copies
    (h : (C.prod D).Res (Ledger.tmul y z) (B.pow (n+1)) (tpow x (n+1)))
    (E : Board S W) (w : W → ℤ) :
    ((C.prod E).prod (D.prod (E.pow n))).Res
      (Ledger.tmul (Ledger.tmul y w) (Ledger.tmul z (tpow w n)))
      ((B.prod E).pow (n+1)) (tpow (Ledger.tmul x w) (n+1)) := by
  let f : ((Y × Z) × (Fin (n+1) → W)) → (Y × W) × (Z × (Fin n → W)) :=
    fun a => ((a.1.1,a.2 0),(a.1.2,fun i => a.2 i.succ))
  let g : (Fin (n+1) → X × W) → (Fin (n+1) → X) × (Fin (n+1) → W) :=
    fun a => (Prod.fst ∘ a,Prod.snd ∘ a)
  refine Board.Res.trans ?_ ((h.tmul ((E.pow (n+1)).res_refl (tpow w (n+1)))).trans ?_)
  · refine Board.takeAlong (f:=f)
      (fun _ _ _ h => ⟨⟨h.1.1,h.2 0⟩,h.1.2,fun i => h.2 i.succ⟩) ?_
    intro a
    simp only [f,tmul_apply,tpow_apply,Fin.prod_univ_succ]
    ring
  refine Board.takeAlong (f:=g)
    (fun _ _ _ h => ⟨fun i => (h i).1,fun i => (h i).2⟩) ?_
  intro a
  simp only [g,tmul_apply,tpow_apply,Function.comp_apply,Finset.prod_mul_distrib]

set_option maxHeartbeats 4000000 in
lemma Ride.with_aux (h : Ride H p ρ R C y b)
    (hz : H.val D z ≤ ↑c)
    (e : (C.prod D).Res (tmul y z) (B.pow (n+1)) (tpow x (n+1)))
    (hu : b+c ≤ ((n:ℝ)+1)*a) : Ride H p ρ R B x a := by
  induction h generalizing X Z c a with
  | plain h =>
    apply Ride.plain
    apply Plain.root (Nat.succ_pos n)
    exact (((h.product (Plain.initial hz p ρ)).move e).mono (by simpa using hu))
  | @drop _ _ _ _ _ s t hr J _ _ _ ih =>
    apply Ride.drop hr J
    refine ih (H.product hz (H.power_le (H.val_le_real (Board.wire s t J) (wire J ℤ)) n))
      (e.add_copies _ _) ?_
    unfold Book.cost
    linarith only [hu]

set_option maxHeartbeats 4000000 in
lemma Ride.root (hm : 0 < n)
    (h : Ride H p ρ R (B.pow n) (tpow x n) (n*a)) : Ride H p ρ R B x a := by
  cases n with
  | zero => exact (lt_irrefl _ hm).elim
  | succ n =>
    let D := B.pow 0
    apply h.with_aux (D:=D) (z:=1) (c:=0) (n:=n)
    · rw [H.single,WithBot.coe_zero]
    · exact Board.takeAlong (f:=fun z => (z,fun i => Fin.elim0 i))
        (fun _ _ _ e => ⟨e,fun i => Fin.elim0 i⟩) (fun _ => by simp)
    · simp

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

structure Pack (S : Type) where
  X : Type
  [finite : Finite X]
  B : Board S X
  x : X → ℤ
  live : x ≠ 0

instance instP52Packfinite : (fun {α : Sort _} (_ : α) => α) (@Pack.finite) := @Pack.finite

namespace Pack
variable {S : Type}

def unit (s : S) : Pack S :=
  ⟨Unit, Board.atom s Unit, 1, one_ne_zero⟩

def pair (U V : Pack S) : Pack S :=
  ⟨U.X × V.X,U.B.prod V.B,tmul U.x V.x, tmul_live U.live V.live⟩

def line (s t : S) (J : Type) [Finite J] [Nonempty J] : Pack S :=
  ⟨J × J,Board.wire s t J,wire J ℤ,wire_live J⟩

def bill (H : Book S) (U : Pack S) := H.real U.B U.x

@[simp] lemma bill_unit (H : Book S) (s : S) : (unit s).bill H = 0 := by
  change (H.val (Board.atom s Unit) 1).unbotD 0 = 0
  rw [H.single]
  rfl

@[simp] lemma bill_pair (H : Book S) (U V : Pack S) :
    (U.pair V).bill H = U.bill H + V.bill H :=
  H.real_prod _ _ U.live V.live

@[simp] lemma bill_line (H : Book S) (s t : S) (J : Type) [Finite J] [Nonempty J] :
    (line s t J).bill H = H.cost s t J := rfl

set_option maxHeartbeats 4000000 in
lemma plain (U : Pack S) (H : Book S) (p : ℕ) (ρ : ℝ) : Plain H p ρ U.B U.x (U.bill H) :=
  Plain.initial (H.val_le_real ..) _ _

end Pack

inductive Parallel {S : Type} [AddCommGroup S] (d : S) : Pack S → Prop
  | unit (s : S) : Parallel d (Pack.unit s)
  | line {s t : S} (ht : t-s = d) (J : Type) [Finite J] [Nonempty J] :
      Parallel d (Pack.line s t J)
  | pair {U V : Pack S} (h : Parallel d U) (g : Parallel d V) :
      Parallel d (U.pair V)

end
end Ledger
end

section
namespace Ledger.Pack
noncomputable section
open Classical
open Real (log exp)

variable {S R T : Type} {U V W Y : Pack S}

def idle (S : Type) : Pack S :=
  ⟨Unit,⟨fun _ _ _ => True,fun _ => ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩,
    fun _ => Subsingleton.elim _ _,fun x _ => ⟨x,fun _ => trivial⟩,⟨∅,fun _ _ _ _ => trivial⟩⟩,
     1,one_ne_zero⟩

def Rename (U V : Pack S) : Prop :=
  ∃ e : U.X ≃ V.X, (∀ s x y, U.B.rel s x y ↔ V.B.rel s (e x) (e y)) ∧
    ∀ x, U.x x = V.x (e x)

set_option maxHeartbeats 4000000 in
lemma Rename.refl (U : Pack S) : U.Rename U :=
  ⟨Equiv.refl _,fun _ _ _ => Iff.rfl,fun _ => rfl⟩

set_option maxHeartbeats 4000000 in
lemma Rename.symm (h : U.Rename V) : V.Rename U := by
  obtain ⟨e,f,g⟩ := h
  refine ⟨e.symm,fun s x y => ?_,fun x => ?_⟩
  · simpa using (f s (e.symm x) (e.symm y)).symm
  simpa using (g (e.symm x)).symm

set_option maxHeartbeats 4000000 in
lemma Rename.trans (h : U.Rename V) (k : V.Rename W) : U.Rename W := by
  obtain ⟨e,f,g⟩ := h
  obtain ⟨e',f',g'⟩ := k
  exact ⟨e.trans e',fun s x y => (f s x y).trans (f' s _ _),
    fun x => (g x).trans (g' _)⟩

set_option maxHeartbeats 4000000 in
lemma Rename.prod (h : U.Rename V) (k : W.Rename Y) :
    (U.pair W).Rename (V.pair Y) := by
  obtain ⟨e,f,g⟩ := h
  obtain ⟨e',f',g'⟩ := k
  refine ⟨e.prodCongr e',?_,?_⟩
  · exact fun s x y => and_congr (f s _ _) (f' s _ _)
  exact fun x => congrArg₂ (· * ·) (g _) (g' _)

set_option maxHeartbeats 4000000 in
lemma pair_swap (U V : Pack S) : (U.pair V).Rename (V.pair U) :=
  ⟨Equiv.prodComm U.X V.X,fun _ _ _ => and_comm,fun _ => mul_comm _ _⟩

set_option maxHeartbeats 4000000 in
lemma pair_assoc (U V W : Pack S) : ((U.pair V).pair W).Rename (U.pair (V.pair W)) :=
  ⟨Equiv.prodAssoc U.X V.X W.X,fun _ _ _ => and_assoc,fun _ => mul_assoc _ _ _⟩

set_option maxHeartbeats 4000000 in
lemma pair_idle (U : Pack S) : (U.pair (idle S)).Rename U :=
  ⟨Equiv.prodPUnit U.X,fun _ _ _ => ⟨And.left,fun h => ⟨h,trivial⟩⟩,fun _ => mul_one _⟩

def sameSetoid (S : Type) : Setoid (Pack S) :=
  ⟨Rename,Rename.refl,Rename.symm,Rename.trans⟩

def send (f : S → R) (U : Pack S) : Pack R := ⟨U.X,U.B.map f,U.x,U.live⟩

set_option maxHeartbeats 4000000 in
lemma Rename.send (h : U.Rename V) (f : S → R) :
    (U.send f).Rename (V.send f) := by
  obtain ⟨e,k,l⟩ := h
  refine ⟨e,fun t x y => ?_,l⟩
  exact forall_congr' fun s => forall_congr' fun _ => k s x y

set_option maxHeartbeats 4000000 in
lemma send_prod (f : S → R) (U V : Pack S) :
    (U.pair V).send f = (U.send f).pair (V.send f) := by
  have h : (U.B.prod V.B).map f = (U.B.map f).prod (V.B.map f) := by
    apply Board.ext; intros
    simp only [Board.rel_map,Board.rel_prod,forall_and]
  simp only [pair,send,h]

set_option maxHeartbeats 4000000 in
lemma send_id (U : Pack S) : U.send id = U := by
  have h : U.B.map id = U.B := by apply Board.ext; intros; simp
  simp [send,h]

set_option maxHeartbeats 4000000 in
lemma send_send (f : S → R) (g : R → T) (U : Pack S) :
    (U.send f).send g = U.send (g ∘ f) := by
  have h : (U.B.map f).map g = U.B.map (g ∘ f) := by
    apply Ledger.Board.ext; intro s x y
    simp only [Board.rel_map,Function.comp_apply]
    exact ⟨fun h a ha => h _ ha _ rfl,fun h _ hc _ ha => h _ (ha ▸ hc)⟩
  simp only [send,h]

end
end Ledger.Pack
end

section
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S T X Y : Type} {B : Board S X} {C : Board S Y}
    {x : X → ℚ} {y : Y → ℚ}

set_option maxHeartbeats 4000000 in
lemma At.forward {s : S} {f : X → ℚ} (h : B.At s f) (g : S → T) :
    (B.map g).At (g s) f := fun a b k => h a b (k s rfl)

set_option maxHeartbeats 4000000 in
lemma Pure.forward (h : B.Pure x) (g : S → T) :
    (B.map g).Pure x := by
  obtain ⟨D,c,f,hf,hx⟩ := h.factors
  rw [show x = fun z => c * ∏ t ∈ D, f t z from funext hx]
  exact ((B.map g).pure_const c).mul
    (Pure.prod (fun i _ => ((hf i).forward g).pure))

set_option maxHeartbeats 4000000 in
lemma Pure.reflect {g : S → T} (hg : Function.Injective g)
    (h : (B.map g).Pure x) : B.Pure x := by
  obtain ⟨D,c,f,hf,hx⟩ := h.factors
  rw [show x = fun z => c * ∏ t ∈ D, f t z from funext hx]
  apply (B.pure_const c).mul
  apply Pure.prod
  intro t _
  by_cases k : ∃ s, g s = t
  · obtain ⟨s,rfl⟩ := k
    apply At.pure (s:=s)
    intro a b r
    exact hf _ _ _ (fun i hi => (hg hi).symm ▸ r)
  intro s a b
  have u (a b : X) : f t a = f t b := hf t _ _ (fun i hi => (k ⟨i,hi⟩).elim)
  exact congrArg₂ (· * ·) (u _ _) (u _ _)

set_option maxHeartbeats 4000000 in
lemma send_pair (B : Board S X) (C : Board S Y) (g : S → T) :
    (B.prod C).map g = (B.map g).prod (C.map g) := by
  apply Board.ext; intros
  simp only [rel_map,rel_prod,forall_and]

set_option maxHeartbeats 4000000 in
lemma Res.forward (h : B.Res x C y) (g : S → T) :
    (B.map g).Res x (C.map g) y := by
  obtain ⟨u,hu,hx⟩ := h
  exact ⟨u,by rw [← send_pair];exact hu.forward g,hx⟩

set_option maxHeartbeats 4000000 in
lemma Res.reflect {g : S → T} (hg : Function.Injective g)
    (h : (B.map g).Res x (C.map g) y) : B.Res x C y := by
  obtain ⟨u,hu,hx⟩ := h
  rw [← send_pair] at hu
  exact ⟨u,hu.reflect hg,hx⟩

end
end Ledger.Board
end

section
namespace Ledger.Pack
noncomputable section
open Classical
open Real (log exp)

variable {S R T : Type} {U V W Y : Pack S}

def rat (U : Pack S) : U.X → ℚ := Int.cast ∘ U.x

def Takes (U V : Pack S) := V.B.Res V.rat U.B U.rat

set_option maxHeartbeats 4000000 in
lemma Takes.refl (U : Pack S) : U.Takes U := Board.res_refl .. 

set_option maxHeartbeats 4000000 in
lemma Takes.trans (h : U.Takes V) (k : V.Takes W) : U.Takes W :=
  Board.Res.trans k h

set_option maxHeartbeats 4000000 in
lemma Rename.take (h : U.Rename V) : U.Takes V := by
  obtain ⟨e,f,g⟩ := h
  have z : U.rat = fun x => V.rat (e x) := funext fun x => congrArg _ (g x)
  unfold Takes
  rw [z]
  exact Board.res_pull _ (fun s x y => (f s x y).mp)

set_option maxHeartbeats 4000000 in
lemma rat_pair (U V : Pack S) :
    (U.pair V).rat = tmul U.rat V.rat := by
  funext x
  exact Int.cast_mul (U.x x.1) (V.x x.2)

set_option maxHeartbeats 4000000 in
lemma Takes.prod (h : U.Takes V) (k : W.Takes Y) :
    (U.pair W).Takes (V.pair Y) := by
  unfold Takes
  rw [rat_pair,rat_pair]
  exact Board.Res.tmul h k

set_option maxHeartbeats 4000000 in
lemma Takes.forward (h : U.Takes V) (f : S → T) :
    (U.send f).Takes (V.send f) := Board.Res.forward h f

set_option maxHeartbeats 4000000 in
lemma Takes.reflect {f : S → T} (hf : Function.Injective f)
    (h : (U.send f).Takes (V.send f)) : U.Takes V :=
  Board.Res.reflect hf h

set_option maxHeartbeats 4000000 in
lemma Takes.atom (U : Pack S) : (idle S).Takes U := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp U.live
  have h : U.rat i ≠ 0 := Int.cast_ne_zero.mpr hi
  have p : (idle S).rat = fun _ => U.rat i * (U.rat i)⁻¹ := by
    funext j
    rw [mul_inv_cancel₀ h]
    exact Int.cast_one
  unfold Takes
  rw [p]
  exact Board.res_pull_mul (f:=fun _ => i) _ (fun s _ _ _ => U.B.refl s i)
    ((idle S).B.pure_const _)

set_option maxHeartbeats 4000000 in
lemma big_left (U V : Pack S) : U.Takes (U.pair V) :=
  U.pair_idle.symm.take.trans ((Takes.refl U).prod (Takes.atom V))

set_option maxHeartbeats 4000000 in
lemma big_right (U V : Pack S) : V.Takes (U.pair V) :=
  (big_left V U).trans (U.pair_swap V).symm.take

end
end Ledger.Pack
end

section
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

set_option maxHeartbeats 4000000 in
lemma visible_map (U : Pack R) (V : Pack S) [Fintype U.X] (h : (V.send i).Takes U) :
    ∃ (D : Finset R) (v : R → U.X × V.X → ℤ) (c : ℝ),
    Covers U.B D ∧ (∀ s, (U.B.prod (V.B.map i)).At s (v s)) ∧
    ∀ y, (V.x y:ℝ) = c * act U.x (fun z => (intMap v D z:ℝ)) y := by
  have t : U.B.Res U.rat (V.B.map i) V.rat := h
  obtain ⟨f,hf,he⟩ := (Board.res_iff ..).mp t
  obtain ⟨A,hA⟩ := U.B.bounded
  obtain ⟨B,hB⟩ := (V.B.map i).bounded
  let D := A ∪ B
  have p : Covers U.B D := fun _ g => hA _ (mt (Finset.mem_union_left B) g)
  have q : Covers (U.B.prod (V.B.map i)) D := fun s g _ _ =>
    ⟨p s g _ _,hB s (mt (Finset.mem_union_right A) g) _ _⟩
  obtain ⟨c,v,l,e⟩ := integer_factors hf D q
  refine ⟨D,v,(c:ℝ),p,l,fun y => ?_⟩
  have a := congrArg (Rat.cast : ℚ → ℝ) (he y)
  simp only [Pack.rat,Function.comp_apply,e,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast] at a
  rw [a,act,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Ledger.Lift

end
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y : Type} [Finite X] [Finite Y] {B : Board S X} {D : Finset S}
    {x y : X → ℤ} {H : Book S} {p : ℕ} {ρ a : ℝ} {R : S → S → Prop}

def Inside (D : Finset S) (R : S → S → Prop) :=
  ∀ s t, R s t → s ∈ D ∧ t ∈ D

omit [Finite X] in
set_option maxHeartbeats 4000000 in
lemma Inside.extra (hr : Inside D R) (hs : B.supp ⊆ D) {s t : S} (h : R s t) (J : Type) :
    (B.prod (Board.wire s t J)).supp ⊆ D := by
  apply Set.Subset.trans (B.supp_prod _)
  refine Set.union_subset hs (Set.Subset.trans (Board.supp_prod _ _) ?_)
  apply Set.union_subset
  · exact (Board.supp_atom s J).trans (Set.singleton_subset_iff.mpr (hr _ _ h).1)
  · exact (Board.supp_atom t J).trans (Set.singleton_subset_iff.mpr (hr _ _ h).2)

omit [Finite X] [Finite Y] in
set_option maxHeartbeats 4000000 in
lemma tmul_add_left (x y : X → ℤ) (z : Y → ℤ) :
    tmul (x+y) z = tmul x z + tmul y z := by
  ext
  simp [add_mul]

set_option maxHeartbeats 4000000 in
lemma Ride.add_plain (hx : Ride H p ρ R B x a) (hy : Plain H p ρ B y a)
    (hD : D.Nonempty) (hs : B.supp ⊆ D) (hr : Inside D R) :
    Ride H p ρ R B (x+y) (a+H.toll D) := by
  induction hx with
  | plain h => exact .plain (h.add hy hD hs)
  | @drop _ _ _ _ _ s t h J _ _ _ ih =>
    apply Ride.drop h J
    rw [tmul_add_left,add_right_comm]
    exact ih (hy.product (Plain.wire H p ρ s t J)) (hr.extra hs h J)

set_option maxHeartbeats 4000000 in
lemma Ride.add (hx : Ride H p ρ R B x a) (hy : Ride H p ρ R B y a)
    (hD : D.Nonempty) (hs : B.supp ⊆ D) (hr : Inside D R) :
    Ride H p ρ R B (x+y) (a+H.toll D) := by
  induction hx with
  | plain h =>
    rw [add_comm _ y]
    exact hy.add_plain h hD hs hr
  | @drop _ _ _ _ _ s t h J _ _ _ ih =>
    apply Ride.drop h J
    rw [tmul_add_left,add_right_comm]
    exact ih (hy.product (.plain (Plain.wire H p ρ s t J))) (hr.extra hs h J)

end
end Ledger
end
