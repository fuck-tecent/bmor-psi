import Conjectures.Goldbach.PcSphericalMeanSquare.Product3
import Conjectures.Goldbach.PcSphericalMeanSquare.Product2

namespace SphMS
open Finset
noncomputable section
namespace SpherePC

variable {h : ℕ}

theorem recenter {K t : ℕ} {J : Finset (Fin h)} {o : Fin h → ℕ}
    (ho : ∀ i, o i ≤ K) (ht : t ≤ J.card) (hhalf : K ≠ 1 → t ≤ J.card/2) :
    let s := if K = 1 then min t (J.card-t) else t
    2*s ≤ J.card ∧ ∃ v : Fin h → ℕ, (∀ i, v i ≤ K) ∧ shell K J o t = shell K J v s := by
  intro s
  by_cases hx : K = 1
  · subst K
    rw [show s = min t (J.card-t) from ite_eq_left rfl]
    refine ⟨by omega,?_⟩
    by_cases hh : t ≤ J.card-t
    · exact ⟨o,ho,by rw [min_eq_left hh]⟩
    let v := fun i => if i ∈ J then 1-o i else o i
    refine ⟨v,fun i => by unfold v; have := ho i; split <;> omega,?_⟩
    rw [min_eq_right (by omega)]
    apply filter_congr
    intro r hr
    have hf : flips J v r = J.filter (fun i => ¬r i ≠ o i) := by
      apply filter_congr
      intro i hi
      have hr' := mem_range.mp (mem.mp hr i)
      have ho' := ho i
      rw [show v i = 1-o i from ite_eq_left hi]
      omega
    have hc := card_filter_add_card_filter_not (s := J) (fun i => r i ≠ o i)
    rw [← hf] at hc
    have he : (∀ i ∉ J, r i = o i) ↔ (∀ i ∉ J, r i = v i) := by
      exact forall_congr' fun i => forall_congr' fun hi => by simp [v,hi]
    rw [he]
    change (flips J o r).card + (flips J v r).card = _ at hc
    exact and_congr_right fun _ => by omega
  · rw [show s = t from ite_eq_right hx]
    exact ⟨by have := hhalf hx; omega,o,ho,rfl⟩

theorem dense {J : Finset (Fin h)}
    (hs : (1 - (1/100000:ℝ)) * h ≤ J.card) :
    h ≤ J.card + h/100000 := by
  have hu : 99999 * h ≤ 100000 * J.card := by
    exact_mod_cast (show 99999 * (h:ℝ) ≤ 100000 * J.card by linarith)
  omega

theorem probability {s n : ℕ} (hp : 1 ≤ s) (hn : 2*s ≤ n) :
    let p := (s:ℝ)/n
    0 < p ∧ p ≤ 1/2 ∧ (n:ℝ)*p = s := by
  intro p
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 2*(s:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨div_pos (Nat.cast_pos.mpr hp) hn',(div_le_iff₀ hn').mpr (by linarith),
    mul_div_cancel₀ _ hn'.ne'⟩

end SpherePC
end
end SphMS

namespace SphMS
open Finset PCDist
noncomputable section
namespace SpherePC

variable {h : ℕ}

def other (σ : Fin h → ℤ) (e : ℤ) (i : Fin h) := if e = -1 then σ i else -σ i

theorem full_value (b h : ℕ) :
    (∑ i : Fin h, ((b:ℤ)-1) * (b:ℤ)^i.val) = (↑(b^h:ℕ):ℤ)-1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_mul,Nat.cast_pow,pow_succ]
    ring

namespace Cfg
variable (a : Cfg h)

def piece (σ : Fin h → ℤ) (r : Fin h → ℕ) (i : Fin h) : ℤ :=
  σ i * ((a.d * (a.l i + r i) : ℕ):ℤ)

def interval (σ r) (i : Fin h) :=
  let A := (a.b:ℤ)-1+a.piece σ r i
  Icc (Int.toNat (max 0 (A - (a.b:ℤ) + 1))) (Int.toNat (min ((a.b:ℤ)-1) A))

def box (σ r) := grid (a.interval σ r)

def T (σ r) := ∑ i : Fin h, a.piece σ r i * (a.b:ℤ)^i.val

def N (σ) (e : ℤ) (r) := if e = -1 then (↑(a.b^h:ℕ):ℤ) - 1 + a.T σ r else -a.T σ r

def Y (σ : Fin h → ℤ) (e : ℤ) (r : Fin h → ℕ) (x : Fin h → ℕ) : ℤ := a.N σ e r + e * value a.b x

def B (σ e r) (U V : ℕ → ℝ) :=
  mean (a.box σ r) fun x =>
    U (value a.b x) * (if 0 ≤ a.Y σ e r x then V (a.Y σ e r x).natAbs else 0)

variable {a} {σ : Fin h → ℤ} {r : Fin h → ℕ} {e : ℤ}

theorem interval_eq (hs : ∀ i, σ i = 1 ∨ σ i = -1) (hr : r ∈ grid a.mdl.plans) :
    a.box σ r = grid (a.window σ r r) := by
  unfold box
  apply congrArg grid
  funext i
  have hl := a.len_pos hr i
  unfold len at hl
  dsimp only [interval,piece,window,win,len]
  generalize a.d * (a.l i + r i) = n at *
  rcases hs i with hi|hi <;> rw [hi] <;> norm_num only [one_mul,neg_one_mul,
    ite_eq_left rfl,ite_eq_right (by norm_num : (-1:ℤ) ≠ 1)] <;> congr 1 <;> omega

theorem one_digit (hs : ∀ i, σ i = 1 ∨ σ i = -1)
    {w : Fin h → ℕ} (hw : w ∈ grid (a.mdl.digits r)) (i : Fin h) :
    ((a.readD σ w i:ℤ) = (a.b:ℤ)-1 + a.piece σ r i - a.move σ r w i) ∧
    ((a.readD (fun j => -σ j) w i:ℤ) = -a.piece σ r i + a.move σ r w i) := by
  have ht : w i < a.len r i := mem_range.mp (mem.mp hw i)
  unfold len at ht
  unfold readD move orient len piece
  generalize a.d * (a.l i + r i) = n at *
  rcases hs i with hi|hi <;> simp only [hi,neg_neg,one_mul,neg_one_mul,ite_true,
    ite_eq_right (by norm_num : (-1:ℤ) ≠ 1)] <;> constructor <;> omega

theorem y_eq (hs : ∀ i, σ i = 1 ∨ σ i = -1) (he : e = -1 ∨ e = 1)
    {w : Fin h → ℕ} (hw : w ∈ grid (a.mdl.digits r)) :
    a.Y σ e r (a.move σ r w) = (a.num (other σ e) w:ℤ) := by
  unfold Y N num value T
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  rcases he with he|he
  · subst e
    rw [ite_eq_left rfl,← Nat.cast_pow,← full_value,neg_one_mul,← sub_eq_add_neg,
      ← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show other σ (-1) = σ by ext; simp [other],(one_digit hs hw i).1]
    ring
  · subst e
    rw [ite_eq_right (by norm_num : (1:ℤ) ≠ -1),one_mul,← sum_neg_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show other σ 1 = fun i => -σ i by ext; norm_num [other],(one_digit hs hw i).2]
    ring

theorem B_eq (hs : ∀ i, σ i = 1 ∨ σ i = -1) (he : e = -1 ∨ e = 1)
    (hr : r ∈ grid a.mdl.plans) (U V) :
    a.B σ e r U V = mean (grid (a.mdl.digits r)) (fun w =>
      U (a.dest σ r w) * V (a.num (other σ e) w)) := by
  rw [B,mean,mean,interval_eq hs hr,a.window_card σ hr (le_refl r)]
  congr 1
  obtain ⟨h1,h2⟩ := a.window_bij σ hr (le_refl r)
  symm
  refine sum_bij' (fun w _ => a.move σ r w) (fun x _ => a.undo σ r x)
    (fun _ h => (h1 _ h).1) (fun _ h => (h2 _ h).1)
    (fun _ h => (h1 _ h).2) (fun _ h => (h2 _ h).2) ?_
  intro w hw
  rw [y_eq hs he hw,ite_eq_left (Int.natCast_nonneg _),Int.natAbs_natCast]
  rfl

theorem B_sq (hs : ∀ i, σ i = 1 ∨ σ i = -1) (he : e = -1 ∨ e = 1)
    (hr : r ∈ grid a.mdl.plans) (U V) :
    a.B σ e r U V ^ 2 = mean (grid (a.mdl.pairs r)) (fun z =>
      a.both (other σ e) V z * a.both σ U (a.mdl.flip r z)) := by
  rw [B_eq hs he hr,mean,mean,mul_pow,a.mdl.pairs_card,Nat.cast_pow,inv_pow]
  congr 1
  rw [← sq_sum_grid]
  exact sum_congr rfl fun z _ => by
    exact (show ∀ x y z w : ℝ, x*y*(z*w) = y*w*(x*z) by intros; ring) _ _ _ _

end Cfg
end SpherePC
end
end SphMS
