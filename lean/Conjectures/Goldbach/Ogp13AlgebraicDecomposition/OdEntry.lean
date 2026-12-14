import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.OdPower

noncomputable section
namespace Od13
open Finset Primrec AP.Q

def entry (P : List ℤ) (e : ℕ) (v : List ℤ) (j i : ℕ) : ℤ :=
  ∑ t ∈ range v.length, (v.getD t 0 * (h P)^(e-(j+t))) * (powers P (j+t)).getD i 0

theorem pr_entry {X : Type} [Primcodable X]
    {P : X → List ℤ} {e : X → ℕ} {v : X → List ℤ} {j i : X → ℕ}
    (hP : Primrec P) (he : Primrec e) (hv : Primrec v) (hj : Primrec j) (hi : Primrec i) :
    Primrec fun x => entry (P x) (e x) (v x) (j x) (i x) := by
  have hs : Primrec (fun s : X × ℕ => j s.1 + s.2) := nat_add.comp (hj.comp fst) snd
  refine pr_sum (m := fun x => (v x).length)
    (f := fun x t => (v x |>.getD t 0) * (h (P x))^(e x-(j x+t)) *
      (powers (P x) (j x+t)).getD (i x) 0) (list_length.comp hv) ?_
  exact (pr_zmul.comp
    (pr_zmul.comp ((list_getD 0).comp (hv.comp fst) snd)
      (pr_zpow.comp (pr_h.comp (hP.comp fst)) (nat_sub.comp (he.comp fst) hs)))
    ((list_getD 0).comp (pr_powers.comp (hP.comp fst) hs) (hi.comp fst))).to₂

theorem repr_sum (α : ℂ) (K m : ℕ) (f : ℕ → ℕ → ℤ) :
    reprZ α K (fun i => ∑ t ∈ range m, f t i) =
      ∑ t ∈ range m, reprZ α K (f t) := by
  unfold reprZ
  simp only [Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem repr_scale (α : ℂ) (K : ℕ) (x : ℤ) (f : ℕ → ℤ) :
    reprZ α K (fun i => x * f i) = (x : ℂ) * reprZ α K f := by
  unfold reprZ
  simp only [Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem entry_eval {P : List ℤ} {α : ℂ} (hk : 0 < k P) (hz : val α P = 0)
    (e : ℕ) (v : List ℤ) (j : ℕ) (he : j+v.length ≤ e) :
    reprZ α (k P) (entry P e v j) = (h P : ℂ)^e * val α v * α^j := by
  unfold entry val
  rw [repr_sum α (k P) v.length
    (fun t i => (v.getD t 0 * (h P)^(e-(j+t))) * (powers P (j+t)).getD i 0)]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  have hle : j+i ≤ e := by have := mem_range.mp hi; omega
  rw [repr_scale α (k P) _ (fun l => (powers P (j+i)).getD l 0), powers_eval hk hz,
    Int.cast_mul, Int.cast_pow, pow_add α]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  ring

abbrev Data := List (List ℤ)
abbrev Inp := List ℤ × ℕ × Data × Data

def total (c : Data) := (c.map List.length).sum
def width (x : Inp) := k x.1 + total x.2.2.1 + total x.2.2.2
def dim (x : Inp) := k x.1 * x.2.2.1.length + 1
def coeff (x : Inp) (l t i : ℕ) := entry x.1 (width x) (x.2.2.1.getD l []) t i
def scale (x : Inp) : ℤ := (x.2.1 : ℤ) * h x.1 ^ width x
def init (x : Inp) (i : ℕ) :=
  entry x.1 (width x) (x.2.2.2.getD (i / k x.1) []) 0 (i % k x.1)

theorem total_le (c : Data) (i : ℕ) : (c.getD i []).length ≤ total c := by
  induction c generalizing i with
  | nil => simp [List.getD]
  | cons v c ih =>
    cases i with
    | zero => simp [total,List.getD]
    | succ i =>
      have := ih i
      simp [total,List.getD] at this ⊢
      omega

theorem pr_total : Primrec total :=
  list_sum (list_map Primrec.id (g := fun (_ : Data) t => t.length)
    (list_length.comp snd).to₂)

theorem pr_width : Primrec width :=
  nat_add.comp (nat_add.comp (pr_k.comp fst) (pr_total.comp (fst.comp (snd.comp snd))))
    (pr_total.comp (snd.comp (snd.comp snd)))

theorem pr_dim : Primrec dim :=
  succ.comp (nat_mul.comp (pr_k.comp fst) (list_length.comp (fst.comp (snd.comp snd))))

theorem pr_init : Primrec₂ init :=
  (pr_entry (fst.comp fst) (pr_width.comp fst)
    ((list_getD []).comp (snd.comp (snd.comp (snd.comp fst)))
      (nat_div.comp snd (pr_k.comp (fst.comp fst)))) (const 0)
    (nat_mod.comp snd (pr_k.comp (fst.comp fst)))).to₂

theorem pr_scale : Primrec scale :=
  pr_zmul.comp (pr_zcast.comp (fst.comp snd)) (pr_zpow.comp (pr_h.comp fst) pr_width)

end Od13
end
