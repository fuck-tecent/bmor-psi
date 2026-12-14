import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.OdEntry
import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.OdBlocks
import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.OdScaling

noncomputable section
namespace Od13
open Finset Primrec AP.Q

def system (x : Inp) :=
  row (k x.1) x.2.2.1.length (scale x) (coeff x)

theorem pr_system :
    Primrec (fun t : Inp × ℕ × ℕ => system t.1 t.2.1 t.2.2) := by
  apply pr_row (K := fun t : Inp × ℕ × ℕ => k t.1.1)
    (C := fun t => t.1.2.2.1.length) (s := fun t => scale t.1)
    (a := fun t => coeff t.1) (I := fun t => t.2.1) (J := fun t => t.2.2)
    (pr_k.comp (fst.comp fst)) (list_length.comp (fst.comp (snd.comp (snd.comp fst))))
    (pr_scale.comp fst) _ (fst.comp snd) (snd.comp snd)
  intro f g i hf hg hi
  exact pr_entry (fst.comp fst) (pr_width.comp fst)
    ((list_getD []).comp (fst.comp (snd.comp (snd.comp fst))) hf) hg hi

def block (α : ℂ) (K : ℕ) (w : ℕ → ℤ) (r : ℕ) :=
  reprZ α K (fun i => w (K*r+i))

theorem repr_ext {α : ℂ} {K : ℕ} {f g : ℕ → ℤ}
    (he : ∀ i, i < K → f i = g i) : reprZ α K f = reprZ α K g := by
  exact sum_congr rfl fun i hi => by rw [he i (mem_range.mp hi)]

theorem sum_eval {P : List ℤ} {α : ℂ} (hk : 0 < k P) (hz : val α P = 0)
    (e : ℕ) (v : List ℤ) (l : ℕ) (w : ℕ → ℤ) (he : k P+v.length ≤ e) :
    reprZ α (k P) (fun i => ∑ t ∈ range (k P), entry P e v t i * w (k P*l+t)) =
      (h P : ℂ)^e * val α v * block α (k P) w l := by
  rw [repr_sum α (k P) (k P) (fun t i => entry P e v t i * w (k P*l+t))]
  unfold block
  conv_rhs => unfold reprZ
  rw [Finset.mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_range.mp ht
  simp only [mul_comm _ (w (k P*l+t))]
  rw [repr_scale, entry_eval hk hz e v t (by omega)]
  ring

theorem in_block {K C r i : ℕ} (hr : r < C) (hi : i < K) : K*r+i < K*C+1 := by
  have := Nat.mul_le_mul_left K (show r+1 ≤ C from hr)
  rw [Nat.mul_succ] at this
  omega

set_option maxHeartbeats 600000 in
theorem bridge {P : List ℤ} {d : ℕ} {c v : Data} {α : ℂ} {u : ℕ → ℂ}
    (hp : Irreducible (poly P)) (hz : val α P = 0) (hd : 0 < d) (hc : 0 < c.length)
    (hv : ∀ i < c.length, (d : ℂ)*u i = val α (v.getD i []))
    (hu : ∀ n, (d : ℂ)*u (n+c.length) = ∑ i ∈ range c.length, val α (c.getD i []) * u (n+i))
    (z : ℕ → ℕ → ℤ)
    (hb : ∀ i, i < dim (P,d,c,v) → z 0 i = init (P,d,c,v) i)
    (hs : ∀ n i, i < dim (P,d,c,v) → z (n+1) i =
      ∑ j ∈ range (dim (P,d,c,v)), system (P,d,c,v) i j * z n j) (n : ℕ) :
    u n = 0 ↔ (∑ i ∈ range (k P), z n i * z n i) = 0 := by
  have hk := k_pos hp
  let x : Inp := (P,d,c,v)
  let e := width x
  let Q := (h P : ℂ)^e
  let w := fun n => block α (k P) (z n)
  have hw : ∀ r, r < c.length → w 0 r = Q * ((d : ℂ) * u r) := by
    intro r hr
    rw [hv r hr, ← mul_one (Q * _), ← pow_zero α]
    have hl : 0 + (v.getD r []).length ≤ e := by
      change _ ≤ k P + total c + total v
      have := total_le v r
      omega
    refine Eq.trans ?_ (entry_eval hk hz e (v.getD r []) 0 hl)
    apply repr_ext
    intro i hi

    rw [hb _ (in_block hr hi)]
    simp only [init, Nat.mul_add_div hk, Nat.div_eq_of_lt hi, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    rfl
  have ht : ∀ n r, r < c.length → w (n+1) r = if r+1 < c.length then
      ((d : ℂ)*Q) * w n (r+1) else ∑ l ∈ range c.length, Q * val α (c.getD l []) * w n l := by
    intro m r hr
    let F := fun i => if r+1 < c.length then scale x * z m (k P*(r+1)+i)
      else ∑ l ∈ range c.length, ∑ t ∈ range (k P), coeff x l t i * z m (k P*l+t)
    have he : w (m+1) r = reprZ α (k P) F := by
      apply repr_ext
      intro i hi

      rw [hs _ _ (in_block hr hi)]
      exact row_sum (k P) c.length hk hc (scale x) (coeff x) (z m) r i hr hi
    rw [he]
    by_cases hlt : r+1 < c.length
    · simp only [F,hlt,ite_true]
      rw [repr_scale]
      have hq : (scale x : ℂ) = (d : ℂ)*Q := by
        simp only [scale, x, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Q, e]
      rw [hq]
      rfl
    · simp only [F, hlt, ite_false]
      rw [repr_sum α (k P) c.length
        (fun l i => ∑ t ∈ range (k P), coeff x l t i * z m (k P*l+t))]
      refine sum_congr rfl fun l _ => ?_
      apply sum_eval hk hz e (c.getD l []) l (z m)
      change _ ≤ k P + total c + total v
      have := total_le c l
      omega
  have he := scaled c.length hc d Q (fun i => val α (c.getD i [])) u w hu hw ht n 0 hc
  have hq : Q ≠ 0 := pow_ne_zero _ (by exact_mod_cast h_ne hp)
  have hn : ((d : ℂ)*Q)^(n+1) ≠ 0 := pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hd.ne') hq)
  have he' : (∑ i ∈ range (k P), (z n i : ℂ)*α^i) = ((d : ℂ)*Q)^(n+1) * u n := by
    simpa only [w, block, reprZ, Nat.mul_zero, Nat.zero_add, Nat.add_zero] using he
  rw [← mul_eq_zero_iff_left hn, ← he', basis_iff hp hz]
  constructor
  · intro h0
    exact sum_eq_zero fun i hi => by rw [h0 _ (mem_range.mp hi), zero_mul]
  · intro h0 i hi
    have heq := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (z n j))).mp h0 i
      (mem_range.mpr hi)
    exact (mul_eq_zero.mp heq).elim id id

end Od13
end
