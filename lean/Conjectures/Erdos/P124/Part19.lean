import Conjectures.Erdos.P124.Part18
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPFNetwork
open Finset
open scoped Classical

variable {A : ℕ → Type*} [∀ i, Fintype (A i)] {n : ℕ}

structure epfNet (A : ℕ → Type*) [∀ i, Fintype (A i)] (n : ℕ) where
  z : ∀ i, A i → ℂ
  link : ∀ i, A i → A (i+1) → ℝ
  nn : ∀ i x y, 0 ≤ link i x y
  col : ∀ i < n, ∀ y, ∑ x, link i x y ≤ 1
  add : ∀ i < n, ∀ x, z i x = ∑ y, (link i x y : ℂ) * z (i+1) y

variable (R : epfNet A n)

noncomputable def epfNet.flow (p : epLaw (A 0)) : ∀ i, epLaw (A i)
  | 0 => p
  | i+1 => ⟨fun y => ∑ x, (flow p i).w x /
      (∑ w, R.link i x w * ‖R.z (i+1) w‖) * (R.link i x y * ‖R.z (i+1) y‖),
    fun y => sum_nonneg fun x _ =>
      mul_nonneg (div_nonneg ((flow p i).nn x)
        (sum_nonneg fun w _ => mul_nonneg (R.nn _ _ _) (norm_nonneg _)))
        (mul_nonneg (R.nn _ _ _) (norm_nonneg _))⟩

lemma epfNet.bound {p : epLaw (A 0)} {b : ℝ} (hb : 0 < b)
    (h : ∀ x, b * p.w x ≤ ‖R.z 0 x‖) :
    ∀ i ≤ n, ∀ x, b * (R.flow p i).w x ≤ ‖R.z i x‖ := by
  intro i hi
  induction i with
  | zero => simpa [flow] using h
  | succ i ih =>
    intro y
    rw [flow]
    simp only [mul_sum]
    refine le_trans (b := ∑ x, R.link i x y * ‖R.z (i+1) y‖) ?_ ?_
    · apply sum_le_sum
      intro x _
      let D := ∑ w, R.link i x w * ‖R.z (i+1) w‖
      have hh : b * (R.flow p i).w x ≤ D := by
        refine (ih (by omega) x).trans ?_
        rw [R.add i hi]
        refine (norm_sum_le _ _).trans ?_
        simp [D, Real.norm_of_nonneg (R.nn i x _)]
      have hd : 0 ≤ D := (mul_nonneg hb.le ((R.flow p i).nn x)).trans hh
      rw [← mul_assoc, ← mul_div_assoc]
      apply mul_le_of_le_one_left (mul_nonneg (R.nn _ _ _) (norm_nonneg _))
      rcases hd.eq_or_lt with he|he
      · change _ / D ≤ _
        simp [← he]
      · exact (div_le_one he).2 hh
    · rw [← sum_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (R.col i hi y)

lemma epfNet.step_eq {p : epLaw (A 0)} {b : ℝ} (hb : 0 < b)
    (h : ∀ x, b * p.w x ≤ ‖R.z 0 x‖) {i : ℕ} (hi : i < n)
    (x : A i) :
    ∑ y, (R.flow p i).w x / (∑ w, R.link i x w * ‖R.z (i+1) w‖) *
         (R.link i x y * ‖R.z (i+1) y‖) = (R.flow p i).w x := by
  rcases ((R.flow p i).nn x).eq_or_lt with he|he
  · simp [← he]
  have hh : 0 < ∑ w, R.link i x w * ‖R.z (i+1) w‖ := by
    refine (mul_pos hb he).trans_le ((R.bound hb h _ hi.le x).trans ?_)
    rw [R.add i hi]
    refine (norm_sum_le _ _).trans ?_
    simp [Real.norm_of_nonneg (R.nn i x _)]
  rw [← mul_sum, div_mul_cancel₀ _ hh.ne']

lemma epfNet.mass {p : epLaw (A 0)} {b : ℝ} (hb : 0 < b)
    (h : ∀ x, b * p.w x ≤ ‖R.z 0 x‖) :
    ∀ i ≤ n, (R.flow p i).mass = p.mass := by
  intro i hi
  induction i with
  | zero => simp [flow]
  | succ i ih =>
    refine Eq.trans ?_ (ih (by omega))
    rw [flow, epLaw.mass, epLaw.mass]
    simp only
    rw [sum_comm]
    exact sum_congr rfl fun x _ => R.step_eq hb h hi x

lemma epfNet.consume {p : epLaw (A 0)} {b : ℝ} (hb : 0 < b)
    (h : ∀ x, b * p.w x ≤ ‖R.z 0 x‖)
    {i : ℕ} (hi : i < n) {f : A i → ℝ} {g : A (i+1) → ℝ}
    (hg : ∀ x y, 0 < R.link i x y → g y ≤ f x) :
    (R.flow p (i+1)).E g ≤ (R.flow p i).E f := by
  rw [flow, epLaw.E, epLaw.E]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  refine le_trans (b := (∑ y, (R.flow p i).w x /
      (∑ w, R.link i x w * ‖R.z (i+1) w‖) * (R.link i x y * ‖R.z (i+1) y‖)) * f x)
      ?_ ?_
  · rw [sum_mul]
    apply sum_le_sum
    intro y _
    rcases (R.nn i x y).eq_or_lt with e|e
    · simp [← e]
    apply mul_le_mul_of_nonneg_left (hg x y e)
    exact mul_nonneg (div_nonneg ((R.flow p i).nn x)
        (sum_nonneg fun w _ => mul_nonneg (R.nn _ _ _) (norm_nonneg _)))
        (mul_nonneg e.le (norm_nonneg _))
  · rw [R.step_eq hb h hi x]

lemma epfNet.control {p : epLaw (A 0)} {b : ℝ} (hb : 0 < b)
    (h : ∀ x, b * p.w x ≤ ‖R.z 0 x‖) {u v : ℕ}
    (huv : u ≤ v) (hv : v ≤ n) (f : ∀ i, A i → ℝ)
    (hf : ∀ x, 0 ≤ f u x)
    (hg : ∀ i, u ≤ i → i < v → ∀ x y, 0 < R.link i x y → f (i+1) y ≤ f i x) :
    b * (R.flow p v).E (f v) ≤ ∑ x, ‖R.z u x‖ * f u x := by
  induction v, huv using Nat.le_induction with
  | base =>
    rw [epLaw.E, mul_sum]
    apply sum_le_sum
    intro x _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (R.bound hb h _ hv x) (hf x)
  | succ v huv ih =>
    exact (mul_le_mul_of_nonneg_left (R.consume hb h hv (hg v huv (by omega))) hb.le).trans
      (ih (by omega) fun i hi hi' => hg i hi (by omega))

end EPFNetwork

section EPFPacket
open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {A : ℕ → Type*} [∀ i, Fintype (A i)] {n : ℕ}

structure epfCascade (A : ℕ → Type*) [∀ i, Fintype (A i)] (G : Type*)
    [AddCommGroup G] [Fintype G] (n : ℕ) where
  cut : ∀ i j, i ≤ j → A j → A i
  same : ∀ i x, cut i i le_rfl x = x
  recut : ∀ i j (h : i ≤ j) y,
    cut i j h (cut j (j+1) j.le_succ y) = cut i (j+1) (h.trans j.le_succ) y
  amp : ∀ i, A i → G → ℂ
  split : ∀ i < n, ∀ x t,
    amp i x t = ∑ y, if cut i (i+1) i.le_succ y = x then amp (i+1) y t else 0
  nested : ∀ i < n, ∀ y t, amp (i+1) y t ≠ 0 → amp i (cut i (i+1) i.le_succ y) t ≠ 0
  ker : ℕ → epLaw G
  step : ℕ → epLaw G
  unit : ∀ i ≤ n, (ker i).mass = 1
  norm : ∀ i < n, (step i).mass = 1
  refine : ∀ i < n, ker i = (step i).mix (ker (i+1))

variable (T : epfCascade A G n)

noncomputable def epfCascade.z (i : ℕ) (u : A i × G) : ℂ :=
  ∑ t, T.amp i u.1 t * (T.ker i).w (t-u.2)

noncomputable def epfCascade.link (i : ℕ) (u : A i × G) (v : A (i+1) × G) : ℝ :=
  if T.cut i (i+1) i.le_succ v.1 = u.1 then (T.step i).w (v.2-u.2) else 0

lemma epfCascade.ker_add {i : ℕ} (hi : i < n) (t c : G) :
    (T.ker i).w (t-c) =
      ∑ z, (T.step i).w (z-c) * (T.ker (i+1)).w (t-z) := by
  rw [T.refine i hi, epLaw.mix]
  apply Fintype.sum_equiv (Equiv.addRight c)
  intro x
  simp only [Equiv.coe_addRight,add_sub_cancel_right]
  congr 2
  abel

lemma epfCascade.link_col {i : ℕ} (hi : i < n) (v : A (i+1) × G) :
    ∑ u, T.link i u v = 1 := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [link, sum_ite_eq, mem_univ, ite_true]
  rw [← T.norm i hi,epLaw.mass]
  apply Fintype.sum_equiv (Equiv.subLeft v.2)
  intro y
  rfl

lemma epfCascade.link_add {i : ℕ} (hi : i < n) (u : A i × G) :
    T.z i u = ∑ v, (T.link i u v : ℂ) * T.z (i+1) v := by
  rw [z]
  simp only [z, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [T.ker_add hi t u.2, T.split i hi u.1 t, Complex.ofReal_sum,
    Fintype.sum_prod_type]
  simp only [sum_mul,mul_sum,link,Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro c _
  split <;> ring

noncomputable def epfCascade.net : epfNet (fun i => A i × G) n where
  z := T.z
  link := T.link
  nn := fun i u v => by
    rw [link]
    split
    · exact (T.step i).nn _
    · exact le_rfl
  col := fun i hi v => (T.link_col hi v).le
  add := fun i hi u => T.link_add hi u

lemma epfCascade.total {i : ℕ} (hi : i ≤ n) :
    ∑ u, T.z i u = ∑ x, ∑ t, T.amp i x t := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp only [z]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← mul_sum, ← Complex.ofReal_sum]
  have hs : ∑ c, (T.ker i).w (t-c) = 1 := by
    rw [← T.unit i hi,epLaw.mass]
    exact Fintype.sum_equiv (Equiv.subLeft t) _ _ fun _ => rfl
  rw [hs, Complex.ofReal_one, mul_one]

lemma epfCascade.link_pos {i : ℕ} {u : A i × G} {v : A (i+1) × G}
    (h : 0 < T.link i u v) :
    T.cut i (i+1) i.le_succ v.1 = u.1 ∧ 0 < (T.step i).w (v.2-u.2) := by
  simp only [link] at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact (lt_irrefl _ h).elim

lemma epfCascade.ker_pos {i : ℕ} (hi : i < n) {u : A i × G} {v : A (i+1) × G}
    (h : 0 < T.link i u v) (t : G) (hv : 0 < (T.ker (i+1)).w (t-v.2)) :
    0 < (T.ker i).w (t-u.2) := by
  rw [T.refine i hi, epLaw.mix_pos]
  exact ⟨_,_,(T.link_pos h).2,hv,by abel⟩

lemma epfCascade.rep {i : ℕ} (u : A i × G) (hu : T.z i u ≠ 0) :
    ∃ t, T.amp i u.1 t ≠ 0 ∧ 0 < (T.ker i).w (t-u.2) := by
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero hu
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ht
  exact ⟨t,h₁,lt_of_le_of_ne ((T.ker i).nn _)
    (fun h => h₂ (by rw [← h,Complex.ofReal_zero]))⟩

lemma epfCascade.advect {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) (y : A j) (t : G)
    (hy : T.amp j y t ≠ 0) : T.amp i (T.cut i j h y) t ≠ 0 := by
  induction j,h using Nat.le_induction with
  | base => rwa [T.same]
  | succ j h ih =>
    rw [← T.recut i j h y]
    exact ih (by omega) _ (T.nested j hj _ t hy)

noncomputable def epfCascade.observe (i : ℕ) (x : A i) (J : Set G)
    (j : ℕ) (u : A j × G) : ℝ :=
  if ∃ h : i ≤ j, T.cut i j h u.1 = x ∧ ∃ t ∈ J, 0 < (T.ker j).w (t-u.2) then 1 else 0

lemma epfCascade.admissible {i j : ℕ} (h : i ≤ j) (hj : j < n) (x : A i) (J : Set G)
    (u : A j × G) (v : A (j+1) × G) (e : 0 < T.link j u v) :
    T.observe i x J (j+1) v ≤ T.observe i x J j u := by
  rw [observe,observe]
  split
  · next hv =>
      obtain ⟨_,hx,t,ht,hv⟩ := hv
      have hh : T.cut i j h u.1 = x := by rw [← (T.link_pos e).1,T.recut,hx]
      exact le_of_eq (if_pos ⟨h,hh,t,ht,T.ker_pos hj e t hv⟩).symm
  · split <;> norm_num

noncomputable def epfCascade.budget (i : ℕ) (x : A i) (J : Set G) : ℝ :=
  ∑ c, if ∃ t ∈ J, 0 < (T.ker i).w (t-c) then ‖T.z i (x,c)‖ else 0

lemma epfCascade.budget_eq (i : ℕ) (x : A i) (J : Set G) :
    ∑ u, ‖T.z i u‖ * T.observe i x J i u = T.budget i x J := by
  rw [Fintype.sum_prod_type, sum_comm,budget]
  apply sum_congr rfl
  intro c _
  rw [sum_eq_single x]
  · simp [observe,T.same]
  · intro y _ h
    simp [observe,T.same,h]
  · simp

lemma epfCascade.packet {b : ℝ} (hb : 0 < b)
    (h : b ≤ ‖∑ x, ∑ t, T.amp 0 x t‖) :
    ∃ (p : epLaw (A n × G)) (rep : A n × G → G),
      p.mass = 1 ∧
      (∀ u, 0 < p.w u → ∀ i (hi : i ≤ n), T.amp i (T.cut i n hi u.1) (rep u) ≠ 0) ∧
      (∀ i (hi : i ≤ n) x (J : Set G), b *
        p.E (fun u => if T.cut i n hi u.1 = x ∧ rep u ∈ J then 1 else 0)
          ≤ T.budget i x J) := by
  let m := ∑ x, ‖T.z 0 x‖
  have hm : b ≤ m := h.trans (by rw [← T.total (Nat.zero_le n)];exact norm_sum_le _ _)
  have hp := hb.trans_le hm
  let p : epLaw (A 0 × G) := ⟨fun x => ‖T.z 0 x‖ / m,
    fun x => div_nonneg (norm_nonneg _) hp.le⟩
  have hmass : p.mass = 1 := by
    simp only [p,epLaw.mass,← sum_div]
    exact div_self hp.ne'
  have hbound : ∀ x, b * p.w x ≤ ‖T.net.z 0 x‖ := by
    intro x
    change b * (‖T.z 0 x‖ / m) ≤ ‖T.z 0 x‖
    rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm (‖T.z 0 x‖)]
    exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
  let q := T.net.flow p n
  have exists_sample : ∀ u, ∃ t, 0 < q.w u →
      T.amp n u.1 t ≠ 0 ∧ 0 < (T.ker n).w (t-u.2) := by
    intro u
    by_cases hq : 0 < q.w u
    · have hpos : 0 < ‖T.z n u‖ :=
        (mul_pos hb hq).trans_le (T.net.bound hb hbound n le_rfl u)
      obtain ⟨t,ht⟩ := T.rep u (norm_pos_iff.mp hpos)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h' => (hq h').elim⟩
  choose v hv using exists_sample
  refine ⟨q,v,(T.net.mass hb hbound n le_rfl).trans hmass,?_,?_⟩
  · exact fun u hu i hi => T.advect hi le_rfl _ _ (hv u hu).1
  intro i hi x J
  have hh : b * q.E (T.observe i x J n) ≤ T.budget i x J := by
    rw [← T.budget_eq]
    exact T.net.control hb hbound hi le_rfl (T.observe i x J)
      (by intro u; rw [observe]; split <;> norm_num)
      (fun j hij hj => T.admissible hij hj x J)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hb.le) hh
  rw [epLaw.E,epLaw.E]
  apply sum_le_sum
  intro u _
  rcases (q.nn u).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ he.le
  rw [observe]
  split
  · next hu => exact le_of_eq (if_pos ⟨hi,hu.1,v u,hu.2,(hv u he).2⟩).symm
  · split <;> norm_num

end EPFPacket

section EPFFinite
open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {Y : Type*} [Fintype Y] {n : ℕ}

def epfCut (i j : ℕ) (h : i ≤ j) (x : Fin j → Y) : Fin i → Y := fun a => x (Fin.castLE h a)

noncomputable def epfAmp (F : G → ℂ) (P : ℕ → Y → G → ℂ)
    (i : ℕ) (x : Fin i → Y) (t : G) : ℂ :=
  F t * ∏ a : Fin i, P a (x a) t

noncomputable def epfSpline (d : G) (r m : ℕ) := (epfGrid (2^m) d).series r

noncomputable def epfRefine (d : G) (r m k : ℕ) :=
  (epfGrid (2^(m-k)) ((2^k : ℕ) • d)).series r

lemma epfSpline_mass (d : G) (r m : ℕ) : (epfSpline d r m).mass = 1 := by
  rw [epfSpline, epLaw.series_mass, epfGrid_mass (by positivity), one_pow]

lemma epfRefine_mass (d : G) (r m k : ℕ) : (epfRefine d r m k).mass = 1 := by
  rw [epfRefine, epLaw.series_mass, epfGrid_mass (by positivity), one_pow]

lemma epfSpline_refine (d : G) (r : ℕ) {m k : ℕ} (h : k ≤ m) :
    epfSpline d r m = (epfRefine d r m k).mix (epfSpline d r k) := by
  rw [epfSpline, epfRefine, epfSpline, ← epLaw.series_mix, ← epfGrid_scale,
    ← pow_add, Nat.sub_add_cancel h]

lemma epfAmp_add (F : G → ℂ) (P : ℕ → Y → G → ℂ) (i : ℕ) (x : Fin (i+1) → Y)
    (t : G) :
    epfAmp F P (i+1) x t = epfAmp F P i (epfCut i (i+1) i.le_succ x) t *
      P i (x (Fin.last i)) t := by
  rw [epfAmp,epfAmp, Fin.prod_univ_castSucc, ← mul_assoc]
  rfl

lemma epfAmp_split (F : G → ℂ) (P : ℕ → Y → G → ℂ) (i : ℕ) (t : G)
    (h : ∑ y, P i y t = 1) (x : Fin i → Y) :
    epfAmp F P i x t =
      ∑ y, if epfCut i (i+1) i.le_succ y = x then epfAmp F P (i+1) y t else 0 := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (i+1) => Y)),Fintype.sum_prod_type]
  have hc (z : Y) (y : Fin i → Y) :
      epfCut i (i+1) i.le_succ (Fin.snoc y z) = y := by
    funext a
    exact @Fin.snoc_castSucc i (fun _ => Y) z y a
  change _ = ∑ z : Y, ∑ y : Fin i → Y,
    if epfCut i (i+1) i.le_succ (Fin.snoc y z) = x
      then epfAmp F P (i+1) (Fin.snoc y z) t else 0
  simp only [epfAmp_add,hc,Fin.snoc_last,sum_ite_eq',mem_univ,ite_true,← mul_sum,h,mul_one]

noncomputable def epfFinite (d : G) (r : ℕ) (m : ℕ → ℕ)
    (hm : ∀ i < n, m (i+1) ≤ m i) (F : G → ℂ) (P : ℕ → Y → G → ℂ)
    (hp : ∀ i < n, ∀ t, ∑ y, P i y t = 1) : epfCascade (fun i => Fin i → Y) G n where
  cut := epfCut
  same := fun i x => rfl
  recut := fun i j h y => rfl
  amp := epfAmp F P
  split := by
    intro i hi x t
    convert epfAmp_split F P i t (hp i hi t) x using 1
    apply sum_congr rfl
    intro y _
    congr 1
  nested := by
    intro i hi y t e
    rw [epfAmp_add] at e
    exact (mul_ne_zero_iff.mp e).1
  ker := fun i => epfSpline d r (m i)
  step := fun i => epfRefine d r (m i) (m (i+1))
  unit := fun _ _ => epfSpline_mass _ _ _
  norm := fun _ _ => epfRefine_mass _ _ _ _
  refine := fun i hi => epfSpline_refine _ _ (hm i hi)

noncomputable def epfBill (d : G) (r m : ℕ) (F : G → ℂ) (J : Set G) : ℝ :=
  ∑ c, if ∃ t ∈ J, 0 < (epfSpline d r m).w (t-c)
       then ‖∑ t, F t * (epfSpline d r m).w (t-c)‖ else 0

lemma epf_packet (d : G) (r : ℕ) (m : ℕ → ℕ)
    (hm : ∀ i < n, m (i+1) ≤ m i) (F : G → ℂ) (P : ℕ → Y → G → ℂ)
    (hp : ∀ i < n, ∀ t, ∑ y, P i y t = 1)
    {b : ℝ} (hb : 0 < b) (h : b ≤ ‖∑ t, F t‖) :
    ∃ (p : epLaw ((Fin n → Y) × G)) (rep : (Fin n → Y) × G → G),
      p.mass = 1 ∧
      (∀ u, 0 < p.w u → F (rep u) ≠ 0 ∧ ∀ i : Fin n, P i (u.1 i) (rep u) ≠ 0) ∧
      (∀ i (hi : i ≤ n) x (J : Set G), b *
        p.E (fun u => if epfCut i n hi u.1 = x ∧ rep u ∈ J then 1 else 0)
          ≤ epfBill d r (m i) (epfAmp F P i x) J) := by
  let T := epfFinite d r m hm F P hp
  have hh : b ≤ ‖∑ x, ∑ t, T.amp 0 x t‖ := by
    simpa [T,epfFinite,epfAmp] using h
  obtain ⟨p,v,hp,hs,hb⟩ := T.packet hb hh
  refine ⟨p,v,hp,?_,?_⟩
  · intro u hu
    have e := hs u hu n le_rfl
    rw [T.same] at e
    change epfAmp F P _ _ _ ≠ 0 at e
    rw [epfAmp, mul_ne_zero_iff] at e
    exact ⟨e.1,fun i => (prod_ne_zero_iff.mp e.2) i (mem_univ i)⟩
  intro i hi x J
  convert hb i hi x J using 1
  congr 2
  ext u
  simp [T,epfFinite]
  rfl

end EPFFinite

section EPFSpline
open Finset ZMod AddChar
open scoped Classical

variable {M : ℕ} [NeZero M] {h : ℕ}

lemma epfGrid_unit (hh : h ≤ M) (x : ZMod M) :
    (epfGrid h (1:ZMod M)).w x = (if x.val < h then 1 else 0) / h := by
  simp only [epfGrid]
  have hx : ∀ i ∈ range h, (i • (1:ZMod M) = x) ↔ i = x.val := by
    intro i hi
    rw [nsmul_eq_mul,mul_one,← (ZMod.val_injective M).eq_iff,
      val_natCast, Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hh)]
  have he : ∑ i ∈ range h, (@ite ℝ (i • (1:ZMod M) = x) (Classical.propDecidable _) 1 0) =
      ∑ i ∈ range h, if i = x.val then (1:ℝ) else 0 :=
    sum_congr rfl fun i hi => by simp only [hx i hi]
  rw [he,sum_ite_eq']
  simp

lemma epfGrid_hat_sq (M : ℕ) [NeZero M] (hp : 0 < h) (hh : h ≤ M) :
    ∑ t, ‖(epfGrid h (1:ZMod M)).fourier t‖^2 = (M : ℝ) / h := by
  let p := epfGrid h (1:ZMod M)
  have he (x : ZMod M) : ‖(p.w x : ℂ)‖^2 = p.w x / h := by
    rw [Complex.norm_real,Real.norm_of_nonneg (p.nn _),sq]
    unfold p
    rw [epfGrid_unit hh x]
    split <;> ring
  change ∑ t, ‖p.fourier t‖^2 = _
  rw [epLaw.fourier,epf_parseval]
  simp only [he,← sum_div]
  change (M:ℝ) * (p.mass / h) = _
  rw [show p.mass = 1 from epfGrid_mass hp _,← mul_div_assoc,mul_one]

lemma epfGrid_hat_geom (hp : 0 < h) (d t : ZMod M) :
    (epfGrid h d).fourier t * (stdAddChar (d*t) - 1) * h =
      stdAddChar (d*t) ^ h - 1 := by
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [epfGrid_fourier,div_mul_eq_mul_div,div_mul_cancel₀ _ hn,geom_sum_mul]

lemma epfGrid_hat_chord (hp : 0 < h) (d t : ZMod M) :
    ‖(epfGrid h d).fourier t‖ * (h / (M:ℝ) * epfLen (d*t)) ≤ 1 := by
  have he := congrArg norm (epfGrid_hat_geom hp d t)
  rw [norm_mul,norm_mul,Complex.norm_natCast] at he
  have hl := (norm_sub_le (stdAddChar (d*t)^h) 1)
  simp only [norm_pow,epf_char_norm,one_pow,norm_one] at hl
  have hh := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (epf_char_chord (d*t)).1
      (norm_nonneg ((epfGrid h d).fourier t))) (Nat.cast_nonneg h : (0:ℝ) ≤ h)).trans
        (he.le.trans hl)
  simp only [div_eq_mul_inv] at hh ⊢
  linarith

lemma epfGrid_hat_decay (hp : 0 < h) (d t : ZMod M) :
    ‖(epfGrid h d).fourier t‖ * epfWt (h/M) (d*t) ≤ 2 := by
  have hh := (epfGrid h d).fourier_le t
  rw [epfGrid_mass hp] at hh
  rw [epfWt,mul_add,mul_one]
  linarith [epfGrid_hat_chord hp d t]

lemma epfGrid_series_decay (hp : 0 < h) (r : ℕ) (d t : ZMod M) :
    ‖((epfGrid h d).series r).fourier t‖ * epfWt (h/M) (d*t)^r ≤ 2^r := by
  rw [epLaw.fourier_series,norm_pow,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (epf_wt_pos (by positivity) _).le)
    (epfGrid_hat_decay hp d t) _

lemma epfSpline_decay (r m : ℕ) (t : ZMod M) :
    ‖(epfSpline (1:ZMod M) r m).fourier t‖ * epfWt (2^m/M) t ^ r ≤ 2^r := by
  simpa [epfSpline] using epfGrid_series_decay (h:=2^m) (by positivity) r 1 t

lemma epfGrid_series_rad (r : ℕ) (t : ZMod M)
    (ht : 0 < ((epfGrid h (1:ZMod M)).series r).w t) :
    epfLen t ≤ r * (h : ℝ) := by
  obtain ⟨j,hj,rfl⟩ := epfGrid_series_pos _ _ ht
  rw [nsmul_eq_mul,mul_one]
  exact (epf_len_cast _).trans (by exact_mod_cast hj)

lemma epfSpline_rad {r m : ℕ} {t : ZMod M}
    (ht : 0 < (epfSpline (1:ZMod M) r m).w t) :
    epfLen t ≤ r * (2 : ℝ)^m := by
  simpa using epfGrid_series_rad r t ht

lemma epf_char_sub (x y : ZMod M) :
    ‖stdAddChar x - stdAddChar y‖ ≤ 8 * epfLen (x-y) / M := by
  have hh : stdAddChar x - stdAddChar y = (stdAddChar (x-y)-1)*stdAddChar y := by
    rw [sub_mul,← map_add_eq_mul,sub_add_cancel,one_mul]
  rw [hh,norm_mul,epf_char_norm,mul_one]
  exact (epf_char_chord _).2

lemma epLaw.fourier_sub_le (p : epLaw (ZMod M)) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x, 0 < p.w x → epfLen x ≤ C) (t u : ZMod M) :
    ‖p.fourier t - p.fourier u‖ ≤ p.mass * (8*C*epfLen (t-u)/M) := by
  rw [fourier,epfHat,epfHat,← sum_sub_distrib,mass,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro x _
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (p.nn _)]
  rcases (p.nn x).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  refine mul_le_mul_of_nonneg_left ((epf_char_sub _ _).trans ?_) he.le
  rw [← mul_sub,mul_assoc]
  have hh := (epf_len_mul x (t-u)).trans
    (mul_le_mul_of_nonneg_right (h x he) (epf_len_nonneg _))
  gcongr

end EPFSpline

section EPFBump
open Finset ZMod AddChar
open scoped Classical

variable {M : ℕ} [NeZero M] {h j m r : ℕ}

noncomputable def epfBlock (h m : ℕ) (x : ZMod M) : ℝ :=
  (↑(h+2*m+1) : ℝ) * (epfGrid (h+2*m+1) (1:ZMod M)).w (x + ↑(h+m))

noncomputable def epfBlur (M : ℕ) [NeZero M] (h j r : ℕ) : epLaw (ZMod M) :=
  (epfGrid h 1).mix ((epfGrid j 1).series r)

noncomputable def epfBump (h j r m : ℕ) (x : ZMod M) : ℂ :=
  ∑ y, ((epfBlur M h j r).w y : ℂ) * (epfBlock h m (x-y) : ℂ)

lemma epfBlur_mass (M : ℕ) [NeZero M] (hh : 0 < h) (hj : 0 < j) (r : ℕ) :
    (epfBlur M h j r).mass = 1 := by
  rw [epfBlur,epLaw.mix_mass,epLaw.series_mass,epfGrid_mass hh,
    epfGrid_mass hj,one_pow,mul_one]

lemma epfBlur_support (y : ZMod M) (hy : 0 < (epfBlur M h j r).w y) :
    ∃ n ≤ h+r*j, (n : ZMod M) = y := by
  rw [epfBlur,epLaw.mix_pos] at hy
  obtain ⟨a,b,ha,hb,rfl⟩ := hy
  obtain ⟨v,hv,rfl⟩ := epfGrid_pos _ _ ha
  obtain ⟨w,hw,rfl⟩ := epfGrid_series_pos _ _ hb
  exact ⟨v+w, by omega, by simp⟩

lemma epfBlock_eq (hm : h+2*m+1 ≤ M) (x : ZMod M) :
    epfBlock h m x = if (x + ↑(h+m)).val < h+2*m+1 then 1 else 0 := by
  have hp : (0 : ℝ) < ↑(h+2*m+1 : ℕ) := by positivity
  rw [epfBlock,epfGrid_unit hm,mul_div_cancel₀ _ hp.ne']

lemma epfBump_zero_one (hh : 0 < h) (hj : 0 < j) (hm : h+2*m+1 ≤ M) (r : ℕ)
    (x : ZMod M) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ epfBump h j r m x = t := by
  let p := epfBlur M h j r
  refine ⟨p.E (fun y => epfBlock h m (x-y)),?_,?_,?_⟩
  · apply sum_nonneg
    intro y _
    apply mul_nonneg (p.nn _)
    dsimp only
    rw [epfBlock_eq hm]
    split <;> norm_num
  · exact (sum_le_sum (s:=univ) (g:=p.w) fun y _ =>
      mul_le_of_le_one_right (p.nn y) (by rw [epfBlock_eq hm]; split <;> norm_num)).trans
        (epfBlur_mass M hh hj r).le
  · simp [epfBump,p,epLaw.E]

lemma epfBump_one (hh : 0 < h) (hj : 0 < j) (hm : h+2*m+1 ≤ M) {x : ZMod M}
    (hx : epfLen x + r * (j:ℝ) ≤ m) : epfBump h j r m x = 1 := by
  let p := epfBlur M h j r
  have hhx : x.valMinAbs.natAbs + r*j ≤ m := by
    unfold epfLen at hx
    exact_mod_cast hx
  have he (y : ZMod M) (hy : 0 < p.w y) : epfBlock h m (x-y) = 1 := by
    obtain ⟨v,hv,rfl⟩ := epfBlur_support y hy
    rw [epfBlock_eq hm]
    let n := x.valMinAbs - v + ↑(h+m)
    have hn : 0 ≤ n := by unfold n;omega
    have hu : n.toNat < h+2*m+1 := by unfold n;omega
    have hz : (x - ↑v + ↑(h+m) : ZMod M) = (n.toNat : ZMod M) := by
      rw [← Int.cast_natCast n.toNat, Int.toNat_of_nonneg hn]
      simp [n]
    rw [hz,val_natCast,Nat.mod_eq_of_lt (hu.trans_le hm), if_pos hu]
  have hs : ∑ y, (p.w y : ℂ) = 1 := by
    rw [← Complex.ofReal_sum]
    change (p.mass : ℂ) = _
    rw [show p.mass = 1 from epfBlur_mass M hh hj r,Complex.ofReal_one]
  refine Eq.trans ?_ hs
  apply sum_congr rfl
  intro y _
  change (p.w y : ℂ) * (epfBlock h m (x-y) : ℂ) = _
  rcases (p.nn y).eq_or_lt with e|e
  · simp [← e]
  · simp [he _ e]

lemma epfBump_support {x : ZMod M} (hx : epfBump h j r m x ≠ 0) :
    epfLen x ≤ h + 2*(m:ℝ)+1 + (h+m:ℕ) + (h+r*j:ℕ) := by
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨hy,hz⟩ := mul_ne_zero_iff.mp hy
  obtain ⟨v,hv,rfl⟩ := epfBlur_support y
    (lt_of_le_of_ne ((epfBlur M h j r).nn y) (fun e => hy (by simp [← e])))
  rw [Complex.ofReal_ne_zero,epfBlock] at hz
  obtain ⟨i,hi,he⟩ := epfGrid_pos _ _
    (lt_of_le_of_ne ((epfGrid _ (1:ZMod M)).nn _) (Ne.symm (mul_ne_zero_iff.mp hz).2))
  rw [nsmul_eq_mul,mul_one] at he
  have hx' : x = (i:ZMod M) - ↑(h+m) + v := by rw [he];abel
  rw [hx']
  exact (epf_len_add _ _).trans (add_le_add
    ((epf_len_sub _ _).trans (add_le_add
      ((epf_len_cast _).trans (by exact_mod_cast hi.le)) (epf_len_cast _)))
    ((epf_len_cast _).trans (by exact_mod_cast hv)))

lemma epfBlock_hat (h m : ℕ) (t : ZMod M) :
    epfHat (fun x => (epfBlock h m x : ℂ)) t =
      ↑(h+2*m+1) * ((epfGrid (h+2*m+1) (1:ZMod M)).fourier t *
        stdAddChar (-(↑(h+m):ZMod M)*t)) := by
  simp only [epfBlock,Complex.ofReal_mul,Complex.ofReal_natCast,epf_hat_const_mul]
  have hs := epf_hat_shift (fun x => ((epfGrid (h+2*m+1) (1:ZMod M)).w x : ℂ))
    (-↑(h+m)) t
  simp only [sub_neg_eq_add] at hs
  exact congrArg (fun z => (↑(h+2*m+1):ℂ) * z) hs

lemma epfBump_hat (h j r m : ℕ) (t : ZMod M) :
    epfHat (epfBump h j r m) t =
      ((epfGrid h (1:ZMod M)).fourier t * (epfGrid j (1:ZMod M)).fourier t ^ r) *
      (↑(h+2*m+1) * ((epfGrid (h+2*m+1) (1:ZMod M)).fourier t *
        stdAddChar (-(↑(h+m):ZMod M)*t))) := by
  have hh := epf_hat_mix (fun x => ((epfBlur M h j r).w x : ℂ))
    (fun x => (epfBlock h m x : ℂ)) t
  change epfHat (epfBump h j r m) t = (epfBlur M h j r).fourier t * _ at hh
  rw [hh,epfBlock_hat,epfBlur,epLaw.fourier_mix,epLaw.fourier_series]

end EPFBump

section EPFBumpBound
open Finset ZMod AddChar
open scoped Classical

variable {M : ℕ} [NeZero M] {h j m r : ℕ}

lemma epfBump_coeff_norm (h j r m : ℕ) (x : ZMod M) :
    ‖epfCoeff (epfBump h j r m) x‖ =
      (↑(h+2*m+1) / (M:ℝ)) * ‖(epfGrid h (1:ZMod M)).fourier (-x)‖ *
        ‖(epfGrid (h+2*m+1) (1:ZMod M)).fourier (-x)‖ *
        ‖(epfGrid j (1:ZMod M)).fourier (-x)‖ ^ r := by
  rw [epfCoeff, epfBump_hat]
  simp only [norm_div,norm_mul,norm_pow,epf_char_norm,Complex.norm_natCast]
  ring

lemma epfGrid_unit_le (hp : 0 < h) (d x : ZMod M) :
    ‖(epfGrid h d).fourier x‖ ≤ 1 :=
  ((epfGrid h d).fourier_le _).trans (epfGrid_mass hp d).le

lemma epfGrid_neg_decay (hj : 0 < j) (x : ZMod M) :
    ‖(epfGrid j (1:ZMod M)).fourier (-x)‖ * epfWt (j/M) x ≤ 2 := by
  simpa only [one_mul,epf_wt_neg] using epfGrid_hat_decay hj (1:ZMod M) (-x)

lemma epfBump_coeff_decay (hh : 0 < h) (hj : 0 < j) (r m : ℕ) (x : ZMod M) :
    ‖epfCoeff (epfBump h j r m) x‖ * epfWt (j/M) x ^ r ≤
      (↑(h+2*m+1) / (M:ℝ)) * 2 ^ r := by
  rw [epfBump_coeff_norm,mul_assoc _ (_^r), ← mul_pow]
  have hw := epf_wt_pos (by positivity : 0 ≤ (j:ℝ)/M) x
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) (epfGrid_neg_decay hj x) _)
    (by positivity) (by positivity)
  exact (mul_le_of_le_one_right (by positivity)
    (epfGrid_unit_le (by omega : 0 < h+2*m+1) _ _)).trans
      (mul_le_of_le_one_right (by positivity) (epfGrid_unit_le hh _ _))

noncomputable def epfMajor (h j r m : ℕ) (x : ZMod M) : ℝ :=
  (↑(h+2*m+1) / (M:ℝ)) *
    (‖(epfGrid h (1:ZMod M)).fourier (-x)‖^2 +
      ‖(epfGrid (h+2*m+1) (1:ZMod M)).fourier (-x)‖^2) / 2 *
    ‖(epfGrid j (1:ZMod M)).fourier (-x)‖^(2*r)

lemma epfMajor_nonneg (h j r m : ℕ) (x : ZMod M) :
    0 ≤ epfMajor h j r m x := by unfold epfMajor; positivity

lemma epfBump_coeff_major (h j r m : ℕ) (x : ZMod M) :
    ‖epfCoeff (epfBump h j (2*r) m) x‖ ≤ epfMajor h j r m x := by
  rw [epfBump_coeff_norm,epfMajor]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_assoc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (le_div_iff₀ zero_lt_two).mpr (by nlinarith [sq_nonneg (‖(epfGrid h (1:ZMod M)).fourier (-x)‖ -
       ‖(epfGrid (h+2*m+1) (1:ZMod M)).fourier (-x)‖)])

lemma epfGrid_neg_damp (hj : 0 < j) (x : ZMod M) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1) :
    ‖(epfGrid j (1:ZMod M)).fourier (-x)‖ * epfWt (a*(j/M)) x ≤ 1+a := by
  have hh := mul_le_mul_of_nonneg_left (epfGrid_unit_le hj (1:ZMod M) (-x))
    (sub_nonneg.mpr ha')
  have he := mul_le_mul_of_nonneg_left (epfGrid_neg_decay hj x) ha
  unfold epfWt at he ⊢
  linarith

lemma epfMajor_weight {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hj : 0 < j)
    (h m r s : ℕ) (x : ZMod M) :
    epfMajor h j (r+s) m x * epfWt (a*(j/M)) x ^ (2*s) ≤
      epfMajor h j r m x * (1+a)^(2*s) := by
  rw [epfMajor, mul_add 2 r s,pow_add, ← mul_assoc, mul_assoc _ (_^(2*s)),← mul_pow]
  have hw := epf_wt_pos (by positivity : 0 ≤ a*(j/M)) x
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (epfGrid_neg_damp hj x ha ha') _) (by positivity)

lemma epfMajor_mass (M : ℕ) [NeZero M] (hh : 0 < h) (hj : 0 < j)
    (hm : h+2*m+1 ≤ M) (r : ℕ) :
    ∑ x : ZMod M, epfMajor h j r m x ≤ 1 + (2*(m:ℝ)+1)/(2*h) := by
  have he (h : ℕ) (hp : 0 < h) (hb : h ≤ M) :
      ∑ x : ZMod M, ‖(epfGrid h (1:ZMod M)).fourier (-x)‖^2 = (M:ℝ) / h :=
    Eq.trans (Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl)
      (epfGrid_hat_sq M hp hb)
  refine le_trans (b:=∑ x : ZMod M, epfMajor h j 0 m x) ?_ ?_
  · apply sum_le_sum
    intro x _
    unfold epfMajor
    rw [mul_zero,pow_zero,mul_one]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) (epfGrid_unit_le hj _ _))
  simp only [epfMajor,mul_zero,pow_zero,mul_one,← sum_div,← mul_sum,
    sum_add_distrib,he h hh (by omega),he _ (by omega) hm]
  have hM : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  apply le_of_eq
  push_cast
  field_simp
  ring

lemma epfBump_weight (M : ℕ) [NeZero M] {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hh : 0 < h) (hj : 0 < j) (hm : h+2*m+1 ≤ M) (s : ℕ) :
    ∑ x : ZMod M, ‖epfCoeff (epfBump h j (2*s) m) x‖ * epfWt (a*(j/M)) x ^ (2*s)
      ≤ (1 + (2*(m:ℝ)+1)/(2*h)) * (1+a)^(2*s) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (epfMajor_mass M hh hj hm 0) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  have hw := epf_wt_pos (by positivity : 0 ≤ a*(j/M)) x
  refine (mul_le_mul_of_nonneg_right (epfBump_coeff_major h j s m x) (by positivity)).trans ?_
  simpa only [zero_add] using epfMajor_weight ha ha' hj h m 0 s x

end EPFBumpBound

section EPFMajor
open Finset ZMod AddChar ComplexConjugate
open scoped Classical

variable {M : ℕ} [NeZero M] {h j m r : ℕ}

noncomputable def epLaw.rev (p : epLaw (ZMod M)) : epLaw (ZMod M) :=
  ⟨fun x => p.w (-x), fun _ => p.nn _⟩

noncomputable def epLaw.square (p : epLaw (ZMod M)) : epLaw (ZMod M) := p.mix p.rev

lemma epLaw.fourier_rev (p : epLaw (ZMod M)) (x : ZMod M) :
    p.rev.fourier x = p.fourier (-x) := by
  apply Fintype.sum_equiv (Equiv.neg _)
  intro z
  simp [rev]

lemma epLaw.fourier_neg (p : epLaw (ZMod M)) (x : ZMod M) :
    p.fourier (-x) = conj (p.fourier x) := by
  simp only [fourier,epfHat,mul_neg,map_sum,map_mul,Complex.conj_ofReal,epf_char_conj]

lemma epLaw.fourier_square (p : epLaw (ZMod M)) (x : ZMod M) :
    p.square.fourier x = ((‖p.fourier (-x)‖^2:ℝ):ℂ) := by
  rw [square, fourier_mix,fourier_rev,fourier_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    RCLike.norm_conj]

lemma epfGrid_square_support (y : ZMod M) (h r : ℕ)
    (hy : 0 < ((epfGrid h (1:ZMod M)).series r).square.w y) :
    epfLen y ≤ 2 * r * (h:ℝ) := by
  rw [epLaw.square,epLaw.mix_pos] at hy
  obtain ⟨a,b,ha,hb,rfl⟩ := hy
  have ha' := epfGrid_series_rad r a ha
  have hb' := epfGrid_series_rad r (-b) hb
  rw [epf_len_neg] at hb'
  exact (epf_len_add _ _).trans (by linarith)

noncomputable def epfDual (M : ℕ) [NeZero M] (h j r : ℕ) : epLaw (ZMod M) :=
  ((epfGrid h 1).series 1).square.mix ((epfGrid j 1).series r).square

lemma epfDual_hat (h j r : ℕ) (x : ZMod M) :
    (epfDual M h j r).fourier x =
      ((‖(epfGrid h (1:ZMod M)).fourier (-x)‖^2 *
       ‖(epfGrid j (1:ZMod M)).fourier (-x)‖^(2*r) : ℝ):ℂ) := by
  rw [epfDual,epLaw.fourier_mix,epLaw.fourier_square,epLaw.fourier_square,
    epLaw.fourier_series,epLaw.fourier_series,pow_one,norm_pow,
    ← pow_mul,mul_comm r 2,Complex.ofReal_mul]

lemma epfDual_support (h j r : ℕ) (x : ZMod M) (hx : 0 < (epfDual M h j r).w x) :
    epfLen x ≤ 2*h + 2*r*(j:ℝ) := by
  rw [epfDual,epLaw.mix_pos] at hx
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  have h₁ := epfGrid_square_support a h 1 ha
  have h₂ := epfGrid_square_support b j r hb
  simp only [Nat.cast_one, mul_one] at h₁
  exact (epf_len_add _ _).trans (add_le_add h₁ h₂)

lemma epfMajor_compact (h j r m : ℕ) (x : ZMod M)
    (hx : 2*↑(h+2*m+1:ℕ) + 2*r*(j:ℝ) < epfLen x) :
    epfHat (fun y => (epfMajor h j r m y : ℂ)) x = 0 := by
  let L := h+2*m+1
  let A := (↑L/(M:ℝ))/2
  have he : (fun y => (epfMajor h j r m y : ℂ)) = fun y =>
      (A:ℂ) * ((epfDual M h j r).fourier y + (epfDual M L j r).fourier y) := by
    funext y
    rw [epfDual_hat,epfDual_hat]
    simp only [epfMajor,A,L,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add]
    ring
  have hv (k : ℕ) (hk : k ≤ L) : epfHat (epfDual M k j r).fourier x = 0 := by
    have hh : (epfDual M k j r).w (-x) = 0 := by
      apply le_antisymm _ ((epfDual M k j r).nn _)
      by_contra! hbad
      have hh := epfDual_support k j r (-x) hbad
      rw [epf_len_neg] at hh
      have hk' : (k : ℝ) ≤ L := by exact_mod_cast hk
      change 2*↑L + 2*r*(j:ℝ) < epfLen x at hx
      linarith
    have hw := epf_hat_hat (fun u => ((epfDual M k j r).w u:ℂ)) (-x)
    rw [neg_neg,hh,Complex.ofReal_zero,mul_zero] at hw
    exact hw
  rw [he,epf_hat_const_mul,epf_hat_add]
  simp only [hv h (by unfold L;omega),hv L le_rfl,zero_add,mul_zero]

end EPFMajor

section EPFRepro
open Finset ZMod AddChar
open scoped Classical

variable {M : ℕ} [NeZero M]

noncomputable def epfMod (z : ZMod M) (F : ZMod M → ℂ) (t : ZMod M) :=
  F t * stdAddChar (z*t)

noncomputable def epfEcho (p : epLaw (ZMod M)) (W : ZMod M → ℂ)
    (z c y : ZMod M) : ℂ :=
  ∑ t, stdAddChar (z*t) * p.w (t-c) * epfCoeff W (y-t)

lemma epf_recover (f W : ZMod M → ℂ) (hw : ∀ x, f x ≠ 0 → W x = 1) (t : ZMod M) :
    epfHat f t = ∑ y, epfHat f y * epfCoeff W (y-t) := by
  simp only [epfHat,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have he : ∑ y, epfCoeff W (y-t) * stdAddChar (y*x) = W x * stdAddChar (t*x) := by
    have hh := epf_hat_shift (epfCoeff W) t x
    rw [epf_hat_coeff] at hh
    exact hh
  by_cases hx : f x = 0
  · simp [hx]
  rw [hw x hx, one_mul] at he
  rw [mul_comm x t,← he,mul_sum]
  exact sum_congr rfl fun y _ => by rw [mul_comm x y];ring

lemma epf_echo (f W : ZMod M → ℂ) (hw : ∀ x, f x ≠ 0 → W x = 1)
    (p : epLaw (ZMod M)) (z c : ZMod M) :
    ∑ t, epfMod z (epfHat f) t * p.w (t-c) =
      ∑ y, epfHat f y * epfEcho p W z c y := by
  simp only [epfEcho,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [epfMod,epf_recover f W hw t,sum_mul,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma epf_echo_alt (p : epLaw (ZMod M)) (W : ZMod M → ℂ) (z c y : ZMod M) :
    epfEcho p W z c y = (∑ x, W x * stdAddChar (-(x*y)) *
      (p.fourier (x+z) * stdAddChar (c*(x+z)))) / M := by
  simp only [epfEcho,epfCoeff,epfHat,← mul_div_assoc,← sum_div,mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have he : ∑ t, (p.w (t-c) : ℂ) * stdAddChar (t*(x+z)) =
      p.fourier (x+z) * stdAddChar (c*(x+z)) :=
    epf_hat_shift (fun x => p.w x) c (x+z)
  rw [← he,mul_sum]
  apply sum_congr rfl
  intro t _
  have hh : stdAddChar (z*t) * stdAddChar (x*(-(y-t))) =
      stdAddChar (-(x*y)) * stdAddChar (t*(x+z)) := by
    rw [← map_add_eq_mul,← map_add_eq_mul]
    congr 1
    ring
  linear_combination (p.w (t-c) : ℂ) * W x * hh

lemma epf_echo_le (f W : ZMod M → ℂ) (hw : ∀ x, f x ≠ 0 → W x = 1)
    (p : epLaw (ZMod M)) (z c : ZMod M) :
    ‖∑ t, epfMod z (epfHat f) t * p.w (t-c)‖ ≤
      ∑ y, ‖epfHat f y‖ * ‖epfEcho p W z c y‖ := by
  rw [epf_echo f W hw]
  exact (norm_sum_le _ _).trans (by simp)

end EPFRepro

section EPFEcho
open Finset ZMod AddChar
open scoped Classical

variable {M : ℕ} [NeZero M] {W : ZMod M → ℂ} {p : epLaw (ZMod M)}
  {a b C R D : ℝ} {r : ℕ}

lemma epf_echo_packet (ha : 0 ≤ a) (hp : p.mass = 1)
    (hw : ∀ v, ‖epfCoeff W v‖ * epfWt a v ^ r ≤ C)
    (z c y t : ZMod M) (hc : ∀ v, 0 < p.w (v-c) → epfWt a (v-t) ≤ D) :
    ‖epfEcho p W z c y‖ * epfWt a (y-t) ^ r ≤ C * D^r := by
  have hh : ∑ v, p.w (v-c) = 1 := by
    rw [← hp,epLaw.mass]
    exact Fintype.sum_equiv (Equiv.subRight c) _ _ fun _ => rfl
  have ht := epf_wt_pos ha (y-t)
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine le_trans (b := ∑ v, p.w (v-c) * (C * D^r)) (sum_le_sum ?_) (by rw [← sum_mul,hh,one_mul])
  intro v _
  rw [norm_mul,norm_mul,epf_char_norm,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (p.nn _), mul_assoc]
  rcases (p.nn (v-c)).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ he.le
  have hv := epf_wt_pos ha (y-v)
  have hd := (epf_wt_pos ha (v-t)).trans_le (hc _ he)
  have hk := (epf_wt_tri ha y v t).trans
    (mul_le_mul_of_nonneg_left (hc _ he) hv.le)
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hk r) (norm_nonneg _)) ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw _) (by positivity)

lemma epf_echo_frequency (hb : 0 ≤ b) (hR : 1 ≤ R)
    (hw : ∀ x, W x ≠ 0 → epfLen x ≤ R)
    (hw' : ∀ x, ‖W x‖ ≤ 1) (hp : ∀ x, ‖p.fourier x‖ * epfWt b x ^ r ≤ 2^r)
    (z c y : ZMod M) :
    ‖epfEcho p W z c y‖ * epfWt b z ^ r ≤ 16*R * (2^r * (1+b*R)^r) / M := by
  have hz := epf_wt_pos hb z
  have hr := one_pos.trans_le hR
  rw [epf_echo_alt,norm_div,Complex.norm_natCast,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  let S := univ.filter (fun x : ZMod M => epfLen x ≤ R)
  have hs : (S.card:ℝ) ≤ 16*R := epf_card_len M hR
  refine le_trans (b := ∑ _x ∈ S, 2^r * (1+b*R)^r) ?_ ?_
  · rw [sum_filter]
    apply sum_le_sum
    intro x _
    by_cases h : W x = 0
    · simp only [h,zero_mul,norm_zero]
      split
      · positivity
      · exact le_rfl
    rw [if_pos (hw _ h)]
    simp only [norm_mul,epf_char_norm,mul_one]
    rw [mul_assoc]
    refine le_trans (mul_le_of_le_one_left (by positivity) (hw' _)) ?_
    have ht := epf_wt_pos hb (x+z)
    have hx : epfWt b z ≤ epfWt b (x+z) * (1+b*R) := by
      conv_lhs => rw [← add_sub_cancel_left x z]
      exact (epf_wt_sub hb _ _).trans (mul_le_mul_of_nonneg_left
        (epf_wt_bound hb (hw _ h)) ht.le)
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hx r) (norm_nonneg _)) ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp _) (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (by positivity)

lemma epf_echo_product {s : ℕ} (a b : ℝ) (z c y t : ZMod M) (hc : 0 ≤ C)
    (hs : ‖epfEcho p W z c y‖ * epfWt a (y-t) ^ (2*s) ≤ C)
    (hf : ‖epfEcho p W z c y‖ * epfWt b z ^ (2*s) ≤ C) :
    ‖epfEcho p W z c y‖ * epfWt b z ^ s * epfWt a (y-t) ^ s ≤ C := by
  apply le_of_sq_le_sq _ hc
  rw [sq C]
  refine le_trans (le_of_eq ?_) (mul_le_mul hf hs (by rw [pow_mul'];positivity) hc)
  rw [pow_mul',pow_mul']
  ring

end EPFEcho

section EPFBill
open Finset ZMod AddChar
open scoped Classical

variable {M : ℕ} [NeZero M] {W f : ZMod M → ℂ}
  {a b C R D : ℝ} {r m s : ℕ}

noncomputable def epfAvgShift (F : ZMod M → ℂ) (a : ℝ) (s : ℕ) (t : ZMod M) : ℝ :=
  ∑ e, ‖F (t+e)‖ / epfWt a e ^ s

lemma epf_echo_shift (ha : 0 ≤ a) (hw : ∀ x, f x ≠ 0 → W x = 1)
    (p : epLaw (ZMod M)) (z c t : ZMod M) (hb : 0 ≤ b)
    (h : ∀ y, ‖epfEcho p W z c y‖ * epfWt b z ^ s * epfWt a (y-t) ^ s ≤ C) :
    ‖∑ x, epfMod z (epfHat f) x * p.w (x-c)‖ * epfWt b z ^ s ≤
      C * epfAvgShift (epfHat f) a s t := by
  have hz := epf_wt_pos hb z
  refine (mul_le_mul_of_nonneg_right (epf_echo_le f W hw p z c) (by positivity)).trans ?_
  rw [sum_mul,epfAvgShift,mul_sum]
  have hs : ∑ e, C * (‖epfHat f (t+e)‖ / epfWt a e ^ s) =
      ∑ y, C * (‖epfHat f y‖ / epfWt a (y-t) ^ s) := by
    refine Fintype.sum_equiv (Equiv.addLeft t) _ _ ?_
    intro e
    simp
  rw [hs]
  apply sum_le_sum
  intro y _
  rw [mul_assoc, ← mul_div_assoc, mul_comm C, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos (epf_wt_pos ha _) _)).mpr (h y))
    (norm_nonneg _)

lemma epf_bill_shift (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ∀ x, f x ≠ 0 → W x = 1) (z t : ZMod M) (J : Set (ZMod M))
    (h : ∀ c, (∃ u ∈ J, 0 < (epfSpline (1:ZMod M) r m).w (u-c)) →
      ∀ y, ‖epfEcho (epfSpline (1:ZMod M) r m) W z c y‖ *
          epfWt b z ^ s * epfWt a (y-t) ^ s ≤ C)
    (hD : (((univ.filter fun c => ∃ u ∈ J, 0 <
        (epfSpline (1:ZMod M) r m).w (u-c)).card : ℕ) : ℝ) ≤ D) (hc : 0 ≤ C) :
    epfBill (1:ZMod M) r m (epfMod z (epfHat f)) J * epfWt b z ^ s ≤
      D * C * epfAvgShift (epfHat f) a s t := by
  rw [epfBill,← sum_filter,sum_mul,mul_assoc]
  have hn : 0 ≤ epfAvgShift (epfHat f) a s t := by
    apply sum_nonneg
    intro e _
    exact div_nonneg (norm_nonneg _) (pow_nonneg (epf_wt_pos ha _).le _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (mul_nonneg hc hn))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun c hmem =>
    epf_echo_shift ha hw _ z c t hb (h c (mem_filter.mp hmem).2)

lemma epf_bill_aggregate (ha : 0 ≤ a) (hb : 0 ≤ b) (F : ZMod M → ℂ)
    (J : Finset (ZMod M)) (z : ZMod M)
    (h : ∀ t ∈ J, epfBill (1:ZMod M) r m F (J : Set _) * epfWt b z ^ s ≤
      C * epfAvgShift (epfHat f) a s t) :
    (J.card:ℝ) * (epfBill (1:ZMod M) r m F (J : Set _) * epfWt b z ^ s) ≤
      C * ∑ e, (∑ t ∈ J, ‖epfHat f (t+e)‖) / epfWt a e ^ s := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum h).trans ?_
  simp only [epfAvgShift,← mul_sum, sum_div]
  rw [sum_comm]

end EPFBill

section EPFPlate
open Finset ZMod AddChar
open scoped Classical

variable {M : ℕ} [NeZero M] {A Y r m : ℕ}

def epfWidth (A r : ℕ) : ℕ := 4 + 3*A + 4*r

lemma epf_width_positive (A r : ℕ) : 1 ≤ epfWidth A r := by unfold epfWidth;omega

lemma epf_plate (hY : 0 < Y) (hM : epfWidth A r * Y ≤ M) :
    ∃ W : ZMod M → ℂ,
      (∀ x, epfLen x ≤ A*(Y:ℝ) → W x = 1) ∧
      (∀ x, W x ≠ 0 → epfLen x ≤ (epfWidth A r)*(Y:ℝ)) ∧
      (∀ x, ‖W x‖ ≤ 1) ∧
      (∀ v, ‖epfCoeff W v‖ * epfWt (Y/M) v ^ r ≤
        (epfWidth A r * (Y:ℝ)/M) * 2^r) := by
  let L := (A+r)*Y
  have hh : Y+2*L+1 ≤ epfWidth A r * Y := by
    unfold L epfWidth
    nlinarith
  refine ⟨epfBump Y Y r L,?_,?_,?_,?_⟩
  · intro x hx
    apply epfBump_one hY hY (hh.trans hM)
    simp only [L,Nat.cast_mul,Nat.cast_add]
    linarith
  · intro x hx
    refine (epfBump_support hx).trans ?_
    have h : Y+2*L+1+(Y+L)+(Y+r*Y) ≤ epfWidth A r * Y := by
      unfold L epfWidth
      nlinarith
    exact_mod_cast h
  · intro x
    obtain ⟨t,ht,ht',he⟩ := epfBump_zero_one hY hY (hh.trans hM) r x
    rw [he,Complex.norm_real,Real.norm_of_nonneg ht]
    exact ht'
  · intro v
    refine (epfBump_coeff_decay hY hY r L v).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hh

lemma epf_active_centers {t : ZMod M} {J : Set (ZMod M)}
    (hJ : ∀ u ∈ J, epfLen (u-t) ≤ (2:ℝ)^m) (c : ZMod M)
    (hc : ∃ u ∈ J, 0 < (epfSpline (1:ZMod M) r m).w (u-c)) :
    epfLen (c-t) ≤ ((r:ℝ)+1)*2^m := by
  obtain ⟨u,hu,hc⟩ := hc
  refine (epf_len_tri c u t).trans ?_
  rw [epf_len_sub_comm c u,add_mul,one_mul]
  exact add_le_add (epfSpline_rad hc) (hJ u hu)

lemma epf_active_count (r : ℕ) {t : ZMod M} {J : Set (ZMod M)}
    (hJ : ∀ u ∈ J, epfLen (u-t) ≤ (2:ℝ)^m) :
    (((univ.filter fun c => ∃ u ∈ J, 0 <
        (epfSpline (1:ZMod M) r m).w (u-c)).card : ℕ) : ℝ) ≤
          16*(((r:ℝ)+1)*2^m) := by
  have h : 1 ≤ ((r:ℝ)+1)*2^m :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))
  refine le_trans ?_ (epf_card_len M h)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun c => c-t)
  · intro c hc
    exact mem_filter.mpr ⟨mem_univ _,epf_active_centers hJ c (mem_filter.mp hc).2⟩
  · exact (Equiv.subRight t).injective.injOn

lemma epf_active_wt {t : ZMod M} {J : Set (ZMod M)}
    (hJ : ∀ u ∈ J, epfLen (u-t) ≤ (2:ℝ)^m) (c : ZMod M)
    (hc : ∃ u ∈ J, 0 < (epfSpline (1:ZMod M) r m).w (u-c))
    (v : ZMod M) (hv : 0 < (epfSpline (1:ZMod M) r m).w (v-c)) :
    epfWt (1/2^m) (v-t) ≤ 2*((r:ℝ)+1) := by
  have h := (epf_len_tri v c t).trans
    (add_le_add (epfSpline_rad hv) (epf_active_centers hJ c hc))
  refine (epf_wt_bound (by positivity) h).trans (le_of_eq ?_)
  field_simp
  ring

end EPFPlate

section EPFLocal
open Finset ZMod AddChar
open scoped Classical

variable {M : ℕ} [NeZero M] {A Y r m s : ℕ}

noncomputable def epfCost (A r : ℕ) : ℝ :=
  16 * (epfWidth A r : ℝ) * (2^r * (1 + epfWidth A r + 2*((r:ℝ)+1))^r)

noncomputable def epfLocalCost (A s : ℕ) : ℝ :=
  16 * (↑(2*s:ℕ)+1) * epfCost A (2*s)

lemma epf_cost_pos (A r : ℕ) : 0 < epfCost A r := by
  have hh : (0 : ℝ) < epfWidth A r := by exact_mod_cast epf_width_positive A r
  unfold epfCost
  positivity

lemma epf_local_pos (A s : ℕ) : 0 < epfLocalCost A s := by
  have hh := epf_cost_pos A (2*s)
  unfold epfLocalCost
  positivity

lemma epf_local_echo (hY : 0 < Y) (hM : Y*2^m = M)
    {W : ZMod M → ℂ}
    (hw : ∀ x, W x ≠ 0 → epfLen x ≤ (epfWidth A (2*s))*(Y:ℝ))
    (hw' : ∀ x, ‖W x‖ ≤ 1)
    (hc : ∀ v, ‖epfCoeff W v‖ * epfWt (Y/M) v ^ (2*s) ≤
        (epfWidth A (2*s) * (Y:ℝ)/M) * 2^(2*s))
    {t : ZMod M} {J : Set (ZMod M)}
    (hJ : ∀ u ∈ J, epfLen (u-t) ≤ (2:ℝ)^m) (z c : ZMod M)
    (hp : ∃ u ∈ J, 0 < (epfSpline (1:ZMod M) (2*s) m).w (u-c)) (y : ZMod M) :
    ‖epfEcho (epfSpline (1:ZMod M) (2*s) m) W z c y‖ * epfWt (1/Y) z ^ s *
        epfWt (1/2^m) (y-t) ^ s ≤ epfCost A (2*s)/2^m := by
  let r := 2*s
  let B : ℝ := epfWidth A r
  let D : ℝ := 2*((r:ℝ)+1)
  have he : (M : ℝ) = Y * (2:ℝ)^m := by exact_mod_cast hM.symm
  have hy : 1 ≤ (Y:ℝ) := by exact_mod_cast hY
  have hb : 1 ≤ B := by unfold B;exact_mod_cast epf_width_positive A r
  have hd : 0 ≤ D := by unfold D;positivity
  have hB := one_pos.trans_le hb
  have hC := epf_cost_pos A r
  refine epf_echo_product _ _ _ _ _ _ (by positivity) ?_ ?_
  · have hc' : ∀ v, ‖epfCoeff W v‖ * epfWt (1/2^m) v ^ r ≤
        (B/2^m)*2^r := by
      intro v
      have hh := hc v
      rw [he,show (Y:ℝ)/(Y*2^m)=1/2^m from by field_simp,
        show (epfWidth A (2*s):ℝ)*Y/(Y*2^m)=B/2^m from by
          change B*Y/(Y*2^m)=_
          field_simp] at hh
      exact hh
    refine (epf_echo_packet (by positivity) (epfSpline_mass _ _ _) hc' z c y t
      (epf_active_wt hJ c hp)).trans ?_
    change B / 2^m * 2^r * D^r ≤ 16 * B * (2^r * (1+B+D)^r) / 2^m
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc B]
    have h₁ : B ≤ 16*B := by linarith
    have h₂ : D ≤ 1+B+D := by linarith
    exact mul_le_mul h₁ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h₂ _) (by positivity))
      (by positivity) (by positivity)
  · have hp' (x : ZMod M) : ‖(epfSpline (1:ZMod M) r m).fourier x‖ *
        epfWt (1/Y) x ^ r ≤ 2^r := by
      have hh := epfSpline_decay r m x
      rw [he,show (2:ℝ)^m/(Y*2^m)=1/Y from by field_simp] at hh
      exact hh
    refine (epf_echo_frequency (by positivity) (one_le_mul_of_one_le_of_one_le hb hy)
        hw hw' hp' z c y).trans ?_
    change 16*(B*Y)*(2^r*(1+1/(Y:ℝ)*(B*Y))^r)/M ≤ 16*B*(2^r*(1+B+D)^r)/2^m
    rw [he, show 1/(Y:ℝ)*(B*Y)=B from by field_simp]
    have hle : (1+B)^r ≤ (1+B+D)^r := pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right hd) _
    refine le_trans (b:=16*(B*Y)*(2^r*(1+B+D)^r)/(Y*2^m)) ?_ (le_of_eq (by field_simp))
    gcongr

lemma epf_local_shift (hY : 0 < Y) (hM : Y*2^m = M) (hbig : epfWidth A (2*s)*Y ≤ M)
    (f : ZMod M → ℂ) (hf : ∀ x, f x ≠ 0 → epfLen x ≤ A*(Y:ℝ))
    {t : ZMod M} {J : Set (ZMod M)} (hJ : ∀ u ∈ J, epfLen (u-t) ≤ (2:ℝ)^m) (z : ZMod M) :
    epfBill (1:ZMod M) (2*s) m (epfMod z (epfHat f)) J * epfWt (1/Y) z ^ s ≤
      epfLocalCost A s * epfAvgShift (epfHat f) (1/2^m) s t := by
  obtain ⟨W,hw,hw',hw'',hc⟩ := epf_plate hY hbig
  have hC := epf_cost_pos A (2*s)
  have he : epfLocalCost A s =
      (16*((↑(2*s:ℕ)+1)*2^m)) * (epfCost A (2*s)/2^m) := by
    unfold epfLocalCost
    field_simp
  rw [he]
  exact epf_bill_shift (by positivity) (by positivity) (fun x hx => hw x (hf x hx)) z t J
    (epf_local_echo hY hM hw' hw'' hc hJ z) (epf_active_count _ hJ) (by positivity)

lemma epf_local_packet (hY : 0 < Y) (hM : Y*2^m = M) (hbig : epfWidth A (2*s)*Y ≤ M)
    (f : ZMod M → ℂ) (hf : ∀ x, f x ≠ 0 → epfLen x ≤ A*(Y:ℝ))
    (J : Finset (ZMod M)) (hJ : ∀ t ∈ J, ∀ u ∈ J, epfLen (u-t) ≤ (2:ℝ)^m)
    (z : ZMod M) :
    (J.card:ℝ) * (epfBill (1:ZMod M) (2*s) m (epfMod z (epfHat f)) (J : Set _) *
      epfWt (1/Y) z ^ s) ≤ epfLocalCost A s *
      ∑ e, (∑ t ∈ J, ‖epfHat f (t+e)‖) / epfWt (1/2^m) e ^ s := by
  exact epf_bill_aggregate (by positivity) (by positivity) _ _ _ fun t ht =>
    epf_local_shift hY hM hbig f hf (hJ t ht) z

end EPFLocal

section EPFTilt
open Finset ZMod AddChar
open scoped Classical

variable {M : ℕ} [NeZero M] {h : ℕ}

noncomputable def epfRatio (h : ℕ) : ℝ := h / ((h:ℝ)+1)

noncomputable def epfTilt (h : ℕ) (d : ZMod M) : epLaw (ZMod M) :=
  ⟨fun z => (∑ i ∈ range h, if i • d = z then epfRatio h ^ i else 0) / h,
    fun z => div_nonneg (sum_nonneg fun i _ => by
      split
      · unfold epfRatio; positivity
      · exact le_rfl) (by positivity)⟩

lemma epf_ratio_nonneg (h : ℕ) : 0 ≤ epfRatio h := by unfold epfRatio;positivity

lemma epf_ratio_gap (h : ℕ) : 1 - epfRatio h = 1 / ((h:ℝ)+1) := by
  rw [epfRatio]
  field_simp
  ring

lemma epf_ratio_lt (h : ℕ) : epfRatio h < 1 := by
  rw [← sub_pos,epf_ratio_gap]
  positivity

lemma epf_ratio_pow (hh : 0 < h) : epfRatio h ^ h ≤ (1:ℝ)/2 := by
  have he : epfRatio h * (1+1/(h:ℝ)) = 1 := by
    unfold epfRatio
    field_simp
  have hp := one_add_mul_le_pow (a:=1/(h:ℝ)) (by linarith [show 0 ≤ 1/(h:ℝ) by positivity]) h
  rw [mul_one_div_cancel (by positivity : (h:ℝ) ≠ 0)] at hp
  have hk := mul_le_mul_of_nonneg_left hp (pow_nonneg (epf_ratio_nonneg h) h)
  rw [← mul_pow,he,one_pow] at hk
  linarith

lemma epf_tilt_fourier (h : ℕ) (x : ZMod M) :
    (epfTilt h (1:ZMod M)).fourier x =
      (∑ i ∈ range h, ((epfRatio h : ℂ)*stdAddChar x)^i) / h := by
  simp only [epLaw.fourier,epfHat,epfTilt,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,div_mul_eq_mul_div,sum_mul,← sum_div]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [apply_ite Complex.ofReal, Complex.ofReal_pow, Complex.ofReal_zero,
    ite_mul, zero_mul,sum_ite_eq,mem_univ,ite_true,smul_mul_assoc,map_nsmul_eq_pow,one_mul,mul_pow]

lemma epf_tilt_num (hh : 0 < h) (x : ZMod M) :
    (1:ℝ)/2 ≤ ‖((epfRatio h : ℂ) * stdAddChar x)^h-1‖ ∧
      ‖((epfRatio h : ℂ) * stdAddChar x)^h-1‖ ≤ 2 := by
  let z := ((epfRatio h : ℂ) * stdAddChar x)^h
  have hz : ‖z‖ ≤ (1:ℝ)/2 := by
    simp only [z,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg (epf_ratio_nonneg h),
      epf_char_norm,mul_one]
    exact epf_ratio_pow hh
  have hu := norm_sub_le z 1
  have hl := norm_sub_le 1 (1-z)
  rw [sub_sub_cancel,norm_one,norm_sub_rev (1:ℂ) z] at hl
  have h' := norm_sub_norm_le (1:ℂ) z
  rw [norm_one,norm_sub_rev] at h'
  rw [norm_one] at hu
  change _ ≤ ‖z-1‖ ∧ ‖z-1‖ ≤ _
  constructor <;> linarith

lemma epf_tilt_den (hh : 0 < h) (x : ZMod M) :
    let T := ‖(epfRatio h : ℂ) * stdAddChar x - 1‖ * h
    epfWt (h/M) x ≤ 4*T ∧ T ≤ 8*epfWt (h/M) x := by
  let z := (epfRatio h : ℂ) * stdAddChar x
  let v := stdAddChar x
  have hv : ‖v‖ = 1 := epf_char_norm _
  have hz : ‖z‖ = epfRatio h := by
    rw [show z = (epfRatio h:ℂ)*v from rfl, norm_mul,hv,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (epf_ratio_nonneg _)]
  have he : ‖v-z‖ = 1 / ((h:ℝ)+1) := by
    change ‖v - (epfRatio h : ℂ) * v‖ = _
    rw [← one_sub_mul,norm_mul,hv,mul_one,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,epf_ratio_gap,Real.norm_of_nonneg (by positivity)]
  have hl := norm_sub_norm_le (1:ℂ) z
  rw [norm_one,hz,norm_sub_rev,epf_ratio_gap] at hl
  have hu : ‖z-1‖ ≤ 1 / ((h:ℝ)+1) + ‖v-1‖ := by
    rw [← he,norm_sub_rev v z]
    simpa only [dist_eq_norm] using dist_triangle z v (1:ℂ)
  have hv' : ‖v-1‖ ≤ 2*‖z-1‖ := by
    have hc : ‖v-1‖ ≤ ‖v-z‖ + ‖z-1‖ := by
      simpa only [dist_eq_norm] using dist_triangle v z (1:ℂ)
    rw [he] at hc
    linarith
  have hb : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hw : (1:ℝ)/2 ≤ 1/((h:ℝ)+1)*h := by field_simp;linarith
  have hw' : 1/((h:ℝ)+1)*h ≤ 1 := by field_simp;linarith
  have hL : 4 * epfLen x / M ≤ ‖v-1‖ := (epf_char_chord x).1
  have hU : ‖v-1‖ ≤ 8 * epfLen x / M := (epf_char_chord x).2
  change epfWt (h/M) x ≤ 4 * (‖z-1‖ * h) ∧ ‖z-1‖ * h ≤ 8*epfWt (h/M) x
  unfold epfWt
  simp only [div_eq_mul_inv] at hL hU ⊢
  constructor
  · linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg h : (0:ℝ) ≤ h),
      mul_le_mul_of_nonneg_right (hL.trans hv') (Nat.cast_nonneg h : (0:ℝ) ≤ h)]
  · linarith [mul_le_mul_of_nonneg_right (hu.trans (add_le_add_right hU _))
      (Nat.cast_nonneg h : (0:ℝ) ≤ h)]

lemma epf_tilt_decay (hh : 0 < h) (x : ZMod M) :
    1/16 ≤ ‖(epfTilt h (1:ZMod M)).fourier x‖ * epfWt (h/M) x ∧
      ‖(epfTilt h (1:ZMod M)).fourier x‖ * epfWt (h/M) x ≤ 8 := by
  let z := (epfRatio h : ℂ) * stdAddChar x
  let p := epfTilt h (1:ZMod M)
  have he : p.fourier x * (z-1) * (h:ℂ) = z^h-1 := by
    have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [show p = epfTilt h (1:ZMod M) from rfl,epf_tilt_fourier,
      div_mul_eq_mul_div,div_mul_cancel₀ _ hn]
    exact geom_sum_mul z h
  have hn := congrArg norm he
  rw [norm_mul,norm_mul,Complex.norm_natCast,mul_assoc] at hn
  obtain ⟨hl,hu⟩ := epf_tilt_num hh x
  obtain ⟨hl',hu'⟩ := epf_tilt_den hh x
  rw [← hn] at hl hu
  constructor
  · linarith [mul_le_mul_of_nonneg_left hu' (norm_nonneg (p.fourier x))]
  · linarith [mul_le_mul_of_nonneg_left hl' (norm_nonneg (p.fourier x))]

lemma epf_tilt_rad (h : ℕ) {x : ZMod M} (hx : 0 < (epfTilt h 1).w x) : epfLen x ≤ h := by
  have hs : ∑ i ∈ range h, (if i • (1:ZMod M)=x then epfRatio h ^ i else 0) ≠ 0 := by
    exact (div_ne_zero_iff.mp hx.ne').1
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hs
  split at he
  · next e =>
      rw [← e,nsmul_eq_mul,mul_one]
      exact (epf_len_cast _).trans (by exact_mod_cast (mem_range.mp hi).le)
  · exact (he rfl).elim

end EPFTilt

section EPFRoot
open Finset ZMod AddChar
open scoped Classical

variable {M : ℕ} [NeZero M] {h J : ℕ}

noncomputable def epfZ (h M : ℕ) [NeZero M] :=
  ∑ x, ‖(epfTilt h (1:ZMod M)).fourier x‖ ^ 4

noncomputable def epfRootLaw (h M : ℕ) [NeZero M] : epLaw (ZMod M) :=
  ⟨fun x => ‖(epfTilt h 1).fourier x‖^4 / epfZ h M,
    fun _ => div_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)⟩

noncomputable def epfRoot (h : ℕ) (x : ZMod M) := (epfRootLaw h M).fourier x

lemma epfZ_upper (hh : 0 < h) (hM : J*h = M) :
    epfZ h M ≤ 8^4 * (4*(J:ℝ)) := by
  have hj : 0 < J := Nat.pos_of_ne_zero (fun e => by simp [e] at hM; exact NeZero.ne M hM.symm)
  have he : (h:ℝ) / M = 1 / (J:ℝ) := by
    rw [← hM,Nat.cast_mul]
    field_simp
  have hi := one_div_pos.mpr (by positivity : 0 < (J:ℝ))
  have hi' : 1/(J:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul];exact_mod_cast hj
  have hs := epf_sum_decay M hi hi' (by norm_num : 2 ≤ 4)
  rw [div_div_eq_mul_div,div_one] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (pow_pos (epf_wt_pos hi.le x) 4),← mul_pow]
  rw [← he]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (epf_wt_pos (by positivity) _).le)
    (epf_tilt_decay hh x).2 _

lemma epfZ_lower (hh : 0 < h) (hM : J*h = M) :
    (J:ℝ) * (1/32)^4 ≤ epfZ h M := by
  have hj : 0 < J := Nat.pos_of_ne_zero (fun e => by simp [e] at hM; exact NeZero.ne M hM.symm)
  have hle : J ≤ M := by rw [← hM]; exact Nat.le_mul_of_pos_right _ hh
  have he : (h:ℝ) / M = 1 / (J:ℝ) := by
    rw [← hM,Nat.cast_mul]
    field_simp
  let F (x : ZMod M) := ‖(epfTilt h (1:ZMod M)).fourier x‖ ^ 4
  let I := (range J).image (fun i : ℕ => (i:ZMod M))
  have hinj : Set.InjOn (fun i : ℕ => (i:ZMod M)) ↑(range J) := by
    intro i hi k hk heq
    have hh := congrArg ZMod.val heq
    rw [val_natCast,val_natCast,Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hle),
      Nat.mod_eq_of_lt ((mem_range.mp hk).trans_le hle)] at hh
    exact hh
  refine le_trans (b:=∑ x ∈ I, F x) ?_ (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => by unfold F; positivity))
  unfold I
  rw [sum_image hinj]
  have hw (i : ℕ) (hi : i ∈ range J) : (1/32:ℝ)^4 ≤ F i := by
    apply pow_le_pow_left₀ (by positivity)
    have h₁ := (epf_tilt_decay hh (i:ZMod M)).1
    have h₂ : epfWt (h/M) (i:ZMod M) ≤ 2 := by
      rw [he]
      refine (epf_wt_bound (by positivity)
        ((epf_len_cast _).trans (show (i:ℝ) ≤ J by exact_mod_cast (mem_range.mp hi).le))).trans ?_
      rw [one_div, inv_mul_cancel₀ (by positivity)]
      norm_num
    linarith [mul_le_mul_of_nonneg_left h₂ (norm_nonneg ((epfTilt h (1:ZMod M)).fourier i))]
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hw

lemma epfZ_pos (h : ℕ) (hh : 0 < h) (M : ℕ) [NeZero M] : 0 < epfZ h M := by
  have hp := (epf_tilt_decay hh (0:ZMod M)).1
  rw [epf_wt_zero,mul_one] at hp
  exact lt_of_lt_of_le (pow_pos ((by norm_num : (0:ℝ) < 1/16).trans_le hp) 4)
    (single_le_sum (f:=fun x : ZMod M => ‖(epfTilt h (1:ZMod M)).fourier x‖^4)
      (fun _ _ => by positivity) (mem_univ _))

lemma epfRootLaw_mass (hh : 0 < h) (M : ℕ) [NeZero M] :
    (epfRootLaw h M).mass = 1 := by
  simp only [epfRootLaw,epLaw.mass,← sum_div]
  exact div_self (epfZ_pos h hh M).ne'

lemma epfRoot_zero (hh : 0 < h) (M : ℕ) [NeZero M] :
    epfRoot h (0:ZMod M) = 1 := by
  rw [epfRoot,epLaw.fourier_zero,epfRootLaw_mass hh,Complex.ofReal_one]

lemma epfRoot_form (h : ℕ) (x : ZMod M) :
    epfRoot h x = ((epfZ h M : ℂ)⁻¹ * M) *
      (((epfTilt h (1:ZMod M)).series 2).square.w (-x):ℂ) := by
  let p := (epfTilt h (1:ZMod M)).series 2
  have he (y : ZMod M) : ((epfRootLaw h M).w y:ℂ) =
      (epfZ h M : ℂ)⁻¹ * p.square.fourier y := by
    rw [epLaw.fourier_square]
    simp only [p,epLaw.fourier_series,norm_pow,epLaw.fourier_neg,RCLike.norm_conj,
      ← pow_mul,epfRootLaw,Complex.ofReal_div,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
    ring
  unfold epfRoot
  rw [epLaw.fourier]
  simp only [he]
  rw [epf_hat_const_mul]
  have hh := epf_hat_hat (fun u => (p.square.w u:ℂ)) (-x)
  rw [neg_neg] at hh
  change _ * epfHat (epfHat (fun u => (p.square.w u:ℂ))) x = _
  rw [hh, mul_assoc]

lemma epfRoot_support {x : ZMod M} (hx : epfRoot h x ≠ 0) : epfLen x ≤ 4*h := by
  rw [epfRoot_form] at hx
  let p := epfTilt h (1:ZMod M)
  have he : 0 < (p.series 2).square.w (-x) := lt_of_le_of_ne ((p.series 2).square.nn _)
    (fun e => (mul_ne_zero_iff.mp hx).2 (by change ((p.series 2).square.w (-x):ℂ) = _; simp [← e]))
  have hp (y : ZMod M) (hy : 0 < (p.series 2).w y) : epfLen y ≤ 2*h := by
    have he : p.series 2 = p.mix p := by
      rw [epLaw.series,epLaw.series,epLaw.series,epLaw.mix_comm p (epfPure _),epfPure_mix]
    rw [he,epLaw.mix_pos] at hy
    obtain ⟨a,b,ha,hb,rfl⟩ := hy
    exact (epf_len_add _ _).trans (by linarith [epf_tilt_rad h ha,epf_tilt_rad h hb])
  rw [epLaw.square,epLaw.mix_pos] at he
  obtain ⟨a,b,ha,hb,hx⟩ := he
  have hc := hp (-b) hb
  rw [epf_len_neg] at hc
  rw [← epf_len_neg x,hx]
  exact (epf_len_add _ _).trans (by linarith [hp _ ha])

end EPFRoot

section EPFEnv
open Finset ZMod
open scoped Classical

variable {M : ℕ} [NeZero M] {h J : ℕ} {U V : ℝ}

noncomputable def epfEnv (U : ℝ) (x : ZMod M) : ℝ :=
  1 / (U * epfWt (1/U) x ^ 4)

lemma epf_env_pos (hU : 0 < U) (x : ZMod M) : 0 < epfEnv U x := by
  have hh := epf_wt_pos (one_div_pos.mpr hU).le x
  unfold epfEnv
  positivity

lemma epf_env_neg (U : ℝ) (x : ZMod M) : epfEnv U (-x) = epfEnv U x := by
  simp [epfEnv,epf_wt_neg]

lemma epf_env_sum (M : ℕ) [NeZero M] (hU : 1 ≤ U) :
    ∑ x : ZMod M, epfEnv U x ≤ 4 := by
  have hu := one_pos.trans_le hU
  have hl := epf_sum_decay M (one_div_pos.mpr hu) ((one_div_le_one_div_of_le one_pos hU).trans
    (by norm_num)) (by norm_num : 2 ≤ 4)
  simp only [epfEnv,div_mul_eq_div_div_swap,← sum_div]
  rw [div_div_eq_mul_div,div_one] at hl
  exact (div_le_iff₀ hu).mpr hl

lemma epf_env_first (M : ℕ) [NeZero M] (hU : 1 ≤ U) :
    ∑ x : ZMod M, epfEnv U x * epfLen x ≤ 4*U := by
  have hu := one_pos.trans_le hU
  have hl := epf_sum_decay M (one_div_pos.mpr hu) ((one_div_le_one_div_of_le one_pos hU).trans
    (by norm_num)) (by norm_num : 2 ≤ 3)
  rw [div_div_eq_mul_div,div_one] at hl
  refine le_trans (sum_le_sum ?_) hl
  intro x _
  have hp := epf_wt_pos (one_div_pos.mpr hu).le x
  rw [epfEnv]
  field_simp
  unfold epfWt
  field_simp
  linarith

lemma epf_env_eq (hU : 0 < U) (x : ZMod M) :
    epfEnv U x = U^3 / (U+epfLen x)^4 := by
  unfold epfEnv epfWt
  field_simp

lemma epf_env_growth (hU : 0 < U) (hV : U ≤ V) (x : ZMod M) :
    epfEnv V x ≤ (V/U)^3 * epfEnv U x := by
  have hv := hU.trans_le hV
  have hx := epf_len_nonneg x
  rw [epf_env_eq hU,epf_env_eq hv,div_pow,div_mul_div_comm,mul_comm (U^3)]
  field_simp
  gcongr

lemma epf_env_far (hU : 0 < U) (hV : 0 < V) {x : ZMod M} (hx : V ≤ epfLen x) :
    epfEnv U x ≤ 16*(U/V)^3*epfEnv V x := by
  have hx' := hV.trans_le hx
  have hp : (V+epfLen x)^4 ≤ (2*(U+epfLen x))^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [mul_pow] at hp
  rw [epf_env_eq hU,epf_env_eq hV,div_pow]
  field_simp
  linarith

lemma epf_root_bounds (hh : 0 < h) (hM : J*h = M) (x : ZMod M) :
    (1/2^30)*epfEnv J x ≤ (epfRootLaw h M).w x ∧
      (epfRootLaw h M).w x ≤ 2^32 * epfEnv J x := by
  have hj : 0 < J := Nat.pos_of_ne_zero (fun e => by simp [e] at hM; exact NeZero.ne M hM.symm)
  have he : (h:ℝ) / M = 1 / (J:ℝ) := by
    rw [← hM,Nat.cast_mul]
    field_simp
  obtain ⟨hl,hu⟩ := epf_tilt_decay hh x
  rw [he] at hl hu
  have hZ := epfZ_pos h hh M
  have hW := epf_wt_pos (by positivity : 0 ≤ 1/(J:ℝ)) x
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 4)
    (Nat.cast_nonneg J : (0:ℝ) ≤ J)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 4)
    (Nat.cast_nonneg J : (0:ℝ) ≤ J)
  simp only [epfRootLaw,epfEnv]
  constructor
  · field_simp
    linarith [epfZ_upper hh hM]
  · field_simp
    linarith [epfZ_lower hh hM]

end EPFEnv

section EPFTail
open Finset ZMod
open scoped Classical

variable {M : ℕ} [NeZero M] {U V C : ℝ} {x y : ZMod M}

lemma epf_env_shift (hU : 0 < U) (x y : ZMod M) :
    epfEnv U x ≤ epfWt (1/U) (x-y) ^ 4 * epfEnv U y := by
  have hh := (one_div_pos.mpr hU).le
  have h₁ := epf_wt_pos hh x
  have h₂ := epf_wt_pos hh y
  have he : epfWt (1/U) y ≤ epfWt (1/U) (x-y) * epfWt (1/U) x := by
    rw [epf_wt_sub_comm _ x y]
    simpa using epf_wt_add hh (y-x) x
  have hk := pow_le_pow_left₀ h₂.le he 4
  rw [mul_pow] at hk
  unfold epfEnv
  field_simp
  rwa [mul_comm]

lemma epf_env_close (hU : 0 < U) (h : epfLen (x-y) ≤ C*U) :
    epfEnv U x ≤ (1+C)^4 * epfEnv U y := by
  have he := epf_wt_bound (one_div_pos.mpr hU).le h
  rw [one_div_mul_eq_div,mul_div_cancel_right₀ _ hU.ne'] at he
  exact (epf_env_shift hU x y).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (epf_wt_pos (one_div_pos.mpr hU).le _).le he _)
      (epf_env_pos hU _).le)

lemma epf_env_half (hU : 0 < U) (h : epfLen y ≤ 2*epfLen x) :
    epfEnv U x ≤ 16 * epfEnv U y := by
  have hx := epf_len_nonneg x
  have hy := epf_len_nonneg y
  have hp : (U+epfLen y)^4 ≤ (2*(U+epfLen x))^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [mul_pow] at hp
  rw [epf_env_eq hU,epf_env_eq hU]
  field_simp
  linarith

lemma epf_env_mul (hU : 0 < U) (hV : 0 < V) (x y : ZMod M) :
    epfEnv U y * epfEnv V (x-y) ≤
      (epfEnv U y + (U/V)^3 * epfEnv V (x-y)) * (256 * epfEnv V x) := by
  have ha := epf_env_pos hU y
  have hb := epf_env_pos hV (x-y)
  have hc := epf_env_pos hV x
  by_cases h : epfEnv V (x-y) ≤ 16 * epfEnv V x
  · exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (by linarith) hb.le (by positivity)
  have hv : V ≤ epfLen y := by
    by_contra! hbad
    have hh : epfLen ((x-y)-x) ≤ 1*V := by simpa [epf_len_neg] using hbad.le
    have hh' := epf_env_close hV hh
    norm_num at hh'
    exact h hh'
  have hy : epfLen x ≤ 2*epfLen y := by
    have hz : ¬ epfLen x ≤ 2 * epfLen (x-y) := fun e => h (epf_env_half hV e)
    have hh : epfLen x ≤ epfLen (x-y) + epfLen y := by
      simpa using epf_len_add (x-y) y
    linarith
  have hk := (epf_env_far hU hV hv).trans
    (mul_le_mul_of_nonneg_left (epf_env_half hV hy) (by positivity))
  rw [add_mul]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine (mul_le_mul_of_nonneg_right hk hb.le).trans (le_of_eq ?_)
  ring

lemma epf_env_convolve (hU : 1 ≤ U) (hV : U ≤ V) (x : ZMod M) :
    ∑ y, epfEnv U y * epfEnv V (x-y) ≤ 2048 * epfEnv V x := by
  have hu := one_pos.trans_le hU
  have hv := hu.trans_le hV
  have hx := epf_env_pos hv x
  have he : ∑ y, epfEnv V (x-y) = ∑ y : ZMod M, epfEnv V y :=
    Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl
  have hk : (U/V)^3 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hv).mpr hV)
  refine (sum_le_sum (s:=univ) (fun y _ => epf_env_mul hu hv x y)).trans ?_
  rw [← sum_mul,sum_add_distrib,← mul_sum,he]
  have hs : (U/V)^3 * ∑ y : ZMod M, epfEnv V y ≤ 4 :=
    (mul_le_mul_of_nonneg_left (epf_env_sum M (hU.trans hV)) (by positivity)).trans
      (by linarith)
  refine (mul_le_mul_of_nonneg_right
    (add_le_add (epf_env_sum M hU) hs) (by positivity)).trans (le_of_eq ?_)
  ring

lemma epf_env_mixpoint (hU : 1 ≤ U) (hV : U ≤ V) (x : ZMod M) :
    ∑ y, epfEnv U y * (1 / epfWt (1/V) (x-y) ^ 4) ≤
      2048 * (1 / epfWt (1/V) x ^ 4) := by
  have hv := (one_pos.trans_le hU).trans_le hV
  have he (z : ZMod M) : 1 / epfWt (1/V) z ^ 4 = epfEnv V z * V := by
    rw [epfEnv,div_mul_eq_div_div_swap,div_mul_cancel₀ _ hv.ne']
  simp only [he,← mul_assoc,← sum_mul]
  exact mul_le_mul_of_nonneg_right (epf_env_convolve hU hV x) hv.le

end EPFTail

section EPFClip
open Finset ZMod AddChar
open scoped Classical

variable {M : ℕ} [NeZero M] {h U J : ℕ}

noncomputable def epfClip (h : ℕ) (x : ZMod M) := epfBump h h 7 (8*h) x
def epfClipLen (h : ℕ) := h+2*(8*h)+1

noncomputable def epfClipA (h M : ℕ) [NeZero M] := (epfGrid h (1:ZMod M)).series 4
noncomputable def epfClipB (h M : ℕ) [NeZero M] :=
  (epfClipA h M).mix ((epfGrid (epfClipLen h) 1).mix
    (epfPure (-(↑(h+8*h):ZMod M))))

lemma epf_clip_one (hh : 0 < h) (hm : epfClipLen h ≤ M) {x : ZMod M}
    (hx : epfLen x ≤ h) : epfClip h x = 1 := by
  apply epfBump_one hh hh hm
  push_cast
  linarith

lemma epf_clip_support {x : ZMod M} (hh : 0 < h) (hx : epfClip h x ≠ 0) :
    epfLen x ≤ 35 * h := by
  have he := epfBump_support hx
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  push_cast at he
  linarith

lemma epf_clip_coeff (h : ℕ) (x : ZMod M) :
    epfCoeff (epfClip h) x = (epfClipLen h/(M:ℂ)) *
      ((epfClipA h M).fourier (-x) * (epfClipB h M).fourier (-x)) := by
  have hp (v t : ZMod M) : (epfPure v).fourier t = stdAddChar (v*t) := by
    simp [epLaw.fourier,epfPure,epfHat,apply_ite Complex.ofReal]
  rw [epfCoeff]
  change epfHat (epfBump h h 7 (8*h)) (-x) / M = _
  rw [epfBump_hat,epfClipB,epLaw.fourier_mix,epLaw.fourier_mix,hp,
    epfClipA,epLaw.fourier_series,epfClipLen]
  ring

lemma epf_clip_mass (hh : 0 < h) (M : ℕ) [NeZero M] :
    (epfClipA h M).mass = 1 ∧ (epfClipB h M).mass = 1 := by
  have he : 0 < epfClipLen h := by unfold epfClipLen;omega
  simp [epfClipA,epfClipB,epLaw.mix_mass,epLaw.series_mass,epfGrid_mass hh,epfGrid_mass he,epfPure_mass]

lemma epf_clip_rad_a (y : ZMod M) (hy : 0 < (epfClipA h M).w y) :
    epfLen y ≤ 4*h := by simpa using epfGrid_series_rad 4 y hy

lemma epf_clip_rad_b (hh : 0 < h) (y : ZMod M) (hy : 0 < (epfClipB h M).w y) :
    epfLen y ≤ 31*h := by
  rw [epfClipB,epLaw.mix_pos] at hy
  obtain ⟨a,b,ha,hb,rfl⟩ := hy
  rw [epLaw.mix_pos] at hb
  obtain ⟨c,d,hc,hd,rfl⟩ := hb
  have h₁ := epf_clip_rad_a a ha
  have h₂ : epfLen c ≤ epfClipLen h := by
    obtain ⟨j,hj,rfl⟩ := epfGrid_pos _ _ hc
    rw [nsmul_eq_mul,mul_one]
    exact (epf_len_cast _).trans (by exact_mod_cast hj.le)
  have h₃ : epfLen d ≤ (↑(h+8*h):ℝ) := by
    simp only [epfPure] at hd
    split at hd
    · next e => rw [e,epf_len_neg];exact epf_len_cast _
    · exact (lt_irrefl _ hd).elim
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  unfold epfClipLen at h₂
  push_cast at h₂ h₃
  exact (epf_len_add _ _).trans (by linarith [epf_len_add c d])

lemma epf_clip_len (hh : 0 < h) (hM : U*h=M) : (epfClipLen h : ℝ) / M ≤ 18 / U := by
  have hu : 0 < U := Nat.pos_of_ne_zero (fun e => by simp [e] at hM; exact NeZero.ne M hM.symm)
  have h' : (epfClipLen h:ℝ) ≤ 18*h := by exact_mod_cast (show epfClipLen h ≤ 18*h by
    unfold epfClipLen;omega)
  rw [← hM,Nat.cast_mul]
  field_simp
  linarith

lemma epf_clip_decay (hh : 0 < h) (hM : U*h=M) (x : ZMod M) :
    ‖(epfClipA h M).fourier (-x)‖ ≤ 16 / epfWt (1/U) x ^ 4 ∧
    ‖(epfClipB h M).fourier (-x)‖ ≤ 16 / epfWt (1/U) x ^ 4 := by
  have hu : 0 < U := Nat.pos_of_ne_zero (fun e => by simp [e] at hM; exact NeZero.ne M hM.symm)
  have he : (h:ℝ)/M = 1 / U := by rw [← hM,Nat.cast_mul];field_simp
  have h₁ : ‖(epfClipA h M).fourier (-x)‖ ≤ 16 / epfWt (1/U) x ^ 4 := by
    rw [le_div_iff₀ (pow_pos (epf_wt_pos (by positivity) x) _)]
    have hh := epfGrid_series_decay hh 4 (1:ZMod M) (-x)
    rw [he,one_mul,epf_wt_neg] at hh
    exact hh.trans (by norm_num)
  refine ⟨h₁,le_trans ?_ h₁⟩
  rw [epfClipB,epLaw.fourier_mix,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  have he' : 0 < epfClipLen h := by unfold epfClipLen;omega
  exact (epLaw.fourier_le _ _).trans (by rw [epLaw.mix_mass,epfGrid_mass he',epfPure_mass,mul_one])

end EPFClip

section EPFClipDiff
open Finset ZMod
open scoped Classical

variable {M : ℕ} [NeZero M] {h U J : ℕ}

lemma epf_clip_bound (hh : 0 < h) (hM : U*h=M) (x : ZMod M) :
    ‖epfCoeff (epfClip h) x‖ ≤ 512 * epfEnv U x := by
  have hu : 0 < U := Nat.pos_of_ne_zero (fun e => by simp [e] at hM; exact NeZero.ne M hM.symm)
  have he := ((epfClipB h M).fourier_le (-x)).trans (epf_clip_mass hh M).2.le
  have hw := epf_wt_pos (by positivity : 0 ≤ 1/(U:ℝ)) x
  rw [epf_clip_coeff,norm_mul,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  refine (mul_le_mul (epf_clip_len hh hM)
    ((mul_le_of_le_one_right (norm_nonneg _) he).trans (epf_clip_decay hh hM x).1)
    (by positivity) (by positivity)).trans ?_
  unfold epfEnv
  field_simp
  norm_num

lemma epf_clip_diff (hh : 0 < h) (hM : U*h=M) (x y : ZMod M) (hy : epfLen y ≤ U) :
    ‖epfCoeff (epfClip h) (x-y) - epfCoeff (epfClip h) x‖ ≤
      2097152 * (epfLen y / U) * epfEnv U x := by
  let A := epfClipA h M
  let B := epfClipB h M
  let u := -(x-y)
  let v := -x
  have hu : 0 < U := Nat.pos_of_ne_zero (fun e => by simp [e] at hM; exact NeZero.ne M hM.symm)
  have hm : (M : ℝ) = U * (h:ℝ) := by exact_mod_cast hM.symm
  have h₁ : ‖A.fourier u - A.fourier v‖ ≤ 32 * (epfLen y / U) := by
    refine (A.fourier_sub_le (by positivity) epf_clip_rad_a u v).trans (le_of_eq ?_)
    rw [show A.mass=1 from (epf_clip_mass hh M).1,show u-v=y from by unfold u v;abel,hm]
    field_simp
    ring
  have h₂ : ‖B.fourier u - B.fourier v‖ ≤ 248 * (epfLen y / U) := by
    refine (B.fourier_sub_le (by positivity) (epf_clip_rad_b hh) u v).trans (le_of_eq ?_)
    rw [show B.mass=1 from (epf_clip_mass hh M).2,show u-v=y from by unfold u v;abel,hm]
    field_simp
    ring
  have hw := epf_wt_pos (by positivity : 0 ≤ 1/(U:ℝ)) x
  have hw' := epf_wt_pos (by positivity : 0 ≤ 1/(U:ℝ)) (x-y)
  have h₃ : ‖A.fourier u‖ ≤ 256 / epfWt (1/U) x ^ 4 := by
    refine (epf_clip_decay hh hM (x-y)).1.trans ?_
    have he : epfWt (1/U) y ≤ 2 := by
      refine (epf_wt_bound (by positivity) hy).trans ?_
      rw [one_div,inv_mul_cancel₀ (by positivity)]
      norm_num
    have h₄ : epfWt (1/U) x ≤ epfWt (1/U) (x-y) * 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left he hw'.le)
      simpa using epf_wt_add (by positivity : 0 ≤ 1/(U:ℝ)) (x-y) y
    have hk := pow_le_pow_left₀ hw.le h₄ 4
    rw [mul_pow] at hk
    field_simp
    linarith
  have h₄ : ‖B.fourier v‖ ≤ 16 / epfWt (1/U) x ^ 4 := (epf_clip_decay hh hM x).2
  have h₅ : ‖A.fourier u * B.fourier u - A.fourier v * B.fourier v‖ ≤
      256 / epfWt (1/U) x ^ 4 * (248 * (epfLen y / U)) +
      (32 * (epfLen y / U)) * (16 / epfWt (1/U) x ^ 4) := by
    have he : A.fourier u * B.fourier u - A.fourier v * B.fourier v =
        A.fourier u * (B.fourier u - B.fourier v) +
        (A.fourier u - A.fourier v) * B.fourier v := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul h₃ h₂ (norm_nonneg _) (by positivity))
      (mul_le_mul h₁ h₄ (norm_nonneg _) ((norm_nonneg _).trans h₁))
  rw [epf_clip_coeff,epf_clip_coeff,← mul_sub,norm_mul,norm_div,Complex.norm_natCast,
    Complex.norm_natCast]
  refine (mul_le_mul (epf_clip_len hh hM) h₅ (norm_nonneg _) (by positivity)).trans ?_
  unfold epfEnv
  have hx := epf_len_nonneg y
  field_simp
  linarith

end EPFClipDiff

section EPFRootCut
open Finset ZMod
open scoped Classical

variable {M : ℕ} [NeZero M] {h j U J : ℕ}

lemma epf_mix_error (p : epLaw (ZMod M)) (hp : p.mass = 1) (W : ZMod M → ℂ) (x : ZMod M) :
    epfCoeff (fun t => (p.fourier t-1)*W t) x =
      ∑ y, (p.w y : ℂ) * (epfCoeff W (x-y) - epfCoeff W x) := by
  have he : epfCoeff (fun t => (p.fourier t-1)*W t) x =
      epfCoeff (fun t => p.fourier t*W t) x - epfCoeff W x := by
    simp only [sub_mul,one_mul,epfCoeff,epf_hat_sub,sub_div]
  have hs : ∑ y, (p.w y:ℂ) = 1 := by
    rw [← Complex.ofReal_sum]
    change (p.mass:ℂ) = 1
    rw [hp,Complex.ofReal_one]
  rw [he,epf_coeff_mul]
  simp only [epLaw.fourier,epf_coeff_hat,mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]

lemma epf_env_clip_far (hj : 0 < j) (hm : J*j=M) (hU : J ≤ U) {y : ZMod M}
    (hy : U ≤ epfLen y) :
    (epfRootLaw j M).w y ≤ 2^36 * (J/(U:ℝ)) * epfEnv U y := by
  have hJ : 0 < J := Nat.pos_of_ne_zero (fun e => by simp [e] at hm; exact NeZero.ne M hm.symm)
  have hu := hJ.trans_le hU
  have hh : (J/(U:ℝ))^3 ≤ J/(U:ℝ) :=
    pow_le_of_le_one (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hU))
      (by decide)
  refine (epf_root_bounds hj hm y).2.trans ?_
  have h := epf_env_far (by positivity : 0 < (J:ℝ)) (by positivity) hy
  have h₁ := epf_env_pos (by positivity : 0 < (U:ℝ)) y
  have hk := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by positivity)) h₁.le)
  exact (mul_le_mul_of_nonneg_left hk (by positivity : (0:ℝ) ≤ 2^32)).trans (le_of_eq (by ring))

lemma epf_clip_mix_aux (hh : 0 < h) (hM : U*h=M)
    (hj : 0 < j) (hm : J*j=M) (hU : J ≤ U) (x y : ZMod M) :
    (epfRootLaw j M).w y * ‖epfCoeff (epfClip h) (x-y) - epfCoeff (epfClip h) x‖ ≤
      (2^53/U * epfEnv U x) * (epfEnv J y * epfLen y) +
      (2^45*(J/(U:ℝ))) * (epfEnv U y * epfEnv U (x-y) + epfEnv U y * epfEnv U x) := by
  have hJ : 0 < J := Nat.pos_of_ne_zero (fun e => by simp [e] at hm; exact NeZero.ne M hm.symm)
  have hu := hJ.trans_le hU
  have hw (t : ZMod M) := epf_env_pos (by positivity : 0 < (U:ℝ)) t
  have h₁ := hw x
  have h₂ := hw y
  have h₃ := hw (x-y)
  have hl := epf_len_nonneg y
  have h₄ := epf_env_pos (by positivity : 0 < (J:ℝ)) y
  rcases le_total (epfLen y) (U:ℝ) with hy|hy
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine (mul_le_mul (epf_root_bounds hj hm y).2 (epf_clip_diff hh hM x y hy)
      (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hc := (norm_sub_le _ _).trans
      (add_le_add (epf_clip_bound hh hM (x-y)) (epf_clip_bound hh hM x))
    refine (mul_le_mul (epf_env_clip_far hj hm hU hy) hc (norm_nonneg _) (by positivity)).trans
      (le_of_eq ?_)
    ring

lemma epf_clip_root (hh : 0 < h) (hM : U*h=M)
    (hj : 0 < j) (hm : J*j=M) (hU : J ≤ U) (x : ZMod M) :
    ‖epfCoeff (fun t => (epfRoot j t - 1)*epfClip h t) x‖ ≤
      2^60 * (J/(U:ℝ)) * epfEnv U x := by
  have hJ : 0 < J := Nat.pos_of_ne_zero (fun e => by simp [e] at hm; exact NeZero.ne M hm.symm)
  have hu := hJ.trans_le hU
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hu' : (1:ℝ) ≤ U := by exact_mod_cast hu
  have hx := epf_env_pos (by positivity : 0 < (U:ℝ)) x
  unfold epfRoot
  rw [epf_mix_error _ (epfRootLaw_mass hj M)]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg ((epfRootLaw j M).nn _)]
  refine (sum_le_sum (s:=univ) (fun y _ => epf_clip_mix_aux hh hM hj hm hU x y)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,← sum_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (epf_env_first M hJ') (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add (epf_env_convolve hu' le_rfl x)
      (mul_le_mul_of_nonneg_right (epf_env_sum M hu') hx.le)) (by positivity))).trans ?_
  field_simp
  norm_num
  <;> positivity

end EPFRootCut

section EPFSmooth
open Finset Filter Topology
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {i j m : ℕ} {f : ℤ → ℝ} {q : ℝ}

lemma epf_profile_growth (hf : epfProfile B p i f) (hq : 1 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (j : ℕ) (s : ℤ),
      f s ≤ C * q^j * (1 + s.natAbs/(2:ℝ)^j) := by
  let a := min q 2
  have ha : 1 < a := lt_min hq one_lt_two
  have haq : a ≤ q := min_le_left _ _
  have hat : a ≤ 2 := min_le_right _ _
  have hap := zero_lt_one.trans ha
  have hqp := zero_lt_one.trans hq
  obtain ⟨C,hC⟩ := hf.2.2.2.1 a ha
  let D := max C 1
  have hd : 1 ≤ D := le_max_right _ _
  have hd' := zero_lt_one.trans_le hd
  refine ⟨2*D, by linarith, fun j s => ?_⟩
  have hh (n : ℕ) (h : s.natAbs < 2^n) : f s ≤ D * a^n :=
    (hC n s h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  by_cases h : s.natAbs < 2^j
  · refine (hh j h).trans ?_
    have he : 1 ≤ 1 + (s.natAbs:ℝ)/(2:ℝ)^j := le_add_of_nonneg_right (by positivity)
    rw [← mul_one (D*a^j)]
    gcongr
    linarith
  have hs : s.natAbs ≠ 0 := by
    intro e
    simpa [e] using h
  let n := Nat.log 2 s.natAbs
  have hn : j ≤ n := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hs).mpr (le_of_not_gt h)
  have he : (2:ℝ)^(n-j) ≤ s.natAbs / (2:ℝ)^j := by
    rw [le_div_iff₀ (by positivity),← pow_add,Nat.sub_add_cancel hn]
    exact_mod_cast Nat.pow_log_le_self 2 hs
  refine (hh (n+1) (Nat.lt_pow_succ_log_self (by decide) _)).trans ?_
  rw [show n+1=j+(n-j)+1 by omega, pow_succ, pow_add]
  calc
    _ ≤ D * (q^j*(s.natAbs/(2:ℝ)^j)*2) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul
        (pow_le_pow_left₀ hap.le haq _) ((pow_le_pow_left₀ hap.le hat _).trans he)
          (by positivity) (by positivity)) hat hap.le (by positivity)) hd'.le
    _ ≤ _ := by nlinarith [mul_pos hd' (pow_pos hqp j)]

abbrev epfG (m : ℕ) := ZMod (2^m)

noncomputable def epfMean (j : ℕ) (F : epfG m → ℝ) :=
  (epfRootLaw (2^(m-(j+6))) (2^m)).E F

noncomputable def epfSm (f : ℤ → ℝ) (j m : ℕ) :=
  if j+6 ≤ m then epfMean (m:=m) j (fun x => f x.valMinAbs) else 0

lemma epf_mean_bounds (h : j+6 ≤ m) (x : epfG m) :
    (1/2^30)*epfEnv (2^(j+6)) x ≤ (epfRootLaw (2^(m-(j+6))) (2^m)).w x ∧
    (epfRootLaw (2^(m-(j+6))) (2^m)).w x ≤ 2^32 * epfEnv (2^(j+6)) x := by
  have he : 2^(j+6)*2^(m-(j+6))=(2:ℕ)^m := by rw [← pow_add,Nat.add_sub_of_le h]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using epf_root_bounds (by positivity) he x

lemma epf_sm_nonneg (hf : ∀ s, 0 ≤ f s) (j m : ℕ) : 0 ≤ epfSm f j m := by
  unfold epfSm
  split
  · exact sum_nonneg fun x _ => mul_nonneg (epLaw.nn _ _) (hf _)
  · exact le_rfl

lemma epf_sm_bound (hf : epfProfile B p i f) (hq : 1 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j m : ℕ, epfSm f j m ≤ C*q^j := by
  obtain ⟨C,hC,h⟩ := epf_profile_growth hf hq
  have hqp := zero_lt_one.trans hq
  have hcp := zero_lt_one.trans_le hC
  refine ⟨2^35*C*q^6, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hC) (one_le_pow₀ hq.le),fun j m => ?_⟩
  unfold epfSm
  split
  case isFalse => positivity
  next hj =>
    let U : ℝ := 2^(j+6)
    have hu : 1 ≤ U := one_le_pow₀ one_le_two
    have hu' := zero_lt_one.trans_le hu
    have he : ∑ x : epfG m, epfEnv U x * (1+epfLen x/U) ≤ 8 := by
      simp only [mul_add,mul_one,← mul_div_assoc,sum_add_distrib,← sum_div]
      have hd := (div_le_iff₀ hu').mpr (epf_env_first (2^m) hu)
      linarith [epf_env_sum (2^m) hu]
    refine le_trans (b:=2^32 * (C*q^(j+6)) * ∑ x : epfG m, epfEnv U x * (1+epfLen x/U)) ?_ ?_
    · rw [mul_sum]
      apply sum_le_sum
      intro x _
      refine (mul_le_mul (epf_mean_bounds hj x).2 (h (j+6) x.valMinAbs)
        (hf.1 _) (mul_nonneg (by positivity) (epf_env_pos hu' x).le)).trans ?_
      change _ * (C * q^(j+6) * (1 + epfLen x/U)) ≤ _
      dsimp [U]
      exact le_of_eq (by ring)
    · refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2^32 * (C*q^(j+6)))).trans ?_
      rw [pow_add]
      exact le_of_eq (by ring)

end EPFSmooth

section EPFMeans
open Finset Filter Topology
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {i j m : ℕ} {f : ℤ → ℝ} {q : ℝ}

lemma epf_lift_int {M : ℕ} [NeZero M] (n : ℤ) (h : 2*n.natAbs < M) :
    (n : ZMod M).valMinAbs = n := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨rfl, by constructor <;> omega⟩

lemma epf_sm_lower (hf : ∀ s, 0 ≤ f s) (s : ℤ) (j : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      (1/2^30)*((2:ℝ)^(j+6))^3/((2:ℝ)^(j+6)+s.natAbs)^4 * f s ≤ epfSm f j m := by
  filter_upwards [eventually_ge_atTop (j+6),eventually_ge_atTop (2*s.natAbs)] with m hj hm
  have he := epf_lift_int s (hm.trans_lt Nat.lt_two_pow_self)
  rw [epfSm,if_pos hj]
  let r := epfRootLaw (2^(m-(j+6))) (2^m)
  have h := single_le_sum (f:=fun x : epfG m => r.w x * f x.valMinAbs)
    (fun x _ => mul_nonneg (r.nn x) (hf _)) (mem_univ (s : epfG m))
  rw [he] at h
  refine le_trans ?_ h
  have hh := (epf_mean_bounds hj (s : epfG m)).1
  rw [epf_env_eq (by positivity),epfLen,he,← mul_div_assoc] at hh
  exact mul_le_mul_of_nonneg_right hh (hf _)

lemma epf_mean_step (h : j+1+6 ≤ m) {F : epfG m → ℝ} (hf : ∀ x, 0 ≤ F x) :
    epfMean (j+1) F ≤ 2^65 * epfMean j F := by
  simp only [epfMean,epLaw.E,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf x)
  have hg := epf_env_growth (by positivity : 0 < (2:ℝ)^(j+6))
    (pow_le_pow_right₀ one_le_two (show j+6 ≤ j+1+6 by omega)) x
  have ee : (2:ℝ)^(j+1+6) / 2^(j+6) = 2 := by
    rw [show j+1+6=j+6+1 by omega,pow_succ',mul_div_cancel_right₀ _ (by positivity)]
  rw [ee] at hg
  linarith [(epf_mean_bounds h x).2,
    (epf_mean_bounds (show j+6 ≤ m by omega) x).1]

lemma epf_sm_compact (hf : epfProfile B p i f) :
    ∃ (A : ℕ → ℝ) (φ : ℕ → ℕ), epfMeans A ∧ StrictMono φ ∧
      ∀ j, Tendsto (fun n => epfSm f j (φ n)) atTop (𝓝 (A j)) := by
  obtain ⟨C,hC,h⟩ := epf_sm_bound hf (by norm_num : (1:ℝ) < 2)
  let Y : ℕ → ℕ → ℝ := fun m j => epfSm f j m
  let S : Set (ℕ → ℝ) := {a | ∀ j : ℕ, a j ∈ Set.Icc (0:ℝ) (C * 2^j)}
  have hc : IsCompact S := isCompact_pi_infinite fun j => isCompact_Icc
  have hm (m) : Y m ∈ S := fun j => ⟨epf_sm_nonneg hf.1 _ _,h j m⟩
  obtain ⟨A,hA,φ,hφ,ht⟩ := hc.tendsto_subseq hm
  have hh (j : ℕ) : Tendsto (fun n => epfSm f j (φ n)) atTop (𝓝 (A j)) :=
    tendsto_pi_nhds.mp ht j
  refine ⟨A,φ,⟨?_,?_,?_⟩,hφ,hh⟩
  · intro j
    obtain ⟨s,hs⟩ := hf.2.2.1
    exact lt_of_lt_of_le (by positivity) (ge_of_tendsto (hh j)
      (hφ.tendsto_atTop.eventually (epf_sm_lower hf.1 s j)))
  · intro q hq
    obtain ⟨D,hD,hd⟩ := epf_sm_bound hf hq
    exact ⟨D,hD,fun j => le_of_tendsto (hh j) (Eventually.of_forall fun n => hd j (φ n))⟩
  · intro j
    apply le_of_tendsto_of_tendsto (hh (j+1)) (tendsto_const_nhds.mul (hh j))
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (j+1+6))] with n hn
    simp only [epfSm,if_pos hn,if_pos (show j+6 ≤ φ n by omega)]
    exact epf_mean_step hn fun x => hf.1 _

end EPFMeans

section EPFPlaces
open Finset
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {i j u v n b : ℕ}

lemma epf_place_iff (hb : epfModel B p) {t : ℕ × ℕ} :
    t ∈ epfPlaces B u v ↔ t.1 ∈ B ∧ 2^u ≤ t.1^t.2 ∧ t.1^t.2 < 2^v := by
  simp only [epfPlaces,mem_filter,mem_product,mem_range]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  have hh := (Nat.pow_le_pow_left (hb.radix _ h.1) t.2).trans_lt h.2.2
  exact Nat.lt_succ_of_lt ((pow_lt_pow_iff_right₀ (by decide : 1 < 2)).mp hh)

lemma epf_place_radix {t : ℕ × ℕ} (ht : t ∈ epfPlaces B u v) : t.1 ∈ B :=
  (mem_product.mp (mem_filter.mp ht).1).1

lemma epf_place_empty (B : Finset ℕ) {u v : ℕ} (h : v ≤ u) : epfPlaces B u v = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  exact ((mem_filter.mp ht).2.2.not_ge ((Nat.pow_le_pow_right (by decide) h).trans
    (mem_filter.mp ht).2.1))

lemma epf_place_split (hb : epfModel B p) (h : i ≤ j) (h' : j ≤ u) :
    epfPlaces B i u = epfPlaces B i j ∪ epfPlaces B j u ∧
      Disjoint (epfPlaces B i j) (epfPlaces B j u) := by
  constructor
  · ext t
    simp only [mem_union,epf_place_iff hb]
    have h₁ : 2^i ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) h
    have h₂ : 2^j ≤ (2:ℕ)^u := Nat.pow_le_pow_right (by decide) h'
    by_cases h : t.1 ∈ B <;> simp [h] <;> omega
  · rw [disjoint_left]
    exact fun _ ht hu => ((mem_filter.mp ht).2.2.not_ge (mem_filter.mp hu).2.1)

lemma epf_place_geom (hb : 2 ≤ b) (n : ℕ) :
    (∑ j ∈ range n, (b-1)*b^j) + 1 = b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_right_comm,ih,pow_succ',← one_add_mul]
    rw [Nat.add_sub_of_le (show 1 ≤ b by omega)]

lemma epf_place_trunc (hb : 2 ≤ b) (n q : ℕ) :
    (∑ j ∈ range n, if b^j < q then (b-1)*b^j else 0) ≤ b*q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    split
    · next hh =>
      have h := epf_place_geom hb (n+1)
      rw [sum_range_succ,pow_succ'] at h
      refine le_trans ?_ (Nat.mul_le_mul_left b hh.le)
      refine le_trans (Nat.add_le_add_right (show (∑ j ∈ range n,
        if b^j < q then (b-1)*b^j else 0) ≤ ∑ j ∈ range n, (b-1)*b^j by
          exact sum_le_sum fun j _ => by split <;> omega) _) ?_
      omega
    · simpa

lemma epf_place_sum (hb : epfModel B p) (u v : ℕ) :
    (∑ t ∈ epfPlaces B u v, (t.1-1)*t.1^t.2) ≤ (∑ b ∈ B, b)*2^v := by
  rw [epfPlaces,sum_filter,sum_product,sum_mul]
  refine sum_le_sum fun b h => le_trans ?_ (epf_place_trunc (hb.radix b h) (v+1) (2^v))
  apply sum_le_sum
  intro j _
  simp only
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact (h₂ h₁.2).elim
  · exact Nat.zero_le _
  · exact le_rfl

lemma epf_value_le (hb : epfModel B p) (w : epfWord (epfPlaces B u v)) :
    epfValue w ≤ (∑ b ∈ B, b)*2^v := by
  refine le_trans ?_ (epf_place_sum hb u v)
  rw [← sum_attach]
  exact sum_le_sum fun t _ => Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (w t).isLt)

lemma epf_prob_nn (hb : epfModel B p) (w : epfWord (epfPlaces B u v)) :
    0 ≤ epfProb p w :=
  prod_nonneg fun t _ => hb.nonneg _ (epf_place_radix t.2) _

lemma epf_prob_one (hb : epfModel B p) (u v : ℕ) :
    ∑ w : epfWord (epfPlaces B u v), epfProb p w = 1 := by
  unfold epfProb
  rw [← Fintype.prod_sum (fun t : epfPlaces B u v => fun i : Fin t.1.1 => p t.1.1 i)]
  apply prod_eq_one
  intro t _
  rw [Fin.sum_univ_eq_sum_range]
  exact hb.mass _ (epf_place_radix t.2)

lemma epf_prob_zero (hb : epfModel B p) (u v : ℕ) :
    ∃ w : epfWord (epfPlaces B u v), epfValue w = 0 ∧ 0 < epfProb p w := by
  let w : epfWord (epfPlaces B u v) := fun t =>
    ⟨0,lt_of_lt_of_le (by decide) (hb.radix _ (epf_place_radix t.2))⟩
  exact ⟨w, by simp [epfValue,w], prod_pos fun t _ => hb.left _ (epf_place_radix t.2)⟩

end EPFPlaces
