import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Gauge
import Mathlib.Analysis.Normed.Group.Tannery

namespace FullMoment.Germ
open Finset Dwork Filter Topology TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J A : Type} [Fintype I] {r s : Radius}

def residueSum (a : A → K) (m : A → Index I) (v : Index I) (q : ℕ) : K :=
  ∑' j, if ∀ i, q ∣ q - v i + m j i then a j else 0

def collect (a : A → K) (m : A → Index I) (v : Index I) : K :=
  ∑' j, if m j = v then a j else 0

lemma residue_eq {q u v : ℕ} (hu : u < q) (hv : v < q) : q ∣ q - v + u ↔ u = v := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h
    rcases n with _ | (_ | n)
    · simp only [mul_zero] at hn
      omega
    · rw [Nat.mul_succ,Nat.mul_zero] at hn
      omega
    · rw [Nat.mul_succ,Nat.mul_succ] at hn
      omega
  · rintro rfl
    rw [Nat.sub_add_cancel hu.le]

lemma collect_limit (a : A → K) (m : A → Index I) (v : Index I)
    (ha : Summable (fun j => ‖a j‖)) :
    Tendsto (residueSum a m v) atTop (𝓝 (collect a m v)) := by
  unfold residueSum collect
  refine tendsto_tsum_of_dominated_convergence ha (fun j => ?_) (Eventually.of_forall ?_)
  · have h : ∀ᶠ q : ℕ in atTop, ∀ i, m j i < q ∧ v i < q :=
      eventually_all.mpr fun i => (eventually_gt_atTop _).and (eventually_gt_atTop _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with q hq
    have he : (∀ i, q ∣ q - v i + m j i) ↔ m j = v := by
      rw [funext_iff]
      exact forall_congr' fun i => residue_eq (hq i).1 (hq i).2
    simp only [he]
  · intro n j
    split
    · exact le_rfl
    · simp

section Tests
variable {L : Type} [Field L] [Fintype L] [DecidableEq L]
    (u : L →*₀ K) (hu : Function.Injective u)
    {q : ℕ} (hq : Fintype.card L = q + 1) (v : Index I) (hv : ∀ i, v i < q)

include hu hq hv in
lemma test_one (m : Index I) :
    (∑ x : I → L, (∏ i, u (x i) ^ (q - v i)) * mon m (fun i => u (x i))) =
      if ∀ i, q ∣ q - v i + m i then (q:K)^Fintype.card I else 0 := by
  have he (i) : (∑ x : L, u x ^ (q - v i + m i)) =
      if q ∣ q - v i + m i then (q:K) else 0 := by
    rw [geo_sum u hu,ite_eq_right (show q - v i + m i ≠ 0 by have := hv i; omega),
      hq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  simp only [mon, ← prod_mul_distrib, ← pow_add]
  rw [← Fintype.prod_sum (κ := fun _ => L) (f := fun i x => u x ^ (q - v i + m i))]
  simp_rw [he]
  split
  next h => simp [h]
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

include hu hq hv in
lemma test_eval (a : A → K) (m : A → Index I)
    (hs : ∀ x : I → L, Summable (fun j => a j * mon (m j) (fun i => u (x i)))) :
    (∑ x : I → L, (∏ i, u (x i) ^ (q - v i)) *
      ∑' j, a j * mon (m j) (fun i => u (x i))) =
        (q:K)^Fintype.card I * residueSum a m v q := by
  have hh : ∀ x ∈ (univ : Finset (I → L)),
      HasSum (fun j => (∏ i, u (x i) ^ (q - v i)) *
        (a j * mon (m j) (fun i => u (x i)))) ((∏ i, u (x i) ^ (q - v i)) *
          ∑' j, a j * mon (m j) (fun i => u (x i))) :=
    fun x _ => (hs x).hasSum.mul_left _
  rw [← (hasSum_sum hh).tsum_eq, residueSum, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp_rw [mul_left_comm _ (a j), ← mul_sum, test_one u hu hq v hv]
  split <;> ring

end Tests

lemma res_agree (a : A → K) (m : A → Index I) (b : J → K) (w : J → Index I)
    (ha : Summable (fun j => ‖a j‖)) (hb : Summable (fun j => ‖b j‖))
    (he : ∀ x, ClosedPoint x → (∑' j, a j * mon (m j) x) = ∑' j, b j * mon (w j) x)
    (v : Index I) {n : ℕ} (hn : 0 < n) (hv : ∀ i, v i < 3^n-1) :
    residueSum a m v (3^n-1) = residueSum b w v (3^n-1) := by
  have hq : Fintype.card (FF 3 1 n) = (3^n-1) + 1 := by
    rw [card_fqSubfield 3 1 n le_rfl hn, one_mul,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  have hpos : 0 < 3^n-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hn.ne')
  have hc (x : I → FF 3 1 n) : ClosedPoint (fun i => lift 3 1 n (x i)) :=
    fun _ => lift_bound _
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card I)
    (show ((↑(3^n-1 : ℕ)):K) ≠ 0 by exact_mod_cast hpos.ne'))
  rw [← test_eval _ lift_inj hq v hv a m (fun x => Summable.of_norm_bounded ha (fun j => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (mon_bound (hc x) _))),
    ← test_eval _ lift_inj hq v hv b w (fun x => Summable.of_norm_bounded hb (fun j => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (mon_bound (hc x) _)))]
  exact sum_congr rfl fun x _ => by rw [he _ (hc x)]

lemma collect_agree (a : A → K) (m : A → Index I) (b : J → K) (w : J → Index I)
    (ha : Summable (fun j => ‖a j‖)) (hb : Summable (fun j => ‖b j‖))
    (he : ∀ x, ClosedPoint x → (∑' j, a j * mon (m j) x) = ∑' j, b j * mon (w j) x)
    (v : Index I) : collect a m v = collect b w v := by
  have ht : Tendsto (fun n : ℕ => 3^n-1 : ℕ → ℕ) atTop atTop := by
    refine tendsto_atTop_mono (f := id) (fun n => ?_) tendsto_id
    have h := Nat.lt_two_pow_self (n := n)
    have h' := Nat.pow_le_pow_left (by decide : 2 ≤ 3) n
    change n ≤ 3^n-1
    omega
  apply tendsto_nhds_unique ((collect_limit a m v ha).comp ht)
  refine ((collect_limit b w v hb).comp ht).congr' ?_
  have h : ∀ᶠ n : ℕ in atTop, ∀ i, v i < 3^n-1 :=
    eventually_all.mpr fun i => ht.eventually (eventually_gt_atTop _)
  filter_upwards [h,eventually_gt_atTop 0] with n hv hn
  exact (res_agree a m b w ha hb he v hn hv).symm

end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork Filter Topology TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {r : Radius} {Q : ℕ}

omit [Fintype I] in
theorem expansion_sum (e : Expansion 3 I r) : Summable (fun j => ‖e.a j‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ r.hi.le)) e.decay

theorem act_entry (e : Expansion 3 I r) (hQ : 3 ≤ Q) (he : e.fits Q) (s u v : Index I) :
    matrixEntry (e.act s hQ) v u =
      collect e.a (fun j => u + e.m j) (Q • v + s) := by
  let g : Op 3 I r →L[K] K :=
    (WeightedC0.coordCLM (p := 3) (w := rad 3 r) v).comp
      (ContinuousLinearMap.apply K (TSeries 3 I r) (basic 3 r u))
  have hh : HasSum (fun j => g (e.elem s hQ j)) (g (e.act s hQ)) :=
    (e.op_sum s hQ he).hasSum.map g.toLinearMap.toAddMonoidHom g.continuous
  change g (e.act s hQ) = _
  rw [← hh.tsum_eq, collect]
  refine tsum_congr fun j => ?_
  change e.a j * matrixEntry (EvalSum.drop r s (e.m j) hQ) v u = _
  rw [drop_entry]
  split <;> simp

def extension0 (x : I → K) (i : Option I) := i.elim 0 x

def faceA (e : Expansion 3 (Option I) r) (u : Index (Option I)) (j : e.J) : K :=
  if (u + e.m j) none = 0 then e.a j else 0

abbrev rest (u : Index (Option I)) : Index I := fun i => u (some i)

omit [Fintype I] in
theorem faceA_sum (e : Expansion 3 (Option I) r) (u : Index (Option I)) :
    Summable (fun j => ‖faceA e u j‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (expansion_sum e)
  intro j
  unfold faceA
  split <;> simp

theorem faceCollect (e : Expansion 3 (Option I) r) (u v : Index (Option I)) (hv : v none = 0) :
    collect e.a (fun j => u + e.m j) v =
      collect (faceA e u) (fun j => rest (u + e.m j)) (rest v) := by
  unfold collect
  refine tsum_congr fun j => ?_
  have he : u + e.m j = v ↔ (u + e.m j) none = 0 ∧ rest (u + e.m j) = rest v := by
    constructor
    · intro h
      rw [h]
      exact ⟨hv,rfl⟩
    · rintro ⟨h,h'⟩
      funext i
      cases i with
      | none => exact h.trans hv.symm
      | some i => exact congrFun h' i
  simp only [he, faceA]
  split_ifs <;> tauto

theorem shift_eval (e : Expansion 3 I r) (u : Index I) (x : I → K) (hx : ClosedPoint x) :
    (∑' j, e.a j * mon (u + e.m j) x) = mon u x * e.eval x := by
  rw [Expansion.eval, ← (e.eval_sum hx).tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [mon, Pi.add_apply, pow_add, prod_mul_distrib]
  ring

theorem faceEval (e : Expansion 3 (Option I) r) (u : Index (Option I)) (x : I → K)
    (hx : ClosedPoint x) :
    (∑' j, faceA e u j * mon (rest (u + e.m j)) x) =
      mon u (extension0 x) * e.eval (extension0 x) := by
  have h : ClosedPoint (extension0 x) := by
    rintro (_ | i)
    · simp [extension0]
    · exact hx i
  rw [← shift_eval e u _ h]
  refine tsum_congr fun j => ?_
  rw [mon,mon,Fintype.prod_option]
  unfold faceA
  split
  next h => simp [h,extension0,rest]
  next h =>
    rw [show extension0 x none = 0 from rfl, zero_pow h, zero_mul,zero_mul,mul_zero]

end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork Filter Topology TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
variable {I A : Type} [Fintype I] {k : ℕ}

lemma pi_abs_sum (a : Fin k → A → K) (h : ∀ i, Summable (fun j => ‖a i j‖)) :
    Summable (fun j : Fin k → A => ‖∏ i, a i (j i)‖) := by
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => A)
    apply e.summable_iff.mp
    have hf := h 0
    have hg := ih (fun i => a i.succ) (fun i => h i.succ)
    refine (hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr ?_
    rintro ⟨x,y⟩
    simp only [e, Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, norm_mul]

lemma pi_tsum (a : Fin k → A → K) (h : ∀ i, Summable (fun j => ‖a i j‖)) :
    (∑' j : Fin k → A, ∏ i, a i (j i)) = ∏ i, ∑' j, a i j := by
  induction k with
  | zero =>
    rw [tsum_fintype]
    simp
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => A)
    rw [← e.tsum_eq, Fin.prod_univ_succ, ← ih (fun i => a i.succ) (fun i => h i.succ),
      Expansion.smul_aux (h 0).of_norm
        (pi_abs_sum (fun i => a i.succ) (fun i => h i.succ)).of_norm]
    refine tsum_congr ?_
    rintro ⟨x,y⟩
    simp only [e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

def blockExp (m : A → Index I) (j : Fin k → A) : Index (Fin k × I) :=
  fun i => m (j i.1) i.2

abbrev rowOf (u : Index (Fin k × I)) (i : Fin k) : Index I := fun l => u (i,l)

lemma collect_blocks (a : A → K) (m : A → Index I) (u v : Index (Fin k × I))
    (h : Summable (fun j => ‖a j‖)) :
    collect (fun j : Fin k → A => ∏ i, a (j i)) (fun j => u + blockExp m j) v =
      ∏ i, collect a (fun j => rowOf u i + m j) (rowOf v i) := by
  let f (i : Fin k) (j : A) := if rowOf u i + m j = rowOf v i then a j else 0
  have hs (i : Fin k) : Summable (fun j => ‖f i j‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h
    intro j
    unfold f
    split <;> simp
  refine Eq.trans ?_ (pi_tsum f hs)
  unfold collect
  refine tsum_congr fun j => ?_
  have he : u + blockExp m j = v ↔ ∀ i, rowOf u i + m (j i) = rowOf v i := by
    constructor
    · exact fun h i => congrArg (fun a => rowOf a i) h
    · rintro h
      ext ⟨i,l⟩
      exact congrFun (h i) l
  simp only [he]
  split
  next hp => simp [f,hp]
  next hp =>
    obtain ⟨i,hi⟩ := not_forall.mp hp
    exact (prod_eq_zero (mem_univ i) (show f i (j i) = 0 from ite_eq_right hi)).symm

end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork Filter Topology TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {k Q : ℕ} {r s : Radius}

lemma mon_blocks (u : Index (Fin k × I)) (x : Fin k × I → K) :
    mon u x = ∏ i : Fin k, mon (rowOf u i) (fun l => x (i,l)) := by
  rw [mon, Fintype.prod_prod_type]
  rfl

lemma shift_blocks (e : Expansion 3 I r) (u : Index (Fin k × I)) (x : Fin k × I → K)
    (hx : ClosedPoint x) :
    (∑' j : Fin k → e.J, (∏ i, e.a (j i)) * mon (u + blockExp e.m j) x) =
      mon u x * ∏ i : Fin k, e.eval (fun l => x (i,l)) := by
  let f (i : Fin k) (j : e.J) :=
    e.a j * mon (rowOf u i + e.m j) (fun l => x (i,l))
  have hs (i : Fin k) : Summable (fun j => ‖f i j‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (expansion_sum e)
    intro j
    rw [show f i j = _ from rfl, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mon_bound (fun l => hx (i,l)) _)
  have h (i : Fin k) : (∑' j, f i j) =
      mon (rowOf u i) (fun l => x (i,l)) * e.eval (fun l => x (i,l)) :=
    shift_eval e _ _ (fun l => hx (i,l))
  refine Eq.trans ?_ ((pi_tsum f hs).trans ?_)
  · refine tsum_congr fun j => ?_
    rw [mon_blocks, ← prod_mul_distrib]
    rfl
  · simp_rw [h]
    rw [prod_mul_distrib, mon_blocks]

theorem factored_collect (e : Expansion 3 I r) (E : Expansion 3 (Option (Fin k × I)) s)
    (he : ∀ x : Fin k × I → K, ClosedPoint x →
      E.eval (extension0 x) = ∏ i : Fin k, e.eval (fun l => x (i,l)))
    (u v : Index (Option (Fin k × I))) (hu : u none = 0) (hv : v none = 0) :
    collect E.a (fun j => u + E.m j) v =
      ∏ i, collect e.a (fun j => rowOf (rest u) i + e.m j) (rowOf (rest v) i) := by
  rw [faceCollect E _ _ hv, ← collect_blocks _ _ _ _ (expansion_sum e)]
  refine collect_agree _ _ _ _ (faceA_sum E u) (pi_abs_sum _ (fun _ => expansion_sum e)) ?_ _
  intro x hx
  rw [faceEval E u x hx, he x hx, shift_blocks e _ x hx]
  congr 1
  rw [mon,Fintype.prod_option]
  simp [hu,extension0,rest,mon]

theorem factored_entry (e : Expansion 3 I r) (E : Expansion 3 (Option (Fin k × I)) s)
    (hQ : 3 ≤ Q) (hf : e.fits Q) (hF : E.fits Q)
    (he : ∀ x : Fin k × I → K, ClosedPoint x →
      E.eval (extension0 x) = ∏ i : Fin k, e.eval (fun l => x (i,l)))
    (b : Index I) (B u v : Index (Option (Fin k × I)))
    (hB : B none = 0) (hb : ∀ i, rowOf (rest B) i = b)
    (hv : v none = 0) :
    matrixEntry (E.act B hQ) v u = if u none = 0 then
      ∏ i, matrixEntry (e.act b hQ) (rowOf (rest v) i) (rowOf (rest u) i) else 0 := by
  have h : (Q • v + B) none = 0 := by simp [hv,hB]
  rw [act_entry E hQ hF]
  split
  next hu =>
    rw [factored_collect e E he u _ hu h]
    refine prod_congr rfl fun i _ => ?_
    rw [act_entry e hQ hf, ← hb i]
    rfl
  next hu =>
    unfold collect
    have hh (j) : u + E.m j ≠ Q • v + B := by
      intro hx
      have hp := (congrFun hx none).trans h
      simp only [Pi.add_apply, Nat.add_eq_zero_iff] at hp
      exact hu hp.1
    simp only [hh, ite_false]
    simp

end
end FullMoment.Germ
