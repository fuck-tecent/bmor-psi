import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SplitDefs

/-!
Triangular division by successive approximation. Each column stabilizes after
finitely many steps, with a bound independent of the disk parameter. The
diagonal choice therefore defines a bounded map on the entire Dwork space,
and preserves polynomial dependence on each input monomial.
-/

noncomputable section
namespace Dwork.FKM
open DworkSpace

variable {p : ℕ} [Fact p.Prime] {τ : Type} {T : τ → ℂ_[p]}
    {S : Idx → Prop} {j : Fin 6} {d : ℕ} {L : τ → EndW p}

lemma PolyFam.const_smul {f : τ → W p} (h : PolyFam T f) (c : ℂ_[p]) :
    PolyFam T (fun t => c • f t) := by
  simpa only [Polynomial.eval_C] using h.smul (Polynomial.C c)

lemma PolyOp.apply {f : τ → W p} (h : PolyOp T L) (hf : PolyFam T f) :
    PolyFam T (fun t => L t (f t)) := by
  induction hf with
  | zero => simpa only [map_zero] using (PolyFam.zero (T := T))
  | mk v => exact h v
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik
  | sub _ _ ih ik => simp only [map_sub]; exact ih.sub ik
  | smul a _ ih => simp only [map_smul]; exact ih.smul a

lemma PolyOp.comp {M : τ → EndW p} (h : PolyOp T L) (hm : PolyOp T M) :
    PolyOp T (fun t => (L t).comp (M t)) := fun v => h.apply (hm v)

namespace Division

abbrev wt (p : ℕ) [Fact p.Prime] (v : Idx) := (dworkWeight p 6 (1/6) v).1

lemma mk_norm (v : Idx) : ‖(mk v : W p)‖ = wt p v := by
  rw [mk, norm_monomial, norm_one, one_mul]

lemma sub_le {f g : W p} {b : ℝ} (hf : ‖f‖ ≤ b) (hg : ‖g‖ ≤ b) :
    ‖f - g‖ ≤ b := by
  rw [sub_eq_add_neg]
  exact (DworkSpace.norm_add_le_max _ _).trans (max_le hf (by rwa [norm_neg]))

lemma mk_shift (v : Idx) (j : Fin 6) (d : ℕ) :
    ‖(mk v : W p)‖ ≤ wt p (v + Pi.single j d) := by
  rw [mk_norm]
  unfold wt
  rw [dworkWeight_add, dworkWeight_single]
  apply le_mul_of_one_le_right (dworkWeight p 6 (1/6) v).2.le
  exact Real.one_le_rpow (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by positivity)

def rank (j : Fin 6) (u : Idx) := (∑ i, u i)^2 + u j

lemma rank_lt {u v : Idx} (h : (∑ i, u i) < (∑ i, v i) ∨
    ((∑ i, u i) = (∑ i, v i) ∧ u j < v j)) : rank j u < rank j v := by
  unfold rank
  rcases h with h | ⟨h,hj⟩
  · have he : u j ≤ ∑ i, u i :=
      Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hs := Nat.pow_le_pow_left (show (∑ i, u i) + 1 ≤ ∑ i, v i from h) 2
    rw [add_sq, one_pow, mul_one] at hs
    omega
  · rw [h]
    omega

lemma bound {u : Idx} {f : W p} (h : Lower S j u f) : ‖f‖ ≤ wt p u := by
  induction h with
  | zero => rw [norm_zero]; exact (dworkWeight p 6 (1/6) u).2.le
  | atom w c _ _ hc => rw [norm_smul, mk_norm]; exact hc
  | add _ _ ih ik => exact (DworkSpace.norm_add_le_max _ _).trans (max_le ih ik)
  | sub _ _ ih ik => exact sub_le ih ik

lemma lower_ext {u : Idx} {f : W p} (h : Lower S j u f) {A B : EndW p}
    (he : ∀ w, S w → rank j w < rank j u → A (mk w) = B (mk w)) : A f = B f := by
  induction h with
  | zero => rw [map_zero, map_zero]
  | atom w c hw ht _ => rw [map_smul, map_smul, he w hw (rank_lt ht)]
  | add _ _ ih ik => rw [map_add, map_add, ih, ik]
  | sub _ _ ih ik => rw [map_sub, map_sub, ih, ik]

/-- A choice of pivot coefficients, shared by all parameters. -/
structure Data (S : Idx → Prop) (j : Fin 6) (d : ℕ) (L : τ → EndW p) where
  ofPivot ::
  c : Idx → ℂ_[p]
  unit (v) : S v → ‖c v‖ = 1
  tri (t v) : S v → Lower S j (v + Pi.single j d)
    (L t (mk v) - c v • mk (v + Pi.single j d))

theorem data_exists (h : UniformPivot S j d L) : Nonempty (Data S j d L) := by
  classical
  have hh (v : Idx) : ∃ c : ℂ_[p], S v → ‖c‖ = 1 ∧ ∀ t,
      Lower S j (v + Pi.single j d) (L t (mk v) - c • mk (v + Pi.single j d)) := by
    by_cases hv : S v
    · obtain ⟨c,hc⟩ := h v hv
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun he => (hv he).elim⟩
  choose c hc using hh
  exact ⟨⟨c, fun v hv => (hc v hv).1, fun t v hv => (hc v hv).2 t⟩⟩

namespace Data

variable (D : Data S j d L)

def error (t : τ) (v : Idx) : W p := L t (mk v) - D.c v • mk (v + Pi.single j d)

def PivotAt (S : Idx → Prop) (j : Fin 6) (d : ℕ) (u : Idx) : Prop :=
  ∃ v, S v ∧ u = v + Pi.single j d

open Classical in
def col (t : τ) (A : EndW p) (u : Idx) : W p :=
  if h : PivotAt S j d u then
    (D.c h.choose)⁻¹ • (mk h.choose - A (D.error t h.choose))
  else 0

lemma col_pivot (t : τ) (A : EndW p) (v : Idx) (hv : S v) :
    D.col t A (v + Pi.single j d) = (D.c v)⁻¹ • (mk v - A (D.error t v)) := by
  have h : PivotAt S j d (v + Pi.single j d) := ⟨v,hv,rfl⟩
  have e : v = h.choose := add_right_cancel h.choose_spec.2
  rw [col, dite_eq_left h]
  exact congrArg (fun w => (D.c w)⁻¹ • (mk w - A (D.error t w))) e.symm

lemma col_bound (t : τ) (A : EndW p) (ha : ‖A‖ ≤ 1) (u : Idx) :
    ‖D.col t A u‖ ≤ 1 * wt p u := by
  rw [one_mul]
  by_cases hu : PivotAt S j d u
  · obtain ⟨v,hv,rfl⟩ := hu
    rw [D.col_pivot _ _ _ hv, norm_smul, norm_inv, D.unit v hv, inv_one, one_mul]
    exact sub_le (mk_shift v j d) ((A.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ha).trans (bound (D.tri t v hv))))
  · rw [col, dite_eq_right hu, norm_zero]
    exact (dworkWeight p 6 (1/6) u).2.le

def iter (t : τ) : ℕ → {A : EndW p // ‖A‖ ≤ 1}
  | 0 => ⟨0, by simp⟩
  | n + 1 =>
    let A := iter t n
    ⟨mkCLM (D.col t A.val) 1 zero_le_one (D.col_bound t A.val A.property),
      norm_mkCLM_le (D.col t A.val) 1 zero_le_one (D.col_bound t A.val A.property)⟩

lemma iter_succ (t : τ) (n : ℕ) (u : Idx) :
    (D.iter t (n+1)).val (mk u) = D.col t (D.iter t n).val u := by
  rw [iter, mk, mkCLM_monomial, one_smul]

lemma col_congr (t : τ) (u : Idx) {A B : EndW p}
    (he : ∀ w, S w → rank j w < rank j u → A (mk w) = B (mk w)) :
    D.col t A u = D.col t B u := by
  by_cases hu : PivotAt S j d u
  · obtain ⟨v,hv,rfl⟩ := hu
    have h : A (D.error t v) = B (D.error t v) := lower_ext (D.tri t v hv) he
    rw [D.col_pivot _ _ _ hv, D.col_pivot _ _ _ hv, h]
  · rw [col, col, dite_eq_right hu, dite_eq_right hu]

lemma stable (t : τ) (n m : ℕ) (u : Idx) (hn : rank j u < n) (hm : rank j u < m) :
    (D.iter t n).val (mk u) = (D.iter t m).val (mk u) := by
  induction n generalizing m u with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [D.iter_succ, D.iter_succ]
      exact D.col_congr t u (fun w _ hw => ih m w (by omega) (by omega))

lemma iter_poly (hl : PolyOp T L) (n : ℕ) :
    PolyOp T (fun t => (D.iter t n).val) := by
  induction n with
  | zero =>
    intro v
    change PolyFam T (fun _ => 0)
    exact .zero
  | succ n ih =>
    intro u
    by_cases hu : PivotAt S j d u
    · obtain ⟨v,hv,rfl⟩ := hu
      simp only [iter_succ, D.col_pivot _ _ _ hv]
      have herr : PolyFam T (fun t => D.error t v) :=
        (hl v).sub ((PolyFam.mk _).const_smul _)
      exact ((PolyFam.mk v).sub (ih.apply herr)).const_smul _
    · simp only [iter_succ, col, dite_eq_right hu]
      exact .zero

lemma iter_fixed {P : EndW p} (hP : Proj S P) (t : τ) (n : ℕ) :
    P.comp (D.iter t n).val = (D.iter t n).val := by
  induction n with
  | zero => ext f; change P 0 = 0; exact map_zero _
  | succ n ih =>
    refine clm_eq_of_monomial fun u => ?_
    change P ((D.iter t (n + 1)).val (mk u)) = (D.iter t (n + 1)).val (mk u)
    rw [iter_succ]
    by_cases hu : PivotAt S j d u
    · obtain ⟨v,hv,rfl⟩ := hu
      have hi : P ((D.iter t n).val (D.error t v)) = (D.iter t n).val (D.error t v) :=
        DFunLike.congr_fun ih _
      rw [col_pivot _ _ _ _ hv, map_smul, map_sub, hP.on v hv, hi]
    · rw [col, dite_eq_right hu, map_zero]

def lastCol (t : τ) (u : Idx) := (D.iter t (rank j u + 1)).val (mk u)

lemma lastCol_bound (t : τ) (u : Idx) : ‖D.lastCol t u‖ ≤ 1 * wt p u := by
  let A := D.iter t (rank j u + 1)
  exact (A.val.le_opNorm (mk u)).trans
    (mul_le_mul A.property (mk_norm u).le (norm_nonneg _) zero_le_one)

def quotient (t : τ) : EndW p := mkCLM (D.lastCol t) 1 zero_le_one (D.lastCol_bound t)

lemma quotient_mk (t : τ) (u : Idx) :
    D.quotient t (mk u) = (D.iter t (rank j u + 1)).val (mk u) := by
  rw [quotient, mk, mkCLM_monomial, one_smul]
  rfl

lemma quotient_poly (hl : PolyOp T L) : PolyOp T D.quotient := by
  intro u
  simp only [quotient_mk]
  exact D.iter_poly hl _ u

lemma quotient_fixed {P : EndW p} (hP : Proj S P) (t : τ) :
    P.comp (D.quotient t) = D.quotient t := by
  refine clm_eq_of_monomial fun u => ?_
  change P (D.quotient t (mk u)) = D.quotient t (mk u)
  rw [quotient_mk]
  exact DFunLike.congr_fun (D.iter_fixed hP t (rank j u + 1)) _

lemma quotient_eq (t : τ) (u : Idx) :
    D.quotient t (mk u) = D.col t (D.quotient t) u := by
  rw [quotient_mk, iter_succ]
  apply D.col_congr
  intro w _ hw
  rw [quotient_mk]
  exact D.stable t _ _ _ hw (by omega)

lemma quotient_left (t : τ) (v : Idx) (hv : S v) :
    D.quotient t (L t (mk v)) = mk v := by
  have h := D.quotient_eq t (v + Pi.single j d)
  rw [D.col_pivot _ _ _ hv] at h
  have hc : D.c v ≠ 0 := norm_ne_zero_iff.mp ((D.unit v hv).trans_ne one_ne_zero)
  have he := congrArg (fun f => D.c v • f) h
  rw [smul_inv_smul₀ hc, error, map_sub, map_smul] at he
  exact (sub_left_inj.mp (by
    simpa only [sub_sub_cancel] using
      (congrArg (fun f => mk v - f) he).symm :
    D.quotient t (L t (mk v)) - D.c v • D.quotient t (mk (v + Pi.single j d)) =
    mk v - D.c v • D.quotient t (mk (v + Pi.single j d))))

lemma quotient_normal (t : τ) (u : Idx) (hu : u j < d) :
    D.quotient t (mk u) = 0 := by
  have h : ¬PivotAt S j d u := by
    rintro ⟨v,_,rfl⟩
    simp only [Pi.add_apply, Pi.single_eq_same] at hu
    omega
  rw [D.quotient_eq, col, dite_eq_right h]

end Data
end Division
end Dwork.FKM
