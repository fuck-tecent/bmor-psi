import Conjectures.Erdos.P1016.RankCounting


/-! The directed-edge eigenvector calculation for the closed-walk lemma in
the forest paper. It includes vertices of degree zero or one. -/

namespace PancyclicPaper

open SimpleGraph Finset Matrix
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (K : Type*) [Field K]

def nextDart : Matrix G.Dart G.Dart K :=
  fun d e ↦ if e.fst = d.snd ∧ e ≠ d.symm then 1 else 0

variable {K}

def outgoing (v : V) : Finset G.Dart := univ.filter fun d ↦ d.fst = v

def dartSum (f : G.Dart → K) (v : V) : K := ∑ d ∈ outgoing G v, f d

def adjacentSum (g : V → K) (v : V) : K := dartSum G (fun d ↦ g d.snd) v

private theorem dst_row (f : G.Dart → K) (d : G.Dart) :
    (nextDart G K).mulVec f d = dartSum G f d.snd - f d.symm := by
  classical
  have he : d.symm ∈ outgoing G d.snd := by simp [outgoing]
  convert (eq_sub_of_add_eq (sum_erase_add (outgoing G d.snd) f he)) using 1
  simp only [Matrix.mulVec, dotProduct, nextDart, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp [outgoing, and_comm]
  rfl

private def liftToDarts (z : K) (g : V → K) (d : G.Dart) : K := z * g d.snd - g d.fst

private theorem dart_eliminate (z : K) (f : G.Dart → K)
    (h : (nextDart G K).mulVec f = z • f) (d : G.Dart) :
    (z^2-1) * f d = liftToDarts G z (dartSum G f) d := by
  have row (e : G.Dart) : dartSum G f e.snd - f e.symm = z * f e := by
    rw [← dst_row]
    exact congrFun h e
  have hf := row d
  have hb := row d.symm
  change dartSum G f d.fst - f d = z * f d.symm at hb
  unfold liftToDarts
  linear_combination -z * hf + hb

private theorem sum_lift (z : K) (g : V → K) (v : V) :
    dartSum G (liftToDarts G z g) v = z * adjacentSum G g v - (G.degree v : K)*g v := by
  have hf : ∑ d ∈ outgoing G v, g d.fst = ∑ _d ∈ outgoing G v, g v :=
    sum_congr rfl fun _ h ↦ congrArg g (mem_filter.mp h).2
  simp only [dartSum, liftToDarts, sum_sub_distrib, ← mul_sum, hf, sum_const, nsmul_eq_mul]
  rw [outgoing, G.dart_fst_fiber_card_eq_degree]
  rfl

/-- The non-backtracking eigenvalue problem away from ±1 is equivalent to
a vertex equation. This is the quadratic pencil in the forest paper. -/
theorem nonbacktracking_eigen_iff (z : K) (hz : z^2 ≠ 1) :
    (∃ f : G.Dart → K, f ≠ 0 ∧ (nextDart G K).mulVec f = z • f) ↔
      ∃ g : V → K, g ≠ 0 ∧ ∀ v, (z^2 - 1 + G.degree v) * g v = z * adjacentSum G g v := by
  have hz' := sub_ne_zero.mpr hz
  constructor
  · rintro ⟨f,hf,h⟩
    let g := dartSum G f
    have rel := dart_eliminate G z f h
    refine ⟨g, ?_, ?_⟩
    · intro hg
      apply hf
      funext d
      have h₀ := rel d
      change (z^2 - 1) * f d = z * g d.snd - g d.fst at h₀
      rw [hg] at h₀
      simpa [hz'] using h₀
    · intro v
      have he : (z^2-1) * g v = dartSum G (liftToDarts G z g) v := by
        unfold dartSum
        exact (mul_sum _ _ _).trans (sum_congr rfl fun d _ ↦ rel d)
      rw [sum_lift] at he
      linear_combination he
  · rintro ⟨g,hg,he⟩
    let f := liftToDarts G z g
    have totals (v : V) : dartSum G f v = (z^2-1) * g v := by
      rw [show f = liftToDarts G z g by rfl, sum_lift]
      linear_combination -(he v)
    refine ⟨f, ?_, ?_⟩
    · intro hf
      apply hg
      funext v
      have h₀ := (totals v).symm
      rw [hf] at h₀
      simpa [dartSum, hz'] using h₀
    · funext d
      rw [dst_row, totals]
      change (z^2-1)*g d.snd - (z*g d.fst - g d.snd) = z*(z*g d.snd-g d.fst)
      ring

end
end PancyclicPaper


/-! The nonreal part of the non-backtracking spectrum on a graph of
maximum degree three, used to bound its contribution to even traces. -/

namespace PancyclicPaper

open Finset SimpleGraph Matrix
open scoped ComplexConjugate
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem adjacentSum_eq_matrix {K : Type*} [Field K] (g : V → K) (v : V) :
    adjacentSum G g v = (G.adjMatrix K).mulVec g v := by
  rw [adjacentSum, dartSum, outgoing, G.dart_fst_fiber,
    sum_image (fun _ _ _ _ h ↦ G.dartOfNeighborSet_injective v h), G.adjMatrix_mulVec_apply]
  change (∑ u : G.neighborSet v, g u.val) = _
  exact Finset.sum_subtype (G.neighborFinset v) (fun i ↦ G.mem_neighborFinset v i) g |>.symm

private theorem normSq_of_quadratic {z : ℂ} {a b c : ℝ} (hz : z.im ≠ 0)
    (h : z^2 * a + c = z * b) : Complex.normSq z * a = c := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [sq, Complex.mul_re, Complex.mul_im] at hr hi
  have hrel : (2 * z.re * a - b) * z.im = 0 := by linarith only [hi]
  have hb := (mul_eq_zero.mp hrel).resolve_right hz
  rw [Complex.normSq_apply]
  linear_combination (norm := ring_nf) -(hr) + z.re * hb

theorem nonreal_eigenvalue_bound (hdeg : ∀ v, G.degree v ≤ 3) {z : ℂ} (hz : z.im ≠ 0)
    (hf : ∃ f : G.Dart → ℂ, f ≠ 0 ∧ (nextDart G ℂ).mulVec f = z • f) :
    Complex.normSq z ≤ 2 := by
  have hzsq : z^2 ≠ 1 := by
    intro he
    rcases sq_eq_one_iff.mp he with ht | ht <;> simp_all
  obtain ⟨g,hg,he⟩ := (nonbacktracking_eigen_iff G z hzsq).mp hf
  let w (v : V) := Complex.normSq (g v)
  let a : ℝ := ∑ v, w v
  let c : ℝ := ∑ v, ((G.degree v : ℝ)-1) * w v
  let form := (star g) ⬝ᵥ ((G.adjMatrix ℂ).mulVec g)
  have him : form.im = 0 := (G.isHermitian_adjMatrix ℂ).im_star_dotProduct_mulVec_self g
  have hform : (form.re : ℂ) = form := Complex.ext rfl (by simpa using him.symm)
  have hmass : 0 < a := by
    obtain ⟨v,hv⟩ : ∃ v, g v ≠ 0 := by
      by_contra! hall
      exact hg (funext hall)
    exact sum_pos' (fun v _ ↦ Complex.normSq_nonneg _) ⟨v,mem_univ _,Complex.normSq_pos.mpr hv⟩
  have hrow (v) : z^2 * (w v : ℂ) + ((G.degree v : ℂ)-1)*(w v : ℂ) =
      z * (conj (g v) * ((G.adjMatrix ℂ).mulVec g) v) := by
    have hnorm : (w v : ℂ) = conj (g v) * g v := by rw [mul_comm, Complex.mul_conj]
    rw [hnorm, ← adjacentSum_eq_matrix]
    linear_combination conj (g v) * he v
  have hpoly : z^2 * (a:ℂ) + c = z * (form.re : ℂ) := by
    rw [hform]
    have hh := sum_congr (s₁ := univ) rfl (fun v _ ↦ hrow v)
    dsimp [a,c,form, dotProduct]
    push_cast
    simpa only [sum_add_distrib, ← mul_sum, Pi.star_apply, Complex.star_def] using hh
  have hc : c ≤ 2 * a := by
    rw [show 2*a = ∑ v, 2 * w v by rw [← mul_sum]]
    refine sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    have hd : (G.degree v : ℝ) ≤ 3 := by exact_mod_cast hdeg v
    linarith
  exact (mul_le_mul_iff_left₀ hmass).mp ((normSq_of_quadratic hz hpoly).le.trans hc)

end
end PancyclicPaper


/-! A positive real eigenvalue of the non-backtracking matrix. The
quadratic form is minimized on a compact sphere to locate a singular
matrix between the average-degree threshold and two. -/

namespace PancyclicPaper

open Finset SimpleGraph Matrix Set
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem singular_between {a b : ℝ} (hab : a ≤ b) (M : ℝ → Matrix V V ℝ)
    (hsym : ∀ t, (M t).IsHermitian)
    (hcont : Continuous (fun u : ℝ × (V → ℝ) ↦ u.2 ⬝ᵥ (M u.1).mulVec u.2))
    (x₀ : V → ℝ) (hnorm : ‖x₀‖ = 1) (hleft : x₀ ⬝ᵥ (M a).mulVec x₀ ≤ 0)
    (hright : (M b).PosSemidef) :
    ∃ t ∈ Icc a b, ∃ g : V → ℝ, g ≠ 0 ∧ (M t).mulVec g = 0 := by
  let S := Metric.sphere (0 : V → ℝ) 1
  let q (t : ℝ) (x : V → ℝ) := x ⬝ᵥ (M t).mulVec x
  let m (t : ℝ) := sInf (q t '' S)
  have hcompact : IsCompact S := isCompact_sphere _ _
  have hx₀ : x₀ ∈ S := by simpa [S, Metric.mem_sphere, dist_zero_right] using hnorm
  have hmin (t : ℝ) : IsLeast (q t '' S) (m t) :=
    (hcompact.image (hcont.comp (continuous_const.prodMk continuous_id))).isLeast_sInf
      ((show S.Nonempty from ⟨x₀,hx₀⟩).image _)
  have hm : Continuous m := hcompact.continuous_sInf hcont
  have hma : m a ≤ 0 := ((hmin a).2 ⟨_,hx₀,rfl⟩).trans hleft
  obtain ⟨y,_,hy⟩ := (hmin b).1
  have hmb : 0 ≤ m b := hy ▸ (by simpa [q] using hright.dotProduct_mulVec_nonneg y)
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc hab hm.continuousOn ⟨hma,hmb⟩
  obtain ⟨g,hg,hgval⟩ := (hmin t).1
  have hg₁ : ‖g‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hg
  have hps : (M t).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg (hsym _) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    let c : ℝ := ‖x‖⁻¹
    have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hx)
    have hs : c • x ∈ S := by
      simp [S, norm_smul, c, (norm_pos_iff.mpr hx).ne']
    have hv := (hmin t).2 ⟨c • x, hs, rfl⟩
    rw [hzero] at hv
    simp only [q, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hv
    simpa using nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hv hc) hc
  refine ⟨t,ht,g,fun h ↦ by simp [h] at hg₁, ?_⟩
  exact hps.dotProduct_mulVec_zero_iff.mp (by simpa [q] using hgval.trans hzero)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def pencil (t : ℝ) : Matrix V V ℝ :=
  diagonal (fun v ↦ t^2 - 1 + G.degree v) - t • G.adjMatrix ℝ

private theorem pencil_row (t : ℝ) (g : V → ℝ) (v : V) :
    (pencil G t).mulVec g v = (t^2-1+G.degree v) * g v - t * adjacentSum G g v := by
  simp [pencil, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, adjacentSum_eq_matrix]

/-- The deficit is three times the vertex count minus the sum of degrees.
Writing the threshold as average degree minus one avoids division by a
graph-dependent edge count. -/
theorem real_eigenvalue_lower [Nonempty V] (hdeg : ∀ v, G.degree v ≤ 3)
    (havg : 1 < (∑ v, (G.degree v : ℝ)) / Fintype.card V - 1) :
    ∃ t ∈ Icc ((∑ v, (G.degree v : ℝ)) / Fintype.card V - 1) 2,
      ∃ f : G.Dart → ℝ, f ≠ 0 ∧ (nextDart G ℝ).mulVec f = t • f := by
  let N : ℝ := Fintype.card V
  let D := ∑ v, (G.degree v : ℝ)
  let a := D / N - 1
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hD : D ≤ 3*N := by
    calc
      _ ≤ ∑ _v : V, (3:ℝ) := sum_le_sum (fun v _ ↦ by exact_mod_cast hdeg v)
      _ = _ := by simp [N, mul_comm]
  have ha : a ≤ 2 := by dsimp [a]; linarith [(div_le_iff₀ hN).mpr hD]
  have hleft : (1 : V → ℝ) ⬝ᵥ (pencil G a).mulVec 1 = 0 := by
    have hc (v : V) : adjacentSum G (1 : V → ℝ) v = G.degree v := by
      simp [adjacentSum, dartSum, outgoing, G.dart_fst_fiber_card_eq_degree]
    simp only [dotProduct, Pi.one_apply, one_mul, pencil_row, hc, mul_one,
      sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    change N * a^2 - N + D - a*D = 0
    dsimp [a]
    field_simp
    ring
  have hright : (pencil G 2).PosSemidef := by
    have he : pencil G 2 = (2:ℝ) • G.lapMatrix ℝ + diagonal (fun v ↦ 3 - (G.degree v : ℝ)) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [pencil, lapMatrix, degMatrix]
        ring
      · simp [pencil, lapMatrix, degMatrix, hij]
    rw [he]
    exact ((G.posSemidef_lapMatrix ℝ).smul (show 0 ≤ (2:ℝ) by norm_num)).add <|
      posSemidef_diagonal_iff.mpr fun v ↦ sub_nonneg.mpr (by exact_mod_cast hdeg v)
  obtain ⟨t,ht,g,hg,he⟩ := singular_between ha (pencil G)
    (fun t ↦ (isHermitian_diagonal _).sub ((G.isHermitian_adjMatrix ℝ).smul (IsSelfAdjoint.all t)))
    (by
      simp only [dotProduct, pencil_row, adjacentSum, dartSum]
      fun_prop) 1 (by simp) hleft.le hright
  have ht' : 1 < t := lt_of_lt_of_le havg ht.1
  refine ⟨t,ht,(nonbacktracking_eigen_iff G t (by nlinarith)).mpr ⟨g,hg,fun v ↦ ?_⟩⟩
  have h := congrFun he v
  rwa [pencil_row, Pi.zero_apply, sub_eq_zero] at h

end
end PancyclicPaper


/-! The even-power trace bound for the directed edges of a subcubic graph.
The spectral mapping theorem is applied to the powered matrix before
summing its roots with their algebraic multiplicities. -/

namespace PancyclicPaper

open Matrix SimpleGraph Finset
noncomputable section

private theorem eigenvector_iff_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ ∃ f : ι → ℂ, f ≠ 0 ∧ A.mulVec f = z • f := by
  rw [← A.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨f,hf⟩ := h.exists_hasEigenvector
    exact ⟨f,hf.2,Module.End.mem_eigenspace_iff.mp hf.1⟩
  · rintro ⟨f,hf,he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector A.toLin' z f from ⟨Module.End.mem_eigenspace_iff.mpr he,hf⟩)

private theorem re_sum_lower (s : Multiset ℂ) (b : ℝ) (h : ∀ z ∈ s, b ≤ z.re) :
    s.card * b ≤ s.sum.re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons_self ..)
    have hs := ih (fun u hu ↦ h u (Multiset.mem_cons_of_mem hu))
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.sum_cons, Complex.add_re]
    linarith

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem nextDart_complex :
    (nextDart G ℝ).map Complex.ofRealHom = nextDart G ℂ := by
  ext d e
  simp [nextDart, apply_ite Complex.ofRealHom]

private theorem real_dart_spectrum {t : ℝ} {f : G.Dart → ℝ}
    (hf : f ≠ 0) (he : (nextDart G ℝ).mulVec f = t • f) :
    (t : ℂ) ∈ spectrum ℂ (nextDart G ℂ) := by
  apply (eigenvector_iff_spectrum _ _).mpr
  refine ⟨Complex.ofRealHom ∘ f, ?_, ?_⟩
  · intro h
    apply hf
    funext d
    exact Complex.ofReal_injective (congrFun h d)
  · funext d
    rw [← nextDart_complex, ← RingHom.map_mulVec, he]
    simp

/-- In a nonempty graph of maximum degree three and average degree above two,
the trace of the non-backtracking matrix to power 2k satisfies the
closed-walk estimate of the forest paper. -/
theorem even_trace_lower [Nonempty V] (hdeg : ∀ v, G.degree v ≤ 3)
    (havg : 1 < (∑ v, (G.degree v : ℝ)) / Fintype.card V - 1) (k : ℕ) :
    ((∑ v, (G.degree v : ℝ)) / Fintype.card V - 1) ^ (2*k) -
      3 * Fintype.card V * (2:ℝ)^k ≤ ((nextDart G ℝ) ^ (2*k)).trace := by
  classical
  let A := nextDart G ℂ
  let m := 2*k
  let a := (∑ v, (G.degree v : ℝ)) / Fintype.card V - 1
  obtain ⟨t,ht,f,hf,he⟩ := real_eigenvalue_lower G hdeg havg
  have htA : (t : ℂ) ∈ spectrum ℂ A := real_dart_spectrum G hf he
  let p := (A^m).charpoly
  have root (z : ℂ) : z ∈ p.roots ↔ z ∈ spectrum ℂ (A^m) :=
    (Polynomial.mem_roots (A^m).charpoly_monic.ne_zero).trans
      (A^m).mem_spectrum_iff_isRoot_charpoly.symm
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem ((root _).mpr (spectrum.pow_mem_pow A m htA))
  have hb (w : ℂ) (hw : w ∈ s) : - (2:ℝ)^k ≤ w.re := by
    have h := (root w).mp (hs ▸ Multiset.mem_cons_of_mem hw)
    rw [spectrum.map_pow_of_nonempty ⟨_,htA⟩ m] at h
    obtain ⟨z,hz,rfl⟩ := h
    change - (2:ℝ)^k ≤ (z^m).re
    by_cases hi : z.im = 0
    · have hr : (z.re : ℂ) = z := Complex.ext rfl (by simpa using hi.symm)
      have hpos : 0 ≤ z.re ^ m := (even_two.mul_right k).pow_nonneg _
      rw [← hr, ← Complex.ofReal_pow, Complex.ofReal_re]
      exact (neg_nonpos.mpr (by positivity)).trans hpos
    · have hn := nonreal_eigenvalue_bound G hdeg hi ((eigenvector_iff_spectrum A z).mp hz)
      have hnorm : ‖z^m‖ ≤ (2:ℝ)^k := by
        rw [norm_pow, show m = 2*k from rfl, pow_mul, ← Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (Complex.normSq_nonneg z) hn _
      exact (neg_le_neg hnorm).trans (abs_le.mp (Complex.abs_re_le_norm _)).1
  have hsnum : s.card ≤ 3 * Fintype.card V := by
    have hc := Polynomial.card_roots' p
    rw [hs, Multiset.card_cons, Matrix.charpoly_natDegree_eq_dim] at hc
    have hd : Fintype.card G.Dart ≤ 3 * Fintype.card V := by
      rw [G.dart_card_eq_sum_degrees]
      simpa [mul_comm] using (sum_le_sum (s := univ) fun v _ ↦ hdeg v)
    omega
  have htrace : ((nextDart G ℝ ^ m).trace : ℂ) = (A^m).trace := by
    change Complex.ofRealHom _ = _
    rw [AddMonoidHom.map_trace, Matrix.map_pow, nextDart_complex]
  have hval := congrArg Complex.re htrace
  rw [Matrix.trace_eq_sum_roots_charpoly (A^m), show (A^m).charpoly.roots = _ from hs,
    Multiset.sum_cons, Complex.add_re, ← Complex.ofReal_pow] at hval
  simp only [Complex.ofReal_re] at hval
  have ht' : a^m ≤ t^m := pow_le_pow_left₀ (le_trans zero_le_one havg.le) ht.1 _
  have hnum : (s.card : ℝ) * (2:ℝ)^k ≤ (3 * Fintype.card V : ℝ) * 2^k := by
    gcongr
    exact_mod_cast hsnum
  have hsum := re_sum_lower s _ hb
  change a^m - _ ≤ _
  linarith

end
end PancyclicPaper


/-! In a graph of large girth, fixing both endpoints determines the short
suffix of a non-backtracking walk. This gives the saving in the local
cycle-weight estimate. -/

namespace PancyclicPaper

open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

def noShortCycle (d : ℕ) : Prop := ∀ v (p : G.Walk v v), p.IsCycle → d < p.length

private theorem small_edges_acyclic {d : ℕ} (hg : noShortCycle G d)
    (E : Finset (Sym2 V)) (h : E.card ≤ d) :
    (G ⊓ fromEdgeSet (E : Set (Sym2 V))).IsAcyclic := by
  intro v c hc
  have hl := hg v (c.mapLe inf_le_left) (hc.mapLe _)
  have hsub : c.edges.toFinset ⊆ E := by
    intro e he
    have hm := c.edges_subset_edgeSet (List.mem_toFinset.mp he)
    have hmem := edgeSet_mono (show G ⊓ fromEdgeSet (E : Set (Sym2 V)) ≤ _ from inf_le_right) hm
    exact (edgeSet_fromEdgeSet _ ▸ hmem).1
  have hh := card_le_card hsub
  rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges] at hh
  simpa using (not_lt_of_ge (hh.trans h) (by simpa using hl))

/-- Two non-backtracking walks with the same endpoints agree if their
combined length is strictly less than the girth. -/
theorem short_walk_unique {d : ℕ} (hg : noShortCycle G d) {u v : V} (p q : G.Walk u v)
    (hp : p.edges.IsChain (· ≠ ·)) (hq : q.edges.IsChain (· ≠ ·))
    (hl : p.length + q.length ≤ d) : p = q := by
  let E := p.edges.toFinset ∪ q.edges.toFinset
  let H := G ⊓ fromEdgeSet (E : Set (Sym2 V))
  have hsize : E.card ≤ d := calc
    _ ≤ p.edges.toFinset.card + q.edges.toFinset.card := card_union_le ..
    _ ≤ p.edges.length + q.edges.length := Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
    _ ≤ _ := by simpa using hl
  have ha := small_edges_acyclic G hg E hsize
  have lift {a b : V} (w : G.Walk a b) (hs : w.edges.toFinset ⊆ E) :
      ∀ e ∈ w.edges, e ∈ H.edgeSet := by
    intro e he
    have hG := w.edges_subset_edgeSet he
    rw [show H.edgeSet = G.edgeSet ∩ ((E : Set (Sym2 V)) \ Sym2.diagSet) by simp [H]]
    exact ⟨hG, hs (List.mem_toFinset.mpr he), G.not_isDiag_of_mem_edgeSet hG⟩
  let p' := p.transfer H (lift p subset_union_left)
  let q' := q.transfer H (lift q subset_union_right)
  have hpe : p'.edges = p.edges := p.edges_transfer _
  have hqe : q'.edges = q.edges := q.edges_transfer _
  have pp : p'.IsPath := (ha.isPath_iff_isChain p').mpr (hpe.symm ▸ hp)
  have qp : q'.IsPath := (ha.isPath_iff_isChain q').mpr (hqe.symm ▸ hq)
  have he := (ha.subsingleton_path u v).allEq (⟨p',pp⟩ : H.Path u v) ⟨q',qp⟩
  apply Walk.edges_injective
  simpa [p',q'] using congrArg (fun t : H.Path u v ↦ t.val.edges) he

variable [Fintype V] [DecidableRel G.Adj]

def reducedWalks (u v : V) (n : ℕ) (pre : List (Sym2 V) := []) : Finset (G.Walk u v) :=
  (G.finsetWalkLength n u v).filter fun p ↦ (pre ++ p.edges).IsChain (· ≠ ·)

@[simp] theorem mem_reducedWalks {u v : V} {n} {pre} {p : G.Walk u v} :
    p ∈ reducedWalks G u v n pre ↔ p.length = n ∧ (pre ++ p.edges).IsChain (· ≠ ·) := by
  simp [reducedWalks, mem_finsetWalkLength_iff]

private def permitted (u : V) (pre : List (Sym2 V)) : Finset (G.neighborSet u) :=
  univ.filter fun z ↦ (pre ++ [s(u, z.val)]).IsChain (· ≠ ·)

private theorem walk_branch {u v : V} (n : ℕ) (pre : List (Sym2 V)) :
    (reducedWalks G u v (n+1) pre).card ≤
      ∑ z ∈ permitted G u pre, (reducedWalks G z.val v n [s(u,z.val)]).card := by
  let kids (z : G.neighborSet u) := (reducedWalks G z.val v n [s(u,z.val)]).map
    ⟨Walk.cons z.property, fun _ _ h ↦ by cases h; rfl⟩
  have cover : reducedWalks G u v (n+1) pre ⊆ (permitted G u pre).biUnion kids := by
    intro p hp
    obtain ⟨hl,hc⟩ := (mem_reducedWalks G).mp hp
    cases p with
    | nil => simp at hl
    | @cons u z v a q =>
      rw [Walk.edges_cons] at hc
      refine mem_biUnion.mpr ⟨⟨z,a⟩, ?_, mem_map.mpr ⟨q,?_,rfl⟩⟩
      · apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        exact (show ((pre ++ [s(u,z)]) ++ q.edges).IsChain (· ≠ ·) by
          simpa using hc).left_of_append
      · exact (mem_reducedWalks G).mpr ⟨by simpa using hl,hc.right_of_append⟩
  exact (card_le_card cover).trans <| (card_biUnion_le.trans_eq (by simp [kids]))

private theorem permitted_single {u x : V} (hx : G.Adj u x) :
    (permitted G u [s(x,u)]).card = G.degree u - 1 := by
  have h : permitted G u [s(x,u)] = univ.erase (⟨x,hx⟩ : G.neighborSet u) := by
    ext y
    simp [permitted, Subtype.ext_iff, hx.ne, eq_comm]
  rw [h, card_erase_of_mem (mem_univ _), card_univ, G.card_neighborSet_eq_degree]

private theorem suffix_count {s : ℕ} (hg : noShortCycle G (2*s))
    (hd : ∀ x, G.degree x ≤ 3) (k : ℕ) {u x : V} (hx : G.Adj u x) (v : V) :
    (reducedWalks G u v (s+k) [s(x,u)]).card ≤ 2^k := by
  induction k generalizing u x with
  | zero =>
    simp only [add_zero, pow_zero]
    apply card_le_one_iff.mpr
    intro p q hp hq
    obtain ⟨hl,hp⟩ := (mem_reducedWalks G).mp hp
    obtain ⟨hl',hq⟩ := (mem_reducedWalks G).mp hq
    exact short_walk_unique G hg p q hp.right_of_append hq.right_of_append (by omega)
  | succ k ih =>
    apply (walk_branch G (s+k) [s(x,u)]).trans
    calc
      _ ≤ ∑ _z ∈ permitted G u [s(x,u)], 2^k := sum_le_sum fun z _ ↦ ih z.property.symm
      _ ≤ 2^(k+1) := by
        simp only [sum_const, nsmul_eq_mul, permitted_single G hx, pow_succ]
        have hu := hd u
        simpa [mul_comm] using Nat.mul_le_mul_right (2^k) (show G.degree u - 1 ≤ 2 by omega)

/-- For length s+k+1 and two prescribed endpoints, the first step has
at most three choices, each further free step at most two. -/
theorem reduced_walk_count {s : ℕ} (hg : noShortCycle G (2*s))
    (hd : ∀ x, G.degree x ≤ 3) (u v : V) (k : ℕ) :
    (reducedWalks G u v (s+k+1)).card ≤ 3 * 2^k := by
  apply (walk_branch G (s+k) []).trans
  calc
    _ ≤ ∑ _z ∈ permitted G u [], 2^k := sum_le_sum fun z _ ↦ suffix_count G hg hd k z.property.symm v
    _ ≤ 3 * 2^k := by simpa [permitted, G.card_neighborSet_eq_degree] using hd u

end
end PancyclicPaper


/-! Counting the two orientations of every cycle through a fixed vertex
gives a uniform bound on the local sum of inverse powers of two. -/

namespace PancyclicPaper

open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def rootedCycle (v : V) (C : Finset (Sym2 V)) : Prop :=
  ∃ p : G.Walk v v, p.IsCycle ∧ p.edges.toFinset = C

omit [Fintype V] [DecidableRel G.Adj] in
theorem root_cycle_at_endpoint {v : V} {C : Finset (Sym2 V)} (hc : isCycleSet G C)
    {e : Sym2 V} (he : e ∈ C) (hv : v ∈ e) : rootedCycle G v C := by
  obtain ⟨u,p,hp,rfl⟩ := hc
  have hs : v ∈ p.support := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact p.fst_mem_support_of_mem_edges (List.mem_toFinset.mp he)
      · exact p.snd_mem_support_of_mem_edges (List.mem_toFinset.mp he)
  refine ⟨p.rotate v hs, hp.rotate hs, ?_⟩
  ext e
  simp only [List.mem_toFinset]
  exact (p.rotate_edges v hs).mem_iff

private theorem two_orientations {v : V} {F : Finset (Finset (Sym2 V))} {n : ℕ}
    (hF : ∀ C ∈ F, rootedCycle G v C ∧ C.card = n) :
    F.card * 2 ≤ (reducedWalks G v v n).card := by
  let W := reducedWalks G v v n
  let edgeSetOf := fun p : G.Walk v v ↦ p.edges.toFinset
  have hf (C) (h : C ∈ F) : 2 ≤ (W.filter (edgeSetOf · = C)).card := by
    obtain ⟨⟨p,hp,rfl⟩,hl⟩ := hF C h
    have hlen : p.length = n := by simpa [List.toFinset_card_of_nodup hp.edges_nodup] using hl
    have hne : p ≠ p.reverse := fun eq ↦ hp.snd_ne_penultimate (by simpa using congrArg Walk.snd eq)
    have hpW : p ∈ W := (mem_reducedWalks G).mpr ⟨hlen,hp.edges_nodup.isChain⟩
    have hrW : p.reverse ∈ W := (mem_reducedWalks G).mpr
      ⟨by simpa using hlen, hp.reverse.edges_nodup.isChain⟩
    have sub : {p, p.reverse} ⊆ W.filter (edgeSetOf · = p.edges.toFinset) := by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact mem_filter.mpr ⟨hpW,rfl⟩
      · obtain rfl := mem_singleton.mp hq
        exact mem_filter.mpr ⟨hrW,by simp [edgeSetOf, Walk.edges_reverse]⟩
    simpa [hne] using card_le_card sub
  calc
    _ = ∑ _C ∈ F, 2 := by simp
    _ ≤ _ := sum_le_sum hf
    _ = _ := sum_card_fiberwise_eq_card_filter W F edgeSetOf
    _ ≤ _ := card_filter_le ..

def cycleWeight {V : Type*} (C : Finset (Sym2 V)) : ℝ := 1 / (2:ℝ)^C.card

/-- The cycles of length at most L through one vertex of a subcubic graph
of girth above 2s have total weight at most L/2^s. -/
theorem local_cycle_weight {s L : ℕ} (hg : noShortCycle G (2*s)) (hd : ∀ v, G.degree v ≤ 3)
    (v : V) (F : Finset (Finset (Sym2 V)))
    (hF : ∀ C ∈ F, rootedCycle G v C ∧ C.card ≤ L) :
    ∑ C ∈ F, cycleWeight C ≤ L / (2:ℝ)^s := by
  have hlen (C) (h : C ∈ F) : 2*s < C.card := by
    obtain ⟨p,hp,rfl⟩ := (hF C h).1
    simpa [List.toFinset_card_of_nodup hp.edges_nodup] using hg v p hp
  have hper (n : ℕ) : ∑ C ∈ F.filter (·.card = n), cycleWeight C ≤ 1 / (2:ℝ)^s := by
    let T := F.filter (·.card = n)
    by_cases hempty : T = ∅
    · change ∑ C ∈ T, _ ≤ _
      rw [hempty, sum_empty]
      positivity
    obtain ⟨C,hC⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hn := (mem_filter.mp hC).2
    have hgt := hlen C (mem_filter.mp hC).1
    obtain ⟨k,hk⟩ : ∃ k, n = s+k+1 := ⟨n-s-1, by omega⟩
    have hsize := two_orientations G (F := T) (n := n) (v := v)
      (fun C h ↦ ⟨(hF C (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
    have cnt := hsize.trans (hk ▸ reduced_walk_count G hg hd v v k)
    have hc : (T.card : ℝ)*2 ≤ 3*(2:ℝ)^k := by exact_mod_cast cnt
    have heq : ∑ C ∈ T, cycleWeight C = T.card / (2:ℝ)^n := by
      rw [div_eq_mul_one_div, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun C h ↦ by simp only [cycleWeight, (mem_filter.mp h).2]
    change ∑ C ∈ T, _ ≤ _
    rw [heq,hk, pow_succ, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ (2:ℝ)^s by positivity)
      (show 0 ≤ 2*(2:ℝ)^k - T.card by linarith [show 0 ≤ (2:ℝ)^k by positivity])]
  have hmap : (F : Set (Finset (Sym2 V))).MapsTo Finset.card (Icc 1 L) := fun C h ↦
    mem_Icc.mpr ⟨by have := hlen C h; omega, (hF C h).2⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  apply (sum_le_sum fun n _ ↦ hper n).trans_eq
  simp [Nat.card_Icc, div_eq_mul_inv]

end
end PancyclicPaper


/-! An entry of the positive powers of the non-backtracking matrix counts
ordinary graph walks with fixed first and last directed edges. On its
diagonal this enforces the condition across the closing step as well. -/

namespace PancyclicPaper

open SimpleGraph Finset Matrix
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def dartMiddle (d e : G.Dart) (n : ℕ) : Finset (G.Walk d.snd e.fst) :=
  (G.finsetWalkLength n d.snd e.fst).filter fun p ↦
    (d.edge :: (p.edges ++ [e.edge])).IsChain (· ≠ ·)

@[simp] theorem mem_dartMiddle {d e : G.Dart} {p : G.Walk d.snd e.fst} {n} :
    p ∈ dartMiddle G d e n ↔ p.length = n ∧
      (d.edge :: (p.edges ++ [e.edge])).IsChain (· ≠ ·) := by
  simp [dartMiddle, mem_finsetWalkLength_iff]

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
private theorem edge_test {d e : G.Dart} (h : e.fst = d.snd) :
    d.edge ≠ e.edge ↔ e ≠ d.symm := by
  have hne : d ≠ e := fun he ↦ d.fst_ne_snd ((congrArg (fun a : G.Dart ↦ a.fst) he).trans h)
  simp only [ne_eq, dart_edge_eq_iff, hne, false_or]
  constructor
  · rintro hn rfl
    exact hn (by simp)
  · intro hn he
    exact hn (by simp [he])

private def nextNeighbors (d : G.Dart) : Finset (G.neighborSet d.snd) :=
  univ.filter fun z ↦ d.edge ≠ s(d.snd,z.val)

private theorem row_next_neighbors (d : G.Dart) (F : G.Dart → ℝ) :
    ∑ e, nextDart G ℝ d e * F e =
      ∑ z ∈ nextNeighbors G d, F (G.dartOfNeighborSet d.snd z) := by
  have heq : univ.filter (fun e : G.Dart ↦ e.fst = d.snd ∧ e ≠ d.symm) =
      (nextNeighbors G d).image (G.dartOfNeighborSet d.snd) := by
    ext e
    constructor
    · intro h
      obtain ⟨ht,hn⟩ := (mem_filter.mp h).2
      let z : G.neighborSet d.snd := ⟨e.snd, ht ▸ e.adj⟩
      have he : G.dartOfNeighborSet d.snd z = e := Dart.ext _ _ (Prod.ext ht.symm rfl)
      apply mem_image.mpr
      exact ⟨z,mem_filter.mpr ⟨mem_univ _,show d.edge ≠ (G.dartOfNeighborSet d.snd z).edge by
        rw [he]; exact (edge_test G ht).mpr hn⟩,he⟩
    · rintro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,rfl,(edge_test G rfl).mp (mem_filter.mp hz).2⟩
  simp only [nextDart, ite_mul, one_mul, zero_mul, ← sum_filter, heq]
  exact sum_image fun _ _ _ _ h ↦ G.dartOfNeighborSet_injective _ h

private theorem middle_succ (d e : G.Dart) (n : ℕ) :
    (dartMiddle G d e (n+1)).card =
      ∑ z ∈ nextNeighbors G d, (dartMiddle G (G.dartOfNeighborSet d.snd z) e n).card := by
  let kids (z : G.neighborSet d.snd) := (dartMiddle G (G.dartOfNeighborSet d.snd z) e n).map
    ⟨Walk.cons z.prop, fun _ _ h ↦ by cases h; rfl⟩
  have cover : dartMiddle G d e (n+1) = (nextNeighbors G d).biUnion kids := by
    ext p
    constructor
    · intro h
      obtain ⟨hl,hc⟩ := (mem_dartMiddle G).mp h
      have hw := mem_finsetWalkLength_iff.mpr hl
      rw [finsetWalkLength] at hw
      obtain ⟨z,_,hz⟩ := mem_biUnion.mp hw
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hz
      change (d.edge :: (s(d.snd,z.val) :: q.edges ++ [e.edge])).IsChain (· ≠ ·) at hc
      obtain ⟨hn,hc⟩ := List.isChain_cons_cons.mp hc
      refine mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hn⟩, mem_map.mpr ⟨q,?_,rfl⟩⟩
      exact (mem_dartMiddle G).mpr ⟨mem_finsetWalkLength_iff.mp hq,hc⟩
    · intro h
      obtain ⟨z,hz,h⟩ := mem_biUnion.mp h
      obtain ⟨q,hq,rfl⟩ := mem_map.mp h
      obtain ⟨hl,hc⟩ := (mem_dartMiddle G).mp hq
      apply (mem_dartMiddle G).mpr
      exact ⟨congrArg Nat.succ hl,
        List.isChain_cons_cons.mpr ⟨(mem_filter.mp hz).2, hc⟩⟩
  have dis : (nextNeighbors G d : Set (G.neighborSet d.snd)).PairwiseDisjoint kids := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,_,ha⟩ := mem_map.mp hp
    obtain ⟨b,_,hb⟩ := mem_map.mp hq
    have h : (Walk.cons x.prop a).snd = (Walk.cons y.prop b).snd := congrArg Walk.snd (ha.trans hb.symm)
    exact hxy (Subtype.ext ((Walk.snd_cons a x.prop).symm.trans (h.trans (Walk.snd_cons b y.prop))))
  rw [cover, card_biUnion dis]
  exact sum_congr rfl fun _ _ ↦ card_map ..

theorem dart_matrix_count (d e : G.Dart) (n : ℕ) :
    (nextDart G ℝ ^ (n+1)) d e = (dartMiddle G d e n).card := by
  induction n generalizing d with
  | zero =>
    rcases d with ⟨⟨i,j⟩,hij⟩
    rcases e with ⟨⟨k,l⟩,hkl⟩
    by_cases h : j = k
    · subst k
      by_cases h' : i = l
      · subst l
        simp [nextDart, dartMiddle, finsetWalkLength, filter_singleton, Sym2.eq_swap]
      · simp [nextDart, dartMiddle, finsetWalkLength, filter_singleton, Dart.ext_iff,
          h',Ne.symm h',hij.ne]
    · simp [nextDart, dartMiddle, finsetWalkLength, h, Ne.symm h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, row_next_neighbors, middle_succ, Nat.cast_sum]
    exact sum_congr rfl fun z _ ↦ ih _

def closedWalkCount (n : ℕ) : ℕ := ∑ d : G.Dart, (dartMiddle G d d n).card

/-- Index n records the middle part, so a closed walk here has n+1 edges. -/
theorem trace_eq_closed_walk_count (n : ℕ) :
    (nextDart G ℝ ^ (n+1)).trace = closedWalkCount G n := by
  simp [closedWalkCount, Matrix.trace, Matrix.diag, dart_matrix_count]

end
end PancyclicPaper


/-! Removing a contiguous simple cycle from a closed non-backtracking
walk. The complementary closed walk is reduced at the original base
vertex. Its two ends at the removal site need not satisfy this condition. -/

namespace PancyclicPaper

open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

theorem reduced_closed_long {v : V} {d : ℕ} (hg : noShortCycle G d) {p : G.Walk v v}
    (hn : ¬p.Nil) (hr : p.edges.IsChain (· ≠ ·)) : d < p.length := by
  by_contra! h
  have he := short_walk_unique G hg p Walk.nil hr (by simp) (by simpa using h)
  exact hn (Walk.eq_nil_iff_nil.mp he)

private theorem has_cycle_piece {u v : V} (p : G.Walk u v)
    (hr : p.edges.IsChain (· ≠ ·)) (hn : ¬p.IsPath) :
    ∃ (w : V) (a : G.Walk u w) (c : G.Walk w w) (b : G.Walk w v),
      c.IsCycle ∧ p = a.append (c.append b) := by
  induction p with
  | nil => exact False.elim (hn (by simp))
  | @cons u x v h q ih =>
    by_cases hq : q.IsPath
    · have hx : u ∈ q.support := by
        by_contra hnot
        exact hn (hq.cons hnot)
      let t := q.takeUntil u hx
      let b := q.dropUntil u hx
      let c := Walk.cons h t
      have he : c.append b = Walk.cons h q := by simp [c,t,b,q.take_spec hx]
      have hc : c.edges.IsChain (· ≠ ·) := by
        rw [← he, Walk.edges_append] at hr
        exact hr.left_of_append
      have hthree : 3 ≤ c.length := reduced_closed_long G
        (d := 2) (fun _ _ h ↦ h.three_le_length) Walk.not_nil_cons hc
      have hcyc : c.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨by simpa [c,t,Walk.tail_cons] using hq.takeUntil hx, hthree⟩
      exact ⟨u,.nil,c,b,hcyc,he.symm⟩
    · obtain ⟨w,a,c,b,hc,he⟩ := ih (List.isChain_cons.mp hr).2 hq
      exact ⟨w,.cons h a,c,b,hc,congrArg (Walk.cons h) he⟩

variable [Fintype V] [DecidableRel G.Adj]

/-- Each non-simple walk counted by the trace is a rotation of a rooted
simple cycle followed by a shorter, nonempty closed walk. Both walks
retain their original directed edges, which recovers the original walk
from the pair and a rotation offset. -/
theorem split_closed_walk {d : G.Dart} {n : ℕ} {p : G.Walk d.snd d.fst}
    (hp : p ∈ dartMiddle G d d n) (hn : ¬(Walk.cons d.adj p).IsCycle) :
    ∃ (v : V) (c r : G.Walk v v), c.IsCycle ∧ ¬r.Nil ∧ r.edges.IsChain (· ≠ ·) ∧
      c.length + r.length = n+1 ∧
      ∃ j < n+1, (c.darts ++ r.darts).rotate j = (Walk.cons d.adj p).darts := by
  let w := Walk.cons d.adj p
  obtain ⟨hlen,hc⟩ := (mem_dartMiddle G).mp hp
  have hborder : (w.edges ++ [d.edge]).IsChain (· ≠ ·) := hc
  have hchain := hborder.left_of_append
  have hdouble : (w.edges ++ w.edges).IsChain (· ≠ ·) := by
    apply hchain.append hchain
    intro x hx y hy
    have hy' : d.edge = y := by simpa [w,Walk.edges_cons] using hy
    exact (List.isChain_append.mp hborder).2.2 x hx y (by simp [hy'])
  have hlen' : 3 ≤ w.length := reduced_closed_long G
    (d := 2) (fun _ _ h ↦ h.three_le_length) Walk.not_nil_cons hchain
  have hnp : ¬p.IsPath := fun h ↦ hn <| Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [Walk.tail_cons] using h, hlen'⟩
  obtain ⟨v,a,c,b,hcyc,he⟩ := has_cycle_piece G p (List.isChain_cons.mp hchain).2 hnp
  let a' := Walk.cons d.adj a
  let r := b.append a'
  have hw : w = a'.append (c.append b) := congrArg (Walk.cons d.adj) he
  have hrn : ¬r.Nil := fun h ↦ Walk.not_nil_cons (Walk.nil_append_iff.mp h).2
  have hrc : r.edges.IsChain (· ≠ ·) := by
    rw [hw] at hdouble
    have regroup : ((a'.edges ++ c.edges) ++ ((b.edges ++ a'.edges) ++ (c.edges ++ b.edges))).IsChain
        (· ≠ ·) := by simpa only [Walk.edges_append, List.append_assoc] using hdouble
    exact (Walk.edges_append b a' ▸ regroup.right_of_append.left_of_append)
  have hlw : w.length = n+1 := congrArg Nat.succ hlen
  have hl : c.length + r.length = n+1 := by
    rw [hw, Walk.length_append, Walk.length_append] at hlw
    simp only [r, Walk.length_append]
    omega
  let j := c.length + b.length
  have hj : j < n+1 := by
    rw [hw, Walk.length_append, Walk.length_append] at hlw
    have hpos : 0 < a'.length := Nat.zero_lt_succ _
    dsimp [j]
    omega
  refine ⟨v,c,r,hcyc,hrn,hrc,hl,j,hj,?_⟩
  change _ = w.darts
  rw [hw]
  simp only [r, Walk.darts_append, ← List.append_assoc]
  have heq := List.rotate_append_length_eq (c.darts ++ b.darts) a'.darts
  simpa only [j, List.length_append, Walk.length_darts, List.append_assoc] using heq

end
end PancyclicPaper


/-! Directed, rooted representatives of an undirected cycle. Once its
initial dart is specified, the simple path back to the root is determined
by the remaining edge set. -/

namespace PancyclicPaper

open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

omit [DecidableEq V] in
private theorem path_edges_determine {u v : V} (p q : G.Walk u v) (hp : p.IsPath)
    (hq : q.IsPath) (hs : p.edgeSet ⊆ q.edgeSet) : p = q := by
  induction p with
  | nil => exact (Walk.isPath_iff_nil.mp hq).eq_nil.symm
  | @cons u w v h p ih =>
    cases q with
    | nil =>
      exact False.elim (by simpa using hs (show s(u,w) ∈ (Walk.cons h p).edgeSet by simp))
    | @cons _ y _ h' q =>
      have hm := hs (show s(u,w) ∈ (Walk.cons h p).edgeSet by simp)
      have he := hq.eq_snd_of_mem_edges hm
      have hwy : w = y := he.trans (Walk.snd_cons q h')
      subst y
      apply congrArg (Walk.cons h)
      refine ih q (Walk.cons_isPath_iff .. |>.mp hp).1 (Walk.cons_isPath_iff .. |>.mp hq).1 ?_
      intro e he
      have hne : e ≠ s(u,w) := by
        rintro rfl
        exact hp.edges_nodup.notMem he
      exact ((List.mem_cons.mp (hs (List.mem_cons_of_mem _ he))).resolve_left hne)

private theorem cycle_start_unique {v : V} (p q : G.Walk v v) (hp : p.IsCycle) (hq : q.IsCycle)
    (h : p.snd = q.snd) (he : p.edges.toFinset = q.edges.toFinset) : p = q := by
  have tail_eq {x y : V} (a b : G.Walk x y) (hxy : G.Adj y x)
      (ha : (Walk.cons hxy a).IsCycle) (hb : (Walk.cons hxy b).IsCycle)
      (heq : (Walk.cons hxy a).edges.toFinset = (Walk.cons hxy b).edges.toFinset) : a = b := by
    apply path_edges_determine G a b (a.cons_isCycle_iff hxy |>.mp ha).1 (b.cons_isCycle_iff hxy |>.mp hb).1
    intro e hmem
    have hn : e ≠ s(y,x) := fun h ↦ (a.cons_isCycle_iff hxy |>.mp ha).2 (h ▸ hmem)
    have hm := heq ▸ (List.mem_toFinset.mpr (List.mem_cons_of_mem (s(y,x)) hmem) :
      e ∈ (Walk.cons hxy a).edges.toFinset)
    exact (List.mem_cons.mp (List.mem_toFinset.mp hm)).resolve_left hn
  cases p with
  | nil => simp at hp
  | cons ha a =>
    cases q with
    | nil => simp at hq
    | cons hb b =>
      rw [Walk.snd_cons,Walk.snd_cons] at h
      subst_vars
      exact congrArg (Walk.cons ha) (tail_eq a b ha hp hq he)

variable [Fintype V] [DecidableRel G.Adj]

def cycleStarts (C : Finset (Sym2 V)) : Finset (Σ v, G.Walk v v) :=
  univ.sigma fun v ↦ (G.finsetWalkLength C.card v v).filter fun p ↦
    p.IsCycle ∧ p.edges.toFinset = C

@[simp] theorem mem_cycleStarts {C : Finset (Sym2 V)} {v : V} {p : G.Walk v v} :
    (⟨v,p⟩ : Σ x, G.Walk x x) ∈ cycleStarts G C ↔ p.IsCycle ∧ p.edges.toFinset = C := by
  simp only [cycleStarts, mem_sigma, mem_univ, mem_filter, mem_finsetWalkLength_iff, true_and]
  exact ⟨And.right, fun h ↦ ⟨by simp [← h.2,List.toFinset_card_of_nodup h.1.edges_nodup],h⟩⟩

/-- At most two orientations for each possible initial edge of the cycle.
The count includes all possible starting vertices. -/
theorem card_cycle_starts (C : Finset (Sym2 V)) :
    (cycleStarts G C).card ≤ 2 * C.card := by
  let D := univ.filter fun d : G.Dart ↦ d.edge ∈ C
  let code (a : cycleStarts G C) : G.Dart :=
    ⟨(a.val.1,a.val.2.snd),Walk.adj_snd ((mem_cycleStarts G).mp a.prop).1.not_nil⟩
  have inside (a : cycleStarts G C) : code a ∈ D := by
    obtain ⟨hp,he⟩ := (mem_cycleStarts G).mp a.prop
    exact mem_filter.mpr ⟨mem_univ _, he ▸ List.mem_toFinset.mpr (a.val.2.mk_start_snd_mem_edges hp.not_nil)⟩
  have inj : Function.Injective code := by
    rintro ⟨⟨u,p⟩,hp⟩ ⟨⟨v,q⟩,hq⟩ hh
    have hv : u = v := congrArg (fun d : G.Dart ↦ d.fst) hh
    subst v
    obtain ⟨hp,he⟩ := (mem_cycleStarts G).mp hp
    obtain ⟨hq,he'⟩ := (mem_cycleStarts G).mp hq
    have heq := cycle_start_unique G p q hp hq (congrArg (fun d : G.Dart ↦ d.snd) hh) (he.trans he'.symm)
    cases heq
    rfl
  apply (card_le_card_of_injective (f := fun a ↦ (⟨code a,inside a⟩ : D))
    (fun _ _ h ↦ inj (congrArg Subtype.val h))).trans
  dsimp [D]
  rw [← sum_card_fiberwise_eq_card_filter]
  calc
    _ ≤ ∑ _e ∈ C, 2 := by
      apply sum_le_sum
      intro e _
      by_cases he : e ∈ G.edgeSet
      · exact (G.dart_edge_fiber_card e he).le
      · have hempty : (univ.filter fun d : G.Dart ↦ d.edge = e) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro d hd
          exact he ((mem_filter.mp hd).2 ▸ d.edge_mem)
        simp [hempty]
    _ = _ := by simp [mul_comm]

end
end PancyclicPaper


/-! Counting the closed walks in each trace. A simple walk is charged
to its own edge set. For any other walk we count all choices of the
removed cycle, the complementary reduced walk and the rotation offset. -/

namespace PancyclicPaper

open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cycleFamily (L : ℕ) : Finset (Finset (Sym2 V)) :=
  univ.filter fun C ↦ isCycleSet G C ∧ C.card ≤ L

private def fullWord (p : Σ d : G.Dart, G.Walk d.snd d.fst) : List G.Dart := p.1 :: p.2.darts

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
private theorem fullWord_injective : Function.Injective (fullWord G) := by
  rintro ⟨d,p⟩ ⟨e,q⟩ h
  change d :: p.darts = e :: q.darts at h
  obtain ⟨rfl,h'⟩ := List.cons.inj h
  exact congrArg (Sigma.mk d) (Walk.darts_injective h')

/-- For each short cycle, count the trace walks encoded with it. A
positive complementary length must exceed the girth cutoff. -/
theorem closed_walk_cover_count {s L : ℕ} (hg : noShortCycle G (2*s))
    (hd : ∀ v, G.degree v ≤ 3) (n : ℕ) (hnL : n+1 ≤ L) :
    closedWalkCount G n ≤
      (∑ C ∈ (cycleFamily G L).filter (·.card = n+1), 2*C.card) +
      ∑ C ∈ (cycleFamily G L).filter (fun C ↦ C.card + 2*s < n+1),
        (2*C.card) * ((3*2^(n+1-C.card-s-1)) * (n+1)) := by
  let ℓ := n+1
  let equal := (cycleFamily G L).filter (·.card = ℓ)
  let shorter := (cycleFamily G L).filter fun C ↦ C.card + 2*s < ℓ
  let W := univ.sigma fun d : G.Dart ↦ dartMiddle G d d n
  let direct (C : Finset (Sym2 V)) := (cycleStarts G C).image fun p ↦ p.2.darts
  let shifts (p : Σ v, G.Walk v v) (r : G.Walk p.1 p.1) :=
    (range ℓ).image fun j ↦ (p.2.darts ++ r.darts).rotate j
  let remainder (C : Finset (Sym2 V)) (p : Σ v, G.Walk v v) :=
    (reducedWalks G p.1 p.1 (ℓ-C.card)).biUnion (shifts p)
  let splits (C) := (cycleStarts G C).biUnion (remainder C)
  have memC {v : V} (c : G.Walk v v) (hc : c.IsCycle) (hl : c.length ≤ ℓ) :
      c.edges.toFinset ∈ cycleFamily G L :=
    mem_filter.mpr ⟨mem_univ _,⟨v,c,hc,rfl⟩,by
      simpa [List.toFinset_card_of_nodup hc.edges_nodup] using hl.trans hnL⟩
  have cover : W.image (fullWord G) ⊆ equal.biUnion direct ∪ shorter.biUnion splits := by
    intro w hw
    obtain ⟨⟨d,p⟩,hpair,rfl⟩ := mem_image.mp hw
    have hp : p ∈ dartMiddle G d d n := (mem_sigma.mp hpair).2
    let t := Walk.cons d.adj p
    have hlen : t.length = ℓ := congrArg Nat.succ ((mem_dartMiddle G).mp hp).1
    by_cases hc : t.IsCycle
    · have hsize : t.edges.toFinset.card = ℓ := by
        simpa [List.toFinset_card_of_nodup hc.edges_nodup] using hlen
      apply mem_union_left
      exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨memC t hc hlen.le,hsize⟩,
        mem_image.mpr ⟨⟨d.fst,t⟩,(mem_cycleStarts G).mpr ⟨hc,rfl⟩,rfl⟩⟩
    · obtain ⟨v,c,r,hc,hrn,hr,hl,j,hj,he⟩ := split_closed_walk G hp hc
      let C := c.edges.toFinset
      have hsize : C.card = c.length := by simp [C, List.toFinset_card_of_nodup hc.edges_nodup]
      have hlong := reduced_closed_long G hg hrn hr
      have hlenr : r.length = ℓ-C.card := by dsimp [ℓ]; omega
      have hin : C ∈ shorter := mem_filter.mpr ⟨memC c hc (by dsimp [ℓ]; omega),by dsimp [ℓ]; omega⟩
      apply mem_union_right
      refine mem_biUnion.mpr ⟨C,hin,mem_biUnion.mpr ⟨⟨v,c⟩,(mem_cycleStarts G).mpr ⟨hc,rfl⟩,
        mem_biUnion.mpr ⟨r,(mem_reducedWalks G).mpr ⟨hlenr,hr⟩,mem_image.mpr ⟨j,mem_range.mpr hj,he⟩⟩⟩⟩
  have hdir (C) : (direct C).card ≤ 2*C.card := card_image_le.trans (card_cycle_starts G C)
  have hsplit (C) (h : C ∈ shorter) :
      (splits C).card ≤ (2*C.card)*((3*2^(ℓ-C.card-s-1))*ℓ) := by
    have hlt := (mem_filter.mp h).2
    let k := ℓ-C.card-s-1
    have hk : ℓ-C.card = s+k+1 := by dsimp [k]; omega
    have hb (p : Σ v, G.Walk v v) : (remainder C p).card ≤ (3*2^k)*ℓ := by
      apply (card_biUnion_le_card_mul _ _ ℓ (fun r _ ↦ (card_image_le.trans_eq (card_range _)))).trans
      apply Nat.mul_le_mul_right
      rw [hk]
      exact reduced_walk_count G hg hd _ _ k
    exact (card_biUnion_le_card_mul _ _ _ (fun p _ ↦ hb p)).trans
      (Nat.mul_le_mul_right _ (card_cycle_starts G C))
  calc
    _ = (W.image (fullWord G)).card := by
      rw [card_image_of_injective _ (fullWord_injective G), card_sigma]
      rfl
    _ ≤ _ := (card_le_card cover).trans (card_union_le ..)
    _ ≤ _ := Nat.add_le_add (card_biUnion_le.trans <| sum_le_sum fun C _ ↦ hdir C)
      (card_biUnion_le.trans <| sum_le_sum hsplit)

end
end PancyclicPaper


/-! Upper bound on the normalized trace sum by the total cycle weight.
For a simple walk its length cancels the number of roots and orientations.
All other walks retain the exponential saving from the girth. -/

namespace PancyclicPaper

open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cycleMass (L : ℕ) : ℝ := ∑ C ∈ cycleFamily G L, cycleWeight C

def walkContribution (ℓ : ℕ) : ℝ :=
  (closedWalkCount G (ℓ-1) : ℝ) / (2 * ℓ * (2:ℝ)^ℓ)

private theorem rotation_factor (q l a b c : ℝ) (hl : l ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) :
    (2*q)*((3*c)*l)/(2*l*(a*b*c*2)) = ((3/2)*q/b)*(1/a) := by
  field_simp

private theorem count_div_bound {s L ℓ : ℕ} (hg : noShortCycle G (2*s))
    (hd : ∀ v, G.degree v ≤ 3) (hℓ : 0 < ℓ) (hL : ℓ ≤ L) :
    walkContribution G ℓ ≤ (∑ C ∈ (cycleFamily G L).filter (·.card = ℓ), cycleWeight C) +
      ((3/2:ℝ)*L/2^s) * cycleMass G L := by
  have hsuc : ℓ-1+1 = ℓ := by omega
  have cnt := closed_walk_cover_count G hg hd (ℓ-1) (show ℓ-1+1 ≤ L by omega)
  rw [hsuc] at cnt
  let F := cycleFamily G L
  let A := F.filter (·.card = ℓ)
  let B := F.filter fun C ↦ C.card + 2*s < ℓ
  let D := 2 * (ℓ : ℝ) * 2^ℓ
  have hc : (closedWalkCount G (ℓ-1) : ℝ) ≤ (∑ C ∈ A, 2*(C.card : ℝ)) +
      ∑ C ∈ B, (2*(C.card : ℝ))*((3*2^(ℓ-C.card-s-1))*(ℓ:ℝ)) := by exact_mod_cast cnt
  have hp : (0:ℝ) < ℓ := by exact_mod_cast hℓ
  have hden : 0 < D := by dsimp [D]; positivity
  have first (C) (h : C ∈ A) : 2*(C.card:ℝ)/D = cycleWeight C := by
    have hq := (mem_filter.mp h).2
    dsimp [D,cycleWeight]
    rw [hq]
    field_simp
  let factor := (3/2:ℝ)*L/2^s
  have second (C) (h : C ∈ B) :
      (2*(C.card : ℝ))*((3*2^(ℓ-C.card-s-1))*(ℓ:ℝ))/D ≤ factor * cycleWeight C := by
    have hgt := (mem_filter.mp h).2
    have hCl : (C.card : ℝ) ≤ L := by exact_mod_cast ((show C.card ≤ ℓ by omega).trans hL)
    let k := ℓ-C.card-s-1
    have hex : ℓ = C.card+s+k+1 := by dsimp [k]; omega
    have hpow : (2:ℝ)^ℓ = 2^C.card * 2^s * 2^k * 2 := by
      conv_lhs => rw [hex, pow_succ, pow_add, pow_add]
    calc
      _ = ((3/2:ℝ)*C.card/2^s) * cycleWeight C := by
        change (2*(C.card : ℝ))*((3*2^k)*(ℓ:ℝ))/(2*(ℓ:ℝ)*2^ℓ) = _
        rw [hpow]
        exact rotation_factor _ _ _ _ _ hp.ne' (by positivity) (by positivity) (by positivity)
      _ ≤ _ := by dsimp [factor,cycleWeight]; gcongr
  calc
    _ ≤ ((∑ C ∈ A, 2*(C.card : ℝ)) +
        ∑ C ∈ B, (2*(C.card : ℝ))*((3*2^(ℓ-C.card-s-1))*(ℓ:ℝ))) / D :=
      div_le_div_of_nonneg_right hc hden.le
    _ = (∑ C ∈ A, 2*(C.card:ℝ)/D) +
        ∑ C ∈ B, (2*(C.card : ℝ))*((3*2^(ℓ-C.card-s-1))*(ℓ:ℝ))/D := by
      rw [add_div, sum_div, sum_div]
    _ ≤ (∑ C ∈ A, cycleWeight C) + ∑ C ∈ B, factor * cycleWeight C := by
      exact add_le_add (sum_congr rfl first).le (sum_le_sum second)
    _ ≤ _ := by
      rw [← mul_sum]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by dsimp [factor]; positivity)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun C _ _ ↦ by unfold cycleWeight; positivity

theorem trace_sum_upper {s L : ℕ} (hg : noShortCycle G (2*s)) (hd : ∀ v, G.degree v ≤ 3) :
    ∑ ℓ ∈ Icc 1 L, walkContribution G ℓ ≤
      (1 + (3/2:ℝ)*L^2/2^s) * cycleMass G L := by
  have hmap : (cycleFamily G L : Set (Finset (Sym2 V))).MapsTo Finset.card (Icc 1 L) := by
    intro C h
    obtain ⟨⟨v,c,hc,rfl⟩,hL⟩ := (mem_filter.mp h).2
    exact mem_Icc.mpr ⟨by simpa [List.toFinset_card_of_nodup hc.edges_nodup] using
      (show 1 ≤ c.length by have := hc.three_le_length; omega), hL⟩
  apply (sum_le_sum (fun ℓ h ↦ count_div_bound G hg hd (mem_Icc.mp h).1 (mem_Icc.mp h).2)).trans_eq
  rw [sum_add_distrib, sum_fiberwise_of_maps_to hmap]
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  change cycleMass G L + (L:ℝ) * _ = _
  ring

end
end PancyclicPaper


/-! The cycle-weight lemma of the forest paper in half-length indices.
The harmonic sum can also be replaced by a natural logarithm. -/

namespace PancyclicPaper

open Finset SimpleGraph
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def meanDeficit : ℝ := (∑ v, (3 - (G.degree v : ℝ))) / Fintype.card V

omit [DecidableEq V] in
private theorem deficit_eq [Nonempty V] :
    2 - meanDeficit G = (∑ v, (G.degree v : ℝ)) / Fintype.card V - 1 := by
  have hv : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [meanDeficit, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

private theorem normalize_eigenvalue (δ N : ℝ) (k : ℕ) :
    ((2-δ)^(2*k) - 3*N*(2:ℝ)^k) / 2^(2*k) =
      (1 + -(δ/2))^(2*k) - 3*N/2^k := by
  rw [sub_div, ← div_pow, show (2-δ)/2 = 1 + -(δ/2) by ring]
  congr 1
  rw [two_mul, pow_add]
  field_simp

private theorem lower_contribution [Nonempty V] (hd : ∀ v, G.degree v ≤ 3)
    (hδ : meanDeficit G < 1) {b k L : ℕ} (hb : 0 < b) (hbk : b ≤ k) (hkL : 2*k ≤ L) :
    (1 - L*meanDeficit G/2 - 3*Fintype.card V/(2:ℝ)^b) * (1/(4*(k:ℝ))) ≤
      walkContribution G (2*k) := by
  let δ := meanDeficit G
  let N : ℝ := Fintype.card V
  let ℓ := 2*k
  have h0 : 0 < ℓ := by dsimp [ℓ]; omega
  have hδ0 : 0 ≤ δ := div_nonneg
    (sum_nonneg fun v _ ↦ sub_nonneg.mpr (by exact_mod_cast hd v)) (Nat.cast_nonneg _)
  have havg : 1 < (∑ v, (G.degree v : ℝ)) / Fintype.card V - 1 := by
    rw [← deficit_eq G]; linarith
  have hs := even_trace_lower G hd havg k
  rw [← deficit_eq] at hs
  have he : (nextDart G ℝ ^ ℓ).trace = closedWalkCount G (ℓ-1) := by
    have ht := trace_eq_closed_walk_count G (ℓ-1)
    rwa [show ℓ-1+1 = ℓ by omega] at ht
  have hs' : ((2-δ)^(2*k) - 3*N*2^k) ≤ closedWalkCount G (ℓ-1) := hs.trans_eq he
  have hpow := div_le_div_of_nonneg_right hs' (show (0:ℝ) ≤ 2^(2*k) by positivity)
  rw [normalize_eigenvalue] at hpow
  have hbern := one_add_mul_le_pow (a := -(δ/2)) (by dsimp [δ]; linarith : -2 ≤ -(δ/2)) (2*k)
  have hsL : ((2*k : ℕ) : ℝ) * (δ/2) ≤ L * (δ/2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hkL) (by positivity)
  have hbN : 3*N/(2:ℝ)^k ≤ 3*N/2^b := by
    dsimp [N]
    gcongr
    norm_num
  have hfull : 1 - L*δ/2 - 3*N/2^b ≤ (closedWalkCount G (ℓ-1):ℝ)/2^ℓ := by
    dsimp [ℓ]
    linarith
  have hscaled := mul_le_mul_of_nonneg_right hfull (show (0:ℝ) ≤ 1/(4*(k:ℝ)) by positivity)
  apply hscaled.trans_eq
  simp only [walkContribution, ℓ, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- For every positive half-length in the interval [b,K], the
normalized trace provides one term in the lower bound on total weight. -/
theorem cycle_weight_bound [Nonempty V] {s L b K : ℕ} (hg : noShortCycle G (2*s))
    (hd : ∀ v, G.degree v ≤ 3) (hδ : meanDeficit G < 1) (hb : 0 < b) (hK : 2*K ≤ L) :
    (1 - L * meanDeficit G / 2 - 3 * Fintype.card V / (2:ℝ)^b) *
        (∑ k ∈ Icc b K, 1/(4*(k:ℝ))) ≤ (1 + (3/2:ℝ)*L^2/2^s) * cycleMass G L := by
  rw [mul_sum]
  apply (sum_le_sum fun k h ↦ lower_contribution G hd hδ hb (mem_Icc.mp h).1
    (show 2*k ≤ L by have := (mem_Icc.mp h).2; omega)).trans
  apply le_trans _ (trace_sum_upper G hg hd)
  let f : ℕ → ℕ := (2*·)
  have hi : Set.InjOn f (Icc b K) := fun _ _ _ _ h ↦ by dsimp [f] at h; omega
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg
  · intro ℓ h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨by dsimp [f]; omega,by dsimp [f]; omega⟩
  · intro _ _ _
    unfold walkContribution
    positivity

private theorem harmonic_window {b K : ℕ} (hb : 0 < b) (hK : b ≤ K+1) :
    Real.log (((K+1 : ℕ) : ℝ)/b)/4 ≤ ∑ k ∈ Icc b K, 1/(4*(k:ℝ)) := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hle : (b:ℝ) ≤ (K+1:ℕ) := by exact_mod_cast hK
  have h := (inv_antitoneOn_Icc_right hp).integral_le_sum_Ico hK
  rw [integral_inv (by rw [Set.uIcc_of_le hle]; exact fun hh ↦ hp.not_ge hh.1),
    show Ico b (K+1) = Icc b K by ext i; simp only [mem_Ico,mem_Icc]; omega] at h
  calc
    _ ≤ (∑ k ∈ Icc b K, (k:ℝ)⁻¹)/4 := by linarith
    _ = _ := by rw [sum_div]; apply sum_congr rfl; intro k _; ring

/-- The integral comparison gives a logarithmic lower bound without
depending on any convention for the endpoints of a real-valued band. -/
theorem logarithmic_cycle_weight [Nonempty V] {s L b K : ℕ} (hg : noShortCycle G (2*s))
    (hd : ∀ v, G.degree v ≤ 3) (hδ : meanDeficit G < 1) (hb : 0 < b)
    (hlo : b ≤ K+1) (hK : 2*K ≤ L)
    (hcoef : 0 ≤ 1 - L * meanDeficit G / 2 - 3 * Fintype.card V / (2:ℝ)^b) :
    (1 - L * meanDeficit G / 2 - 3 * Fintype.card V / (2:ℝ)^b) *
        (Real.log (((K+1 : ℕ) : ℝ)/b)/4) ≤ (1 + (3/2:ℝ)*L^2/2^s) * cycleMass G L :=
  (mul_le_mul_of_nonneg_left (harmonic_window hb hlo) hcoef).trans
    (cycle_weight_bound G hg hd hδ hb hK)

end
end PancyclicPaper
