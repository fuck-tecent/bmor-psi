import Conjectures.Goldbach.AlreadRationalRadical.FrobeniusFiltrations
import Conjectures.Goldbach.AlreadRationalRadical.RenamingProjections

/-! 研究张量族的拼接及标记变换，并从导出条件获得逐项取值界。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType40 {T:Sort*} (_:T) := T

/- P.M86327 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
/-- 使tensPow n S与和式相等 -/
theorem PolyCoeff.sum141 (A: ∀ v, X v → Y v → Polynomial ℚ) (e:ℕ) (o:V): ∃ D:ℕ, ∀ n:ℕ,
    ∃ B:Fin (D*n+1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a:X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, PolyCoeff A e S T → tensPow n S = ∑ j, applyMaps (B j) (tensPow n T) := by
  refine ⟨ProdEqProdLe.idlEqP A, fun n => ⟨fun j v a b => (if v = o then (ProdEqProdLe.zeroNeEval j).coeff (e*n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (ProdEqProdLe.exMvIdeal j), fun j v hvAux a ha x y => ?_, fun S T h => funext fun x => ?_⟩⟩
  · simp only [ite_eq_right hvAux, ha, Polynomial.eval_C, one_mul]
  · simp only [ProdEqProdLe.evalGt10 h n x, Finset.sum_apply, ProdEqProdLe.mul307]
/-- 分类，比较val第1参数的影响 -/
theorem TensVal.valPolyLe {P:Type} (F:TensVal P) {A: ∀ v, X v → Y v → Polynomial ℚ} {e:ℕ} {S:(∀ v, X v) → ℚ}
    {T:(∀ v, Y v) → ℚ} (h:PolyCoeff A e S T) (y:V → P):F.val (labT S y) ≤ F.val (labT T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · rw [F.const S y fun u => hV.elim u, F.const T y fun u => hV.elim u]
  by_cases hS:S = 0
  · rw [hS, F.zero]
    exact F.valNonneg3 _
  obtain ⟨D, hD⟩ := PolyCoeff.sum141 A e o
  refine ProdEqProdLe.aLeB9 D (F.valNonneg17 y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  have hsum := F.infLeHt (fun j => applyMaps (B j) (tensPow n T)) y (s := F.val (labT (tensPow n T) y))
    (fun j _ => F.rkBd ⟨B j, fun _ => rfl⟩ y) (hB S T h ▸ valNeZero8 hS n)
  rw [← hB S T h, F.pow, F.pow, Fintype.card_fin] at hsum
  exact_mod_cast hsum
/-- 按条件分段定义recGt -/
def recGt {M:ℕ} (S:Finset V) (q:V) (c: ∀ v, X v → Fin M) (T:(∀ v, X v) → ℚ) (z: ∀ v, X v × Fin M):ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then T fun v => (z v).1 else 0
/-- 选取A满足PolyCoeff -/
theorem recGtE [∀ v, DecidableEq (X v)] (M:ℕ) [NeZero M] (S:Finset V) (hS:S.Nonempty) (q:V)
    (hq:q ∉ S) (c: ∀ v, X v → Fin M) :
    ∃ (A: ∀ v, X v × Fin M → X v × Fin (2*S.card*M+1) → Polynomial ℚ) (e:ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T:(∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        PolyCoeff A e (recGt S q c T) (tensKron T (eqTens (A := Fin (2*S.card*M+1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨ProdEqProdLe.prodMemEq (insert q S) (ProdEqProdLe.matEqEval _ ((S.erase s₀).card*M) q s₀ c),
    2*M*((S.erase s₀).card*M)+M^2, fun v hvAux a b => ite_eq_right hvAux, fun T hT x i hi => ?_⟩
  rw [ProdEqProdLe.sumInj (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0:T (fun v => (x v).1) = 0
  · simp [recGt, h0]
  · rw [ProdEqProdLe.cardEqPow3 hq hs c x (hT _ h0) rfl hi]
    simp only [recGt, ite_mul, one_mul, zero_mul]
/-- 按条件分段定义neNotMem -/
private def neNotMem {M:Type} [DecidableEq M] (S:Finset V) (q:V) (c: ∀ v, X v → M) (T:(∀ v, X v) → ℚ)
    (z: ∀ v, X v × M):ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0
/-- 分类估计和的上界 -/
private theorem polyBd48 {P:Type} (F:TensVal P) {M:Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T:(∀ v, X v) → ℚ) (y:V → P) {S:Finset V} (hS:S.Nonempty) {c: ∀ v, X v → M}
    (hc: ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q:V} (hq:q ∉ S) (h0:neNotMem S q c T ≠ 0) :
    F.val (labT (neNotMem S q c T) y)+(F.g fun v:S => y v)*Real.log (Fintype.card M) ≤ F.val (labT T y) +
      (F.g fun v:(insert q S:Finset V) => y v)*Real.log (2*S.card*Fintype.card M+1:ℕ) := by
  classical
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := recGtE (Fintype.card M) S hS q hq fun v a => e (c v a)
  have hdegAux := F.valPolyLe (hA T fun x hx u hu v hvAux => congrArg e (hc x hx u hu v hvAux)) y
  have hres:RatTens (tensKron (neNotMem S q c T) (eqTens (A := M) S)) (recGt S q (fun v a => e (c v a)) T) := by
    refine RatTens.sub' (fun v z => (z.1.1, e (if v = q then z.1.2 else z.2))) fun z => ?_
    have hu:(∀ u ∈ S, ∀ v ∈ S, (if u = q then (z u).1.2 else (z u).2) = if v = q then (z v).1.2 else (z v).2) ↔
        ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
      forall₂_congr fun u hu => forall₂_congr fun v hvAux => by
        rw [ite_eq_right (ne_of_mem_of_not_mem hu hq), ite_eq_right (ne_of_mem_of_not_mem hvAux hq)]
    simp only [tensKron, neNotMem, eqTens, recGt, e.apply_eq_iff_eq, ite_true, hu, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  have h1 := F.rkBd hres y
  have h2 := F.mulLeMax T (eqTens (A := Fin (2*S.card*Fintype.card M+1)) (insert q S)) y
  rw [F.mul _ _ y h0 (neIffArbitrary S), F.logCard2] at h1
  rw [F.logCard2, Fintype.card_fin] at h2
  exact h1.trans (hdegAux.trans h2)
omit [∀ v, Fintype (X v)] in
/-- 化简证tensPow与neNotMem换序 -/
private theorem prodZeroIffGt2 {M:Type} [DecidableEq M] (S:Finset V) (q:V) (c: ∀ v, X v → M)
    (T:(∀ v, X v) → ℚ) (n:ℕ) (z: ∀ v, Fin n → X v × M):tensPow n (neNotMem S q c T) z =
      neNotMem S q (fun v a i => c v (a i)) (tensPow n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  have h:(∀ i, ∀ u ∈ S, c u (z u i).1 = (z q i).2) ↔ ∀ u ∈ S, ∀ i, c u (z u i).1 = (z q i).2 :=
    ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  simp only [neNotMem, tensPow, Fintype.prod_ite_zero, funext_iff, h]
/-- 证log对加法次可加 -/
private theorem logBd335 {s m:ℕ} (hm:0 < m) (n:ℕ) :
    Real.log (2*s*m^n+1:ℕ) ≤ Real.log (2*s+1)+n*Real.log m := by
  have h1:(1:ℝ) ≤ (m:ℝ)^n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  linarith
/-- 逐点估计和的上界 -/
private theorem polyBd27 {P:Type} (F:TensVal P) {M:Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T:(∀ v, X v) → ℚ) (y:V → P) {S:Finset V} (hS:S.Nonempty) {c: ∀ v, X v → M}
    (hc: ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q:V} (hq:q ∉ S) (h0:neNotMem S q c T ≠ 0) :
    F.val (labT (neNotMem S q c T) y)+(F.g fun v:S => y v)*Real.log (Fintype.card M) ≤ F.val (labT T y) +
      (F.g fun v:(insert q S:Finset V) => y v)*Real.log (Fintype.card M) := by
  refine ProdEqProdLe.aLeB2 (c := (F.g fun v:(insert q S:Finset V) => y v)*Real.log (2*S.card+1))
    fun n => ?_
  have hres:RatTens (tensPow n (neNotMem S q c T)) (neNotMem S q (fun v a i => c v (a i)) (tensPow n T)) :=
    RatTens.sub' (fun v a => (fun i => (a i).1, fun i => (a i).2)) (prodZeroIffGt2 S q c T n)
  have hcnAux: ∀ x, tensPow n T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
    fun x hx u hu v hvAux => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v hvAux
  have h1 := polyBd48 F (tensPow n T) y hS hcnAux hq (hres.lamNeZero (valNeZero8 h0 n))
  have h2 := F.rkBd hres y
  have h3 := mul_le_mul_of_nonneg_left (logBd335 (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.valNonneg17 fun v:(insert q S:Finset V) => y v)
  rw [F.pow] at h2
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith
/-- 分类时用基数控制F.val -/
theorem TensVal.polyBd {P:Type} (F:TensVal P) {M:Type} [Fintype M] [DecidableEq M] (T:(∀ v, X v) → ℚ)
    (y:V → P) (S:Finset V) (hS:S.Nonempty) (c: ∀ v, X v → M)
    (hc: ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q:V) :
    F.val (labT (fun z: ∀ v, X v × M => if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (labT T y) +
        ((F.g fun v:(insert q S:Finset V) => y v)-F.g fun v:S => y v)*Real.log (Fintype.card M) := by
  change F.val (labT (neNotMem S q c T) y) ≤ _
  have hg:(F.g fun v:S => y v) ≤ F.g fun v:(insert q S:Finset V) => y v :=
    F.isEmptyZeroDivLe fun _ ⟨v, hvAux⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, hvAux⟩
  have hLogNonneg_2 := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
  by_cases h0:neNotMem S q c T = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.valNonneg3 _) hLogNonneg_2
  by_cases hq:q ∈ S
  · refine (F.rkBd (RatTens.midFldGt (fun v a => if v = q then if c v a.1 = a.2 then 1 else 0 else 1) (fun _ a => a.1)
      fun z => ?_) y).trans (le_add_of_nonneg_right hLogNonneg_2)
    by_cases hz:T (fun v => (z v).1) = 0
    · simp [neNotMem, hz]
    · rw [prod_ite_eq', ite_eq_left (mem_univ q), ite_mul, one_mul, zero_mul]
      exact if_congr ⟨fun h => h q hq, fun h u hu => (hc _ hz u hu q hq).trans h⟩ rfl rfl
  · obtain ⟨z, -⟩ := Function.ne_iff.1 h0
    have:Nonempty M := ⟨(z q).2⟩
    have := polyBd27 F T y hS hc hq h0
    linarith
end APF
end

/- P.M43769 -/
section
open Finset
namespace APF.L2Pt
variable {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M:Type} [Fintype M] [DecidableEq M] {P:Type} (F:TensVal P)
/-- 反证得a≤b -/
theorem aLeB19 {a b c:ℝ} (h: ∀ n:ℕ, n*a ≤ n*b+c):a ≤ b := by
  by_contra hab
  have hpos:0 < a-b := by linarith [not_le.1 hab]
  obtain ⟨n, hn⟩ := exists_nat_gt (c/(a-b))
  have h1 := (div_lt_iff₀ hpos).1 hn
  have h2 := h n
  nlinarith
/-- 由F.g构造sub111 -/
noncomputable def sub111 (y:V → P) (S:Finset V):ℝ := F.g fun v:S => y v
/-- 双向比较得sub111 F y univ=F.g y -/
theorem univ35 (y:V → P):sub111 F y univ = F.g y := by
  refine F.leLogEq (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨v, mem_univ v⟩, rfl⟩
/-- 用有限和定义sub61 -/
def sub61 (S:Finset V) (T:M → (∀ v, X v) → ℚ) (z: ∀ v, X v × M):ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0
omit [(v : V) → Fintype (X v)] in
/-- 反证求sub61的值 -/
theorem sumEqEqLeftGt {S:Finset V} (hS:S.Nonempty) (T:M → (∀ v, X v) → ℚ) {z: ∀ v, X v × M} {m:M}
    (h: ∀ u ∈ S, (z u).2 = m):sub61 S T z = T m fun v => (z v).1 := by
  obtain ⟨u, hu⟩ := hS
  rw [sub61, sum_eq_single m, ite_eq_left h]
  · exact fun m' _ hm' => ite_eq_right fun h' => hm' ((h' u hu).symm.trans (h u hu))
  · exact fun hm => absurd (mem_univ m) hm
omit [(v : V) → Fintype (X v)] in
/-- 张量赋值中有sub61 S T z=0 -/
theorem valEqZero473 {S:Finset V} (T:M → (∀ v, X v) → ℚ) {z: ∀ v, X v × M} {u v:V} (hu:u ∈ S)
    (hvAux:v ∈ S) (h:(z u).2 ≠ (z v).2):sub61 S T z = 0 :=
  sum_eq_zero fun _ _ => ite_eq_right fun h' => h ((h' u hu).trans (h' v hvAux).symm)
/-- 反证时用基数控制F.val -/
theorem polyBd46 (T:M → (∀ v, X v) → ℚ) (y:V → P) {S:Finset V} (hS:S.Nonempty) (q:V) :
    F.val (labT (sub61 (insert q S) T) y) ≤
      F.val (labT (sub61 S T) y)+(sub111 F y (insert q S)-sub111 F y S)*Real.log (Fintype.card M) := by
  have hc: ∀ z: ∀ v, X v × M, sub61 S T z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
    fun z hz u hu v hvAux => by_contra fun h => hz (valEqZero473 T hu hvAux h)
  refine le_trans (F.rkBd (RatTens.sub' (fun _ a => (a, a.2)) fun z => ?_) y)
    (F.polyBd (sub61 S T) y S hS (fun _ a => a.2) hc q)
  by_cases h: ∀ u ∈ S, (z u).2 = (z q).2
  · rw [ite_eq_left h, sumEqEqLeftGt hS T h, sumEqEqLeftGt (insert_nonempty q S) T (m := (z q).2)]
    exact forall_mem_insert .. |>.2 ⟨rfl, h⟩
  · rw [ite_eq_right h]
    obtain ⟨u, hu, hNeA⟩: ∃ u ∈ S, (z u).2 ≠ (z q).2 := by simpa using h
    exact valEqZero473 T (mem_insert_of_mem hu) (mem_insert_self q S) hNeA
/-- 用基数控制F.val -/
theorem polyBd29 (T:M → (∀ v, X v) → ℚ) (y:V → P) {S:Finset V} (hS:S.Nonempty) (B:Finset V) :
    F.val (labT (sub61 (B ∪ S) T) y) ≤
      F.val (labT (sub61 S T) y)+(sub111 F y (B ∪ S)-sub111 F y S)*Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    have := polyBd46 F T y (hS.mono (subset_union_right (s₁ := B))) q
    rw [insert_union]
    linarith
/-- 构造RatTens所需见证 -/
theorem equivPerm31 [Nonempty V] (T:M → (∀ v, X v) → ℚ) :
    RatTens (tensKron (eqTens (A := Equiv.Perm M) univ) (intA (X := fun _:M => X) T))
      (intA (X := fun (_:M) v => X v × M) fun _ => sub61 univ T) := by
  refine RatTens.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [tensKron, intA, eqTens]
  by_cases h: ∀ u ∈ (univ:Finset V), ∀ v ∈ (univ:Finset V), (z u).1 = (z v).1
  · have hσ: ∀ v, (z v).1 = (z o).1 := fun v => h v (mem_univ v) o (mem_univ o)
    rw [ite_eq_left h, one_mul, ← Equiv.prod_comp (z o).1]
    refine prod_congr rfl fun i _ => ?_
    rw [sumEqEqLeftGt univ_nonempty T (m := (z o).1 i) fun u _ => by rw [hσ u]]
    simp only [hσ]
  · rw [ite_eq_right h, zero_mul]
    obtain ⟨u, v, i, hNeA⟩: ∃ u v i, (z u).1 i ≠ (z v).1 i := by simpa [Equiv.ext_iff] using h
    exact (prod_eq_zero (mem_univ i) (valEqZero473 T (mem_univ u) (mem_univ v) hNeA)).symm
/-- 用对数控制N*Real.log N-N -/
theorem logBd228 (N:ℕ):N*Real.log N-N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hpos:(0:ℝ) < N := by exact_mod_cast hN
  have hfac:(0:ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (N:ℝ) hpos.le N)
  rw [Real.log_div (by positivity) hfac.ne', Real.log_pow, Real.log_exp] at h
  linarith
/-- 用F.val控制基数 -/
theorem logLePoly5 [Nonempty V] [Nonempty M] (T:M → (∀ v, X v) → ℚ) (y:V → P) {s:ℝ}
    (h: ∀ m, T m ≠ 0 ∧ s ≤ F.val (labT (T m) y)) :
    s+F.g y*(Real.log (Fintype.card M)-1) ≤ F.val (labT (sub61 univ T) y) := by
  have hT: ∀ m, T m ≠ 0 := fun m => (h m).1
  have hD:sub61 univ T ≠ 0 := by
    obtain ⟨m⟩ := ‹Nonempty M›
    exact (RatTens.sub' (S := T m) (fun _ a => (a, m)) fun z =>
      (sumEqEqLeftGt univ_nonempty T (z := fun v => (z v, m)) fun _ _ => rfl).symm).lamNeZero (hT m)
  have h1 := F.rkBd (equivPerm31 T) y
  rw [F.mul _ _ y (neIffArbitrary _) (intNeZero hT), F.mvPE, F.intA _ hT, F.intA _ fun _ => hD,
    Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul] at h1
  have h2:Fintype.card M*s ≤ ∑ m, F.val (labT (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (labT (T m) y)) s fun m _ => (h m).2
  have h3 := mul_le_mul_of_nonneg_left (logBd228 (Fintype.card M)) (F.valNonneg17 y)
  have hN:(0:ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hN
  linarith
/-- 用prod_congr推出RatTens -/
theorem intGt [Nonempty V] (T:M → (∀ v, X v) → ℚ) (n:ℕ) :
    RatTens (sub61 univ fun w:Fin n → M => intA (X := fun _:Fin n => X) fun i => T (w i))
      (tensPow n (sub61 univ T)) := by
  refine RatTens.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  by_cases h: ∀ u, (z u).2 = (z o).2
  · rw [sumEqEqLeftGt univ_nonempty _ fun u _ => h u]
    exact prod_congr rfl fun i _ =>
      (sumEqEqLeftGt univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) fun u _ => congrFun (h u) i).symm
  · obtain ⟨u, hu⟩ := not_forall.1 h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [valEqZero473 _ (mem_univ u) (mem_univ o) hu]
    exact (prod_eq_zero (mem_univ i) (valEqZero473 T (mem_univ u) (mem_univ o) hi)).symm
/-- 用F.val控制基数 -/
theorem logLePoly6 [Nonempty V] [Nonempty M] (T:M → (∀ v, X v) → ℚ) (y:V → P) {s:ℝ}
    (h: ∀ m, T m ≠ 0 ∧ s ≤ F.val (labT (T m) y)) :
    s+F.g y*Real.log (Fintype.card M) ≤ F.val (labT (sub61 univ T) y) := by
  refine aLeB19 (c := F.g y) fun n => ?_
  have hT: ∀ m, T m ≠ 0 := fun m => (h m).1
  have h1 := logLePoly5 F (fun w:Fin n → M => intA (X := fun _:Fin n => X) fun i => T (w i)) y
    (s := n*s) fun w => ⟨intNeZero fun i => hT (w i), by
      rw [F.intA _ fun i => hT (w i)]
      simpa using card_nsmul_le_sum univ (fun i => F.val (labT (T (w i)) y)) s fun i _ => (h (w i)).2⟩
  have h2 := F.rkBd (intGt T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith
/-- 用F.val控制基数 -/
theorem logLePoly2 [Nonempty M] (T:M → (∀ v, X v) → ℚ) (y:V → P) {S:Finset V} (hS:S.Nonempty) {s:ℝ}
    (h: ∀ m, T m ≠ 0 ∧ s ≤ F.val (labT (T m) y)) :
    s+sub111 F y S*Real.log (Fintype.card M) ≤ F.val (labT (sub61 S T) y) := by
  have:Nonempty V := ⟨hS.choose⟩
  have h1 := logLePoly6 F T y h
  have h2 := polyBd29 F T y hS univ
  rw [union_eq_left.2 (subset_univ S), univ35] at h2
  linarith
end APF.L2Pt
end

/- P.M29854 -/
section
open Finset
namespace APF.L2Pt
variable {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {P:Type} (F:TensVal P)
/-- 反证，比较val第1参数的影响 -/
theorem polyBd36 (φ: ∀ v, X v → ℕ) (e:ℕ) (T:(∀ v, X v) → ℚ) (h: ∀ x, T x ≠ 0 → e ≤ ∑ v, φ v (x v))
    (y:V → P):F.val (labT (fun x => if ∑ v, φ v (x v) = e then T x else 0) y) ≤ F.val (labT T y) := by
  classical
  refine F.valPolyLe (A := fun v a b => if b = a then Polynomial.X^φ v a else 0) (e := e) (fun x i hi => ?_) y
  rw [sum_eq_single x]
  · simp only [ite_true, prod_pow_eq_pow_sum, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases hx:T x = 0
    · simp [hx]
    have he := h x hx
    by_cases hie:i = e
    · simp [hie, eq_comm]
    · rw [ite_eq_right hie, ite_eq_right (by omega), zero_mul]
  · intro z _ hz
    obtain ⟨v, hvAux⟩ := Function.ne_iff.1 hz
    rw [prod_eq_zero (mem_univ v) (ite_eq_right hvAux), zero_mul]
  · exact fun hx => absurd (mem_univ x) hx
/-- 按条件分段定义iteEqRight3 -/
def iteEqRight3 (e:Fin 3) (b:Bool):Fin 3 := if b then e+1 else e
/-- 由logE构造triA -/
def triA (m:ℕ):(Fin 3 → Fin 3 → Fin (m+1)) → ℚ := logE iteEqRight3 fun _ => Fin (m+1)
/-- 用和定义iteEqRight5 -/
def iteEqRight5 (m:ℕ) (v:Fin 3) (a:Fin 3 → Fin (m+1)):ℕ := (m-a v)^2+2*a v*a (v+2)
/-- 按定义验证triA -/
theorem triE (m:ℕ) (z:Fin 3 → Fin 3 → Fin (m+1)) :
    triA m z = if z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2 then 1 else 0 := by
  have h:(∀ e, z (iteEqRight3 e false) e = z (iteEqRight3 e true) e) ↔ z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2 := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    rfl
  simp only [triA, logE, h]
/-- 核对iteEqRight5与和相等 -/
theorem sumEqPow10 {m:ℕ} {z:Fin 3 → Fin 3 → Fin (m+1)}
    (h:z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2) :
    ((∑ v, iteEqRight5 m v (z v):ℕ):ℤ) =
      2*m^2+((z 0 0:ℕ)+(z 1 1:ℕ)+(z 2 2:ℕ)-m)^2 := by
  have hsub: ∀ a:Fin (m+1), ((m-a:ℕ):ℤ) = m-(a:ℕ) := fun a => Nat.cast_sub (Nat.lt_succ_iff.1 a.2)
  have hsum: ∑ v, iteEqRight5 m v (z v) = ((m-z 0 0)^2+2*z 0 0*z 0 2) +
      ((m-z 1 1)^2+2*z 1 1*z 1 0)+((m-z 2 2)^2+2*z 2 2*z 2 1) := Fin.sum_univ_three _
  rw [hsum, ← h.1, ← h.2.1, ← h.2.2]
  push_cast [hsum, hsub]
  ring
/-- 用和刻画求和 -/
theorem sumIffAdd {m:ℕ} {z:Fin 3 → Fin 3 → Fin (m+1)}
    (h:z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2) :
    ∑ v, iteEqRight5 m v (z v) = 2*m^2 ↔ (z 0 0:ℕ)+z 1 1+z 2 2 = m := by
  rw [← Nat.cast_inj (R := ℤ), sumEqPow10 h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_eq_left,
    sq_eq_zero_iff, sub_eq_zero]
  exact_mod_cast Iff.rfl
/-- 用向量定义iteEqRight2 -/
def iteEqRight2 (k:ℕ) (p:Fin (k+1) × Fin (k+1)):Fin 3 → Fin (2*k+1) :=
  ![⟨p.1, by omega⟩, ⟨p.2, by omega⟩, ⟨2*k-p.1-p.2, by omega⟩]
/-- 用外延性，将RatTens化为积 -/
theorem univTri (k:ℕ):RatTens (eqTens (A := Fin (k+1) × Fin (k+1)) (univ:Finset (Fin 3)))
    fun z => if ∑ v, iteEqRight5 (2*k) v (z v) = 2*(2*k)^2 then triA (2*k) z else 0 := by
  refine RatTens.sub' (fun _ => iteEqRight2 k) fun w => ?_
  rw [triE, ← ite_and, eqTens]
  congr 1
  refine propext ?_
  have hb: ∀ v, ((w v).1:ℕ) ≤ k ∧ ((w v).2:ℕ) ≤ k := fun v => ⟨by omega, by omega⟩
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have key: ∀ h:iteEqRight2 k (w 0) 0 = iteEqRight2 k (w 1) 0 ∧ iteEqRight2 k (w 1) 1 = iteEqRight2 k (w 2) 1 ∧
      iteEqRight2 k (w 2) 2 = iteEqRight2 k (w 0) 2, ∑ v, iteEqRight5 (2*k) v (iteEqRight2 k (w v)) = 2*(2*k)^2 ↔
        ((w 0).1:ℕ)+(w 1).2+(2*k-(w 2).1-(w 2).2) = 2*k :=
    fun h => sumIffAdd (z := fun v => iteEqRight2 k (w v)) h
  constructor
  · intro h
    have e1:w 1 = w 0 := h _ (mem_univ _) _ (mem_univ _)
    have e2:w 2 = w 0 := h _ (mem_univ _) _ (mem_univ _)
    refine ⟨(key (by simp [e1, e2])).2 ?_, by simp [e1, e2]⟩
    rw [e1, e2]
    omega
  · rintro ⟨hs, h⟩
    have hs' := (key h).1 hs
    obtain ⟨ha, hb, hc⟩:((w 0).1:ℕ) = (w 1).1 ∧ ((w 1).2:ℕ) = (w 2).2 ∧
        2*k-(w 2).1-(w 2).2 = 2*k-(w 0).1-(w 0).2 :=
      ⟨Fin.mk.inj h.1, Fin.mk.inj h.2.1, Fin.mk.inj h.2.2⟩
    have hallAux: ∀ v, w v = w 0 := by
      have e1:w 1 = w 0 := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have e2:w 2 = w 0 := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      intro v
      fin_cases v
      exacts [rfl, e1, e2]
    exact fun u _ v _ => (hallAux u).trans (hallAux v).symm
/-- 反证估计积的上界 -/
theorem logBd155 (y:Fin 3 → P) (k:ℕ):F.g y*(2*Real.log (k+1)) ≤
    (F.d (y 0) (y 1)+F.d (y 1) (y 2)+F.d (y 2) (y 0))*Real.log (2*k+1) := by
  have h1 := F.rkBd (univTri k) y
  have h2 := polyBd36 F (iteEqRight5 (2*k)) (2*(2*k)^2) (triA (2*k)) (fun z hz => by
    have h := sumEqPow10 (z := z) (by_contra fun h => hz (by rw [triE, ite_eq_right h]))
    have := sq_nonneg (((z 0 0:ℕ):ℤ)+(z 1 1:ℕ)+(z 2 2:ℕ)-(2*k:ℕ))
    exact_mod_cast (by rw [h]; push_cast at this ⊢; linarith :
      ((2*(2*k)^2:ℕ):ℤ) ≤ (∑ v, iteEqRight5 (2*k) v (z v):ℕ))) y
  have h3:F.val (labT (triA (2*k)) y) = F.d (y 0) (y 1)*Real.log (Fintype.card (Fin (2*k+1))) +
      F.d (y 1) (y 2)*Real.log (Fintype.card (Fin (2*k+1))) +
      F.d (y 2) (y 0)*Real.log (Fintype.card (Fin (2*k+1))) :=
    (F.logE iteEqRight3 (fun _ => Fin (2*k+1)) y).trans (Fin.sum_univ_three _)
  rw [F.mvPE, Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow, Real.log_pow] at h1
  rw [Fintype.card_fin] at h3
  push_cast at h1 h3
  linarith
end APF.L2Pt
end

/- P.M69398 -/
section
open Finset
noncomputable section
namespace APF.FlatR.TensFamVal
variable {P V V' V'':Type} {X:V → Type} {X':V' → Type} {X'':V'' → Type}
/-- 要求k a b=k a' b' -/
def ProdSort (y':V' → P) (y:V → P) (p:P) (k:(∀ v, X' v) → (∀ v, X v) → ℚ):Prop :=
  ∀ a a' b b', (∀ v, y' v = p → a v = a' v) → (∀ v, y v = p → b v = b' v) → k a b = k a' b'
/-- 要求Loc要求存在见证 -/
def Loc (y':V' → P) (y:V → P) (K:(∀ v, X' v) → (∀ v, X v) → ℚ):Prop :=
  ∃ (s:Finset P) (k:P → (∀ v, X' v) → (∀ v, X v) → ℚ), (∀ p, ProdSort y' y p (k p)) ∧
    ∀ a b, K a b = ∏ p ∈ s, k p a b
/-- 用求和定义det4 -/
def det4 [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (K:(∀ v, X' v) → (∀ v, X v) → ℚ)
    (T:(∀ v, X v) → ℚ) (a: ∀ v, X' v):ℚ :=
  ∑ b, K a b*T b
section closure
variable {y':V' → P} {y:V → P} {K K':(∀ v, X' v) → (∀ v, X v) → ℚ}
/-- 构造Loc所需见证 -/
theorem Loc.ackMem:Loc y' y (fun (_: ∀ v, X' v) (_: ∀ v, X v) => (1:ℚ)) :=
  ⟨∅, fun _ _ _ => 1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
/-- 分类得Loc y' y K -/
theorem ProdSort.detLog {p:P} (h:ProdSort y' y p K):Loc y' y K := by
  classical
  refine ⟨{p}, fun q => if q = p then K else fun _ _ => 1, fun q a a' b b' ha hb => ?_, fun a b => by simp⟩
  by_cases hq:q = p
  · subst hq; simpa using h a a' b b' ha hb
  · simp [hq]
/-- 逐项证使K a b与连乘相等 -/
theorem Loc.prod19 (h:Loc y' y K) (t:Finset P) :
    ∃ (s:Finset P) (k:P → (∀ v, X' v) → (∀ v, X v) → ℚ), t ⊆ s ∧ (∀ p, ProdSort y' y p (k p)) ∧
      ∀ u, s ⊆ u → ∀ a b, K a b = ∏ p ∈ u, k p a b := by
  classical
  obtain ⟨s, k, hk, hK⟩ := h
  refine ⟨t ∪ s, fun p => if p ∈ s then k p else fun _ _ => 1, subset_union_left, fun p a a' b b' ha hb => ?_,
    fun u hu a b => ?_⟩
  · by_cases hp:p ∈ s
    · simpa [hp] using hk p a a' b b' ha hb
    · simp [hp]
  · rw [hK, ← prod_subset (subset_union_right.trans hu) (fun p _ hp => by simp [hp])]
    exact prod_congr rfl fun p hp => by simp [hp]
/-- 化简证Loc对积的封闭性 -/
theorem Loc.mul (h:Loc y' y K) (h':Loc y' y K'):Loc y' y fun a b => K a b*K' a b := by
  classical
  obtain ⟨s, k, -, hk, hK⟩ := h.prod19 ∅
  obtain ⟨s', k', hs, hk', hK'⟩ := h'.prod19 s
  refine ⟨s', fun p a b => k p a b*k' p a b, fun p a a' b b' ha hb => ?_, fun a b => ?_⟩
  · simp only [hk p a a' b b' ha hb, hk' p a a' b b' ha hb]
  · simp only [hK s' hs, hK' s' subset_rfl, prod_mul_distrib]
/-- 对t归纳证连乘保持Loc -/
theorem Loc.inlMemInr {ι:Type} (t:Finset ι) {L:ι → (∀ v, X' v) → (∀ v, X v) → ℚ} (h: ∀ i ∈ t, Loc y' y (L i)) :
    Loc y' y fun a b => ∏ i ∈ t, L i a b := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Loc.ackMem
  | insert i t hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
/-- 逐点得Loc y' y K' -/
theorem Loc.congr (h:Loc y' y K) (e: ∀ a b, K' a b = K a b):Loc y' y K' := by
  have:K' = K := funext fun a => funext (e a)
  rwa [this]
/-- 按定义验证Loc -/
theorem Loc.inlGtEqX [Fintype V] {Y:V → Type} (y:V → P) (L: ∀ v, Y v → X v → ℚ) :
    Loc y y fun (a: ∀ v, Y v) (b: ∀ v, X v) => ∏ v, L v (a v) (b v) :=
  Loc.inlMemInr _ fun v _ => ProdSort.detLog (p := y v) fun a a' b b' ha hb => by simp only [ha v rfl, hb v rfl]
/-- 要求g a v=g a' v -/
def ProdSort2 (y':V' → P) (y:V → P) (g:(∀ v, X' v) → ∀ v, X v):Prop :=
  ∀ v a a', (∀ u, y' u = y v → a u = a' u) → g a v = g a' v
open Classical in
/-- 由同余性求Loc的值 -/
theorem Loc.subst [Fintype V] {g:(∀ v, X' v) → ∀ v, X v} (hg:ProdSort2 y' y g) :
    Loc y' y fun a b => if b = g a then (1:ℚ) else 0 := by
  refine (Loc.inlMemInr (univ:Finset V) (L := fun v a b => if b v = g a v then (1:ℚ) else 0) fun v _ =>
    ProdSort.detLog (p := y v) fun a a' b b' ha hb => by simp only [hb v rfl, hg v a a' ha]).congr fun a b => ?_
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, funext_iff]
/-- 化简验证ProdSort2 -/
theorem ProdSort2.keyMvP {h:V → V'} (hy: ∀ v, y' (h v) = y v) (r: ∀ v, X' (h v) → X v) :
    ProdSort2 y' y fun (a: ∀ v, X' v) v => r v (a (h v)) :=
  fun v a a' H => by simp only [H (h v) (hy v)]
/-- 用hg推出Loc -/
theorem Loc.locGt6 {U U':Type} {Y:U → Type} {Y':U' → Type} {w:U → P} {w':U' → P} (h:Loc y' y K)
    {g:(∀ u, Y u) → ∀ v, X v} {g':(∀ u, Y' u) → ∀ v, X' v} (hg:ProdSort2 w y g) (hg':ProdSort2 w' y' g') :
    Loc w' w fun a b => K (g' a) (g b) := by
  obtain ⟨s, k, hk, hK⟩ := h
  refine ⟨s, fun p a b => k p (g' a) (g b), fun p a a' b b' ha hb => hk p _ _ _ _ ?_ ?_, fun a b => hK _ _⟩
  · rintro v rfl; exact hg' v a a' ha
  · rintro v rfl; exact hg v b b' hb
end closure
variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
/-- 逐点证det4保持加法 -/
theorem det2 (K:(∀ v, X' v) → (∀ v, X v) → ℚ) (S T:(∀ v, X v) → ℚ) :
    det4 K (S+T) = det4 K S+det4 K T := by
  funext a; simp [det4, mul_add, sum_add_distrib]
/-- 逐点证det4为零 -/
theorem valEqZero179 (K:(∀ v, X' v) → (∀ v, X v) → ℚ):det4 K (0:(∀ v, X v) → ℚ) = 0 := by
  funext a; simp [det4]
open Classical in
/-- 将det4值化为c a*T (g a) -/
theorem detEqMul (c:(∀ v, X' v) → ℚ) (g:(∀ v, X' v) → ∀ v, X v) (T:(∀ v, X v) → ℚ) (a: ∀ v, X' v) :
    det4 (fun a b => c a*if b = g a then (1:ℚ) else 0) T a = c a*T (g a) := by
  simp [det4]
/-- 按条件分段定义cardBd -/
def cardBd {ι:Type} [DecidableEq ι] (β:V → ι) (x₀ m: ∀ v, X v) (i:ι) (v:V):X v :=
  if β v = i then m v else x₀ v
open Classical in
/-- 逐项，将积展开为求和 -/
theorem cardBdE9 {ι:Type} [Fintype ι] [DecidableEq ι] (β:V → ι) (x₀: ∀ v, X v)
    (H:(ι → ∀ v, X v) → ℚ) :
    ∑ μ:ι → ∀ v, X v, (∏ i, if ∀ v, β v ≠ i → μ i v = x₀ v then (1:ℚ) else 0)*H μ =
      ∑ m, H (cardBd β x₀ m) := by
  have inj:Function.Injective (cardBd β x₀) := fun m m' h => funext fun v => by
    simpa [cardBd] using congrFun (congrFun h (β v)) v
  rw [← sum_image (f := H) (s := univ) (fun a _ b _ h => inj h)]
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext μ
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h
    refine ⟨fun v => μ (β v) v, funext fun i => funext fun v => ?_⟩
    by_cases hvAux:β v = i
    · simp [cardBd, hvAux]
    · simp [cardBd, hvAux, h i v hvAux]
  · rintro ⟨m, rfl⟩ i v hvAux
    simp [cardBd, hvAux]
/-- 用外延性证求和保持Loc -/
theorem Loc.comp {y'':V'' → P} {y:V → P} {y':V' → P} {K:(∀ v, X'' v) → (∀ v, X v) → ℚ}
    {K':(∀ v, X v) → (∀ v, X' v) → ℚ} (h:Loc y'' y K) (h':Loc y y' K') (x₀: ∀ v, X v) :
    Loc y'' y' fun a c => ∑ b, K a b*K' b c := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := h.prod19 (univ.image y)
  obtain ⟨u, k', hu, hk', hK'⟩ := h'.prod19 s
  let β:V → u := fun v => ⟨y v, hu (hs (mem_image_of_mem y (mem_univ v)))⟩
  refine ⟨u, fun p a c => ∑ m: ∀ v, X v, (if ∀ v, y v ≠ p → m v = x₀ v then 1 else 0)*(k p a m*k' p m c),
    fun p a a' c c' ha hc => sum_congr rfl fun m _ => ?_, fun a c => ?_⟩
  · rw [hk p a a' m m ha fun _ _ => rfl, hk' p m m c c' (fun _ _ => rfl) hc]
  · rw [← prod_coe_sort u, prod_univ_sum, Fintype.piFinset_univ]
    have := cardBdE9 β x₀ fun μ => ∏ i:u, k i a (μ i)*k' i (μ i) c
    simp only [prod_mul_distrib] at this ⊢
    refine Eq.trans (sum_congr rfl fun m _ => ?_) (this.symm.trans (sum_congr rfl fun μ _ => ?_))
    · rw [hK u hu, hK' u subset_rfl, ← prod_coe_sort u, ← prod_coe_sort u]
      have hm: ∀ (i:u) v, y v = i → m v = cardBd β x₀ m i v := fun i v hvAux => by
        rw [cardBd, ite_eq_left (Subtype.ext hvAux)]
      congr 1
      · exact prod_congr rfl fun i _ => hk i _ _ _ _ (fun _ _ => rfl) (hm i)
      · exact prod_congr rfl fun i _ => hk' i _ _ _ _ (hm i) fun _ _ => rfl
    · simp only [β, Ne, Subtype.ext_iff]
/-- 逐点，把det4化为和式 -/
theorem detE [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (K:(∀ v, X'' v) → (∀ v, X v) → ℚ)
    (K':(∀ v, X v) → (∀ v, X' v) → ℚ) (T:(∀ v, X' v) → ℚ) :
    det4 K (det4 K' T) = det4 (fun a c => ∑ b, K a b*K' b c) T := by
  funext a
  simp only [det4, mul_sum, sum_mul, mul_assoc]
  exact sum_comm
/-- 选取有限集分解复合映射 -/
theorem Loc.xMemC [Fintype V'] {y':V' → P} {y:V → P} {K:(∀ v, X' v) → (∀ v, X v) → ℚ}
    (h:Loc y' y K) (x₀: ∀ v, X v) :
    ∃ (s:Finset P) (α:V' → s) (β:V → s) (L:s → (∀ v, X' v) → (∀ v, X v) → ℚ),
      Subtype.val ∘ α = y' ∧ Subtype.val ∘ β = y ∧ open Classical in
      ∀ T x, push α (det4 K T) x = applyMaps (X := fun _ => ∀ v, X' v) (Y := fun _ => ∀ v, X v) L (push β T) x := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := h.prod19 (univ.image y ∪ univ.image y')
  let β:V → s := fun v => ⟨y v, hs (mem_union_left _ (mem_image_of_mem y (mem_univ v)))⟩
  let α:V' → s := fun v => ⟨y' v, hs (mem_union_right _ (mem_image_of_mem y' (mem_univ v)))⟩
  refine ⟨s, α, β, fun i a m => (if ∀ v, β v ≠ i → m v = x₀ v then 1 else 0)*k i a m, rfl, rfl, fun T x => ?_⟩
  have := cardBdE9 β x₀ fun μ => (∏ i:s, k i (x i) (μ i))*push β T μ
  simp only [applyMaps, prod_mul_distrib, mul_assoc]
  refine Eq.trans (sum_congr rfl fun m _ => ?_) this.symm
  rw [hK s subset_rfl, ← prod_coe_sort s]
  congr 1
  · refine prod_congr rfl fun i _ => hk i _ _ _ _ (fun v hvAux => ?_) fun v hvAux => ?_
    · rw [show α v = i from Subtype.ext hvAux]
    · rw [cardBd, ite_eq_left (Subtype.ext hvAux)]
  · simp [push, cardBd]
/-- 分类，比较val第1参数的影响 -/
theorem polyBd3 [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (F:TensVal P) {y':V' → P} {y:V → P}
    {K:(∀ v, X' v) → (∀ v, X v) → ℚ} (h:Loc y' y K) (T:(∀ v, X v) → ℚ) :
    F.val (labT (det4 K T) y') ≤ F.val (labT T y) := by
  classical
  by_cases h0:T = 0
  · rw [h0, valEqZero179, F.zero, F.zero]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h0
  obtain ⟨s, α, β, L, rfl, rfl, H⟩ := h.xMemC x₀
  rw [← F.push', ← F.push']
  exact F.rkBd ⟨L, H T⟩ _
end APF.FlatR.TensFamVal
end
end

/- P.M84116 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {B Z W V Z' W' V' A M P:Type} {X X':V → Type}
/-- 逐分支定义setoidMem -/
abbrev setoidMem (X:V → Type) (Y:A → Type):V ⊕ A → Type
  | .inl v => X v
  | .inr a => Y a
/-- 给出张量赋值条件 -/
instance (X:V → Type) (Y:A → Type) [∀ v, Fintype (X v)] [∀ a, Fintype (Y a)]: ∀ p, Fintype (setoidMem X Y p)
  | .inl v => inferInstanceAs (Fintype (X v))
  | .inr a => inferInstanceAs (Fintype (Y a))
/-- 定义FamA -/
abbrev FamA (B Z W V:Type) (X:V → Type):Type := (B → Z) → (B → W) → (∀ v, X v) → ℚ
namespace FamA
/-- 取fam6为T -/
def fam6 (B:Type) (T:(∀ v, X v) → ℚ):FamA B Unit Unit V X := fun _ _ => T
/-- 由APF.tensKron构造kronMapEqTr -/
def kronMapEqTr (S:FamA B Z W V X) (T:FamA B Z' W' V X'):FamA B (Z × Z') (W × W') V fun v => X v × X' v := fun z w =>
  APF.tensKron (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)
/-- 用连乘定义rkEqSm -/
def rkEqSm (n:ℕ) (T:FamA B Z W V X):FamA B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x =>
  ∏ i, T (fun b => z b i) (fun b => w b i) fun v => x v i
/-- 取push为APF.push h (T z w) -/
def push (h:V → V') (T:FamA B Z W V X):FamA B Z W V' fun _ => ∀ v, X v :=
  fun z w => APF.push h (T z w)
/-- 要求存在L满足所列等式 -/
def MesEquiv [Fintype V] [DecidableEq V] [∀ v, Fintype (X' v)] (S:FamA B Z W V X) (T:FamA B Z W V X'):Prop :=
  ∃ L: ∀ v, X v → X' v → ℚ, ∀ z w x, S z w x = applyMaps L (T z w) x
/-- 要求存在f满足所列等式 -/
def MatIsSymmCases [Fintype B] [DecidableEq B] [Fintype Z] (S:FamA B Z' W' V X) (T:FamA B Z W V X):Prop :=
  ∃ (f:B → Z → Z') (κ:B → Z → W' → W) (c:B → Z → W' → ℚ), ∀ z' w' x, S z' w' x = open Classical in
    ∑ z:B → Z, if ∀ b, f b (z b) = z' b then
      (∏ b, c b (z b) (w' b))*T z (fun b => κ b (z b) (w' b)) x else 0
/-- 用求和定义fderivEqMul -/
def fderivEqMul [Fintype B] [DecidableEq B] [Fintype Z] (T:FamA B Z W V X) (u:B → Z → W) (θ:B → Z → ℚ)
    (x: ∀ v, X v):ℚ :=
  ∑ z:B → Z, (∏ b, θ b (z b))*T z (fun b => u b (z b)) x
/-- 由open构造inrNode -/
def inrNode [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] (T:FamA B Z W V X) (node:A → B)
    (x: ∀ p, setoidMem X (fun _:A => Z × W) p):ℚ :=
  open Classical in
  ∑ z:B → Z, ∑ w:B → W,
    if ∀ a, x (.inr a) = (z (node a), w (node a)) then T z w fun v => x (.inl v) else 0
/-- 由open构造fam18 -/
def fam18 (b:B) (A:Type):FamA B Bool Unit A fun _ => Bool := fun z _ x =>
  open Classical in if (∀ b', b' ≠ b → z b' = false) ∧ ∀ a, x a = z b then 1 else 0
/-- 由open构造famSetoidMem -/
def famSetoidMem (T:FamA B Z W V X) (node:A → B) (DenAct:B → Finset M) :
    FamA B (Z × M) W (V ⊕ A) (setoidMem X fun _ => M) :=
  fun z w x => open Classical in
    if (∀ b, (z b).2 ∈ DenAct b) ∧ ∀ a, x (.inr a) = (z (node a)).2 then
      T (fun b => (z b).1) w fun v => x (.inl v) else 0
end FamA
/-- 用积定义isLeft2 -/
def isLeft2 {P₀ J:Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype J] (y:V → P₀ ⊕ J)
    (φ:J → (∀ v, X v) → ℚ) (S:(∀ v, X v) → ℚ) (x: ∀ v, X v):ℚ :=
  open Classical in
  ∑ x': ∀ v, X v, if ∀ v, (y v).isLeft → x' v = x v then (∏ j, φ j x')*S x' else 0
/-- 要求φ j x=φ j x' -/
def InrH {P₀ J:Type} (y:V → P₀ ⊕ J) (φ:J → (∀ v, X v) → ℚ):Prop :=
  ∀ j x x', (∀ v, y v = .inr j → x v = x' v) → φ j x = φ j x'
/-- FamNode含val及zero -/
structure FamNode (P B:Type) [Fintype B] [DecidableEq B] (G:ℝ) where
  val: ∀ {Z W V:Type} {X:V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)],
    FamA B Z W V X → (V → P) → ℝ
  zero: ∀ {Z W V:Type} {X:V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (y:V → P),
    val (0:FamA B Z W V X) y = 0
  res: ∀ {Z W V:Type} {X X':V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S:FamA B Z W V X} {T:FamA B Z W V X'} (y:V → P), S.MesEquiv T → S ≠ 0 → val S y ≤ val T y
  step: ∀ {Z W Z' W' V:Type} {X:V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)]
    {S:FamA B Z' W' V X} {T:FamA B Z W V X} (y:V → P), S.MatIsSymmCases T → S ≠ 0 → val S y ≤ val T y
  mul: ∀ {Z W Z' W' V:Type} {X X':V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S:FamA B Z W V X} {T:FamA B Z' W' V X'} (y:V → P), S ≠ 0 → T ≠ 0 →
    val (S.kronMapEqTr T) y = val S y+val T y
  push: ∀ {Z W V V':Type} {X:V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X v)]
    (h:V → V') {T:FamA B Z W V X} (y:V' → P), T ≠ 0 → val (T.push h) y = val T (y ∘ h)
  rulesCondition: ∀ {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T:(∀ v, X v) → ℚ)
    (y:V → P), (∀ u v, y u = y v) → val (FamA.fam6 B T) y = 0
  add: ∀ {Z W V:Type} {X:V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)]
    {S T:FamA B Z W V X} (y:V → P), S ≠ 0 → T ≠ 0 → S+T ≠ 0 →
    Real.exp (val (S+T) y/G) ≤ Real.exp (val S y/G)+Real.exp (val T y/G)
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G:ℝ}
namespace FamNode
variable (ψ:FamNode P B G)
/-- 用商定义I -/
def I (b:B) (pos:A → P):ℝ := ψ.val (FamA.fam18 b A) pos/Real.log 2
/-- 定义StrictDer -/
def StrictDer {P₀ Q:Type} (F:TensVal Q) (ι:P₀ → Q) (e:P₀ → P):Prop :=
  ∀ {V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T:(∀ v, X v) → ℚ)
    (y:V → P₀),
    ψ.val (FamA.fam6 B T) (e ∘ y) = F.val (labT T (ι ∘ y))
/-- 由y和h构造comapSm -/
def comapSm {P':Type} (f:P' → P):FamNode P' B G where
  val T y := ψ.val T (f ∘ y)
  zero _ := ψ.zero _
  res _ := ψ.res _
  step _ := ψ.step _
  mul _ := ψ.mul _
  push h _ _ := ψ.push h _
  rulesCondition T _ h := ψ.rulesCondition T _ fun u v => congrArg f (h u v)
  add _ := ψ.add _
end FamNode
/-- 用和控制F.val -/
def NodePoly {Q:Type} (F:TensVal Q) (T:FamA B Z W V X) (y:V → Q) (node:A → B) (pos:A → Q) (s:ℝ)
    (r:B → ℝ):Prop :=
  ∀ (M:Type) [Fintype M] (DenAct:B → Finset M) (u:B → Z × M → W) (θ:B → Z × M → ℚ),
    (T.famSetoidMem node DenAct).fderivEqMul u θ ≠ 0 →
    F.val (labT ((T.famSetoidMem node DenAct).fderivEqMul u θ) (Sum.elim y pos)) ≤ s + ∑ b, r b*Real.log (DenAct b).card
end APF.FlatR
end
end

/- P.M29304 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.TensFamVal
variable {B P Z W V Z' W' V' Z'' W'' V'':Type} {X:V → Type} {X':V' → Type} {X'':V'' → Type}
/-- 逐分支定义liE -/
def liE (a: ∀ v, X v) (b: ∀ v, X' v): ∀ p, setoidMem X X' p
  | .inl v => a v
  | .inr v => b v
/-- 按定义得liE a b (.inl v)=a v -/
@[simp] theorem inl19 (a: ∀ v, X v) (b: ∀ v, X' v) (v:V):liE a b (.inl v) = a v := rfl
/-- 按定义得liE a b (.inr v)=b v -/
@[simp] theorem inr9 (a: ∀ v, X v) (b: ∀ v, X' v) (v:V'):liE a b (.inr v) = b v := rfl
/-- 由a和x构造equivSumPi -/
def equivSumPi (X:V → Type) (X':V' → Type):(∀ v, X v) × (∀ v, X' v) ≃ ∀ p, setoidMem X X' p where
  toFun a := liE a.1 a.2
  invFun x := (fun v => x (.inl v), fun v => x (.inr v))
  left_inv _ := rfl
  right_inv x := by funext p; cases p <;> rfl
/-- 推出∑x,H x=∑a,∑b,H (liE a b) -/
theorem sum168 {R:Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X' v)] (H:(∀ p, setoidMem X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (liE a b) := by
  rw [← (equivSumPi X X').sum_comp, Fintype.sum_prod_type]; rfl
/-- 用积定义single2 -/
def single2 (S:(∀ v, X v) → ℚ) (T:(∀ v, X' v) → ℚ) (x: ∀ p, setoidMem X X' p):ℚ :=
  S (fun v => x (.inl v))*T fun v => x (.inr v)
/-- 由single2构造fam8 -/
def fam8 (S:FamA B Z W V X) (T:FamA B Z' W' V' X'):FamA B (Z × Z') (W × W') (V ⊕ V') (setoidMem X X') :=
  fun z w => single2 (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)
/-- 化简得T≠0↔∃z w x,T z w x≠0 -/
theorem iffNeIffZeroApply {T:FamA B Z W V X}:T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [Function.ne_iff, Pi.zero_apply]
/-- 张量赋值中single2 S T非零 -/
theorem singleNeZero {S:(∀ v, X v) → ℚ} {T:(∀ v, X' v) → ℚ} (hS:S ≠ 0) (hT:T ≠ 0):single2 S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨liE a b, mul_ne_zero ha hb⟩
/-- 张量赋值中fam8 S T非零 -/
theorem famNeZero {S:FamA B Z W V X} {T:FamA B Z' W' V' X'} (hS:S ≠ 0) (hT:T ≠ 0):fam8 S T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := iffNeIffZeroApply.1 hS
  obtain ⟨z', w', b, hb⟩ := iffNeIffZeroApply.1 hT
  exact iffNeIffZeroApply.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), liE a b, mul_ne_zero ha hb⟩
/-- 改写得FamA.fam6 B T≠0↔T≠0 -/
theorem famIff {T:(∀ v, X v) → ℚ}:FamA.fam6 B T ≠ 0 ↔ T ≠ 0 := by
  rw [iffNeIffZeroApply, Function.ne_iff]
  exact ⟨fun ⟨_, _, x, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨default, default, x, h⟩⟩
/-- 按定义证FamA.fam6为零 -/
theorem valEqZero198:FamA.fam6 B (0:(∀ v, X v) → ℚ) = 0 := rfl
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']
/-- 用积定义famZ -/
def famZ (f:B → Z → Z'') (κ:B → Z → W' → W) (c:B → Z → W' → ℚ) (T:FamA B Z W V X) :
    FamA B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z:B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b))*T z (fun b => κ b (z b) (w' b)) x else 0
omit [Fintype Z''] in
/-- 按定义证明famZ_2 -/
theorem famZ_2 (f:B → Z → Z'') (κ:B → Z → W' → W) (c:B → Z → W' → ℚ) (T:FamA B Z W V X) :
    (famZ f κ c T).MatIsSymmCases T := ⟨f, κ, c, fun _ _ _ => rfl⟩
omit [Fintype Z''] in
/-- 用量化式刻画S.MatIsSymmCases -/
theorem locIff {S:FamA B Z'' W' V X} {T:FamA B Z W V X}:S.MatIsSymmCases T ↔ ∃ f κ c, S = famZ f κ c T :=
  ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext fun z => funext fun w => funext (h z w)⟩,
    fun ⟨f, κ, c, h⟩ => h ▸ famZ_2 f κ c T⟩
omit [Fintype Z''] in
/-- 逐项核对famZ的等式 -/
theorem famZ2 (f':B → Z' → Z'') (κ':B → Z' → W'' → W') (c':B → Z' → W'' → ℚ) (f:B → Z → Z')
    (κ:B → Z → W' → W) (c:B → Z → W' → ℚ) (T:FamA B Z W V X) :
    famZ f' κ' c' (famZ f κ c T) = famZ (fun b z => f' b (f b z)) (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w*c b z (κ' b (f b z) w)) T := by
  classical
  funext kA2 w'' x
  have pull: ∀ (p:Prop) [Decidable p] (H:(B → Z) → ℚ),
      (if p then ∑ z, H z else 0) = ∑ z, if p then H z else 0 := fun p _ H => by split_ifs <;> simp
  simp only [famZ, mul_sum, pull]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => f b (z b)) (fun z' _ hz => ?_) (by simp)]
  · simp only [implies_true, ite_true, prod_mul_distrib, mul_assoc]
  · have: ¬∀ b, f b (z b) = z' b := fun h => hz (funext h).symm
    simp [this]
omit [Fintype Z''] in
/-- 将famZ化为积 -/
theorem famEqProd (e:B → Z'' ≃ Z) (κ:B → Z → W' → W) (c:B → Z → W' → ℚ) (T:FamA B Z W V X) (z w x) :
    famZ (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b))*T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  classical
  simp only [famZ, Equiv.symm_apply_eq, ← funext_iff]
  simp
omit [Fintype Z''] in
/-- 逐点证famZ保持加法 -/
theorem famZE (f:B → Z → Z'') (κ:B → Z → W' → W) (c:B → Z → W' → ℚ) (S T:FamA B Z W V X) :
    famZ f κ c (S+T) = famZ f κ c S+famZ f κ c T := by
  funext z w x
  simp only [famZ, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split_ifs <;> ring
omit [Fintype Z''] in
/-- 逐点证famZ为零 -/
theorem famEqZero (f:B → Z → Z'') (κ:B → Z → W' → W) (c:B → Z → W' → ℚ) :
    famZ f κ c (0:FamA B Z W V X) = 0 := by
  funext z w x; simp [famZ]
/-- 逐点，把famZ化为FamA.fam6 -/
theorem famEqFam (f:B → Z → Unit) (κ:B → Z → Unit → W) (c:B → Z → Unit → ℚ) (T:FamA B Z W V X) :
    famZ f κ c T = FamA.fam6 B (T.fderivEqMul (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z w x; simp [famZ, FamA.fam6, FamA.fderivEqMul]
variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)]
/-- 取kerRange为det4 K (T z w) -/
def kerRange (K:(∀ v, X'' v) → (∀ v, X v) → ℚ) (T:FamA B Z W V X):FamA B Z W V'' X'' := fun z w => det4 K (T z w)
omit [Fintype Z''] in
/-- 逐项证famZ与kerRange换序 -/
theorem famEqRange (f:B → Z → Z'') (κ:B → Z → W' → W) (c:B → Z → W' → ℚ)
    (K:(∀ v, X'' v) → (∀ v, X v) → ℚ) (T:FamA B Z W V X) :
    famZ f κ c (kerRange K T) = kerRange K (famZ f κ c T) := by
  funext z w x
  simp only [famZ, kerRange, det4, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split_ifs
  · exact sum_congr rfl fun _ _ => by ring
  · simp
/-- 要求张量赋值中传递S条件 -/
def ZXH (S:FamA B Z'' W' V'' X'') (y':V'' → P) (T:FamA B Z W V X) (y:V → P):Prop :=
  S = 0 ∨ ∃ (f:B → Z → Z'') (κ:B → Z → W' → W) (c:B → Z → W' → ℚ) (K:(∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = kerRange K (famZ f κ c T)
omit [Fintype B] [DecidableEq B] [Fintype Z] in
/-- 逐点证kerRange为零 -/
theorem kerEqZero (K:(∀ v, X'' v) → (∀ v, X v) → ℚ):kerRange K (0:FamA B Z W V X) = 0 :=
  funext fun _ => funext fun _ => valEqZero179 K
omit [Fintype B] [DecidableEq B] [Fintype Z] in
/-- 逐点证kerRange保持加法 -/
theorem kerRangeE (K:(∀ v, X'' v) → (∀ v, X v) → ℚ) (S T:FamA B Z W V X) :
    kerRange K (S+T) = kerRange K S+kerRange K T :=
  funext fun _ => funext fun _ => det2 K _ _
omit [Fintype Z''] in
omit [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 逐项证fam8与famZ换序 -/
theorem famEqZ {U:FamA B Z' W'' V'' X''} (f:B → Z → Z'') (κ:B → Z → W' → W) (c:B → Z → W' → ℚ)
    (T:FamA B Z W V X):fam8 U (famZ f κ c T) = famZ (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (fam8 U T) := by
  classical
  funext z w x
  simp only [fam8, single2, famZ, mul_sum]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') (fun _ => Z)).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun z₀ _ => ?_
  rw [sum_eq_single (fun b => (z b).1) (fun z' _ hz => ?_) (by simp)]
  · simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.ext_iff, true_and]
    split_ifs <;> ring
  · refine ite_eq_right fun h => hz (funext fun b => ?_)
    exact congrArg Prod.fst (h b)
open Classical in
/-- 逐项证single2与det4换序 -/
theorem singleEqX (U:(∀ v, X' v) → ℚ) (K:(∀ v, X'' v) → (∀ v, X v) → ℚ) (T:(∀ v, X v) → ℚ) :
    single2 U (det4 K T) = det4 (fun (a: ∀ p, setoidMem X' X'' p) (b: ∀ p, setoidMem X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0)*K (fun v => a (.inr v)) fun v => b (.inr v))
      (single2 U T) := by
  funext a
  simp only [single2, det4, sum168, inl19, inr9, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (fun v => a (.inl v)) (fun x _ hx => by simp [show (fun v => x v) ≠ _ from hx]) (by simp)]
  simp [mul_left_comm]
namespace ZXH
variable {S:FamA B Z'' W'' V'' X''} {T:FamA B Z W V X} {U:FamA B Z' W' V' X'} {y'':V'' → P} {y:V → P}
  {y':V' → P}
omit [Fintype Z'']
/-- 按定义验证ZXH -/
theorem aevalIff:ZXH (0:FamA B Z'' W'' V'' X'') y'' T y := Or.inl rfl
/-- 改写证T非零 -/
theorem lamNeZero (h:ZXH S y'' T y) (h0:S ≠ 0):T ≠ 0 := by
  rintro rfl
  obtain h | ⟨f, κ, c, K, -, h⟩ := h
  · exact h0 h
  · exact h0 (by rw [h, famEqZero, kerEqZero])
/-- 逐点得ZXH S y'' U y' -/
theorem trans (h:ZXH S y'' T y) (h':ZXH T y U y'):ZXH S y'' U y' := by
  by_cases h0:S = 0
  · exact Or.inl h0
  have hT := h.lamNeZero h0
  obtain ⟨-, -, x₀, -⟩ := iffNeIffZeroApply.1 hT
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  obtain ⟨f', κ', c', K', hK', rfl⟩ := h'.resolve_left hT
  rw [famEqRange, famZ2]
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, funext fun z => funext fun w => detE ..⟩
/-- 逐项得ZXH S y'' T y -/
theorem zXY2 (e:B → Z'' ≃ Z) (κ:B → Z → W'' → W) (c:B → Z → W'' → ℚ) {K} (hK:Loc y'' y K)
    (h: ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      det4 K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x):ZXH S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, ?_⟩
  funext z w x
  simp only [h, kerRange, det4, famEqProd, mul_sum]
  exact sum_congr rfl fun _ _ => by ring
/-- 化简得ZXH S y'' T y -/
theorem zXY (e:Z'' ≃ Z) (κ:W'' → W) {g:(∀ v, X'' v) → ∀ v, X v} (hg:ProdSort2 y'' y g)
    (h: ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)):ZXH S y'' T y := by
  classical
  refine zXY2 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => ?_
  simp [h, det4]
/-- 化简得ZXH (kerRange K T) y'' T y -/
theorem zXRange {K:(∀ v, X'' v) → (∀ v, X v) → ℚ} (hK:Loc y'' y K):ZXH (kerRange K T) y'' T y :=
  zXY2 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) hK fun _ _ _ => by simp [kerRange]
/-- 逐点得ZXH S y T y -/
theorem zX6 {S:FamA B Z'' W'' V X} (h:S.MatIsSymmCases T):ZXH S y T y := by
  classical
  obtain ⟨f, κ, c, rfl⟩ := locIff.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v _ _ h => h v rfl, ?_⟩
  funext z w x
  simp [kerRange, det4]
/-- 逐点得ZXH S y T y -/
theorem zX2 {Y:V → Type} {S:FamA B Z W V Y} (h:S.MesEquiv T):ZXH S y T y := by
  obtain ⟨L, h⟩ := h
  have:S = kerRange (fun a b => ∏ v, L v (a v) (b v)) T := funext fun z => funext fun w => funext (h z w)
  exact this ▸ zXRange (Loc.inlGtEqX y L)
/-- 构造ZXH所需见证 -/
theorem zFam5 {Y:V → Type} {S:(∀ v, Y v) → ℚ} {T:(∀ v, X v) → ℚ} (h:APF.RatTens S T) :
    ZXH (FamA.fam6 B S) y (FamA.fam6 B T) y :=
  let ⟨L, h⟩ := h; zX2 ⟨L, fun _ _ => h⟩
/-- 构造ZXH所需见证 -/
theorem fderivEqMul (u:B → Z → W) (θ:B → Z → ℚ):ZXH (FamA.fam6 B (T.fderivEqMul u θ)) y T y :=
  zX6 (locIff.2 ⟨_, _, _, (famEqFam (fun _ _ => ()) (fun b z _ => u b z) (fun b z _ => θ b z) T).symm⟩)
/-- 选取R满足ZXH -/
theorem sEqZX {T':FamA B Z W V X} (h:ZXH S y'' (T+T') y) :
    ∃ R R', S = R+R' ∧ ZXH R y'' T y ∧ ZXH R' y'' T' y := by
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, 0, by simp, aevalIff, aevalIff⟩
  · exact ⟨_, _, by rw [famZE, kerRangeE], Or.inr ⟨f, κ, c, K, hK, rfl⟩, Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
/-- 选取函数R满足ZXH -/
theorem mulEqSupp2 {ι:Type} (s:Finset ι) {T:ι → FamA B Z W V X} (h:ZXH S y'' (∑ i ∈ s, T i) y) :
    ∃ R:ι → FamA B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, ZXH (R i) y'' (T i) y := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, by simp, fun _ => aevalIff⟩
  refine ⟨fun i => kerRange K (famZ f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => simp [famEqZero, kerEqZero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, famZE, kerRangeE, ih]
/-- 用inl推出ZXH -/
theorem zFam2 (h:ZXH S y'' T y):ZXH (fam8 U S) (Sum.elim y' y'') (fam8 U T) (Sum.elim y' y) := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact Or.inl (by funext z w x; simp [fam8, single2])
  have l: ∀ {E:Type} {Y:E → Type} (w:E → P), ProdSort2 (Sum.elim y' w) y'
      fun (a: ∀ p, setoidMem X' Y p) v => a (.inl v) := fun w v a a' H => H (.inl v) rfl
  have r: ∀ {E:Type} {Y:E → Type} (w:E → P), ProdSort2 (Sum.elim y' w) w
      fun (a: ∀ p, setoidMem X' Y p) v => a (.inr v) := fun w v a a' H => H (.inr v) rfl
  refine Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v _ _ h => h v rfl).locGt6 (l y) (l y'')).mul
    (hK.locGt6 (r y) (r y'')), Eq.trans ?_ (congrArg _ (famEqZ f κ c T))⟩
  funext z w
  exact singleEqX ..
/-- 分情形验证ZXH -/
theorem zFam6:ZXH (fam8 T U) (Sum.elim y y') (fam8 U T) (Sum.elim y' y) :=
  zXY (.prodComm ..) Prod.swap (g := fun a => liE (fun v => a (.inr v)) fun v => a (.inl v))
    (fun v a a' H => by rcases v with v | v; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm ..
/-- 张量赋值中传递ZXH条件 -/
theorem zFam [Fintype W'] (h:ZXH S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)]:ZXH (fam8 S U) (Sum.elim y'' y') (fam8 T U) (Sum.elim y y') :=
  zFam6.trans (h.zFam2.trans zFam6)
end ZXH
end APF.FlatR.TensFamVal
end
end

/- P.M80111 -/
section
open Finset Filter Topology
namespace APF
variable {P V V':Type} {X Y U:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]
/-- 要求存在D满足有界条件 -/
def TensVal.SuccH (F:TensVal P) (x:(∀ v, X v) → ℚ) (y:V → P) (θ δ h s:ℝ):Prop :=
  ∃ (D:(∀ v, X v) → ℚ) (Z:(∀ v, X v) → ℤ),
    (∀ z, |θ*x z-D z-Z z| ≤ δ) ∧ (∀ z, |(D z:ℝ)| ≤ h) ∧ F.val (labT D y) ≤ s
namespace TensVal.SuccH
variable {F:TensVal P} {x:(∀ v, X v) → ℚ} {y:V → P} {θ δ h s:ℝ}
/-- 推出F.SuccH x y θ δ' h' s' -/
theorem mono (H:F.SuccH x y θ δ h s) {δ' h' s':ℝ} (hδ:δ ≤ δ') (hh:h ≤ h') (hs:s ≤ s') :
    F.SuccH x y θ δ' h' s' :=
  let ⟨D, Z, h1, h2, h3⟩ := H
  ⟨D, Z, fun z => (h1 z).trans hδ, fun z => (h2 z).trans hh, h3.trans hs⟩
/-- 张量赋值中有0≤s -/
theorem valNonneg3 (H:F.SuccH x y θ δ h s):0 ≤ s :=
  let ⟨_, _, _, _, h3⟩ := H
  (F.valNonneg3 _).trans h3
/-- 化简得F.SuccH S y θ δ h s -/
theorem zXY [Fintype V'] [DecidableEq V'] {X':V' → Type} [∀ v, Fintype (X' v)] (f:V → V') {y:V' → P}
    (H:F.SuccH x (y ∘ f) θ δ h s) {S:(∀ v, X' v) → ℚ} (r: ∀ v, X' (f v) → X v)
    (hS: ∀ z, S z = x fun v => r v (z (f v))):F.SuccH S y θ δ h s := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  refine ⟨fun z => D fun v => r v (z (f v)), fun z => Z fun v => r v (z (f v)), fun z => ?_, fun z => h2 _, ?_⟩
  · rw [hS]
    exact h1 _
  · exact (F.valNonnegNeIffLe f _ D (fun _ _ => 1) r (fun _ => by simp) y).trans h3
/-- 推出F.SuccH S y θ δ h s -/
theorem midFldGt (H:F.SuccH x y θ δ h s) {S:(∀ v, Y v) → ℚ} (r: ∀ v, Y v → X v)
    (hS: ∀ z, S z = x fun v => r v (z v)):F.SuccH S y θ δ h s :=
  zXY id H r hS
/-- 逐点得F.SuccH x (y∘f) θ δ h s -/
theorem fillPush [Fintype V'] [DecidableEq V'] (f:V → V') {y:V' → P} (t: ∀ v, X v)
    (H:F.SuccH (APF.push f x) y θ δ h s):F.SuccH x (y ∘ f) θ δ h s := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  let fill:(∀ v, X v) → V' → ∀ v, X v := fun z v' v => if f v = v' then z v else t v
  refine ⟨fun z => D (fill z), fun z => Z (fill z), fun z => ?_, fun z => h2 _, ?_⟩
  · simpa [APF.push, fill] using h1 (fill z)
  · rw [← F.push']
    refine (F.rkBd (RatTens.sub' (fun v' w v => if f v = v' then w v else t v) fun z => ?_) y).trans h3
    refine congrArg D (funext fun v' => funext fun v => ?_)
    by_cases hvAux:f v = v'
    · subst hvAux
      simp [fill]
    · simp [fill, hvAux]
/-- 推出F.SuccH x y' θ δ h (s+r*N) -/
theorem move (H:F.SuccH x y θ δ h s) {N r:ℝ} (hN: ∑ v, Real.log (Fintype.card (X v)) ≤ N) (y':V → P)
    (hr:0 ≤ r) (hy: ∀ v, F.d (y v) (y' v) ≤ r):F.SuccH x y' θ δ h (s+r*N) := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  refine ⟨D, Z, h1, h2, le_trans ?_ (add_le_add_left h3 _)⟩
  exact F.logBdLeAdd (x := labT D y) ((labT D y).univUniv.mono hN) y' hr hy
/-- 用mul_le_mul推出F.SuccH -/
theorem kronMapEqTr (H:F.SuccH x y θ δ h s) {b:(∀ v, Y v) → ℚ} (hb:Integral b) {β:ℝ} (hβ: ∀ z, |(b z:ℝ)| ≤ β) :
    F.SuccH (APF.tensKron x b) y θ (δ*β) (h*β) (s+F.val (labT b y)) := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  choose n hn using hb
  refine ⟨APF.tensKron D b, fun z => Z (fun v => (z v).1)*n fun v => (z v).2, fun z => ?_, fun z => ?_,
    (F.mulLeMax _ _ y).trans (add_le_add_left h3 _)⟩
  · have key := mul_le_mul (h1 fun v => (z v).1) (hβ fun v => (z v).2) (abs_nonneg _)
      ((abs_nonneg _).trans (h1 fun v => (z v).1))
    rw [← abs_mul] at key
    convert key using 2
    simp only [APF.tensKron, hn]
    push_cast
    ring
  · simp only [APF.tensKron, Rat.cast_mul, abs_mul]
    exact mul_le_mul (h2 _) (hβ _) (abs_nonneg _) ((abs_nonneg _).trans (h2 fun v => (z v).1))
omit [∀ v, Fintype (U v)] in
/-- 分情形时用基数控制和式 -/
private theorem sumLeCard30 (A: ∀ v, U v → X v → SignType) (u: ∀ v, U v) {E:(∀ v, X v) → ℝ}
    (hE: ∀ z, |E z| ≤ δ): |∑ z: ∀ v, X v, (∏ v, (A v (u v) (z v):ℝ))*E z| ≤ Fintype.card (∀ v, X v)*δ := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ δ fun z _ => ?_).trans_eq (nsmul_eq_mul ..))
  rw [abs_mul, abs_prod]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hE z)
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => ?_
  cases A v (u v) (z v) <;> simp
omit [∀ v, Fintype (U v)] in
/-- 将card7 A T u:ℝ展开为求和 -/
private theorem cardEqSum6 (A: ∀ v, U v → X v → SignType) (T:(∀ v, X v) → ℚ) (u: ∀ v, U v) :
    (card7 A T u:ℝ) = ∑ z: ∀ v, X v, (∏ v, (A v (u v) (z v):ℝ))*T z := by
  simp only [card7, applyMaps, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
  refine sum_congr rfl fun z _ => congrArg (· * _) (prod_congr rfl fun v _ => ?_)
  cases A v (u v) (z v) <;> simp
/-- 用sum_congr推出F.SuccH -/
theorem card7 (H:F.SuccH x y θ δ h s) (A: ∀ v, U v → X v → SignType) :
    F.SuccH (APF.card7 A x) y θ (Fintype.card (∀ v, X v)*δ) (Fintype.card (∀ v, X v)*h) s := by
  obtain ⟨D, Z, h1, h2, h3⟩ := H
  refine ⟨APF.card7 A D, fun u => ∑ z: ∀ v, X v, (∏ v, (A v (u v) (z v):ℤ))*Z z, fun u => ?_, fun u => ?_,
    (F.rkBd ⟨_, fun _ => rfl⟩ y).trans h3⟩
  · convert sumLeCard30 A u h1 using 2
    simp only [cardEqSum6, Int.cast_sum, Int.cast_mul, Int.cast_prod, SignType.intCast_cast, mul_sum,
      ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring
  · rw [cardEqSum6]
    exact sumLeCard30 A u h2
/-- 用add_nonneg推出F.SuccH -/
theorem mprA {ι:Type} [Fintype ι] {T:ι → (∀ v, X v) → ℚ} {a:ι → ℝ} (H: ∀ j, F.SuccH (T j) y (a j) δ h s)
    (hs:0 ≤ s) {acc:ℝ} {Z₀:(∀ v, X v) → ℤ} (hx: ∀ z, |θ*x z - ∑ j, a j*T j z-Z₀ z| ≤ acc) :
    F.SuccH x y θ (acc+Fintype.card ι*δ) (Fintype.card ι*h) (s+F.g y*Real.log (Fintype.card ι)) := by
  choose D Z h1 h2 h3 using H
  refine ⟨∑ j, D j, Z₀ + ∑ j, Z j, fun z => ?_, fun z => ?_, ?_⟩
  · have hsum: |∑ j, (a j*T j z-D j z-Z j z)| ≤ Fintype.card ι*δ :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ δ fun j _ => h1 j z).trans_eq (nsmul_eq_mul ..))
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (hx z) hsum))
    simp only [Finset.sum_apply, Pi.add_apply, sum_sub_distrib]
    push_cast
    ring_nf
  · rw [Finset.sum_apply, Rat.cast_sum]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ h fun j _ => h2 j z).trans_eq (nsmul_eq_mul ..))
  · by_cases h0: ∑ j, D j = 0
    · rw [h0, F.zero]
      exact add_nonneg hs (mul_nonneg (F.valNonneg17 y) (Real.log_natCast_nonneg _))
    · exact F.infLeHt D y (fun j _ => h3 j) h0
end TensVal.SuccH
end APF
end

/- P.M98293 -/
section
open Finset Filter Topology
namespace APF
namespace IntAcc
/-- 选取函数k控制绝对值 -/
theorem prodEqSum13 {ι:Type} (S:Finset ι) (q:ι → ℕ) (hq: ∀ i ∈ S, 0 < q i)
    (hcoAux:(S:Set ι).Pairwise fun i j => (q i).Coprime (q j)) (c:ℤ) :
    ∃ (k:ι → ℤ) (n:ℤ), (∀ i ∈ S, |k i| ≤ q i) ∧ (c:ℚ) / ∏ i ∈ S, (q i:ℚ) = ∑ i ∈ S, (k i:ℚ)/q i+n := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => exact ⟨0, c, by simp, by simp⟩
  | insert j S hj ih =>
    have hqjAux:0 < q j := hq j (mem_insert_self ..)
    have hqS: ∀ i ∈ S, 0 < q i := fun i hi => hq i (mem_insert_of_mem hi)
    have hcop:(q j).Coprime (∏ i ∈ S, q i) := Nat.Coprime.prod_right fun i hi =>
      hcoAux (by simp) (by simp [hi]) (ne_of_mem_of_not_mem hi hj).symm
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
    obtain ⟨k, n, hk, hsum⟩ := ih hqS (hcoAux.mono (by simp)) (c*u)
    refine ⟨Function.update k j (c*v % q j), n+c*v/q j, fun i hi => ?_, ?_⟩
    · rcases mem_insert.1 hi with rfl | hi
      · rw [Function.update_self, abs_of_nonneg (Int.emod_nonneg _ (by positivity))]
        exact (Int.emod_lt_of_pos _ (by positivity)).le
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
        exact hk i hi
    · have hrestA: ∑ i ∈ S, (Function.update k j (c*v % q j) i:ℚ)/q i = ∑ i ∈ S, (k i:ℚ)/q i :=
        sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
      have hQ: ∏ i ∈ S, (q i:ℚ) ≠ 0 := prod_ne_zero_iff.2 fun i hi => Nat.cast_ne_zero.2 (hqS i hi).ne'
      have hCastNeZeroDistinct_4:(q j:ℚ) ≠ 0 := Nat.cast_ne_zero.2 hqjAux.ne'
      have huv':(u:ℚ)*q j+v * ∏ i ∈ S, (q i:ℚ) = 1 := by exact_mod_cast huv
      have hdivAux:((c*v % q j:ℤ):ℚ)+q j*(c*v/q j:ℤ) = c*v := by
        exact_mod_cast Int.emod_add_mul_ediv (c*v) (q j)
      rw [prod_insert hj, sum_insert hj, hrestA, Function.update_self, Int.cast_add, ← add_assoc, add_assoc _ _ (n:ℚ),
        ← hsum, eq_sub_of_add_eq hdivAux, Int.cast_mul]
      field_simp
      linear_combination -c*huv'
/-- 选函数k使和式不超1 -/
theorem exProdPosPos {ι:Type} (S:Finset ι) (q:ι → ℕ) (hq: ∀ i ∈ S, 0 < q i)
    (hcoAux:(S:Set ι).Pairwise fun i j => (q i).Coprime (q j)) (θ:ℝ) :
    ∃ (k:ι → ℤ) (n:ℤ), (∀ i ∈ S, |k i| ≤ q i) ∧
      |θ - ∑ i ∈ S, (k i:ℝ)/q i-n| * ∏ i ∈ S, (q i:ℝ) ≤ 1 := by
  have hQ:0 < ∏ i ∈ S, (q i:ℝ) := prod_pos fun i hi => Nat.cast_pos.2 (hq i hi)
  obtain ⟨k, n, hk, hsum⟩ := prodEqSum13 S q hq hcoAux ⌊θ * ∏ i ∈ S, (q i:ℝ)⌋
  refine ⟨k, n, hk, ?_⟩
  have hsum':(⌊θ * ∏ i ∈ S, (q i:ℝ)⌋ : ℝ) / ∏ i ∈ S, (q i:ℝ) = ∑ i ∈ S, (k i:ℝ)/q i+n := by
    exact_mod_cast congrArg (Rat.cast:ℚ → ℝ) hsum
  rw [sub_sub, ← hsum', ← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, sub_mul, div_mul_cancel₀ _ hQ.ne',
    Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le
end IntAcc
variable {P V:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {F:TensVal P}
  {x:(∀ v, X v) → ℚ} {y:V → P} {δ h s:ℝ}
/-- 分类得F.SuccH x y (k/q) 0 h s -/
theorem TensVal.SuccH.transvectionA {w:(∀ v, X v) → ℚ} {q:ℕ} (hq:0 < q) (hw: ∀ z, ∃ n:ℤ, x z-w z = q*n)
    (hh: ∀ z, |(w z:ℝ)| ≤ h) (hs:F.val (labT w y) ≤ s) {k:ℤ} (hk: |k| ≤ q):F.SuccH x y (k/q) 0 h s := by
  choose n hn using hw
  have hq':(0:ℝ) < q := Nat.cast_pos.2 hq
  refine ⟨((k:ℚ)/q) • w, fun z => k*n z, fun z => ?_, fun z => ?_, le_trans ?_ hs⟩
  · have:(x z:ℝ) = w z+q*n z := by exact_mod_cast eq_add_of_sub_eq' (hn z)
    rw [abs_nonpos_iff, this, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  · rw [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hh z)
    push_cast
    rw [abs_div, abs_of_pos hq', div_le_one hq']
    exact_mod_cast hk
  · by_cases h0:(k:ℚ)/q = 0
    · rw [h0, zero_smul, F.zero]
      exact F.valNonneg3 _
    · exact (F.smul h0 w y).le
/-- 构造F.SuccH所需见证 -/
theorem TensVal.SuccH.log74 {ι:Type} (S:Finset ι) {q:ι → ℕ} (hq: ∀ i ∈ S, 0 < q i)
    (hcoAux:(S:Set ι).Pairwise fun i j => (q i).Coprime (q j)) {w:ι → (∀ v, X v) → ℚ} (hx:Integral x)
    (hw: ∀ i ∈ S, ∀ z, ∃ n:ℤ, x z-w i z = q i*n) (hh: ∀ i ∈ S, ∀ z, |(w i z:ℝ)| ≤ h) (hs0:0 ≤ s)
    (hs: ∀ i ∈ S, F.val (labT (w i) y) ≤ s) (hδ: ∀ z, |(x z:ℝ)| ≤ δ * ∏ i ∈ S, (q i:ℝ)) (θ:ℝ) :
    F.SuccH x y θ δ (#S*h) (s+F.g y*Real.log #S) := by
  obtain ⟨k, n, hk, hθ⟩ := IntAcc.exProdPosPos S q hq hcoAux θ
  choose m hm using hx
  have hQ:0 < ∏ i ∈ S, (q i:ℝ) := prod_pos fun i hi => Nat.cast_pos.2 (hq i hi)
  have key := TensVal.SuccH.mprA (F := F) (x := x) (θ := θ) (acc := δ) (Z₀ := fun z => n*m z)
    (fun i:S => TensVal.SuccH.transvectionA (hq i i.2) (hw i i.2) (hh i i.2) (hs i i.2) (hk i i.2)) hs0 fun z => by
      have hValueNonneg:0 ≤ δ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hδ z)) hQ
      rw [← sum_mul, sum_coe_sort S fun i => (k i:ℝ)/q i, Int.cast_mul, ← Rat.cast_intCast (m z), ← hm,
        ← sub_mul, ← sub_mul, abs_mul]
      refine (mul_le_mul_of_nonneg_left (hδ z) (abs_nonneg _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_of_le_one_right hValueNonneg hθ
  simpa using key
end APF
end

/- P.M77172 -/
section
open Finset Filter Topology
namespace APF
variable {P V:Type} {X Y U:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]
namespace IntAcc
omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
/-- 用M^n控制绝对值 -/
theorem castAbsProd {x:(∀ v, X v) → ℚ} {M:ℝ} (hM: ∀ z, |(x z:ℝ)| ≤ M) (n:ℕ) (z: ∀ v, Fin n → X v) :
    |(tensPow n x z:ℝ)| ≤ M^n := by
  rw [tensPow, Rat.cast_prod, abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans_eq (by simp)
/-- 选取A控制绝对值 -/
theorem expNonneg3 (x:(∀ v, X v) → ℚ): ∃ A:ℝ, 0 ≤ A ∧ ∀ z, |(x z:ℝ)| ≤ Real.exp A := by
  refine ⟨∑ z, |(x z:ℝ)|, sum_nonneg fun _ _ => abs_nonneg _, fun z => ?_⟩
  have := single_le_sum (f := fun z => |(x z:ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ z)
  linarith [Real.add_one_le_exp (∑ z, |(x z:ℝ)|)]
omit [DecidableEq V] in
/-- 用Real.exp B控制基数 -/
theorem cardLeExp7 {B:ℝ} (hX: ∑ v, Real.log (Fintype.card (X v)) ≤ B) :
    ∏ v, (Fintype.card (X v):ℝ) ≤ Real.exp B := by
  refine le_trans ?_ (Real.exp_le_exp.2 hX)
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun v _ => Real.le_exp_log _
/-- 用指数控制基数 -/
theorem expBd50 {B:ℝ} (hX: ∑ v, Real.log (Fintype.card (X v)) ≤ B)
    (hY: ∑ v, Real.log (Fintype.card (Y v)) ≤ B) (l:ℕ) :
    (Fintype.card (∀ v, Fin l → X v × Y v):ℝ) ≤ Real.exp (2*B*l) := by
  simp only [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [prod_pow, prod_mul_distrib, mul_comm _ (l:ℝ), Real.exp_nat_mul, two_mul, Real.exp_add]
  gcongr
  exacts [cardLeExp7 hX, cardLeExp7 hY]
omit [DecidableEq V] in
/-- 用N*l控制对数和 -/
theorem mulBd100 {N:ℝ} (hN: ∑ v, Real.log (Fintype.card (X v)) ≤ N) (l:ℕ) :
    ∑ v, Real.log (Fintype.card (Fin l → X v)) ≤ N*l := by
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hN l.cast_nonneg
end IntAcc
namespace TensVal.SuccH
variable {F:TensVal P} {x:(∀ v, X v) → ℚ} {y:V → P} {θ δ h s:ℝ}
/-- 改写传递F.SuccH条件 -/
theorem ofIsomorphicEquiv2 {l:ℕ} (H:F.SuccH (tensPow l x) y θ δ h s) {b:(∀ v, Y v) → ℚ} (hb:Integral b) {β:ℝ}
    (hβ: ∀ z, |(b z:ℝ)| ≤ β) :
    F.SuccH (tensPow l (APF.tensKron x b)) y θ (δ*β^l) (h*β^l) (s+l*F.val (labT b y)) := by
  rw [← F.pow]
  exact (H.kronMapEqTr (hb.rkEqSm l) (IntAcc.castAbsProd hβ l)).midFldGt (fun _ w => (fun i => (w i).1, fun i => (w i).2))
    fun _ => prod_mul_distrib
/-- 化简传递F.SuccH条件 -/
theorem mvPId6 {m r l ϱ:ℕ} (H:F.SuccH (tensPow m x) y θ δ h s) (hx:Integral x) {M:ℝ} (hM: ∀ z, |(x z:ℝ)| ≤ M)
    (hm:m+r = l*ϱ):F.SuccH (tensPow l (tensPow ϱ x)) y θ (δ*M^r) (h*M^r) (s+r*F.val (labT x y)) := by
  let e:Fin m ⊕ Fin r ≃ Fin l × Fin ϱ := Fintype.equivOfCardEq (by simpa using hm)
  rw [← F.pow]
  refine (H.kronMapEqTr (hx.rkEqSm r) (IntAcc.castAbsProd hM r)).midFldGt
    (fun _ w => (fun i => w (e (.inl i)).1 (e (.inl i)).2, fun i => w (e (.inr i)).1 (e (.inr i)).2)) fun z => ?_
  simp only [tensPow, APF.tensKron]
  rw [← Fintype.prod_prod_type', ← e.prod_comp, Fintype.prod_sum_type]
/-- 化简传递F.SuccH条件 -/
theorem accCard2 {S:(∀ v, U v) → ℚ} {acc:ℝ} {J:ℕ} (hS:SignCard θ acc J S x)
    (H: ∀ θ', F.SuccH x y θ' δ h s):F.SuccH S y θ (acc+J*(Fintype.card (∀ v, X v)*δ))
      (J*(Fintype.card (∀ v, X v)*h)) (s+F.g y*Real.log J) := by
  obtain ⟨A, k, Z, hA⟩ := hS
  simpa only [Fintype.card_fin] using mprA (fun j => (H (2^k j)⁻¹).card7 (A j)) (H 0).valNonneg3 (Z₀ := Z)
    fun z => by simpa only [div_eq_inv_mul] using hA z
end TensVal.SuccH
end APF
end

/- P.M69609 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.TensFamVal
variable {B P Z W V Z' W' V' A M:Type} {X:V → Type} {X':V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G:ℝ}
variable (ψ:FamNode P B G)
/-- 改写得ψ.val S y'≤ψ.val T y -/
theorem resolveLeftZLe {S:FamA B Z' W' V' X'} {T:FamA B Z W V X} {y':V' → P} {y:V → P} (h:ZXH S y' T y)
    (h0:S ≠ 0):ψ.val S y' ≤ ψ.val T y := by
  classical
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  have h1:famZ f κ c T ≠ 0 := fun h => h0 (by rw [h, kerEqZero])
  obtain ⟨-, -, x₀, -⟩ := iffNeIffZeroApply.1 h1
  obtain ⟨s, α, β, L, rfl, rfl, H⟩ := hK.xMemC x₀
  refine le_trans ?_ (ψ.step _ (famZ_2 f κ c T) h1)
  rw [← ψ.push α _ h0, ← ψ.push β _ h1]
  refine ψ.res _ ⟨L, fun z w x => H _ x⟩ ?_
  obtain ⟨z, w, x, hx⟩ := iffNeIffZeroApply.1 h0
  exact iffNeIffZeroApply.2 ⟨z, w, fun _ => x, hx⟩
/-- 由FamA.fam6构造smMemSr -/
def smMemSr (B:Type) (c:ℚ):FamA B Unit Unit Empty fun _ => Unit := FamA.fam6 B fun _ => c
/-- 推出ψ.val (smMemSr B c) y=0 -/
theorem valEqZero321 (c:ℚ) (y:Empty → P):ψ.val (smMemSr B c) y = 0 := ψ.rulesCondition _ _ fun u => u.elim
omit [Fintype W] in
/-- 按定义验证ZXH -/
theorem zX8 (T:FamA B Z W V X) (y:V → P) (y₀:Empty → P) (z w x) :
    ZXH (smMemSr B (T z w x)) y₀ T y := by
  classical
  refine ZXH.trans ?_ (ZXH.fderivEqMul (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  refine ZXH.zXY (.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl) fun _ _ _ => ?_
  simp only [smMemSr, FamA.fam6, FamA.fderivEqMul, prod_ite_zero, prod_const_one, mem_univ, forall_const, ← funext_iff]
  simp
open Classical in
/-- 按条件分段定义evalE2 -/
def evalE2 (i:(B → Z) × (B → W) × ∀ v, X v) (c:ℚ):FamA B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0
/-- 逐点，将T展开为求和 -/
theorem tEqEval (T:FamA B Z W V X):T = ∑ i, evalE2 i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [evalE2, Finset.sum_apply]
omit [Fintype Z] [Fintype W] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 构造ZXH所需见证 -/
theorem zEval (i:(B → Z) × (B → W) × ∀ v, X v) (c:ℚ) (y:V → P) (y₀:Empty → P) :
    ZXH (evalE2 i c) y (smMemSr B c) y₀ := by
  classical
  obtain ⟨z, w, x⟩ := i
  refine Or.inr ⟨fun b _ => z b, fun _ _ _ => (), fun b _ a => if a = w b then 1 else 0,
    fun a _ => ∏ v, if a v = x v then 1 else 0,
    Loc.inlMemInr _ fun v _ => ProdSort.detLog (p := y v) fun a a' _ _ h _ => by rw [h v rfl], ?_⟩
  funext z' w' x'
  simp only [evalE2, kerRange, det4, famZ, smMemSr, FamA.fam6, prod_ite_zero, prod_const_one, mem_univ, forall_const,
    ← funext_iff, Fintype.sum_unique, Prod.ext_iff, eq_comm (a := z)]
  by_cases hz:z' = z <;> by_cases hw:w' = w <;> by_cases hx:x' = x <;> simp [hz, hw, hx]
/-- 分类得0≤ψ.val T y -/
theorem valNonneg3 (T:FamA B Z W V X) (y:V → P):0 ≤ ψ.val T y := by
  by_cases h0:T = 0
  · rw [h0, ψ.zero]
  obtain ⟨z, w, x, h⟩ := iffNeIffZeroApply.1 h0
  rw [← valEqZero321 ψ (T z w x) Empty.elim]
  exact resolveLeftZLe ψ (zX8 T y _ z w x) (iffNeIffZeroApply.2 ⟨default, default, default, h⟩)
/-- 分类得ψ.val S y'≤ψ.val T y -/
theorem valNonnegLe {S:FamA B Z' W' V' X'} {T:FamA B Z W V X} {y':V' → P} {y:V → P} (h:ZXH S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases h0:S = 0
  · rw [h0, ψ.zero]; exact valNonneg3 ψ T y
  · exact resolveLeftZLe ψ h h0
/-- 双向比较得ψ.val S y'=ψ.val T y -/
theorem suppEqStep {S:FamA B Z' W' V' X'} {T:FamA B Z W V X} {y':V' → P} {y:V → P} (h:ZXH S y' T y)
    (h':ZXH T y S y'):ψ.val S y' = ψ.val T y := le_antisymm (valNonnegLe ψ h) (valNonnegLe ψ h')
/-- 比较val第1参数的影响 -/
theorem famBd (T:FamA B Z W V X) (y:V → P) (u:B → Z → W) (θ:B → Z → ℚ) :
    ψ.val (FamA.fam6 B (T.fderivEqMul u θ)) y ≤ ψ.val T y := valNonnegLe ψ (ZXH.fderivEqMul u θ)
/-- 用t.card*e控制指数 -/
theorem expBd30 {ι:Type} (t:Finset ι) (T:ι → FamA B Z W V X) (y:V → P) {e:ℝ} (he:0 ≤ e)
    (h: ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y/G) ≤ e) (h0: ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y/G) ≤ t.card*e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert i t hi ih =>
    rw [sum_insert hi] at h0 ⊢
    rw [card_insert_of_notMem hi]
    push_cast
    have ih' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self ..)
    have ht:0 ≤ (t.card:ℝ)*e := by positivity
    by_cases h1:T i = 0
    · rw [h1, zero_add] at h0 ⊢; linarith [ih' h0]
    by_cases h2: ∑ i ∈ t, T i = 0
    · rw [h2, add_zero]; linarith [hi' h1]
    linarith [ψ.add y h1 h2 h0, ih' h2, hi' h1]
/-- 用基数控制和式 -/
theorem infLeHt (hG:0 < G) {ι:Type} [Fintype ι] (T:ι → FamA B Z W V X) (y:V → P) {s:ℝ}
    (h: ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0: ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s+G*Real.log (Fintype.card ι) := by
  have key := expBd30 ψ univ T y (Real.exp_pos (s/G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  have hc:(0:ℝ) < Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with _ | _
    · simp at h0
    · exact_mod_cast Fintype.card_pos
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ _ hG.ne'] at key
  linarith
/-- 分类时用基数控制ψ.val T y -/
theorem valLeMul2 (hG:0 < G) (T:FamA B Z W V X) (y:V → P) :
    ψ.val T y ≤ G*Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases h0:T = 0
  · rw [h0, ψ.zero]; exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  have := infLeHt ψ hG (fun i => evalE2 i (T i.1 i.2.1 i.2.2)) y (s := 0)
    (fun i _ => (valNonnegLe ψ (zEval i _ y Empty.elim)).trans (valEqZero321 ψ _ _).le) (by rwa [← tEqEval])
  rwa [← tEqEval, zero_add] at this
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] [Fintype Z'] [Fintype W'] in
/-- 素数泛函中S.kronMapEqTr非零 -/
theorem valNeZero9 {Y:V → Type} {S:FamA B Z W V X} {T:FamA B Z' W' V Y} (hS:S ≠ 0) (hT:T ≠ 0) :
    S.kronMapEqTr T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := iffNeIffZeroApply.1 hS
  obtain ⟨z', w', b, hb⟩ := iffNeIffZeroApply.1 hT
  exact iffNeIffZeroApply.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), fun v => (a v, b v), mul_ne_zero ha hb⟩
omit [Fintype W] [Fintype W'] in
/-- 分情形验证ZXH -/
theorem zFam4 {Y:V → Type} [∀ v, Fintype (Y v)] (S:FamA B Z W V X) (T:FamA B Z' W' V Y) (y:V → P) :
    ZXH (S.kronMapEqTr T) y (fam8 S T) (Sum.elim y y) :=
  ZXH.zXY (.refl _) id (g := fun a => liE (fun v => (a v).1) fun v => (a v).2)
    (fun v a a' H => by rcases v with v | v <;> simp [H v rfl]) fun _ _ _ => rfl
omit [Fintype W] [Fintype W'] in
/-- 按定义验证ZXH -/
theorem zFam3 {Y:V → Type} [∀ v, Fintype (Y v)] (S:FamA B Z W V X) (T:FamA B Z' W' V Y) (y:V → P) :
    ZXH (fam8 S T) (Sum.elim y y) (S.kronMapEqTr T) y :=
  ZXH.zXY (.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v a a' H => by simp only [H (.inl v) rfl, H (.inr v) rfl]) fun _ _ _ => rfl
omit [Fintype W] [Fintype V'] [DecidableEq V'] in
/-- 推出ZXH (T.push h) y T (y∘h) -/
theorem zPush (h:V → V') (T:FamA B Z W V X) (y:V' → P):ZXH (T.push h) y T (y ∘ h) :=
  ZXH.zXY (.refl _) id (ProdSort2.keyMvP (h := h) (fun _ => rfl) fun v (a: ∀ v, X v) => a v) fun _ _ _ => rfl
/-- 逐点得ZXH T (y∘h) (T.push h) y -/
theorem push3 (h:V → V') (T:FamA B Z W V X) (y:V' → P):ZXH T (y ∘ h) (T.push h) y := by
  by_cases h0:T = 0
  · exact Or.inl h0
  obtain ⟨-, -, x₀, -⟩ := iffNeIffZeroApply.1 h0
  refine ZXH.zXY (.refl _) id (g := fun a => cardBd h x₀ a) (fun v' a a' H => funext fun v => ?_) fun _ _ _ => ?_
  · by_cases hvAux:h v = v'
    · simp only [cardBd, hvAux, ite_true]; exact H v (congrArg y hvAux)
    · simp only [cardBd, hvAux, ite_false]
  · simp [FamA.push, APF.push, cardBd]
/-- 将ψ.val化为和 -/
theorem famEqAdd {S:FamA B Z W V X} {T:FamA B Z' W' V' X'} (hS:S ≠ 0) (hT:T ≠ 0) (y:V → P) (y':V' → P) :
    ψ.val (fam8 S T) (Sum.elim y y') = ψ.val S y+ψ.val T y' := by
  have l := push3 (Sum.inl:V → V ⊕ V') S (Sum.elim y y')
  have r := push3 (Sum.inr:V' → V ⊕ V') T (Sum.elim y y')
  have := ψ.mul (Sum.elim y y') (l.lamNeZero hS) (r.lamNeZero hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  refine Eq.trans (suppEqStep ψ ?_ ?_) this
  · exact (l.zFam.trans r.zFam2).trans (zFam3 ..)
  · exact (zFam4 ..).trans ((zPush ..).zFam.trans (zPush ..).zFam2)
/-- 用连乘定义exFamCard -/
def exFamCard {n:ℕ} (T:Fin n → FamA B Z W V X):FamA B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i
omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [(v : V) → Fintype (X v)] in
/-- 素数泛函中exFamCard T非零 -/
theorem valNeZero110 {n:ℕ} {T:Fin n → FamA B Z W V X} (h: ∀ i, T i ≠ 0):exFamCard T ≠ 0 := by
  choose z w x hx using fun i => iffNeIffZeroApply.1 (h i)
  exact iffNeIffZeroApply.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩
/-- 归纳，将ψ.val展开为求和 -/
theorem sum149 {n:ℕ} (T:Fin n → FamA B Z W V X) (h: ∀ i, T i ≠ 0) (y:V → P) :
    ψ.val (exFamCard T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    refine le_antisymm ?_ (valNonneg3 ..)
    refine (valNonnegLe ψ ?_).trans (valEqZero321 ψ 1 Empty.elim).le
    exact ZXH.zXY (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
      simp [exFamCard, smMemSr, FamA.fam6]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h i.succ, ← ψ.mul y (h 0) (valNeZero110 fun i => h i.succ)]
    refine suppEqStep ψ ?_ ?_
    · refine ZXH.zXY (Fin.consEquiv fun _ => Z).symm (fun w => (w 0, Fin.tail w))
        (ProdSort2.keyMvP (h := id) (fun _ => rfl) fun v (a:Fin (n+1) → X v) => (a 0, Fin.tail a)) fun _ _ _ => ?_
      simp only [exFamCard, Fin.prod_univ_succ]; rfl
    · refine ZXH.zXY (Fin.consEquiv fun _ => Z) (fun w => Fin.cons w.1 w.2)
        (ProdSort2.keyMvP (h := id) (fun _ => rfl) fun v (a:X v × (Fin n → X v)) => Fin.cons a.1 a.2)
        fun _ _ _ => ?_
      simp only [exFamCard, Fin.prod_univ_succ]; rfl
/-- 逐点，将val值化为n*ψ.val T y -/
theorem pow (T:FamA B Z W V X) (y:V → P) (n:ℕ):ψ.val (T.rkEqSm n) y = n*ψ.val T y := by
  by_cases h0:T = 0
  · rcases n with _ | n
    · exact (sum149 ψ (fun _:Fin 0 => T) Fin.elim0 y).trans (by simp)
    · have:T.rkEqSm (n+1) = 0 := by funext z w x; simp [h0, FamA.rkEqSm]
      rw [this, h0, ψ.zero, ψ.zero, mul_zero]
  · exact (sum149 ψ (fun _:Fin n => T) (fun _ => h0) y).trans (by simp)
/-- 选取函数ψ满足Tendsto -/
theorem exLimSig {ι:Type} (hG:0 < G) (𝒰:Ultrafilter ι) (Ψ:ι → FamNode P B G): ∃ ψ:FamNode P B G,
    ∀ {Z W V:Type} {X:V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T:FamA B Z W V X)
      (y:V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have lim: ∀ {Z W V:Type} {X:V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T:FamA B Z W V X) (y:V → P),
      ∃ a, Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 a) := fun T y => by
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun i => (Ψ i).val T y)
      (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => ⟨valNonneg3 (Ψ i) T y, valLeMul2 (Ψ i) hG T y⟩)))
    exact ⟨a, ha⟩
  choose val lim using @lim
  have ex: ∀ {f:ι → ℝ} {a}, Tendsto f 𝒰 (𝓝 a) →
      Tendsto (fun i => Real.exp (f i/G)) 𝒰 (𝓝 (Real.exp (a/G))) := fun h => (h.div_const G).rexp
  refine ⟨⟨@val, fun y => ?_, fun y h h0 => ?_, fun y h h0 => ?_, fun y hS hT => ?_, fun h _ y h0 => ?_,
    fun T y h => ?_, fun y hS hT h => ?_⟩, @lim⟩
  · exact tendsto_nhds_unique (lim _ y) (by simp only [FamNode.zero]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).res y h h0
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).step y h h0
  · exact tendsto_nhds_unique (lim _ y) (by simp only [FamNode.mul _ y hS hT]; exact (lim _ y).add (lim _ y))
  · exact tendsto_nhds_unique (lim _ y) (by simp only [FamNode.push _ h y h0]; exact lim _ _)
  · exact tendsto_nhds_unique (lim _ y) (by simp only [FamNode.rulesCondition _ T y h]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (ex (lim _ y)) ((ex (lim _ y)).add (ex (lim _ y)))
      fun i => (Ψ i).add y hS hT h
end APF.FlatR.TensFamVal
end
end

/- P.M02719 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.TensFamVal
variable {B P Z W V Z' W' V' A M:Type} {X:V → Type} {X':V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G:ℝ}
variable (ψ:FamNode P B G)
/-- 线性组合证清分母得a≤b -/
theorem aLeB14 {a b C:ℝ} (D:ℕ) (hC:0 ≤ C) (h: ∀ n:ℕ, n*a ≤ n*b+C*Real.log (D*n+1:ℕ)) :
    a ≤ b := by
  have l1:Tendsto (fun n:ℕ => Real.log n/n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have l2A := (tendsto_const_nhds (x := b)).add
    (((tendsto_const_div_atTop_nhds_zero_nat (Real.log (D+1))).add l1).const_mul C)
  rw [add_zero, mul_zero, add_zero] at l2A
  refine ge_of_tendsto l2A (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn':(1:ℝ) ≤ n := by exact_mod_cast hn
  have:Real.log (D*n+1:ℕ) ≤ Real.log (D+1)+Real.log n := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    push_cast; linarith
  have h2 := (h n).trans (add_le_add_right (mul_le_mul_of_nonneg_left this hC) _)
  refine le_of_mul_le_mul_left (h2.trans_eq ?_) (zero_lt_one.trans_le hn')
  field_simp
/-- 按定义，将ψ.val化为和 -/
theorem fam16 {Y:V → Type} [∀ v, Fintype (Y v)] {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (hS:S ≠ 0)
    (hT:T ≠ 0) (y:V → P) :
    ψ.val (FamA.fam6 B (tensKron S T)) y = ψ.val (FamA.fam6 B S) y+ψ.val (FamA.fam6 B T) y := by
  rw [← ψ.mul y (famIff.2 hS) (famIff.2 hT)]
  exact suppEqStep ψ (ZXH.zXY (Equiv.prodPUnit _).symm default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
    (ZXH.zXY (Equiv.prodPUnit _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
/-- 按定义，将ψ.val展开为求和 -/
theorem famInt {n:ℕ} {T:Fin n → (∀ v, X v) → ℚ} (h: ∀ i, T i ≠ 0) (y:V → P) :
    ψ.val (FamA.fam6 B (intA (X := fun _ => X) T)) y = ∑ i, ψ.val (FamA.fam6 B (T i)) y := by
  rw [← sum149 ψ _ (fun i => famIff.2 (h i))]
  exact suppEqStep ψ (ZXH.zXY (Equiv.ofUnique ..) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
    (ZXH.zXY (Equiv.ofUnique ..) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
/-- 定义mat112 -/
def mat112 {n:ℕ} (σ:Fin n → Bool):Fin (n+1) :=
  ⟨Fintype.card {i // σ i = true}, Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))⟩
/-- 选取e使σ (e i)=τ i -/
theorem exCardEqCompl {n:ℕ} {σ τ:Fin n → Bool} (h:mat112 σ = mat112 τ) :
    ∃ e:Fin n ≃ Fin n, ∀ i, σ (e i) = τ i := by
  have h1:Fintype.card {i // τ i = true} = Fintype.card {i // σ i = true} := (congrArg Fin.val h).symm
  have h2:Fintype.card {i // τ i = false} = Fintype.card {i // σ i = false} := by
    have := Fintype.card_compl_eq_card_compl _ _ h1
    simpa only [Bool.not_eq_true] using this
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (by cases c; exacts [h2, h1]),
    Equiv.ofFiberEquiv_map _⟩
/-- 反证证证val对加法次可加 -/
theorem famLeMax (hG:0 < G) {S T:(∀ v, X v) → ℚ} (y:V → P) (hS:S ≠ 0) (hT:T ≠ 0) (h:S+T ≠ 0) :
    ψ.val (FamA.fam6 B (S+T)) y ≤ max (ψ.val (FamA.fam6 B S) y) (ψ.val (FamA.fam6 B T) y) +
      ψ.val (FamA.fam6 B (eqTens (A := Bool) (univ:Finset V))) y := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [ψ.rulesCondition _ y fun u => isEmptyElim u]
    exact add_nonneg (le_max_of_le_left (valNonneg3 ..)) (valNonneg3 ..)
  refine aLeB14 1 hG.le fun n => ?_
  let t:(Fin n → Bool) → (∀ v, Fin n → X v) → ℚ := fun σ => intA (X := fun _ => X) fun i => cond (σ i) S T
  have hc: ∀ β:Bool, cond β S T ≠ 0 := fun β => by cases β <;> assumption
  have expand:FamA.fam6 B (intA (X := fun _ => X) fun _:Fin n => S+T) =
      ∑ k:Fin (n+1), FamA.fam6 B (∑ σ:{σ // mat112 σ = k}, t σ) := by
    funext z w x
    simp only [Finset.sum_apply, FamA.fam6, Fintype.sum_fiberwise mat112 fun σ => t σ x]
    simp only [t, intA]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i β => cond β S T fun v => x v i]
    simp
  have h1 := famInt ψ (T := fun _:Fin n => S+T) (fun _ => h) y
  have h0 := (famIff (B := B)).2 (intNeZero (X := fun _ => X) (T := fun _:Fin n => S+T) fun _ => h)
  rw [expand] at h1 h0
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [← h1, one_mul]
  refine (infLeHt ψ hG _ y (fun k hk => ?_) h0).trans_eq (by rw [Fintype.card_fin])
  obtain ⟨σ₀⟩:Nonempty {σ // mat112 σ = k} := by
    by_contra hNeA
    rw [not_nonempty_iff] at hNeA
    exact hk (by rw [sum_of_isEmpty]; rfl)
  have:Nonempty {σ // mat112 σ = k} := ⟨σ₀⟩
  have r1: ∀ σ:{σ // mat112 σ = k}, RatTens (t σ) (t σ₀) := fun σ => by
    obtain ⟨e, he⟩ := exCardEqCompl (σ.2.trans σ₀.2.symm)
    refine RatTens.sub' (fun v a i => a (e i)) fun x => ?_
    simp only [t, intA, ← he]
    exact (e.prod_comp fun i => cond (σ.1 i) S T fun v => x v i).symm
  have r2:RatTens (eqTens (A := {σ // mat112 σ = k}) (univ:Finset V)) (tensPow n (eqTens (A := Bool) univ)) :=
    (embCardLe _ (Fintype.card_subtype_le _)).rkBd.trans (ofIsomorphicEquiv3 univ n).2.rkBd
  refine (valNonnegLe ψ (ZXH.zFam5 (RatTens.mprA r1))).trans ?_
  rw [fam16 ψ (neIffArbitrary _) (intNeZero fun i => hc _), mul_add, add_comm]
  refine add_le_add ?_ ((valNonnegLe ψ (ZXH.zFam5 r2)).trans_eq ?_)
  · rw [famInt ψ fun i => hc _]
    refine (sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
    cases σ₀.1 i
    exacts [le_max_right .., le_max_left ..]
  · rw [intId4, famInt ψ fun _ => neIffArbitrary _]; simp
/-- 选取F满足ψ.StrictDer -/
theorem logE14 (hG:0 < G): ∃ F:TensVal P, ψ.StrictDer F id id :=
  ⟨{ val := fun x => ψ.val (FamA.fam6 B x.T) x.y
     zero := fun y => ψ.zero y
     mono := fun _ _ _ h _ => valNonnegLe ψ (ZXH.zFam5 h)
     mul := fun _ _ y hS hT => fam16 ψ hS hT y
     push := fun h _ y h0 => ψ.push h y (famIff.2 h0)
     add := fun _ _ y hS hT h => famLeMax ψ hG y hS hT h
     const := fun T y h => ψ.rulesCondition T y h }, fun _ _ => rfl⟩
omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
/-- 选取u满足θ' -/
theorem mulEqEquiv (T:FamA B Z W V X) (m ν:ℕ)
    (u:Fin m → B → (Fin ν → Z) → Fin ν → W) (θ:Fin m → B → (Fin ν → Z) → ℚ)
    (hθ: ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x: ∀ v, Fin (m*ν) → X v,
      (T.rkEqSm (m*ν)).fderivEqMul u' θ' x =
        ∏ s, (T.rkEqSm ν).fderivEqMul (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) := by
  classical
  refine ⟨fun b z k => u (finProdFinEquiv.symm k).1 b (fun i => z (finProdFinEquiv ((finProdFinEquiv.symm k).1, i)))
    (finProdFinEquiv.symm k).2, fun b z => ∏ s, θ s b fun i => z (finProdFinEquiv (s, i)), fun b z => ?_,
    fun x => ?_⟩
  · by_cases h: ∀ s, θ s b (fun i => z (finProdFinEquiv (s, i))) = 1
    · exact Or.inr (prod_eq_one fun s _ => h s)
    · obtain ⟨s, hs⟩ := not_forall.1 h
      exact Or.inl (prod_eq_zero (mem_univ s) ((hθ ..).resolve_right hs))
  · let e:(B → Fin (m*ν) → Z) ≃ (Fin m → B → Fin ν → Z) :=
      { toFun := fun z s b i => z b (finProdFinEquiv (s, i))
        invFun := fun z b k => z (finProdFinEquiv.symm k).1 b (finProdFinEquiv.symm k).2
        left_inv := fun z => by funext b k; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
        right_inv := fun z => by funext s b i; simp only [Equiv.symm_apply_apply] }
    simp only [FamA.fderivEqMul, FamA.rkEqSm]
    rw [prod_univ_sum, Fintype.piFinset_univ, ← e.sum_comp]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, prod_comm (s := (univ:Finset B)), ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
    rfl
end APF.FlatR.TensFamVal
end
end

/- P.M13000 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.TensFamVal
variable {B P Z W V Z' W' V' A M:Type} {X:V → Type} {X':V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G:ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ:FamNode P B G)
/-- 分类证明hqEq -/
theorem hqEq {α:Type} {p q:Prop} {hp:Decidable p} {hq:Decidable q} (h:p ↔ q) {a b:α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hq':q <;> simp [h, hq']
/-- 核对@ite ℚ r hr 1 0与积相等 -/
theorem mul268 {p q r:Prop} {hp:Decidable p} {hq:Decidable q} {hr:Decidable r} (h:r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp':p <;> by_cases hq':q <;> simp [h, hp', hq']
/-- 核对@ite ℚ p hp a 0与积相等 -/
theorem mul592 {p q:Prop} {hp:Decidable p} {hq:Decidable q} (h:p ↔ q) {a:ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hq':q <;> simp [h, hq']
omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
/-- 化简得ZXH S y' T y -/
theorem ZXH.locUniv [Fintype V'] {S:FamA B Z' W' V' X'} {T:FamA B Z W V X} {y':V' → P} {y:V → P}
    (e:Z' ≃ Z) (κ:W' → W) (a: ∀ v, X' v → ℚ) {g:(∀ v, X' v) → ∀ v, X v} (hg:ProdSort2 y' y g)
    (h: ∀ z w x, S z w x = (∏ v, a v (x v))*T (fun b => e (z b)) (fun b => κ (w b)) (g x)):ZXH S y' T y := by
  classical
  refine ZXH.zXY2 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) ((Loc.inlMemInr univ (L := fun v x _ => a v (x v))
    fun v _ => ProdSort.detLog (p := y' v) fun x x' _ _ h _ => by rw [h v rfl]).mul (Loc.subst hg)) fun z w x => ?_
  rw [h, detEqMul]; simp
omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
/-- 反证得ZXH S y' T y -/
theorem ZXH.inrInvFun [Nonempty Z'] {S:FamA B Z' W' V' X'} {T:FamA B Z W V X} {y':V' → P} {y:V → P}
    (j:B → Z' → Z) (D:B → Set Z') (hj: ∀ b, (D b).InjOn (j b)) (κ:W' → W) {K} (hK:Loc y' y K)
    (h: ∀ z w x, S z w x = if ∀ b, z b ∈ D b then det4 K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    ZXH S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b z _ => if z ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← famEqRange]
  funext z w x
  simp only [h, famZ, kerRange, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  rw [sum_eq_single (fun b => j b (z b)) (fun z' _ hz => ?_) (by simp)]
  · by_cases hD: ∀ b, z b ∈ D b
    · rw [ite_eq_left hD, ite_eq_left fun b => (hj b).leftInvOn_invFunOn (hD b),
        ite_eq_left fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    · rw [ite_eq_right hD]
      split_ifs with h1 h2
      · exact absurd (fun b => h1 b ▸ Function.invFunOn_mem (h2 b)) hD
      · simp
      · rfl
  · split_ifs with h1 h2
    · exact absurd (funext fun b => by rw [← h1 b, Function.invFunOn_eq (h2 b)]) hz
    · simp
    · rfl
/-- 由open构造lab -/
def lab (node:A → B) (DenAct:B → Finset M):FamA B M Unit A fun _ => M := fun z _ x => open Classical in
  if (∀ b, z b ∈ DenAct b) ∧ ∀ a, x a = z (node a) then 1 else 0
omit [DecidableEq B] [DecidableEq A] [Fintype M] in
/-- 化简得lab node DenAct≠0 -/
theorem labNeZero (node:A → B) {DenAct:B → Finset M} (h: ∀ b, (DenAct b).Nonempty):lab node DenAct ≠ 0 := by
  choose z hz using h
  exact iffNeIffZeroApply.2 ⟨z, default, fun a => z (node a), by simp [lab, hz]⟩
omit [Fintype W] in
/-- 按定义验证ZXH -/
theorem nodeLab (T:FamA B Z W V X) (node:A → B) (DenAct:B → Finset M) (y:V ⊕ A → P) :
    ZXH (T.famSetoidMem node DenAct) y (fam8 T (lab node DenAct)) y :=
  ZXH.zXY (.refl _) (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => mul592 Iff.rfl
omit [Fintype W] in
/-- 按定义验证ZXH -/
theorem labNode (T:FamA B Z W V X) (node:A → B) (DenAct:B → Finset M) (y:V ⊕ A → P) :
    ZXH (fam8 T (lab node DenAct)) y (T.famSetoidMem node DenAct) y :=
  ZXH.zXY (.refl _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (mul592 Iff.rfl).symm
omit [Fintype M] in
/-- 用hj推出ZXH -/
theorem labNode2 {M':Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node:A → B) (pos:A → P)
    {DenAct:B → Finset M} {finiteSet_9:B → Finset M'} (h: ∀ b, (DenAct b).card ≤ (finiteSet_9 b).card) :
    ZXH (lab node DenAct) pos (lab node finiteSet_9) pos := by
  classical
  choose j hm hj using fun b => (DenAct b).finite_toSet.exists_injOn_of_encard_le (t := (finiteSet_9 b:Set M'))
    (by simpa using h b)
  refine ZXH.inrInvFun j (fun b => DenAct b) hj id ((Loc.inlMemInr univ
    (L := fun a (x:A → M) (_:A → M') => if x a ∈ DenAct (node a) then (1:ℚ) else 0) fun a _ =>
    ProdSort.detLog (p := pos a) fun x x' _ _ h _ => by simp only [h a rfl]).mul
    (Loc.subst (ProdSort2.keyMvP (h := id) (fun _ => rfl) fun a => j (node a)))) fun z w x => ?_
  rw [detEqMul]
  simp only [lab, prod_ite_zero, prod_const_one, mem_univ, forall_const, mem_coe, id]
  by_cases hz: ∀ b, z b ∈ DenAct b
  · have hz': ∀ b, j b (z b) ∈ finiteSet_9 b := fun b => hm b (hz b)
    simp only [hz, hz', implies_true, true_and, ite_true, ite_zero_mul_ite_zero, mul_one]
    refine hqEq ⟨fun H => ⟨fun a => H a ▸ hz _, fun a => by rw [H a]⟩, fun H a => ?_⟩
    exact hj _ (H.1 a) (hz _) (H.2 a)
  · simp [hz]
/-- 构造ZXH所需见证 -/
theorem labGtPos {M':Type} [Fintype M'] (node:A → B) (pos:A → P) (DenAct:B → Finset M)
    (finiteSet_9:B → Finset M') :
    ZXH (lab node fun b => DenAct b ×ˢ finiteSet_9 b) pos ((lab node DenAct).kronMapEqTr (lab node finiteSet_9)) pos ∧
      ZXH ((lab node DenAct).kronMapEqTr (lab node finiteSet_9)) pos (lab node fun b => DenAct b ×ˢ finiteSet_9 b) pos := by
  have key: ∀ z w w' x, (lab node fun b => DenAct b ×ˢ finiteSet_9 b) z w x = (lab node DenAct).kronMapEqTr (lab node finiteSet_9) z w' x := by
    intro z w w' x
    refine mul268 ?_
    simp only [mem_product, Prod.ext_iff, forall_and]
    tauto
  exact ⟨ZXH.zXY (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => key ..,
    ZXH.zXY (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (key ..).symm⟩
/-- 按条件分段定义univ9 -/
def univ9 (b b':B):Finset Bool := if b' = b then univ else {false}
omit [Fintype B] in
/-- 用b'刻画量化式 -/
theorem falseE {b:B} {z:B → Bool}:(∀ b', z b' ∈ univ9 b b') ↔ ∀ b', b' ≠ b → z b' = false :=
  forall_congr' fun b' => by by_cases h:b' = b <;> simp [univ9, h]
/-- 用H推出ZXH -/
theorem famGtPos (node:A → B) (pos:A → P) (b:B) :
    ZXH (FamA.fam18 b {a // node a = b}) (fun a => pos a) (lab node (univ9 b)) pos := by
  refine ZXH.zXY (.refl _) id (g := fun x a => if h:node a = b then x ⟨a, h⟩ else false)
    (fun a x x' H => ?_) fun z _ x => ?_
  · by_cases h:node a = b
    · simp only [h, dite_true]; exact H ⟨a, h⟩ rfl
    · simp only [h, dite_false]
  · simp only [FamA.fam18, lab, falseE, Equiv.refl_apply]
    refine hqEq (and_congr_right fun hz => ⟨fun H a => ?_, fun H a => ?_⟩)
    · by_cases h:node a = b
      · simp only [h, dite_true]; exact H ⟨a, h⟩
      · simp only [h, dite_false]; exact (hz _ h).symm
    · simpa only [a.2, dite_true] using H a
/-- 用H推出ZXH -/
theorem labGtPos2 (node:A → B) (pos:A → P) (b:B) :
    ZXH (lab node (univ9 b)) pos (FamA.fam18 b {a // node a = b}) fun a => pos a := by
  classical
  refine ZXH.locUniv (.refl _) id (fun a x => if node a ≠ b → x = false then 1 else 0)
    (ProdSort2.keyMvP (h := Subtype.val) (fun _ => rfl) fun _ => id) fun z _ x => ?_
  simp only [FamA.fam18, lab, falseE, Equiv.refl_apply, prod_ite_zero, prod_const_one, mem_univ,
    forall_const, id]
  refine mul268 ?_
  refine ⟨fun ⟨hz, H⟩ => ⟨fun a h => (H a).trans (hz _ h), hz, fun a => (H a).trans (by rw [a.2])⟩,
    fun ⟨H, hz, H'⟩ => ⟨hz, fun a => ?_⟩⟩
  by_cases h:node a = b
  · rw [h]; exact H' ⟨a, h⟩
  · rw [H a h, hz _ h]
/-- 反证得a≤b -/
theorem aLeB15 {a b C:ℝ} (h: ∀ n:ℕ, n*a ≤ n*b+C):a ≤ b := by
  by_contra hab
  have hp:0 < a-b := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C/(a-b))
  rw [div_lt_iff₀ hp] at hn
  linarith [h n]
/-- 推出μ k=μ 2/Real.log 2*Real.log k -/
theorem log104 (μ:ℕ → ℝ) (mul: ∀ a b, 0 < a → 0 < b → μ (a*b) = μ a+μ b)
    (mono: ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k:ℕ} (hk:0 < k):μ k = μ 2/Real.log 2*Real.log k := by
  have one:μ 1 = 0 := by have := mul 1 1 one_pos one_pos; rw [mul_one] at this; linarith
  have rkEqSm: ∀ a n:ℕ, 0 < a → μ (a^n) = n*μ a := fun a n ha => by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, mul _ _ (by positivity) ha, ih]; push_cast; ring
  have l2A:0 < Real.log 2 := Real.log_pos one_lt_two
  have hc:0 ≤ μ 2/Real.log 2 := div_nonneg (one ▸ mono 1 2 one_pos one_le_two) l2A.le
  have e2:μ 2 = μ 2/Real.log 2*Real.log 2 := (div_mul_cancel₀ _ l2A.ne').symm
  set c := μ 2/Real.log 2
  have key: ∀ n:ℕ, ∃ j:ℕ, j*μ 2 ≤ n*μ k ∧ n*μ k ≤ (j+1)*μ 2 ∧
      j*Real.log 2 ≤ n*Real.log k ∧ n*Real.log k ≤ (j+1)*Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hk n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (k^n)).le
    set j := Nat.log 2 (k^n)
    have a1 := mono _ _ (by positivity) h1
    have a2 := mono _ _ (by positivity) h2
    have b1A := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1)
    have b2A := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h2)
    rw [rkEqSm _ _ two_pos, rkEqSm _ _ hk] at a1 a2
    push_cast at a2 b1A b2A
    rw [Real.log_pow, Real.log_pow] at b1A b2A
    push_cast at b2A
    exact ⟨j, a1, a2, b1A, b2A⟩
  refine le_antisymm (aLeB15 (C := μ 2) fun n => ?_) (aLeB15 (C := μ 2) fun n => ?_)
  · obtain ⟨j, -, a2, b1A, -⟩ := key n
    have := mul_le_mul_of_nonneg_left b1A hc
    rw [e2] at a2 ⊢; linarith
  · obtain ⟨j, a1, -, -, b2A⟩ := key n
    have := mul_le_mul_of_nonneg_left b2A hc
    rw [e2] at a1 ⊢; linarith
/-- 用映射定义univSup16 -/
def univSup16 (m:B → ℕ) (b:B):Finset (Fin (univ.sup m+1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _):m b ≤ univ.sup m+1))
omit [DecidableEq B] in
/-- 化简得(univSup16 m b).card=m b -/
theorem univSup4 (m:B → ℕ) (b:B):(univSup16 m b).card = m b := by simp [univSup16]
/-- 核对lab对val的影响 -/
theorem lab13 {M':Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node:A → B) (pos:A → P)
    {DenAct:B → Finset M} {finiteSet_9:B → Finset M'} (h: ∀ b, (DenAct b).card = (finiteSet_9 b).card) :
    ψ.val (lab node DenAct) pos = ψ.val (lab node finiteSet_9) pos :=
  suppEqStep ψ (labNode2 node pos fun b => (h b).le) (labNode2 node pos fun b => (h b).ge)
/-- 将ψ.val展开为对数和 -/
theorem labEqNode (node:A → B) (pos:A → P) {DenAct:B → Finset M} (hM: ∀ b, (DenAct b).Nonempty) :
    ψ.val (lab node DenAct) pos = ∑ b, ψ.I b (fun a:{a // node a = b} => pos a)*Real.log (DenAct b).card := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b₀⟩⟩
  · rw [sum_of_isEmpty]
    refine le_antisymm ((valNonnegLe ψ ?_).trans (valEqZero321 ψ 1 Empty.elim).le) (valNonneg3 ..)
    refine ZXH.zXY2 (fun b => isEmptyElim b) (fun _ _ => id) (fun _ _ _ => 1) Loc.ackMem fun z w x => ?_
    have:IsEmpty A := node.isEmpty
    simp [lab, det4, smMemSr, FamA.fam6]
  have:Nonempty M := ⟨(hM b₀).choose⟩
  let lam:(B → ℕ) → ℝ := fun m => ψ.val (lab node (univSup16 m)) pos
  have ne: ∀ {m:B → ℕ}, (∀ b, 0 < m b) → lab node (univSup16 m) ≠ 0 := fun h =>
    labNeZero node fun b => card_pos.1 (by rw [univSup4]; exact h b)
  have mul: ∀ m m':B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) → lam (m*m') = lam m+lam m' := fun m m' h h' => by
    rw [← ψ.mul pos (ne h) (ne h'), ← suppEqStep ψ (labGtPos ..).1 (labGtPos ..).2]
    exact lab13 ψ node pos fun b => by simp [univSup4]
  have mono: ∀ m m':B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    valNonnegLe ψ (labNode2 node pos fun b => by simpa only [univSup4] using h b)
  have pos1: ∀ (b:B) (k:ℕ), 0 < k → ∀ b', 0 < Pi.mulSingle (M := fun _ => ℕ) b k b' := fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs; exacts [hk, one_pos]
  have single: ∀ b k, 0 < k → lam (Pi.mulSingle b k) =
      ψ.I b (fun a:{a // node a = b} => pos a)*Real.log k := fun b k hk => by
    have := log104 (fun k => lam (Pi.mulSingle b k))
      (fun a a' ha ha' => by rw [Pi.mulSingle_mul]; exact mul _ _ (pos1 b a ha) (pos1 b a' ha'))
      (fun a a' _ h => mono _ _ (Pi.mulSingle_le_mulSingle.2 h)) hk
    rw [this, FamNode.I, suppEqStep ψ (famGtPos node pos b) (labGtPos2 node pos b)]
    congr 2
    refine lab13 ψ node pos fun b' => ?_
    rw [univSup4, Pi.mulSingle_apply, univ9]
    split_ifs <;> simp
  have all: ∀ (m:B → ℕ), (∀ b, 0 < m b) → ∀ s:Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) = ∑ b ∈ s, lam (Pi.mulSingle b (m b)) := fun m hm s => by
    induction s using Finset.induction_on with
    | empty =>
      have := mul 1 1 (fun _ => one_pos) fun _ => one_pos
      rw [mul_one] at this
      rw [prod_empty, sum_empty]; linarith
    | insert b s hb ih =>
      rw [prod_insert hb, sum_insert hb, mul _ _ (pos1 b _ (hm b)), ih]
      intro b'
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => pos1 i _ (hm i) b'
  have := all (fun b => (DenAct b).card) (fun b => card_pos.2 (hM b)) univ
  rw [Finset.univ_prod_mulSingle] at this
  rw [lab13 ψ node pos fun b => (univSup4 (fun b => (DenAct b).card) b).symm]
  exact this.trans (sum_congr rfl fun b _ => single b _ (card_pos.2 (hM b)))
/-- 将ψ.val化为和 -/
theorem nodeE {T:FamA B Z W V X} (h0:T ≠ 0) (y:V → P) (node:A → B)
    (pos:A → P) (DenAct:B → Finset M) (hM: ∀ b, (DenAct b).Nonempty) :
    ψ.val (T.famSetoidMem node DenAct) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a:{a // node a = b} => pos a)*Real.log (DenAct b).card := by
  rw [suppEqStep ψ (nodeLab ..) (labNode ..), famEqAdd ψ h0 (labNeZero node hM), labEqNode ψ node pos hM]
/-- 素数泛函中有0≤ψ.I b pos -/
theorem posNonneg (b:B) (pos:A → P):0 ≤ ψ.I b pos := div_nonneg (valNonneg3 ..) (Real.log_pos one_lt_two).le
/-- 逐点，比较I在pos∘f和pos处 -/
theorem posBd4 {A':Type} [Fintype A'] [DecidableEq A'] (b:B) (pos:A → P) (f:A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (valNonnegLe ψ ?_) (Real.log_pos one_lt_two).le
  refine ZXH.zXY2 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (Loc.inlMemInr univ
    (L := fun a (x':A' → Bool) (x:A → Bool) => if x' a = x (f a) then (1:ℚ) else 0) fun a _ =>
    ProdSort.detLog (p := pos (f a)) fun x x' _ _ h h' => by simp only [h a rfl, h' (f a) rfl]) fun z w x => ?_
  simp only [det4, prod_const_one, one_mul, Equiv.refl_apply]
  rw [sum_eq_single (fun _ => z b) (fun x' _ hx => ?_) (by simp)]
  · simp only [FamA.fam18, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one,
      implies_true, and_true]
    exact hqEq and_comm
  · rw [FamA.fam18, ite_eq_right fun h => hx (funext h.2), mul_zero]
/-- 改写证pos∘f换成pos不改变I -/
theorem posE {A':Type} [Fintype A'] [DecidableEq A'] (b:B) (pos:A → P) {f:A' → A}
    (hf:Function.Surjective f):ψ.I b (pos ∘ f) = ψ.I b pos := by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  refine le_antisymm (posBd4 ψ b pos f) ?_
  have := posBd4 ψ b (pos ∘ f) g
  rwa [Function.comp_assoc, hg.comp_eq_id, Function.comp_id] at this
/-- 逐点得F.g pos≤ψ.I b pos -/
theorem posBd3 {F:TensVal P} (hF:ψ.StrictDer F id id) (b:B) (pos:A → P):F.g pos ≤ ψ.I b pos := by
  rcases isEmpty_or_nonempty A with _ | ⟨⟨a₀⟩⟩
  · rw [TensVal.g, F.const _ _ fun u => isEmptyElim u, zero_div]
    exact posNonneg ..
  refine div_le_div_of_nonneg_right ((hF _ pos).symm.trans_le ?_) (Real.log_pos one_lt_two).le
  have:eqTens (A := Bool) (univ:Finset A) = (FamA.fam18 b A).fderivEqMul (fun _ _ => ()) fun _ _ => 1 := by
    funext x
    simp only [FamA.fderivEqMul, prod_const_one, one_mul]
    rw [sum_eq_single (Pi.single b (x a₀)) (fun z _ hz => ?_) (by simp)]
    · simp only [eqTens, FamA.fam18, mem_univ, forall_const, Pi.single_eq_same]
      exact hqEq ⟨fun h => ⟨fun b' hb => Pi.single_eq_of_ne hb _, fun a => h a a₀⟩,
        fun h u v => (h.2 u).trans (h.2 v).symm⟩
    · refine ite_eq_right fun h => hz (funext fun b' => ?_)
      by_cases hb:b' = b
      · rw [hb, Pi.single_eq_same, h.2 a₀]
      · rw [Pi.single_eq_of_ne hb, h.1 b' hb]; rfl
  rw [this]
  exact famBd ..
end APF.FlatR.TensFamVal
end
end

/- P.M21785 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.TensFamVal
/-- FamInter含Z及W -/
structure FamInter (P B:Type):Type 1 where
  Z:Type
  W:Type
  V:Type
  X:V → Type
  [zMod_35:Fintype Z]
  [hSubRel:Fintype W]
  [gramA:Fintype V]
  [gram2:DecidableEq V]
  [hFinPlaceE: ∀ v, Fintype (X v)]
  T:FamA B Z W V X
  y:V → P
/-- 实现projectionType40实例 -/
instance gi808x24x0:projectionType40 @FamInter.zMod_35 := @FamInter.zMod_35
/-- 实现projectionType40实例 -/
instance gi808x24x1:projectionType40 @FamInter.hSubRel := @FamInter.hSubRel
/-- 实现projectionType40实例 -/
instance gi808x24x2:projectionType40 @FamInter.gramA := @FamInter.gramA
/-- 实现projectionType40实例 -/
instance gi808x24x3:projectionType40 @FamInter.gram2 := @FamInter.gram2
/-- 实现projectionType40实例 -/
instance gi808x24x4:projectionType40 @FamInter.hFinPlaceE := @FamInter.hFinPlaceE
variable {B P:Type} [Fintype B] [DecidableEq B]
omit [Fintype B] [DecidableEq B] in
/-- 逐点证fam8保持加法 -/
theorem add924 {Z W V Z' W' V':Type} {X:V → Type} {X':V' → Type} (U:FamA B Z' W' V' X')
    (S T:FamA B Z W V X):fam8 U (S+T) = fam8 U S+fam8 U T := by
  funext z w x; simp only [fam8, single2, Pi.add_apply, mul_add]
/-- 按定义验证ZXH -/
theorem reflLog [Nonempty P] (c:ℚ) {c':ℚ} (h:c' ≠ 0) (y:Empty → P):ZXH (smMemSr B c) y (smMemSr B c') y :=
  ZXH.zXY2 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun _ _ => c/c')
    (ProdSort.detLog (p := Classical.arbitrary P) fun _ _ _ _ _ _ => rfl) fun _ _ _ => by
      simp [smMemSr, FamA.fam6, det4, h]
namespace FamInter
/-- 赋予FamInter P B乘法 -/
instance:Mul (FamInter P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, setoidMem S.X T.X, fam8 S.T T.T, Sum.elim S.y T.y⟩⟩
/-- 赋予FamInter P B单位元 -/
instance:One (FamInter P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, smMemSr B 1, Empty.elim⟩⟩
/-- 以S.Z为首项构造exEncArr -/
abbrev exEncArr (S:FamInter P B) (T:FamA B S.Z S.W S.V S.X):FamInter P B := ⟨S.Z, S.W, S.V, S.X, T, S.y⟩
/-- 要求ZXH S.T S.y T.T T.y -/
def Le (S T:FamInter P B):Prop := ZXH S.T S.y T.T T.y
/-- 用基数定义size -/
def size (S:FamInter P B):ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)
variable {S T U:FamInter P B}
/-- 素数泛函中有S.Le U -/
theorem Le.trans (h:S.Le T) (h':T.Le U):S.Le U := ZXH.trans h h'
/-- 素数泛函中有(U*S).Le (U*T) -/
theorem Le.pivotA (h:S.Le T) (U:FamInter P B):(U*S).Le (U*T) := ZXH.zFam2 h
/-- 素数泛函中有(S*T).Le (T*S) -/
theorem zX11 (S T:FamInter P B):(S*T).Le (T*S) := ZXH.zFam6
/-- 素数泛函中有(S*U).Le (T*U) -/
theorem Le.zXH (h:S.Le T) (U:FamInter P B):(S*U).Le (T*U) := ZXH.zFam h
/-- 分情形得(S*T*U).Le (S*(T*U)) -/
theorem equivAssoc (S T U:FamInter P B):(S*T*U).Le (S*(T*U)) :=
  ZXH.zXY (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => liE (fun v => a (.inl (.inl v))) (liE (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..
/-- 推出(S*(T*U)).Le (S*T*U) -/
theorem zX10 (S T U:FamInter P B):(S*(T*U)).Le (S*T*U) :=
  (zX11 ..).trans <| ((zX11 T U).zXH S).trans <| (equivAssoc U T S).trans <|
    (zX11 ..).trans ((zX11 T S).zXH U)
/-- 推出(S*(T*U)).Le (T*(S*U)) -/
theorem act10 (S T U:FamInter P B):(S*(T*U)).Le (T*(S*U)) :=
  (zX10 ..).trans (((zX11 S T).zXH U).trans (equivAssoc ..))
/-- 按定义得(S*1).Le S -/
theorem equivUnit (S:FamInter P B):(S*1).Le S :=
  ZXH.zXY (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v)) (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _
/-- 分情形得S.Le (S*1) -/
theorem equivUnit2 (S:FamInter P B):S.Le (S*1) :=
  ZXH.zXY (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := fun a => liE a fun _ => ())
    (fun v a a' H => by rcases v with v | v; exacts [H v rfl, rfl]) fun _ _ _ => (mul_one _).symm
/-- 素数泛函中有(1*S).Le S -/
theorem zX9 (S:FamInter P B):(1*S).Le S := (zX11 ..).trans (equivUnit S)
/-- 素数泛函中有S.Le (1*S) -/
theorem zX7 (S:FamInter P B):S.Le (1*S) := (equivUnit2 S).trans (zX11 ..)
/-- 推出(S.exEncArr (evalE2 i c)).Le 1 -/
theorem eval77 [Nonempty P] (S:FamInter P B) (i c):(S.exEncArr (evalE2 i c)).Le 1 :=
  (zEval i c S.y Empty.elim).trans (reflLog c one_ne_zero _)
/-- 素数泛函中有Le 1 S -/
theorem logBd2 [Nonempty P] (h:S.T ≠ 0):Le 1 S :=
  let ⟨z, w, x, h⟩ := iffNeIffZeroApply.1 h
  (reflLog 1 h _).trans (zX8 S.T S.y Empty.elim z w x)
end FamInter
/-- 要求MonoInter含nonneg及mono -/
structure MonoInter (f:FamInter P B → ℝ):Prop where
  nonneg: ∀ S, 0 ≤ f S
  mono: ∀ S T, S.Le T → f S ≤ f T
  add: ∀ (S:FamInter P B) (T T':FamA B S.Z S.W S.V S.X), f (S.exEncArr (T+T')) ≤ f (S.exEncArr T)+f (S.exEncArr T')
/-- 由单调性证双向比较得f S=f T -/
theorem MonoInter.congr {f:FamInter P B → ℝ} (h:MonoInter f) {S T:FamInter P B} (h1:S.Le T) (h2:T.Le S):f S = f T :=
  le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)
/-- 对t归纳得f S≤(S.size+1)*f 1 -/
theorem MonoInter.szBd3 [Nonempty P] {f:FamInter P B → ℝ} (h:MonoInter f) (S:FamInter P B):f S ≤ (S.size+1)*f 1 := by
  classical
  have key: ∀ t:Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.exEncArr (∑ i ∈ t, evalE2 i (S.T i.1 i.2.1 i.2.2))) ≤ (t.card+1)*f 1 := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using h.mono (S.exEncArr 0) 1 ZXH.aevalIff
    | insert i t hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi]
      have := h.mono _ _ (S.eval77 i (S.T i.1 i.2.1 i.2.2))
      refine (h.add ..).trans ?_
      push_cast; linarith
  have := key univ
  rwa [← tEqEval] at this
/-- 构造MulSec.Cone所需见证 -/
theorem coneGtSz [Nonempty P]:MulSec.Cone (fun S:FamInter P B => (S.size+1:ℝ)) {f | MonoInter f} where
  closed := by
    have:{f:FamInter P B → ℝ | MonoInter f} = (⋂ S, {f | 0 ≤ f S}) ∩ ((⋂ S, ⋂ T, ⋂ _:FamInter.Le S T, {f | f S ≤ f T}) ∩
        ⋂ S:FamInter P B, ⋂ T, ⋂ T', {f | f (S.exEncArr (T+T')) ≤ f (S.exEncArr T)+f (S.exEncArr T')}) := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [this]
    exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter <|
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)).inter <|
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S => add_nonneg (hf.1 S) (hg.1 S), fun S T h => add_le_add (hf.2 S T h) (hg.2 S T h),
    fun S T T' => by have := hf.3 S T T'; have := hg.3 S T T'; simp only [Pi.add_apply]; linarith⟩
  smul f hf a ha := ⟨fun S => mul_nonneg ha (hf.1 S), fun S T h => mul_le_mul_of_nonneg_left (hf.2 S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.3 S T T') ha).trans_eq (mul_add ..)⟩
  tr f hf U := ⟨fun S => hf.1 _, fun S T h => hf.2 _ _ (h.pivotA U), fun S T T' => by
    have := hf.3 (U*S) (fam8 U.T T) (fam8 U.T T')
    rwa [← add924] at this⟩
  comm f hf S T U := MonoInter.congr hf (FamInter.act10 ..) (FamInter.act10 ..)
  one f hf S := MonoInter.congr hf S.equivUnit S.equivUnit2
  valLePow f hf U := ⟨hf.1 U, MonoInter.szBd3 hf U⟩
/-- 逐点证使ψ.val与对数相等 -/
theorem log36 [Nonempty P] {G:ℝ} (hG:0 < G) {g:FamInter P B → ℝ} (h:MonoInter g) (h1:g 1 = 1)
    (hm: ∀ S U, g (S*U) = g S*g U) :
    ∃ ψ:FamNode P B G, ∀ S:FamInter P B, S.T ≠ 0 → ψ.val S.T S.y = G*Real.log (g S) := by
  classical
  have pos: ∀ S:FamInter P B, S.T ≠ 0 → 0 < g S := fun S hS =>
    zero_lt_one.trans_le (h1 ▸ h.mono _ _ (FamInter.logBd2 hS))
  have evalNe: ∀ S T:FamInter P B, S.Le T → S.T ≠ 0 →
      (if S.T = 0 then 0 else G*Real.log (g S)) ≤ if T.T = 0 then 0 else G*Real.log (g T) := fun S T H hS => by
    rw [ite_eq_right hS, ite_eq_right (ZXH.lamNeZero H hS)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (pos S hS) (h.mono _ _ H)) hG.le
  refine ⟨⟨fun T y => if T = 0 then 0 else G*Real.log (g ⟨_, _, _, _, T, y⟩), fun y => ite_eq_left rfl,
    fun y H hS => evalNe ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (ZXH.zX2 H) hS,
    fun y H hS => evalNe ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (ZXH.zX6 H) hS, ?_, ?_, ?_, ?_⟩,
    fun S hS => ite_eq_right hS⟩
  · intro Z W Z' W' V X X' _ _ _ _ _ _ _ _ S T y hS hT
    rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right (valNeZero9 hS hT), ← mul_add,
      ← Real.log_mul (pos _ hS).ne' (pos _ hT).ne', ← hm]
    exact congrArg (fun a => G*Real.log a) (h.congr (zFam4 S T y) (zFam3 S T y))
  · intro Z W V V' X _ _ _ _ _ _ _ f T y hT
    exact le_antisymm (evalNe ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, _⟩ (zPush f T y) ((push3 f T y).lamNeZero hT))
      (evalNe ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, y⟩ (push3 f T y) hT)
  · intro V X _ _ _ T y hy
    split_ifs with hT
    · rfl
    obtain ⟨p, hp⟩: ∃ p, ∀ v, y v = p := by
      rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
      exacts [⟨Classical.arbitrary P, fun v => isEmptyElim v⟩, ⟨y v, fun u => hy u v⟩]
    have:FamInter.Le ⟨_, _, _, _, FamA.fam6 B T, y⟩ 1 :=
      ZXH.zXY2 (T := smMemSr B 1) (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun a _ => T a)
        (ProdSort.detLog (p := p) fun a a' _ _ H _ => congrArg T (funext fun v => H v (hp v))) fun _ _ _ => by
          simp [smMemSr, FamA.fam6, det4]
    rw [h.congr this (FamInter.logBd2 hT), h1, Real.log_one, mul_zero]
  · intro Z W V X _ _ _ _ _ S T y hS hT hST
    have e: ∀ U:FamA B Z W V X, U ≠ 0 → Real.exp ((if U = 0 then 0 else G*Real.log (g ⟨_, _, _, _, U, y⟩))/G) =
        g ⟨_, _, _, _, U, y⟩ := fun U hU => by
      rw [ite_eq_right hU, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (pos _ hU)]
    rw [e _ hS, e _ hT, e _ hST]
    exact h.add ⟨_, _, _, _, S, y⟩ S T
end APF.FlatR.TensFamVal
end
end

/- P.M75384 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.TensFamVal
variable {B P Z W V Z' W' V' A M:Type} {X:V → Type} {X':V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G:ℝ}
variable {P₀ J:Type} [Fintype J]
/-- 用elim定义toLexE -/
def toLexE (p₀:P₀) (y:V → P₀ ⊕ J) (v:V):P₀ := (y v).elim id fun _ => p₀
omit [Fintype V] [DecidableEq V] [Fintype J] in
/-- 改写得toLexE p₀ y v=p -/
theorem pE36 (p₀:P₀) {y:V → P₀ ⊕ J} {v:V} {p:P₀} (h:y v = .inl p):toLexE p₀ y v = p := by
  rw [toLexE, h]; rfl
open Classical in
/-- 逐项，把isLeft2化为连乘 -/
theorem prod73 (y:V → P₀ ⊕ J) (φ:J → (∀ v, X v) → ℚ) (S:(∀ v, X v) → ℚ) :
    isLeft2 y φ S = det4 (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  refine sum_congr rfl fun x' _ => ?_
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_mul, one_mul, zero_mul]
/-- 构造ZXH所需见证 -/
theorem zFam7 (p₀:P₀) {y:V → P₀ ⊕ J} {φ:J → (∀ v, X v) → ℚ} (hφ:InrH y φ)
    (S:(∀ v, X v) → ℚ) :
    ZXH (FamA.fam6 B (isLeft2 y φ S)) (Sum.inl ∘ toLexE p₀ y) (FamA.fam6 B S) y := by
  classical
  rw [prod73]
  refine ZXH.zXRange (T := FamA.fam6 B S) (Loc.mul (Loc.inlMemInr _ fun v _ => ProdSort.detLog (p := y v) ?_)
    (Loc.inlMemInr _ fun j _ => ProdSort.detLog (p := .inr j) fun _ _ b b' _ hb => hφ j b b' hb))
  intro a a' b b' ha hb
  refine hqEq (imp_congr_right fun hvAux => ?_)
  obtain ⟨p, hp⟩ := Sum.isLeft_iff.1 hvAux
  rw [hb v rfl, ha v (by rw [Function.comp, pE36 p₀ hp, hp])]
omit [Fintype V'] [DecidableEq V'] [(v : V') → Fintype (X' v)] in
/-- 选取φ满足InrH -/
theorem locEqDet (p₀:P₀) {y':V' → P₀} {y:V → P₀ ⊕ J} {K:(∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK:Loc (Sum.inl ∘ y') y K) (a₀: ∀ v, X' v) (x₀: ∀ v, X v) :
    ∃ φ K', InrH y φ ∧ Loc y' (toLexE p₀ y) K' ∧ ∀ S, det4 K S = det4 K' (isLeft2 y φ S) := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := hK.prod19 (univ.image Sum.inr)
  have hr:s.toRight = univ := eq_univ_of_forall fun j => mem_toRight.2 (hs (mem_image_of_mem _ (mem_univ j)))
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    ∏ v, if ¬(y v).isLeft → b v = x₀ v then 1 else 0, fun j x x' h => hk _ _ _ _ _ (fun _ _ => rfl) h,
    Loc.mul (Loc.inlMemInr _ fun p _ => ProdSort.detLog (p := p) fun a a' b b' ha hb => ?_)
      (Loc.inlMemInr _ fun v _ => ProdSort.detLog (p := toLexE p₀ y v) fun _ _ b b' _ hb => by simp only [hb v rfl]),
    fun S => funext fun a => ?_⟩
  · exact hk _ _ _ _ _ (fun v hvAux => ha v (Sum.inl_injective hvAux)) fun v hvAux => hb v (pE36 p₀ hvAux)
  simp only [det4, isLeft2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun v => if (y v).isLeft then x v else x₀ v) (fun b _ hb => ?_) (by simp)]
  · rw [ite_eq_left fun v hvAux => (ite_eq_left hvAux).symm, prod_eq_one (s := univ) fun v _ =>
      ite_eq_left fun hvAux => ite_eq_right hvAux, mul_one, hK s subset_rfl,
      prod_sum_eq_prod_toLeft_mul_prod_toRight, hr, mul_assoc]
    congr 1
    · exact prod_congr rfl fun p _ => hk _ _ _ _ _ (fun _ _ => rfl) fun v hvAux => by simp [hvAux]
    · congr 1
      exact prod_congr rfl fun j _ => hk _ _ _ _ _ (fun v hvAux => absurd hvAux Sum.inl_ne_inr) fun _ _ => rfl
  · obtain ⟨v, hvAux⟩ := Function.ne_iff.1 hb
    by_cases h:(y v).isLeft
    · rw [ite_eq_right fun H => hvAux (by rw [ite_eq_left h, H v h]), mul_zero]
    · rw [prod_eq_zero (mem_univ v) (ite_eq_right fun H => hvAux (by rw [ite_eq_right h, H h])), mul_zero, zero_mul]
omit [Fintype W] in
/-- 选取u满足isLeft2 -/
theorem polyNe5 (F:TensVal P₀) (p₀:P₀) {R:(∀ v, X' v) → ℚ} {y':V' → P₀} {T:FamA B Z W V X}
    {y:V → P₀ ⊕ J} (h:ZXH (FamA.fam6 B R) (Sum.inl ∘ y') T y) (h0:R ≠ 0) :
    ∃ u θ φ, InrH y φ ∧ isLeft2 y φ (T.fderivEqMul u θ) ≠ 0 ∧
      F.val (labT R y') ≤ F.val (labT (isLeft2 y φ (T.fderivEqMul u θ)) (toLexE p₀ y)) := by
  obtain ⟨-, -, x₀, -⟩ := iffNeIffZeroApply.1 (h.lamNeZero (famIff.2 h0))
  obtain ⟨a₀, -⟩ := Function.ne_iff.1 h0
  obtain ⟨f, κ, c, K, hK, h⟩ := h.resolve_left (famIff.2 h0)
  obtain ⟨φ, K', hφ, hK', H⟩ := locEqDet p₀ hK a₀ x₀
  rw [famEqFam] at h
  have hR:R = _ := (congrFun (congrFun h default) default).trans (H _)
  refine ⟨_, _, φ, hφ, fun hz => h0 ?_, (congrArg (fun R => F.val (labT R y')) hR).trans_le (polyBd3 F hK' _)⟩
  rw [hR]
  exact (congrArg (det4 K') hz).trans (valEqZero179 _)
/-- 反证证isLeft2与single2换序 -/
theorem elimEqSingle {unitGt:V' → P₀} {y:V → P₀ ⊕ J} {φ:J → (∀ p, setoidMem X' X p) → ℚ}
    (hφ:InrH (Sum.elim (Sum.inl ∘ unitGt) y) φ) (a₀: ∀ v, X' v) (U:(∀ v, X' v) → ℚ) (S:(∀ v, X v) → ℚ) :
    isLeft2 (Sum.elim (Sum.inl ∘ unitGt) y) φ (single2 U S) = single2 U (isLeft2 y (fun j x => φ j (liE a₀ x)) S) := by
  classical
  funext x
  simp only [isLeft2, single2, sum168, mul_sum]
  rw [sum_eq_single (fun v => x (.inl v)) (fun a _ ha => sum_eq_zero fun b _ => ?_) (by simp)]
  · refine sum_congr rfl fun b _ => ?_
    have e: ∀ j, φ j (liE (fun v => x (.inl v)) b) = φ j (liE a₀ b) := fun j => hφ j _ _ fun v hvAux => by
      rcases v with v | v
      exacts [absurd hvAux Sum.inl_ne_inr, rfl]
    simp only [e, inl19, inr9, Sum.forall, implies_true, true_and, Sum.elim_inr, mul_ite, mul_zero]
    rw [mul_left_comm]
  · exact ite_eq_right fun h => ha (funext fun v => h (.inl v) rfl)
/-- 将F.val化为和 -/
theorem poly29 (F:TensVal P) {S:(∀ v, X v) → ℚ} {T:(∀ v, X' v) → ℚ} (hS:S ≠ 0) (hT:T ≠ 0) (y:V → P)
    (y':V' → P):F.val (labT (single2 S T) (Sum.elim y y')) = F.val (labT S y)+F.val (labT T y') :=
  F.inlE21 (W := setoidMem X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')
omit [Fintype W] in
/-- 选取R满足ZXH -/
theorem zXNe (F:TensVal P₀) (p₀:P₀) {E:Type} {Y:E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R:(∀ v, Y v) → ℚ} {yR:E → P₀} {U:(∀ v, X' v) → ℚ} {unitGt:V' → P₀}
    {T:FamA B Z W V X} {y:V → P₀ ⊕ J}
    (h:ZXH (FamA.fam6 B R) (Sum.inl ∘ yR) (fam8 (FamA.fam6 B U) T) (Sum.elim (Sum.inl ∘ unitGt) y)) (h0:R ≠ 0) :
    ∃ R':(∀ v, X v) → ℚ, R' ≠ 0 ∧ ZXH (FamA.fam6 B R') (Sum.inl ∘ toLexE p₀ y) T y ∧
      F.val (labT R yR) ≤ F.val (labT U unitGt)+F.val (labT R' (toLexE p₀ y)) := by
  have h':ZXH (fam8 (FamA.fam6 B U) T) (Sum.elim (Sum.inl ∘ unitGt) y)
      (fun z w => single2 U (T z w):FamA B Z W _ _) (Sum.elim (Sum.inl ∘ unitGt) y) :=
    ZXH.zXY (Equiv.punitProd Z) Prod.snd (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  obtain ⟨u, θ, φ, hφ, hNeA, hle⟩ := polyNe5 F p₀ (h.trans h') h0
  have hc:FamA.fderivEqMul (fun z w => single2 U (T z w):FamA B Z W _ _) u θ = single2 U (T.fderivEqMul u θ) := by
    funext x
    simp only [FamA.fderivEqMul, single2, mul_sum, mul_left_comm]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hNeA
  rw [hc, elimEqSingle hφ fun v => x₀ (.inl v)] at hNeA hle
  have hU:U ≠ 0 := fun hz => hNeA (by funext x; simp [single2, hz])
  have hR':isLeft2 y (fun j x => φ j (liE (fun v => x₀ (.inl v)) x)) (T.fderivEqMul u θ) ≠ 0 :=
    fun hz => hNeA (by funext x; simp [single2, hz])
  refine ⟨_, hR', (zFam7 p₀ (fun j x x' H => hφ j _ _ fun v hvAux => ?_) _).trans (ZXH.fderivEqMul u θ), ?_⟩
  · rcases v with v | v
    exacts [rfl, H v hvAux]
  · rw [← poly29 F hU hR']
    refine hle.trans_eq (congrArg (fun y => F.val (labT _ y)) (funext fun v => ?_))
    rcases v with v | v <;> rfl
end APF.FlatR.TensFamVal
end
end

/- P.M02194 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
export APF.ResGeo (MSS prodMes Loc eventProb LocU Indep moveVar)
/-- 取值为APF.renamingGroup MAI -/
abbrev sgEquiv := APF.renamingGroup MAI
/-- 用上确界定义fderivEqAdd -/
noncomputable def fderivEqAdd {α:Type*} [MeasurableSpace α] (p q:Measure α):ℝ := ⨆ A:Set α, |p.real A-q.real A|
/-- 通过uniformOn构造mes4 -/
noncomputable def mes4 (z:ℝ):Measure ℤ := ProbabilityTheory.uniformOn (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋)
/-- UFTopUnif含U及hU -/
structure UFTopUnif where
  U:Ultrafilter ℕ
  hU:(U:Filter ℕ) ≤ atTop
  J:ℕ → ℝ
  hJA:Tendsto J atTop atTop
  n:ℕ

/-- 取P₀为⌈R.J i^10⌉₊ -/
noncomputable def UFTopUnif.P₀ (R:UFTopUnif) (i:ℕ):ℕ := ⌈R.J i^10⌉₊
/-- 取logA17为Real.log (R.J i)^2 -/
noncomputable def UFTopUnif.logA17 (R:UFTopUnif) (i:ℕ):ℝ := Real.log (R.J i)^2

/-- 取smVarieties为ℕ→MSS→ℤ -/
abbrev smVarieties := ℕ → MSS → ℤ
/-- 取ProjVarsAux为ℕ→sgEquiv -/
abbrev ProjVarsAux := ℕ → sgEquiv
/-- 取unifOnA为ℕ→ℤ -/
abbrev unifOnA := ℕ → ℤ

/-- 按定义得(u•Z) i ω=u i*Z i ω -/
@[simp] theorem mul127 (u:unifOnA) (Z:smVarieties) (i:ℕ) (ω:MSS):(u • Z) i ω = u i*Z i ω := rfl
/-- 为(P:ℕ).Prime给出Fact -/
instance (P:Nat.Primes):Fact (P:ℕ).Prime := ⟨P.2⟩
/-- 赋予(P:ℕ)^n非零性 -/
instance (P:Nat.Primes) (n:ℕ):NeZero ((P:ℕ)^n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
namespace UFTopUnif
variable (R:UFTopUnif)
end UFTopUnif
end APF.Ultralimits
end

/- P.M51599 -/
section
open scoped BigOperators
namespace APF.ResGeo.ExpectConst
open Finset
variable {ι α:Type} [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α]
/-- 化简核对𝔼的等式 -/
theorem update4 (f:(α → ι) → ℝ) (v:α) :
    (𝔼 σ, 𝔼 i, f (Function.update σ v i)) = 𝔼 σ, f σ := by
  let e:(α → ι) × ι ≃ (α → ι) × ι := Function.Involutive.toPerm
    (fun p => (Function.update p.1 v p.2, p.1 v)) fun p => by simp
  have swap := Fintype.expect_equiv e (fun p => f (Function.update p.1 v p.2)) (fun p => f p.1) fun p => rfl
  rw [← univ_product_univ, expect_product, expect_product] at swap
  simpa using swap
variable {K:Type} {ν:ι → K} {π:ℝ}
end APF.ResGeo.ExpectConst
end
