import Mathlib

/-! 通过理想成员关系与次数估计，研究局部坐标中的多项式约束。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M07064 -/
section
namespace APF.ForTranscendental.OffOneLtTwo
/-- 清分母时用指数控制和 -/
theorem powLeExp15 {u N n:ℕ} {C:ℝ} (hu:1 ≤ u) (hn:1 ≤ n) (hC:1 ≤ C) (hN:400*(C*n) ≤ N) :
    (1:ℝ)/2^(N/100+1)+3^N*(1/2^(1100*u))^(N/100+1)*(2^(8*u))^(N-(N/100+1)) ≤
      Real.exp (-C*n) := by
  set A := N/100+1 with hA
  have hAN:N ≤ 100*A := by omega
  have hn':(1:ℝ) ≤ n := by exact_mod_cast hn
  have short3:1 ≤ C*n := one_le_mul_of_one_le_of_one_le hC hn'
  have hN':400 ≤ N := by
    have:(400:ℝ) ≤ N := by linarith
    exact_mod_cast this
  have h2:(3:ℝ)^N*(1/2^(1100*u))^A*(2^(8*u))^(N-A) ≤ 1/2^A := by
    have e3A:(3:ℝ)^N ≤ 2^(2*N) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) N
    have e8:((2:ℝ)^(8*u))^(N-A) ≤ 2^(8*u*N) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have ex:2*N+8*u*N+A ≤ 1100*u*A := by
      have h1:A ≤ N := by omega
      have h3:N ≤ u*N := Nat.le_mul_of_pos_left N hu
      have h4:u*N ≤ u*(100*A) := Nat.mul_le_mul_left u hAN
      nlinarith
    calc (3:ℝ)^N*(1/2^(1100*u))^A*(2^(8*u))^(N-A)
        ≤ 2^(2*N)*(1/2^(1100*u))^A*2^(8*u*N) := by gcongr
      _ = 2^(2*N+8*u*N+A)/2^(1100*u*A)*(1/2^A) := by
        rw [one_div_pow, ← pow_mul, pow_add, pow_add]; field_simp
      _ ≤ 1*(1/2^A) := by
        gcongr
        exact div_le_one_of_le₀ (pow_le_pow_right₀ one_le_two ex) (by positivity)
      _ = 1/2^A := one_mul _
  have h3:(1:ℝ)/2^A+1/2^A = Real.exp (-((N/100:ℕ)*Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, hA, pow_succ]; field_simp; norm_num
  have h4:(N:ℝ) ≤ 100*((N/100:ℕ)+1) := by exact_mod_cast hAN
  have h5 := Real.log_two_gt_d9
  refine (add_le_add le_rfl h2).trans (h3.trans_le (Real.exp_le_exp.2 ?_))
  have h6Aux:3*(C*n) ≤ (N/100:ℕ) := by linarith
  nlinarith
/-- 选取n₀控制对数 -/
theorem logLeMul10 (K a:ℝ) (hK:0 ≤ K) (ha:1 ≤ a) {η:ℝ} (hη:0 < η): ∃ n₀:ℝ, ∀ C ≥ (1:ℝ), ∀ n:ℝ,
    n₀*C^3 ≤ n → K*C^2*Real.log (a*n) ≤ η*n := by
  have hla:0 ≤ Real.log a := Real.log_nonneg ha
  obtain ⟨M, hM1, hM⟩: ∃ M:ℝ, 1 ≤ M ∧ K*(Real.log a+3) ≤ η*M :=
    ⟨max 1 (K*(Real.log a+3)/η), le_max_left .., (div_le_iff₀' hη).1 (le_max_right ..)⟩
  refine ⟨M^3, fun C hC n hn => ?_⟩
  have hMC:1 ≤ M*C := one_le_mul_of_one_le_of_one_le hM1 hC
  have hn0Aux:0 ≤ n := le_trans (by positivity) hn
  obtain ⟨t, ht0Aux, rfl⟩: ∃ t:ℝ, 0 ≤ t ∧ n = t^3 :=
    ⟨n^((3:ℕ):ℝ)⁻¹, by positivity, (Real.rpow_inv_natCast_pow hn0Aux (by norm_num)).symm⟩
  have ht:M*C ≤ t := by
    rw [← mul_pow] at hn
    exact le_of_pow_le_pow_left₀ (by norm_num) ht0Aux hn
  have ht1Aux:1 ≤ t := hMC.trans ht
  have diffExp:Real.log (a*t^3) ≤ (Real.log a+3)*t := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ht1Aux)
    push_cast
    nlinarith
  have hCt:C ≤ t := le_trans (le_mul_of_one_le_left (by positivity) hM1) ht
  calc K*C^2*Real.log (a*t^3) ≤ K*C^2*((Real.log a+3)*t) := by gcongr
    _ = K*(Real.log a+3)*(C*C*t) := by ring
    _ ≤ η*M*(C*C*t) := by gcongr
    _ = η*(M*C*C*t) := by ring
    _ ≤ η*(t*t*t) := by gcongr
    _ = η*t^3 := by ring
/-- 选取n₀控制乘K的积 -/
theorem expBd69 (K:ℝ) {η:ℝ} (hη:0 < η): ∃ n₀:ℝ, ∀ n:ℝ, 0 ≤ n → n₀ ≤ n →
    K*n^2 ≤ Real.exp (η*n) := by
  refine ⟨6*K/η^3, fun n hn0Aux hn => ?_⟩
  have h1:6*K ≤ η^3*n := (div_le_iff₀' (by positivity)).1 hn
  have h2 := Real.pow_div_factorial_le_exp (η*n) (by positivity) 3
  refine le_trans ?_ h2
  rw [le_div_iff₀ (by positivity)]
  calc K*n^2*(Nat.factorial 3:ℕ) = 6*K*n^2 := by norm_num [Nat.factorial]; ring
    _ ≤ η^3*n*n^2 := by gcongr
    _ = (η*n)^3 := by ring
/-- 由单调性估计指数的下界 -/
theorem finsuppLeCard {u k n g:ℕ} (hu:1 ≤ u) (hn:1 ≤ n) (hk:k ≤ 2*n) :
    ((((k+1)^3)^g^2*(u*k+1)^g^2:ℕ):ℝ) ≤ Real.exp (4*g^2*Real.log (3*u*n)) := by
  have h1:u*k+1 ≤ 3*u*n := by
    have := Nat.mul_le_mul_left u hk
    have := Nat.mul_pos hu hn
    nlinarith
  have h2:k+1 ≤ 3*u*n := le_trans (by nlinarith) h1
  have h3:((k+1)^3)^g^2*(u*k+1)^g^2 ≤ (3*u*n)^(4*g^2) := by
    calc _ ≤ ((3*u*n)^3)^g^2*(3*u*n)^g^2 := by gcongr
      _ = _ := by rw [← mul_pow, ← pow_succ, ← pow_mul]
  have h4:(0:ℝ) < 3*u*n := by positivity
  calc _ ≤ (((3*u*n)^(4*g^2):ℕ):ℝ) := by exact_mod_cast h3
    _ = Real.exp (4*g^2*Real.log (3*u*n)) := by
      rw [← Real.exp_log (x := ((_:ℕ):ℝ)) (by positivity)]; push_cast; rw [Real.log_pow]; push_cast; rfl
/-- 清分母时用积控制和 -/
theorem logBd126 {κ h k n u X:ℝ} (hκ:0 ≤ κ) (hh:0 < h) (hk:0 ≤ k) (hu:0 ≤ u) (hhk:100*(h*k) ≤ 101*n)
    (hX:X ≤ 208/100*u*(k*(κ*h)^2)*Real.log 2) :
    √2/(2*h)*X+4*(κ*h)*(3*(k*u*Real.log 2)) ≤
      u*(n*((3/2*κ^2+13*κ)*Real.log 2)) := by
  have l2A:0 < Real.log 2 := Real.log_pos one_lt_two
  have hs: √2 ≤ 1415/1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hn:0 ≤ n := by nlinarith [mul_nonneg hh.le hk]
  have h1: √2/(2*h)*X ≤ 1415/1000/(2*h)*(208/100*u*(k*(κ*h)^2)*Real.log 2) :=
    (mul_le_mul_of_nonneg_left hX (by positivity)).trans (by gcongr)
  have hw:0 ≤ u*Real.log 2 := by positivity
  calc _ ≤ 1415/1000/(2*h)*(208/100*u*(k*(κ*h)^2)*Real.log 2) +
        4*(κ*h)*(3*(k*u*Real.log 2)) := by gcongr
    _ = u*Real.log 2*((14716/10000*κ^2+12*κ)*(h*k)) := by field_simp; ring
    _ ≤ u*Real.log 2*((14716/10000*κ^2+12*κ)*(101/100*n)) := by
      gcongr u*Real.log 2*(_ * ?_)
      linarith
    _ ≤ u*Real.log 2*((3/2*κ^2+13*κ)*n) := by
      gcongr u*Real.log 2 * ?_
      nlinarith [mul_nonneg (sq_nonneg κ) hn, mul_nonneg hκ hn]
    _ = _ := by ring
end APF.ForTranscendental.OffOneLtTwo
end

/- P.M09279 -/
section
open Finset
noncomputable section
namespace APF.FlatR
variable {V:Type} {EvalElimCondition Wo ord9 ord10:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (ord9 v)] [∀ v, Fintype (ord10 v)]
/-- 要求存在p满足有界条件 -/
def OrdUpdate (T:(∀ v, EvalElimCondition v × Wo v) → ℚ) (ord:V → ℕ) (h:ℝ):Prop :=
  ∃ p:V → (∀ v, EvalElimCondition v × Wo v) → ℝ, (∀ v x, 0 ≤ p v x) ∧
    (∀ v x x', (x v).1 = (x' v).1 → (∀ u, ord u < ord v → x u = x' u) → p v x = p v x') ∧
    (∀ v x, ∑ a:EvalElimCondition v, p v (Function.update x v (a, (x v).2)) ≤ 1) ∧
    ∀ x, |(T x:ℝ)| ≤ Real.exp h * ∏ v, p v x
/-- 用积定义ord3 -/
def ord3 (S:(∀ v, EvalElimCondition v × Wo v) → ℚ) (T:(∀ v, ord9 v × ord10 v) → ℚ)
    (x: ∀ v, (EvalElimCondition v × ord9 v) × (Wo v × ord10 v)):ℚ :=
  S (fun v => ((x v).1.1, (x v).2.1))*T fun v => ((x v).1.2, (x v).2.2)
/-- 用连乘定义ordA -/
def ordA (n:ℕ) (T:(∀ v, EvalElimCondition v × Wo v) → ℚ) (x: ∀ v, (Fin n → EvalElimCondition v) × (Fin n → Wo v)):ℚ :=
  ∏ i, T fun v => ((x v).1 i, (x v).2 i)
namespace ProdVars
omit [Fintype V] in
/-- 逐点证fun与update换序 -/
private theorem update27 {X Y:V → Type} (g: ∀ v, X v → Y v) (x: ∀ v, X v) (v:V) (a:X v) :
    (fun w => g w (Function.update x v a w)) = Function.update (fun w => g w (x w)) v (g v a) :=
  funext fun w => Function.apply_update g x v a w
omit [(v : V) → Fintype (Wo v)] [(v : V) → Fintype (ord10 v)] in
/-- 推出OrdUpdate (ord3 S T) ord (h+h') -/
theorem ord7 {S:(∀ v, EvalElimCondition v × Wo v) → ℚ} {T:(∀ v, ord9 v × ord10 v) → ℚ} {ord:V → ℕ} {h h':ℝ}
    (hS:OrdUpdate S ord h) (hT:OrdUpdate T ord h'):OrdUpdate (ord3 S T) ord (h+h') := by
  obtain ⟨p, p0, elim38, psum, pS⟩ := hS
  obtain ⟨q, q0, hInr_14, computableGtSum_3, inrA⟩ := hT
  refine ⟨fun v x => p v (fun w => ((x w).1.1, (x w).2.1))*q v fun w => ((x w).1.2, (x w).2.2),
    fun v x => mul_nonneg (p0 ..) (q0 ..), fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact congrArg₂ _ (elim38 v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
      (hInr_14 v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
  · simp only [update27 (X := fun w => (EvalElimCondition w × ord9 w) × (Wo w × ord10 w)) fun w a => (a.1.1, a.2.1),
      update27 (X := fun w => (EvalElimCondition w × ord9 w) × (Wo w × ord10 w)) fun w a => (a.1.2, a.2.2)]
    simp only [Fintype.sum_prod_type, ← sum_mul_sum]
    exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => q0 ..) (psum v _)).trans (computableGtSum_3 v _)
  · rw [ord3, Rat.cast_mul, abs_mul, Real.exp_add, prod_mul_distrib, mul_mul_mul_comm]
    exact mul_le_mul (pS _) (inrA _) (abs_nonneg _) ((abs_nonneg _).trans (pS _))
omit [(v : V) → Fintype (Wo v)] in
/-- 推出OrdUpdate (ordA n T) ord (n*h) -/
theorem ord5 {T:(∀ v, EvalElimCondition v × Wo v) → ℚ} {ord:V → ℕ} {h:ℝ} (hT:OrdUpdate T ord h) (n:ℕ) :
    OrdUpdate (ordA n T) ord (n*h) := by
  obtain ⟨p, p0, elim38, psum, idealMvPolynomial_4⟩ := hT
  refine ⟨fun v x => ∏ i, p v fun w => ((x w).1 i, (x w).2 i), fun v x => prod_nonneg fun _ _ => p0 ..,
    fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact prod_congr rfl fun i _ => elim38 v _ _ (congrFun h1 i) fun u hu => by simp only [h2 u hu]
  · have e (i:Fin n) := update27 (X := fun w => (Fin n → EvalElimCondition w) × (Fin n → Wo w)) fun w a => (a.1 i, a.2 i)
    simp only [e]
    rw [← Fintype.prod_sum fun i a => p v (Function.update (fun w => ((x w).1 i, (x w).2 i)) v (a, (x v).2 i))]
    exact prod_le_one₀ (fun i _ => sum_nonneg fun _ _ => p0 ..) fun i _ => psum v _
  · rw [ordA, Rat.cast_prod, abs_prod, Real.exp_nat_mul, prod_comm, ← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => idealMvPolynomial_4 _
section jump_iterate_vojtaConst_le_ack
variable (T:(∀ v, EvalElimCondition v × Wo v) → ℚ) (ord:V → ℕ)
open Classical in
/-- 取素数泛函中的绝对值和 -/
private def eNNRealLeMetric (k:ℕ) (x: ∀ v, EvalElimCondition v × Wo v):ℝ := ∑ x' with ∀ u, ord u < k → x' u = x u, |(T x':ℝ)|
/-- 推出0≤eNNRealLeMetric T ord k x -/
private theorem ordNonneg (k:ℕ) (x: ∀ v, EvalElimCondition v × Wo v):0 ≤ eNNRealLeMetric T ord k x :=
  sum_nonneg fun _ _ => abs_nonneg _
/-- 逐项核对eNNRealLeMetric的等式 -/
private theorem ordE {k k':ℕ} {x y: ∀ v, EvalElimCondition v × Wo v} (hk: ∀ u, ord u < k ↔ ord u < k')
    (h: ∀ u, ord u < k → x u = y u):eNNRealLeMetric T ord k x = eNNRealLeMetric T ord k' y := by
  classical
  unfold eNNRealLeMetric
  refine sum_congr (filter_congr fun x' _ => forall_congr' fun u => ?_) fun _ _ => rfl
  rw [← hk]
  exact forall_congr' fun hu => by rw [h u hu]
/-- 化简估计eNNRealLeMetric的上界 -/
private theorem ordBd4 (k:ℕ) (x: ∀ v, EvalElimCondition v × Wo v):eNNRealLeMetric T ord (k+1) x ≤ eNNRealLeMetric T ord k x := by
  refine sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  exact fun u hu => hx' u (Nat.lt_succ_of_lt hu)
/-- 用eNNRealLeMetric控制求和 -/
private theorem ordBd2 (v:V) (x: ∀ v, EvalElimCondition v × Wo v) :
    ∑ a:EvalElimCondition v, eNNRealLeMetric T ord (ord v+1) (Function.update x v (a, (x v).2)) ≤ eNNRealLeMetric T ord (ord v) x := by
  classical
  rw [eNNRealLeMetric, ← sum_fiberwise _ fun x': ∀ v, EvalElimCondition v × Wo v => (x' v).1]
  refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  refine ⟨fun u hu => ?_, by simp [hx' v (Nat.lt_succ_self _)]⟩
  rw [hx' u (Nat.lt_succ_of_lt hu), Function.update_of_ne (ne_of_apply_ne ord hu.ne)]
/-- 用eNNRealLeMetric控制绝对值 -/
private theorem ordBd3 (k:ℕ) (x: ∀ v, EvalElimCondition v × Wo v): |(T x:ℝ)| ≤ eNNRealLeMetric T ord k x :=
  single_le_sum (f := fun x' => |(T x':ℝ)|) (fun _ _ => abs_nonneg _) (by simp)
variable {T ord}
/-- 对k归纳得OrdUpdate T ord h -/
theorem ord2 (hordAux:Function.Injective ord) (t:V)
    (ht: ∀ v ≠ t, ord t < ord v) [Subsingleton (EvalElimCondition t)] (hW: ∀ v ≠ t, Subsingleton (Wo v)) {h:ℝ}
    (hh: ∀ a, open Classical in ∑ x with x t = a, |(T x:ℝ)| ≤ Real.exp h):OrdUpdate T ord h := by
  let p:V → (∀ v, EvalElimCondition v × Wo v) → ℝ := fun v x =>
    if v = t then 1 else eNNRealLeMetric T ord (ord v+1) x/eNNRealLeMetric T ord (ord v) x
  have p0 (v x):0 ≤ p v x := by
    simp only [p]
    split_ifs
    exacts [zero_le_one, div_nonneg (ordNonneg ..) (ordNonneg ..)]
  refine ⟨p, p0, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases hvAux:v = t
    · simp only [p, hvAux, ite_true]
    have := hW v hvAux
    have h3: ∀ u, ord u < ord v+1 → x u = x' u := fun u hu => by
      rcases (Nat.le_of_lt_succ hu).eq_or_lt with e | e
      · obtain rfl := hordAux e
        exact Prod.ext h1 (Subsingleton.elim ..)
      · exact h2 u e
    simp only [p, ordE T ord (fun _ => Iff.rfl) h2, ordE T ord (fun _ => Iff.rfl) h3]
  · by_cases hvAux:v = t
    · subst hvAux
      simpa [p] using Fintype.card_le_one_iff_subsingleton.2 ‹_›
    have e (a:EvalElimCondition v):eNNRealLeMetric T ord (ord v) (Function.update x v (a, (x v).2)) = eNNRealLeMetric T ord (ord v) x :=
      ordE T ord (fun _ => Iff.rfl) fun u hu => Function.update_of_ne (ne_of_apply_ne ord hu.ne) ..
    simp only [p, hvAux, ite_false, e, ← sum_div]
    exact div_le_one_of_le₀ (ordBd2 T ord v x) (ordNonneg ..)
  have addLeMultiplicative: ∀ k, ord t+1 ≤ k → eNNRealLeMetric T ord k x ≤ Real.exp h * ∏ v with ord v < k, p v x := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      have only (v:V):ord v < ord t+1 ↔ v = t :=
        ⟨fun hvAux => by_contra fun hNeA => (ht v hNeA).not_ge (Nat.le_of_lt_succ hvAux), fun e => e ▸ Nat.lt_succ_self _⟩
      rw [prod_eq_one fun v hvAux => ite_eq_left ((only v).1 (mem_filter.1 hvAux).2), mul_one]
      refine le_trans (le_of_eq ?_) (hh (x t))
      exact sum_congr (by ext x'; simp [only]) fun _ _ => rfl
    | succ k hk ih =>
      by_cases hvAux: ∃ v, ord v = k
      · obtain ⟨v, rfl⟩ := hvAux
        have hvt:v ≠ t := fun e => by simp [e] at hk
        have hs:(univ.filter fun u => ord u < ord v+1) = insert v (univ.filter fun u => ord u < ord v) := by
          ext u
          simp [le_iff_eq_or_lt, hordAux.eq_iff]
        rw [hs, prod_insert (by simp), mul_left_comm]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (p0 v x))
        simp only [p, hvt, ite_false]
        rcases (ordNonneg T ord (ord v) x).eq_or_lt with e | e
        · rw [← e, mul_zero]
          exact e ▸ ordBd4 T ord (ord v) x
        · rw [div_mul_cancel₀ _ e.ne']
      · have statement_eq_proof_type (u:V):ord u < k+1 ↔ ord u < k := by
          have := not_exists.1 hvAux u
          omega
        simp only [statement_eq_proof_type]
        exact (ordBd4 T ord k x).trans ih
  obtain ⟨k, hk⟩ := Finite.exists_le ord
  have := (ordBd3 T ord _ x).trans (addLeMultiplicative (k+1) (Nat.succ_le_succ (hk t)))
  rwa [filter_true_of_mem fun v _ => Nat.lt_succ_of_le (hk v)] at this
end jump_iterate_vojtaConst_le_ack
end ProdVars
end APF.FlatR
end
end

/- P.M96956 -/
section
noncomputable section
namespace APF.FlatR.AddBelow
variable {A ι:Type*} [AddCommGroup A]
/-- 要求p (a+b)≤p a+p b -/
def CiInfLeH (p:A → ℝ):Prop := ∀ a b, p (a+b) ≤ p a+p b
/-- 改写证线性组合得0≤p 0 -/
theorem CiInfLeH.valNonneg136 {p:A → ℝ} (hp:CiInfLeH p):0 ≤ p 0 := by
  have := hp 0 0
  rw [add_zero] at this
  linarith
/-- 改写证线性组合得-p (-a)≤p a -/
theorem CiInfLeH.szLePow12 {p:A → ℝ} (hp:CiInfLeH p) (a:A): -p (-a) ≤ p a := by
  have := hp a (-a)
  rw [add_neg_cancel] at this
  linarith [hp.valNonneg136]
/-- 归纳得p ((n+1)•a)≤(n+1)*p a -/
theorem CiInfLeH.addBd301 {p:A → ℝ} (hp:CiInfLeH p) (n:ℕ) (a:A):p ((n+1) • a) ≤ (n+1)*p a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    have := hp ((n+1) • a) a
    push_cast
    linarith
/-- 选取p满足CiInfLeH -/
theorem filterBd {p:A → ℝ} (hp:CiInfLeH p) (e:ι → A) (c:ι → ℝ)
    (hc: ∀ s:Multiset ι, (s.map c).sum ≤ p (s.map e).sum) :
    ∃ p':A → ℝ, CiInfLeH p' ∧ p' ≤ p ∧ ∀ i, p' (-e i) ≤ p 0-c i := by
  let g:A → Multiset ι → ℝ := fun a s => p (a+(s.map e).sum)-(s.map c).sum
  have hb: ∀ a, BddBelow (Set.range (g a)) := fun a => ⟨-p (-a), by
    rintro _ ⟨s, rfl⟩
    have h := hp (-a) (a+(s.map e).sum)
    rw [neg_add_cancel_left] at h
    have := hc s
    simp only [g]
    linarith⟩
  refine ⟨fun a => ⨅ s, g a s, fun a b => ?_, fun a => ?_, fun i => ?_⟩
  · refine le_ciInf_add_ciInf fun s t => (ciInf_le (hb _) (s+t)).trans ?_
    have h := hp (a+(s.map e).sum) (b+(t.map e).sum)
    simp only [g, Multiset.map_add, Multiset.sum_add]
    rw [add_add_add_comm a b]
    linarith
  · simpa [g] using ciInf_le (hb a) 0
  · simpa [g] using ciInf_le (hb (-e i)) {i}
/-- 选取p控制乘(n+1)的积 -/
theorem addBd406 {p:A → ℝ} (hp:CiInfLeH p) :
    ∃ p':A → ℝ, CiInfLeH p' ∧ ∀ (n:ℕ) a, (n+1)*p' a ≤ p ((n+1) • a) := by
  let g:A → ℕ → ℝ := fun a n => p ((n+1) • a)/(n+1)
  have hb: ∀ a, BddBelow (Set.range (g a)) := fun a => ⟨-p (-a), by
    rintro _ ⟨n, rfl⟩
    have h := hp.szLePow12 ((n+1) • a)
    rw [← smul_neg] at h
    have := hp.addBd301 n (-a)
    simp only [g]
    rw [le_div_iff₀ (by positivity)]
    linarith⟩
  refine ⟨fun a => ⨅ n, g a n, fun a b => ?_, fun n a => ?_⟩
  · refine le_ciInf_add_ciInf fun n m => (ciInf_le (hb _) (n*m+n+m)).trans ?_
    have h := hp ((m+1) • (n+1) • a) ((n+1) • (m+1) • b)
    have h₁ := hp.addBd301 m ((n+1) • a)
    have h₂ := hp.addBd301 n ((m+1) • b)
    have e₁:(n*m+n+m+1) • (a+b) = (m+1) • (n+1) • a+(n+1) • (m+1) • b := by
      rw [smul_add, smul_smul, smul_smul]
      congr 2 <;> ring
    have e₂:((n*m+n+m:ℕ):ℝ)+1 = (n+1)*(m+1) := by push_cast; ring
    simp only [g]
    rw [e₁, e₂, div_add_div _ _ (by positivity) (by positivity)]
    gcongr
    linarith
  · have := ciInf_le (hb a) n
    simp only [g] at this
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
/-- 推出∃f,f≤p∧Minimal CiInfLeH f -/
theorem degEqZeroL {p:A → ℝ} (hp:CiInfLeH p): ∃ f, f ≤ p ∧ Minimal CiInfLeH f := by
  have key := zorn_le_nonempty_Ici₀ (α := {f:A → ℝ // CiInfLeH f}ᵒᵈ) (OrderDual.toDual ⟨p, hp⟩) ?_ _ le_rfl
  · obtain ⟨⟨f, hf⟩, hfp, hm⟩ := key
    exact ⟨f, hfp, hf, fun g hg hgf => hm (b := OrderDual.toDual ⟨g, hg⟩) hgf⟩
  intro C hC hch y hy
  have:Nonempty C := ⟨⟨y, hy⟩⟩
  let g:C → A → ℝ := fun f => (OrderDual.ofDual f.1).1
  have hg: ∀ f, CiInfLeH (g f) := fun f => (OrderDual.ofDual f.1).2
  have hb: ∀ a, BddBelow (Set.range fun f => g f a) := fun a => ⟨-p (-a), by
    rintro _ ⟨f, rfl⟩
    have:g f (-a) ≤ p (-a) := hC f.2 (-a)
    linarith [(hg f).szLePow12 a]⟩
  refine ⟨OrderDual.toDual ⟨fun a => ⨅ f, g f a, fun a b => ?_⟩, fun z hz a => ciInf_le (hb a) ⟨z, hz⟩⟩
  refine le_ciInf_add_ciInf fun f f' => ?_
  rcases hch.total f.2 f'.2 with h | h
  · have:g f' a ≤ g f a := h a
    linarith [ciInf_le (hb (a+b)) f', hg f' a b]
  · have:g f b ≤ g f' b := h b
    linarith [ciInf_le (hb (a+b)) f, hg f a b]
/-- 线性组合得f (-a)=-f a -/
theorem addEqLeEq {f:A → ℝ} (hf:Minimal CiInfLeH f) (h0:f 0 ≤ 0) (a:A):f (-a) = -f a := by
  obtain ⟨g, hg, hgf⟩ := addBd406 hf.1
  have hle:g ≤ f := fun x => by simpa using hgf 0 x
  rw [hf.eq_of_le hg hle] at hgf
  obtain ⟨f', hf', hle', h⟩ := filterBd hf.1 (fun _:Unit => a) (fun _ => f a) fun s => by
    rw [Multiset.map_const', Multiset.map_const', Multiset.sum_replicate, Multiset.sum_replicate]
    rcases s.card with _ | n
    · simpa using hf.1.valNonneg136
    · simpa using hgf n a
  rw [hf.eq_of_le hf' hle'] at h
  linarith [h (), hf.1.szLePow12 a]
/-- 选取函数f控制f a -/
theorem exHpBd {p:A → ℝ} (hp:CiInfLeH p) (h0:p 0 ≤ 0) (e:ι → A) (c:ι → ℝ)
    (hc: ∀ s:Multiset ι, (s.map c).sum ≤ p (s.map e).sum) :
    ∃ f:A →+ ℝ, (∀ a, f a ≤ p a) ∧ ∀ i, c i ≤ f (e i) := by
  obtain ⟨p', hp', hle, he⟩ := filterBd hp e c hc
  obtain ⟨f, hfp, hf⟩ := degEqZeroL hp'
  have hneg := addEqLeEq hf ((hfp 0).trans ((hle 0).trans h0))
  refine ⟨AddMonoidHom.mk' f fun a b => ?_, fun a => (hfp a).trans (hle a), fun i => ?_⟩
  · have h := hf.1 (-a) (-b)
    rw [← neg_add, hneg, hneg, hneg] at h
    linarith [hf.1 a b]
  · have h := (hfp (-e i)).trans (he i)
    rw [hneg] at h
    change c i ≤ f (e i)
    linarith
end APF.FlatR.AddBelow
end
end

/- P.M94940 -/
section
noncomputable section
namespace APF.FlatR.AddBelow
open Algebra
variable {M:Type*} [AddCommMonoid M]
/-- 要求q (a+u)≤q (b+u)+c -/
def ValSMon (q:M → ℝ) (a b:M) (c:ℝ):Prop := ∀ u, q (a+u) ≤ q (b+u)+c
variable {q:M → ℝ} {a b a' b':M} {c c':ℝ}
/-- 化简得ValSMon q a a 0 -/
theorem ValSMon.reflA (q:M → ℝ) (a:M):ValSMon q a a 0 := fun u => by simp
/-- 推出ValSMon q (a+a') (b+b') (c+c') -/
theorem ValSMon.add (h:ValSMon q a b c) (h':ValSMon q a' b' c'):ValSMon q (a+a') (b+b') (c+c') := fun u => by
  have h₁ := h (a'+u)
  have h₂ := h' (b+u)
  rw [add_left_comm a', add_left_comm b'] at h₂
  rw [add_assoc, add_assoc]
  linarith
/-- 化简得ValSMon q (z+a) (z+b) c -/
theorem ValSMon.mulOneA (h:ValSMon q a b c) (z:M):ValSMon q (z+a) (z+b) c := by
  simpa using (ValSMon.reflA q z).add h
/-- 化简核对a条件 -/
theorem grothendieckIffAdd:GrothendieckAddGroup.of a = GrothendieckAddGroup.of b ↔ ∃ z, z+a = z+b :=
  ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).eq_iff_exists (x := a) (y := b)).trans (by simp)
/-- 选取a实现和等式 -/
theorem deg4 (ξ:GrothendieckAddGroup M) :
    ∃ a b, ξ+GrothendieckAddGroup.of b = GrothendieckAddGroup.of a := by
  obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).surj ξ
  exact ⟨a, b, h⟩
/-- 对n归纳得q a≤c -/
theorem vLeH (hMulLeAdd_2: ∀ a, 2*q a ≤ q (a+a)) {w:M} {r:ℝ} (hw: ∀ u, q u+r ≤ q (w+u))
    (h:ValSMon q (a+w) w c):q a ≤ c := by
  have iter: ∀ n:ℕ, q (w+n • a) ≤ q w+n*c := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := h (n • a)
      rw [succ_nsmul', ← add_assoc, add_comm w a]
      push_cast
      linarith
  have pow: ∀ k:ℕ, 2^k*q a ≤ q (2^k • a) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := hMulLeAdd_2 (2^k • a)
      rw [pow_succ' 2 k, pow_succ' 2 k, mul_smul, two_smul]
      linarith
  by_contra hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((q w-r)/(q a-c)) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (by linarith)] at hk
  have h₁ := iter (2^k)
  push_cast at h₁
  linarith [pow k, hw (2^k • a)]
/-- 选取函数p满足CiInfLeH -/
theorem grothendieckBd (hsub: ∀ a b, q (a+b) ≤ q a+q b) (hMulLeAdd_2: ∀ a, 2*q a ≤ q (a+a))
    (hlowAux: ∀ b, ∃ r, ∀ u, q u+r ≤ q (b+u)) :
    ∃ p:GrothendieckAddGroup M → ℝ, CiInfLeH p ∧
      (∀ a b c, ValSMon q a b c → p (GrothendieckAddGroup.of a-GrothendieckAddGroup.of b) ≤ c) ∧
      ∀ a, q a ≤ p (GrothendieckAddGroup.of a) := by
  let S:GrothendieckAddGroup M → Set ℝ := fun ξ =>
    {c | ∃ a b, ξ+GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ ValSMon q a b c}
  have hNeA: ∀ ξ, (S ξ).Nonempty := fun ξ => by
    obtain ⟨a, b, h⟩ := deg4 ξ
    obtain ⟨r, hr⟩ := hlowAux b
    exact ⟨q a-r, a, b, h, fun u => by linarith [hsub a u, hr u]⟩
  have haddAux: ∀ ξ η, ∀ c ∈ S ξ, ∀ c' ∈ S η, c+c' ∈ S (ξ+η) := by
    rintro ξ η c ⟨a, b, h, hr⟩ c' ⟨a', b', h', hr'⟩
    exact ⟨a+a', b+b', by rw [map_add, map_add, ← h, ← h', add_add_add_comm], hr.add hr'⟩
  have hzeroA: ∀ c ∈ S 0, 0 ≤ c := by
    rintro c ⟨a, b, h, hr⟩
    obtain ⟨z, hz⟩ := grothendieckIffAdd.1 ((zero_add _).symm.trans h)
    have := hr.mulOneA z 0
    rw [hz] at this
    linarith
  have hb: ∀ ξ, BddBelow (S ξ) := fun ξ => by
    obtain ⟨c', hc'⟩ := hNeA (-ξ)
    refine ⟨-c', fun c hc => ?_⟩
    have := haddAux _ _ c hc c' hc'
    rw [add_neg_cancel] at this
    linarith [hzeroA _ this]
  refine ⟨fun ξ => sInf (S ξ), fun ξ η => ?_, fun a b c h => ?_, fun a => ?_⟩
  · have h: ∀ c ∈ S ξ, sInf (S (ξ+η))-c ≤ sInf (S η) := fun c hc =>
      le_csInf (hNeA _) fun c' hc' => by linarith [csInf_le (hb _) (haddAux _ _ c hc c' hc')]
    have:sInf (S (ξ+η))-sInf (S η) ≤ sInf (S ξ) := le_csInf (hNeA _) fun c hc => by linarith [h c hc]
    linarith
  · exact csInf_le (hb _) ⟨a, b, sub_add_cancel _ _, h⟩
  · refine le_csInf (hNeA _) ?_
    rintro c ⟨a', b, h, hr⟩
    rw [← map_add] at h
    obtain ⟨z, hz⟩ := grothendieckIffAdd.1 h
    obtain ⟨r, hw⟩ := hlowAux (z+b)
    refine vLeH hMulLeAdd_2 hw ?_
    rw [add_left_comm, hz]
    exact hr.mulOneA z
/-- 用下确界定义adjLeSm -/
def adjLeSm (X:AddSubmonoid (M × ℝ)) (q:M → ℝ) (a:M):ℝ := ⨅ x:X, (q (a+x.1.1)-x.1.2)
section adjLeSm
variable {X:AddSubmonoid (M × ℝ)} (hb: ∀ a, BddBelow (Set.range fun x:X => q (a+x.1.1)-x.1.2))
include hb
/-- 推出adjLeSm X q a≤q (a+x.1)-x.2 -/
theorem addBd336 (a:M) {x:M × ℝ} (hx:x ∈ X):adjLeSm X q a ≤ q (a+x.1)-x.2 :=
  ciInf_le (hb a) ⟨x, hx⟩
/-- 改写得ValSMon (adjLeSm X q) a b c -/
theorem ValSMon.adjLeSm (h:ValSMon q a b c):ValSMon (adjLeSm X q) a b c := fun u => by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun x => ?_
  have h₁ := addBd336 hb (a+u) x.2
  have h₂ := h (u+x.1.1)
  rw [← add_assoc, ← add_assoc] at h₂
  linarith
/-- 改写证证adjLeSm对加法次可加 -/
theorem addBd151 (hsub: ∀ a b, q (a+b) ≤ q a+q b) (a b:M) :
    adjLeSm X q (a+b) ≤ adjLeSm X q a+adjLeSm X q b := by
  refine le_ciInf_add_ciInf fun x y => (addBd336 hb _ (X.add_mem x.2 y.2)).trans ?_
  have := hsub (a+x.1.1) (b+y.1.1)
  rw [Prod.fst_add, Prod.snd_add, add_add_add_comm]
  linarith
/-- 用adjLeSm控制乘2的积 -/
theorem mulLeAdd18 (hsub: ∀ a b, q (a+b) ≤ q a+q b) (hMulLeAdd_2: ∀ a, 2*q a ≤ q (a+a))
    (hX: ∀ x ∈ X, q x.1 ≤ x.2) (a:M):2*adjLeSm X q a ≤ adjLeSm X q (a+a) := by
  refine le_ciInf fun x => ?_
  have h₁ := addBd336 hb a x.2
  have h₂ := hMulLeAdd_2 (a+x.1.1)
  have h₃ := hsub (a+a+x.1.1) x.1.1
  rw [add_add_add_comm, ← add_assoc] at h₂
  linarith [hX _ x.2]
/-- 用adjLeSm控制和 -/
theorem addBd170 {x:M × ℝ} (hx:x ∈ X) (u:M):adjLeSm X q u+x.2 ≤ adjLeSm X q (x.1+u) := by
  refine le_ciInf fun y => ?_
  have := addBd336 hb u (X.add_mem hx y.2)
  rw [Prod.fst_add, Prod.snd_add, ← add_assoc, add_comm u] at this
  linarith
end adjLeSm
end APF.FlatR.AddBelow
end
end

/- P.M69925 -/
section
open Finset
noncomputable section
namespace APF.FlatR.AddBelow
open Algebra
variable {M L:Type*} [AddCommMonoid M] [Fintype L] {w:L → ℝ} {B:AddSubmonoid (M × ℝ)}
/-- 反证得t ℓ=r -/
theorem rId3 (hw: ∀ ℓ, 0 < w ℓ) {t:L → ℝ} {r:ℝ} (hle: ∀ ℓ, t ℓ ≤ r)
    (hgeAux:(∑ ℓ, w ℓ)*r ≤ ∑ ℓ, w ℓ*t ℓ) (ℓ:L):t ℓ = r := by
  by_contra hNeA
  have := sum_lt_sum (s := univ) (fun ℓ _ => mul_le_mul_of_nonneg_left (hle ℓ) (hw ℓ).le)
    ⟨ℓ, mem_univ _, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hle ℓ) hNeA) (hw ℓ)⟩
  rw [← sum_mul] at this
  linarith
/-- 选取函数Δ控制Δ ℓ a -/
theorem sumBd114 (hw: ∀ ℓ, 0 < w ℓ) (q:L → M → ℝ) (hsub: ∀ ℓ a b, q ℓ (a+b) ≤ q ℓ a+q ℓ b)
    (hMulLeAdd_2: ∀ ℓ a, 2*q ℓ a ≤ q ℓ (a+a)) (hlowAux: ∀ ℓ b, ∃ r, ∀ u, q ℓ u+r ≤ q ℓ (b+u))
    (hB: ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ*q ℓ x.1) :
    ∃ Δ:L → M →+ ℝ, (∀ ℓ a b c, ValSMon (q ℓ) a b c → Δ ℓ a ≤ Δ ℓ b+c) ∧ ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ*Δ ℓ x.1 := by
  classical
  choose p hp hrel hgeAux using fun ℓ => grothendieckBd (hsub ℓ) (hMulLeAdd_2 ℓ) (hlowAux ℓ)
  have hp0: ∀ ℓ, p ℓ 0 = 0 := fun ℓ =>
    le_antisymm (by simpa using hrel ℓ 0 0 0 (ValSMon.reflA _ _)) (hp ℓ).valNonneg136
  obtain ⟨f, hf, hc⟩ := exHpBd (A := L → GrothendieckAddGroup M) (p := fun ξ => ∑ ℓ, w ℓ*p ℓ (ξ ℓ))
    (fun ξ η => by
      rw [← sum_add_distrib]
      exact sum_le_sum fun ℓ _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hp ℓ _ _) (hw ℓ).le)
    (by simp [hp0]) (fun (x:B) _ => GrothendieckAddGroup.of x.1.1) (fun x => x.1.2) (fun s => by
      have h₁:(s.map fun x:B => x.1.2).sum = s.sum.1.2 :=
        (map_multiset_sum ((AddMonoidHom.snd M ℝ).comp B.subtype) s).symm
      have h₂: ∀ ℓ, (s.map fun (x:B) (_:L) => GrothendieckAddGroup.of x.1.1).sum ℓ =
          GrothendieckAddGroup.of s.sum.1.1 := fun ℓ => by
        clear h₁
        induction s using Multiset.induction_on with
        | empty => simp
        | cons x s ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Pi.add_apply, ih, AddSubmonoid.coe_add,
            Prod.fst_add, map_add]
      rw [h₁]
      refine (hB _ s.sum.2).trans (sum_le_sum fun ℓ _ => ?_)
      rw [h₂]
      exact mul_le_mul_of_nonneg_left (hgeAux ℓ _) (hw ℓ).le)
  have hsingle: ∀ ℓ ξ, f (Pi.single ℓ ξ) ≤ w ℓ*p ℓ ξ := fun ℓ ξ => by
    refine (hf _).trans (le_of_eq ?_)
    rw [sum_eq_single ℓ (fun hMap_8 _ h => by rw [Pi.single_eq_of_ne h, hp0, mul_zero]) (by simp), Pi.single_eq_same]
  refine ⟨fun ℓ => AddMonoidHom.mk' (fun a => f (Pi.single ℓ (GrothendieckAddGroup.of a))/w ℓ) fun a b => ?_,
    fun ℓ a b c h => ?_, fun x hx => ?_⟩
  · rw [map_add, Pi.single_add, map_add, add_div]
  · have h₁ := (hsingle ℓ _).trans (mul_le_mul_of_nonneg_left (hrel ℓ a b c h) (hw ℓ).le)
    rw [Pi.single_sub, map_sub] at h₁
    simp only [AddMonoidHom.mk'_apply]
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀' (hw ℓ)]
    exact h₁
  · refine (hc ⟨x, hx⟩).trans (le_of_eq ?_)
    simp only [AddMonoidHom.mk'_apply, fun ℓ y => mul_div_cancel₀ y (hw ℓ).ne']
    rw [← map_sum]
    exact congrArg f (univ_sum_single _).symm
/-- 用条件集定义addSMon11 -/
def addSMon11 (w:L → ℝ) (B:AddSubmonoid (M × ℝ)) (q:L → M → ℝ)
    (hsub: ∀ ℓ a b, q ℓ (a+b) ≤ q ℓ a+q ℓ b) (h0: ∀ ℓ, q ℓ 0 = 0):AddSubmonoid (M × ℝ) := {
  carrier := {x | (x.1, (∑ ℓ, w ℓ)*x.2) ∈ B ∧ ∀ ℓ, q ℓ x.1 ≤ x.2}
  zero_mem' := ⟨by rw [Prod.snd_zero, mul_zero]; exact B.zero_mem, fun ℓ => (h0 ℓ).le⟩, add_mem' := fun {x y} hx hy => ⟨by rw [Prod.snd_add, mul_add]; exact B.add_mem hx.1 hy.1,
    fun ℓ => (hsub ℓ _ _).trans (add_le_add (hx.2 ℓ) (hy.2 ℓ))⟩ }
/-- 用和式控制x.2 -/
theorem sumBd113 (hw: ∀ ℓ, 0 < w ℓ) {q:L → M → ℝ} (hsub: ∀ ℓ a b, q ℓ (a+b) ≤ q ℓ a+q ℓ b)
    {X:AddSubmonoid (M × ℝ)} (hX: ∀ x ∈ X, (x.1, (∑ ℓ, w ℓ)*x.2) ∈ B ∧ ∀ ℓ, q ℓ x.1 ≤ x.2)
    (hB: ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ*q ℓ x.1): ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ*adjLeSm X (q ℓ) x.1 := by
  classical
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hW:0 ≤ ∑ ℓ, w ℓ := sum_nonneg fun ℓ _ => (hw ℓ).le
  set η := ε/(∑ ℓ, w ℓ+1) with hη
  have hValuePos_37:0 < η := by positivity
  have hAddLeOne:(∑ ℓ, w ℓ)*η ≤ ε := by
    have:(∑ ℓ, w ℓ+1)*η = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  choose d hd using fun ℓ => exists_lt_of_ciInf_lt (lt_add_of_pos_right (adjLeSm X (q ℓ) x.1) hValuePos_37)
  have key: ∀ ℓ, q ℓ (x.1+(∑ ℓ, d ℓ).1.1) ≤ adjLeSm X (q ℓ) x.1+η+(∑ ℓ, d ℓ).1.2 := fun ℓ => by
    rw [← add_sum_erase _ _ (mem_univ ℓ), AddSubmonoid.coe_add, Prod.fst_add, Prod.snd_add, ← add_assoc]
    linarith [hsub ℓ (x.1+(d ℓ).1.1) (∑ i ∈ univ.erase ℓ, d i).1.1, hd ℓ,
      (hX _ (∑ i ∈ univ.erase ℓ, d i).2).2 ℓ]
  have h := (hB _ (B.add_mem hx (hX _ (∑ ℓ, d ℓ).2).1)).trans
    (sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (key ℓ) (hw ℓ).le)
  simp only [mul_add, sum_add_distrib, ← sum_mul, Prod.snd_add] at h
  linarith
/-- 选取函数Δ控制Δ ℓ a -/
theorem sumBd47 (hw: ∀ ℓ, 0 < w ℓ) (q:L → M → ℝ) (hsub: ∀ ℓ a b, q ℓ (a+b) ≤ q ℓ a+q ℓ b)
    (hMulLeAdd_2: ∀ ℓ a, q ℓ (a+a) = 2*q ℓ a)
    (hlowAux: ∀ a, ∃ d r, (d, (∑ ℓ, w ℓ)*r) ∈ B ∧ (∀ ℓ, q ℓ d ≤ r) ∧ ∀ ℓ, ValSMon (q ℓ) d a 0)
    (hB: ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ*q ℓ x.1) :
    ∃ Δ:L → M →+ ℝ, (∀ ℓ a b c, ValSMon (q ℓ) a b c → Δ ℓ a ≤ Δ ℓ b+c) ∧ ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ*Δ ℓ x.1 := by
  have h0: ∀ ℓ, q ℓ 0 = 0 := fun ℓ => by
    have := hMulLeAdd_2 ℓ 0
    rw [add_zero] at this
    linarith
  let X := addSMon11 w B q hsub h0
  have hX: ∀ x ∈ X, ∀ ℓ, q ℓ x.1 = x.2 := fun x hx => rId3 hw hx.2 (hB _ hx.1)
  have hb: ∀ ℓ a, BddBelow (Set.range fun x:X => q ℓ (a+x.1.1)-x.1.2) := fun ℓ a => by
    obtain ⟨d, r, h₁, h₂, h₃⟩ := hlowAux a
    refine ⟨r, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h₄:q ℓ (d+x.1.1) = r+x.1.2 := hX _ (X.add_mem (show (d, r) ∈ X from ⟨h₁, h₂⟩) x.2) ℓ
    linarith [h₃ ℓ x.1.1]
  obtain ⟨Δ, hrel, hstar⟩ := sumBd114 (B := B) hw (fun ℓ => adjLeSm X (q ℓ))
    (fun ℓ => addBd151 (hb ℓ) (hsub ℓ))
    (fun ℓ => mulLeAdd18 (hb ℓ) (hsub ℓ) (fun a => (hMulLeAdd_2 ℓ a).ge) fun x hx => hx.2 ℓ)
    (fun ℓ b => by
      obtain ⟨d, r, h₁, h₂, h₃⟩ := hlowAux b
      refine ⟨r, fun u => ?_⟩
      linarith [addBd170 (hb ℓ) (show (d, r) ∈ X from ⟨h₁, h₂⟩) u, (h₃ ℓ).adjLeSm (hb ℓ) u])
    (sumBd113 hw hsub (fun x hx => hx) hB)
  exact ⟨Δ, fun ℓ a b c h => hrel ℓ a b c (h.adjLeSm (hb ℓ)), hstar⟩
end APF.FlatR.AddBelow
end
end

/- P.M81490 -/
section
noncomputable section
namespace APF.PPM.WCP.PowComp
open Polynomial
variable {T T':Type*} [CommRing T] [CommRing T'] {N:ℕ} {F G L L':T[X]}
/-- 要求规定导数项的整除关系 -/
def DerH (N:ℕ) (F L:T[X]):Prop := X^N ∣ X*derivative F-F*L
/-- 改写证环化简得DerH N F L' -/
theorem DerH.congr (h:DerH N F L) (hL:X^N ∣ L-L'):DerH N F L' := by
  have e:X*derivative F-F*L' = (X*derivative F-F*L)+F*(L-L') := by ring
  rw [DerH, e]
  exact dvd_add h (hL.mul_left F)
/-- 化简证N (1:T[X]) 0满足DerH -/
theorem DerH.ackMem:DerH N (1:T[X]) 0 := by simp [DerH]
/-- 环化简得DerH N (F*G) (L+L') -/
theorem DerH.mul (h:DerH N F L) (h':DerH N G L'):DerH N (F*G) (L+L') := by
  have e:X*derivative (F*G)-F*G*(L+L') =
      G*(X*derivative F-F*L)+F*(X*derivative G-G*L') := by
    rw [derivative_mul]; ring
  rw [DerH, e]
  exact dvd_add (Dvd.dvd.mul_left h G) (Dvd.dvd.mul_left h' F)
/-- 对s归纳证求和保持DerH -/
theorem DerH.inlMemInr {ι:Type*} (s:Finset ι) {F L:ι → T[X]} (h: ∀ i ∈ s, DerH N (F i) (L i)) :
    DerH N (∏ i ∈ s, F i) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DerH.ackMem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 化简得DerH N (F^m) (m*L) -/
theorem DerH.pow (h:DerH N F L) (m:ℕ):DerH N (F^m) (m*L) := by
  simpa using DerH.inlMemInr (Finset.range m) (F := fun _ => F) (L := fun _ => L) fun _ _ => h
/-- 化简证映射保持DerH -/
theorem DerH.map (h:DerH N F L) (f:T →+* T'):DerH N (F.map f) (L.map f) := by
  simpa [DerH, derivative_map] using Polynomial.map_dvd f h
/-- 化简得DerH N F L -/
theorem DerH.keyMvP (f:T →+* T') (hf:Function.Injective f) (h:DerH N (F.map f) (L.map f)) :
    DerH N F L := by
  refine X_pow_dvd_iff.2 fun m hm => hf ?_
  rw [← coeff_map, map_zero]
  simpa [derivative_map] using X_pow_dvd_iff.1 h m hm
/-- 线性组合传递DerH条件 -/
theorem DerH.comp (h:DerH N F L) (c:T) {q:ℕ} (hq:q ≠ 0) :
    DerH N (F.comp (C c*X^q)) (q*L.comp (C c*X^q)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  obtain ⟨D, hD⟩ := h
  have h1 := congrArg (fun P:T[X] => P.comp (C c*X^(r+1))) hD
  simp only [sub_comp, mul_comp, pow_comp, X_comp] at h1
  refine ⟨((r:T[X])+1)*(C c*X^r)^N*D.comp (C c*X^(r+1)), ?_⟩
  have h2:(C c*X^(r+1):T[X])^N = X^N*(C c*X^r)^N := by ring
  rw [h2] at h1
  rw [derivative_comp, derivative_C_mul, derivative_X_pow_succ, map_add, map_natCast, map_one]
  push_cast
  linear_combination ((r:T[X])+1)*h1
/-- 环化简，把系数化为积 -/
theorem derEqCoeff2 (F:T[X]) (m:ℕ):(X*derivative F).coeff m = m*F.coeff m := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
/-- 对m归纳得X^N∣F-G -/
theorem DerH.isomorphicA [NoZeroDivisors T] [CharZero T] (h:DerH N F L) (h':DerH N G L)
    (h0:F.coeff 0 = G.coeff 0) (hL:L.coeff 0 = 0):X^N ∣ F-G := by
  have hD:X^N ∣ X*derivative (F-G)-(F-G)*L := by
    have e:X*derivative (F-G)-(F-G)*L =
        (X*derivative F-F*L)-(X*derivative G-G*L) := by rw [derivative_sub]; ring
    rw [e]
    exact dvd_sub h h'
  suffices H: ∀ m ≤ N, X^m ∣ F-G from H N le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have ih := ih (by omega)
    have h1:X^(m+1) ∣ (F-G)*L := by
      rw [pow_succ]
      exact mul_dvd_mul ih (X_dvd_iff.2 hL)
    have h2:X^(m+1) ∣ X*derivative (F-G) := by
      simpa using dvd_add ((pow_dvd_pow X hm).trans hD) h1
    have h3:(m:T)*(F-G).coeff m = 0 := by
      rw [← derEqCoeff2]
      exact X_pow_dvd_iff.1 h2 m (Nat.lt_succ_self m)
    have h4:(F-G).coeff m = 0 := by
      rcases mul_eq_zero.1 h3 with h5 | h5
      · obtain rfl:m = 0 := by exact_mod_cast h5
        rw [coeff_sub, h0, sub_self]
      · exact h5
    refine X_pow_dvd_iff.2 fun d hd => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | rfl
    · exact X_pow_dvd_iff.1 ih d hd
    · exact h4
/-- 求和构造截断多项式 -/
def evRange (a:ℕ → T) (N:ℕ):T[X] := ∑ i ∈ Finset.range N, C (a i)*X^i
/-- 化简得(evRange a N).coeff m=a m -/
theorem coeffE52 (a:ℕ → T) {m:ℕ} (hm:m < N):(evRange a N).coeff m = a m := by
  simp [evRange, coeff_X_pow, hm]
/-- 把映射化为evRange -/
theorem polySumGt (a:ℕ → T) (f:T →+* T'):(evRange a N).map f = evRange (fun i => f (a i)) N := by
  simp [evRange, Polynomial.map_sum]
/-- 将evRange化为和 -/
theorem addEqPow9 (a:ℕ → T):evRange a (N+1) = evRange a N+C (a N)*X^N := Finset.sum_range_succ _ _
/-- 逐项得DerH N (evRange a N) L -/
theorem derH {a:ℕ → T}
    (h: ∀ m < N, m*a m = ∑ ijA ∈ Finset.HasAntidiagonal.antidiagonal m, a ijA.1*L.coeff ijA.2) :
    DerH N (evRange a N) L := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  rw [coeff_sub, derEqCoeff2, coeffE52 a hm, h m hm, coeff_mul, sub_eq_zero]
  refine Finset.sum_congr rfl fun ijA hij => ?_
  rw [coeffE52 a (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij; omega)]
variable {p:ℕ}
variable (p) in
/-- 求和构造截断多项式 -/
def range22 (w:ℕ → T) (J:ℕ):T[X] := ∑ j ∈ Finset.range J, C (w j)*X^p^j
/-- 把映射化为range22 -/
theorem range39 (w:ℕ → T) (J:ℕ) (f:T →+* T') :
    (range22 p w J).map f = range22 p (fun j => f (w j)) J := by
  simp [range22, Polynomial.map_sum]
/-- 化简得(range22 p w J).coeff 0=0 -/
theorem rangeEqZero (hp:p ≠ 0) (w:ℕ → T) (J:ℕ):(range22 p w J).coeff 0 = 0 := by
  have (j:ℕ):0 ≠ p^j := (pow_ne_zero j hp).symm
  simp [range22, coeff_X_pow, this]
/-- 整数运算证X^N整除差 -/
theorem powDvdRange (hp:p ≠ 0) (w:ℕ → T) {J J':ℕ} (hJA:N ≤ p^J) (hJ':N ≤ p^J') :
    X^N ∣ range22 p w J-range22 p w J' := by
  wlog hle:J' ≤ J generalizing J J'
  · rw [← dvd_neg, neg_sub]
    exact this hJ' hJA (by omega)
  rw [range22, range22, Finset.sum_range_sub_sum_range hle]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (pow_dvd_pow X (hJ'.trans ?_)) _
  exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp) (Finset.mem_filter.1 hj).2
end APF.PPM.WCP.PowComp
end
end

/- P.M05734 -/
section
noncomputable section
namespace APF.PPM.WCP.PowComp
open Polynomial
variable {p:ℕ} [hp:Fact p.Prime]
variable (p) in
/-- 用系数定义normLeN -/
def normLeN (m:ℕ):ℚ_[p] := (range22 p (fun _ => (1:ℚ_[p])) m).coeff m
variable (p) in
/-- 逐分支定义decreasingByA -/
def decreasingByA:ℕ → ℚ_[p]
  | 0 => 1
  | n+1 => (∑ i:Fin (n+1), decreasingByA i*normLeN p (n+1-i))/(n+1)
decreasing_by exact i.2
/-- 改写得decreasingByA p 0=1 -/
theorem decreasingEqOne2:decreasingByA p 0 = 1 := by rw [decreasingByA]
/-- 形式指数中有normLeN p 0=0 -/
theorem valEqZero799:normLeN p 0 = 0 := rangeEqZero hp.out.ne_zero _ _
/-- 化简得normLeN p 1=1 -/
theorem one154:normLeN p 1 = 1 := by simp [normLeN, range22]
/-- 化简得decreasingByA p 1=1 -/
theorem decreasingEqOne:decreasingByA p 1 = 1 := by
  rw [decreasingByA]
  simp [decreasingEqOne2, one154]
/-- 把系数化为normLeN p m -/
theorem coeff162 {m J:ℕ} (h:m < p^J):(range22 p (fun _ => (1:ℚ_[p])) J).coeff m = normLeN p m := by
  have := X_pow_dvd_iff.1 (powDvdRange (N := m+1) hp.out.ne_zero (fun _ => (1:ℚ_[p])) h
    (Nat.lt_pow_self hp.out.one_lt)) m (Nat.lt_succ_self m)
  rwa [coeff_sub, sub_eq_zero] at this
/-- 分情形，将积展开为有限和 -/
theorem decreasingEqRange (m:ℕ):m*decreasingByA p m = ∑ i ∈ Finset.range (m+1), decreasingByA p i*normLeN p (m-i) := by
  rw [Finset.sum_range_succ, Nat.sub_self, valEqZero799, mul_zero, add_zero]
  cases m with
  | zero => simp
  | succ n =>
    rw [decreasingByA, Finset.sum_range (fun i => decreasingByA p i*normLeN p (n+1-i))]
    push_cast
    exact mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)
/-- 用sum_congr推出DerH -/
theorem decreasingGt {N J:ℕ} (h:N ≤ p^J):DerH N (evRange (decreasingByA p) N) (range22 p (fun _ => 1) J) := by
  refine derH fun m hm => ?_
  rw [decreasingEqRange, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => decreasingByA p i*(range22 p (fun _ => (1:ℚ_[p])) J).coeff j)]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff162 (by omega)]
/-- 用hNeA推出DerH -/
theorem facGt6 (N:ℕ) :
    DerH N (evRange (fun i => (p:ℚ_[p])^i/i.factorial) N) ((p:ℚ_[p][X])*X) := by
  refine derH fun m _ => ?_
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_single (m, 1)]
    · have h1:(m.factorial:ℚ_[p]) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      have h2:(m:ℚ_[p])+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      simp only [Nat.factorial_succ, coeff_natCast_mul, coeff_X_one]
      push_cast
      field_simp
      ring
    · rintro ⟨i, j⟩ hij hNeA
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
      have h2:1 ≠ j := by
        rintro rfl
        exact hNeA (by simp at h1 ⊢; omega)
      simp [coeff_natCast_mul, coeff_X, h2]
    · simp
/-- 选取e实现e等式 -/
theorem fac9 (n:ℕ) :
    ∃ e:ℤ_[p], (e:ℚ_[p]) = (p:ℚ_[p])^n/(n+1).factorial := by
  refine ⟨⟨_, ?_⟩, rfl⟩
  have h1:((n+1).factorial:ℚ_[p]) ≠ 0 := by exact_mod_cast (n+1).factorial_ne_zero
  have h2:(p:ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h3 := multiplicity_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n)
  rw [PadicInt.mem_subring_iff, Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv, Padic.valuation_mul (pow_ne_zero n h2) (inv_ne_zero h1),
    Padic.valuation_pow, Padic.valuation_inv, Padic.valuation_p, Padic.valuation_natCast]
  simp only [Nat.succ_eq_add_one] at h3
  omega
/-- 选取E实现evRange等式 -/
theorem facEqMap (N:ℕ): ∃ E:ℤ_[p][X],
    evRange (fun i => (p:ℚ_[p])^i/i.factorial) (N+1) = 1+p*E.map (algebraMap ℤ_[p] ℚ_[p]) := by
  induction N with
  | zero => exact ⟨0, by simp [evRange]⟩
  | succ N ih =>
    obtain ⟨E, hE⟩ := ih
    obtain ⟨e, he⟩ := fac9 (p := p) N
    refine ⟨E+C e*X^(N+1), ?_⟩
    have h1:(p:ℚ_[p])^(N+1)/(N+1).factorial = p*e := by rw [he]; ring
    rw [addEqPow9, hE, h1]
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_mul, map_natCast,
      PadicInt.algebraMap_apply]
    ring
/-- 化简证X^(N+1)整除差 -/
theorem powDvdDecreasing (N:ℕ):X^(N+1) ∣ evRange (decreasingByA p) (N+1)^p -
    expand ℚ_[p] p (evRange (decreasingByA p) (N+1))*evRange (fun i => (p:ℚ_[p])^i/i.factorial) (N+1) := by
  have hN:N+1 ≤ p^N := Nat.lt_pow_self hp.out.one_lt
  have hN':N+1 ≤ p^(N+1) := (Nat.lt_pow_self hp.out.one_lt).le
  have h1 := (decreasingGt hN').pow p
  have h2 := ((decreasingGt hN).comp 1 hp.out.ne_zero).mul (facGt6 (p := p) (N+1))
  have e:(p:ℚ_[p][X])*(range22 p (fun _ => (1:ℚ_[p])) N).comp (C 1*X^p)+(p:ℚ_[p][X])*X =
      (p:ℚ_[p][X])*range22 p (fun _ => (1:ℚ_[p])) (N+1) := by
    simp only [range22, Finset.sum_range_succ', sum_comp, map_one, one_mul, pow_comp, X_comp, ← pow_mul, ← pow_succ',
      pow_zero, pow_one, mul_add]
  rw [e, map_one, one_mul, ← expand_eq_comp_X_pow] at h2
  refine h1.isomorphicA h2 ?_ ?_
  · rw [← constantCoeff_apply, map_pow, constantCoeff_apply]
    simp [coeff_expand hp.out.pos, coeffE52, decreasingEqOne2]
  · rw [coeff_natCast_mul, rangeEqZero hp.out.ne_zero, mul_zero]
/-- 选取D实现B^p等式 -/
theorem powEqExpand2 (B:ℤ_[p][X]): ∃ D:ℤ_[p][X], B^p = expand ℤ_[p] p B+p*D := by
  have h:C (p:ℤ_[p]) ∣ B^p-expand ℤ_[p] p B := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      ← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand, ZMod.expand_card, sub_self, coeff_zero]
  obtain ⟨D, hD⟩ := h
  exact ⟨D, by rw [← map_natCast C, ← hD]; ring⟩
/-- 选取c实现c等式 -/
theorem decreasingBy3 (n:ℕ) (b:ℕ → ℤ_[p]) (hb: ∀ i < n+1, (b i:ℚ_[p]) = decreasingByA p i) :
    ∃ c:ℤ_[p], (c:ℚ_[p]) = decreasingByA p (n+1) := by
  obtain ⟨E, hE⟩ := facEqMap (p := p) (n+1)
  obtain ⟨D, hD⟩ := powEqExpand2 (evRange b (n+1))
  set B:ℚ_[p][X] := evRange (decreasingByA p) (n+1) with hB
  have hmapAux:(evRange b (n+1)).map (algebraMap ℤ_[p] ℚ_[p]) = B := by
    rw [polySumGt]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [PadicInt.algebraMap_apply, hb i (Finset.mem_range.1 hi)]
  have hD':B^p = expand ℚ_[p] p B+p*D.map (algebraMap ℤ_[p] ℚ_[p]) := by
    have := congrArg (Polynomial.map (algebraMap ℤ_[p] ℚ_[p])) hD
    simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_natCast, map_expand,
      hmapAux] using this
  set a := decreasingByA p (n+1)
  have h1:X^(n+2) ∣ (B+C a*X^(n+1))^p-(B^p+(p:ℚ_[p][X])*(C a*X^(n+1))) := by
    obtain ⟨k, hk⟩ := powAddExpansion B (C a*X^(n+1)) p
    obtain ⟨B', hB'⟩:X ∣ B^(p-1)-1 := by
      rw [X_dvd_iff, coeff_sub, ← constantCoeff_apply, map_pow, constantCoeff_apply, hB,
        coeffE52 _ (Nat.succ_pos n), decreasingEqOne2, one_pow, AddMonoidAlgebra.coeff_one_zero, sub_self]
    refine ⟨(p:ℚ_[p][X])*B'*C a+k*C a^2*X^n, ?_⟩
    rw [hk]
    linear_combination ((p:ℚ_[p][X])*C a*X^(n+1))*hB'
  have h2:X^(n+2) ∣ expand ℚ_[p] p (C a*X^(n+1)) := by
    rw [map_mul, map_pow, expand_X, ← pow_mul]
    exact Dvd.dvd.mul_left (pow_dvd_pow X (by have := hp.out.two_le; nlinarith)) _
  have h3 := powDvdDecreasing (p := p) (n+1)
  rw [hE, addEqPow9, map_add, ← hB] at h3
  have h4:X^(n+2) ∣ (p:ℚ_[p][X])*(C a*X^(n+1) -
      (expand ℤ_[p] p (evRange b (n+1))*E-D).map (algebraMap ℤ_[p] ℚ_[p])) := by
    convert dvd_add (dvd_sub h3 h1)
      (h2.mul_right (1+(p:ℚ_[p][X])*E.map (algebraMap ℤ_[p] ℚ_[p]))) using 1
    rw [Polynomial.map_sub, Polynomial.map_mul, map_expand, hmapAux, hD']
    ring
  have h5 := X_pow_dvd_iff.1 h4 (n+1) (Nat.lt_succ_self _)
  rw [coeff_natCast_mul, coeff_sub, coeff_map, coeff_C_mul, coeff_X_pow_self, mul_one, mul_eq_zero] at h5
  refine ⟨_, (sub_eq_zero.1 (h5.resolve_left ?_)).symm⟩
  exact_mod_cast hp.out.ne_zero
/-- 选取c实现c等式 -/
theorem decreasingBy2 (n:ℕ): ∃ c:ℤ_[p], (c:ℚ_[p]) = decreasingByA p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨1, by simp [decreasingEqOne2]⟩
    | succ n =>
      choose! b hb using ih
      exact decreasingBy3 n b hb
variable (p) in
/-- 选取函数b满足b -/
theorem pow137: ∃ b:ℕ → ℤ_[p], b 0 = 1 ∧ b 1 = 1 ∧
    ∀ J:ℕ, DerH (p^J) (evRange b (p^J)) (range22 p (fun _ => 1) J) := by
  choose b hb using decreasingBy2 (p := p)
  refine ⟨b, Subtype.ext ((hb 0).trans decreasingEqOne2), Subtype.ext ((hb 1).trans decreasingEqOne), fun J => ?_⟩
  refine DerH.keyMvP (algebraMap ℤ_[p] ℚ_[p]) Subtype.val_injective ?_
  simpa only [polySumGt, range39, map_one, PadicInt.algebraMap_apply, hb] using decreasingGt (le_refl (p^J))
end APF.PPM.WCP.PowComp
end
end

/- P.M17840 -/
section
noncomputable section
namespace APF.PPM.WCP.PowComp
open Polynomial
variable {p:ℕ} [hp:Fact p.Prime]
/-- 用连乘定义rangeCoeff7 -/
def rangeCoeff7 {S:Type*} [CommRing S] (b:ℕ → S) (n:ℕ) (ξ:WittVector p S) (ν:S):S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p^n), b i*(ξ.coeff k*ν^p^k)^i
/-- 化简证f与rangeCoeff7换序 -/
theorem rangeCoeff8 {S S':Type*} [CommRing S] [CommRing S'] (f:S →+* S') (b:ℕ → S) (n:ℕ)
    (ξ:WittVector p S) (ν:S) :
    f (rangeCoeff7 b n ξ ν) = rangeCoeff7 (fun i => f (b i)) n (WittVector.map f ξ) (f ν) := by
  simp [rangeCoeff7, WittVector.map_coeff]
variable {T:Type*} [CommRing T]
/-- 将rangeCoeff7展开为连乘 -/
theorem rangeEqRange2 (b:ℕ → T) (n:ℕ) (ξ:WittVector p T) :
    rangeCoeff7 (fun i => C (b i)) n (WittVector.map C ξ) X =
      ∏ k ∈ Finset.range n, (evRange b (p^n)).comp (C (ξ.coeff k)*X^p^k) := by
  simp [rangeCoeff7, evRange, WittVector.map_coeff, sum_comp]
/-- 整数运算证X^p^n整除差 -/
theorem powDvdRange3 (n k:ℕ) (x:T) :
    X^p^n ∣ ((p^k:ℕ):T[X])*(range22 p (fun _ => (1:T)) n).comp (C x*X^p^k) -
      ∑ j ∈ Finset.range (n-k), C ((p:T)^k*x^p^j)*X^p^(k+j) := by
  have e:((p^k:ℕ):T[X])*(range22 p (fun _ => (1:T)) n).comp (C x*X^p^k) =
      ∑ j ∈ Finset.range n, C ((p:T)^k*x^p^j)*X^p^(k+j) := by
    simp only [range22, sum_comp, map_one, one_mul, pow_comp, X_comp, Finset.mul_sum, mul_pow, ← pow_mul, ← pow_add,
      map_mul, map_pow, map_natCast, Nat.cast_pow, mul_assoc]
  rw [e, Finset.sum_range_sub_sum_range (Nat.sub_le n k)]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (pow_dvd_pow X ?_) _
  exact Nat.pow_le_pow_right hp.out.pos (by have := (Finset.mem_filter.1 hj).2; omega)
/-- 逐项，将range22展开为二重和 -/
theorem wittEqRange2 (n:ℕ) (ξ:WittVector p T) :
    range22 p (fun j => WittVector.ghostComponent j ξ) n = ∑ k ∈ Finset.range n,
      ∑ j ∈ Finset.range (n-k), C ((p:T)^k*ξ.coeff k^p^j)*X^p^(k+j) := by
  rw [← Finset.sum_range_diag_flip n (fun k j => C ((p:T)^k*ξ.coeff k^p^j)*X^p^(k+j))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
/-- 由同余性证映射保持DerH -/
theorem rangeGtVec {b:ℕ → T} {n:ℕ} (hb:DerH (p^n) (evRange b (p^n)) (range22 p (fun _ => 1) n))
    (ξ:WittVector p T):DerH (p^n) (rangeCoeff7 (fun i => C (b i)) n (WittVector.map C ξ) X)
      (range22 p (fun j => WittVector.ghostComponent j ξ) n) := by
  rw [rangeEqRange2, wittEqRange2]
  exact DerH.inlMemInr _ fun k _ =>
    (hb.comp (ξ.coeff k) (pow_ne_zero k hp.out.ne_zero)).congr (powDvdRange3 n k _)
/-- 改写证系数为一 -/
theorem rangeCoeffEqOne {b:ℕ → T} (hb:b 0 = 1) (n:ℕ) (ξ:WittVector p T) :
    (rangeCoeff7 (fun i => C (b i)) n (WittVector.map C ξ) X).coeff 0 = 1 := by
  rw [rangeEqRange2, coeff_zero_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_pow, eval_X, zero_pow (pow_ne_zero k hp.out.ne_zero),
    mul_zero, ← coeff_zero_eq_eval_zero, coeffE52 b (pow_pos hp.out.pos n), hb]
/-- 化简证X^p^n整除差 -/
theorem powDvdCoeff [NoZeroDivisors T] [CharZero T] {b:ℕ → T} {n:ℕ} (hb0Aux:b 0 = 1)
    (hb:DerH (p^n) (evRange b (p^n)) (range22 p (fun _ => 1) n)) (ξ η:WittVector p T) :
    X^p^n ∣ rangeCoeff7 (fun i => C (b i)) n (WittVector.map C (ξ+η)) X -
      rangeCoeff7 (fun i => C (b i)) n (WittVector.map C ξ) X*rangeCoeff7 (fun i => C (b i)) n (WittVector.map C η) X := by
  have h := (rangeGtVec hb ξ).mul (rangeGtVec hb η)
  have e:range22 p (fun j => WittVector.ghostComponent j ξ) n+range22 p (fun j => WittVector.ghostComponent j η) n =
      range22 p (fun j => WittVector.ghostComponent j (ξ+η)) n := by
    simp only [range22, map_add, add_mul, Finset.sum_add_distrib]
  rw [e] at h
  refine (rangeGtVec hb (ξ+η)).isomorphicA h ?_ (rangeEqZero hp.out.ne_zero _ _)
  simp only [mul_coeff_zero, rangeCoeffEqOne hb0Aux, mul_one]
/-- 将rangeCoeff7化为积 -/
theorem rangeCoeff2 {b:ℕ → ℤ_[p]} {n:ℕ} (hb0Aux:b 0 = 1)
    (hb:DerH (p^n) (evRange b (p^n)) (range22 p (fun _ => 1) n)) {S:Type*} [CommRing S] (f:ℤ_[p] →+* S)
    {ν:S} (hν:ν^p^n = 0) (ξ η:WittVector p S) :
    rangeCoeff7 (fun i => f (b i)) n (ξ+η) ν = rangeCoeff7 (fun i => f (b i)) n ξ ν*rangeCoeff7 (fun i => f (b i)) n η ν := by
  let x:WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p]) := WittVector.mk p fun k => MvPolynomial.X (.inl k)
  let y:WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p]) := WittVector.mk p fun k => MvPolynomial.X (.inr k)
  let g:MvPolynomial (ℕ ⊕ ℕ) ℤ_[p] →+* S := MvPolynomial.eval₂Hom f (Sum.elim ξ.coeff η.coeff)
  let G:(MvPolynomial (ℕ ⊕ ℕ) ℤ_[p])[X] →+* S := eval₂RingHom g ν
  have hC (z:WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p])) :
      WittVector.map G (WittVector.map C z) = WittVector.map g z := by
    ext k
    simp [G, WittVector.map_coeff]
  have hx:WittVector.map g x = ξ := by
    ext k
    simp [g, x, WittVector.map_coeff]
  have hy:WittVector.map g y = η := by
    ext k
    simp [g, y, WittVector.map_coeff]
  have hb' := hb.map (MvPolynomial.C (σ := ℕ ⊕ ℕ))
  simp only [polySumGt, range39, map_one] at hb'
  have h := map_dvd G (powDvdCoeff (by simp [hb0Aux]) hb' x y)
  have hX:G X = ν := by simp [G]
  have hf (i:ℕ):G (C (MvPolynomial.C (b i))) = f (b i) := by simp [G, g]
  simpa only [map_pow, map_sub, map_mul, rangeCoeff8, hC, map_add, hx, hy, hX, hf, hν, zero_dvd_iff,
    sub_eq_zero] using h
end APF.PPM.WCP.PowComp
end
end

/- P.M67256 -/
section
noncomputable section
namespace APF.PPM.WCP.ProdEqOneDep
open MvPolynomial
/-- FamA含G及mono -/
structure FamA (K A W:Type) [CommRing K] [CommRing A] [Algebra K A] [AddCommMonoid W] where
  G:(W → Prop) → Submodule K A
  mono: ∀ {S S':W → Prop}, (∀ w, S w → S' w) → G S ≤ G S'
  one: ∀ {S:W → Prop}, S 0 → 1 ∈ G S
  mul: ∀ {S S' S'':W → Prop}, (∀ w w', S w → S' w' → S'' (w+w')) → ∀ {x y:A}, x ∈ G S → y ∈ G S' →
    x*y ∈ G S''
variable {K A W:Type} [CommRing K] [CommRing A] [Algebra K A] [AddCommMonoid W]
/-- 要求AddCommMon含zero及和 -/
structure AddCommMon {M W:Type} [AddCommMonoid M] [AddCommMonoid W] (R:M → W → Prop):Prop where
  zero:R 0 0
  add: ∀ a b w w', R a w → R b w' → R (a+b) (w+w')
/-- 按定义，将AddCommMon值化为a -/
theorem aE44:AddCommMon fun a w:W => w = a := ⟨rfl, fun _ _ _ _ h h' => by rw [h, h']⟩
namespace FamA
variable (F:FamA K A W) {M:Type} [AddCommMonoid M] {R:M → W → Prop}
/-- 通过像集拉回给定族 -/
def comapSm {W':Type} [AddCommMonoid W'] (φ:W' →+ W):FamA K A W' where
  G S := F.G fun w => ∃ s, S s ∧ w = φ s
  mono h := F.mono fun _ ⟨s, hs, e⟩ => ⟨s, h s hs, e⟩
  one h := F.one ⟨0, h, (map_zero φ).symm⟩
  mul h _ _ := F.mul fun _ _ ⟨s, hs, e⟩ ⟨s', hs', e'⟩ => ⟨s+s', h s s' hs hs', by rw [e, e', map_add]⟩
/-- 对s归纳证连乘属于和式 -/
theorem prodDep2 (hR:AddCommMon R) {α:Type} (s:Finset α) {a:α → M} {x:α → A}
    (h: ∀ i ∈ s, x i ∈ F.G (R (a i))): ∏ i ∈ s, x i ∈ F.G (R (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one hR.zero
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact F.mul (hR.add _ _) (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 化简得x^n∈F.G (R (n•a)) -/
theorem comapLinMap (hR:AddCommMon R) {a:M} {x:A} (h:x ∈ F.G (R a)) (n:ℕ):x^n ∈ F.G (R (n • a)) := by
  simpa using F.prodDep2 hR (Finset.range n) (a := fun _ => a) (x := fun _ => x) fun _ _ => h
/-- 改写证(z:A)*x属于F.G S -/
theorem sfDep {S:W → Prop} {x:A} (h:x ∈ F.G S) (z:ℕ):(z:A)*x ∈ F.G S := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem h z
/-- 连乘属于F.G -/
theorem prodGtTrue {α:Type} (s:Finset α) {x:α → A} (h: ∀ i ∈ s, x i ∈ F.G fun _ => True) :
    ∏ i ∈ s, x i ∈ F.G fun _ => True :=
  F.prodDep2 (R := fun (_:ℕ) _ => True) ⟨trivial, fun _ _ _ _ _ _ => trivial⟩ s (a := fun _ => 0) h
/-- x^n属于F.G -/
theorem powGtTrue {x:A} (h:x ∈ F.G fun _ => True) (n:ℕ):x^n ∈ F.G fun _ => True :=
  F.comapLinMap (R := fun (_:ℕ) _ => True) ⟨trivial, fun _ _ _ _ _ _ => trivial⟩ (a := 0) h n
/-- 环化简得∏i∈s,x i-1∈F.G S -/
theorem prodMemSub {S:W → Prop} (hS: ∀ w w', S w → S (w+w')) {α:Type} (s:Finset α) {x:α → A}
    (h: ∀ i ∈ s, x i-1 ∈ F.G S): ∏ i ∈ s, x i-1 ∈ F.G S := by
  refine Finset.prod_induction x (fun y => y-1 ∈ F.G S) (fun y y' hy hy' => ?_) (by simp) h
  have:y*y'-1 = (y-1)*(y'-1)+(y-1)+(y'-1) := by ring
  rw [this]
  exact add_mem (add_mem (F.mul (fun w w' hw _ => hS w w' hw) hy hy') hy) hy'
/-- 对s归纳证连乘属于和式 -/
theorem natEqCoeff {R':M → W → Prop} (hR:AddCommMon R) (hle: ∀ a w, R' a w → R a w)
    (hR': ∀ a b w w', R' a w → R b w' → R' (a+b) (w+w')) {α:Type} (s:Finset α) {a:α → M}
    {x y:α → A} (hy: ∀ i ∈ s, y i ∈ F.G (R (a i))) (hxy: ∀ i ∈ s, x i-y i ∈ F.G (R' (a i))) :
    ∏ i ∈ s, x i - ∏ i ∈ s, y i ∈ F.G (R' (∑ i ∈ s, a i)) := by
  classical
  have hx: ∀ i ∈ s, x i ∈ F.G (R (a i)) := fun i hi => by
    simpa using add_mem (F.mono (hle _) (hxy i hi)) (hy i hi)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hm := Finset.mem_insert_self i s
    have hs: ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have:x i * ∏ j ∈ s, x j-y i * ∏ j ∈ s, y j =
        (x i-y i) * ∏ j ∈ s, x j+(∏ j ∈ s, x j - ∏ j ∈ s, y j)*y i := by ring
    rw [this]
    refine add_mem (F.mul (hR' _ _) (hxy i hm) (F.prodDep2 hR s fun j hj => hx j (hs j hj))) ?_
    rw [add_comm (a i)]
    exact F.mul (hR' _ _) (ih (fun j hj => hy j (hs j hj)) (fun j hj => hxy j (hs j hj))
      fun j hj => hx j (hs j hj)) (hy i hm)
/-- 化简得x^n-y^n∈F.G (R' (n•a)) -/
theorem powMem9 {R':M → W → Prop} (hR:AddCommMon R) (hle: ∀ a w, R' a w → R a w)
    (hR': ∀ a b w w', R' a w → R b w' → R' (a+b) (w+w')) {a:M} {x y:A} (hy:y ∈ F.G (R a))
    (hxy:x-y ∈ F.G (R' a)) (n:ℕ):x^n-y^n ∈ F.G (R' (n • a)) := by
  simpa using F.natEqCoeff hR hle hR' (Finset.range n) (a := fun _ => a) (x := fun _ => x) (y := fun _ => y)
    (fun _ _ => hy) fun _ _ => hxy
variable {σ:Type} {P P':(σ →₀ ℕ) → W → Prop}
/-- 要求Q.coeff I∈F.G (P I) -/
def IsLocalIdeal (P:(σ →₀ ℕ) → W → Prop) (Q:MvPolynomial σ A):Prop := ∀ I, Q.coeff I ∈ F.G (P I)
variable {F}
/-- 改写得F.IsLocalIdeal P (Q*Q') -/
theorem IsLocalIdeal.mul (hP:AddCommMon P) {Q Q':MvPolynomial σ A} (h:F.IsLocalIdeal P Q) (h':F.IsLocalIdeal P Q') :
    F.IsLocalIdeal P (Q*Q') := fun I => by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  exact F.mul (hP.add _ _) (h _) (h' _)
/-- 分类得F.IsLocalIdeal P 1 -/
theorem dep34 (hP:AddCommMon P):F.IsLocalIdeal P 1 := fun I => by
  classical
  rw [coeff_one]
  split_ifs with h
  · exact h ▸ F.one hP.zero
  · exact zero_mem _
/-- 连乘保持F.IsLocalIdeal -/
theorem IsLocalIdeal.inlMemInr (hP:AddCommMon P) {α:Type} (s:Finset α) {Q:α → MvPolynomial σ A}
    (h: ∀ i ∈ s, F.IsLocalIdeal P (Q i)):F.IsLocalIdeal P (∏ i ∈ s, Q i) :=
  Finset.prod_induction Q (F.IsLocalIdeal P) (fun _ _ => IsLocalIdeal.mul hP) (dep34 hP) h
/-- 逐系数证差属于F.G (P' I) -/
theorem IsLocalIdeal.coeffMem9 (hP': ∀ I J w w', I ≠ 0 → J ≠ 0 → P I w → P J w' → P' (I+J) (w+w'))
    {Q Q':MvPolynomial σ A} (h:F.IsLocalIdeal P Q) (h':F.IsLocalIdeal P Q') (h0:constantCoeff Q = 1)
    (h0Aux:constantCoeff Q' = 1) {I:σ →₀ ℕ} (hI:I ≠ 0) :
    (Q*Q').coeff I-(Q.coeff I+Q'.coeff I) ∈ F.G (P' I) := by
  classical
  have hNeA:((I, 0):(σ →₀ ℕ) × (σ →₀ ℕ)) ≠ (0, I) := fun e => hI (Prod.ext_iff.1 e).1
  have hsub:({(I, 0), (0, I)}:Finset ((σ →₀ ℕ) × (σ →₀ ℕ))) ⊆
      Finset.HasAntidiagonal.antidiagonal I := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp
  rw [constantCoeff_eq] at h0 h0Aux
  rw [coeff_mul, ← Finset.sum_sdiff hsub, Finset.sum_pair hNeA]
  simp only [h0, h0Aux, mul_one, one_mul, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun q hq => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hq
  have he := Finset.HasAntidiagonal.mem_antidiagonal.1 h1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
  rw [← he]
  refine F.mul (fun w w' => hP' _ _ w w' (fun e => h2.2 ?_) fun e => h2.1 ?_) (h _) (h' _)
  · exact Prod.ext e (by simpa [e] using he)
  · exact Prod.ext (by simpa [e] using he) e
/-- 对s归纳证差属于F.G (P' I) -/
theorem IsLocalIdeal.coeffMem5 (hP:AddCommMon P)
    (hP': ∀ I J w w', I ≠ 0 → J ≠ 0 → P I w → P J w' → P' (I+J) (w+w')) {α:Type} (s:Finset α)
    {Q:α → MvPolynomial σ A} (h: ∀ i ∈ s, F.IsLocalIdeal P (Q i)) (h0: ∀ i ∈ s, constantCoeff (Q i) = 1)
    {I:σ →₀ ℕ} (hI:I ≠ 0):(∏ i ∈ s, Q i).coeff I - ∑ i ∈ s, (Q i).coeff I ∈ F.G (P' I) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one, hI.symm]
  | insert i s hi ih =>
    have hm := Finset.mem_insert_self i s
    have hs: ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 := IsLocalIdeal.coeffMem9 hP' (h i hm) (IsLocalIdeal.inlMemInr hP s fun j hj => h j (hs j hj)) (h0 i hm)
      (by rw [map_prod]; exact Finset.prod_eq_one fun j hj => h0 j (hs j hj)) hI
    have h2 := ih (fun j hj => h j (hs j hj)) fun j hj => h0 j (hs j hj)
    convert add_mem h1 h2 using 1
    ring
end FamA
end APF.PPM.WCP.ProdEqOneDep
end
end

/- P.M66337 -/
section
noncomputable section
namespace APF.PPM.WCP.BinDeg3
variable {σ:Type} {w:σ → ℝ}
/-- 分类时用权重控制积 -/
theorem mulLeFinsupp (hw: ∀ v, 0 < w v) (a:σ →₀ ℕ) (v:σ):(a v:ℝ)*w v ≤ Finsupp.weight w a := by
  by_cases hvAux:v ∈ a.support
  · rw [Finsupp.weight_apply, Finsupp.sum]
    simpa only [nsmul_eq_mul] using
      Finset.single_le_sum (f := fun u => a u • w u) (fun u _ => nsmul_nonneg (hw u).le _) hvAux
  · rw [Finsupp.notMem_support_iff.mp hvAux, Nat.cast_zero, zero_mul, Finsupp.weight_apply]
    exact Finset.sum_nonneg fun u _ => nsmul_nonneg (hw u).le _
/-- 化简证明logBd103 -/
theorem logBd103 [Finite σ] (hw: ∀ v, 0 < w v) (T:ℝ):{a:σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v => ⌈T/w v⌉₊ : σ →₀ ℕ)).subset fun a ha v => ?_
  have h:(a v:ℝ) ≤ T/w v := (le_div_iff₀ (hw v)).mpr ((mulLeFinsupp hw a v).trans ha)
  have:(a v:ℝ) ≤ (⌈T/w v⌉₊ : ℕ) := h.trans (Nat.le_ceil _)
  simpa using this
variable (w) in
/-- 用条件集定义pts -/
def pts (s:Finset σ) (P:ℝ → Prop):Set (σ →₀ ℕ) := {a | a.support ⊆ s ∧ P (Finsupp.weight w a)}
/-- 推出(pts w s P).Finite -/
theorem pts6 [Finite σ] (hw: ∀ v, 0 < w v) (s:Finset σ) {P:ℝ → Prop} {T:ℝ} (hP: ∀ x, P x → x ≤ T) :
    (pts w s P).Finite :=
  (logBd103 hw T).subset fun _ ha => hP _ ha.2
/-- 用外延性，将pts化为条件集 -/
theorem ptsEqFinsupp [Fintype σ] (P:ℝ → Prop):pts w Finset.univ P = {a | P (Finsupp.weight w a)} := by
  ext a; simp [pts]
/-- 用外延性求pts的值 -/
theorem pts4 {P:ℝ → Prop} (h:P 0):pts w ∅ P = {0} := by
  ext a
  constructor
  · intro ha
    simpa using ha.1
  · rintro rfl
    exact ⟨by simp, by simpa using h⟩
/-- 用外延性，将pts化为并 -/
theorem pts2 [DecidableEq σ] (s:Finset σ) (v:σ) (P:ℝ → Prop) :
    pts w (insert v s) P = pts w s P ∪ (· + Finsupp.single v 1) '' pts w (insert v s) fun x => P (x+w v) := by
  have hwt: ∀ b:σ →₀ ℕ, Finsupp.weight w (b+Finsupp.single v 1) = Finsupp.weight w b+w v := fun b => by
    rw [map_add, Finsupp.weight_single, one_smul]
  ext a
  constructor
  · rintro ⟨hs, hP⟩
    by_cases hvAux:a v = 0
    · refine Or.inl ⟨fun u hu => (Finset.mem_insert.mp (hs hu)).resolve_left ?_, hP⟩
      rintro rfl
      exact Finsupp.mem_support_iff.mp hu hvAux
    · have e := Finsupp.sub_add_single_one_cancel hvAux
      refine Or.inr ⟨a-Finsupp.single v 1, ⟨Finsupp.support_tsub.trans hs, ?_⟩, e⟩
      show P _
      rwa [← hwt, e]
  · rintro (⟨hs, hP⟩ | ⟨b, ⟨hs, hP⟩, rfl⟩)
    · exact ⟨hs.trans (Finset.subset_insert _ _), hP⟩
    · refine ⟨Finsupp.support_add.trans (Finset.union_subset hs ?_), by rw [hwt]; exact hP⟩
      exact Finsupp.support_single_subset.trans (by simp)
/-- 把基数化为和 -/
theorem pts5 [Finite σ] [DecidableEq σ] (hw: ∀ v, 0 < w v) {s:Finset σ} {v:σ} (hvAux:v ∉ s)
    {P:ℝ → Prop} {T:ℝ} (hP: ∀ x, P x → x ≤ T) :
    (pts w (insert v s) P).ncard = (pts w s P).ncard+(pts w (insert v s) fun x => P (x+w v)).ncard := by
  have h₂:(pts w (insert v s) fun x => P (x+w v)).Finite :=
    pts6 hw _ (T := T-w v) fun x hx => le_sub_iff_add_le.mpr (hP _ hx)
  rw [pts2 s v P, Set.ncard_union_eq _ (pts6 hw s hP) (h₂.image _),
    Set.ncard_image_of_injective _ (add_left_injective _)]
  rw [Set.disjoint_left]
  rintro _ ha ⟨b, -, rfl⟩
  exact hvAux (ha.1 (by simp))
/-- 对m归纳得Q T -/
theorem submFgIffFinDim {c:ℝ} (hc:0 < c) {Q:ℝ → Prop} (h: ∀ T, (0 ≤ T-c → Q (T-c)) → Q T) (T:ℝ) :
    Q T := by
  have key: ∀ m:ℕ, ∀ T:ℝ, T < m*c → Q T := by
    intro m
    induction m with
    | zero => exact fun T hT => h T fun h0 => absurd hT (by rw [Nat.cast_zero, zero_mul]; linarith)
    | succ m ih => exact fun T hT => h T fun _ => ih _ (by rw [Nat.cast_succ] at hT; linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (T/c)
  exact key m T ((div_lt_iff₀ hc).mp hm)
variable [Finite σ]
/-- 用连乘控制T的幂 -/
theorem cardPos4 (hw: ∀ v, 0 < w v) (s:Finset σ): ∀ T:ℝ, 0 < T →
    T^s.card ≤ (s.card.factorial * ∏ v ∈ s, w v)*(pts w s (· < T)).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; simp [pts4 (w := w) (P := (· < T)) hT]
  | insert v s hvAux ih =>
    have hv0Aux := hw v
    have hP:0 < ∏ u ∈ s, w u := Finset.prod_pos fun u _ => hw u
    rw [Finset.card_insert_of_notMem hvAux, Finset.prod_insert hvAux, Nat.factorial_succ]
    refine submFgIffFinDim hv0Aux fun T hrec hT => ?_
    rw [pts5 hw hvAux (T := T) fun _ hx => hx.le]
    simp only [← lt_sub_iff_add_lt]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (show (0:ℝ) ≤ (s.card+1)*w v by positivity)
    have h₂:T^(s.card+1)-(s.card+1)*w v*T^s.card ≤
        (((s.card+1)*s.card.factorial:ℕ)*(w v * ∏ u ∈ s, w u))*(pts w (insert v s) (· < T-w v)).ncard := by
      rcases lt_or_ge 0 (T-w v) with h | h
      · refine le_trans ?_ (hrec h.le h)
        have := pow_add_mul_le_add_pow hT.le (b := -w v) (by linarith) (s.card+1)
        rw [← sub_eq_add_neg, Nat.add_sub_cancel, Nat.cast_succ] at this
        linarith
      · refine le_trans ?_ (by positivity)
        have:T ≤ (s.card+1)*w v := by nlinarith [(Nat.cast_nonneg s.card:(0:ℝ) ≤ _)]
        rw [pow_succ', sub_nonpos]
        exact mul_le_mul_of_nonneg_right this (by positivity)
    push_cast at h₂ ⊢
    linarith
end APF.PPM.WCP.BinDeg3
end
end

/- P.M21827 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {σ τ:Type} {f:σ → τ} {e:σ → ℕ}
variable (f e) in
/-- 以映射复合构造up -/
def up:(σ →₀ ℕ) →+ (τ →₀ ℕ) :=
  Finsupp.liftAddHom fun v => (Finsupp.singleAddHom (f v)).comp (AddMonoidHom.mulLeft (e v))
/-- 核对up与Finsupp.single相等 -/
theorem finsupp26 (v:σ) (k:ℕ):up f e (Finsupp.single v k) = Finsupp.single (f v) (e v*k) := by
  simp [up]
/-- 对a归纳得up f e a (f v)=e v*a v -/
theorem mul229 (hf:Function.Injective f) (a:σ →₀ ℕ) (v:σ):up f e a (f v) = e v*a v := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb, mul_add]
  | single u k =>
    rw [finsupp26, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h:u = v
    · subst h; simp
    · simp [h, hf.ne h]
/-- 对a归纳得up f e a w=0 -/
theorem valEqZero464 (a:σ →₀ ℕ) {w:τ} (hw:w ∉ Set.range f):up f e a w = 0 := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb]
  | single u k => rw [finsupp26, Finsupp.single_apply, ite_eq_right fun h => hw ⟨u, h⟩]
/-- 逐点得∃a,up f e a=b -/
theorem neZeroLeLog [Finite σ] (hf:Function.Injective f) {b:τ →₀ ℕ} (h0: ∀ w ∉ Set.range f, b w = 0)
    (hd: ∀ v, e v ∣ b (f v)): ∃ a, up f e a = b := by
  choose a ha using hd
  refine ⟨Finsupp.equivFunOnFinite.symm a, Finsupp.ext fun w => ?_⟩
  by_cases hw:w ∈ Set.range f
  · obtain ⟨v, rfl⟩ := hw
    rw [mul229 hf, ha]
    rfl
  · rw [valEqZero464 _ hw, h0 w hw]
/-- 将Finsupp.weight化为权重 -/
theorem finsupp9 {w:σ → ℝ} {w':τ → ℝ} (h: ∀ v, e v*w' (f v) = w v) (a:σ →₀ ℕ) :
    Finsupp.weight w' (up f e a) = Finsupp.weight w a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k =>
    rw [finsupp26, Finsupp.weight_single, Finsupp.weight_single, ← h u, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    ring
variable {K:Type} [CommRing K]
/-- 对a归纳，将φ化为单项式 -/
theorem monomial6 {A:Type} [CommRing A] [Algebra K A] {φ:MvPolynomial σ K →ₐ[K] MvPolynomial τ A}
    (hφ: ∀ v, φ (X v) = X (f v)^e v) (a:σ →₀ ℕ):φ (monomial a 1) = monomial (up f e a) 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, ← mul_one (1:K), ← mul_one (1:A), ← monomial_mul_monomial, ← monomial_mul_monomial, map_mul,
      ha, hb]
  | single u k => rw [finsupp26, ← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, hφ, pow_mul]
/-- 将φ化为单项式 -/
theorem monomial2 {φ:MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ: ∀ v, φ (X v) = X (f v)^e v) (a:σ →₀ ℕ) (c:K):φ (monomial a c) = monomial (up f e a) c := by
  have h1:(monomial a c:MvPolynomial σ K) = c • monomial a 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, monomial6 hφ, smul_monomial, smul_eq_mul, mul_one]
/-- 改写得∃a∈Q.support,up f e a=b -/
theorem bMonomial {φ:MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ: ∀ v, φ (X v) = X (f v)^e v) {Q:MvPolynomial σ K} {b:τ →₀ ℕ} (hb:b ∈ (φ Q).support) :
    ∃ a ∈ Q.support, up f e a = b := by
  classical
  rw [Q.as_sum, map_sum] at hb
  obtain ⟨a, ha, hab⟩ := Finset.mem_biUnion.1 (support_sum hb)
  rw [monomial2 hφ] at hab
  exact ⟨a, ha, (Finset.mem_singleton.1 (support_monomial_subset hab)).symm⟩
/-- 逐项证使φ Q与R相等 -/
theorem supp3 {φ:MvPolynomial σ K →ₐ[K] MvPolynomial τ K}
    (hφ: ∀ v, φ (X v) = X (f v)^e v) {R:MvPolynomial τ K} (hR: ∀ b ∈ R.support, ∃ a, up f e a = b) :
    ∃ Q, φ Q = R ∧ ∀ a ∈ Q.support, up f e a ∈ R.support := by
  classical
  choose! g hg using hR
  refine ⟨∑ b ∈ R.support, monomial (g b) (R.coeff b), ?_, fun a ha => ?_⟩
  · rw [map_sum]
    conv_rhs => rw [R.as_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [monomial2 hφ, hg b hb]
  · obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.1 (support_sum ha)
    rw [Finset.mem_singleton.1 (support_monomial_subset hab), hg b hb]
    exact hb
end APF.PPM.WCP.FinsuppWt
end
end

/- P.M82031 -/
section
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.ChartPoly
/-- 用有限和定义val5 -/
def val5 (p:ℕ) {m:ℕ} (α:Fin m → ℕ):ℕ := ∑ j:Fin m, ((j:ℕ)+1)*p^((j:ℕ)+1)*α j
/-- 用有限和定义logLeRk3 -/
def logLeRk3 (p:ℕ) {m:ℕ} (α:Fin m → ℕ):ℕ := ∑ j:Fin m, p^((j:ℕ)+1)*α j
/-- 用实数嵌入定义mat3 -/
def mat3 (p m:ℕ) (T:ℝ):ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1/(T*p^m)))
/-- 用无穷和定义disjointUnionA -/
def disjointUnionA (p m:ℕ) (T:ℝ):ℝ≥0∞ := ∑' α:Fin m → ℕ, mat3 p m T^val5 p α
/-- 用积定义expLog2 -/
def expLog2 (m D i:ℕ) (T:ℝ):ℝ := m*Real.exp (-D/T)*(-T*Real.log (1-Real.exp (-i/T))+T/i)
/-- 要求辅助二元型中和的上界 -/
def ParTest (q m D i N:ℕ) (T:ℝ):Prop :=
  q*(D+i:ℝ)+q*expLog2 m D i T ≤ N+(q-2:ℝ)*(T*(harmonic m:ℝ)-2)
/-- 要求disjointUnionA非零且有限 -/
def DisjointHarmonic:Prop := ∀ (p m:ℕ) (T:ℝ), 2 ≤ p → 0 < T → disjointUnionA p m T ≠ 0 ∧ disjointUnionA p m T ≠ ⊤ ∧ ∃ μ:ℝ, 0 ≤ μ ∧
  p^m*(T*(harmonic m:ℝ)-2) ≤ μ ∧
  ∑' α:Fin m → ℕ, (logLeRk3 p α:ℝ≥0∞)*mat3 p m T^val5 p α = ENNReal.ofReal μ*disjointUnionA p m T
/-- 用积控制ℕ -/
def MatVal:Prop := ∀ (p m g:ℕ) (T:ℝ), 2 ≤ p → 0 < T → 1 ≤ m →
  ∑' α:Fin m → ℕ, (if g < logLeRk3 p α then mat3 p m T^val5 p α else 0) ≤ m*mat3 p m T^g*disjointUnionA p m T
/-- 用积控制无穷和 -/
def MatVal3:Prop := ∀ (p m D i:ℕ) (T:ℝ), 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i →
  ∑' x:ℕ × ℕ × (Fin m → ℕ),
      (if D*p^m+(x.1+1)*(i*p^m+x.2.1) < logLeRk3 p x.2.2 then mat3 p m T^val5 p x.2.2 else 0) ≤
    ENNReal.ofReal (p^m*expLog2 m D i T)*disjointUnionA p m T
/-- 取以N*p^m为界的指标 -/
abbrev PlaceCarrier (p m N:ℕ):Type :=
  {x:ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1+logLeRk3 p x.2.1+logLeRk3 p x.2.2 ≤ N*p^m}
/-- 取以(D+i)*p^m为界的指标 -/
abbrev SmH (p m D i:ℕ):Type := {x:ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1+logLeRk3 p x.2.1 < (D+i)*p^m}
/-- 限制和的指标范围 -/
abbrev ArCarrier (p m D i:ℕ):Type :=
  {x:(ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ) // D*p^m+(x.1.1+2)*(i*p^m+x.1.2) < logLeRk3 p x.2.1}
/-- 用无穷和控制积 -/
def MatVal2:Prop := ∀ (q p m D i N:ℕ) (T:ℝ), 2 ≤ q → 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i → ParTest q m D i N T →
  q*(∑' x:SmH p m D i, mat3 p m T^(val5 p x.1.2.1+val5 p x.1.2.2) +
      ∑' x:ArCarrier p m D i, mat3 p m T^(val5 p x.1.2.1+val5 p x.1.2.2)) <
    ∑' x:PlaceCarrier p m N, mat3 p m T^(val5 p x.1.2.1+val5 p x.1.2.2)
/-- 验证辅助二元型的ParTest -/
def Log15:Prop := ∀ h t:ℕ, 5 ≤ t →
  ParTest 3 (2^h) (4*t*(h+3)) t (8*t*(h+3)+17*t) (4*t/Real.log 2)
/-- 要求MatVal→MatVal3 -/
def ArCard2:Prop := MatVal → MatVal3
/-- 验证辅助二元型的MatVal2 -/
def ArCard:Prop := DisjointHarmonic → MatVal3 → MatVal2
end Arithmetic.ChartPoly
end
end

/- P.M74503 -/
section
open scoped ENNReal
namespace Arithmetic.ChartPoly
/-- 将无穷和化为n*a -/
private theorem sumEqMul14 (r:ℕ → Prop) [DecidablePred r] (n:ℕ)
    (a:ℝ≥0∞) (hr: ∀ c, r c ↔ c < n): ∑' c, (if r c then a else 0) = n*a := by
  simp only [hr]
  rw [tsum_eq_sum (s := Finset.range n) fun c hc => by simp_all,
    Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]
/-- 逐项证明sum521 -/
private theorem sum521 {γ:Type*} (r:γ → Prop) [DecidablePred r]
    (F:γ → ℝ≥0∞): ∑' x:{x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])
/-- 将积展开为无穷和 -/
private theorem sum802 {β γ:Type*} (f:β → ℝ≥0∞) (g:γ → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' differentiableOnE:β × γ, f differentiableOnE.1*g differentiableOnE.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← tsum_prod]
/-- 逐项，把无穷和化为积 -/
private theorem sum510 {ι β:Type*} (r:ι × β → Prop)
    [DecidablePred r] (w:β → ℝ≥0∞) :
    ∑' x:{x:ι × β × β // r (x.1, x.2.1)}, w x.1.2.1*w x.1.2.2 =
      (∑' z:ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [sum521 (fun x:ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1*w x.2.2,
    sum802,
    ← (Equiv.prodAssoc ι β β).symm.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [Equiv.prodAssoc_symm_apply]
  split_ifs <;> simp
/-- 逐项证交换两重求和次序 -/
private theorem sum500 {β:Type*} (u:β → ℕ) (w:β → ℝ≥0∞) (X:ℕ) :
    ∑' z:ℕ × β, (if z.1+u z.2 < X then w z.2 else 0) =
      ∑' a, ((X-u a:ℕ):ℝ≥0∞)*w a := by
  rw [tsum_prod', tsum_comm]
  exact tsum_congr fun a => sumEqMul14 _ (X-u a) (w a) fun c => by
    dsimp only; omega
/-- 逐项证交换两重求和次序 -/
private theorem sum472 {β:Type*} (u:β → ℕ) (w:β → ℝ≥0∞) (X:ℕ) :
    ∑' x:{x:ℕ × β × β // x.1+u x.2.1+u x.2.2 ≤ X}, w x.1.2.1*w x.1.2.2 =
      ∑' differentiableOnE:β × β, ((X+1-(u differentiableOnE.1+u differentiableOnE.2):ℕ):ℝ≥0∞)*(w differentiableOnE.1*w differentiableOnE.2) := by
  rw [sum521 (fun x:ℕ × β × β => x.1+u x.2.1+u x.2.2 ≤ X)
    fun x => w x.2.1*w x.2.2]
  rw [tsum_prod', tsum_comm]
  exact tsum_congr fun differentiableOnE =>
    sumEqMul14 _ (X+1-(u differentiableOnE.1+u differentiableOnE.2)) (w differentiableOnE.1*w differentiableOnE.2) fun c => by
      dsimp only; omega
/-- 逐项证交换两重求和次序 -/
private theorem sum791 {β:Type*} (u:β → ℕ) (w:β → ℝ≥0∞) (Y V:ℕ) :
    ∑' x:ℕ × ℕ × β, (if Y+(x.1+1)*(V+x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a-(Y+V):ℕ):ℝ≥0∞)*w a +
        ∑' z:(ℕ × ℕ) × β, (if Y+(z.1.1+2)*(V+z.1.2) < u z.2 then w z.2 else 0) := by
  rw [tsum_prod', tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  · rw [tsum_prod', tsum_comm]
    exact tsum_congr fun a =>
      sumEqMul14 _ (u a-(Y+V)) (w a) fun s => by dsimp only; omega
  · rw [tsum_prod', tsum_prod']
    refine tsum_congr fun e => ?_
    rw [tsum_prod']
/-- 由tsum_mul_left推得sumBd177 -/
private theorem sumBd177 {β:Type*} (u:β → ℕ) (w:β → ℝ≥0∞)
    (X Y V:ℕ) (hX:Y+V = X) (R:ℝ≥0∞)
    (valuationWithZero_4: ∑' x:ℕ × ℕ × β, (if Y+(x.1+1)*(V+x.2.1) < u x.2.2 then w x.2.2 else 0) ≤
      R * ∑' a, w a) :
    ∑' a, ((X-u a:ℕ):ℝ≥0∞)*w a + ∑' a, (u a:ℝ≥0∞)*w a +
        ∑' z:(ℕ × ℕ) × β, (if Y+(z.1.1+2)*(V+z.1.2) < u z.2 then w z.2 else 0) ≤
      (X+R) * ∑' a, w a := by
  subst hX
  have natural79: ∑' a, ((Y+V-u a:ℕ):ℝ≥0∞)*w a + ∑' a, (u a:ℝ≥0∞)*w a =
      ((Y+V:ℕ):ℝ≥0∞) * ∑' a, w a + ∑' a, ((u a-(Y+V):ℕ):ℝ≥0∞)*w a := by
    rw [← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add]
    refine tsum_congr fun a => ?_
    rw [← add_mul, ← add_mul]
    congr 1
    exact_mod_cast (show Y+V-u a+u a = Y+V+(u a-(Y+V)) by omega)
  rw [natural79, add_assoc, add_mul, ← sum791]
  gcongr
/-- 逐项比较两侧和式 -/
private theorem sumBd182 {β:Type*} (u:β → ℕ) (w:β → ℝ≥0∞) (M:ℕ) :
    ((M+1:ℕ):ℝ≥0∞)*((∑' a, w a) * ∑' a, w a) ≤
      ∑' differentiableOnE:β × β, ((M+1-(u differentiableOnE.1+u differentiableOnE.2):ℕ):ℝ≥0∞)*(w differentiableOnE.1*w differentiableOnE.2) +
        ((∑' a, (u a:ℝ≥0∞)*w a) * ∑' a, w a+(∑' a, w a) * ∑' a, (u a:ℝ≥0∞)*w a) := by
  rw [sum802 w w, sum802, sum802,
    ← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun differentiableOnE => ?_
  have hcountA:((M+1:ℕ):ℝ≥0∞) ≤
      ((M+1-(u differentiableOnE.1+u differentiableOnE.2):ℕ):ℝ≥0∞)+u differentiableOnE.1+u differentiableOnE.2 := by
    exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
  calc _ ≤ (((M+1-(u differentiableOnE.1+u differentiableOnE.2):ℕ):ℝ≥0∞)+u differentiableOnE.1+u differentiableOnE.2)*(w differentiableOnE.1*w differentiableOnE.2) := by
        gcongr
    _ = _ := by ring
/-- 线性组合得0≤expLog2 m D i T -/
private theorem valNonneg205 (m D i:ℕ) {T:ℝ} (hT:0 < T):0 ≤ expLog2 m D i T := by
  unfold expLog2
  have hexpAux:Real.exp (-(i:ℝ)/T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have diffExp:Real.log (1-Real.exp (-(i:ℝ)/T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i:ℝ)/T)])
  have hneg:0 ≤ -T*Real.log (1-Real.exp (-(i:ℝ)/T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) diffExp
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg hneg (by positivity))
/-- 用和控制积 -/
private theorem eNNRealBd45 {q p m D i N:ℕ} {T μ:ℝ} (hq:2 ≤ q) (hT:0 < T) (hμ0:0 ≤ μ)
    (hμ:(p:ℝ)^m*(T*(harmonic m:ℝ)-2) ≤ μ) (hAddLeFoldl:ParTest q m D i N T) :
    (q:ℝ≥0∞)*(((D+i)*p^m:ℕ)+ENNReal.ofReal ((p:ℝ)^m*expLog2 m D i T)) ≤
      ((N*p^m:ℕ):ℝ≥0∞)+((q-2:ℕ):ℝ≥0∞)*ENNReal.ofReal μ := by
  unfold ParTest at hAddLeFoldl
  have hpc := valNonneg205 m D i hT
  have hRealEqTrue:(q:ℝ)*((((D+i)*p^m:ℕ):ℝ)+(p:ℝ)^m*expLog2 m D i T) ≤
      ((N*p^m:ℕ):ℝ)+((q-2:ℕ):ℝ)*μ := by
    have hq2Aux:(2:ℝ) ≤ q := by exact_mod_cast hq
    have h1 := mul_le_mul_of_nonneg_right hAddLeFoldl (pow_nonneg (Nat.cast_nonneg p) m)
    have h2 := mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr hq2Aux)
    rw [Nat.cast_sub hq]
    push_cast
    linarith
  calc _ = ENNReal.ofReal
        ((q:ℝ)*((((D+i)*p^m:ℕ):ℝ)+(p:ℝ)^m*expLog2 m D i T)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg q),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((N*p^m:ℕ):ℝ)+((q-2:ℕ):ℝ)*μ) :=
        ENNReal.ofReal_le_ofReal hRealEqTrue
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
/-- 由单调性得q*(A*Z+B*Z)<U -/
private theorem addLtU {q M:ℕ} {A B K k X R U Z:ℝ≥0∞} (hq:2 ≤ q) (hZ0:Z ≠ 0)
    (hZtop:Z ≠ ⊤) (hk:k ≠ ⊤) (hK:K = k*Z) (hcondA:A+K+B ≤ (X+R)*Z)
    (hAddLeFoldl:q*(X+R) ≤ M+((q-2:ℕ):ℝ≥0∞)*k)
    (hU:((M+1:ℕ):ℝ≥0∞)*(Z*Z) ≤ U+(K*Z+Z*K)) :
    q*(A*Z+B*Z) < U := by
  have hSgBd:K*Z ≠ ⊤ := hK ▸ ENNReal.mul_ne_top (ENNReal.mul_ne_top hk hZtop) hZtop
  have hle:q*(A*Z+B*Z)+q*(K*Z) ≤
      (M:ℝ≥0∞)*(Z*Z)+((q-2:ℕ):ℝ≥0∞)*(K*Z) :=
    calc q*(A*Z+B*Z)+q*(K*Z) = q*((A+K+B)*Z) := by ring
      _ ≤ q*((X+R)*Z*Z) := by gcongr
      _ = (q*(X+R))*(Z*Z) := by ring
      _ ≤ ((M:ℝ≥0∞)+((q-2:ℕ):ℝ≥0∞)*k)*(Z*Z) := by gcongr
      _ = _ := by rw [hK]; ring
  have hAdd268:(q:ℝ≥0∞) = 2+((q-2:ℕ):ℝ≥0∞) := by
    exact_mod_cast (show q = 2+(q-2) by omega)
  have hAddEqBy_126:q*(A*Z+B*Z)+2*(K*Z) ≤ (M:ℝ≥0∞)*(Z*Z) := by
    refine (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (q-2)) hSgBd)).mp ?_
    calc _ = q*(A*Z+B*Z)+q*(K*Z) := by rw [hAdd268]; ring
      _ ≤ _ := hle
  have hMLeZ:(M:ℝ≥0∞)*(Z*Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hZtop hZtop)
  refine lt_of_add_lt_add_right (a := 2*(K*Z)) ?_
  calc _ ≤ (M:ℝ≥0∞)*(Z*Z) := hAddEqBy_126
    _ < (M:ℝ≥0∞)*(Z*Z)+Z*Z := ENNReal.lt_add_right hMLeZ (mul_ne_zero hZ0 hZ0)
    _ = ((M+1:ℕ):ℝ≥0∞)*(Z*Z) := by push_cast; ring
    _ ≤ _ := hU
    _ = _ := by ring
/-- 用sum510推出MatVal2 -/
theorem hZtopMat:ArCard := by
  intro spanUniv_33 valuationWithZero_4 q p m D i N T hq hp hT hm hi hAddLeFoldl
  obtain ⟨hZ0, hZtop, μ, hμ0, hμ, hK⟩ := spanUniv_33 p m T hp hT
  set w:(Fin m → ℕ) → ℝ≥0∞ := fun a => mat3 p m T^val5 p a
  have finrankLog_3: ∑' x:SmH p m D i, mat3 p m T^(val5 p x.1.2.1+val5 p x.1.2.2) =
      (∑' a, (((D+i)*p^m-logLeRk3 p a:ℕ):ℝ≥0∞)*w a)*disjointUnionA p m T := by
    simp only [pow_add]
    exact (sum510
      (fun z:ℕ × (Fin m → ℕ) => z.1+logLeRk3 p z.2 < (D+i)*p^m) w).trans
      (by rw [sum500]; rfl)
  have argument10: ∑' x:ArCarrier p m D i, mat3 p m T^(val5 p x.1.2.1+val5 p x.1.2.2) =
      (∑' z:(ℕ × ℕ) × (Fin m → ℕ), if D*p^m+(z.1.1+2)*(i*p^m+z.1.2) <
        logLeRk3 p z.2 then w z.2 else 0)*disjointUnionA p m T := by
    simp only [pow_add]
    exact sum510 (fun z:(ℕ × ℕ) × (Fin m → ℕ) =>
      D*p^m+(z.1.1+2)*(i*p^m+z.1.2) < logLeRk3 p z.2) w
  have hPlaceCarrier: ∑' x:PlaceCarrier p m N, mat3 p m T^(val5 p x.1.2.1+val5 p x.1.2.2) =
      ∑' differentiableOnE:(Fin m → ℕ) × (Fin m → ℕ),
        ((N*p^m+1-(logLeRk3 p differentiableOnE.1+logLeRk3 p differentiableOnE.2):ℕ):ℝ≥0∞)*(w differentiableOnE.1*w differentiableOnE.2) := by
    simp only [pow_add]
    exact sum472 (logLeRk3 p) w (N*p^m)
  rw [finrankLog_3, argument10]
  refine addLtU hq hZ0 hZtop ENNReal.ofReal_ne_top hK
    (sumBd177 (logLeRk3 p) w ((D+i)*p^m) (D*p^m) (i*p^m)
      (add_mul D i (p^m)).symm _ (valuationWithZero_4 p m D i T hp hT hm hi))
    (eNNRealBd45 hq hT hμ0 hμ hAddLeFoldl) ?_
  rw [hPlaceCarrier]
  exact sumBd182 (logLeRk3 p) w (N*p^m)
end Arithmetic.ChartPoly
end

/- P.M76242 -/
section
open scoped ENNReal
namespace Arithmetic.ChartPoly
/-- 用1/x控制指数 -/
private theorem expBd215 {x:ℝ} (hx:0 < x) :
    Real.exp (-x)*(1-Real.exp (-x))⁻¹ ≤ 1/x := by
  have hpos:0 < 1-Real.exp (-x) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx))
  have hle:(x+1)*Real.exp (-x) ≤ 1 := by
    calc (x+1)*Real.exp (-x) ≤ Real.exp x*Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← div_eq_mul_inv, div_le_div_iff₀ hpos hx]
  linarith
/-- 推出(1-Real.exp (-x))⁻¹≤1/x+1 -/
private theorem expLeAdd3 {x:ℝ} (hx:0 < x) :
    (1-Real.exp (-x))⁻¹ ≤ 1/x+1 := by
  have hpos:0 < 1-Real.exp (-x) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx))
  have h:(1-Real.exp (-x))⁻¹ = Real.exp (-x)*(1-Real.exp (-x))⁻¹+1 := by
    field_simp
    ring
  rw [h]
  exact add_le_add (expBd215 hx) le_rfl
/-- 环化简，把幂化为指数 -/
private theorem exp226 (t:ℝ) (n:ℕ) :
    Real.exp (-1/t)^n = Real.exp (-(n:ℝ)/t) := by
  rw [← Real.exp_nat_mul]; congr 1; ring
/-- 清分母时用指数控制和式 -/
private theorem matLeReal2 (p m D i a:ℕ) {T:ℝ} (hT:0 < T) (hp:0 < p) :
    ∑' s:ℕ, mat3 p m T^(D*p^m+(a+1)*(i*p^m+s)) ≤
      ENNReal.ofReal (Real.exp (-D/T) *
        (T*p^m*(Real.exp (-i/T)^(a+1)/(a+1))+Real.exp (-i/T)^(a+1))) := by
  set y := Real.exp (-1/(T*p^m)) with hy
  have hpmAux:(0:ℝ) < (p:ℝ)^m := pow_pos (Nat.cast_pos.2 hp) m
  have hPowEqMulPos_3:0 < T*(p:ℝ)^m := mul_pos hT hpmAux
  have hy0:0 ≤ y := (Real.exp_pos _).le
  have hy1:y^(a+1) < 1 := by
    rw [hy, exp226]
    exact Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by push_cast; linarith) hPowEqMulPos_3)
  have hsum := (hasSum_geometric_of_lt_one (pow_nonneg hy0 (a+1)) hy1).mul_left
    (y^(D*p^m+(a+1)*(i*p^m)))
  have htermA: ∀ s:ℕ, mat3 p m T^(D*p^m+(a+1)*(i*p^m+s)) =
      ENNReal.ofReal (y^(D*p^m+(a+1)*(i*p^m))*(y^(a+1))^s) := by
    intro s
    rw [show mat3 p m T = ENNReal.ofReal y from rfl, ← ENNReal.ofReal_pow hy0, ← pow_mul,
      ← pow_add]
    congr 2
    ring
  simp_rw [htermA]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun s => mul_nonneg (pow_nonneg hy0 _) (pow_nonneg (pow_nonneg hy0 _) s)) hsum.summable,
    hsum.tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  have hOneBd24:y^(D*p^m+(a+1)*(i*p^m)) =
      Real.exp (-D/T)*Real.exp (-i/T)^(a+1) := by
    rw [hy, exp226, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hinv:(1-y^(a+1))⁻¹ ≤ T*p^m/((a:ℝ)+1)+1 := by
    have hx:0 < ((a:ℝ)+1)/(T*p^m) := div_pos (by positivity) hPowEqMulPos_3
    have h := expLeAdd3 hx
    rw [one_div_div] at h
    rw [hy, exp226]
    convert h using 4
    push_cast
    ring
  calc y^(D*p^m+(a+1)*(i*p^m))*(1-y^(a+1))⁻¹
      ≤ y^(D*p^m+(a+1)*(i*p^m))*(T*p^m/((a:ℝ)+1)+1) :=
        mul_le_mul_of_nonneg_left hinv (pow_nonneg hy0 _)
    _ = _ := by rw [hOneBd24]; ring
/-- 用实数嵌入控制无穷和 -/
private theorem eNNRealBd35 (p m D i:ℕ) {T:ℝ} (hT:0 < T) (hp:1 ≤ p)
    (hi:1 ≤ i) :
    ∑' a:ℕ, ENNReal.ofReal (Real.exp (-D/T) *
        (T*p^m*(Real.exp (-i/T)^(a+1)/(a+1))+Real.exp (-i/T)^(a+1))) ≤
      ENNReal.ofReal
        (p^m*Real.exp (-D/T)*(-T*Real.log (1-Real.exp (-i/T))+T/i)) := by
  have hi':(0:ℝ) < i := Nat.cast_pos.2 hi
  have hgeom:Real.exp (-i/T)*(1-Real.exp (-i/T))⁻¹ ≤ T/i := by
    rw [neg_div]
    exact (expBd215 (div_pos hi' hT)).trans_eq (one_div_div _ _)
  set w := Real.exp (-i/T)
  set E := Real.exp (-D/T)
  have hE0:0 ≤ E := (Real.exp_pos _).le
  have hw0:0 ≤ w := (Real.exp_pos _).le
  have hw1:w < 1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_lt_zero.2 hi') hT)
  have hpmAux:(0:ℝ) ≤ (p:ℝ)^m := pow_nonneg (Nat.cast_nonneg p) m
  have habs: |w| < 1 := by rwa [abs_of_nonneg hw0]
  have hs := (((Real.hasSum_pow_div_log_of_abs_lt_one habs).mul_left (T*p^m)).add
    ((hasSum_geometric_of_lt_one hw0 hw1).mul_left w)).mul_left E
  have hs':HasSum (fun a:ℕ => E*(T*p^m*(w^(a+1)/(a+1))+w^(a+1)))
      (E*(T*p^m * -Real.log (1-w)+w*(1-w)⁻¹)) := by
    convert hs using 1
    funext a
    ring
  have houseNonneg: ∀ a:ℕ, 0 ≤ E*(T*p^m*(w^(a+1)/(a+1))+w^(a+1)) :=
    fun a => mul_nonneg hE0 (add_nonneg (mul_nonneg (mul_nonneg hT.le hpmAux)
      (div_nonneg (pow_nonneg hw0 _) (by positivity))) (pow_nonneg hw0 _))
  rw [← ENNReal.ofReal_tsum_of_nonneg houseNonneg hs'.summable, hs'.tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  have hle:T/i ≤ p^m*(T/i) :=
    le_mul_of_one_le_left (div_nonneg hT.le hi'.le) (one_le_pow₀ (by exact_mod_cast hp))
  calc E*(T*p^m * -Real.log (1-w)+w*(1-w)⁻¹)
      = E*(T*p^m * -Real.log (1-w))+E*(w*(1-w)⁻¹) := by ring
    _ ≤ E*(T*p^m * -Real.log (1-w))+E*(p^m*(T/i)) :=
        (add_le_add) le_rfl (mul_le_mul_of_nonneg_left (hgeom.trans hle) hE0)
    _ = _ := by ring
/-- 逐项比较验证MatVal3 -/
theorem tailReal:ArCard2 := by
  intro tail p m D i T hp hT hm hi
  have hp0:0 < p := by omega
  rw [tsum_prod']
  simp_rw [tsum_prod']
  have hLogNonneg_2:ENNReal.ofReal (p^m*expLog2 m D i T) = m*ENNReal.ofReal
      (p^m*Real.exp (-D/T)*(-T*Real.log (1-Real.exp (-i/T))+T/i)) := by
    rw [expLog2, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  calc _ ≤ ∑' a:ℕ, ∑' s:ℕ,
          (m:ℝ≥0∞)*mat3 p m T^(D*p^m+(a+1)*(i*p^m+s))*disjointUnionA p m T :=
        tsum_le_tsum fun a => tsum_le_tsum fun s => tail p m _ T hp hT hm
    _ = (m*disjointUnionA p m T) *
          ∑' a:ℕ, ∑' s:ℕ, mat3 p m T^(D*p^m+(a+1)*(i*p^m+s)) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext a
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext s
        ring
    _ ≤ (m*disjointUnionA p m T) * ∑' a:ℕ, ENNReal.ofReal (Real.exp (-D/T) *
          (T*p^m*(Real.exp (-i/T)^(a+1)/(a+1))+Real.exp (-i/T)^(a+1))) :=
        mul_le_mul' le_rfl
          (tsum_le_tsum fun a => matLeReal2 p m D i a hT hp0)
    _ ≤ (m*disjointUnionA p m T)*ENNReal.ofReal
          (p^m*Real.exp (-D/T)*(-T*Real.log (1-Real.exp (-i/T))+T/i)) :=
        mul_le_mul' le_rfl (eNNRealBd35 p m D i hT (by omega) hi)
    _ = _ := by rw [hLogNonneg_2]; ring
end Arithmetic.ChartPoly
end

/- P.M35664 -/
section
open Real
namespace Arithmetic.ChartPoly
/-- 用harmonic控制和 -/
theorem logLtHarmonic (h:ℕ):(h:ℝ)*log 2+1/2 < harmonic (2^h) := by
  have hγ := eulerMascheroniConstant_lt_eulerMascheroniSeq' (2^h)
  have hExpBd9 := one_half_lt_eulerMascheroniConstant
  simp only [eulerMascheroniSeq', pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq, false_and,
    ite_false] at hγ
  push_cast at hγ
  rw [log_pow] at hγ
  linarith
/-- 环化简，把积化为商 -/
theorem exp88 (h:ℕ):(2:ℝ)^h*exp (-((h:ℝ)+3)*log 2) = 1/8 := by
  have hpowA:(2:ℝ)^h = exp (h*log 2) := by rw [exp_nat_mul, exp_log two_pos]
  have hLog357:(3:ℝ)*log 2 = log 8 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num
  rw [hpowA, ← exp_add, show (h:ℝ)*log 2 + -((h:ℝ)+3)*log 2 = -(3*log 2) by ring,
    hLog357, exp_neg, exp_log (by norm_num)]
  norm_num
/-- 反证得exp (-log 2/4)≤0.8409 -/
theorem expBd118:exp (-log 2/4) ≤ 0.8409 := by
  have h4:exp (-log 2/4)^4 = 1/2 := by
    rw [← exp_nat_mul, show ((4:ℕ):ℝ)*(-log 2/4) = -log 2 by push_cast; ring, exp_neg,
      exp_log two_pos]
    norm_num
  by_contra! hlt
  have hExpEqGcongr:(0.8409:ℝ)^4 < exp (-log 2/4)^4 := by gcongr
  rw [h4] at hExpEqGcongr
  norm_num at hExpEqGcongr
/-- 用3*log 2-0.2143控制相反数 -/
theorem logBd72: -log (1-exp (-log 2/4)) ≤ 3*log 2-0.2143 := by
  have ha := expBd118
  have hu:(0.1591:ℝ) ≤ 1-exp (-log 2/4) := by linarith
  have hValEqZeroLtIff2:0 < 1-exp (-log 2/4) := by linarith
  have hinv:(8*(1-exp (-log 2/4)))⁻¹ ≤ (8*(0.1591:ℝ))⁻¹ := by gcongr
  have diffExp := log_le_sub_one_of_pos (inv_pos.mpr (by positivity :
    (0:ℝ) < 8*(1-exp (-log 2/4))))
  rw [log_inv, log_mul (by norm_num) hValEqZeroLtIff2.ne', show (8:ℝ) = 2^3 by norm_num,
    log_pow] at diffExp
  norm_num at hinv diffExp ⊢
  linarith
/-- 推出5/2*t+3/2*s+2≤2.32145*t*s -/
private theorem addLeMul32 (t s:ℝ) (ht:5 ≤ t) (hs:1.44269 ≤ s) :
    5/2*t+3/2*s+2 ≤ 2.32145*t*s := by
  nlinarith [mul_nonneg (sub_nonneg.2 hs) (by linarith:(0:ℝ) ≤ 2.32145*t-3/2)]
/-- 用exp88推出ParTest -/
theorem logLogPos4:Log15 := by
  intro h t ht
  have hl:0 < log 2 := log_pos one_lt_two
  have hHarmonic := log_two_lt_d9
  have ht0Aux:(5:ℝ) ≤ t := by exact_mod_cast ht
  have hRangeEqHarmonic := logLtHarmonic h
  have diffExp := logBd72
  set ℓ := log 2
  have hD: -((4*t*(h+3):ℕ):ℝ)/(4*t/ℓ) = -((h:ℝ)+3)*ℓ := by
    field_simp; push_cast; ring
  have hi: -((t:ℕ):ℝ)/(4*t/ℓ) = -ℓ/4 := by field_simp
  have hTi:4*(t:ℝ)/ℓ/t = 4/ℓ := by field_simp
  set s := ℓ⁻¹ with hs
  have hMulEqInvMulCancel:s*ℓ = 1 := inv_mul_cancel₀ hl.ne'
  have hs0:1.44269 ≤ s := by
    rw [hs, le_inv_comm₀ (by norm_num) hl]; norm_num at hHarmonic ⊢; linarith
  have hT:4*(t:ℝ)/ℓ = 4*t*s := by rw [hs]; ring
  have spanUniv_33:4*t*h+2*t*s ≤ 4*(t:ℝ)*s*(harmonic (2^h):ℝ) :=
    calc 4*t*h+2*t*s = 4*(t:ℝ)*s*(h*ℓ+1/2) := by
          linear_combination (-4*(t:ℝ)*h)*hMulEqInvMulCancel
      _ ≤ 4*(t:ℝ)*s*(harmonic (2^h):ℝ) :=
          mul_le_mul_of_nonneg_left hRangeEqHarmonic.le (by positivity)
  have valuationWithZero_4:4*(t:ℝ)*s*(-log (1-exp (-ℓ/4))) ≤ 12*t-0.8572*t*s :=
    calc 4*(t:ℝ)*s*(-log (1-exp (-ℓ/4))) ≤ 4*(t:ℝ)*s*(3*ℓ-0.2143) :=
          mul_le_mul_of_nonneg_left diffExp (by positivity)
      _ = 12*t-0.8572*t*s := by linear_combination (12*(t:ℝ))*hMulEqInvMulCancel
  unfold ParTest expLog2
  have h8Aux:((2:ℕ):ℝ)^h*exp (-((h:ℝ)+3)*ℓ) = 1/8 := by
    rw [Nat.cast_two]; exact exp88 h
  rw [hD, hi, hTi, hT, Nat.cast_pow, h8Aux, show 4/ℓ = 4*s by ring]
  push_cast
  linarith [addLeMul32 t s ht0Aux hs0]
end Arithmetic.ChartPoly
end

/- P.M60500 -/
section
open scoped ENNReal
namespace Arithmetic.ChartPoly
/-- 整数运算得mat3 p m T<1 -/
theorem matLtOne {p m:ℕ} {T:ℝ} (hp:2 ≤ p) (hT:0 < T):mat3 p m T < 1 := by
  have hp0:(0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 ?_)
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
/-- 用tsum_comm推出ℕ -/
theorem cons7 {n:ℕ} (F:(Fin (n+1) → ℕ) → ℝ≥0∞) :
    ∑' α, F α = ∑' β:Fin n → ℕ, ∑' a:ℕ, F (Fin.cons a β) := by
  rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, tsum_prod']
  exact tsum_comm
/-- 对n归纳，将ℕ展开为连乘 -/
theorem prodEqSum8 (n:ℕ) (f:Fin n → ℕ → ℝ≥0∞) :
    ∑' a:Fin n → ℕ, ∏ v, f v (a v) = ∏ v, ∑' k, f v k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cons7]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ih (fun j => f j.succ)]
/-- 用幂律，将幂展开为连乘 -/
theorem sumEqProd5 {n:ℕ} (y:ℝ≥0∞) (c:Fin n → ℕ) :
    ∑' β:Fin n → ℕ, y^(∑ j, c j*β j) = ∏ j, (1-y^c j)⁻¹ := by
  simp_rw [← Finset.prod_pow_eq_pow_sum, pow_mul]
  rw [prodEqSum8 n fun j k => (y^c j)^k]
  simp_rw [ENNReal.tsum_geometric]
end Arithmetic.ChartPoly
end

/- P.M90124 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
/-- 要求限制支撑项的权重上界 -/
def ExpCard {σ R:Type} [CommSemiring R] (w:σ → ℕ) (Q:MvPolynomial σ R) (y:ℕ):Prop :=
  ∀ a ∈ Q.support, weight w a ≤ y
/-- 要求限制支撑项的权重上界 -/
def CoeffSupp3 {σ φ K:Type} [Field K] (w:σ → ℕ) (u:φ → ℕ)
    (G:MvPolynomial φ (Polynomial (MvPolynomial σ K))) (y:ℕ):Prop :=
  ∀ β i, ∀ a ∈ ((G.coeff β).coeff i).support, weight w a+weight u β ≤ y
/-- 要求¬ AlgebraicIndependent L v -/
def InrInlCarrier (L A:Type) [Field L] [CommRing A] [Algebra L A] (t:ℕ):Prop :=
  ∀ v:Fin (t+1) → A, ¬ AlgebraicIndependent L v
/-- 验证导数理想的InrInlCarrier -/
def PolyMvP7:Prop :=
  ∀ (L σ:Type) [Field L] [Fintype σ], InrInlCarrier L (Polynomial (MvPolynomial σ L)) (Fintype.card σ+1)
/-- 要求存在V满足有界条件 -/
def FamIndep:Prop :=
  ∀ (K L A Y:Type) [Field K] [Infinite K] [Field L] [Algebra K L] [CommRing A] [Nontrivial A] [Algebra L A]
    [Algebra K A] [IsScalarTower K L A] [AddCommGroup Y] [Module K Y] (t:ℕ) (V:Submodule K A) (π:A →ₗ[K] Y),
    InrInlCarrier L A t → V.FG → Module.finrank K (V.map π) ≤ t →
    ∃ (V':Submodule K A) (s:ℕ), V' ≤ V ∧ Module.finrank K V' ≤ t ∧ V'.map π = V.map π ∧
      Submodule.span L (V:Set A)^(s+1) ≤
        Submodule.span L (V':Set A)*Submodule.span L (V:Set A)^s ⊔ ⨆ j ≤ s, Submodule.span L (V:Set A)^j
/-- 要求限制支撑项的权重上界 -/
def SuppWtH {φ B:Type} [CommRing B] (u a:φ → ℕ) (g:ℕ) (G:φ → MvPolynomial φ B):Prop :=
  0 < g ∧ ∀ v, a v*u v = g ∧ ∀ β ∈ (G v-X v^a v).support, weight u β < g
/-- 要求MvPSupp要求存在见证 -/
def MvPSupp:Prop :=
  ∀ (φ B:Type) [Fintype φ] [CommRing B] (u a:φ → ℕ) (g:ℕ) (G:φ → MvPolynomial φ B), SuppWtH u a g G →
    ∀ F:MvPolynomial φ B, ∃! R:MvPolynomial φ B,
      (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F-R ∈ Ideal.span (Set.range G)
/-- 要求存在R满足各项条件 -/
def MvPPoly4:Prop :=
  ∀ (σ φ K:Type) [Fintype φ] [Field K] (w:σ → ℕ) (u a:φ → ℕ) (g y:ℕ)
    (G:φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))) (F:MvPolynomial φ (Polynomial (MvPolynomial σ K))),
    SuppWtH u a g G → (∀ v, CoeffSupp3 w u (G v) g) → CoeffSupp3 w u F y →
    ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F-R ∈ Ideal.span (Set.range G) ∧ CoeffSupp3 w u R y
/-- 要求RenamingIm含base及lead -/
structure RenamingIm {σ φ K:Type} [Field K] (w:σ → ℕ) (f:φ ↪ σ)
    (τ:MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)):Prop where
  base: ∀ v ∉ Set.range f, τ (X v) = C (X v)
  lead: ∀ v, ∀ β ∈ (τ (X (f v))-X v).support, weight (w ∘ f) β < w (f v)
  total: ∀ Q y, ExpCard w Q y → ∀ β, ∀ a ∈ ((τ Q).coeff β).support, weight w a+weight (w ∘ f) β ≤ y
/-- 用积定义mvPPoly4 -/
def mvPPoly4 {σ φ K:Type} [Field K] (τ:MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (Q:MvPolynomial σ K):MvPolynomial φ (Polynomial (MvPolynomial σ K)) :=
  C Polynomial.X*MvPolynomial.map Polynomial.C (τ Q)
/-- 要求MvPShift含平移及fg -/
structure MvPShift {σ φ K:Type} [Field K] (w:σ → ℕ) (f:φ ↪ σ)
    (τ:MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U:Submodule K (MvPolynomial σ K))
    (a:φ → ℕ) (γ g:ℕ):Prop where
  shift:RenamingIm w f τ
  fg:U.FG
  addSubgroupMvPolynomial: ∀ Q ∈ U, ExpCard w Q γ
  lt:γ < g
  box: ∀ v, a v*w (f v) = g
  relBd6: ∃ R ∈ Ideal.span (U:Set (MvPolynomial σ K)), R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ
/-- 要求存在f₀满足各项条件 -/
def InfMvP7:Prop :=
  ∀ (σ φ K:Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w:σ → ℕ) (f:φ ↪ σ)
    (τ:MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U:Submodule K (MvPolynomial σ K))
    (a:φ → ℕ) (γ g:ℕ), MvPShift w f τ U a γ g →
    ∃ f₀ ∈ U, ∃ (h:φ → MvPolynomial σ K) (M:Polynomial (MvPolynomial σ K)),
      (∀ v, h v ∈ U) ∧ M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      C M ∈ Ideal.span (insert (mvPPoly4 τ f₀) (Set.range fun v => X v^a v+mvPPoly4 τ (h v)))
/-- 要求存在R满足有界条件 -/
def InfMvP2:Prop :=
  ∀ (σ φ K:Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w:σ → ℕ) (f:φ ↪ σ)
    (τ:MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U:Submodule K (MvPolynomial σ K))
    (a:φ → ℕ) (γ g δ:ℕ) (J:Ideal (MvPolynomial σ K)), MvPShift w f τ U a γ g → δ < g →
    (∀ Q ∈ U, ∀ β, weight (w ∘ f) β ≤ δ → (τ Q).coeff β ∈ J) →
    ∃ R, R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ ∧ R ∈ J^{β:φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard ∧
      ExpCard w R (γ * ∏ v, a v)
/-- 要求存在g满足有界条件 -/
def NumRk:Prop :=
  ∀ (σ K:Type) [Fintype σ] [Field K] [Infinite K] (J:Ideal (MvPolynomial σ K)),
    ∃ (g:Fin (Fintype.card σ+1) → MvPolynomial σ K) (s:ℕ), (∀ i, g i ∈ J) ∧
      ∀ j, J^(s+j) ≤ Ideal.span (Set.range g)^j
/-- 要求存在G满足各项条件 -/
def PrIsCl6:Prop :=
  ∀ (p:ℕ) [Fact p.Prime] (σ K:Type) [Fintype σ] [Field K] [IsAlgClosed K] [CharP K p] (w:σ → ℕ) (S:Set σ)
    (J:Ideal (MvPolynomial σ K)) (R:MvPolynomial σ K) (ρ c:ℕ), 0 < ρ → R ≠ 0 → R ∈ supported K S →
    R ∈ J^ρ → ExpCard w R (c*ρ) →
    ∃ G, G ≠ 0 ∧ G ∈ supported K S ∧ G ∈ J ∧ ExpCard w G ((Fintype.card σ+2)*c)
/-- 要求F∈supported K S -/
def MvPSupported:Prop :=
  ∀ (σ K:Type) [Field K] (S:Set σ) (F R:MvPolynomial σ K), R ≠ 0 → R ∈ supported K S → F ∣ R → F ∈ supported K S
/-- 要求存在H满足各项条件 -/
def MvPIrr:Prop :=
  ∀ (σ K:Type) [Fintype σ] [Field K] (S:Set σ) (y:σ) (F G:MvPolynomial σ K), Irreducible F →
    F ∈ supported K S → G ∈ supported K S → ¬ F ∣ G →
    ∃ H ∈ Ideal.span {F, G}, H ≠ 0 ∧ H ∈ supported K (S \ {y})
/-- 要求PolyMvP7→FamIndep→InfMvP7 -/
def Ar50:Prop := PolyMvP7 → FamIndep → InfMvP7
/-- 验证导数理想的InfMvP2 -/
def Ar25:Prop := MvPSupp → MvPPoly4 → MvPSupported → InfMvP7 → InfMvP2
/-- 要求PolyMvP7→FamIndep→NumRk -/
def DepLiouville:Prop := PolyMvP7 → FamIndep → NumRk
/-- 要求NumRk→PrIsCl6 -/
def Ar63:Prop := NumRk → PrIsCl6
end Arithmetic.WittVan
end
end

/- P.M78287 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
section Box
variable {φ B:Type} [Fintype φ] [CommRing B] (a:φ → ℕ)
/-- 把函数写成有限支撑形式 -/
private def finsuppFin13 (i:(v:φ) → Fin (a v)):φ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (i v:ℕ)
/-- 化简得finsuppFin13 a i v=i v -/
private lemma arEq17 (i:(v:φ) → Fin (a v)) (v:φ):finsuppFin13 a i v = i v := by
  simp [finsuppFin13]
/-- 逐点证finsuppFin13为单射 -/
private lemma inj144:Function.Injective (finsuppFin13 a) := fun i j h =>
  funext fun v => Fin.ext <| by rw [← arEq17 a i v, ← arEq17 a j v, h]
/-- 把和式化为c j -/
private lemma monomial42 [DecidableEq φ] (c:((v:φ) → Fin (a v)) → B) (j:(v:φ) → Fin (a v)) :
    (∑ i, monomial (finsuppFin13 a i) (c i)).coeff (finsuppFin13 a j) = c j := by
  rw [coeff_sum]
  simp only [coeff_monomial, (inj144 a).eq_iff]
  simp
/-- 反证证系数为零 -/
private lemma monomialEqZero3 [DecidableEq φ] (c:((v:φ) → Fin (a v)) → B) {m:φ →₀ ℕ}
    (hm: ¬ ∀ v, m v < a v):(∑ i, monomial (finsuppFin13 a i) (c i)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd (fun v => by rw [arEq17]; exact (i v).isLt) hm
/-- 用外延性，将系数和化为R -/
private lemma monomialEqR [DecidableEq φ] {R:MvPolynomial φ B} (hR: ∀ β ∈ R.support, ∀ v, β v < a v) :
    ∑ i, monomial (finsuppFin13 a i) (R.coeff (finsuppFin13 a i)) = R := by
  ext m
  by_cases hm: ∀ v, m v < a v
  · have:m = finsuppFin13 a fun v => ⟨m v, hm v⟩ := by ext v; rw [arEq17]
    rw [this, monomial42]
  · rw [monomialEqZero3 a _ hm]
    exact (MvPolynomial.notMem_support_iff.mp fun h => hm (hR m h)).symm
variable (G:φ → MvPolynomial φ B)
/-- 要求MvPSupp4要求存在见证 -/
private def MvPSupp4:Prop :=
  ∀ F:MvPolynomial φ B, ∃! R:MvPolynomial φ B,
    (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F-R ∈ Ideal.span (Set.range G)
/-- 由sum_congr推得linEqIdeal -/
private lemma linEqIdeal [DecidableEq φ] (c:((v:φ) → Fin (a v)) → B) :
    Fintype.linearCombination B
        (fun i => Ideal.Quotient.mk (Ideal.span (Set.range G)) (monomial (finsuppFin13 a i) (1:B))) c =
      Ideal.Quotient.mk _ (∑ i, monomial (finsuppFin13 a i) (c i)) := by
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Ideal.Quotient.mk (Ideal.span (Set.range G)) (c i • monomial (finsuppFin13 a i) (1:B)) = _
  rw [← map_smul, smul_eq_mul, mul_one]
/-- 由双射构造线性同构 -/
private def mvPIdeal3 [DecidableEq φ] (hG:MvPSupp4 a G) :
    (((v:φ) → Fin (a v)) → B) ≃ₗ[B] MvPolynomial φ B ⧸ Ideal.span (Set.range G) :=
  LinearEquiv.ofBijective
    (Fintype.linearCombination B fun i => Ideal.Quotient.mk _ (monomial (finsuppFin13 a i) (1:B))) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc => ?_, fun y => ?_⟩
    · rw [linEqIdeal, Ideal.Quotient.eq_zero_iff_mem] at hc
      have prodMulDistribHprod: ∀ β ∈ (∑ i, monomial (finsuppFin13 a i) (c i)).support, ∀ v, β v < a v := fun β hβ => by
        by_contra h
        exact (MvPolynomial.mem_support_iff.mp hβ) (monomialEqZero3 a c h)
      have hP: ∑ i, monomial (finsuppFin13 a i) (c i) = 0 :=
        (hG _).unique ⟨prodMulDistribHprod, by rw [sub_self]; exact zero_mem _⟩ ⟨fun β hβ => by simp at hβ, by rwa [sub_zero]⟩
      funext i
      rw [← monomial42 a c i, hP, Pi.zero_apply]
      rfl
    · obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨R, ⟨hR, hSubMemIdeal⟩, -⟩ := hG F
      exact ⟨fun i => R.coeff (finsuppFin13 a i), by
        rw [linEqIdeal, monomialEqR a hR]; exact (Ideal.Quotient.eq.mpr hSubMemIdeal).symm⟩
/-- 把mvPIdeal3化为和式 -/
private lemma ideal38 [DecidableEq φ] (hG:MvPSupp4 a G) (c:((v:φ) → Fin (a v)) → B) :
    mvPIdeal3 a G hG c = Ideal.Quotient.mk _ (∑ i, monomial (finsuppFin13 a i) (c i)) :=
  linEqIdeal a G c
/-- 通过ofEquivFun构造basisMvP -/
private def basisMvP [DecidableEq φ] (hG:MvPSupp4 a G) :
    Module.Basis ((v:φ) → Fin (a v)) B (MvPolynomial φ B ⧸ Ideal.span (Set.range G)) :=
  Module.Basis.ofEquivFun (mvPIdeal3 a G hG).symm
/-- 由同余性求basisMvP的值 -/
private lemma ideal56 [DecidableEq φ] (hG:MvPSupp4 a G) (i:(v:φ) → Fin (a v)) :
    basisMvP a G hG i = Ideal.Quotient.mk _ (monomial (finsuppFin13 a i) (1:B)) := by
  simp only [basisMvP, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  rw [ideal38]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]) (by simp), Pi.single_eq_same]
/-- 把坐标化为系数 -/
private lemma reprEqCoeff [DecidableEq φ] (hG:MvPSupp4 a G) {F R:MvPolynomial φ B}
    (hR: ∀ β ∈ R.support, ∀ v, β v < a v) (hSubMemIdeal:F-R ∈ Ideal.span (Set.range G)) (i:(v:φ) → Fin (a v)) :
    (basisMvP a G hG).repr (Ideal.Quotient.mk (Ideal.span (Set.range G)) F) i = R.coeff (finsuppFin13 a i) := by
  have:Ideal.Quotient.mk (Ideal.span (Set.range G)) F =
      mvPIdeal3 a G hG (fun i:(v:φ) → Fin (a v) => R.coeff (finsuppFin13 a i)) := by
    rw [ideal38, monomialEqR a hR]
    exact Ideal.Quotient.eq.mpr hSubMemIdeal
  rw [basisMvP, Module.Basis.ofEquivFun_repr_apply, this, LinearEquiv.symm_apply_apply]
end Box
section Weight
variable {σ K:Type} [Field K] (w:σ → ℕ)
/-- 要求限制支撑项的权重上界 -/
private def CoeffSupp4 (c y:ℕ) (P:Polynomial (MvPolynomial σ K)):Prop :=
  ∀ i, ∀ m ∈ (P.coeff i).support, weight w m+c ≤ y
/-- 化简验证CoeffSupp4 -/
private lemma CoeffSupp4.aevalIff (c y:ℕ):CoeffSupp4 w c y (0:Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  simp at hm
/-- 分类验证CoeffSupp4 -/
private lemma CoeffSupp4.ackMem:CoeffSupp4 w 0 0 (1:Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  rw [Polynomial.coeff_one] at hm
  split_ifs at hm <;> simp_all
variable {w}
/-- 改写得CoeffSupp4 w c y (P+Q) -/
private lemma CoeffSupp4.add {c y:ℕ} {P Q:Polynomial (MvPolynomial σ K)} (hP:CoeffSupp4 w c y P)
    (hQ:CoeffSupp4 w c y Q):CoeffSupp4 w c y (P+Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_add] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  exacts [hP i m h, hQ i m h]
/-- 整数运算传递CoeffSupp4条件 -/
private lemma CoeffSupp4.mul {c₁ c₂ y₁ y₂:ℕ} {P Q:Polynomial (MvPolynomial σ K)}
    (hP:CoeffSupp4 w c₁ y₁ P) (hQ:CoeffSupp4 w c₂ y₂ Q):CoeffSupp4 w (c₁+c₂) (y₁+y₂) (P*Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  have h₁ := hP x.1 m₁ hm₁
  have h₂ := hQ x.2 m₂ hm₂
  rw [map_add]
  omega
/-- 改写得CoeffSupp4 w c y (s•P) -/
private lemma CoeffSupp4.suppCoeffE3 {c y:ℕ} {P:Polynomial (MvPolynomial σ K)} (s:ℤˣ)
    (hP:CoeffSupp4 w c y P):CoeffSupp4 w c y (s • P) := by
  intro i m hm
  rw [Units.smul_def, AddMonoidAlgebra.coeff_smul_apply] at hm
  exact hP i m (MvPolynomial.support_smul hm)
/-- 对s归纳证求和保持CoeffSupp4 -/
private lemma CoeffSupp4.mprA {ι:Type} (s:Finset ι) {c y:ℕ} {P:ι → Polynomial (MvPolynomial σ K)}
    (h: ∀ j ∈ s, CoeffSupp4 w c y (P j)):CoeffSupp4 w c y (∑ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact CoeffSupp4.aevalIff w c y
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
/-- 对s归纳证求和保持CoeffSupp4 -/
private lemma CoeffSupp4.inlMemInr {ι:Type} (s:Finset ι) {c y:ι → ℕ} {P:ι → Polynomial (MvPolynomial σ K)}
    (h: ∀ j ∈ s, CoeffSupp4 w (c j) (y j) (P j)) :
    CoeffSupp4 w (∑ j ∈ s, c j) (∑ j ∈ s, y j) (∏ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffSupp4.ackMem w
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
end Weight
section Shift
variable {σ φ K:Type} [Field K]
/-- 把系数化为积 -/
private lemma coeffEqPoly4 (τ:MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (Q:MvPolynomial σ K)
    (β:φ →₀ ℕ):(mvPPoly4 τ Q).coeff β = Polynomial.C ((τ Q).coeff β)*Polynomial.X := by
  rw [mvPPoly4, coeff_C_mul, coeff_map, mul_comm]
/-- 推出m∈((τ Q).coeff β).support -/
private lemma mCoeff {τ:MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)}
    {Q:MvPolynomial σ K} {β:φ →₀ ℕ} {i:ℕ} {m:σ →₀ ℕ}
    (hm:m ∈ (((mvPPoly4 τ Q).coeff β).coeff i).support):m ∈ ((τ Q).coeff β).support := by
  rw [coeffEqPoly4, Polynomial.coeff_C_mul_X] at hm
  split_ifs at hm
  · exact hm
  · simp at hm
/-- 化简得y∈I -/
private lemma diff_mem {A : Type*} [CommRing A] (I : Ideal A) {x y : A}
    (hx : x ∈ I) (hxy : x-y ∈ I) : y ∈ I := by
  simpa only [sub_sub_cancel] using I.sub_mem hx hxy
end Shift
set_option maxHeartbeats 900000 in
/-- 用hNeA推出InfMvP2 -/
theorem mvPPoly6:Ar25 := by
  intro hU hW hD hM σ φ K _ _ _ _ w f τ U a γ g δ J hF hδ hJA
  classical
  obtain ⟨f₀, hf₀, h, M, hh, hlc, hLeadingCoeffEqBy, hIdeal11⟩ := hM σ φ K w f τ U a γ g hF
  let G:φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)) := fun v => X v^a v+mvPPoly4 τ (h v)
  have hwt: ∀ Q ∈ U, ∀ β i, ∀ m ∈ (((mvPPoly4 τ Q).coeff β).coeff i).support,
      weight w m+weight (w ∘ f) β ≤ γ :=
    fun Q hQ β i m hm => hF.shift.total Q γ (hF.addSubgroupMvPolynomial Q hQ) β m (mCoeff hm)
  have hEval6:SuppWtH (w ∘ f) a g G := by
    refine ⟨(Nat.zero_le γ).trans_lt hF.lt, fun v => ⟨hF.box v, fun β hβ => ?_⟩⟩
    have hNeA:(mvPPoly4 τ (h v)).coeff β ≠ 0 := by
      simpa only [G, add_sub_cancel_left, MvPolynomial.mem_support_iff] using hβ
    obtain ⟨i, hi⟩: ∃ i, ((mvPPoly4 τ (h v)).coeff β).coeff i ≠ 0 := by
      by_contra hc
      exact hNeA (AddMonoidAlgebra.ext (DFunLike.ext _ _ fun n => by rw [not_exists_not.mp hc n, Polynomial.coeff_zero]))
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hi
    have := hwt _ (hh v) β i m (MvPolynomial.mem_support_iff.mpr hm)
    exact (le_add_self.trans this).trans_lt hF.lt
  have sm679: ∀ v, CoeffSupp3 w (w ∘ f) (G v) g := by
    intro v β i m hm
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hX | hX
    · rw [coeff_X_pow] at hX
      split_ifs at hX with hβ
      · subst hβ
        rw [Polynomial.coeff_one] at hX
        split_ifs at hX
        · rw [MvPolynomial.support_one, Finset.mem_singleton] at hX
          rw [hX, map_zero, zero_add, weight_single, smul_eq_mul, Function.comp_apply, hF.box v]
        · simp at hX
      · simp at hX
    · exact (hwt _ (hh v) β i m hX).trans hF.lt.le
  have hG:MvPSupp4 a G := hU φ _ (w ∘ f) a g G hEval6
  let g₀ := mvPPoly4 τ f₀
  have hContE: ∀ i:(v:φ) → Fin (a v), CoeffSupp3 w (w ∘ f) (g₀*monomial (finsuppFin13 a i) 1)
      (γ+weight (w ∘ f) (finsuppFin13 a i)) := by
    intro i β j m hm
    rw [coeff_mul_monomial'] at hm
    split_ifs at hm with hle
    · rw [mul_one] at hm
      have h₁ := hwt f₀ hf₀ _ j m hm
      have h₂:weight (w ∘ f) β = weight (w ∘ f) (β-finsuppFin13 a i)+weight (w ∘ f) (finsuppFin13 a i) := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      omega
    · simp at hm
  choose R wt9 hNsmulMem hIsGtOne using fun i:(v:φ) → Fin (a v) =>
    hW σ φ K w (w ∘ f) a g _ G (g₀*monomial (finsuppFin13 a i) 1) hEval6 sm679 (hContE i)
  let N := Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) g₀)
  have hentry: ∀ i' i, Algebra.leftMulMatrix (basisMvP a G hG) (Ideal.Quotient.mk _ g₀) i' i =
      (R i).coeff (finsuppFin13 a i') := by
    intro i' i
    rw [Algebra.leftMulMatrix_eq_repr_mul, ideal56, ← map_mul, reprEqCoeff a G hG (wt9 i) (hNsmulMem i)]
  have hdetAux:N = ∑ π:Equiv.Perm ((v:φ) → Fin (a v)),
      Equiv.Perm.sign π • ∏ i, (R i).coeff (finsuppFin13 a (π i)) := by
    simp only [N, Algebra.norm_eq_matrix_det (basisMvP a G hG), Matrix.det_apply, hentry]
  obtain ⟨q, z, hz, hValueNonneg_31⟩ := Ideal.mem_span_insert.mp hIdeal11
  have hpowA:M^Fintype.card ((v:φ) → Fin (a v)) =
      Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) q)*N := by
    rw [← Algebra.norm_algebraMap_of_basis (basisMvP a G hG), ← map_mul]
    congr 1
    change Ideal.Quotient.mk (Ideal.span (Set.range G)) (C M) = _
    have hz' : Ideal.Quotient.mk (Ideal.span (Set.range G)) z = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hz
    rw [hValueNonneg_31, map_add, map_mul, hz', add_zero]
  have hLeadingCoeffCard:M.leadingCoeff^Fintype.card ((v:φ) → Fin (a v)) =
      (Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) q)).leadingCoeff *
        N.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_pow, hpowA, Polynomial.leadingCoeff_mul]
  have hNeA:M.leadingCoeff^Fintype.card ((v:φ) → Fin (a v)) ≠ 0 := pow_ne_zero _ hlc
  have hR0Aux:N.leadingCoeff ≠ 0 := fun h0 => hNeA (by rw [hLeadingCoeffCard, h0, mul_zero])
  have hRS:N.leadingCoeff ∈ supported K (Set.range f)ᶜ :=
    hD σ K _ _ _ hNeA (Subalgebra.pow_mem _ hLeadingCoeffEqBy _) (Dvd.intro_left _ hLeadingCoeffCard.symm)
  let J':Ideal (Polynomial (MvPolynomial σ K)) := J.map Polynomial.C
  let I:Ideal (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    { carrier := {F | ∀ β, weight (w ∘ f) β ≤ δ → F.coeff β ∈ J'}, add_mem' := fun hF hG β hβ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact J'.add_mem (hF β hβ) (hG β hβ)
      zero_mem' := fun β _ => by simp
      smul_mem' := fun c F hF β hβ => by
        rw [smul_eq_mul, coeff_mul]
        refine J'.sum_mem fun x hx => J'.mul_mem_left _ (hF _ ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        calc weight (w ∘ f) x.2 ≤ weight (w ∘ f) x.1+weight (w ∘ f) x.2 := Nat.le_add_left _ _
          _ = weight (w ∘ f) β := by rw [← map_add, hx]
          _ ≤ δ := hβ }
  have hWeight_2: ∀ Q ∈ U, mvPPoly4 τ Q ∈ I := fun Q hQ β hβ => by
    rw [coeffEqPoly4]
    exact J'.mul_mem_right _ (Ideal.mem_map_of_mem _ (hJA Q hQ β hβ))
  have hIMem: ∀ v, G v ∈ I := fun v β hβ => by
    have hNeA:Finsupp.single v (a v) ≠ β := by
      rintro rfl
      rw [weight_single, smul_eq_mul, Function.comp_apply, hF.box v] at hβ
      omega
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow]
    simp only [hNeA, ite_false, zero_add]
    exact hWeight_2 _ (hh v) β hβ
  have hspanA:Ideal.span (Set.range G) ≤ I := Ideal.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact hIMem v)
  have hlowAux: ∀ i' i, weight (w ∘ f) (finsuppFin13 a i') ≤ δ → (R i).coeff (finsuppFin13 a i') ∈ J' := by
    intro i' i hi'
    have h₁:g₀*monomial (finsuppFin13 a i) 1 ∈ I := I.mul_mem_right _ (hWeight_2 f₀ hf₀)
    have h₂ : R i ∈ I := diff_mem (A := MvPolynomial φ (Polynomial (MvPolynomial σ K))) I
      (x := g₀*monomial (finsuppFin13 a i) 1) (y := R i) h₁ (hspanA (hNsmulMem i))
    exact h₂ _ hi'
  let L := Finset.univ.filter fun i:(v:φ) → Fin (a v) => weight (w ∘ f) (finsuppFin13 a i) ≤ δ
  have hNLeJ:N ∈ J'^L.card := by
    rw [hdetAux]
    refine Ideal.sum_mem _ fun π _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i => weight (w ∘ f) (finsuppFin13 a (π i)) ≤ δ]
    refine Ideal.mul_mem_right _ _ ?_
    have hc:(Finset.univ.filter fun i => weight (w ∘ f) (finsuppFin13 a (π i)) ≤ δ).card = L.card :=
      Finset.card_bij (fun i _ => π i) (by simp [L]) (fun _ _ _ _ h => π.injective h)
        (fun j hj => ⟨π.symm j, by simpa [L] using hj, by simp⟩)
    have hprod := Ideal.prod_mem_prod
      (s := Finset.univ.filter fun i => weight (w ∘ f) (finsuppFin13 a (π i)) ≤ δ)
      (I := fun _ => J') (x := fun i => (R i).coeff (finsuppFin13 a (π i)))
      (fun i hi => hlowAux _ _ (Finset.mem_filter.mp hi).2)
    simpa only [Finset.prod_const, hc] using hprod
  have hIdealEqSMon:N.leadingCoeff ∈ J^L.card := by
    have:N ∈ (J^L.card).map Polynomial.C := by rw [Ideal.map_pow]; exact hNLeJ
    exact Ideal.mem_map_C_iff.mp this _
  have hρ:{β:φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard = L.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (inj144 a)]
    congr 1
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, L]
    constructor
    · intro hβ
      have hlt: ∀ v, β v < a v := fun v => by
        have h₁:β v*w (f v) ≤ weight (w ∘ f) β := by
          have := Finset.single_le_sum (f := fun v => β v • (w ∘ f) v) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ v)
          simpa [weight_eq_sum] using this
        have h₂ := hF.box v
        by_contra hc
        have := Nat.mul_le_mul_right (w (f v)) (not_lt.mp hc)
        linarith
      refine ⟨fun v => ⟨β v, hlt v⟩, ?_, ?_⟩
      · have:(finsuppFin13 a fun v => ⟨β v, hlt v⟩) = β := by ext v; rw [arEq17]
        rwa [this]
      · ext v; rw [arEq17]
    · rintro ⟨i, hi, rfl⟩
      exact hi
  have cplx7:CoeffSupp4 w (∑ i, weight (w ∘ f) (finsuppFin13 a i))
      (Fintype.card ((v:φ) → Fin (a v))*γ + ∑ i, weight (w ∘ f) (finsuppFin13 a i)) N := by
    rw [hdetAux]
    refine CoeffSupp4.mprA _ fun π _ => CoeffSupp4.suppCoeffE3 _ ?_
    have := CoeffSupp4.inlMemInr Finset.univ (c := fun i => weight (w ∘ f) (finsuppFin13 a (π i)))
      (y := fun i => γ+weight (w ∘ f) (finsuppFin13 a i)) fun i _ => fun j m hm => hIsGtOne i _ j m hm
    rwa [Equiv.sum_comp π (fun i => weight (w ∘ f) (finsuppFin13 a i)), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at this
  have hcard:Fintype.card ((v:φ) → Fin (a v)) = ∏ v, a v := by simp [Fintype.card_pi]
  refine ⟨N.leadingCoeff, hR0Aux, hRS, by rw [hρ]; exact hIdealEqSMon, fun m hm => ?_⟩
  have := Nat.le_of_add_le_add_right (cplx7 N.natDegree m hm)
  rwa [hcard, mul_comm] at this
end Arithmetic.WittVan
end
end

/- P.M39999 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
/-- 选取r使r≠0 -/
private theorem rNeRename {ι K:Type} [Field K] (y:ι) (F G:MvPolynomial ι K)
    (hF:Irreducible F) (hFG: ¬ F ∣ G) :
    ∃ r:MvPolynomial {v // v ≠ y} K, r ≠ 0 ∧ rename Subtype.val r ∈ Ideal.span {F, G} := by
  classical
  set I:Ideal (MvPolynomial ι K) := Ideal.span {F}
  have:I.IsPrime := (Ideal.span_singleton_prime hF.ne_zero).2 hF.prime
  set ρ:MvPolynomial {v // v ≠ y} K →+* MvPolynomial ι K := (rename Subtype.val).toRingHom
  set f:MvPolynomial {v // v ≠ y} K →+* MvPolynomial ι K ⧸ I := (Ideal.Quotient.mk I).comp ρ
  let:Algebra (MvPolynomial {v // v ≠ y} K) (MvPolynomial ι K ⧸ I) := f.toAlgebra
  let Φ:MvPolynomial ι K →ₐ[K] Polynomial (MvPolynomial {v // v ≠ y} K) :=
    aeval fun v => if h:v = y then Polynomial.X else Polynomial.C (X ⟨v, h⟩)
  let ev:Polynomial (MvPolynomial {v // v ≠ y} K) →+* MvPolynomial ι K := Polynomial.eval₂RingHom ρ (X y)
  have htRank: ∀ x, ev (Φ x) = x := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C k => simp [Φ, ev, ρ, Polynomial.algebraMap_apply]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p v hp =>
      rw [map_mul, map_mul, hp]
      by_cases h:v = y
      · subst h; simp [Φ, ev]
      · simp [Φ, ev, ρ, h]
  have hmkAux: ∀ x, Polynomial.aeval (Ideal.Quotient.mk I (X y)) (Φ x) = Ideal.Quotient.mk I x := by
    intro x
    rw [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra]
    conv_rhs => rw [← htRank x]
    exact (Polynomial.hom_eval₂ _ _ _ _).symm
  have hy:IsAlgebraic (MvPolynomial {v // v ≠ y} K) (Ideal.Quotient.mk I (X y)) := by
    refine ⟨Φ F, fun h => hF.ne_zero ?_, ?_⟩
    · rw [← htRank F, h, map_zero]
    · rw [hmkAux, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self F
  have hG:IsAlgebraic (MvPolynomial {v // v ≠ y} K) (Ideal.Quotient.mk I G) :=
    Algebra.isAlgebraic_adjoin_singleton_iff.mpr hy _ (hmkAux G ▸ Polynomial.aeval_mem_adjoin_singleton _ _)
  have hG0Aux:Ideal.Quotient.mk I G ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨p, hp0, hp⟩ := hG
  rw [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] at hp
  obtain ⟨r, hr, hr0⟩ := Submodule.ne_bot_iff _ |>.1
    (Ideal.comap_ne_bot_of_root_mem hG0Aux (Ideal.mem_span_singleton_self _) hp0 hp)
  refine ⟨r, hr0, ?_⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hr)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have ha':Ideal.Quotient.mk I (a*G) = Ideal.Quotient.mk I (ρ r) := by rw [map_mul]; exact ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ha')
  exact Ideal.mem_span_pair.2 ⟨-c, a, by change _ = ρ r; linear_combination hc⟩
/-- 选取H使H≠0 -/
theorem idealSubsetSpan:MvPIrr := by
  intro σ K _ _ S y F G hF flatAlgebraMap hBallMem3 hFG
  classical
  by_cases hy:y ∉ S
  · refine ⟨G, Ideal.subset_span (by simp), ?_, by rwa [Set.sdiff_singleton_eq_self hy]⟩
    rintro rfl
    exact hFG (dvd_zero F)
  push Not at hy
  have hsub: ∀ P:MvPolynomial σ K, P ∈ supported K S → ↑P.vars ⊆ Set.range ((↑):S → σ) := fun P hP => by
    rw [Subtype.range_coe]
    exact MvPolynomial.mem_supported.1 hP
  obtain ⟨F, rfl⟩ := exists_rename_eq_of_vars_subset_range F _ Subtype.val_injective (hsub F flatAlgebraMap)
  obtain ⟨G, rfl⟩ := exists_rename_eq_of_vars_subset_range G _ Subtype.val_injective (hsub G hBallMem3)
  have hunit: ∀ a:MvPolynomial S K, IsUnit (rename Subtype.val a) → IsUnit a := fun a h => by
    have := h.map (killCompl (R := K) (Subtype.val_injective (p := (· ∈ S))))
    rwa [killCompl_rename_app] at this
  have hF':Irreducible F := irreducible_iff.2 ⟨fun h => hF.not_isUnit (h.map _), fun a b hab =>
    ((irreducible_iff.1 hF).2 (show rename Subtype.val F = rename Subtype.val a*rename Subtype.val b by
      rw [hab, map_mul])).imp (hunit a) (hunit b)⟩
  obtain ⟨r, hr0, hr⟩ := rNeRename ⟨y, hy⟩ F G hF' fun h => hFG (map_dvd _ h)
  refine ⟨rename Subtype.val (rename Subtype.val r), ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hr
    exact Ideal.mem_span_pair.2 ⟨rename Subtype.val a, rename Subtype.val b, by rw [← hab]; simp⟩
  · exact fun h => hr0 (rename_injective _ Subtype.val_injective (rename_injective _ Subtype.val_injective
      (by rw [h, map_zero, map_zero])))
  · rw [MvPolynomial.mem_supported, rename_rename]
    intro v hvAux
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hvAux)
    exact ⟨u.1.2, fun h => u.2 (Subtype.ext h)⟩
end Arithmetic.WittVan
end
end
