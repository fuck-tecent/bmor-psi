import Conjectures.Goldbach.AlreadRationalRadical.DigitFiltrationExtensions
import Conjectures.Goldbach.AlreadRationalRadical.HomogeneousPlanarValues

/-! 估计张量幂的取值增长，将有限坐标的基数贡献写成对数误差项。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType82 {T:Sort*} (_:T):= T

/- P.M49933 -/
section
open Finset
noncomputable section
namespace APF.FlatR
variable {V:Type} {X Y Λ:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)] {n:ℕ}
section count
variable {A L:Type} [Fintype A]
open Classical in
/-- 用基数定义logLeRk -/
def logLeRk (c:A → L) (a:Fin n → A) (l:L):ℕ:= #{i | c (a i) = l}
open Classical in
omit [Fintype A] in
/-- 化简得logLeRk c a l<n+1 -/
theorem addStrictBd3 (c:A → L) (a:Fin n → A) (l:L):logLeRk c a l < n+1 :=
  Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))
omit [Fintype A] in
/-- 由sum_fiberwise推得sum28 -/
theorem sum28 [Fintype L] (c:A → L) (a:Fin n → A) (f:L → ℝ) :
    ∑ i,f (c (a i)) = ∑ l,f l*logLeRk c a l:= by
  classical
  rw [← sum_fiberwise univ fun i => c (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2,sum_const,nsmul_eq_mul,mul_comm,logLeRk]
/-- 逐点得logLeRk c a=logLeRk c b -/
theorem keySumEq (c:A → L) {a b:Fin n → A} (h:logLeRk (fun x => x) a = logLeRk (fun x => x) b) :
    logLeRk c a = logLeRk c b:= by
  classical
  have key: ∀ (a:Fin n → A) l,(logLeRk c a l:ℝ) = ∑ x,(if c x = l then 1 else 0:ℝ)*logLeRk (fun x => x) a x :=
    fun a l => by rw [← sum28 (fun x => x) a fun x => if c x = l then 1 else 0]; simp [logLeRk]
  funext l
  exact Nat.cast_injective (R:= ℝ) (by rw [key,key,h])
end count
omit [(v:V) → Fintype (X v)] in
/-- 分类得MaxH R T -/
theorem notEqZero {R:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (f: ∀ v,X v → Y v) (p: ∀ v,X v → Prop)
    (hR: ∀ x,(∀ v,p v (x v)) → R x = T fun v => f v (x v)) (hR0Aux: ∀ x, ¬(∀ v,p v (x v)) → R x = 0) :
    MaxH R T:= by
  classical
  refine MaxH.midFldGt (fun v a => if p v a then 1 else 0) f fun x => ?_
  by_cases hp: ∀ v,p v (x v)
  · simp [hp,hR x hp]
  · obtain ⟨v,hvAux⟩:= not_forall.1 hp
    rw [hR0Aux x hp,prod_eq_zero (mem_univ v) (by simp [hvAux]),zero_mul]
variable (c: ∀ v,X v → Λ v) (T:(∀ v,X v) → ℚ)
omit [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 推出zRange c T n τ z=tensPow n T z -/
theorem iteEqLeftEq {τ: ∀ v,Λ v → ℕ} {z: ∀ v,Fin n → X v} (h: ∀ v,logLeRk (c v) (z v) = τ v) :
    zRange c T n τ z = tensPow n T z:= ite_eq_left fun v l => congrFun (h v) l
omit [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 逐点得zRange c T n τ z=0 -/
theorem valEqZero70 {τ: ∀ v,Λ v → ℕ} {z: ∀ v,Fin n → X v} (h: ¬∀ v,logLeRk (c v) (z v) = τ v) :
    zRange c T n τ z = 0:= ite_eq_right fun h' => h fun v => funext (h' v)
variable {c T}
omit [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 反证得logLeRk (c v) (z v)=τ v -/
theorem finEquivEq {τ: ∀ v,Λ v → ℕ} {z: ∀ v,Fin n → X v} (h:zRange c T n τ z ≠ 0) :
    ∀ v,logLeRk (c v) (z v) = τ v:= by_contra fun h' => h (valEqZero70 c T h')
omit [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 素数泛函中tensPow非零 -/
theorem valNeZero54 {τ: ∀ v,Λ v → ℕ} {z: ∀ v,Fin n → X v} (h:zRange c T n τ z ≠ 0):tensPow n T z ≠ 0 :=
  iteEqLeftEq c T (finEquivEq h) ▸ h
omit [DecidableEq V] in
omit [(v:V) → Fintype (X v)] in
/-- 逐项，将gNonneg展开为二重和 -/
theorem sum38 [∀ v,Fintype (Λ v)] (β: ∀ v,Λ v → ℝ) {τ: ∀ v,Λ v → ℕ} {z: ∀ v,Fin n → X v}
    (h: ∀ v,logLeRk (c v) (z v) = τ v):gNonneg β τ = ∑ v, ∑ i,β v (c v (z v i)) :=
  sum_congr rfl fun v _ => by rw [sum28,h]
/-- 验证素数泛函的MaxH -/
theorem finEquiv2 (c: ∀ v,X v → Λ v) (T:(∀ v,X v) → ℚ) (n:ℕ) (τ: ∀ v,Λ v → ℕ):MaxH (zRange c T n τ) (tensPow n T) :=
  notEqZero (fun _ a => a) (fun v a => logLeRk (c v) a = τ v) (fun _ => iteEqLeftEq c T)
    fun _ => valEqZero70 c T
/-- 定义finProdEquiv -/
def finProdEquiv (c: ∀ v,X v → Λ v) (z: ∀ v,Fin n → X v) (v:V) (l:Λ v):Fin (n+1):= ⟨logLeRk (c v) (z v) l,addStrictBd3 ..⟩
omit [Fintype V] [DecidableEq V] in
omit [(v:V) → Fintype (X v)] in
/-- 用量化式刻画finProdEquiv -/
theorem iffIffExtIff {z: ∀ v,Fin n → X v} {τ: ∀ v,Λ v → Fin (n+1)} :
    finProdEquiv c z = τ ↔ ∀ v,logLeRk (c v) (z v) = fun l => (τ v l:ℕ):= by
  simp only [funext_iff,Fin.ext_iff,finProdEquiv]
omit [(v:V) → Fintype (X v)] in
/-- 由sum_eq_single推得sum146 -/
theorem sum146 [∀ v,Fintype (Λ v)] [∀ v,DecidableEq (Λ v)]
    (U:(∀ v,Λ v → Fin (n+1)) → (∀ v,Fin n → X v) → ℚ)
    (hU: ∀ τ z, ¬(∀ v,logLeRk (c v) (z v) = fun l => (τ v l:ℕ)) → U τ z = 0) (z: ∀ v,Fin n → X v) :
    (∑ τ,U τ) z = U (finProdEquiv c z) z:= by
  rw [Finset.sum_apply]
  exact sum_eq_single _ (fun τ _ hτ => hU τ z fun h => hτ (iffIffExtIff.2 h).symm) (by simp)
omit [(v:V) → Fintype (X v)] in
/-- 核对zRange与tensPow n T相等 -/
theorem logEqNegLog [∀ v,Fintype (Λ v)] [∀ v,DecidableEq (Λ v)] (c: ∀ v,X v → Λ v) (T:(∀ v,X v) → ℚ) (n:ℕ) :
    ∑ τ: ∀ v,Λ v → Fin (n+1),zRange c T n (fun v l => τ v l) = tensPow n T:= by
  funext z
  rw [sum146 (c:= c) _ fun _ _ => valEqZero70 c T]
  exact iteEqLeftEq c T fun _ => rfl
/-- 将log写成对数平均值 -/
theorem addEqCard [∀ v,Fintype (Λ v)] [∀ v,DecidableEq (Λ v)] (n:ℕ) :
    Real.log (Fintype.card (∀ v,Λ v → Fin (n+1))) = (∑ v,(Fintype.card (Λ v):ℝ))*Real.log (n+1):= by
  simp [prod_pow_eq_pow_sum]
/-- 给出mat137的取值规则 -/
def mat137 (X:Type) (m n:ℕ):(Fin m → Fin n → X) ≃ (Fin (m*n) → X) :=
  (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl X))
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 将连乘展开为二重积 -/
theorem matEqProd8 {M:Type} [CommMonoid M] {m:ℕ} (f:(∀ v,X v) → M) (z: ∀ v,Fin m → Fin n → X v) :
    (∏ k,f fun v => mat137 (X v) m n (z v) k) = ∏ j, ∏ i,f fun v => z v j i:= by
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]
  simp [mat137,Function.uncurry]
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 核对tensPow的等式 -/
theorem matE246 {m:ℕ} (T:(∀ v,X v) → ℚ) (z: ∀ v,Fin m → Fin n → X v) :
    (tensPow (m*n) T fun v => mat137 (X v) m n (z v)) = tensPow m (tensPow n T) z:= matEqProd8 T z
/-- 换指标，把求和化为二重和 -/
theorem matEqSum6 {A:Type} {m:ℕ} (f:A → ℝ) (a:Fin m → Fin n → A) :
    ∑ k,f (mat137 A m n a k) = ∑ j, ∑ i,f (a j i):= by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  simp [mat137,Function.uncurry]
end APF.FlatR
end
end

/- P.M43243 -/
section
open Finset
noncomputable section
namespace APF.FlatR.TypeLeSurj
variable {A B:Type} [Fintype A] [Fintype B] {n:ℕ}
/-- 分情形得Real.log a≤Real.log b -/
theorem logBd125 {a b:ℕ} (h:a ≤ b):Real.log a ≤ Real.log b:= by
  rcases a.eq_zero_or_pos with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)
omit [Fintype A] in
/-- 选取置换使a (σ k)=b k -/
theorem exEquivPerm2 {a b:Fin n → A} (h:logLeRk (fun x => x) a = logLeRk (fun x => x) b) :
    ∃ σ:Equiv.Perm (Fin n), ∀ k,a (σ k) = b k:= by
  classical
  have hc (l:A):Fintype.card {k // b k = l} = Fintype.card {k // a k = l}:= by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    convert (congrFun h l).symm using 1 <;> simp only [logLeRk]
  exact ⟨Equiv.ofFiberEquiv fun l => Fintype.equivOfCardEq (hc l),fun k => Equiv.ofFiberEquiv_map _ k⟩
omit [Fintype A] [Fintype B] in
/-- 推出logLeRk c a l=logLeRk c' b l' -/
theorem cardEquivEquivEq {L L':Type} {c:A → L} {c':B → L'} {a:Fin n → A} {b:Fin n → B} {l:L} {l':L'}
    (h: ∀ k,c (a k) = l ↔ c' (b k) = l'):logLeRk c a l = logLeRk c' b l':= by
  classical
  exact card_equiv (Equiv.refl _) (by simpa using h)
omit [Fintype A] in
/-- 将logLeRk值化为logLeRk c a -/
theorem cardEquivGt {L:Type} (c:A → L) (a:Fin n → A) (σ:Equiv.Perm (Fin n)) :
    logLeRk c (fun k => a (σ k)) = logLeRk c a:= by
  classical
  funext l
  exact card_equiv σ (by simp)
/-- 转换数域，将求和化为n -/
theorem sumEqN (a:Fin n → A): ∑ l,logLeRk (fun x => x) a l = n:= by
  have h:= sum28 (fun x => x) a fun _ => 1
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul] at h
  exact_mod_cast h.symm
/-- 由logLeRk构造valLtOne7 -/
def valLtOne7 (r:Fin n → A) (i:Fin n → B) (a:A) (b:B):ℕ:= logLeRk (fun x => x) (fun k => (r k,i k)) (a,b)
/-- 按定义，把求和化为二重和 -/
theorem sum311 (r:Fin n → A) (i:Fin n → B) (f:A → B → ℝ) :
    ∑ k,f (r k) (i k) = ∑ a, ∑ b,f a b*valLtOne7 r i a b:= by
  rw [sum28 (fun x => x) (fun k => (r k,i k)) fun p => f p.1 p.2,Fintype.sum_prod_type]
  rfl
omit [Fintype A] [Fintype B] in
/-- 化简证valLtOne7为零的判据 -/
theorem bNe {r:Fin n → A} {i:Fin n → B} {a:A} {b:B} :
    valLtOne7 r i a b = 0 ↔ ∀ k,r k = a → i k ≠ b:= by
  simp [valLtOne7,logLeRk]
omit [Fintype A] in
/-- 逐项，把和式化为logLeRk -/
theorem sum81 (r:Fin n → A) (i:Fin n → B) (a:A): ∑ b,valLtOne7 r i a b = logLeRk (fun x => x) r a:= by
  classical
  rw [logLeRk,card_eq_sum_card_fiberwise (f:= i) (t:= univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun b _ => ?_
  rw [valLtOne7,logLeRk]
  congr 1
  ext k
  simp
omit [Fintype B] in
/-- 逐项，把和式化为logLeRk -/
theorem sum82 (r:Fin n → A) (i:Fin n → B) (b:B): ∑ a,valLtOne7 r i a b = logLeRk (fun x => x) i b:= by
  classical
  rw [logLeRk,card_eq_sum_card_fiberwise (f:= r) (t:= univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun a _ => ?_
  rw [valLtOne7,logLeRk]
  congr 1
  ext k
  simp [and_comm]
omit [Fintype A] in
/-- 推出∑i∈W,∏k,p (r k) (i k)≤1 -/
theorem sumLeOne7 (p:A → B → ℝ) (hp: ∀ a b,0 ≤ p a b) (h1: ∀ a, ∑ b,p a b ≤ 1) (r:Fin n → A)
    (W:Finset (Fin n → B)): ∑ i ∈ W, ∏ k,p (r k) (i k) ≤ 1:= by
  classical
  calc ∑ i ∈ W, ∏ k,p (r k) (i k) ≤ ∑ i:Fin n → B, ∏ k,p (r k) (i k) :=
        sum_le_univ_sum_of_nonneg fun i => prod_nonneg fun k _ => hp _ _
    _ = ∏ k, ∑ b,p (r k) b:= (Fintype.prod_sum fun k b => p (r k) b).symm
    _ ≤ 1:= prod_le_one₀ (fun k _ => sum_nonneg fun b _ => hp _ _) fun k _ => h1 _
/-- 对各项的对数加权求和 -/
def logNegLog2 (w:A → B → ℝ) (n:ℕ) (π:A → B → ℕ):ℝ :=
  n*(∑ a, ∑ b,(π a b/n*Real.log (w a b)+Real.negMulLog (π a b/n)) -
    ∑ a,Real.negMulLog ((∑ b,π a b:ℕ)/n))
/-- 逐项，将logNegLog2展开为求和 -/
theorem log119 (w:A → B → ℝ) (hn:0 < n) (π:A → B → ℕ):logNegLog2 w n π =
    ∑ a, ∑ b,Real.log (w a b)*π a b - ∑ a, ∑ b,Real.log (π a b/(∑ b,π a b:ℕ))*π a b:= by
  have hn':(n:ℝ) ≠ 0:= by exact_mod_cast hn.ne'
  rw [logNegLog2, ← sum_sub_distrib, ← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  set m:ℕ:= ∑ b,π a b with hm
  have mulLeAdd:n*Real.negMulLog (m/n) = ∑ b, -(Real.log (m/n)*π a b):= by
    rw [sum_neg_distrib, ← mul_sum, ← Nat.cast_sum, ← hm,Real.negMulLog]
    field_simp
  rw [mul_sub,mulLeAdd,mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases eq_or_ne (π a b) 0 with h0 | h0
  · simp [h0]
  have hp:(π a b:ℝ) ≠ 0:= by exact_mod_cast h0
  have hm0:(m:ℝ) ≠ 0:= by
    have:π a b ≤ m:= single_le_sum (f:= π a) (fun _ _ => Nat.zero_le _) (mem_univ b)
    exact_mod_cast (by omega:m ≠ 0)
  rw [Real.negMulLog,Real.log_div hp hn',Real.log_div hp hm0,Real.log_div hm0 hn']
  field_simp
  ring
/-- 逐项时用指数控制和式 -/
theorem sumLeExp3 (w:A → B → ℝ) (hn:0 < n) (r:Fin n → A) (π:A → B → ℕ) (W:Finset (Fin n → B))
    (hπ: ∀ i ∈ W,valLtOne7 r i = π) (hw: ∀ i ∈ W, ∀ k,0 < w (r k) (i k)) :
    ∑ i ∈ W, ∏ k,w (r k) (i k) ≤ Real.exp (logNegLog2 w n π):= by
  set p:A → B → ℝ:= fun a b => π a b/(∑ b,π a b:ℕ) with hp
  have htermA: ∀ i ∈ W, ∏ k,w (r k) (i k) = Real.exp (logNegLog2 w n π) * ∏ k,p (r k) (i k):= fun i hi => by
    have hpos (k:Fin n):0 < p (r k) (i k):= by
      have h0:π (r k) (i k) ≠ 0:= fun h => bNe.1 (hπ i hi ▸ h) k rfl rfl
      have h1:π (r k) (i k) ≤ ∑ b,π (r k) b :=
        single_le_sum (f:= π (r k)) (fun _ _ => Nat.zero_le _) (mem_univ _)
      exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast (by omega:0 < ∑ b,π (r k) b))
    have hsum: ∑ k,Real.log (w (r k) (i k)) = logNegLog2 w n π + ∑ k,Real.log (p (r k) (i k)):= by
      rw [sum311 r i fun a b => Real.log (w a b),sum311 r i fun a b => Real.log (p a b),
        hπ i hi,log119 w hn,sub_add_cancel]
    rw [← prod_congr rfl fun k _ => Real.exp_log (hw i hi k), ← prod_congr rfl fun k _ => Real.exp_log (hpos k),
      ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add,hsum]
  rw [sum_congr rfl htermA, ← mul_sum]
  refine mul_le_of_le_one_right (Real.exp_pos _).le (sumLeOne7 p (fun _ _ => by positivity) (fun a => ?_) r W)
  rw [← sum_div, ← Nat.cast_sum]
  exact div_self_le_one _
/-- 用指数控制基数 -/
theorem expBd59 (hn:0 < n) (ν:B → ℕ) (W:Finset (Fin n → B)) (hν: ∀ u ∈ W,logLeRk (fun x => x) u = ν) :
    (#W:ℝ) ≤ Real.exp (n * ∑ b,Real.negMulLog (ν b/n)):= by
  rcases W.eq_empty_or_nonempty with rfl | ⟨u₀,minimalPeriodA⟩
  · simpa using (Real.exp_pos _).le
  have hsum: ∑ b,ν b = n:= hν u₀ minimalPeriodA ▸ sumEqN u₀
  have hn':(n:ℝ) ≠ 0:= by exact_mod_cast hn.ne'
  have h:= sumLeExp3 (fun (_:Unit) (_:B) => 1) hn (fun _ => ()) (fun _ => ν) W
    (fun u hu => funext fun a => funext fun b => by rw [← hν u hu, ← sum82 fun _ => ()]; simp)
    fun _ _ _ => one_pos
  simpa [logNegLog2,hsum,hn'] using h
/-- 用基数控制和式 -/
theorem sumLeCard12 (r:Fin n → A) (W:Finset (Fin n → B)) (f:(Fin n → B) → ℝ) {M:ℝ} (hM:0 ≤ M)
    (h: ∀ i ∈ W,open Classical in ∑ i' ∈ W with valLtOne7 r i' = valLtOne7 r i,f i' ≤ M) :
    ∑ i ∈ W,f i ≤ (n+1)^(Fintype.card A*Fintype.card B)*M:= by
  classical
  let cl:(Fin n → B) → A → B → Fin (n+1):= fun i a b => ⟨valLtOne7 r i a b,addStrictBd3 ..⟩
  have hclAux (i i':Fin n → B):cl i = cl i' ↔ valLtOne7 r i = valLtOne7 r i':= by simp only [cl,funext_iff,Fin.ext_iff]
  rw [← sum_fiberwise W cl]
  refine (sum_le_card_nsmul _ _ M fun π _ => ?_).trans_eq ?_
  · rcases (W.filter fun i => cl i = π).eq_empty_or_nonempty with h0 | ⟨i,hi⟩
    · simpa [h0] using hM
    · obtain ⟨hIndep6,rfl⟩:= mem_filter.1 hi
      simpa only [hclAux] using h i hIndep6
  · simp [← pow_mul,mul_comm]
end APF.FlatR.TypeLeSurj
end
end

/- P.M53096 -/
section
open Finset
noncomputable section
namespace APF.FlatR
variable {V:Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
  [∀ v,Fintype (Z v)]
/-- 用求和定义poly19 -/
def poly19 (A: ∀ v,X v → Y v → Polynomial ℤ) (T:(∀ v,Y v) → ℚ) (x: ∀ v,X v):Polynomial ℚ :=
  ∑ z: ∀ v,Y v,(∏ v,(A v (x v) (z v)).map (Int.castRingHom ℚ))*Polynomial.C (T z)
omit [(v:V) → Fintype (X v)] in
/-- 用存在性刻画CastHom -/
theorem polyIff2 {A: ∀ v,X v → Y v → Polynomial ℤ} {e:ℕ} {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} :
    CastHom A e S T ↔ ∀ x, ∃ q:Polynomial ℚ,poly19 A T x = Polynomial.X^e*q ∧ q.coeff 0 = S x:= by
  refine forall_congr' fun x => ⟨fun h => ?_, ?_⟩
  · obtain ⟨q,hq⟩:Polynomial.X^e ∣ poly19 A T x :=
      Polynomial.X_pow_dvd_iff.2 fun d hd => (h d hd.le).trans (ite_eq_right hd.ne)
    refine ⟨q,hq, ?_⟩
    have he:(poly19 A T x).coeff e = S x:= (h e le_rfl).trans (ite_eq_left rfl)
    rw [← he,hq,Polynomial.coeff_X_pow_mul']
    simp
  · rintro ⟨q,hq,h0⟩ i hi
    change (poly19 A T x).coeff i = _
    rw [hq,Polynomial.coeff_X_pow_mul']
    rcases hi.eq_or_lt with rfl | hi
    · simpa using h0
    · rw [ite_eq_right hi.not_ge,ite_eq_right hi.ne]
omit [(v:V) → Fintype (X v)] in
/-- 化简得CastHom B e S U -/
theorem CastHom.polyIff5 {A: ∀ v,X v → Y v → Polynomial ℤ} {B: ∀ v,X v → Z v → Polynomial ℤ} {e:ℕ}
    {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} {U:(∀ v,Z v) → ℚ} (h:CastHom A e S T)
    (hB: ∀ x,poly19 B U x = poly19 A T x):CastHom B e S U:= by
  rw [polyIff2] at h ⊢
  simpa only [hB] using h
omit [(v:V) → Fintype (X v)] in
/-- 逐点证T非零 -/
theorem CastHom.lamNeZero {A: ∀ v,X v → Y v → Polynomial ℤ} {e:ℕ} {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ}
    (h:CastHom A e S T) (h0:S ≠ 0):T ≠ 0:= by
  rintro rfl
  exact h0 (funext fun x => by simpa using (h x e le_rfl).symm)
omit [(v:V) → Fintype (X v)] in
/-- 化简证交换两重连乘次序 -/
theorem prodEqPoly (A: ∀ v,X v → Y v → Polynomial ℤ) (T:(∀ v,Y v) → ℚ) (n:ℕ) (x: ∀ v,Fin n → X v) :
    poly19 (fun v (a:Fin n → X v) (b:Fin n → Y v) => ∏ i,A v (a i) (b i)) (tensPow n T) x =
      ∏ i,poly19 A T fun v => x v i:= by
  simp only [poly19,Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun v (_:Fin n) => Y v) _ _ fun z => ?_
  simp only [tensPow,Polynomial.map_prod,map_prod,prod_mul_distrib]
  rw [prod_comm]
  rfl
omit [(v:V) → Fintype (X v)] in
/-- 化简证连乘保持CastHom -/
theorem CastHom.rkEqSm {A: ∀ v,X v → Y v → Polynomial ℤ} {e:ℕ} {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ}
    (h:CastHom A e S T) (n:ℕ) :
    CastHom (fun v (a:Fin n → X v) (b:Fin n → Y v) => ∏ i,A v (a i) (b i)) (e*n) (tensPow n S) (tensPow n T):= by
  rw [polyIff2] at h ⊢
  choose q hq h0 using h
  refine fun x => ⟨∏ i,q fun v => x v i, ?_, ?_⟩
  · simp only [prodEqPoly,hq,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_mul]
  · simp only [Polynomial.coeff_zero_prod,h0,APF.tensPow]
/-- 要求存在A满足有界条件 -/
def PolyH (S:(∀ v,X v) → ℚ) (ws:(∀ v,X v) → ℝ) (T:(∀ v,Y v) → ℚ) (wt:(∀ v,Y v) → ℝ):Prop :=
  ∃ (A: ∀ v,X v → Y v → Polynomial ℤ) (e:ℕ),CastHom A e S T ∧
    ∀ x z,T z ≠ 0 → (∀ v,A v (x v) (z v) ≠ 0) → ws x ≤ wt z
namespace PolyH
variable {S:(∀ v,X v) → ℚ} {ws:(∀ v,X v) → ℝ} {T:(∀ v,Y v) → ℚ} {wt:(∀ v,Y v) → ℝ}
omit [(v:V) → Fintype (X v)] in
/-- 化简得PolyH S ws T wt -/
theorem logE26 (A: ∀ v,X v → Y v → ℤ) (h: ∀ x,S x = applyMaps (fun v a b => (A v a b:ℚ)) T x)
    (hw: ∀ x z,T z ≠ 0 → (∀ v,A v (x v) (z v) ≠ 0) → ws x ≤ wt z):PolyH S ws T wt:= by
  refine ⟨fun v a b => Polynomial.C (A v a b),0,polyIff2.2 fun x => ⟨Polynomial.C (S x), ?_,by simp⟩,
    fun x z hz hA => hw x z hz fun v => by simpa using hA v⟩
  simp [poly19,h x,applyMaps,map_sum,map_prod]
/-- 逐点得PolyH T wt T wt -/
theorem reflA (T:(∀ v,Y v) → ℚ) (wt:(∀ v,Y v) → ℝ):PolyH T wt T wt:= by
  classical
  refine logE26 (fun _ a b => if a = b then 1 else 0) (fun x => ?_) fun x z _ hA => ?_
  · rw [applyMaps,sum_eq_single x (fun y _ hy => ?_) (by simp)]
    · simp
    · obtain ⟨v,hvAux⟩:= Function.ne_iff.1 hy
      rw [prod_eq_zero (mem_univ v) (by simp [hvAux.symm]),zero_mul]
  · rw [show x = z from funext fun v => by simpa using hA v]
omit [(v:V) → Fintype (X v)] in
/-- 逐项比较证求和保持PolyH -/
theorem rkEqSm (h:PolyH S ws T wt) (n:ℕ) :
    PolyH (tensPow n S) (fun x => ∑ i,ws fun v => x v i) (tensPow n T) fun z => ∑ i,wt fun v => z v i:= by
  obtain ⟨A,e,hA,hw⟩:= h
  exact ⟨_,_,hA.rkEqSm n,fun x z hz hx => sum_le_sum fun i _ =>
    hw _ _ (prod_ne_zero_iff.1 hz i (mem_univ i)) fun v => prod_ne_zero_iff.1 (hx v) i (mem_univ i)⟩
omit [(v:V) → Fintype (X v)] [(v:V) → Fintype (Z v)] in
/-- 反证得PolyH R wr T wt -/
theorem comapSm (h:PolyH S ws T wt) (f: ∀ v,Z v → X v) (p: ∀ v,Z v → Prop) {R:(∀ v,Z v) → ℚ} {wr:(∀ v,Z v) → ℝ}
    (hR: ∀ x,(∀ v,p v (x v)) → R x = S fun v => f v (x v)) (hR0Aux: ∀ x, ¬(∀ v,p v (x v)) → R x = 0)
    (hr: ∀ x,(∀ v,p v (x v)) → wr x ≤ ws fun v => f v (x v)):PolyH R wr T wt:= by
  classical
  obtain ⟨A,e,hA,hw⟩:= h
  refine ⟨fun v a b => if p v a then A v (f v a) b else 0,e, ?_,fun x z hz hx => ?_⟩
  · rw [polyIff2] at hA ⊢
    intro x
    by_cases hp: ∀ v,p v (x v)
    · simpa only [poly19,hp,ite_true,hR x hp] using hA fun v => f v (x v)
    · refine ⟨0, ?_,by simp [hR0Aux x hp]⟩
      obtain ⟨v,hvAux⟩:= not_forall.1 hp
      rw [mul_zero]
      exact sum_eq_zero fun z _ => by rw [prod_eq_zero (mem_univ v) (by simp [hvAux]),zero_mul]
  · have hp: ∀ v,p v (x v):= fun v => by_contra fun hvAux => hx v (ite_eq_right hvAux)
    exact (hr x hp).trans (hw _ z hz fun v => by simpa only [hp,ite_true] using hx v)
omit [(v:V) → Fintype (X v)] in
/-- 改写得PolyH S ws U isUnitA -/
theorem rename (h:PolyH S ws T wt) (e: ∀ v,Z v ≃ Y v) {U:(∀ v,Z v) → ℚ} {isUnitA:(∀ v,Z v) → ℝ}
    (hU: ∀ z,U z = T fun v => e v (z v)) (hu: ∀ z,(wt fun v => e v (z v)) ≤ isUnitA z):PolyH S ws U isUnitA:= by
  obtain ⟨A,d,hA,hw⟩:= h
  refine ⟨fun v a b => A v a (e v b),d,hA.polyIff5 fun x => ?_,fun x z hz hx =>
    (hw x _ (hU z ▸ hz) hx).trans (hu z)⟩
  exact Fintype.sum_equiv (Equiv.piCongrRight e) _ _ fun z => by rw [hU]; rfl
omit [(v:V) → Fintype (X v)] in
/-- 选取A使CastHom A e S U -/
theorem evRange {w:ℝ} (h:PolyH S (fun _ => w) T wt) {U:(∀ v,Y v) → ℚ} (hU: ∀ z,w ≤ wt z → U z = T z)
    (hU0Aux: ∀ z,wt z < w → U z = 0): ∃ (A: ∀ v,X v → Y v → Polynomial ℤ) (e:ℕ),CastHom A e S U:= by
  obtain ⟨A,e,hA,hw⟩:= h
  refine ⟨A,e,hA.polyIff5 fun x => sum_congr rfl fun z _ => ?_⟩
  rcases le_or_gt w (wt z) with hz | hz
  · rw [hU z hz]
  · by_cases hT:T z = 0
    · rw [hU0Aux z hz,hT]
    · obtain ⟨v,hvAux⟩:= not_forall.1 fun hx => (hw x z hT hx).not_gt hz
      rw [prod_eq_zero (mem_univ v) (by simp [not_not.1 hvAux]),zero_mul,zero_mul]
end PolyH
end APF.FlatR
end
end

/- P.M13762 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
/-- 由单调性证清分母得a≤b -/
theorem aLeB8 {a b C:ℝ} {n:ℕ}
    (h: ∀ m:ℕ,0 < m → m*a ≤ m*b+C*Real.log ((m*n:ℕ)+1)):a ≤ b:= by
  have h1:Tendsto (fun m:ℕ => Real.log ((m*n:ℕ)+1)/m) atTop (𝓝 0):= by
    have hl:Tendsto (fun m:ℕ => Real.log m/m) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hc:Tendsto (fun m:ℕ => Real.log (n+1)/m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg (by simp; positivity)) m.cast_nonneg)
      ?_ (by simpa using hl.add hc)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm':(1:ℝ) ≤ m:= by exact_mod_cast hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast
    linarith
  refine ge_of_tendsto (x:= atTop) (f:= fun m:ℕ => b+C*(Real.log ((m*n:ℕ)+1)/m))
    (by simpa using (h1.const_mul C).const_add b) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm':(0:ℝ) < m:= by exact_mod_cast hm
  refine le_of_mul_le_mul_left ((h m hm).trans_eq ?_) hm'
  field_simp
section
namespace GNonnegNonneg
end GNonnegNonneg
open APF.FlatR.GNonnegNonneg
variable (φ:GNonnegNonneg V)
/-- 双向比较得φ.val (tensPow 0 T)=0 -/
theorem GNonnegNonneg.valEqZero222 (T:(∀ v,X v) → ℚ):φ.val (tensPow 0 T) = 0:= by
  have one {Y:V → Type} (U:(∀ v,Y v) → ℚ):tensPow 0 U ≠ 0:= fun h => by
    simpa [tensPow] using congrFun h fun _ i => i.elim0
  have res {Y Z:V → Type} [∀ v,Fintype (Y v)] [∀ v,Fintype (Z v)] (U:(∀ v,Y v) → ℚ) (W:(∀ v,Z v) → ℚ) :
      φ.val (tensPow 0 U) ≤ φ.val (tensPow 0 W) :=
    φ.mono (notEqZero (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [tensPow]) (by simp)) (one U)
  have h:= φ.pow 0 (one T)
  rw [Nat.cast_zero,zero_mul] at h
  exact le_antisymm ((res _ _).trans_eq h) (h.ge.trans (res _ _))
/-- 分情形时用n*φ.val T控制φ.val -/
theorem GNonnegNonneg.mulBd107 {Λ:V → Type} {c: ∀ v,X v → Λ v} {T:(∀ v,X v) → ℚ} {n:ℕ} {τ: ∀ v,Λ v → ℕ}
    (h:zRange c T n τ ≠ 0):φ.val (zRange c T n τ) ≤ n*φ.val T:= by
  refine (φ.mono (finEquiv2 c T n τ) h).trans_eq ?_
  rcases n with _ | n
  · simp [valEqZero222]
  · refine φ.pow _ ?_
    rintro rfl
    obtain ⟨z,hz⟩:= Function.ne_iff.1 h
    exact valNeZero54 hz (by simp [tensPow])
/-- 要求素数泛函中和的上界 -/
def GNonnegNonneg.Log17 (T:(∀ v,X v) → ℚ) (wt: ∀ v,X v → ℝ) (s C:ℝ):Prop :=
  ∀ n τ,zRange (fun _ a => a) T n τ ≠ 0 →
    φ.val (zRange (fun _ a => a) T n τ)+gNonneg wt τ ≤ n*s+C*Real.log (n+1)
variable {φ} {T:(∀ v,X v) → ℚ} {wt: ∀ v,X v → ℝ} {s C w:ℝ} {R:(∀ v,Y v) → ℚ} {n:ℕ}
/-- 反证时用基数控制φ.val R+w -/
theorem GNonnegNonneg.Log17.addLeCard3 (h:φ.Log17 T wt s C)
    (hR:PolyH R (fun _ => w) (tensPow n T) fun z => ∑ v, ∑ i,wt v (z v i)) (h0:R ≠ 0) :
    φ.val R+w ≤ n*s+(C+φ.G * ∑ v,(Fintype.card (X v):ℝ))*Real.log (n+1):= by
  classical
  set U:(∀ v,X v → Fin (n+1)) → (∀ v,Fin n → X v) → ℚ:= fun τ =>
    if w ≤ gNonneg wt fun v a => τ v a then zRange (fun _ a => a) T n fun v a => τ v a else 0 with hU
  have hsum (z: ∀ v,Fin n → X v):(∑ τ,U τ) z = if w ≤ ∑ v, ∑ i,wt v (z v i) then tensPow n T z else 0:= by
    rw [sum146 (c:= fun _ a => a) U fun τ z hz => ?_]
    · have hz: ∀ v,logLeRk (fun a => a) (z v) = fun a => (finProdEquiv (fun _ a => a) z v a:ℕ):= fun _ => rfl
      simp only [hU,sum38 (c:= fun _ a => a) wt hz,ite_apply,iteEqLeftEq _ T hz,Pi.zero_apply]
    · simp only [hU,ite_apply,valEqZero70 _ T hz,Pi.zero_apply,ite_self]
  obtain ⟨A,e,hA⟩:= hR.evRange (U:= ∑ τ,U τ) (fun z hz => by rw [hsum,ite_eq_left hz])
    fun z hz => by rw [hsum,ite_eq_right hz.not_ge]
  have h1:= φ.sum_le U (s:= n*s+C*Real.log (n+1)-w) (fun τ hτ => ?_) (hA.lamNeZero h0)
  · rw [addEqCard] at h1
    have h2:= φ.valPolyLe hA h0
    linarith
  · simp only [hU] at hτ ⊢
    split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ
/-- 逐项得φ.val R+w≤n*s -/
theorem GNonnegNonneg.Log17.le (h:φ.Log17 T wt s C)
    (hR:PolyH R (fun _ => w) (tensPow n T) fun z => ∑ v, ∑ i,wt v (z v i)) (h0:R ≠ 0):φ.val R+w ≤ n*s:= by
  refine aLeB8 (C:= C+φ.G * ∑ v,(Fintype.card (X v):ℝ)) (n:= n) fun m _ => ?_
  have hm:PolyH (tensPow m R) (fun _ => m*w) (tensPow (m*n) T) fun z => ∑ v, ∑ k,wt v (z v k):= by
    have hp:PolyH (tensPow m R) (fun _ => m*w) (tensPow m (tensPow n T)) fun z => ∑ j, ∑ v, ∑ i,wt v (z v j i):= by
      simpa using hR.rkEqSm m
    refine hp.rename (fun v => (mat137 (X v) m n).symm) (fun z => by rw [← matE246]; simp) fun z => ?_
    rw [sum_comm]
    exact (sum_congr rfl fun v _ => by rw [← matEqSum6]; simp).le
  have:= h.addLeCard3 hm (valNeZero8 h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith
variable (φ)
/-- 逐项比较证条件集上有界 -/
theorem GNonnegNonneg.addNe9 (T:(∀ v,X v) → ℚ) (wt: ∀ v,X v → ℝ) :
    BddAbove {r | ∃ (n:ℕ) (τ: ∀ v,X v → ℕ),0 < n ∧ zRange (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (zRange (fun _ a => a) T n τ)+gNonneg wt τ)/n}:= by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n,τ,hn,h,rfl⟩
  obtain ⟨z,hz⟩:= Function.ne_iff.1 h
  rw [div_le_iff₀' (by exact_mod_cast hn),mul_add,sum38 wt (finEquivEq hz),mul_sum]
  refine add_le_add (φ.mulBd107 h) (sum_le_sum fun v _ => ?_)
  calc ∑ i,wt v (z v i) ≤ ∑ _i:Fin n, ∑ a, |wt v a| := sum_le_sum fun i _ =>
        (le_abs_self _).trans (single_le_sum (f:= fun a => |wt v a|) (fun _ _ => abs_nonneg _) (mem_univ _))
    _ = _:= by simp
/-- 推出φ.Log17 T wt (φ.sSup2 T wt) 0 -/
theorem GNonnegNonneg.logH18 (T:(∀ v,X v) → ℚ) (wt: ∀ v,X v → ℝ):φ.Log17 T wt (φ.sSup2 T wt) 0:= by
  intro n τ h
  rw [zero_mul,add_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨z,hz⟩:= Function.ne_iff.1 h
    simpa [sum38 wt (finEquivEq hz)] using φ.mulBd107 h
  · exact (div_le_iff₀' (by exact_mod_cast hn)).1 (le_csSup (φ.addNe9 T wt) ⟨n,τ,hn,h,rfl⟩)
/-- 推出φ.val R+w≤n*φ.sSup2 T wt -/
theorem GNonnegNonneg.addLeMul5 (hR:PolyH R (fun _ => w) (tensPow n T) fun z => ∑ v, ∑ i,wt v (z v i)) (h0:R ≠ 0) :
    φ.val R+w ≤ n*φ.sSup2 T wt:= (φ.logH18 T wt).le hR h0
/-- 推出φ.val R+w≤n*φ.sSup2 T wt -/
theorem GNonnegNonneg.addLeMul3 (f: ∀ v,Y v → Fin n → X v) (p: ∀ v,Y v → Prop)
    (hR: ∀ x,(∀ v,p v (x v)) → R x = tensPow n T fun v => f v (x v)) (hR0Aux: ∀ x, ¬(∀ v,p v (x v)) → R x = 0)
    (hw: ∀ x: ∀ v,Y v,(∀ v,p v (x v)) → w ≤ ∑ v, ∑ i,wt v (f v (x v) i)) (h0:R ≠ 0) :
    φ.val R+w ≤ n*φ.sSup2 T wt :=
  φ.addLeMul5 ((PolyH.reflA _ _).comapSm f p hR hR0Aux hw) h0
/-- 转换数域得φ.sSup2 T wt≤s -/
theorem GNonnegNonneg.sBd5 (h0:T ≠ 0) (h: ∀ n τ,zRange (fun _ a => a) T n τ ≠ 0 →
    φ.val (zRange (fun _ a => a) T n τ)+gNonneg wt τ ≤ n*s):φ.sSup2 T wt ≤ s:= by
  refine csSup_le ?_ ?_
  · obtain ⟨z,hz⟩:= Function.ne_iff.1 (valNeZero8 h0 1)
    refine ⟨_,1,fun v => logLeRk (fun a => a) (z v),one_pos,fun hp => hz ?_,rfl⟩
    rw [← iteEqLeftEq (fun _ a => a) T fun _ => rfl,hp]
  · rintro _ ⟨n,τ,hn,hp,rfl⟩
    exact (div_le_iff₀' (by exact_mod_cast hn)).2 (h n τ hp)
omit [(v:V) → Fintype (X v)] in
/-- 验证zRange满足PolyH -/
theorem PolyH.zRange {Λ:V → Type} [∀ v,Fintype (Λ v)] (c: ∀ v,X v → Λ v) (β: ∀ v,Λ v → ℝ)
    {τ: ∀ v,Λ v → ℕ} {U:(∀ v,Y v) → ℚ} {isUnitA:(∀ v,Y v) → ℝ} (h:PolyH (tensPow n T) (fun z => ∑ v, ∑ i,β v (c v (z v i))) U isUnitA) :
    PolyH (zRange c T n τ) (fun _ => gNonneg β τ) U isUnitA :=
  h.comapSm (fun _ a => a) (fun v a => logLeRk (c v) a = τ v) (fun _ => iteEqLeftEq c T)
    (fun _ => valEqZero70 c T) fun _ hx => (sum38 β hx).le
/-- 推出φ.sSup2 T wt≤s -/
theorem GNonnegNonneg.Log17.sBd5 {φ:GNonnegNonneg V} (h:φ.Log17 T wt s C) (h0:T ≠ 0):φ.sSup2 T wt ≤ s :=
  φ.sBd5 h0 fun _ _ hp => h.le ((PolyH.reflA _ _).zRange (fun _ a => a) wt) hp
end
end APF.FlatR
end
end

/- P.M62443 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V P:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
section polyNonneg
variable (F:TensVal P) (y:V → P)
/-- 将F.val化为和 -/
theorem poly71 {M:Type} [Fintype M] [DecidableEq M] [Nonempty M] {T:(∀ v,X v) → ℚ} (S:Finset V)
    (h0:T ≠ 0):F.val (labT (tensKron T (eqTens (A:= M) S)) y) =
      F.val (labT T y)+(F.g fun v:S => y v)*Real.log (Fintype.card M):= by
  rw [F.mul _ _ y h0 (neIffArbitrary S),F.logCard2]
/-- 由T和G构造polyNonneg -/
def polyNonneg:GNonnegNonneg V where
  val T:= F.val (labT T y)
  G:= F.g y
  g S:= F.g fun v:S => y v
  g_nonneg _:= F.valNonneg17 _
  saBd2 _:= F.isEmptyZeroDivLe (by rintro _ ⟨v,rfl⟩; exact ⟨v,rfl⟩)
  mono h h0:= F.mono _ _ y h.rkBd h0
  leAntisymmKerEq hS hT:= (F.mul _ _ y hS hT).le
  pow n _:= F.pow _ y n
  sum_le T _ h h0:= F.infLeHt T y h h0
  valPolyLe h _:= F.valPolyLe h y
  unit:= poly71 F y
/-- 按定义，将val写作F.val值 -/
@[simp] theorem polyNonnegEqPoly (T:(∀ v,X v) → ℚ):(polyNonneg F y).val T = F.val (labT T y):= rfl
/-- 按定义得(polyNonneg F y).G=F.g y -/
@[simp] theorem polyGNonnegE:(polyNonneg F y).G = F.g y:= rfl
/-- 按定义，将g写作F.g值 -/
@[simp] theorem polyNonneg3 (S:Finset V):(polyNonneg F y).g S = F.g fun v:S => y v:= rfl
end polyNonneg
namespace GNonnegNonneg
variable (φ:GNonnegNonneg V) {Λ:V → Type} [∀ v,Fintype (Λ v)]
/-- 以乘n的积约束和 -/
theorem addLeSup (c: ∀ v,X v → Λ v) (β: ∀ v,Λ v → ℝ) (T:(∀ v,X v) → ℚ) (n:ℕ) (τ: ∀ v,Λ v → ℕ)
    (h:zRange c T n τ ≠ 0) :
    φ.val (zRange c T n τ)+gNonneg β τ ≤ n*φ.sSup2 T fun v a => β v (c v a) :=
  φ.addLeMul5 ((PolyH.reflA _ _).zRange c β) h
/-- 双向比较得φ.sSup2 T 0=φ.val T -/
theorem sSupE2 {T:(∀ v,X v) → ℚ} (h0:T ≠ 0):φ.sSup2 T 0 = φ.val T:= by
  refine le_antisymm (φ.sBd5 h0 fun n τ h => by simpa [gNonneg] using φ.mulBd107 h) ?_
  simpa using φ.addLeMul3 (T:= T) (wt:= 0) (w:= 0) (n:= 1) (fun _ a _ => a) (fun _ _ => True)
    (fun _ _ => by simp [tensPow]) (by simp) (by simp) h0
/-- 用和控制φ.sSup2 -/
theorem sSupBd3 {T:(∀ v,X v) → ℚ} (h0:T ≠ 0) {wt maxAbsoluteValue: ∀ v,X v → ℝ} {c:ℝ}
    (h: ∀ x,T x ≠ 0 → ∑ v,wt v (x v) ≤ ∑ v,maxAbsoluteValue v (x v)+c):φ.sSup2 T wt ≤ φ.sSup2 T maxAbsoluteValue+c:= by
  refine φ.sBd5 h0 fun n τ hp => ?_
  obtain ⟨z,hz⟩:= Function.ne_iff.1 hp
  have hw:gNonneg wt τ ≤ gNonneg maxAbsoluteValue τ+n*c:= by
    rw [sum38 wt (finEquivEq hz),sum38 maxAbsoluteValue (finEquivEq hz),sum_comm,
      sum_comm (s:= univ) (t:= univ) (f:= fun v i => maxAbsoluteValue v (z v i))]
    refine (sum_le_sum fun i _ => h _ (prod_ne_zero_iff.1 (valNeZero54 hz) i (mem_univ i))).trans_eq ?_
    simp [sum_add_distrib]
  linarith [φ.addLeSup (fun _ a => a) maxAbsoluteValue T n τ hp]
/-- 推出φ.sSup2 S ws≤φ.sSup2 T wt -/
private theorem sSupBd17 {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} {ws: ∀ v,X v → ℝ} {wt: ∀ v,Y v → ℝ}
    (h:PolyH S (fun x => ∑ v,ws v (x v)) T fun z => ∑ v,wt v (z v)) (h0:S ≠ 0):φ.sSup2 S ws ≤ φ.sSup2 T wt:= by
  refine φ.sBd5 h0 fun n τ hp => φ.addLeMul5 (PolyH.zRange (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ:= Fin n)] using h.rkEqSm n
/-- 推出φ.sSup2 S ws≤φ.sSup2 T wt -/
theorem sSupBd {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (A: ∀ v,X v → Y v → ℤ)
    (h: ∀ x,S x = applyMaps (fun v a b => (A v a b:ℚ)) T x) (h0:S ≠ 0)
    {ws: ∀ v,X v → ℝ} {wt: ∀ v,Y v → ℝ}
    (hw: ∀ (x: ∀ v,X v) (z: ∀ v,Y v),T z ≠ 0 → (∀ v,A v (x v) (z v) ≠ 0) → ∑ v,ws v (x v) ≤ ∑ v,wt v (z v)) :
    φ.sSup2 S ws ≤ φ.sSup2 T wt :=
  φ.sSupBd17 (.logE26 A h hw) h0
/-- 推出φ.sSup2 S ws≤φ.sSup2 T wt -/
theorem sSupBd4 {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} {A: ∀ v,X v → Y v → Polynomial ℤ} {e:ℕ}
    (h:CastHom A e S T) (h0:S ≠ 0) {ws: ∀ v,X v → ℝ} {wt: ∀ v,Y v → ℝ}
    (hw: ∀ (x: ∀ v,X v) (z: ∀ v,Y v),T z ≠ 0 → (∀ v,A v (x v) (z v) ≠ 0) → ∑ v,ws v (x v) ≤ ∑ v,wt v (z v)) :
    φ.sSup2 S ws ≤ φ.sSup2 T wt :=
  φ.sSupBd17 ⟨A,e,h,hw⟩ h0
/-- 推出φ.sSup2 S ws≤φ.sSup2 T wt -/
theorem sSupBd2 {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (f: ∀ v,X v → Y v) (h: ∀ x,S x = T fun v => f v (x v))
    (h0:S ≠ 0) {ws: ∀ v,X v → ℝ} {wt: ∀ v,Y v → ℝ} (hw: ∀ v a,ws v a ≤ wt v (f v a)) :
    φ.sSup2 S ws ≤ φ.sSup2 T wt :=
  φ.sSupBd17 ((PolyH.reflA _ _).comapSm f (fun _ _ => True) (fun x _ => h x) (by simp)
    fun _ _ => sum_le_sum fun _ _ => hw _ _) h0
/-- 证sSup2对加法次可加 -/
theorem sSupBd12 {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (hS:S ≠ 0) (hT:T ≠ 0) (ws: ∀ v,X v → ℝ)
    (wt: ∀ v,Y v → ℝ):φ.sSup2 (tensKron S T) (fun v a => ws v a.1+wt v a.2) ≤ φ.sSup2 S ws+φ.sSup2 T wt:= by
  refine φ.sBd5 (valNeZero9 hS hT) fun n σ hp => ?_
  obtain ⟨z,hz⟩:= Function.ne_iff.1 hp
  have hσ:= finEquivEq hz
  set τ: ∀ v,X v → ℕ:= fun v => logLeRk Prod.fst (z v)
  set τ': ∀ v,Y v → ℕ:= fun v => logLeRk Prod.snd (z v)
  have hsplit (x: ∀ v,Fin n → X v × Y v) (hx: ∀ v,logLeRk (fun a => a) (x v) = σ v) :
      zRange (fun _ a => a) (tensKron S T) n σ x =
        zRange (fun _ a => a) S n τ (fun v i => (x v i).1)*zRange (fun _ a => a) T n τ' fun v i => (x v i).2:= by
    rw [iteEqLeftEq _ _ hx,iteEqLeftEq,iteEqLeftEq]
    · exact prod_mul_distrib
    · exact fun v => keySumEq Prod.snd ((hx v).trans (hσ v).symm)
    · exact fun v => keySumEq Prod.fst ((hx v).trans (hσ v).symm)
  have hNeA:= mul_ne_zero_iff.1 (hsplit z hσ ▸ hz)
  have h1:zRange (fun _ a => a) S n τ ≠ 0:= Function.ne_iff.2 ⟨_,hNeA.1⟩
  have h2:zRange (fun _ a => a) T n τ' ≠ 0:= Function.ne_iff.2 ⟨_,hNeA.2⟩
  have hres:MaxH (zRange (fun _ a => a) (tensKron S T) n σ)
      (tensKron (zRange (fun _ a => a) S n τ) (zRange (fun _ a => a) T n τ')) :=
    notEqZero (fun _ a => (fun i => (a i).1,fun i => (a i).2)) (fun v a => logLeRk (fun a => a) a = σ v) hsplit
      fun _ => valEqZero70 _ _
  have hvAux:= (φ.mono hres hp).trans (φ.leAntisymmKerEq h1 h2)
  have hw:gNonneg (fun v a => ws v a.1+wt v a.2) σ = gNonneg ws τ+gNonneg wt τ':= by
    rw [sum38 _ hσ,sum38 ws (finEquivEq hNeA.1),sum38 wt (finEquivEq hNeA.2)]
    simp only [sum_add_distrib]
  linarith [φ.addLeSup (fun _ a => a) ws S n τ h1,φ.addLeSup (fun _ a => a) wt T n τ' h2]
/-- 逐项，将φ.sSup2化为积 -/
theorem sSupE3 {T:(∀ v,X v) → ℚ} (h0:T ≠ 0) (wt: ∀ v,X v → ℝ) (n:ℕ) :
    φ.sSup2 (tensPow n T) (fun v a => ∑ i,wt v (a i)) = n*φ.sSup2 T wt:= by
  refine le_antisymm (φ.sBd5 (valNeZero8 h0 n) fun m σ hp => ?_) ?_
  · rw [← mul_assoc, ← Nat.cast_mul]
    refine φ.addLeMul5 (PolyH.zRange (fun _ a => a) _ ?_) hp
    exact (PolyH.reflA _ _).comapSm (fun v => mat137 (X v) m n) (fun _ _ => True) (fun z _ => (matE246 T z).symm)
      (by simp) fun z _ => (sum_congr rfl fun v _ => (matEqSum6 (wt v) (z v)).symm).le
  · rcases n.eq_zero_or_pos with rfl | hn
    · have:= φ.sSupE2 (valNeZero8 h0 0)
      rw [φ.valEqZero222] at this
      simpa [Pi.zero_def] using this.ge
    have hn':(0:ℝ) < n:= by exact_mod_cast hn
    rw [← le_div_iff₀' hn']
    refine φ.sBd5 h0 fun m τ hp => ?_
    rw [← mul_div_assoc,le_div_iff₀' hn',mul_add, ← φ.pow n hp]
    refine φ.addLeMul3 (fun _ a j i => a i j) (fun v a => ∀ i,logLeRk (fun a => a) (a i) = τ v)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (valNeZero8 hp n)
    · exact (prod_congr rfl fun i _ => iteEqLeftEq _ T fun v => hx v i).trans prod_comm
    · obtain ⟨i,hi⟩:= not_forall.1 (hx <| forall_comm.1 ·)
      exact prod_eq_zero (mem_univ i) (valEqZero70 _ T hi)
    · refine le_of_eq ?_
      calc (n:ℝ)*gNonneg wt τ = ∑ _i:Fin n,gNonneg wt τ:= by simp
        _ = ∑ i, ∑ v, ∑ j,wt v (x v i j):= sum_congr rfl fun i _ => sum38 wt fun v => hx v i
        _ = _:= sum_comm.trans (sum_congr rfl fun v _ => sum_comm)
/-- 推出φ.sSup2 T wt≤ψ.sSup2 T wt -/
theorem sSupBd7 (ψ:GNonnegNonneg V) {T:(∀ v,X v) → ℚ} (h0:T ≠ 0) (wt: ∀ v,X v → ℝ)
    (h: ∀ n τ,zRange (fun _ a => a) T n τ ≠ 0 →
      φ.val (zRange (fun _ a => a) T n τ) ≤ ψ.val (zRange (fun _ a => a) T n τ)) :
    φ.sSup2 T wt ≤ ψ.sSup2 T wt :=
  φ.sBd5 h0 fun n τ hp => by linarith [h n τ hp,ψ.addLeSup (fun _ a => a) wt T n τ hp]
/-- 归纳时用求和控制φ.sSup2 -/
private theorem sSupBd15 {M:Type} (T:M → (∀ v,X v) → ℚ) (wt: ∀ v,X v → ℝ) {n:ℕ} (u:Fin n → M)
    (hu: ∀ i,T (u i) ≠ 0):φ.sSup2 (intA fun i => T (u i)) (fun v a => ∑ i,wt v (a i)) ≤
      ∑ i,φ.sSup2 (T (u i)) wt:= by
  induction n with
  | zero =>
    have h0:(intA fun i => T (u i)) ≠ 0:= intNeZero hu
    have h1:(intA fun i => T (u i)) = tensPow 0 (0:(∀ v,X v) → ℚ):= funext fun _ => by simp [intA,tensPow]
    have h2:= φ.sSupE2 h0
    rw [h1,φ.valEqZero222] at h2
    simpa [h1,Pi.zero_def] using h2.le
  | succ n ih =>
    have ht: ∀ i:Fin n,T (u i.succ) ≠ 0:= fun i => hu _
    rw [Fin.sum_univ_succ]
    refine le_trans ?_ ((φ.sSupBd12 (hu 0) (intNeZero ht) wt _).trans (add_le_add_right (ih _ ht) _))
    exact φ.sSupBd2 (fun _ a => (a 0,fun i => a i.succ)) (fun x => Fin.prod_univ_succ _) (intNeZero hu)
      fun v a => (Fin.sum_univ_succ _).le
/-- 逐点证使和式与和式相等 -/
private theorem addLeSup3 {M:Type} [Fintype M] (T:M → (∀ v,X v) → ℚ) (wt: ∀ v,X v → ℝ) (n:ℕ)
    (τ: ∀ v,X v → ℕ): ∃ W:(Fin n → M) → (∀ v,Fin n → X v) → ℚ,
      zRange (fun _ a => a) (∑ m,T m) n τ = ∑ u,W u ∧
      ∀ u,W u ≠ 0 → (∀ i,T (u i) ≠ 0) ∧ φ.val (W u)+gNonneg wt τ ≤ ∑ i,φ.sSup2 (T (u i)) wt:= by
  classical
  refine ⟨fun u z => if ∀ v,logLeRk (fun a => a) (z v) = τ v then intA (fun i => T (u i)) z else 0,
    funext fun z => ?_,fun u hu => ?_⟩
  · rw [Finset.sum_apply]
    split_ifs with hz
    · simp only [iteEqLeftEq _ _ hz,tensPow,intA,Finset.sum_apply,Fintype.prod_sum]
    · simp [valEqZero70 _ _ hz]
  · have hT (i:Fin n):T (u i) ≠ 0:= fun h => hu <| funext fun z => by
      simp [intA,prod_eq_zero (f:= fun i => T (u i) fun v => z v i) (mem_univ i) (congrFun h _)]
    refine ⟨hT,le_trans ?_ (φ.sSupBd15 T wt u hT)⟩
    rw [← one_mul (φ.sSup2 _ _), ← Nat.cast_one (R:= ℝ)]
    exact φ.addLeMul3 (fun _ a _ => a) (fun v a => logLeRk (fun a => a) a = τ v)
      (fun x hx => by simp [tensPow,hx]) (fun x hx => ite_eq_right hx)
      (fun x hx => by simp [sum38 wt hx]) hu
/-- 用基数控制和式 -/
theorem sSupLeLog2 {M:Type} [Fintype M] (T:M → (∀ v,X v) → ℚ) (wt: ∀ v,X v → ℝ) {s:ℝ}
    (h: ∀ m,T m ≠ 0 → φ.sSup2 (T m) wt ≤ s) (hs: ∑ m,T m ≠ 0) :
    φ.sSup2 (∑ m,T m) wt ≤ s+φ.G*Real.log (Fintype.card M):= by
  classical
  refine φ.sBd5 hs fun n τ hp => ?_
  obtain ⟨W,hW,hle⟩:= φ.addLeSup3 T wt n τ
  rw [hW] at hp ⊢
  have:= φ.sum_le W (s:= n*s-gNonneg wt τ) (fun u hu => ?_) hp
  · simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at this
    linarith
  · have h1: ∑ i,φ.sSup2 (T (u i)) wt ≤ ∑ _i:Fin n,s:= sum_le_sum fun i _ => h _ ((hle u hu).1 i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
    linarith [(hle u hu).2]
/-- 逐项时用基数控制和式 -/
private theorem sumLeLog8 {U K:Type} [Fintype U] [Fintype K] (W:U → (∀ v,X v) → ℚ) (cl:U → K)
    {s:U → ℝ} {w G:ℝ} (hG:φ.G ≤ G) (h0:0 < G) (hs: ∀ u u',cl u = cl u' → s u = s u')
    (h: ∀ u,W u ≠ 0 → φ.val (W u)+w ≤ s u) (hW: ∑ u,W u ≠ 0) :
    φ.val (∑ u,W u)+w ≤ G*Real.log (∑ u,Real.exp (s u/G))+φ.G*Real.log (Fintype.card K):= by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have:= φ.sum_le (fun k => ∑ u:{u // cl u = k},W u) (s:= G*Real.log (∑ u,Real.exp (s u/G))-w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨u₀, -, -⟩:= exists_ne_zero_of_sum_ne_zero hk
  have hcard:(1:ℝ) ≤ Fintype.card {u // cl u = k}:= by exact_mod_cast Fintype.card_pos_iff.2 ⟨u₀⟩
  have h1:= φ.sum_le (fun u:{u // cl u = k} => W u) (s:= s u₀-w)
    (fun u hu => by linarith [h u hu,hs u u₀ (u.2.trans u₀.2.symm)]) hk
  have h2:(Fintype.card {u // cl u = k}:ℝ)*Real.exp (s u₀/G) ≤ ∑ u,Real.exp (s u/G):= by
    rw [← Fintype.sum_fiberwise cl fun u => Real.exp (s u/G)]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => by positivity) (mem_univ k))
    rw [sum_congr rfl fun u _ => by rw [hs u u₀ (u.2.trans u₀.2.symm)],sum_const,nsmul_eq_mul,card_univ]
  have h3:= mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,mul_add,mul_div_cancel₀ _ h0.ne'] at h3
  linarith [mul_le_mul_of_nonneg_right hG (Real.log_nonneg hcard)]
/-- 用指数控制和式 -/
private theorem sSupLeLog {M:Type} [Fintype M] (T:M → (∀ v,X v) → ℚ) (wt: ∀ v,X v → ℝ) {G:ℝ}
    (hG:φ.G ≤ G) (h0:0 < G) (hs: ∑ m,T m ≠ 0) :
    φ.sSup2 (∑ m,T m) wt ≤ G*Real.log (∑ m,Real.exp (φ.sSup2 (T m) wt/G)):= by
  classical
  refine Log17.sBd5 (C:= φ.G*Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W,hW,hle⟩:= φ.addLeSup3 T wt n τ
  rw [hW] at hp ⊢
  have h1:= φ.sumLeLog8 W (K:= M → Fin (n+1)) (fun u m => ⟨logLeRk (fun a => a) u m,addStrictBd3 ..⟩) hG h0
    (fun u u' h => ?_) (fun u hu => (hle u hu).2) hp
  · have h2: ∑ u:Fin n → M,Real.exp ((∑ i,φ.sSup2 (T (u i)) wt)/G) =
        (∑ m,Real.exp (φ.sSup2 (T m) wt/G))^n:= by
      simp only [sum_div,Real.exp_sum,Fintype.sum_pow]
    simp only [h2,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,Nat.cast_add,
      Nat.cast_one] at h1
    linarith
  · have hc:logLeRk (fun a => a) u = logLeRk (fun a => a) u':= funext fun m => congrArg Fin.val (congrFun h m)
    rw [sum28 (fun a => a) u fun m => φ.sSup2 (T m) wt,
      sum28 (fun a => a) u' fun m => φ.sSup2 (T m) wt,hc]
/-- 用open控制指数 -/
theorem expNe {M:Type} [Fintype M] (T:M → (∀ v,X v) → ℚ) (wt: ∀ v,X v → ℝ) {G:ℝ} (hG:φ.G ≤ G)
    (h0:0 < G) (hs: ∑ m,T m ≠ 0) :
    Real.exp (φ.sSup2 (∑ m,T m) wt/G) ≤
      open Classical in ∑ m with T m ≠ 0,Real.exp (φ.sSup2 (T m) wt/G):= by
  classical
  have hmem (m:M):m ∈ univ.filter (T · ≠ 0) ↔ T m ≠ 0:= by simp
  have hT: ∑ m,T m = ∑ m:{m // T m ≠ 0},T m:= by rw [← sum_subtype _ hmem,sum_filter_ne_zero]
  have h1:= φ.sSupLeLog (fun m:{m // T m ≠ 0} => T m) wt hG h0 (hT ▸ hs)
  obtain ⟨m₀, -, hm₀⟩:= exists_ne_zero_of_sum_ne_zero hs
  rw [← hT, ← sum_subtype _ hmem fun m => Real.exp (φ.sSup2 (T m) wt/G), ← div_le_iff₀' h0] at h1
  exact (Real.le_log_iff_exp_le (sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀,(hmem m₀).2 hm₀⟩)).1 h1
/-- 选取τ控制乘n的积 -/
theorem coeffNe (c: ∀ v,X v → Λ v) (β: ∀ v,Λ v → ℝ) {T:(∀ v,X v) → ℚ} (h0:T ≠ 0) (n:ℕ) :
    ∃ τ,zRange c T n τ ≠ 0 ∧ n*(φ.sSup2 T fun v a => β v (c v a)) ≤ φ.val (zRange c T n τ)+gNonneg β τ +
      φ.G*((∑ v,(Fintype.card (Λ v):ℝ))*Real.log (n+1)):= by
  classical
  have hs: ∑ τ: ∀ v,Λ v → Fin (n+1),zRange c T n (fun v l => τ v l) ≠ 0:= logEqNegLog c T n ▸ valNeZero8 h0 n
  obtain ⟨τ₀, -, isSymm32⟩:= exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨τ,hτ,hmax⟩:= exists_max_image
    (univ.filter fun τ: ∀ v,Λ v → Fin (n+1) => zRange c T n (fun v l => τ v l) ≠ 0)
    (fun τ => φ.val (zRange c T n fun v l => τ v l)+gNonneg β fun v l => τ v l) ⟨τ₀,by simpa using isSymm32⟩
  refine ⟨_,(mem_filter.1 hτ).2, ?_⟩
  rw [← φ.sSupE3 h0, ← addEqCard, ← logEqNegLog c T n]
  refine φ.sSupLeLog2 _ _ (fun σ hσ => le_trans ?_ (hmax σ (by simpa using hσ))) hs
  rw [← φ.sSupE2 hσ]
  exact φ.sSupBd3 hσ fun z hz => by simp [sum38 β (finEquivEq hz)]
end GNonnegNonneg
end APF.FlatR
end
end

/- P.M18939 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V P:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
/-- 用(ℓ:ℚ)^(-m)控制padicNorm -/
def PadicNormH (ℓ:ℕ) (m:ℤ) (T:(∀ v,X v) → ℚ):Prop:= ∀ x,padicNorm ℓ (T x) ≤ (ℓ:ℚ)^(-m)
/-- 对各项的对数加权求和 -/
def sInfLog (F:TensVal P) (ℓ:ℕ) (G:ℝ) (T:(∀ v,X v) → ℚ) (y:V → P):ℝ :=
  sInf {r | ∃ (J:ℕ) (t:Fin J → (∀ v,X v) → ℚ) (m:Fin J → ℤ),(∀ j,t j ≠ 0 ∧ PadicNormH ℓ (m j) (t j)) ∧
    T = ∑ j,t j ∧ r = G*Real.log (∑ j,Real.exp ((F.val (labT (t j) y)-m j)/G))}
/-- 用下确界定义isAlgIsRing -/
def isAlgIsRing (F:TensVal P) (ℓ:ℕ) (G:ℝ) (T:(∀ v,X v) → ℚ) (y:V → P):ℝ :=
  sInf {r | ∃ n:ℕ,0 < n ∧ r = sInfLog F ℓ G (tensPow n T) y/n}
/-- SInfD含m及S -/
structure SInfD (V:Type) where
  m:ℕ
  S:Fin m → Finset V
  n:Fin m → ℕ
/-- 由intA构造evalEqSum -/
def SInfD.evalEqSum (z:SInfD V):(V → ∀ i,Fin (z.n i+1)) → ℚ :=
  intA (X:= fun i _ => Fin (z.n i+1)) fun i => eqTens (z.S i)
/-- 用下确界定义sInfPoly -/
def sInfPoly (F:TensVal P) (ℓ:ℕ) (G:ℝ) (T:(∀ v,X v) → ℚ) (y:V → P):ℝ :=
  sInf {r | ∃ z:SInfD V,r = isAlgIsRing F ℓ G (tensKron T z.evalEqSum) y-F.val (labT z.evalEqSum y)}
/-- 用isAlgIsRing控制F.val -/
def lamA (F:TensVal P) (ℓ:ℕ) (G:ℝ) (y:V → P):Prop:= ∀ z:SInfD V,F.val (labT z.evalEqSum y) ≤ isAlgIsRing F ℓ G z.evalEqSum y
omit [Fintype V] [DecidableEq V] in
/-- 素数泛函中z.evalEqSum非零 -/
theorem SInfD.valNeZero31 (z:SInfD V):z.evalEqSum ≠ 0:= intNeZero fun _ => neIffArbitrary _
/-- 推出Integral z.evalEqSum -/
theorem SInfD.valLeMul (z:SInfD V):Integral z.evalEqSum:= Integral.intA fun _ => intAux2 _
end APF.FlatR
end
end

/- P.M85628 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
  {ℓ:ℕ} [hℓ:Fact ℓ.Prime] {m k:ℤ} {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ}
/-- 用ℓ控制1:ℚ -/
private theorem outOneLtLt:(1:ℚ) < ℓ:= by exact_mod_cast hℓ.out.one_lt
/-- 用幂控制0:ℚ -/
private theorem powBd119 (m:ℤ):(0:ℚ) < (ℓ:ℚ)^(-m):= zpow_pos (one_pos.trans outOneLtLt) _
/-- 用幂律，把幂化为积 -/
private theorem pow755 (m k:ℤ):(ℓ:ℚ)^(-(m+k)) = (ℓ:ℚ)^(-m)*(ℓ:ℚ)^(-k):= by
  rw [neg_add,zpow_add₀ (one_pos.trans outOneLtLt).ne']
omit hℓ in
/-- 分类时用幂控制padicNorm -/
private theorem padicLeRat (c:ℚ):padicNorm ℓ c ≤ (ℓ:ℚ)^(-padicValRat ℓ c):= by
  by_cases hc:c = 0
  · simp [hc]
  · exact (padicNorm.eq_zpow_of_ne_zero hc).le
namespace PadicNormH
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 推出PadicNormH ℓ k S -/
theorem mono (h:PadicNormH ℓ m S) (hk:k ≤ m):PadicNormH ℓ k S:= fun x =>
  (h x).trans (zpow_le_zpow_right₀ outOneLtLt.le (neg_le_neg hk))
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 化简得PadicNormH ℓ 0 S -/
theorem mapNeZeroNeZero (h:Integral S):PadicNormH ℓ 0 S:= fun x => by
  obtain ⟨n,hn⟩:= h x
  simpa [hn] using padicNorm.of_int n
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 改写证求和保持PadicNormH -/
theorem mprA {ι:Type} {s:Finset ι} {t:ι → (∀ v,X v) → ℚ} (h: ∀ j ∈ s,PadicNormH ℓ m (t j)) :
    PadicNormH ℓ m (∑ j ∈ s,t j):= fun x => by
  rw [Finset.sum_apply]
  exact padicNorm.sum_le' (fun j hj => h j hj x) (powBd119 m).le
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 推出PadicNormH ℓ m (S+S') -/
theorem add {S':(∀ v,X v) → ℚ} (h:PadicNormH ℓ m S) (h':PadicNormH ℓ m S'):PadicNormH ℓ m (S+S'):= fun x =>
  padicNorm.nonarchimedean.trans (max_le (h x) (h' x))
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 推出PadicNormH ℓ m (S-S') -/
theorem midFldGt {S':(∀ v,X v) → ℚ} (h:PadicNormH ℓ m S) (h':PadicNormH ℓ m S'):PadicNormH ℓ m (S-S'):= fun x =>
  padicNorm.sub.trans (max_le (h x) (h' x))
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] [(v:V) → Fintype (Y v)] in
/-- 用mul_le_mul推出PadicNormH -/
protected theorem kronMapEqTr (hS:PadicNormH ℓ m S) (hT:PadicNormH ℓ k T):PadicNormH ℓ (m+k) (tensKron S T):= fun x => by
  rw [tensKron,padicNorm.mul,pow755]
  exact mul_le_mul (hS _) (hT _) (padicNorm.nonneg _) (powBd119 m).le
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 改写得PadicNormH ℓ (m+k) (c•S) -/
theorem smulEqMul4 (h:PadicNormH ℓ m S) {c:ℚ} (hc:padicNorm ℓ c ≤ (ℓ:ℚ)^(-k)):PadicNormH ℓ (m+k) (c • S) :=
  fun x => by
    rw [Pi.smul_apply,smul_eq_mul,mul_comm,padicNorm.mul,pow755]
    exact mul_le_mul (h _) hc (padicNorm.nonneg _) (powBd119 m).le
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 验证m满足PadicNormH -/
theorem smul (h:PadicNormH ℓ m S) (c:ℚ):PadicNormH ℓ (m+padicValRat ℓ c) (c • S):= h.smulEqMul4 (padicLeRat c)
omit [(v:V) → Fintype (X v)] in
/-- 改写得PadicNormH ℓ m S -/
theorem padicSumLe (h:PadicNormH ℓ m T) (a:(∀ v,X v) → (∀ v,Y v) → ℤ) (hS: ∀ x,S x = ∑ z,a x z*T z) :
    PadicNormH ℓ m S:= fun x => by
  rw [hS]
  refine padicNorm.sum_le' (fun z _ => ?_) (powBd119 m).le
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans (h z)
omit [(v:V) → Fintype (X v)] in
/-- 化简传递PadicNormH条件 -/
protected theorem max3 (h:PadicNormH ℓ m T) (A: ∀ v,X v → Y v → ℤ) :
    PadicNormH ℓ m (applyMaps (fun v a b => (A v a b:ℚ)) T) :=
  h.padicSumLe (fun x z => ∏ v,A v (x v) (z v)) fun x => by simp [applyMaps]
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 选取k使S x=ℓ^b*k -/
theorem natAbsIff {b:ℕ} (h:PadicNormH ℓ b S) (hS:Integral S) (x: ∀ v,X v): ∃ k:ℤ,S x = ℓ^b*k:= by
  obtain ⟨n,hn⟩:= hS x
  obtain ⟨k,hk⟩:= padicNorm.dvd_iff_norm_le.2 (hn ▸ h x)
  exact ⟨k,by rw [hn,hk]; push_cast; rfl⟩
end PadicNormH
omit [DecidableEq V] in
/-- 选取m使PadicNormH ℓ m S -/
theorem exExGeRat (S:(∀ v,X v) → ℚ): ∃ m,PadicNormH ℓ m S:= by
  obtain ⟨m,hm⟩:= Finite.exists_ge fun x => padicValRat ℓ (S x)
  exact ⟨m,fun x => (padicLeRat _).trans (zpow_le_zpow_right₀ outOneLtLt.le (neg_le_neg (hm x)))⟩
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 选取j控制m j -/
theorem padicValBd {ι:Type} [Fintype ι] {t:ι → (∀ v,X v) → ℚ} {m:ι → ℤ} (h: ∀ j,PadicNormH ℓ (m j) (t j))
    {x: ∀ v,X v} (hx:(∑ j,t j) x ≠ 0): ∃ j,m j ≤ padicValRat ℓ ((∑ j,t j) x):= by
  by_contra hlt
  have:= PadicNormH.mprA (s:= univ) (fun j _ => (h j).mono (Int.add_one_le_of_lt (not_le.1 (not_exists.1 hlt j)))) x
  rw [padicNorm.eq_zpow_of_ne_zero hx,zpow_le_zpow_iff_right₀ outOneLtLt] at this
  omega
/-- 改写证c.den互素 -/
private theorem denCoprime2 {c:ℚ} (h:padicNorm ℓ c ≤ 1):c.den.Coprime ℓ:= by
  refine ((Nat.Prime.coprime_iff_not_dvd hℓ.out).2 fun hd => ?_).symm
  have hnum:padicNorm ℓ (c.num:ℚ) = 1:= (padicNorm.int_eq_one_iff _).2 fun hn =>
    hℓ.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes c.reduced (Int.natCast_dvd.1 hn) hd)
  rw [← Rat.mul_den_eq_num,padicNorm.mul] at hnum
  have:= (mul_le_of_le_one_left (padicNorm.nonneg _) h).trans_lt ((padicNorm.nat_lt_one_iff _).2 hd)
  exact this.ne hnum
/-- 选取M满足PadicNormH -/
theorem PadicNormH.cNeAbs (h:PadicNormH ℓ 0 S) (b:ℕ) :
    ∃ M:ℕ,Integral ((M:ℚ) • S) ∧ PadicNormH ℓ b (S-(M:ℚ) • S):= by
  set d:= ∏ x,(S x).den
  have hd:d.Coprime (ℓ^b) :=
    (Nat.Coprime.prod_left fun x _ => denCoprime2 (by simpa using h x)).pow_right b
  have hφ:(ℓ^b).totient ≠ 0:= (Nat.totient_pos.2 (pow_pos hℓ.out.pos b)).ne'
  refine ⟨d^(ℓ^b).totient,fun x => ?_, ?_⟩
  · obtain ⟨k,hk⟩:= (dvd_prod_of_mem (fun x => (S x).den) (mem_univ x)).trans (dvd_pow_self d hφ)
    refine ⟨k*(S x).num, ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,hk,Int.cast_mul, ← Rat.den_mul_eq_num]
    push_cast
    ring
  · have hdvd:= padicNorm.dvd_iff_norm_le.1 (Nat.ModEq.pow_totient hd).dvd
    simpa [sub_smul] using h.smulEqMul4 hdvd
end APF.FlatR
end
end

/- P.M14824 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ArbitraryCat
variable {V M:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [Fintype M] [DecidableEq M]
/-- 按定义得ite p a b=ite q a b -/
theorem hqEq {α:Type} {p q:Prop} {_:Decidable p} {_:Decidable q} (h:p ↔ q) {a b:α} :
    ite p a b = ite q a b:= if_congr h rfl rfl
/-- 素数泛函中传递p条件 -/
theorem iteNeRightIff {p:Prop} {_:Decidable p} {a:ℚ} (h:ite p a 0 ≠ 0):p:= (ite_ne_right_iff.1 h).1
/-- 用积定义rkIffSr -/
def rkIffSr (b: ∀ v,X v → Bool) (o:V) (S:Finset V) (m₀:M) (T:(∀ v,X v) → ℚ) (z: ∀ v,X v × M):ℚ :=
  T (fun v => (z v).1)*if b o (z o).1 then eqTens S fun v => (z v).2 else if ∀ v,(z v).2 = m₀ then 1 else 0
/-- 用条件集定义rangeIffComap -/
private def rangeIffComap {A:Type} {n:ℕ} (b:A → Bool) (a:Fin n → A):Finset (Fin n):= {i | b (a i)}
/-- 把基数化为logLeRk -/
private theorem unfoldEq39 {A:Type} [Fintype A] {n:ℕ} (b:A → Bool) (a:Fin n → A) :
    #(rangeIffComap b a) = logLeRk b a true:= by
  unfold rangeIffComap logLeRk
  congr
omit [Fintype M] [DecidableEq M] in
/-- 选取有限集满足各项条件 -/
private theorem encE (m₀:M) (n n₁:ℕ) :
    ∃ (enc:Finset (Fin n) → (Fin n → M) → Fin n₁ → M) (dec:Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ',enc P μ = enc P μ' ↔ ∀ i ∈ P,μ i = μ' i) ∧
        (∀ ν ν',(∀ i ∈ P,dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P,dec P ν i = m₀:= by
  refine ⟨fun P μ k => if h: #P = n₁ then μ ((P.equivFinOfCardEq h).symm k) else m₀,
    fun P ν i => if h: #P = n₁ ∧ i ∈ P then ν (P.equivFinOfCardEq h.1 ⟨i,h.2⟩) else m₀,
    fun P hP => ⟨fun μ μ' => ?_,fun ν ν' => ⟨fun h => funext fun k => ?_, ?_⟩,fun ν i hi => by simp [hi]⟩⟩
  · simp only [hP,dite_true,funext_iff]
    exact ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i,hi⟩),fun h k => h _ (Subtype.prop _)⟩
  · simpa [hP] using h _ ((P.equivFinOfCardEq hP).symm k).2
  · rintro rfl _ _
    rfl
variable {b: ∀ v,X v → Bool} {o:V} {S:Finset V} {m₀:M} {T:(∀ v,X v) → ℚ} {n:ℕ}
omit [(v:V) → Fintype (X v)] [Fintype M] in
/-- 用iteNeRightIff推出tensPow -/
private theorem prodEqOneNotMem (z: ∀ v,Fin n → X v × M) :
    tensPow n (rkIffSr b o S m₀ T) z = tensPow n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ rangeIffComap (b o) fun i => (z o i).1,(z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ rangeIffComap (b o) fun i => (z o i).1,(z v i).2 = m₀ then 1 else 0:= by
  simp only [tensPow,rkIffSr,prod_mul_distrib]
  congr 1
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    by_cases hi:b o (z o i).1 = true
    · rw [ite_eq_left hi,eqTens,ite_eq_left fun u hu v hvAux => h.1 u hu v hvAux i (by simp [rangeIffComap,hi])]
    · rw [ite_eq_right hi,ite_eq_left fun v => h.2 v i (by simp [rangeIffComap,hi])]
  · by_contra hNeA
    have h1:= fun i => prod_ne_zero_iff.1 hNeA i (mem_univ i)
    refine h ⟨fun u hu v hvAux i hi => ?_,fun v i hi => ?_⟩
    · have h2:= h1 i
      rw [ite_eq_left (by simpa [rangeIffComap] using hi),eqTens] at h2
      exact iteNeRightIff h2 u hu v hvAux
    · have h2:= h1 i
      rw [ite_eq_right (by simpa [rangeIffComap] using hi)] at h2
      exact iteNeRightIff h2 v
omit [Fintype V] [DecidableEq V] [(v:V) → Fintype (X v)] in
/-- 改写核对rangeIffComap的等式 -/
private theorem filterNeZeroIffEq (hb: ∀ x,T x ≠ 0 → ∀ v,b v (x v) = b o (x o)) {x: ∀ v,Fin n → X v}
    (hx:tensPow n T x ≠ 0) (v:V):rangeIffComap (b v) (x v) = rangeIffComap (b o) (x o) :=
  filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]
omit [(v:V) → Fintype (X v)] in
/-- 把和式化为基数和 -/
private theorem sum619 (wt: ∀ v,X v → ℝ) (c:ℝ) (x: ∀ v,Fin n → X v) :
    ∑ v, ∑ i,(wt v (x v i)+if v = o ∧ b v (x v i) then c else 0) =
      ∑ v, ∑ i,wt v (x v i) + #(rangeIffComap (b o) (x o))*c:= by
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ hvAux => by simp [hvAux]) (by simp)]
  simp [rangeIffComap, ← sum_filter]
omit [DecidableEq V] [(v:V) → Fintype (X v)] [Fintype M] in
/-- 化简得rkIffSr b o S m₀ T≠0 -/
theorem valNeZero139 (h0:T ≠ 0):rkIffSr b o S m₀ T ≠ 0:= by
  obtain ⟨x,hx⟩:= Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v,m₀),by simpa [rkIffSr,eqTens] using hx⟩
omit [DecidableEq M] in
/-- 将Real.log化为积 -/
private theorem log178 (n₁:ℕ) :
    Real.log (Fintype.card (Fin n₁ → M)) = n₁*Real.log (Fintype.card M):= by simp
/-- 反证合并和与积的条件 -/
private theorem addEqLog5 (φ:GNonnegNonneg V) (h0:T ≠ 0) (hb: ∀ x,T x ≠ 0 → ∀ v,b v (x v) = b o (x o))
    (wt: ∀ v,X v → ℝ) :
    φ.sSup2 (rkIffSr b o S m₀ T) (fun v a => wt v a.1) ≤
      φ.sSup2 T fun v a => wt v a+if v = o ∧ b v a then φ.g S*Real.log (Fintype.card M) else 0:= by
  have:Nonempty M:= ⟨m₀⟩
  refine φ.sBd5 (valNeZero139 h0) fun n σ hp => ?_
  obtain ⟨z,hz⟩:= Function.ne_iff.1 hp
  have hσ:= finEquivEq hz
  set τ: ∀ v,X v → ℕ:= fun v => logLeRk Prod.fst (z v)
  set n₁:= #(rangeIffComap (b o) fun i => (z o i).1) with hn₁
  obtain ⟨enc,_,hcode⟩:= encE m₀ n n₁
  have nonnegativeLeMax (x: ∀ v,Fin n → X v × M) (hx: ∀ v,logLeRk (fun a => a) (x v) = σ v) :
      zRange (fun _ a => a) T n τ (fun v i => (x v i).1) = tensPow n T fun v i => (x v i).1 :=
    iteEqLeftEq _ _ fun v => keySumEq Prod.fst ((hx v).trans (hσ v).symm)
  have hτ:zRange (fun _ a => a) T n τ (fun v i => (z v i).1) ≠ 0:= by
    have h1:= valNeZero54 hz
    rw [prodEqOneNotMem] at h1
    exact nonnegativeLeMax z hσ ▸ left_ne_zero_of_mul h1
  have hτ':zRange (fun _ a => a) T n τ ≠ 0:= Function.ne_iff.2 ⟨_,hτ⟩
  have hres:MaxH (zRange (fun _ a => a) (rkIffSr b o S m₀ T) n σ)
      (tensKron (zRange (fun _ a => a) T n τ) (eqTens (A:= Fin n₁ → M) S)):= by
    refine notEqZero (fun v a => (fun i => (a i).1,enc (rangeIffComap (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => logLeRk (fun a => a) a = σ v ∧ ∀ i ∉ rangeIffComap (b v) fun i => (a i).1,(a i).2 = m₀)
      (fun x hx => ?_) fun x hx => ?_
    · rw [iteEqLeftEq _ _ fun v => (hx v).1,prodEqOneNotMem,tensKron,nonnegativeLeMax x fun v => (hx v).1]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hNeA => ?_)
      have hm:= filterNeZeroIffEq hb hNeA
      have hcard: #(rangeIffComap (b o) fun i => (x o i).1) = n₁:= by
        rw [hn₁,unfoldEq39,unfoldEq39]
        exact congrFun (keySumEq (fun a:X o × M => b o a.1) ((hx o).1.trans (hσ o).symm)) true
      simp only [eqTens,hm,(hcode _ hcard).1]
      exact hqEq (and_iff_left fun v => hm v ▸ (hx v).2)
    · by_contra hNeA
      have h1:= valNeZero54 hNeA
      rw [prodEqOneNotMem] at h1
      exact hx fun v => ⟨finEquivEq hNeA v,filterNeZeroIffEq hb (left_ne_zero_of_mul h1) v ▸
        (ite_ne_right_iff.1 (right_ne_zero_of_mul h1)).1.2 v⟩
  have h1:= φ.mono hres hp
  have h2:= φ.addLeSup (fun _ a => a)
    (fun v a => wt v a+if v = o ∧ b v a then φ.g S*Real.log (Fintype.card M) else 0) T n τ hτ'
  rw [φ.unit S hτ',log178] at h1
  rw [sum38 _ (finEquivEq hτ),sum619] at h2
  rw [sum38 _ hσ]
  linarith
/-- 用φ.sSup2控制基数 -/
private theorem logBd647 (φ:GNonnegNonneg V) (h0:T ≠ 0) (hb: ∀ x,T x ≠ 0 → ∀ v,b v (x v) = b o (x o))
    (wt: ∀ v,X v → ℝ) :
    (φ.sSup2 T fun v a => wt v a+if v = o ∧ b v a then φ.g S*Real.log (Fintype.card M) else 0) ≤
      φ.sSup2 (rkIffSr b o S m₀ T) fun v a => wt v a.1:= by
  have:Nonempty M:= ⟨m₀⟩
  refine φ.sBd5 h0 fun n τ hp => ?_
  obtain ⟨z,hz⟩:= Function.ne_iff.1 hp
  have hτ:= finEquivEq hz
  set n₁:= #(rangeIffComap (b o) (z o)) with hn₁
  obtain ⟨_,dec,hcode⟩:= encE m₀ n n₁
  have h1:= φ.unit (M:= Fin n₁ → M) S hp
  have h2:= φ.addLeMul3 (T:= rkIffSr b o S m₀ T) (wt:= fun v a => wt v a.1) (w:= gNonneg wt τ)
    (R:= tensKron (zRange (fun _ a => a) T n τ) (eqTens (A:= Fin n₁ → M) S))
    (fun v a i => (a.1 i,dec (rangeIffComap (b v) a.1) a.2 i)) (fun v a => logLeRk (fun a => a) a.1 = τ v)
    (fun x hx => ?_) (fun x hx => by rw [tensKron,valEqZero70 _ T hx,zero_mul])
    (fun x hx => (sum38 wt hx).le) (valNeZero9 hp (neIffArbitrary S))
  · rw [log178] at h1
    rw [sum38 _ hτ,sum619, ← sum38 wt hτ]
    linarith
  · rw [tensKron,iteEqLeftEq _ T hx,prodEqOneNotMem]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hNeA => ?_)
    have hm:= filterNeZeroIffEq hb hNeA
    have hcard: #(rangeIffComap (b o) (x o).1) = n₁:= by
      refine Eq.trans ?_ hn₁.symm
      rw [unfoldEq39,unfoldEq39,keySumEq (b o) ((hx o).trans (hτ o).symm)]
    simp only [eqTens,hm,(hcode _ hcard).2.1]
    exact hqEq (and_iff_left fun v => (hcode _ hcard).2.2 _).symm
/-- 双向比较合并和与积的条件 -/
theorem log40 (φ:GNonnegNonneg V) (h0:T ≠ 0) (hb: ∀ x,T x ≠ 0 → ∀ v,b v (x v) = b o (x o))
    (wt: ∀ v,X v → ℝ) :
    φ.sSup2 (rkIffSr b o S m₀ T) (fun v a => wt v a.1) =
      φ.sSup2 T fun v a => wt v a+if v = o ∧ b v a then φ.g S*Real.log (Fintype.card M) else 0 :=
  le_antisymm (addEqLog5 φ h0 hb wt) (logBd647 φ h0 hb wt)
end APF.FlatR.ArbitraryCat
end
end

/- P.M49674 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V:Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
  [∀ v,Fintype (Z v)] {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} {U:(∀ v,Z v) → ℚ}
/-- 素数泛函中有ProtectedH S U -/
private theorem protectedH (h:ProtectedH S T) (h':ProtectedH T U):ProtectedH S U:= ⟨h.1.trans h'.1,h'.2.trans h.2⟩
/-- 要求在素数泛函中要求存在w -/
def SInfProtected (T:(∀ v,Y v) → ℚ):Prop:= ∃ w:SInfD V,ProtectedH w.evalEqSum T
namespace SInfProtected
/-- 推出SInfProtected z.evalEqSum -/
theorem evalEqSum (z:SInfD V):SInfProtected z.evalEqSum:= ⟨z,MaxH.reflA _,MaxH.reflA _⟩
/-- 素数泛函中有SInfProtected T -/
theorem congr (h:SInfProtected S) (e:ProtectedH S T):SInfProtected T:= let ⟨w,hw⟩:= h; ⟨w,protectedH hw e⟩
/-- 素数泛函中T非零 -/
theorem lamNeZero (h:SInfProtected T):T ≠ 0:= let ⟨w,hw⟩:= h; hw.1.rkBd.lamNeZero w.valNeZero31
/-- 素数泛函中有Integral T -/
theorem valLeMul (h:SInfProtected T):Integral T:= let ⟨w,hw⟩:= h; hw.2.valLeMul w.valLeMul
/-- 构造SInfProtected所需见证 -/
private theorem sumEqSm {ι:Type} [Fintype ι] [DecidableEq ι] (S:ι → Finset V) (n:ι → ℕ) :
    SInfProtected (intA (X:= fun i _ => Fin (n i+1)) fun i => eqTens (S i)):= by
  let e:= (Fintype.equivFin ι).symm
  refine ⟨⟨_,fun k => S (e k),fun k => n (e k)⟩,
    ProtectedH.ofisomorphic (fun _ => Equiv.piCongrLeft (fun i => Fin (n i+1)) e) fun x => ?_⟩
  rw [intA, ← e.prod_comp]
  simp only [Equiv.piCongrLeft_apply_apply]
  rfl
/-- 由同余性得SInfProtected (intA T) -/
protected theorem intA {ι:Type} [Fintype ι] [DecidableEq ι] {X:ι → V → Type} [∀ i v,Fintype (X i v)]
    {T: ∀ i,(∀ v,X i v) → ℚ} (h: ∀ i,SInfProtected (T i)):SInfProtected (intA T):= by
  choose z hz using h
  refine SInfProtected.congr ?_ ⟨MaxH.intA fun i => (hz i).1,MaxH.intA fun i => (hz i).2⟩
  refine (sumEqSm (fun p:Σ i,Fin (z i).m => (z p.1).S p.2) fun p => (z p.1).n p.2).congr
    (ProtectedH.ofisomorphic (fun _ => Equiv.piCurry fun i j => Fin ((z i).n j+1)) fun x => ?_)
  rw [intA,Fintype.prod_sigma]
  rfl
/-- 推出SInfProtected (tensPow n T) -/
protected theorem rkEqSm (h:SInfProtected T) (n:ℕ):SInfProtected (tensPow n T):= SInfProtected.intA (X:= fun _:Fin n => Y) fun _ => h
/-- 改写得SInfProtected (tensKron S T) -/
protected theorem kronMapEqTr (hS:SInfProtected S) (hT:SInfProtected T):SInfProtected (tensKron S T):= by
  obtain ⟨z,hz⟩:= hS
  obtain ⟨w,hw⟩:= hT
  refine SInfProtected.congr ?_ ⟨hz.1.kronMapEqTr hw.1,hz.2.kronMapEqTr hw.2⟩
  exact (SInfProtected.intA fun b:Bool => evalEqSum (cond b z w)).congr
    ⟨MaxH.sub' (fun _ x => (x true,x false)) fun x => Fintype.prod_bool _,
      MaxH.sub' (fun _ x b => match b with | true => x.1 | false => x.2) fun x => by
        rw [APF.intA,Fintype.prod_bool]
        rfl⟩
/-- 构造SInfProtected所需见证 -/
protected theorem exEqNeZeroNeZero {M:Type} [Fintype M] [DecidableEq M] [Nonempty M] (S:Finset V) :
    SInfProtected (eqTens (A:= M) S):= by
  obtain ⟨n,hn⟩:= Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:= M))
  refine SInfProtected.congr (S:= eqTens (A:= Fin (n+1)) S) ?_
    ⟨embCardLe S (by simp [hn]),embCardLe S (by simp [hn])⟩
  exact ⟨⟨1,fun _ => S,fun _ => n⟩,single10 _⟩
end SInfProtected
end APF.FlatR
end
end

/- P.M40072 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ArbitraryCat
variable {V:Type} [Fintype V] [DecidableEq V]
/-- 推出φ.sSup2 S ws≤φ.sSup2 T wt -/
theorem sSupBd16 (φ:GNonnegNonneg V) {X Y:V → Type} [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)] {S:(∀ v,X v) → ℚ}
    {T:(∀ v,Y v) → ℚ} (f: ∀ v,X v → Y v) (p: ∀ v,X v → Prop)
    (h1: ∀ x,(∀ v,p v (x v)) → S x = T fun v => f v (x v)) (h2: ∀ x, ¬(∀ v,p v (x v)) → S x = 0) (h0:S ≠ 0)
    {ws: ∀ v,X v → ℝ} {wt: ∀ v,Y v → ℝ} (hw: ∀ v a,ws v a ≤ wt v (f v a)):φ.sSup2 S ws ≤ φ.sSup2 T wt:= by
  have h:PolyH S (fun x => ∑ v,ws v (x v)) T fun z => ∑ v,wt v (z v) :=
    (PolyH.reflA _ _).comapSm f p h1 h2 fun _ _ => sum_le_sum fun _ _ => hw _ _
  refine φ.sBd5 h0 fun n τ hp => φ.addLeMul5 (PolyH.zRange (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ:= Fin n)] using h.rkEqSm n
/-- InjCat含U及X -/
structure InjCat (V:Type):Type 1 where
  U:Type
  X:Type
  [catA:Fintype U]
  [hFinPlaceE:Fintype X]
  c:U → ℚ
  l:U → V → X
  inj:Function.Injective l
/-- 为@InjCat.catA给出projectionType82 -/
instance gi850x32x0:projectionType82 @InjCat.catA:= @InjCat.catA
/-- 实现projectionType82实例 -/
instance gi850x32x1:projectionType82 @InjCat.hFinPlaceE:= @InjCat.hFinPlaceE
namespace InjCat
variable (N:InjCat V)
/-- 由open构造evalEqSum -/
def evalEqSum (z:V → N.X):ℚ:= open Classical in ∑ u,if z = N.l u then N.c u else 0
omit [DecidableEq V] in
/-- 化简得N.evalEqSum (N.l u)=N.c u -/
theorem sumEqEqRightEq (u:N.U):N.evalEqSum (N.l u) = N.c u:= by
  rw [evalEqSum,sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp),ite_eq_left rfl]
variable {N} in
omit [DecidableEq V] in
/-- 选取u使z=N.l u -/
theorem zE29 {z:V → N.X} (h:N.evalEqSum z ≠ 0): ∃ u,z = N.l u:= by
  obtain ⟨u, -, hu⟩:= exists_ne_zero_of_sum_ne_zero h
  exact ⟨u,iteNeRightIff hu⟩
variable {N} in
omit [DecidableEq V] in
/-- 素数泛函中N.evalEqSum非零 -/
theorem valNeZero31 (h: ∃ u,N.c u ≠ 0):N.evalEqSum ≠ 0 :=
  let ⟨u,hu⟩:= h
  Function.ne_iff.2 ⟨N.l u,N.sumEqEqRightEq u ▸ hu⟩
/-- 由φ.sSup2构造val -/
def val (φ:GNonnegNonneg V) (o:V) (w:N.X → ℝ):ℝ:= φ.sSup2 N.evalEqSum fun v a => if v = o then w a else 0
variable {N} {N':InjCat V} (φ:GNonnegNonneg V) (o:V)
/-- 将求和化为w (x o) -/
private theorem matEqRange3 {A:Type} (w:A → ℝ) (x:V → A): ∑ v,(if v = o then w (x v) else 0) = w (x o):= by
  simp
/-- 推出N.val φ o w≤N.val φ o w'+c -/
theorem addBd90 (h0: ∃ u,N.c u ≠ 0) {w w':N.X → ℝ} {c:ℝ} (h: ∀ u,w (N.l u o) ≤ w' (N.l u o)+c) :
    N.val φ o w ≤ N.val φ o w'+c:= by
  refine φ.sSupBd3 (valNeZero31 h0) fun x hx => ?_
  obtain ⟨u,rfl⟩:= zE29 hx
  rw [matEqRange3,matEqRange3]
  exact h u
/-- 推出N'.val φ o w'≤N.val φ o w -/
theorem valLeMul2 (e:N'.U → N.U) (hc: ∀ u,N.c (e u) = N'.c u)
    (hl: ∀ u u' v,N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk: ∀ u,(∀ v, ∃ u',N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0: ∃ u,N'.c u ≠ 0)
    {w':N'.X → ℝ} {w:N.X → ℝ} (hw: ∀ u,w' (N'.l u o) ≤ w (N.l (e u) o)):N'.val φ o w' ≤ N.val φ o w:= by
  classical
  have he:Function.Injective e:= fun u u' h => N'.inj (funext fun v => hl u u' v (by rw [h]))
  set A:V → N'.X → N.X → ℤ:= fun v a b => if ∃ u,N'.l u v = a ∧ N.l (e u) v = b then 1 else 0 with hA
  have hkeyAux (x:V → N'.X) (u:N.U):(∀ v,A v (x v) (N.l u v) ≠ 0) ↔ ∃ u',e u' = u ∧ x = N'.l u':= by
    simp only [hA,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨u',rfl⟩:= hk u fun v => (h v).imp fun _ h' => h'.2
      refine ⟨u',rfl,funext fun v => ?_⟩
      obtain ⟨u'',h1,h2⟩:= h v
      exact h1.symm.trans (hl _ _ v h2)
    · rintro ⟨u',rfl,rfl⟩ v
      exact ⟨u',rfl,rfl⟩
  have hprodA (x:V → N'.X) (u:N.U) :
      ∏ v,(A v (x v) (N.l u v):ℚ) = if ∃ u',e u' = u ∧ x = N'.l u' then 1 else 0:= by
    split_ifs with h
    · exact prod_eq_one fun v _ => by
        have:= (hkeyAux x u).2 h v
        simp only [hA] at this ⊢
        rw [ite_eq_left (ite_ne_right_iff.1 this).1,Int.cast_one]
    · obtain ⟨v,hvAux⟩:= not_forall.1 (mt (hkeyAux x u).1 h)
      exact prod_eq_zero (mem_univ v) (by rw [not_not.1 hvAux,Int.cast_zero])
  refine φ.sSupBd A (fun x => ?_) (valNeZero31 h0) fun x z hz hx => ?_
  · have h1:applyMaps (fun v a b => (A v a b:ℚ)) N.evalEqSum x = ∑ u,(∏ v,(A v (x v) (N.l u v):ℚ))*N.c u:= by
      simp only [applyMaps,evalEqSum,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq',mem_univ,ite_true]
    rw [h1,evalEqSum]
    refine Fintype.sum_of_injective e he _ _ (fun u hu => ?_) fun u => ?_
    · rw [hprodA,ite_eq_right (fun ⟨u',h,_⟩ => hu ⟨u',h⟩),zero_mul]
    · simp only [hprodA,he.eq_iff,exists_eq_left,hc,ite_mul,one_mul,zero_mul]
  · obtain ⟨u,rfl⟩:= zE29 hz
    obtain ⟨u',rfl,rfl⟩:= (hkeyAux x u).1 hx
    rw [matEqRange3,matEqRange3]
    exact hw u'
/-- 逐点得N'.val φ o w'=N.val φ o w -/
theorem evalEqC (e:N'.U → N.U) (hs:Function.Surjective e) (hc: ∀ u,N.c (e u) = N'.c u)
    (hl: ∀ u u' v,N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0: ∃ u,N'.c u ≠ 0)
    {w':N'.X → ℝ} {w:N.X → ℝ} (hw: ∀ u,w' (N'.l u o) = w (N.l (e u) o)):N'.val φ o w' = N.val φ o w:= by
  have he:Function.Injective e:= fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  have hinv:= Function.surjInv_eq hs
  refine le_antisymm (valLeMul2 φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0 fun u => (hw u).le)
    (valLeMul2 φ o (Function.surjInv hs) (fun u => by rw [← hc,hinv]) (fun u u' v h => ?_)
      (fun u _ => ⟨e u,he (hinv _)⟩) (h0.elim fun u hu => ⟨e u,hc u ▸ hu⟩) fun u => by rw [hw,hinv])
  simpa only [hinv] using (hl _ _ v).2 h
/-- 逐点得N'.val φ o w'=N.val φ o w -/
theorem injectiveInjEq (e:N'.U → N.U) (hs: ∀ u ∉ Set.range e,N.c u = 0) (hc: ∀ u,N.c (e u) = N'.c u)
    (hl: ∀ u u' v,N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0: ∃ u,N'.c u ≠ 0)
    {w':N'.X → ℝ} {w:N.X → ℝ} (hw: ∀ u,w' (N'.l u o) = w (N.l (e u) o)):N'.val φ o w' = N.val φ o w:= by
  have he:Function.Injective e:= fun u u' h => N'.inj (funext fun v => (hl u u' v).1 (by rw [h]))
  let N₀:InjCat V:= ⟨N'.U,N.X,N'.c,fun u => N.l (e u),N.inj.comp he⟩
  have hTendstoEqBy:N₀.evalEqSum = N.evalEqSum:= funext fun z =>
    Fintype.sum_of_injective e he _ _ (fun u hu => by rw [hs u hu,ite_self]) fun u => by rw [hc]
  exact (evalEqC (N:= N₀) (N':= N') φ o (fun u => u) Function.surjective_id (fun _ => rfl) hl h0 hw).trans
    (congrArg (φ.sSup2 · _) hTendstoEqBy)
section cat
variable {M:Type} [Fintype M] [DecidableEq M] (N) (b:N.X → Bool) {o} {S:Finset V} (ho:o ∈ S) (m₀:M)
include ho in
omit [Fintype V] [Fintype M] [DecidableEq M] in
/-- 逐点证函数为单射 -/
theorem injGt14:Function.Injective fun (p:{p:N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}) (v:V) =>
    (N.l p.1.1 v,if v ∈ S then p.1.2 else m₀):= fun p q h => by
  refine Subtype.ext (Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v))) ?_)
  simpa [ho] using congrArg Prod.snd (congrFun h o)
/-- 由U和X构造cat -/
def cat:InjCat V where
  U:= {p:N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}
  X:= N.X × M
  c p:= N.c p.1.1
  l p v:= (N.l p.1.1 v,if v ∈ S then p.1.2 else m₀)
  inj:= N.injGt14 b ho m₀
variable {N b} (hb: ∀ u v,b (N.l u v) = b (N.l u o))
/-- 分类，将rkIffSr值化为N.c p.1.1 -/
private theorem cat2 (p:(N.cat b ho m₀).U) :
    rkIffSr (fun _ => b) o S m₀ N.evalEqSum ((N.cat b ho m₀).l p) = N.c p.1.1:= by
  obtain ⟨⟨u,m⟩,hp⟩:= p
  change N.evalEqSum (N.l u)*(if b (N.l u o) then eqTens S fun v => if v ∈ S then m else m₀
    else if ∀ v,(if v ∈ S then m else m₀) = m₀ then 1 else 0) = N.c u
  rw [sumEqEqRightEq]
  split_ifs with h1 h2
  · rw [eqTens,ite_eq_left fun u hu v hvAux => by simp [hu,hvAux],mul_one]
  · exact mul_one _
  · obtain rfl:m = m₀:= hp.resolve_left h1
    simp at h2
include hb in
/-- 反证，把evalEqSum化为rkIffSr -/
private theorem catE (x:V → N.X × M) (hx: ∀ v,v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).evalEqSum x = rkIffSr (fun _ => b) o S m₀ N.evalEqSum x:= by
  by_cases h: ∃ p,x = (N.cat b ho m₀).l p
  · obtain ⟨p,rfl⟩:= h
    rw [cat2,sumEqEqRightEq]
    rfl
  have h1:(N.cat b ho m₀).evalEqSum x = 0:= by_contra fun h' => h (zE29 h')
  refine h1.trans (Eq.symm (by_contra fun hNeA => h ?_))
  obtain ⟨h2,h3⟩:= mul_ne_zero_iff.1 hNeA
  obtain ⟨u,hu⟩:= zE29 h2
  have hu' (v:V):(x v).1 = N.l u v:= congrFun hu v
  by_cases hm:b (x o).1
  · rw [ite_eq_left hm] at h3
    refine ⟨⟨(u,(x o).2), .inl (hu' o ▸ hm)⟩,funext fun v => Prod.ext (hu' v) ?_⟩
    change _ = if v ∈ S then (x o).2 else m₀
    split_ifs with hvAux
    · exact iteNeRightIff h3 v hvAux o ho
    · exact hx v hvAux (by rw [hu',hb, ← hu',hm])
  · rw [ite_eq_right hm] at h3
    exact ⟨⟨(u,m₀), .inr rfl⟩,funext fun v => Prod.ext (hu' v) ((iteNeRightIff h3 v).trans (ite_self _).symm)⟩
include hb in
/-- 反证，把val化为和 -/
theorem catEqLog (h0: ∃ u,N.c u ≠ 0) (w:N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a+if b a then φ.g S*Real.log (Fintype.card M) else 0:= by
  have hb' (x:V → N.X) (hx:N.evalEqSum x ≠ 0) (v:V):b (x v) = b (x o):= by
    obtain ⟨u,rfl⟩:= zE29 hx
    exact hb u v
  have h1:= log40 (b:= fun _ => b) (o:= o) (S:= S) (m₀:= m₀) φ (valNeZero31 h0) hb'
    fun v a => if v = o then w a else 0
  refine Eq.trans (le_antisymm ?_ ?_) (h1.trans ?_)
  · obtain ⟨u,hu⟩:= h0
    refine sSupBd16 φ (fun _ a => a) (fun v (a:N.X × M) => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => catE ho m₀ hb x hx) (fun x hx => by_contra fun hNeA => hx ?_)
      (valNeZero31 ⟨⟨(u,m₀), .inr rfl⟩,hu⟩) fun _ _ => le_rfl
    obtain ⟨p,rfl⟩:= zE29 hNeA
    exact fun v hvAux _ => ite_eq_right hvAux
  · refine φ.sSupBd2 (fun v a => (a.1,if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
      (valNeZero139 (valNeZero31 h0)) fun _ _ => le_rfl
    rw [catE ho m₀ hb _ fun v hvAux hm => ite_eq_left ⟨hvAux,hm⟩]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun hNeA => ?_)
    have h2:= hb' _ hNeA
    by_cases hm:b (x o).1
    · rw [ite_eq_left hm,ite_eq_left hm]
      exact hqEq (forall₂_congr fun u hu => forall₂_congr fun v hvAux => by simp [hu,hvAux])
    · rw [ite_eq_right hm,ite_eq_right hm]
      exact hqEq (forall_congr' fun v => by simp [h2 v,hm])
  · congr 1
    funext v a
    by_cases hvAux:v = o <;> simp [hvAux]
end cat
end InjCat
end APF.FlatR.ArbitraryCat
end
end

/- P.M68316 -/
section
open Finset
noncomputable section
namespace APF.FlatR.HsNeIffTh
open ArbitraryCat
variable {V:Type} [Fintype V] [DecidableEq V] (φ:GNonnegNonneg V)
section iteNeRightIff_2
variable {X Y:V → Type} [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
/-- 逐点，比较sSup2在S和T处 -/
theorem sSupBd10 {S T:(∀ v,X v) → ℚ} (d: ∀ v,X v → ℕ) (e:ℕ) (hT: ∀ x,T x ≠ 0 → e ≤ ∑ v,d v (x v))
    (hS: ∀ x,S x = if ∑ v,d v (x v) = e then T x else 0) (h0:S ≠ 0) (wt: ∀ v,X v → ℝ) :
    φ.sSup2 S wt ≤ φ.sSup2 T wt:= by
  classical
  refine φ.sSupBd4 (A:= fun v a b => if a = b then Polynomial.X^d v a else 0) (e:= e)
    (polyIff2.2 fun x => ?_) h0 fun x z _ h => ?_
  · have himgAux:poly19 (fun v a b => if a = b then Polynomial.X^d v a else 0) T x =
        Polynomial.X^(∑ v,d v (x v))*Polynomial.C (T x):= by
      rw [poly19,sum_eq_single x (fun z _ hz => ?_) (by simp)]
      · simp [prod_pow_eq_pow_sum]
      · obtain ⟨v,hvAux⟩:= Function.ne_iff.1 hz
        rw [prod_eq_zero (mem_univ v) (by simp [hvAux.symm]),zero_mul]
    rw [himgAux,hS]
    rcases eq_or_ne (T x) 0 with hx | hx
    · exact ⟨0,by simp [hx],by simp [hx]⟩
    obtain ⟨k,hk⟩:= Nat.exists_eq_add_of_le (hT x hx)
    refine ⟨Polynomial.X^k*Polynomial.C (T x),by rw [hk,pow_add,mul_assoc], ?_⟩
    rcases k with _ | k <;> simp [hk]
  · rw [show x = z from funext fun v => (ite_ne_right_iff.1 (h v)).1]
/-- 线性组合比较φ.sSup2的取值 -/
theorem sSupLeB {Λ:V → Type} [∀ v,Fintype (Λ v)] {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ}
    (c: ∀ v,X v → Λ v) (c': ∀ v,Y v → Λ v) (β β': ∀ v,Λ v → ℝ) (h0:S ≠ 0)
    (h: ∀ n τ,zRange c S n τ ≠ 0 → zRange c' T n τ ≠ 0 ∧
      φ.val (zRange c S n τ)+gNonneg β τ ≤ φ.val (zRange c' T n τ)+gNonneg β' τ) :
    (φ.sSup2 S fun v a => β v (c v a)) ≤ φ.sSup2 T fun v a => β' v (c' v a):= by
  refine aLeB8 (C:= φ.G * ∑ v,(Fintype.card (Λ v):ℝ)) (n:= 1) fun m _ => ?_
  obtain ⟨τ,hτ,htop⟩:= φ.coeffNe c β h0 m
  rw [mul_one,mul_assoc]
  linarith [(h m τ hτ).2,φ.addLeSup c' β' T m τ (h m τ hτ).1]
/-- 归纳得φ.val (a^k•T)=φ.val T-k -/
theorem powEqSub {a:ℚ} (ha:a ≠ 0) (h: ∀ T:(∀ v,X v) → ℚ,T ≠ 0 → φ.val (a • T) = φ.val T-1)
    {T:(∀ v,X v) → ℚ} (h0:T ≠ 0) (k:ℕ):φ.val (a^k • T) = φ.val T-k:= by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_smul,h _ (smul_ne_zero (pow_ne_zero k ha) h0),ih,Nat.cast_succ,sub_sub]
end iteNeRightIff_2
section maskA
variable {N N':InjCat V} (o:V)
/-- 将val值化为N.val φ o w+c -/
theorem add491 (h0: ∃ u,N.c u ≠ 0) (w:N.X → ℝ) (c:ℝ) :
    N.val φ o (fun a => w a+c) = N.val φ o w+c :=
  le_antisymm (InjCat.addBd90 φ o h0 fun _ => le_rfl)
    (le_sub_iff_add_le.1 ((InjCat.addBd90 φ o h0 (c:= -c) fun _ => by simp).trans_eq (sub_eq_add_neg _ _).symm))
section unit
variable {o} {M:Type} [Fintype M] {S:Finset V} (ho:o ∈ S) (m₀:M)
omit [Fintype V] [Fintype M] in
include ho in
/-- 逐点证函数为单射 -/
theorem injGt19 (N:InjCat V) :
    Function.Injective fun (p:N.U × M) (v:V) => (N.l p.1 v,if v ∈ S then p.2 else m₀):= fun p q h =>
  Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v)))
    (by simpa [ho] using congrArg Prod.snd (congrFun h o))
/-- 由U和X构造injInjGt -/
def injInjGt (N:InjCat V):InjCat V where
  U:= N.U × M
  X:= N.X × M
  c p:= N.c p.1
  l p v:= (N.l p.1 v,if v ∈ S then p.2 else m₀)
  inj:= injGt19 ho m₀ N
/-- 按定义，把val化为和 -/
theorem log35 (h0: ∃ u,N.c u ≠ 0) (w:N.X → ℝ):(injInjGt ho m₀ N).val φ o (fun a => w a.1) =
    N.val φ o w+φ.g S*Real.log (Fintype.card M):= by
  classical
  refine Eq.trans ?_ ((InjCat.catEqLog (b:= fun _ => true) φ ho m₀ (fun _ _ => rfl) h0 w).trans
    (add491 φ o h0 w _))
  exact InjCat.evalEqC (N:= N.cat (fun _ => true) ho m₀) (N':= injInjGt ho m₀ N) φ o (fun p => ⟨p, .inl rfl⟩)
    (fun p => ⟨p.1,rfl⟩) (fun _ => rfl) (fun _ _ _ => Iff.rfl) (h0.elim fun u hu => ⟨(u,m₀),hu⟩) fun _ => rfl
end unit
open Classical in
/-- 推出N'.val φ o w'≤N.val φ o w -/
theorem mulIteLe (A:V → N'.X → N.X → ℤ) (k:N'.U → N.U → ℤ)
    (hA: ∀ u x, ∏ v,A v (x v) (N.l u v) = ∑ u',if x = N'.l u' then k u' u else 0)
    (hc: ∀ u',N'.c u' = ∑ u,k u' u*N.c u) (h0: ∃ u,N'.c u ≠ 0) {w':N'.X → ℝ} {w:N.X → ℝ}
    (hw: ∀ u' u,k u' u ≠ 0 → w' (N'.l u' o) ≤ w (N.l u o)):N'.val φ o w' ≤ N.val φ o w:= by
  refine φ.sSupBd A (fun x => ?_) (InjCat.valNeZero31 h0) fun x z hz hx => ?_
  · have h1:applyMaps (fun v a b => (A v a b:ℚ)) N.evalEqSum x = ∑ u,(∏ v,(A v (x v) (N.l u v):ℚ))*N.c u:= by
      simp only [applyMaps,InjCat.evalEqSum,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      simp only [sum_ite_eq',mem_univ,ite_true]
    simp only [h1, ← Int.cast_prod,hA,Int.cast_sum,Int.cast_ite,Int.cast_zero,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u' _ => ?_
    split_ifs <;> simp [hc]
  · obtain ⟨u,rfl⟩:= InjCat.zE29 hz
    obtain ⟨u', -, hu'⟩:= exists_ne_zero_of_sum_ne_zero (hA u x ▸ prod_ne_zero_iff.2 fun v _ => hx v)
    obtain ⟨rfl,hk⟩:= ite_ne_right_iff.1 hu'
    simpa using hw u' u hk
end maskA
end APF.FlatR.HsNeIffTh
end
end

/- P.M31701 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {V A:Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v,Fintype (X v)]
  [∀ v,Fintype (Y v)] [∀ v,Fintype (Z v)]
namespace SumNeZeroIff
/-- 由单调性证清分母得a≤b -/
theorem aLeB5 {a b C:ℝ} (h: ∀ n:ℕ,n*a ≤ n*b+C*Real.log (n+1)):a ≤ b:= by
  have h1:Tendsto (fun n:ℕ => Real.log ((n:ℝ)+1)/n) atTop (𝓝 0):= by
    have h2:= (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
    refine h2.congr fun n => ?_
    simp
  have h3:Tendsto (fun n:ℕ => b+C*(Real.log ((n:ℝ)+1)/n)) atTop (𝓝 (b+C*0)) :=
    tendsto_const_nhds.add (h1.const_mul C)
  rw [mul_zero,add_zero] at h3
  refine ge_of_tendsto h3 ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hn':(0:ℝ) < n:= Nat.cast_pos.2 hn
  refine le_of_mul_le_mul_left ((h n).trans_eq ?_) hn'
  field_simp
/-- 逐项，把和式化为基数和 -/
theorem sum120 {ι:Type} [Fintype ι] [DecidableEq A] (w:A → ℝ) (a:ι → A) :
    ∑ i,w (a i) = ∑ l,w l*(#{i | a i = l}:ℕ):= by
  rw [← sum_fiberwise univ a]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl (g:= fun _ => w l) fun i hi => by rw [(mem_filter.1 hi).2],sum_const,nsmul_eq_mul,mul_comm]
/-- 要求核对open与τ l相等 -/
def IteNeRightIff {n:ℕ} (a:Fin n → A) (τ:A → ℕ):Prop:= open Classical in ∀ l, #{i | a i = l} = τ l
omit [DecidableEq V] [∀ v,Fintype (X v)] in
/-- 把zRange化为open -/
theorem unfoldGt (T:(∀ v,X v) → ℚ) (n:ℕ) (τ: ∀ v,X v → ℕ) (z: ∀ v,Fin n → X v) :
    zRange (fun _ a => a) T n τ z = open Classical in if ∀ v,IteNeRightIff (z v) (τ v) then tensPow n T z else 0:= by
  unfold zRange IteNeRightIff
  congr
/-- 逐项得∑i,w (a i)=∑l,w l*τ l -/
theorem IteNeRightIff.suppEqHt {n:ℕ} {a:Fin n → A} {τ:A → ℕ} (h:IteNeRightIff a τ) (w:A → ℝ) :
    ∑ i,w (a i) = ∑ l,w l*τ l:= by
  classical
  rw [sum120]
  exact sum_congr rfl fun l _ => by rw [← h l]
omit [DecidableEq V] [∀ v,Fintype (X v)] in
/-- 由unfoldGt推得valNeZero40 -/
theorem valNeZero40 {T:(∀ v,X v) → ℚ} {n:ℕ} {τ: ∀ v,X v → ℕ} {z: ∀ v,Fin n → X v}
    (h:zRange (fun _ a => a) T n τ z ≠ 0):(∀ v,IteNeRightIff (z v) (τ v)) ∧ ∀ i,T (fun v => z v i) ≠ 0:= by
  classical
  rw [unfoldGt] at h
  obtain ⟨h1,h2⟩:= ite_ne_right_iff.1 h
  exact ⟨h1,fun i => prod_ne_zero_iff.1 h2 i (mem_univ i)⟩
omit [DecidableEq V] in
/-- 将二重和化为gNonneg wt τ -/
theorem sum133 {T:(∀ v,X v) → ℚ} {n:ℕ} {τ: ∀ v,X v → ℕ} {z: ∀ v,Fin n → X v}
    (h:zRange (fun _ a => a) T n τ z ≠ 0) (wt: ∀ v,X v → ℝ): ∑ v, ∑ i,wt v (z v i) = gNonneg wt τ :=
  sum_congr rfl fun v _ => ((valNeZero40 h).1 v).suppEqHt (wt v)
/-- 由open构造evRange -/
def evRange (T:(∀ v,X v) → ℚ) (wt: ∀ v,X v → ℝ) (n:ℕ) (c:V → ℝ) (z: ∀ v,Fin n → X v):ℚ :=
  open Classical in
  if ∀ v, ∑ i,wt v (z v i) = c v then tensPow n T z else 0
omit [(v:V) → Fintype (X v)] in
/-- 分类得RatTens S T -/
theorem prodOneMul {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (p: ∀ v,X v → Prop)
    (g: ∀ v,X v → Y v) (h1: ∀ x,(∀ v,p v (x v)) → S x = T fun v => g v (x v))
    (h0: ∀ x,S x ≠ 0 → ∀ v,p v (x v)):RatTens S T:= by
  classical
  refine RatTens.midFldGt (fun v a => if p v a then 1 else 0) g fun x => ?_
  rw [Fintype.prod_boole]
  split_ifs with h
  · rw [one_mul,h1 x h]
  · rw [zero_mul]
    exact not_not.1 fun hx => h (h0 x hx)
end SumNeZeroIff
open SumNeZeroIff
namespace GNonnegNonneg
variable (φ:GNonnegNonneg V)
/-- 改写得φ.sSup2 T wt≤b -/
theorem sSupLeB {T:(∀ v,X v) → ℚ} (h0:T ≠ 0) (wt: ∀ v,X v → ℝ) {b:ℝ}
    (h: ∀ n τ,zRange (fun _ a => a) T n τ ≠ 0 → φ.val (zRange (fun _ a => a) T n τ)+gNonneg wt τ ≤ n*b) :
    φ.sSup2 T wt ≤ b:= by
  obtain ⟨τ,hτ, -⟩:= φ.coeffNe (fun _ a => a) wt h0 1
  refine csSup_le ⟨_,1,τ,one_pos,hτ,rfl⟩ ?_
  rintro _ ⟨n,σ,hn,hσ,rfl⟩
  rw [div_le_iff₀ (Nat.cast_pos.2 hn),mul_comm]
  exact h n σ hσ
/-- 用φ.sSup2 T wt控制φ.sSup2 -/
theorem sSupBd9 {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (hS:S ≠ 0) (p: ∀ v,X v → Prop) (g: ∀ v,X v → Y v)
    (h1: ∀ x,(∀ v,p v (x v)) → S x = T fun v => g v (x v)) (h0: ∀ x,S x ≠ 0 → ∀ v,p v (x v))
    (wt: ∀ v,Y v → ℝ):φ.sSup2 S (fun v a => wt v (g v a)) ≤ φ.sSup2 T wt:= by
  classical
  refine φ.sSupBd (fun v a b => if b = g v a then (if p v a then 1 else 0) else 0) (fun x => ?_) hS ?_
  · have:= prod8 (fun v a => if p v a then (1:ℚ) else 0) g T x
    rw [Fintype.prod_boole] at this
    push_cast
    refine Eq.trans ?_ this.symm
    split_ifs with h
    · rw [one_mul,h1 x h]
    · rw [zero_mul]
      exact not_not.1 fun hx => h (h0 x hx)
  · intro x z _ hz
    exact (sum_congr rfl fun v _ => by rw [(ite_ne_right_iff.1 (hz v)).1]).le
/-- 化简得φ.val R+w≤n*φ.sSup2 T wt -/
theorem addLeSup2 {T:(∀ v,X v) → ℚ} (hT:T ≠ 0) (wt: ∀ v,X v → ℝ) {n:ℕ} {R:(∀ v,Z v) → ℚ} (hR:R ≠ 0)
    (p: ∀ v,Z v → Prop) (g: ∀ v,Z v → Fin n → X v)
    (h1: ∀ z,(∀ v,p v (z v)) → R z = tensPow n T fun v => g v (z v)) (h0: ∀ z,R z ≠ 0 → ∀ v,p v (z v)) {w:ℝ}
    (hw: ∀ z,R z ≠ 0 → w ≤ ∑ v, ∑ i,wt v (g v (z v) i)):φ.val R+w ≤ n*φ.sSup2 T wt:= by
  have h2:= φ.sSupBd9 hR p g h1 h0 fun v a => ∑ i,wt v (a i)
  have h3:= φ.sSupBd3 hR (wt:= 0) (maxAbsoluteValue:= fun v a => ∑ i,wt v (g v a i)) (c:= -w) fun z hz => by
    simpa using hw z hz
  rw [φ.sSupE2 hR] at h3
  rw [φ.sSupE3 hT] at h2
  linarith
/-- 以乘n的积约束和式 -/
theorem sumLeSup {T:(∀ v,X v) → ℚ} (hT:T ≠ 0) (wt: ∀ v,X v → ℝ) {n:ℕ} {c:V → ℝ} (h:evRange T wt n c ≠ 0) :
    φ.val (evRange T wt n c) + ∑ v,c v ≤ n*φ.sSup2 T wt :=
  φ.addLeSup2 hT wt h (fun v a => ∑ i,wt v (a i) = c v) (fun _ a => a) (fun _ hz => ite_eq_left hz)
    (fun _ hz => (ite_ne_right_iff.1 hz).1)
    fun _ hz => (sum_congr rfl fun v _ => (ite_ne_right_iff.1 hz).1 v).ge
end GNonnegNonneg
end APF.FlatR
end
end

/- P.M75602 -/
section
open Finset
noncomputable section
namespace APF.FlatR
variable {V:Type} {X:V → Type} [Fintype V] [DecidableEq V]
/-- 用有限和定义rat2 -/
def rat2 {M:Type} [Fintype M] [DecidableEq M] (S:Finset V) (m₀:M) (T:M → (∀ v,X v) → ℚ)
    (z: ∀ v,X v × M):ℚ :=
  ∑ m,if (∀ u ∈ S,(z u).2 = m) ∧ (∀ u ∉ S,(z u).2 = m₀) then T m fun v => (z v).1 else 0
/-- 按条件分段定义ratA -/
def ratA {M:Type} [DecidableEq M] (S:Finset V) (q:V) (c: ∀ v,X v → M) (T:(∀ v,X v) → ℚ)
    (z: ∀ v,X v × M):ℚ :=
  if ∀ u ∈ S,c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0
end APF.FlatR
end
end

/- P.M85290 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.SumNeZeroIff
variable {V M P:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [Fintype M]
  [DecidableEq M] {T:M → (∀ v,X v) → ℚ} {S:Finset V} {m₀:M}
omit [∀ v,Fintype (X v)] in
/-- 验证高斯模型的rat2 -/
theorem sumEqEqRightNotMem {u₀:V} (minimalPeriodA:u₀ ∈ S) (z: ∀ v,X v × M):rat2 S m₀ T z =
    if (∀ u ∈ S,(z u).2 = (z u₀).2) ∧ (∀ u ∉ S,(z u).2 = m₀) then T (z u₀).2 fun v => (z v).1 else 0 :=
  sum_eq_single _ (fun _ _ hm => ite_eq_right fun h => hm (h.1 u₀ minimalPeriodA).symm) fun h => (h (mem_univ _)).elim
omit [∀ v,Fintype (X v)] in
/-- 改写得rat2 S m₀ T≠0 -/
theorem valNeZero118 (hS:S.Nonempty) (hT:T m₀ ≠ 0):rat2 S m₀ T ≠ 0:= by
  obtain ⟨x,hx⟩:= Function.ne_iff.1 hT
  obtain ⟨u₀,minimalPeriodA⟩:= hS
  refine Function.ne_iff.2 ⟨fun v => (x v,m₀), ?_⟩
  rw [sumEqEqRightNotMem minimalPeriodA]
  exact ite_ne_right_iff.2 ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,hx⟩
omit [Fintype V] in
/-- 改写证S非空 -/
theorem nonempIffNeEmptyNe (F:TensVal P) (y:V → P) (hg:0 < F.g fun v:S => y v):S.Nonempty:= by
  refine nonempty_iff_ne_empty.2 fun h => hg.ne' ?_
  subst h
  rw [TensVal.g,F.const _ _ fun u => (notMem_empty _ u.2).elim,zero_div]
/-- 由open构造slice -/
def slice (T:M → (∀ v,X v) → ℚ) (w:M → ∀ v,X v → ℝ) (c:V → ℝ) {n:ℕ} (ω:Fin n → M)
    (x: ∀ v,Fin n → X v):ℚ :=
  open Classical in
  if ∀ v, ∑ i,w (ω i) v (x v i) = c v then ∏ i,T (ω i) fun v => x v i else 0
omit [Fintype M] in
/-- 选取e使ω (e p)=p.1 -/
theorem exEquivEqSubtype {n:ℕ} (ω:Fin n → M) {τ:M → ℕ} (h: ∀ m, #{i | ω i = m} = τ m) :
    ∃ e:(Σ m,Fin (τ m)) ≃ Fin n, ∀ p,ω (e p) = p.1:= by
  have e m:Fin (τ m) ≃ {i // ω i = m}:= (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype,h])).symm
  exact ⟨(Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv ω),fun p => (e p.1 p.2).2⟩
/-- 用prod_congr推出RatTens -/
theorem intGtSlice (w:M → ∀ v,X v → ℝ) {n:ℕ} (ω:Fin n → M) {τ:M → ℕ} (h: ∀ m, #{i | ω i = m} = τ m)
    (σ:M → ∀ v,X v → ℕ):RatTens (intA fun m => zRange (fun _ a => a) (T m) (τ m) (σ m))
      (slice T w (fun v => ∑ m, ∑ l,w m v l*σ m v l) ω):= by
  obtain ⟨e,he⟩:= exEquivEqSubtype ω h
  refine prodOneMul (fun v a => ∀ m,IteNeRightIff (a m) (σ m v)) (fun _ a i => a (e.symm i).1 (e.symm i).2)
    (fun z hz => ?_) fun z hz v m => (valNeZero40 (prod_ne_zero_iff.1 hz m (mem_univ m))).1 v
  rw [slice,ite_eq_left fun v => ?_, ← e.prod_comp,Fintype.prod_sigma]
  · refine prod_congr rfl fun m _ => ?_
    refine (unfoldGt ..).trans ((ite_eq_left fun v => hz v m).trans ?_)
    exact prod_congr rfl fun j _ => by rw [he,e.symm_apply_apply]
  · rw [← e.sum_comp,Fintype.sum_sigma]
    refine sum_congr rfl fun m _ => ?_
    rw [← (hz v m).suppEqHt]
    exact sum_congr rfl fun j _ => by rw [he,e.symm_apply_apply]
/-- 以乘n的积约束和式 -/
theorem sliceLeSup (φ:GNonnegNonneg V) (hS:S.Nonempty) (hT:T m₀ ≠ 0) (wt: ∀ v,X v × M → ℝ) (c:V → ℝ) {n:ℕ}
    {W:Type} [Fintype W] [DecidableEq W] (word:W → Fin n → M) (injectiveWord:Function.Injective word) (dim29:W)
    (h0:slice T (fun m v a => wt v (a,if v ∈ S then m else m₀)) c (word dim29) ≠ 0) :
    φ.val (rat2 S dim29 fun ω => slice T (fun m v a => wt v (a,if v ∈ S then m else m₀)) c (word ω)) + ∑ v,c v ≤
      n*φ.sSup2 (rat2 S m₀ T) wt:= by
  obtain ⟨u₀,minimalPeriodA⟩:= id hS
  have key (z: ∀ v,(Fin n → X v) × W) (hz:rat2 S dim29 (fun ω =>
      slice T (fun m v a => wt v (a,if v ∈ S then m else m₀)) c (word ω)) z ≠ 0) (v:V) :
      (v ∉ S → (z v).2 = dim29) ∧ ∑ i,wt v ((z v).1 i,if v ∈ S then word (z v).2 i else m₀) = c v:= by
    rw [sumEqEqRightNotMem minimalPeriodA] at hz
    obtain ⟨⟨h1,h2⟩,h3⟩:= ite_ne_right_iff.1 hz
    refine ⟨h2 v,Eq.trans (sum_congr rfl fun i _ => ?_) ((ite_ne_right_iff.1 h3).1 v)⟩
    exact congrArg (fun m => wt v ((z v).1 i,m)) (ite_congr rfl (fun hvAux => by rw [h1 v hvAux]) fun _ => rfl)
  refine φ.addLeSup2 (Z:= fun v => (Fin n → X v) × W) (valNeZero118 hS hT) wt
    (valNeZero118 (m₀:= dim29) hS (by exact h0))
    (fun v a => (v ∉ S → a.2 = dim29) ∧ ∑ i,wt v (a.1 i,if v ∈ S then word a.2 i else m₀) = c v)
    (fun v a i => (a.1 i,if v ∈ S then word a.2 i else m₀)) (fun z hz => ?_) key
    fun z hz => (sum_congr rfl fun v _ => (key z hz v).2).ge
  simp only [tensPow,sumEqEqRightNotMem minimalPeriodA,minimalPeriodA,ite_true]
  by_cases h: ∀ u ∈ S,(z u).2 = (z u₀).2
  · rw [ite_eq_left ⟨h,fun u hu => (hz u).1 hu⟩,slice,ite_eq_left fun v => ?_]
    · exact prod_congr rfl fun i _ => (ite_eq_left
        ⟨fun u hu => by rw [ite_eq_left hu,h u hu],fun u hu => ite_eq_right hu⟩).symm
    · refine Eq.trans (sum_congr rfl fun i _ => ?_) (hz v).2
      exact congrArg (fun m => wt v ((z v).1 i,m)) (ite_congr rfl (fun hvAux => by rw [h v hvAux]) fun _ => rfl)
  · rw [ite_eq_right fun h' => h h'.1]
    simp only [not_forall] at h
    obtain ⟨u,hu,h⟩:= h
    obtain ⟨i,hi⟩:= Function.ne_iff.1 (injectiveWord.ne h)
    exact (prod_eq_zero (mem_univ i) (ite_eq_right fun h' => hi ((ite_eq_left hu).symm.trans (h'.1 u hu)))).symm
/-- 逐项时用基数控制和式 -/
theorem eNNRealLeSum_2 (E:M → ℝ) (n:ℕ) {B:ℝ} (hB:0 ≤ B)
    (h: ∀ dim29:Fin n → M, #{ω:Fin n → M | ∀ m, #{i | ω i = m} = #{i | dim29 i = m}} * ∏ i,E (dim29 i) ≤ B) :
    (∑ m,E m)^n ≤ (n+1)^Fintype.card M*B:= by
  let ty (ω:Fin n → M) (m:M):Fin (n+1) :=
    ⟨#{i | ω i = m},Nat.lt_succ_of_le ((card_filter_le ..).trans (card_fin n).le)⟩
  have hE (ω:Fin n → M): ∏ i,E (ω i) = ∏ m,E m^(ty ω m:ℕ):= by
    rw [← prod_fiberwise univ ω]
    refine prod_congr rfl fun m _ => ?_
    rw [prod_congr rfl (g:= fun _ => E m) fun i hi => by rw [(mem_filter.1 hi).2],prod_const]
  rw [← Fin.prod_const,Fintype.prod_sum, ← sum_fiberwise univ ty]
  refine (sum_le_card_nsmul _ _ B fun t _ => ?_).trans (by simp)
  rcases ({ω | ty ω = t}:Finset (Fin n → M)).eq_empty_or_nonempty with ht | ⟨dim29,ht⟩
  · rwa [ht,sum_empty]
  · obtain rfl:= (mem_filter.1 ht).2
    rw [sum_congr rfl (g:= fun _ => ∏ i,E (dim29 i)) fun ω hω => by rw [hE,hE,(mem_filter.1 hω).2],sum_const,
      nsmul_eq_mul]
    refine le_of_eq_of_le ?_ (h dim29)
    simp only [ty,funext_iff,Fin.mk.injEq]
variable (F:TensVal P)
/-- 逐项比较两侧和式 -/
theorem polyNonneg2 (y:V → P) (hS:S.Nonempty) (hT: ∀ m,T m ≠ 0) (wt: ∀ v,X v × M → ℝ) {n:ℕ} (dim29:Fin n → M) :
    ∑ i,(polyNonneg F y).sSup2 (T (dim29 i)) (fun v a => wt v (a,if v ∈ S then dim29 i else m₀))+(F.g fun v:S => y v) *
      Real.log #{ω:Fin n → M | ∀ m, #{i | ω i = m} = #{i | dim29 i = m}} ≤ n*(polyNonneg F y).sSup2 (rat2 S m₀ T) wt +
        F.g y*(∑ v,(Fintype.card (X v):ℝ))*Fintype.card M*Real.log (n+1):= by
  set w:M → ∀ v,X v → ℝ:= fun m v a => wt v (a,if v ∈ S then m else m₀)
  set τ:M → ℕ:= fun m => #{i | dim29 i = m}
  choose σ hσ htop using fun m => (polyNonneg F y).coeffNe (fun _ a => a) (w m) (hT m) (τ m)
  set c:V → ℝ:= fun v => ∑ m, ∑ l,w m v l*σ m v l
  have hres (ω:{ω:Fin n → M // ∀ m, #{i | ω i = m} = τ m}):= intGtSlice (T:= T) w ω.1 ω.2 σ
  have hNeA (ω:{ω:Fin n → M // ∀ m, #{i | ω i = m} = τ m}):= (hres ω).lamNeZero (intNeZero hσ)
  have h1:= F.differentialEqEval (fun ω:{ω:Fin n → M // ∀ m, #{i | ω i = m} = τ m} => slice T w c ω.1) y S hS
    (fun ω => ⟨hNeA ω,(F.intA _ hσ y).ge.trans (F.rkBd (hres ω) y)⟩) ⟨dim29,fun _ => rfl⟩
  have h2:= sliceLeSup (polyNonneg F y) hS (hT m₀) wt c
    (Subtype.val:{ω:Fin n → M // ∀ m, #{i | ω i = m} = τ m} → _) Subtype.val_injective ⟨dim29,fun _ => rfl⟩
    (hNeA _)
  have h3: ∑ i,(polyNonneg F y).sSup2 (T (dim29 i)) (w (dim29 i)) ≤
      ∑ m,(F.val (labT (zRange (fun _ a => a) (T m) (τ m) (σ m)) y)+gNonneg (w m) (σ m) +
        F.g y*(∑ v,(Fintype.card (X v):ℝ))*Real.log (n+1)):= by
    rw [sum120 (fun m => (polyNonneg F y).sSup2 (T m) (w m)) dim29]
    refine sum_le_sum fun m _ => (mul_comm ..).trans_le ((htop m).trans ?_)
    have hτ:(τ m:ℝ) ≤ n:= Nat.cast_le.2 ((card_filter_le ..).trans (card_fin n).le)
    have hg:= F.valNonneg17 y
    rw [polyNonnegEqPoly,polyGNonnegE,mul_assoc (F.g y)]
    gcongr
  have h4: ∑ m,gNonneg (w m) (σ m) = ∑ v,c v:= sum_comm
  rw [Fintype.card_subtype] at h1
  rw [sum_add_distrib,sum_add_distrib,h4,sum_const,card_univ,nsmul_eq_mul] at h3
  have h5:= add_le_add h1 (le_refl (∑ v,c v)) |>.trans h2
  linarith
/-- 用sSup2控制指数 -/
theorem logLeSup (y:V → P) (hT: ∀ m,T m ≠ 0) (hg:0 < F.g fun v:S => y v) (wt: ∀ v,X v × M → ℝ) :
    (F.g fun v:S => y v)*Real.log (∑ m,Real.exp
      ((polyNonneg F y).sSup2 (T m) (fun v a => wt v (a,if v ∈ S then m else m₀))/F.g fun v:S => y v)) ≤
      (polyNonneg F y).sSup2 (rat2 S m₀ T) wt:= by
  have place30:= fun n => polyNonneg2 (m₀:= m₀) (n:= n) F y (nonempIffNeEmptyNe F y hg) hT wt
  set g:= F.g fun v:S => y v
  set γ:M → ℝ:= fun m => (polyNonneg F y).sSup2 (T m) fun v a => wt v (a,if v ∈ S then m else m₀)
  set Γ:= (polyNonneg F y).sSup2 (rat2 S m₀ T) wt
  set C:= F.g y*(∑ v,(Fintype.card (X v):ℝ))*Fintype.card M
  refine aLeB5 (C:= C+g*Fintype.card M) fun n => ?_
  have h1:= eNNRealLeSum_2 (fun m => Real.exp (γ m/g)) n (Real.exp_pos ((n*Γ+C*Real.log (n+1))/g)).le
    fun dim29 => by
      have hpos:(0:ℝ) < #{ω:Fin n → M | ∀ m, #{i | ω i = m} = #{i | dim29 i = m}} :=
        Nat.cast_pos.2 (card_pos.2 ⟨dim29,mem_filter.2 ⟨mem_univ _,fun _ => rfl⟩⟩)
      rw [← Real.exp_log hpos, ← Real.exp_sum, ← Real.exp_add,Real.exp_le_exp, ← sum_div,le_div_iff₀ hg,add_mul,
        div_mul_cancel₀ _ hg.ne']
      linarith [place30 n dim29]
  have hsum:0 < ∑ m,Real.exp (γ m/g):= sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀,mem_univ _⟩
  have h2:= mul_le_mul_of_nonneg_left (Real.log_le_log (pow_pos hsum n) h1) hg.le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_pow,Real.log_exp,mul_add,
    mul_div_cancel₀ _ hg.ne'] at h2
  linarith
end APF.FlatR.SumNeZeroIff
end
end

/- P.M57553 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.SumNeZeroIff
variable {V M P:Type} {X:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [Fintype M]
  [DecidableEq M] {T:(∀ v,X v) → ℚ} {S:Finset V} {c: ∀ v,X v → M}
/-- 逐点得RatTens T (ratA S q c T) -/
theorem sumEqUniv (hS:S.Nonempty) (hc: ∀ x,T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S,c u (x u) = c v (x v)) (q:V) :
    RatTens T (ratA S q c T):= by
  obtain ⟨u₀,minimalPeriodA⟩:= hS
  let G:M → (∀ v,X v) → ℚ:= fun m x => if ∀ u ∈ S,c u (x u) = m then T x else 0
  have h:T = fun x => ∑ m,1*G m x:= by
    funext x
    rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => ?_) fun h => (h (mem_univ _)).elim,one_mul]
    · by_cases hx:T x = 0
      · simp only [G,hx,ite_self]
      · exact (ite_eq_left fun u hu => hc _ hx u hu u₀ minimalPeriodA).symm
    · rw [one_mul]
      exact ite_eq_right fun h => hm (h u₀ minimalPeriodA).symm
  have h':RatTens T (comap2 q G):= h ▸ RatTens.sumGt2 q (fun _ _ => 1) G
  exact h'
omit [∀ v,Fintype (X v)] [Fintype M] in
/-- 化简证tensPow与ratA换序 -/
theorem prodZeroIffGt (q:V) (n:ℕ) (z: ∀ v,Fin n → X v × M):tensPow n (ratA S q c T) z =
    ratA S q (fun v a i => c v (a i)) (tensPow n T) fun v => (fun i => (z v i).1,fun i => (z v i).2):= by
  simp only [ratA,tensPow,Fintype.prod_ite_zero,funext_iff]
  exact ite_congr (propext ⟨fun h u hu i => h i u hu,fun h i u hu => h u hu i⟩) (fun _ => rfl) fun _ => rfl
omit [DecidableEq V] [∀ v,Fintype (X v)] [Fintype V] [Fintype M] [DecidableEq M] in
/-- 把c u (x u i)化为c v (x v i) -/
theorem prodNeZeroIffUnivMem (hc: ∀ x,T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S,c u (x u) = c v (x v)) {n:ℕ} {x: ∀ v,Fin n → X v}
    (hx:tensPow n T x ≠ 0): ∀ u ∈ S, ∀ v ∈ S,(fun i => c u (x u i)) = fun i => c v (x v i) :=
  fun u hu v hvAux => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v hvAux
variable (F:TensVal P)
/-- 用基数控制sSup2 -/
theorem sSupBd6 (h0:T ≠ 0) (y:V → P) (wt: ∀ v,X v → ℝ) (hS:S.Nonempty)
    (hc: ∀ x,T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S,c u (x u) = c v (x v)) (q:V) :
    (polyNonneg F y).sSup2 (ratA S q c T) (fun v a => wt v a.1) ≤ (polyNonneg F y).sSup2 T wt +
      ((F.g fun v:(insert q S:Finset V) => y v)-F.g fun v:S => y v)*Real.log (Fintype.card M):= by
  refine GNonnegNonneg.sSupLeB _ ((sumEqUniv hS hc q).lamNeZero h0) _ fun n τ hτ => ?_
  set b:V → ℝ:= fun v => ∑ a:X v × M,wt v a.1*τ v a
  have hres:RatTens (zRange (fun _ a => a) (ratA S q c T) n τ)
      (ratA S q (fun v a i => c v (a i)) (evRange T wt n b)):= by
    refine prodOneMul (fun v a => IteNeRightIff a (τ v)) (fun _ a => (fun i => (a i).1,fun i => (a i).2))
      (fun z hz => ?_) fun z hz => (valNeZero40 hz).1
    have hz': ∀ v, ∑ i,wt v (z v i).1 = b v:= fun v => (hz v).suppEqHt fun a => wt v a.1
    rw [unfoldGt,ite_eq_left hz,prodZeroIffGt]
    simp only [ratA,evRange,hz',implies_true,ite_true]
  have hCutEqMin:evRange T wt n b ≠ 0:= fun h1 => hres.lamNeZero hτ (by
    funext z
    simp only [h1,ratA,Pi.zero_apply,ite_self])
  have h1:= (polyNonneg F y).sumLeSup h0 wt hCutEqMin
  have h2:= (F.rkBd hres y).trans (F.polyBd (evRange T wt n b) y S hS (fun v a i => c v (a i))
    (fun x hx => prodNeZeroIffUnivMem hc (ite_ne_right_iff.1 hx).2) q)
  have h3:gNonneg (fun v (a:X v × M) => wt v a.1) τ = ∑ v,b v:= rfl
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at h2
  simp only [polyNonnegEqPoly] at h1 ⊢
  linarith
end APF.FlatR.SumNeZeroIff
end
end

/- P.M40509 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.SumNeZeroIff
variable {V P:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
  (F:TensVal P)
/-- 用sSup2控制和 -/
theorem sSupBd11 {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (y:V → P) (hS:S ≠ 0) (hT:T ≠ 0) (ws: ∀ v,X v → ℝ)
    (wt: ∀ v,Y v → ℝ):(polyNonneg F y).sSup2 S ws+(polyNonneg F y).sSup2 T wt ≤
      (polyNonneg F y).sSup2 (tensKron S T) (fun v a => ws v a.1+wt v a.2):= by
  refine aLeB5
    (C:= F.g y * ∑ v,(Fintype.card (X v):ℝ)+F.g y * ∑ v,(Fintype.card (Y v):ℝ)) fun n => ?_
  obtain ⟨σ,hσ,h1⟩:= (polyNonneg F y).coeffNe (fun _ a => a) ws hS n
  obtain ⟨τ,hτ,h2⟩:= (polyNonneg F y).coeffNe (fun _ a => a) wt hT n
  have h3:= (polyNonneg F y).addLeSup2 (valNeZero9 hS hT) (fun v a => ws v a.1+wt v a.2) (valNeZero9 hσ hτ)
    (fun v a => IteNeRightIff a.1 (σ v) ∧ IteNeRightIff a.2 (τ v)) (fun _ a i => (a.1 i,a.2 i))
    (fun z hz => by
      simp only [tensKron,unfoldGt,tensPow]
      rw [ite_eq_left fun v => (hz v).1,ite_eq_left fun v => (hz v).2,prod_mul_distrib])
    (fun z hz v => ⟨(valNeZero40 (left_ne_zero_of_mul hz)).1 v,(valNeZero40 (right_ne_zero_of_mul hz)).1 v⟩)
    (w:= gNonneg ws σ+gNonneg wt τ) fun z hz => by
      rw [← sum133 (left_ne_zero_of_mul hz), ← sum133 (right_ne_zero_of_mul hz)]
      simp only [sum_add_distrib,le_refl]
  rw [polyNonnegEqPoly,F.mul _ _ y hσ hτ] at h3
  simp only [polyNonnegEqPoly,polyGNonnegE] at h1 h2
  linarith
omit [DecidableEq V] [∀ v,Fintype (X v)] in
/-- 证明zRange与数乘相容 -/
theorem pow32 (c:ℚ) (T:(∀ v,X v) → ℚ) (n:ℕ) (τ: ∀ v,X v → ℕ) :
    zRange (fun _ a => a) (c • T) n τ = c^n • zRange (fun _ a => a) T n τ:= by
  funext z
  simp only [unfoldGt,tensPow,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_fin,mul_ite,mul_zero]
/-- 改写估计sSup2的上界 -/
theorem sSupBd18 {c:ℚ} (hc:c ≠ 0) {T:(∀ v,X v) → ℚ} (hT:T ≠ 0) (y:V → P) (wt: ∀ v,X v → ℝ) :
    (polyNonneg F y).sSup2 T wt ≤ (polyNonneg F y).sSup2 (c • T) wt:= by
  refine (polyNonneg F y).sSupLeB hT wt fun n τ h => ?_
  have h1:= (polyNonneg F y).addLeSup (fun _ a => a) wt (c • T) n τ
    (by rw [pow32]; exact smul_ne_zero (pow_ne_zero n hc) h)
  rwa [pow32,polyNonnegEqPoly,F.smul (pow_ne_zero n hc)] at h1
/-- 化简证使映射与积相等 -/
theorem polyNeHom {ι:Type} [Fintype ι] (A:ι → Polynomial ℚ): ∃ (q:ℚ) (B:ι → Polynomial ℤ),
    q ≠ 0 ∧ ∀ i,(B i).map (Int.castRingHom ℚ) = Polynomial.C q*A i:= by
  classical
  choose b hb hb' using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i,(b i:ℚ),fun i => Polynomial.C (∏ j ∈ univ.erase i,b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i), ?_,fun i => ?_⟩
  · exact prod_ne_zero_iff.2 fun i _ => Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero (hb i))
  · have h:(IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i)).map (Int.castRingHom ℚ) =
        Polynomial.C (b i:ℚ)*A i:= by
      rw [Polynomial.C_mul',Int.cast_smul_eq_zsmul]
      exact hb' i
    rw [Polynomial.map_mul,h,Polynomial.map_C, ← mul_assoc, ← Polynomial.C_mul, ← prod_erase_mul _ _ (mem_univ i)]
    simp
/-- 化简估计sSup2的上界 -/
theorem sSupBd5 {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (y:V → P) (A: ∀ v,X v → Y v → Polynomial ℚ) (e:ℕ)
    (h:PolyCoeff A e S T) (h0:S ≠ 0) {ws: ∀ v,X v → ℝ} {wt: ∀ v,Y v → ℝ}
    (hw: ∀ (x: ∀ v,X v) (z: ∀ v,Y v),T z ≠ 0 → (∀ v,A v (x v) (z v) ≠ 0) → ∑ v,ws v (x v) ≤ ∑ v,wt v (z v)) :
    (polyNonneg F y).sSup2 S ws ≤ (polyNonneg F y).sSup2 T wt:= by
  obtain ⟨q,B,hq,hB⟩:= polyNeHom fun p:Σ v,X v × Y v => A p.1 p.2.1 p.2.2
  have hc:q^Fintype.card V ≠ 0:= pow_ne_zero _ hq
  refine (sSupBd18 F hc h0 y ws).trans ((polyNonneg F y).sSupBd4 (A:= fun v a b => B ⟨v,a,b⟩) (e:= e)
    (fun x i hi => ?_) (smul_ne_zero hc h0) fun x z hz hB' => hw x z hz fun v hvAux => hB' v ?_)
  · simp only [hB,prod_mul_distrib,prod_const,card_univ,mul_assoc, ← mul_sum, ← Polynomial.C_pow,
      Polynomial.coeff_C_mul,h x i hi,mul_ite,mul_zero,Pi.smul_apply,smul_eq_mul]
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hB,Polynomial.map_zero]
    simp [hvAux]
section push
variable {V':Type} [Fintype V'] [DecidableEq V'] (h:V → V') {T:(∀ v,X v) → ℚ}
omit [DecidableEq V] in
/-- 逐项证交换两重求和次序 -/
theorem pushEqSum3 {n:ℕ} (f:V → Fin n → ℝ): ∑ v', ∑ i, ∑ v with h v = v',f v i = ∑ v, ∑ i,f v i:= by
  rw [sum_comm,sum_comm (s:= (univ:Finset V))]
  exact sum_congr rfl fun i _ => sum_fiberwise univ h fun v => f v i
/-- 逐项时用和式控制sSup2 -/
theorem sSupBd13 (h0:T ≠ 0) (y:V' → P) (wt: ∀ v,X v → ℝ):(polyNonneg F (y ∘ h)).sSup2 T wt ≤
    (polyNonneg F y).sSup2 (push h T) (fun v' a => ∑ v with h v = v',wt v (a v)):= by
  refine (polyNonneg F (y ∘ h)).sSupLeB h0 wt fun n τ hτ => ?_
  rw [polyNonnegEqPoly, ← F.push' h, ← polyNonnegEqPoly]
  refine (polyNonneg F y).addLeSup2 (pushNeZero h0 h) _ (pushNeZero hτ h)
    (fun v' a => ∀ v,h v = v' → IteNeRightIff (a v) (τ v)) (fun _ a i v => a v i) (fun z hz => ?_) (fun z hz => ?_)
    fun z hz => ?_
  · simp only [push,unfoldGt,tensPow]
    rw [ite_eq_left fun v => hz (h v) v rfl]
  · rintro _ v rfl
    exact (valNeZero40 hz).1 v
  · rw [← sum133 hz wt, ← pushEqSum3 h]
    refine (sum_congr rfl fun v' _ => sum_congr rfl fun i _ => sum_congr rfl fun v hvAux => ?_).le
    rw [(mem_filter.1 hvAux).2]
/-- 逐项时用sSup2控制和式 -/
theorem sSupBd14 (h0:T ≠ 0) (y:V' → P) (wt: ∀ v,X v → ℝ) :
    (polyNonneg F y).sSup2 (push h T) (fun v' a => ∑ v with h v = v',wt v (a v)) ≤ (polyNonneg F (y ∘ h)).sSup2 T wt:= by
  refine (polyNonneg F y).sSupLeB (pushNeZero h0 h) _ fun n τ hτ => ?_
  set c:V → ℝ:= fun v => ∑ a: ∀ v,X v,wt v (a v)*τ (h v) a with hc
  have hres:RatTens (zRange (fun _ a => a) (push h T) n τ) (push h (evRange T wt n c)):= by
    refine prodOneMul (fun v' a => IteNeRightIff a (τ v')) (fun _ a v i => a i v) (fun z hz => ?_)
      fun z hz => (valNeZero40 hz).1
    simp only [push,unfoldGt,evRange,tensPow]
    rw [ite_eq_left hz,ite_eq_left fun v => (hz (h v)).suppEqHt fun a => wt v (a v)]
  have hCutEqMin:evRange T wt n c ≠ 0:= fun h1 => hres.lamNeZero hτ (by rw [h1]; rfl)
  have h1:= (polyNonneg F (y ∘ h)).sumLeSup h0 wt hCutEqMin
  have h2:= F.rkBd hres y
  have h3:gNonneg (fun v' (a: ∀ v,X v) => ∑ v with h v = v',wt v (a v)) τ = ∑ v,c v:= by
    rw [gNonneg, ← sum_fiberwise univ h c]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v hvAux => by simp only [hc,(mem_filter.1 hvAux).2]
  rw [F.push'] at h2
  simp only [polyNonnegEqPoly] at h1 ⊢
  linarith
end push
end APF.FlatR.SumNeZeroIff
end
end

/- P.M61536 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
open SumNeZeroIff
variable {V P:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v,Fintype (X v)] [∀ v,Fintype (Y v)]
section getDNone
variable (F:TensVal P)
/-- 双向比较，把sSup2化为和 -/
theorem sSup11 {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (y:V → P) (hS:S ≠ 0) (hT:T ≠ 0) (ws: ∀ v,X v → ℝ)
    (wt: ∀ v,Y v → ℝ):(polyNonneg F y).sSup2 (tensKron S T) (fun v a => ws v a.1+wt v a.2) =
      (polyNonneg F y).sSup2 S ws+(polyNonneg F y).sSup2 T wt :=
  le_antisymm ((polyNonneg F y).sSupBd12 hS hT ws wt) (sSupBd11 F y hS hT ws wt)
/-- 高斯模型中sSup2的上界 -/
theorem sSupBd5 {S:(∀ v,X v) → ℚ} {T:(∀ v,Y v) → ℚ} (y:V → P) (A: ∀ v,X v → Y v → Polynomial ℚ) (e:ℕ)
    (h:PolyCoeff A e S T)
    (h0:S ≠ 0) {ws: ∀ v,X v → ℝ} {wt: ∀ v,Y v → ℝ}
    (hw: ∀ (x: ∀ v,X v) (z: ∀ v,Y v),T z ≠ 0 → (∀ v,A v (x v) (z v) ≠ 0) → ∑ v,ws v (x v) ≤ ∑ v,wt v (z v)) :
    (polyNonneg F y).sSup2 S ws ≤ (polyNonneg F y).sSup2 T wt:= SumNeZeroIff.sSupBd5 F y A e h h0 hw
/-- 用sSup2控制指数 -/
theorem logLeSup {M:Type} [Fintype M] [DecidableEq M] (T:M → (∀ v,X v) → ℚ) (y:V → P) (S:Finset V)
    (hT: ∀ m,T m ≠ 0) (hg:0 < F.g fun v:S => y v) (m₀:M) (wt: ∀ v,X v × M → ℝ) :
    (F.g fun v:S => y v)*Real.log (∑ m,Real.exp
      ((polyNonneg F y).sSup2 (T m) (fun v a => wt v (a,if v ∈ S then m else m₀))/F.g fun v:S => y v)) ≤
      (polyNonneg F y).sSup2 (rat2 S m₀ T) wt:= SumNeZeroIff.logLeSup F y hT hg wt
/-- 双向比较，把和式化为sSup2 -/
theorem sSup4 {V':Type} [Fintype V'] [DecidableEq V'] (h:V → V') {T:(∀ v,X v) → ℚ} (h0:T ≠ 0)
    (y:V' → P) (wt: ∀ v,X v → ℝ) :
    (polyNonneg F y).sSup2 (push h T) (fun v' a => ∑ v with h v = v',wt v (a v)) = (polyNonneg F (y ∘ h)).sSup2 T wt :=
  le_antisymm (sSupBd14 F h h0 y wt) (sSupBd13 F h h0 y wt)
/-- 用对数控制sSup2 -/
theorem updateLeSup {T:(∀ v,X v) → ℚ} (h0:T ≠ 0) (y:V → P) (wt: ∀ v,X v → ℝ) (v:V) (q:P) (A:Finset (X v))
    (hA: ∀ x,T x ≠ 0 → x v ∈ A):(polyNonneg F (Function.update y v q)).sSup2 T wt ≤
      (polyNonneg F y).sSup2 T wt+Real.log A.card*F.d (y v) q:= by
  refine GNonnegNonneg.sSupLeB _ h0 wt fun n τ hτ => ?_
  have h1:= (polyNonneg F y).addLeSup (fun _ a => a) wt T n τ hτ
  have h2:= F.move (zRange (fun _ a => a) T n τ) y v q (Fintype.piFinset fun _ => A)
    fun x hx => Fintype.mem_piFinset.2 fun i => hA _ ((valNeZero40 hx).2 i)
  rw [Fintype.card_piFinset_const,Nat.cast_pow,Real.log_pow] at h2
  simp only [polyNonnegEqPoly] at h1 ⊢
  linarith
/-- 用基数控制sSup2 -/
theorem sSupBd6 {M:Type} [Fintype M] [DecidableEq M] {T:(∀ v,X v) → ℚ} (h0:T ≠ 0) (y:V → P)
    (wt: ∀ v,X v → ℝ) (S:Finset V) (hS:S.Nonempty) (c: ∀ v,X v → M)
    (hc: ∀ x,T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S,c u (x u) = c v (x v)) (q:V) :
    (polyNonneg F y).sSup2 (ratA S q c T) (fun v a => wt v a.1) ≤ (polyNonneg F y).sSup2 T wt +
      ((F.g fun v:(insert q S:Finset V) => y v)-F.g fun v:S => y v)*Real.log (Fintype.card M) :=
  SumNeZeroIff.sSupBd6 F h0 y wt hS hc q
end getDNone
section flat
variable (F:Flat)
/-- 构造ConvexOn所需见证 -/
theorem sSupGt {T:(∀ v,X v) → ℚ} (h0:T ≠ 0) :
    ConvexOn ℝ Set.univ fun p:(V → EuPl) × (∀ v,X v → ℝ) => (polyNonneg F.toTensVal p.1).sSup2 T p.2:= by
  refine ⟨convex_univ,fun p _ q _ a b ha hb hab => GNonnegNonneg.sSupLeB _ h0 _ fun n τ hτ => ?_⟩
  have hp:= mul_le_mul_of_nonneg_left ((polyNonneg F.toTensVal p.1).addLeSup (fun _ a => a) p.2 T n τ hτ) ha
  have hq:= mul_le_mul_of_nonneg_left ((polyNonneg F.toTensVal q.1).addLeSup (fun _ a => a) q.2 T n τ hτ) hb
  have h1:= (F.polyGt (zRange (fun _ a => a) T n τ)).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  have h2:gNonneg (a • p+b • q).2 τ = a*gNonneg p.2 τ+b*gNonneg q.2 τ:= by
    simp [gNonneg,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  simp only [polyNonnegEqPoly,smul_eq_mul,Prod.fst_add,Prod.smul_fst] at hp hq h1 ⊢
  linarith
/-- 由sSup2推得sSup9 -/
theorem sSup9 {T:(∀ v,X v) → ℚ} (y:V → EuPl) (wt: ∀ v,X v → ℝ) (c:EuPl) :
    (polyNonneg F.toTensVal fun v => y v+c).sSup2 T wt = (polyNonneg F.toTensVal y).sSup2 T wt:= by
  have h (n:ℕ) (R:(∀ v,Fin n → X v) → ℚ):F.val (labT R fun v => y v+c) = F.val (labT R y) :=
    F.evalE10 (labT R y) c
  simp only [GNonnegNonneg.sSup2,polyNonnegEqPoly,h]
/-- 用外延性，把sSup2化为积 -/
theorem sSup10 (hF:F.IsPoslyHomog) {T:(∀ v,X v) → ℚ} (y:V → EuPl) (wt: ∀ v,X v → ℝ) {t:ℝ} (ht:0 ≤ t) :
    (polyNonneg F.toTensVal fun v => t • y v).sSup2 T (fun v a => t*wt v a) = t*(polyNonneg F.toTensVal y).sSup2 T wt:= by
  have h (n:ℕ) (τ: ∀ v,X v → ℕ) (R:(∀ v,Fin n → X v) → ℚ) :
      (F.val (labT R fun v => t • y v)+gNonneg (fun v a => t*wt v a) τ)/n =
        t*((F.val (labT R y)+gNonneg wt τ)/n):= by
    have h1:F.val (labT R fun v => t • y v) = t*F.val (labT R y):= hF (labT R y) t ht
    have h2:gNonneg (fun v a => t*wt v a) τ = t*gNonneg wt τ:= by simp only [gNonneg,mul_sum,mul_assoc]
    rw [h1,h2, ← mul_add,mul_div_assoc]
  simp only [GNonnegNonneg.sSup2,polyNonnegEqPoly,h]
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg ht]
  congr 1
  ext r
  constructor
  · rintro ⟨n,τ,hn,hτ,rfl⟩
    exact ⟨_,⟨n,τ,hn,hτ,rfl⟩,rfl⟩
  · rintro ⟨_,⟨n,τ,hn,hτ,rfl⟩,rfl⟩
    exact ⟨n,τ,hn,hτ,rfl⟩
end flat
end APF.FlatR
end
end

/- P.M92157 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
open Flat (Vleft)
/-- kronT含V及X -/
structure kronT:Type 1 where
  V:Type
  X:V → Type
  [gramA:Fintype V]
  [gram2:DecidableEq V]
  [hFinPlaceE: ∀ v,Fintype (X v)]
  T:(∀ v,X v) → ℚ
  y:V → EuPl
  wt: ∀ v,X v → ℝ
  finsuppStrictBd:ℝ
/-- 为@kronT.gramA给出projectionType82 -/
instance gi1046x25x0:projectionType82 @kronT.gramA:= @kronT.gramA
/-- 为@kronT.gram2给出projectionType82 -/
instance gi1046x25x1:projectionType82 @kronT.gram2:= @kronT.gram2
/-- 实现projectionType82实例 -/
instance gi1046x25x2:projectionType82 @kronT.hFinPlaceE:= @kronT.hFinPlaceE
/-- 定义rec2 -/
def rec2 (p:EuPl):EuPl:= !₂[p 0, -p 1]
namespace kronT
/-- 用和定义zMod7 -/
def zMod7 (F:Flat) (a:kronT):ℝ:= (polyNonneg F.toTensVal a.y).sSup2 a.T a.wt+a.finsuppStrictBd
open Classical in
/-- 按条件分段定义ex -/
def ex (F:Flat) (G:ℝ) (a:kronT):ℝ:= if a.T = 0 then 0 else Real.exp (a.zMod7 F/G)
/-- 用求和定义suppLeUniv -/
def suppLeUniv (a:kronT) (x: ∀ v,a.X v):ℝ:= ∑ v,a.wt v (x v)+a.finsuppStrictBd
/-- 定义up -/
def up (a:kronT) (c:ℝ):kronT:= { a with finsuppStrictBd:= a.finsuppStrictBd+c }
/-- 定义evalIffShift -/
def evalIffShift (a:kronT) (T:(∀ v,a.X v) → ℚ):kronT:= { a with T:= T }
/-- 给出高斯模型条件 -/
def leftInvSourceEq (a:kronT) (y:a.V → EuPl) (wt: ∀ v,a.X v → ℝ) (finsuppStrictBd:ℝ):kronT:= { a with y:= y,wt:= wt,finsuppStrictBd:= finsuppStrictBd }
/-- 定义evalIff -/
def evalIff (a:kronT) (t:ℝ):kronT:= a.leftInvSourceEq (fun v => t • a.y v) (fun v x => t*a.wt v x) (t*a.finsuppStrictBd)
/-- 定义shift -/
def shift (a:kronT) (c:EuPl):kronT:= a.leftInvSourceEq (fun v => a.y v+c) a.wt a.finsuppStrictBd
/-- 定义matGroup -/
def matGroup (a:kronT):kronT:= a.leftInvSourceEq (fun v => rec2 (a.y v)) a.wt a.finsuppStrictBd
/-- 用和定义mul -/
def mul (a b:kronT):kronT where
  V:= a.V ⊕ b.V
  X:= Sum.rec a.X b.X
  hFinPlaceE:= Sum.rec a.hFinPlaceE b.hFinPlaceE
  T z:= a.T (fun v => z (.inl v))*b.T fun v => z (.inr v)
  y:= Sum.elim a.y b.y
  wt:= Sum.rec a.wt b.wt
  finsuppStrictBd:= a.finsuppStrictBd+b.finsuppStrictBd
open Classical in
/-- 由V和z构造mvPE -/
def mvPE {V:Type} [Fintype V] [DecidableEq V] (M:Type) [Fintype M] (y:V → EuPl):kronT where
  V:= V
  X _:= M
  T z:= if ∀ u v,z u = z v then 1 else 0
  y:= y
  wt _ _:= 0
  finsuppStrictBd:= 0
open Classical in
/-- 由V和X构造recGt -/
def recGt (a:kronT) {M Q:Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀:a.V) (c:a.X v₀ → M) (q:Q → EuPl) :
    kronT where
  V:= a.V ⊕ Q
  X:= Sum.rec a.X fun _ => M
  hFinPlaceE:= Sum.rec a.hFinPlaceE fun _ => inferInstance
  T z:= if ∀ p,z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0
  y:= Sum.elim a.y q
  wt:= Sum.rec a.wt fun _ _ => 0
  finsuppStrictBd:= a.finsuppStrictBd
open Classical in
/-- 按条件分段定义recA -/
def recA {ι:Type} {L:ι → Type} {X: ∀ i,L i → Type} [∀ i,Fintype (L i)] [∀ i,DecidableEq (L i)]
    [∀ i l,Fintype (X i l)] (i:ι) (T:(∀ l,X i l) → ℚ) (z: ∀ p:Σ i,L i,Option (X p.1 p.2)):ℚ :=
  if ∀ j l,j ≠ i → z ⟨j,l⟩ = none then ∑ x,if ∀ l,z ⟨i,l⟩ = some (x l) then T x else 0 else 0
open Classical in
/-- 用积定义recInl2 -/
def recInl2 (a:kronT) {M:Type} [Fintype M] (v₀:a.V) (c:a.X v₀ → M) (Y:M → kronT):kronT where
  V:= a.V ⊕ Σ m,(Y m).V
  X:= Sum.rec a.X fun p => Option ((Y p.1).X p.2)
  hFinPlaceE:= Sum.rec a.hFinPlaceE fun _ => inferInstance
  T z:= a.T (fun v => z (.inl v)) *
    recA (X:= fun m => (Y m).X) (c (z (.inl v₀))) (Y _).T fun p => z (.inr p)
  y:= Sum.elim a.y fun p => (Y p.1).y p.2
  wt:= Sum.rec (fun v x => a.wt v x+if h:v = v₀ then (Y (c (h ▸ x))).finsuppStrictBd else 0)
    fun p o => o.elim 0 ((Y p.1).wt p.2)
  finsuppStrictBd:= a.finsuppStrictBd
open Classical in
/-- 定义rec3 -/
def rec3 (a:kronT) (v₀:a.V) (g:a.X v₀ → ℝ):kronT :=
  a.leftInvSourceEq a.y (fun v x => a.wt v x+if h:v = v₀ then g (h ▸ x) else 0) a.finsuppStrictBd
end kronT
/-- ZRec含Z及zMod_35 -/
structure ZRec (𝕜:Type) {V V':Type} (X:V → Type) (X':V' → Type) (y:V → EuPl) (y':V' → EuPl):Type 1 where
  Z:Type
  [zMod_35:Fintype Z]
  place:Z → EuPl
  p:V → Z
  p':V' → Z
  hp: ∀ v,y v = place (p v)
  hp': ∀ v,y' v = place (p' v)
  A:Z → (∀ v,X v) → (∀ v,X' v) → 𝕜
  loc: ∀ z x₁ x₂ x₁' x₂',(∀ v,p v = z → x₁ v = x₂ v) → (∀ v,p' v = z → x₁' v = x₂' v) → A z x₁ x₁' = A z x₂ x₂'
/-- 为ZRec.zMod_35给出projectionType82 -/
instance gi1046x104x0:projectionType82 @ZRec.zMod_35:= @ZRec.zMod_35
/-- 要求存在S满足有界条件 -/
def kronT.MatIsSymmCases (a b:kronT):Prop :=
  ∃ S:ZRec ℚ a.X b.X a.y b.y,(∀ x,a.T x = ∑ x',(∏ z,S.A z x x')*b.T x') ∧
    ∀ x x',b.T x' ≠ 0 → (∀ z,S.A z x x' ≠ 0) → a.suppLeUniv x ≤ b.suppLeUniv x'
/-- 通过ReflTransGen构造ZXH -/
def kronT.ZXH:kronT → kronT → Prop:= Relation.ReflTransGen kronT.MatIsSymmCases
/-- 要求存在S满足有界条件 -/
def kronT.TotalTop (a b:kronT):Prop :=
  ∃ (S:ZRec (Polynomial ℚ) a.X b.X a.y b.y) (e:ℕ),
    (∀ x, ∀ i ≤ e,(∑ x',(∏ z,S.A z x x')*Polynomial.C (b.T x')).coeff i = if i = e then a.T x else 0) ∧
    ∀ x x',b.T x' ≠ 0 → (∀ z,S.A z x x' ≠ 0) → a.suppLeUniv x ≤ b.suppLeUniv x'
/-- mvMat含L及X -/
structure mvMat (A:Type):Type 1 where
  L:Type
  X:L → Type
  [blank4:Fintype L]
  [blank3:DecidableEq L]
  [hFinPlaceE: ∀ l,Fintype (X l)]
  T:A → (∀ l,X l) → ℚ
  d:L → EuPl
  wt: ∀ l,X l → ℝ
  finsuppStrictBd:ℝ
/-- 实现projectionType82实例 -/
instance gi1046x128x0:projectionType82 @mvMat.blank4:= @mvMat.blank4
/-- 实现projectionType82实例 -/
instance gi1046x128x1:projectionType82 @mvMat.blank3:= @mvMat.blank3
/-- 实现projectionType82实例 -/
instance gi1046x128x2:projectionType82 @mvMat.hFinPlaceE:= @mvMat.hFinPlaceE
namespace mvMat
variable {A B:Type}
/-- 用上确界定义idealMem -/
def idealMem (e:mvMat A):ℝ:= ⨆ l, ‖e.d l‖
/-- 用求和定义suppLeUniv -/
def suppLeUniv (e:mvMat A) (x: ∀ l,e.X l):ℝ:= ∑ l,e.wt l (x l)+e.finsuppStrictBd
/-- 定义up -/
def up (e:mvMat A) (c:ℝ):mvMat A:= { e with finsuppStrictBd:= e.finsuppStrictBd+c }
/-- 定义evalIff -/
def evalIff (e:mvMat A) (t:ℝ):mvMat A :=
  { e with d:= fun l => t • e.d l,wt:= fun l x => t*e.wt l x,finsuppStrictBd:= t*e.finsuppStrictBd }
/-- 定义matGroup -/
def matGroup (e:mvMat A):mvMat A:= { e with d:= fun l => rec2 (e.d l) }
/-- 定义comapSm -/
def comapSm (e:mvMat A) (f:B → A):mvMat B:= { e with T:= fun b => e.T (f b) }
open Classical in
/-- 由L和z构造sub9 -/
def sub9 (A:Type) [Fintype A]:mvMat A where
  L:= Unit
  X _:= A
  T ω z:= if z () = ω then 1 else 0
  d _:= 0
  wt _ _:= 0
  finsuppStrictBd:= 0
/-- 用和定义mul -/
def mul (e:mvMat A) (e':mvMat B):mvMat (A × B) where
  L:= e.L ⊕ e'.L
  X:= Sum.rec e.X e'.X
  hFinPlaceE:= Sum.rec e.hFinPlaceE e'.hFinPlaceE
  T ω z:= e.T ω.1 (fun l => z (.inl l))*e'.T ω.2 fun l => z (.inr l)
  d:= Sum.elim e.d e'.d
  wt:= Sum.rec e.wt e'.wt
  finsuppStrictBd:= e.finsuppStrictBd+e'.finsuppStrictBd
open Classical in
/-- 由L和l构造prodSubms -/
def prodSubms {P:Type} [Fintype P] {A:P → Type} (e: ∀ p,mvMat (A p)):mvMat (∀ p,A p) where
  L:= Σ p,(e p).L
  X l:= (e l.1).X l.2
  T ω z:= ∏ p,(e p).T (ω p) fun l => z ⟨p,l⟩
  d l:= (e l.1).d l.2
  wt l:= (e l.1).wt l.2
  finsuppStrictBd:= ∑ p,(e p).finsuppStrictBd
open Classical in
/-- 由L和X构造detCol -/
def detCol {ι:Type} [Fintype ι] (a:ι → mvMat A):mvMat (ι × A) where
  L:= Option (Σ i,(a i).L)
  X:= Option.rec ι fun p => Option ((a p.1).X p.2)
  hFinPlaceE:= Option.rec inferInstance fun _ => inferInstance
  T ω z:= if z none = ω.1 then kronT.recA (X:= fun i => (a i).X) ω.1 ((a ω.1).T ω.2) fun p => z (some p) else 0
  d:= fun o => o.elim 0 fun p => (a p.1).d p.2
  wt:= Option.rec (fun i => (a i).finsuppStrictBd) fun p o => o.elim 0 ((a p.1).wt p.2)
  finsuppStrictBd:= 0
/-- 用e'.suppLeUniv控制e.suppLeUniv x -/
def MatIsSymmCases (e e':mvMat A):Prop :=
  (∀ l,e.d l = 0 ∨ ∃ l',e'.d l' = e.d l) ∧ ∃ S:ZRec ℚ e.X e'.X e.d e'.d,(∀ ω x,e.T ω x = ∑ x',(∏ z,S.A z x x')*e'.T ω x') ∧
    ∀ ω x x',e'.T ω x' ≠ 0 → (∀ z,S.A z x x' ≠ 0) → e.suppLeUniv x ≤ e'.suppLeUniv x'
/-- 通过ReflTransGen构造ZXH -/
def ZXH:mvMat A → mvMat A → Prop:= Relation.ReflTransGen MatIsSymmCases
/-- 要求e.ZXH e'∧e'.ZXH e -/
def Eqv (e e':mvMat A):Prop:= e.ZXH e' ∧ e'.ZXH e
/-- 要求e.Eqv (sub9 A) -/
def MvPLenD [Fintype A] (e:mvMat A):Prop:= e.Eqv (sub9 A)
end mvMat
/-- 用和定义intE2 -/
def intE2 {A B:Type} [Fintype A] [Fintype B] (s:ℝ) (t:mvMat B) (u:mvMat A) (k:B → A → ℚ):kronT where
  V:= t.L ⊕ u.L
  X:= Sum.rec t.X u.X
  hFinPlaceE:= Sum.rec t.hFinPlaceE u.hFinPlaceE
  T z:= ∑ β, ∑ α,k β α*t.T β (fun l => z (.inl l))*u.T α fun l => z (.inr l)
  y:= Sum.elim (fun l => t.d l + !₂[0,s]) u.d
  wt:= Sum.rec t.wt u.wt
  finsuppStrictBd:= t.finsuppStrictBd+u.finsuppStrictBd
open Classical in
/-- 用up定义evalEqZero -/
def evalEqZero {A:Type} [Fintype A] (s:ℝ) (t u:mvMat A):kronT :=
  (intE2 s t u fun β α => if β = α then 1 else 0).up (-(s*Real.log (Fintype.card A)))
open Classical in
/-- 用up定义adjE -/
def adjE {A ι κ:Type} [Fintype A] [Fintype ι] [Fintype κ] (s:ℝ) (b:κ → mvMat A) (a:ι → mvMat A)
    (m:Matrix κ ι ℚ):kronT :=
  (intE2 s (mvMat.detCol b) (mvMat.detCol a) fun β α => if β.2 = α.2 then m β.1 α.1 else 0).up
    (-(s*Real.log (Fintype.card A)))
/-- 用zMod7定义mvP4 -/
def mvMat.mvP4 (F:Flat) {A:Type} [Fintype A] (τ:mvMat A):ℝ:= (evalEqZero 0 τ (mvMat.sub9 A)).zMod7 F
/-- 定义TagMat3 -/
def TagMat3 (F:Flat) {S C R:Type} (𝒰:Filter S) {A:S → Type} [∀ σ,Fintype (A σ)] (s:ℝ)
    (u:C → ∀ σ,mvMat (A σ)) (t:R → ∀ σ,mvMat (A σ)) (r:CardMono C R):Prop :=
  ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag R) (a:ι → Tag C) (m:Matrix κ ι ℚ),
    Tendsto (fun σ => (adjE s (fun k => (t (b k).c σ).up (-(s*(b k).h)))
      (fun i => (u (a i).c σ).up (s*(a i).h)) m).ex F s) 𝒰 (𝓝 (r.N b a m))
/-- 要求高斯模型中极限为零 -/
def TendstoIdealMemH {S C:Type} (𝒰:Filter S) {A:S → Type} (u:C → ∀ σ,mvMat (A σ)):Prop :=
  ∀ c,Tendsto (fun σ => (u c σ).idealMem) 𝒰 (𝓝 0)
end APF.FlatR
end
end
